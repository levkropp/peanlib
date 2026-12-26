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
* 43 43
v n9
+ 205 1
= 204 206
+ 50 57
v n8
= 208 209
v n14
= 42 211
imp 212 9
all 213
imp 214 9
v n18
* 31 216
v n17
* 218 24
+ 217 219
s 220
+ 221 3
= 222 94
imp 223 9
all 224
imp 225 9
+ 99 220
= 57 227
imp 228 9
all 229
imp 230 9
imp 231 9
imp 226 232
imp 233 9
* 24 216
+ 31 235
s 236
+ 237 3
= 238 113
imp 239 9
all 240
imp 241 9
+ 118 236
= 75 243
imp 244 9
all 245
imp 246 9
imp 247 9
imp 242 248
imp 249 9
imp 250 9
imp 234 251
imp 252 9
imp 84 253
imp 66 254
imp 215 255
all 256
all 257
all 258
s 43
+ 260 3
s 87
* 262 5
s 263
= 261 264
imp 265 9
all 266
imp 267 9
* 3 264
+ 269 43
= 13 270
imp 271 9
all 272
imp 273 9
imp 274 9
imp 268 275
imp 276 9
s 205
+ 278 3
* 262 24
s 280
= 279 281
imp 282 9
all 283
imp 284 9
* 3 281
+ 286 205
= 31 287
imp 288 9
all 289
imp 290 9
imp 291 9
imp 285 292
imp 293 9
imp 294 9
imp 277 295
imp 296 9
imp 297 9
imp 259 298
imp 299 9
imp 300 9
imp 40 301
imp 302 9
imp 303 9
imp 22 304
imp 305 9
imp 306 9
all 307
imp 308 9
imp 309 9
all 310
imp 311 9
imp 312 9
all 313
imp 314 9
imp 315 9
all 316
imp 317 9
v n15
= 42 319
imp 320 9
all 321
imp 322 9
imp 323 255
all 324
all 325
all 326
s 209
+ 328 3
s 85
* 330 5
s 331
= 329 332
imp 333 9
all 334
imp 335 9
* 3 332
+ 337 209
= 13 338
imp 339 9
all 340
imp 341 9
imp 342 9
imp 336 343
imp 344 9
+ 138 3
* 330 24
s 347
= 346 348
imp 349 9
all 350
imp 351 9
* 3 348
+ 353 57
= 31 354
imp 355 9
all 356
imp 357 9
imp 358 9
imp 352 359
imp 360 9
imp 361 9
imp 345 362
imp 363 9
imp 364 9
imp 327 365
imp 366 9
imp 367 9
imp 40 368
imp 369 9
imp 370 9
imp 22 371
imp 372 9
imp 373 9
all 374
imp 375 9
imp 376 9
all 377
imp 378 9
imp 379 9
all 380
imp 381 9
imp 382 9
all 383
imp 384 9
v n16
= 42 386
imp 387 9
all 388
imp 389 9
imp 390 255
all 391
all 392
all 393
v n13
s 395
* 396 5
s 397
= 137 398
imp 399 9
all 400
imp 401 9
* 3 398
+ 403 50
= 13 404
imp 405 9
all 406
imp 407 9
imp 408 9
imp 402 409
imp 410 9
* 396 24
s 412
= 155 413
imp 414 9
all 415
imp 416 9
* 3 413
+ 418 75
= 31 419
imp 420 9
all 421
imp 422 9
imp 423 9
imp 417 424
imp 425 9
imp 426 9
imp 411 427
imp 428 9
imp 429 9
imp 394 430
imp 431 9
imp 432 9
imp 40 433
imp 434 9
imp 435 9
imp 22 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 441 9
all 442
imp 443 9
imp 444 9
all 445
imp 446 9
imp 447 9
all 448
imp 449 9
* 205 3
* 451 31
+ 75 452
* 24 5
= 453 454
* 24 31
+ 13 456
* 5 3
= 457 458
imp 459 9
imp 455 460
imp 461 9
imp 450 462
imp 385 463
imp 318 464
imp 210 465
imp 207 466
all 467
all 468
all 469
all 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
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
s 290
+ 1353 1
= 1354 1275
imp 1355 89
all 1356
imp 1357 89
+ 1280 290
= 127 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
+ 935 1
= 1367 1290
imp 1368 89
all 1369
imp 1370 89
+ 1295 262
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 89
imp 1366 1380
imp 1381 89
imp 1382 89
imp 1272 1383
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
imp 232 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 112 5
= 17 1
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1327 1408
imp 1403 1409
all 1410
all 1411
all 1412
all 1413
all 1414
all 1415
all 1416
v n17
* 17 1418
v n16
* 1420 5
+ 1419 1421
s 1422
+ 1423 1
= 1424 297
imp 1425 89
all 1426
imp 1427 89
+ 302 1422
= 262 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1428 1434
imp 1435 89
* 5 1418
+ 17 1437
s 1438
+ 1439 1
= 1440 316
imp 1441 89
all 1442
imp 1443 89
+ 321 1438
= 278 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1436 1453
imp 1454 89
imp 287 1455
imp 271 1456
imp 1228 1457
all 1458
all 1459
all 1460
imp 1461 1383
imp 1462 89
imp 1463 89
imp 248 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
v n15
+ 1482 889
= 250 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 1457
all 1488
all 1489
all 1490
+ 889 288
s 1492
* 1493 112
s 1494
= 934 1495
imp 1496 89
all 1497
imp 1498 89
* 1 1495
+ 1500 255
= 127 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
* 1493 5
s 1509
= 951 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 278
= 17 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
imp 1523 89
imp 1508 1524
imp 1525 89
imp 1526 89
imp 1491 1527
imp 1528 89
imp 1529 89
imp 248 1530
imp 1531 89
imp 1532 89
imp 232 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
* 255 112
* 1001 17
+ 1548 1549
= 5 1550
* 255 17
* 278 112
+ 1552 1553
= 1 1554
imp 1555 89
imp 1551 1556
imp 1557 89
imp 1547 1558
imp 1481 1559
all 1560
all 1561
all 1562
all 1563
all 1564
imp 990 1565
all 1566
all 1567
all 1568
all 1569
all 1570
* 112 112
+ 17 51
= 1572 1573
* 1 1
* 17 1575
+ 1576 51
= 486 1577
* 5 112
+ 1579 70
* 1580 1580
* 1 112
+ 5 1582
* 1583 1583
* 17 1584
+ 1585 51
= 1581 1586
imp 1578 1587
imp 1574 1588
all 1589
all 1590
all 1591
all 1592
+ 1 51
= 486 1594
* 112 1575
+ 1596 51
= 486 1597
imp 990 1598
all 1599
all 1600
all 1601
imp 1595 1602
all 1603
all 1604
* 884 884
+ 288 51
= 1606 1607
+ 255 262
= 1609 290
= 250 1229
imp 1611 89
all 1612
imp 1613 89
v n18
* 17 1615
* 1418 5
+ 1616 1617
s 1618
+ 1619 1
= 1620 297
imp 1621 89
all 1622
imp 1623 89
+ 302 1618
= 262 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1624 1630
imp 1631 89
* 5 1615
+ 17 1633
s 1634
+ 1635 1
= 1636 316
imp 1637 89
all 1638
imp 1639 89
+ 321 1634
= 278 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 1648 89
imp 1632 1649
imp 1650 89
imp 287 1651
imp 271 1652
imp 1614 1653
all 1654
all 1655
all 1656
+ 991 1
s 891
* 1659 112
s 1660
= 1658 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 884
= 127 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
+ 1273 1
* 1659 5
s 1676
= 1675 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 288
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
imp 1674 1691
imp 1692 89
imp 1693 89
imp 1657 1694
imp 1695 89
imp 1696 89
imp 248 1697
imp 1698 89
imp 1699 89
imp 232 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 250 1482
imp 1715 89
all 1716
imp 1717 89
imp 1718 1653
all 1719
all 1720
all 1721
s 889
* 1723 112
s 1724
= 1354 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 290
= 127 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
* 1723 5
s 1739
= 1367 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 262
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
imp 1753 89
imp 1738 1754
imp 1755 89
imp 1756 89
imp 1722 1757
imp 1758 89
imp 1759 89
imp 248 1760
imp 1761 89
imp 1762 89
imp 232 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
= 250 1420
imp 1778 89
all 1779
imp 1780 89
imp 1781 1653
all 1782
all 1783
all 1784
s 1231
* 1786 112
s 1787
= 934 1788
imp 1789 89
all 1790
imp 1791 89
* 1 1788
+ 1793 255
= 127 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1792 1799
imp 1800 89
* 1786 5
s 1802
= 951 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 278
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
imp 1816 89
imp 1801 1817
imp 1818 89
imp 1819 89
imp 1785 1820
imp 1821 89
imp 1822 89
imp 248 1823
imp 1824 89
imp 1825 89
imp 232 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
* 288 1
* 1841 17
+ 278 1842
= 1843 1579
* 5 17
+ 127 1845
= 1846 386
imp 1847 89
imp 1844 1848
imp 1849 89
imp 1840 1850
imp 1777 1851
imp 1714 1852
imp 1610 1853
imp 1608 1854
all 1855
all 1856
all 1857
all 1858
all 1859
all 1860
all 1861
all 1862
all 1863
all 1864
all 1865
hyp
mp 1078 1867 1867
mp 1866 1868 1867
intro 1869
intro 1870
* 1080 112
+ 255 1872
* 1 127
= 1873 1874
* 288 127
* 1876 17
+ 1553 1877
= 1 17
= 5 1878
* 278 17
* 127 112
+ 1881 1882
= 1 1883
imp 1884 89
imp 1880 1885
+ 1229 1482
= 250 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 1653
all 1892
all 1893
all 1894
+ 891 889
s 1896
* 1897 112
s 1898
= 934 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 255
= 127 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
* 1897 5
s 1913
= 951 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 278
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
imp 1927 89
imp 1912 1928
imp 1929 89
imp 1930 89
imp 1895 1931
imp 1932 89
imp 1933 89
imp 248 1934
imp 1935 89
imp 1936 89
imp 232 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
v n19
* 17 1952
* 1615 5
+ 1953 1954
s 1955
+ 1956 1
= 1957 297
imp 1958 89
all 1959
imp 1960 89
+ 302 1955
= 262 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
* 5 1952
+ 17 1970
s 1971
+ 1972 1
= 1973 316
imp 1974 89
all 1975
imp 1976 89
+ 321 1971
= 278 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1969 1986
imp 1987 89
imp 287 1988
imp 271 1989
imp 1781 1990
all 1991
all 1992
all 1993
= 1675 1788
imp 1995 89
all 1996
imp 1997 89
+ 1793 288
= 127 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
= 1354 1803
imp 2007 89
all 2008
imp 2009 89
+ 1808 290
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2018 89
imp 2006 2019
imp 2020 89
imp 2021 89
imp 1994 2022
imp 2023 89
imp 2024 89
imp 248 2025
imp 2026 89
imp 2027 89
imp 232 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
+ 1482 1420
= 250 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 1990
all 2048
all 2049
all 2050
+ 889 1231
s 2052
* 2053 112
s 2054
= 1367 2055
imp 2056 89
all 2057
imp 2058 89
* 1 2055
+ 2060 262
= 127 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2059 2066
imp 2067 89
* 2053 5
s 2069
= 951 2070
imp 2071 89
all 2072
imp 2073 89
* 1 2070
+ 2075 278
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2074 2081
imp 2082 89
imp 2083 89
imp 2068 2084
imp 2085 89
imp 2086 89
imp 2051 2087
imp 2088 89
imp 2089 89
imp 248 2090
imp 2091 89
imp 2092 89
imp 232 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
* 255 127
* 884 278
* 2109 112
+ 2108 2110
= 17 2111
* 278 127
+ 1548 2113
= 1 2114
imp 2115 89
imp 2112 2116
imp 2117 89
imp 2107 2118
imp 2042 2119
= 250 1418
imp 2121 89
all 2122
imp 2123 89
v n20
* 17 2125
* 1952 5
+ 2126 2127
s 2128
+ 2129 1
= 2130 297
imp 2131 89
all 2132
imp 2133 89
+ 302 2128
= 262 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2134 2140
imp 2141 89
* 5 2125
+ 17 2143
s 2144
+ 2145 1
= 2146 316
imp 2147 89
all 2148
imp 2149 89
+ 321 2144
= 278 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2150 2156
imp 2157 89
imp 2158 89
imp 2142 2159
imp 2160 89
imp 287 2161
imp 271 2162
imp 2124 2163
all 2164
all 2165
all 2166
s 1229
* 2168 112
s 2169
= 1658 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 884
= 127 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
* 2168 5
s 2184
= 1675 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 288
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2183 2199
imp 2200 89
imp 2201 89
imp 2167 2202
imp 2203 89
imp 2204 89
imp 248 2205
imp 2206 89
imp 2207 89
imp 232 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
+ 1420 1418
= 250 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 2163
all 2228
all 2229
all 2230
+ 1231 1229
s 2232
* 2233 112
s 2234
= 934 2235
imp 2236 89
all 2237
imp 2238 89
* 1 2235
+ 2240 255
= 127 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2239 2246
imp 2247 89
* 2233 5
s 2249
= 951 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 278
= 17 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
imp 2263 89
imp 2248 2264
imp 2265 89
imp 2266 89
imp 2231 2267
imp 2268 89
imp 2269 89
imp 248 2270
imp 2271 89
imp 2272 89
imp 232 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
* 262 278
* 891 255
* 2289 127
+ 2288 2290
= 5 2291
* 262 127
* 255 278
+ 2293 2294
= 1 2295
imp 2296 89
imp 2292 2297
imp 2298 89
imp 2287 2299
imp 2222 2300
all 2301
= 250 1615
imp 2303 89
all 2304
imp 2305 89
v n21
* 17 2307
* 2125 5
+ 2308 2309
s 2310
+ 2311 1
= 2312 297
imp 2313 89
all 2314
imp 2315 89
+ 302 2310
= 262 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
* 5 2307
+ 17 2325
s 2326
+ 2327 1
= 2328 316
imp 2329 89
all 2330
imp 2331 89
+ 321 2326
= 278 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
imp 2340 89
imp 2324 2341
imp 2342 89
imp 287 2343
imp 271 2344
imp 2306 2345
all 2346
all 2347
all 2348
+ 1659 1
s 1482
* 2351 112
s 2352
= 2350 2353
imp 2354 89
all 2355
imp 2356 89
* 1 2353
+ 2358 891
= 127 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
* 2351 5
s 2367
= 1367 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 262
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
imp 2381 89
imp 2366 2382
imp 2383 89
imp 2384 89
imp 2349 2385
imp 2386 89
imp 2387 89
imp 248 2388
imp 2389 89
imp 2390 89
imp 232 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
+ 1418 1615
= 250 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 2345
all 2411
all 2412
all 2413
s 1887
* 2415 112
s 2416
= 934 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 255
= 127 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
* 2415 5
s 2431
= 951 2432
imp 2433 89
all 2434
imp 2435 89
* 1 2432
+ 2437 278
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2436 2443
imp 2444 89
imp 2445 89
imp 2430 2446
imp 2447 89
imp 2448 89
imp 2414 2449
imp 2450 89
imp 2451 89
imp 248 2452
imp 2453 89
imp 2454 89
imp 232 2455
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
* 290 255
* 889 262
* 2471 17
+ 2470 2472
= 5 2473
* 290 17
* 262 255
+ 2475 2476
= 1 2477
imp 2478 89
imp 2474 2479
imp 2480 89
imp 2469 2481
imp 2405 2482
all 2483
all 2484
= 250 1952
imp 2486 89
all 2487
imp 2488 89
v n22
* 17 2490
* 2307 5
+ 2491 2492
s 2493
+ 2494 1
= 2495 297
imp 2496 89
all 2497
imp 2498 89
+ 302 2493
= 262 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
* 5 2490
+ 17 2508
s 2509
+ 2510 1
= 2511 316
imp 2512 89
all 2513
imp 2514 89
+ 321 2509
= 278 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2515 2521
imp 2522 89
imp 2523 89
imp 2507 2524
imp 2525 89
imp 287 2526
imp 271 2527
imp 2489 2528
all 2529
all 2530
all 2531
s 1420
* 2533 112
s 2534
= 1354 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 290
= 127 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
* 2533 5
s 2549
= 1367 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 262
= 17 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
imp 2563 89
imp 2548 2564
imp 2565 89
imp 2566 89
imp 2532 2567
imp 2568 89
imp 2569 89
imp 248 2570
imp 2571 89
imp 2572 89
imp 232 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
+ 1615 1952
= 250 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 2528
all 2593
all 2594
all 2595
s 2043
* 2597 112
s 2598
= 934 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 255
= 127 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
* 2597 5
s 2613
= 951 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 278
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
imp 2627 89
imp 2612 2628
imp 2629 89
imp 2630 89
imp 2596 2631
imp 2632 89
imp 2633 89
imp 248 2634
imp 2635 89
imp 2636 89
imp 232 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
* 288 112
* 1231 290
* 2653 17
+ 2652 2654
= 5 2655
* 288 17
* 290 112
+ 2657 2658
= 1 2659
imp 2660 89
imp 2656 2661
imp 2662 89
imp 2651 2663
imp 2587 2664
all 2665
all 2666
all 2667
v n23
* 17 2669
* 2490 5
+ 2670 2671
s 2672
+ 2673 1
= 2674 297
imp 2675 89
all 2676
imp 2677 89
+ 302 2672
= 262 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2678 2684
imp 2685 89
* 5 2669
+ 17 2687
s 2688
+ 2689 1
= 2690 316
imp 2691 89
all 2692
imp 2693 89
+ 321 2688
= 278 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 2702 89
imp 2686 2703
imp 2704 89
imp 287 2705
imp 271 2706
imp 1228 2707
all 2708
all 2709
all 2710
imp 2711 1383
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
+ 1952 889
= 250 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 2707
all 2737
all 2738
all 2739
+ 1420 288
s 2741
* 2742 112
s 2743
= 934 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 255
= 127 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
* 2742 5
s 2758
= 951 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 278
= 17 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
imp 2772 89
imp 2757 2773
imp 2774 89
imp 2775 89
imp 2740 2776
imp 2777 89
imp 2778 89
imp 248 2779
imp 2780 89
imp 2781 89
imp 232 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
* 884 112
* 1229 288
* 2798 17
+ 2797 2799
= 5 2800
* 884 17
+ 2802 2652
= 1 2803
imp 2804 89
imp 2801 2805
imp 2806 89
imp 2796 2807
imp 2731 2808
all 2809
all 2810
all 2811
all 2812
imp 1718 1990
all 2814
all 2815
all 2816
= 2350 1725
imp 2818 89
all 2819
imp 2820 89
+ 1730 891
= 127 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
= 951 1740
imp 2830 89
all 2831
imp 2832 89
+ 1745 278
= 17 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
imp 2841 89
imp 2829 2842
imp 2843 89
imp 2844 89
imp 2817 2845
imp 2846 89
imp 2847 89
imp 248 2848
imp 2849 89
imp 2850 89
imp 232 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
v n24
* 17 2866
* 2669 5
+ 2867 2868
s 2869
+ 2870 1
= 2871 297
imp 2872 89
all 2873
imp 2874 89
+ 302 2869
= 262 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
* 5 2866
+ 17 2884
s 2885
+ 2886 1
= 2887 316
imp 2888 89
all 2889
imp 2890 89
+ 321 2885
= 278 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2891 2897
imp 2898 89
imp 2899 89
imp 2883 2900
imp 2901 89
imp 287 2902
imp 271 2903
imp 1228 2904
all 2905
all 2906
all 2907
imp 2908 1383
imp 2909 89
imp 2910 89
imp 248 2911
imp 2912 89
imp 2913 89
imp 232 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
+ 2125 889
= 250 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 2904
all 2934
all 2935
all 2936
+ 1418 288
s 2938
* 2939 112
s 2940
= 934 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 255
= 127 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
* 2939 5
s 2955
= 951 2956
imp 2957 89
all 2958
imp 2959 89
* 1 2956
+ 2961 278
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2960 2967
imp 2968 89
imp 2969 89
imp 2954 2970
imp 2971 89
imp 2972 89
imp 2937 2973
imp 2974 89
imp 2975 89
imp 248 2976
imp 2977 89
imp 2978 89
imp 232 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
* 891 112
* 1482 278
* 2995 17
+ 2994 2996
= 5 2997
* 891 17
+ 2999 1553
= 1 3000
imp 3001 89
imp 2998 3002
imp 3003 89
imp 2993 3004
imp 2928 3005
all 3006
all 3007
all 3008
all 3009
all 3010
imp 2865 3011
imp 1781 2163
all 3013
all 3014
all 3015
imp 3016 1820
imp 3017 89
imp 3018 89
imp 248 3019
imp 3020 89
imp 3021 89
imp 232 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
v n25
* 17 3037
* 2866 5
+ 3038 3039
s 3040
+ 3041 1
= 3042 297
imp 3043 89
all 3044
imp 3045 89
+ 302 3040
= 262 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3046 3052
imp 3053 89
* 5 3037
+ 17 3055
s 3056
+ 3057 1
= 3058 316
imp 3059 89
all 3060
imp 3061 89
+ 321 3056
= 278 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 3070 89
imp 3054 3071
imp 3072 89
imp 287 3073
imp 271 3074
imp 1228 3075
all 3076
all 3077
all 3078
imp 3079 1383
imp 3080 89
imp 3081 89
imp 248 3082
imp 3083 89
imp 3084 89
imp 232 3085
imp 3086 89
imp 3087 89
all 3088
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
+ 2307 889
= 250 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 3075
all 3105
all 3106
all 3107
+ 1615 288
s 3109
* 3110 112
s 3111
= 934 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 255
= 127 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
* 3110 5
s 3126
= 951 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 278
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3125 3141
imp 3142 89
imp 3143 89
imp 3108 3144
imp 3145 89
imp 3146 89
imp 248 3147
imp 3148 89
imp 3149 89
imp 232 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
* 1420 278
* 3165 17
+ 1548 3166
= 5 3167
imp 3168 1556
imp 3169 89
imp 3164 3170
imp 3099 3171
all 3172
all 3173
all 3174
all 3175
all 3176
imp 3036 3177
all 3178
imp 888 2345
all 3180
all 3181
all 3182
imp 3183 970
imp 3184 89
imp 3185 89
imp 248 3186
imp 3187 89
imp 3188 89
imp 232 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
v n26
* 17 3204
* 3037 5
+ 3205 3206
s 3207
+ 3208 1
= 3209 297
imp 3210 89
all 3211
imp 3212 89
+ 302 3207
= 262 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3213 3219
imp 3220 89
* 5 3204
+ 17 3222
s 3223
+ 3224 1
= 3225 316
imp 3226 89
all 3227
imp 3228 89
+ 321 3223
= 278 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 89
imp 3221 3238
imp 3239 89
imp 287 3240
imp 271 3241
imp 1228 3242
all 3243
all 3244
all 3245
imp 3246 1383
imp 3247 89
imp 3248 89
imp 248 3249
imp 3250 89
imp 3251 89
imp 232 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 1487 3242
all 3267
all 3268
all 3269
imp 3270 1527
imp 3271 89
imp 3272 89
imp 248 3273
imp 3274 89
imp 3275 89
imp 232 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
* 1418 278
* 3291 17
+ 1548 3292
= 5 3293
imp 3294 1556
imp 3295 89
imp 3290 3296
imp 3266 3297
all 3298
all 3299
all 3300
all 3301
all 3302
imp 3203 3303
all 3304
all 3305
+ 2491 892
s 3307
+ 3308 1
= 3309 297
imp 3310 89
all 3311
imp 3312 89
+ 302 3307
= 262 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 2524
imp 3322 89
imp 287 3323
imp 271 3324
imp 888 3325
all 3326
all 3327
all 3328
imp 3329 970
imp 3330 89
imp 3331 89
imp 248 3332
imp 3333 89
imp 3334 89
imp 232 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
v n27
* 17 3350
+ 3351 1421
s 3352
+ 3353 1
= 3354 297
imp 3355 89
all 3356
imp 3357 89
+ 302 3352
= 262 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
* 5 3350
+ 17 3367
s 3368
+ 3369 1
= 3370 316
imp 3371 89
all 3372
imp 3373 89
+ 321 3368
= 278 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 3382 89
imp 3366 3383
imp 3384 89
imp 287 3385
imp 271 3386
imp 1228 3387
all 3388
all 3389
all 3390
imp 3391 1383
imp 3392 89
imp 3393 89
imp 248 3394
imp 3395 89
imp 3396 89
imp 232 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 1487 3387
all 3412
all 3413
all 3414
imp 3415 1527
imp 3416 89
imp 3417 89
imp 248 3418
imp 3419 89
imp 3420 89
imp 232 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 1558
imp 3411 3436
all 3437
all 3438
all 3439
all 3440
all 3441
imp 3349 3442
all 3443
all 3444
all 3445
spec 1570 884 1867
spec 3446 288 3447
spec 3306 255 3448
spec 3179 278 3449
spec 3012 127 3450
mp 1714 3451 1867
spec 2813 262 3452
spec 2668 112 3453
spec 2485 17 3454
spec 2302 5 3455
spec 2120 1 3456
mp 1777 3457 1867
= 250 290
imp 3459 89
all 3460
imp 3461 89
imp 3462 1990
all 3463
all 3464
all 3465
* 704 112
s 3467
= 1367 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 262
= 127 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
* 704 5
s 3482
= 934 3483
imp 3484 89
all 3485
imp 3486 89
* 1 3483
+ 3488 255
= 17 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3487 3494
imp 3495 89
imp 3496 89
imp 3481 3497
imp 3498 89
imp 3499 89
imp 3466 3500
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
+ 262 290
= 1 3521
refl 1609
law 3523
subst 3522 1609 290 1867 3524
subst 3520 290 1609 3525 1867
mp 1951 3458 3526
mp 1880 1867 1867
intro 3528
intro 3529
mp 1886 3527 3530
intro 3531
dne 3532
refl 5
law 3534
subst 1879 5 1878 3533 3535
* 884 1
* 3537 112
+ 255 3538
* 2111 127
= 3539 3540
= 1 5
mp 1884 1867 1867
intro 3543
intro 3544
mp 1886 3527 3545
intro 3546
dne 3547
refl 1
law 3549
subst 3542 1 1883 3548 3550
* 884 2114
* 3552 112
+ 255 3553
= 3554 1
* 288 278
* 3556 17
* 3557 17
+ 278 3558
* 1876 112
* 3560 17
+ 3559 3561
* 1878 112
* 884 255
* 3564 112
* 3565 112
+ 255 3566
* 2109 127
* 3568 112
+ 3567 3569
= 3570 1
* 278 1572
* 1877 112
+ 3572 3573
* 127 127
* 255 3575
* 2110 127
+ 3576 3577
= 3578 1
* 127 288
* 112 3580
* 17 3581
* 112 278
* 112 3583
+ 3582 3584
= 1 3540
= 3540 1
* 17 3580
+ 3588 3583
* 3589 112
* 278 884
* 112 3591
* 127 255
+ 3592 3593
* 3594 127
= 3595 1
* 3588 112
* 3583 112
+ 3597 3598
* 3592 127
* 3593 127
+ 3600 3601
= 3602 1
+ 3582 3598
* 127 3591
* 112 3605
+ 3606 3601
+ 3606 1
= 3607 3608
= 3601 1
* 112 1553
* 127 2108
* 127 1
= 3612 3613
* 255 1
= 3615 1332
spec 66 278 1867
spec 3616 112 3617
refl 3611
law 3619
subst 3614 1553 3583 3618 3620
* 3593 1
* 127 3615
= 3622 3623
* 278 5
* 3625 1
* 278 59
= 3626 3627
all 3628
spec 86 112 1867
spec 3629 278 3630
spec 3624 112 3631
subst 3610 3611 3584 3621 3632
refl 3604
law 3634
subst 3609 3598 3584 3633 3635
+ 1 3601
= 3602 3637
= 3600 1
* 3580 112
* 17 3640
* 3591 127
* 112 3642
= 3643 386
= 3642 1
* 112 288
* 127 3646
* 127 884
* 278 3648
= 3649 1
* 112 127
* 3651 288
* 127 278
* 3653 1
* 127 1329
= 3654 3655
spec 3629 127 3630
spec 3656 288 3657
* 1882 288
* 2113 884
* 1 884
= 3660 3661
* 1 278
= 1329 3663
spec 66 127 1867
spec 3664 112 3665
refl 3659
law 3667
subst 3662 1882 3651 3666 3668
= 1 3660
* 2113 1
* 278 3613
= 3671 3672
* 255 5
* 3674 1
* 255 59
= 3675 3676
all 3677
spec 86 127 1867
spec 3678 112 3679
spec 3673 288 3680
subst 3670 3659 3647 3681 3668
subst 3650 3659 3652 3669 3682
subst 3650 3652 3581 3658 3683
* 127 2652
* 884 127
* 278 3686
= 3687 1329
= 3537 3661
spec 66 288 1867
spec 3689 112 3690
refl 3685
law 3692
subst 3688 2652 3646 3691 3693
* 3591 1
* 278 3537
= 3695 3696
spec 3678 288 3679
spec 3697 112 3698
subst 3645 3685 3647 3694 3699
subst 3645 3647 3581 3684 3700
refl 3641
law 3702
subst 3644 3640 3581 3701 3703
* 3592 1
* 112 3695
= 3705 3706
* 127 5
* 3708 1
* 127 59
= 3709 3710
all 3711
spec 86 17 1867
spec 3712 3580 3713
spec 3707 112 3714
subst 3639 3641 3582 3704 3715
refl 3599
law 3717
subst 3638 3597 3582 3716 3718
subst 3603 3604 3585 3636 3719
* 3594 1
+ 3705 3622
= 3721 3722
* 255 891
* 127 3724
+ 3725 5
* 3726 1
* 3725 1
+ 3728 59
= 3727 3729
all 3730
spec 80 3588 1867
spec 3731 3583 3732
spec 3723 112 3733
subst 3596 3599 3585 3720 3734
= 3540 1874
= 2111 1
+ 3583 3588
+ 3593 1
+ 1 3593
= 3739 3740
spec 15 3583 1867
spec 3741 3588 3742
+ 3583 1877
+ 3593 2110
= 3745 3739
= 2110 1
* 3580 17
* 3591 112
= 3749 1
* 127 289
* 112 884
* 278 3752
= 3753 1
* 17 127
* 3755 288
* 3583 1
* 112 1329
= 3757 3758
spec 3712 127 3713
spec 3759 288 3760
* 146 288
* 1553 884
= 3763 3661
spec 3664 17 3665
refl 3762
law 3766
subst 3764 146 3755 3765 3767
= 1 3763
* 1553 1
* 278 386
= 3770 3771
spec 3678 17 3679
spec 3772 288 3773
subst 3769 3762 3751 3774 3767
subst 3754 3762 3756 3768 3775
subst 3754 3756 3588 3761 3776
* 127 2657
* 278 2797
= 3779 1329
spec 3689 17 3690
refl 3778
law 3782
subst 3780 2657 289 3781 3783
spec 3697 17 3698
subst 3750 3778 3751 3784 3785
subst 3750 3751 3588 3777 3786
= 2110 1582
spec 3689 127 3690
refl 1877
law 3790
subst 3788 1876 3580 3789 3791
subst 3747 3748 3588 3787 3792
refl 3744
law 3794
subst 3746 1877 3588 3793 3795
+ 1 2110
= 2111 3797
refl 1878
law 3799
subst 3798 1553 3583 3618 3800
subst 3737 3744 3738 3796 3801
subst 3737 3738 3589 3743 3802
refl 3563
law 3804
subst 3736 1878 3589 3803 3805
subst 3587 3590 3585 3735 3806
subst 3586 3563 3585 3807 3805
+ 3584 3582
* 127 3593
+ 3810 1
+ 1 3810
= 3811 3812
spec 15 3584 1867
spec 3813 3582 3814
+ 3584 3573
+ 3810 3577
= 3817 3811
= 3577 1
= 3577 1874
refl 3573
law 3821
subst 3820 1877 3588 3793 3822
subst 3819 3597 3582 3716 3823
refl 3816
law 3825
subst 3818 3573 3582 3824 3826
+ 1 3577
= 3578 3828
= 3576 1
* 1553 112
* 2108 127
= 3832 1874
refl 3831
law 3834
subst 3833 1553 3583 3618 3835
= 1 3832
* 2108 1
* 255 3613
= 3838 3839
* 262 5
* 3841 1
* 262 59
= 3842 3843
all 3844
spec 86 278 1867
spec 3845 112 3846
spec 3840 112 3847
subst 3837 3831 3572 3848 3835
subst 3830 3831 3598 3836 3849
subst 3830 3598 3611 3632 3850
subst 3830 3611 3584 3621 3851
refl 3574
law 3853
subst 3829 3572 3584 3852 3854
subst 3579 3816 3809 3827 3855
subst 3579 3809 3585 3815 3856
subst 3579 3585 3563 3808 3857
+ 3615 3577
= 3570 3859
* 17 17
* 288 3861
+ 3862 51
= 1 3575
imp 2006 1817
imp 3865 89
imp 3866 89
imp 1994 3867
imp 3868 89
imp 3869 89
imp 248 3870
imp 3871 89
imp 3872 89
imp 232 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
* 884 1575
+ 3888 51
= 3575 3889
imp 3887 3890
= 934 2170
imp 3892 89
all 3893
imp 3894 89
+ 2175 255
= 127 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
= 951 2185
imp 3904 89
all 3905
imp 3906 89
+ 2190 278
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3907 3913
imp 3914 89
imp 3915 89
imp 3903 3916
imp 3917 89
imp 3918 89
imp 2167 3919
imp 3920 89
imp 3921 89
imp 248 3922
imp 3923 89
imp 3924 89
imp 232 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
* 891 1575
+ 3940 51
= 486 3941
imp 3939 3942
all 3943
* 889 1575
+ 3945 51
= 486 3946
imp 3203 3947
all 3948
all 3949
* 891 891
= 3951 1594
imp 3349 1598
all 3953
all 3954
all 3955
imp 3952 3956
spec 1604 884 1867
spec 3957 288 3958
mp 1608 3959 1867
spec 3950 262 3960
spec 3944 112 3961
spec 3891 17 3962
mp 1777 3963 1867
refl 1572
law 3965
subst 3864 1572 3863 3964 3966
* 17 1021
* 17 3968
+ 3582 278
+ 3969 3970
* 278 3863
+ 3972 3573
* 884 1572
+ 3974 51
* 255 3975
+ 3976 3577
= 1 3977
= 3977 1
+ 3969 278
+ 3980 3582
* 255 884
* 112 3982
* 112 3983
+ 3984 255
+ 3985 3606
= 3986 1
+ 278 3582
+ 3969 3988
+ 255 3606
+ 3984 3990
+ 3984 1
= 3991 3992
+ 255 1
+ 1 255
= 3994 3995
spec 15 278 1867
spec 3996 3582 3997
refl 3989
law 3999
subst 3993 3988 3970 3998 4000
+ 3985 1
+ 3984 3994
= 4002 4003
* 262 891
* 127 4005
* 127 4006
+ 4007 5
+ 4008 1
+ 4007 8
= 4009 4010
all 4011
spec 23 3969 1867
spec 4012 278 4013
spec 4004 3582 4014
subst 3987 3989 3971 4001 4015
+ 3980 3573
+ 3985 3577
= 4018 4002
refl 4017
law 4020
subst 4019 3573 3582 3824 4021
= 3977 3828
= 3976 1
* 17 289
+ 51 4025
* 278 4026
* 112 3752
+ 51 4028
* 255 4029
= 4030 1
+ 278 3969
spec 3996 3969 3997
* 278 51
* 278 4025
+ 4034 4035
* 255 51
* 255 4028
+ 4037 4038
= 4039 1
+ 278 4035
+ 255 4038
= 4042 3994
= 4038 1
* 278 289
* 17 4045
* 255 3752
* 112 4047
= 4048 386
= 4047 1
* 17 278
* 4051 288
* 112 255
* 4053 1
* 112 3615
= 4054 4055
spec 3712 278 3713
spec 4056 288 4057
* 1881 288
* 1548 884
= 4060 3661
spec 3616 17 3617
refl 4059
law 4063
subst 4061 1881 4051 4062 4064
= 1 4060
* 1548 1
* 255 386
= 4067 4068
spec 3845 17 3846
spec 4069 288 4070
subst 4066 4059 4045 4071 4064
subst 4050 4059 4052 4065 4072
subst 4050 4052 3968 4058 4073
refl 4046
law 4075
subst 4049 4045 3968 4074 4076
* 4051 289
spec 4056 289 4057
* 1881 289
* 1548 3752
* 1 3752
= 4081 4082
refl 4080
law 4084
subst 4083 1881 4051 4062 4085
= 1 4081
spec 4069 289 4070
subst 4087 4080 4035 4088 4085
subst 4044 4080 4078 4086 4089
subst 4044 4078 4046 4079 4090
subst 4044 4046 3969 4077 4091
refl 4041
law 4093
subst 4043 4035 3969 4092 4094
+ 1 4038
= 4039 4096
spec 53 278 1867
refl 4036
law 4099
subst 4097 4034 278 4098 4100
subst 4040 4041 4032 4095 4101
* 255 233
+ 4037 3615
= 4103 4104
* 262 8
* 262 1
+ 3841 4107
= 4106 4108
all 4109
spec 74 278 1867
spec 4110 51 4111
spec 4105 4025 4112
subst 4031 4036 4032 4102 4113
subst 4031 4032 3980 4033 4114
= 3976 3615
= 3975 1
+ 4025 51
+ 4028 1
+ 1 4028
= 4119 4120
spec 15 4025 1867
spec 4121 51 4122
= 3975 1594
= 3974 1
* 17 2657
* 112 2797
= 4127 386
refl 4126
law 4129
subst 4128 2657 289 3781 4130
* 289 17
* 3752 1
* 112 3537
= 4133 4134
spec 3712 288 3713
spec 4135 17 4136
* 2657 17
* 2797 112
= 4139 1582
refl 4138
law 4141
subst 4140 2657 289 3781 4142
= 1 4139
* 2797 1
* 884 386
= 4145 4146
* 892 1
* 891 59
= 4148 4149
all 4150
spec 86 288 1867
spec 4151 17 4152
spec 4147 17 4153
subst 4144 4138 3862 4154 4142
subst 4125 4138 4132 4143 4155
subst 4125 4132 4126 4137 4156
subst 4125 4126 4025 4131 4157
refl 3863
law 4159
subst 4124 3862 4025 4158 4160
subst 4117 4118 4026 4123 4161
refl 3972
law 4163
subst 4116 3863 4026 4162 4164
subst 4024 4027 3980 4115 4165
refl 3973
law 4167
subst 4023 3972 3980 4166 4168
subst 3979 4017 3981 4022 4169
subst 3979 3981 3971 4016 4170
subst 3978 3973 3971 4171 4168
+ 3980 3561
+ 3985 3569
= 4174 4002
= 3569 1
* 3581 17
* 3605 112
= 4178 1
* 112 3588
* 127 3592
= 4181 1
* 17 112
* 4183 3580
* 3651 1
* 112 3613
= 4185 4186
spec 3712 112 3713
spec 4187 3580 4188
* 495 3580
* 1882 3591
* 1 3591
= 4191 4192
= 3613 1874
spec 66 112 1867
spec 4194 17 4195
refl 4190
law 4197
subst 4193 495 4183 4196 4198
= 1 4191
* 1882 1
* 127 386
= 4201 4202
spec 3629 17 3630
spec 4203 3580 4204
subst 4200 4190 4180 4205 4198
subst 4182 4190 4184 4199 4206
subst 4182 4184 3582 4189 4207
* 112 3748
* 127 3749
= 4210 3613
refl 4209
law 4212
subst 4211 3748 3588 3787 4213
* 3605 1
* 127 3695
= 4215 4216
spec 3629 3580 3630
spec 4217 17 4218
subst 4179 4209 4180 4214 4219
subst 4179 4180 3582 4208 4220
= 3569 1582
= 3568 1
= 3568 1874
refl 3560
law 4225
subst 4224 1876 3580 3789 4226
subst 4223 3640 3581 3701 4227
refl 3561
law 4229
subst 4222 3560 3581 4228 4230
subst 4176 4177 3582 4221 4231
refl 4173
law 4233
subst 4175 3561 3582 4232 4234
+ 1 3569
= 3570 4236
= 3567 1
= 3567 3994
= 3566 1
* 3968 17
* 3983 112
= 4242 1
* 1021 17
* 17 4244
* 3982 112
* 112 4246
= 4247 386
= 4246 1
* 278 2657
* 255 2797
= 4251 3615
refl 4250
law 4253
subst 4252 2657 289 3781 4254
* 3982 1
* 255 3537
= 4256 4257
spec 3845 288 3846
spec 4258 17 4259
subst 4249 4250 4045 4255 4260
subst 4249 4045 3968 4074 4261
refl 4245
law 4263
subst 4248 4244 3968 4262 4264
* 3983 1
* 112 4256
= 4266 4267
spec 3712 1021 3713
spec 4268 17 4269
subst 4243 4245 3969 4265 4270
= 3566 1582
= 3565 1
= 3565 1582
spec 3689 278 3690
refl 3557
law 4276
subst 4274 3556 1021 4275 4277
subst 4273 4244 3968 4262 4278
refl 3558
law 4280
subst 4272 3557 3968 4279 4281
subst 4240 4241 3969 4271 4282
refl 3559
law 4284
subst 4239 3558 3969 4283 4285
subst 4238 4032 3980 4033 4286
refl 3562
law 4288
subst 4237 3559 3980 4287 4289
subst 3571 4173 3981 4235 4290
subst 3571 3981 3971 4016 4291
subst 3571 3971 3973 4172 4292
subst 3860 3863 1572 3967 4293
subst 3571 3574 3563 3858 4294
= 1 3570
subst 4296 3562 3971 4292 4289
+ 3969 3582
+ 278 4298
+ 3984 3606
+ 255 4300
= 4301 1
+ 255 3992
= 4303 4003
+ 262 8
+ 262 1
+ 5 4306
= 4305 4307
all 4308
spec 34 278 1867
spec 4309 3969 4310
spec 4304 3582 4311
subst 4302 3989 3971 4001 4312
= 3554 3994
* 288 1883
* 4315 17
= 3553 1
+ 3968 3581
* 4318 17
+ 3983 3605
* 4320 112
= 4321 1
+ 4241 4177
+ 4242 4178
= 4324 1
+ 3969 4177
+ 3984 4178
= 4327 3992
refl 4326
law 4329
subst 4328 4177 3582 4221 4330
+ 1 4178
= 4324 4332
refl 4323
law 4334
subst 4333 4241 3969 4271 4335
subst 4325 4326 4298 4331 4336
* 4320 1
+ 4266 4215
= 4338 4339
+ 4006 5
* 4341 1
* 4006 1
+ 4343 59
= 4342 4344
all 4345
spec 80 3968 1867
spec 4346 3581 4347
spec 4340 17 4348
subst 4322 4323 4298 4337 4349
= 3553 1582
= 3552 1
+ 4051 3651
* 288 4353
+ 4053 3653
* 884 4355
= 4356 1
* 288 4051
* 288 3651
+ 4358 4359
* 884 4053
* 884 3653
+ 4361 4362
= 4363 1
+ 3968 4359
+ 3983 4362
+ 3983 1
= 4366 4367
= 4362 1
* 112 1876
* 127 2109
= 4371 3613
refl 4370
law 4373
subst 4372 1876 3580 3789 4374
* 3646 127
* 3648 1
* 127 3537
= 4377 4378
spec 3629 288 3630
spec 4379 127 4380
* 2652 127
* 3686 278
= 4383 3663
refl 4382
law 4385
subst 4384 2652 3646 3691 4386
= 1 4383
* 3686 1
* 884 3613
= 4389 4390
spec 4151 112 4152
spec 4391 127 4392
subst 4388 4382 4359 4393 4386
subst 4369 4382 4376 4387 4394
subst 4369 4376 4370 4381 4395
subst 4369 4370 3581 4375 4396
refl 4365
law 4398
subst 4368 4359 3581 4397 4399
+ 1 4362
= 4363 4401
= 4361 1
* 17 3556
* 112 3564
= 4405 386
refl 4404
law 4407
subst 4406 3556 1021 4275 4408
* 289 278
spec 4135 278 4136
* 2657 278
* 2797 255
= 4413 1332
refl 4412
law 4415
subst 4414 2657 289 3781 4416
= 1 4413
spec 4147 278 4153
subst 4418 4412 4358 4419 4416
subst 4403 4412 4410 4417 4420
subst 4403 4410 4404 4411 4421
subst 4403 4404 3968 4409 4422
refl 4360
law 4424
subst 4402 4358 3968 4423 4425
subst 4364 4365 4318 4400 4426
+ 4053 1
* 884 4428
+ 4361 3537
= 4429 4430
* 891 8
* 891 1
+ 892 4433
= 4432 4434
all 4435
spec 74 288 1867
spec 4436 4051 4437
spec 4431 3651 4438
subst 4357 4360 4318 4427 4439
= 3552 3537
= 2114 1
+ 4051 1882
+ 4053 2113
= 4444 4428
refl 4443
law 4446
subst 4445 1882 3651 3666 4447
+ 1 2113
= 2114 4449
refl 1883
law 4451
subst 4450 1881 4051 4062 4452
subst 4442 4443 4353 4448 4453
refl 4315
law 4455
subst 4441 1883 4353 4454 4456
subst 4352 4354 4318 4440 4457
refl 4316
law 4459
subst 4351 4315 4318 4458 4460
subst 4317 4319 4298 4350 4461
+ 278 4316
refl 4463
law 4464
subst 4314 4316 4298 4462 4465
subst 3555 4299 3971 4313 4466
subst 3555 3971 3562 4297 4467
subst 3555 3562 3563 4295 4468
subst 3541 1883 1 3551 4469
subst 1875 1878 5 3536 4470
mp 1844 1867 4471
+ 278 1582
= 4473 3708
* 2111 112
+ 278 4475
= 4476 3613
= 4476 1
* 1553 17
+ 127 4479
* 1877 17
+ 4480 4481
* 112 1883
* 2108 112
+ 278 4484
* 2110 112
+ 4485 4486
= 4487 1
* 1881 112
* 127 1572
+ 4489 4490
* 1548 127
* 278 3575
+ 4492 4493
= 4494 1
* 17 3583
* 112 3651
+ 4496 4497
* 127 2114
= 1 4499
= 4499 1
* 112 4353
* 127 4355
= 4503 1
* 112 4051
+ 4505 4497
* 127 4053
* 127 3653
+ 4507 4508
+ 1 4508
= 4509 4510
= 4507 1
* 4183 278
spec 4187 278 4188
* 495 278
* 1882 255
= 4516 1332
refl 4515
law 4518
subst 4517 495 4183 4196 4519
= 1 4516
spec 4203 278 4204
subst 4521 4515 4505 4522 4519
subst 4512 4515 4513 4520 4523
subst 4512 4513 4496 4514 4524
refl 4506
law 4526
subst 4511 4505 4496 4525 4527
* 127 4428
+ 4507 3613
= 4529 4530
* 278 8
+ 3625 1329
= 4532 4533
all 4534
spec 74 112 1867
spec 4535 4051 4536
spec 4531 3651 4537
subst 4504 4506 4498 4528 4538
= 4499 3613
refl 4483
law 4541
subst 4540 1883 4353 4454 4542
subst 4501 4502 4498 4539 4543
subst 4500 4483 4498 4544 4542
+ 4496 4490
* 112 3593
+ 4547 4493
+ 4547 1
= 4548 4549
= 4493 1
* 112 1882
* 127 2113
= 4553 3613
refl 4552
law 4555
subst 4554 1882 3651 3666 4556
* 3651 112
spec 3656 112 3657
* 1882 112
* 2113 127
= 4561 1874
refl 4560
law 4563
subst 4562 1882 3651 3666 4564
= 1 4561
spec 3673 112 3680
subst 4566 4560 4490 4567 4564
subst 4551 4560 4558 4565 4568
subst 4551 4558 4552 4559 4569
subst 4551 4552 4497 4557 4570
refl 4546
law 4572
subst 4550 4490 4497 4571 4573
+ 1 4493
= 4494 4575
= 4492 1
* 4051 112
* 4053 127
= 4579 1
* 17 1553
* 112 2108
= 4582 386
refl 4581
law 4584
subst 4583 1553 3583 3618 4585
spec 4056 112 4057
subst 4580 4581 4496 4586 4587
= 4492 1874
refl 4489
law 4590
subst 4589 1881 4051 4062 4591
subst 4577 4578 4496 4588 4592
refl 4491
law 4594
subst 4576 4489 4496 4593 4595
subst 4495 4546 4498 4574 4596
subst 4495 4498 4483 4545 4597
+ 4492 1329
= 4487 4599
* 17 3588
+ 4496 127
+ 4601 4602
* 127 3863
+ 4489 4604
* 278 3975
+ 4492 4606
= 1 4607
= 4607 1
+ 4601 127
+ 4496 4610
* 112 3592
+ 4612 1
+ 4547 4613
+ 4612 4549
= 4614 4615
* 278 262
* 127 4617
+ 4618 8
+ 4618 1
+ 5 4620
= 4619 4621
all 4622
spec 34 4496 1867
spec 4623 4601 4624
spec 4616 127 4625
+ 4496 4604
+ 4547 4606
= 4628 4549
= 4606 1
* 127 4026
* 278 4029
= 4632 1
+ 127 4601
+ 278 1
+ 1 278
= 4635 4636
spec 15 127 1867
spec 4637 4601 4638
* 127 51
* 127 4025
+ 4640 4641
* 278 4028
+ 4034 4643
= 4644 1
+ 127 4641
+ 278 4643
= 4647 4635
= 4643 1
* 17 3751
* 112 3753
= 4651 386
refl 4650
law 4653
subst 4652 3751 3588 3777 4654
* 3755 289
spec 3759 289 3760
* 146 289
* 1553 3752
= 4659 4082
refl 4658
law 4661
subst 4660 146 3755 3765 4662
= 1 4659
spec 3772 289 3773
subst 4664 4658 4641 4665 4662
subst 4649 4658 4656 4663 4666
subst 4649 4656 4650 4657 4667
subst 4649 4650 4601 4655 4668
refl 4646
law 4670
subst 4648 4641 4601 4669 4671
+ 1 4643
= 4644 4673
spec 53 127 1867
refl 4642
law 4676
subst 4674 4640 127 4675 4677
subst 4645 4646 4634 4672 4678
* 278 233
+ 4034 1329
= 4680 4681
* 255 8
+ 3674 3615
= 4683 4684
all 4685
spec 74 127 1867
spec 4686 51 4687
spec 4682 4025 4688
subst 4633 4642 4634 4679 4689
subst 4633 4634 4610 4639 4690
= 4606 1329
refl 4604
law 4693
subst 4692 3863 4026 4162 4694
subst 4630 4631 4610 4691 4695
refl 4627
law 4697
subst 4629 4604 4610 4696 4698
+ 1 4606
= 4607 4700
refl 4605
law 4702
subst 4701 4489 4496 4593 4703
subst 4609 4627 4611 4699 4704
subst 4609 4611 4603 4626 4705
subst 4608 4605 4603 4706 4703
+ 4602 4601
+ 4547 278
+ 4709 4612
= 4710 1
+ 4496 4634
+ 278 4612
+ 4547 4713
= 4714 4549
refl 4712
law 4716
subst 4715 4634 4610 4639 4717
+ 4709 1
+ 4547 4635
= 4719 4720
+ 4618 5
+ 4722 1
= 4723 4619
all 4724
spec 23 4496 1867
spec 4725 127 4726
spec 4721 4601 4727
subst 4711 4712 4611 4718 4728
subst 4711 4611 4603 4626 4729
+ 4602 4481
+ 4709 4486
= 4732 4719
= 4486 1
* 3588 17
* 3592 112
= 4736 1
* 17 3748
* 112 3749
= 4739 386
refl 4738
law 4741
subst 4740 3748 3588 3787 4742
spec 3707 17 3714
subst 4737 4738 4601 4743 4744
= 4486 1582
refl 4481
law 4747
subst 4746 1877 3588 3793 4748
subst 4734 4735 4601 4745 4749
refl 4731
law 4751
subst 4733 4481 4601 4750 4752
+ 1 4486
= 4487 4754
= 4485 1
+ 127 4496
spec 4637 4496 4638
= 4485 4635
= 4484 1
* 3583 17
* 3593 112
= 4762 1
* 112 1881
* 127 1548
= 4765 3613
refl 4764
law 4767
subst 4766 1881 4051 4062 4768
spec 3624 17 3631
subst 4763 4764 4505 4769 4770
subst 4763 4505 4496 4525 4771
= 4484 1582
refl 4479
law 4774
subst 4773 1553 3583 3618 4775
subst 4760 4761 4496 4772 4776
refl 4480
law 4778
subst 4759 4479 4496 4777 4779
subst 4756 4757 4602 4758 4780
refl 4482
law 4782
subst 4755 4480 4602 4781 4783
subst 4488 4731 4708 4753 4784
subst 4488 4708 4603 4730 4785
subst 4488 4603 4605 4707 4786
subst 4600 3863 1572 3967 4787
subst 4488 4491 4483 4598 4788
= 1 4487
subst 4790 4482 4603 4786 4783
+ 4601 4496
+ 127 4792
+ 4612 4547
+ 278 4794
= 4795 1
+ 4601 4757
+ 278 4547
+ 4612 4798
= 4799 4613
refl 4797
law 4801
subst 4800 4757 4602 4758 4802
+ 278 4613
+ 4612 4635
= 4804 4805
+ 255 8
+ 5 3994
= 4807 4808
all 4809
spec 34 127 1867
spec 4810 4601 4811
spec 4806 4496 4812
subst 4796 4797 4603 4803 4813
= 4476 4635
* 1878 17
= 4475 1
* 3589 17
* 3594 112
= 4819 1
+ 4735 4761
+ 4736 4762
= 4822 1
+ 4601 4761
+ 4612 4762
= 4825 4613
refl 4824
law 4827
subst 4826 4761 4496 4772 4828
+ 1 4762
= 4822 4830
refl 4821
law 4832
subst 4831 4735 4601 4745 4833
subst 4823 4824 4792 4829 4834
spec 3723 17 3733
subst 4820 4821 4792 4835 4836
= 4475 1582
refl 4816
law 4839
subst 4838 1878 3589 3803 4840
subst 4817 4818 4792 4837 4841
+ 127 4816
refl 4843
law 4844
subst 4815 4816 4792 4842 4845
subst 4478 4793 4603 4814 4846
subst 4478 4603 4482 4791 4847
subst 4478 4482 4483 4789 4848
subst 4477 1883 1 3551 4849
subst 4474 1878 5 3536 4850
mp 1847 4472 4851
intro 4852
intro 4853
intro 4854
intro 4855
intro 4856
intro 4857
gen 4858
gen 4859
gen 4860
gen 4861
gen 4862
gen 4863
gen 4864
gen 4865
gen 4866
gen 4867
gen 4868
mp 1866 1871 4869
intro 4870
imp 1224 1598
all 4872
all 4873
imp 1601 4874
all 4875
imp 1168 1578
all 4877
all 4878
ind 1601
* 112 486
+ 4881 51
= 1575 4882
imp 254 928
all 4884
all 4885
all 4886
= 1367 219
imp 4888 89
all 4889
imp 4890 89
+ 224 262
= 127 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 1145
imp 4900 89
imp 4901 89
imp 4887 4902
imp 4903 89
imp 4904 89
imp 248 4905
imp 4906 89
imp 4907 89
imp 232 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
= 17 51
imp 4923 192
imp 4924 89
imp 4922 4925
* 17 1231
* 889 5
+ 4927 4928
s 4929
+ 4930 1
= 4931 297
imp 4932 89
all 4933
imp 4934 89
+ 302 4929
= 262 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
* 5 1231
+ 17 4944
s 4945
+ 4946 1
= 4947 316
imp 4948 89
all 4949
imp 4950 89
+ 321 4945
= 278 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4959 89
imp 4943 4960
imp 4961 89
imp 287 4962
imp 271 4963
imp 254 4964
all 4965
all 4966
all 4967
imp 4968 1148
imp 4969 89
imp 4970 89
imp 248 4971
imp 4972 89
imp 4973 89
imp 232 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 1171
all 4989
+ 1230 1080
s 4991
+ 4992 1
= 4993 297
imp 4994 89
all 4995
imp 4996 89
+ 302 4991
= 262 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4997 5003
imp 5004 89
imp 5005 1264
imp 5006 89
imp 287 5007
imp 271 5008
imp 254 5009
all 5010
all 5011
all 5012
imp 5013 1148
imp 5014 89
imp 5015 89
imp 248 5016
imp 5017 89
imp 5018 89
imp 232 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 1171
all 5034
all 5035
spec 1175 112 1867
spec 5036 17 5037
spec 4990 5 5038
spec 4926 1 5039
mp 1168 5040 1867
mp 1169 1867 1867
intro 5042
intro 5043
mp 1170 5041 5044
intro 5045
dne 5046
subst 1879 5 51 5047 3535
* 51 51
= 5049 1597
mp 191 1867 1867
intro 5051
intro 5052
mp 1170 5041 5053
intro 5054
dne 5055
subst 3542 1 0 5056 3550
= 5049 1
* 0 0
* 17 5059
+ 5060 51
* 112 5059
+ 5062 51
= 1 5063
= 5063 1
+ 0 51
spec 3 51 1867
= 5063 1594
= 5062 1
* 17 0
mul0 17
law 5071
= 5062 386
mul0 0
law 5074
refl 5060
law 5076
subst 5073 5059 0 5075 5077
subst 5069 5070 0 5072 5078
refl 5061
law 5080
subst 5068 5060 0 5079 5081
subst 5065 5066 51 5067 5082
subst 5064 5061 51 5083 5081
spec 56 51 1867
subst 5058 51 5061 5084 5085
subst 5050 0 1 5057 5086
subst 4883 51 5 5048 5087
intro 5088
gen 5089
gen 5090
mp 4879 4880 5091
= 250 1659
imp 5093 89
all 5094
imp 5095 89
imp 5096 4964
all 5097
all 5098
all 5099
s 1353
* 5101 112
s 5102
= 1367 5103
imp 5104 89
all 5105
imp 5106 89
* 1 5103
+ 5108 262
= 127 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5107 5114
imp 5115 89
* 5101 5
s 5117
= 951 5118
imp 5119 89
all 5120
imp 5121 89
* 1 5118
+ 5123 278
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5122 5129
imp 5130 89
imp 5131 89
imp 5116 5132
imp 5133 89
imp 5134 89
imp 5100 5135
imp 5136 89
imp 5137 89
imp 248 5138
imp 5139 89
imp 5140 89
imp 232 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
= 250 1231
imp 5156 89
all 5157
imp 5158 89
* 17 1482
* 1229 5
+ 5160 5161
s 5162
+ 5163 1
= 5164 297
imp 5165 89
all 5166
imp 5167 89
+ 302 5162
= 262 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5168 5174
imp 5175 89
* 5 1482
+ 17 5177
s 5178
+ 5179 1
= 5180 316
imp 5181 89
all 5182
imp 5183 89
+ 321 5178
= 278 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
imp 5192 89
imp 5176 5193
imp 5194 89
imp 287 5195
imp 271 5196
imp 5159 5197
all 5198
all 5199
all 5200
* 991 112
s 5202
= 934 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 255
= 127 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
* 991 5
s 5217
= 951 5218
imp 5219 89
all 5220
imp 5221 89
* 1 5218
+ 5223 278
= 17 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5222 5229
imp 5230 89
imp 5231 89
imp 5216 5232
imp 5233 89
imp 5234 89
imp 5201 5235
imp 5236 89
imp 5237 89
imp 248 5238
imp 5239 89
imp 5240 89
imp 232 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
* 5 262
+ 5256 3615
= 127 5257
* 1 262
+ 5 5259
= 17 5260
imp 5261 89
imp 5258 5262
imp 5263 89
imp 5264 89
imp 5255 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5155 5273
= 250 1723
imp 5275 89
all 5276
imp 5277 89
imp 5278 1268
all 5279
all 5280
all 5281
s 1273
* 5283 112
s 5284
= 934 5285
imp 5286 89
all 5287
imp 5288 89
* 1 5285
+ 5290 255
= 127 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5289 5296
imp 5297 89
* 5283 5
s 5299
= 951 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 278
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
imp 5313 89
imp 5298 5314
imp 5315 89
imp 5316 89
imp 5282 5317
imp 5318 89
imp 5319 89
imp 248 5320
imp 5321 89
imp 5322 89
imp 232 5323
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
* 17 1420
* 1482 5
+ 5338 5339
s 5340
+ 5341 1
= 5342 297
imp 5343 89
all 5344
imp 5345 89
+ 302 5340
= 262 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5346 5352
imp 5353 89
* 5 1420
+ 17 5355
s 5356
+ 5357 1
= 5358 316
imp 5359 89
all 5360
imp 5361 89
+ 321 5356
= 278 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 89
imp 5354 5371
imp 5372 89
imp 287 5373
imp 271 5374
imp 1614 5375
all 5376
all 5377
all 5378
= 934 1661
imp 5380 89
all 5381
imp 5382 89
+ 1666 255
= 127 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
= 951 1677
imp 5392 89
all 5393
imp 5394 89
+ 1682 278
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 89
imp 5391 5404
imp 5405 89
imp 5406 89
imp 5379 5407
imp 5408 89
imp 5409 89
imp 248 5410
imp 5411 89
imp 5412 89
imp 232 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
* 5 290
+ 5428 4107
= 112 5429
* 1 290
+ 5 5431
= 17 5432
imp 5433 89
imp 5430 5434
imp 5435 89
imp 5436 89
imp 5427 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5337 5445
all 5446
imp 995 5197
all 5448
all 5449
all 5450
imp 5451 1204
imp 5452 89
imp 5453 89
imp 248 5454
imp 5455 89
imp 5456 89
imp 232 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 1461 1307
imp 5472 89
imp 5473 89
imp 248 5474
imp 5475 89
imp 5476 89
imp 232 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
* 290 1
+ 311 5492
= 112 5493
* 1 288
+ 5 5495
= 17 5496
imp 5497 89
imp 5494 5498
imp 5499 89
imp 5500 89
imp 5491 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5471 5509
all 5510
all 5511
+ 5338 892
s 5513
+ 5514 1
= 5515 297
imp 5516 89
all 5517
imp 5518 89
+ 302 5513
= 262 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5519 5525
imp 5526 89
imp 5527 5371
imp 5528 89
imp 287 5529
imp 271 5530
imp 995 5531
all 5532
all 5533
all 5534
imp 5535 1204
imp 5536 89
imp 5537 89
imp 248 5538
imp 5539 89
imp 5540 89
imp 232 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
+ 1616 1232
s 5556
+ 5557 1
= 5558 297
imp 5559 89
all 5560
imp 5561 89
+ 302 5556
= 262 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 1649
imp 5571 89
imp 287 5572
imp 271 5573
imp 1228 5574
all 5575
all 5576
all 5577
imp 5578 1307
imp 5579 89
imp 5580 89
imp 248 5581
imp 5582 89
imp 5583 89
imp 232 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
* 5 884
+ 5599 1329
= 112 5600
+ 5 3661
= 17 5602
imp 5603 89
imp 5601 5604
imp 5605 89
imp 5606 89
imp 5598 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5555 5615
all 5616
all 5617
all 5618
spec 1351 127 1867
spec 5619 112 5620
spec 5512 17 5621
spec 5447 5 5622
spec 5274 1 5623
mp 1224 5624 1867
* 127 486
+ 5626 51
= 3861 5627
* 278 3861
+ 5629 51
= 1572 5630
* 255 1572
+ 5632 51
= 1575 5633
= 1 127
refl 112
law 5636
subst 5635 112 1330 1867 5637
* 17 262
+ 5639 3674
* 5640 5640
* 255 1575
+ 5642 51
= 5641 5643
= 1 112
refl 17
law 5646
subst 5645 17 1333 1867 5647
* 278 1575
+ 5649 51
= 486 5650
* 255 255
+ 278 51
= 5652 5653
* 262 262
+ 255 51
= 5655 5656
= 3861 5643
+ 5639 3615
* 5659 5659
+ 17 5259
* 5661 5661
* 255 5662
+ 5663 51
= 5660 5664
imp 5658 5665
imp 5657 5666
* 290 290
+ 262 51
= 5668 5669
* 262 1575
+ 5671 51
= 486 5672
* 5429 5429
* 5432 5432
* 262 5675
+ 5676 51
= 5674 5677
imp 5673 5678
imp 5670 5679
all 5680
* 288 288
= 5682 1573
+ 311 70
* 5684 5684
* 5496 5496
* 17 5686
+ 5687 51
= 5685 5688
imp 1578 5689
imp 5683 5690
all 5691
all 5692
spec 1592 255 1867
spec 5693 278 5694
spec 5681 5 5695
spec 5667 1 5696
mp 5654 5697 1867
= 1367 5203
imp 5699 89
all 5700
imp 5701 89
+ 5208 262
= 127 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5702 5708
imp 5709 89
imp 5710 5232
imp 5711 89
imp 5712 89
imp 5201 5713
imp 5714 89
imp 5715 89
imp 248 5716
imp 5717 89
imp 5718 89
imp 232 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 5658
imp 5427 5673
all 5735
spec 5736 5 1867
spec 5734 1 5737
mp 1327 5738 1867
mp 5651 5698 5739
subst 5644 1333 17 5648 5740
subst 5634 1330 112 5638 5741
intro 5742
mp 1334 1867 1867
intro 5744
intro 5745
mp 1336 1867 5746
intro 5747
dne 5748
mp 1334 5743 5749
intro 5750
mp 1331 1867 1867
intro 5752
intro 5753
mp 1336 1867 5754
intro 5755
dne 5756
mp 1331 5751 5757
intro 5758
mp 1337 1867 1867
intro 5760
intro 5761
mp 1339 1867 5762
intro 5763
dne 5764
mp 1337 5759 5765
intro 5766
mp 1327 1867 1867
intro 5768
intro 5769
mp 1339 1867 5770
intro 5771
dne 5772
mp 1327 5767 5773
intro 5774
mp 1340 5775 1867
mp 5631 1867 5776
intro 5777
gen 5778
mp 1342 1867 5779
intro 5780
dne 5781
mp 5628 1867 5782
intro 5783
gen 5784
mp 1345 5625 5785
intro 5786
dne 5787
intro 5788
gen 5789
gen 5790
intro 5791
gen 5792
mp 4876 5092 5793
intro 5794
gen 5795
gen 5796
mp 1605 4871 5797
intro 5798
+ 3755 148
* 5800 5800
= 5801 1
* 1572 486
* 495 5
* 5804 1
* 216 5805
+ 5803 5806
* 3861 1575
+ 5807 5808
* 3575 3861
* 1882 17
* 5811 5
* 216 5812
+ 5810 5813
+ 5814 5803
= 5815 1
* 17 486
+ 5817 5806
* 17 1572
* 5819 1575
+ 5818 5820
+ 5821 51
* 112 3861
+ 5823 5813
* 112 3575
* 5825 486
+ 5824 5826
+ 5827 51
= 5828 1
* 1 5819
* 1 5830
* 5 4183
* 1 5832
* 5 1845
+ 5833 5834
+ 5833 5835
+ 5831 5836
+ 51 5837
* 5 127
+ 17 5839
* 5840 5840
* 112 5841
+ 5842 51
= 1 5843
= 5843 1
+ 5837 51
* 5 5825
* 5 5847
* 17 3651
* 5 5849
* 17 4183
+ 5850 5851
+ 5850 5852
+ 5848 5853
+ 5854 51
= 5855 1
+ 51 5836
+ 5831 5857
+ 5848 233
+ 5848 1
+ 51 5860
= 5859 5861
* 278 278
* 127 5863
* 17 5864
* 17 5865
+ 5866 8
+ 5866 1
+ 5 5868
= 5867 5869
all 5870
spec 34 5831 1867
spec 5871 51 5872
spec 5862 5836 5873
+ 5836 51
+ 5831 5875
+ 5853 51
+ 5848 5877
= 5878 5860
= 5877 1
+ 51 5835
+ 5833 5881
+ 5850 233
+ 5850 1
+ 51 5884
= 5883 5885
* 112 3653
* 17 5887
+ 5888 8
+ 5888 1
+ 5 5890
= 5889 5891
all 5892
spec 34 5833 1867
spec 5893 51 5894
spec 5886 5835 5895
+ 5835 51
+ 5833 5897
+ 5852 51
+ 5850 5899
= 5900 5884
= 5899 1
+ 51 5834
+ 5833 5903
spec 5886 5834 5895
+ 5834 51
+ 5833 5906
+ 5851 51
+ 5850 5908
= 5909 5884
+ 5851 1
+ 1 5851
= 5911 5912
spec 15 5834 1867
spec 5913 51 5914
refl 5907
law 5916
subst 5910 5906 5903 5915 5917
+ 5852 1
+ 5850 5911
= 5919 5920
+ 5888 5
+ 5922 1
= 5923 5889
all 5924
spec 23 5833 1867
spec 5925 5834 5926
spec 5921 51 5927
subst 5902 5907 5904 5918 5928
subst 5902 5904 5881 5905 5929
refl 5898
law 5931
subst 5901 5897 5881 5930 5932
+ 5853 1
+ 5850 5919
= 5934 5935
spec 5925 5835 5926
spec 5936 51 5937
subst 5880 5898 5882 5933 5938
subst 5880 5882 5857 5896 5939
refl 5876
law 5941
subst 5879 5875 5857 5940 5942
+ 5854 1
+ 5848 5934
= 5944 5945
+ 5866 5
+ 5947 1
= 5948 5867
all 5949
spec 23 5831 1867
spec 5950 5836 5951
spec 5946 51 5952
subst 5856 5876 5858 5943 5953
subst 5856 5858 5838 5874 5954
= 5843 1594
= 5842 1
* 1 1572
* 1 5958
* 1 1579
+ 5960 486
+ 5960 5961
+ 5959 5962
* 17 5963
* 5 3575
* 5 5965
* 5 3755
+ 5967 3861
+ 5967 5968
+ 5966 5969
* 112 5970
= 5971 1
* 17 5959
* 17 5962
+ 5973 5974
* 112 5966
* 112 5969
+ 5976 5977
= 5978 1
+ 5831 5974
+ 5848 5977
= 5981 5860
= 5977 1
* 17 5960
* 17 5961
+ 5984 5985
* 112 5967
* 112 5968
+ 5987 5988
= 5989 1
+ 5833 5985
+ 5850 5988
= 5992 5884
= 5988 1
+ 5984 5817
+ 5987 5823
= 5996 1
+ 5833 5817
+ 5850 5823
= 5999 5884
= 5823 1
* 5 69
* 17 495
= 6003 70
= 386 1582
spec 66 17 1867
spec 6005 5 6006
refl 6002
law 6008
subst 6004 69 1845 6007 6009
* 1845 5
* 4183 1
* 17 386
= 6012 6013
* 148 1
* 112 59
= 6015 6016
all 6017
spec 86 5 1867
spec 6018 17 6019
spec 6014 5 6020
* 69 5
* 495 17
* 1 17
= 6023 6024
refl 6022
law 6026
subst 6025 69 1845 6007 6027
= 1 6023
* 495 1
* 112 70
= 6030 6031
spec 3712 5 3713
spec 6032 5 6033
subst 6029 6022 5817 6034 6027
subst 6001 6022 6011 6028 6035
subst 6001 6011 6002 6021 6036
subst 6001 6002 5834 6010 6037
refl 5998
law 6039
subst 6000 5817 5834 6038 6040
+ 1 5823
= 5996 6042
= 5987 1
* 17 1579
* 1 6045
* 112 3755
* 5 6047
= 6048 59
= 6047 1
* 1845 112
spec 6014 112 6020
* 69 112
* 495 127
= 6054 1874
refl 6053
law 6056
subst 6055 69 1845 6007 6057
= 1 6054
spec 6032 112 6033
subst 6059 6053 6045 6060 6057
subst 6050 6053 6051 6058 6061
subst 6050 6051 5832 6052 6062
refl 6046
law 6064
subst 6049 6045 5832 6063 6065
* 6024 1579
* 1579 1
* 5 386
= 6068 6069
spec 86 1 1867
spec 85 17 6071
spec 6070 1579 6072
* 70 1579
* 148 3755
* 1 3755
= 6075 6076
spec 6005 1 6006
refl 6074
law 6079
subst 6077 70 6024 6078 6080
= 1 6075
spec 3712 1 3713
spec 6017 1579 6083
subst 6082 6074 5984 6084 6080
subst 6044 6074 6067 6081 6085
subst 6044 6067 6046 6073 6086
subst 6044 6046 5833 6066 6087
refl 5995
law 6089
subst 6043 5984 5833 6088 6090
subst 5997 5998 5835 6041 6091
+ 5967 1
* 112 6093
+ 5987 386
= 6094 6095
* 127 8
+ 3708 3613
= 6097 6098
all 6099
spec 74 17 1867
spec 6100 5960 6101
spec 6096 486 6102
subst 5994 5995 5835 6092 6103
refl 5991
law 6105
subst 5993 5985 5835 6104 6106
+ 1 5988
= 5989 6108
refl 5986
law 6110
subst 6109 5984 5833 6088 6111
subst 5990 5991 5836 6107 6112
spec 6096 5961 6102
subst 5983 5986 5836 6113 6114
refl 5980
law 6116
subst 5982 5974 5836 6115 6117
+ 1 5977
= 5978 6119
= 5976 1
* 17 5958
* 1 6122
* 112 5965
* 5 6124
= 6125 59
= 6124 1
* 6024 1572
spec 6070 1572 6072
* 70 1572
* 148 3575
* 1 3575
= 6131 6132
refl 6130
law 6134
subst 6133 70 6024 6078 6135
= 1 6131
spec 6017 1572 6083
subst 6137 6130 6122 6138 6135
subst 6127 6130 6128 6136 6139
subst 6127 6128 5830 6129 6140
refl 6123
law 6142
subst 6126 6122 5830 6141 6143
* 6024 5958
spec 6070 5958 6072
* 70 5958
* 148 5965
* 1 5965
= 6148 6149
refl 6147
law 6151
subst 6150 70 6024 6078 6152
= 1 6148
spec 6017 5958 6083
subst 6154 6147 5973 6155 6152
subst 6121 6147 6145 6153 6156
subst 6121 6145 6123 6146 6157
subst 6121 6123 5831 6144 6158
refl 5975
law 6160
subst 6120 5973 5831 6159 6161
subst 5979 5980 5837 6118 6162
+ 5966 1
* 112 6164
+ 5976 386
= 6165 6166
spec 6100 5959 6101
spec 6167 5962 6168
subst 5972 5975 5837 6163 6169
= 5842 386
= 5841 1
+ 1582 5
* 6173 6173
+ 5839 17
* 6175 6175
= 6176 1
+ 5959 5960
+ 6178 5961
+ 5966 5967
+ 6180 1
+ 5966 6093
= 6181 6182
* 17 5863
* 17 6184
+ 6185 5
+ 6186 1
+ 6185 8
= 6187 6188
all 6189
spec 23 5959 1867
spec 6190 5960 6191
spec 6183 5961 6192
* 1582 6173
* 5 6173
+ 6194 6195
* 5839 6175
* 17 6175
+ 6197 6198
= 6199 1
+ 6178 6195
+ 6180 6198
= 6202 6181
= 6198 1
* 5 1582
+ 6205 486
* 17 5839
+ 6207 3861
+ 1 3861
= 6208 6209
= 6207 1
* 64 112
* 1845 1
* 5 70
= 6213 6214
spec 85 5 6071
spec 6215 112 6216
* 59 112
* 69 127
= 6219 1874
= 70 6024
spec 66 5 1867
spec 6221 1 6222
refl 6218
law 6224
subst 6220 59 64 6223 6225
= 1 6219
spec 6018 1 6019
spec 84 112 6228
subst 6227 6218 6205 6229 6225
subst 6211 6218 6212 6226 6230
subst 6211 6212 5960 6217 6231
refl 6206
law 6233
subst 6210 6205 5960 6232 6234
+ 5839 1
* 17 6236
+ 6207 70
= 6237 6238
* 112 8
+ 148 386
= 6240 6241
all 6242
spec 74 5 1867
spec 6243 1582 6244
spec 6239 5 6245
subst 6204 6206 5961 6235 6246
refl 6201
law 6248
subst 6203 6195 5961 6247 6249
+ 1 6198
= 6199 6251
= 6197 1
* 1582 1582
* 1582 5
+ 6254 6255
* 5839 5839
* 5839 17
+ 6257 6258
= 6259 1
+ 5959 6255
+ 5966 6258
= 6262 6164
= 6258 1
* 1 148
* 5 146
= 6266 59
spec 4194 5 4195
refl 6265
law 6269
subst 6267 148 1579 6268 6270
* 5839 1
* 5 3613
= 6272 6273
spec 85 112 6071
spec 6274 5 6275
subst 6264 6265 5960 6271 6276
refl 6261
law 6278
subst 6263 6255 5960 6277 6279
+ 1 6258
= 6259 6281
= 6257 1
* 112 1582
* 1 6284
* 127 5839
* 5 6286
= 6287 59
= 6286 1
* 1582 112
spec 6274 112 6275
* 386 112
* 3708 127
= 6293 1874
spec 4194 1 4195
refl 6292
law 6296
subst 6294 386 1582 6295 6297
= 1 6293
spec 3629 1 3630
spec 3711 112 6300
subst 6299 6292 6284 6301 6297
subst 6289 6292 6290 6298 6302
subst 6289 6290 5958 6291 6303
refl 6285
law 6305
subst 6288 6284 5958 6304 6306
spec 6274 1582 6275
subst 6283 6285 5959 6307 6308
refl 6256
law 6310
subst 6282 6254 5959 6309 6311
subst 6260 6261 6178 6280 6312
* 5839 6236
+ 6257 6272
= 6314 6315
* 4051 8
* 4051 5
* 4051 1
+ 6318 6319
= 6317 6320
all 6321
spec 74 1582 1867
spec 6322 1582 6323
spec 6316 5 6324
subst 6253 6256 6178 6313 6325
refl 6196
law 6327
subst 6252 6194 6178 6326 6328
subst 6200 6201 6179 6250 6329
* 6175 1
+ 6272 70
= 6331 6332
+ 4051 5
* 6334 1
+ 6319 59
= 6335 6336
all 6337
spec 80 1582 1867
spec 6338 5 6339
spec 6333 6173 6340
subst 6177 6196 6179 6330 6341
subst 6177 6179 5963 6193 6342
* 6173 1583
* 6175 5840
= 6345 6331
= 25 42
spec 15 5 1867
spec 6347 1582 6348
refl 6344
law 6350
subst 6346 1583 6173 6349 6351
* 1 5840
= 5841 6353
refl 1584
law 6355
subst 6354 1583 6173 6349 6356
subst 6172 6344 6174 6352 6357
subst 6172 6174 5963 6343 6358
refl 1585
law 6360
subst 6171 1584 5963 6359 6361
subst 5957 5964 5837 6170 6362
refl 1586
law 6364
subst 5956 1585 5837 6363 6365
subst 5845 5846 5838 5955 6366
subst 5844 1586 5838 6367 6365
= 5828 1594
= 5827 1
+ 5836 5831
+ 5853 5848
= 6372 1
+ 5831 5835
+ 5833 6374
+ 5850 5860
+ 5848 5884
= 6376 6377
spec 5893 5831 5894
spec 6378 5835 6379
+ 5835 5831
+ 5833 6381
+ 5852 5848
+ 5850 6383
= 6384 5884
= 6383 1
+ 5831 5834
+ 5833 6387
spec 6378 5834 6379
+ 5834 5831
+ 5833 6390
+ 5851 5848
+ 5850 6392
= 6393 5884
spec 5913 5831 5914
refl 6391
law 6396
subst 6394 6390 6387 6395 6397
spec 5921 5831 5927
subst 6386 6391 6388 6398 6399
subst 6386 6388 6374 6389 6400
refl 6382
law 6402
subst 6385 6381 6374 6401 6403
spec 5936 5831 5937
subst 6373 6382 6375 6404 6405
subst 6373 6375 5837 6380 6406
+ 5836 5820
+ 5853 5826
= 6409 5934
= 5826 1
* 1572 1575
* 17 6412
* 3575 486
* 112 6414
= 6415 386
= 6414 1
* 1 1582
* 112 6418
* 5 5839
* 127 6420
= 6421 1
* 386 1582
* 3708 5839
* 1 5839
= 6424 6425
refl 6423
law 6427
subst 6426 386 1582 6295 6428
= 1 6424
spec 3711 1582 6300
subst 6430 6423 6419 6431 6428
subst 6422 6423 6254 6429 6432
subst 6422 6254 6285 6308 6433
subst 6422 6285 5959 6307 6434
* 112 1596
* 127 5626
= 6437 3613
= 5626 1
* 1 386
* 5 3708
= 6441 59
refl 6440
law 6443
subst 6442 386 1582 6295 6444
* 1582 1
spec 6274 1 6275
* 386 1
* 3708 5
= 6449 64
refl 6448
law 6451
subst 6450 386 1582 6295 6452
= 1 6449
spec 3711 1 6300
subst 6454 6448 1596 6455 6452
subst 6439 6448 6446 6453 6456
subst 6439 6446 6440 6447 6457
subst 6439 6440 6418 6445 6458
refl 6436
law 6460
subst 6438 1596 6418 6459 6461
* 3575 1
* 127 3613
= 6463 6464
spec 3629 112 3630
spec 6465 1575 6466
subst 6417 6436 6419 6462 6467
subst 6417 6419 5959 6435 6468
refl 6413
law 6470
subst 6416 6412 5959 6469 6471
* 5825 1
* 112 6463
= 6473 6474
spec 3712 1572 3713
spec 6475 1575 6476
subst 6411 6413 5973 6472 6477
subst 6411 5973 5831 6159 6478
refl 6408
law 6480
subst 6410 5820 5831 6479 6481
+ 1 5826
= 5827 6483
= 5824 1
+ 5833 5833
+ 5834 6486
+ 5850 5850
+ 5851 6488
= 6489 1
+ 5834 5833
+ 5833 6491
+ 5851 5850
+ 5850 6493
= 6494 5884
spec 5913 5833 5914
refl 6492
law 6497
subst 6495 6491 5835 6496 6498
+ 5851 5884
= 6500 5920
+ 4497 8
+ 4497 1
+ 5 6503
= 6502 6504
all 6505
spec 34 5834 1867
spec 6506 5833 6507
spec 6501 5833 6508
subst 6490 6492 5836 6499 6509
+ 5834 5806
+ 5851 5813
= 6512 5911
= 5813 1
+ 51 51
* 6515 5833
* 6515 5850
= 6517 1
* 51 5833
+ 6519 6519
* 51 5850
+ 6521 6521
= 6522 1
+ 5833 6519
+ 5850 6521
= 6525 5884
spec 56 5833 1867
refl 6524
law 6528
subst 6526 6519 5833 6527 6529
+ 1 6521
= 6522 6531
refl 6520
law 6533
subst 6532 6519 5833 6527 6534
subst 6523 6524 6486 6530 6535
* 6515 1
+ 55 55
= 6537 6538
+ 51 5
* 6540 1
+ 55 59
= 6541 6542
all 6543
spec 80 51 1867
spec 6544 51 6545
spec 6539 5833 6546
subst 6518 6520 6486 6536 6547
* 6515 5805
* 6515 5812
= 6550 6537
= 5812 1
* 5832 1
* 5849 5
= 6554 1
* 1 4183
* 5 6556
* 5 3651
* 17 6558
= 6559 1
* 64 4183
spec 6215 4183 6216
* 59 4183
* 69 3651
* 1 3651
= 6564 6565
refl 6563
law 6567
subst 6566 59 64 6223 6568
= 1 6564
spec 84 4183 6228
subst 6570 6563 6557 6571 6568
subst 6560 6563 6561 6569 6572
subst 6560 6561 5833 6562 6573
* 5 6012
* 3651 5
* 17 6576
= 6577 70
= 6576 1
* 17 1582
* 112 5839
= 6581 1
* 6024 112
spec 6070 112 6072
* 70 112
* 148 127
= 6586 1874
refl 6585
law 6588
subst 6587 70 6024 6078 6589
= 1 6586
spec 6017 112 6083
subst 6591 6585 6580 6592 6589
subst 6582 6585 6583 6590 6593
subst 6582 6583 6556 6584 6594
* 112 3708
= 6596 386
refl 6013
law 6598
subst 6597 386 1582 6295 6599
spec 4187 1 4188
subst 6579 6013 6580 6600 6601
subst 6579 6580 6556 6595 6602
refl 6575
law 6604
subst 6578 6012 6556 6603 6605
* 5849 1
* 17 4185
= 6607 6608
spec 6018 4183 6019
spec 6609 1 6610
subst 6555 6575 6557 6606 6611
subst 6555 6557 5833 6574 6612
= 5812 64
= 5811 1
* 4183 5
* 3651 17
= 6617 1
* 17 148
* 112 146
= 6620 386
refl 6619
law 6622
subst 6621 148 1579 6268 6623
spec 4187 5 4188
subst 6618 6619 6045 6624 6625
subst 6618 6045 5832 6063 6626
= 5811 6024
refl 5804
law 6629
subst 6628 495 4183 4196 6630
subst 6615 6616 5832 6627 6631
refl 5805
law 6633
subst 6614 5804 5832 6632 6634
subst 6552 6553 5833 6613 6635
refl 6549
law 6637
subst 6551 5805 5833 6636 6638
* 1 5812
= 5813 6640
= 1 6515
= 6515 1
+ 51 0
s 6644
= 6645 193
add0 51
law 6647
refl 6645
law 6649
subst 6646 6644 51 6648 6650
addS 51 0
law 6652
subst 6643 6645 216 6651 6653
refl 6515
law 6655
subst 6642 6515 216 6654 6656
refl 5806
law 6658
subst 6641 216 6515 6657 6659
subst 6514 6549 6516 6639 6660
subst 6514 6516 6486 6548 6661
refl 6511
law 6663
subst 6513 5806 6486 6662 6664
+ 1 5813
= 5824 6666
refl 5818
law 6668
subst 6667 5817 5834 6038 6669
subst 6485 6511 6487 6665 6670
subst 6485 6487 5836 6510 6671
refl 5821
law 6673
subst 6484 5818 5836 6672 6674
subst 6370 6408 6371 6482 6675
subst 6370 6371 5837 6407 6676
refl 5822
law 6678
subst 6369 5821 5837 6677 6679
subst 5829 5846 5838 5955 6680
subst 5829 5838 1586 6368 6681
* 1 3861
+ 6683 5813
+ 6684 5803
* 386 486
+ 5824 6686
+ 6687 51
= 6685 6688
subst 3864 1572 1573 1867 3966
+ 112 51
* 6691 1
+ 6692 5813
+ 6693 5803
+ 386 5813
* 112 6691
* 6696 486
+ 6695 6697
+ 6698 51
= 6694 6699
= 1 3861
refl 486
law 6702
subst 6701 486 1577 1867 6703
* 6691 4882
+ 6705 5813
+ 6706 5803
= 6707 1
* 1 6024
* 1 6683
+ 5833 17
+ 5833 6711
+ 6710 6712
+ 6710 6713
+ 6709 6714
+ 51 6715
* 17 1577
+ 6717 5806
* 17 1573
* 6719 1575
+ 6718 6720
+ 6721 51
* 112 4882
+ 6723 5813
+ 6724 6697
+ 6725 51
= 1 6726
= 6726 1
+ 6715 51
* 5 1579
* 5 1572
* 5 6731
+ 5850 112
+ 5850 6733
+ 6732 6734
+ 6732 6735
+ 6730 6736
+ 6737 51
= 6738 1
+ 51 6714
+ 6709 6740
+ 6730 233
+ 6730 1
+ 51 6743
= 6742 6744
* 17 3755
+ 6746 8
+ 6746 1
+ 5 6748
= 6747 6749
all 6750
spec 34 6709 1867
spec 6751 51 6752
spec 6745 6714 6753
+ 6714 51
+ 6709 6755
+ 6736 51
+ 6730 6757
= 6758 6743
= 6757 1
+ 51 6713
+ 6710 6761
+ 6732 233
+ 6732 1
+ 51 6764
= 6763 6765
* 17 3575
* 17 6767
+ 6768 8
+ 6768 1
+ 5 6770
= 6769 6771
all 6772
spec 34 6710 1867
spec 6773 51 6774
spec 6766 6713 6775
+ 6713 51
+ 6710 6777
+ 6735 51
+ 6732 6779
= 6780 6764
= 6779 1
+ 51 6712
+ 6710 6783
spec 6766 6712 6775
+ 6712 51
+ 6710 6786
+ 6734 51
+ 6732 6788
= 6789 6764
= 6788 1
+ 51 6711
+ 5833 6792
spec 5886 6711 5895
+ 6711 51
+ 5833 6795
+ 6733 51
+ 5850 6797
= 6798 5884
= 6797 1
+ 51 17
+ 5833 6801
spec 5886 17 5895
+ 5833 1573
+ 5850 6691
= 6805 5884
+ 1 112
= 113 6807
spec 15 17 1867
spec 6808 51 6809
refl 6804
law 6811
subst 6806 1573 6801 6810 6812
+ 6733 1
+ 5850 113
= 6814 6815
spec 5925 17 5926
spec 6816 51 6817
subst 6800 6804 6802 6813 6818
subst 6800 6802 6792 6803 6819
refl 6796
law 6821
subst 6799 6795 6792 6820 6822
+ 6734 1
+ 5850 6814
= 6824 6825
spec 5925 6711 5926
spec 6826 51 6827
subst 6791 6796 6793 6823 6828
subst 6791 6793 6783 6794 6829
refl 6787
law 6831
subst 6790 6786 6783 6830 6832
+ 6735 1
+ 6732 6824
= 6834 6835
+ 6768 5
+ 6837 1
= 6838 6769
all 6839
spec 23 6710 1867
spec 6840 6712 6841
spec 6836 51 6842
subst 6782 6787 6784 6833 6843
subst 6782 6784 6761 6785 6844
refl 6778
law 6846
subst 6781 6777 6761 6845 6847
+ 6736 1
+ 6732 6834
= 6849 6850
spec 6840 6713 6841
spec 6851 51 6852
subst 6760 6778 6762 6848 6853
subst 6760 6762 6740 6776 6854
refl 6756
law 6856
subst 6759 6755 6740 6855 6857
+ 6737 1
+ 6730 6849
= 6859 6860
+ 6746 5
+ 6862 1
= 6863 6747
all 6864
spec 23 6709 1867
spec 6865 6714 6866
spec 6861 51 6867
subst 6739 6756 6741 6858 6868
subst 6739 6741 6716 6754 6869
= 6726 1594
= 6725 1
+ 6709 6710
+ 6713 6873
+ 6730 6732
+ 6735 6875
= 6876 1
+ 6709 6713
+ 6710 6878
+ 6732 6743
+ 6730 6764
= 6880 6881
spec 6773 6709 6774
spec 6882 6713 6883
+ 6712 6873
+ 6710 6885
+ 6734 6875
+ 6732 6887
= 6888 6764
= 6887 1
+ 6710 6711
+ 6709 6891
+ 5833 6892
+ 6732 6733
+ 6730 6894
+ 5850 6895
= 6896 1
+ 5833 6891
+ 6709 6898
+ 5850 6894
+ 6730 6900
= 6901 6743
+ 5850 6764
+ 6732 5884
= 6903 6904
spec 5893 6710 5894
spec 6905 6711 6906
refl 6899
law 6908
subst 6902 6898 6713 6907 6909
+ 5850 6743
+ 6730 5884
= 6911 6912
spec 5893 6709 5894
spec 6913 6891 6914
subst 6897 6899 6878 6910 6915
+ 6711 6873
+ 5833 6917
+ 6733 6875
+ 5850 6919
= 6920 5884
= 6919 1
+ 6710 17
+ 6709 6923
+ 5833 6924
+ 6732 112
+ 6730 6926
+ 5850 6927
= 6928 1
+ 5833 6923
+ 6709 6930
+ 5850 6926
+ 6730 6932
= 6933 6743
spec 6905 17 6906
refl 6931
law 6936
subst 6934 6930 6891 6935 6937
spec 6913 6923 6914
subst 6929 6931 6892 6938 6939
+ 17 6873
+ 5833 6941
+ 112 6875
+ 5850 6943
= 6944 5884
= 6943 1
+ 17 6710
+ 6709 6947
+ 112 6732
+ 6730 6949
= 6950 6743
spec 6808 6710 6809
refl 6948
law 6953
subst 6951 6947 6923 6952 6954
+ 112 6743
+ 6730 113
= 6956 6957
+ 127 8
+ 5 128
= 6959 6960
all 6961
spec 34 17 1867
spec 6962 6709 6963
spec 6958 6710 6964
subst 6946 6948 6924 6955 6965
refl 6942
law 6967
subst 6945 6941 6924 6966 6968
spec 6816 6873 6817
subst 6922 6942 6925 6969 6970
subst 6922 6925 6892 6940 6971
refl 6918
law 6973
subst 6921 6917 6892 6972 6974
spec 6826 6873 6827
subst 6890 6918 6893 6975 6976
subst 6890 6893 6878 6916 6977
refl 6886
law 6979
subst 6889 6885 6878 6978 6980
spec 6836 6873 6842
subst 6877 6886 6879 6981 6982
subst 6877 6879 6715 6884 6983
+ 6713 6720
+ 6735 6697
= 6986 6834
= 6697 1
+ 17 3861
* 6989 1575
+ 112 1572
* 6991 486
= 6992 1
+ 1576 5808
+ 4881 5803
= 6995 1
+ 6709 5808
+ 6730 5803
= 6998 6743
= 5803 1
* 17 6709
* 112 6730
= 7002 1
* 17 6024
* 1 7004
* 112 1579
* 5 7006
= 7007 59
= 7006 1
* 6024 17
spec 6070 17 6072
* 70 17
* 148 112
= 7013 1582
refl 7012
law 7015
subst 7014 70 6024 6078 7016
= 1 7013
spec 6017 17 6083
subst 7018 7012 7004 7019 7016
subst 7009 7012 7010 7017 7020
subst 7009 7010 6683 7011 7021
refl 7005
law 7023
subst 7008 7004 6683 7022 7024
* 6024 6024
spec 6070 6024 6072
* 70 6024
* 148 1579
= 7029 5960
refl 7028
law 7031
subst 7030 70 6024 6078 7032
= 1 7029
spec 6017 6024 6083
subst 7034 7028 7001 7035 7032
subst 7003 7028 7026 7033 7036
subst 7003 7026 7005 7027 7037
subst 7003 7005 6710 7025 7038
* 17 1576
* 112 4881
= 7041 386
= 4881 1
* 1 70
* 5 148
= 7045 59
refl 7044
law 7047
subst 7046 70 6024 6078 7048
* 6024 1
spec 6070 1 6072
* 70 1
* 148 5
= 7053 64
refl 7052
law 7055
subst 7054 70 6024 6078 7056
= 1 7053
spec 6017 1 6083
subst 7058 7052 1576 7059 7056
subst 7043 7052 7050 7057 7060
subst 7043 7050 7044 7051 7061
subst 7043 7044 6709 7049 7062
refl 7040
law 7064
subst 7042 1576 6709 7063 7065
* 1572 1
* 112 386
= 7067 7068
spec 3712 17 3713
spec 7069 1575 7070
subst 7000 7040 7001 7066 7071
subst 7000 7001 6710 7039 7072
refl 6997
law 7074
subst 6999 5808 6710 7073 7075
+ 1 5803
= 6995 7077
refl 6994
law 7079
subst 7078 1576 6709 7063 7080
subst 6996 6997 6873 7076 7081
* 6991 1
+ 386 7067
= 7083 7084
+ 127 5
* 7086 1
+ 3613 59
= 7087 7088
all 7089
spec 80 17 1867
spec 7090 3861 7091
spec 7085 1575 7092
subst 6993 6994 6873 7082 7093
* 1 486
= 6697 7095
= 6696 1
* 17 6801
+ 51 112
* 112 7099
= 7100 1
* 17 51
+ 7102 3861
* 112 51
+ 7104 1572
+ 1 1572
= 7105 7106
spec 53 17 1867
refl 7103
law 7109
subst 7107 7102 17 7108 7110
* 112 233
+ 7104 386
= 7112 7113
spec 6100 51 6101
spec 7114 17 7115
subst 7101 7103 6989 7111 7116
= 6696 386
refl 6719
law 7119
subst 7118 1573 6801 6810 7120
subst 7097 7098 6989 7117 7121
refl 6720
law 7123
subst 7096 6719 6989 7122 7124
subst 6988 6990 6873 7094 7125
refl 6985
law 7127
subst 6987 6720 6873 7126 7128
+ 1 6697
= 6725 7130
= 6724 1
+ 6923 6486
+ 6926 6488
= 7134 1
+ 17 6486
+ 6710 7136
+ 112 6488
+ 6732 7138
= 7139 6764
= 7138 1
+ 17 5833
+ 5833 7142
+ 112 5850
+ 5850 7144
= 7145 5884
spec 6808 5833 6809
refl 7143
law 7148
subst 7146 7142 6711 7147 7149
+ 112 5884
= 7151 6815
spec 6962 5833 6963
spec 7152 5833 7153
subst 7141 7143 6712 7150 7154
refl 7137
law 7156
subst 7140 7136 6712 7155 7157
+ 6926 1
+ 6732 113
= 7159 7160
spec 6840 17 6841
spec 7161 6486 7162
subst 7135 7137 6713 7158 7163
+ 6923 5806
+ 6926 5813
= 7166 7159
refl 7165
law 7168
subst 7167 5806 6486 6662 7169
= 6724 6666
= 6723 1
+ 51 6709
* 17 7173
+ 51 6730
* 112 7175
= 7176 1
+ 7102 7001
+ 7104 7002
= 7179 1
+ 17 7001
+ 112 7002
= 7182 113
refl 7181
law 7184
subst 7183 7001 6710 7039 7185
+ 1 7002
= 7179 7187
refl 7178
law 7189
subst 7188 7102 17 7108 7190
subst 7180 7181 6947 7186 7191
spec 7114 6709 7115
subst 7177 7178 6947 7192 7193
subst 7177 6947 6923 6952 7194
= 6723 386
= 4882 1
+ 6709 51
+ 1 6730
= 6743 7199
spec 15 6709 1867
spec 7200 51 7201
= 4882 1594
refl 1577
law 7204
subst 7203 1576 6709 7063 7205
subst 7197 7198 7173 7202 7206
refl 6717
law 7208
subst 7196 1577 7173 7207 7209
subst 7172 7174 6923 7195 7210
refl 6718
law 7212
subst 7171 6717 6923 7211 7213
subst 7132 7165 7133 7170 7214
subst 7132 7133 6713 7164 7215
refl 6721
law 7217
subst 7131 6718 6713 7216 7218
subst 6872 6985 6874 7129 7219
subst 6872 6874 6715 6984 7220
refl 6722
law 7222
subst 6871 6721 6715 7221 7223
subst 6728 6729 6716 6870 7224
subst 6727 6722 6716 7225 7223
+ 51 6878
+ 7227 6710
+ 6730 6735
+ 51 7229
+ 7230 6732
= 7231 1
+ 6878 6710
+ 51 7233
+ 7229 6732
+ 51 7235
= 7236 233
= 7235 1
+ 6713 6710
+ 6709 7239
+ 6735 6732
+ 6730 7241
= 7242 6743
= 7241 1
+ 6712 6710
+ 6710 7245
+ 6734 6732
+ 6732 7247
= 7248 6764
= 7247 1
+ 6711 6710
+ 5833 7251
+ 6733 6732
+ 5850 7253
= 7254 5884
= 7253 1
+ 5833 6947
+ 5850 6949
= 7258 5884
refl 7257
law 7260
subst 7259 6947 6923 6952 7261
spec 6816 6710 6817
subst 7256 7257 6930 7262 7263
subst 7256 6930 6891 6935 7264
refl 7252
law 7266
subst 7255 7251 6891 7265 7267
spec 6826 6710 6827
subst 7250 7252 6898 7268 7269
subst 7250 6898 6713 6907 7270
refl 7246
law 7272
subst 7249 7245 6713 7271 7273
spec 6836 6710 6842
subst 7244 7246 6714 7274 7275
refl 7240
law 7277
subst 7243 7239 6714 7276 7278
+ 7229 1
+ 6730 6834
= 7280 7281
spec 6865 6713 6866
spec 7282 6710 7283
subst 7238 7240 6715 7279 7284
refl 7234
law 7286
subst 7237 7233 6715 7285 7287
+ 7230 1
+ 51 7280
= 7289 7290
+ 6540 1
+ 51 8
= 7292 7293
all 7294
spec 23 51 1867
spec 7295 6878 7296
spec 7291 6710 7297
subst 7232 7234 6716 7288 7298
+ 7227 5808
+ 7230 5803
= 7301 7289
refl 7300
law 7303
subst 7302 5808 6710 7073 7304
= 6707 7077
* 1573 1577
+ 7307 5806
= 6706 1
+ 51 6924
+ 7310 6486
+ 51 6927
+ 7312 6488
= 7313 1
+ 6924 6486
+ 51 7315
+ 6927 6488
+ 51 7317
= 7318 233
= 7317 1
+ 6709 7133
+ 6730 7134
= 7322 6743
refl 7321
law 7324
subst 7323 7133 6713 7164 7325
+ 6927 1
+ 6730 7159
= 7327 7328
spec 6865 6923 6866
spec 7329 6486 7330
subst 7320 7321 6878 7326 7331
refl 7316
law 7333
subst 7319 7315 6878 7332 7334
+ 7312 1
+ 51 7327
= 7336 7337
spec 7295 6924 7296
spec 7338 6486 7339
subst 7314 7316 7227 7335 7340
+ 7310 5806
+ 7312 5813
= 7343 7336
refl 7342
law 7345
subst 7344 5806 6486 6662 7346
= 6706 6666
= 6705 1
* 6801 7173
* 7099 7175
= 7351 1
+ 7173 6923
+ 7175 1
= 7354 6744
spec 7295 6709 7296
spec 7355 6923 7356
* 51 7173
+ 7358 7174
* 51 7175
+ 7360 7176
= 7361 1
+ 7173 7174
+ 7175 7176
= 7364 7354
refl 7363
law 7366
subst 7365 7174 6923 7195 7367
+ 1 7176
= 7361 7369
= 7360 1
* 51 6709
+ 5049 7372
* 51 6730
+ 5049 7374
= 7375 1
+ 51 7372
+ 51 7374
= 7378 233
spec 56 6709 1867
refl 7377
law 7381
subst 7379 7372 6709 7380 7382
+ 1 7374
= 7375 7384
refl 7373
law 7386
subst 7385 5049 51 5085 7387
subst 7376 7377 7173 7383 7388
* 51 233
+ 5049 55
= 7390 7391
* 51 8
+ 234 55
= 7393 7394
all 7395
spec 74 51 1867
spec 7396 51 7397
spec 7392 6709 7398
subst 7371 7373 7173 7389 7399
refl 7359
law 7401
subst 7370 7358 7173 7400 7402
subst 7362 7363 7353 7368 7403
* 7099 1
+ 55 386
= 7405 7406
spec 6544 17 6545
spec 7407 7173 7408
subst 7352 7359 7353 7404 7409
subst 7352 7353 7310 7357 7410
* 6801 1577
* 7099 4882
= 7413 7405
refl 7412
law 7415
subst 7414 1577 7173 7207 7416
* 1 4882
= 6705 7418
refl 7307
law 7420
subst 7419 1573 6801 6810 7421
subst 7349 7412 7350 7417 7422
subst 7349 7350 7310 7411 7423
refl 7308
law 7425
subst 7348 7307 7310 7424 7426
subst 7309 7342 7311 7347 7427
subst 7309 7311 7227 7341 7428
+ 7308 5808
refl 7430
law 7431
subst 7306 7308 7227 7429 7432
subst 6708 7300 7228 7305 7433
subst 6708 7228 6716 7299 7434
subst 6708 6716 6722 7226 7435
subst 6700 1577 486 6704 7436
subst 6689 1573 1572 6690 7437
subst 5816 5822 1586 6682 7438
+ 5833 6732
+ 5833 7440
+ 6710 7441
= 1 5815
+ 7441 6710
+ 5850 6768
+ 5850 7445
+ 7446 6732
= 7447 1
+ 6710 7440
+ 5833 7449
spec 6905 7440 6906
+ 7440 6710
+ 5833 7452
+ 7445 6732
+ 5850 7454
= 7455 5884
= 7454 1
+ 6710 6732
+ 5833 7458
spec 6905 6732 6906
+ 6732 6710
+ 5833 7461
+ 6768 6732
+ 5850 7463
= 7464 5884
+ 1 6768
= 6770 7466
spec 15 6732 1867
spec 7467 6710 7468
refl 7462
law 7470
subst 7465 7461 7458 7469 7471
+ 7445 1
+ 5850 6770
= 7473 7474
spec 5925 6732 5926
spec 7475 6710 7476
subst 7457 7462 7459 7472 7477
subst 7457 7459 7449 7460 7478
refl 7453
law 7480
subst 7456 7452 7449 7479 7481
+ 7446 1
+ 5850 7473
= 7483 7484
spec 5925 7440 5926
spec 7485 6710 7486
subst 7448 7453 7450 7482 7487
subst 7448 7450 7442 7451 7488
+ 7441 5808
+ 7446 5803
= 7491 7483
refl 7490
law 7493
subst 7492 5808 6710 7073 7494
= 5815 7077
= 5814 1
+ 6732 6486
+ 6768 6488
= 7499 1
+ 6732 5833
+ 5833 7501
+ 6768 5850
+ 5850 7503
= 7504 5884
spec 7467 5833 7468
refl 7502
law 7507
subst 7505 7501 7440 7506 7508
+ 6768 5884
= 7510 7474
* 112 5863
* 112 7512
+ 7513 8
+ 7513 1
+ 5 7515
= 7514 7516
all 7517
spec 34 6732 1867
spec 7518 5833 7519
spec 7511 5833 7520
subst 7500 7502 7441 7509 7521
+ 6732 5806
+ 6768 5813
= 7524 6770
refl 7523
law 7526
subst 7525 5806 6486 6662 7527
= 5814 6666
= 5810 1
* 127 6746
= 7531 1
* 127 3755
* 17 7533
= 7534 70
= 7533 1
* 1579 112
* 3755 1
* 17 3613
= 7538 7539
spec 6018 112 6019
spec 7540 112 7541
* 146 127
= 7543 1874
refl 7013
law 7545
subst 7544 148 1579 6268 7546
= 1 7543
* 146 1
* 127 70
= 7549 7550
spec 3629 5 3630
spec 7551 112 7552
subst 7548 7013 7006 7553 7546
subst 7536 7013 7537 7547 7554
subst 7536 7537 6731 7542 7555
refl 7007
law 7557
subst 7535 7006 6731 7556 7558
* 1579 1579
spec 7540 1579 7541
* 146 3755
= 7562 6076
refl 7029
law 7564
subst 7563 148 1579 6268 7565
= 1 7562
spec 7551 1579 7552
subst 7567 7029 7002 7568 7565
subst 7532 7029 7560 7566 7569
subst 7532 7560 7007 7561 7570
subst 7532 7007 6732 7559 7571
* 127 3861
* 127 7573
= 7574 3613
= 7573 1
* 17 146
= 7577 70
refl 7045
law 7579
subst 7578 148 1579 6268 7580
* 1579 5
spec 7540 5 7541
* 146 17
= 7584 6024
refl 7053
law 7586
subst 7585 148 1579 6268 7587
= 1 7584
spec 7551 5 7552
subst 7589 7053 4881 7590 7587
subst 7576 7053 7582 7588 7591
subst 7576 7582 7045 7583 7592
subst 7576 7045 6730 7581 7593
refl 7041
law 7595
subst 7575 4881 6730 7594 7596
spec 6465 486 6466
subst 7530 7041 7002 7597 7598
subst 7530 7002 6732 7572 7599
refl 5807
law 7601
subst 7529 5803 6732 7600 7602
subst 7497 7523 7498 7528 7603
subst 7497 7498 7441 7522 7604
refl 5809
law 7606
subst 7496 5807 7441 7605 7607
subst 5816 7490 7444 7495 7608
subst 5816 7444 7442 7489 7609
subst 7443 5809 7442 7610 7607
+ 6024 1579
* 7612 7612
+ 1579 3755
* 7614 7614
= 7615 1
+ 6710 5833
+ 7617 7440
+ 6732 5850
+ 7619 1
= 7620 6904
spec 6840 5833 6841
spec 7621 7440 7622
* 6024 7612
* 1579 7612
+ 7624 7625
* 1579 7614
* 3755 7614
+ 7627 7628
= 7629 1
+ 7617 7625
+ 7619 7628
= 7632 7620
= 7628 1
* 1579 6024
+ 7635 7560
* 3755 1579
* 3755 3755
+ 7637 7638
= 7639 1
+ 5833 7560
+ 5850 7638
= 7642 5884
= 7638 1
subst 7644 7007 6732 7559 7561
refl 7641
law 7646
subst 7643 7560 6732 7645 7647
+ 1 7638
= 7639 7649
= 7637 1
* 112 6024
* 5 7652
* 127 1579
* 17 7654
= 7655 70
= 7654 1
* 1 495
* 5 1882
= 7659 59
refl 7658
law 7661
subst 7660 495 4183 4196 7662
* 1582 17
spec 6274 17 6275
* 386 17
* 3708 112
= 7667 1582
refl 7666
law 7669
subst 7668 386 1582 6295 7670
= 1 7667
spec 3711 17 6300
subst 7672 7666 7652 7673 7670
subst 7657 7666 7664 7671 7674
subst 7657 7664 7658 7665 7675
subst 7657 7658 6556 7663 7676
refl 7653
law 7678
subst 7656 7652 6556 7677 7679
spec 7540 6024 7541
subst 7651 7653 6557 7680 7681
subst 7651 6557 5833 6574 7682
refl 7636
law 7684
subst 7650 7635 5833 7683 7685
subst 7640 7641 7440 7648 7686
+ 1579 1
* 3755 7688
+ 7637 7538
= 7689 7690
* 3583 8
* 3583 5
+ 7693 3757
= 7692 7694
all 7695
spec 74 1579 1867
spec 7696 6024 7697
spec 7691 1579 7698
subst 7634 7636 7440 7687 7699
refl 7631
law 7701
subst 7633 7625 7440 7700 7702
+ 1 7628
= 7629 7704
= 7627 1
+ 7026 6067
* 1579 3755
+ 7560 7708
= 7709 1
+ 6710 6067
+ 6732 7708
= 7712 6764
= 7708 1
subst 7714 6046 5833 6066 6073
refl 7711
law 7716
subst 7713 6067 5833 7715 7717
+ 1 7708
= 7709 7719
= 7560 1
subst 7721 7005 6710 7025 7027
refl 7707
law 7723
subst 7720 7026 6710 7722 7724
subst 7710 7711 7617 7718 7725
* 1579 7688
+ 7560 6068
= 7727 7728
* 3755 8
* 3755 5
+ 7731 7538
= 7730 7732
all 7733
spec 74 6024 1867
spec 7734 6024 7735
spec 7729 1579 7736
subst 7706 7707 7617 7726 7737
refl 7626
law 7739
subst 7705 7624 7617 7738 7740
subst 7630 7631 7618 7703 7741
* 7614 1
+ 6068 7538
= 7743 7744
+ 3755 5
* 7746 1
+ 7538 59
= 7747 7748
all 7749
spec 80 6024 1867
spec 7750 1579 7751
spec 7745 7612 7752
subst 7616 7626 7618 7742 7753
subst 7616 7618 7442 7623 7754
* 7612 1580
* 7614 5800
= 7757 7743
= 5800 1
+ 1579 6024
+ 3755 1
+ 1 3755
= 7761 7762
spec 15 1579 1867
spec 7763 6024 7764
= 5800 7761
refl 1580
law 7767
subst 7766 70 6024 6078 7768
subst 7759 7760 7612 7765 7769
refl 7756
law 7771
subst 7758 1580 7612 7770 7772
* 1 5800
= 5801 7774
refl 1581
law 7776
subst 7775 1580 7612 7770 7777
subst 5802 7756 7613 7773 7778
subst 5802 7613 7442 7755 7779
subst 5802 7442 5809 7611 7780
subst 5802 5809 1586 7439 7781
intro 7782
intro 7783
gen 7784
gen 7785
gen 7786
gen 7787
mp 1593 5799 7788
intro 7789
imp 5278 1457
all 7791
all 7792
all 7793
= 1354 5285
imp 7795 89
all 7796
imp 7797 89
+ 5290 290
= 127 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7798 7804
imp 7805 89
= 1367 5300
imp 7807 89
all 7808
imp 7809 89
+ 5305 262
= 17 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7810 7816
imp 7817 89
imp 7818 89
imp 7806 7819
imp 7820 89
imp 7821 89
imp 7794 7822
imp 7823 89
imp 7824 89
imp 248 7825
imp 7826 89
imp 7827 89
imp 232 7828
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
+ 1482 1723
= 250 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 1457
all 7848
all 7849
all 7850
+ 889 1273
s 7852
* 7853 112
s 7854
= 934 7855
imp 7856 89
all 7857
imp 7858 89
* 1 7855
+ 7860 255
= 127 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
* 7853 5
s 7869
= 951 7870
imp 7871 89
all 7872
imp 7873 89
* 1 7870
+ 7875 278
= 17 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7874 7881
imp 7882 89
imp 7883 89
imp 7868 7884
imp 7885 89
imp 7886 89
imp 7851 7887
imp 7888 89
imp 7889 89
imp 248 7890
imp 7891 89
imp 7892 89
imp 232 7893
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
imp 7904 89
all 7905
imp 7906 89
imp 7907 1558
imp 7842 7908
all 7909
all 7910
all 7911
all 7912
imp 1564 7913
all 7914
imp 254 5375
all 7916
all 7917
all 7918
= 1354 219
imp 7920 89
all 7921
imp 7922 89
+ 224 290
= 127 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7923 7929
imp 7930 89
= 1367 235
imp 7932 89
all 7933
imp 7934 89
+ 240 262
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
imp 7943 89
imp 7931 7944
imp 7945 89
imp 7946 89
imp 7919 7947
imp 7948 89
imp 7949 89
imp 248 7950
imp 7951 89
imp 7952 89
imp 232 7953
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
+ 1229 0
= 250 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 5375
all 7973
all 7974
all 7975
+ 891 0
s 7977
* 7978 112
s 7979
= 934 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 255
= 127 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
* 7978 5
s 7994
= 951 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 278
= 17 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
imp 8008 89
imp 7993 8009
imp 8010 89
imp 8011 89
imp 7976 8012
imp 8013 89
imp 8014 89
imp 248 8015
imp 8016 89
imp 8017 89
imp 232 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
* 2293 17
+ 1553 8033
= 5 8034
imp 8035 1885
imp 8036 89
imp 8032 8037
imp 7967 8038
all 8039
all 8040
all 8041
all 8042
ind 1564
* 1001 112
+ 3615 8045
= 17 8046
= 112 51
= 17 0
imp 8049 89
imp 8048 8050
imp 254 1457
all 8052
all 8053
all 8054
= 1675 219
imp 8056 89
all 8057
imp 8058 89
+ 224 288
= 127 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
imp 8067 1145
imp 8068 89
imp 8069 89
imp 8055 8070
imp 8071 89
imp 8072 89
imp 248 8073
imp 8074 89
imp 8075 89
imp 232 8076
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
imp 8087 89
all 8088
imp 8089 89
= 127 51
imp 8091 192
imp 8092 89
imp 8090 8093
imp 254 1653
all 8095
all 8096
all 8097
imp 8098 1148
imp 8099 89
imp 8100 89
imp 248 8101
imp 8102 89
imp 8103 89
imp 232 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 1171
all 8119
+ 1953 1080
s 8121
+ 8122 1
= 8123 297
imp 8124 89
all 8125
imp 8126 89
+ 302 8121
= 262 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
imp 8135 1986
imp 8136 89
imp 287 8137
imp 271 8138
imp 254 8139
all 8140
all 8141
all 8142
imp 8143 1148
imp 8144 89
imp 8145 89
imp 248 8146
imp 8147 89
imp 8148 89
imp 232 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 1171
all 8164
all 8165
spec 1175 290 1867
spec 8166 262 8167
spec 8120 112 8168
spec 8094 17 8169
mp 7967 8170 1867
mp 8048 1867 1867
intro 8172
intro 8173
mp 8051 8171 8174
intro 8175
dne 8176
subst 5635 112 51 8177 5637
* 1001 1
+ 4037 8179
= 17 8180
mp 8049 1867 1867
intro 8182
intro 8183
mp 8051 8171 8184
intro 8185
dne 8186
subst 5645 17 0 8187 5647
* 2293 0
+ 4034 8189
* 1001 0
+ 4037 8191
= 1 8192
= 8192 1
+ 278 0
add0 278
law 8196
+ 278 8189
+ 255 8191
= 8199 3994
= 8191 1
* 127 262
* 8202 0
mul0 8202
law 8204
* 1 0
= 8191 8206
= 5492 5431
spec 66 262 1867
spec 8208 127 8209
refl 8189
law 8211
subst 8207 2293 8202 8210 8212
subst 8201 8203 0 8205 8213
refl 8198
law 8215
subst 8200 8189 0 8214 8216
+ 1 8191
= 8192 8218
refl 8190
law 8220
subst 8219 4034 278 4098 8221
subst 8194 8198 8195 8217 8222
subst 8194 8195 278 8197 8223
subst 8193 8190 278 8224 8221
= 5 278
imp 5635 89
imp 8226 8227
imp 5379 1694
imp 8229 89
imp 8230 89
imp 248 8231
imp 8232 89
imp 8233 89
imp 232 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 1718 1457
all 8249
all 8250
all 8251
= 1367 1725
imp 8253 89
all 8254
imp 8255 89
+ 1730 262
= 127 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 8256 8262
imp 8263 89
= 934 1740
imp 8265 89
all 8266
imp 8267 89
+ 1745 255
= 17 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8268 8274
imp 8275 89
imp 8276 89
imp 8264 8277
imp 8278 89
imp 8279 89
imp 8252 8280
imp 8281 89
imp 8282 89
imp 248 8283
imp 8284 89
imp 8285 89
imp 232 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8252 2845
imp 8301 89
imp 8302 89
imp 248 8303
imp 8304 89
imp 8305 89
imp 232 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
= 17 255
imp 8321 187
imp 8322 89
imp 8320 8323
imp 8300 8324
= 1354 1788
imp 8326 89
all 8327
imp 8328 89
+ 1793 290
= 127 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8329 8335
imp 8336 89
= 1367 1803
imp 8338 89
all 8339
imp 8340 89
+ 1808 262
= 17 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8341 8347
imp 8348 89
imp 8349 89
imp 8337 8350
imp 8351 89
imp 8352 89
imp 1785 8353
imp 8354 89
imp 8355 89
imp 248 8356
imp 8357 89
imp 8358 89
imp 232 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 1840 1408
imp 8373 8374
all 8375
imp 2124 1990
all 8377
all 8378
all 8379
= 1675 2170
imp 8381 89
all 8382
imp 8383 89
+ 2175 288
= 127 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8384 8390
imp 8391 89
= 1367 2185
imp 8393 89
all 8394
imp 8395 89
+ 2190 262
= 17 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
imp 8404 89
imp 8392 8405
imp 8406 89
imp 8407 89
imp 8380 8408
imp 8409 89
imp 8410 89
imp 248 8411
imp 8412 89
imp 8413 89
imp 232 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8380 3919
imp 8429 89
imp 8430 89
imp 248 8431
imp 8432 89
imp 8433 89
imp 232 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
= 127 5
imp 8449 1406
imp 8450 89
imp 8448 8451
imp 8428 8452
all 8453
all 8454
imp 2306 2163
all 8456
all 8457
all 8458
= 1354 2353
imp 8460 89
all 8461
imp 8462 89
+ 2358 290
= 127 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8463 8469
imp 8470 89
imp 8471 2382
imp 8472 89
imp 8473 89
imp 8459 8474
imp 8475 89
imp 8476 89
imp 248 8477
imp 8478 89
imp 8479 89
imp 232 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
= 934 2353
imp 8495 89
all 8496
imp 8497 89
+ 2358 255
= 127 8499
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 8498 8504
imp 8505 89
= 951 2368
imp 8507 89
all 8508
imp 8509 89
+ 2373 278
= 17 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8510 8516
imp 8517 89
imp 8518 89
imp 8506 8519
imp 8520 89
imp 8521 89
imp 8459 8522
imp 8523 89
imp 8524 89
imp 248 8525
imp 8526 89
imp 8527 89
imp 232 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 1408
imp 8494 8543
all 8544
all 8545
all 8546
imp 1228 2345
all 8548
all 8549
all 8550
imp 8551 1383
imp 8552 89
imp 8553 89
imp 248 8554
imp 8555 89
imp 8556 89
imp 232 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8551 1307
imp 8572 89
imp 8573 89
imp 248 8574
imp 8575 89
imp 8576 89
imp 232 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 1408
imp 8571 8592
all 8593
all 8594
all 8595
all 8596
+ 2491 1232
s 8598
+ 8599 1
= 8600 297
imp 8601 89
all 8602
imp 8603 89
+ 302 8598
= 262 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8604 8610
imp 8611 89
imp 8612 2524
imp 8613 89
imp 287 8614
imp 271 8615
imp 1228 8616
all 8617
all 8618
all 8619
imp 8620 1383
imp 8621 89
imp 8622 89
imp 248 8623
imp 8624 89
imp 8625 89
imp 232 8626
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
imp 8620 1307
imp 8641 89
imp 8642 89
imp 248 8643
imp 8644 89
imp 8645 89
imp 232 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 1408
imp 8640 8661
all 8662
all 8663
all 8664
all 8665
all 8666
spec 1416 290 1867
spec 8667 262 8668
spec 8597 255 8669
spec 8547 5 8670
spec 8455 1 8671
spec 8376 278 8672
spec 8325 127 8673
imp 3462 1457
all 8675
all 8676
all 8677
imp 8678 3500
imp 8679 89
imp 8680 89
imp 248 8681
imp 8682 89
imp 8683 89
imp 232 8684
imp 8685 89
imp 8686 89
all 8687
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
+ 255 0
add0 255
law 8700
subst 8698 8699 255 8701 1867
mp 5427 8674 8702
mp 8248 8703 1867
mp 8226 1867 1867
intro 8705
intro 8706
mp 8228 8704 8707
intro 8708
dne 8709
subst 1405 278 8190 8225 8710
subst 8181 0 17 8188 8711
subst 8047 51 112 8178 8712
mp 8035 1867 8713
+ 1548 1329
= 5 8715
+ 3615 4034
= 5 8717
* 278 0
+ 8719 4640
* 255 0
+ 8721 4034
= 1 8722
= 8722 1
+ 0 127
spec 3 127 1867
+ 0 4640
+ 0 4034
= 8728 2
refl 8727
law 8730
subst 8729 4640 127 4675 8731
+ 1 4034
= 8722 8733
mul0 278
law 8735
refl 8720
law 8737
subst 8734 8719 0 8736 8738
subst 8724 8727 8725 8732 8739
subst 8724 8725 127 8726 8740
subst 8723 8720 127 8741 8738
mp 5635 1867 1867
intro 8743
intro 8744
mp 8228 8704 8745
intro 8746
dne 8747
subst 104 127 8720 8742 8748
subst 8718 0 17 8188 8749
subst 8716 51 112 8178 8750
mp 1884 8714 8751
intro 8752
intro 8753
intro 8754
gen 8755
gen 8756
gen 8757
gen 8758
mp 8043 8044 8759
imp 1614 1990
all 8761
all 8762
all 8763
imp 8764 5407
imp 8765 89
imp 8766 89
imp 248 8767
imp 8768 89
imp 8769 89
imp 232 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
+ 1096 3537
= 278 8785
* 1 891
+ 5 8787
= 127 8788
imp 8789 89
imp 8786 8790
imp 8791 89
imp 8792 89
imp 8784 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
= 250 1786
imp 8801 89
all 8802
imp 8803 89
imp 8804 1653
all 8805
all 8806
all 8807
s 991
* 8809 112
s 8810
= 1675 8811
imp 8812 89
all 8813
imp 8814 89
* 1 8811
+ 8816 288
= 127 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8815 8822
imp 8823 89
* 8809 5
s 8825
= 951 8826
imp 8827 89
all 8828
imp 8829 89
* 1 8826
+ 8831 278
= 17 8832
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 8830 8837
imp 8838 89
imp 8839 89
imp 8824 8840
imp 8841 89
imp 8842 89
imp 8808 8843
imp 8844 89
imp 8845 89
imp 248 8846
imp 8847 89
imp 8848 89
imp 232 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 1718 2163
all 8864
all 8865
all 8866
= 934 1725
imp 8868 89
all 8869
imp 8870 89
+ 1730 255
= 127 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8871 8877
imp 8878 89
imp 8879 2842
imp 8880 89
imp 8881 89
imp 8867 8882
imp 8883 89
imp 8884 89
imp 248 8885
imp 8886 89
imp 8887 89
imp 232 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
+ 908 4433
= 255 8903
* 1 889
+ 5 8905
= 17 8906
imp 8907 89
imp 8904 8908
imp 8909 89
imp 8910 89
imp 8902 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8863 8919
= 250 2168
imp 8921 89
all 8922
imp 8923 89
imp 8924 1990
all 8925
all 8926
all 8927
s 1659
* 8929 112
s 8930
= 934 8931
imp 8932 89
all 8933
imp 8934 89
* 1 8931
+ 8936 255
= 127 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
* 8929 5
s 8945
= 951 8946
imp 8947 89
all 8948
imp 8949 89
* 1 8946
+ 8951 278
= 17 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8950 8957
imp 8958 89
imp 8959 89
imp 8944 8960
imp 8961 89
imp 8962 89
imp 8928 8963
imp 8964 89
imp 8965 89
imp 248 8966
imp 8967 89
imp 8968 89
imp 232 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 1781 2345
all 8984
all 8985
all 8986
imp 8987 1820
imp 8988 89
imp 8989 89
imp 248 8990
imp 8991 89
imp 8992 89
imp 232 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
* 889 1
+ 4944 9008
= 112 9009
* 1 1231
+ 5 9011
= 17 9012
imp 9013 89
imp 9010 9014
imp 9015 89
imp 9016 89
imp 9007 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 8983 9025
all 9026
imp 995 2163
all 9028
all 9029
all 9030
imp 9031 1204
imp 9032 89
imp 9033 89
imp 248 9034
imp 9035 89
imp 9036 89
imp 232 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 1228 2528
all 9052
all 9053
all 9054
imp 9055 1307
imp 9056 89
imp 9057 89
imp 248 9058
imp 9059 89
imp 9060 89
imp 232 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
* 1231 1
+ 1248 9076
= 112 9077
* 1 1229
+ 5 9079
= 17 9080
imp 9081 89
imp 9078 9082
imp 9083 89
imp 9084 89
imp 9075 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9051 9093
all 9094
all 9095
+ 2308 892
s 9097
+ 9098 1
= 9099 297
imp 9100 89
all 9101
imp 9102 89
+ 302 9097
= 262 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9103 9109
imp 9110 89
imp 9111 2341
imp 9112 89
imp 287 9113
imp 271 9114
imp 995 9115
all 9116
all 9117
all 9118
imp 9119 1204
imp 9120 89
imp 9121 89
imp 248 9122
imp 9123 89
imp 9124 89
imp 232 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
+ 2670 1232
s 9140
+ 9141 1
= 9142 297
imp 9143 89
all 9144
imp 9145 89
+ 302 9140
= 262 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9146 9152
imp 9153 89
imp 9154 2703
imp 9155 89
imp 287 9156
imp 271 9157
imp 1228 9158
all 9159
all 9160
all 9161
imp 9162 1307
imp 9163 89
imp 9164 89
imp 248 9165
imp 9166 89
imp 9167 89
imp 232 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
+ 5177 1329
= 112 9183
* 1 1482
+ 5 9185
= 17 9186
imp 9187 89
imp 9184 9188
imp 9189 89
imp 9190 89
imp 9182 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9139 9199
all 9200
all 9201
all 9202
spec 1351 288 1867
spec 9203 290 9204
spec 9096 127 9205
spec 9027 112 9206
spec 8920 17 9207
mp 7842 9208 1867
* 288 255
* 9210 112
+ 2293 9211
= 17 9212
* 262 112
+ 9214 2108
= 5 9215
imp 9216 89
imp 9213 9217
imp 9218 89
* 884 262
* 9220 127
+ 1001 9221
= 112 9222
* 290 127
+ 9224 2288
= 17 9225
imp 9226 89
imp 9223 9227
imp 9228 89
+ 1952 1420
= 250 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 2345
all 9235
all 9236
all 9237
+ 1420 1231
s 9239
* 9240 112
s 9241
= 934 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 255
= 127 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
* 9240 5
s 9256
= 951 9257
imp 9258 89
all 9259
imp 9260 89
* 1 9257
+ 9262 278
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
imp 9238 9274
imp 9275 89
imp 9276 89
imp 248 9277
imp 9278 89
imp 9279 89
imp 232 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
= 278 9009
= 127 9012
imp 9296 89
imp 9295 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
+ 1418 1229
s 9308
= 250 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 1990
all 9314
all 9315
all 9316
+ 1229 891
s 9318
s 9319
* 9320 112
s 9321
= 1354 9322
imp 9323 89
all 9324
imp 9325 89
* 1 9322
+ 9327 290
= 127 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9326 9333
imp 9334 89
* 9320 5
s 9336
= 1367 9337
imp 9338 89
all 9339
imp 9340 89
* 1 9337
+ 9342 262
= 17 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9341 9348
imp 9349 89
imp 9350 89
imp 9335 9351
imp 9352 89
imp 9353 89
imp 9317 9354
imp 9355 89
imp 9356 89
imp 248 9357
imp 9358 89
imp 9359 89
imp 232 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
+ 1615 1482
s 9375
= 250 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 2163
all 9381
all 9382
all 9383
s 1483
s 9385
* 9386 112
s 9387
= 1675 9388
imp 9389 89
all 9390
imp 9391 89
* 1 9388
+ 9393 288
= 127 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9392 9399
imp 9400 89
* 9386 5
s 9402
= 951 9403
imp 9404 89
all 9405
imp 9406 89
* 1 9403
+ 9408 278
= 17 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9407 9414
imp 9415 89
imp 9416 89
imp 9401 9417
imp 9418 89
imp 9419 89
imp 9384 9420
imp 9421 89
imp 9422 89
imp 248 9423
imp 9424 89
imp 9425 89
imp 232 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
+ 2125 1418
= 250 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 2528
all 9446
all 9447
all 9448
* 9309 112
s 9450
= 934 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 255
= 127 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
* 9309 5
s 9465
= 951 9466
imp 9467 89
all 9468
imp 9469 89
* 1 9466
+ 9471 278
= 17 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9470 9477
imp 9478 89
imp 9479 89
imp 9464 9480
imp 9481 89
imp 9482 89
imp 9449 9483
imp 9484 89
imp 9485 89
imp 248 9486
imp 9487 89
imp 9488 89
imp 232 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
= 255 9077
imp 9504 9082
imp 9505 89
imp 9506 89
imp 9503 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9440 9515
s 9230
= 250 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 2345
all 9522
all 9523
all 9524
s 9240
* 9526 112
s 9527
= 934 9528
imp 9529 89
all 9530
imp 9531 89
* 1 9528
+ 9533 255
= 127 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9532 9539
imp 9540 89
* 9526 5
s 9542
= 951 9543
imp 9544 89
all 9545
imp 9546 89
* 1 9543
+ 9548 278
= 17 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9547 9554
imp 9555 89
imp 9556 89
imp 9541 9557
imp 9558 89
imp 9559 89
imp 9525 9560
imp 9561 89
imp 9562 89
imp 248 9563
imp 9564 89
imp 9565 89
imp 232 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
+ 2307 1615
= 250 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 2707
all 9586
all 9587
all 9588
* 9376 112
s 9590
= 934 9591
imp 9592 89
all 9593
imp 9594 89
* 1 9591
+ 9596 255
= 127 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9595 9602
imp 9603 89
* 9376 5
s 9605
= 951 9606
imp 9607 89
all 9608
imp 9609 89
* 1 9606
+ 9611 278
= 17 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9610 9617
imp 9618 89
imp 9619 89
imp 9604 9620
imp 9621 89
imp 9622 89
imp 9589 9623
imp 9624 89
imp 9625 89
imp 248 9626
imp 9627 89
imp 9628 89
imp 232 9629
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
imp 9640 89
all 9641
imp 9642 89
* 1229 1
+ 5177 9644
= 112 9645
imp 9646 9188
imp 9647 89
imp 9648 89
imp 9643 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9580 9657
all 9658
imp 995 2528
all 9660
all 9661
all 9662
imp 9663 1204
imp 9664 89
imp 9665 89
imp 248 9666
imp 9667 89
imp 9668 89
imp 232 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 2908 1307
imp 9684 89
imp 9685 89
imp 248 9686
imp 9687 89
imp 9688 89
imp 232 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
* 1482 1
+ 5355 9704
= 112 9705
* 1 1420
+ 5 9707
= 17 9708
imp 9709 89
imp 9706 9710
imp 9711 89
imp 9712 89
imp 9703 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9683 9721
all 9722
all 9723
+ 288 255
+ 2670 892
s 9726
+ 9727 1
= 9728 297
imp 9729 89
all 9730
imp 9731 89
+ 302 9726
= 262 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9732 9738
imp 9739 89
imp 9740 2703
imp 9741 89
imp 287 9742
imp 271 9743
imp 995 9744
all 9745
all 9746
all 9747
imp 9748 1204
imp 9749 89
imp 9750 89
imp 248 9751
imp 9752 89
imp 9753 89
imp 232 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
+ 3038 1232
s 9769
+ 9770 1
= 9771 297
imp 9772 89
all 9773
imp 9774 89
+ 302 9769
= 262 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9775 9781
imp 9782 89
imp 9783 3071
imp 9784 89
imp 287 9785
imp 271 9786
imp 1228 9787
all 9788
all 9789
all 9790
imp 9791 1307
imp 9792 89
imp 9793 89
imp 248 9794
imp 9795 89
imp 9796 89
imp 232 9797
imp 9798 89
imp 9799 89
all 9800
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
+ 1437 1329
= 112 9812
* 1 1418
+ 5 9814
= 17 9815
imp 9816 89
imp 9813 9817
imp 9818 89
imp 9819 89
imp 9811 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9768 9828
all 9829
all 9830
all 9831
spec 1351 891 1867
spec 9832 884 9833
spec 9724 9725 9834
spec 9659 112 9835
spec 9516 17 9836
imp 3462 2163
all 9838
all 9839
all 9840
= 1675 3468
imp 9842 89
all 9843
imp 9844 89
+ 3473 288
= 127 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
= 1354 3483
imp 9854 89
all 9855
imp 9856 89
+ 3488 290
= 17 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9865 89
imp 9853 9866
imp 9867 89
imp 9868 89
imp 9841 9869
imp 9870 89
imp 9871 89
imp 248 9872
imp 9873 89
imp 9874 89
imp 232 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
+ 288 933
s 9725
+ 884 935
= 9892 1
+ 255 288
+ 51 9894
+ 884 262
s 9896
= 1 9897
= 9897 1
+ 9894 51
+ 262 884
+ 9901 51
= 9902 1
+ 51 288
+ 255 9904
+ 262 233
+ 51 4306
= 9906 9907
+ 290 8
+ 290 1
+ 5 9910
= 9909 9911
all 9912
spec 34 255 1867
spec 9913 51 9914
spec 9908 288 9915
+ 255 1607
+ 884 51
+ 262 9918
= 9919 4306
+ 884 1
+ 1 884
= 9921 9922
spec 15 288 1867
spec 9923 51 9924
refl 9917
law 9926
subst 9920 1607 9904 9925 9927
+ 9901 1
+ 262 9921
= 9929 9930
+ 290 5
+ 9932 1
= 9933 9909
all 9934
spec 23 255 1867
spec 9935 288 9936
spec 9931 51 9937
subst 9903 9917 9905 9928 9938
subst 9903 9905 9895 9916 9939
s 9894
= 1 9902
+ 9894 0
s 9943
+ 9901 0
s 9945
= 9946 193
add0 9894
law 9948
refl 9944
law 9950
subst 9947 9943 9894 9949 9951
addS 9894 0
law 9953
subst 9903 9944 9941 9952 9954
refl 9900
law 9956
subst 9942 9900 9941 9955 9957
= 9897 193
spec 9923 255 9924
refl 9891
law 9961
subst 9959 9725 9894 9960 9962
subst 9899 9941 9900 9958 9963
subst 9899 9900 9895 9940 9964
subst 9898 9891 9895 9965 9962
+ 51 255
+ 288 9967
+ 51 262
+ 884 9969
= 9970 1
+ 51 9725
+ 51 9896
= 9973 233
refl 9972
law 9975
subst 9974 9725 9894 9960 9976
+ 884 233
+ 51 9921
= 9978 9979
+ 891 8
+ 891 1
+ 5 9982
= 9981 9983
all 9984
spec 34 288 1867
spec 9985 51 9986
spec 9980 255 9987
subst 9971 9972 9895 9977 9988
= 9892 9921
= 935 1
+ 1 262
= 4306 9992
spec 15 255 1867
spec 9993 51 9994
= 1 5669
= 5669 1
s 8699
+ 262 0
s 9999
= 10000 193
refl 9998
law 10002
subst 10001 8699 255 8701 10003
addS 255 0
law 10005
subst 9997 9998 933 10004 10006
refl 5656
law 10008
subst 9996 5656 933 10007 10009
subst 9991 5656 9967 9995 10010
refl 9890
law 10012
subst 9990 933 9967 10011 10013
subst 9893 9968 9895 9989 10014
subst 9893 9895 9891 9966 10015
subst 9889 9890 9891 10016 1867
mp 9374 9837 10017
* 891 290
* 10019 278
+ 9210 10020
= 127 10021
+ 3556 2470
= 112 10023
imp 10024 89
imp 10022 10025
imp 10026 89
* 889 288
* 10028 255
+ 9220 10029
= 278 10030
* 288 262
+ 3564 10032
= 127 10033
imp 10034 89
imp 10031 10035
imp 10036 89
* 1231 884
* 10038 262
+ 10019 10039
= 1 10040
= 1 255
refl 278
law 10043
subst 10042 278 9009 1867 10044
+ 9079 1232
= 10046 10040
* 10028 17
+ 2797 10048
= 5 10049
imp 10050 2805
imp 8987 8353
imp 10052 89
imp 10053 89
imp 248 10054
imp 10055 89
imp 10056 89
imp 232 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 2124 2528
all 10072
all 10073
all 10074
= 1354 2185
imp 10076 89
all 10077
imp 10078 89
+ 2190 290
= 17 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10079 10085
imp 10086 89
imp 10087 89
imp 8392 10088
imp 10089 89
imp 10090 89
imp 10075 10091
imp 10092 89
imp 10093 89
imp 248 10094
imp 10095 89
imp 10096 89
imp 232 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
= 1367 9451
imp 10112 89
all 10113
imp 10114 89
+ 9456 262
= 127 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10115 10121
imp 10122 89
imp 10123 9480
imp 10124 89
imp 10125 89
imp 9449 10126
imp 10127 89
imp 10128 89
imp 248 10129
imp 10130 89
imp 10131 89
imp 232 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
* 891 127
* 10038 112
+ 10147 10148
= 17 10149
+ 2994 3686
= 1 10151
imp 10152 89
imp 10150 10153
imp 10154 89
imp 10146 10155
imp 10111 10156
imp 2306 2707
all 10158
all 10159
all 10160
= 1658 2353
imp 10162 89
all 10163
imp 10164 89
+ 2358 884
= 127 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10165 10171
imp 10172 89
= 1675 2368
imp 10174 89
all 10175
imp 10176 89
+ 2373 288
= 17 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10177 10183
imp 10184 89
imp 10185 89
imp 10173 10186
imp 10187 89
imp 10188 89
imp 10161 10189
imp 10190 89
imp 10191 89
imp 248 10192
imp 10193 89
imp 10194 89
imp 232 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
* 889 278
* 1229 891
* 10211 127
+ 10210 10212
= 5 10213
* 889 127
* 891 278
+ 10215 10216
= 1 10217
imp 10218 89
imp 10214 10219
imp 10220 89
imp 9643 10221
imp 10209 10222
all 10223
imp 2489 2904
all 10225
all 10226
all 10227
= 2350 2535
imp 10229 89
all 10230
imp 10231 89
+ 2540 891
= 127 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10232 10238
imp 10239 89
imp 10240 2564
imp 10241 89
imp 10242 89
imp 10228 10243
imp 10244 89
imp 10245 89
imp 248 10246
imp 10247 89
imp 10248 89
imp 232 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
+ 2490 1952
= 250 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 2904
all 10269
all 10270
all 10271
* 9517 112
s 10273
= 934 10274
imp 10275 89
all 10276
imp 10277 89
* 1 10274
+ 10279 255
= 127 10280
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 10278 10285
imp 10286 89
* 9517 5
s 10288
= 951 10289
imp 10290 89
all 10291
imp 10292 89
* 1 10289
+ 10294 278
= 17 10295
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 10293 10300
imp 10301 89
imp 10302 89
imp 10287 10303
imp 10304 89
imp 10305 89
imp 10272 10306
imp 10307 89
imp 10308 89
imp 248 10309
imp 10310 89
imp 10311 89
imp 232 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
* 1231 255
* 1482 889
* 10328 17
+ 10327 10329
= 5 10330
* 1231 17
* 889 255
+ 10332 10333
= 1 10334
imp 10335 89
imp 10331 10336
imp 10337 89
imp 10326 10338
imp 10263 10339
all 10340
all 10341
= 250 2125
imp 10343 89
all 10344
imp 10345 89
imp 10346 3075
all 10347
all 10348
all 10349
s 1418
* 10351 112
s 10352
= 1354 10353
imp 10354 89
all 10355
imp 10356 89
* 1 10353
+ 10358 290
= 127 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 10357 10364
imp 10365 89
* 10351 5
s 10367
= 1367 10368
imp 10369 89
all 10370
imp 10371 89
* 1 10368
+ 10373 262
= 17 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10372 10379
imp 10380 89
imp 10381 89
imp 10366 10382
imp 10383 89
imp 10384 89
imp 10350 10385
imp 10386 89
imp 10387 89
imp 248 10388
imp 10389 89
imp 10390 89
imp 232 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
+ 2669 2125
= 250 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 3075
all 10411
all 10412
all 10413
s 9441
* 10415 112
s 10416
= 934 10417
imp 10418 89
all 10419
imp 10420 89
* 1 10417
+ 10422 255
= 127 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10421 10428
imp 10429 89
* 10415 5
s 10431
= 951 10432
imp 10433 89
all 10434
imp 10435 89
* 1 10432
+ 10437 278
= 17 10438
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
imp 10436 10443
imp 10444 89
imp 10445 89
imp 10430 10446
imp 10447 89
imp 10448 89
imp 10414 10449
imp 10450 89
imp 10451 89
imp 248 10452
imp 10453 89
imp 10454 89
imp 232 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
* 1229 112
* 1420 1231
* 10471 17
+ 10470 10472
= 5 10473
* 1229 17
* 1231 112
+ 10475 10476
= 1 10477
imp 10478 89
imp 10474 10479
imp 10480 89
imp 10469 10481
imp 10405 10482
all 10483
all 10484
all 10485
spec 10486 112 1867
spec 10342 17 10487
spec 10224 5 10488
spec 10157 1 10489
mp 10071 10490 1867
mp 9294 10491 1867
mp 10050 1867 1867
intro 10493
intro 10494
mp 10051 10492 10495
intro 10496
dne 10497
subst 1879 5 10049 10498 3535
* 10149 1229
+ 10500 9076
= 10501 10040
mp 2804 1867 1867
intro 10503
intro 10504
mp 10051 10492 10505
intro 10506
dne 10507
subst 3542 1 2803 10508 3550
* 1231 10151
+ 10500 10510
+ 4433 10039
= 10511 10512
* 112 1231
* 889 17
+ 10514 10515
= 1 290
refl 262
law 10518
subst 10517 262 10516 1867 10519
* 127 1229
+ 10521 10476
* 891 10522
* 10038 1
+ 10523 10524
= 10511 10525
+ 112 4927
= 1 262
refl 255
law 10529
subst 10528 255 10527 1867 10530
= 10511 1
* 889 1231
* 288 10533
* 17 10534
* 884 889
* 17 10536
* 288 889
* 112 10538
* 884 1231
* 112 10540
+ 10539 10541
+ 10537 10542
+ 10535 10543
* 884 10516
* 10028 10527
+ 10545 10546
* 112 1229
+ 127 10548
* 10038 10549
+ 10523 10550
= 1 10551
= 10551 1
+ 10537 10541
+ 10535 10539
+ 10554 10555
* 891 1231
* 112 10557
* 891 1229
* 127 10559
+ 10558 10560
* 1231 1229
* 884 10562
* 112 10563
* 127 10540
+ 10564 10565
+ 10561 10566
= 10567 1
+ 10535 10542
+ 10537 10569
+ 10564 1
+ 10558 10571
+ 10558 1
+ 10564 10573
= 10572 10574
* 889 1229
* 127 10576
+ 10577 8
+ 10577 1
+ 5 10579
= 10578 10580
all 10581
spec 34 10537 1867
spec 10582 10535 10583
spec 10575 10542 10584
+ 10541 10555
+ 10537 10586
+ 10560 10566
+ 10558 10588
= 10589 10573
= 10588 1
+ 10541 10539
+ 10535 10592
+ 10560 10565
+ 10564 10594
= 10595 10571
+ 10560 1
+ 1 10560
= 10597 10598
spec 15 10541 1867
spec 10599 10539 10600
refl 10593
law 10602
subst 10596 10592 10542 10601 10603
+ 10560 10571
+ 10564 10597
= 10605 10606
* 889 1482
* 278 10608
+ 10609 8
+ 10609 1
+ 5 10611
= 10610 10612
all 10613
spec 34 10541 1867
spec 10614 10535 10615
spec 10607 10539 10616
subst 10591 10593 10569 10604 10617
refl 10587
law 10619
subst 10590 10586 10569 10618 10620
+ 10561 1
+ 10558 10597
= 10622 10623
+ 10577 5
+ 10625 1
= 10626 10578
all 10627
spec 23 10537 1867
spec 10628 10541 10629
spec 10624 10555 10630
subst 10568 10587 10570 10621 10631
subst 10568 10570 10544 10585 10632
+ 10554 10546
+ 10561 10550
= 10635 10622
= 10550 1
+ 4927 112
* 10538 10638
+ 10548 127
* 10540 10640
= 10641 1
* 10538 4927
* 10538 112
+ 10643 10644
* 10540 10548
* 10540 127
+ 10646 10647
= 10648 1
+ 10535 10644
+ 10564 10647
= 10651 10571
= 10647 1
* 112 889
* 288 10654
* 127 1231
* 884 10656
= 10657 1
* 3646 889
spec 4379 889 4380
* 2652 889
* 3686 1231
= 10662 9011
refl 10661
law 10664
subst 10663 2652 3646 3691 10665
= 1 10662
spec 4391 889 4392
subst 10667 10661 10655 10668 10665
subst 10658 10661 10659 10666 10669
subst 10658 10659 10539 10660 10670
* 889 112
* 288 10672
* 1231 127
* 884 10674
= 10675 3537
= 9076 9011
spec 66 889 1867
spec 10677 112 10678
refl 10673
law 10680
subst 10676 10672 10654 10679 10681
* 10540 1
* 884 9076
= 10683 10684
spec 4151 889 4152
spec 10685 112 10686
subst 10653 10673 10655 10682 10687
subst 10653 10655 10539 10671 10688
refl 10650
law 10690
subst 10652 10644 10539 10689 10691
+ 1 10647
= 10648 10693
= 10646 1
* 17 10533
* 288 10696
* 112 10562
* 884 10698
= 10699 1
* 289 10533
spec 4135 10533 4136
* 2657 10533
* 2797 10562
* 1 10562
= 10704 10705
refl 10703
law 10707
subst 10706 2657 289 3781 10708
= 1 10704
spec 4147 10533 4153
subst 10710 10703 10697 10711 10708
subst 10700 10703 10701 10709 10712
subst 10700 10701 10535 10702 10713
* 889 4927
* 288 10715
* 1231 10548
* 884 10717
= 10718 3537
= 10717 1
* 890 1231
* 10514 1
* 112 9076
= 10722 10723
spec 3712 889 3713
spec 10724 1231 10725
* 10515 1231
* 10476 1229
= 10728 9079
spec 10677 17 10678
refl 10727
law 10731
subst 10729 10515 890 10730 10732
= 1 10728
* 10476 1
* 1231 386
= 10735 10736
* 5161 1
* 1229 59
= 10738 10739
all 10740
spec 86 889 1867
spec 10741 17 10742
spec 10737 1231 10743
subst 10734 10727 10715 10744 10732
subst 10720 10727 10721 10733 10745
subst 10720 10721 10696 10726 10746
refl 10716
law 10748
subst 10719 10715 10696 10747 10749
spec 10685 4927 10686
subst 10695 10716 10697 10750 10751
subst 10695 10697 10535 10714 10752
refl 10645
law 10754
subst 10694 10643 10535 10753 10755
subst 10649 10650 10555 10692 10756
+ 10548 1
* 10540 10758
+ 10646 10683
= 10759 10760
* 10559 8
* 10559 5
* 10559 1
+ 10763 10764
= 10762 10765
all 10766
spec 74 10538 1867
spec 10767 4927 10768
spec 10761 112 10769
subst 10642 10645 10555 10757 10770
* 10538 10527
* 10540 10549
= 10773 10683
+ 1 127
= 128 10775
spec 15 112 1867
spec 10776 4927 10777
refl 10772
law 10779
subst 10774 10527 10638 10778 10780
* 1 10549
= 10550 10782
spec 10677 288 10678
refl 10546
law 10785
subst 10783 10028 10538 10784 10786
subst 10637 10772 10639 10781 10787
subst 10637 10639 10555 10771 10788
refl 10634
law 10790
subst 10636 10546 10555 10789 10791
+ 1 10550
= 10551 10793
= 10523 1
+ 890 10514
* 884 10796
+ 10514 10521
* 891 10798
= 10799 1
* 884 890
* 884 10514
+ 10801 10802
* 891 10514
* 891 10521
+ 10804 10805
= 10806 1
+ 10537 10802
+ 10558 10805
= 10809 10573
= 10805 1
* 3752 1231
* 127 891
* 10813 1
* 127 4433
= 10814 10815
spec 3629 884 3630
spec 10816 1231 10817
* 2797 1231
* 10147 1229
= 10820 9079
= 4433 8787
spec 66 884 1867
spec 10822 112 10823
refl 10819
law 10825
subst 10821 2797 3752 10824 10826
= 1 10820
* 10147 1
* 891 3613
= 10829 10830
* 4928 1
* 889 59
= 10832 10833
all 10834
spec 86 884 1867
spec 10835 112 10836
spec 10831 1231 10837
subst 10828 10819 10802 10838 10826
subst 10811 10819 10812 10827 10839
subst 10811 10812 10541 10818 10840
refl 10808
law 10842
subst 10810 10802 10541 10841 10843
+ 1 10805
= 10806 10845
= 10804 1
* 17 884
* 10848 889
* 112 891
* 10850 1
* 112 4433
= 10851 10852
spec 3712 884 3713
spec 10853 889 10854
* 2802 889
* 2994 1231
= 10857 9011
spec 10822 17 10823
refl 10856
law 10860
subst 10858 2802 10848 10859 10861
= 1 10857
* 2994 1
* 891 386
= 10864 10865
spec 10835 17 10836
spec 10866 889 10867
subst 10863 10856 10801 10868 10861
subst 10847 10856 10849 10862 10869
subst 10847 10849 10537 10855 10870
refl 10803
law 10872
subst 10846 10801 10537 10871 10873
subst 10807 10808 10554 10844 10874
+ 10514 1
* 891 10876
+ 10804 4433
= 10877 10878
* 889 8
+ 4928 9008
= 10880 10881
all 10882
spec 74 884 1867
spec 10883 890 10884
spec 10879 10514 10885
subst 10800 10803 10554 10875 10886
= 10523 4433
= 10522 1
+ 10514 890
+ 10521 1
+ 1 10521
= 10891 10892
spec 15 10514 1867
spec 10893 890 10894
= 10522 10891
refl 10516
law 10897
subst 10896 10515 890 10730 10898
subst 10889 10890 10796 10895 10899
refl 10545
law 10901
subst 10888 10516 10796 10900 10902
subst 10795 10797 10554 10887 10903
refl 10547
law 10905
subst 10794 10545 10554 10904 10906
subst 10553 10634 10556 10792 10907
subst 10553 10556 10544 10633 10908
subst 10552 10547 10544 10909 10906
+ 10535 10541
+ 10537 10539
+ 10911 10912
+ 10564 10560
+ 10558 10565
+ 10914 10915
= 10916 1
+ 10541 10912
+ 10535 10918
+ 10560 10915
+ 10564 10920
= 10921 10571
= 10920 1
+ 10537 10592
+ 10558 10594
= 10925 10573
refl 10924
law 10927
subst 10926 10592 10542 10601 10928
+ 10560 10573
= 10930 10623
spec 10614 10537 10615
spec 10931 10539 10932
subst 10923 10924 10543 10929 10933
refl 10919
law 10935
subst 10922 10918 10543 10934 10936
+ 10914 1
= 10938 10606
* 1229 1482
* 891 10940
* 127 10941
+ 10942 5
+ 10943 1
+ 10942 8
= 10944 10945
all 10946
spec 23 10535 1867
spec 10947 10541 10948
spec 10939 10912 10949
subst 10917 10919 10544 10937 10950
* 889 2803
+ 10911 10952
+ 10914 10510
= 10954 10938
= 10510 1
+ 10848 3646
* 889 10957
+ 10850 3648
* 1231 10959
= 10960 1
* 889 10848
* 889 3646
+ 10962 10963
* 1231 10850
* 1231 3648
+ 10965 10966
= 10967 1
+ 10537 10963
+ 10558 10966
= 10970 10573
= 10966 1
* 112 10028
* 127 10038
= 10974 3613
refl 10973
law 10976
subst 10975 10028 10538 10784 10977
* 10654 288
* 10656 1
* 127 9076
= 10980 10981
spec 3629 889 3630
spec 10982 288 10983
* 10672 288
* 10674 884
= 10986 3661
refl 10985
law 10988
subst 10987 10672 10654 10679 10989
= 1 10986
* 10674 1
* 1231 3613
= 10992 10993
spec 10741 112 10742
spec 10994 288 10995
subst 10991 10985 10963 10996 10989
subst 10972 10985 10979 10990 10997
subst 10972 10979 10973 10984 10998
subst 10972 10973 10539 10978 10999
refl 10969
law 11001
subst 10971 10963 10539 11000 11002
+ 1 10966
= 10967 11004
= 10965 1
* 889 884
* 17 11007
* 1231 891
* 112 11009
= 11010 386
spec 10677 884 10678
refl 11008
law 11013
subst 11011 11007 10536 11012 11014
* 890 884
spec 10724 884 10725
* 10515 884
* 10476 891
= 11019 8787
refl 11018
law 11021
subst 11020 10515 890 10730 11022
= 1 11019
spec 10737 884 10743
subst 11024 11018 10962 11025 11022
subst 11006 11018 11016 11023 11026
subst 11006 11016 11008 11017 11027
subst 11006 11008 10537 11015 11028
refl 10964
law 11030
subst 11005 10962 10537 11029 11031
subst 10968 10969 10912 11003 11032
+ 10850 1
* 1231 11034
+ 10965 9076
= 11035 11036
* 1229 8
+ 5161 9644
= 11038 11039
all 11040
spec 74 889 1867
spec 11041 10848 11042
spec 11037 3646 11043
subst 10961 10964 10912 11033 11044
= 10510 9076
= 10151 1
+ 10848 2652
+ 10850 3686
= 11049 11034
refl 11048
law 11051
subst 11050 2652 3646 3691 11052
+ 1 3686
= 10151 11054
refl 2803
law 11056
subst 11055 2802 10848 10859 11057
subst 11047 11048 10957 11053 11058
refl 10952
law 11060
subst 11046 2803 10957 11059 11061
subst 10956 10958 10912 11045 11062
refl 10953
law 11064
subst 10955 10952 10912 11063 11065
+ 1 10510
= 10511 11067
* 10049 1231
= 10500 1
* 17 10538
+ 11071 3752
* 11072 1231
+ 10541 10813
* 11074 1229
= 11075 1
* 11071 1231
+ 11077 10812
* 10541 1229
* 10813 1229
+ 11079 11080
= 11081 1
+ 10535 10812
+ 10564 11080
= 11084 10571
refl 11083
law 11086
subst 11085 10812 10541 10818 11087
+ 1 11080
= 11081 11089
= 11079 1
* 10538 1231
* 17 11092
* 10540 1229
* 112 11094
= 11095 386
spec 10685 1231 10686
refl 11093
law 11098
subst 11096 11092 10534 11097 11099
* 10541 1
* 112 10683
= 11101 11102
spec 3712 10538 3713
spec 11103 1231 11104
subst 11091 11093 10535 11100 11105
refl 11078
law 11107
subst 11090 11077 10535 11106 11108
subst 11082 11083 10911 11088 11109
* 11074 1
+ 11101 10814
= 11111 11112
+ 10560 5
* 11114 1
* 10560 1
+ 11116 59
= 11115 11117
all 11118
spec 80 11071 1867
spec 11119 3752 11120
spec 11113 1231 11121
subst 11076 11078 10911 11110 11122
= 10500 9079
= 10149 1
+ 3752 11071
+ 10813 1
+ 1 10813
= 11127 11128
spec 15 3752 1867
spec 11129 11071 11130
+ 3752 10048
+ 10813 10148
= 11133 11127
= 10148 1
* 10538 17
* 10540 112
= 11137 1
* 288 890
= 10802 1
* 289 889
spec 4135 889 4136
* 2657 889
= 10819 9011
refl 11143
law 11145
subst 11144 2657 289 3781 11146
= 1 10819
spec 4147 889 4153
subst 11148 11143 11139 11149 11146
subst 11140 11143 11141 11147 11150
subst 11140 11141 11071 11142 11151
* 288 10515
* 884 10476
= 11154 3537
refl 11153
law 11156
subst 11155 10515 890 10730 11157
spec 10685 17 10686
subst 11138 11153 11139 11158 11159
subst 11138 11139 11071 11152 11160
= 10148 1582
refl 10048
law 11163
subst 11162 10028 10538 10784 11164
subst 11135 11136 11071 11161 11165
refl 11132
law 11167
subst 11134 10048 11071 11166 11168
+ 1 10148
= 10149 11170
refl 10049
law 11172
subst 11171 2797 3752 10824 11173
subst 11125 11132 11126 11169 11174
subst 11125 11126 11072 11131 11175
refl 11069
law 11177
subst 11124 10049 11072 11176 11178
subst 11070 11073 10911 11123 11179
+ 11069 10952
refl 11181
law 11182
subst 11068 11069 10911 11180 11183
subst 10532 10953 10913 11066 11184
subst 10532 10913 10544 10951 11185
subst 10532 10544 10547 10910 11186
subst 10526 10527 255 10531 11187
subst 10513 10516 262 10520 11188
subst 10502 2803 1 10509 11189
subst 10047 10049 5 10499 11190
subst 10041 9009 278 10045 11191
mp 10031 1867 11192
* 891 262
* 884 290
+ 11194 11195
= 1 11196
= 1 278
refl 127
law 11199
subst 11198 127 9012 1867 11200
+ 1 1248
= 11202 11196
+ 10149 9079
= 11204 11196
* 10151 1229
+ 10149 11206
+ 11194 3537
= 11207 11208
* 884 10522
+ 4433 11210
= 11207 11211
= 11207 1
* 17 10540
* 288 1231
* 112 11215
+ 11216 3752
+ 11214 11217
+ 11071 11218
* 884 10527
* 288 10516
+ 11220 11221
* 891 10549
+ 11223 11210
= 1 11224
= 11224 1
+ 11214 3752
+ 11071 11216
+ 11227 11228
* 112 10559
+ 11230 10813
* 884 1229
* 127 11232
+ 10541 11233
+ 11231 11234
= 11235 1
+ 11071 11217
+ 11214 11237
+ 10541 1
+ 11230 11239
+ 11230 1
+ 10541 11241
= 11240 11242
* 127 10608
+ 11244 8
+ 11244 1
+ 5 11246
= 11245 11247
all 11248
spec 34 11214 1867
spec 11249 11071 11250
spec 11243 11217 11251
+ 3752 11228
+ 11214 11253
+ 10813 11234
+ 11230 11255
= 11256 11241
= 11255 1
+ 3752 11216
+ 11071 11259
+ 10813 11233
+ 10541 11261
= 11262 11239
spec 11129 11216 11130
refl 11260
law 11265
subst 11263 11259 11217 11264 11266
+ 10813 11239
+ 10541 11127
= 11268 11269
* 278 889
+ 11271 8
+ 11271 1
+ 5 11273
= 11272 11274
all 11275
spec 34 3752 1867
spec 11276 11071 11277
spec 11270 11216 11278
subst 11258 11260 11237 11267 11279
refl 11254
law 11281
subst 11257 11253 11237 11280 11282
+ 11231 1
+ 11230 11127
= 11284 11285
+ 11244 5
+ 11287 1
= 11288 11245
all 11289
spec 23 11214 1867
spec 11290 3752 11291
spec 11286 11228 11292
subst 11236 11254 11238 11283 11293
subst 11236 11238 11219 11252 11294
+ 11227 11221
+ 11231 11210
= 11297 11284
= 11210 1
* 288 10796
* 884 10798
= 11301 1
* 288 10514
+ 11139 11303
* 884 10521
+ 10802 11305
= 11306 1
+ 11071 11303
+ 10541 11305
= 11309 11239
= 11305 1
* 3646 1231
spec 4379 1231 4380
* 2652 1231
* 3686 1229
= 11315 9079
refl 11314
law 11317
subst 11316 2652 3646 3691 11318
= 1 11315
spec 4391 1231 4392
subst 11320 11314 11303 11321 11318
subst 11311 11314 11312 11319 11322
subst 11311 11312 11216 11313 11323
refl 11308
law 11325
subst 11310 11303 11216 11324 11326
+ 1 11305
= 11306 11328
refl 11304
law 11330
subst 11329 11139 11071 11152 11331
subst 11307 11308 11228 11327 11332
* 884 10876
+ 10802 3537
= 11334 11335
spec 4436 890 4437
spec 11336 10514 11337
subst 11302 11304 11228 11333 11338
= 11210 3537
refl 11221
law 11341
subst 11340 10516 10796 10900 11342
subst 11299 11300 11228 11339 11343
refl 11296
law 11345
subst 11298 11221 11228 11344 11346
+ 1 11210
= 11224 11348
= 11223 1
* 884 10638
* 891 10640
= 11352 1
* 884 4927
+ 11354 2797
* 891 10548
+ 11356 10147
= 11357 1
+ 11214 2797
+ 11230 10147
= 11360 11241
refl 11359
law 11362
subst 11361 2797 3752 10824 11363
+ 1 10147
= 11357 11365
= 11356 1
* 10848 1231
spec 10853 1231 10854
* 2802 1231
* 2994 1229
= 11371 9079
refl 11370
law 11373
subst 11372 2802 10848 10859 11374
= 1 11371
spec 10866 1231 10867
subst 11376 11370 11354 11377 11374
subst 11367 11370 11368 11375 11378
subst 11367 11368 11214 11369 11379
refl 11355
law 11381
subst 11366 11354 11214 11380 11382
subst 11358 11359 11227 11364 11383
* 891 10758
+ 11356 4433
= 11385 11386
spec 10883 4927 10884
spec 11387 112 11388
subst 11353 11355 11227 11384 11389
= 11223 4433
refl 11220
law 11392
subst 11391 10527 10638 10778 11393
subst 11350 11351 11227 11390 11394
refl 11222
law 11396
subst 11349 11220 11227 11395 11397
subst 11226 11296 11229 11347 11398
subst 11226 11229 11219 11295 11399
subst 11225 11222 11219 11400 11397
+ 11214 11216
+ 11072 11402
+ 11230 11233
+ 11074 11404
= 11405 1
+ 3752 11402
+ 11071 11407
+ 10813 11404
+ 10541 11409
= 11410 11239
= 11409 1
+ 11214 11259
+ 11230 11261
= 11414 11241
refl 11413
law 11416
subst 11415 11259 11217 11264 11417
+ 10813 11241
= 11419 11285
spec 11276 11214 11277
spec 11420 11216 11421
subst 11412 11413 11218 11418 11422
refl 11408
law 11424
subst 11411 11407 11218 11423 11425
+ 11074 1
= 11427 11269
+ 11114 1
+ 10560 8
= 11429 11430
all 11431
spec 23 11071 1867
spec 11432 3752 11433
spec 11428 11402 11434
subst 11406 11408 11219 11426 11435
* 2803 1231
+ 11072 11437
+ 11074 11206
= 11439 11427
= 11206 1
* 10957 1231
* 10959 1229
= 11443 1
+ 11368 11312
* 10850 1229
* 3648 1229
+ 11446 11447
= 11448 1
+ 11214 11312
+ 11230 11447
= 11451 11241
refl 11450
law 11453
subst 11452 11312 11216 11313 11454
+ 1 11447
= 11448 11456
refl 11445
law 11458
subst 11457 11368 11214 11369 11459
subst 11449 11450 11402 11455 11460
* 10959 1
+ 10851 4377
= 11462 11463
* 127 889
+ 11465 5
* 11466 1
* 11465 1
+ 11468 59
= 11467 11469
all 11470
spec 80 10848 1867
spec 11471 3646 11472
spec 11464 1231 11473
subst 11444 11445 11402 11461 11474
= 11206 9079
refl 11437
law 11477
subst 11476 2803 10957 11059 11478
subst 11441 11442 11402 11475 11479
refl 11438
law 11481
subst 11440 11437 11402 11480 11482
+ 1 11206
= 11207 11484
+ 10049 11437
refl 11486
law 11487
subst 11485 10049 11072 11176 11488
subst 11213 11438 11403 11483 11489
subst 11213 11403 11219 11436 11490
subst 11213 11219 11222 11401 11491
subst 11212 10527 255 10531 11492
subst 11209 10516 262 10520 11493
subst 11205 2803 1 10509 11494
subst 11203 10049 5 10499 11495
subst 11197 9012 127 11201 11496
mp 10034 11193 11497
intro 11498
intro 11499
mp 9296 1867 1867
intro 11501
intro 11502
mp 9298 1867 11503
intro 11504
dne 11505
mp 9296 11500 11506
intro 11507
mp 9295 1867 1867
intro 11509
intro 11510
mp 9298 1867 11511
intro 11512
dne 11513
mp 9295 11508 11514
intro 11515
mp 9299 1867 1867
intro 11517
intro 11518
mp 9301 1867 11519
intro 11520
dne 11521
mp 9299 11516 11522
intro 11523
mp 9294 1867 1867
intro 11525
intro 11526
mp 9301 1867 11527
intro 11528
dne 11529
mp 9294 11524 11530
intro 11531
mp 9302 11532 1867
mp 10037 1867 11533
intro 11534
gen 11535
mp 9304 1867 11536
intro 11537
dne 11538
mp 10027 1867 11539
intro 11540
gen 11541
mp 9307 10018 11542
intro 11543
dne 11544
intro 11545
mp 8789 1867 1867
intro 11547
intro 11548
mp 8791 1867 11549
intro 11550
dne 11551
mp 8789 11546 11552
intro 11553
mp 8786 1867 1867
intro 11555
intro 11556
mp 8791 1867 11557
intro 11558
dne 11559
mp 8786 11554 11560
intro 11561
mp 8792 1867 1867
intro 11563
intro 11564
mp 8794 1867 11565
intro 11566
dne 11567
mp 8792 11562 11568
intro 11569
mp 8784 1867 1867
intro 11571
intro 11572
mp 8794 1867 11573
intro 11574
dne 11575
mp 8784 11570 11576
intro 11577
mp 8795 11578 1867
mp 9229 1867 11579
intro 11580
gen 11581
mp 8797 1867 11582
intro 11583
dne 11584
mp 9219 1867 11585
intro 11586
gen 11587
mp 8800 9209 11588
intro 11589
dne 11590
intro 11591
intro 11592
gen 11593
gen 11594
gen 11595
gen 11596
intro 11597
gen 11598
mp 7915 8760 11599
intro 11600
gen 11601
gen 11602
gen 11603
gen 11604
gen 11605
mp 1571 7790 11606
intro 11607
imp 5282 7822
imp 11609 89
imp 11610 89
imp 248 11611
imp 11612 89
imp 11613 89
imp 232 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 5337 1408
imp 11628 11629
all 11630
all 11631
all 11632
all 11633
imp 1414 11634
all 11635
imp 4968 7947
imp 11637 89
imp 11638 89
imp 248 11639
imp 11640 89
imp 11641 89
imp 232 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 4988 1408
imp 11656 11657
all 11658
all 11659
all 11660
all 11661
ind 1414
= 127 1
imp 254 1268
all 11665
all 11666
all 11667
imp 11668 4902
imp 11669 89
imp 11670 89
imp 248 11671
imp 11672 89
imp 11673 89
imp 232 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11688 4925
imp 254 5197
all 11690
all 11691
all 11692
imp 11693 1148
imp 11694 89
imp 11695 89
imp 248 11696
imp 11697 89
imp 11698 89
imp 232 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 1171
all 11714
+ 5338 1080
s 11716
+ 11717 1
= 11718 297
imp 11719 89
all 11720
imp 11721 89
+ 302 11716
= 262 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11722 11728
imp 11729 89
imp 11730 5371
imp 11731 89
imp 287 11732
imp 271 11733
imp 254 11734
all 11735
all 11736
all 11737
imp 11738 1148
imp 11739 89
imp 11740 89
imp 248 11741
imp 11742 89
imp 11743 89
imp 232 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 1171
all 11759
all 11760
spec 1175 278 1867
spec 11761 127 11762
spec 11715 5 11763
spec 11689 1 11764
mp 4988 11765 1867
mp 1170 11766 5044
intro 11767
dne 11768
subst 1879 5 51 11769 3535
imp 11668 8070
imp 11771 89
imp 11772 89
imp 248 11773
imp 11774 89
imp 11775 89
imp 232 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 8093
spec 11715 112 11763
spec 11791 17 11792
mp 11656 11793 1867
mp 8051 11794 8174
intro 11795
dne 11796
subst 11664 51 5 11770 11797
mp 1404 1867 11798
= 112 1
mp 1170 11766 5053
intro 11801
dne 11802
subst 3542 1 0 11803 3550
mp 8051 11794 8184
intro 11805
dne 11806
subst 11800 0 1 11804 11807
mp 1405 11799 11808
intro 11809
intro 11810
intro 11811
gen 11812
gen 11813
gen 11814
gen 11815
mp 11662 11663 11816
= 278 5429
= 127 5432
imp 11819 89
imp 11818 11820
imp 11821 89
imp 11822 89
imp 5427 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 8804 5197
all 11831
all 11832
all 11833
imp 11834 8843
imp 11835 89
imp 11836 89
imp 248 11837
imp 11838 89
imp 11839 89
imp 232 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 8252 8882
imp 11855 89
imp 11856 89
imp 248 11857
imp 11858 89
imp 11859 89
imp 232 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
= 255 5493
imp 11875 5498
imp 11876 89
imp 11877 89
imp 11874 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 11854 11886
imp 8924 5375
all 11888
all 11889
all 11890
imp 11891 8963
imp 11892 89
imp 11893 89
imp 248 11894
imp 11895 89
imp 11896 89
imp 232 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
+ 5599 1841
= 112 11912
imp 11913 5604
imp 11914 89
imp 11915 89
imp 1840 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11911 11924
all 11925
imp 995 1457
all 11927
all 11928
all 11929
imp 11930 1204
imp 11931 89
imp 11932 89
imp 248 11933
imp 11934 89
imp 11935 89
imp 232 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 1228 1990
all 11951
all 11952
all 11953
imp 11954 1307
imp 11955 89
imp 11956 89
imp 248 11957
imp 11958 89
imp 11959 89
imp 232 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
= 112 8785
= 17 8788
imp 11976 89
imp 11975 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11950 11988
all 11989
all 11990
+ 1616 892
s 11992
+ 11993 1
= 11994 297
imp 11995 89
all 11996
imp 11997 89
+ 302 11992
= 262 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11998 12004
imp 12005 89
imp 12006 1649
imp 12007 89
imp 287 12008
imp 271 12009
imp 995 12010
all 12011
all 12012
all 12013
imp 12014 1204
imp 12015 89
imp 12016 89
imp 248 12017
imp 12018 89
imp 12019 89
imp 232 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
+ 2126 1232
s 12035
+ 12036 1
= 12037 297
imp 12038 89
all 12039
imp 12040 89
+ 302 12035
= 262 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 12041 12047
imp 12048 89
imp 12049 2159
imp 12050 89
imp 287 12051
imp 271 12052
imp 1228 12053
all 12054
all 12055
all 12056
imp 12057 1307
imp 12058 89
imp 12059 89
imp 248 12060
imp 12061 89
imp 12062 89
imp 232 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
+ 908 1329
= 112 12078
imp 12079 8908
imp 12080 89
imp 12081 89
imp 12077 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12034 12090
all 12091
all 12092
all 12093
spec 1351 255 1867
spec 12094 278 12095
spec 11991 127 12096
spec 11926 112 12097
spec 11887 17 12098
mp 11628 12099 1867
= 127 17
imp 1404 89
imp 12101 12102
imp 12103 89
= 278 112
imp 12101 89
imp 12105 12106
imp 12107 89
= 278 11912
= 127 5602
imp 12110 89
imp 12109 12111
imp 12112 89
imp 12113 89
imp 1840 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
= 1354 8931
imp 12122 89
all 12123
imp 12124 89
+ 8936 290
= 127 12126
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
imp 12125 12131
imp 12132 89
= 1367 8946
imp 12134 89
all 12135
imp 12136 89
+ 8951 262
= 17 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12145 89
imp 12133 12146
imp 12147 89
imp 12148 89
imp 11891 12149
imp 12150 89
imp 12151 89
imp 248 12152
imp 12153 89
imp 12154 89
imp 232 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
= 250 2351
imp 12170 89
all 12171
imp 12172 89
imp 12173 1457
all 12174
all 12175
all 12176
s 1723
* 12178 112
s 12179
= 1675 12180
imp 12181 89
all 12182
imp 12183 89
* 1 12180
+ 12185 288
= 127 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12184 12191
imp 12192 89
* 12178 5
s 12194
= 951 12195
imp 12196 89
all 12197
imp 12198 89
* 1 12195
+ 12200 278
= 17 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12199 12206
imp 12207 89
imp 12208 89
imp 12193 12209
imp 12210 89
imp 12211 89
imp 12177 12212
imp 12213 89
imp 12214 89
imp 248 12215
imp 12216 89
imp 12217 89
imp 232 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
= 255 8785
imp 12233 11977
imp 12234 89
imp 12235 89
imp 8448 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12232 12244
= 250 2533
imp 12246 89
all 12247
imp 12248 89
imp 12249 1653
all 12250
all 12251
all 12252
s 1786
* 12254 112
s 12255
= 934 12256
imp 12257 89
all 12258
imp 12259 89
* 1 12256
+ 12261 255
= 127 12262
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 12260 12267
imp 12268 89
* 12254 5
s 12270
= 951 12271
imp 12272 89
all 12273
imp 12274 89
* 1 12271
+ 12276 278
= 17 12277
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 12275 12282
imp 12283 89
imp 12284 89
imp 12269 12285
imp 12286 89
imp 12287 89
imp 12253 12288
imp 12289 89
imp 12290 89
imp 248 12291
imp 12292 89
imp 12293 89
imp 232 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
= 112 8903
imp 12309 8908
imp 12310 89
imp 12311 89
imp 8542 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12308 12320
all 12321
imp 995 1990
all 12323
all 12324
all 12325
imp 12326 1204
imp 12327 89
imp 12328 89
imp 248 12329
imp 12330 89
imp 12331 89
imp 232 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 8591 9017
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12346 12354
all 12355
all 12356
+ 2126 892
s 12358
+ 12359 1
= 12360 297
imp 12361 89
all 12362
imp 12363 89
+ 302 12358
= 262 12365
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12364 12370
imp 12371 89
imp 12372 2159
imp 12373 89
imp 287 12374
imp 271 12375
imp 995 12376
all 12377
all 12378
all 12379
imp 12380 1204
imp 12381 89
imp 12382 89
imp 248 12383
imp 12384 89
imp 12385 89
imp 232 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
+ 1248 1329
= 112 12401
imp 12402 9082
imp 12403 89
imp 12404 89
imp 8660 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12400 12413
all 12414
all 12415
all 12416
spec 1351 290 1867
spec 12417 262 12418
spec 12357 255 12419
spec 12322 112 12420
spec 12245 17 12421
mp 12169 12422 1867
= 255 127
imp 12105 89
imp 12424 12425
imp 12426 89
= 262 278
imp 12424 89
imp 12428 12429
imp 12430 89
= 290 1
+ 3752 2657
+ 10813 2797
= 12434 1
subst 10042 278 11912 1867 10044
+ 8787 2797
= 12437 1081
imp 8380 10091
imp 12439 89
imp 12440 89
imp 248 12441
imp 12442 89
imp 12443 89
imp 232 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
= 1367 2170
imp 12459 89
all 12460
imp 12461 89
+ 2175 262
= 127 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12470 3916
imp 12471 89
imp 12472 89
imp 8380 12473
imp 12474 89
imp 12475 89
imp 248 12476
imp 12477 89
imp 12478 89
imp 232 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 11800 89
imp 12101 12494
imp 12495 89
imp 12493 12496
imp 12458 12497
imp 8459 10189
imp 12499 89
imp 12500 89
imp 248 12501
imp 12502 89
imp 12503 89
imp 232 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
= 278 5
imp 11664 89
imp 12519 12520
imp 12521 89
imp 8542 12522
imp 12518 12523
all 12524
imp 2489 2345
all 12526
all 12527
all 12528
imp 12529 10243
imp 12530 89
imp 12531 89
imp 248 12532
imp 12533 89
imp 12534 89
imp 232 12535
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
imp 12546 89
all 12547
imp 12548 89
= 934 2535
imp 12550 89
all 12551
imp 12552 89
+ 2540 255
= 127 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12553 12559
imp 12560 89
= 951 2550
imp 12562 89
all 12563
imp 12564 89
+ 2555 278
= 17 12566
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 12565 12571
imp 12572 89
imp 12573 89
imp 12561 12574
imp 12575 89
imp 12576 89
imp 12529 12577
imp 12578 89
imp 12579 89
imp 248 12580
imp 12581 89
imp 12582 89
imp 232 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
= 255 5
imp 12598 1406
imp 12599 89
imp 12597 12600
imp 12549 12601
all 12602
all 12603
imp 10346 2528
all 12605
all 12606
all 12607
imp 12608 10385
imp 12609 89
imp 12610 89
imp 248 12611
imp 12612 89
imp 12613 89
imp 232 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
= 934 10353
imp 12629 89
all 12630
imp 12631 89
+ 10358 255
= 127 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
= 951 10368
imp 12641 89
all 12642
imp 12643 89
+ 10373 278
= 17 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
imp 12644 12650
imp 12651 89
imp 12652 89
imp 12640 12653
imp 12654 89
imp 12655 89
imp 12608 12656
imp 12657 89
imp 12658 89
imp 248 12659
imp 12660 89
imp 12661 89
imp 232 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 1408
imp 12628 12677
all 12678
all 12679
all 12680
spec 12681 112 1867
spec 12604 17 12682
spec 12525 5 12683
spec 12498 1 12684
mp 8373 12685 1867
mp 1840 12686 1867
mp 1404 1867 1867
intro 12688
intro 12689
mp 1407 12687 12690
intro 12691
dne 12692
subst 5635 112 5 12693 5637
+ 1079 3537
= 12695 1081
mp 1405 1867 1867
intro 12697
intro 12698
mp 1407 12687 12699
intro 12700
dne 12701
subst 5645 17 1 12702 5647
refl 11912
law 12704
subst 12696 1 17 12703 12705
subst 12438 5 112 12694 12706
subst 12435 11912 278 12436 12707
subst 12432 12433 278 12708 1867
mp 12428 1867 12709
= 262 1
+ 112 10848
+ 127 10850
= 12713 1
subst 11198 127 5602 1867 11200
+ 1 10850
= 12716 1097
+ 17 8787
= 12718 1097
refl 5602
law 12720
subst 12719 1 17 12703 12721
subst 12717 5 112 12694 12722
subst 12714 5602 127 12715 12723
subst 12711 12712 127 12724 1867
mp 12424 12710 12725
intro 12726
intro 12727
mp 12110 1867 1867
intro 12729
intro 12730
mp 12112 1867 12731
intro 12732
dne 12733
mp 12110 12728 12734
intro 12735
mp 12109 1867 1867
intro 12737
intro 12738
mp 12112 1867 12739
intro 12740
dne 12741
mp 12109 12736 12742
intro 12743
mp 12113 1867 1867
intro 12745
intro 12746
mp 12115 1867 12747
intro 12748
dne 12749
mp 12113 12744 12750
intro 12751
mp 1840 1867 1867
intro 12753
intro 12754
mp 12115 1867 12755
intro 12756
dne 12757
mp 1840 12752 12758
intro 12759
mp 12116 12760 1867
mp 12431 1867 12761
intro 12762
gen 12763
mp 12118 1867 12764
intro 12765
dne 12766
mp 12427 1867 12767
intro 12768
gen 12769
mp 12121 12423 12770
intro 12771
dne 12772
intro 12773
mp 11819 1867 1867
intro 12775
intro 12776
mp 11821 1867 12777
intro 12778
dne 12779
mp 11819 12774 12780
intro 12781
mp 11818 1867 1867
intro 12783
intro 12784
mp 11821 1867 12785
intro 12786
dne 12787
mp 11818 12782 12788
intro 12789
mp 11822 1867 1867
intro 12791
intro 12792
mp 11824 1867 12793
intro 12794
dne 12795
mp 11822 12790 12796
intro 12797
mp 5427 1867 1867
intro 12799
intro 12800
mp 11824 1867 12801
intro 12802
dne 12803
mp 5427 12798 12804
intro 12805
mp 11825 12806 1867
mp 12108 1867 12807
intro 12808
gen 12809
mp 11827 1867 12810
intro 12811
dne 12812
mp 12104 1867 12813
intro 12814
gen 12815
mp 11830 12100 12816
intro 12817
dne 12818
intro 12819
intro 12820
gen 12821
gen 12822
gen 12823
gen 12824
intro 12825
gen 12826
mp 11636 11817 12827
gen 12828
gen 12829
mp 1417 11608 12830
intro 12831
= 112 5260
imp 12833 89
imp 5258 12834
imp 12835 89
imp 12836 89
imp 5255 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 11830 89
= 278 5496
imp 12847 89
imp 11875 12848
imp 12849 89
imp 12850 89
imp 11874 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
= 262 11912
= 255 5602
imp 12861 89
imp 12860 12862
imp 12863 89
imp 12864 89
imp 1840 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
* 1353 127
s 12874
= 7 12875
imp 12876 89
all 12877
imp 12878 89
* 1 12875
+ 12880 5
= 278 12881
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 12879 12886
imp 12887 89
imp 12888 89
all 12889
= 7 527
imp 12891 89
all 12892
imp 12893 89
* 1 527
+ 12895 5
= 255 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12894 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
= 262 465
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 454 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
all 12916
spec 482 112 1867
spec 12917 17 12918
spec 12906 255 12919
= 290 8785
= 262 8788
imp 12922 89
imp 12921 12923
imp 12924 89
imp 12925 89
imp 8448 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
= 7 1275
imp 12935 89
all 12936
imp 12937 89
+ 1280 5
= 127 12939
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 12938 12944
imp 12945 89
imp 12946 89
all 12947
imp 873 89
all 12949
imp 12950 89
= 255 465
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 454 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
all 12961
spec 482 17 1867
spec 12962 5 12963
spec 12951 262 12964
= 288 8903
= 290 8906
imp 12967 89
imp 12966 12968
imp 12969 89
imp 12970 89
imp 8542 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
= 290 12695
= 262 12718
imp 12981 89
imp 12980 12982
imp 12983 89
imp 12984 89
imp 12493 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
spec 12977 5 1867
spec 12988 1 1867
= 288 225
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 223 12997
imp 12998 89
= 889 264
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 261 13004
imp 13005 89
= 889 1429
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
imp 1428 13011
imp 13012 89
imp 13013 1453
imp 13014 89
imp 287 13015
imp 13006 13016
imp 1718 13017
all 13018
all 13019
all 13020
= 951 1725
imp 13022 89
all 13023
imp 13024 89
+ 1730 278
= 288 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13025 13031
imp 13032 89
= 703 1740
imp 13034 89
all 13035
imp 13036 89
+ 1745 127
= 17 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13037 13043
imp 13044 89
imp 13045 89
imp 13033 13046
imp 13047 89
imp 13048 89
imp 13021 13049
imp 13050 89
imp 13051 89
imp 248 13052
imp 13053 89
imp 13054 89
imp 12999 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
spec 1838 278 1867
* 51 262
s 13068
= 217 13069
imp 13070 89
all 13071
imp 13072 89
* 1 13069
+ 13074 51
= 290 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13073 13080
imp 13081 89
* 249 884
s 13083
= 169 13084
imp 13085 89
all 13086
imp 13087 89
* 1 13084
+ 13089 17
= 891 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13088 13095
imp 13096 89
* 295 884
s 13098
= 5342 13099
imp 13100 89
all 13101
imp 13102 89
* 1 13099
+ 13104 5340
= 891 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 13103 13110
imp 13111 89
imp 13112 5371
imp 13113 89
imp 287 13114
imp 13097 13115
imp 1614 13116
all 13117
all 13118
all 13119
* 1659 262
s 13121
= 703 13122
imp 13123 89
all 13124
imp 13125 89
* 1 13122
+ 13127 127
= 290 13128
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 13126 13133
imp 13134 89
= 250 1677
imp 13136 89
all 13137
imp 13138 89
+ 1682 112
= 17 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 13139 13145
imp 13146 89
imp 13147 89
imp 13135 13148
imp 13149 89
imp 13150 89
imp 13120 13151
imp 13152 89
imp 13153 89
imp 248 13154
imp 13155 89
imp 13156 89
imp 13082 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
spec 13064 127 1867
* 51 255
s 13167
= 217 13168
imp 13169 89
all 13170
imp 13171 89
* 1 13168
+ 13173 51
= 262 13174
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 13172 13179
imp 13180 89
= 278 241
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 239 13186
imp 13187 89
* 249 288
s 13189
= 169 13190
imp 13191 89
all 13192
imp 13193 89
* 1 13190
+ 13195 17
= 884 13196
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 13194 13201
imp 13202 89
= 290 280
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 277 13208
imp 13209 89
* 295 288
s 13211
= 5164 13212
imp 13213 89
all 13214
imp 13215 89
* 1 13212
+ 13217 5162
= 884 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 13216 13223
imp 13224 89
= 290 5185
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 5184 13230
imp 13231 89
imp 13232 89
imp 13225 13233
imp 13234 89
imp 13210 13235
imp 13203 13236
imp 5159 13237
all 13238
all 13239
all 13240
* 991 255
s 13242
= 250 13243
imp 13244 89
all 13245
imp 13246 89
* 1 13243
+ 13248 112
= 262 13249
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 13247 13254
imp 13255 89
= 169 5218
imp 13257 89
all 13258
imp 13259 89
+ 5223 17
= 278 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13260 13266
imp 13267 89
imp 13268 89
imp 13256 13269
imp 13270 89
imp 13271 89
imp 13241 13272
imp 13273 89
imp 13274 89
imp 13188 13275
imp 13276 89
imp 13277 89
imp 13181 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
spec 13163 112 1867
* 51 278
s 13285
= 217 13286
imp 13287 89
all 13288
imp 13289 89
* 1 13286
+ 13291 51
= 255 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13290 13297
imp 13298 89
= 233 219
imp 13300 89
all 13301
imp 13302 89
+ 224 0
= 127 13304
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 13303 13309
imp 13310 89
* 249 290
s 13312
= 169 13313
imp 13314 89
all 13315
imp 13316 89
* 1 13313
+ 13318 17
= 288 13319
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 13317 13324
imp 13325 89
= 7 257
imp 13327 89
all 13328
imp 13329 89
+ 263 5
= 262 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13330 13336
imp 13337 89
* 295 290
s 13339
= 1235 13340
imp 13341 89
all 13342
imp 13343 89
* 1 13340
+ 13345 1233
= 288 13346
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 13344 13351
imp 13352 89
= 1251 297
imp 13354 89
all 13355
imp 13356 89
+ 302 1249
= 262 13358
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
imp 13357 13363
imp 13364 89
imp 13365 89
imp 13353 13366
imp 13367 89
imp 13338 13368
imp 13326 13369
imp 1228 13370
all 13371
all 13372
all 13373
* 1273 278
s 13375
= 169 13376
imp 13377 89
all 13378
imp 13379 89
* 1 13376
+ 13381 17
= 255 13382
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 13380 13387
imp 13388 89
imp 13389 12947
imp 13390 89
imp 13391 89
imp 13374 13392
imp 13393 89
imp 13394 89
imp 13311 13395
imp 13396 89
imp 13397 89
imp 13299 13398
imp 13399 89
spec 13281 17 1867
mp 13299 1867 1867
mp 13311 1867 1867
= 703 1786
imp 13404 89
all 13405
imp 13406 89
* 702 288
s 13408
= 250 13409
imp 13410 89
all 13411
imp 13412 89
* 1 13409
+ 13414 112
= 884 13415
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 13413 13420
imp 13421 89
* 702 262
s 13423
= 7 13424
imp 13425 89
all 13426
imp 13427 89
* 1 13424
+ 13429 5
= 290 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13428 13435
imp 13436 89
* 112 1482
+ 13438 5161
s 13439
+ 13440 1
s 702
* 13442 288
s 13443
= 13441 13444
imp 13445 89
all 13446
imp 13447 89
* 1 13444
+ 13449 13439
= 884 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13448 13455
imp 13456 89
+ 112 5177
s 13458
+ 13459 1
* 13442 262
s 13461
= 13460 13462
imp 13463 89
all 13464
imp 13465 89
* 1 13462
+ 13467 13458
= 290 13468
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 13466 13473
imp 13474 89
imp 13475 89
imp 13457 13476
imp 13477 89
imp 13437 13478
imp 13422 13479
imp 13407 13480
= 951 2168
imp 13482 89
all 13483
imp 13484 89
* 704 884
s 13486
= 169 13487
imp 13488 89
all 13489
imp 13490 89
* 1 13487
+ 13492 17
= 891 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13491 13498
imp 13499 89
* 704 290
s 13501
= 7 13502
imp 13503 89
all 13504
imp 13505 89
* 1 13502
+ 13507 5
= 288 13508
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 13506 13513
imp 13514 89
s 704
* 13516 884
s 13517
= 5342 13518
imp 13519 89
all 13520
imp 13521 89
* 1 13518
+ 13523 5340
= 891 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13522 13529
imp 13530 89
* 13516 290
s 13532
= 5358 13533
imp 13534 89
all 13535
imp 13536 89
* 1 13533
+ 13538 5356
= 288 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13537 13544
imp 13545 89
imp 13546 89
imp 13531 13547
imp 13548 89
imp 13515 13549
imp 13500 13550
imp 13485 13551
all 13552
* 249 891
s 13554
= 169 13555
imp 13556 89
all 13557
imp 13558 89
* 1 13555
+ 13560 17
= 889 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13559 13566
imp 13567 89
= 7 13190
imp 13569 89
all 13570
imp 13571 89
+ 13195 5
= 884 13573
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 13572 13578
imp 13579 89
* 295 891
s 13581
= 1424 13582
imp 13583 89
all 13584
imp 13585 89
* 1 13582
+ 13587 1422
= 889 13588
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 13586 13593
imp 13594 89
= 1440 13212
imp 13596 89
all 13597
imp 13598 89
+ 13217 1438
= 884 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13599 13605
imp 13606 89
imp 13607 89
imp 13595 13608
imp 13609 89
imp 13580 13610
imp 13568 13611
imp 12173 13612
all 13613
all 13614
spec 13615 17 1867
spec 13553 5 13616
spec 13481 1 13617
+ 889 1
= 13619 1723
imp 13620 89
all 13621
imp 13622 89
= 703 1231
imp 13624 89
all 13625
imp 13626 89
+ 1231 1
= 13628 5
imp 13629 89
all 13630
imp 13631 89
= 703 5
imp 13633 89
all 13634
imp 13635 89
imp 13632 13636
imp 13627 13637
= 951 17
imp 13639 89
all 13640
imp 13641 89
= 951 5
imp 13643 89
all 13644
imp 13645 89
imp 108 13646
imp 13642 13647
all 13648
spec 125 168 1867
spec 13649 891 13650
spec 13638 1659 13651
mp 1228 13652 1867
spec 102 891 1867
mp 13623 13653 13654
mp 5278 13618 13655
mp 13326 13656 1867
mp 13338 13657 1867
intro 13658
intro 13659
intro 13660
gen 13661
gen 13662
gen 13663
mp 13374 1867 13664
mp 13389 1867 1867
mp 12946 13666 1867
intro 13667
mp 13391 13665 13668
intro 13669
mp 13394 13403 13670
intro 13671
mp 13397 13402 13672
intro 13673
mp 13400 13401 13674
intro 13675
mp 13283 13284 13676
intro 13677
mp 13165 13166 13678
intro 13679
mp 13066 13067 13680
intro 13681
mp 1840 1867 13682
* 5283 278
s 13684
= 1083 13685
imp 13686 89
all 13687
imp 13688 89
* 1 13685
+ 13690 1081
= 255 13691
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13689 13696
imp 13697 89
= 1354 13685
imp 13699 89
all 13700
imp 13701 89
+ 13690 290
= 255 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13702 13708
imp 13709 89
* 8809 255
s 13711
= 1675 13712
imp 13713 89
all 13714
imp 13715 89
* 1 13712
+ 13717 288
= 262 13718
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
imp 13716 13723
imp 13724 89
= 7 13712
imp 13726 89
all 13727
imp 13728 89
+ 13717 5
= 262 13730
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 13729 13735
imp 13736 89
imp 13737 12432
imp 13725 13738
* 8929 262
s 13740
= 169 13741
imp 13742 89
all 13743
imp 13744 89
* 1 13741
+ 13746 17
= 290 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13745 13752
imp 13753 89
= 7 13741
imp 13755 89
all 13756
imp 13757 89
+ 13746 5
= 290 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13758 13764
imp 13765 89
imp 13766 104
imp 13754 13767
all 13768
= 7 13313
imp 13770 89
all 13771
imp 13772 89
+ 13318 5
= 288 13774
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
imp 13773 13779
imp 13780 89
imp 13781 104
imp 13326 13782
all 13783
all 13784
= 884 605
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 604 13790
imp 13791 89
= 884 280
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 277 13797
imp 13798 89
imp 13799 104
imp 13792 13800
all 13801
all 13802
all 13803
spec 759 278 1867
spec 13804 127 13805
spec 13785 1353 13806
spec 13769 262 13807
spec 13739 11912 13808
mp 13710 13809 1867
= 1099 5285
imp 13811 89
all 13812
imp 13813 89
+ 5290 1097
= 127 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13814 13820
imp 13821 89
imp 13822 89
imp 13698 13823
= 1675 1273
imp 13825 89
all 13826
imp 13827 89
= 1658 991
imp 13829 89
all 13830
imp 13831 89
* 991 127
s 13833
= 7 13834
imp 13835 89
all 13836
imp 13837 89
* 1 13834
+ 13839 5
= 278 13840
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 13838 13845
imp 13846 89
+ 10654 892
s 13848
+ 13849 1
= 13850 13712
imp 13851 89
all 13852
imp 13853 89
+ 13717 13848
= 262 13855
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13854 13860
imp 13861 89
+ 112 908
s 13863
+ 13864 1
* 8809 127
s 13866
= 13865 13867
imp 13868 89
all 13869
imp 13870 89
* 1 13867
+ 13872 13863
= 278 13873
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 13871 13878
imp 13879 89
imp 13880 89
imp 13862 13881
imp 13882 89
imp 13847 13883
imp 13256 13884
imp 13832 13885
= 2350 1659
imp 13887 89
all 13888
imp 13889 89
= 169 13122
imp 13891 89
all 13892
imp 13893 89
+ 13127 17
= 290 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13894 13900
imp 13901 89
* 1659 278
s 13903
= 7 13904
imp 13905 89
all 13906
imp 13907 89
* 1 13904
+ 13909 5
= 255 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13908 13915
imp 13916 89
= 4931 13741
imp 13918 89
all 13919
imp 13920 89
+ 13746 4929
= 290 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13921 13927
imp 13928 89
* 8929 278
s 13930
= 4947 13931
imp 13932 89
all 13933
imp 13934 89
* 1 13931
+ 13936 4945
= 255 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13935 13942
imp 13943 89
imp 13944 89
imp 13929 13945
imp 13946 89
imp 13917 13947
imp 13902 13948
imp 13890 13949
all 13950
imp 5278 13370
all 13952
all 13953
spec 13954 290 1867
spec 13951 5 13955
spec 13886 1 13956
spec 92 1353 1867
mp 13828 13957 13958
mp 13389 13959 1867
mp 12946 13960 1867
mp 13698 1867 1867
intro 13962
intro 13963
mp 13824 13961 13964
intro 13965
dne 13966
mp 13698 13810 13967
mp 12860 1867 13968
= 1367 5285
imp 13970 89
all 13971
imp 13972 89
+ 5290 262
= 127 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13973 13979
imp 13980 89
= 1354 13867
imp 13982 89
all 13983
imp 13984 89
+ 13872 290
= 278 13986
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 13985 13991
imp 13992 89
= 7 13867
imp 13994 89
all 13995
imp 13996 89
+ 13872 5
= 278 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13997 14003
imp 14004 89
imp 14005 12711
imp 13993 14006
= 169 13931
imp 14008 89
all 14009
imp 14010 89
+ 13936 17
= 255 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14011 14017
imp 14018 89
= 7 13931
imp 14020 89
all 14021
imp 14022 89
+ 13936 5
= 255 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14023 14029
imp 14030 89
imp 14031 104
imp 14019 14032
all 14033
imp 13338 104
imp 271 14035
all 14036
all 14037
= 290 605
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 604 14043
imp 14044 89
imp 13210 104
imp 14045 14046
all 14047
all 14048
all 14049
spec 759 112 1867
spec 14050 17 14051
spec 14038 1353 14052
spec 14034 255 14053
spec 14007 5602 14054
mp 13981 14055 1867
mp 13822 1867 1867
intro 14057
intro 14058
mp 13824 13961 14059
intro 14060
dne 14061
mp 13822 14056 14062
mp 12861 13969 14063
intro 14064
mp 12864 13683 14065
intro 14066
mp 12867 12992 14067
intro 14068
mp 12990 12991 14069
intro 14070
mp 12979 1867 14071
intro 14072
gen 14073
mp 12948 12965 14074
intro 14075
dne 14076
mp 12934 1867 14077
intro 14078
gen 14079
mp 12890 12920 14080
intro 14081
dne 14082
intro 14083
mp 1200 1867 1867
intro 14085
intro 14086
mp 1202 1867 14087
intro 14088
dne 14089
mp 1200 14084 14090
intro 14091
mp 1188 1867 1867
intro 14093
intro 14094
mp 1202 1867 14095
intro 14096
dne 14097
mp 1188 14092 14098
intro 14099
mp 1203 1867 1867
intro 14101
intro 14102
mp 1205 1867 14103
intro 14104
dne 14105
mp 1203 14100 14106
intro 14107
mp 999 1867 1867
intro 14109
intro 14110
mp 1205 1867 14111
intro 14112
dne 14113
mp 999 14108 14114
intro 14115
mp 1206 1867 1867
intro 14117
intro 14118
mp 1208 1867 14119
intro 14120
dne 14121
mp 1206 14116 14122
intro 14123
mp 248 1867 1867
intro 14125
intro 14126
mp 1208 1867 14127
intro 14128
dne 14129
mp 248 14124 14130
intro 14131
mp 1209 1867 1867
intro 14133
intro 14134
mp 1211 1867 14135
intro 14136
dne 14137
mp 1209 14132 14138
intro 14139
mp 232 1867 1867
intro 14141
intro 14142
mp 1211 1867 14143
intro 14144
dne 14145
mp 232 14140 14146
intro 14147
mp 1212 14148 1867
mp 12873 1867 14149
intro 14150
gen 14151
mp 1214 1867 14152
intro 14153
dne 14154
mp 12859 1867 14155
intro 14156
gen 14157
mp 1217 1867 14158
intro 14159
dne 14160
mp 12846 1867 14161
intro 14162
gen 14163
mp 1220 1867 14164
intro 14165
dne 14166
mp 12845 1867 14167
intro 14168
gen 14169
mp 1223 1867 14170
intro 14171
dne 14172
intro 14173
gen 14174
gen 14175
gen 14176
gen 14177
gen 14178
mp 1352 12832 14179
intro 14180
= 5 0
imp 14182 89
imp 4923 14183
imp 14184 89
imp 8051 89
= 112 0
imp 14187 89
imp 8091 14188
imp 14189 89
= 278 51
= 127 0
imp 14192 89
imp 14191 14193
imp 14194 89
* 51 127
s 14196
= 1367 14197
imp 14198 89
all 14199
imp 14200 89
* 1 14197
+ 14202 262
= 278 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 14201 14208
imp 14209 89
= 7 14197
imp 14211 89
all 14212
imp 14213 89
+ 14202 5
= 278 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 14214 14220
imp 14221 89
= 255 1
imp 14222 14223
imp 14210 14224
= 169 13286
imp 14226 89
all 14227
imp 14228 89
+ 13291 17
= 255 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14229 14235
imp 14236 89
= 7 13286
imp 14238 89
all 14239
imp 14240 89
+ 13291 5
= 255 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
imp 14249 104
imp 14237 14250
all 14251
spec 14038 0 14052
spec 14252 278 14253
spec 14225 51 14254
mp 1132 14255 1867
mp 232 14256 1867
mp 14191 1867 14257
* 51 17
s 14259
= 934 14260
imp 14261 89
all 14262
imp 14263 89
* 1 14260
+ 14265 255
= 112 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14264 14271
imp 14272 89
= 7 14260
imp 14274 89
all 14275
imp 14276 89
+ 14265 5
= 112 14278
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 14277 14283
imp 14284 89
= 278 1
imp 14285 14286
imp 14273 14287
= 169 219
imp 14289 89
all 14290
imp 14291 89
+ 224 17
= 127 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14292 14298
imp 14299 89
= 7 219
imp 14301 89
all 14302
imp 14303 89
+ 224 5
= 127 14305
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 14304 14310
imp 14311 89
imp 14312 104
imp 14300 14313
all 14314
= 255 605
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 604 14320
imp 14321 89
= 255 280
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 277 14327
imp 14328 89
imp 14329 104
imp 14322 14330
all 14331
all 14332
all 14333
spec 759 5 1867
spec 14334 1 14335
spec 757 0 14336
spec 14315 127 14337
spec 14288 0 14338
mp 1144 14339 1867
mp 248 14340 1867
mp 14192 14258 14341
intro 14342
intro 14343
mp 1144 1867 1867
intro 14345
intro 14346
mp 1146 1867 14347
intro 14348
dne 14349
mp 1144 14344 14350
intro 14351
mp 1132 1867 1867
intro 14353
intro 14354
mp 1146 1867 14355
intro 14356
dne 14357
mp 1132 14352 14358
intro 14359
mp 1147 1867 1867
intro 14361
intro 14362
mp 1149 1867 14363
intro 14364
dne 14365
mp 1147 14360 14366
intro 14367
mp 1120 1867 1867
intro 14369
intro 14370
mp 1149 1867 14371
intro 14372
dne 14373
mp 1120 14368 14374
intro 14375
mp 1150 1867 1867
intro 14377
intro 14378
mp 1152 1867 14379
intro 14380
dne 14381
mp 1150 14376 14382
intro 14383
mp 1152 1867 14127
intro 14385
dne 14386
mp 248 14384 14387
intro 14388
mp 1153 1867 1867
intro 14390
intro 14391
mp 1155 1867 14392
intro 14393
dne 14394
mp 1153 14389 14395
intro 14396
mp 1155 1867 14143
intro 14398
dne 14399
mp 232 14397 14400
intro 14401
mp 1156 14402 1867
mp 14195 1867 14403
intro 14404
gen 14405
mp 1158 1867 14406
intro 14407
dne 14408
mp 14190 1867 14409
intro 14410
gen 14411
mp 1161 1867 14412
intro 14413
dne 14414
mp 14186 1867 14415
intro 14416
gen 14417
mp 1164 1867 14418
intro 14419
dne 14420
mp 14185 1867 14421
intro 14422
gen 14423
mp 1167 1867 14424
intro 14425
dne 14426
intro 14427
gen 14428
gen 14429
gen 14430
gen 14431
mp 1176 14181 14432
intro 14433
imp 1224 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 1075 14440
all 14441
imp 1168 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
ind 1075
* 288 5
+ 10848 14450
s 14451
+ 14452 1
= 14453 297
imp 14454 89
all 14455
imp 14456 89
+ 302 14451
= 262 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
+ 17 5599
s 14466
+ 14467 1
= 14468 316
imp 14469 89
all 14470
imp 14471 89
+ 321 14466
= 278 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 14472 14478
imp 14479 89
imp 14480 89
imp 14465 14481
imp 14482 89
imp 287 14483
imp 271 14484
imp 254 14485
all 14486
all 14487
all 14488
imp 232 1145
imp 14490 89
imp 14491 89
imp 14489 14492
imp 14493 89
imp 14494 89
imp 248 14495
imp 14496 89
imp 14497 89
imp 232 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
spec 14446 51 1867
spec 14513 0 1867
+ 10848 291
s 14518
+ 14519 1
= 14520 297
imp 14521 89
all 14522
imp 14523 89
+ 302 14518
= 262 14525
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14524 14530
imp 14531 89
imp 14532 14481
imp 14533 89
imp 287 14534
imp 271 14535
imp 254 14536
all 14537
all 14538
all 14539
imp 14540 342
imp 14541 89
imp 14542 89
imp 248 14543
imp 14544 89
imp 14545 89
imp 232 14546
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
spec 363 5 1867
spec 14560 1 14561
mp 362 14517 14562
intro 14563
mp 14515 14516 14564
intro 14565
mp 14448 14449 14566
= 934 5103
imp 14568 89
all 14569
imp 14570 89
+ 5108 255
= 127 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14571 14577
imp 14578 89
imp 14579 5132
imp 14580 89
imp 14581 89
imp 5100 14582
imp 14583 89
imp 14584 89
imp 248 14585
imp 14586 89
imp 14587 89
imp 232 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 5337 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
* 262 884
+ 14615 9210
s 14616
+ 14617 1
= 14618 5103
imp 14619 89
all 14620
imp 14621 89
+ 5108 14616
= 127 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14622 14628
imp 14629 89
imp 14630 5132
imp 14631 89
imp 14632 89
imp 5100 14633
imp 14634 89
imp 14635 89
imp 248 14636
imp 14637 89
imp 14638 89
imp 232 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
+ 5839 386
spec 14612 14657 1867
+ 5 1874
spec 14654 14659 1867
= 250 891
imp 14661 89
all 14662
imp 14663 89
imp 14664 4964
all 14665
all 14666
all 14667
* 1353 112
s 14669
= 1367 14670
imp 14671 89
all 14672
imp 14673 89
* 1 14670
+ 14675 262
= 127 14676
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 14674 14681
imp 14682 89
* 1353 5
s 14684
= 951 14685
imp 14686 89
all 14687
imp 14688 89
* 1 14685
+ 14690 278
= 17 14691
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 14689 14696
imp 14697 89
imp 14698 89
imp 14683 14699
imp 14700 89
imp 14701 89
imp 14668 14702
imp 14703 89
imp 14704 89
imp 248 14705
imp 14706 89
imp 14707 89
imp 232 14708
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
imp 14719 89
all 14720
imp 14721 89
+ 14615 3556
s 14723
+ 14724 1
= 14725 5103
imp 14726 89
all 14727
imp 14728 89
+ 5108 14723
= 127 14730
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
imp 14729 14735
imp 14736 89
+ 262 3591
s 14738
+ 14739 1
= 14740 5118
imp 14741 89
all 14742
imp 14743 89
+ 5123 14738
= 17 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14744 14750
imp 14751 89
imp 14752 89
imp 14737 14753
imp 14754 89
imp 14755 89
imp 5100 14756
imp 14757 89
imp 14758 89
imp 248 14759
imp 14760 89
imp 14761 89
imp 232 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14722 14776
+ 3724 2109
s 14778
+ 14779 1
= 14780 5285
imp 14781 89
all 14782
imp 14783 89
+ 5290 14778
= 127 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14784 14790
imp 14791 89
* 278 891
+ 255 14793
s 14794
+ 14795 1
= 14796 5300
imp 14797 89
all 14798
imp 14799 89
+ 5305 14794
= 17 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 14800 14806
imp 14807 89
imp 14808 89
imp 14792 14809
imp 14810 89
imp 14811 89
imp 5282 14812
imp 14813 89
imp 14814 89
imp 248 14815
imp 14816 89
imp 14817 89
imp 232 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 1327 14832
all 14833
imp 888 5197
all 14835
all 14836
all 14837
imp 14838 970
imp 14839 89
imp 14840 89
imp 248 14841
imp 14842 89
imp 14843 89
imp 232 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
* 255 889
+ 14859 10216
s 14860
+ 14861 1
= 14862 1007
imp 14863 89
all 14864
imp 14865 89
+ 1012 14860
= 127 14867
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 14866 14872
imp 14873 89
+ 255 11271
s 14875
+ 14876 1
= 14877 1026
imp 14878 89
all 14879
imp 14880 89
+ 1031 14875
= 17 14882
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 14881 14887
imp 14888 89
imp 14889 89
imp 14874 14890
imp 14891 89
imp 14892 89
imp 5451 14893
imp 14894 89
imp 14895 89
imp 248 14896
imp 14897 89
imp 14898 89
imp 232 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 14858 14913
all 14914
all 14915
imp 888 5531
all 14917
all 14918
all 14919
imp 14920 970
imp 14921 89
imp 14922 89
imp 248 14923
imp 14924 89
imp 14925 89
imp 232 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
* 255 1231
+ 14941 1001
s 14942
+ 14943 1
= 14944 1007
imp 14945 89
all 14946
imp 14947 89
+ 1012 14942
= 127 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14948 14954
imp 14955 89
* 278 1231
+ 255 14957
s 14958
+ 14959 1
= 14960 1026
imp 14961 89
all 14962
imp 14963 89
+ 1031 14958
= 17 14965
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
imp 14964 14970
imp 14971 89
imp 14972 89
imp 14956 14973
imp 14974 89
imp 14975 89
imp 5535 14976
imp 14977 89
imp 14978 89
imp 248 14979
imp 14980 89
imp 14981 89
imp 232 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14940 14996
all 14997
all 14998
all 14999
spec 1068 127 1867
spec 15000 112 15001
spec 14916 17 15002
spec 14834 5 15003
spec 14777 1 15004
mp 990 15005 1867
mp 1063 14660 15006
intro 15007
mp 14656 14658 15008
intro 15009
mp 14614 1867 15010
intro 15011
gen 15012
mp 1071 1867 15013
intro 15014
dne 15015
mp 14608 1867 15016
intro 15017
gen 15018
mp 1074 1867 15019
intro 15020
dne 15021
intro 15022
gen 15023
mp 14442 14567 15024
gen 15025
gen 15026
mp 1078 14434 15027
intro 15028
+ 262 3982
s 15030
+ 15031 1
= 15032 5118
imp 15033 89
all 15034
imp 15035 89
+ 5123 15030
= 17 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15036 15042
imp 15043 89
imp 15044 89
imp 14630 15045
imp 15046 89
imp 15047 89
imp 5100 15048
imp 15049 89
imp 15050 89
imp 248 15051
imp 15052 89
imp 15053 89
imp 232 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
* 290 891
+ 15069 9220
s 15070
+ 15071 1
= 15072 5285
imp 15073 89
all 15074
imp 15075 89
+ 5290 15070
= 127 15077
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 15076 15082
imp 15083 89
+ 290 4005
s 15085
+ 15086 1
= 15087 5300
imp 15088 89
all 15089
imp 15090 89
+ 5305 15085
= 17 15092
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15091 15097
imp 15098 89
imp 15099 89
imp 15084 15100
imp 15101 89
imp 15102 89
imp 5282 15103
imp 15104 89
imp 15105 89
imp 248 15106
imp 15107 89
imp 15108 89
imp 232 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
+ 10538 10019
s 15124
+ 15125 1
= 15126 8811
imp 15127 89
all 15128
imp 15129 89
+ 8816 15124
= 127 15131
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 15130 15136
imp 15137 89
* 290 889
+ 288 15139
s 15140
+ 15141 1
= 15142 8826
imp 15143 89
all 15144
imp 15145 89
+ 8831 15140
= 17 15147
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 15146 15152
imp 15153 89
imp 15154 89
imp 15138 15155
imp 15156 89
imp 15157 89
imp 11834 15158
imp 15159 89
imp 15160 89
imp 248 15161
imp 15162 89
imp 15163 89
imp 232 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
+ 10540 10028
s 15179
+ 15180 1
= 15181 8931
imp 15182 89
all 15183
imp 15184 89
+ 8936 15179
= 127 15186
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 15185 15191
imp 15192 89
+ 884 11215
s 15194
+ 15195 1
= 15196 8946
imp 15197 89
all 15198
imp 15199 89
+ 8951 15194
= 17 15201
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15200 15206
imp 15207 89
imp 15208 89
imp 15193 15209
imp 15210 89
imp 15211 89
imp 11891 15212
imp 15213 89
imp 15214 89
imp 248 15215
imp 15216 89
imp 15217 89
imp 232 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
= 15072 5300
imp 15233 89
all 15234
imp 15235 89
+ 5305 15070
= 17 15237
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 15236 15242
imp 15243 89
= 169 1659
imp 15245 89
all 15246
imp 15247 89
imp 15248 827
all 15249
all 15250
imp 15251 89
imp 15244 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
all 15258
= 250 8826
imp 15260 89
all 15261
imp 15262 89
+ 8831 112
= 17 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15263 15269
imp 15270 89
= 169 1723
imp 15272 89
all 15273
imp 15274 89
imp 858 472
imp 15275 15276
all 15277
all 15278
imp 15279 89
imp 15271 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
* 278 290
+ 15289 2293
* 168 288
s 15291
= 7 15292
imp 15293 89
all 15294
imp 15295 89
* 1 15292
+ 15297 5
= 884 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15296 15303
imp 15304 89
imp 15305 472
imp 811 15306
all 15307
all 15308
imp 15309 89
imp 807 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
all 15318
= 891 819
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 817 15324
imp 15325 89
imp 15326 472
imp 811 15327
all 15328
all 15329
imp 15330 89
imp 807 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
all 15339
all 15340
spec 842 112 1867
spec 15341 17 15342
spec 15319 933 15343
spec 15288 15290 15344
+ 10559 10038
s 15346
+ 15347 1
= 15348 12180
imp 15349 89
all 15350
imp 15351 89
+ 12185 15346
= 127 15353
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 15352 15358
imp 15359 89
+ 891 11232
s 15361
+ 15362 1
= 15363 12195
imp 15364 89
all 15365
imp 15366 89
+ 12200 15361
= 17 15368
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
imp 15367 15373
imp 15374 89
imp 15375 89
imp 15360 15376
imp 15377 89
imp 15378 89
imp 12177 15379
imp 15380 89
imp 15381 89
imp 248 15382
imp 15383 89
imp 15384 89
imp 232 15385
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
+ 10608 10211
s 15400
+ 15401 1
= 15402 12256
imp 15403 89
all 15404
imp 15405 89
+ 12261 15400
= 127 15407
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
imp 15406 15412
imp 15413 89
* 891 1482
+ 889 15415
s 15416
+ 15417 1
= 15418 12271
imp 15419 89
all 15420
imp 15421 89
+ 12276 15416
= 17 15423
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
imp 15422 15428
imp 15429 89
imp 15430 89
imp 15414 15431
imp 15432 89
imp 15433 89
imp 12253 15434
imp 15435 89
imp 15436 89
imp 248 15437
imp 15438 89
imp 15439 89
imp 232 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
= 169 1786
imp 15455 89
all 15456
imp 15457 89
imp 15458 827
all 15459
all 15460
imp 15461 89
imp 15208 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
= 250 12195
imp 15470 89
all 15471
imp 15472 89
+ 12200 112
= 17 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
= 169 2168
imp 15482 89
all 15483
imp 15484 89
imp 15485 15276
all 15486
all 15487
imp 15488 89
imp 15481 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
spec 15319 1353 15343
spec 15497 15030 15498
= 250 10351
imp 15500 89
all 15501
imp 15502 89
imp 15503 1990
all 15504
all 15505
all 15506
* 1231 1420
+ 15508 10328
s 15509
+ 15510 1
s 2168
* 15512 112
s 15513
= 15511 15514
imp 15515 89
all 15516
imp 15517 89
* 1 15514
+ 15519 15509
= 127 15520
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 15518 15525
imp 15526 89
* 889 1420
+ 1231 15528
s 15529
+ 15530 1
* 15512 5
s 15532
= 15531 15533
imp 15534 89
all 15535
imp 15536 89
* 1 15533
+ 15538 15529
= 17 15539
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 15537 15544
imp 15545 89
imp 15546 89
imp 15527 15547
imp 15548 89
imp 15549 89
imp 15507 15550
imp 15551 89
imp 15552 89
imp 248 15553
imp 15554 89
imp 15555 89
imp 232 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
s 1615
= 250 15571
imp 15572 89
all 15573
imp 15574 89
imp 15575 2163
all 15576
all 15577
all 15578
* 1229 1418
+ 15580 10471
s 15581
+ 15582 1
s 2351
* 15584 112
s 15585
= 15583 15586
imp 15587 89
all 15588
imp 15589 89
* 1 15586
+ 15591 15581
= 127 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15590 15597
imp 15598 89
* 1231 1418
+ 1229 15600
s 15601
+ 15602 1
* 15584 5
s 15604
= 15603 15605
imp 15606 89
all 15607
imp 15608 89
* 1 15605
+ 15610 15601
= 17 15611
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 15609 15616
imp 15617 89
imp 15618 89
imp 15599 15619
imp 15620 89
imp 15621 89
imp 15579 15622
imp 15623 89
imp 15624 89
imp 248 15625
imp 15626 89
imp 15627 89
imp 232 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
= 262 225
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
imp 223 15647
imp 15648 89
= 884 264
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 261 15654
imp 15655 89
= 884 1962
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 1961 15661
imp 15662 89
imp 15663 1986
imp 15664 89
imp 287 15665
imp 15656 15666
imp 15503 15667
all 15668
all 15669
all 15670
= 262 15520
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 15518 15676
imp 15677 89
imp 15678 15547
imp 15679 89
imp 15680 89
imp 15671 15681
imp 15682 89
imp 15683 89
imp 248 15684
imp 15685 89
imp 15686 89
imp 15649 15687
imp 15688 89
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
spec 15640 112 1867
= 1620 13340
imp 15700 89
all 15701
imp 15702 89
+ 13345 1618
= 288 15704
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 15703 15709
imp 15710 89
imp 15711 1649
imp 15712 89
imp 287 15713
imp 13326 15714
imp 12249 15715
all 15716
all 15717
all 15718
* 12254 278
s 15720
= 15402 15721
imp 15722 89
all 15723
imp 15724 89
* 1 15721
+ 15726 15400
= 255 15727
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 15725 15732
imp 15733 89
imp 15734 15431
imp 15735 89
imp 15736 89
imp 15719 15737
imp 15738 89
imp 15739 89
imp 248 15740
imp 15741 89
imp 15742 89
imp 13299 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
spec 15696 17 1867
= 217 14197
imp 15753 89
all 15754
imp 15755 89
+ 14202 51
= 278 15757
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
imp 15756 15762
imp 15763 89
= 112 241
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 239 15769
imp 15770 89
* 249 262
s 15772
= 169 15773
imp 15774 89
all 15775
imp 15776 89
* 1 15773
+ 15778 17
= 290 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15777 15784
imp 15785 89
* 295 262
s 15787
= 1424 15788
imp 15789 89
all 15790
imp 15791 89
* 1 15788
+ 15793 1422
= 290 15794
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
imp 15792 15799
imp 15800 89
= 255 1445
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 1444 15806
imp 15807 89
imp 15808 89
imp 15801 15809
imp 15810 89
imp 14329 15811
imp 15786 15812
imp 12173 15813
all 15814
all 15815
all 15816
* 12178 127
s 15818
= 15348 15819
imp 15820 89
all 15821
imp 15822 89
* 1 15819
+ 15824 15346
= 278 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 15823 15830
imp 15831 89
= 112 15368
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15367 15837
imp 15838 89
imp 15839 89
imp 15832 15840
imp 15841 89
imp 15842 89
imp 15817 15843
imp 15844 89
imp 15845 89
imp 15771 15846
imp 15847 89
imp 15848 89
imp 15764 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
spec 15749 5 1867
spec 15852 1 1867
= 233 1659
imp 15857 89
all 15858
imp 15859 89
= 233 1723
imp 15861 89
all 15862
imp 15863 89
* 51 290
s 15865
= 7 15866
imp 15867 89
all 15868
imp 15869 89
* 1 15866
+ 15871 5
= 288 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15870 15877
imp 15878 89
imp 15879 14222
imp 15864 15880
imp 15305 12903
imp 15458 15882
all 15883
spec 15884 0 1867
spec 15881 51 15885
spec 368 884 1867
mp 15860 15886 15887
mp 13082 15888 1867
mp 232 1867 15889
= 233 13286
imp 15891 89
all 15892
imp 15893 89
+ 13291 0
= 255 15895
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15894 15900
imp 15901 89
= 7 13168
imp 15903 89
all 15904
imp 15905 89
+ 13173 5
= 262 15907
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 15906 15912
imp 15913 89
imp 15914 14285
imp 15864 15915
spec 15460 0 1867
spec 15916 0 15917
mp 15860 15918 15887
mp 15902 15919 1867
mp 248 1867 15920
= 17 1231
imp 15922 89
+ 295 1
= 15924 2168
imp 15925 89
all 15926
imp 15927 89
+ 13442 1
= 15929 2351
imp 15930 89
all 15931
imp 15932 89
* 13442 891
s 15934
= 7 15935
imp 15936 89
all 15937
imp 15938 89
* 1 15935
+ 15940 5
= 889 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 15939 15946
imp 15947 89
= 7 13462
imp 15949 89
all 15950
imp 15951 89
+ 13467 5
= 290 15953
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 15952 15958
imp 15959 89
imp 15948 15960
imp 15933 15961
= 169 2533
imp 15963 89
all 15964
imp 15965 89
* 168 889
s 15967
= 7 15968
imp 15969 89
all 15970
imp 15971 89
* 1 15968
+ 15973 5
= 1231 15974
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 15972 15979
imp 15980 89
imp 15981 858
imp 15966 15982
all 15983
spec 15984 168 1867
spec 15962 9645 15985
= 15929 6
imp 15987 89
all 15988
imp 15989 89
imp 13636 15990
spec 175 168 1867
spec 15991 1231 15992
mp 1614 15993 1867
mp 15928 15986 15994
= 5358 13340
imp 15996 89
all 15997
imp 15998 89
+ 13345 5356
= 288 16000
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
imp 15999 16005
imp 16006 89
imp 16007 89
imp 13112 16008
= 703 1482
imp 16010 89
all 16011
imp 16012 89
* 702 891
s 16014
= 250 16015
imp 16016 89
all 16017
imp 16018 89
* 1 16015
+ 16020 112
= 889 16021
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 16019 16026
imp 16027 89
= 7 13409
imp 16029 89
all 16030
imp 16031 89
+ 13414 5
= 884 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16032 16038
imp 16039 89
* 112 1418
+ 16041 1421
s 16042
+ 16043 1
= 16044 15935
imp 16045 89
all 16046
imp 16047 89
+ 15940 16042
= 889 16049
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 16048 16054
imp 16055 89
+ 112 1437
s 16057
+ 16058 1
= 16059 13444
imp 16060 89
all 16061
imp 16062 89
+ 13449 16057
= 884 16064
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 16063 16069
imp 16070 89
imp 16071 89
imp 16056 16072
imp 16073 89
imp 16040 16074
imp 16028 16075
imp 16013 16076
= 951 1420
imp 16078 89
all 16079
imp 16080 89
* 704 889
s 16082
= 169 16083
imp 16084 89
all 16085
imp 16086 89
* 1 16083
+ 16088 17
= 1231 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16087 16094
imp 16095 89
= 7 13487
imp 16097 89
all 16098
imp 16099 89
+ 13492 5
= 891 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16100 16106
imp 16107 89
* 13516 889
s 16109
= 1620 16110
imp 16111 89
all 16112
imp 16113 89
* 1 16110
+ 16115 1618
= 1231 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 16114 16121
imp 16122 89
= 1636 13518
imp 16124 89
all 16125
imp 16126 89
+ 13523 1634
= 891 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
imp 16135 89
imp 16123 16136
imp 16137 89
imp 16108 16138
imp 16096 16139
imp 16081 16140
all 16141
* 249 1231
s 16143
= 169 16144
imp 16145 89
all 16146
imp 16147 89
* 1 16144
+ 16149 17
= 1229 16150
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 16148 16155
imp 16156 89
= 7 13555
imp 16158 89
all 16159
imp 16160 89
+ 13560 5
= 889 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16161 16167
imp 16168 89
* 295 1231
s 16170
= 1957 16171
imp 16172 89
all 16173
imp 16174 89
* 1 16171
+ 16176 1955
= 1229 16177
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 16175 16182
imp 16183 89
= 1973 13582
imp 16185 89
all 16186
imp 16187 89
+ 13587 1971
= 889 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16188 16194
imp 16195 89
imp 16196 89
imp 16184 16197
imp 16198 89
imp 16169 16199
imp 16157 16200
imp 2124 16201
all 16202
all 16203
spec 16204 17 1867
spec 16142 5 16205
spec 16077 1 16206
mp 1614 16207 1867
all 15984
= 169 10351
imp 16210 89
all 16211
imp 16212 89
* 168 1231
s 16214
= 7 16215
imp 16216 89
all 16217
imp 16218 89
* 1 16215
+ 16220 5
= 1229 16221
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
imp 16219 16226
imp 16227 89
imp 16228 15305
imp 16213 16229
all 16230
all 16231
= 703 2351
imp 16233 89
all 16234
imp 16235 89
= 7 16015
imp 16237 89
all 16238
imp 16239 89
+ 16020 5
= 889 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 13437 16248
imp 16236 16249
imp 16232 16250
= 169 15571
imp 16252 89
all 16253
imp 16254 89
* 168 1229
s 16256
= 7 16257
imp 16258 89
all 16259
imp 16260 89
* 1 16257
+ 16262 5
= 1482 16263
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 16261 16268
imp 16269 89
* 168 884
s 16271
= 7 16272
imp 16273 89
all 16274
imp 16275 89
* 1 16272
+ 16277 5
= 891 16278
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 16276 16283
imp 16284 89
imp 16270 16285
imp 16255 16286
all 16287
all 16288
imp 858 15981
imp 15966 16290
imp 16289 16291
all 16292
* 168 1482
s 16294
= 7 16295
imp 16296 89
all 16297
imp 16298 89
* 1 16295
+ 16300 5
= 1420 16301
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 16299 16306
imp 16307 89
* 168 891
s 16309
= 7 16310
imp 16311 89
all 16312
imp 16313 89
* 1 16310
+ 16315 5
= 889 16316
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 16314 16321
imp 16322 89
imp 16308 16323
imp 654 16324
all 16325
all 16326
imp 15305 16228
imp 866 16328
imp 16327 16329
all 16330
all 16331
* 168 1420
s 16333
= 7 16334
imp 16335 89
all 16336
imp 16337 89
* 1 16334
+ 16339 5
= 1418 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16338 16345
imp 16346 89
= 1231 662
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 660 16352
imp 16353 89
imp 16347 16354
imp 654 16355
all 16356
all 16357
= 891 772
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 770 16363
imp 16364 89
imp 16365 16270
imp 866 16366
imp 16358 16367
all 16368
all 16369
all 16370
* 168 1418
s 16372
= 7 16373
imp 16374 89
all 16375
imp 16376 89
* 1 16373
+ 16378 5
= 1615 16379
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 16377 16384
imp 16385 89
imp 16386 669
imp 654 16387
all 16388
all 16389
imp 873 16308
imp 866 16391
imp 16390 16392
all 16393
all 16394
all 16395
all 16396
= 1952 851
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
imp 849 16402
imp 16403 89
imp 16404 669
imp 654 16405
all 16406
all 16407
= 1418 662
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 660 16413
imp 16414 89
imp 873 16415
imp 866 16416
imp 16408 16417
all 16418
all 16419
all 16420
all 16421
all 16422
spec 882 884 1867
spec 16423 288 16424
spec 16397 255 16425
spec 16371 278 16426
spec 16332 1786 16427
spec 16293 17 16428
spec 16251 5 16429
mp 16209 16430 1867
mp 8924 16431 1867
mp 271 16432 1867
mp 13097 16208 16433
imp 16285 669
imp 15966 16435
all 16436
all 16437
imp 16323 826
imp 16213 16439
all 16440
all 16441
* 702 278
s 16443
= 7 16444
imp 16445 89
all 16446
imp 16447 89
* 1 16444
+ 16449 5
= 255 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16448 16455
imp 16456 89
imp 16457 16040
imp 16236 16458
imp 16442 16459
imp 16255 15982
all 16461
all 16462
imp 669 16285
imp 15966 16464
imp 16463 16465
all 16466
imp 654 16229
all 16468
all 16469
imp 826 16323
imp 866 16471
imp 16470 16472
all 16473
all 16474
= 891 662
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 660 16480
imp 16481 89
imp 16270 16482
imp 654 16483
all 16484
all 16485
= 288 772
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
imp 770 16491
imp 16492 89
imp 16493 15981
imp 866 16494
imp 16486 16495
all 16496
all 16497
all 16498
imp 16308 669
imp 654 16500
all 16501
all 16502
imp 873 16228
imp 866 16504
imp 16503 16505
all 16506
all 16507
all 16508
all 16509
= 1418 851
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
imp 849 16515
imp 16516 89
imp 16517 669
imp 654 16518
all 16519
all 16520
= 1482 662
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 660 16526
imp 16527 89
imp 873 16528
imp 866 16529
imp 16521 16530
all 16531
all 16532
all 16533
all 16534
all 16535
spec 882 290 1867
spec 16536 262 16537
spec 16510 127 16538
spec 16499 112 16539
spec 16475 1786 16540
spec 16467 17 16541
spec 16460 1 16542
mp 16438 16543 1867
mp 8924 16544 1867
mp 287 16545 1867
mp 13781 16434 16546
mp 13112 1867 1867
intro 16548
intro 16549
mp 16009 16547 16550
intro 16551
dne 16552
mp 13112 15995 16553
mp 5354 1867 16554
= 7 13444
imp 16556 89
all 16557
imp 16558 89
+ 13449 5
= 884 16560
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 16559 16565
imp 16566 89
* 13442 278
s 16568
= 7 16569
imp 16570 89
all 16571
imp 16572 89
* 1 16569
+ 16574 5
= 255 16575
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 16573 16580
imp 16581 89
imp 16567 16582
imp 15933 16583
spec 16437 168 1867
spec 16584 9186 16585
mp 15928 16586 15994
mp 16007 1867 1867
intro 16588
intro 16589
mp 16009 16547 16590
intro 16591
dne 16592
mp 16007 16587 16593
mp 5370 16555 16594
intro 16595
intro 16596
= 113 1229
imp 16598 89
all 16599
imp 16600 89
imp 12494 13636
imp 764 16602
spec 210 17 1867
spec 16603 1231 16604
= 703 6
imp 16606 89
all 16607
imp 16608 89
imp 16609 764
spec 400 17 1867
spec 16610 1231 16611
mp 8924 16612 1867
mp 16601 16605 16613
mp 15923 16614 1867
mp 1614 16597 16615
mp 5373 1867 16616
intro 16617
* 1420 17
+ 16041 16619
s 16620
+ 16621 1
s 6
* 16623 262
s 16624
= 16622 16625
imp 16626 89
all 16627
imp 16628 89
* 1 16625
+ 16630 16620
= 290 16631
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
imp 16629 16636
imp 16637 89
+ 112 1419
s 16639
+ 16640 1
* 16623 278
s 16642
= 16641 16643
imp 16644 89
all 16645
imp 16646 89
* 1 16643
+ 16648 16639
= 255 16649
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 16647 16654
imp 16655 89
imp 16656 89
imp 16638 16657
imp 16658 89
subst 5645 17 1231 1867 5647
+ 1437 16619
s 16661
+ 16662 1
* 15584 262
s 16664
= 16663 16665
imp 16666 89
all 16667
imp 16668 89
* 1 16665
+ 16670 16661
= 290 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16669 16676
imp 16677 89
+ 5 1419
s 16679
+ 16680 1
* 15584 278
s 16682
= 16681 16683
imp 16684 89
all 16685
imp 16686 89
* 1 16683
+ 16688 16679
= 255 16689
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 16687 16694
imp 16695 89
imp 16696 89
imp 16678 16697
imp 16698 89
* 2168 255
s 16700
= 169 16701
imp 16702 89
all 16703
imp 16704 89
* 1 16701
+ 16706 17
= 262 16707
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
imp 16705 16712
imp 16713 89
+ 1786 1
= 16715 16701
imp 16716 89
all 16717
imp 16718 89
+ 16706 1231
= 262 16720
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
imp 16719 16725
imp 16726 89
+ 2168 1
* 2351 262
s 16729
= 16728 16730
imp 16731 89
all 16732
imp 16733 89
* 1 16730
+ 16735 1229
= 290 16736
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 16734 16741
imp 16742 89
= 7 16730
imp 16744 89
all 16745
imp 16746 89
+ 16735 5
= 290 16748
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
imp 16747 16753
imp 16754 89
= 1231 1
imp 16755 16756
imp 16743 16757
* 2533 290
s 16759
= 169 16760
imp 16761 89
all 16762
imp 16763 89
* 1 16760
+ 16765 17
= 288 16766
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
imp 16764 16771
imp 16772 89
= 7 16760
imp 16774 89
all 16775
imp 16776 89
+ 16765 5
= 288 16778
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 16777 16783
imp 16784 89
imp 16785 104
imp 16773 16786
all 16787
imp 13580 104
imp 13203 16789
all 16790
all 16791
= 891 605
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 604 16797
imp 16798 89
= 891 280
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
imp 277 16804
imp 16805 89
imp 16806 104
imp 16799 16807
all 16808
all 16809
all 16810
spec 759 255 1867
spec 16811 278 16812
spec 16792 1231 16813
spec 16788 889 16814
spec 16758 5 16815
* 2168 884
s 16817
= 16715 16818
imp 16819 89
all 16820
imp 16821 89
* 1 16818
+ 16823 1231
= 891 16824
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 16822 16829
imp 16830 89
= 16728 2168
imp 16832 89
all 16833
imp 16834 89
+ 2351 1
= 16836 2351
imp 16837 89
all 16838
imp 16839 89
* 2351 891
s 16841
= 7 16842
imp 16843 89
all 16844
imp 16845 89
* 1 16842
+ 16847 5
= 889 16848
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 16846 16853
imp 16854 89
imp 16855 16755
imp 16840 16856
spec 15984 1231 1867
spec 16857 889 16858
spec 92 1786 1867
mp 16835 16859 16860
mp 16831 16861 1867
mp 16727 16816 16862
* 6 262
s 16864
= 250 16865
imp 16866 89
all 16867
imp 16868 89
* 1 16865
+ 16870 112
= 290 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16869 16876
imp 16877 89
subst 16878 17 1231 1867 1867
mp 16714 16863 16879
+ 15580 1421
s 16881
+ 16882 1
= 16883 16665
imp 16884 89
all 16885
imp 16886 89
+ 16670 16881
= 290 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 16887 16893
imp 16894 89
+ 1229 1437
s 16896
+ 16897 1
= 16898 16683
imp 16899 89
all 16900
imp 16901 89
+ 16688 16896
= 255 16903
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16902 16908
imp 16909 89
imp 16910 89
imp 16895 16911
imp 16912 89
* 2168 127
s 16914
= 7 16915
imp 16916 89
all 16917
imp 16918 89
* 1 16915
+ 16920 5
= 278 16921
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 16919 16926
imp 16927 89
+ 1723 1
= 16929 16915
imp 16930 89
all 16931
imp 16932 89
+ 16920 889
= 278 16934
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 16933 16939
imp 16940 89
* 2351 278
s 16942
= 16715 16943
imp 16944 89
all 16945
imp 16946 89
* 1 16943
+ 16948 1231
= 255 16949
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 16947 16954
imp 16955 89
= 7 16943
imp 16957 89
all 16958
imp 16959 89
+ 16948 5
= 255 16961
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
imp 16960 16966
imp 16967 89
= 889 1
imp 16968 16969
imp 16956 16970
* 2533 255
s 16972
= 169 16973
imp 16974 89
all 16975
imp 16976 89
* 1 16973
+ 16978 17
= 262 16979
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16977 16984
imp 16985 89
= 7 16973
imp 16987 89
all 16988
imp 16989 89
+ 16978 5
= 262 16991
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
imp 16990 16996
imp 16997 89
imp 16998 104
imp 16986 16999
all 17000
= 7 15773
imp 17002 89
all 17003
imp 17004 89
+ 15778 5
= 290 17006
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 17005 17011
imp 17012 89
imp 17013 104
imp 15786 17014
all 17015
all 17016
= 288 605
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 604 17022
imp 17023 89
= 288 280
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 277 17029
imp 17030 89
imp 17031 104
imp 17024 17032
all 17033
all 17034
all 17035
spec 759 127 1867
spec 17036 112 17037
spec 17017 1231 17038
spec 17001 891 17039
spec 16971 1 17040
* 2168 290
s 17042
= 16929 17043
imp 17044 89
all 17045
imp 17046 89
* 1 17043
+ 17048 889
= 288 17049
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 17047 17054
imp 17055 89
* 2351 288
s 17057
= 7 17058
imp 17059 89
all 17060
imp 17061 89
* 1 17058
+ 17063 5
= 884 17064
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 17062 17069
imp 17070 89
imp 17071 16968
imp 16840 17072
spec 16437 1231 1867
spec 17073 891 17074
mp 16835 17075 16860
mp 17056 17076 1867
mp 16941 17041 17077
* 6 278
s 17079
= 169 17080
imp 17081 89
all 17082
imp 17083 89
* 1 17080
+ 17085 17
= 255 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17084 17091
imp 17092 89
subst 17093 17 1231 1867 1867
mp 16928 17078 17094
* 15512 127
s 17096
= 15531 17097
imp 17098 89
all 17099
imp 17100 89
* 1 17097
+ 17102 15529
= 278 17103
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
imp 17101 17108
imp 17109 89
* 15512 255
s 17111
= 15511 17112
imp 17113 89
all 17114
imp 17115 89
* 1 17112
+ 17117 15509
= 262 17118
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
imp 17116 17123
imp 17124 89
mp 17125 1867 1867
mp 17110 17126 1867
intro 17127
subst 16913 891 1 17095 17128
subst 16699 889 5 16880 17129
subst 16659 1231 17 16660 17130
mp 5373 1867 17131
intro 17132
mp 15923 16618 17133
intro 17134
dne 17135
intro 17136
intro 17137
intro 17138
gen 17139
gen 17140
gen 17141
mp 11891 1867 17142
mp 15193 1867 1867
mp 15208 17144 1867
intro 17145
mp 15211 17143 17146
intro 17147
mp 15214 15921 17148
intro 17149
mp 15217 15890 17150
intro 17151
mp 15220 15856 17152
intro 17153
mp 15854 15855 17154
intro 17155
mp 15751 15752 17156
intro 17157
mp 15698 15699 17158
intro 17159
intro 17160
mp 15461 1867 1867
intro 17162
intro 17163
mp 15463 1867 17164
intro 17165
dne 17166
mp 15461 17161 17167
intro 17168
mp 15208 1867 1867
intro 17170
intro 17171
mp 15463 1867 17172
intro 17173
dne 17174
mp 15208 17169 17175
intro 17176
mp 15464 17177 1867
mp 15642 1867 17178
intro 17179
gen 17180
mp 15466 1867 17181
intro 17182
dne 17183
mp 15570 1867 17184
intro 17185
gen 17186
mp 15469 15499 17187
intro 17188
dne 17189
intro 17190
mp 15251 1867 1867
intro 17192
intro 17193
mp 15253 1867 17194
intro 17195
dne 17196
mp 15251 17191 17197
intro 17198
mp 15244 1867 1867
intro 17200
intro 17201
mp 15253 1867 17202
intro 17203
dne 17204
mp 15244 17199 17205
intro 17206
mp 15254 17207 1867
mp 15454 1867 17208
intro 17209
gen 17210
mp 15256 1867 17211
intro 17212
dne 17213
mp 15399 1867 17214
intro 17215
gen 17216
mp 15259 15345 17217
intro 17218
dne 17219
intro 17220
mp 966 1867 1867
intro 17222
intro 17223
mp 968 1867 17224
intro 17225
dne 17226
mp 966 17221 17227
intro 17228
mp 950 1867 1867
intro 17230
intro 17231
mp 968 1867 17232
intro 17233
dne 17234
mp 950 17229 17235
intro 17236
mp 969 1867 1867
intro 17238
intro 17239
mp 971 1867 17240
intro 17241
dne 17242
mp 969 17237 17243
intro 17244
mp 932 1867 1867
intro 17246
intro 17247
mp 971 1867 17248
intro 17249
dne 17250
mp 932 17245 17251
intro 17252
mp 972 1867 1867
intro 17254
intro 17255
mp 974 1867 17256
intro 17257
dne 17258
mp 972 17253 17259
intro 17260
mp 974 1867 14127
intro 17262
dne 17263
mp 248 17261 17264
intro 17265
mp 975 1867 1867
intro 17267
intro 17268
mp 977 1867 17269
intro 17270
dne 17271
mp 975 17266 17272
intro 17273
mp 977 1867 14143
intro 17275
dne 17276
mp 232 17274 17277
intro 17278
mp 978 17279 1867
mp 15232 1867 17280
intro 17281
gen 17282
mp 980 1867 17283
intro 17284
dne 17285
mp 15178 1867 17286
intro 17287
gen 17288
mp 983 1867 17289
intro 17290
dne 17291
mp 15123 1867 17292
intro 17293
gen 17294
mp 986 1867 17295
intro 17296
dne 17297
mp 15068 1867 17298
intro 17299
gen 17300
mp 989 1867 17301
intro 17302
dne 17303
intro 17304
gen 17305
gen 17306
gen 17307
gen 17308
gen 17309
mp 1069 15029 17310
intro 17311
imp 17013 89
all 17313
imp 858 89
all 17315
imp 17316 89
= 884 465
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 454 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
all 17327
spec 482 255 1867
spec 17328 278 17329
spec 17317 5 17330
* 702 290
s 17332
= 7 17333
imp 17334 89
all 17335
imp 17336 89
* 1 17333
+ 17338 5
= 288 17339
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
imp 17337 17344
imp 17345 89
= 169 530
imp 17347 89
all 17348
imp 17349 89
* 1 530
+ 17351 17
= 255 17352
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17350 17357
imp 17358 89
= 7 530
imp 17360 89
all 17361
imp 17362 89
+ 17351 5
= 255 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 17363 17369
imp 17370 89
* 702 255
s 17372
= 169 17373
imp 17374 89
all 17375
imp 17376 89
* 1 17373
+ 17378 17
= 262 17379
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17377 17384
imp 17385 89
= 7 17373
imp 17387 89
all 17388
imp 17389 89
+ 17378 5
= 262 17391
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
imp 17390 17396
imp 17397 89
imp 17398 104
imp 17386 17399
* 704 262
s 17401
= 169 17402
imp 17403 89
all 17404
imp 17405 89
* 1 17402
+ 17407 17
= 290 17408
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 17406 17413
imp 17414 89
= 7 17402
imp 17416 89
all 17417
imp 17418 89
+ 17407 5
= 290 17420
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
imp 17419 17425
imp 17426 89
imp 17427 104
imp 17415 17428
all 17429
spec 13785 17 13806
spec 17430 1 17431
spec 17400 5 17432
= 250 127
imp 17434 89
all 17435
imp 17436 89
= 703 278
imp 17438 89
all 17439
imp 17440 89
imp 17346 17398
imp 17441 17442
imp 15305 826
imp 811 17444
all 17445
spec 17446 17 1867
spec 17443 1 17447
mp 17437 17448 1867
mp 17013 17449 1867
mp 17371 17433 17450
mp 17359 17451 1867
subst 17346 1 5 17452 1867
mp 15786 1867 17453
intro 17454
gen 17455
mp 17314 17331 17456
intro 17457
dne 17458
intro 17459
intro 17460
intro 17461
gen 17462
gen 17463
gen 17464
gen 17465
gen 17466
gen 17467
gen 17468
mp 883 17312 17469
intro 17470
imp 510 416
imp 377 17472
all 17473
+ 278 17
+ 17475 1
= 17476 5
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 17474 17481
imp 17482 89
imp 17483 89
imp 377 17484
imp 17485 89
imp 17486 89
all 17487
+ 255 112
+ 17489 1
= 17490 5
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
imp 419 17495
imp 17496 89
imp 17497 89
imp 377 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
spec 429 113 1867
spec 17503 5 17504
= 703 3483
imp 17506 89
all 17507
imp 17508 89
+ 3488 127
= 17 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
imp 17509 17515
imp 17516 89
= 169 262
imp 17518 89
all 17519
imp 17520 89
imp 17521 15276
all 17522
all 17523
imp 17524 89
imp 17517 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 826 779
imp 811 17534
all 17535
all 17536
imp 17537 89
all 17538
= 4635 5
imp 17540 89
all 17541
imp 17542 89
= 8 278
imp 17544 89
all 17545
imp 17546 89
imp 17547 416
imp 377 17548
all 17549
= 3994 5
imp 17551 89
all 17552
imp 17553 89
imp 858 779
imp 17521 17555
all 17556
all 17557
imp 17558 89
all 17559
imp 17560 89
imp 17554 17561
imp 17550 17562
imp 377 17563
= 4306 5
imp 17565 89
all 17566
imp 17567 89
imp 15305 779
imp 654 17569
all 17570
all 17571
imp 17572 89
all 17573
imp 17574 89
imp 17568 17575
imp 419 17576
imp 377 17577
all 17578
= 9910 5
imp 17580 89
all 17581
imp 17582 89
imp 16482 779
imp 654 17584
all 17585
all 17586
imp 17587 89
all 17588
imp 17589 89
imp 17583 17590
imp 419 17591
imp 377 17592
all 17593
all 17594
spec 792 127 1867
spec 17595 112 17596
spec 17579 17 17597
spec 17564 1 17598
mp 377 17599 1867
mp 17474 17600 1867
= 4635 17475
imp 17602 89
all 17603
imp 17604 89
= 3994 17489
imp 17606 89
all 17607
imp 17608 89
imp 17494 17554
imp 17609 17610
= 4306 17
imp 17612 89
all 17613
imp 17614 89
imp 108 17568
imp 17615 17616
all 17617
spec 125 127 1867
spec 17618 7086 17619
spec 17611 1 17620
= 7086 7086
spec 17603 5 1867
refl 7086
law 17624
mp 17622 17623 17625
intro 17626
mp 17605 17621 17627
mp 17480 17628 1867
mp 17543 17601 17629
* 933 5
s 17631
= 951 17632
imp 17633 89
all 17634
imp 17635 89
* 1 17632
+ 17637 278
= 17 17638
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 17636 17643
imp 17644 89
= 169 290
imp 17646 89
all 17647
imp 17648 89
imp 17649 15306
all 17650
all 17651
imp 17652 89
imp 17645 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
= 703 3468
imp 17662 89
all 17663
imp 17664 89
+ 3473 127
= 5 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
= 127 12896
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 12894 17678
imp 17679 89
= 112 12896
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 12894 17685
imp 17686 89
imp 17680 17687
imp 17521 17688
all 17689
all 17690
imp 17691 89
imp 17673 17692
imp 17693 89
imp 17694 89
all 17695
imp 17547 562
imp 377 17697
all 17698
= 8 255
imp 17700 89
all 17701
imp 17702 89
imp 17703 640
imp 377 17704
all 17705
* 933 127
s 17707
= 169 17708
imp 17709 89
all 17710
imp 17711 89
* 1 17708
+ 17713 17
= 5 17714
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
imp 17712 17719
imp 17720 89
= 278 662
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
imp 660 17726
imp 17727 89
imp 17728 676
imp 17649 17729
all 17730
all 17731
imp 17732 89
imp 17721 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 412 17738
imp 17706 17739
imp 636 17740
imp 412 514
imp 377 17742
all 17743
= 5 17352
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
imp 17350 17749
imp 17750 89
= 255 819
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 817 17756
imp 17757 89
= 112 819
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 817 17763
imp 17764 89
imp 17758 17765
imp 654 17766
all 17767
all 17768
imp 17769 89
imp 17751 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 510 17775
imp 17744 17776
imp 506 17777
all 17778
spec 692 1 1867
spec 691 5 17780
spec 17779 112 17781
spec 17741 17 17782
mp 373 17783 1867
mp 17699 17784 1867
= 17490 17
imp 17786 89
all 17787
imp 17788 89
= 113 17489
imp 17790 89
all 17791
imp 17792 89
+ 262 127
= 128 17794
imp 17795 89
all 17796
imp 17797 89
+ 17794 1
= 17799 5
imp 17800 89
all 17801
imp 17802 89
imp 17803 764
imp 17798 17804
= 4635 17
imp 17806 89
all 17807
imp 17808 89
imp 108 17543
imp 17809 17810
all 17811
spec 125 17 1867
spec 17812 17475 17813
spec 17805 5 17814
+ 17 278
= 17816 17475
spec 17791 278 1867
spec 6808 278 6809
mp 17817 17818 17819
intro 17820
mp 17793 17815 17821
mp 17789 17822 1867
mp 117 17785 17823
= 934 953
imp 17825 89
all 17826
imp 17827 89
+ 958 255
= 17 17829
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 17828 17834
imp 17835 89
= 169 288
imp 17837 89
all 17838
imp 17839 89
imp 16285 472
imp 17840 17841
all 17842
all 17843
imp 17844 89
imp 17836 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
all 17851
imp 17852 89
spec 17851 1 1867
imp 858 17687
imp 17521 17855
all 17856
all 17857
imp 17858 89
imp 17673 17859
imp 17860 89
spec 17656 17 1867
mp 17673 1867 1867
= 278 13331
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 13330 17868
imp 17869 89
= 127 13331
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
imp 13330 17875
imp 17876 89
imp 17870 17877
imp 3462 17878
= 278 819
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
imp 817 17884
imp 17885 89
imp 17758 17886
imp 17840 17887
all 17888
spec 17889 5 1867
spec 17879 1 17890
mp 17521 17891 1867
imp 13580 17870
imp 3462 17893
imp 16285 17758
imp 17840 17895
all 17896
spec 17897 5 1867
spec 17894 1 17898
mp 17521 17899 1867
mp 858 17900 1867
mp 17680 17892 17901
intro 17902
intro 17903
gen 17904
gen 17905
mp 17858 17863 17906
intro 17907
mp 17861 17862 17908
intro 17909
mp 17658 17854 17910
intro 17911
intro 17912
mp 17691 1867 1867
intro 17914
intro 17915
mp 17693 1867 17916
intro 17917
dne 17918
mp 17691 17913 17919
intro 17920
intro 17863
intro 17922
mp 17693 1867 17923
intro 17924
dne 17925
mp 17673 17921 17926
intro 17927
mp 17694 17928 1867
mp 17853 1867 17929
intro 17930
gen 17931
mp 17696 17824 17932
intro 17933
dne 17934
mp 17661 1867 17935
intro 17936
gen 17937
mp 17539 17630 17938
intro 17939
dne 17940
intro 17941
mp 17480 1867 1867
intro 17943
intro 17944
mp 17482 1867 17945
intro 17946
dne 17947
mp 17480 17942 17948
intro 17949
mp 17474 1867 1867
intro 17951
intro 17952
mp 17482 1867 17953
intro 17954
dne 17955
mp 17474 17950 17956
intro 17957
mp 17483 1867 1867
intro 17959
intro 17960
mp 17485 1867 17961
intro 17962
dne 17963
mp 17483 17958 17964
intro 17965
mp 377 1867 1867
intro 17967
intro 17968
mp 17485 1867 17969
intro 17970
dne 17971
mp 377 17966 17972
intro 17973
mp 17486 17974 1867
mp 17533 1867 17975
intro 17976
gen 17977
mp 17488 17505 17978
intro 17979
dne 17980
gen 17981
gen 17982
gen 17983
gen 17984
mp 843 17471 17985
intro 17986
= 169 127
imp 17988 89
all 17989
imp 17990 89
imp 826 17687
imp 17991 17992
all 17993
all 17994
imp 17995 89
all 17996
imp 17997 89
imp 412 17998
all 17999
= 25 17
imp 18001 89
all 18002
imp 18003 89
spec 17999 5 1867
spec 92 5 1867
mp 18004 18005 18006
intro 18007
= 169 702
imp 18009 89
all 18010
imp 18011 89
imp 18012 17992
all 18013
all 18014
imp 18015 89
all 18016
imp 18017 89
imp 569 18018
imp 17999 18019
all 18020
= 2 17
imp 18022 89
all 18023
imp 18024 89
= 169 0
imp 18026 89
all 18027
imp 18028 89
imp 18029 780
all 18030
all 18031
imp 18032 89
all 18033
imp 18034 89
imp 18025 18035
ind 17999
= 0 465
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 454 18042
imp 18043 89
imp 12903 18044
imp 18029 18045
all 18046
all 18047
spec 18033 0 1867
= 169 17
imp 18050 89
all 18051
imp 18052 89
spec 181 5 1867
= 250 5
imp 18055 89
all 18056
imp 18057 89
imp 97 18058
imp 254 18059
= 703 17
imp 18061 89
all 18062
imp 18063 89
imp 108 13636
imp 18064 18065
all 18066
spec 125 6 1867
spec 18067 0 18068
spec 18060 5 18069
mp 18029 18070 1867
spec 97 5 1867
mp 18025 18071 18072
mp 18053 18054 18073
intro 18074
dne 18075
intro 18076
intro 18077
gen 18078
gen 18079
mp 18048 18049 18080
intro 18081
intro 18082
mp 18036 18037 18083
mp 412 1867 1867
= 169 704
imp 18086 89
all 18087
imp 18088 89
imp 858 676
imp 18089 18090
all 18091
all 18092
imp 18093 89
all 18094
imp 18095 89
imp 13338 89
all 18097
imp 826 89
all 18099
imp 18100 89
= 288 465
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 454 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
all 18111
spec 482 278 1867
spec 18112 127 18113
spec 18101 5 18114
= 169 933
imp 18116 89
all 18117
imp 18118 89
imp 15305 17765
imp 18119 18120
all 18121
all 18122
imp 18123 89
all 18124
imp 18125 89
= 169 16444
imp 18127 89
all 18128
imp 18129 89
+ 16449 17
= 5 18131
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
imp 18130 18136
imp 18137 89
imp 17886 17765
imp 811 18139
all 18140
all 18141
imp 18142 89
imp 18138 18143
imp 18144 89
imp 18145 89
all 18146
= 233 278
imp 18148 89
all 18149
imp 18150 89
= 59 255
imp 18152 89
all 18153
imp 18154 89
imp 17547 18155
imp 377 18156
all 18157
* 704 255
s 18159
= 169 18160
imp 18161 89
all 18162
imp 18163 89
* 1 18160
+ 18165 17
= 5 18166
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
imp 18164 18171
imp 18172 89
= 255 851
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
imp 849 18178
imp 18179 89
= 112 851
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 849 18185
imp 18186 89
imp 18180 18187
imp 17521 18188
all 18189
all 18190
imp 18191 89
imp 18173 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 17547 18197
imp 18158 18198
imp 18151 18199
= 233 255
imp 18201 89
all 18202
imp 18203 89
= 59 262
imp 18205 89
all 18206
imp 18207 89
imp 412 18208
imp 377 18209
all 18210
= 5 15779
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 15777 18216
imp 18217 89
= 262 15298
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 15296 18223
imp 18224 89
= 112 15298
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
imp 15296 18230
imp 18231 89
imp 18225 18232
imp 654 18233
all 18234
all 18235
imp 18236 89
imp 18218 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 17703 18242
imp 18211 18243
imp 18204 18244
all 18245
= 290 662
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 660 18251
imp 18252 89
imp 18253 676
imp 654 18254
all 18255
all 18256
imp 18257 89
imp 650 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 412 18263
imp 643 18264
imp 636 18265
all 18266
all 18267
spec 692 5 1867
spec 18268 112 18269
spec 18246 17 18270
spec 18200 1 18271
mp 506 18272 1867
= 8 262
imp 18274 89
all 18275
imp 18276 89
imp 18277 18155
imp 377 18278
spec 18279 1 1867
mp 377 18280 1867
= 128 255
imp 18282 89
all 18283
imp 18284 89
= 25 278
imp 18286 89
all 18287
imp 18288 89
imp 17543 108
imp 18289 18290
spec 125 1 1867
spec 124 112 18292
spec 18291 278 18293
mp 510 18294 1867
mp 18285 18295 1867
mp 17703 18281 18296
intro 18297
intro 18298
gen 18299
mp 517 18273 18300
= 4306 127
imp 18302 89
all 18303
imp 18304 89
= 25 290
imp 18306 89
all 18307
imp 18308 89
imp 17583 108
imp 18309 18310
spec 124 255 18292
spec 18311 112 18312
= 8 290
imp 18314 89
all 18315
imp 18316 89
imp 13437 18317
= 8 288
imp 18319 89
all 18320
imp 18321 89
imp 858 18322
all 18323
= 8 884
imp 18325 89
all 18326
imp 18327 89
imp 17324 18328
all 18329
all 18330
spec 697 255 1867
spec 18331 278 18332
spec 18324 17 18333
spec 18318 1 18334
mp 13338 18335 1867
mp 18277 18313 18336
mp 18305 18337 1867
mp 510 18301 18338
= 169 935
imp 18340 89
all 18341
imp 18342 89
imp 16285 18187
imp 18343 18344
all 18345
all 18346
imp 18347 89
all 18348
imp 18349 89
spec 18348 1 1867
imp 8226 89
= 250 262
imp 18353 89
all 18354
imp 18355 89
= 255 13774
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 13773 18361
imp 18362 89
= 127 13774
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 13773 18368
imp 18369 89
imp 18363 18370
imp 18356 18371
= 278 15298
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 15296 18377
imp 18378 89
imp 18225 18379
imp 17649 18380
all 18381
spec 18382 5 1867
spec 18372 1 18383
mp 811 18384 1867
= 7 13084
imp 18386 89
all 18387
imp 18388 89
+ 13089 5
= 891 18390
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 18389 18395
imp 18396 89
imp 18397 18363
imp 18356 18398
imp 16323 18225
imp 17649 18400
all 18401
spec 18402 5 1867
spec 18399 1 18403
mp 811 18404 1867
mp 15305 18405 1867
mp 17886 18385 18406
intro 18407
= 25 255
imp 18409 89
all 18410
imp 18411 89
imp 1406 18058
imp 121 18413
spec 210 5 1867
spec 18414 278 18415
= 250 6
imp 18417 89
all 18418
imp 18419 89
imp 18420 121
spec 400 5 1867
spec 18421 278 18422
mp 18119 18423 1867
mp 18412 18416 18424
mp 18352 18425 1867
mp 811 18408 18426
mp 17765 1867 18427
intro 18428
* 6 290
s 18430
= 169 18431
imp 18432 89
all 18433
imp 18434 89
* 1 18431
+ 18436 17
= 127 18437
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
imp 18435 18442
imp 18443 89
subst 1879 5 278 1867 3535
* 933 288
s 18446
= 7 18447
imp 18448 89
all 18449
imp 18450 89
* 1 18447
+ 18452 5
= 884 18453
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 18451 18458
imp 18459 89
* 935 290
s 18461
= 7 18462
imp 18463 89
all 18464
imp 18465 89
* 1 18462
+ 18467 5
= 127 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 18466 18473
imp 18474 89
= 703 18447
imp 18476 89
all 18477
imp 18478 89
+ 18452 127
= 884 18480
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 18479 18485
imp 18486 89
* 935 884
s 18488
= 951 18489
imp 18490 89
all 18491
imp 18492 89
* 1 18489
+ 18494 278
= 891 18495
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 18493 18500
imp 18501 89
= 7 18489
imp 18503 89
all 18504
imp 18505 89
+ 18494 5
= 891 18507
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 18506 18512
imp 18513 89
imp 18514 11664
imp 18502 18515
* 1353 891
s 18517
= 169 18518
imp 18519 89
all 18520
imp 18521 89
* 1 18518
+ 18523 17
= 889 18524
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
imp 18522 18529
imp 18530 89
= 7 18518
imp 18532 89
all 18533
imp 18534 89
+ 18523 5
= 889 18536
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 18535 18541
imp 18542 89
imp 18543 104
imp 18531 18544
all 18545
* 249 889
s 18547
= 169 18548
imp 18549 89
all 18550
imp 18551 89
* 1 18548
+ 18553 17
= 1231 18554
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
imp 18552 18559
imp 18560 89
= 7 18548
imp 18562 89
all 18563
imp 18564 89
+ 18553 5
= 1231 18566
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
imp 18565 18571
imp 18572 89
imp 18573 104
imp 18561 18574
all 18575
all 18576
= 1229 605
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 604 18582
imp 18583 89
= 1229 280
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 277 18589
imp 18590 89
imp 18591 104
imp 18584 18592
all 18593
all 18594
all 18595
spec 759 288 1867
spec 18596 290 18597
spec 18577 278 18598
spec 18546 112 18599
spec 18516 1 18600
mp 18487 18601 1867
mp 18460 18602 1867
subst 18475 112 1 18603 1867
intro 18604
* 6 884
s 18606
= 169 18607
imp 18608 89
all 18609
imp 18610 89
* 1 18607
+ 18612 17
= 891 18613
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 18611 18618
imp 18619 89
subst 10042 278 5 18445 10044
subst 18620 5 278 18621 1867
mp 18460 18605 18622
subst 18444 278 5 18445 18623
mp 17765 1867 18624
intro 18625
mp 18352 18429 18626
intro 18627
dne 18628
intro 18629
intro 18630
gen 18631
gen 18632
mp 18123 18351 18633
intro 18634
intro 18635
mp 18142 1867 1867
intro 18637
intro 18638
mp 18144 1867 18639
intro 18640
dne 18641
mp 18142 18636 18642
intro 18643
mp 18138 1867 1867
intro 18645
intro 18646
mp 18144 1867 18647
intro 18648
dne 18649
mp 18138 18644 18650
intro 18651
mp 18145 18652 1867
mp 18350 1867 18653
intro 18654
gen 18655
mp 18147 18339 18656
intro 18657
dne 18658
mp 18126 1867 18659
intro 18660
gen 18661
mp 18098 18115 18662
intro 18663
dne 18664
mp 18096 1867 18665
intro 18666
gen 18667
mp 17997 18085 18668
intro 18669
dne 18670
intro 18671
= 25 168
imp 18673 89
all 18674
imp 18675 89
imp 186 108
imp 18676 18677
spec 124 193 18292
spec 18678 17 18679
spec 102 1 1867
mp 102 18680 18681
mp 569 18682 1867
mp 412 18672 18683
intro 18684
intro 18685
gen 18686
mp 18021 18084 18687
mp 18000 18008 18688
intro 18689
intro 18690
intro 18691
gen 18692
gen 18693
gen 18694
gen 18695
mp 793 17987 18696
intro 18697
+ 613 5
= 18699 278
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
imp 277 18704
imp 18705 89
+ 613 17
= 18707 278
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 604 18712
imp 18713 89
= 250 16444
imp 18715 89
all 18716
imp 18717 89
* 16444 1
+ 18719 112
= 18720 255
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 18718 18725
imp 18726 89
+ 18719 5
= 18728 255
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
imp 16448 18733
imp 18734 89
imp 18735 1405
imp 18727 18736
* 18160 1
+ 18738 17
= 18739 262
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 18164 18744
imp 18745 89
= 7 18160
imp 18747 89
all 18748
imp 18749 89
+ 18738 5
= 18751 262
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 18750 18756
imp 18757 89
imp 18758 104
imp 18746 18759
all 18760
= 728 290
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 727 18766
imp 18767 89
= 436 290
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 434 18773
imp 18774 89
imp 18775 104
imp 18768 18776
all 18777
all 18778
spec 747 127 1867
spec 18779 449 18780
spec 18761 5 18781
spec 18737 1 18782
imp 16457 18735
* 656 1
+ 18785 5
= 18786 262
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 660 18791
imp 18792 89
imp 669 18793
all 18794
= 290 465
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
imp 454 18800
imp 18801 89
= 456 290
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
imp 454 18807
imp 18808 89
imp 18802 18809
all 18810
all 18811
spec 752 127 1867
spec 18812 112 18813
spec 18795 17 18814
spec 18784 5 18815
mp 612 18816 1867
mp 18714 18783 18817
spec 18784 1 18815
mp 287 18819 1867
mp 18706 18818 18820
intro 18821
intro 18822
gen 18823
gen 18824
gen 18825
gen 18826
gen 18827
mp 760 18698 18828
intro 18829
mp 454 1867 1867
intro 18831
intro 18832
mp 471 1867 18833
intro 18834
dne 18835
mp 454 1867 18836
mp 469 1867 1867
intro 18838
intro 18839
mp 471 1867 18840
intro 18841
dne 18842
spec 18709 1 1867
* 273 5
+ 18845 17
= 18846 1
subst 11198 127 465 1867 11200
= 18846 42
= 613 279
spec 66 450 1867
spec 18850 1 18851
refl 456
law 18853
subst 18849 455 464 18852 18854
subst 18847 465 127 18848 18855
mp 457 18844 18856
intro 18857
mp 18711 1867 18858
intro 18859
gen 18860
mp 468 18843 18861
intro 18862
dne 18863
mp 460 18837 18864
intro 18865
intro 18866
gen 18867
gen 18868
gen 18869
gen 18870
mp 753 18830 18871
intro 18872
imp 714 89
all 18874
= 112 17
+ 709 17
= 710 18877
= 10775 6807
= 127 112
imp 18879 18880
= 4636 13
imp 18882 12519
all 18883
spec 46 112 1867
spec 18884 17 18885
spec 18881 709 18886
* 704 17
+ 18888 127
= 18889 1
* 704 1
+ 18891 112
+ 18888 112
= 18892 18893
imp 412 1405
imp 121 18895
spec 214 5 1867
spec 18896 1 18897
= 250 704
imp 18899 89
all 18900
imp 18901 89
= 703 933
imp 18903 89
all 18904
imp 18905 89
+ 3482 112
= 18907 255
+ 18891 127
= 18909 255
imp 18910 204
imp 18908 18911
imp 18906 18912
= 951 935
imp 18914 89
all 18915
imp 18916 89
+ 17631 127
= 18918 262
* 933 1
+ 18920 278
= 18921 262
imp 18922 204
imp 18919 18923
imp 18917 18924
all 18925
= 934 1353
imp 18927 89
all 18928
imp 18929 89
+ 952 278
= 18931 290
* 935 1
+ 18933 17
= 18934 290
imp 18935 204
imp 18932 18936
imp 18930 18937
all 18938
all 18939
= 703 1273
imp 18941 89
all 18942
imp 18943 89
+ 14684 112
= 18945 288
* 1353 1
+ 18947 17
= 18948 288
imp 18949 204
imp 18946 18950
imp 18944 18951
all 18952
all 18953
all 18954
= 710 884
= 713 884
imp 18957 204
imp 18956 18958
imp 708 18959
all 18960
all 18961
all 18962
all 18963
spec 722 278 1867
spec 18964 127 18965
spec 18955 17 18966
spec 18940 112 18967
spec 18926 1 18968
spec 18913 5 18969
mp 18902 18970 1867
mp 714 18971 1867
mp 711 18972 1867
mp 108 18898 18973
= 951 933
imp 18975 89
all 18976
imp 18977 89
= 18889 255
= 18892 255
imp 18980 412
imp 18979 18981
imp 18978 18982
= 934 935
imp 18984 89
all 18985
imp 18986 89
+ 17631 278
= 18988 262
+ 18920 127
= 18990 262
imp 18991 204
imp 18989 18992
imp 18987 18993
all 18994
= 1367 1353
imp 18996 89
all 18997
imp 18998 89
+ 952 255
= 19000 290
imp 19001 18936
imp 18999 19002
all 19003
all 19004
spec 18955 112 18966
spec 19005 17 19006
spec 18995 5 19007
spec 18983 1 19008
mp 708 19009 1867
mp 711 19010 1867
mp 714 19011 1867
mp 204 18974 19012
subst 1879 5 1 19013 3535
subst 3542 1 5 19014 3550
refl 18877
law 19016
subst 18894 5 1 19015 19017
= 1 18907
refl 713
law 19020
subst 19019 713 278 1867 19021
subst 14223 713 18877 19018 19022
subst 18890 278 18877 19023 1867
mp 18878 18887 19024
mp 18876 1867 19025
intro 19026
gen 19027
mp 18875 1867 19028
intro 19029
dne 19030
mp 37 1867 19031
intro 19032
gen 19033
mp 731 1867 19034
intro 19035
dne 19036
intro 19037
mp 739 1867 1867
intro 19039
intro 19040
mp 741 1867 19041
intro 19042
dne 19043
mp 739 19038 19044
intro 19045
mp 434 1867 1867
intro 19047
intro 19048
mp 741 1867 19049
intro 19050
dne 19051
mp 434 19046 19052
intro 19053
mp 742 19054 1867
intro 19055
mp 732 1867 1867
intro 19057
intro 19058
mp 734 1867 19059
intro 19060
dne 19061
mp 732 19056 19062
intro 19063
mp 727 1867 1867
intro 19065
intro 19066
mp 734 1867 19067
intro 19068
dne 19069
mp 727 19064 19070
intro 19071
mp 735 19072 1867
intro 19073
intro 19074
gen 19075
gen 19076
gen 19077
gen 19078
mp 748 18873 19079
intro 19080
s 18889
+ 19082 1
= 19083 18889
imp 19084 89
all 19085
imp 19086 89
spec 181 710 1867
+ 18907 1
= 19089 18889
imp 19090 89
all 19091
imp 19092 89
= 19083 18907
imp 19094 89
all 19095
imp 19096 89
* 933 112
+ 19098 278
s 19099
+ 19100 1
* 933 17
+ 19102 127
= 19101 19103
imp 19104 89
all 19105
imp 19106 89
+ 19103 1
= 19108 5
imp 19109 89
all 19110
imp 19111 89
= 19101 5
imp 19113 89
all 19114
imp 19115 89
imp 19112 19116
imp 19107 19117
* 935 127
+ 19119 255
s 19120
+ 19121 1
= 19122 17
imp 19123 89
all 19124
imp 19125 89
= 19122 5
imp 19127 89
all 19128
imp 19129 89
imp 108 19130
imp 19126 19131
all 19132
s 710
spec 125 19134 1867
spec 19133 713 19135
spec 19118 710 19136
+ 18888 704
+ 19138 1
= 19139 18907
imp 19140 89
all 19141
imp 19142 89
= 19083 19138
imp 19144 89
all 19145
imp 19146 89
+ 19098 933
= 19101 19148
imp 19149 89
all 19150
imp 19151 89
+ 19148 1
= 19153 5
imp 19154 89
all 19155
imp 19156 89
imp 19157 19116
imp 19152 19158
+ 709 702
spec 19133 19160 19135
spec 19159 713 19161
+ 18888 702
+ 19163 1
= 19164 19138
imp 19165 89
all 19166
imp 19167 89
= 19083 19163
imp 19169 89
all 19170
imp 19171 89
+ 19098 704
= 19101 19173
imp 19174 89
all 19175
imp 19176 89
+ 19173 1
= 19178 5
imp 19179 89
all 19180
imp 19181 89
imp 19182 19116
imp 19177 19183
+ 709 249
spec 19133 19185 19135
spec 19184 19160 19186
= 19134 19185
= 19082 1
imp 19189 19116
spec 110 19134 1867
spec 19190 19185 19191
= 1 19163
addS 709 112
law 19194
refl 19185
law 19196
subst 19193 19185 19134 19195 19197
mp 19188 19192 19198
mp 19172 19187 19199
+ 18888 1
= 19201 18888
imp 19202 89
all 19203
imp 19204 89
+ 19098 1
= 19206 19098
imp 19207 89
all 19208
imp 19209 89
+ 19098 5
= 19178 19211
imp 19212 89
all 19213
imp 19214 89
imp 13646 19215
imp 19210 19216
+ 19119 1
= 19218 19119
imp 19219 89
all 19220
imp 19221 89
+ 19119 17
+ 19223 1
+ 19119 5
= 19224 19225
imp 19226 89
all 19227
imp 19228 89
imp 108 19229
imp 19222 19230
all 19231
* 1353 278
+ 19233 1
= 19234 112
imp 19235 89
all 19236
imp 19237 89
+ 19233 17
+ 19239 1
= 19240 135
imp 19241 89
all 19242
imp 19243 89
imp 108 19244
imp 19238 19245
all 19246
all 19247
spec 144 709 1867
spec 19248 709 19249
spec 19232 249 19250
spec 19217 702 19251
spec 92 709 1867
mp 19205 19252 19253
mp 708 19254 1867
mp 19168 19200 19255
mp 19147 19162 19256
+ 3482 1
= 19258 18907
imp 19259 89
all 19260
imp 19261 89
= 19139 3482
imp 19263 89
all 19264
imp 19265 89
= 19153 19102
imp 19267 89
all 19268
imp 19269 89
+ 19102 1
= 19271 5
imp 19272 89
all 19273
imp 19274 89
imp 19275 19157
imp 19270 19276
+ 19119 935
+ 19278 1
= 19279 17
imp 19280 89
all 19281
imp 19282 89
= 19279 5
imp 19284 89
all 19285
imp 19286 89
imp 108 19287
imp 19283 19288
all 19289
spec 125 19160 1867
spec 19290 712 19291
spec 19277 713 19292
* 704 168
+ 19294 1
= 19295 3482
imp 19296 89
all 19297
imp 19298 89
= 19139 19294
imp 19300 89
all 19301
imp 19302 89
* 933 249
= 19153 19304
imp 19305 89
all 19306
imp 19307 89
+ 19304 1
= 19309 5
imp 19310 89
all 19311
imp 19312 89
imp 19313 19157
imp 19308 19314
* 702 6
spec 19290 19316 19291
spec 19315 712 19317
= 19160 19316
= 19138 1
imp 19320 19157
spec 110 19160 1867
spec 19321 19316 19322
= 1 19294
mulS 702 5
law 19325
refl 19316
law 19327
subst 19324 19316 19160 19326 19328
mp 19319 19323 19329
mp 19303 19318 19330
= 951 704
imp 19332 89
all 19333
imp 19334 89
= 934 933
imp 19336 89
all 19337
imp 19338 89
= 19309 17631
imp 19340 89
all 19341
imp 19342 89
imp 18058 19343
imp 19339 19344
= 1367 935
imp 19346 89
all 19347
imp 19348 89
* 935 17
+ 19350 1
= 19351 952
imp 19352 89
all 19353
imp 19354 89
imp 108 19355
imp 19349 19356
all 19357
= 1354 112
imp 19359 89
all 19360
imp 19361 89
* 1353 17
+ 19363 1
= 19364 148
imp 19365 89
all 19366
imp 19367 89
imp 108 19368
imp 19362 19369
all 19370
all 19371
spec 157 702 1867
spec 19372 702 19373
spec 19358 6 19374
spec 19345 1 19375
spec 92 702 1867
mp 19335 19376 19377
mp 186 19378 1867
mp 19299 19331 19379
mp 19266 19293 19380
= 713 713
spec 19260 17 1867
mp 19382 19383 19021
intro 19384
mp 19262 19381 19385
mp 19143 19257 19386
mp 19097 19137 19387
= 713 710
= 18907 1
imp 19390 19112
spec 110 713 1867
spec 19391 710 19392
= 1 18889
refl 710
law 19395
subst 19394 710 278 1867 19396
subst 19390 278 710 19397 1867
mp 19389 19393 19398
mp 19093 19388 19399
mp 19087 19088 19400
intro 19401
imp 204 89
spec 700 1 1867
spec 699 5 19404
mp 19403 19405 1867
mp 186 19402 19406
intro 19407
dne 19408
intro 19409
intro 19410
intro 19411
gen 19412
gen 19413
gen 19414
gen 19415
gen 19416
gen 19417
mp 723 19081 19418
intro 19419
imp 3542 89
spec 210 1 1867
spec 209 5 19422
imp 420 412
spec 206 5 1867
spec 19424 1 19425
mp 200 19426 1867
mp 204 19423 19427
imp 1405 121
spec 110 5 1867
spec 19429 1 19430
subst 3542 1 5 1867 3550
mp 104 19431 19432
mp 108 1867 19433
intro 19434
mp 19421 19428 19435
intro 19436
gen 19437
gen 19438
mp 701 19420 19439
intro 19440
+ 5 464
= 19442 127
spec 18287 464 1867
* 5 273
+ 17 19445
= 19446 1
spec 6347 464 6348
subst 19447 465 127 18848 19448
mp 19443 19444 19449
intro 19450
mp 18289 1867 19451
intro 19452
gen 19453
mp 468 18843 19454
intro 19455
dne 19456
intro 19457
gen 19458
gen 19459
gen 19460
gen 19461
mp 698 19441 19462
intro 19463
= 7 127
imp 19465 89
all 19466
imp 19467 89
* 17080 1
* 16444 17
s 19470
= 19469 19471
imp 19472 89
all 19473
imp 19474 89
imp 19468 19475
all 19476
imp 19477 89
all 19478
imp 204 514
imp 377 19480
all 19481
* 6 255
s 19483
* 19484 1
* 257 17
s 19486
= 19485 19487
imp 19488 89
all 19489
imp 19490 89
imp 569 19491
all 19492
imp 19493 89
all 19494
imp 19495 89
imp 19482 19496
imp 506 19497
spec 586 17 1867
spec 19498 5 19499
mp 636 19500 1867
mp 643 19501 1867
+ 16449 112
= 5 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 18718 19508
imp 19509 89
imp 826 17765
imp 811 19511
all 19512
all 19513
imp 19514 89
imp 19510 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
s 18845
* 272 278
+ 19522 17
* 19521 19523
+ 278 19524
= 19525 605
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 604 19530
imp 19531 89
* 18160 112
s 19533
* 18159 262
+ 19535 127
* 19534 19536
+ 262 19537
= 19538 662
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 660 19543
imp 19544 89
imp 669 19545
imp 654 19546
all 19547
all 19548
imp 19549 89
imp 19532 19550
imp 19551 89
s 455
* 449 127
+ 19554 5
* 19553 19555
+ 127 19556
spec 19518 19557 1867
= 25 272
imp 19559 89
all 19560
imp 19561 89
imp 121 18420
spec 175 5 1867
spec 19563 449 19564
= 128 272
imp 19566 89
all 19567
imp 19568 89
= 25 127
imp 19570 89
all 19571
imp 19572 89
= 113 278
imp 19574 89
all 19575
imp 19576 89
imp 17543 121
imp 19577 19578
= 128 17
imp 19580 89
all 19581
imp 19582 89
imp 108 764
imp 19583 19584
all 19585
spec 125 5 1867
spec 19586 112 19587
spec 19579 449 19588
mp 19573 19589 1867
+ 14196 1
= 19591 272
imp 19592 89
all 19593
imp 19594 89
= 128 14196
imp 19596 89
all 19597
imp 19598 89
= 4635 13285
imp 19600 89
all 19601
imp 19602 89
+ 13285 1
= 19604 5
imp 19605 89
all 19606
imp 19607 89
imp 19608 17543
imp 19603 19609
= 3994 17
imp 19611 89
all 19612
imp 19613 89
imp 108 17554
imp 19614 19615
all 19616
spec 125 112 1867
spec 19617 218 19618
spec 19610 449 19619
= 112 218
imp 11664 17543
spec 110 112 1867
spec 19622 218 19623
= 1 14196
spec 56 112 1867
refl 218
law 19627
subst 19625 218 112 19626 19628
mp 19621 19624 19629
mp 19599 19620 19630
= 128 127
imp 19632 89
all 19633
imp 19634 89
= 233 249
imp 19636 89
all 19637
imp 19638 89
= 233 702
imp 19640 89
all 19641
imp 19642 89
= 19604 709
imp 19644 89
all 19645
imp 19646 89
imp 17543 19647
imp 19643 19648
= 233 704
imp 19650 89
all 19651
imp 19652 89
+ 14259 1
= 19654 3482
imp 19655 89
all 19656
imp 19657 89
imp 108 19658
imp 19653 19659
all 19660
= 19654 148
imp 19662 89
all 19663
imp 19664 89
imp 108 19665
imp 636 19666
all 19667
all 19668
spec 157 51 1867
spec 19669 168 19670
spec 19661 112 19671
spec 19649 112 19672
spec 368 17 1867
mp 19639 19673 19674
spec 92 112 1867
mp 19635 19675 19676
mp 19595 19631 19677
mp 19569 19590 19678
mp 19562 19565 19679
mp 604 1867 19680
* 1 19555
+ 19682 127
* 19683 450
+ 19684 5
= 19557 19685
spec 19527 19683 1867
s 613
* 19688 19523
+ 278 19689
* 1 19523
+ 19691 278
* 19692 273
+ 19693 17
= 19690 19694
s 18719
* 16443 255
+ 19697 5
* 19696 19698
+ 255 19699
* 1 19698
+ 19701 255
* 19702 16444
+ 19703 5
= 19700 19704
all 19705
s 18738
* 18159 17
+ 19708 5
* 19707 19709
+ 17 19710
* 1 19709
+ 19712 17
* 19713 18160
+ 19714 5
= 19711 19715
all 19716
all 19717
spec 599 449 1867
spec 19718 127 19719
spec 19706 5 19720
spec 19695 1 19721
mp 19686 19687 19722
intro 19723
mp 19529 19681 19724
intro 19725
mp 19532 1867 19726
= 18785 19537
imp 19728 89
all 19729
imp 19730 89
* 15773 1
= 19732 5
imp 19733 89
all 19734
imp 19735 89
= 9932 15779
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 15777 19741
imp 19742 89
imp 19736 19743
imp 15786 19744
+ 19697 112
* 19471 19746
= 169 17333
imp 19748 89
all 19749
imp 19750 89
+ 17338 17
= 288 19752
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
imp 19751 19757
imp 19758 89
* 17333 1
= 19760 5
imp 19761 89
all 19762
imp 19763 89
+ 288 5
= 19765 19752
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 19751 19770
imp 19771 89
imp 19764 19772
imp 19759 19773
all 19774
* 13190 1
= 19776 5
imp 19777 89
all 19778
imp 19779 89
+ 884 5
= 19781 13196
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
imp 13194 19786
imp 19787 89
imp 19780 19788
imp 13203 19789
all 19790
all 19791
+ 891 5
= 19793 605
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 604 19798
imp 19799 89
imp 617 19800
imp 16799 19801
all 19802
all 19803
all 19804
spec 631 255 1867
spec 19805 278 19806
spec 19792 5 19807
spec 19775 1 19808
spec 19745 19747 19809
mp 669 19810 1867
= 18785 19534
imp 19812 89
all 19813
imp 19814 89
* 933 262
s 19816
* 19817 127
s 19818
= 19732 19819
imp 19820 89
all 19821
imp 19822 89
* 19819 5
= 19732 19824
imp 19825 89
all 19826
imp 19827 89
imp 19823 19828
= 19760 17
imp 19830 89
all 19831
imp 19832 89
= 19760 69
imp 19834 89
all 19835
imp 19836 89
imp 19833 19837
all 19838
spec 397 17080 1867
spec 19839 19471 19840
spec 19829 19746 19841
= 7 255
imp 19843 89
all 19844
imp 19845 89
* 16865 1
= 19847 19819
imp 19848 89
all 19849
imp 19850 89
imp 19846 19851
spec 19852 5 1867
mp 654 19853 1867
mp 19815 19842 19854
mp 19731 19811 19855
intro 19856
intro 19857
gen 19858
gen 19859
mp 19549 19727 19860
intro 19861
mp 19552 19558 19862
intro 19863
mp 19520 1867 19864
intro 19865
gen 19866
mp 19479 19502 19867
intro 19868
dne 19869
intro 19870
intro 19871
intro 19872
gen 19873
gen 19874
gen 19875
gen 19876
mp 693 19464 19877
intro 19878
mp 604 1867 1867
intro 19880
intro 19881
mp 611 1867 19882
intro 19883
dne 19884
mp 604 1867 19885
mp 609 1867 1867
intro 19887
intro 19888
mp 611 1867 19889
intro 19890
dne 19891
+ 255 17
= 19893 19503
imp 19894 89
all 19895
imp 19896 89
= 18719 17
imp 19898 89
all 19899
+ 262 112
+ 18165 127
= 19901 19902
imp 19903 89
all 19904
imp 19905 89
* 8 16444
+ 19907 112
= 19893 19908
spec 19904 8 1867
* 18 18160
+ 19911 127
= 6807 19912
* 5 16444
+ 19914 112
subst 10528 255 19915 1867 10530
* 17 18160
+ 19917 127
+ 19918 1
= 19919 19912
* 18160 5
= 1 19921
refl 18719
law 19923
subst 19922 18719 17 1867 19924
subst 5645 17 18719 19925 5647
+ 19918 19921
= 19927 1
* 1 3653
* 5 3653
* 5 278
+ 19931 112
+ 19930 19932
+ 5 19933
+ 3663 19934
+ 19929 19935
+ 1 19936
= 1 19912
= 19912 1
+ 19930 19931
+ 5 19940
+ 3663 19941
+ 19929 19942
+ 1 19943
+ 19944 112
* 278 255
* 5 19946
* 17 19946
* 17 255
+ 19948 19949
+ 17 19950
+ 1328 19951
+ 19947 19952
+ 5 19953
+ 19954 127
= 19955 1
+ 19943 112
+ 1 19957
+ 19953 127
+ 5 19959
= 19960 8
= 19959 1
+ 19942 112
+ 19929 19963
+ 19952 127
+ 19947 19965
+ 19947 1
= 19966 19967
= 19965 1
+ 19941 112
+ 3663 19970
+ 19951 127
+ 1328 19972
+ 1328 1
= 19973 19974
= 19972 1
+ 19940 112
+ 5 19977
+ 19950 127
+ 17 19979
= 19980 25
+ 19950 1
+ 19949 1
+ 19948 19983
= 19982 19984
* 255 262
* 112 19986
+ 19987 5
+ 19988 1
+ 19987 8
= 19989 19990
all 19991
spec 23 19930 1867
spec 19992 19931 19993
spec 19985 112 19994
refl 19978
law 19996
subst 19981 19977 19933 19995 19997
+ 19951 1
+ 17 19982
= 19999 20000
+ 112 8
= 159 20002
all 20003
spec 23 5 1867
spec 20004 19940 20005
spec 20001 112 20006
subst 19976 19978 19934 19998 20007
refl 19971
law 20009
subst 19975 19970 19934 20008 20010
+ 19952 1
+ 1328 19999
= 20012 20013
+ 5639 5
+ 20015 1
+ 5639 8
= 20016 20017
all 20018
spec 23 3663 1867
spec 20019 19941 20020
spec 20014 112 20021
subst 19969 19971 19935 20011 20022
refl 19964
law 20024
subst 19968 19963 19935 20023 20025
+ 19953 1
+ 19947 20012
= 20027 20028
* 17 19986
+ 20030 5
+ 20031 1
+ 20030 8
= 20032 20033
all 20034
spec 23 19929 1867
spec 20035 19942 20036
spec 20029 112 20037
subst 19962 19964 19936 20026 20038
refl 19958
law 20040
subst 19961 19957 19936 20039 20041
+ 19954 1
+ 5 20027
= 20043 20044
spec 23 1 1867
spec 22 19943 20046
spec 20045 112 20047
subst 19956 19958 19937 20042 20048
= 19912 10775
= 19911 1
+ 3653 278
+ 51 20052
* 13 20053
+ 5 17
+ 19946 255
+ 51 20056
* 20055 20057
= 20058 1
+ 19929 3663
+ 1 20060
+ 20061 19941
+ 19947 1328
+ 5 20063
+ 20064 19951
= 20065 1
+ 20060 19941
+ 1 20067
+ 20063 19951
+ 5 20069
= 20070 8
+ 20063 1
+ 19947 19974
= 20072 20073
spec 20035 3663 20036
spec 20074 19941 20075
refl 20068
law 20077
subst 20071 20067 19943 20076 20078
+ 20064 1
+ 5 20072
= 20080 20081
spec 22 20060 20046
spec 20082 19941 20083
subst 20066 20068 19944 20079 20084
* 1 20053
* 5 20053
+ 20086 20087
* 5 20057
* 17 20057
+ 20089 20090
= 20091 1
+ 20061 20087
+ 20064 20090
= 20094 20080
= 20090 1
* 5 51
* 5 20052
+ 20097 20098
* 17 20056
+ 7102 20100
= 20101 1
+ 5 20098
+ 17 20100
= 20104 25
+ 19946 1
* 17 20106
+ 19948 70
= 20107 20108
spec 6243 3653 6244
spec 20109 278 20110
refl 20103
law 20112
subst 20105 20098 19940 20111 20113
+ 1 20100
= 20101 20115
spec 53 5 1867
refl 20099
law 20118
subst 20116 20097 5 20117 20119
subst 20102 20103 19941 20114 20120
* 17 233
+ 7102 70
= 20122 20123
spec 6243 51 6244
spec 20124 20052 20125
subst 20096 20099 19941 20121 20126
refl 20093
law 20128
subst 20095 20087 19941 20127 20129
+ 1 20090
= 20091 20131
= 20089 1
* 1 20052
+ 52 20134
* 5 20056
+ 20097 20136
= 20137 1
+ 1 20134
+ 5 20136
= 20140 8
* 5 20106
+ 19947 59
= 20142 20143
spec 74 1 1867
spec 73 3653 20145
spec 20144 278 20146
refl 20139
law 20148
subst 20141 20134 20060 20147 20149
+ 1 20136
= 20137 20151
spec 53 1 1867
refl 20135
law 20154
subst 20152 52 1 20153 20155
subst 20138 20139 20061 20150 20156
* 5 233
+ 20097 59
= 20158 20159
spec 73 51 20145
spec 20160 20052 20161
subst 20133 20135 20061 20157 20162
refl 20088
law 20164
subst 20132 20086 20061 20163 20165
subst 20092 20093 20062 20130 20166
* 20055 1
+ 59 70
= 20168 20169
spec 80 1 1867
spec 79 5 20171
spec 20170 20053 20172
subst 20059 20088 20062 20167 20173
subst 20059 20062 19944 20085 20174
* 13 16444
* 20055 18160
= 20177 20168
= 18160 1
+ 20052 51
+ 20056 51
= 20181 1
+ 51 278
+ 3653 20183
+ 19946 233
+ 51 20106
= 20185 20186
+ 19986 8
+ 19986 1
+ 5 20189
= 20188 20190
all 20191
spec 34 3653 1867
spec 20192 51 20193
spec 20187 278 20194
+ 3653 5653
+ 19946 5656
= 20197 20106
spec 3996 51 3997
refl 20196
law 20200
subst 20198 5653 20183 20199 20201
+ 20056 1
+ 19946 3994
= 20203 20204
+ 19986 5
+ 20206 1
= 20207 20188
all 20208
spec 23 3653 1867
spec 20209 278 20210
spec 20205 51 20211
subst 20182 20196 20184 20202 20212
subst 20182 20184 20053 20195 20213
s 20052
= 1 20181
+ 20052 0
s 20217
+ 20056 0
s 20219
= 20220 193
add0 20052
law 20222
refl 20218
law 20224
subst 20221 20217 20052 20223 20225
addS 20052 0
law 20227
subst 20182 20218 20215 20226 20228
refl 20180
law 20230
subst 20216 20180 20215 20229 20231
= 18160 193
= 18159 1
+ 51 127
* 20235 278
* 20183 255
= 20237 1
+ 278 3653
spec 3996 3653 3997
+ 13285 3653
+ 13167 19946
+ 1 19946
= 20242 20243
spec 56 278 1867
refl 20241
law 20246
subst 20244 13285 278 20245 20247
* 20183 1
+ 55 1329
= 20249 20250
spec 6544 127 6545
spec 20251 278 20252
subst 20238 20241 20239 20248 20253
subst 20238 20239 20052 20240 20254
= 18159 1332
= 704 1
+ 127 51
spec 4637 51 4638
= 1 5653
= 5653 1
+ 127 0
s 20262
s 8195
= 20264 193
add0 127
law 20266
refl 20263
law 20268
subst 20265 20262 127 20267 20269
addS 127 0
law 20271
subst 20261 20263 702 20270 20272
refl 20258
law 20274
subst 20260 20258 702 20273 20275
subst 20257 20258 20235 20259 20276
refl 16443
law 20278
subst 20256 702 20235 20277 20279
subst 20234 20236 20052 20255 20280
refl 16444
law 20282
subst 20233 16443 20052 20281 20283
subst 20179 20215 20180 20232 20284
subst 20179 20180 20053 20214 20285
refl 20176
law 20287
subst 20178 16444 20053 20286 20288
= 19911 18165
spec 6347 1 6348
refl 19907
law 20292
subst 20290 8 13 20291 20293
subst 20051 20176 20054 20289 20294
subst 20051 20054 19944 20175 20295
refl 19908
law 20297
subst 20050 19907 19944 20296 20298
subst 19939 19945 19937 20049 20299
subst 19938 19908 19937 20300 20298
+ 19934 20061
+ 19949 127
+ 19948 20303
+ 17 20304
+ 20305 20064
= 20306 1
+ 3663 19933
+ 19929 20308
+ 1 20309
+ 5 20310
+ 1328 20304
+ 19947 20312
+ 5 20313
+ 17 20314
= 20315 1
+ 5 20309
+ 1 20317
+ 17 20313
+ 5 20319
= 20320 8
= 20319 1
+ 5 20308
+ 19929 20323
+ 17 20312
+ 19947 20325
= 20326 19967
+ 17 19974
+ 1328 25
= 20328 20329
+ 5 113
= 20002 20331
all 20332
spec 34 5 1867
spec 20333 3663 20334
spec 20330 19933 20335
refl 20324
law 20337
subst 20327 20323 19935 20336 20338
+ 17 19967
+ 19947 25
= 20340 20341
spec 20333 19929 20334
spec 20342 20308 20343
subst 20322 20324 19936 20339 20344
refl 20318
law 20346
subst 20321 20317 19936 20345 20347
spec 20333 1 20334
spec 32 20309 20349
subst 20316 20318 19937 20348 20350
+ 19933 20061
+ 5 20352
+ 20304 20064
+ 17 20354
= 20355 25
= 20354 1
+ 3663 19932
+ 19929 20358
+ 1 20359
+ 19930 20360
+ 1328 20303
+ 19947 20362
+ 5 20363
+ 19948 20364
= 20365 1
+ 19930 20359
+ 1 20367
+ 19948 20363
+ 5 20369
= 20370 8
= 20369 1
+ 19930 20358
+ 19929 20373
+ 19948 20362
+ 19947 20375
= 20376 19967
+ 19948 19974
+ 19948 1
+ 1328 20379
= 20378 20380
+ 19987 1
+ 5 20382
= 19990 20383
all 20384
spec 34 19930 1867
spec 20385 3663 20386
spec 20381 19932 20387
refl 20374
law 20389
subst 20377 20373 20308 20388 20390
+ 19948 19967
+ 19947 20379
= 20392 20393
spec 20385 19929 20386
spec 20394 20358 20395
subst 20372 20374 20309 20391 20396
refl 20368
law 20398
subst 20371 20367 20309 20397 20399
+ 19948 8
+ 5 20379
= 20401 20402
spec 20385 1 20386
spec 20403 20359 20404
subst 20366 20368 20310 20400 20405
+ 19932 20061
+ 19930 20407
+ 20303 20064
+ 19948 20409
= 20410 20379
= 20409 1
+ 3663 112
+ 19929 20413
+ 1 20414
+ 19931 20415
+ 1328 127
+ 19947 20417
+ 5 20418
+ 19949 20419
= 20420 1
+ 19931 20414
+ 1 20422
+ 19949 20418
+ 5 20424
= 20425 8
= 20424 1
+ 19931 20413
+ 19929 20428
+ 19949 20417
+ 19947 20430
= 20431 19967
+ 19949 19974
+ 1328 19983
= 20433 20434
* 112 262
+ 20436 8
+ 20436 1
+ 5 20438
= 20437 20439
all 20440
spec 34 19931 1867
spec 20441 3663 20442
spec 20435 112 20443
refl 20429
law 20445
subst 20432 20428 20358 20444 20446
+ 19949 19967
+ 19947 19983
= 20448 20449
spec 20441 19929 20442
spec 20450 20413 20451
subst 20427 20429 20359 20447 20452
refl 20423
law 20454
subst 20426 20422 20359 20453 20455
+ 19949 8
+ 5 19983
= 20457 20458
spec 20441 1 20442
spec 20459 20414 20460
subst 20421 20423 20360 20456 20461
+ 112 20061
+ 19931 20463
+ 127 20064
+ 19949 20465
= 20466 19983
= 20465 1
+ 112 20060
+ 1 20469
+ 127 20063
+ 5 20471
= 20472 8
= 20471 1
+ 112 3663
+ 19929 20475
+ 127 1328
+ 19947 20477
= 20478 19967
spec 10776 3663 10777
refl 20476
law 20481
subst 20479 20475 20413 20480 20482
+ 127 19967
+ 19947 128
= 20484 20485
+ 278 8
+ 5 4635
= 20487 20488
all 20489
spec 34 112 1867
spec 20490 19929 20491
spec 20486 3663 20492
subst 20474 20476 20414 20483 20493
refl 20470
law 20495
subst 20473 20469 20414 20494 20496
spec 20490 1 20491
spec 6961 20060 20498
subst 20468 20470 20415 20497 20499
refl 20464
law 20501
subst 20467 20463 20415 20500 20502
+ 20303 1
+ 19949 128
= 20504 20505
+ 20436 5
+ 20507 1
= 20508 20437
all 20509
spec 23 19931 1867
spec 20510 112 20511
spec 20506 20061 20512
subst 20412 20464 20416 20503 20513
subst 20412 20416 20360 20462 20514
refl 20408
law 20516
subst 20411 20407 20360 20515 20517
+ 20304 1
+ 19948 20504
= 20519 20520
spec 19992 19932 19993
spec 20521 20061 20522
subst 20357 20408 20361 20518 20523
subst 20357 20361 20310 20406 20524
refl 20353
law 20526
subst 20356 20352 20310 20525 20527
+ 20305 1
+ 17 20519
= 20529 20530
spec 20004 19933 20005
spec 20531 20061 20532
subst 20307 20353 20311 20528 20533
subst 20307 20311 19937 20351 20534
+ 19934 18719
+ 20305 19921
= 20537 20529
= 19921 1
* 20053 1
* 20057 5
= 20541 1
* 20052 1
+ 55 20543
* 20056 5
+ 234 20545
= 20546 1
+ 1 20543
+ 5 20545
= 20549 8
= 20545 1
+ 3654 1329
* 19946 5
+ 20553 3674
= 20554 1
+ 19929 1329
+ 19947 3674
= 20557 19967
spec 3616 1 3617
refl 20556
law 20560
subst 20558 1329 3663 20559 20561
+ 1 3674
= 20554 20563
= 20553 1
* 127 3663
* 278 1328
= 20567 1
* 1874 278
* 19931 1
* 5 1329
= 20570 20571
spec 85 127 6071
spec 20572 278 20573
* 3613 278
* 3625 255
= 20576 1332
spec 3664 1 3665
refl 20575
law 20579
subst 20577 3613 1874 20578 20580
= 1 20576
spec 3678 1 3679
spec 3628 278 20583
subst 20582 20575 20566 20584 20580
subst 20568 20575 20569 20581 20585
subst 20568 20569 19929 20574 20586
* 278 3674
= 20588 1329
refl 3655
law 20590
subst 20589 1329 3663 20559 20591
* 19946 1
* 278 3615
= 20593 20594
spec 3678 278 3679
spec 20595 1 20596
subst 20565 3655 20566 20592 20597
subst 20565 20566 19929 20587 20598
refl 20552
law 20600
subst 20564 3654 19929 20599 20601
subst 20555 20556 20060 20562 20602
* 20056 1
+ 20593 3615
= 20604 20605
* 20206 1
* 19986 1
+ 20608 59
= 20607 20609
all 20610
spec 80 3653 1867
spec 20611 278 20612
spec 20606 1 20613
subst 20551 20552 20060 20603 20614
refl 20548
law 20616
subst 20550 20543 20060 20615 20617
+ 1 20545
= 20546 20619
spec 56 1 1867
refl 20544
law 20622
subst 20620 55 1 20621 20623
subst 20547 20548 20061 20618 20624
* 20057 1
+ 55 20604
= 20626 20627
spec 6544 20052 6545
spec 20628 1 20629
subst 20542 20544 20061 20625 20630
= 19921 64
subst 20632 16444 20053 20286 19924
subst 20539 20540 20061 20631 20633
refl 20536
law 20635
subst 20538 18719 20061 20634 20636
+ 1 19921
= 19927 20638
= 19918 1
= 19918 10775
= 19917 1
= 19917 70
refl 19914
law 20644
subst 20643 16444 20053 20286 20645
subst 20642 20087 19941 20127 20646
refl 19915
law 20648
subst 20641 19914 19941 20647 20649
subst 20640 19970 19934 20008 20650
+ 19915 18719
refl 20652
law 20653
subst 20639 19915 19934 20651 20654
subst 19928 20536 20302 20637 20655
subst 19928 20302 19937 20535 20656
subst 19928 19937 19908 20301 20657
subst 19920 18719 17 19926 20658
subst 19913 19915 255 19916 20659
mp 19909 19910 20660
intro 20661
mp 19906 1867 20662
intro 20663
gen 20664
mp 19900 1867 20665
intro 20666
dne 20667
mp 19897 1867 20668
intro 20669
gen 20670
mp 608 19892 20671
intro 20672
dne 20673
mp 622 19886 20674
intro 20675
intro 20676
intro 20677
gen 20678
gen 20679
gen 20680
gen 20681
gen 20682
mp 632 19879 20683
intro 20684
+ 1882 17
* 794 20686
+ 112 20687
= 20688 1
+ 17 4183
+ 5 20690
+ 5830 20691
+ 6556 20692
+ 5960 20693
+ 64 20694
* 5 20686
+ 20696 112
* 20697 702
+ 20698 17
= 1 20699
= 20699 1
+ 5830 20690
+ 6556 20702
+ 5960 20703
+ 64 20704
+ 20705 5
+ 112 3651
+ 5847 20707
+ 6558 20708
+ 5967 20709
+ 1845 20710
+ 20711 17
= 20712 1
+ 20704 5
+ 64 20714
+ 20710 17
+ 1845 20716
+ 1845 1
= 20717 20718
= 20716 1
+ 20703 5
+ 5960 20721
+ 20709 17
+ 5967 20723
= 20724 6093
= 20723 1
+ 20702 5
+ 6556 20727
+ 20708 17
+ 6558 20729
+ 6558 1
= 20730 20731
= 20729 1
+ 20690 5
+ 5830 20734
+ 20707 17
+ 5847 20736
+ 5847 1
= 20737 20738
= 20736 1
+ 5 4183
+ 17 20741
+ 112 25
+ 17 113
= 20743 20744
spec 6962 5 6963
spec 20745 4183 20746
+ 4183 5
+ 17 20748
+ 3651 17
+ 112 20750
= 20751 113
+ 3651 1
+ 1 3651
= 20753 20754
spec 15 4183 1867
spec 20755 5 20756
refl 20749
law 20758
subst 20752 20748 20741 20757 20759
+ 20707 1
+ 112 20753
= 20761 20762
+ 7086 1
= 20764 6959
all 20765
spec 23 17 1867
spec 20766 4183 20767
spec 20763 5 20768
subst 20740 20749 20742 20760 20769
subst 20740 20742 20691 20747 20770
refl 20735
law 20772
subst 20739 20734 20691 20771 20773
+ 20708 1
+ 5847 20761
= 20775 20776
+ 5865 5
+ 20778 1
+ 5865 8
= 20779 20780
all 20781
spec 23 5830 1867
spec 20782 20690 20783
spec 20777 5 20784
subst 20733 20735 20692 20774 20785
refl 20728
law 20787
subst 20732 20727 20692 20786 20788
+ 20709 1
+ 6558 20775
= 20790 20791
* 17 3653
+ 20793 5
+ 20794 1
+ 20793 8
= 20795 20796
all 20797
spec 23 6556 1867
spec 20798 20702 20799
spec 20792 5 20800
subst 20726 20728 20693 20789 20801
refl 20722
law 20803
subst 20725 20721 20693 20802 20804
+ 20710 1
+ 5967 20790
= 20806 20807
+ 4496 5
+ 20809 1
+ 4496 8
= 20810 20811
all 20812
spec 23 5960 1867
spec 20813 20703 20814
spec 20808 5 20815
subst 20720 20722 20694 20805 20816
refl 20715
law 20818
subst 20719 20714 20694 20817 20819
+ 20711 1
+ 1845 20806
= 20821 20822
+ 20748 1
+ 4183 8
= 20824 20825
all 20826
spec 23 64 1867
spec 20827 20704 20828
spec 20823 5 20829
subst 20713 20715 20695 20820 20830
= 20699 42
= 20698 1
+ 6556 17
+ 64 20834
* 20835 7099
+ 6558 112
+ 1845 20837
* 20838 20235
= 20839 1
+ 64 5960
+ 20841 20703
+ 1845 5967
+ 20843 1
+ 1845 6093
= 20844 20845
spec 20827 5960 20828
spec 20846 20703 20847
* 64 7099
* 20834 7099
+ 20849 20850
* 1845 20235
* 20837 20235
+ 20852 20853
= 20854 1
+ 20841 20850
+ 20843 20853
= 20857 20844
= 20853 1
+ 6556 5830
+ 20860 20690
+ 6558 5847
+ 20862 1
+ 6558 20738
= 20863 20864
spec 20798 5830 20799
spec 20865 20690 20866
* 6556 7099
* 17 7099
+ 20868 20869
* 6558 20235
* 112 20235
+ 20871 20872
= 20873 1
+ 20860 20869
+ 20862 20872
= 20876 20863
= 20872 1
+ 7102 4183
+ 7104 3651
= 20880 20754
refl 20879
law 20882
subst 20881 7102 17 7108 20883
spec 7114 112 7115
subst 20878 20879 20690 20884 20885
refl 20875
law 20887
subst 20877 20869 20690 20886 20888
+ 1 20872
= 20873 20890
= 20871 1
* 6556 51
* 6556 112
+ 20893 20894
* 6558 51
* 6558 127
+ 20896 20897
= 20898 1
+ 6556 20894
+ 6558 20897
= 20901 20731
= 20897 1
* 4183 112
* 1 20904
* 3651 127
* 5 20906
= 20907 59
spec 4187 112 4188
refl 20905
law 20910
subst 20908 20904 5819 20909 20911
* 6558 1
* 5 4185
= 20913 20914
spec 85 4183 6071
spec 20915 112 20916
subst 20903 20905 5830 20912 20917
refl 20900
law 20919
subst 20902 20894 5830 20918 20920
+ 1 20897
= 20898 20922
spec 53 6556 1867
refl 20895
law 20925
subst 20923 20893 6556 20924 20926
subst 20899 20900 20860 20921 20927
* 6558 233
+ 20896 20913
= 20929 20930
* 20793 8
* 20793 5
* 20793 1
+ 20933 20934
= 20932 20935
all 20936
spec 74 6556 1867
spec 20937 51 20938
spec 20931 112 20939
subst 20892 20895 20860 20928 20940
refl 20870
law 20942
subst 20891 20868 20860 20941 20943
subst 20874 20875 20861 20889 20944
* 20837 1
+ 20913 386
= 20946 20947
* 20794 1
+ 20934 59
= 20949 20950
all 20951
spec 80 6556 1867
spec 20952 17 20953
spec 20948 7099 20954
subst 20859 20870 20861 20945 20955
subst 20859 20861 20703 20867 20956
refl 20856
law 20958
subst 20858 20850 20703 20957 20959
+ 1 20853
= 20854 20961
= 20852 1
* 64 51
+ 20964 6212
* 1845 51
* 1845 127
+ 20966 20967
= 20968 1
+ 64 6212
+ 1845 20967
= 20971 20718
refl 20970
law 20973
subst 20972 6212 5960 6217 20974
+ 1 20967
= 20968 20976
spec 53 64 1867
refl 20965
law 20979
subst 20977 20964 64 20978 20980
subst 20969 20970 20841 20975 20981
* 1845 233
+ 20966 6213
= 20983 20984
* 4183 8
+ 6616 6012
= 20986 20987
all 20988
spec 74 64 1867
spec 20989 51 20990
spec 20985 112 20991
subst 20963 20965 20841 20982 20992
refl 20851
law 20994
subst 20962 20849 20841 20993 20995
subst 20855 20856 20842 20960 20996
* 20838 1
+ 6213 20946
= 20998 20999
* 20748 1
+ 6012 59
= 21001 21002
all 21003
spec 80 64 1867
spec 21004 20834 21005
spec 21000 7099 21006
subst 20840 20851 20842 20997 21007
subst 20840 20842 20705 20848 21008
* 20835 249
* 20838 702
= 21011 20998
= 702 1
spec 10776 51 10777
= 1 20258
= 20258 1
+ 112 0
s 21017
= 20263 193
add0 112
law 21020
refl 21018
law 21022
subst 21019 21017 112 21021 21023
addS 112 0
law 21025
subst 21016 21018 249 21024 21026
refl 6691
law 21028
subst 21015 6691 249 21027 21029
subst 21013 6691 7099 21014 21030
refl 21010
law 21032
subst 21012 249 7099 21031 21033
* 1 702
= 20698 21035
= 20697 1
+ 64 6556
+ 21038 17
+ 1845 6558
+ 21040 1
+ 1845 20731
= 21041 21042
spec 20827 6556 20828
spec 21043 17 21044
= 20697 6807
= 20696 1
* 1 20741
* 5 25
+ 1845 59
= 21049 21050
spec 73 5 20145
spec 21051 4183 21052
= 20696 59
= 20686 1
= 20686 42
refl 589
law 21057
subst 21056 495 4183 4196 21058
subst 21055 20748 20741 20757 21059
refl 592
law 21061
subst 21054 589 20741 21060 21062
subst 21047 21048 21038 21053 21063
refl 593
law 21065
subst 21046 592 21038 21064 21066
subst 21037 21039 20835 21045 21067
refl 594
law 21069
subst 21036 593 20835 21068 21070
subst 20833 21010 20836 21034 21071
subst 20833 20836 20705 21009 21072
refl 595
law 21074
subst 20832 594 20705 21073 21075
subst 20701 20706 20695 20831 21076
subst 20700 595 20695 21077 21075
+ 5830 20741
+ 6556 21079
+ 5960 21080
+ 64 21081
+ 17 21082
+ 17 3651
+ 5847 21084
+ 6558 21085
+ 5967 21086
+ 1845 21087
+ 112 21088
= 21089 1
+ 17 21081
+ 64 21091
+ 112 21087
+ 1845 21093
= 21094 20718
= 21093 1
+ 17 21080
+ 5960 21097
+ 112 21086
+ 5967 21099
= 21100 6093
= 21099 1
+ 17 21079
+ 6556 21103
+ 112 21085
+ 6558 21105
= 21106 20731
= 21105 1
+ 5830 20742
+ 112 21084
+ 5847 21110
= 21111 20738
refl 21109
law 21113
subst 21112 20742 20691 20747 21114
+ 112 20738
+ 5847 113
= 21116 21117
spec 6962 5830 6963
spec 21118 20741 21119
subst 21108 21109 20692 21115 21120
refl 21104
law 21122
subst 21107 21103 20692 21121 21123
+ 112 20731
+ 6558 113
= 21125 21126
spec 6962 6556 6963
spec 21127 21079 21128
subst 21102 21104 20693 21124 21129
refl 21098
law 21131
subst 21101 21097 20693 21130 21132
+ 112 6093
+ 5967 113
= 21134 21135
spec 6962 5960 6963
spec 21136 21080 21137
subst 21096 21098 20694 21133 21138
refl 21092
law 21140
subst 21095 21091 20694 21139 21141
+ 112 20718
+ 1845 113
= 21143 21144
spec 6962 64 6963
spec 21145 21081 21146
subst 21090 21092 20695 21142 21147
= 20688 113
= 20687 1
+ 1 1582
+ 51 21151
* 21152 20741
+ 5 5839
+ 51 21154
* 21155 21084
= 21156 1
+ 5960 20860
+ 64 21158
+ 20741 21159
+ 5967 20862
+ 1845 21161
+ 21084 21162
= 21163 1
+ 5830 4183
+ 6556 21165
+ 5960 21166
+ 64 21167
+ 5 21168
+ 5847 3651
+ 6558 21170
+ 5967 21171
+ 1845 21172
+ 17 21173
= 21174 1
+ 5 21167
+ 64 21176
+ 17 21172
+ 1845 21178
= 21179 20718
= 21178 1
+ 5 21166
+ 5960 21182
+ 17 21171
+ 5967 21184
= 21185 6093
= 21184 1
+ 5 21165
+ 6556 21188
+ 17 21170
+ 6558 21190
= 21191 20731
+ 17 20738
+ 5847 25
= 21193 21194
spec 20333 5830 20334
spec 21195 4183 21196
refl 21189
law 21198
subst 21192 21188 21079 21197 21199
+ 17 20731
+ 6558 25
= 21201 21202
spec 20333 6556 20334
spec 21203 21165 21204
subst 21187 21189 21080 21200 21205
refl 21183
law 21207
subst 21186 21182 21080 21206 21208
+ 17 6093
+ 5967 25
= 21210 21211
spec 20333 5960 20334
spec 21212 21166 21213
subst 21181 21183 21081 21209 21214
refl 21177
law 21216
subst 21180 21176 21081 21215 21217
+ 17 20718
+ 1845 25
= 21219 21220
spec 20333 64 20334
spec 21221 21167 21222
subst 21175 21177 21082 21218 21223
+ 4183 21159
+ 5 21225
+ 3651 21162
+ 17 21227
= 21228 25
= 21227 1
+ 4183 21158
+ 64 21231
+ 3651 21161
+ 1845 21233
= 21234 20718
= 21233 1
+ 4183 20860
+ 5960 21237
+ 3651 20862
+ 5967 21239
= 21240 6093
= 21239 1
+ 4183 5830
+ 6556 21243
+ 3651 5847
+ 6558 21245
= 21246 20731
spec 20755 5830 20756
refl 21244
law 21249
subst 21247 21243 21165 21248 21250
+ 3651 20731
+ 6558 20753
= 21252 21253
+ 3653 8
+ 3653 1
+ 5 21256
= 21255 21257
all 21258
spec 34 4183 1867
spec 21259 6556 21260
spec 21254 5830 21261
subst 21242 21244 21166 21251 21262
refl 21238
law 21264
subst 21241 21237 21166 21263 21265
+ 3651 6093
+ 5967 20753
= 21267 21268
spec 21259 5960 21260
spec 21269 20860 21270
subst 21236 21238 21167 21266 21271
refl 21232
law 21273
subst 21235 21231 21167 21272 21274
+ 3651 20718
+ 1845 20753
= 21276 21277
spec 21259 64 21260
spec 21278 21158 21279
subst 21230 21232 21168 21275 21280
refl 21226
law 21282
subst 21229 21225 21168 21281 21283
+ 21084 1
+ 17 20753
= 21285 21286
spec 20004 4183 20005
spec 21287 21159 21288
subst 21164 21226 21169 21284 21289
subst 21164 21169 21082 21224 21290
* 51 20741
* 21151 20741
+ 21292 21293
* 51 21084
* 21154 21084
+ 21295 21296
= 21297 1
+ 20741 21293
+ 21084 21296
= 21300 21285
= 21296 1
+ 5960 5830
+ 21038 21303
+ 5967 5847
+ 21040 21305
= 21306 1
+ 6556 21303
+ 64 21308
+ 6558 21305
+ 1845 21310
= 21311 20718
+ 6558 6093
+ 5967 20731
= 21313 21314
+ 20793 1
+ 5 21316
= 20796 21317
all 21318
spec 34 6556 1867
spec 21319 5960 21320
spec 21315 5830 21321
refl 21309
law 21323
subst 21312 21308 21158 21322 21324
spec 21043 21303 21044
subst 21307 21309 21159 21325 21326
* 1582 20741
+ 21048 21328
* 5 21084
* 5839 21084
+ 21330 21331
= 21332 1
+ 21038 21328
+ 21040 21331
= 21335 21041
= 21331 1
* 1582 4183
+ 6255 21338
* 5839 3651
+ 6258 21340
= 21341 1
+ 5960 21338
+ 5967 21340
= 21344 6093
= 21340 1
* 112 4183
* 1 21347
* 127 3651
* 5 21349
= 21350 59
= 21349 1
* 495 112
* 1882 127
= 21354 1874
refl 21353
law 21356
subst 21355 495 4183 4196 21357
= 1 21354
spec 4203 112 4204
subst 21359 21353 21347 21360 21357
subst 21352 21353 20904 21358 21361
subst 21352 20904 5819 20909 21362
refl 21348
law 21364
subst 21351 21347 5819 21363 21365
spec 6274 4183 6275
subst 21346 21348 5830 21366 21367
refl 21343
law 21369
subst 21345 21338 5830 21368 21370
+ 1 21340
= 21341 21372
refl 21339
law 21374
subst 21373 6255 5960 6277 21375
subst 21342 21343 21303 21371 21376
* 5839 25
+ 6258 6272
= 21378 21379
spec 6322 5 6323
spec 21380 4183 21381
subst 21337 21339 21303 21377 21382
refl 21334
law 21384
subst 21336 21328 21303 21383 21385
+ 1 21331
= 21332 21387
refl 21329
law 21389
subst 21388 21048 21038 21053 21390
subst 21333 21334 21304 21386 21391
* 21154 1
+ 59 6272
= 21393 21394
spec 79 1582 20171
spec 21395 20741 21396
subst 21302 21329 21304 21392 21397
subst 21302 21304 21159 21327 21398
refl 21299
law 21400
subst 21301 21293 21159 21399 21401
+ 1 21296
= 21297 21403
= 21295 1
* 51 4183
+ 234 21406
* 51 3651
+ 14259 21408
= 21409 1
+ 5 21406
+ 17 21408
= 21412 25
spec 56 4183 1867
refl 21411
law 21415
subst 21413 21406 4183 21414 21416
+ 1 21408
= 21409 21418
spec 56 5 1867
refl 21407
law 21421
subst 21419 234 5 21420 21422
subst 21410 21411 20741 21417 21423
* 51 25
+ 14259 55
= 21425 21426
spec 7396 5 7397
spec 21427 4183 21428
subst 21405 21407 20741 21424 21429
refl 21294
law 21431
subst 21404 21292 20741 21430 21432
subst 21298 21299 21160 21402 21433
* 21155 1
+ 55 21393
= 21435 21436
spec 6544 21151 6545
spec 21437 20741 21438
subst 21157 21294 21160 21434 21439
subst 21157 21160 21082 21291 21440
* 21152 589
* 21155 20686
= 21443 21435
refl 21442
law 21445
subst 21444 589 20741 21060 21446
* 1 20686
= 20687 21448
= 794 1
+ 21151 51
+ 21154 51
= 21452 1
+ 51 1582
+ 1 21454
+ 5 233
= 21456 7293
spec 34 1 1867
spec 33 51 21458
spec 21457 1582 21459
+ 1582 51
+ 1 21461
+ 5839 51
+ 5 21463
= 21464 8
+ 1 5839
= 6236 21466
spec 15 1582 1867
spec 21467 51 21468
refl 21462
law 21470
subst 21465 21461 21454 21469 21471
+ 21154 1
+ 5 6236
= 21473 21474
spec 22 1582 20046
spec 21475 51 21476
subst 21453 21462 21455 21472 21477
subst 21453 21455 21152 21460 21478
s 21151
= 1 21452
+ 21151 0
s 21482
+ 21154 0
s 21484
= 21485 193
add0 21151
law 21487
refl 21483
law 21489
subst 21486 21482 21151 21488 21490
addS 21151 0
law 21492
subst 21453 21483 21480 21491 21493
refl 21451
law 21495
subst 21481 21451 21480 21494 21496
= 794 193
= 709 1
* 20235 5
= 21500 1
+ 234 3708
= 21502 1
+ 1 386
+ 5 3708
= 21505 8
refl 21504
law 21507
subst 21506 386 1582 6295 21508
+ 1 3708
= 21502 21510
refl 7406
law 21512
subst 21511 55 1 20621 21513
subst 21503 21504 21151 21509 21514
* 20235 1
+ 55 3613
= 21516 21517
spec 6544 112 6545
spec 21518 1 21519
subst 21501 7406 21151 21515 21520
= 709 64
refl 435
law 21523
subst 21522 249 7099 21031 21524
subst 21499 7405 21151 21521 21525
refl 588
law 21527
subst 21498 435 21151 21526 21528
subst 21450 21480 21451 21497 21529
subst 21450 21451 21152 21479 21530
refl 590
law 21532
subst 21449 588 21152 21531 21533
subst 21150 21442 21153 21447 21534
subst 21150 21153 21082 21441 21535
refl 591
law 21537
subst 21149 590 21082 21536 21538
subst 20689 21083 20695 21148 21539
subst 20689 20695 595 21078 21540
gen 21541
gen 21542
gen 21543
gen 21544
mp 600 20685 21545
intro 21546
imp 569 19475
all 21548
imp 21549 89
all 21550
imp 21551 89
imp 204 21552
all 21553
spec 21553 1 1867
spec 92 1 1867
mp 92 21555 21556
intro 21557
imp 434 19475
all 21559
imp 21560 89
all 21561
imp 21562 89
imp 525 21563
imp 21553 21564
all 21565
= 7 0
imp 21567 89
all 21568
imp 21569 89
imp 21570 578
all 21571
imp 21572 89
all 21573
imp 21574 89
imp 97 21575
ind 21553
* 6 112
s 21578
* 21579 1
* 450 0
s 21581
= 21580 21582
imp 21583 89
all 21584
imp 21585 89
imp 21570 21586
all 21587
spec 21573 0 1867
spec 181 1 1867
imp 97 186
imp 18029 21591
= 250 17
imp 21593 89
all 21594
imp 21595 89
imp 108 18058
imp 21596 21597
all 21598
spec 125 193 1867
spec 21599 0 21600
spec 21592 1 21601
mp 21570 21602 1867
spec 97 1 1867
mp 97 21603 21604
mp 180 21590 21605
intro 21606
dne 21607
intro 21608
gen 21609
mp 21588 21589 21610
intro 21611
intro 21612
mp 21576 21577 21613
spec 18678 5 18679
mp 102 21615 18681
mp 525 21616 1867
mp 204 1867 21617
= 7 702
imp 21619 89
all 21620
imp 21621 89
* 18160 17
s 21623
= 19485 21624
imp 21625 89
all 21626
imp 21627 89
imp 21622 21628
all 21629
imp 21630 89
all 21631
imp 21632 89
* 530 5
= 21634 19696
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
all 21639
= 113 112
imp 21641 89
all 21642
imp 21643 89
* 656 5
= 21645 19707
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
all 21650
imp 21651 89
imp 19468 21652
imp 19635 21653
imp 18158 21654
imp 18151 21655
imp 17703 18208
imp 377 21657
all 21658
* 813 5
s 19732
= 21660 21661
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 525 21668
imp 18289 21669
imp 21659 21670
imp 18204 21671
all 21672
= 233 262
imp 21674 89
all 21675
imp 21676 89
= 59 290
imp 21678 89
all 21679
imp 21680 89
imp 510 21681
imp 377 21682
all 21683
* 845 5
* 13313 1
s 21686
= 21685 21687
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
all 21692
imp 21693 89
imp 525 21694
imp 521 21695
imp 21684 21696
imp 21677 21697
all 21698
all 21699
spec 546 112 1867
spec 21700 17 21701
spec 21673 17 21702
spec 21656 5 21703
mp 506 21704 1867
mp 517 21705 1867
spec 92 17 1867
mp 21644 21706 21707
mp 866 21708 1867
= 7 704
imp 21710 89
all 21711
imp 21712 89
* 19817 17
s 21714
= 19847 21715
imp 21716 89
all 21717
imp 21718 89
imp 21713 21719
all 21720
imp 21721 89
all 21722
imp 21723 89
= 7 933
imp 21725 89
all 21726
imp 21727 89
* 18431 1
* 18462 17
s 21730
= 21729 21731
imp 21732 89
all 21733
imp 21734 89
imp 21728 21735
all 21736
imp 21737 89
all 21738
imp 21739 89
* 127 21715
+ 21741 17
* 19817 21742
s 21743
= 19847 21744
imp 21745 89
all 21746
imp 21747 89
imp 21713 21748
all 21749
* 17 19696
+ 21751 1
spec 21738 21752 1867
* 845 1
= 21754 5
imp 21755 89
all 21756
imp 21757 89
s 19921
* 19534 21759
* 112 21759
+ 21761 5
* 18160 21762
s 21763
= 1 21744
* 19817 1
s 21766
* 127 21767
+ 21768 1
* 19817 21769
s 21770
* 19819 21767
= 21771 21772
* 18462 1
s 21774
* 5 21775
+ 21776 1
* 18462 21777
s 21778
* 18462 5
s 21780
* 21781 21775
= 21779 21782
all 21783
spec 557 18160 1867
spec 21784 112 21785
spec 21773 5 21786
refl 21764
law 21788
subst 21765 21764 21760 21787 21789
* 19819 21715
= 19847 21791
imp 21792 89
all 21793
imp 21794 89
* 18462 278
s 21796
= 21754 21797
imp 21798 89
all 21799
imp 21800 89
* 21797 5
= 21754 21802
imp 21803 89
all 21804
imp 21805 89
imp 21801 21806
= 19776 17
imp 21808 89
all 21809
imp 21810 89
= 19776 69
imp 21812 89
all 21813
imp 21814 89
imp 21811 21815
all 21816
* 193 255
s 21818
spec 397 21819 1867
spec 21817 19534 21820
spec 21807 21759 21821
= 7 278
imp 21823 89
all 21824
imp 21825 89
= 21729 21797
imp 21827 89
all 21828
imp 21829 89
imp 19846 21830
spec 21831 1 1867
spec 209 127 19422
spec 400 1 1867
spec 399 127 21834
mp 21713 21835 1867
mp 17547 21833 21836
mp 8227 21837 1867
mp 21826 21832 21838
mp 19851 21822 21839
mp 21795 1867 21840
intro 21841
* 18462 112
s 21843
* 21797 21844
= 21729 21845
imp 21846 89
all 21847
imp 21848 89
subst 3542 1 127 1867 3550
* 933 290
s 21851
* 21852 1
= 21853 5
imp 21854 89
all 21855
imp 21856 89
* 21759 19534
= 1 21791
* 19819 1
* 1 19819
= 21860 21861
spec 66 19534 1867
spec 21862 21759 21863
refl 21760
law 21865
subst 21859 21760 21858 21864 21866
* 17402 1
= 21868 21715
imp 21869 89
all 21870
imp 21871 89
= 21853 21844
imp 21873 89
all 21874
imp 21875 89
* 21844 5
= 21853 21877
imp 21878 89
all 21879
imp 21880 89
imp 21876 21881
* 935 288
s 21883
* 21884 1
= 21885 17
imp 21886 89
all 21887
imp 21888 89
= 21885 69
imp 21890 89
all 21891
imp 21892 89
imp 21889 21893
all 21894
spec 397 17373 1867
spec 21895 21759 21896
spec 21882 19534 21897
* 17373 17
= 21899 21759
spec 21870 17 1867
mp 21900 21901 1867
intro 21902
mp 21872 21898 21903
subst 21857 21858 21760 21867 21904
subst 21849 127 1 21850 21905
mp 21795 1867 21906
intro 21907
mp 8227 21842 21908
intro 21909
dne 21910
subst 21758 21760 21764 21790 21911
intro 21912
gen 21913
mp 21750 21753 21914
intro 21915
mp 21740 1867 21916
intro 21917
gen 21918
mp 21637 1867 21919
intro 21920
dne 21921
mp 21724 1867 21922
intro 21923
gen 21924
mp 21640 21709 21925
intro 21926
dne 21927
mp 21633 1867 21928
intro 21929
gen 21930
mp 21551 21618 21931
intro 21932
dne 21933
intro 21934
intro 21935
gen 21936
mp 21566 21614 21937
mp 21554 21558 21938
intro 21939
intro 21940
gen 21941
gen 21942
mp 587 21547 21943
intro 21944
s 148
* 17 21946
+ 21947 5
* 112 21948
s 21949
= 21950 1
* 5 3861
* 1 21952
+ 6024 1845
+ 21953 21954
+ 51 21955
s 495
* 21957 21946
= 1 21958
= 21958 1
+ 51 1845
+ 51 6024
* 21961 21962
+ 51 4183
+ 51 1579
* 21964 21965
= 21966 1
+ 21953 1845
+ 21962 21968
* 5 5819
+ 21970 4183
+ 21965 21971
= 21972 1
+ 6024 21968
+ 51 21974
+ 1579 21971
+ 51 21976
= 21977 233
+ 21970 1
+ 1579 21979
+ 21970 7688
= 21980 21981
+ 3755 8
+ 5 7761
= 21983 21984
all 21985
spec 34 6024 1867
spec 21986 21953 21987
spec 21982 1845 21988
refl 21975
law 21990
subst 21978 21974 21955 21989 21991
+ 21965 1
+ 51 7688
= 21993 21994
spec 7295 6024 7296
spec 21995 21968 21996
subst 21973 21975 21956 21992 21997
* 51 21962
* 1845 21962
+ 21999 22000
* 51 21965
* 4183 21965
+ 22002 22003
= 22004 1
+ 21962 22000
+ 21965 22003
= 22007 21993
= 22003 1
+ 1845 21953
+ 4183 1
+ 1 4183
= 22011 22012
spec 15 1845 1867
spec 22013 21953 22014
* 1845 6024
+ 20966 22016
* 4183 51
* 4183 1579
+ 22018 22019
= 22020 1
+ 1845 22016
+ 4183 22019
= 22023 22011
= 22019 1
* 5 6683
* 17 6731
= 22027 1
* 64 3861
spec 6215 3861 6216
* 59 3861
* 69 1572
= 22032 5958
refl 22031
law 22034
subst 22033 59 64 6223 22035
= 1 22032
spec 84 3861 6228
subst 22037 22031 22026 22038 22035
subst 22028 22031 22029 22036 22039
subst 22028 22029 21953 22030 22040
* 5 7004
* 17 7006
= 22043 70
refl 22042
law 22045
subst 22044 7004 6683 7022 22046
spec 6014 6024 6020
subst 22025 22042 22026 22047 22048
subst 22025 22026 21953 22041 22049
refl 22022
law 22051
subst 22024 22016 21953 22050 22052
+ 1 22019
= 22020 22054
spec 53 1845 1867
refl 22017
law 22057
subst 22055 20966 1845 22056 22058
subst 22021 22022 22010 22053 22059
* 4183 233
+ 22018 6012
= 22061 22062
* 3651 8
+ 6576 4185
= 22064 22065
all 22066
spec 74 1845 1867
spec 22067 51 22068
spec 22063 6024 22069
subst 22009 22017 22010 22060 22070
subst 22009 22010 21968 22015 22071
refl 22006
law 22073
subst 22008 22000 21968 22072 22074
+ 1 22003
= 22004 22076
= 22002 1
* 51 6024
+ 5049 22079
* 51 1579
+ 5049 22081
= 22082 1
+ 51 22079
+ 51 22081
= 22085 233
spec 56 6024 1867
refl 22084
law 22088
subst 22086 22079 6024 22087 22089
+ 1 22081
= 22082 22091
refl 22080
law 22093
subst 22092 5049 51 5085 22094
subst 22083 22084 21962 22090 22095
spec 7392 6024 7398
subst 22078 22080 21962 22096 22097
refl 22001
law 22099
subst 22077 21999 21962 22098 22100
subst 22005 22006 21969 22075 22101
* 21964 1
+ 55 6012
= 22103 22104
spec 6544 1845 6545
spec 22105 21962 22106
subst 21967 22001 21969 22102 22107
subst 21967 21969 21956 21998 22108
* 21961 548
* 21964 21946
= 22111 22103
= 21946 1
+ 6024 51
+ 1 1579
= 7688 22115
spec 15 6024 1867
spec 22116 51 22117
s 6024
+ 1579 51
= 1 22120
= 22120 1
+ 6024 0
s 22123
+ 1579 0
s 22125
= 22126 193
add0 6024
law 22128
refl 22124
law 22130
subst 22127 22123 6024 22129 22131
addS 6024 0
law 22133
subst 22122 22124 22119 22132 22134
refl 22114
law 22136
subst 22121 22114 22119 22135 22137
= 21946 193
refl 548
law 22140
subst 22139 70 6024 6078 22141
subst 22113 22119 22114 22138 22142
subst 22113 22114 21962 22118 22143
refl 22110
law 22145
subst 22112 548 21962 22144 22146
* 1 21946
= 21958 22148
= 21957 1
+ 1845 51
spec 22013 51 22014
s 1845
+ 4183 51
= 1 22154
= 22154 1
+ 1845 0
s 22157
+ 4183 0
s 22159
= 22160 193
add0 1845
law 22162
refl 22158
law 22164
subst 22161 22157 1845 22163 22165
addS 1845 0
law 22167
subst 22156 22158 22153 22166 22168
refl 22151
law 22170
subst 22155 22151 22153 22169 22171
= 21957 193
refl 553
law 22174
subst 22173 69 1845 6007 22175
subst 22150 22153 22151 22172 22176
subst 22150 22151 21961 22152 22177
refl 554
law 22179
subst 22149 553 21961 22178 22180
subst 21960 22110 21963 22147 22181
subst 21960 21963 21956 22109 22182
subst 21959 554 21956 22183 22180
+ 21955 51
+ 1579 4183
+ 21970 22186
+ 22187 51
= 22188 1
+ 51 21954
+ 21953 22190
+ 21970 233
+ 51 21979
= 22192 22193
* 17 5825
+ 22195 8
+ 22195 1
+ 5 22197
= 22196 22198
all 22199
spec 34 21953 1867
spec 22200 51 22201
spec 22194 21954 22202
+ 21954 51
+ 21953 22204
+ 22186 51
+ 21970 22206
= 22207 21979
= 22206 1
+ 6024 21961
+ 1579 233
= 22211 21994
spec 21986 51 21987
spec 22212 1845 22213
+ 6024 22151
+ 1579 22154
= 22216 7688
refl 22215
law 22218
subst 22217 22151 21961 22152 22219
+ 22186 1
+ 1579 22011
= 22221 22222
+ 7746 1
= 22224 21983
all 22225
spec 23 6024 1867
spec 22226 1845 22227
spec 22223 51 22228
subst 22209 22215 22210 22220 22229
subst 22209 22210 22190 22214 22230
refl 22205
law 22232
subst 22208 22204 22190 22231 22233
+ 22187 1
+ 21970 22221
= 22235 22236
+ 22195 5
+ 22238 1
= 22239 22196
all 22240
spec 23 21953 1867
spec 22241 21954 22242
spec 22237 51 22243
subst 22189 22205 22191 22234 22244
subst 22189 22191 21956 22203 22245
s 21955
= 1 22188
+ 21955 0
s 22249
+ 22187 0
s 22251
= 22252 193
add0 21955
law 22254
refl 22250
law 22256
subst 22253 22249 21955 22255 22257
addS 21955 0
law 22259
subst 22189 22250 22247 22258 22260
refl 22185
law 22262
subst 22248 22185 22247 22261 22263
= 21950 193
= 21949 1
* 1 1845
+ 22267 5
+ 1 22268
* 17 22269
+ 5832 17
+ 5 22271
* 112 22272
= 22273 1
* 17 22268
+ 70 22275
* 112 22271
+ 148 22277
= 22278 1
+ 6024 22275
+ 1579 22277
= 22281 7688
= 22277 1
* 17 22267
+ 22284 69
* 112 5832
+ 22286 495
= 22287 1
+ 21953 69
+ 21970 495
= 22290 21979
refl 22289
law 22292
subst 22291 69 1845 6007 22293
+ 1 495
= 22287 22295
= 22286 1
* 17 1845
* 1 22298
* 5 21347
= 22300 59
= 21347 1
* 1845 17
spec 6014 17 6020
* 69 17
= 21353 1582
refl 22305
law 22307
subst 22306 69 1845 6007 22308
= 1 21353
spec 6032 17 6033
subst 22310 22305 22298 22311 22308
subst 22302 22305 22303 22309 22312
subst 22302 22303 21952 22304 22313
refl 22299
law 22315
subst 22301 22298 21952 22314 22316
* 6024 1845
spec 6070 1845 6072
* 70 1845
* 148 4183
= 22321 6556
refl 22320
law 22323
subst 22322 70 6024 6078 22324
= 1 22321
spec 6017 1845 6083
subst 22326 22320 22284 22327 22324
subst 22297 22320 22318 22325 22328
subst 22297 22318 22299 22319 22329
subst 22297 22299 21953 22317 22330
refl 22285
law 22332
subst 22296 22284 21953 22331 22333
subst 22288 22289 21968 22294 22334
+ 5832 1
* 112 22336
+ 22286 386
= 22337 22338
spec 6100 22267 6101
spec 22339 5 22340
subst 22283 22285 21968 22335 22341
refl 22280
law 22343
subst 22282 22275 21968 22342 22344
+ 1 22277
= 22278 22346
refl 22276
law 22348
subst 22347 70 6024 6078 22349
subst 22279 22280 21974 22345 22350
spec 6100 1 6101
spec 6242 22268 22352
subst 22274 22276 21974 22351 22353
subst 22274 21974 21955 21989 22354
= 21949 386
= 21948 1
+ 22268 1
+ 22271 5
= 22359 1
+ 22267 13
+ 5832 8
+ 5 22336
= 22362 22363
+ 5849 8
+ 5849 1
+ 5 22366
= 22365 22367
all 22368
spec 34 22267 1867
spec 22369 1 22370
spec 22364 5 22371
+ 22267 8
+ 5832 18
= 22374 22336
refl 22373
law 22376
subst 22375 8 13 20291 22377
+ 22271 1
+ 5832 25
= 22379 22380
+ 5849 5
+ 22382 1
= 22383 22365
all 22384
spec 23 22267 1867
spec 22385 5 22386
spec 22381 1 22387
subst 22360 22373 22361 22378 22388
subst 22360 22361 22269 22372 22389
= 21948 13
= 21947 1
* 5 21962
* 17 21965
= 22394 1
+ 5 22267
spec 6347 22267 6348
* 5 6024
+ 20097 22398
+ 7102 6045
= 22400 1
+ 5 22398
+ 17 6045
= 22403 25
= 6045 1
* 64 17
spec 6215 17 6216
* 59 17
= 6053 1582
refl 22408
law 22410
subst 22409 59 64 6223 22411
= 1 6053
spec 84 17 6228
subst 22413 22408 22398 22414 22411
subst 22405 22408 22406 22412 22415
subst 22405 22406 22267 22407 22416
refl 22402
law 22418
subst 22404 22398 22267 22417 22419
+ 1 6045
= 22400 22421
refl 22399
law 22423
subst 22422 20097 5 20117 22424
subst 22401 22402 22396 22420 22425
spec 20124 6024 20125
subst 22395 22399 22396 22426 22427
subst 22395 22396 22268 22397 22428
= 21947 70
refl 549
law 22431
subst 22430 548 21962 22144 22432
subst 22392 22393 22268 22429 22433
refl 550
law 22435
subst 22391 549 22268 22434 22436
subst 22357 22358 22269 22390 22437
refl 551
law 22439
subst 22356 550 22269 22438 22440
subst 22266 22270 21955 22355 22441
refl 552
law 22443
subst 22265 551 21955 22442 22444
subst 21951 22247 22185 22264 22445
subst 21951 22185 21956 22246 22446
subst 21951 21956 554 22184 22447
gen 22448
gen 22449
gen 22450
mp 558 21945 22451
intro 22452
* 257 5
* 17373 1
s 22455
= 22454 22456
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
all 22461
imp 22462 89
= 58 278
imp 22464 89
all 22465
spec 18157 193 1867
spec 368 1 1867
mp 368 22467 22468
= 113 127
imp 22470 89
all 22471
imp 22472 89
imp 764 186
imp 17991 22474
spec 21599 17 21600
spec 22475 112 22476
+ 193 5
= 22478 17
spec 567 5 1867
+ 6 17
= 22481 1
+ 51 13
+ 168 5
= 1 22484
= 22484 1
+ 6801 5
= 22487 1
+ 51 18
= 22489 233
refl 7293
law 22491
subst 22490 8 13 20291 22492
+ 6801 1
+ 51 25
= 22494 22495
spec 7295 5 7296
spec 22496 1 22497
subst 22488 7293 22483 22493 22498
= 22484 13
= 168 1
+ 5 51
spec 6347 51 6348
= 1 1573
= 1573 1
+ 5 0
s 22506
+ 17 0
s 22508
= 22509 193
add0 5
law 22511
refl 22507
law 22513
subst 22510 22506 5 22512 22514
addS 5 0
law 22516
subst 22505 22507 6 22515 22517
refl 22502
law 22519
subst 22504 22502 6 22518 22520
subst 22501 22502 6540 22503 22521
refl 7
law 22523
subst 22500 6 6540 22522 22524
subst 22486 7292 22483 22499 22525
subst 22485 7 22483 22526 22524
+ 233 5
spec 7295 1 7296
spec 7294 5 22529
= 22481 42
= 6 1
spec 15 1 1867
spec 14 51 22533
= 1 22502
= 22502 1
+ 1 0
s 22537
= 22507 193
add0 1
law 22540
refl 22538
law 22542
subst 22539 22537 1 22541 22543
addS 1 0
law 22545
subst 22536 22538 193 22544 22546
refl 1594
law 22548
subst 22535 1594 193 22547 22549
subst 22532 1594 233 22534 22550
refl 22478
law 22552
subst 22531 193 233 22551 22553
subst 22482 22528 22483 22530 22554
subst 22482 22483 7 22527 22555
subst 22482 7 17 1867 22556
mp 22479 22480 22557
intro 22558
mp 569 22477 22559
mp 22473 22560 1867
mp 19468 22469 22561
* 13424 5
s 21868
= 22563 22564
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
* 257 1
* 256 256
* 256 22573
s 22574
= 22572 22575
imp 22576 89
all 22577
= 233 256
imp 22579 89
all 22580
imp 22581 89
spec 493 526 1867
= 233 709
imp 22584 89
all 22585
imp 22586 89
imp 377 22587
imp 19643 22588
spec 384 168 1867
spec 22589 278 22590
mp 19639 22591 19674
mp 18204 22592 1867
mp 22582 22583 22593
* 13502 5
s 21853
= 22595 22596
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
* 702 17
* 702 13423
* 22604 22605
+ 22606 5
* 13424 22607
= 22608 22564
imp 22609 89
all 22610
imp 22611 89
* 249 5
* 249 256
* 22613 22614
+ 22615 1
spec 22601 22616 1867
* 257 22616
* 17373 22615
s 22619
= 22618 22620
spec 22610 22615 1867
= 22608 1
* 257 22615
+ 22624 22572
* 13424 22606
+ 22626 22563
= 22627 1
+ 22624 22575
* 13423 13423
* 13423 22630
s 22631
+ 22626 22632
= 22633 1
* 655 22615
s 22635
+ 22624 22636
* 15772 22606
s 22638
+ 22626 22639
= 22640 1
+ 257 655
* 22642 22615
s 22643
+ 13424 15772
* 22645 22606
s 22646
* 1 22606
s 22648
= 22647 22649
= 1 17402
= 17402 1
+ 249 168
* 22653 255
s 22654
+ 702 249
* 22656 262
s 22657
= 22658 1
+ 256 655
s 22660
= 1 22645
+ 13424 1
+ 13423 1
s 22664
= 22663 22665
spec 11 256 1867
spec 22666 655 22667
refl 22642
law 22669
subst 22662 22642 22661 22668 22670
= 22658 193
* 22656 1
+ 712 435
= 22673 22674
+ 704 5
* 22676 1
+ 18891 59
= 22677 22678
all 22679
spec 80 249 1867
spec 22680 168 22681
spec 22675 255 22682
refl 22655
law 22684
subst 22672 22654 22660 22683 22685
subst 22659 22661 22642 22671 22686
s 5259
= 17402 22688
+ 249 17
s 22690
= 1 22656
addS 249 17
law 22693
refl 22653
law 22695
subst 22692 22653 22691 22694 22696
= 704 193
+ 702 112
= 1 22699
refl 22690
law 22701
subst 22700 22690 127 1867 22702
refl 702
law 22704
subst 22698 127 22690 22703 22705
subst 20257 22691 22653 22697 22706
refl 17373
law 22708
subst 22689 702 22653 22707 22709
subst 22652 22655 22642 22687 22710
subst 22651 17373 22642 22711 22709
refl 22644
law 22713
subst 22650 22642 17373 22712 22714
+ 22624 22635
s 22716
+ 22626 22638
s 22718
= 22719 193
= 1 22646
* 22645 1
* 13424 1
* 15772 1
+ 22723 22724
= 22722 22725
+ 13502 5
* 22727 1
* 13502 1
+ 22729 59
= 22728 22730
all 22731
spec 80 257 1867
spec 22732 655 22733
spec 22726 22615 22734
refl 22643
law 22736
subst 22721 22643 22716 22735 22737
refl 22717
law 22739
subst 22720 22716 22643 22738 22740
addS 22624 22635
law 22742
subst 22641 22717 22644 22741 22743
subst 22641 22644 22620 22715 22744
+ 22626 193
= 22633 22746
= 1 22638
= 22638 1
* 168 22613
* 255 22614
* 22750 22751
* 262 22605
* 1 22753
= 22754 22631
* 249 22604
= 1 22756
= 22756 1
* 168 5
* 249 22759
* 249 17
* 702 22761
= 22762 712
refl 22760
law 22764
subst 22763 22759 255 1867 22765
+ 5832 1579
+ 1845 22767
+ 5 22768
= 1 22762
= 22762 1
+ 5 1845
* 7099 22772
* 20235 20690
= 22774 1
+ 22772 22767
+ 20690 1
+ 17 22011
= 22777 22778
spec 20004 1845 20005
spec 22779 22767 22780
* 51 22772
* 112 22772
+ 22782 22783
* 51 20690
* 127 20690
+ 22785 22786
= 22787 1
+ 22772 22783
+ 20690 22786
= 22790 22777
= 22786 1
+ 1579 5832
spec 7763 5832 7764
* 112 1845
+ 148 22795
* 127 4183
+ 146 22797
= 22798 1
+ 1579 22795
+ 3755 22797
= 22801 7761
= 22797 1
* 5 495
* 17 1882
= 22805 70
refl 22804
law 22807
subst 22806 495 4183 4196 22808
* 1579 17
spec 7540 17 7541
* 148 17
* 146 112
= 22813 1582
refl 22812
law 22815
subst 22814 148 1579 6268 22816
= 1 22813
spec 7551 17 7552
subst 22818 22812 22795 22819 22816
subst 22803 22812 22810 22817 22820
subst 22803 22810 22804 22811 22821
subst 22803 22804 5832 22809 22822
refl 22800
law 22824
subst 22802 22795 5832 22823 22825
+ 1 22797
= 22798 22827
refl 22796
law 22829
subst 22828 148 1579 6268 22830
subst 22799 22800 22793 22826 22831
* 127 25
+ 146 3613
= 22833 22834
spec 4535 5 4536
spec 22835 1845 22836
subst 22792 22796 22793 22832 22837
subst 22792 22793 22767 22794 22838
refl 22789
law 22840
subst 22791 22783 22767 22839 22841
+ 1 22786
= 22787 22843
= 22785 1
* 51 1845
+ 234 22846
+ 14259 21406
= 22848 1
+ 5 22846
+ 17 21406
= 22851 25
spec 56 1845 1867
refl 22850
law 22854
subst 22852 22846 1845 22853 22855
+ 1 21406
= 22848 22857
refl 22847
law 22859
subst 22858 234 5 21420 22860
subst 22849 22850 22772 22856 22861
spec 21427 1845 21428
subst 22845 22847 22772 22862 22863
refl 22784
law 22865
subst 22844 22782 22772 22864 22866
subst 22788 22789 22776 22842 22867
spec 21518 22772 21519
subst 22775 22784 22776 22868 22869
subst 22775 22776 22769 22781 22870
* 7099 22759
* 20235 22761
= 22873 21516
= 22761 1
* 6801 5
* 7099 17
= 22877 1
+ 234 69
+ 14259 495
= 22880 1
+ 5 69
+ 17 495
= 22883 25
refl 22882
law 22885
subst 22884 69 1845 6007 22886
= 22880 22295
refl 22879
law 22889
subst 22888 234 5 21420 22890
subst 22881 22882 22772 22887 22891
spec 7407 5 7408
subst 22878 22879 22772 22892 22893
= 22761 6024
= 249 1
= 1 6691
= 6691 1
= 21018 193
add0 17
law 22900
refl 22509
law 22902
subst 22899 22508 17 22901 22903
addS 17 0
law 22905
subst 22898 22509 168 22904 22906
refl 1573
law 22908
subst 22897 1573 168 22907 22909
subst 22896 1573 6801 6810 22910
refl 22759
law 22912
subst 22895 168 6801 22911 22913
subst 22875 22876 22772 22894 22914
refl 22872
law 22916
subst 22874 22759 22772 22915 22917
* 1 22761
= 22762 22919
subst 22920 249 7099 21031 22765
subst 22771 22872 22773 22918 22921
subst 22771 22773 22769 22871 22922
subst 22770 22760 22769 22923 22765
+ 5 1579
* 6801 22925
+ 17 3755
* 7099 22927
= 22928 1
+ 1845 5832
+ 22925 22930
+ 4183 5849
+ 22927 22932
= 22933 1
+ 1579 22930
+ 5 22935
+ 3755 22932
+ 17 22937
= 22938 25
= 22937 1
+ 1845 22793
+ 3755 5849
+ 4183 22942
= 22943 22011
refl 22941
law 22945
subst 22944 22793 22767 22794 22946
+ 3755 22011
+ 4183 7761
= 22948 22949
+ 3583 8
+ 3583 1
+ 5 22952
= 22951 22953
all 22954
spec 34 1579 1867
spec 22955 1845 22956
spec 22950 5832 22957
subst 22940 22941 22768 22947 22958
refl 22936
law 22960
subst 22939 22935 22768 22959 22961
+ 22927 1
+ 17 7761
= 22963 22964
spec 20004 1579 20005
spec 22965 22930 22966
subst 22934 22936 22769 22962 22967
* 51 22925
* 17 22925
+ 22969 22970
* 51 22927
* 112 22927
+ 22972 22973
= 22974 1
+ 22925 22970
+ 22927 22973
= 22977 22963
= 22973 1
+ 69 6045
+ 495 6047
= 22981 1
+ 1845 6045
+ 4183 6047
= 22984 22011
refl 22983
law 22986
subst 22985 6045 5832 6063 22987
+ 1 6047
= 22981 22989
refl 22980
law 22991
subst 22990 69 1845 6007 22992
subst 22982 22983 22930 22988 22993
* 112 25
+ 495 386
= 22995 22996
spec 6100 5 6101
spec 22997 1579 22998
subst 22979 22980 22930 22994 22999
refl 22976
law 23001
subst 22978 22970 22930 23000 23002
+ 1 22973
= 22974 23004
= 22972 1
+ 234 22081
* 51 3755
+ 14259 23008
= 23009 1
+ 5 22081
+ 17 23008
= 23012 25
spec 56 1579 1867
refl 23011
law 23015
subst 23013 22081 1579 23014 23016
+ 1 23008
= 23009 23018
refl 23007
law 23020
subst 23019 234 5 21420 23021
subst 23010 23011 22925 23017 23022
spec 21427 1579 21428
subst 23006 23007 22925 23023 23024
refl 22971
law 23026
subst 23005 22969 22925 23025 23027
subst 22975 22976 22931 23003 23028
spec 7407 22925 7408
subst 22929 22971 22931 23029 23030
subst 22929 22931 22769 22968 23031
* 6801 22613
* 7099 22604
= 23034 7405
= 22604 1
* 7099 5
* 20235 17
= 23038 1
+ 234 148
+ 14259 146
= 23041 1
+ 5 148
+ 17 146
= 23044 25
refl 23043
law 23046
subst 23045 148 1579 6268 23047
+ 1 146
= 23041 23049
refl 23040
law 23051
subst 23050 234 5 21420 23052
subst 23042 23043 22925 23048 23053
spec 21518 5 21519
subst 23039 23040 22925 23054 23055
= 22604 6024
refl 22613
law 23058
subst 23057 249 7099 21031 23059
subst 23036 23037 22925 23056 23060
refl 23033
law 23062
subst 23035 22613 22925 23061 23063
* 1 22604
= 22756 23065
refl 22750
law 23067
subst 23066 168 6801 22911 23068
subst 22758 23033 22926 23064 23069
subst 22758 22926 22769 23032 23070
subst 22758 22769 22760 22924 23071
subst 22758 22760 256 22766 23072
subst 22757 22750 256 23073 23068
* 13423 1
= 23075 22631
= 1 22753
= 22753 1
* 255 249
* 23079 256
* 262 702
* 23081 13423
* 1 13423
= 23082 23083
= 4107 5259
spec 66 255 1867
spec 23085 249 23086
refl 23080
law 23088
subst 23084 23079 256 23087 23089
= 1 23082
* 23081 1
* 262 712
= 23092 23093
* 291 1
* 290 59
= 23095 23096
all 23097
spec 86 255 1867
spec 23098 249 23099
spec 23094 256 23100
subst 23091 23080 22751 23101 23089
subst 23078 23080 22573 23090 23102
refl 22751
law 23104
subst 23077 22751 22573 23103 23105
refl 22574
law 23107
subst 23076 22573 22751 23106 23108
subst 22755 256 22750 23074 23109
* 22604 1
* 15772 23111
* 22756 4107
= 23112 23113
* 17332 59
* 709 5492
= 23115 23116
all 23117
* 18888 59
* 3482 70
= 23119 23120
all 23121
all 23122
spec 501 168 1867
spec 23123 255 23124
spec 23118 22613 23125
spec 23114 22614 23126
subst 22749 22752 22574 23110 23127
refl 22635
law 23129
subst 22748 22635 22574 23128 23130
refl 22629
law 23132
subst 22747 22574 22635 23131 23133
subst 22634 22637 22620 22745 23134
+ 22626 1
= 22627 23136
refl 22625
law 23138
subst 23137 22572 22575 1867 23139
subst 22628 22629 22620 23135 23140
+ 22606 1
* 13424 23142
+ 22626 22723
= 23143 23144
* 13502 8
+ 22595 22729
= 23146 23147
all 23148
spec 74 257 1867
spec 23149 22615 23150
spec 23145 1 23151
subst 22623 22625 22620 23141 23152
mp 22621 22622 23153
intro 23154
mp 22612 22617 23155
intro 23156
mp 22603 1867 23157
intro 23158
gen 23159
mp 22578 22594 23160
intro 23161
dne 23162
mp 22571 1867 23163
intro 23164
gen 23165
mp 22466 22562 23166
intro 23167
dne 23168
mp 22463 1867 23169
intro 23170
gen 23171
mp 524 1867 23172
intro 23173
dne 23174
intro 23175
intro 23176
intro 23177
intro 23178
gen 23179
gen 23180
gen 23181
gen 23182
mp 547 22453 23183
intro 23184
* 1882 69
= 23186 1
* 112 83
* 112 69
* 127 23189
= 23190 1
* 112 6214
* 146 148
= 1 23193
spec 7551 70 7552
refl 497
law 23196
subst 23194 497 23192 23195 23197
= 23190 3613
= 23189 1
= 1 6619
= 6619 1
= 6619 70
refl 6214
law 23204
subst 23203 70 6024 6078 23205
subst 23202 22398 22267 22417 23206
subst 23201 6214 22267 23207 23205
* 17 64
= 22795 1
* 1 69
= 22804 59
refl 23211
law 23213
subst 23212 69 1845 6007 23214
* 6024 5
spec 6070 5 6072
* 70 5
= 22812 6024
refl 23218
law 23220
subst 23219 70 6024 6078 23221
= 1 22812
spec 6017 5 6083
subst 23223 23218 23209 23224 23221
subst 23210 23218 23216 23222 23225
subst 23210 23216 23211 23217 23226
subst 23210 23211 22267 23215 23227
= 23189 386
refl 83
law 23230
subst 23229 59 64 6223 23231
subst 23200 23209 22267 23228 23232
subst 23200 22267 6214 23208 23233
refl 23188
law 23235
subst 23199 83 6214 23234 23236
subst 23191 23192 497 23198 23237
spec 4203 59 4204
subst 23187 23188 497 23238 23239
gen 23240
gen 23241
gen 23242
gen 23243
mp 502 23185 23244
intro 23245
spec 484 1 1867
mp 377 23247 1867
* 168 1
* 17 3861
s 23250
= 23249 23251
imp 23252 89
all 23253
imp 23254 89
s 59
* 6 23256
= 23257 488
spec 23253 23256 1867
s 64
* 193 23260
* 1 1575
s 23262
= 23261 23263
subst 1879 5 193 1867 3535
* 6 5
s 23266
* 16623 23267
= 23268 1
+ 1575 23262
+ 1575 23270
+ 1575 23271
+ 1 23272
+ 1 23273
+ 1 23274
+ 51 23275
+ 51 23276
* 193 193
* 193 23278
s 23279
* 6 6
* 6 23281
s 23282
= 1 23283
= 23283 1
+ 23276 51
+ 486 487
+ 486 23287
+ 486 23288
+ 5 23289
+ 5 23290
+ 5 23291
+ 51 23292
+ 23293 51
= 23294 1
+ 23275 51
+ 51 23296
+ 23292 51
+ 51 23298
= 23299 233
= 23298 1
+ 51 23274
+ 1 23302
spec 21457 23274 21459
+ 23274 51
+ 1 23305
+ 23291 51
+ 5 23307
= 23308 8
= 23307 1
+ 51 23273
+ 1 23311
spec 21457 23273 21459
+ 23273 51
+ 1 23314
+ 23290 51
+ 5 23316
= 23317 8
= 23316 1
+ 51 23272
+ 1 23320
spec 21457 23272 21459
+ 23272 51
+ 1 23323
+ 23289 51
+ 5 23325
= 23326 8
= 23325 1
+ 51 23271
+ 1575 23329
+ 486 233
+ 486 1
+ 51 23332
= 23331 23333
+ 3861 8
+ 3861 1
+ 5 23336
= 23335 23337
all 23338
spec 34 1575 1867
spec 23339 51 23340
spec 23334 23271 23341
+ 23271 51
+ 1575 23343
+ 23288 51
+ 486 23345
= 23346 23332
= 23345 1
+ 51 23270
+ 1575 23349
spec 23334 23270 23341
+ 23270 51
+ 1575 23352
+ 23287 51
+ 486 23354
= 23355 23332
= 23354 1
+ 51 23262
+ 1575 23358
spec 23334 23262 23341
+ 23262 51
+ 1575 23361
+ 487 51
+ 486 23363
= 23364 23332
+ 487 1
+ 1 487
= 23366 23367
spec 15 23262 1867
spec 23368 51 23369
refl 23362
law 23371
subst 23365 23361 23358 23370 23372
+ 23287 1
+ 486 23366
= 23374 23375
+ 3861 5
+ 23377 1
= 23378 23335
all 23379
spec 23 1575 1867
spec 23380 23262 23381
spec 23376 51 23382
subst 23357 23362 23359 23373 23383
subst 23357 23359 23349 23360 23384
refl 23353
law 23386
subst 23356 23352 23349 23385 23387
+ 23288 1
+ 486 23374
= 23389 23390
spec 23380 23270 23381
spec 23391 51 23392
subst 23348 23353 23350 23388 23393
subst 23348 23350 23329 23351 23394
refl 23344
law 23396
subst 23347 23343 23329 23395 23397
+ 23289 1
+ 486 23389
= 23399 23400
spec 23380 23271 23381
spec 23401 51 23402
subst 23328 23344 23330 23398 23403
subst 23328 23330 23320 23342 23404
refl 23324
law 23406
subst 23327 23323 23320 23405 23407
+ 23290 1
+ 5 23399
= 23409 23410
spec 22 23272 20046
spec 23411 51 23412
subst 23319 23324 23321 23408 23413
subst 23319 23321 23311 23322 23414
refl 23315
law 23416
subst 23318 23314 23311 23415 23417
+ 23291 1
+ 5 23409
= 23419 23420
spec 22 23273 20046
spec 23421 51 23422
subst 23310 23315 23312 23418 23423
subst 23310 23312 23302 23313 23424
refl 23306
law 23426
subst 23309 23305 23302 23425 23427
+ 23292 1
+ 5 23419
= 23429 23430
spec 22 23274 20046
spec 23431 51 23432
subst 23301 23306 23303 23428 23433
subst 23301 23303 23276 23304 23434
refl 23297
law 23436
subst 23300 23296 23276 23435 23437
+ 23293 1
+ 51 23429
= 23439 23440
spec 7295 23275 7296
spec 23441 51 23442
subst 23295 23297 23277 23438 23443
s 23276
= 1 23294
+ 23276 0
s 23447
+ 23293 0
s 23449
= 23450 193
add0 23276
law 23452
refl 23448
law 23454
subst 23451 23447 23276 23453 23455
addS 23276 0
law 23457
subst 23295 23448 23445 23456 23458
refl 23286
law 23460
subst 23446 23286 23445 23459 23461
= 23283 193
= 23282 1
+ 1 1575
+ 1 23465
+ 51 23466
* 233 23467
+ 5 486
+ 5 23469
+ 51 23470
* 6540 23471
= 23472 1
+ 1 23271
+ 23467 23474
+ 5 23288
+ 23471 23476
= 23477 1
+ 23466 23474
+ 51 23479
+ 23470 23476
+ 51 23481
= 23482 233
= 23481 1
+ 23465 23474
+ 1 23485
+ 23469 23476
+ 5 23487
= 23488 8
= 23487 1
+ 1575 23474
+ 1 23491
+ 486 23476
+ 5 23493
= 23494 8
+ 486 8
+ 5 23332
= 23496 23497
spec 23339 1 23340
spec 23498 23271 23499
refl 23492
law 23501
subst 23495 23491 23273 23500 23502
+ 23469 1
= 23504 23497
spec 22 1575 20046
spec 23505 23474 23506
subst 23490 23492 23274 23503 23507
refl 23486
law 23509
subst 23489 23485 23274 23508 23510
+ 23470 1
+ 5 23504
= 23512 23513
spec 22 23465 20046
spec 23514 23474 23515
subst 23484 23486 23275 23511 23516
refl 23480
law 23518
subst 23483 23479 23275 23517 23519
+ 23471 1
+ 51 23512
= 23521 23522
spec 7295 23466 7296
spec 23523 23474 23524
subst 23478 23480 23276 23520 23525
* 51 23467
* 1 23467
+ 23527 23528
* 51 23471
* 5 23471
+ 23530 23531
= 23532 1
+ 23467 23528
+ 23471 23531
= 23535 23521
= 23531 1
* 1 23466
+ 52 23538
* 5 23470
+ 20097 23540
= 23541 1
+ 1 23538
+ 5 23540
= 23544 8
= 23540 1
* 1 23465
+ 1575 23547
* 5 23469
+ 486 23549
= 23550 23332
* 5 8
+ 486 59
= 23552 23553
spec 73 1 20145
spec 23554 1575 23555
refl 23548
law 23557
subst 23551 23547 23270 23556 23558
spec 23554 23465 23555
subst 23546 23548 23271 23559 23560
refl 23543
law 23562
subst 23545 23538 23271 23561 23563
+ 1 23540
= 23541 23565
refl 23539
law 23567
subst 23566 52 1 20153 23568
subst 23542 23543 23474 23564 23569
spec 20160 23466 20161
subst 23537 23539 23474 23570 23571
refl 23534
law 23573
subst 23536 23528 23474 23572 23574
+ 1 23531
= 23532 23576
= 23530 1
* 51 23466
+ 5049 23579
* 51 23470
+ 5049 23581
= 23582 1
+ 51 23579
+ 51 23581
= 23585 233
= 23581 1
* 51 23465
+ 55 23588
* 51 23469
+ 234 23590
= 23591 1
+ 1 23588
+ 5 23590
= 23594 8
= 23590 1
* 51 1575
+ 55 23597
* 51 486
+ 234 23599
= 23600 1
+ 1 23597
+ 5 23599
= 23603 8
spec 56 1575 1867
refl 23602
law 23606
subst 23604 23597 1575 23605 23607
+ 1 23599
= 23600 23609
refl 23598
law 23611
subst 23610 55 1 20621 23612
subst 23601 23602 23465 23608 23613
spec 7396 1 7397
spec 7395 1575 23615
subst 23596 23598 23465 23614 23616
refl 23593
law 23618
subst 23595 23588 23465 23617 23619
+ 1 23590
= 23591 23621
refl 23589
law 23623
subst 23622 55 1 20621 23624
subst 23592 23593 23466 23620 23625
spec 7395 23465 23615
subst 23587 23589 23466 23626 23627
refl 23584
law 23629
subst 23586 23579 23466 23628 23630
+ 1 23581
= 23582 23632
refl 23580
law 23634
subst 23633 5049 51 5085 23635
subst 23583 23584 23467 23631 23636
spec 7392 23466 7398
subst 23578 23580 23467 23637 23638
refl 23529
law 23640
subst 23577 23527 23467 23639 23641
subst 23533 23534 23475 23575 23642
spec 6544 1 6545
spec 6543 23467 23644
subst 23473 23529 23475 23643 23645
subst 23473 23475 23276 23526 23646
* 233 23278
* 6540 23281
= 23649 6541
= 23281 1
* 233 233
* 6540 6540
= 23653 1
+ 233 23465
spec 7294 23465 22529
* 1 233
+ 7390 23657
* 51 6540
* 5 6540
+ 23659 23660
= 23661 1
+ 233 23657
+ 6540 23660
= 23664 7292
= 23660 1
+ 52 1575
+ 20097 486
+ 1 486
= 23668 23669
refl 23667
law 23671
subst 23670 52 1 20153 23672
spec 20160 1 20161
subst 23666 23667 23465 23673 23674
refl 23663
law 23676
subst 23665 23657 23465 23675 23677
+ 1 23660
= 23661 23679
= 23659 1
+ 5049 234
= 23682 1
+ 51 55
+ 51 234
= 23685 233
refl 23684
law 23687
subst 23686 55 1 20621 23688
+ 1 234
= 23682 23690
refl 7391
law 23692
subst 23691 5049 51 5085 23693
subst 23683 23684 233 23689 23694
spec 7392 1 7398
subst 23681 7391 233 23695 23696
refl 23658
law 23698
subst 23680 7390 233 23697 23699
subst 23662 23663 23655 23678 23700
spec 6543 233 23644
subst 23654 23658 23655 23701 23702
subst 23654 23655 23467 23656 23703
* 233 193
* 6540 6
= 23706 6541
refl 23705
law 23708
subst 23707 193 233 22551 23709
* 1 6
= 23281 23711
refl 23278
law 23713
subst 23712 193 233 22551 23714
subst 23651 23705 23652 23710 23715
subst 23651 23652 23467 23704 23716
refl 23648
law 23718
subst 23650 23278 23467 23717 23719
* 1 23281
= 23282 23721
refl 23279
law 23723
subst 23722 193 233 22551 23724
subst 23464 23648 23468 23720 23725
subst 23464 23468 23276 23647 23726
refl 23280
law 23728
subst 23463 23279 23276 23727 23729
subst 23285 23445 23286 23462 23730
subst 23285 23286 23277 23444 23731
subst 23284 23280 23277 23732 23729
+ 51 233
+ 51 23465
* 23734 23735
+ 51 6540
+ 51 23469
* 23737 23738
= 23739 1
+ 1 23474
+ 51 23741
+ 23735 23742
+ 5 23476
+ 51 23744
+ 23738 23745
= 23746 1
+ 23465 23742
+ 51 23748
+ 23469 23745
+ 51 23750
= 23751 233
= 23750 1
+ 1575 23742
+ 1 23754
+ 486 23745
+ 5 23756
= 23757 8
= 23756 1
+ 1575 23741
+ 51 23760
+ 486 23744
+ 51 23762
= 23763 233
= 23762 1
spec 23498 23474 23499
subst 23765 23492 23274 23503 23766
refl 23761
law 23768
subst 23764 23760 23274 23767 23769
spec 23334 23741 23341
subst 23759 23761 23302 23770 23771
refl 23755
law 23773
subst 23758 23754 23302 23772 23774
spec 23505 23742 23506
subst 23753 23755 23303 23775 23776
subst 23753 23303 23276 23304 23777
refl 23749
law 23779
subst 23752 23748 23276 23778 23780
+ 23738 1
+ 51 23504
= 23782 23783
spec 7295 23465 7296
spec 23784 23742 23785
subst 23747 23749 23277 23781 23786
* 51 23735
* 233 23735
+ 23788 23789
* 51 23738
* 6540 23738
+ 23791 23792
= 23793 1
+ 23735 23789
+ 23738 23792
= 23796 23782
= 23792 1
+ 1 23270
+ 23735 23799
+ 5 23287
+ 23738 23801
= 23802 1
+ 23465 23799
+ 51 23804
+ 23469 23801
+ 51 23806
= 23807 233
= 23806 1
+ 1575 23799
+ 1 23810
+ 486 23801
+ 5 23812
= 23813 8
spec 23498 23270 23499
refl 23811
law 23816
subst 23814 23810 23474 23815 23817
spec 23505 23799 23506
subst 23809 23811 23741 23818 23819
refl 23805
law 23821
subst 23808 23804 23741 23820 23822
spec 23784 23799 23785
subst 23803 23805 23742 23823 23824
* 1 23735
+ 23788 23826
* 5 23738
+ 23791 23828
= 23829 1
+ 23735 23826
+ 23738 23828
= 23832 23782
= 23828 1
+ 52 23547
+ 20097 23549
= 23836 1
+ 1 23547
+ 5 23549
= 23839 8
refl 23838
law 23841
subst 23840 23547 23270 23556 23842
+ 1 23549
= 23836 23844
refl 23835
law 23846
subst 23845 52 1 20153 23847
subst 23837 23838 23799 23843 23848
spec 20160 23465 20161
subst 23834 23835 23799 23849 23850
refl 23831
law 23852
subst 23833 23826 23799 23851 23853
+ 1 23828
= 23829 23855
= 23791 1
+ 5049 23588
+ 5049 23590
= 23859 1
+ 51 23588
+ 51 23590
= 23862 233
refl 23861
law 23864
subst 23863 23588 23465 23617 23865
= 23859 23621
refl 23858
law 23868
subst 23867 5049 51 5085 23869
subst 23860 23861 23735 23866 23870
spec 7392 23465 7398
subst 23857 23858 23735 23871 23872
refl 23827
law 23874
subst 23856 23788 23735 23873 23875
subst 23830 23831 23800 23854 23876
spec 6543 23735 23644
subst 23798 23827 23800 23877 23878
subst 23798 23800 23742 23825 23879
refl 23795
law 23881
subst 23797 23789 23742 23880 23882
+ 1 23792
= 23793 23884
refl 23790
law 23886
subst 23885 23788 23735 23873 23887
subst 23794 23795 23743 23883 23888
* 23737 1
+ 55 6541
= 23890 23891
spec 6544 233 6545
spec 23892 23735 23893
subst 23740 23790 23743 23889 23894
subst 23740 23743 23277 23787 23895
* 193 1
s 23897
* 23734 23898
* 23737 23267
= 23900 23890
= 23267 1
+ 23465 51
+ 23469 51
= 23904 1
+ 51 1575
+ 1 23906
spec 21457 1575 21459
+ 1575 51
+ 1 23909
+ 486 51
+ 5 23911
= 23912 8
= 23332 23669
spec 15 1575 1867
spec 23914 51 23915
refl 23910
law 23917
subst 23913 23909 23906 23916 23918
spec 23505 51 23506
subst 23905 23910 23907 23919 23920
subst 23905 23907 23735 23908 23921
s 23465
= 1 23904
+ 23465 0
s 23925
+ 23469 0
s 23927
= 23928 193
add0 23465
law 23930
refl 23926
law 23932
subst 23929 23925 23465 23931 23933
addS 23465 0
law 23935
subst 23905 23926 23923 23934 23936
refl 23903
law 23938
subst 23924 23903 23923 23937 23939
= 23267 193
= 23266 1
* 233 1
* 6540 5
= 23944 1
+ 55 1575
+ 234 486
= 23947 23669
refl 23946
law 23949
subst 23948 55 1 20621 23950
spec 6543 1 23644
subst 23945 23946 23465 23951 23952
= 23266 64
refl 23897
law 23955
subst 23954 193 233 22551 23956
subst 23942 23943 23465 23953 23957
refl 23898
law 23959
subst 23941 23897 23465 23958 23960
subst 23902 23923 23903 23940 23961
subst 23902 23903 23735 23922 23962
refl 23899
law 23964
subst 23901 23898 23735 23963 23965
* 1 23267
= 23268 23967
s 193
= 16623 1
+ 233 51
+ 6540 51
= 23972 1
+ 51 1594
+ 51 22502
= 23975 233
refl 23974
law 23977
subst 23976 1594 233 22534 23978
spec 7294 51 22529
subst 23973 23974 23734 23979 23980
s 233
= 1 23972
+ 233 0
s 23984
+ 6540 0
s 23986
= 23987 193
add0 233
law 23989
refl 23985
law 23991
subst 23988 23984 233 23990 23992
addS 233 0
law 23994
subst 23973 23985 23982 23993 23995
refl 23971
law 23997
subst 23983 23971 23982 23996 23998
= 16623 193
refl 23969
law 24001
subst 24000 193 233 22551 24002
subst 23970 23982 23971 23999 24003
subst 23970 23971 23734 23981 24004
* 23969 23898
refl 24006
law 24007
subst 23968 23969 23734 24005 24008
subst 23269 23899 23736 23966 24009
subst 23269 23736 23277 23896 24010
subst 23269 23277 23280 23733 24011
subst 23264 193 5 23265 24012
mp 23258 23259 24013
intro 24014
mp 23255 1867 24015
intro 24016
gen 24017
mp 196 23248 24018
intro 24019
dne 24020
intro 24021
gen 24022
mp 494 23246 24023
intro 24024
spec 198 1 1867
= 0 1
imp 24027 89
imp 377 24028
spec 189 0 1867
spec 24029 1 24030
mp 377 24031 1867
subst 3542 1 0 1867 3550
mp 24027 24032 24033
intro 24034
mp 192 24026 24035
intro 24036
gen 24037
mp 485 24025 24038
intro 24039
imp 463 89
all 24041
= 18699 17
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
imp 277 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
* 193 5
spec 447 24053 1867
spec 24052 17 24054
imp 287 89
all 24056
imp 24057 89
spec 24056 1 1867
imp 18706 287
* 527 1
+ 24061 5
= 24062 255
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
imp 12894 24067
imp 24068 89
imp 24069 12903
all 24070
= 456 262
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
imp 454 24076
imp 24077 89
imp 24078 12913
all 24079
all 24080
spec 476 112 1867
spec 24081 17 24082
spec 24071 5 24083
spec 24060 1 24084
mp 463 24085 1867
mp 472 24059 24086
intro 24087
mp 24058 1867 24088
intro 24089
gen 24090
mp 24042 24055 24091
intro 24092
dne 24093
gen 24094
gen 24095
gen 24096
mp 483 24040 24097
intro 24098
mp 462 1867 18833
intro 24100
dne 24101
mp 454 1867 24102
mp 460 1867 1867
intro 24104
intro 24105
mp 462 1867 24106
intro 24107
dne 24108
spec 607 1 1867
= 1 18846
subst 24111 456 127 1867 18854
subst 14286 456 465 18855 24112
mp 466 24110 24113
intro 24114
mp 609 1867 24115
intro 24116
gen 24117
mp 459 24109 24118
intro 24119
dne 24120
mp 469 24103 24121
intro 24122
intro 24123
gen 24124
gen 24125
gen 24126
gen 24127
mp 477 24099 24128
intro 24129
= 436 168
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
imp 434 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 446 24140
all 24141
= 7 168
imp 24143 89
all 24144
imp 24145 89
+ 23249 5
= 24147 0
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
imp 24146 24152
imp 24153 89
imp 24154 89
all 24155
imp 24156 89
ind 446
+ 58 0
= 24159 0
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
imp 368 24164
imp 24165 89
spec 24155 0 1867
mp 368 1867 22468
* 193 0
+ 24169 0
= 24170 0
spec 24161 0 1867
* 6 0
+ 24173 0
= 24174 1
mul0 193
law 24176
add0 24169
law 24178
subst 24175 24169 0 24177 24179
mp 24171 24172 24180
intro 24181
mp 24163 24168 24182
intro 24183
mp 24166 24167 24184
intro 24185
mp 24157 24158 24186
+ 712 5
= 24188 249
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
imp 21622 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
mp 440 1867 1867
intro 24199
intro 24200
mp 442 1867 24201
intro 24202
dne 24203
+ 18891 5
= 24205 702
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
imp 21713 24210
imp 24211 89
imp 24212 89
all 24213
imp 24214 89
= 6 249
imp 24216 89
s 168
+ 24218 1
= 24219 702
imp 24220 89
all 24221
imp 24222 89
+ 712 168
= 24224 249
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
imp 24223 24229
imp 24230 89
spec 24213 6 1867
imp 22501 89
= 15924 5
imp 24234 89
all 24235
imp 24236 89
imp 24233 24237
imp 18058 24238
spec 210 6 1867
spec 24239 249 24240
mp 18012 24241 1867
mp 24217 24242 1867
mp 24223 1867 24243
+ 435 6
= 24245 168
spec 24226 1 1867
+ 709 168
= 24248 1
s 436
s 18877
= 24251 193
refl 24250
law 24253
subst 24252 436 17 1867 24254
addS 435 5
law 24256
subst 24249 24250 168 24255 24257
mp 24246 24247 24258
intro 24259
mp 24228 24244 24260
intro 24261
mp 24231 24232 24262
intro 24263
mp 24215 1867 24264
intro 24265
+ 712 0
= 24267 249
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
imp 19643 24272
imp 24273 89
spec 24213 0 1867
spec 368 112 1867
mp 19643 1867 24276
* 249 193
+ 24278 0
= 24279 168
spec 24269 193 1867
+ 19316 0
= 24282 1
+ 435 249
= 19160 1
+ 64 1
+ 64 168
= 24286 24287
= 1 702
= 1 168
refl 6
law 24291
subst 24290 6 249 1867 24292
refl 249
law 24294
subst 24289 249 6 24293 24295
+ 58 6
refl 24297
law 24298
subst 24288 6 249 24296 24299
subst 24285 24245 168 24258 24300
mulS 249 1
law 24302
add0 24278
law 24304
subst 24283 24278 24284 24303 24305
subst 24283 24284 168 24301 24306
mp 24280 24281 24307
intro 24308
mp 24271 24277 24309
intro 24310
mp 24274 24275 24311
intro 24312
mp 24215 1867 24313
intro 24314
mp 24217 24266 24315
intro 24316
dne 24317
mp 24215 1867 24318
intro 24319
gen 24320
mp 439 24204 24321
intro 24322
dne 24323
intro 24324
mp 442 1867 19049
intro 24326
dne 24327
mp 434 24325 24328
mp 24198 1867 24329
intro 24330
gen 24331
mp 445 1867 24332
intro 24333
dne 24334
intro 24335
gen 24336
mp 24142 24187 24337
gen 24338
mp 448 24130 24339
intro 24340
= 8 249
imp 24342 89
all 24343
imp 24344 89
imp 24345 416
imp 377 24346
all 24347
imp 24348 420
imp 24349 89
imp 24350 89
imp 377 24351
imp 24352 89
imp 24353 89
all 24354
imp 24355 89
imp 428 24356
all 24357
= 8 0
imp 24359 89
all 24360
imp 24361 89
imp 24362 416
imp 377 24363
all 24364
imp 24365 200
imp 24366 89
imp 24367 89
imp 377 24368
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
ind 428
= 59 168
imp 24375 89
all 24376
imp 24377 89
imp 24362 24378
imp 377 24379
all 24380
imp 102 89
imp 24381 24382
imp 24383 89
imp 24384 89
imp 368 24385
imp 24386 89
spec 24371 193 1867
= 233 0
imp 24389 89
all 24390
imp 24391 89
spec 181 0 1867
imp 108 377
imp 373 24394
all 24395
spec 125 51 1867
spec 24396 1 24397
spec 24395 0 24398
mp 377 24399 1867
mp 24362 24400 1867
mp 24392 24393 24401
intro 24402
dne 24403
intro 24404
intro 24405
gen 24406
mp 24381 1867 24407
mp 102 24408 18681
intro 24409
mp 24384 24168 24410
intro 24411
mp 24387 24388 24412
intro 24413
mp 24373 24374 24414
= 8 702
imp 24416 89
all 24417
imp 24418 89
imp 24419 416
imp 377 24420
all 24421
imp 764 89
imp 24422 24423
imp 24424 89
imp 24425 89
imp 377 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
* 5 168
= 233 24432
imp 24433 89
all 24434
imp 24435 89
* 17 249
= 59 24437
imp 24438 89
all 24439
imp 24440 89
imp 24345 24441
imp 377 24442
all 24443
= 113 24432
imp 24445 89
all 24446
imp 24447 89
imp 24448 89
imp 24444 24449
imp 24450 89
imp 24451 89
imp 24436 24452
imp 24453 89
spec 24429 23711 1867
= 233 168
imp 24456 89
all 24457
imp 24458 89
spec 384 1 1867
spec 383 6 24460
mp 377 24461 1867
spec 368 5 1867
mp 24459 24462 24463
mp 24436 1867 24464
imp 24290 89
= 70 112
imp 24467 89
all 24468
imp 24469 89
= 70 148
imp 24471 89
all 24472
imp 24473 89
imp 24470 24474
spec 397 1 1867
spec 396 5 24476
spec 24475 168 24477
imp 510 562
imp 377 24479
spec 24480 1 1867
mp 377 24481 1867
spec 399 17 21834
spec 209 168 19422
mp 24345 24484 1867
mp 24466 24485 1867
mp 434 24483 24486
mp 412 24482 24487
mp 416 24478 24488
mp 24441 1867 24489
intro 24490
= 64 24432
spec 24439 5 1867
= 6024 24437
subst 3542 1 168 1867 3550
* 1 249
= 435 24496
spec 66 168 1867
spec 24497 5 24498
subst 24494 168 1 24495 24499
mp 24492 24493 24500
intro 24501
mp 24441 1867 24502
intro 24503
mp 24466 24491 24504
intro 24505
dne 24506
intro 24507
intro 24508
gen 24509
mp 24444 1867 24510
= 8 24432
imp 24512 89
all 24513
imp 24514 89
spec 17812 1 17813
spec 19585 23711 24516
mp 121 24517 1867
spec 407 1 1867
spec 406 6 24519
mp 24459 24520 24463
mp 24515 24518 24521
mp 24448 24511 24522
intro 24523
mp 24451 24465 24524
intro 24525
mp 24454 24455 24526
intro 24527
intro 24528
mp 121 1867 1867
intro 24530
intro 24531
mp 421 1867 24532
intro 24533
dne 24534
mp 121 24529 24535
intro 24536
mp 419 1867 1867
intro 24538
intro 24539
mp 421 1867 24540
intro 24541
dne 24542
mp 419 24537 24543
intro 24544
mp 422 1867 1867
intro 24546
intro 24547
mp 424 1867 24548
intro 24549
dne 24550
mp 422 24545 24551
intro 24552
mp 424 1867 17969
intro 24554
dne 24555
mp 377 24553 24556
intro 24557
mp 425 24558 1867
mp 24431 1867 24559
intro 24560
gen 24561
mp 427 1867 24562
intro 24563
dne 24564
intro 24565
gen 24566
mp 24358 24415 24567
gen 24568
mp 430 24341 24569
intro 24570
+ 7102 1
= 24572 69
imp 24573 89
all 24574
imp 24575 89
= 25 7102
imp 24577 89
all 24578
imp 24579 89
= 113 7104
imp 24581 89
all 24582
imp 24583 89
+ 7104 1
= 24585 5
imp 24586 89
all 24587
imp 24588 89
imp 24589 121
imp 24584 24590
spec 19586 20097 19587
spec 24591 59 24592
= 5 20097
spec 19429 20097 19430
= 1 7102
refl 20097
law 24597
subst 24596 20097 5 20117 24598
mp 24594 24595 24599
mp 24580 24593 24600
= 24585 148
imp 24602 89
all 24603
imp 24604 89
imp 377 24605
imp 21644 24606
= 147 3708
imp 24608 89
all 24609
imp 24610 89
imp 108 24611
imp 19635 24612
all 24613
= 4635 112
imp 24615 89
all 24616
imp 24617 89
+ 1881 1
= 24619 148
imp 24620 89
all 24621
imp 24622 89
imp 108 24623
imp 24618 24624
all 24625
all 24626
spec 157 5 1867
spec 24627 5 24628
spec 24614 51 24629
spec 24607 1 24630
mp 18004 24631 18006
mp 377 24632 1867
mp 24576 24601 24633
intro 24634
gen 24635
gen 24636
mp 408 24571 24637
intro 24638
+ 1573 1
= 24640 22502
imp 24641 89
all 24642
imp 24643 89
= 20764 18
imp 24645 89
all 24646
imp 24647 89
imp 24648 19583
all 24649
spec 166 5 1867
spec 24650 1 24651
spec 164 51 24652
= 169 22502
imp 24654 89
all 24655
imp 24656 89
= 24640 168
imp 24658 89
all 24659
imp 24660 89
+ 6691 1
= 24662 249
imp 24663 89
all 24664
imp 24665 89
= 24662 5
imp 24667 89
all 24668
imp 24669 89
imp 18058 24670
imp 24666 24671
+ 20258 1
= 24673 17
imp 24674 89
all 24675
imp 24676 89
= 24673 5
imp 24678 89
all 24679
imp 24680 89
imp 108 24681
imp 24677 24682
all 24683
spec 125 22502 1867
spec 24684 6 24685
spec 24672 1594 24686
= 22502 6
imp 22505 24670
spec 110 22502 1867
spec 24689 6 24690
subst 24290 6 6540 22522 24292
subst 22505 6540 6 24692 22503
mp 24688 24691 24693
mp 24661 24687 24694
= 7 22502
imp 24696 89
all 24697
imp 24698 89
= 250 168
imp 24700 89
all 24701
imp 24702 89
imp 186 18058
imp 24703 24704
spec 18067 193 18068
spec 24705 1594 24706
mp 173 24707 1867
= 193 1594
imp 22532 186
spec 110 193 1867
spec 24710 1594 24711
subst 22535 1594 233 22534 22549
subst 22532 233 1594 24713 22551
mp 24709 24712 24714
mp 24699 24708 24715
mp 24657 24695 24716
mp 24644 24653 24717
intro 24718
gen 24719
gen 24720
mp 401 24639 24721
intro 24722
= 3613 495
imp 24724 89
all 24725
imp 24726 89
* 112 64
= 24728 69
spec 24725 64 1867
* 127 1845
= 24731 1
* 386 5
* 3708 17
= 24734 6024
refl 24733
law 24736
subst 24735 386 17 1867 24737
= 1 24734
spec 3711 5 6300
subst 24739 24733 24728 24740 24737
subst 24732 24733 69 24738 24741
mp 24729 24730 24742
intro 24743
mp 24727 1867 24744
intro 24745
gen 24746
mp 389 1867 24747
intro 24748
dne 24749
intro 24750
gen 24751
gen 24752
gen 24753
mp 398 24723 24754
intro 24755
+ 5049 1
= 24757 69
imp 24758 89
all 24759
imp 24760 89
= 233 5049
imp 24762 89
all 24763
imp 24764 89
= 24757 5
imp 24766 89
all 24767
imp 24768 89
imp 24769 377
imp 24765 24770
spec 24396 5049 24397
spec 24771 59 24772
= 51 5049
= 51 1
imp 24775 377
spec 110 51 1867
spec 24776 5049 24777
= 1 5049
refl 5049
law 24780
subst 24779 5049 51 5085 24781
mp 24774 24778 24782
mp 24765 24773 24783
= 24757 148
imp 24785 89
all 24786
imp 24787 89
imp 377 24788
imp 636 24789
= 19654 3708
imp 24791 89
all 24792
imp 24793 89
imp 108 24794
imp 506 24795
all 24796
spec 19669 5 19670
spec 24797 51 24798
spec 24790 1 24799
mp 373 24800 1867
mp 377 24801 1867
mp 24761 24784 24802
intro 24803
intro 24804
gen 24805
gen 24806
mp 385 24756 24807
intro 24808
imp 97 368
spec 175 0 1867
spec 24810 1 24811
mp 97 24812 21604
gen 24813
mp 369 24809 24814
intro 24815
= 51 225
imp 24817 89
all 24818
imp 24819 89
imp 24820 89
imp 223 24821
imp 24822 89
= 51 264
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 261 24828
imp 24829 89
* 17 290
+ 24831 3841
s 24832
+ 24833 1
= 24834 297
imp 24835 89
all 24836
imp 24837 89
+ 302 24832
= 51 24839
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
imp 24838 24844
imp 24845 89
+ 17 5428
s 24847
+ 24848 1
= 24849 316
imp 24850 89
all 24851
imp 24852 89
+ 321 24847
= 278 24854
imp 24855 89
all 24856
imp 24857 89
imp 24858 89
imp 24853 24859
imp 24860 89
imp 24861 89
imp 24846 24862
imp 24863 89
imp 287 24864
imp 24830 24865
imp 254 24866
all 24867
all 24868
all 24869
imp 24823 339
imp 24871 89
imp 24872 89
imp 24870 24873
imp 24874 89
imp 24875 89
imp 248 24876
imp 24877 89
imp 24878 89
imp 24823 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
imp 24884 89
all 24885
imp 24886 89
imp 24887 89
all 24888
imp 24889 89
spec 360 51 1867
s 5049
= 217 24892
imp 24893 89
all 24894
imp 24895 89
* 1 24892
+ 24897 51
= 51 24898
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
imp 24896 24903
imp 24904 89
* 249 51
s 24906
= 169 24907
imp 24908 89
all 24909
imp 24910 89
* 1 24907
+ 24912 17
= 51 24913
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
imp 24911 24918
imp 24919 89
s 5640
+ 24921 1
* 295 51
s 24923
= 24922 24924
imp 24925 89
all 24926
imp 24927 89
* 1 24924
+ 24929 5640
= 51 24930
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
imp 24928 24935
imp 24936 89
+ 17 5256
s 24938
+ 24939 1
= 24940 316
imp 24941 89
all 24942
imp 24943 89
+ 321 24938
= 278 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24944 24950
imp 24951 89
imp 24952 89
imp 24937 24953
imp 24954 89
imp 287 24955
imp 24920 24956
imp 254 24957
all 24958
all 24959
all 24960
imp 24905 339
imp 24962 89
imp 24963 89
imp 24961 24964
imp 24965 89
imp 24966 89
imp 248 24967
imp 24968 89
imp 24969 89
imp 24905 24970
imp 24971 89
imp 24972 89
all 24973
imp 24974 89
imp 24975 89
all 24976
imp 24977 89
spec 24888 51 1867
= 0 241
imp 24980 89
all 24981
imp 24982 89
imp 24983 89
imp 239 24984
imp 24985 89
= 0 280
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
imp 277 24991
imp 24992 89
+ 19949 3625
s 24994
+ 24995 1
= 24996 24924
imp 24997 89
all 24998
imp 24999 89
+ 24929 24994
= 51 25001
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
imp 25000 25006
imp 25007 89
+ 17 1328
s 25009
+ 25010 1
= 25011 316
imp 25012 89
all 25013
imp 25014 89
+ 321 25009
= 0 25016
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
imp 25015 25021
imp 25022 89
imp 25023 89
imp 25008 25024
imp 25025 89
imp 24993 25026
imp 24920 25027
imp 254 25028
all 25029
all 25030
all 25031
imp 24986 89
imp 24905 25033
imp 25034 89
imp 25035 89
imp 25032 25036
imp 25037 89
imp 25038 89
imp 24986 25039
imp 25040 89
imp 25041 89
imp 24905 25042
imp 25043 89
imp 25044 89
all 25045
imp 25046 89
spec 24976 0 1867
= 233 24892
imp 25049 89
all 25050
imp 25051 89
+ 24897 0
= 0 25053
imp 25054 89
all 25055
imp 25056 89
imp 25057 89
imp 25052 25058
imp 25059 89
= 7 24907
imp 25061 89
all 25062
imp 25063 89
+ 24912 5
= 0 25065
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 25064 25070
imp 25071 89
+ 4051 3708
s 25073
+ 25074 1
= 25075 24924
imp 25076 89
all 25077
imp 25078 89
+ 24929 25073
= 51 25080
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
imp 25079 25085
imp 25086 89
+ 17 19931
s 25088
+ 25089 1
= 25090 24924
imp 25091 89
all 25092
imp 25093 89
+ 24929 25088
= 0 25095
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 25094 25100
imp 25101 89
imp 25102 89
imp 25087 25103
imp 25104 89
imp 25072 25105
imp 24920 25106
imp 254 25107
all 25108
all 25109
all 25110
imp 25060 89
imp 24905 25112
imp 25113 89
imp 25114 89
imp 25111 25115
imp 25116 89
imp 25117 89
imp 25060 25118
imp 25119 89
imp 25120 89
imp 24905 25121
imp 25122 89
spec 25045 51 1867
+ 216 0
= 25125 24892
spec 24894 0 1867
= 25125 1
= 1 24892
= 24892 1
= 24892 193
refl 24892
law 25132
subst 25131 5049 51 5085 25133
subst 25130 216 6515 6657 25134
subst 25129 24892 6515 25135 25133
+ 6515 0
add0 6515
law 25138
= 25125 22537
refl 25125
law 25141
subst 25140 216 6515 6657 25142
subst 25128 25137 6515 25139 25143
subst 25128 6515 24892 25136 25144
mp 25126 25127 25145
intro 25146
mp 24896 1867 25147
* 0 24892
+ 25149 51
= 51 25150
spec 24900 0 1867
= 1 25150
= 25150 1
= 25150 1594
= 25149 1
* 0 6515
spec 49 6515 1867
= 25149 48
refl 25149
law 25160
subst 25159 24892 6515 25135 25161
subst 25156 25157 0 25158 25162
refl 25150
law 25164
subst 25155 25149 0 25163 25165
subst 25154 5066 51 5067 25166
subst 25153 25150 51 25167 25165
mp 25151 25152 25168
intro 25169
mp 24902 25148 25170
intro 25171
mp 24905 1867 25172
= 6515 24892
spec 25050 51 1867
mp 25174 25175 25136
intro 25176
mp 25052 1867 25177
+ 25149 0
= 0 25179
spec 25055 0 1867
= 1 25179
= 25179 1
+ 0 0
add0 0
law 25185
= 25179 22537
refl 25179
law 25188
subst 25187 25149 0 25163 25189
subst 25183 25184 0 25186 25190
subst 25182 25179 0 25191 25189
mp 25180 25181 25192
intro 25193
mp 25057 25178 25194
intro 25195
mp 25060 1867 25196
= 250 112
imp 25198 89
all 25199
imp 25200 89
spec 181 17 1867
= 2 112
imp 25203 89
all 25204
imp 25205 89
= 703 0
imp 25207 89
all 25208
imp 25209 89
imp 97 13636
imp 25210 25211
spec 13649 0 13650
spec 25212 17 25213
mp 254 25214 1867
spec 97 17 1867
mp 25206 25215 25216
mp 25201 25202 25217
intro 25218
dne 25219
intro 25220
intro 25221
intro 25222
gen 25223
gen 25224
gen 25225
mp 25111 1867 25226
mp 25060 25173 25196
intro 25228
mp 25114 25227 25229
intro 25230
mp 25117 25197 25231
intro 25232
mp 25120 25173 25233
intro 25234
mp 25123 25124 25235
intro 25236
mp 25047 25048 25237
intro 25238
mp 24978 24979 25239
intro 25240
mp 24890 24891 25241
intro 25242
gen 25243
gen 25244
mp 364 24816 25245
intro 25246
spec 18067 1 18068
spec 21598 5 25248
spec 18414 1 18415
mp 108 25250 1867
mp 187 25251 1867
mp 186 25249 25252
mp 204 25253 1867
mp 18053 18054 25254
intro 25255
dne 25256
intro 25257
intro 25258
gen 25259
gen 25260
mp 215 25247 25261
intro 25262
mp 192 24026 1867
= 703 112
imp 25265 89
all 25266
imp 25267 89
spec 25266 1 1867
+ 702 5
= 25270 1
= 1 133
refl 135
law 25273
subst 25272 135 17 1867 25274
subst 5645 17 135 25275 5647
= 25270 128
+ 51 6807
+ 112 193
+ 127 6
= 1 25280
= 25280 1
+ 112 233
+ 127 6540
= 25284 1
+ 51 113
+ 51 7086
= 25287 233
spec 10776 1 10777
refl 25286
law 25290
subst 25288 113 6807 25289 25291
+ 127 233
+ 51 128
= 25293 25294
spec 20490 51 20491
spec 25295 1 25296
subst 25285 25286 25278 25292 25297
= 25280 128
refl 25279
law 25300
subst 25299 193 233 22551 25301
subst 25282 25283 25278 25298 25302
subst 25281 25279 25278 25303 25301
+ 7099 1
+ 20235 5
= 25306 1
+ 20235 1
= 25308 25294
spec 7295 112 7296
spec 25309 1 25310
subst 25307 25286 25278 25292 25311
= 25270 13
refl 250
law 25314
subst 25313 249 7099 21031 25315
subst 25271 25305 25278 25312 25316
subst 25271 25278 25279 25304 25317
subst 25277 193 5 23265 25318
subst 25271 135 17 25276 25319
mp 21593 25269 25320
intro 25321
mp 25268 1867 25322
intro 25323
gen 25324
mp 196 25264 25325
intro 25326
dne 25327
mp 21596 1867 25328
intro 25329
= 112 113
= 1 21017
refl 22508
law 25333
subst 25332 22508 17 22901 25334
subst 25331 0 1 24033 25335
subst 11800 25 5 1867 25336
mp 37 1867 25337
intro 25338
dne 25339
mp 21596 1867 25340
intro 25341
mp 192 25330 25342
intro 25343
dne 25344
mp 21596 1867 25345
intro 25346
gen 25347
mp 107 1867 25348
intro 25349
dne 25350
intro 25351
intro 25352
gen 25353
gen 25354
mp 211 25263 25355
intro 25356
imp 186 89
= 8 168
imp 25359 89
all 25360
imp 25361 89
imp 25358 25362
all 25363
imp 206 25364
all 25365
imp 97 89
imp 25367 24362
all 25368
ind 206
mp 97 1867 21604
intro 25371
dne 25372
intro 25373
gen 25374
mp 25369 25370 25375
= 25 249
imp 25377 89
all 25378
imp 25379 89
spec 175 1 1867
spec 174 17 25381
imp 24423 510
spec 25383 1 1867
imp 764 16609
spec 175 17 1867
spec 25385 1 25386
mp 121 25387 1867
subst 13636 193 5 23265 25388
mp 21596 1867 25389
intro 25390
mp 420 25384 25391
mp 412 25382 25392
subst 24419 193 5 23265 25393
mp 25380 1867 25394
intro 25395
gen 25396
mp 196 25264 25397
intro 25398
dne 25399
mp 25362 1867 25400
intro 25401
spec 97 6 1867
subst 24345 0 1 24033 25403
mp 25362 1867 25404
intro 25405
mp 192 25402 25406
intro 25407
dne 25408
intro 25409
gen 25410
intro 25411
gen 25412
mp 25366 25376 25413
mp 207 25357 25414
intro 25415
= 193 0
imp 25417 89
= 6 193
imp 25419 89
all 25420
imp 25421 89
imp 25418 25422
imp 198 25423
all 25424
= 0 0
imp 25426 89
= 0 193
imp 25428 89
all 25429
imp 25430 89
imp 25427 25431
ind 198
refl 0
law 25434
mp 25426 1867 25435
intro 25436
dne 25437
intro 25438
mp 25432 25433 25439
= 193 193
spec 25420 1 1867
refl 193
law 25443
mp 25441 25442 25444
intro 25445
intro 25446
intro 25447
gen 25448
mp 25425 25440 25449
mp 199 25416 25450
intro 25451
mp 186 25249 1867
spec 110 1 1867
spec 109 5 25454
subst 1879 5 1 1867 3535
mp 3542 25455 25456
mp 204 25453 25457
mp 18053 18054 25458
intro 25459
intro 25460
gen 25461
gen 25462
mp 190 25452 25463
intro 25464
nz 1
law 25466
+ 5 193
= 25468 22506
+ 1 6
= 25470 22537
= 6 0
imp 25471 25472
+ 1 168
= 25474 13
= 168 5
imp 25475 25476
all 25477
spec 46 193 1867
spec 25478 0 25479
spec 25473 5 25480
+ 17 6
= 25482 1
= 1 22508
refl 22506
law 25485
subst 25484 22506 5 22512 25486
subst 22486 5 22506 25487 1867
+ 17 6540
= 25489 1
+ 17 233
= 25491 22495
spec 20333 51 20334
spec 25492 1 25493
subst 25490 7293 22483 22493 25494
= 25482 25
refl 25468
law 25497
subst 25496 193 233 22551 25498
subst 25483 21456 22483 25495 25499
subst 25483 22483 7 22527 25500
subst 25483 7 22506 25488 25501
mp 25469 25481 25502
mp 25417 25467 25503
mp 89 1867 25504
intro 25505
gen 25506
mp 179 1867 25507
intro 25508
dne 25509
intro 25510
gen 25511
mp 182 25465 25512
intro 25513
spec 24701 1 1867
+ 249 5
= 25516 193
= 1 135
refl 25
law 25519
subst 25518 25 5 1867 25520
subst 1879 5 25 25521 3535
= 25516 1
+ 51 42
s 25
s 135
= 1 25526
= 25526 1
+ 42 51
+ 5 112
+ 25530 51
= 25531 1
+ 1 6801
spec 21457 17 21459
+ 1 1573
+ 5 6691
= 25536 8
refl 25535
law 25538
subst 25537 1573 6801 6810 25539
+ 25530 1
= 25541 20331
spec 22 17 20046
spec 25542 51 25543
subst 25532 25535 25533 25540 25544
subst 25532 25533 25524 25534 25545
s 42
= 1 25531
+ 42 0
s 25549
+ 25530 0
s 25551
= 25552 193
add0 42
law 25554
refl 25550
law 25556
subst 25553 25549 42 25555 25557
addS 42 0
law 25559
subst 25532 25550 25547 25558 25560
refl 25529
law 25562
subst 25548 25529 25547 25561 25563
= 25526 193
spec 6808 1 6809
refl 25525
law 25567
subst 25565 25 42 25566 25568
subst 25528 25547 25529 25564 25569
subst 25528 25529 25524 25546 25570
subst 25527 25525 25524 25571 25568
+ 7099 5
= 25573 1
+ 51 135
= 25575 233
refl 22495
law 25577
subst 25576 25 42 25566 25578
= 25305 25286
spec 7295 17 7296
spec 25580 1 25581
subst 25574 22495 25524 25579 25582
= 25516 13
refl 169
law 25585
subst 25584 168 6801 22911 25586
subst 25523 22494 25524 25583 25587
subst 25523 25524 25525 25572 25588
subst 25517 25 5 25522 25589
mp 170 25515 25590
intro 25591
mp 24703 1867 25592
intro 25593
gen 25594
mp 107 1867 25595
intro 25596
dne 25597
intro 25598
gen 25599
gen 25600
mp 176 25514 25601
intro 25602
spec 130 1 1867
+ 113 5
= 25605 18
= 20764 113
= 7086 112
imp 25607 25608
= 17476 8
= 17475 5
imp 25610 25611
all 25612
spec 40 113 1867
spec 25613 17 25614
spec 25609 5 25615
+ 7086 17
= 25617 1
+ 1 25530
+ 133 5
= 1 25620
= 25620 1
+ 17 127
+ 25623 5
= 25624 1
+ 5 6807
spec 32 112 20349
+ 17 7086
= 25628 25
refl 20331
law 25630
subst 25629 113 6807 25289 25631
+ 25623 1
+ 17 128
= 25633 25634
spec 20004 112 20005
spec 25635 1 25636
subst 25625 20331 25626 25632 25637
subst 25625 25626 25619 25627 25638
= 25620 13
spec 10776 5 10777
refl 159
law 25642
subst 25640 135 25530 25641 25643
subst 25622 25541 25619 25639 25644
subst 25621 159 25619 25645 25643
+ 6807 5
+ 5 127
+ 25648 17
= 25649 1
+ 1 135
+ 5 133
= 25652 8
refl 25651
law 25654
subst 25653 135 25530 25641 25655
+ 25648 1
= 25657 6960
spec 22 112 20046
spec 25658 5 25659
subst 25650 25651 25619 25656 25660
= 25617 42
refl 25605
law 25663
subst 25662 113 6807 25289 25664
subst 25618 25647 25619 25661 25665
subst 25618 25619 159 25646 25666
subst 25618 159 18 1867 25667
mp 25606 25616 25668
mp 114 25604 25669
intro 25670
mp 132 1867 25671
intro 25672
gen 25673
mp 162 1867 25674
intro 25675
dne 25676
intro 25677
gen 25678
gen 25679
gen 25680
mp 167 25603 25681
intro 25682
+ 1553 1
= 25684 146
imp 25685 89
all 25686
imp 25687 89
+ 2108 1
= 25689 1553
imp 25690 89
all 25691
imp 25692 89
+ 1579 3613
+ 1553 25694
= 25695 146
spec 25691 25694 1867
+ 3755 64
+ 2108 25698
= 25699 1582
= 1 19893
refl 618
law 25702
subst 25701 618 127 1867 25703
subst 11198 127 618 25704 11200
* 19893 5
+ 3755 25706
+ 2108 25707
* 19893 1
= 25708 25709
= 1 7086
refl 113
law 25712
subst 25711 113 17 1867 25713
subst 5645 17 113 25714 5647
= 25708 1
+ 1579 3583
+ 3663 25717
+ 64 25718
* 618 113
* 19893 7086
= 1 25721
= 25721 1
+ 5 278
* 25724 6807
+ 17 255
* 25726 25648
= 25727 1
+ 64 1579
+ 3663 3583
+ 25729 25730
+ 1845 3755
+ 1328 3593
+ 25732 25733
= 25734 1
+ 1579 25730
+ 64 25736
+ 3755 25733
+ 1845 25738
= 25739 20718
+ 3755 19974
+ 1328 7761
= 25741 25742
spec 22955 3663 22956
spec 25743 3583 25744
refl 25737
law 25746
subst 25740 25736 25718 25745 25747
+ 25732 1
+ 1845 7761
= 25749 25750
spec 20827 1579 20828
spec 25751 25730 25752
subst 25735 25737 25719 25748 25753
* 5 6807
* 278 6807
+ 25755 25756
* 17 25648
* 255 25648
+ 25758 25759
= 25760 1
+ 25729 25756
+ 25732 25759
= 25763 25749
= 25759 1
+ 1329 1553
+ 3674 2108
= 25767 1
+ 3663 1553
+ 1328 2108
= 25770 19974
refl 25769
law 25772
subst 25771 1553 3583 3618 25773
+ 1 2108
= 25767 25775
refl 25766
law 25777
subst 25776 1329 3663 20559 25778
subst 25768 25769 25730 25774 25779
spec 4110 1 4111
spec 4685 112 25781
subst 25765 25766 25730 25780 25782
refl 25762
law 25784
subst 25764 25756 25730 25783 25785
+ 1 25759
= 25760 25787
= 25758 1
+ 59 1579
+ 69 3755
= 25791 7762
refl 25790
law 25793
subst 25792 59 64 6223 25794
spec 6243 1 6244
spec 72 112 25796
subst 25789 25790 25729 25795 25797
refl 25757
law 25799
subst 25788 25755 25729 25798 25800
subst 25761 25762 25731 25786 25801
* 25726 1
+ 70 3615
= 25803 25804
* 135 1
+ 386 59
= 25806 25807
all 25808
spec 80 5 1867
spec 25809 278 25810
spec 25805 6807 25811
subst 25728 25757 25731 25802 25812
subst 25728 25731 25719 25754 25813
* 25724 113
* 25726 7086
= 25816 25803
refl 25815
law 25818
subst 25817 113 6807 25289 25819
* 1 7086
= 25721 25821
spec 3996 5 3997
refl 25720
law 25824
subst 25822 618 25724 25823 25825
subst 25723 25815 25725 25820 25826
subst 25723 25725 25719 25814 25827
subst 25722 25720 25719 25828 25825
+ 3663 1579
+ 64 25830
+ 3583 25831
+ 1328 3755
+ 1845 25833
+ 3593 25834
= 25835 1
+ 3583 25830
+ 64 25837
+ 3593 25833
+ 1845 25839
= 25840 20718
= 25839 1
+ 3583 1579
+ 3663 25843
+ 3593 3755
+ 1328 25845
= 25846 19974
spec 3741 1579 3742
refl 25844
law 25849
subst 25847 25843 25717 25848 25850
+ 3593 19974
+ 1328 3739
= 25852 25853
+ 4617 8
+ 4617 1
+ 5 25856
= 25855 25857
all 25858
spec 34 3583 1867
spec 25859 3663 25860
spec 25854 1579 25861
subst 25842 25844 25718 25851 25862
refl 25838
law 25864
subst 25841 25837 25718 25863 25865
+ 3593 20718
+ 1845 3739
= 25867 25868
spec 25859 64 25860
spec 25869 25830 25870
subst 25836 25838 25719 25866 25871
* 618 1
+ 1579 25873
+ 3583 25874
+ 3593 25707
= 25876 3739
= 25707 1
+ 64 3663
+ 1579 25879
+ 1845 1328
+ 3755 25881
= 25882 1
+ 1579 3663
+ 64 25884
+ 3755 1328
+ 1845 25886
= 25887 20718
spec 7763 3663 7764
refl 25885
law 25890
subst 25888 25884 25830 25889 25891
+ 3755 20718
= 25893 25750
spec 22955 64 22956
spec 25894 3663 25895
subst 25883 25885 25831 25892 25896
= 25707 7761
= 25706 1
* 25724 1
* 25726 5
= 25901 1
+ 59 1329
+ 69 3674
= 25904 1
+ 64 1329
+ 1845 3674
= 25907 20718
refl 25906
law 25909
subst 25908 1329 3663 20559 25910
= 25904 20563
refl 25903
law 25913
subst 25912 59 64 6223 25914
subst 25905 25906 25879 25911 25915
spec 25805 1 25811
subst 25902 25903 25879 25916 25917
= 25706 64
refl 25873
law 25920
subst 25919 618 25724 25823 25921
subst 25899 25900 25879 25918 25922
refl 25874
law 25924
subst 25898 25873 25879 25923 25925
subst 25878 25880 25831 25897 25926
refl 25875
law 25928
subst 25877 25874 25831 25927 25929
+ 1 25707
= 25708 25931
+ 1553 25874
refl 25933
law 25934
subst 25932 1553 3583 3618 25935
subst 25716 25875 25832 25930 25936
subst 25716 25832 25719 25872 25937
subst 25716 25719 25720 25829 25938
subst 25710 113 17 25715 25939
subst 25700 618 127 25705 25940
mp 25696 25697 25941
intro 25942
mp 25693 1867 25943
intro 25944
gen 25945
mp 116 1867 25946
intro 25947
dne 25948
mp 25688 1867 25949
intro 25950
gen 25951
mp 131 1867 25952
intro 25953
dne 25954
intro 25955
intro 25956
gen 25957
gen 25958
gen 25959
gen 25960
mp 158 25683 25961
intro 25962
+ 278 112
+ 25964 1
= 25965 133
imp 25966 89
all 25967
imp 25968 89
+ 255 127
+ 25970 1
= 25971 25964
imp 25972 89
all 25973
imp 25974 89
+ 25964 8
= 25976 133
spec 25973 8 1867
+ 25970 18
= 25979 6807
+ 19893 1
= 25979 25981
= 25979 1
+ 112 278
+ 5 25984
+ 1 25985
+ 618 113
+ 19893 7086
= 1 25988
= 25988 1
+ 25724 6807
+ 25726 25648
= 25992 1
+ 1 25984
+ 5 25994
spec 32 25984 20349
+ 278 6807
+ 5 25997
+ 255 25648
+ 17 25999
= 26000 25
= 25999 1
+ 1 25964
+ 5 25970
= 26004 8
spec 3996 112 3997
refl 26003
law 26007
subst 26005 25964 25984 26006 26008
spec 4309 1 4310
spec 4809 112 26010
subst 26002 26003 25994 26009 26011
refl 25998
law 26013
subst 26001 25997 25994 26012 26014
+ 25726 1
+ 17 3994
= 26016 26017
spec 20004 278 20005
spec 26018 6807 26019
subst 25993 25998 25995 26015 26020
subst 25993 25995 25986 25996 26021
+ 25724 113
+ 25726 7086
= 26024 26016
refl 26023
law 26026
subst 26025 113 6807 25289 26027
+ 1 7086
= 25988 26029
refl 25987
law 26031
subst 26030 618 25724 25823 26032
subst 25990 26023 25991 26028 26033
subst 25990 25991 25986 26022 26034
subst 25989 25987 25986 26035 26032
+ 25984 13
+ 127 255
+ 26038 20055
= 26039 1
+ 1 25724
+ 112 26041
+ 5 25726
+ 127 26043
= 26044 1
+ 112 25724
+ 1 26046
+ 127 25726
+ 5 26048
= 26049 8
+ 127 25
= 26051 25634
spec 20490 5 20491
spec 26052 278 26053
refl 26047
law 26055
subst 26050 26046 25985 26054 26056
spec 6961 25724 20498
subst 26045 26047 25986 26057 26058
+ 278 13
+ 112 26060
+ 255 20055
+ 127 26062
= 26063 128
= 26062 1
+ 1 618
+ 5 19893
= 26067 8
refl 26066
law 26069
subst 26068 618 25724 25823 26070
spec 4809 5 26010
subst 26065 26066 26041 26071 26072
refl 26061
law 26074
subst 26064 26060 26041 26073 26075
+ 26038 1
+ 127 3994
= 26077 26078
+ 618 1
= 26080 20487
all 26081
spec 23 112 1867
spec 26082 278 26083
spec 26079 13 26084
subst 26040 26061 26042 26076 26085
subst 26040 26042 25986 26059 26086
+ 25984 8
+ 26038 18
= 26089 26077
refl 26088
law 26091
subst 26090 8 13 20291 26092
+ 1 18
= 25979 26094
refl 25976
law 26096
subst 26095 25964 25984 26006 26097
subst 25983 26088 26037 26093 26098
subst 25983 26037 25986 26087 26099
subst 25983 25986 25987 26036 26100
subst 25982 113 17 25715 26101
subst 25980 618 127 25705 26102
mp 25977 25978 26103
intro 26104
mp 25975 1867 26105
intro 26106
gen 26107
mp 116 1867 26108
intro 26109
dne 26110
mp 25969 1867 26111
intro 26112
gen 26113
mp 131 1867 26114
intro 26115
dne 26116
intro 26117
intro 26118
gen 26119
gen 26120
gen 26121
gen 26122
mp 145 25963 26123
intro 26124
= 6959 17
spec 24616 8 1867
+ 278 18
= 26128 1
= 26128 13
= 1 17475
subst 26131 7086 112 1867 17625
subst 5635 112 7086 26132 5637
+ 1 25648
+ 17475 5
= 1 26135
= 26135 1
+ 17816 5
= 26138 1
+ 5 10775
spec 32 127 20349
+ 17 618
= 26142 25
spec 4637 1 4638
refl 6960
law 26145
subst 26143 128 10775 26144 26146
+ 17816 1
+ 17 4635
= 26148 26149
spec 20004 127 20005
spec 26150 1 26151
subst 26139 6960 26140 26147 26152
subst 26139 26140 26134 26141 26153
= 26135 13
spec 4637 5 4638
refl 20764
law 26157
subst 26155 7086 25648 26156 26158
subst 26137 25657 26134 26154 26159
subst 26136 20764 26134 26160 26158
+ 127 13
+ 278 20055
= 26163 1
+ 5 17475
= 26165 8
refl 26029
law 26167
subst 26166 7086 25648 26156 26168
spec 4810 1 4811
spec 20489 5 26170
subst 26164 26029 26134 26169 26171
= 26128 4635
refl 6959
law 26174
subst 26173 8 13 20291 26175
subst 26129 26162 26134 26172 26176
subst 26129 26134 20764 26161 26177
subst 26130 7086 112 26133 26178
subst 26129 113 17 25715 26179
mp 26126 26127 26180
intro 26181
mp 24618 1867 26182
intro 26183
gen 26184
mp 116 1867 26185
intro 26186
dne 26187
mp 19583 1867 26188
intro 26189
gen 26190
mp 116 1867 26191
intro 26192
dne 26193
intro 26194
intro 26195
gen 26196
gen 26197
gen 26198
mp 126 26125 26199
intro 26200
= 22506 1
spec 106 0 1867
= 22508 1
subst 26204 5 1 1867 22512
mp 26202 26203 26205
intro 26206
intro 26207
gen 26208
gen 26209
mp 111 26201 26210
intro 26211
= 1594 193
spec 100 51 1867
= 1 6
subst 26215 193 233 22551 25444
subst 22536 233 193 26216 22534
mp 26213 26214 26217
intro 26218
gen 26219
mp 103 26212 26220
intro 26221
spec 95 1 1867
spec 3 1 1867
mp 3 26223 26224
intro 26225
gen 26226
mp 98 26222 26227
intro 26228
= 22537 1
spec 90 0 1867
mp 26230 26231 22541
intro 26232
gen 26233
mp 93 26229 26234
intro 26235
* 69 193
* 5 193
* 17 26238
= 26237 26239
imp 84 26240
all 26241
* 59 0
* 5 8206
= 26243 26244
ind 84
* 69 0
= 26247 1
* 5 0
= 5070 70
= 1 26249
mul0 1
law 26252
refl 8206
law 26254
subst 26251 8206 0 26253 26255
refl 26249
law 26257
subst 26250 0 8206 26256 26258
= 1 5070
mul0 5
law 26261
subst 26260 26249 0 26262 26258
subst 24027 26249 26244 26259 26263
mul0 59
law 26265
subst 26248 0 26244 26264 26266
mp 26245 26246 26267
* 495 6
= 26269 1
+ 82 69
+ 5804 495
= 26272 1
+ 83 69
+ 23189 495
= 26275 1
+ 59 5
* 17 26277
+ 69 17
* 112 26279
= 26280 386
* 17 6
= 1 26282
mulS 5 1
law 26284
refl 26238
law 26286
subst 26283 26238 26277 26285 26287
refl 26278
law 26289
subst 26281 26277 26238 26288 26290
= 1 26280
+ 69 1
* 112 26293
+ 23189 386
= 26294 26295
spec 6100 59 6101
spec 26296 5 26297
subst 26292 26278 26274 26298 26290
subst 26276 26278 26239 26291 26299
= 26272 22295
refl 26271
law 26302
subst 26301 82 83 1867 26303
subst 26273 26274 26239 26300 26304
mulS 69 1
law 26306
subst 26270 26271 26239 26305 26307
intro 26308
gen 26309
mp 26242 26268 26310
gen 26311
gen 26312
mp 87 26236 26313
intro 26314
+ 112 17
* 26316 5
= 26317 1
* 1 18
* 5 26316
= 26320 1
+ 6024 64
+ 1579 1845
= 26323 1
+ 70 64
+ 148 1845
+ 148 1
= 26326 26327
spec 66 1 1867
spec 65 5 26329
refl 26325
law 26331
subst 26328 64 59 26330 26332
+ 1 1845
= 26323 26334
spec 65 17 26329
refl 26322
law 26337
subst 26335 6024 70 26336 26338
subst 26324 26325 77 26333 26339
* 5 113
+ 1579 59
= 26341 26342
spec 73 17 20145
spec 26343 5 26344
subst 26321 26322 77 26340 26345
* 26316 1
* 1 26316
= 26347 26348
spec 66 18 1867
spec 26349 1 26350
subst 26318 26319 77 26346 26351
gen 26352
gen 26353
gen 26354
mp 81 26315 26355
intro 26356
* 17 25468
* 17 193
+ 69 26359
= 26358 26360
imp 72 26361
all 26362
* 5 22537
+ 59 26249
= 26364 26365
ind 72
* 17 22506
= 26368 1
= 69 1
+ 59 0
+ 69 0
= 26372 26293
refl 26371
law 26374
subst 26373 0 26249 26263 26375
= 1 26372
add0 59
law 26378
subst 26377 26371 59 26379 26375
subst 26370 26371 26365 26376 26380
= 26368 70
refl 26364
law 26383
subst 26382 22537 1 22541 26384
subst 26369 59 26365 26381 26385
mp 26366 26367 26386
* 112 25482
= 26388 1
* 17 9
s 18
* 112 26391
= 26392 1
+ 68 17
* 112 18
+ 26395 112
= 26396 1
+ 71 17
+ 495 148
+ 26399 112
= 26400 1
+ 70 17
+ 69 26402
+ 148 112
+ 495 26404
+ 495 1
= 26405 26406
* 112 6
= 1 26408
mulS 17 1
law 26410
refl 26359
law 26412
subst 26409 26359 26402 26411 26413
refl 26403
law 26415
subst 26407 26402 26359 26414 26416
+ 26399 1
+ 495 26327
= 26418 26419
+ 1882 5
+ 26421 1
+ 1882 8
= 26422 26423
all 26424
spec 23 69 1867
spec 26425 70 26426
spec 26420 17 26427
subst 26401 26403 26360 26417 26428
= 26396 6807
refl 26394
law 26431
subst 26430 68 71 1867 26432
subst 26397 26398 26360 26429 26433
mulS 17 8
law 26435
subst 26393 26394 26360 26434 26436
= 26388 386
addS 5 1
law 26439
refl 26358
law 26441
subst 26438 25468 9 26440 26442
subst 26389 26390 26360 26437 26443
intro 26444
gen 26445
mp 26363 26387 26446
gen 26447
gen 26448
mp 75 26357 26449
intro 26450
= 26238 24053
imp 65 26452
all 26453
= 8206 48
ind 65
= 26249 1
* 0 5
= 1 26458
spec 49 1 1867
refl 48
law 26461
subst 26459 48 0 26460 26462
subst 26457 0 48 26463 26253
mp 26455 26456 26464
= 26282 1
= 26279 1
+ 64 5
* 6 17
= 1 26469
spec 62 1 1867
spec 61 5 26471
refl 24053
law 26473
subst 26470 24053 26468 26472 26474
= 26279 42
refl 26277
law 26477
subst 26476 59 64 1867 26478
subst 26467 26468 24053 26475 26479
subst 26466 26277 24053 26480 26285
intro 26481
gen 26482
mp 26454 26465 26483
gen 26484
mp 67 26451 26485
intro 26486
* 6 193
+ 26238 193
= 26488 26489
imp 61 26490
all 26491
+ 8206 0
= 24169 26493
ind 61
= 24173 1
+ 26249 0
= 1 26497
add0 8206
law 26499
refl 26493
law 26501
subst 26498 26493 8206 26500 26502
subst 24027 8206 26493 26503 26256
subst 26496 0 26493 26504 24177
mp 26494 26495 26505
* 168 6
= 26507 1
+ 22759 168
= 26509 1
+ 60 6
+ 69 5
+ 26512 168
= 26513 1
+ 60 5
s 26515
+ 26512 17
s 26517
= 26518 1
+ 26277 1
s 26520
+ 26279 5
s 26522
= 26523 1
+ 26277 193
+ 26279 6
= 26526 25470
refl 26525
law 26528
subst 26527 26277 26238 26288 26529
= 1 26526
addS 26277 1
law 26532
subst 26531 26525 26521 26533 26529
subst 26524 26525 26489 26530 26534
= 26518 193
+ 26512 1
+ 26293 5
= 26537 26538
+ 589 1
+ 26406 5
= 26540 26541
all 26542
spec 29 59 1867
spec 26543 1 26544
spec 26539 5 26545
refl 26516
law 26547
subst 26536 26515 26520 26546 26548
subst 26519 26521 26489 26535 26549
addS 60 5
law 26551
subst 26514 26516 26489 26550 26552
= 26509 25474
subst 26554 58 60 1867 24299
subst 26510 26511 26489 26553 26555
mulS 6 1
law 26557
subst 26508 24297 26489 26556 26558
intro 26559
gen 26560
mp 26492 26506 26561
gen 26562
mp 63 26487 26563
intro 26564
* 51 193
= 26566 193
imp 56 26567
all 26568
* 51 0
= 26570 0
ind 56
mul0 51
law 26573
mp 26571 26572 26574
* 51 6
= 26576 1
+ 55 51
+ 234 51
= 26579 1
+ 55 0
s 26581
+ 234 0
s 26583
= 26584 1
s 55
= 235 193
refl 26586
law 26588
subst 26587 55 1 1867 26589
= 26584 193
add0 55
law 26592
refl 26582
law 26594
subst 26591 26581 55 26593 26595
subst 26585 26586 193 26590 26596
addS 55 0
law 26598
subst 26580 26582 193 26597 26599
mulS 51 1
law 26601
subst 26577 26578 193 26600 26602
intro 26603
gen 26604
mp 26569 26575 26605
mp 57 26565 26606
intro 26607
= 20097 1
+ 8206 1
+ 26249 5
= 26611 1
= 26611 13
refl 26610
law 26614
subst 26613 8206 0 26253 26615
subst 26612 2 1 26224 26616
mulS 1 0
law 26618
subst 26609 26610 1 26617 26619
gen 26620
mp 54 26608 26621
intro 26622
* 0 193
= 26624 0
imp 49 26625
all 26626
= 5059 0
ind 49
mp 26628 26629 5075
* 0 6
= 26631 1
+ 48 0
+ 26458 0
= 26634 1
add0 48
law 26636
subst 26635 48 0 1867 26637
mulS 0 1
law 26639
subst 26632 26633 0 26638 26640
intro 26641
gen 26642
mp 26627 26630 26643
mp 50 26623 26644
intro 26645
= 113 25
imp 26647 18876
= 128 8
imp 26649 8449
all 26650
spec 40 17 1867
spec 26651 5 26652
spec 26648 1 26653
= 135 1
= 25530 1
spec 14 5 22533
subst 26656 13 8 26657 1867
subst 26655 42 8 26658 25566
mp 36 26654 26659
intro 26660
gen 26661
gen 26662
gen 26663
mp 47 26646 26664
intro 26665
+ 17 193
= 26667 25468
imp 26668 37
imp 38 26669
all 26670
= 22506 22537
imp 26672 104
ind 38
subst 26204 22537 1 22541 1867
subst 1405 22506 1 26675 25487
intro 26676
mp 26673 26674 26677
= 25525 9
inj 25 8
law 26680
+ 112 6
= 26682 1
subst 26683 25468 9 26440 1867
= 1 26682
addS 17 1
law 26686
refl 26667
law 26688
subst 26685 26667 25525 26687 26689
subst 25528 26667 9 26684 26690
mp 26679 26681 26691
mp 36 1867 26692
intro 26693
intro 26694
gen 26695
mp 26671 26678 26696
gen 26697
gen 26698
mp 41 26666 26699
intro 26700
+ 112 18
= 26702 1
+ 26316 5
= 26704 1
+ 20055 1
+ 17 112
+ 26707 1
= 26708 20744
spec 20004 17 20005
spec 26709 1 26710
= 26704 13
spec 6808 5 6809
refl 19
law 26714
subst 26712 18 20055 26713 26715
subst 26705 26706 31 26711 26716
= 1 26704
+ 26316 1
= 26719 20743
spec 20766 5 20767
spec 26720 1 26721
subst 26718 19 20 26722 26715
subst 26703 19 31 26717 26723
gen 26724
gen 26725
gen 26726
mp 35 26701 26727
intro 26728
+ 17 13
+ 135 17
= 1 26731
spec 20766 1 20767
spec 20003 5 26733
refl 26
law 26735
subst 26732 26 26730 26734 26736
= 26702 113
refl 20
law 26739
subst 26738 8 13 20291 26740
subst 26703 26730 26 26737 26741
subst 26705 20 26 26742 26722
gen 26743
gen 26744
gen 26745
mp 30 26729 26746
intro 26747
+ 18 193
+ 17 25468
= 26749 26750
imp 21 26751
all 26752
+ 8 0
+ 5 22537
= 26754 26755
ind 21
+ 18 0
= 26758 1
= 18 25
= 1 22506
refl 22537
law 26762
subst 26761 22537 1 22541 26763
refl 8
law 26765
subst 26760 1 22537 26764 26766
add0 8
law 26768
subst 26759 8 26755 26767 26769
mp 26756 26757 26770
+ 26316 6
= 26772 1
s 19
s 26704
= 26775 1
s 20
s 26702
= 26778 1
+ 17 9
+ 112 26391
= 26781 113
= 1 25482
subst 26783 25468 9 26440 25498
refl 26780
law 26785
subst 26782 9 25468 26784 26786
= 1 26781
addS 17 8
law 26789
subst 26788 26780 26777 26790 26786
subst 26779 26780 26750 26787 26791
= 26775 193
refl 26774
law 26794
subst 26793 19 20 1867 26795
subst 26776 26777 26750 26792 26796
addS 18 1
law 26798
subst 26773 26774 26750 26797 26799
intro 26800
gen 26801
mp 26753 26771 26802
gen 26803
gen 26804
mp 24 26748 26805
intro 26806
= 25468 22478
imp 14 26808
all 26809
= 22537 2
ind 14
+ 0 5
= 1 26813
refl 2
law 26815
subst 26814 2 1 26224 26816
subst 26202 1 2 26817 22541
mp 26811 26812 26818
= 26391 1
s 13
= 1 22481
spec 11 1 1867
spec 10 5 26823
subst 26822 22478 26821 26824 22553
= 26391 193
refl 9
law 26827
subst 26826 8 13 1867 26828
subst 26820 26821 22478 26825 26829
subst 25483 9 22478 26830 26440
intro 26831
gen 26832
mp 26810 26819 26833
gen 26834
mp 16 26807 26835
intro 26836
+ 6 193
s 25468
= 26838 26839
imp 10 26840
all 26841
+ 193 0
= 26843 22538
ind 10
+ 6 0
= 26846 1
subst 25419 1 22537 26764 25444
add0 193
law 26849
subst 26847 193 22538 26848 26850
mp 26844 26845 26851
+ 168 6
= 26853 1
s 7
s 22484
= 26856 1
s 9
s 26391
= 26859 193
refl 26858
law 26861
subst 26860 9 25468 26784 26862
= 26856 193
refl 26855
law 26865
subst 26864 7 9 1867 26866
subst 26857 26858 26839 26863 26867
addS 6 1
law 26869
subst 26854 26855 26839 26868 26870
intro 26871
gen 26872
mp 26842 26852 26873
gen 26874
mp 12 26837 26875
intro 26876
+ 0 193
= 26878 193
imp 3 26879
all 26880
= 25184 0
ind 3
mp 26882 26883 25186
+ 0 6
= 26885 1
s 2
s 26813
= 26888 193
refl 26887
law 26890
subst 26889 2 1 1867 26891
addS 0 1
law 26893
subst 26886 26887 193 26892 26894
intro 26895
gen 26896
mp 26881 26884 26897
mp 4 26877 26898"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n4 + n3) = n2) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n5)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 + ((n1 * n10) * n8)) = (n9 * n7)) → (((n6 + (n9 * n8)) = (n7 * n10)) → False)) → False))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((n4 + n3) = n2) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n5)))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n6)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n7)))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n8)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))))))) → (((n5 + ((n1 * n10) * n8)) = (n9 * n7)) ∧ ((n6 + (n9 * n8)) = (n7 * n10)))))))))))))))))))) :=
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
