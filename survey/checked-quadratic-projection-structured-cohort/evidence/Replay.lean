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
+ 0 0
= 1 1
s 0
+ 3 0
+ 0 3
= 4 5
v n1
v n0
+ 7 8
+ 8 7
= 9 10
all 11
all 12
v n3
+ 14 7
v n2
+ 16 8
+ 15 17
+ 17 15
= 18 19
all 20
all 21
all 22
all 23
v n9
v n7
* 25 26
v n8
v n6
* 28 29
+ 27 30
v n5
* 32 14
v n4
* 34 16
+ 33 35
* 36 7
* 34 14
* 32 16
+ 38 39
* 40 8
+ 37 41
+ 31 42
* 28 26
* 25 29
+ 44 45
* 40 7
* 36 8
+ 47 48
+ 46 49
+ 43 50
+ 50 43
= 51 52
all 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61
all 62
* 26 32
* 29 34
+ 64 65
* 14 7
* 16 8
+ 67 68
+ 66 69
* 29 32
* 26 34
+ 71 72
* 16 7
* 14 8
+ 74 75
+ 73 76
+ 70 77
+ 77 70
= 78 79
all 80
all 81
all 82
all 83
all 84
all 85
all 86
all 87
+ 14 8
+ 16 7
+ 89 90
+ 90 89
= 91 92
all 93
all 94
all 95
all 96
= 10 9
all 98
all 99
* 32 32
* 34 34
+ 101 102
* 76 7
* 69 8
+ 104 105
+ 103 106
* 34 32
* 32 34
+ 108 109
* 69 7
* 76 8
+ 111 112
+ 110 113
+ 107 114
+ 114 107
= 115 116
all 117
all 118
all 119
all 120
all 121
all 122
bot
imp 123 124
imp 100 125
imp 126 124
imp 127 124
imp 13 128
imp 129 124
imp 130 124
imp 24 131
imp 132 124
imp 133 124
imp 24 134
imp 135 124
imp 136 124
imp 100 137
imp 138 124
imp 139 124
imp 100 140
imp 141 124
imp 142 124
imp 13 143
imp 144 124
imp 145 124
imp 100 146
imp 147 124
imp 148 124
imp 97 149
imp 150 124
imp 151 124
imp 97 152
imp 153 124
imp 154 124
imp 88 155
imp 156 124
imp 157 124
imp 63 158
imp 159 124
imp 160 124
imp 24 161
imp 162 124
imp 163 124
imp 24 164
imp 165 124
imp 166 124
imp 2 167
imp 168 124
imp 169 124
imp 13 170
imp 171 124
imp 172 124
imp 2 173
imp 174 124
imp 175 124
imp 13 176
imp 177 124
imp 178 124
imp 2 179
imp 180 124
imp 181 124
imp 13 182
imp 183 124
imp 184 124
imp 6 185
imp 186 124
imp 187 124
imp 2 188
imp 189 124
imp 190 124
imp 2 191
imp 192 124
imp 193 124
imp 6 194
imp 195 124
imp 196 124
imp 2 197
imp 198 124
imp 199 124
imp 2 200
imp 201 124"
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
+ 0 0
= 69 69
s 0
+ 71 0
+ 0 71
= 72 73
v n3
+ 75 5
+ 76 25
+ 25 76
= 77 78
all 79
all 80
all 81
all 82
v n9
v n7
* 84 85
v n8
v n6
* 87 88
+ 86 89
v n5
* 91 75
v n4
* 93 17
+ 92 94
* 95 5
* 93 75
* 91 17
+ 97 98
* 99 1
+ 96 100
+ 90 101
* 87 85
* 84 88
+ 103 104
* 99 5
* 95 1
+ 106 107
+ 105 108
+ 102 109
+ 109 102
= 110 111
all 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
* 85 91
* 88 93
+ 123 124
* 75 5
+ 126 51
+ 125 127
* 88 91
* 85 93
+ 129 130
* 75 1
+ 50 132
+ 131 133
+ 128 134
+ 134 128
= 135 136
all 137
all 138
all 139
all 140
all 141
all 142
all 143
all 144
+ 75 1
+ 146 18
+ 18 146
= 147 148
all 149
all 150
all 151
all 152
= 13 8
all 154
all 155
* 91 91
* 93 93
+ 157 158
* 133 5
* 127 1
+ 160 161
+ 159 162
* 93 91
* 91 93
+ 164 165
* 127 5
* 133 1
+ 167 168
+ 166 169
+ 163 170
+ 170 163
= 171 172
all 173
all 174
all 175
all 176
all 177
all 178
bot
imp 179 180
imp 156 181
imp 182 180
imp 183 180
imp 16 184
imp 185 180
imp 186 180
imp 83 187
imp 188 180
imp 189 180
imp 83 190
imp 191 180
imp 192 180
imp 156 193
imp 194 180
imp 195 180
imp 156 196
imp 197 180
imp 198 180
imp 16 199
imp 200 180
imp 201 180
imp 156 202
imp 203 180
imp 204 180
imp 153 205
imp 206 180
imp 207 180
imp 153 208
imp 209 180
imp 210 180
imp 145 211
imp 212 180
imp 213 180
imp 122 214
imp 215 180
imp 216 180
imp 83 217
imp 218 180
imp 219 180
imp 83 220
imp 221 180
imp 222 180
imp 70 223
imp 224 180
imp 225 180
imp 16 226
imp 227 180
imp 228 180
imp 70 229
imp 230 180
imp 231 180
imp 16 232
imp 233 180
imp 234 180
imp 70 235
imp 236 180
imp 237 180
imp 16 238
imp 239 180
imp 240 180
imp 74 241
imp 242 180
imp 243 180
imp 70 244
imp 245 180
imp 246 180
imp 70 247
imp 248 180
imp 249 180
imp 74 250
imp 251 180
imp 252 180
imp 70 253
imp 254 180
hyp
mp 70 256 256
mp 74 256 256
mp 16 256 256
mp 83 256 256
mp 122 256 256
mp 145 256 256
mp 153 256 256
mp 156 256 256
mp 179 264 256
intro 265
mp 183 259 266
intro 267
mp 186 260 268
intro 269
mp 189 260 270
intro 271
mp 192 264 272
intro 273
mp 195 264 274
intro 275
mp 198 259 276
intro 277
mp 201 264 278
intro 279
mp 204 263 280
intro 281
mp 207 263 282
intro 283
mp 210 262 284
intro 285
mp 213 261 286
intro 287
mp 216 260 288
intro 289
mp 219 260 290
intro 291
mp 222 257 292
intro 293
mp 225 259 294
intro 295
mp 228 257 296
intro 297
mp 231 259 298
intro 299
mp 234 257 300
intro 301
mp 237 259 302
intro 303
mp 240 258 304
intro 305
mp 243 257 306
intro 307
mp 246 257 308
intro 309
mp 249 258 310
intro 311
mp 252 257 312
intro 313
mp 255 257 314
intro 315
intro 316
* 88 88
+ 318 157
* 75 17
* 93 5
+ 320 321
* 322 17
+ 94 126
* 324 5
+ 323 325
+ 319 326
* 91 88
+ 328 129
* 324 17
* 322 5
+ 330 331
+ 329 332
+ 327 333
= 334 1
* 1 17
* 1 336
* 1 75
* 1 338
* 5 17
* 1 340
* 5 75
* 1 342
* 5 340
* 5 342
+ 164 157
+ 164 346
+ 158 347
+ 345 348
+ 344 349
+ 343 350
+ 343 351
+ 341 352
+ 341 353
+ 339 354
+ 337 355
+ 333 327
= 1 357
= 357 1
+ 164 164
+ 345 360
+ 341 361
+ 341 362
+ 339 363
+ 158 157
+ 344 365
+ 343 366
+ 343 367
+ 337 368
+ 364 369
* 5 93
* 5 371
* 17 75
* 5 373
* 17 93
* 17 375
+ 328 328
+ 376 377
+ 374 378
+ 374 379
+ 372 380
* 5 375
* 17 373
+ 157 318
+ 383 384
+ 382 385
+ 382 386
+ 345 387
+ 381 388
= 389 1
+ 337 354
+ 339 391
+ 345 1
+ 372 393
+ 372 1
+ 345 395
= 394 396
* 17 91
* 17 398
+ 399 8
+ 399 1
+ 5 401
= 400 402
all 403
spec 34 339 256
spec 404 337 405
spec 397 354 406
+ 363 369
+ 339 408
+ 380 388
+ 372 410
= 411 395
= 410 1
+ 337 353
+ 341 414
+ 374 393
+ 374 1
+ 345 417
= 416 418
* 75 93
* 17 420
+ 421 8
+ 421 1
+ 5 423
= 422 424
all 425
spec 34 341 256
spec 426 337 427
spec 419 353 428
+ 362 369
+ 341 430
+ 379 388
+ 374 432
= 433 417
= 432 1
+ 337 352
+ 341 436
spec 419 352 428
+ 361 369
+ 341 439
+ 378 388
+ 374 441
= 442 417
= 441 1
+ 344 348
+ 343 445
+ 343 446
+ 337 447
+ 345 448
+ 328 318
+ 328 450
+ 157 451
+ 383 452
+ 382 453
+ 382 454
+ 345 455
+ 376 456
= 457 1
+ 345 447
+ 337 459
+ 376 455
+ 345 461
= 462 393
= 461 1
+ 345 446
+ 343 465
+ 376 454
+ 382 467
+ 382 1
= 468 469
= 467 1
+ 345 445
+ 343 472
+ 376 453
+ 382 474
= 475 469
+ 383 1
+ 376 477
+ 376 1
+ 383 479
= 478 480
* 75 91
* 75 482
+ 483 8
+ 483 1
+ 5 485
= 484 486
all 487
spec 34 345 256
spec 488 344 489
spec 481 348 490
refl 473
law 492
subst 476 472 350 491 493
+ 376 469
+ 382 479
= 495 496
spec 488 343 489
spec 497 445 498
subst 471 473 351 494 499
refl 466
law 501
subst 470 465 351 500 502
spec 497 446 498
subst 464 466 352 503 504
refl 460
law 506
subst 463 459 352 505 507
+ 376 393
+ 345 479
= 509 510
spec 488 337 489
spec 511 447 512
subst 458 460 436 508 513
+ 360 369
+ 345 515
+ 377 388
+ 376 517
= 518 479
= 517 1
+ 158 346
+ 344 521
+ 343 522
+ 343 523
+ 337 524
+ 164 525
+ 157 450
+ 383 527
+ 382 528
+ 382 529
+ 345 530
+ 328 531
= 532 1
+ 164 524
+ 337 534
+ 328 530
+ 345 536
= 537 393
= 536 1
+ 164 523
+ 343 540
+ 328 529
+ 382 542
= 543 469
= 542 1
+ 164 522
+ 343 546
+ 328 528
+ 382 548
= 549 469
= 548 1
+ 164 521
+ 344 552
+ 328 527
+ 383 554
= 555 477
+ 157 1
+ 328 557
+ 328 1
+ 157 559
= 558 560
* 88 85
+ 562 8
+ 562 1
+ 5 564
= 563 565
all 566
spec 34 164 256
spec 567 158 568
spec 561 346 569
refl 553
law 571
subst 556 552 348 570 572
+ 328 477
+ 383 559
= 574 575
spec 567 344 568
spec 576 521 577
subst 551 553 445 573 578
refl 547
law 580
subst 550 546 445 579 581
+ 328 469
+ 382 559
= 583 584
spec 567 343 568
spec 585 522 586
subst 545 547 446 582 587
refl 541
law 589
subst 544 540 446 588 590
spec 585 523 586
subst 539 541 447 591 592
refl 535
law 594
subst 538 534 447 593 595
+ 328 393
+ 345 559
= 597 598
spec 567 337 568
spec 599 524 600
subst 533 535 448 596 601
+ 164 369
+ 164 603
+ 328 388
+ 328 605
= 606 559
= 605 1
+ 164 368
+ 337 609
+ 328 387
+ 345 611
= 612 393
= 611 1
+ 164 367
+ 343 615
+ 328 386
+ 382 617
= 618 469
= 617 1
+ 164 366
+ 343 621
+ 328 385
+ 382 623
= 624 469
= 623 1
+ 164 365
+ 344 627
+ 328 384
+ 383 629
= 630 477
spec 561 157 569
refl 628
law 633
subst 631 627 521 632 634
spec 576 365 577
subst 626 628 522 635 636
refl 622
law 638
subst 625 621 522 637 639
spec 585 366 586
subst 620 622 523 640 641
refl 616
law 643
subst 619 615 523 642 644
spec 585 367 586
subst 614 616 524 645 646
refl 610
law 648
subst 613 609 524 647 649
spec 599 368 600
subst 608 610 525 650 651
refl 604
law 653
subst 607 603 525 652 654
+ 377 1
+ 328 559
= 656 657
+ 562 5
+ 659 1
= 660 563
all 661
spec 23 164 256
spec 662 164 663
spec 658 369 664
subst 520 604 526 655 665
subst 520 526 448 602 666
refl 516
law 668
subst 519 515 448 667 669
+ 378 1
+ 376 656
= 671 672
+ 483 5
+ 674 1
= 675 484
all 676
spec 23 345 256
spec 677 360 678
spec 673 369 679
subst 444 516 449 670 680
subst 444 449 436 514 681
refl 440
law 683
subst 443 439 436 682 684
+ 379 1
+ 374 671
= 686 687
+ 421 5
+ 689 1
= 690 422
all 691
spec 23 341 256
spec 692 361 693
spec 688 369 694
subst 435 440 437 685 695
subst 435 437 414 438 696
refl 431
law 698
subst 434 430 414 697 699
+ 380 1
+ 374 686
= 701 702
spec 692 362 693
spec 703 369 704
subst 413 431 415 700 705
subst 413 415 391 429 706
refl 409
law 708
subst 412 408 391 707 709
+ 381 1
+ 372 701
= 711 712
+ 399 5
+ 714 1
= 715 400
all 716
spec 23 339 256
spec 717 363 718
spec 713 369 719
subst 390 409 392 710 720
subst 390 392 356 407 721
+ 364 163
+ 381 327
= 724 711
= 327 1
+ 343 344
+ 343 727
+ 337 728
+ 365 729
+ 382 383
+ 382 731
+ 345 732
+ 384 733
= 734 1
+ 344 157
+ 343 736
+ 343 737
+ 337 738
+ 158 739
+ 383 318
+ 382 741
+ 382 742
+ 345 743
+ 157 744
= 745 1
+ 158 738
+ 337 747
+ 157 743
+ 345 749
= 750 393
= 749 1
+ 158 737
+ 343 753
+ 157 742
+ 382 755
= 756 469
= 755 1
+ 158 736
+ 343 759
+ 157 741
+ 382 761
= 762 469
+ 157 477
+ 383 557
= 764 765
+ 318 8
+ 318 1
+ 5 768
= 767 769
all 770
spec 34 158 256
spec 771 344 772
spec 766 157 773
refl 760
law 775
subst 763 759 366 774 776
+ 157 469
+ 382 557
= 778 779
spec 771 343 772
spec 780 736 781
subst 758 760 367 777 782
refl 754
law 784
subst 757 753 367 783 785
spec 780 737 781
subst 752 754 368 786 787
refl 748
law 789
subst 751 747 368 788 790
+ 157 393
+ 345 557
= 792 793
spec 771 337 772
spec 794 738 795
subst 746 748 369 791 796
+ 157 729
+ 158 798
+ 318 733
+ 157 800
= 801 557
= 800 1
+ 157 728
+ 337 804
+ 318 732
+ 345 806
= 807 393
= 806 1
+ 157 727
+ 343 810
+ 318 731
+ 382 812
= 813 469
= 812 1
+ 157 344
+ 343 816
+ 318 383
+ 382 818
= 819 469
+ 1 318
= 768 821
spec 15 157 256
spec 822 344 823
refl 817
law 825
subst 820 816 736 824 826
+ 318 469
+ 382 768
= 828 829
* 85 85
+ 831 8
+ 831 1
+ 5 833
= 832 834
all 835
spec 34 157 256
spec 836 343 837
spec 830 344 838
subst 815 817 737 827 839
refl 811
law 841
subst 814 810 737 840 842
spec 830 727 838
subst 809 811 738 843 844
refl 805
law 846
subst 808 804 738 845 847
+ 318 393
+ 345 768
= 849 850
spec 836 337 837
spec 851 728 852
subst 803 805 739 848 853
refl 799
law 855
subst 802 798 739 854 856
+ 384 1
+ 157 768
= 858 859
+ 318 5
+ 861 1
= 862 767
all 863
spec 23 158 256
spec 864 157 865
spec 860 729 866
subst 735 799 740 857 867
subst 735 740 369 797 868
+ 365 162
+ 384 326
= 871 858
= 326 1
+ 337 343
+ 727 874
+ 345 382
+ 731 876
= 877 1
+ 337 727
+ 343 879
+ 382 393
+ 345 469
= 881 882
* 17 482
+ 884 8
+ 884 1
+ 5 886
= 885 887
all 888
spec 34 343 256
spec 889 337 890
spec 883 727 891
+ 344 874
+ 343 893
+ 383 876
+ 382 895
= 896 469
= 895 1
+ 344 343
+ 337 899
+ 383 382
+ 345 901
= 902 393
+ 1 383
= 477 904
spec 15 344 256
spec 905 343 906
refl 900
law 908
subst 903 899 727 907 909
+ 383 393
+ 345 477
= 911 912
* 75 420
+ 914 8
+ 914 1
+ 5 916
= 915 917
all 918
spec 34 344 256
spec 919 337 920
spec 913 343 921
subst 898 900 879 910 922
refl 894
law 924
subst 897 893 879 923 925
+ 731 1
+ 382 477
= 927 928
+ 884 5
+ 930 1
= 931 885
all 932
spec 23 343 256
spec 933 344 934
spec 929 874 935
subst 878 894 880 926 936
subst 878 880 729 892 937
+ 727 161
+ 731 325
= 940 927
= 325 1
+ 336 342
* 943 1
+ 342 375
* 945 5
= 946 1
* 336 1
* 342 1
+ 948 949
* 342 5
* 375 5
+ 951 952
= 953 1
+ 337 949
+ 345 952
= 956 393
= 952 1
* 5 338
* 17 371
= 960 1
* 45 75
* 340 1
* 5 51
= 963 964
spec 67 1 256
spec 66 5 966
spec 965 75 967
* 40 75
* 50 93
* 1 93
= 970 971
= 51 336
spec 47 5 256
spec 973 1 974
refl 969
law 976
subst 972 40 45 975 977
= 1 970
* 126 1
* 75 40
= 980 981
all 982
spec 67 5 256
spec 983 1 984
spec 65 75 985
subst 979 969 959 986 977
subst 961 969 962 978 987
subst 961 962 343 968 988
* 5 132
* 17 321
= 991 51
* 93 1
= 993 971
spec 47 75 256
spec 994 1 995
refl 990
law 997
subst 992 132 338 996 998
* 375 1
* 17 993
= 1000 1001
spec 983 75 984
spec 1002 1 1003
subst 958 990 959 999 1004
subst 958 959 343 989 1005
refl 955
law 1007
subst 957 949 343 1006 1008
+ 1 952
= 953 1010
= 951 1
* 1 51
* 5 126
= 1014 40
= 132 338
spec 47 17 256
spec 1016 1 1017
refl 1013
law 1019
subst 1015 51 336 1018 1020
= 949 990
spec 66 17 966
spec 1022 1 1023
subst 1012 1013 337 1021 1024
refl 950
law 1026
subst 1011 948 337 1025 1027
subst 954 955 874 1009 1028
* 945 1
+ 949 1000
= 1030 1031
+ 375 5
* 1033 1
+ 1000 40
= 1034 1035
all 1036
spec 61 336 256
spec 1037 342 1038
spec 1032 1 1039
subst 947 950 874 1029 1040
= 325 45
= 324 1
+ 342 336
+ 375 1
+ 1 375
= 1045 1046
spec 15 342 256
spec 1047 336 1048
+ 342 51
+ 375 126
= 1051 1045
refl 1050
law 1053
subst 1052 51 336 1018 1054
+ 1 126
= 324 1056
spec 994 5 995
refl 127
law 1059
subst 1057 126 342 1058 1060
subst 1043 1050 1044 1055 1061
subst 1043 1044 943 1049 1062
refl 161
law 1064
subst 1042 127 943 1063 1065
subst 942 944 874 1041 1066
refl 939
law 1068
subst 941 161 874 1067 1069
+ 1 325
= 326 1071
= 323 1
+ 338 340
* 1074 5
+ 371 373
* 1076 17
= 1077 1
* 338 5
* 340 5
+ 1079 1080
* 371 17
* 373 17
+ 1082 1083
= 1084 1
+ 343 1080
+ 382 1083
= 1087 469
= 1083 1
* 5 50
* 17 320
= 1091 51
spec 1016 5 1017
refl 1090
law 1094
subst 1092 50 340 1093 1095
* 373 1
* 17 132
= 1097 1098
spec 983 17 984
spec 1099 5 1100
subst 1089 1090 344 1096 1101
refl 1086
law 1103
subst 1088 1080 344 1102 1104
+ 1 1083
= 1084 1106
= 1082 1
* 1 126
* 5 94
= 1110 40
refl 1109
law 1112
subst 1111 126 342 1058 1113
* 371 1
* 5 993
= 1115 1116
spec 66 75 966
spec 1117 5 1118
subst 1108 1109 343 1114 1119
refl 1081
law 1121
subst 1107 1079 343 1120 1122
subst 1085 1086 727 1105 1123
* 1076 1
+ 1115 1097
= 1125 1126
+ 398 5
* 1128 1
* 398 1
+ 1130 40
= 1129 1131
all 1132
spec 61 338 256
spec 1133 340 1134
spec 1127 5 1135
subst 1078 1081 727 1124 1136
= 323 336
= 322 1
+ 340 338
+ 373 1
+ 1 373
= 1141 1142
spec 15 340 256
spec 1143 338 1144
+ 340 132
+ 373 321
= 1147 1141
refl 1146
law 1149
subst 1148 132 338 996 1150
+ 1 321
= 322 1152
refl 133
law 1154
subst 1153 50 340 1093 1155
subst 1139 1146 1140 1151 1156
subst 1139 1140 1074 1145 1157
refl 160
law 1159
subst 1138 133 1074 1158 1160
subst 1073 1075 727 1137 1161
refl 162
law 1163
subst 1072 160 727 1162 1164
subst 873 939 875 1070 1165
subst 873 875 729 938 1166
refl 870
law 1168
subst 872 162 729 1167 1169
+ 1 326
= 327 1171
spec 822 158 823
refl 163
law 1174
subst 1172 159 365 1173 1175
subst 726 870 730 1170 1176
subst 726 730 369 869 1177
refl 723
law 1179
subst 725 163 369 1178 1180
+ 1 327
= 357 1182
= 333 1
+ 341 345
+ 341 1185
+ 339 1186
+ 360 1187
+ 374 376
+ 374 1189
+ 372 1190
+ 377 1191
= 1192 1
+ 345 164
+ 341 1194
+ 341 1195
+ 339 1196
+ 164 1197
+ 376 328
+ 374 1199
+ 374 1200
+ 372 1201
+ 328 1202
= 1203 1
+ 164 1196
+ 339 1205
+ 328 1201
+ 372 1207
= 1208 395
= 1207 1
+ 164 1195
+ 341 1211
+ 328 1200
+ 374 1213
= 1214 417
= 1213 1
+ 164 1194
+ 341 1217
+ 328 1199
+ 374 1219
= 1220 417
+ 328 479
+ 376 559
= 1222 1223
spec 567 345 568
spec 1224 164 1225
refl 1218
law 1227
subst 1221 1217 361 1226 1228
+ 328 417
+ 374 559
= 1230 1231
spec 567 341 568
spec 1232 1194 1233
subst 1216 1218 362 1229 1234
refl 1212
law 1236
subst 1215 1211 362 1235 1237
spec 1232 1195 1233
subst 1210 1212 363 1238 1239
refl 1206
law 1241
subst 1209 1205 363 1240 1242
+ 328 395
+ 372 559
= 1244 1245
spec 567 339 568
spec 1246 1196 1247
subst 1204 1206 364 1243 1248
+ 164 1187
+ 164 1250
+ 328 1191
+ 328 1252
= 1253 559
= 1252 1
+ 164 1186
+ 339 1256
+ 328 1190
+ 372 1258
= 1259 395
= 1258 1
+ 164 1185
+ 341 1262
+ 328 1189
+ 374 1264
= 1265 417
= 1264 1
+ 164 345
+ 341 1268
+ 328 376
+ 374 1270
= 1271 417
+ 1 328
= 559 1273
spec 15 164 256
spec 1274 345 1275
refl 1269
law 1277
subst 1272 1268 1194 1276 1278
spec 1232 345 1233
subst 1267 1269 1195 1279 1280
refl 1263
law 1282
subst 1266 1262 1195 1281 1283
spec 1232 1185 1233
subst 1261 1263 1196 1284 1285
refl 1257
law 1287
subst 1260 1256 1196 1286 1288
spec 1246 1186 1247
subst 1255 1257 1197 1289 1290
refl 1251
law 1292
subst 1254 1250 1197 1291 1293
spec 658 1187 664
subst 1193 1251 1198 1294 1295
subst 1193 1198 364 1249 1296
+ 360 169
+ 377 332
= 1299 656
= 332 1
+ 339 341
+ 1185 1302
+ 372 374
+ 1189 1304
= 1305 1
+ 339 1185
+ 341 1307
+ 374 395
+ 372 417
= 1309 1310
spec 426 339 427
spec 1311 1185 1312
+ 345 1302
+ 341 1314
+ 376 1304
+ 374 1316
= 1317 417
= 1316 1
+ 345 341
+ 339 1320
+ 376 374
+ 372 1322
= 1323 395
+ 1 376
= 479 1325
spec 15 345 256
spec 1326 341 1327
refl 1321
law 1329
subst 1324 1320 1185 1328 1330
+ 376 395
+ 372 479
= 1332 1333
spec 488 339 489
spec 1334 341 1335
subst 1319 1321 1307 1331 1336
refl 1315
law 1338
subst 1318 1314 1307 1337 1339
+ 1189 1
+ 374 479
= 1341 1342
spec 692 345 693
spec 1343 1302 1344
subst 1306 1315 1308 1340 1345
subst 1306 1308 1187 1313 1346
+ 1185 168
+ 1189 331
= 1349 1341
= 331 1
* 1074 1
* 1076 5
= 1353 1
* 338 1
+ 1355 963
* 371 5
* 373 5
+ 1357 1358
= 1359 1
+ 339 963
+ 372 1358
= 1362 395
= 1358 1
* 5 336
* 17 342
= 1366 1
* 45 17
spec 965 17 967
* 40 17
* 50 75
= 1371 338
refl 1370
law 1373
subst 1372 40 45 975 1374
= 1 1371
spec 65 17 985
subst 1376 1370 1365 1377 1374
subst 1367 1370 1368 1375 1378
subst 1367 1368 341 1369 1379
* 17 126
= 1381 51
refl 964
law 1383
subst 1382 51 336 1018 1384
spec 1099 1 1100
subst 1364 964 1365 1385 1386
subst 1364 1365 341 1380 1387
refl 1361
law 1389
subst 1363 963 341 1388 1390
+ 1 1358
= 1359 1392
= 1357 1
* 1 132
* 5 321
= 1396 40
refl 1395
law 1398
subst 1397 132 338 996 1399
spec 1117 1 1118
subst 1394 1395 339 1400 1401
refl 1356
law 1403
subst 1393 1355 339 1402 1404
subst 1360 1361 1302 1391 1405
spec 1127 1 1135
subst 1354 1356 1302 1406 1407
= 331 45
refl 168
law 1410
subst 1409 133 1074 1158 1411
subst 1351 1352 1302 1408 1412
refl 1348
law 1414
subst 1350 168 1302 1413 1415
+ 1 331
= 332 1417
= 330 1
* 943 5
* 945 17
= 1421 1
* 336 5
+ 1423 951
* 342 17
* 375 17
+ 1425 1426
= 1427 1
+ 341 951
+ 374 1426
= 1430 417
= 1426 1
* 17 94
= 1433 51
refl 1014
law 1435
subst 1434 126 342 1058 1436
spec 1002 5 1003
subst 1432 1014 345 1437 1438
refl 1429
law 1440
subst 1431 951 345 1439 1441
+ 1 1426
= 1427 1443
= 1425 1
* 1 50
* 5 320
= 1447 40
refl 1446
law 1449
subst 1448 50 340 1093 1450
spec 1022 5 1023
subst 1445 1446 341 1451 1452
refl 1424
law 1454
subst 1444 1423 341 1453 1455
subst 1428 1429 1185 1442 1456
spec 1032 5 1039
subst 1422 1424 1185 1457 1458
= 330 336
refl 167
law 1461
subst 1460 127 943 1063 1462
subst 1419 1420 1185 1459 1463
refl 169
law 1465
subst 1418 167 1185 1464 1466
subst 1301 1348 1303 1416 1467
subst 1301 1303 1187 1347 1468
refl 1298
law 1470
subst 1300 169 1187 1469 1471
+ 1 332
= 333 1473
= 329 559
* 88 1
* 1 88
= 1476 1477
spec 47 91 256
spec 1478 93 1479
refl 166
law 1481
subst 1475 165 164 1480 1482
refl 170
law 1484
subst 1474 166 360 1483 1485
subst 1184 1298 1188 1472 1486
subst 1184 1188 364 1297 1487
refl 172
law 1489
subst 1183 170 364 1488 1490
subst 359 723 370 1181 1491
subst 359 370 356 722 1492
subst 358 172 356 1493 1490
+ 369 364
+ 388 381
= 1496 1
+ 368 364
+ 337 1498
+ 387 381
+ 345 1500
= 1501 393
= 1500 1
+ 341 351
+ 341 1504
+ 339 1505
+ 343 1506
+ 376 452
+ 383 1508
+ 382 1509
+ 374 1510
+ 374 1511
+ 372 1512
+ 382 1513
= 1514 1
+ 343 1505
+ 339 1516
+ 382 1512
+ 372 1518
= 1519 395
= 1518 1
+ 343 1504
+ 341 1522
+ 382 1511
+ 374 1524
= 1525 417
+ 382 417
+ 374 469
= 1527 1528
spec 889 341 890
spec 1529 351 1530
refl 1523
law 1532
subst 1526 1522 353 1531 1533
spec 1529 1504 1530
subst 1521 1523 354 1534 1535
refl 1517
law 1537
subst 1520 1516 354 1536 1538
+ 382 395
+ 372 469
= 1540 1541
spec 889 339 890
spec 1542 1505 1543
subst 1515 1517 355 1539 1544
+ 367 364
+ 343 1546
+ 386 381
+ 382 1548
= 1549 469
= 1548 1
+ 341 350
+ 341 1552
+ 339 1553
+ 343 1554
+ 374 1509
+ 374 1556
+ 372 1557
+ 382 1558
= 1559 1
+ 343 1553
+ 339 1561
+ 382 1557
+ 372 1563
= 1564 395
= 1563 1
+ 343 1552
+ 341 1567
+ 382 1556
+ 374 1569
= 1570 417
spec 1529 350 1530
refl 1568
law 1573
subst 1571 1567 1504 1572 1574
spec 1529 1552 1530
subst 1566 1568 1505 1575 1576
refl 1562
law 1578
subst 1565 1561 1505 1577 1579
spec 1542 1553 1543
subst 1560 1562 1506 1580 1581
+ 366 364
+ 343 1583
+ 385 381
+ 382 1585
= 1586 469
= 1585 1
+ 341 349
+ 341 1589
+ 339 1590
+ 344 1591
+ 374 1508
+ 374 1593
+ 372 1594
+ 383 1595
= 1596 1
+ 344 1590
+ 339 1598
+ 383 1594
+ 372 1600
= 1601 395
= 1600 1
+ 344 1589
+ 341 1604
+ 383 1593
+ 374 1606
= 1607 417
+ 383 417
+ 374 477
= 1609 1610
spec 919 341 920
spec 1611 349 1612
refl 1605
law 1614
subst 1608 1604 1552 1613 1615
spec 1611 1589 1612
subst 1603 1605 1553 1616 1617
refl 1599
law 1619
subst 1602 1598 1553 1618 1620
+ 383 395
+ 372 477
= 1622 1623
spec 919 339 920
spec 1624 1590 1625
subst 1597 1599 1554 1621 1626
+ 365 364
+ 344 1628
+ 384 381
+ 383 1630
= 1631 477
= 1630 1
+ 345 347
+ 341 1634
+ 341 1635
+ 339 1636
+ 158 1637
+ 376 451
+ 374 1639
+ 374 1640
+ 372 1641
+ 157 1642
= 1643 1
+ 158 1636
+ 339 1645
+ 157 1641
+ 372 1647
= 1648 395
= 1647 1
+ 158 1635
+ 341 1651
+ 157 1640
+ 374 1653
= 1654 417
= 1653 1
+ 158 1634
+ 341 1657
+ 157 1639
+ 374 1659
= 1660 417
+ 157 479
+ 376 557
= 1662 1663
spec 771 345 772
spec 1664 347 1665
refl 1658
law 1667
subst 1661 1657 349 1666 1668
+ 157 417
+ 374 557
= 1670 1671
spec 771 341 772
spec 1672 1634 1673
subst 1656 1658 1589 1669 1674
refl 1652
law 1676
subst 1655 1651 1589 1675 1677
spec 1672 1635 1673
subst 1650 1652 1590 1678 1679
refl 1646
law 1681
subst 1649 1645 1590 1680 1682
+ 157 395
+ 372 557
= 1684 1685
spec 771 339 772
spec 1686 1636 1687
subst 1644 1646 1591 1683 1688
+ 157 364
+ 158 1690
+ 318 381
+ 157 1692
= 1693 557
= 1692 1
+ 157 363
+ 339 1696
+ 318 380
+ 372 1698
= 1699 395
= 1698 1
+ 157 362
+ 341 1702
+ 318 379
+ 374 1704
= 1705 417
= 1704 1
+ 157 361
+ 341 1708
+ 318 378
+ 374 1710
= 1711 417
= 1710 1
+ 157 360
+ 345 1714
+ 318 377
+ 376 1716
= 1717 479
= 1716 1
+ 157 164
+ 164 1720
+ 318 328
+ 328 1722
= 1723 559
spec 822 164 823
refl 1721
law 1726
subst 1724 1720 346 1725 1727
+ 318 559
+ 328 768
= 1729 1730
spec 836 164 837
spec 1731 164 1732
subst 1719 1721 347 1728 1733
refl 1715
law 1735
subst 1718 1714 347 1734 1736
+ 318 479
+ 376 768
= 1738 1739
spec 836 345 837
spec 1740 360 1741
subst 1713 1715 1634 1737 1742
refl 1709
law 1744
subst 1712 1708 1634 1743 1745
+ 318 417
+ 374 768
= 1747 1748
spec 836 341 837
spec 1749 361 1750
subst 1707 1709 1635 1746 1751
refl 1703
law 1753
subst 1706 1702 1635 1752 1754
spec 1749 362 1750
subst 1701 1703 1636 1755 1756
refl 1697
law 1758
subst 1700 1696 1636 1757 1759
+ 318 395
+ 372 768
= 1761 1762
spec 836 339 837
spec 1763 363 1764
subst 1695 1697 1637 1760 1765
refl 1691
law 1767
subst 1694 1690 1637 1766 1768
spec 860 364 866
subst 1633 1691 1638 1769 1770
subst 1633 1638 1591 1689 1771
refl 1629
law 1773
subst 1632 1628 1591 1772 1774
+ 385 1
+ 383 858
= 1776 1777
+ 914 5
+ 1779 1
= 1780 915
all 1781
spec 23 344 256
spec 1782 365 1783
spec 1778 364 1784
subst 1588 1629 1592 1775 1785
subst 1588 1592 1554 1627 1786
refl 1584
law 1788
subst 1587 1583 1554 1787 1789
+ 386 1
+ 382 1776
= 1791 1792
spec 933 366 934
spec 1793 364 1794
subst 1551 1584 1555 1790 1795
subst 1551 1555 1506 1582 1796
refl 1547
law 1798
subst 1550 1546 1506 1797 1799
+ 387 1
+ 382 1791
= 1801 1802
spec 933 367 934
spec 1803 364 1804
subst 1503 1547 1507 1800 1805
subst 1503 1507 355 1545 1806
refl 1499
law 1808
subst 1502 1498 355 1807 1809
+ 388 1
+ 345 1801
= 1811 1812
+ 376 5
+ 1814 1
+ 376 8
= 1815 1816
all 1817
spec 23 337 256
spec 1818 368 1819
spec 1813 364 1820
subst 1497 1499 356 1810 1821
+ 369 170
+ 388 333
= 1824 1811
refl 1823
law 1826
subst 1825 170 364 1488 1827
+ 1 333
= 334 1829
refl 171
law 1831
subst 1830 163 369 1178 1832
subst 335 1823 1495 1828 1833
subst 335 1495 356 1822 1834
subst 335 356 172 1494 1835
gen 1836
gen 1837
gen 1838
gen 1839
gen 1840
gen 1841
mp 179 317 1842
intro 1843
= 1 18
+ 1 17
= 25 1846
spec 15 5 256
spec 1847 1 1848
refl 8
law 1850
subst 1845 8 13 1849 1851
gen 1852
gen 1853
mp 156 1844 1854
intro 1855
gen 1849
gen 1857
mp 16 1856 1858
intro 1859
+ 93 17
+ 1861 76
= 1862 1
+ 17 75
+ 5 1864
+ 1 1865
+ 76 1861
= 1 1867
= 1867 1
+ 5 75
+ 1846 1870
+ 17 93
+ 1870 1872
= 1873 1
+ 17 1870
+ 1 1875
+ 75 1872
+ 5 1877
= 1878 8
+ 75 25
+ 17 146
= 1880 1881
+ 93 8
+ 93 1
+ 5 1884
= 1883 1885
all 1886
spec 34 17 256
spec 1887 5 1888
spec 1882 75 1889
refl 1876
law 1891
subst 1879 1875 1865 1890 1892
+ 1870 1
+ 5 146
= 1894 1895
spec 23 1 256
spec 22 17 1897
spec 1896 1870 1898
subst 1874 1876 1866 1893 1899
+ 1846 76
+ 1870 1861
= 1902 1894
+ 1 93
= 1884 1904
spec 15 75 256
spec 1905 5 1906
refl 1901
law 1908
subst 1903 76 1870 1907 1909
+ 1 1861
= 1867 1911
+ 1 75
= 146 1913
spec 15 17 256
spec 1914 1 1915
refl 78
law 1917
subst 1912 25 1846 1916 1918
subst 1869 1901 1871 1910 1919
subst 1869 1871 1866 1900 1920
subst 1868 78 1866 1921 1918
+ 1870 1846
+ 1872 1870
= 1924 1
+ 1 1864
+ 5 1926
+ 75 8
= 1928 1895
all 1929
spec 34 5 256
spec 1930 1 1931
spec 32 1864 1932
+ 75 1846
+ 5 1934
+ 93 1870
+ 17 1936
= 1937 25
= 1936 1
+ 75 17
+ 1 1940
+ 93 75
+ 5 1942
= 1943 8
spec 1905 17 1906
refl 1941
law 1946
subst 1944 1940 1864 1945 1947
+ 91 8
+ 91 1
+ 5 1950
= 1949 1951
all 1952
spec 34 75 256
spec 1953 1 1954
spec 1886 17 1955
subst 1939 1941 1926 1948 1956
refl 1935
law 1958
subst 1938 1934 1926 1957 1959
+ 1872 1
+ 17 1884
= 1961 1962
+ 76 1
= 1964 1928
all 1965
spec 23 5 256
spec 1966 75 1967
spec 1963 1846 1968
subst 1925 1935 1927 1960 1969
subst 1925 1927 1866 1933 1970
+ 1870 25
+ 1872 76
= 1973 1961
refl 1972
law 1975
subst 1974 25 1846 1916 1976
+ 1 76
= 1862 1978
refl 77
law 1980
subst 1979 76 1870 1907 1981
subst 1863 1972 1923 1977 1982
subst 1863 1923 1866 1971 1983
subst 1863 1866 78 1922 1984
gen 1985
gen 1986
gen 1987
gen 1988
mp 83 1860 1989
intro 1990
mp 83 1991 1989
intro 1992
mp 156 1993 1854
intro 1994
mp 156 1995 1854
intro 1996
mp 16 1997 1858
intro 1998
mp 156 1999 1854
intro 2000
+ 93 5
+ 2002 1940
= 2003 1
+ 1940 2002
= 1 2005
= 2005 1
+ 5 17
+ 2008 1913
+ 5 93
+ 1864 2010
= 2011 1
+ 17 1913
+ 5 2013
+ 75 2010
+ 17 2015
= 2016 25
spec 1887 1 1888
spec 1929 75 2018
refl 2014
law 2020
subst 2017 2013 1926 2019 2021
+ 1864 1
= 2023 1881
spec 1966 17 1967
spec 2024 1913 2025
subst 2012 2014 1927 2022 2026
subst 2012 1927 1866 1933 2027
+ 2008 146
+ 1864 2002
= 2030 2023
spec 1905 1 1906
refl 2029
law 2033
subst 2031 146 1913 2032 2034
+ 1 2002
= 2005 2036
spec 1914 5 1915
refl 148
law 2039
subst 2037 18 2008 2038 2040
subst 2007 2029 2009 2035 2041
subst 2007 2009 1866 2028 2042
subst 2006 148 1866 2043 2040
+ 1913 2008
+ 2010 1864
= 2046 1
+ 75 2008
+ 1 2048
+ 93 1864
+ 5 2050
= 2051 8
= 2050 1
+ 5 1940
+ 17 1942
= 2055 25
refl 2054
law 2057
subst 2056 1940 1864 1945 2058
+ 93 25
= 2060 1962
spec 1953 5 1954
spec 2061 17 2062
subst 2053 2054 1865 2059 2063
refl 2049
law 2065
subst 2052 2048 1865 2064 2066
+ 2010 1
= 2068 1885
spec 22 75 1897
spec 2069 2008 2070
subst 2047 2049 1866 2067 2071
+ 1913 18
+ 2010 1940
= 2074 2068
refl 2073
law 2076
subst 2075 18 2008 2038 2077
= 2003 1941
refl 147
law 2080
subst 2079 146 1913 2032 2081
subst 2004 2073 2045 2078 2082
subst 2004 2045 1866 2072 2083
subst 2004 1866 148 2044 2084
gen 2085
gen 2086
gen 2087
gen 2088
mp 153 2001 2089
intro 2090
mp 153 2091 2089
intro 2092
+ 89 123
+ 2094 324
* 85 88
* 87 91
+ 2096 2097
+ 2098 322
+ 2095 2099
= 2100 1
* 93 88
* 93 85
* 91 85
+ 328 2104
+ 2103 2105
+ 2102 2106
+ 342 2107
+ 340 2108
+ 338 2109
+ 336 2110
+ 2099 2095
= 1 2112
= 2112 1
+ 2103 328
+ 340 2115
+ 338 2116
+ 2102 2104
+ 342 2118
+ 336 2119
+ 2117 2120
* 91 87
+ 2122 562
+ 373 2123
+ 371 2124
* 88 87
+ 2104 2126
+ 375 2127
+ 342 2128
+ 2125 2129
= 2130 1
+ 336 2109
+ 338 2132
+ 342 1
+ 371 2134
+ 371 1
+ 342 2136
= 2135 2137
+ 398 8
+ 398 1
+ 5 2140
= 2139 2141
all 2142
spec 34 338 256
spec 2143 336 2144
spec 2138 2109 2145
+ 2116 2120
+ 338 2147
+ 2124 2129
+ 371 2149
= 2150 2136
= 2149 1
+ 336 2108
+ 340 2153
+ 373 2134
+ 342 1141
= 2155 2156
+ 420 8
+ 420 1
+ 5 2159
= 2158 2160
all 2161
spec 34 340 256
spec 2162 336 2163
spec 2157 2108 2164
+ 2115 2120
+ 340 2166
+ 2123 2129
+ 373 2168
= 2169 1141
= 2168 1
+ 2102 2105
+ 342 2172
+ 336 2173
+ 2103 2174
+ 562 2126
+ 2104 2176
+ 375 2177
+ 342 2178
+ 2122 2179
= 2180 1
+ 2103 2173
+ 336 2182
+ 2122 2178
+ 342 2184
= 2185 2134
= 2184 1
+ 2103 2172
+ 342 2188
+ 2122 2177
+ 375 2190
= 2191 1045
+ 2104 1
+ 2122 2193
+ 2122 1
+ 2104 2195
= 2194 2196
* 88 84
+ 2198 8
+ 2198 1
+ 5 2200
= 2199 2201
all 2202
spec 34 2103 256
spec 2203 2102 2204
spec 2197 2105 2205
refl 2189
law 2207
subst 2192 2188 2107 2206 2208
+ 2122 1045
+ 375 2195
= 2210 2211
spec 2203 342 2204
spec 2212 2172 2213
subst 2187 2189 2108 2209 2214
refl 2183
law 2216
subst 2186 2182 2108 2215 2217
+ 2122 2134
+ 342 2195
= 2219 2220
spec 2203 336 2204
spec 2221 2173 2222
subst 2181 2183 2153 2218 2223
+ 328 2120
+ 2103 2225
+ 562 2129
+ 2122 2227
= 2228 2195
= 2227 1
+ 328 2119
+ 336 2231
+ 562 2128
+ 342 2233
= 2234 2134
= 2233 1
+ 328 2118
+ 342 2237
+ 562 2127
+ 375 2239
= 2240 1045
+ 562 2193
+ 2104 564
= 2242 2243
* 85 87
+ 2245 8
+ 2245 1
+ 5 2247
= 2246 2248
all 2249
spec 34 328 256
spec 2250 2102 2251
spec 2244 2104 2252
refl 2238
law 2254
subst 2241 2237 2172 2253 2255
+ 562 1045
+ 375 564
= 2257 2258
spec 2250 342 2251
spec 2259 2118 2260
subst 2236 2238 2173 2256 2261
refl 2232
law 2263
subst 2235 2231 2173 2262 2264
+ 562 2134
+ 342 564
= 2266 2267
spec 2250 336 2251
spec 2268 2119 2269
subst 2230 2232 2174 2265 2270
refl 2226
law 2272
subst 2229 2225 2174 2271 2273
+ 2123 1
+ 2122 564
= 2275 2276
+ 2198 5
+ 2278 1
= 2279 2199
all 2280
spec 23 2103 256
spec 2281 328 2282
spec 2277 2120 2283
subst 2171 2226 2175 2274 2284
subst 2171 2175 2153 2224 2285
refl 2167
law 2287
subst 2170 2166 2153 2286 2288
+ 2124 1
+ 373 2275
= 2290 2291
+ 420 5
+ 2293 1
= 2294 2158
all 2295
spec 23 340 256
spec 2296 2115 2297
spec 2292 2120 2298
subst 2152 2167 2154 2289 2299
subst 2152 2154 2132 2165 2300
refl 2148
law 2302
subst 2151 2147 2132 2301 2303
+ 2125 1
+ 371 2290
= 2305 2306
+ 1128 1
= 2308 2139
all 2309
spec 23 338 256
spec 2310 2116 2311
spec 2307 2120 2312
subst 2131 2148 2133 2304 2313
subst 2131 2133 2111 2146 2314
+ 2117 128
+ 2125 2095
= 2317 2305
= 2095 1
+ 2118 943
+ 2127 945
= 2321 1
+ 342 2104
+ 336 2323
+ 2102 2324
+ 375 2126
+ 342 2326
+ 2104 2327
= 2328 1
+ 2102 2323
+ 336 2330
+ 2104 2326
+ 342 2332
= 2333 2134
+ 2104 1045
+ 375 2193
= 2335 2336
+ 2126 8
+ 2126 1
+ 5 2339
= 2338 2340
all 2341
spec 34 2102 256
spec 2342 342 2343
spec 2337 2104 2344
refl 2331
law 2346
subst 2334 2330 2119 2345 2347
+ 2104 2134
+ 342 2193
= 2349 2350
spec 2342 336 2343
spec 2351 2323 2352
subst 2329 2331 2120 2348 2353
+ 2104 943
+ 2102 2355
+ 2126 945
+ 2104 2357
= 2358 2193
= 2357 1
+ 2104 342
+ 336 2361
+ 2126 375
+ 342 2363
= 2364 2134
+ 1 2126
= 2339 2366
spec 15 2104 256
spec 2367 342 2368
refl 2362
law 2370
subst 2365 2361 2323 2369 2371
+ 2126 2134
+ 342 2339
= 2373 2374
* 85 84
+ 2376 8
+ 2376 1
+ 5 2378
= 2377 2379
all 2380
spec 34 2104 256
spec 2381 336 2382
spec 2375 342 2383
subst 2360 2362 2324 2372 2384
refl 2356
law 2386
subst 2359 2355 2324 2385 2387
+ 2127 1
+ 2104 2339
= 2389 2390
+ 2126 5
+ 2392 1
= 2393 2338
all 2394
spec 23 2102 256
spec 2395 2104 2396
spec 2391 943 2397
subst 2322 2356 2325 2388 2398
subst 2322 2325 2120 2354 2399
+ 2118 127
+ 2127 324
= 2402 2389
refl 2401
law 2404
subst 2403 127 943 1063 2405
+ 1 324
= 2095 2407
= 2094 1
+ 2104 2102
spec 2367 2102 2368
+ 2104 124
+ 2126 123
= 2413 2339
* 85 1
* 1 85
= 2415 2416
spec 47 88 256
spec 2417 93 2418
refl 2412
law 2420
subst 2414 124 2102 2419 2421
+ 1 123
= 2094 2423
* 87 1
* 1 87
= 2425 2426
spec 47 85 256
spec 2427 91 2428
refl 125
law 2430
subst 2424 123 2104 2429 2431
subst 2409 2412 2410 2422 2432
subst 2409 2410 2118 2411 2433
refl 128
law 2435
subst 2408 125 2118 2434 2436
subst 2319 2401 2320 2406 2437
subst 2319 2320 2120 2400 2438
refl 2316
law 2440
subst 2318 128 2120 2439 2441
+ 1 2095
= 2112 2443
= 2099 1
+ 2115 1074
+ 2123 1076
= 2447 1
+ 340 328
+ 338 2449
+ 2103 2450
+ 373 562
+ 371 2452
+ 2122 2453
= 2454 1
+ 2103 2449
+ 338 2456
+ 2122 2452
+ 371 2458
= 2459 2136
+ 2122 1141
+ 373 2195
= 2461 2462
spec 2203 340 2204
spec 2463 328 2464
refl 2457
law 2466
subst 2460 2456 2116 2465 2467
+ 2122 2136
+ 371 2195
= 2469 2470
spec 2203 338 2204
spec 2471 2449 2472
subst 2455 2457 2117 2468 2473
+ 328 1074
+ 2103 2475
+ 562 1076
+ 2122 2477
= 2478 2195
= 2477 1
+ 328 340
+ 338 2481
+ 562 373
+ 371 2483
= 2484 2136
+ 1 562
= 564 2486
spec 15 328 256
spec 2487 340 2488
refl 2482
law 2490
subst 2485 2481 2449 2489 2491
+ 562 2136
+ 371 564
= 2493 2494
spec 2250 338 2251
spec 2495 340 2496
subst 2480 2482 2450 2492 2497
refl 2476
law 2499
subst 2479 2475 2450 2498 2500
spec 2277 1074 2283
subst 2448 2476 2451 2501 2502
subst 2448 2451 2117 2474 2503
+ 2115 133
+ 2123 322
= 2506 2275
refl 2505
law 2508
subst 2507 133 1074 1158 2509
+ 1 322
= 2099 2511
= 2098 1
+ 328 2103
spec 2487 2103 2488
+ 328 130
+ 562 2097
= 2517 564
spec 2427 93 2428
refl 2516
law 2520
subst 2518 130 2103 2519 2521
+ 1 2097
= 2098 2523
spec 2417 91 2418
refl 131
law 2526
subst 2524 129 328 2525 2527
subst 2513 2516 2514 2522 2528
subst 2513 2514 2115 2515 2529
refl 134
law 2531
subst 2512 131 2115 2530 2532
subst 2445 2505 2446 2510 2533
subst 2445 2446 2117 2504 2534
refl 136
law 2536
subst 2444 134 2117 2535 2537
subst 2114 2316 2121 2442 2538
subst 2114 2121 2111 2315 2539
subst 2113 136 2111 2540 2537
+ 2120 2117
+ 2129 2125
= 2543 1
+ 2119 2117
+ 336 2545
+ 2128 2125
+ 342 2547
= 2548 2134
= 2547 1
+ 340 2107
+ 338 2551
+ 342 2552
+ 2122 2176
+ 2104 2554
+ 373 2555
+ 371 2556
+ 375 2557
= 2558 1
+ 342 2551
+ 338 2560
+ 375 2556
+ 371 2562
= 2563 2136
+ 375 1141
+ 373 1045
= 2565 2566
+ 482 8
+ 482 1
+ 5 2569
= 2568 2570
all 2571
spec 34 342 256
spec 2572 340 2573
spec 2567 2107 2574
refl 2561
law 2576
subst 2564 2560 2109 2575 2577
+ 375 2136
+ 371 1045
= 2579 2580
spec 2572 338 2573
spec 2581 2551 2582
subst 2559 2561 2110 2578 2583
+ 2118 2117
+ 342 2585
+ 2127 2125
+ 375 2587
= 2588 1045
= 2587 1
+ 340 2106
+ 338 2591
+ 2102 2592
+ 373 2554
+ 371 2594
+ 2104 2595
= 2596 1
+ 2102 2591
+ 338 2598
+ 2104 2594
+ 371 2600
= 2601 2136
+ 2104 1141
+ 373 2193
= 2603 2604
spec 2342 340 2343
spec 2605 2106 2606
refl 2599
law 2608
subst 2602 2598 2551 2607 2609
+ 2104 2136
+ 371 2193
= 2611 2612
spec 2342 338 2343
spec 2613 2591 2614
subst 2597 2599 2552 2610 2615
+ 2104 2117
+ 2102 2617
+ 2126 2125
+ 2104 2619
= 2620 2193
= 2619 1
+ 2104 2116
+ 338 2623
+ 2126 2124
+ 371 2625
= 2626 2136
= 2625 1
+ 2104 2115
+ 340 2629
+ 2126 2123
+ 373 2631
= 2632 1141
= 2631 1
+ 2104 328
+ 2103 2635
+ 2126 562
+ 2122 2637
= 2638 2195
spec 2367 328 2368
refl 2636
law 2641
subst 2639 2635 2105 2640 2642
+ 2126 2195
+ 2122 2339
= 2644 2645
spec 2381 2103 2382
spec 2646 328 2647
subst 2634 2636 2106 2643 2648
refl 2630
law 2650
subst 2633 2629 2106 2649 2651
+ 2126 1141
+ 373 2339
= 2653 2654
spec 2381 340 2382
spec 2655 2115 2656
subst 2628 2630 2591 2652 2657
refl 2624
law 2659
subst 2627 2623 2591 2658 2660
+ 2126 2136
+ 371 2339
= 2662 2663
spec 2381 338 2382
spec 2664 2116 2665
subst 2622 2624 2592 2661 2666
refl 2618
law 2668
subst 2621 2617 2592 2667 2669
spec 2391 2117 2397
subst 2590 2618 2593 2670 2671
subst 2590 2593 2552 2616 2672
refl 2586
law 2674
subst 2589 2585 2552 2673 2675
+ 2128 1
+ 375 2389
= 2677 2678
+ 482 5
+ 2680 1
= 2681 2568
all 2682
spec 23 342 256
spec 2683 2118 2684
spec 2679 2117 2685
subst 2550 2586 2553 2676 2686
subst 2550 2553 2110 2584 2687
refl 2546
law 2689
subst 2549 2545 2110 2688 2690
+ 2129 1
+ 342 2677
= 2692 2693
+ 1033 1
+ 375 8
= 2695 2696
all 2697
spec 23 336 256
spec 2698 2119 2699
spec 2694 2117 2700
subst 2544 2546 2111 2691 2701
+ 2120 134
+ 2129 2099
= 2704 2692
refl 2703
law 2706
subst 2705 134 2117 2535 2707
+ 1 2099
= 2100 2709
refl 135
law 2711
subst 2710 128 2120 2439 2712
subst 2101 2703 2542 2708 2713
subst 2101 2542 2111 2702 2714
subst 2101 2111 136 2541 2715
gen 2716
gen 2717
gen 2718
gen 2719
gen 2720
gen 2721
gen 2722
gen 2723
mp 145 2093 2724
intro 2725
v n10
* 2727 87
+ 2728 86
+ 124 92
* 2730 17
* 88 75
+ 165 2732
* 2733 5
+ 2731 2734
+ 2729 2735
* 84 87
* 2727 85
+ 2737 2738
* 2733 17
* 2730 5
+ 2740 2741
+ 2739 2742
+ 2736 2743
= 2744 1
* 1 375
* 1 398
* 1 420
* 1 482
* 5 398
* 5 420
* 5 482
+ 2245 2376
+ 2198 2753
+ 2126 2754
+ 2752 2755
+ 2751 2756
+ 2750 2757
+ 382 2758
+ 2749 2759
+ 2748 2760
+ 2747 2761
+ 2746 2762
+ 2743 2736
= 1 2764
= 2764 1
+ 2198 2245
+ 2751 2767
+ 2750 2768
+ 2749 2769
+ 2746 2770
+ 2126 2376
+ 2752 2772
+ 382 2773
+ 2748 2774
+ 2747 2775
+ 2771 2776
* 5 2102
* 75 88
* 17 2779
* 17 164
* 85 2727
* 87 84
+ 2782 2783
+ 2781 2784
+ 2780 2785
+ 2778 2786
+ 2752 2787
* 5 2779
* 5 164
* 17 2102
* 87 2727
+ 2376 2792
+ 2791 2793
+ 884 2794
+ 2790 2795
+ 2789 2796
+ 2788 2797
= 2798 1
+ 2770 2776
+ 2746 2800
+ 2787 2797
+ 2752 2802
+ 2752 1
= 2803 2804
= 2802 1
+ 2748 2759
+ 2747 2807
+ 2749 2808
+ 2783 2792
+ 2782 2810
+ 2376 2811
+ 2791 2812
+ 2781 2813
+ 2780 2814
+ 884 2815
+ 2790 2816
+ 2789 2817
+ 2778 2818
= 2819 1
+ 2749 2807
+ 2747 2821
+ 2778 2817
+ 2789 2823
+ 2789 1
= 2824 2825
+ 2790 1
+ 2778 2827
+ 2778 1
+ 2790 2829
= 2828 2830
* 17 2104
+ 2832 8
+ 2832 1
+ 5 2834
= 2833 2835
all 2836
spec 34 2749 256
spec 2837 2748 2838
spec 2831 2759 2839
refl 2822
law 2841
subst 2826 2821 2761 2840 2842
+ 2778 2825
+ 2789 2829
= 2844 2845
spec 2837 2747 2838
spec 2846 2807 2847
subst 2820 2822 2762 2843 2848
+ 2769 2776
+ 2749 2850
+ 2786 2797
+ 2778 2852
= 2853 2829
= 2852 1
+ 382 2757
+ 2748 2856
+ 2747 2857
+ 2750 2858
+ 884 2814
+ 2790 2860
+ 2789 2861
+ 2780 2862
= 2863 1
+ 2750 2857
+ 2747 2865
+ 2780 2861
+ 2789 2867
= 2868 2825
= 2867 1
+ 2750 2856
+ 2748 2871
+ 2780 2860
+ 2790 2873
= 2874 2827
+ 2780 886
+ 2780 1
+ 884 2877
= 2876 2878
* 75 2103
+ 2880 8
+ 2880 1
+ 5 2882
= 2881 2883
all 2884
spec 34 2750 256
spec 2885 382 2886
spec 2879 2757 2887
refl 2872
law 2889
subst 2875 2871 2759 2888 2890
+ 2780 2827
+ 2790 2877
= 2892 2893
spec 2885 2748 2886
spec 2894 2856 2895
subst 2870 2872 2807 2891 2896
refl 2866
law 2898
subst 2869 2865 2807 2897 2899
+ 2780 2825
+ 2789 2877
= 2901 2902
spec 2885 2747 2886
spec 2903 2857 2904
subst 2864 2866 2808 2900 2905
+ 2768 2776
+ 2750 2907
+ 2785 2797
+ 2780 2909
= 2910 2877
= 2909 1
+ 382 2756
+ 2748 2913
+ 2747 2914
+ 2751 2915
+ 884 2813
+ 2790 2917
+ 2789 2918
+ 2781 2919
= 2920 1
+ 2751 2914
+ 2747 2922
+ 2781 2918
+ 2789 2924
= 2925 2825
= 2924 1
+ 2751 2913
+ 2748 2928
+ 2781 2917
+ 2790 2930
= 2931 2827
+ 2781 886
+ 2781 1
+ 884 2934
= 2933 2935
* 75 328
+ 2937 8
+ 2937 1
+ 5 2939
= 2938 2940
all 2941
spec 34 2751 256
spec 2942 382 2943
spec 2936 2756 2944
refl 2929
law 2946
subst 2932 2928 2856 2945 2947
+ 2781 2827
+ 2790 2934
= 2949 2950
spec 2942 2748 2943
spec 2951 2913 2952
subst 2927 2929 2857 2948 2953
refl 2923
law 2955
subst 2926 2922 2857 2954 2956
+ 2781 2825
+ 2789 2934
= 2958 2959
spec 2942 2747 2943
spec 2960 2914 2961
subst 2921 2923 2858 2957 2962
+ 2767 2776
+ 2751 2964
+ 2784 2797
+ 2781 2966
= 2967 2934
= 2966 1
+ 2126 2753
+ 2752 2970
+ 382 2971
+ 2748 2972
+ 2747 2973
+ 2198 2974
+ 2376 2810
+ 2791 2976
+ 884 2977
+ 2790 2978
+ 2789 2979
+ 2782 2980
= 2981 1
+ 2198 2973
+ 2747 2983
+ 2782 2979
+ 2789 2985
= 2986 2825
= 2985 1
+ 2198 2972
+ 2748 2989
+ 2782 2978
+ 2790 2991
= 2992 2827
= 2991 1
+ 2198 2971
+ 382 2995
+ 2782 2977
+ 884 2997
= 2998 886
= 2997 1
+ 2198 2970
+ 2752 3001
+ 2782 2976
+ 2791 3003
+ 2791 1
= 3004 3005
+ 2782 2378
+ 2782 1
+ 2376 3008
= 3007 3009
v n11
* 87 3011
+ 3012 8
+ 3012 1
+ 5 3014
= 3013 3015
all 3016
spec 34 2198 256
spec 3017 2126 3018
spec 3010 2753 3019
refl 3002
law 3021
subst 3006 3001 2755 3020 3022
+ 2782 3005
+ 2791 3008
= 3024 3025
spec 3017 2752 3018
spec 3026 2970 3027
subst 3000 3002 2756 3023 3028
refl 2996
law 3030
subst 2999 2995 2756 3029 3031
+ 2782 886
+ 884 3008
= 3033 3034
spec 3017 382 3018
spec 3035 2971 3036
subst 2994 2996 2913 3032 3037
refl 2990
law 3039
subst 2993 2989 2913 3038 3040
+ 2782 2827
+ 2790 3008
= 3042 3043
spec 3017 2748 3018
spec 3044 2972 3045
subst 2988 2990 2914 3041 3046
refl 2984
law 3048
subst 2987 2983 2914 3047 3049
+ 2782 2825
+ 2789 3008
= 3051 3052
spec 3017 2747 3018
spec 3053 2973 3054
subst 2982 2984 2915 3050 3055
+ 2245 2776
+ 2198 3057
+ 2783 2797
+ 2782 3059
= 3060 3008
= 3059 1
+ 2245 2775
+ 2747 3063
+ 2783 2796
+ 2789 3065
= 3066 2825
= 3065 1
+ 2245 2774
+ 2748 3069
+ 2783 2795
+ 2790 3071
= 3072 2827
= 3071 1
+ 2245 2773
+ 382 3075
+ 2783 2794
+ 884 3077
= 3078 886
= 3077 1
+ 2245 2772
+ 2752 3081
+ 2783 2793
+ 2791 3083
= 3084 3005
+ 2783 2378
+ 2783 1
+ 2376 3087
= 3086 3088
* 84 2727
+ 3090 8
+ 3090 1
+ 5 3092
= 3091 3093
all 3094
spec 34 2245 256
spec 3095 2126 3096
spec 3089 2376 3097
refl 3082
law 3099
subst 3085 3081 2970 3098 3100
+ 2783 3005
+ 2791 3087
= 3102 3103
spec 3095 2752 3096
spec 3104 2772 3105
subst 3080 3082 2971 3101 3106
refl 3076
law 3108
subst 3079 3075 2971 3107 3109
+ 2783 886
+ 884 3087
= 3111 3112
spec 3095 382 3096
spec 3113 2773 3114
subst 3074 3076 2972 3110 3115
refl 3070
law 3117
subst 3073 3069 2972 3116 3118
+ 2783 2827
+ 2790 3087
= 3120 3121
spec 3095 2748 3096
spec 3122 2774 3123
subst 3068 3070 2973 3119 3124
refl 3064
law 3126
subst 3067 3063 2973 3125 3127
+ 2783 2825
+ 2789 3087
= 3129 3130
spec 3095 2747 3096
spec 3131 2775 3132
subst 3062 3064 2974 3128 3133
refl 3058
law 3135
subst 3061 3057 2974 3134 3136
+ 2784 1
+ 2782 3087
= 3138 3139
+ 3012 5
+ 3141 1
= 3142 3013
all 3143
spec 23 2198 256
spec 3144 2245 3145
spec 3140 2776 3146
subst 2969 3058 2975 3137 3147
subst 2969 2975 2915 3056 3148
refl 2965
law 3150
subst 2968 2964 2915 3149 3151
+ 2785 1
+ 2781 3138
= 3153 3154
+ 2937 5
+ 3156 1
= 3157 2938
all 3158
spec 23 2751 256
spec 3159 2767 3160
spec 3155 2776 3161
subst 2912 2965 2916 3152 3162
subst 2912 2916 2858 2963 3163
refl 2908
law 3165
subst 2911 2907 2858 3164 3166
+ 2786 1
+ 2780 3153
= 3168 3169
+ 2880 5
+ 3171 1
= 3172 2881
all 3173
spec 23 2750 256
spec 3174 2768 3175
spec 3170 2776 3176
subst 2855 2908 2859 3167 3177
subst 2855 2859 2808 2906 3178
refl 2851
law 3180
subst 2854 2850 2808 3179 3181
+ 2787 1
+ 2778 3168
= 3183 3184
+ 2832 5
+ 3186 1
= 3187 2833
all 3188
spec 23 2749 256
spec 3189 2769 3190
spec 3185 2776 3191
subst 2806 2851 2809 3182 3192
subst 2806 2809 2762 2849 3193
refl 2801
law 3195
subst 2805 2800 2762 3194 3196
+ 2788 1
+ 2752 3183
= 3198 3199
+ 2791 5
+ 3201 1
+ 2791 8
= 3202 3203
all 3204
spec 23 2746 256
spec 3205 2770 3206
spec 3200 2776 3207
subst 2799 2801 2763 3197 3208
+ 2771 102
+ 2788 2736
= 3211 3198
= 2736 1
+ 382 2752
+ 2748 3214
+ 2747 3215
+ 2772 3216
+ 884 2791
+ 2790 3218
+ 2789 3219
+ 2793 3220
= 3221 1
+ 2752 2376
+ 382 3223
+ 2748 3224
+ 2747 3225
+ 2126 3226
+ 2791 2792
+ 884 3228
+ 2790 3229
+ 2789 3230
+ 2376 3231
= 3232 1
+ 2126 3225
+ 2747 3234
+ 2376 3230
+ 2789 3236
= 3237 2825
= 3236 1
+ 2126 3224
+ 2748 3240
+ 2376 3229
+ 2790 3242
= 3243 2827
= 3242 1
+ 2126 3223
+ 382 3246
+ 2376 3228
+ 884 3248
= 3249 886
+ 2376 3005
+ 2791 2378
= 3251 3252
+ 2792 8
+ 2792 1
+ 5 3255
= 3254 3256
all 3257
spec 34 2126 256
spec 3258 2752 3259
spec 3253 2376 3260
refl 3247
law 3262
subst 3250 3246 2773 3261 3263
+ 2376 886
+ 884 2378
= 3265 3266
spec 3258 382 3259
spec 3267 3223 3268
subst 3245 3247 2774 3264 3269
refl 3241
law 3271
subst 3244 3240 2774 3270 3272
+ 2376 2827
+ 2790 2378
= 3274 3275
spec 3258 2748 3259
spec 3276 3224 3277
subst 3239 3241 2775 3273 3278
refl 3235
law 3280
subst 3238 3234 2775 3279 3281
+ 2376 2825
+ 2789 2378
= 3283 3284
spec 3258 2747 3259
spec 3285 3225 3286
subst 3233 3235 2776 3282 3287
+ 2376 3216
+ 2126 3289
+ 2792 3220
+ 2376 3291
= 3292 2378
= 3291 1
+ 2376 3215
+ 2747 3295
+ 2792 3219
+ 2789 3297
= 3298 2825
= 3297 1
+ 2376 3214
+ 2748 3301
+ 2792 3218
+ 2790 3303
= 3304 2827
= 3303 1
+ 2376 2752
+ 382 3307
+ 2792 2791
+ 884 3309
= 3310 886
+ 1 2792
= 3255 3312
spec 15 2376 256
spec 3313 2752 3314
refl 3308
law 3316
subst 3311 3307 3223 3315 3317
+ 2792 886
+ 884 3255
= 3319 3320
* 84 3011
+ 3322 8
+ 3322 1
+ 5 3324
= 3323 3325
all 3326
spec 34 2376 256
spec 3327 382 3328
spec 3321 2752 3329
subst 3306 3308 3224 3318 3330
refl 3302
law 3332
subst 3305 3301 3224 3331 3333
+ 2792 2827
+ 2790 3255
= 3335 3336
spec 3327 2748 3328
spec 3337 3214 3338
subst 3300 3302 3225 3334 3339
refl 3296
law 3341
subst 3299 3295 3225 3340 3342
+ 2792 2825
+ 2789 3255
= 3344 3345
spec 3327 2747 3328
spec 3346 3215 3347
subst 3294 3296 3226 3343 3348
refl 3290
law 3350
subst 3293 3289 3226 3349 3351
+ 2793 1
+ 2376 3255
= 3353 3354
+ 2792 5
+ 3356 1
= 3357 3254
all 3358
spec 23 2126 256
spec 3359 2376 3360
spec 3355 3216 3361
subst 3222 3290 3227 3352 3362
subst 3222 3227 2776 3288 3363
+ 2772 101
+ 2793 2735
= 3366 3353
= 2735 1
+ 2747 2748
+ 3214 3369
+ 2789 2790
+ 3218 3371
= 3372 1
+ 2748 2752
+ 2747 3374
+ 382 3375
+ 2790 2791
+ 2789 3377
+ 884 3378
= 3379 1
+ 382 3374
+ 2747 3381
+ 884 3377
+ 2789 3383
= 3384 2825
+ 884 2827
+ 2790 886
= 3386 3387
* 75 2102
+ 3389 8
+ 3389 1
+ 5 3391
= 3390 3392
all 3393
spec 34 382 256
spec 3394 2748 3395
spec 3388 2752 3396
refl 3382
law 3398
subst 3385 3381 3215 3397 3399
+ 884 2825
+ 2789 886
= 3401 3402
spec 3394 2747 3395
spec 3403 3374 3404
subst 3380 3382 3216 3400 3405
+ 2752 3369
+ 382 3407
+ 2791 3371
+ 884 3409
= 3410 886
= 3409 1
+ 2752 2748
+ 2747 3413
+ 2791 2790
+ 2789 3415
= 3416 2825
+ 1 2791
= 3005 3418
spec 15 2752 256
spec 3419 2748 3420
refl 3414
law 3422
subst 3417 3413 3374 3421 3423
+ 2791 2825
+ 2789 3005
= 3425 3426
* 75 2104
+ 3428 8
+ 3428 1
+ 5 3430
= 3429 3431
all 3432
spec 34 2752 256
spec 3433 2747 3434
spec 3427 2748 3435
subst 3412 3414 3375 3424 3436
refl 3408
law 3438
subst 3411 3407 3375 3437 3439
+ 3218 1
+ 884 3005
= 3441 3442
+ 3389 5
+ 3444 1
= 3445 3390
all 3446
spec 23 382 256
spec 3447 2752 3448
spec 3443 3369 3449
subst 3373 3408 3376 3440 3450
subst 3373 3376 3216 3406 3451
+ 3214 100
+ 3218 2734
= 3454 3441
= 2734 1
+ 398 420
* 3457 1
+ 2779 164
* 3459 5
= 3460 1
* 420 1
+ 1130 3462
* 2779 5
* 164 5
+ 3464 3465
= 3466 1
+ 2747 3462
+ 2789 3465
= 3469 2825
= 3465 1
* 75 971
* 5 91
* 93 3473
= 3474 1
* 338 93
spec 1117 93 1118
* 132 93
* 321 91
* 1 91
= 3479 3480
refl 3478
law 3482
subst 3481 132 338 996 3483
= 1 3479
* 321 1
* 93 40
= 3486 3487
* 91 5
* 3489 1
* 91 40
= 3490 3491
all 3492
spec 67 75 256
spec 3493 1 3494
spec 3488 93 3495
subst 3485 3478 3472 3496 3483
subst 3475 3478 3476 3484 3497
subst 3475 3476 2748 3477 3498
* 75 993
* 93 3489
= 3501 993
* 91 1
= 3503 3480
spec 47 93 256
spec 3504 1 3505
refl 3500
law 3507
subst 3502 993 971 3506 3508
* 164 1
* 93 3503
= 3510 3511
spec 3493 93 3494
spec 3512 1 3513
subst 3471 3500 3472 3509 3514
subst 3471 3472 2748 3499 3515
refl 3468
law 3517
subst 3470 3462 2748 3516 3518
+ 1 3465
= 3466 3520
= 3464 1
* 17 3480
* 5 88
* 75 3524
= 3525 1
* 336 91
spec 1022 91 1023
* 51 91
* 126 88
= 3530 1477
refl 3529
law 3532
subst 3531 51 336 1018 3533
= 1 3530
all 3488
spec 67 17 256
spec 3536 1 3537
spec 982 91 3538
subst 3535 3529 3523 3539 3533
subst 3526 3529 3527 3534 3540
subst 3526 3527 2747 3528 3541
* 17 3503
* 88 5
* 75 3544
= 3545 132
spec 1478 1 1479
refl 3543
law 3548
subst 3546 3503 3480 3547 3549
* 2779 1
* 75 1476
= 3551 3552
spec 3536 91 3537
spec 3553 1 3554
subst 3522 3543 3523 3550 3555
subst 3522 3523 2747 3542 3556
refl 3463
law 3558
subst 3521 1130 2747 3557 3559
subst 3467 3468 3369 3519 3560
* 3459 1
+ 3551 3510
= 3562 3563
+ 2103 5
* 3565 1
* 2103 1
+ 3567 40
= 3566 3568
all 3569
spec 61 398 256
spec 3570 420 3571
spec 3564 1 3572
subst 3461 3463 3369 3561 3573
= 2734 45
= 2733 1
+ 420 398
+ 164 1
+ 1 164
= 3578 3579
spec 15 420 256
spec 3580 398 3581
+ 420 98
+ 164 2732
= 3584 3578
spec 1478 17 1479
refl 3583
law 3587
subst 3585 98 398 3586 3588
+ 1 2732
= 2733 3590
spec 3504 75 3505
refl 99
law 3593
subst 3591 97 420 3592 3594
subst 3576 3583 3577 3589 3595
subst 3576 3577 3457 3582 3596
refl 100
law 3598
subst 3575 99 3457 3597 3599
subst 3456 3458 3369 3574 3600
refl 3453
law 3602
subst 3455 100 3369 3601 3603
+ 1 2734
= 2735 3605
= 2731 1
+ 375 482
* 3608 5
+ 482 2102
* 3610 17
= 3611 1
* 482 5
+ 952 3613
* 482 17
* 2102 17
+ 3615 3616
= 3617 1
+ 382 3613
+ 884 3616
= 3620 886
= 3616 1
* 75 3473
* 17 88
* 93 3624
= 3625 1
* 342 91
spec 1002 91 1003
* 126 91
* 94 88
= 3630 1477
refl 3629
law 3632
subst 3631 126 342 1058 3633
= 1 3630
* 94 1
* 93 51
= 3636 3637
spec 3493 5 3494
spec 3638 91 3639
subst 3635 3629 3623 3640 3633
subst 3626 3629 3627 3634 3641
subst 3626 3627 2752 3628 3642
* 75 3489
* 88 17
* 93 3645
= 3646 993
spec 1478 5 1479
refl 3644
law 3649
subst 3647 3489 3473 3648 3650
* 2102 1
* 93 1476
= 3652 3653
spec 3493 91 3494
spec 3654 5 3655
subst 3622 3644 3623 3651 3656
subst 3622 3623 2752 3643 3657
refl 3619
law 3659
subst 3621 3613 2752 3658 3660
+ 1 3616
= 3617 3662
= 3615 1
* 75 398
= 3665 1
* 340 93
spec 1099 93 1100
* 320 91
= 3669 3480
refl 970
law 3671
subst 3670 50 340 1093 3672
= 1 3669
* 320 1
* 75 51
= 3675 3676
spec 3536 5 3537
spec 3677 93 3678
subst 3674 970 960 3679 3672
subst 3666 970 3667 3673 3680
subst 3666 3667 382 3668 3681
* 75 98
= 3683 132
spec 3504 5 3505
refl 991
law 3686
subst 3684 321 371 3685 3687
* 482 1
* 75 3503
= 3689 3690
spec 3536 93 3537
spec 3691 5 3692
subst 3664 991 960 3688 3693
subst 3664 960 382 3682 3694
refl 3614
law 3696
subst 3663 952 382 3695 3697
subst 3618 3619 3214 3661 3698
* 3610 1
+ 3689 3652
= 3700 3701
+ 2102 5
* 3703 1
+ 3652 40
= 3704 3705
all 3706
spec 61 375 256
spec 3707 482 3708
spec 3702 5 3709
subst 3612 3614 3214 3699 3710
= 2731 336
= 2730 1
+ 482 375
+ 2102 1
+ 1 2102
= 3715 3716
spec 15 482 256
spec 3717 375 3718
+ 482 94
+ 2102 92
= 3721 3715
spec 3504 17 3505
refl 3720
law 3724
subst 3722 94 375 3723 3725
+ 1 92
= 2730 3727
spec 1478 75 1479
refl 95
law 3730
subst 3728 92 482 3729 3731
subst 3713 3720 3714 3726 3732
subst 3713 3714 3608 3719 3733
refl 96
law 3735
subst 3712 95 3608 3734 3736
subst 3607 3609 3214 3711 3737
refl 101
law 3739
subst 3606 96 3214 3738 3740
subst 3368 3453 3370 3604 3741
subst 3368 3370 3216 3452 3742
refl 3365
law 3744
subst 3367 101 3216 3743 3745
+ 1 2735
= 2736 3747
= 2729 1
+ 2376 2126
spec 3313 2126 3314
+ 2376 89
+ 2792 86
= 3753 3255
* 84 1
* 1 84
= 3755 3756
spec 47 87 256
spec 3757 88 3758
refl 3752
law 3760
subst 3754 89 2126 3759 3761
+ 1 86
= 2729 3763
* 2727 1
* 1 2727
= 3765 3766
spec 47 84 256
spec 3767 85 3768
refl 90
law 3770
subst 3764 86 2376 3769 3771
subst 3749 3752 3750 3762 3772
subst 3749 3750 2772 3751 3773
refl 102
law 3775
subst 3748 90 2772 3774 3776
subst 3213 3365 3217 3746 3777
subst 3213 3217 2776 3364 3778
refl 3210
law 3780
subst 3212 102 2776 3779 3781
+ 1 2736
= 2764 3783
= 2743 1
+ 2750 2751
+ 2749 3786
+ 2746 3787
+ 2767 3788
+ 2780 2781
+ 2778 3790
+ 2752 3791
+ 2784 3792
= 3793 1
+ 2751 2245
+ 2750 3795
+ 2749 3796
+ 2746 3797
+ 2198 3798
+ 2781 2783
+ 2780 3800
+ 2778 3801
+ 2752 3802
+ 2782 3803
= 3804 1
+ 2198 3797
+ 2746 3806
+ 2782 3802
+ 2752 3808
= 3809 2804
= 3808 1
+ 2198 3796
+ 2749 3812
+ 2782 3801
+ 2778 3814
= 3815 2829
= 3814 1
+ 2198 3795
+ 2750 3818
+ 2782 3800
+ 2780 3820
= 3821 2877
+ 2782 2934
+ 2781 3008
= 3823 3824
spec 3017 2751 3018
spec 3825 2245 3826
refl 3819
law 3828
subst 3822 3818 2768 3827 3829
+ 2782 2877
+ 2780 3008
= 3831 3832
spec 3017 2750 3018
spec 3833 3795 3834
subst 3817 3819 2769 3830 3835
refl 3813
law 3837
subst 3816 3812 2769 3836 3838
+ 2782 2829
+ 2778 3008
= 3840 3841
spec 3017 2749 3018
spec 3842 3796 3843
subst 3811 3813 2770 3839 3844
refl 3807
law 3846
subst 3810 3806 2770 3845 3847
+ 2782 2804
+ 2752 3008
= 3849 3850
spec 3017 2746 3018
spec 3851 3797 3852
subst 3805 3807 2771 3848 3853
+ 2245 3788
+ 2198 3855
+ 2783 3792
+ 2782 3857
= 3858 3008
= 3857 1
+ 2245 3787
+ 2746 3861
+ 2783 3791
+ 2752 3863
= 3864 2804
= 3863 1
+ 2245 3786
+ 2749 3867
+ 2783 3790
+ 2778 3869
= 3870 2829
= 3869 1
+ 2245 2751
+ 2750 3873
+ 2783 2781
+ 2780 3875
= 3876 2877
+ 1 2783
= 3087 3878
spec 15 2245 256
spec 3879 2751 3880
refl 3874
law 3882
subst 3877 3873 3795 3881 3883
+ 2783 2877
+ 2780 3087
= 3885 3886
spec 3095 2750 3096
spec 3887 2751 3888
subst 3872 3874 3796 3884 3889
refl 3868
law 3891
subst 3871 3867 3796 3890 3892
+ 2783 2829
+ 2778 3087
= 3894 3895
spec 3095 2749 3096
spec 3896 3786 3897
subst 3866 3868 3797 3893 3898
refl 3862
law 3900
subst 3865 3861 3797 3899 3901
+ 2783 2804
+ 2752 3087
= 3903 3904
spec 3095 2746 3096
spec 3905 3787 3906
subst 3860 3862 3798 3902 3907
refl 3856
law 3909
subst 3859 3855 3798 3908 3910
spec 3140 3788 3146
subst 3794 3856 3799 3911 3912
subst 3794 3799 2771 3854 3913
+ 2767 108
+ 2784 2742
= 3916 3138
= 2742 1
+ 2746 2749
+ 3786 3919
+ 2752 2778
+ 3790 3921
= 3922 1
+ 2749 2751
+ 2746 3924
+ 2750 3925
+ 2778 2781
+ 2752 3927
+ 2780 3928
= 3929 1
+ 2750 3924
+ 2746 3931
+ 2780 3927
+ 2752 3933
= 3934 2804
+ 2780 2829
+ 2778 2877
= 3936 3937
spec 2885 2749 2886
spec 3938 2751 3939
refl 3932
law 3941
subst 3935 3931 3787 3940 3942
+ 2780 2804
+ 2752 2877
= 3944 3945
spec 2885 2746 2886
spec 3946 3924 3947
subst 3930 3932 3788 3943 3948
+ 2751 3919
+ 2750 3950
+ 2781 3921
+ 2780 3952
= 3953 2877
= 3952 1
+ 2751 2749
+ 2746 3956
+ 2781 2778
+ 2752 3958
= 3959 2804
+ 1 2781
= 2934 3961
spec 15 2751 256
spec 3962 2749 3963
refl 3957
law 3965
subst 3960 3956 3924 3964 3966
+ 2781 2804
+ 2752 2934
= 3968 3969
spec 2942 2746 2943
spec 3970 2749 3971
subst 3955 3957 3925 3967 3972
refl 3951
law 3974
subst 3954 3950 3925 3973 3975
+ 3790 1
+ 2780 2934
= 3977 3978
spec 3174 2751 3175
spec 3979 3919 3980
subst 3923 3951 3926 3976 3981
subst 3923 3926 3788 3949 3982
+ 3786 107
+ 3790 2741
= 3985 3977
= 2741 1
* 3608 1
* 3610 5
= 3989 1
+ 1000 3689
* 2102 5
+ 3613 3992
= 3993 1
+ 2746 3689
+ 2752 3992
= 3996 2804
= 3992 1
* 75 3480
* 93 3524
= 4000 1
* 338 91
spec 1117 91 1118
* 132 91
* 321 88
= 4005 1477
refl 4004
law 4007
subst 4006 132 338 996 4008
= 1 4005
spec 3488 91 3495
subst 4010 4004 3999 4011 4008
subst 4001 4004 4002 4009 4012
subst 4001 4002 2749 4003 4013
* 93 3544
= 4015 993
refl 3690
law 4017
subst 4016 3503 3480 3547 4018
spec 3654 1 3655
subst 3998 3690 3999 4019 4020
subst 3998 3999 2749 4014 4021
refl 3995
law 4023
subst 3997 3689 2749 4022 4024
+ 1 3992
= 3993 4026
= 3613 1
* 17 971
= 3623 1
* 336 93
spec 1022 93 1023
* 51 93
= 3629 3480
refl 4033
law 4035
subst 4034 51 336 1018 4036
= 1 3629
spec 982 93 3538
subst 4038 4033 4029 4039 4036
subst 4030 4033 4031 4037 4040
subst 4030 4031 2746 4032 4041
= 3644 132
refl 1001
law 4044
subst 4043 993 971 3506 4045
spec 3691 1 3692
subst 4028 1001 4029 4046 4047
subst 4028 4029 2746 4042 4048
refl 3991
law 4050
subst 4027 1000 2746 4049 4051
subst 3994 3995 3919 4025 4052
spec 3702 1 3709
subst 3990 3991 3919 4053 4054
= 2741 45
refl 107
law 4057
subst 4056 95 3608 3734 4058
subst 3987 3988 3919 4055 4059
refl 3984
law 4061
subst 3986 107 3919 4060 4062
+ 1 2741
= 2742 4064
= 2740 1
* 3457 5
* 3459 17
= 4068 1
* 398 5
* 420 5
+ 4070 4071
* 2779 17
* 164 17
+ 4073 4074
= 4075 1
+ 2750 4071
+ 2780 4074
= 4078 2877
= 4074 1
* 75 371
* 93 398
= 4082 1
* 342 93
spec 1002 93 1003
* 126 93
* 94 91
= 4087 3480
refl 4086
law 4089
subst 4088 126 342 1058 4090
= 1 4087
spec 3638 93 3639
subst 4092 4086 4081 4093 4090
subst 4083 4086 4084 4091 4094
subst 4083 4084 2751 4085 4095
* 75 321
* 93 98
= 4098 993
refl 4097
law 4100
subst 4099 321 371 3685 4101
spec 3512 5 3513
subst 4080 4097 4081 4102 4103
subst 4080 4081 2751 4096 4104
refl 4077
law 4106
subst 4079 4071 2751 4105 4107
+ 1 4074
= 4075 4109
= 4073 1
* 17 3473
* 75 3624
= 4113 1
* 340 91
spec 1099 91 1100
* 50 91
* 320 88
= 4118 1477
refl 4117
law 4120
subst 4119 50 340 1093 4121
= 1 4118
spec 3677 91 3678
subst 4123 4117 4112 4124 4121
subst 4114 4117 4115 4122 4125
subst 4114 4115 2750 4116 4126
* 17 3489
* 75 3645
= 4129 132
refl 4128
law 4131
subst 4130 3489 3473 3648 4132
spec 3553 5 3554
subst 4111 4128 4112 4133 4134
subst 4111 4112 2750 4127 4135
refl 4072
law 4137
subst 4110 4070 2750 4136 4138
subst 4076 4077 3786 4108 4139
spec 3564 5 3572
subst 4069 4072 3786 4140 4141
= 2740 336
refl 106
law 4144
subst 4143 99 3457 3597 4145
subst 4066 4067 3786 4142 4146
refl 108
law 4148
subst 4065 106 3786 4147 4149
subst 3918 3984 3920 4063 4150
subst 3918 3920 3788 3983 4151
refl 3915
law 4153
subst 3917 108 3788 4152 4154
+ 1 2742
= 2743 4156
= 2739 1
+ 2245 2198
spec 3879 2198 3880
+ 2245 104
+ 2783 2738
= 4162 3087
spec 3767 88 3768
refl 4161
law 4165
subst 4163 104 2198 4164 4166
+ 1 2738
= 2739 4168
spec 3757 85 3758
refl 105
law 4171
subst 4169 103 2245 4170 4172
subst 4158 4161 4159 4167 4173
subst 4158 4159 2767 4160 4174
refl 109
law 4176
subst 4157 105 2767 4175 4177
subst 3785 3915 3789 4155 4178
subst 3785 3789 2771 3914 4179
refl 111
law 4181
subst 3784 109 2771 4180 4182
subst 2766 3210 2777 3782 4183
subst 2766 2777 2763 3209 4184
subst 2765 111 2763 4185 4182
+ 2776 2771
+ 2797 2788
= 4188 1
+ 2746 2761
+ 2747 4190
+ 2789 2804
+ 2752 2825
= 4192 4193
* 17 2103
+ 4195 8
+ 4195 1
+ 5 4197
= 4196 4198
all 4199
spec 34 2747 256
spec 4200 2746 4201
spec 4194 2761 4202
+ 2775 2771
+ 2747 4204
+ 2796 2788
+ 2789 4206
= 4207 2825
= 4206 1
+ 2746 2760
+ 2748 4210
+ 2790 2804
+ 2752 2827
= 4212 4213
* 17 328
+ 4215 8
+ 4215 1
+ 5 4217
= 4216 4218
all 4219
spec 34 2748 256
spec 4220 2746 4221
spec 4214 2760 4222
+ 2774 2771
+ 2748 4224
+ 2795 2788
+ 2790 4226
= 4227 2827
= 4226 1
+ 2749 2758
+ 2746 4230
+ 382 4231
+ 2778 2815
+ 2752 4233
+ 884 4234
= 4235 1
+ 382 4230
+ 2746 4237
+ 884 4233
+ 2752 4239
= 4240 2804
+ 884 2829
+ 2778 886
= 4242 4243
spec 3394 2749 3395
spec 4244 2758 4245
refl 4238
law 4247
subst 4241 4237 2760 4246 4248
+ 884 2804
+ 2752 886
= 4250 4251
spec 3394 2746 3395
spec 4252 4230 4253
subst 4236 4238 4210 4249 4254
+ 2773 2771
+ 382 4256
+ 2794 2788
+ 884 4258
= 4259 886
= 4258 1
+ 2751 2755
+ 2750 4262
+ 2749 4263
+ 2746 4264
+ 2752 4265
+ 2781 2812
+ 2780 4267
+ 2778 4268
+ 2752 4269
+ 2791 4270
= 4271 1
+ 2752 4264
+ 2746 4273
+ 2791 4269
+ 2752 4275
= 4276 2804
= 4275 1
+ 2752 4263
+ 2749 4279
+ 2791 4268
+ 2778 4281
= 4282 2829
= 4281 1
+ 2752 4262
+ 2750 4285
+ 2791 4267
+ 2780 4287
= 4288 2877
+ 2791 2934
+ 2781 3005
= 4290 4291
spec 3433 2751 3434
spec 4292 2755 4293
refl 4286
law 4295
subst 4289 4285 2757 4294 4296
+ 2791 2877
+ 2780 3005
= 4298 4299
spec 3433 2750 3434
spec 4300 4262 4301
subst 4284 4286 2758 4297 4302
refl 4280
law 4304
subst 4283 4279 2758 4303 4305
+ 2791 2829
+ 2778 3005
= 4307 4308
spec 3433 2749 3434
spec 4309 4263 4310
subst 4278 4280 4230 4306 4311
refl 4274
law 4313
subst 4277 4273 4230 4312 4314
+ 2791 2804
+ 2752 3005
= 4316 4317
spec 3433 2746 3434
spec 4318 4264 4319
subst 4272 4274 4231 4315 4320
+ 2772 2771
+ 2752 4322
+ 2793 2788
+ 2791 4324
= 4325 3005
= 4324 1
+ 2751 2754
+ 2750 4328
+ 2749 4329
+ 2746 4330
+ 2126 4331
+ 2781 2811
+ 2780 4333
+ 2778 4334
+ 2752 4335
+ 2376 4336
= 4337 1
+ 2126 4330
+ 2746 4339
+ 2376 4335
+ 2752 4341
= 4342 2804
= 4341 1
+ 2126 4329
+ 2749 4345
+ 2376 4334
+ 2778 4347
= 4348 2829
= 4347 1
+ 2126 4328
+ 2750 4351
+ 2376 4333
+ 2780 4353
= 4354 2877
+ 2376 2934
+ 2781 2378
= 4356 4357
spec 3258 2751 3259
spec 4358 2754 4359
refl 4352
law 4361
subst 4355 4351 4262 4360 4362
+ 2376 2877
+ 2780 2378
= 4364 4365
spec 3258 2750 3259
spec 4366 4328 4367
subst 4350 4352 4263 4363 4368
refl 4346
law 4370
subst 4349 4345 4263 4369 4371
+ 2376 2829
+ 2778 2378
= 4373 4374
spec 3258 2749 3259
spec 4375 4329 4376
subst 4344 4346 4264 4372 4377
refl 4340
law 4379
subst 4343 4339 4264 4378 4380
+ 2376 2804
+ 2752 2378
= 4382 4383
spec 3258 2746 3259
spec 4384 4330 4385
subst 4338 4340 4265 4381 4386
+ 2376 2771
+ 2126 4388
+ 2792 2788
+ 2376 4390
= 4391 2378
= 4390 1
+ 2376 2770
+ 2746 4394
+ 2792 2787
+ 2752 4396
= 4397 2804
= 4396 1
+ 2376 2769
+ 2749 4400
+ 2792 2786
+ 2778 4402
= 4403 2829
= 4402 1
+ 2376 2768
+ 2750 4406
+ 2792 2785
+ 2780 4408
= 4409 2877
= 4408 1
+ 2376 2767
+ 2751 4412
+ 2792 2784
+ 2781 4414
= 4415 2934
= 4414 1
+ 2376 2245
+ 2198 4418
+ 2792 2783
+ 2782 4420
= 4421 3008
spec 3313 2245 3314
refl 4419
law 4424
subst 4422 4418 2753 4423 4425
+ 2792 3008
+ 2782 3255
= 4427 4428
spec 3327 2198 3328
spec 4429 2245 4430
subst 4417 4419 2754 4426 4431
refl 4413
law 4433
subst 4416 4412 2754 4432 4434
+ 2792 2934
+ 2781 3255
= 4436 4437
spec 3327 2751 3328
spec 4438 2767 4439
subst 4411 4413 4328 4435 4440
refl 4407
law 4442
subst 4410 4406 4328 4441 4443
+ 2792 2877
+ 2780 3255
= 4445 4446
spec 3327 2750 3328
spec 4447 2768 4448
subst 4405 4407 4329 4444 4449
refl 4401
law 4451
subst 4404 4400 4329 4450 4452
+ 2792 2829
+ 2778 3255
= 4454 4455
spec 3327 2749 3328
spec 4456 2769 4457
subst 4399 4401 4330 4453 4458
refl 4395
law 4460
subst 4398 4394 4330 4459 4461
+ 2792 2804
+ 2752 3255
= 4463 4464
spec 3327 2746 3328
spec 4465 2770 4466
subst 4393 4395 4331 4462 4467
refl 4389
law 4469
subst 4392 4388 4331 4468 4470
spec 3355 2771 3361
subst 4327 4389 4332 4471 4472
subst 4327 4332 4265 4387 4473
refl 4323
law 4475
subst 4326 4322 4265 4474 4476
+ 2794 1
+ 2791 3353
= 4478 4479
+ 3428 5
+ 4481 1
= 4482 3429
all 4483
spec 23 2752 256
spec 4484 2772 4485
spec 4480 2771 4486
subst 4261 4323 4266 4477 4487
subst 4261 4266 4231 4321 4488
refl 4257
law 4490
subst 4260 4256 4231 4489 4491
+ 2795 1
+ 884 4478
= 4493 4494
spec 3447 2773 3448
spec 4495 2771 4496
subst 4229 4257 4232 4492 4497
subst 4229 4232 4210 4255 4498
refl 4225
law 4500
subst 4228 4224 4210 4499 4501
+ 2796 1
+ 2790 4493
= 4503 4504
+ 4215 5
+ 4506 1
= 4507 4216
all 4508
spec 23 2748 256
spec 4509 2774 4510
spec 4505 2771 4511
subst 4209 4225 4211 4502 4512
subst 4209 4211 4190 4223 4513
refl 4205
law 4515
subst 4208 4204 4190 4514 4516
+ 2797 1
+ 2789 4503
= 4518 4519
+ 4195 5
+ 4521 1
= 4522 4196
all 4523
spec 23 2747 256
spec 4524 2775 4525
spec 4520 2771 4526
subst 4189 4205 4191 4517 4527
subst 4189 4191 2763 4203 4528
+ 2776 109
+ 2797 2743
= 4531 4518
refl 4530
law 4533
subst 4532 109 2771 4180 4534
+ 1 2743
= 2744 4536
refl 110
law 4538
subst 4537 102 2776 3779 4539
subst 2745 4530 4187 4535 4540
subst 2745 4187 2763 4529 4541
subst 2745 2763 111 4186 4542
gen 4543
gen 4544
gen 4545
gen 4546
gen 4547
gen 4548
gen 4549
gen 4550
gen 4551
gen 4552
mp 122 2726 4553
intro 4554
mp 83 4555 1989
intro 4556
mp 83 4557 1989
intro 4558
mp 70 4559 256
intro 4560
mp 16 4561 1858
intro 4562
mp 70 4563 256
intro 4564
mp 16 4565 1858
intro 4566
mp 70 4567 256
intro 4568
mp 16 4569 1858
intro 4570
mp 74 4571 256
intro 4572
mp 70 4573 256
intro 4574
mp 70 4575 256
intro 4576
= 72 1
= 1 73
spec 3 71 256
refl 73
law 4581
subst 4579 73 71 4580 4582
add0 71
law 4584
subst 4578 71 73 4583 4585
mp 74 4577 4586
intro 4587
mp 70 4588 256
intro 4589
refl 69
law 4591
mp 70 4590 4592
intro 4593
s 1
* 50 4595
* 5 4595
* 17 4597
= 4596 4598
imp 65 4599
all 4600
* 40 0
* 1 0
* 5 4603
= 4602 4604
ind 65
* 50 0
= 4607 1
= 0 1
* 5 0
* 17 0
= 4611 51
= 1 4610
mul0 1
law 4614
refl 4603
law 4616
subst 4613 4603 0 4615 4617
refl 4610
law 4619
subst 4612 0 4603 4618 4620
= 1 4611
mul0 5
law 4623
subst 4622 4610 0 4624 4620
subst 4609 4610 4604 4621 4625
mul0 40
law 4627
subst 4608 0 4604 4626 4628
mp 4605 4606 4629
* 320 6
= 4631 1
+ 63 50
* 320 5
+ 4634 320
= 4635 1
+ 64 50
* 75 50
+ 4638 320
= 4639 1
+ 40 5
* 17 4641
+ 50 17
* 75 4643
= 4644 132
* 17 6
= 1 4646
mulS 5 1
law 4648
refl 4597
law 4650
subst 4647 4597 4641 4649 4651
refl 4642
law 4653
subst 4645 4641 4597 4652 4654
= 1 4644
+ 50 1
* 75 4657
+ 4638 132
= 4658 4659
* 93 8
+ 321 993
= 4661 4662
all 4663
spec 55 17 256
spec 4664 40 4665
spec 4660 5 4666
subst 4656 4642 4637 4667 4654
subst 4640 4642 4598 4655 4668
+ 1 320
= 4635 4670
refl 4633
law 4672
subst 4671 63 64 256 4673
subst 4636 4637 4598 4669 4674
mulS 50 1
law 4676
subst 4632 4633 4598 4675 4677
intro 4678
gen 4679
mp 4601 4630 4680
gen 4681
gen 4682
mp 68 4594 4683
intro 4684
* 1940 5
= 4686 1
* 1 18
* 5 1940
= 4689 1
+ 336 45
+ 342 340
= 4692 1
+ 51 45
+ 126 340
+ 126 1
= 4695 4696
spec 47 1 256
spec 46 5 4698
refl 4694
law 4700
subst 4697 45 40 4699 4701
+ 1 340
= 4692 4703
spec 46 17 4698
refl 4691
law 4706
subst 4704 336 51 4705 4707
subst 4693 4694 58 4702 4708
* 5 146
+ 342 40
= 4710 4711
spec 55 1 256
spec 54 17 4713
spec 4712 5 4714
subst 4690 4691 58 4709 4715
* 1940 1
* 1 1940
= 4717 4718
spec 47 18 256
spec 4719 1 4720
subst 4687 4688 58 4716 4721
gen 4722
gen 4723
gen 4724
mp 62 4685 4725
intro 4726
+ 5 4595
* 17 4728
* 17 4595
+ 50 4730
= 4729 4731
imp 53 4732
all 4733
+ 1 0
* 5 4735
+ 40 4610
= 4736 4737
ind 53
+ 5 0
* 17 4740
= 4741 1
= 50 1
+ 40 0
+ 50 0
= 4745 4657
refl 4744
law 4747
subst 4746 0 4610 4625 4748
= 1 4745
add0 40
law 4751
subst 4750 4744 40 4752 4748
subst 4743 4744 4737 4749 4753
= 4741 51
add0 1
law 4756
refl 4736
law 4758
subst 4755 4735 1 4757 4759
subst 4742 40 4737 4754 4760
mp 4738 4739 4761
+ 17 6
* 75 4763
= 4764 1
* 17 9
s 18
* 75 4767
= 4768 1
+ 49 17
* 75 18
+ 4771 75
= 4772 1
+ 52 17
+ 320 126
+ 4775 75
= 4776 1
+ 51 17
+ 50 4778
+ 126 75
+ 320 4780
+ 320 1
= 4781 4782
* 75 6
= 1 4784
mulS 17 1
law 4786
refl 4730
law 4788
subst 4785 4730 4778 4787 4789
refl 4779
law 4791
subst 4783 4778 4730 4790 4792
+ 4775 1
+ 320 4696
= 4794 4795
+ 97 5
+ 4797 1
+ 97 8
= 4798 4799
all 4800
spec 23 50 256
spec 4801 51 4802
spec 4796 17 4803
subst 4777 4779 4731 4793 4804
= 4772 1913
refl 4770
law 4807
subst 4806 49 52 256 4808
subst 4773 4774 4731 4805 4809
mulS 17 8
law 4811
subst 4769 4770 4731 4810 4812
= 4764 132
addS 5 1
law 4815
refl 4729
law 4817
subst 4814 4728 9 4816 4818
subst 4765 4766 4731 4813 4819
intro 4820
gen 4821
mp 4734 4762 4822
gen 4823
gen 4824
mp 56 4727 4825
intro 4826
* 4595 5
= 4597 4828
imp 46 4829
all 4830
= 4603 36
ind 46
= 4610 1
* 0 5
= 1 4835
spec 37 1 256
refl 36
law 4838
subst 4836 36 0 4837 4839
subst 4834 0 36 4840 4615
mp 4832 4833 4841
= 4646 1
= 4643 1
+ 45 5
* 6 17
= 1 4846
spec 43 1 256
spec 42 5 4848
refl 4828
law 4850
subst 4847 4828 4845 4849 4851
= 4643 1846
refl 4641
law 4854
subst 4853 40 45 256 4855
subst 4844 4845 4828 4852 4856
subst 4843 4641 4828 4857 4649
intro 4858
gen 4859
mp 4831 4842 4860
gen 4861
mp 48 4827 4862
intro 4863
* 6 4595
+ 4597 4595
= 4865 4866
imp 42 4867
all 4868
* 4595 0
+ 4603 0
= 4870 4871
ind 42
* 6 0
= 4874 1
+ 4610 0
= 1 4876
add0 4603
law 4878
refl 4871
law 4880
subst 4877 4871 4603 4879 4881
subst 4609 4603 4871 4882 4618
mul0 4595
law 4884
subst 4875 0 4871 4883 4885
mp 4872 4873 4886
s 17
* 4888 6
= 4889 1
+ 39 6
* 4888 5
+ 4892 4888
= 4893 1
+ 41 6
+ 50 5
+ 4896 4888
= 4897 1
+ 41 5
s 4899
+ 4896 17
s 4901
= 4902 1
+ 4641 1
s 4904
+ 4643 5
s 4906
= 4907 1
+ 4641 4595
+ 4643 6
+ 1 6
= 4910 4911
refl 4909
law 4913
subst 4912 4641 4597 4652 4914
= 1 4910
addS 4641 1
law 4917
subst 4916 4909 4905 4918 4914
subst 4908 4909 4866 4915 4919
= 4902 4595
+ 4896 1
+ 4657 5
= 4922 4923
+ 320 5
+ 4925 1
+ 4782 5
= 4926 4927
all 4928
spec 29 40 256
spec 4929 1 4930
spec 4924 5 4931
refl 4900
law 4933
subst 4921 4899 4904 4932 4934
subst 4903 4905 4866 4920 4935
addS 41 5
law 4937
subst 4898 4900 4866 4936 4938
+ 1 4888
= 4893 4940
refl 4891
law 4942
subst 4941 39 41 256 4943
subst 4894 4895 4866 4939 4944
mulS 6 1
law 4946
subst 4890 4891 4866 4945 4947
intro 4948
gen 4949
mp 4869 4887 4950
gen 4951
mp 44 4864 4952
intro 4953
* 0 4595
= 4955 0
imp 37 4956
all 4957
* 0 0
= 4959 0
ind 37
mul0 0
law 4962
mp 4960 4961 4963
* 0 6
= 4965 1
+ 36 0
+ 4835 0
= 4968 1
add0 36
law 4970
subst 4969 36 0 256 4971
mulS 0 1
law 4973
subst 4966 4967 0 4972 4974
intro 4975
gen 4976
mp 4958 4964 4977
mp 38 4954 4978
intro 4979
+ 75 18
= 4981 1
+ 1940 5
= 4983 1
+ 2008 1
spec 2024 1 2025
= 4983 13
refl 19
law 4988
subst 4987 18 2008 2038 4989
subst 4984 4985 31 4986 4990
= 1 4983
+ 1940 1
= 4993 1880
+ 2002 1
= 4995 1883
all 4996
spec 23 17 256
spec 4997 5 4998
spec 4994 1 4999
subst 4992 19 20 5000 4989
subst 4982 19 31 4991 5001
gen 5002
gen 5003
gen 5004
mp 35 4980 5005
intro 5006
+ 17 13
+ 76 17
= 1 5009
spec 4997 1 4998
spec 1965 5 5011
refl 26
law 5013
subst 5010 26 5008 5012 5014
= 4981 146
refl 20
law 5017
subst 5016 8 13 1849 5018
subst 4982 5008 26 5015 5019
subst 4984 20 26 5020 5000
gen 5021
gen 5022
gen 5023
mp 30 5007 5024
intro 5025
+ 18 4595
+ 17 4728
= 5027 5028
imp 21 5029
all 5030
+ 8 0
+ 5 4735
= 5032 5033
ind 21
+ 18 0
= 5036 1
= 18 25
= 1 4740
refl 4735
law 5040
subst 5039 4735 1 4757 5041
subst 5038 1 4735 5042 1851
add0 8
law 5044
subst 5037 8 5033 5043 5045
mp 5034 5035 5046
+ 1940 6
= 5048 1
s 19
s 4983
= 5051 1
s 20
s 4981
= 5054 1
+ 17 9
+ 75 4767
= 5057 146
= 1 4763
refl 4728
law 5060
subst 5059 4728 9 4816 5061
refl 5056
law 5063
subst 5058 9 4728 5062 5064
= 1 5057
addS 17 8
law 5067
subst 5066 5056 5053 5068 5064
subst 5055 5056 5028 5065 5069
= 5051 4595
refl 5050
law 5072
subst 5071 19 20 256 5073
subst 5052 5053 5028 5070 5074
addS 18 1
law 5076
subst 5049 5050 5028 5075 5077
intro 5078
gen 5079
mp 5031 5047 5080
gen 5081
gen 5082
mp 24 5026 5083
intro 5084
+ 4595 5
= 4728 5086
imp 14 5087
all 5088
= 4735 2
ind 14
= 4740 1
+ 0 5
= 1 5093
spec 3 1 256
refl 2
law 5096
subst 5094 2 1 5095 5097
subst 5092 1 2 5098 4757
mp 5090 5091 5099
= 4763 1
= 4767 1
s 13
+ 6 17
= 1 5104
spec 11 1 256
spec 10 5 5106
refl 5086
law 5108
subst 5105 5086 5103 5107 5109
= 4767 4595
refl 9
law 5112
subst 5111 8 13 256 5113
subst 5102 5103 5086 5110 5114
subst 5101 9 5086 5115 4816
intro 5116
gen 5117
mp 5089 5100 5118
gen 5119
mp 16 5085 5120
intro 5121
+ 6 4595
s 4728
= 5123 5124
imp 10 5125
all 5126
+ 4595 0
s 4735
= 5128 5129
ind 10
+ 6 0
= 5132 1
= 6 4595
refl 4595
law 5135
subst 5134 1 4735 5042 5136
add0 4595
law 5138
subst 5133 4595 5129 5137 5139
mp 5130 5131 5140
+ 4888 6
= 5142 1
s 7
+ 4888 5
s 5145
= 5146 1
s 9
s 4767
= 5149 4595
refl 5148
law 5151
subst 5150 9 4728 5062 5152
= 5146 4595
refl 5144
law 5155
subst 5154 7 9 256 5156
subst 5147 5148 5124 5153 5157
addS 6 1
law 5159
subst 5143 5144 5124 5158 5160
intro 5161
gen 5162
mp 5127 5141 5163
gen 5164
mp 12 5122 5165
intro 5166
+ 0 4595
= 5168 4595
imp 3 5169
all 5170
= 69 0
ind 3
add0 0
law 5174
mp 5172 5173 5175
+ 0 6
= 5177 1
s 2
s 5093
= 5180 4595
refl 5179
law 5182
subst 5181 2 1 256 5183
addS 0 1
law 5185
subst 5178 5179 4595 5184 5186
intro 5187
gen 5188
mp 5171 5176 5189
mp 4 5167 5190"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → (((((0 + 0) = (0 + 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → (((((0 + 0) = (0 + 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → (((((0 + 0) = (0 + 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * n6) + (n5 * n7)) * n8) + (((n5 * n6) + (n4 * n7)) * n9))) + (((n1 * n2) + (n0 * n3)) + ((((n5 * n6) + (n4 * n7)) * n8) + (((n4 * n6) + (n5 * n7)) * n9)))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * n6) + (n4 * n7)) * n8) + (((n4 * n6) + (n5 * n7)) * n9))) + (((n0 * n2) + (n1 * n3)) + ((((n4 * n6) + (n5 * n7)) * n8) + (((n5 * n6) + (n4 * n7)) * n9))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))) + (((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7)))) = ((((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7))) + (((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) + (n1 + n2)) = ((n1 + n2) + (n0 + n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) + (n1 + n2)) = ((n1 + n2) + (n0 + n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ (((0 + 0) = (0 + 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ (((0 + 0) = (0 + 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ (((0 + 0) = (0 + 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((n0 * n2) + (n1 * n3)) + ((((n4 * n6) + (n5 * n7)) * n8) + (((n5 * n6) + (n4 * n7)) * n9))) + (((n1 * n2) + (n0 * n3)) + ((((n5 * n6) + (n4 * n7)) * n8) + (((n4 * n6) + (n5 * n7)) * n9)))) = ((((n1 * n2) + (n0 * n3)) + ((((n5 * n6) + (n4 * n7)) * n8) + (((n4 * n6) + (n5 * n7)) * n9))) + (((n0 * n2) + (n1 * n3)) + ((((n4 * n6) + (n5 * n7)) * n8) + (((n5 * n6) + (n4 * n7)) * n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))) + (((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7)))) = ((((n1 * n2) + (n0 * n3)) + ((n5 * n6) + (n4 * n7))) + (((n0 * n2) + (n1 * n3)) + ((n4 * n6) + (n5 * n7))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) + (n1 + n2)) = ((n1 + n2) + (n0 + n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) + (n1 + n2)) = ((n1 + n2) + (n0 + n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + n0) = (n0 + n1)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))))))))))))))))))))))))))))) :=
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
