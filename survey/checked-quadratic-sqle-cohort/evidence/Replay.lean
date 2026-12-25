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
  peanis_table% "v n2
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 9 1
v n1
= 10 11
imp 12 5
all 13
imp 14 5
v n6
* 16 3
* 17 3
+ 18 1
v n5
* 20 9
* 21 9
= 19 22
imp 23 5
all 24
imp 25 5
* 16 0
* 27 0
+ 28 1
* 20 11
* 30 11
= 29 31
imp 32 5
all 33
imp 34 5
imp 26 35
imp 15 36
imp 8 37
all 38
all 39
all 40
all 41
all 42
all 43
* 3 0
* 16 45
+ 46 1
* 9 11
* 20 48
= 47 49
imp 50 5
all 51
imp 52 5
imp 35 53
imp 26 54
all 55
all 56
all 57
all 58
all 59
all 60
+ 3 0
* 16 62
* 63 62
+ 64 1
+ 9 11
* 20 66
* 67 66
= 65 68
imp 69 5
all 70
imp 71 5
imp 35 72
imp 26 73
all 74
all 75
all 76
all 77
all 78
all 79
+ 22 1
* 45 0
= 81 82
imp 83 5
all 84
imp 85 5
* 11 9
* 20 87
* 88 87
+ 89 1
* 11 0
* 3 91
* 92 91
= 90 93
imp 94 5
all 95
imp 96 5
imp 86 97
all 98
all 99
all 100
all 101
all 102
= 81 18
imp 104 5
all 105
imp 106 5
imp 72 35
imp 107 108
all 109
all 110
all 111
all 112
all 113
all 114
imp 115 5
imp 103 116
imp 117 5
imp 118 5
imp 80 119
imp 120 5
imp 121 5
imp 61 122
imp 123 5
imp 124 5
imp 44 125
imp 126 5"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
= 25 127
imp 200 89
all 201
imp 202 89
v n6
* 204 127
* 205 127
+ 206 1
v n5
* 208 112
* 209 112
= 207 210
imp 211 89
all 212
imp 213 89
* 204 17
* 215 17
+ 216 1
* 208 5
* 218 5
= 217 219
imp 220 89
all 221
imp 222 89
imp 214 223
imp 121 224
imp 203 225
all 226
all 227
all 228
all 229
all 230
all 231
= 7 17
imp 233 89
all 234
imp 235 89
imp 183 236
all 237
all 238
imp 195 89
imp 240 187
all 241
all 242
* 5 5
s 244
+ 245 1
* 6 6
= 246 247
imp 248 89
all 249
imp 250 89
all 251
* 17 17
+ 253 1
= 254 244
imp 255 89
all 256
imp 257 89
imp 258 108
all 259
all 260
* 204 146
+ 262 1
* 208 148
= 263 264
imp 265 89
all 266
imp 267 89
imp 223 268
imp 214 269
all 270
all 271
all 272
all 273
all 274
all 275
* 204 133
* 277 133
+ 278 1
* 208 135
* 280 135
= 279 281
imp 282 89
all 283
imp 284 89
imp 223 285
imp 214 286
all 287
all 288
all 289
all 290
all 291
all 292
+ 210 1
* 146 17
= 294 295
imp 296 89
all 297
imp 298 89
* 5 112
* 208 300
* 301 300
+ 302 1
* 5 17
* 127 304
* 305 304
= 303 306
imp 307 89
all 308
imp 309 89
imp 299 310
all 311
all 312
all 313
all 314
all 315
s 127
+ 317 1
= 318 112
imp 319 89
all 320
imp 321 89
s 133
+ 323 1
= 324 135
imp 325 89
all 326
imp 327 89
imp 108 328
imp 322 329
all 330
all 331
all 332
all 333
= 294 206
imp 335 89
all 336
imp 337 89
imp 285 223
imp 338 339
all 340
all 341
all 342
all 343
all 344
all 345
imp 346 89
imp 316 347
imp 348 89
imp 349 89
imp 293 350
imp 351 89
imp 352 89
imp 276 353
imp 354 89
hyp
mp 232 356 356
mp 276 356 356
mp 293 356 356
mp 316 356 356
mp 346 360 356
intro 361
mp 349 359 362
intro 363
mp 352 358 364
intro 365
mp 355 357 366
intro 367
intro 368
s 219
+ 370 1
= 371 216
imp 372 89
all 373
imp 374 89
imp 375 89
s 216
+ 377 1
= 378 5
imp 379 89
all 380
imp 381 89
imp 382 89
= 8 216
imp 384 89
all 385
imp 386 89
imp 383 387
* 127 1
* 389 1
spec 242 390 356
spec 388 219 391
s 281
+ 393 1
= 394 281
imp 395 89
all 396
imp 397 89
* 127 25
* 399 25
spec 172 400 356
= 394 278
imp 402 89
all 403
imp 404 89
s 278
+ 406 1
v n7
+ 208 112
* 408 409
* 410 409
= 407 411
imp 412 89
all 413
imp 414 89
+ 411 1
= 416 5
imp 417 89
all 418
imp 419 89
= 407 5
imp 421 89
all 422
imp 423 89
imp 420 424
imp 415 425
s 411
+ 427 1
= 428 17
imp 429 89
all 430
imp 431 89
= 428 5
imp 433 89
all 434
imp 435 89
imp 108 436
imp 432 437
all 438
s 400
spec 125 440 356
spec 439 281 441
spec 426 400 442
+ 219 210
s 51
* 445 264
+ 444 446
s 447
+ 448 1
= 449 278
imp 450 89
all 451
imp 452 89
= 394 448
imp 454 89
all 455
imp 456 89
+ 216 206
* 445 262
+ 458 459
s 460
= 407 461
imp 462 89
all 463
imp 464 89
+ 461 1
= 466 5
imp 467 89
all 468
imp 469 89
imp 470 424
imp 465 471
+ 390 295
* 127 70
* 445 474
+ 473 475
s 476
spec 439 477 441
spec 472 281 478
= 440 477
= 393 1
imp 481 424
spec 110 440 356
spec 482 477 483
* 1 127
* 1 485
* 17 127
* 1 487
* 17 487
+ 488 489
+ 488 490
+ 486 491
+ 51 492
= 1 448
= 448 1
+ 492 51
* 5 208
* 5 497
* 112 208
* 5 499
* 112 499
+ 500 501
+ 500 502
+ 498 503
+ 504 51
= 505 1
+ 51 491
+ 486 507
+ 51 1
+ 498 509
+ 498 1
+ 51 511
= 510 512
* 17 204
* 17 514
+ 515 8
+ 515 1
+ 5 517
= 516 518
all 519
spec 34 486 356
spec 520 51 521
spec 513 491 522
+ 491 51
+ 486 524
+ 503 51
+ 498 526
= 527 511
= 526 1
+ 51 490
+ 488 530
+ 500 509
+ 500 1
+ 51 533
= 532 534
* 127 204
* 17 536
+ 537 8
+ 537 1
+ 5 539
= 538 540
all 541
spec 34 488 356
spec 542 51 543
spec 535 490 544
+ 490 51
+ 488 546
+ 502 51
+ 500 548
= 549 533
= 548 1
+ 51 489
+ 488 552
spec 535 489 544
+ 489 51
+ 488 555
+ 501 51
+ 500 557
= 558 533
+ 501 1
+ 1 501
= 560 561
spec 15 489 356
spec 562 51 563
refl 556
law 565
subst 559 555 552 564 566
+ 502 1
+ 500 560
= 568 569
+ 537 5
+ 571 1
= 572 538
all 573
spec 23 488 356
spec 574 489 575
spec 570 51 576
subst 551 556 553 567 577
subst 551 553 530 554 578
refl 547
law 580
subst 550 546 530 579 581
+ 503 1
+ 500 568
= 583 584
spec 574 490 575
spec 585 51 586
subst 529 547 531 582 587
subst 529 531 507 545 588
refl 525
law 590
subst 528 524 507 589 591
+ 504 1
+ 498 583
= 593 594
+ 515 5
+ 596 1
= 597 516
all 598
spec 23 486 356
spec 599 491 600
spec 595 51 601
subst 506 525 508 592 602
subst 506 508 493 523 603
s 492
= 1 505
+ 492 0
s 607
+ 504 0
s 609
= 610 176
add0 492
law 612
refl 608
law 614
subst 611 607 492 613 615
addS 492 0
law 617
subst 506 608 605 616 618
refl 496
law 620
subst 606 496 605 619 621
= 448 176
= 447 1
+ 486 489
+ 488 488
+ 625 626
+ 498 501
+ 500 500
+ 628 629
= 630 1
+ 489 626
+ 486 632
+ 501 629
+ 498 634
= 635 511
= 634 1
+ 489 488
+ 488 638
+ 501 500
+ 500 640
= 641 533
spec 562 488 563
refl 639
law 644
subst 642 638 490 643 645
+ 501 533
= 647 569
* 127 536
+ 649 8
+ 649 1
+ 5 651
= 650 652
all 653
spec 34 489 356
spec 654 488 655
spec 648 488 656
subst 637 639 491 646 657
refl 633
law 659
subst 636 632 491 658 660
+ 628 1
+ 498 560
= 662 663
spec 599 489 600
spec 664 626 665
subst 631 633 492 661 666
+ 625 475
+ 628 446
= 669 662
= 446 1
+ 51 51
* 672 488
* 672 500
= 674 1
* 51 488
+ 676 676
* 51 500
+ 678 678
= 679 1
+ 488 676
+ 500 678
= 682 533
spec 56 488 356
refl 681
law 685
subst 683 676 488 684 686
+ 1 678
= 679 688
refl 677
law 690
subst 689 676 488 684 691
subst 680 681 626 687 692
* 672 1
+ 55 55
= 694 695
+ 51 5
* 697 1
+ 55 59
= 698 699
all 700
spec 80 51 356
spec 701 51 702
spec 696 488 703
subst 675 677 626 693 704
* 672 474
* 672 264
= 707 694
= 264 1
* 1 17
* 127 710
= 301 1
* 1 146
* 5 209
= 714 59
* 208 1
* 1 208
= 716 717
spec 66 127 356
spec 718 17 719
refl 713
law 721
subst 715 146 487 720 722
* 485 17
* 497 1
* 5 716
= 725 726
spec 86 1 356
spec 85 127 728
spec 727 17 729
* 389 17
* 218 112
* 1 112
= 732 733
spec 718 1 719
refl 731
law 736
subst 734 389 485 735 737
= 1 732
* 218 1
* 208 59
= 740 741
* 204 5
* 743 1
* 204 59
= 744 745
all 746
spec 86 127 356
spec 747 1 748
spec 742 17 749
subst 739 731 711 750 737
subst 712 731 724 738 751
subst 712 724 713 730 752
subst 712 713 488 723 753
= 264 716
* 112 1
= 756 733
spec 66 17 356
spec 757 1 758
refl 474
law 760
subst 755 70 710 759 761
subst 709 711 488 754 762
refl 706
law 764
subst 708 474 488 763 765
* 1 264
= 446 767
= 1 672
= 672 1
+ 51 0
s 771
= 772 176
add0 51
law 774
refl 772
law 776
subst 773 771 51 775 777
addS 51 0
law 779
subst 770 772 445 778 780
refl 672
law 782
subst 769 672 445 781 783
refl 475
law 785
subst 768 445 672 784 786
subst 671 706 673 766 787
subst 671 673 626 705 788
refl 668
law 790
subst 670 475 626 789 791
+ 1 446
= 447 793
= 444 1
+ 486 295
+ 498 210
= 797 511
= 210 1
* 487 17
* 499 112
= 801 1
* 17 146
* 112 209
= 804 756
refl 803
law 806
subst 805 146 487 720 807
* 499 1
* 112 716
= 809 810
* 127 5
* 812 1
* 127 59
= 813 814
all 815
spec 86 17 356
spec 816 127 817
spec 811 17 818
subst 802 803 489 808 819
= 210 733
refl 295
law 822
subst 821 146 487 720 823
subst 799 800 489 820 824
refl 796
law 826
subst 798 295 489 825 827
+ 1 210
= 444 829
= 219 1
* 485 1
* 497 5
= 833 1
* 1 389
* 5 218
= 836 59
refl 835
law 838
subst 837 389 485 735 839
spec 727 1 729
subst 834 835 486 840 841
= 219 64
refl 390
law 844
subst 843 389 485 735 845
subst 831 832 486 842 846
refl 473
law 848
subst 830 390 486 847 849
subst 795 796 625 828 850
refl 476
law 852
subst 794 473 625 851 853
subst 624 668 627 792 854
subst 624 627 492 667 855
refl 477
law 857
subst 623 476 492 856 858
subst 495 605 496 622 859
subst 495 496 493 604 860
subst 494 477 493 861 858
= 393 176
= 281 1
+ 485 487
* 865 42
+ 497 499
+ 5 112
* 867 868
= 869 1
+ 486 488
+ 871 490
+ 498 500
+ 873 1
+ 498 533
= 874 875
spec 599 488 600
spec 876 490 877
* 485 42
* 487 42
+ 879 880
* 497 868
* 499 868
+ 882 883
= 884 1
+ 871 880
+ 873 883
= 887 874
= 883 1
* 487 1
+ 890 800
* 499 5
+ 892 801
= 893 1
+ 488 800
+ 500 801
= 896 533
refl 895
law 898
subst 897 800 489 820 899
+ 1 801
= 893 901
= 892 1
* 17 485
* 112 497
= 905 1
* 710 127
* 300 1
* 5 756
= 908 909
spec 85 17 728
spec 910 127 911
* 70 127
* 148 208
= 914 717
refl 913
law 916
subst 915 70 710 759 917
= 1 914
* 148 1
* 112 59
= 920 921
spec 816 1 817
spec 922 127 923
subst 919 913 904 924 917
subst 906 913 907 918 925
subst 906 907 488 912 926
* 17 389
* 112 218
= 929 756
refl 928
law 931
subst 930 389 485 735 932
spec 811 1 818
subst 903 928 904 933 934
subst 903 904 488 927 935
refl 891
law 937
subst 902 890 488 936 938
subst 894 895 490 900 939
* 499 8
+ 892 809
= 941 942
* 536 8
* 536 5
* 536 1
+ 945 946
= 944 947
all 948
spec 74 487 356
spec 949 1 950
spec 943 17 951
subst 889 891 490 940 952
refl 886
law 954
subst 888 880 490 953 955
+ 1 883
= 884 957
= 882 1
+ 832 724
* 497 112
+ 833 961
= 962 1
+ 486 724
+ 498 961
= 965 511
= 961 1
subst 967 713 488 723 730
refl 964
law 969
subst 966 724 488 968 970
+ 1 961
= 962 972
refl 960
law 974
subst 973 832 486 842 975
subst 963 964 871 971 976
* 497 8
+ 833 725
= 978 979
* 514 8
* 514 5
* 514 1
+ 982 983
= 981 984
all 985
spec 74 485 356
spec 986 1 987
spec 980 17 988
subst 959 960 871 977 989
refl 881
law 991
subst 958 879 871 990 992
subst 885 886 872 956 993
* 867 1
+ 725 809
= 995 996
+ 514 5
* 998 1
+ 983 59
= 999 1000
all 1001
spec 80 485 356
spec 1002 487 1003
spec 997 42 1004
subst 870 881 872 994 1005
subst 870 872 492 878 1006
* 865 25
* 867 135
= 1009 995
+ 1 112
= 113 1011
spec 15 17 356
spec 1012 1 1013
refl 1008
law 1015
subst 1010 25 42 1014 1016
* 1 135
= 281 1018
= 280 1
* 127 42
* 208 868
= 1022 1
+ 389 146
+ 218 209
= 1025 1
+ 485 146
+ 497 209
+ 497 1
= 1028 1029
refl 1027
law 1031
subst 1030 146 487 720 1032
+ 1 209
= 1025 1034
refl 1024
law 1036
subst 1035 389 485 735 1037
subst 1026 1027 865 1033 1038
* 208 8
+ 218 716
= 1040 1041
* 204 8
* 204 1
+ 743 1044
= 1043 1045
all 1046
spec 74 127 356
spec 1047 1 1048
spec 1042 17 1049
subst 1023 1024 865 1039 1050
= 280 716
refl 399
law 1053
subst 1052 25 42 1014 1054
subst 1020 1021 865 1051 1055
refl 400
law 1057
subst 1019 399 865 1056 1058
subst 864 1008 866 1017 1059
subst 864 866 492 1007 1060
refl 440
law 1062
subst 863 400 492 1061 1063
subst 481 605 496 622 1064
subst 481 496 493 604 1065
subst 481 493 477 862 1066
mp 480 484 1067
mp 457 479 1068
+ 460 1
= 1070 278
imp 1071 89
all 1072
imp 1073 89
= 449 460
imp 1075 89
all 1076
imp 1077 89
* 408 112
* 1079 112
* 408 208
* 1081 208
+ 1080 1082
* 408 209
* 445 1084
+ 1083 1085
= 466 1086
imp 1087 89
all 1088
imp 1089 89
+ 1086 1
= 1091 5
imp 1092 89
all 1093
imp 1094 89
imp 1095 470
imp 1090 1096
s 1086
+ 1098 1
= 1099 17
imp 1100 89
all 1101
imp 1102 89
= 1099 5
imp 1104 89
all 1105
imp 1106 89
imp 108 1107
imp 1103 1108
all 1109
spec 125 477 356
spec 1110 447 1111
spec 1097 281 1112
+ 446 1
= 1114 459
imp 1115 89
all 1116
imp 1117 89
s 444
+ 1119 1
= 1120 458
imp 1121 89
all 1122
imp 1123 89
s 458
+ 1125 1
= 1126 1083
imp 1127 89
all 1128
imp 1129 89
+ 459 1
= 1131 5
imp 1132 89
all 1133
imp 1134 89
+ 1083 5
= 466 1136
imp 1137 89
all 1138
imp 1139 89
imp 1135 1140
imp 1130 1141
s 1083
+ 1143 1
v n8
* 1145 127
* 1146 127
* 1145 204
* 1148 204
+ 1147 1149
= 1144 1150
imp 1151 89
all 1152
imp 1153 89
+ 1083 17
s 1155
+ 1156 1
+ 1150 5
= 1157 1158
imp 1159 89
all 1160
imp 1161 89
imp 108 1162
imp 1154 1163
all 1164
s 1150
+ 1166 1
= 1167 112
imp 1168 89
all 1169
imp 1170 89
+ 1150 17
s 1172
+ 1173 1
= 1174 135
imp 1175 89
all 1176
imp 1177 89
imp 108 1178
imp 1171 1179
all 1180
all 1181
spec 333 473 356
spec 1182 444 1183
spec 1165 475 1184
spec 1142 446 1185
= 378 1080
imp 1187 89
all 1188
imp 1189 89
= 207 5
imp 1191 89
all 1192
imp 1193 89
+ 1080 5
= 1126 1195
imp 1196 89
all 1197
imp 1198 89
imp 1194 1199
imp 1190 1200
s 1080
+ 1202 1
= 1203 1147
imp 1204 89
all 1205
imp 1206 89
+ 1080 17
s 1208
+ 1209 1
+ 1147 5
= 1210 1211
imp 1212 89
all 1213
imp 1214 89
imp 108 1215
imp 1207 1216
all 1217
s 1147
+ 1219 1
= 1220 112
imp 1221 89
all 1222
imp 1223 89
+ 1147 17
s 1225
+ 1226 1
= 1227 135
imp 1228 89
all 1229
imp 1230 89
imp 108 1231
imp 1224 1232
all 1233
all 1234
spec 333 390 356
spec 1235 219 1236
spec 1218 295 1237
spec 1201 210 1238
mp 375 1239 356
mp 338 1240 356
mp 1124 1186 1241
+ 264 1
= 1243 262
imp 1244 89
all 1245
imp 1246 89
+ 445 1
= 1248 445
imp 1249 89
all 1250
imp 1251 89
= 263 5
imp 1253 89
all 1254
imp 1255 89
* 445 5
= 1131 1257
imp 1258 89
all 1259
imp 1260 89
imp 1256 1261
imp 1252 1262
* 445 17
+ 1264 1
= 1265 1257
imp 1266 89
all 1267
imp 1268 89
imp 108 1269
imp 1252 1270
all 1271
= 1248 112
imp 1273 89
all 1274
imp 1275 89
= 1265 148
imp 1277 89
all 1278
imp 1279 89
imp 108 1280
imp 1276 1281
all 1282
all 1283
spec 157 445 356
spec 1284 445 1285
spec 1272 474 1286
spec 1263 264 1287
spec 92 445 356
mp 1252 1288 1289
+ 219 1
= 1291 216
imp 1292 89
all 1293
imp 1294 89
= 207 1082
imp 1296 89
all 1297
imp 1298 89
* 408 5
* 1300 5
= 217 1301
imp 1302 89
all 1303
imp 1304 89
* 408 218
= 263 1306
imp 1307 89
all 1308
imp 1309 89
imp 1305 1310
imp 1299 1311
+ 1082 1
= 1313 1149
imp 1314 89
all 1315
imp 1316 89
* 408 17
* 1318 17
+ 1319 1
* 1145 5
* 1321 5
= 1320 1322
imp 1323 89
all 1324
imp 1325 89
* 208 17
* 408 1327
+ 1328 1
* 1145 743
= 1329 1330
imp 1331 89
all 1332
imp 1333 89
imp 1326 1334
imp 1317 1335
all 1336
+ 1149 1
v n9
* 1339 112
* 1340 112
= 1338 1341
imp 1342 89
all 1343
imp 1344 89
* 1145 17
* 1346 17
+ 1347 1
* 1339 5
* 1349 5
= 1348 1350
imp 1351 89
all 1352
imp 1353 89
* 1145 215
+ 1355 1
* 1339 148
= 1356 1357
imp 1358 89
all 1359
imp 1360 89
imp 1354 1361
imp 1345 1362
all 1363
all 1364
* 1339 127
* 1366 127
+ 1367 1
v n10
* 1369 112
* 1370 112
= 1368 1371
imp 1372 89
all 1373
imp 1374 89
* 1339 17
* 1376 17
+ 1377 1
* 1369 5
* 1379 5
= 1378 1380
imp 1381 89
all 1382
imp 1383 89
* 1339 146
+ 1385 1
* 1369 148
= 1386 1387
imp 1388 89
all 1389
imp 1390 89
imp 1384 1391
imp 1375 1392
all 1393
all 1394
all 1395
* 1369 127
* 1397 127
+ 1398 1
= 1399 210
imp 1400 89
all 1401
imp 1402 89
* 1369 17
* 1404 17
+ 1405 1
= 1406 219
imp 1407 89
all 1408
imp 1409 89
* 1369 146
+ 1411 1
= 1412 264
imp 1413 89
all 1414
imp 1415 89
imp 1410 1416
imp 1403 1417
all 1418
all 1419
all 1420
all 1421
spec 275 127 356
spec 1422 208 1423
spec 1396 17 1424
spec 1365 112 1425
spec 1337 1 1426
spec 1312 5 1427
mp 338 1428 356
= 1291 370
imp 1430 89
all 1431
imp 1432 89
= 217 377
imp 1434 89
all 1435
imp 1436 89
= 217 5
imp 1438 89
all 1439
imp 1440 89
imp 382 1441
imp 1437 1442
+ 1080 1
= 1444 17
imp 1445 89
all 1446
imp 1447 89
= 1444 5
imp 1449 89
all 1450
imp 1451 89
imp 108 1452
imp 1448 1453
all 1454
s 390
spec 125 390 356
spec 1455 1456 1457
spec 1443 219 1458
spec 102 390 356
mp 1433 1459 1460
mp 375 1461 356
mp 1295 1429 1462
mp 1247 1290 1463
mp 1118 1242 1464
mp 1078 1113 1465
= 447 281
= 460 1
imp 1468 1095
spec 110 447 356
spec 1469 281 1470
= 1 278
= 278 1
+ 514 536
+ 17 127
* 1474 1475
= 1476 1
+ 873 502
+ 515 537
+ 1479 1
+ 515 539
= 1480 1481
* 112 408
* 112 1483
+ 1484 5
+ 1485 1
+ 1484 8
= 1486 1487
all 1488
spec 23 498 356
spec 1489 500 1490
spec 1482 502 1491
* 514 1475
* 536 1475
+ 1493 1494
= 1495 1
+ 1479 1494
= 1497 1480
= 1494 1
* 536 17
* 536 127
+ 1500 1501
= 1502 1
+ 537 1501
= 1504 539
= 1501 1
* 127 205
= 1507 389
* 1 204
= 1044 1509
spec 66 208 356
spec 1510 112 1511
refl 804
law 1513
subst 1508 209 499 1512 1514
* 127 1044
= 946 1516
all 742
spec 86 112 356
spec 1518 208 1519
spec 1517 112 1520
subst 1506 804 501 1515 1521
refl 896
law 1523
subst 1505 801 501 1522 1524
+ 1 1501
= 1502 1526
= 1500 1
* 127 514
= 1529 1
* 300 208
= 890 928
all 922
spec 86 5 356
spec 1533 112 1534
spec 1532 208 1535
* 146 204
= 1537 1509
= 389 485
spec 66 112 356
spec 1539 5 1540
refl 914
law 1542
subst 1538 148 300 1541 1543
= 1 1537
* 146 1
= 1546 474
spec 1518 5 1519
spec 1547 208 1548
subst 1545 914 905 1549 1543
subst 1530 914 1531 1544 1550
subst 1530 1531 500 1536 1551
* 127 215
= 1553 389
spec 1510 5 1511
refl 929
law 1556
subst 1554 218 497 1555 1557
spec 1517 5 1520
subst 1528 929 905 1558 1559
subst 1528 905 500 1552 1560
refl 893
law 1562
subst 1527 892 500 1561 1563
subst 1503 896 502 1525 1564
* 536 25
+ 1500 946
= 1566 1567
* 208 408
* 1569 8
* 1569 5
* 1569 1
+ 1571 1572
= 1570 1573
all 1574
spec 74 499 356
spec 1575 5 1576
spec 1568 112 1577
subst 1499 893 502 1565 1578
refl 887
law 1580
subst 1498 883 502 1579 1581
+ 1 1494
= 1495 1583
= 1493 1
* 514 17
* 514 127
+ 1586 1587
= 1588 1
+ 515 1587
= 1590 517
= 1587 1
* 17 205
= 1593 70
refl 714
law 1595
subst 1594 209 499 1512 1596
* 17 1044
= 983 1598
spec 1533 208 1534
spec 1599 112 1600
subst 1592 714 500 1597 1601
refl 965
law 1603
subst 1591 961 500 1602 1604
+ 1 1587
= 1588 1606
= 1586 1
* 17 215
= 1609 70
refl 836
law 1611
subst 1610 218 497 1555 1612
spec 1599 5 1600
subst 1608 836 498 1613 1614
refl 962
law 1616
subst 1607 833 498 1615 1617
subst 1589 965 873 1605 1618
* 514 25
+ 1586 983
= 1620 1621
* 1483 8
* 1483 5
* 1483 1
+ 1624 1625
= 1623 1626
all 1627
spec 74 497 356
spec 1628 5 1629
spec 1622 112 1630
subst 1585 962 873 1619 1631
refl 884
law 1633
subst 1584 882 873 1632 1634
subst 1496 887 1478 1582 1635
* 1474 1
+ 983 946
= 1637 1638
+ 1483 5
* 1640 1
+ 1625 59
= 1641 1642
all 1643
spec 80 497 356
spec 1644 499 1645
spec 1639 868 1646
subst 1477 884 1478 1636 1647
subst 1477 1478 504 1492 1648
* 1474 133
= 1650 1637
+ 1 127
= 128 1652
spec 15 112 356
spec 1653 5 1654
refl 1009
law 1656
subst 1651 135 868 1655 1657
* 1 133
= 278 1659
= 277 1
* 204 1475
= 1662 1
+ 215 205
= 1664 1
+ 514 205
+ 514 1
= 1666 1667
refl 1028
law 1669
subst 1668 209 499 1512 1670
+ 1 205
= 1664 1672
refl 1025
law 1674
subst 1673 218 497 1555 1675
subst 1665 1028 867 1671 1676
* 204 25
+ 215 1044
= 1678 1679
* 408 8
* 408 1
+ 1300 1682
= 1681 1683
all 1684
spec 74 208 356
spec 1685 5 1686
spec 1680 112 1687
subst 1663 1025 867 1677 1688
= 277 1044
refl 280
law 1691
subst 1690 135 868 1655 1692
subst 1661 1022 867 1689 1693
refl 281
law 1695
subst 1660 280 867 1694 1696
subst 1473 1009 869 1658 1697
subst 1473 869 504 1649 1698
subst 1472 281 504 1699 1696
+ 515 649
+ 537 537
+ 1701 1702
= 1703 1
+ 649 1702
+ 515 1705
= 1706 517
= 1705 1
+ 649 537
+ 537 1709
= 1710 539
+ 1 649
= 651 1712
spec 15 501 356
spec 1713 500 1714
refl 641
law 1716
subst 1711 640 502 1715 1717
+ 649 539
+ 537 651
= 1719 1720
* 208 1569
+ 1722 8
+ 1722 1
+ 5 1724
= 1723 1725
all 1726
spec 34 501 356
spec 1727 500 1728
spec 1721 500 1729
subst 1708 641 503 1718 1730
refl 635
law 1732
subst 1707 634 503 1731 1733
+ 1701 1
+ 515 651
= 1735 1736
spec 1489 501 1490
spec 1737 629 1738
subst 1704 635 504 1734 1739
+ 1701 459
= 1741 1735
= 459 1
* 672 537
= 1744 1
* 51 537
+ 1746 1746
= 1747 1
+ 537 1746
= 1749 539
spec 56 500 356
refl 682
law 1752
subst 1750 678 500 1751 1753
+ 1 1746
= 1747 1755
refl 679
law 1757
subst 1756 678 500 1751 1758
subst 1748 682 629 1754 1759
spec 696 500 703
subst 1745 679 629 1760 1761
* 672 262
= 1763 694
= 262 1
* 204 487
= 1766 1
* 215 127
= 1768 485
refl 732
law 1770
subst 1769 218 497 1555 1771
= 1 1768
* 215 1
* 204 70
= 1774 1775
* 1300 1
* 408 59
= 1777 1778
all 1779
spec 86 208 356
spec 1780 5 1781
spec 1776 112 1782
subst 1773 732 301 1783 1771
subst 1767 732 961 1772 1784
subst 1767 961 714 1601 1785
subst 1767 714 500 1597 1786
= 262 1044
refl 264
law 1789
subst 1788 148 300 1541 1790
subst 1765 301 500 1787 1791
refl 707
law 1793
subst 1764 264 500 1792 1794
* 1 262
= 459 1796
refl 446
law 1798
subst 1797 445 672 784 1799
subst 1743 707 674 1795 1800
subst 1743 674 629 1762 1801
refl 669
law 1803
subst 1742 446 629 1802 1804
+ 1 459
= 460 1806
= 458 1
+ 515 206
= 1809 517
= 206 1
= 206 485
refl 210
law 1813
subst 1812 209 499 1512 1814
subst 1811 801 501 1522 1815
refl 797
law 1817
subst 1810 210 501 1816 1818
+ 1 206
= 458 1820
= 216 1
= 216 710
refl 219
law 1824
subst 1823 218 497 1555 1825
subst 1822 833 498 1615 1826
refl 444
law 1828
subst 1821 219 498 1827 1829
subst 1808 797 628 1819 1830
refl 447
law 1832
subst 1807 444 628 1831 1833
subst 1468 669 630 1805 1834
subst 1468 630 504 1740 1835
subst 1468 504 281 1700 1836
mp 1467 1471 1837
mp 1074 1466 1838
mp 453 1069 1839
mp 405 443 1840
mp 285 1841 356
mp 398 401 1842
intro 1843
mp 376 392 1844
intro 1845
intro 1846
gen 1847
gen 1848
gen 1849
gen 1850
gen 1851
gen 1852
mp 346 369 1853
intro 1854
+ 317 17
+ 1856 1
= 1857 135
imp 1858 89
all 1859
imp 1860 89
= 324 1856
imp 1862 89
all 1863
imp 1864 89
s 409
+ 1866 1
s 208
+ 1868 112
= 1867 1869
imp 1870 89
all 1871
imp 1872 89
+ 1869 1
= 1874 5
imp 1875 89
all 1876
imp 1877 89
= 1867 5
imp 1879 89
all 1880
imp 1881 89
imp 1878 1882
imp 1873 1883
+ 204 127
s 1885
+ 1886 1
= 1887 17
imp 1888 89
all 1889
imp 1890 89
= 1887 5
imp 1892 89
all 1893
imp 1894 89
imp 108 1895
imp 1891 1896
all 1897
s 112
+ 1899 5
s 135
spec 125 1901 356
spec 1898 1900 1902
spec 1884 25 1903
= 1901 1900
= 323 1
imp 1906 1882
spec 110 1901 356
spec 1907 1900 1908
= 1 1856
s 128
= 318 1911
spec 11 112 356
spec 1912 5 1913
refl 1900
law 1915
subst 1910 1900 1901 1914 1916
mp 1905 1909 1917
mp 1865 1904 1918
+ 1868 1
= 1920 127
imp 1921 89
all 1922
imp 1923 89
+ 127 5
= 1874 1925
imp 1926 89
all 1927
imp 1928 89
imp 121 1929
imp 1924 1930
s 204
+ 1932 1
= 1933 208
imp 1934 89
all 1935
imp 1936 89
+ 1932 17
+ 1938 1
+ 208 5
= 1939 1940
imp 1941 89
all 1942
imp 1943 89
imp 108 1944
imp 1937 1945
all 1946
s 408
+ 1948 1
= 1949 112
imp 1950 89
all 1951
imp 1952 89
+ 1948 17
+ 1954 1
= 1955 135
imp 1956 89
all 1957
imp 1958 89
imp 108 1959
imp 1953 1960
all 1961
all 1962
spec 144 1899 356
spec 1963 17 1964
spec 1947 5 1965
spec 1931 1 1966
mp 322 1967 356
mp 108 1968 356
mp 1861 1919 1969
intro 1970
intro 1971
gen 1972
gen 1973
gen 1974
gen 1975
mp 334 1855 1976
intro 1977
* 244 210
+ 1979 1
= 1980 306
imp 1981 89
all 1982
imp 1983 89
= 303 1979
imp 1985 89
all 1986
imp 1987 89
* 1766 487
+ 1989 1
* 253 206
= 1990 1991
imp 1992 89
all 1993
imp 1994 89
+ 1991 1
= 1996 5
imp 1997 89
all 1998
imp 1999 89
= 1990 5
imp 2001 89
all 2002
imp 2003 89
imp 2000 2004
imp 1995 2005
* 112 64
* 2007 64
* 408 499
* 2009 499
+ 2010 1
= 2011 17
imp 2012 89
all 2013
imp 2014 89
= 2011 5
imp 2016 89
all 2017
imp 2018 89
imp 108 2019
imp 2015 2020
all 2021
* 1 1
* 2023 295
* 711 710
spec 125 2025 356
spec 2022 2024 2026
spec 2006 2008 2027
= 2025 2024
= 302 1
imp 2030 2004
spec 110 2025 356
spec 2031 2024 2032
* 1 489
* 1 2034
= 1 1979
= 1979 1
* 2023 489
* 244 1
* 5 59
= 2039 2040
spec 85 1 728
spec 2041 489 2042
= 1979 2039
refl 2024
law 2045
subst 2044 295 489 825 2046
subst 2037 2038 2035 2043 2047
subst 2036 2024 2035 2048 2046
* 488 710
* 500 300
= 2051 1
* 487 710
* 1 2053
* 499 300
* 5 2055
= 2056 59
= 2055 1
* 17 488
* 112 500
= 2060 1
* 710 487
spec 910 487 911
* 70 487
* 148 499
* 1 499
= 2065 2066
refl 2064
law 2068
subst 2067 70 710 759 2069
= 1 2065
spec 922 487 923
subst 2071 2064 2059 2072 2069
subst 2061 2064 2062 2070 2073
subst 2061 2062 2034 2063 2074
* 17 711
* 112 301
= 2077 756
refl 2076
law 2079
subst 2078 711 488 754 2080
spec 811 710 818
subst 2058 2076 2059 2081 2082
subst 2058 2059 2034 2075 2083
refl 2054
law 2085
subst 2057 2053 2034 2084 2086
* 500 1
* 5 809
= 2088 2089
spec 85 487 728
spec 2090 710 2091
subst 2052 2054 2035 2087 2092
* 1 300
= 302 2094
refl 2025
law 2096
subst 2095 711 488 754 2097
subst 2030 2050 2035 2093 2098
subst 2030 2035 2024 2049 2099
mp 2029 2033 2100
mp 1988 2028 2101
* 244 295
+ 2103 1
= 2104 306
imp 2105 89
all 2106
imp 2107 89
= 1980 2103
imp 2109 89
all 2110
imp 2111 89
* 253 210
= 1996 2113
imp 2114 89
all 2115
imp 2116 89
+ 2113 1
= 2118 5
imp 2119 89
all 2120
imp 2121 89
imp 2122 2000
imp 2117 2123
* 112 112
* 2125 1082
+ 2126 1
= 2127 17
imp 2128 89
all 2129
imp 2130 89
= 2127 5
imp 2132 89
all 2133
imp 2134 89
imp 108 2135
imp 2131 2136
all 2137
* 148 5
* 2023 2139
spec 125 2024 356
spec 2138 2140 2141
spec 2124 2008 2142
+ 244 1
= 2144 244
imp 2145 89
all 2146
imp 2147 89
= 254 253
imp 2149 89
all 2150
imp 2151 89
* 253 5
= 1996 2153
imp 2154 89
all 2155
imp 2156 89
imp 1194 2157
imp 2152 2158
+ 2125 1
= 2160 2125
imp 2161 89
all 2162
imp 2163 89
* 2125 17
+ 2165 1
* 2125 5
= 2166 2167
imp 2168 89
all 2169
imp 2170 89
imp 108 2171
imp 2164 2172
all 2173
* 127 127
+ 2175 1
= 2176 112
imp 2177 89
all 2178
imp 2179 89
* 2175 17
+ 2181 1
= 2182 148
imp 2183 89
all 2184
imp 2185 89
imp 108 2186
imp 2180 2187
all 2188
all 2189
spec 157 2023 356
spec 2190 2023 2191
spec 2174 295 2192
spec 2159 2139 2193
spec 92 2023 356
mp 2148 2194 2195
mp 299 2196 356
mp 2112 2143 2197
= 2140 2008
= 2103 1
imp 2200 2122
spec 110 2140 356
spec 2201 2008 2202
* 5 300
* 1 2204
* 1 2205
= 1 306
= 306 1
* 2094 64
* 5 487
* 2210 304
= 2211 1
* 300 64
* 1 2213
* 487 304
* 5 2215
= 2216 59
= 2215 1
* 5 2094
* 17 2210
= 2220 1
* 64 300
* 304 1
* 5 70
= 2223 2224
spec 85 5 728
spec 2225 300 2226
* 59 300
* 69 487
= 2229 488
= 70 710
spec 66 5 356
spec 2231 1 2232
refl 2228
law 2234
subst 2230 59 64 2233 2235
= 1 2229
spec 1533 1 1534
spec 84 300 2238
subst 2237 2228 2219 2239 2235
subst 2221 2228 2222 2236 2240
subst 2221 2222 2205 2227 2241
* 5 2007
* 17 305
= 2244 70
= 305 1
* 1 148
* 5 146
= 2248 59
refl 2247
law 2250
subst 2249 148 300 1541 2251
* 733 5
* 5 127
* 2254 1
* 5 389
= 2255 2256
spec 85 112 728
spec 2257 5 2258
* 756 5
* 812 17
= 2261 710
spec 1539 1 1540
refl 2260
law 2264
subst 2262 756 733 2263 2265
= 1 2261
spec 1518 1 1519
spec 815 5 2268
subst 2267 2260 2007 2269 2265
subst 2246 2260 2253 2266 2270
subst 2246 2253 2247 2259 2271
subst 2246 2247 2094 2252 2272
refl 2243
law 2274
subst 2245 2007 2094 2273 2275
spec 1532 64 1535
subst 2218 2243 2219 2276 2277
subst 2218 2219 2205 2242 2278
refl 2214
law 2280
subst 2217 2213 2205 2279 2281
* 2210 1
* 5 890
= 2283 2284
spec 85 300 728
spec 2285 64 2286
subst 2212 2214 2206 2282 2287
* 1 304
= 306 2289
refl 2008
law 2291
subst 2290 2007 2094 2273 2292
subst 2208 2209 2206 2288 2293
subst 2207 2008 2206 2294 2292
* 2023 2204
spec 2041 2204 2042
= 2103 2039
= 295 1
* 300 5
= 800 1
* 5 148
= 803 70
refl 2302
law 2304
subst 2303 148 300 1541 2305
spec 1532 5 1535
subst 2301 2302 2204 2306 2307
= 295 710
refl 2139
law 2310
subst 2309 148 300 1541 2311
subst 2299 2300 2204 2308 2312
refl 2140
law 2314
subst 2298 2139 2204 2313 2315
subst 2200 2296 2206 2297 2316
subst 2200 2206 2008 2295 2317
mp 2199 2203 2318
mp 2108 2198 2319
mp 1984 2102 2320
intro 2321
gen 2322
gen 2323
gen 2324
gen 2325
gen 2326
mp 316 1978 2327
intro 2328
+ 206 216
+ 2330 459
+ 2331 1
= 2332 281
imp 2333 89
all 2334
imp 2335 89
= 279 2331
imp 2337 89
all 2338
imp 2339 89
+ 1082 1080
+ 2341 1085
= 416 2342
imp 2343 89
all 2344
imp 2345 89
+ 2342 1
= 2347 5
imp 2348 89
all 2349
imp 2350 89
imp 2351 420
imp 2346 2352
* 1145 1885
* 2354 1885
+ 2355 1
= 2356 17
imp 2357 89
all 2358
imp 2359 89
= 2356 5
imp 2361 89
all 2362
imp 2363 89
imp 108 2364
imp 2360 2365
all 2366
+ 210 219
+ 2368 446
spec 125 281 356
spec 2367 2369 2370
spec 2353 400 2371
= 281 2369
imp 1473 420
spec 110 281 356
spec 2374 2369 2375
= 1 2331
= 2331 1
= 2331 1806
= 2330 1
+ 501 498
spec 1713 498 1714
+ 501 219
+ 649 216
= 2384 651
refl 2383
law 2386
subst 2385 219 498 1827 2387
+ 1 216
= 2330 2389
refl 2368
law 2391
subst 2390 210 501 1816 2392
subst 2380 2383 2381 2388 2393
subst 2380 2381 628 2382 2394
refl 2369
law 2396
subst 2379 2368 628 2395 2397
subst 2378 669 630 1805 2398
subst 2378 630 504 1740 2399
subst 2377 2369 504 2400 2397
subst 1473 504 2369 2401 1699
mp 2373 2376 2402
mp 2340 2372 2403
+ 2369 1
= 2405 281
imp 2406 89
all 2407
imp 2408 89
= 2332 2369
imp 2410 89
all 2411
imp 2412 89
= 2347 2331
imp 2414 89
all 2415
imp 2416 89
= 2332 5
imp 2418 89
all 2419
imp 2420 89
imp 2421 2351
imp 2417 2422
+ 1149 1147
* 1145 205
* 445 2425
+ 2424 2426
+ 2427 1
= 2428 17
imp 2429 89
all 2430
imp 2431 89
= 2428 5
imp 2433 89
all 2434
imp 2435 89
imp 108 2436
imp 2432 2437
all 2438
+ 295 390
+ 2440 475
spec 125 2369 356
spec 2439 2441 2442
spec 2423 400 2443
= 1131 446
imp 2445 89
all 2446
imp 2447 89
+ 2330 1
= 2449 2368
imp 2450 89
all 2451
imp 2452 89
+ 2341 1
= 2454 2330
imp 2455 89
all 2456
imp 2457 89
+ 1085 1
= 2459 5
imp 2460 89
all 2461
imp 2462 89
+ 2330 5
= 2347 2464
imp 2465 89
all 2466
imp 2467 89
imp 2463 2468
imp 2458 2469
+ 2424 1
= 2471 2341
imp 2472 89
all 2473
imp 2474 89
+ 2424 17
+ 2476 1
+ 2341 5
= 2477 2478
imp 2479 89
all 2480
imp 2481 89
imp 108 2482
imp 2475 2483
all 2484
* 1339 408
* 2486 408
* 1339 208
* 2488 208
+ 2487 2489
+ 2490 1
= 2491 112
imp 2492 89
all 2493
imp 2494 89
+ 2490 17
+ 2496 1
= 2497 135
imp 2498 89
all 2499
imp 2500 89
imp 108 2501
imp 2495 2502
all 2503
all 2504
spec 144 2368 356
spec 2505 2440 2506
spec 2485 446 2507
spec 2470 475 2508
= 1313 206
imp 2510 89
all 2511
imp 2512 89
+ 206 5
= 2454 2514
imp 2515 89
all 2516
imp 2517 89
imp 1452 2518
imp 2513 2519
= 1338 1082
imp 2521 89
all 2522
imp 2523 89
+ 1149 17
+ 2525 1
+ 1082 5
= 2526 2527
imp 2528 89
all 2529
imp 2530 89
imp 108 2531
imp 2524 2532
all 2533
+ 2487 1
= 2535 112
imp 2536 89
all 2537
imp 2538 89
+ 2487 17
+ 2540 1
= 2541 135
imp 2542 89
all 2543
imp 2544 89
imp 108 2545
imp 2539 2546
all 2547
all 2548
spec 144 210 356
spec 2549 295 2550
spec 2534 219 2551
spec 2520 390 2552
mp 214 2553 356
mp 223 2554 356
mp 2453 2509 2555
+ 1084 1
= 2557 5
imp 2558 89
all 2559
imp 2560 89
= 2459 1257
imp 2562 89
all 2563
imp 2564 89
imp 2561 2565
imp 1252 2566
spec 1272 264 1286
spec 2567 474 2568
mp 1252 2569 1289
* 743 5
= 1444 2571
imp 2572 89
all 2573
imp 2574 89
* 204 812
= 2557 2576
imp 2577 89
all 2578
imp 2579 89
imp 2575 2580
imp 2513 2581
= 1348 1301
imp 2583 89
all 2584
imp 2585 89
= 1356 1306
imp 2587 89
all 2588
imp 2589 89
imp 2586 2590
imp 2524 2591
all 2592
* 1145 112
* 2594 112
= 2535 2595
imp 2596 89
all 2597
imp 2598 89
= 1378 1322
imp 2600 89
all 2601
imp 2602 89
* 1339 1318
+ 2604 1
* 1145 148
= 2605 2606
imp 2607 89
all 2608
imp 2609 89
imp 2603 2610
imp 2599 2611
all 2612
all 2613
= 1399 1341
imp 2615 89
all 2616
imp 2617 89
= 1406 1350
imp 2619 89
all 2620
imp 2621 89
= 1412 1357
imp 2623 89
all 2624
imp 2625 89
imp 2622 2626
imp 2618 2627
all 2628
all 2629
all 2630
v n11
* 2632 127
* 2633 127
+ 2634 1
= 2635 210
imp 2636 89
all 2637
imp 2638 89
* 2632 17
* 2640 17
+ 2641 1
= 2642 219
imp 2643 89
all 2644
imp 2645 89
* 2632 146
+ 2647 1
= 2648 264
imp 2649 89
all 2650
imp 2651 89
imp 2646 2652
imp 2639 2653
all 2654
all 2655
all 2656
all 2657
spec 275 208 356
spec 2658 127 2659
spec 2631 112 2660
spec 2614 17 2661
spec 2593 5 2662
spec 2582 1 2663
mp 214 2664 356
mp 223 2665 356
mp 268 2570 2666
mp 2448 2556 2667
mp 2413 2444 2668
= 2441 400
= 2369 1
imp 2671 2421
spec 110 2441 356
spec 2672 400 2673
= 1 281
subst 2675 400 492 1061 1058
= 2369 793
= 2368 1
+ 489 486
spec 562 486 563
+ 489 390
= 2383 560
refl 2681
law 2683
subst 2682 390 486 847 2684
+ 1 219
= 2368 2686
refl 2440
law 2688
subst 2687 295 489 825 2689
subst 2678 2681 2679 2685 2690
subst 2678 2679 625 2680 2691
refl 2441
law 2693
subst 2677 2440 625 2692 2694
subst 2671 668 627 792 2695
subst 2671 627 492 667 2696
subst 2671 492 400 2676 2697
mp 2670 2674 2698
mp 2409 2669 2699
mp 2336 2404 2700
intro 2701
intro 2702
gen 2703
gen 2704
gen 2705
gen 2706
gen 2707
gen 2708
mp 293 2329 2709
intro 2710
* 262 262
+ 2712 1
* 264 264
= 2713 2714
imp 2715 89
all 2716
imp 2717 89
* 1084 1084
+ 2719 1
= 2720 244
imp 2721 89
all 2722
imp 2723 89
imp 2724 2561
spec 260 264 356
spec 2725 474 2726
* 206 216
+ 2728 1
= 2729 2714
imp 2730 89
all 2731
imp 2732 89
= 2713 2728
imp 2734 89
all 2735
imp 2736 89
* 1082 1080
= 2720 2738
imp 2739 89
all 2740
imp 2741 89
+ 2738 1
= 2743 5
imp 2744 89
all 2745
imp 2746 89
= 2720 5
imp 2748 89
all 2749
imp 2750 89
imp 2747 2751
imp 2742 2752
* 474 474
* 2425 2425
+ 2755 1
= 2756 17
imp 2757 89
all 2758
imp 2759 89
= 2756 5
imp 2761 89
all 2762
imp 2763 89
imp 108 2764
imp 2760 2765
all 2766
* 210 219
spec 125 2714 356
spec 2767 2768 2769
spec 2753 2754 2770
= 2714 2768
= 2712 1
imp 2773 2751
spec 110 2714 356
spec 2774 2768 2775
* 208 208
* 112 2777
* 112 2778
* 5 2779
* 5 2780
= 1 2728
= 2728 1
* 501 498
* 649 515
= 2785 1
* 5 2778
* 5 2787
* 112 2788
* 204 204
* 127 2790
* 17 2791
* 17 2792
* 127 2793
= 2794 1
* 112 2787
* 5 2796
* 127 2792
* 17 2798
= 2799 70
= 2798 1
* 300 2778
spec 1532 2778 1535
* 148 2778
* 146 2791
* 1 2791
= 2805 2806
refl 2804
law 2808
subst 2807 148 300 1541 2809
= 1 2805
spec 1547 2778 1548
subst 2811 2804 2796 2812 2809
subst 2801 2804 2802 2810 2813
subst 2801 2802 2780 2803 2814
refl 2797
law 2816
subst 2800 2796 2780 2815 2817
* 300 2787
spec 1532 2787 1535
* 148 2787
* 146 2792
* 1 2792
= 2822 2823
refl 2821
law 2825
subst 2824 148 300 1541 2826
= 1 2822
spec 1547 2787 1548
subst 2828 2821 2789 2829 2826
subst 2795 2821 2819 2827 2830
subst 2795 2819 2797 2820 2831
subst 2795 2797 2781 2818 2832
* 499 498
* 112 2834
* 536 515
* 127 2836
= 2837 389
= 2836 1
* 5 2777
* 5 2840
* 112 2841
* 17 2790
* 17 2843
* 127 2844
= 2845 1
* 112 2840
* 5 2847
* 127 2843
* 17 2849
= 2850 70
= 2849 1
* 300 2777
spec 1532 2777 1535
* 148 2777
* 146 2790
* 1 2790
= 2856 2857
refl 2855
law 2859
subst 2858 148 300 1541 2860
= 1 2856
spec 1547 2777 1548
subst 2862 2855 2847 2863 2860
subst 2852 2855 2853 2861 2864
subst 2852 2853 2787 2854 2865
refl 2848
law 2867
subst 2851 2847 2787 2866 2868
* 300 2840
spec 1532 2840 1535
* 148 2840
* 146 2843
* 1 2843
= 2873 2874
refl 2872
law 2876
subst 2875 148 300 1541 2877
= 1 2873
spec 1547 2840 1548
subst 2879 2872 2842 2880 2877
subst 2846 2872 2870 2878 2881
subst 2846 2870 2848 2871 2882
subst 2846 2848 2788 2869 2883
* 208 498
* 112 2885
* 204 515
* 127 2887
= 2888 389
= 2887 1
* 208 497
* 5 2891
* 204 514
* 17 2893
= 2894 70
= 2893 1
* 497 208
spec 1599 208 1600
* 218 208
* 215 204
= 2900 1509
refl 2899
law 2902
subst 2901 218 497 1555 2903
= 1 2900
spec 1776 208 1782
subst 2905 2899 2891 2906 2903
subst 2896 2899 2897 2904 2907
subst 2896 2897 2840 2898 2908
refl 2892
law 2910
subst 2895 2891 2840 2909 2911
* 497 497
spec 1599 497 1600
* 218 497
* 215 514
* 1 514
= 2916 2917
refl 2915
law 2919
subst 2918 218 497 1555 2920
= 1 2916
spec 1776 497 1782
subst 2922 2915 2885 2923 2920
subst 2890 2915 2913 2921 2924
subst 2890 2913 2892 2914 2925
subst 2890 2892 2841 2912 2926
refl 2886
law 2928
subst 2889 2885 2841 2927 2929
spec 1517 498 1520
subst 2839 2886 2842 2930 2931
subst 2839 2842 2788 2884 2932
refl 2835
law 2934
subst 2838 2834 2788 2933 2935
* 649 1
* 127 946
= 2937 2938
spec 1518 499 1519
spec 2939 498 2940
subst 2786 2835 2789 2936 2941
subst 2786 2789 2781 2833 2942
* 501 219
* 649 216
= 2945 2937
refl 2944
law 2947
subst 2946 219 498 1827 2948
* 1 216
= 2728 2950
refl 2768
law 2952
subst 2951 210 501 1816 2953
subst 2783 2944 2784 2949 2954
subst 2783 2784 2781 2943 2955
subst 2782 2768 2781 2956 2953
* 500 500
* 537 537
= 2959 1
* 499 500
* 5 2961
* 536 537
* 17 2963
= 2964 70
= 2963 1
* 208 500
* 112 2967
* 204 537
* 127 2969
= 2970 389
= 2969 1
* 208 499
* 5 2973
* 204 536
* 17 2975
= 2976 70
= 2975 1
* 499 208
spec 1517 208 1520
* 209 208
* 205 204
= 2982 1509
refl 2981
law 2984
subst 2983 209 499 1512 2985
= 1 2982
* 205 1
* 204 389
= 2988 2989
spec 1780 112 1781
spec 2990 208 2991
subst 2987 2981 2973 2992 2985
subst 2978 2981 2979 2986 2993
subst 2978 2979 2778 2980 2994
refl 2974
law 2996
subst 2977 2973 2778 2995 2997
* 497 499
spec 1599 499 1600
* 218 499
* 215 536
* 1 536
= 3002 3003
refl 3001
law 3005
subst 3004 218 497 1555 3006
= 1 3002
spec 1776 499 1782
subst 3008 3001 2967 3009 3006
subst 2972 3001 2999 3007 3010
subst 2972 2999 2974 3000 3011
subst 2972 2974 2787 2998 3012
refl 2968
law 3014
subst 2971 2967 2787 3013 3015
spec 1517 500 1520
subst 2966 2968 2796 3016 3017
subst 2966 2796 2780 2815 3018
refl 2962
law 3020
subst 2965 2961 2780 3019 3021
* 537 1
* 17 946
= 3023 3024
spec 1533 499 1534
spec 3025 500 3026
subst 2960 2962 2781 3022 3027
* 500 264
* 537 262
= 3030 3023
refl 3029
law 3032
subst 3031 264 500 1792 3033
= 2712 1796
refl 2714
law 3036
subst 3035 264 500 1792 3037
subst 2773 3029 2958 3034 3038
subst 2773 2958 2781 3028 3039
subst 2773 2781 2768 2957 3040
mp 2772 2776 3041
mp 2737 2771 3042
+ 2768 1
= 3044 2714
imp 3045 89
all 3046
imp 3047 89
= 2729 2768
imp 3049 89
all 3050
imp 3051 89
= 2743 2728
imp 3053 89
all 3054
imp 3055 89
= 2729 5
imp 3057 89
all 3058
imp 3059 89
imp 3060 2747
imp 3056 3061
* 1149 1147
+ 3063 1
= 3064 17
imp 3065 89
all 3066
imp 3067 89
= 3064 5
imp 3069 89
all 3070
imp 3071 89
imp 108 3072
imp 3068 3073
all 3074
* 295 390
spec 125 2768 356
spec 3075 3076 3077
spec 3062 2754 3078
* 206 5
= 2743 3080
imp 3081 89
all 3082
imp 3083 89
imp 1452 3084
imp 2513 3085
* 1149 17
+ 3087 1
* 1082 5
= 3088 3089
imp 3090 89
all 3091
imp 3092 89
imp 108 3093
imp 2524 3094
all 3095
* 2487 17
+ 3097 1
= 3098 148
imp 3099 89
all 3100
imp 3101 89
imp 108 3102
imp 2539 3103
all 3104
all 3105
spec 157 210 356
spec 3106 295 3107
spec 3096 219 3108
spec 3086 390 3109
mp 214 3110 356
mp 223 3111 356
mp 3052 3079 3112
= 3076 2754
= 2768 1
imp 3115 3060
spec 110 3076 356
spec 3116 2754 3117
* 17 2175
* 17 3119
* 1 3120
* 1 3121
= 1 2714
= 2714 1
* 488 488
= 2958 1
* 487 488
* 1 3127
= 2962 59
= 2961 1
* 1 3119
* 17 3131
= 2796 1
* 710 3119
spec 910 3119 911
* 70 3119
* 1 2778
= 2804 3137
refl 3136
law 3139
subst 3138 70 710 759 3140
= 1 2804
spec 922 3119 923
subst 3142 3136 3132 3143 3140
subst 3133 3136 3134 3141 3144
subst 3133 3134 3121 3135 3145
* 127 488
* 17 3147
= 2968 756
= 2967 1
* 127 487
* 1 3151
= 2974 59
= 2973 1
* 487 127
spec 811 127 818
* 146 127
= 2981 717
refl 3157
law 3159
subst 3158 146 487 720 3160
= 1 2981
* 209 1
* 208 756
= 3163 3164
spec 747 17 748
spec 3165 127 3166
subst 3162 3157 3151 3167 3160
subst 3154 3157 3155 3161 3168
subst 3154 3155 3119 3156 3169
refl 3152
law 3171
subst 3153 3151 3119 3170 3172
* 485 487
spec 727 487 729
* 389 487
= 3001 2066
refl 3176
law 3178
subst 3177 389 485 735 3179
= 1 3001
spec 742 487 749
subst 3181 3176 3147 3182 3179
subst 3150 3176 3174 3180 3183
subst 3150 3174 3152 3175 3184
subst 3150 3152 3131 3173 3185
refl 3148
law 3187
subst 3149 3147 3131 3186 3188
spec 811 488 818
subst 3130 3148 3132 3189 3190
subst 3130 3132 3121 3146 3191
refl 3128
law 3193
subst 3129 3127 3121 3192 3194
spec 2090 488 2091
subst 3126 3128 3122 3195 3196
* 488 474
= 3029 2088
refl 3198
law 3200
subst 3199 474 488 763 3201
= 2714 767
refl 2754
law 3204
subst 3203 474 488 763 3205
subst 3124 3198 3125 3202 3206
subst 3124 3125 3122 3197 3207
subst 3123 2754 3122 3208 3205
* 489 486
= 2784 1
* 1 3131
* 17 3212
= 2789 1
* 1 3132
= 2797 59
refl 3215
law 3217
subst 3216 3132 3121 3146 3218
* 710 3131
spec 910 3131 911
* 70 3131
* 1 2787
= 2821 3223
refl 3222
law 3225
subst 3224 70 710 759 3226
= 1 2821
spec 922 3131 923
subst 3228 3222 3213 3229 3226
subst 3214 3222 3220 3227 3230
subst 3214 3220 3215 3221 3231
subst 3214 3215 3122 3219 3232
* 487 486
* 17 3234
= 2835 756
= 2834 1
* 1 2175
* 1 3238
* 17 3239
= 2842 1
* 17 3238
* 1 3242
= 2848 59
= 2847 1
* 710 2175
spec 910 2175 911
* 70 2175
* 1 2777
= 2855 3249
refl 3248
law 3251
subst 3250 70 710 759 3252
= 1 2855
spec 922 2175 923
subst 3254 3248 3242 3255 3252
subst 3245 3248 3246 3253 3256
subst 3245 3246 3131 3247 3257
refl 3243
law 3259
subst 3244 3242 3131 3258 3260
* 710 3238
spec 910 3238 911
* 70 3238
* 1 2840
= 2872 3265
refl 3264
law 3267
subst 3266 70 710 759 3268
= 1 2872
spec 922 3238 923
subst 3270 3264 3240 3271 3268
subst 3241 3264 3262 3269 3272
subst 3241 3262 3243 3263 3273
subst 3241 3243 3212 3261 3274
* 127 486
* 17 3276
= 2886 756
= 2885 1
* 127 485
* 1 3280
= 2892 59
= 2891 1
* 485 127
spec 727 127 729
* 389 127
= 2899 717
refl 3286
law 3288
subst 3287 389 485 735 3289
= 1 2899
spec 742 127 749
subst 3291 3286 3280 3292 3289
subst 3283 3286 3284 3290 3293
subst 3283 3284 3238 3285 3294
refl 3281
law 3296
subst 3282 3280 3238 3295 3297
* 485 485
spec 727 485 729
* 389 485
* 1 497
= 2915 3302
refl 3301
law 3304
subst 3303 389 485 735 3305
= 1 2915
spec 742 485 749
subst 3307 3301 3276 3308 3305
subst 3279 3301 3299 3306 3309
subst 3279 3299 3281 3300 3310
subst 3279 3281 3239 3298 3311
refl 3277
law 3313
subst 3278 3276 3239 3312 3314
spec 811 486 818
subst 3237 3277 3240 3315 3316
subst 3237 3240 3212 3275 3317
refl 3235
law 3319
subst 3236 3234 3212 3318 3320
* 501 1
* 112 809
= 3322 3323
spec 816 487 817
spec 3324 486 3325
subst 3211 3235 3213 3321 3326
subst 3211 3213 3122 3233 3327
* 489 390
= 2944 3322
refl 3329
law 3331
subst 3330 390 486 847 3332
* 1 219
= 2768 3334
refl 3076
law 3336
subst 3335 295 489 825 3337
subst 3115 3329 3210 3333 3338
subst 3115 3210 3122 3328 3339
subst 3115 3122 2754 3209 3340
mp 3114 3118 3341
mp 3048 3113 3342
mp 2733 3043 3343
mp 2718 2727 3344
intro 3345
intro 3346
gen 3347
gen 3348
gen 3349
gen 3350
gen 3351
gen 3352
mp 276 2711 3353
intro 3354
imp 236 89
spec 242 1 356
spec 241 5 3357
= 246 244
imp 3359 89
all 3360
imp 3361 89
spec 172 2023 356
= 246 253
imp 3364 89
all 3365
imp 3366 89
s 253
+ 3368 1
= 3369 2125
imp 3370 89
all 3371
imp 3372 89
= 2160 5
imp 3374 89
all 3375
imp 3376 89
= 3369 5
imp 3378 89
all 3379
imp 3380 89
imp 3377 3381
imp 3373 3382
s 2125
+ 3384 1
= 3385 17
imp 3386 89
all 3387
imp 3388 89
= 3385 5
imp 3390 89
all 3391
imp 3392 89
imp 108 3393
imp 3389 3394
all 3395
s 2023
spec 125 3397 356
spec 3396 244 3398
spec 3383 2023 3399
+ 247 1
= 3401 253
imp 3402 89
all 3403
imp 3404 89
* 159 159
= 3369 3406
imp 3407 89
all 3408
imp 3409 89
+ 3406 1
= 3411 5
imp 3412 89
all 3413
imp 3414 89
imp 3415 3381
imp 3410 3416
* 176 176
spec 3396 3418 3398
spec 3417 244 3419
spec 251 1 356
mp 251 3420 3421
= 160 112
imp 3423 89
all 3424
imp 3425 89
= 3411 148
imp 3427 89
all 3428
imp 3429 89
imp 195 3430
imp 3426 3431
+ 1899 1
= 3433 127
imp 3434 89
all 3435
imp 3436 89
* 1899 17
+ 3438 1
= 3439 812
imp 3440 89
all 3441
imp 3442 89
imp 108 3443
imp 3437 3444
all 3445
* 317 17
+ 3447 1
= 3448 148
imp 3449 89
all 3450
imp 3451 89
imp 108 3452
imp 322 3453
all 3454
all 3455
spec 157 176 356
spec 3456 5 3457
spec 3446 176 3458
spec 3432 5 3459
mp 236 3460 356
mp 236 3461 356
mp 3405 3422 3462
mp 3367 3400 3463
mp 258 3464 356
mp 3362 3363 3465
intro 3466
mp 3356 3358 3467
intro 3468
gen 3469
gen 3470
mp 261 3355 3471
intro 3472
+ 1 1
+ 3397 3474
= 3475 3418
spec 249 3474 356
+ 5 5
+ 245 3478
= 3479 1
+ 1 2023
+ 1 3481
+ 51 3482
= 1 247
= 247 1
* 509 509
* 697 697
= 3487 1
+ 509 3481
+ 697 1
+ 51 8
= 3490 3491
all 3492
spec 23 51 356
spec 3493 1 3494
spec 3492 3481 3495
* 51 509
* 1 509
+ 3497 3498
* 51 697
* 5 697
+ 3500 3501
= 3502 1
+ 509 3498
+ 697 3501
= 3505 3490
= 3501 1
+ 52 2023
* 5 51
+ 3509 244
+ 1 244
= 3510 3511
spec 53 1 356
refl 3508
law 3514
subst 3512 52 1 3513 3515
* 5 509
+ 3509 59
= 3517 3518
spec 74 1 356
spec 73 51 3520
spec 3519 1 3521
subst 3507 3508 3481 3516 3522
refl 3504
law 3524
subst 3506 3498 3481 3523 3525
+ 1 3501
= 3502 3527
= 3500 1
* 51 51
+ 3530 55
* 51 5
+ 3530 3532
= 3533 1
+ 51 55
+ 51 3532
= 3536 509
spec 56 1 356
refl 3535
law 3539
subst 3537 55 1 3538 3540
+ 1 3532
= 3533 3542
spec 56 51 356
refl 3531
law 3545
subst 3543 3530 51 3544 3546
subst 3534 3535 509 3541 3547
= 3497 3531
* 51 8
+ 3532 55
= 3550 3551
all 3552
spec 74 51 356
spec 3553 51 3554
spec 3549 1 3555
subst 3529 3531 509 3548 3556
refl 3499
law 3558
subst 3528 3497 509 3557 3559
subst 3503 3504 3489 3526 3560
spec 701 1 702
spec 700 509 3562
subst 3488 3499 3489 3561 3563
subst 3488 3489 3483 3496 3564
* 509 176
* 697 6
= 3567 698
= 6 1
+ 1 51
spec 15 1 356
spec 14 51 3571
+ 5 51
= 1 3573
= 3573 1
+ 1 0
s 3576
+ 5 0
s 3578
= 3579 176
add0 1
law 3581
refl 3577
law 3583
subst 3580 3576 1 3582 3584
addS 1 0
law 3586
subst 3575 3577 176 3585 3587
refl 3570
law 3589
subst 3574 3570 176 3588 3590
subst 3569 3570 509 3572 3591
refl 3566
law 3593
subst 3568 176 509 3592 3594
* 1 6
= 247 3596
refl 3418
law 3598
subst 3597 176 509 3592 3599
subst 3485 3566 3486 3595 3600
subst 3485 3486 3483 3565 3601
subst 3484 3418 3483 3602 3599
+ 51 2023
+ 3604 3474
+ 51 244
+ 3606 3478
= 3607 1
+ 2023 3474
+ 51 3609
+ 244 3478
+ 51 3611
= 3612 509
= 3611 1
+ 2023 1
+ 1 3615
+ 244 5
+ 5 3617
= 3618 8
= 2144 3511
spec 15 2023 356
spec 3620 1 3621
refl 3616
law 3623
subst 3619 3615 3481 3622 3624
+ 244 8
+ 5 2144
= 3626 3627
+ 253 8
+ 5 254
= 3629 3630
all 3631
spec 34 2023 356
spec 3632 1 3633
spec 3628 1 3634
subst 3614 3616 3482 3625 3635
refl 3610
law 3637
subst 3613 3609 3482 3636 3638
+ 3606 1
+ 51 2144
= 3640 3641
spec 3493 2023 3494
spec 3642 3474 3643
subst 3608 3610 3483 3639 3644
+ 1 3478
= 3479 3646
= 245 1
+ 2023 51
spec 3620 51 3621
+ 244 51
= 1 3651
= 3651 1
+ 2023 0
s 3654
+ 244 0
s 3656
= 3657 176
add0 2023
law 3659
refl 3655
law 3661
subst 3658 3654 2023 3660 3662
addS 2023 0
law 3664
subst 3653 3655 3397 3663 3665
refl 3649
law 3667
subst 3652 3649 3397 3666 3668
subst 3648 3649 3604 3650 3669
refl 3475
law 3671
subst 3647 3397 3604 3670 3672
subst 3480 3605 3483 3645 3673
subst 3480 3483 3418 3603 3674
mp 3476 3477 3675
intro 3676
gen 3677
mp 252 3473 3678
intro 3679
imp 187 89
spec 238 1 356
spec 237 5 3682
mp 3681 3683 356
mp 195 356 3684
intro 3685
dne 3686
intro 3687
gen 3688
gen 3689
mp 243 3680 3690
intro 3691
= 1 5
imp 3693 89
spec 198 1 356
spec 197 5 3695
imp 121 89
= 8 112
imp 3698 89
all 3699
imp 3700 89
imp 3697 3701
spec 189 5 356
spec 3702 1 3703
mp 183 3704 356
mp 187 3696 3705
= 17 1
imp 3707 121
spec 110 5 356
spec 3708 1 3709
refl 1
law 3711
subst 3693 1 5 356 3712
mp 104 3710 3713
mp 108 356 3714
intro 3715
mp 3694 3706 3716
intro 3717
gen 3718
gen 3719
mp 239 3692 3720
intro 3721
= 207 219
imp 3723 89
all 3724
imp 3725 89
= 217 206
imp 3727 89
all 3728
imp 3729 89
= 1444 1082
imp 3731 89
all 3732
imp 3733 89
= 1313 5
imp 3735 89
all 3736
imp 3737 89
imp 3738 1452
imp 3734 3739
+ 1147 1
= 3741 17
imp 3742 89
all 3743
imp 3744 89
= 3741 5
imp 3746 89
all 3747
imp 3748 89
imp 108 3749
imp 3745 3750
all 3751
spec 125 219 356
spec 3752 210 3753
spec 3740 390 3754
+ 215 1
= 3756 205
imp 3757 89
all 3758
imp 3759 89
+ 1079 1
= 3761 1081
imp 3762 89
all 3763
imp 3764 89
* 1081 5
= 1444 3766
imp 3767 89
all 3768
imp 3769 89
imp 121 3770
imp 3765 3771
+ 1146 1
= 3773 1148
imp 3774 89
all 3775
imp 3776 89
* 1146 17
+ 3778 1
* 1148 5
= 3779 3780
imp 3781 89
all 3782
imp 3783 89
imp 108 3784
imp 3777 3785
all 3786
+ 2488 1
= 3788 112
imp 3789 89
all 3790
imp 3791 89
* 2488 17
+ 3793 1
= 3794 148
imp 3795 89
all 3796
imp 3797 89
imp 108 3798
imp 3792 3799
all 3800
all 3801
spec 157 218 356
spec 3802 209 3803
spec 3787 5 3804
spec 3772 112 3805
+ 204 1
= 3807 204
imp 3808 89
all 3809
imp 3810 89
+ 408 1
= 3812 408
imp 3813 89
all 3814
imp 3815 89
= 3761 1300
imp 3817 89
all 3818
imp 3819 89
imp 121 3820
imp 3816 3821
+ 1145 1
= 3823 1145
imp 3824 89
all 3825
imp 3826 89
+ 1346 1
= 3828 1321
imp 3829 89
all 3830
imp 3831 89
imp 108 3832
imp 3827 3833
all 3834
+ 1339 1
= 3836 112
imp 3837 89
all 3838
imp 3839 89
+ 1376 1
= 3841 148
imp 3842 89
all 3843
imp 3844 89
imp 108 3845
imp 3840 3846
all 3847
all 3848
spec 157 208 356
spec 3849 208 3850
spec 3835 5 3851
spec 3822 112 3852
spec 92 208 356
mp 3811 3853 3854
mp 203 3855 356
mp 3760 3806 3856
mp 203 3857 356
mp 3730 3755 3858
= 294 219
imp 3860 89
all 3861
imp 3862 89
imp 1194 3738
imp 2513 3864
= 1338 17
imp 3866 89
all 3867
imp 3868 89
= 1338 5
imp 3870 89
all 3871
imp 3872 89
imp 108 3873
imp 3869 3874
all 3875
spec 125 210 356
spec 3876 295 3877
spec 3865 390 3878
mp 214 3879 356
+ 209 1
= 3881 218
imp 3882 89
all 3883
imp 3884 89
+ 205 1
= 3886 215
imp 3887 89
all 3888
imp 3889 89
= 128 5
imp 3891 89
all 3892
imp 3893 89
* 215 5
= 207 3895
imp 3896 89
all 3897
imp 3898 89
imp 3894 3899
imp 3890 3900
+ 1081 1
= 3902 1079
imp 3903 89
all 3904
imp 3905 89
* 1081 17
+ 3907 1
* 1079 5
= 3908 3909
imp 3910 89
all 3911
imp 3912 89
imp 108 3913
imp 3906 3914
all 3915
+ 1148 1
= 3917 112
imp 3918 89
all 3919
imp 3920 89
* 1148 17
+ 3922 1
= 3923 148
imp 3924 89
all 3925
imp 3926 89
imp 108 3927
imp 3921 3928
all 3929
all 3930
spec 157 146 356
spec 3931 389 3932
spec 3916 17 3933
spec 3901 1 3934
+ 208 1
= 3936 208
imp 3937 89
all 3938
imp 3939 89
= 3886 743
imp 3941 89
all 3942
imp 3943 89
imp 3894 3944
imp 3811 3945
+ 1318 1
= 3947 1300
imp 3948 89
all 3949
imp 3950 89
imp 108 3951
imp 3816 3952
all 3953
= 3823 112
imp 3955 89
all 3956
imp 3957 89
= 3828 148
imp 3959 89
all 3960
imp 3961 89
imp 108 3962
imp 3958 3963
all 3964
all 3965
spec 157 127 356
spec 3966 127 3967
spec 3954 17 3968
spec 3946 1 3969
spec 92 127 356
mp 3940 3970 3971
mp 121 3972 356
mp 3885 3935 3973
mp 121 3974 356
mp 3863 3880 3975
mp 3726 3859 3976
intro 3977
intro 3978
intro 3979
gen 3980
gen 3981
gen 3982
gen 3983
gen 3984
gen 3985
mp 232 3722 3986
intro 3987
= 3433 17
imp 3989 89
all 3990
imp 3991 89
spec 181 1 356
mp 175 3993 356
spec 320 1 356
+ 317 5
= 3996 1
= 1 112
= 1 133
refl 135
law 4000
subst 3999 135 17 356 4001
refl 17
law 4003
subst 3998 17 135 4002 4004
= 3996 128
= 1 17
refl 5
law 4008
subst 4007 5 176 356 4009
+ 51 1011
+ 112 176
+ 127 6
= 1 4013
= 4013 1
+ 112 509
+ 127 697
= 4017 1
+ 51 113
+ 51 1925
= 4020 509
spec 1653 1 1654
refl 4019
law 4023
subst 4021 113 1011 4022 4024
+ 127 509
+ 51 128
= 4026 4027
+ 208 8
+ 5 3936
= 4029 4030
all 4031
spec 34 112 356
spec 4032 51 4033
spec 4028 1 4034
subst 4018 4019 4011 4025 4035
= 4013 128
refl 4012
law 4038
subst 4037 176 509 3592 4039
subst 4015 4016 4011 4036 4040
subst 4014 4012 4011 4041 4039
+ 51 112
+ 4043 1
+ 51 127
+ 4045 5
= 4046 1
+ 4045 1
= 4048 4027
spec 3493 112 3494
spec 4049 1 4050
subst 4047 4019 4011 4025 4051
= 3996 13
= 317 1
+ 112 51
spec 1653 51 1654
+ 127 51
= 1 4057
= 4057 1
+ 112 0
s 4060
+ 127 0
s 4062
= 4063 176
add0 112
law 4065
refl 4061
law 4067
subst 4064 4060 112 4066 4068
addS 112 0
law 4070
subst 4059 4061 1899 4069 4071
refl 4055
law 4073
subst 4058 4055 1899 4072 4074
subst 4054 4055 4043 4056 4075
refl 3433
law 4077
subst 4053 1899 4043 4076 4078
subst 3997 4044 4011 4052 4079
subst 3997 4011 4012 4042 4080
subst 4006 176 5 4010 4081
subst 3997 135 17 4005 4082
mp 3989 3995 4083
intro 4084
mp 322 356 4085
intro 4086
gen 4087
mp 179 3994 4088
intro 4089
dne 4090
mp 3992 356 4091
intro 4092
= 112 1
= 112 113
subst 3693 1 0 356 3712
= 1 4060
+ 17 0
add0 17
law 4099
refl 4098
law 4101
subst 4097 4098 17 4100 4102
subst 4095 0 1 4096 4103
subst 4094 25 5 356 4104
mp 37 356 4105
intro 4106
dne 4107
mp 3992 356 4108
intro 4109
mp 175 4093 4110
intro 4111
dne 4112
mp 3992 356 4113
intro 4114
gen 4115
mp 107 356 4116
intro 4117
dne 4118
intro 4119
intro 4120
gen 4121
gen 4122
mp 199 3988 4123
intro 4124
= 8 159
imp 4126 89
all 4127
imp 4128 89
imp 240 4129
all 4130
imp 189 4131
all 4132
imp 97 89
= 8 0
imp 4135 89
all 4136
imp 4137 89
imp 4134 4138
all 4139
ind 189
spec 97 1 356
mp 97 356 4142
intro 4143
dne 4144
intro 4145
gen 4146
mp 4140 4141 4147
= 25 1899
imp 4149 89
all 4150
imp 4151 89
= 8 317
imp 4153 89
all 4154
imp 4155 89
spec 166 1 356
spec 165 17 4157
imp 3894 89
= 8 127
imp 4160 89
all 4161
imp 4162 89
imp 4159 4163
spec 4164 1 356
= 318 5
imp 4166 89
all 4167
imp 4168 89
= 318 6
imp 4170 89
all 4171
imp 4172 89
imp 3894 4173
spec 166 17 356
spec 4174 1 4175
mp 121 4176 356
subst 4169 176 5 4010 4177
mp 3992 356 4178
intro 4179
mp 3697 4165 4180
mp 3701 4158 4181
subst 4156 176 5 4010 4182
mp 4152 356 4183
intro 4184
gen 4185
mp 179 3994 4186
intro 4187
dne 4188
mp 4129 356 4189
intro 4190
= 8 1899
imp 4192 89
all 4193
imp 4194 89
spec 97 6 356
subst 4195 0 1 4096 4196
mp 4129 356 4197
intro 4198
mp 175 4191 4199
intro 4200
dne 4201
intro 4202
gen 4203
intro 4204
gen 4205
mp 4133 4148 4206
mp 190 4125 4207
intro 4208
= 176 0
imp 4210 89
= 6 176
imp 4212 89
all 4213
imp 4214 89
imp 4211 4215
imp 181 4216
all 4217
= 0 0
imp 4219 89
= 0 176
imp 4221 89
all 4222
imp 4223 89
imp 4220 4224
ind 181
refl 0
law 4227
mp 4219 356 4228
intro 4229
dne 4230
intro 4231
mp 4225 4226 4232
= 176 176
spec 4213 1 356
refl 176
law 4236
mp 4234 4235 4237
intro 4238
intro 4239
intro 4240
gen 4241
mp 4218 4233 4242
mp 182 4209 4243
intro 4244
nz 1
law 4246
+ 5 176
= 4248 3578
+ 1 6
= 4250 3576
= 6 0
imp 4251 4252
+ 1 159
= 4254 13
= 159 5
imp 4255 4256
all 4257
spec 46 176 356
spec 4258 0 4259
spec 4253 5 4260
+ 17 6
= 4262 1
+ 159 5
= 4264 1
= 1 4098
add0 5
law 4267
refl 3578
law 4269
subst 4266 3578 5 4268 4270
subst 4265 5 3578 4271 356
+ 51 13
= 1 4264
+ 51 17
+ 4275 5
= 4276 1
+ 51 18
= 4278 509
= 25 42
spec 15 5 356
spec 4280 1 4281
refl 3491
law 4283
subst 4279 8 13 4282 4284
+ 4275 1
+ 51 25
= 4286 4287
spec 3493 5 3494
spec 4288 1 4289
subst 4277 3491 4273 4285 4290
= 4264 13
= 159 1
spec 4280 51 4281
+ 17 51
= 1 4295
= 4295 1
s 4098
= 4298 176
refl 3579
law 4300
subst 4299 3578 5 4268 4301
addS 5 0
law 4303
subst 4297 3579 6 4302 4304
refl 3573
law 4306
subst 4296 3573 6 4305 4307
subst 4293 3573 697 4294 4308
refl 7
law 4310
subst 4292 6 697 4309 4311
subst 4265 3490 4273 4291 4312
subst 4274 7 4273 4313 4311
+ 5 509
+ 17 697
= 4316 1
+ 17 509
= 4318 4287
+ 112 8
+ 5 113
= 4320 4321
all 4322
spec 34 5 356
spec 4323 51 4324
spec 4319 1 4325
subst 4317 3491 4273 4285 4326
= 4262 25
refl 4248
law 4329
subst 4328 176 509 3592 4330
subst 4263 4315 4273 4327 4331
subst 4263 4273 7 4314 4332
subst 4263 7 3578 4272 4333
mp 4249 4261 4334
mp 4210 4247 4335
mp 89 356 4336
intro 4337
gen 4338
mp 170 356 4339
intro 4340
dne 4341
intro 4342
gen 4343
mp 173 4245 4344
intro 4345
= 3433 159
imp 4347 89
all 4348
imp 4349 89
spec 4348 1 356
= 1900 176
= 1 135
refl 25
law 4354
subst 4353 25 5 356 4355
subst 4007 5 25 4356 4009
= 1900 1
+ 51 42
s 25
= 1 1901
= 1901 1
+ 42 51
+ 868 51
= 4364 1
+ 1 4275
= 4315 3491
spec 34 1 356
spec 33 51 4368
spec 4367 17 4369
+ 1 4295
+ 5 4055
= 4372 8
spec 1012 51 1013
refl 4371
law 4375
subst 4373 4295 4275 4374 4376
+ 868 1
= 4378 4321
spec 23 1 356
spec 22 17 4380
spec 4379 51 4381
subst 4365 4371 4366 4377 4382
subst 4365 4366 4359 4370 4383
s 42
= 1 4364
+ 42 0
s 4387
+ 868 0
s 4389
= 4390 176
add0 42
law 4392
refl 4388
law 4394
subst 4391 4387 42 4393 4395
addS 42 0
law 4397
subst 4365 4388 4385 4396 4398
refl 4363
law 4400
subst 4386 4363 4385 4399 4401
= 1901 176
refl 4360
law 4404
subst 4403 25 42 1014 4405
subst 4362 4385 4363 4402 4406
subst 4362 4363 4359 4384 4407
subst 4361 4360 4359 4408 4405
+ 4043 5
= 4410 1
+ 51 135
= 4412 509
refl 4287
law 4414
subst 4413 25 42 1014 4415
= 4044 4019
spec 3493 17 3494
spec 4417 1 4418
subst 4411 4287 4359 4416 4419
= 1900 13
= 1899 1
= 1 4055
= 4055 1
= 4061 176
refl 4298
law 4426
subst 4425 4098 17 4100 4427
addS 17 0
law 4429
subst 4424 4298 159 4428 4430
refl 4295
law 4432
subst 4423 4295 159 4431 4433
subst 4422 4295 4275 4374 4434
refl 160
law 4436
subst 4421 159 4275 4435 4437
subst 4358 4286 4359 4420 4438
subst 4358 4359 4360 4409 4439
subst 4352 25 5 4357 4440
mp 161 4351 4441
intro 4442
mp 4350 356 4443
intro 4444
gen 4445
mp 107 356 4446
intro 4447
dne 4448
intro 4449
gen 4450
gen 4451
mp 167 4346 4452
intro 4453
= 3881 146
imp 4455 89
all 4456
imp 4457 89
= 3886 209
imp 4459 89
all 4460
imp 4461 89
+ 300 389
+ 209 4463
= 4464 146
spec 4460 4463 356
+ 487 64
+ 205 4467
= 4468 733
= 1 208
+ 204 17
= 1 4471
refl 1940
law 4473
subst 4472 1940 127 356 4474
refl 127
law 4476
subst 4470 127 1940 4475 4477
* 4471 5
+ 487 4479
+ 205 4480
* 4471 1
= 4481 4482
= 1 1925
refl 113
law 4485
subst 4484 113 17 356 4486
subst 3998 17 113 4487 4004
= 4481 1
+ 300 499
+ 717 4490
+ 64 4491
* 1940 113
* 4471 1925
= 1 4494
= 4494 1
+ 5 208
* 4497 1011
+ 17 204
+ 5 127
* 4499 4500
= 4501 1
+ 64 300
+ 717 499
+ 4503 4504
+ 304 487
* 5 204
+ 4507 536
+ 4506 4508
= 4509 1
+ 300 4504
+ 64 4511
+ 487 4508
+ 304 4513
+ 304 1
= 4514 4515
+ 4507 1
+ 487 4517
+ 487 1
+ 4507 4519
= 4518 4520
+ 499 8
+ 499 1
+ 5 4523
= 4522 4524
all 4525
spec 34 300 356
spec 4526 717 4527
spec 4521 499 4528
refl 4512
law 4530
subst 4516 4511 4491 4529 4531
+ 4506 1
+ 304 4519
= 4533 4534
* 17 112
+ 4536 5
+ 4537 1
+ 4536 8
= 4538 4539
all 4540
spec 23 64 356
spec 4541 300 4542
spec 4535 4504 4543
subst 4510 4512 4492 4532 4544
* 5 1011
* 208 1011
+ 4546 4547
* 17 4500
* 204 4500
+ 4549 4550
= 4551 1
+ 4503 4547
+ 4506 4550
= 4554 4533
= 4550 1
+ 716 209
+ 743 205
= 4558 1
+ 717 209
+ 4507 205
= 4561 4517
refl 4560
law 4563
subst 4562 209 499 1512 4564
= 4558 1672
spec 1510 1 1511
refl 4557
law 4568
subst 4566 716 717 4567 4569
subst 4559 4560 4504 4565 4570
spec 1685 1 1686
spec 1046 112 4572
subst 4556 4557 4504 4571 4573
refl 4553
law 4575
subst 4555 4547 4504 4574 4576
+ 1 4550
= 4551 4578
= 4549 1
+ 59 300
+ 69 487
+ 1 487
= 4582 4583
refl 4581
law 4585
subst 4584 59 64 2233 4586
* 112 8
+ 148 756
= 4588 4589
all 4590
spec 74 5 356
spec 4591 1 4592
spec 72 112 4593
subst 4580 4581 4503 4587 4594
refl 4548
law 4596
subst 4579 4546 4503 4595 4597
subst 4552 4553 4505 4577 4598
* 4499 1
+ 70 1044
= 4600 4601
* 135 1
+ 756 59
= 4603 4604
all 4605
spec 80 5 356
spec 4606 208 4607
spec 4602 1011 4608
subst 4502 4548 4505 4599 4609
subst 4502 4505 4492 4545 4610
* 4497 113
* 4499 1925
= 4613 4600
refl 4612
law 4615
subst 4614 113 1011 4022 4616
* 1 1925
= 4494 4618
+ 1 204
= 3807 4620
spec 15 208 356
spec 4621 5 4622
refl 4493
law 4624
subst 4619 1940 4497 4623 4625
subst 4496 4612 4498 4617 4626
subst 4496 4498 4492 4611 4627
subst 4495 4493 4492 4628 4625
+ 717 300
+ 64 4630
+ 499 4631
+ 4507 487
+ 304 4633
+ 536 4634
= 4635 1
+ 499 4630
+ 64 4637
+ 536 4633
+ 304 4639
= 4640 4515
= 4639 1
+ 499 300
+ 717 4643
+ 536 487
+ 4507 4645
= 4646 4517
+ 536 1
+ 1 536
= 4648 4649
spec 15 499 356
spec 4650 300 4651
refl 4644
law 4653
subst 4647 4643 4490 4652 4654
+ 536 4517
+ 4507 4648
= 4656 4657
+ 1569 8
+ 1569 1
+ 5 4660
= 4659 4661
all 4662
spec 34 499 356
spec 4663 717 4664
spec 4658 300 4665
subst 4642 4644 4491 4655 4666
refl 4638
law 4668
subst 4641 4637 4491 4667 4669
+ 536 4515
+ 304 4648
= 4671 4672
spec 4663 64 4664
spec 4673 4630 4674
subst 4636 4638 4492 4670 4675
* 1940 1
+ 300 4677
+ 499 4678
+ 536 4480
= 4680 4648
= 4480 1
+ 64 717
+ 300 4683
+ 304 4507
+ 487 4685
= 4686 1
+ 300 717
+ 64 4688
+ 487 4507
+ 304 4690
= 4691 4515
= 4519 4583
spec 15 300 356
spec 4693 717 4694
refl 4689
law 4696
subst 4692 4688 4630 4695 4697
+ 487 4515
= 4699 4534
spec 4526 64 4527
spec 4700 717 4701
subst 4687 4689 4631 4698 4702
= 4480 4519
= 4479 1
* 4497 1
* 4499 5
= 4707 1
+ 59 716
+ 69 743
= 4710 1
+ 64 716
+ 304 743
= 4713 4515
refl 4712
law 4715
subst 4714 716 717 4567 4716
+ 1 743
= 4710 4718
refl 4709
law 4720
subst 4719 59 64 2233 4721
subst 4711 4712 4683 4717 4722
spec 4602 1 4608
subst 4708 4709 4683 4723 4724
= 4479 64
refl 4677
law 4727
subst 4726 1940 4497 4623 4728
subst 4705 4706 4683 4725 4729
refl 4678
law 4731
subst 4704 4677 4683 4730 4732
subst 4682 4684 4631 4703 4733
refl 4679
law 4735
subst 4681 4678 4631 4734 4736
+ 1 4480
= 4481 4738
+ 209 4678
refl 4740
law 4741
subst 4739 209 499 1512 4742
subst 4489 4679 4632 4737 4743
subst 4489 4632 4492 4676 4744
subst 4489 4492 4493 4629 4745
subst 4483 113 17 4488 4746
subst 4469 1940 127 4478 4747
mp 4465 4466 4748
intro 4749
mp 4462 356 4750
intro 4751
gen 4752
mp 116 356 4753
intro 4754
dne 4755
mp 4458 356 4756
intro 4757
gen 4758
mp 131 356 4759
intro 4760
dne 4761
intro 4762
intro 4763
gen 4764
gen 4765
gen 4766
gen 4767
mp 158 4454 4768
intro 4769
+ 409 1
= 4771 133
imp 4772 89
all 4773
imp 4774 89
+ 1885 1
= 4776 409
imp 4777 89
all 4778
imp 4779 89
+ 409 8
= 4781 133
spec 4778 8 356
+ 1885 18
= 4784 1011
+ 4471 1
= 4784 4786
= 4784 1
+ 112 208
+ 5 4789
+ 1 4790
+ 1940 113
+ 4471 1925
= 1 4793
= 4793 1
+ 4497 1011
+ 4499 4500
= 4797 1
+ 1 4789
+ 5 4799
spec 4323 1 4324
spec 32 4789 4801
+ 208 1011
+ 5 4803
+ 204 4500
+ 17 4805
= 4806 25
= 4805 1
+ 1 409
+ 5 1885
= 4810 8
spec 4621 112 4622
refl 4809
law 4813
subst 4811 409 4789 4812 4814
+ 204 8
+ 5 3807
= 4816 4817
+ 408 8
+ 5 3812
= 4819 4820
all 4821
spec 34 208 356
spec 4822 1 4823
spec 4818 112 4824
subst 4808 4809 4799 4815 4825
refl 4804
law 4827
subst 4807 4803 4799 4826 4828
+ 4499 1
+ 17 3807
= 4830 4831
+ 135 1
= 4833 4320
all 4834
spec 23 5 356
spec 4835 208 4836
spec 4832 1011 4837
subst 4798 4804 4800 4829 4838
subst 4798 4800 4791 4802 4839
+ 4497 113
+ 4499 1925
= 4842 4830
refl 4841
law 4844
subst 4843 113 1011 4022 4845
+ 1 1925
= 4793 4847
refl 4792
law 4849
subst 4848 1940 4497 4623 4850
subst 4795 4841 4796 4846 4851
subst 4795 4796 4791 4840 4852
subst 4794 4792 4791 4853 4850
+ 4789 13
+ 127 204
+ 5 17
+ 4856 4857
= 4858 1
+ 1 4497
+ 112 4860
+ 5 4499
+ 127 4862
= 4863 1
+ 112 4497
+ 1 4865
+ 127 4499
+ 5 4867
= 4868 8
+ 127 25
+ 17 128
= 4870 4871
spec 4032 5 4033
spec 4872 208 4873
refl 4866
law 4875
subst 4869 4865 4790 4874 4876
+ 127 8
+ 5 128
= 4878 4879
spec 4032 1 4033
spec 4880 4497 4881
subst 4864 4866 4791 4877 4882
+ 208 13
+ 112 4884
+ 204 4857
+ 127 4886
= 4887 128
= 4886 1
+ 1 1940
+ 5 4471
= 4891 8
refl 4890
law 4893
subst 4892 1940 4497 4623 4894
spec 4818 5 4824
subst 4889 4890 4860 4895 4896
refl 4885
law 4898
subst 4888 4884 4860 4897 4899
+ 4856 1
+ 127 3807
= 4901 4902
+ 1940 1
= 4904 4029
all 4905
spec 23 112 356
spec 4906 208 4907
spec 4903 13 4908
subst 4859 4885 4861 4900 4909
subst 4859 4861 4791 4883 4910
+ 4789 8
+ 4856 18
= 4913 4901
refl 4912
law 4915
subst 4914 8 13 4282 4916
+ 1 18
= 4784 4918
refl 4781
law 4920
subst 4919 409 4789 4812 4921
subst 4788 4912 4855 4917 4922
subst 4788 4855 4791 4911 4923
subst 4788 4791 4792 4854 4924
subst 4787 113 17 4488 4925
subst 4785 1940 127 4478 4926
mp 4782 4783 4927
intro 4928
mp 4780 356 4929
intro 4930
gen 4931
mp 116 356 4932
intro 4933
dne 4934
mp 4775 356 4935
intro 4936
gen 4937
mp 131 356 4938
intro 4939
dne 4940
intro 4941
intro 4942
gen 4943
gen 4944
gen 4945
gen 4946
mp 145 4770 4947
intro 4948
= 128 17
imp 4950 89
all 4951
imp 4952 89
= 3936 112
imp 4954 89
all 4955
imp 4956 89
= 4878 17
spec 4955 8 356
+ 208 18
= 4960 1
= 4960 13
= 1 127
+ 208 17
= 1 4964
refl 1925
law 4966
subst 4965 1925 112 356 4967
refl 112
law 4969
subst 4963 112 1925 4968 4970
+ 1 4500
+ 1925 1
+ 4964 5
= 1 4974
= 4974 1
+ 4500 1
+ 17 208
+ 4978 5
= 4979 1
+ 5 1652
spec 32 127 4801
+ 17 1940
= 4983 25
+ 1 208
= 3936 4985
spec 15 127 356
spec 4986 1 4987
refl 4879
law 4989
subst 4984 128 1652 4988 4990
+ 4978 1
+ 17 3936
= 4992 4993
spec 4835 127 4836
spec 4994 1 4995
subst 4980 4879 4981 4991 4996
subst 4980 4981 4972 4982 4997
= 4974 13
spec 4986 5 4987
refl 4973
law 5001
subst 4999 1925 4500 5000 5002
subst 4976 4977 4972 4998 5003
subst 4975 4973 4972 5004 5002
+ 127 13
+ 208 4857
= 5007 1
+ 5 4964
= 5009 8
refl 4847
law 5011
subst 5010 1925 4500 5000 5012
all 4818
spec 34 127 356
spec 5014 1 5015
spec 4031 5 5016
subst 5008 4847 4972 5013 5017
= 4960 3936
refl 4878
law 5020
subst 5019 8 13 4282 5021
subst 4961 5006 4972 5018 5022
subst 4961 4972 4973 5005 5023
subst 4962 1925 112 4971 5024
subst 4961 113 17 4488 5025
mp 4958 4959 5026
intro 5027
mp 4957 356 5028
intro 5029
gen 5030
mp 116 356 5031
intro 5032
dne 5033
mp 4953 356 5034
intro 5035
gen 5036
mp 116 356 5037
intro 5038
dne 5039
intro 5040
intro 5041
gen 5042
gen 5043
gen 5044
mp 126 4949 5045
intro 5046
= 3578 1
spec 106 0 356
= 4098 1
subst 5050 5 1 356 4268
mp 5048 5049 5051
intro 5052
intro 5053
gen 5054
gen 5055
mp 111 5047 5056
intro 5057
= 3570 176
spec 100 51 356
= 1 6
subst 5061 176 509 3592 4237
subst 3575 509 176 5062 3572
mp 5059 5060 5063
intro 5064
gen 5065
mp 103 5058 5066
intro 5067
spec 95 1 356
spec 3 1 356
mp 3 5069 5070
intro 5071
gen 5072
mp 98 5068 5073
intro 5074
= 3576 1
spec 90 0 356
mp 5076 5077 3582
intro 5078
gen 5079
mp 93 5075 5080
intro 5081
* 69 176
* 5 176
* 17 5084
= 5083 5085
imp 84 5086
all 5087
* 59 0
* 1 0
* 5 5090
= 5089 5091
ind 84
* 69 0
= 5094 1
= 0 1
* 5 0
* 17 0
= 5098 70
= 1 5097
mul0 1
law 5101
refl 5090
law 5103
subst 5100 5090 0 5102 5104
refl 5097
law 5106
subst 5099 0 5090 5105 5107
= 1 5098
mul0 5
law 5110
subst 5109 5097 0 5111 5107
subst 5096 5097 5091 5108 5112
mul0 59
law 5114
subst 5095 0 5091 5113 5115
mp 5092 5093 5116
* 112 17
* 5118 6
= 5119 1
+ 82 69
* 5118 5
+ 5122 5118
= 5123 1
+ 83 69
* 112 69
+ 5126 5118
= 5127 1
+ 59 5
* 17 5129
+ 69 17
* 112 5131
= 5132 756
* 17 6
= 1 5134
mulS 5 1
law 5136
refl 5084
law 5138
subst 5135 5084 5129 5137 5139
refl 5130
law 5141
subst 5133 5129 5084 5140 5142
= 1 5132
+ 69 1
* 112 5145
+ 5126 756
= 5146 5147
* 127 8
+ 812 389
= 5149 5150
all 5151
spec 74 17 356
spec 5152 59 5153
spec 5148 5 5154
subst 5144 5130 5125 5155 5142
subst 5128 5130 5085 5143 5156
+ 1 5118
= 5123 5158
refl 5121
law 5160
subst 5159 82 83 356 5161
subst 5124 5125 5085 5157 5162
mulS 69 1
law 5164
subst 5120 5121 5085 5163 5165
intro 5166
gen 5167
mp 5088 5117 5168
gen 5169
gen 5170
mp 87 5082 5171
intro 5172
+ 112 17
* 5174 5
= 5175 1
* 1 18
* 5 5174
= 5178 1
+ 710 64
+ 300 304
= 5181 1
+ 70 64
+ 148 304
+ 148 1
= 5184 5185
spec 66 1 356
spec 65 5 5187
refl 5183
law 5189
subst 5186 64 59 5188 5190
+ 1 304
= 5181 5192
spec 65 17 5187
refl 5180
law 5195
subst 5193 710 70 5194 5196
subst 5182 5183 77 5191 5197
* 5 113
+ 300 59
= 5199 5200
spec 73 17 3520
spec 5201 5 5202
subst 5179 5180 77 5198 5203
* 5174 1
* 1 5174
= 5205 5206
spec 66 18 356
spec 5207 1 5208
subst 5176 5177 77 5204 5209
gen 5210
gen 5211
gen 5212
mp 81 5173 5213
intro 5214
* 17 4248
* 17 176
+ 69 5217
= 5216 5218
imp 72 5219
all 5220
* 5 3576
+ 59 5097
= 5222 5223
ind 72
* 17 3578
= 5226 1
= 69 1
+ 59 0
+ 69 0
= 5230 5145
refl 5229
law 5232
subst 5231 0 5097 5112 5233
= 1 5230
add0 59
law 5236
subst 5235 5229 59 5237 5233
subst 5228 5229 5223 5234 5238
= 5226 70
refl 5222
law 5241
subst 5240 3576 1 3582 5242
subst 5227 59 5223 5239 5243
mp 5224 5225 5244
* 112 4262
= 5246 1
* 17 9
s 18
* 112 5249
= 5250 1
+ 68 17
* 112 18
+ 5253 112
= 5254 1
+ 71 17
+ 5118 148
+ 5257 112
= 5258 1
+ 70 17
+ 69 5260
+ 148 112
+ 5118 5262
+ 5118 1
= 5263 5264
* 112 6
= 1 5266
mulS 17 1
law 5268
refl 5217
law 5270
subst 5267 5217 5260 5269 5271
refl 5261
law 5273
subst 5265 5260 5217 5272 5274
+ 5257 1
+ 5118 5185
= 5276 5277
* 127 112
+ 5279 5
+ 5280 1
+ 5279 8
= 5281 5282
all 5283
spec 23 69 356
spec 5284 70 5285
spec 5278 17 5286
subst 5259 5261 5218 5275 5287
= 5254 1011
refl 5252
law 5290
subst 5289 68 71 356 5291
subst 5255 5256 5218 5288 5292
mulS 17 8
law 5294
subst 5251 5252 5218 5293 5295
= 5246 756
addS 5 1
law 5298
refl 5216
law 5300
subst 5297 4248 9 5299 5301
subst 5247 5248 5218 5296 5302
intro 5303
gen 5304
mp 5221 5245 5305
gen 5306
gen 5307
mp 75 5215 5308
intro 5309
* 176 5
= 5084 5311
imp 65 5312
all 5313
= 5090 48
ind 65
= 5097 1
* 0 5
= 1 5318
spec 49 1 356
refl 48
law 5321
subst 5319 48 0 5320 5322
subst 5317 0 48 5323 5102
mp 5315 5316 5324
= 5134 1
= 5131 1
+ 64 5
* 6 17
= 1 5329
spec 62 1 356
spec 61 5 5331
refl 5311
law 5333
subst 5330 5311 5328 5332 5334
= 5131 42
refl 5129
law 5337
subst 5336 59 64 356 5338
subst 5327 5328 5311 5335 5339
subst 5326 5129 5311 5340 5137
intro 5341
gen 5342
mp 5314 5325 5343
gen 5344
mp 67 5310 5345
intro 5346
* 6 176
+ 5084 176
= 5348 5349
imp 61 5350
all 5351
* 176 0
+ 5090 0
= 5353 5354
ind 61
* 6 0
= 5357 1
+ 5097 0
= 1 5359
add0 5090
law 5361
refl 5354
law 5363
subst 5360 5354 5090 5362 5364
subst 5096 5090 5354 5365 5105
mul0 176
law 5367
subst 5358 0 5354 5366 5368
mp 5355 5356 5369
* 159 6
= 5371 1
+ 58 6
* 159 5
+ 5374 159
= 5375 1
+ 60 6
+ 69 5
+ 5378 159
= 5379 1
+ 60 5
s 5381
+ 5378 17
s 5383
= 5384 1
+ 5129 1
s 5386
+ 5131 5
s 5388
= 5389 1
+ 5129 176
+ 5131 6
= 5392 4250
refl 5391
law 5394
subst 5393 5129 5084 5140 5395
= 1 5392
addS 5129 1
law 5398
subst 5397 5391 5387 5399 5395
subst 5390 5391 5349 5396 5400
= 5384 176
+ 5378 1
+ 5145 5
= 5403 5404
+ 5118 5
+ 5406 1
+ 5264 5
= 5407 5408
all 5409
spec 29 59 356
spec 5410 1 5411
spec 5405 5 5412
refl 5382
law 5414
subst 5402 5381 5386 5413 5415
subst 5385 5387 5349 5401 5416
addS 60 5
law 5418
subst 5380 5382 5349 5417 5419
= 5375 4254
refl 5373
law 5422
subst 5421 58 60 356 5423
subst 5376 5377 5349 5420 5424
mulS 6 1
law 5426
subst 5372 5373 5349 5425 5427
intro 5428
gen 5429
mp 5352 5370 5430
gen 5431
mp 63 5347 5432
intro 5433
* 51 176
= 5435 176
imp 56 5436
all 5437
* 51 0
= 5439 0
ind 56
mul0 51
law 5442
mp 5440 5441 5443
* 51 6
= 5445 1
+ 55 51
+ 3532 51
= 5448 1
+ 55 0
s 5450
+ 3532 0
s 5452
= 5453 1
s 55
s 3532
= 5456 176
refl 5455
law 5458
subst 5457 55 1 356 5459
= 5453 176
add0 55
law 5462
refl 5451
law 5464
subst 5461 5450 55 5463 5465
subst 5454 5455 176 5460 5466
addS 55 0
law 5468
subst 5449 5451 176 5467 5469
mulS 51 1
law 5471
subst 5446 5447 176 5470 5472
intro 5473
gen 5474
mp 5438 5444 5475
mp 57 5434 5476
intro 5477
= 3509 1
+ 5090 1
+ 5097 5
= 5481 1
= 5481 13
refl 5480
law 5484
subst 5483 5090 0 5102 5485
subst 5482 2 1 5070 5486
mulS 1 0
law 5488
subst 5479 5480 1 5487 5489
gen 5490
mp 54 5478 5491
intro 5492
* 0 176
= 5494 0
imp 49 5495
all 5496
* 0 0
= 5498 0
ind 49
mul0 0
law 5501
mp 5499 5500 5502
* 0 6
= 5504 1
+ 48 0
+ 5318 0
= 5507 1
add0 48
law 5509
subst 5508 48 0 356 5510
mulS 0 1
law 5512
subst 5505 5506 0 5511 5513
intro 5514
gen 5515
mp 5497 5503 5516
mp 50 5493 5517
intro 5518
= 113 25
= 112 17
imp 5520 5521
= 128 8
= 127 5
imp 5523 5524
all 5525
spec 40 17 356
spec 5526 5 5527
spec 5522 1 5528
= 135 1
= 868 1
spec 14 5 3571
subst 5531 13 8 5532 356
subst 5530 42 8 5533 1014
mp 36 5529 5534
intro 5535
gen 5536
gen 5537
gen 5538
mp 47 5519 5539
intro 5540
+ 17 176
= 5542 4248
imp 5543 37
imp 38 5544
all 5545
= 3578 3576
imp 5547 104
ind 38
subst 5050 3576 1 3582 356
subst 3707 3578 1 5550 4271
intro 5551
mp 5548 5549 5552
= 4360 9
inj 25 8
law 5555
+ 112 6
= 5557 1
subst 5558 4248 9 5299 356
= 1 5557
addS 17 1
law 5561
refl 5542
law 5563
subst 5560 5542 4360 5562 5564
subst 4362 5542 9 5559 5565
mp 5554 5556 5566
mp 36 356 5567
intro 5568
intro 5569
gen 5570
mp 5546 5553 5571
gen 5572
gen 5573
mp 41 5541 5574
intro 5575
+ 112 18
= 5577 1
+ 5174 5
= 5579 1
+ 4857 1
+ 17 112
+ 5582 1
+ 17 113
= 5583 5584
spec 4835 17 4836
spec 5585 1 5586
= 5579 13
spec 1012 5 1013
refl 19
law 5590
subst 5588 18 4857 5589 5591
subst 5580 5581 31 5587 5592
= 1 5579
+ 5174 1
+ 112 25
= 5595 5596
= 4973 4878
all 5598
spec 23 17 356
spec 5599 5 5600
spec 5597 1 5601
subst 5594 19 20 5602 5591
subst 5578 19 31 5593 5603
gen 5604
gen 5605
gen 5606
mp 35 5576 5607
intro 5608
+ 17 13
+ 135 17
= 1 5611
spec 5599 1 5600
spec 4834 5 5613
refl 26
law 5615
subst 5612 26 5610 5614 5616
= 5577 113
refl 20
law 5619
subst 5618 8 13 4282 5620
subst 5578 5610 26 5617 5621
subst 5580 20 26 5622 5602
gen 5623
gen 5624
gen 5625
mp 30 5609 5626
intro 5627
+ 18 176
+ 17 4248
= 5629 5630
imp 21 5631
all 5632
+ 8 0
+ 5 3576
= 5634 5635
ind 21
+ 18 0
= 5638 1
= 18 25
= 1 3578
refl 3576
law 5642
subst 5641 3576 1 3582 5643
refl 8
law 5645
subst 5640 1 3576 5644 5646
add0 8
law 5648
subst 5639 8 5635 5647 5649
mp 5636 5637 5650
+ 5174 6
= 5652 1
s 19
s 5579
= 5655 1
s 20
s 5577
= 5658 1
+ 17 9
+ 112 5249
= 5661 113
= 1 4262
subst 5663 4248 9 5299 4330
refl 5660
law 5665
subst 5662 9 4248 5664 5666
= 1 5661
addS 17 8
law 5669
subst 5668 5660 5657 5670 5666
subst 5659 5660 5630 5667 5671
= 5655 176
refl 5654
law 5674
subst 5673 19 20 356 5675
subst 5656 5657 5630 5672 5676
addS 18 1
law 5678
subst 5653 5654 5630 5677 5679
intro 5680
gen 5681
mp 5633 5651 5682
gen 5683
gen 5684
mp 24 5628 5685
intro 5686
+ 176 5
= 4248 5688
imp 14 5689
all 5690
= 3576 2
ind 14
+ 0 5
= 1 5694
refl 2
law 5696
subst 5695 2 1 5070 5697
subst 5048 1 2 5698 3582
mp 5692 5693 5699
= 5249 1
s 13
+ 6 17
= 1 5703
spec 11 1 356
spec 10 5 5705
refl 5688
law 5707
subst 5704 5688 5702 5706 5708
= 5249 176
refl 9
law 5711
subst 5710 8 13 356 5712
subst 5701 5702 5688 5709 5713
subst 4263 9 5688 5714 5299
intro 5715
gen 5716
mp 5691 5700 5717
gen 5718
mp 16 5687 5719
intro 5720
+ 6 176
s 4248
= 5722 5723
imp 10 5724
all 5725
+ 176 0
= 5727 3577
ind 10
+ 6 0
= 5730 1
subst 4212 1 3576 5644 4237
add0 176
law 5733
subst 5731 176 3577 5732 5734
mp 5728 5729 5735
+ 159 6
= 5737 1
s 7
s 4264
= 5740 1
s 9
s 5249
= 5743 176
refl 5742
law 5745
subst 5744 9 4248 5664 5746
= 5740 176
refl 5739
law 5749
subst 5748 7 9 356 5750
subst 5741 5742 5723 5747 5751
addS 6 1
law 5753
subst 5738 5739 5723 5752 5754
intro 5755
gen 5756
mp 5726 5736 5757
gen 5758
mp 12 5721 5759
intro 5760
+ 0 176
= 5762 176
imp 3 5763
all 5764
+ 0 0
= 5766 0
ind 3
add0 0
law 5769
mp 5767 5768 5770
+ 0 6
= 5772 1
s 2
s 5694
= 5775 176
refl 5774
law 5777
subst 5776 2 1 356 5778
addS 0 1
law 5780
subst 5773 5774 176 5779 5781
intro 5782
gen 5783
mp 5765 5771 5784
mp 4 5761 5785"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n3 + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((((n0 * n2) * n2) + n6) = ((n1 * n3) * n3)) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5)) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 * n2) * n2) + n6) = ((n1 * n3) * n3)) → False)) → False) → (((∀ n6 : Nat, (((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5)) → False)) → False) → ((∀ n6 : Nat, ((((n0 * (n2 * n4)) + n6) = (n1 * (n3 * n5))) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 * n2) * n2) + n6) = ((n1 * n3) * n3)) → False)) → False) → (((∀ n6 : Nat, (((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5)) → False)) → False) → ((∀ n6 : Nat, (((((n0 * (n2 + n4)) * (n2 + n4)) + n6) = ((n1 * (n3 + n5)) * (n3 + n5))) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 * n2) * n2) + n5) = ((n1 * n3) * n3)) → False)) → False) → ((∀ n5 : Nat, (((((n0 * (n4 * n2)) * (n4 * n2)) + n5) = ((n1 * (n4 * n3)) * (n4 * n3))) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 * n3) * n3) + n6) = ((n0 * n2) * n2)) → False)) → False) → (((∀ n6 : Nat, (((((n0 * (n2 + n4)) * (n2 + n4)) + n6) = ((n1 * (n3 + n5)) * (n3 + n5))) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((∃ n6 : Nat, ((n3 + n6) = n5)) → ((∃ n6 : Nat, ((((n0 * n2) * n2) + n6) = ((n1 * n3) * n3))) → (∃ n6 : Nat, ((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((((n0 * n2) * n2) + n6) = ((n1 * n3) * n3))) → ((∃ n6 : Nat, ((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5))) → (∃ n6 : Nat, (((n0 * (n2 * n4)) + n6) = (n1 * (n3 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((((n0 * n2) * n2) + n6) = ((n1 * n3) * n3))) → ((∃ n6 : Nat, ((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5))) → (∃ n6 : Nat, ((((n0 * (n2 + n4)) * (n2 + n4)) + n6) = ((n1 * (n3 + n5)) * (n3 + n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((n0 * n2) * n2) + n5) = ((n1 * n3) * n3))) → (∃ n5 : Nat, ((((n0 * (n4 * n2)) * (n4 * n2)) + n5) = ((n1 * (n4 * n3)) * (n4 * n3)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((((n1 * n3) * n3) + n6) = ((n0 * n2) * n2))) → ((∃ n6 : Nat, ((((n0 * (n2 + n4)) * (n2 + n4)) + n6) = ((n1 * (n3 + n5)) * (n3 + n5)))) → (∃ n6 : Nat, ((((n0 * n4) * n4) + n6) = ((n1 * n5) * n5))))))))))))))) :=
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
