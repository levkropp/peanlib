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
  peanis_table% "v n3
z
= 0 1
v n1
= 3 1
v n0
= 5 1
bot
imp 6 7
imp 4 8
imp 9 7
imp 2 10
v n2
= 12 1
imp 13 10
s 1
+ 15 5
v n4
= 16 17
imp 18 7
all 19
imp 20 7
= 16 0
imp 22 7
all 23
imp 24 7
= 3 12
imp 2 26
s 12
+ 28 5
= 29 17
imp 30 7
all 31
imp 32 7
* 17 5
+ 34 12
= 35 0
imp 36 7
all 37
imp 38 7
imp 39 7
imp 33 40
imp 41 7
imp 21 42
imp 43 7
imp 27 44
imp 45 7
= 5 0
imp 47 7
imp 46 48
imp 49 7
imp 25 50
imp 21 51
imp 52 7
imp 14 53
imp 54 7
imp 55 7
imp 11 56
imp 57 7
imp 58 7
all 59
imp 60 7
imp 61 7
all 62
imp 63 7
all 64
all 65
= 16 3
imp 67 7
all 68
imp 69 7
imp 33 48
imp 71 7
imp 72 7
imp 25 73
imp 74 7
imp 75 7
imp 21 76
imp 77 7
imp 70 78
imp 58 79
all 80
all 81
all 82
all 83
v n6
v n5
+ 85 86
* 87 87
+ 88 85
s 89
+ 90 5
* 15 3
s 92
= 91 93
imp 94 7
all 95
imp 96 7
* 5 93
+ 98 89
= 12 99
imp 100 7
all 101
imp 102 7
imp 103 7
imp 97 104
imp 105 7
+ 17 0
* 107 107
+ 108 17
s 109
+ 110 5
= 111 93
imp 112 7
all 113
imp 114 7
+ 98 109
= 12 116
imp 117 7
all 118
imp 119 7
imp 120 7
imp 115 121
imp 122 7
s 0
+ 124 5
= 125 1
imp 126 7
all 127
imp 128 7
* 124 17
s 130
= 29 131
imp 132 7
all 133
imp 134 7
* 5 131
+ 136 12
= 86 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
s 3
+ 145 5
s 124
* 147 17
s 148
= 146 149
imp 150 7
all 151
imp 152 7
* 5 149
+ 154 3
= 86 155
imp 156 7
all 157
imp 158 7
imp 159 7
imp 153 160
imp 161 7
+ 0 12
* 163 163
+ 164 0
= 86 165
+ 3 5
* 167 167
+ 168 3
= 17 169
imp 170 59
imp 171 7
imp 172 7
imp 166 173
imp 174 7
imp 175 7
all 176
imp 177 7
imp 178 7
all 179
imp 180 7
imp 181 7
all 182
imp 183 7
imp 184 7
all 185
imp 186 7
imp 162 187
imp 144 188
imp 129 189
all 190
all 191
all 192
imp 193 7
imp 123 194
imp 195 7
imp 196 7
imp 106 197
imp 198 7
imp 199 7
all 200
imp 201 7
imp 202 7
all 203
imp 204 7
= 0 3
= 12 5
imp 207 7
imp 206 208
imp 209 7
imp 205 210
all 211
all 212
all 213
all 214
v n9
v n8
+ 216 217
* 218 218
+ 219 216
s 220
+ 221 5
= 222 93
imp 223 7
all 224
imp 225 7
+ 98 220
= 12 227
imp 228 7
all 229
imp 230 7
imp 231 7
imp 226 232
imp 233 7
v n7
s 235
* 236 3
s 237
= 91 238
imp 239 7
all 240
imp 241 7
* 5 238
+ 243 89
= 12 244
imp 245 7
all 246
imp 247 7
imp 248 7
imp 242 249
imp 250 7
v n10
= 125 252
imp 253 7
all 254
imp 255 7
imp 256 189
all 257
all 258
all 259
imp 260 7
imp 251 261
imp 262 7
imp 263 7
imp 234 264
imp 265 7
imp 266 7
all 267
imp 268 7
imp 269 7
all 270
imp 271 7
s 236
* 273 3
s 274
= 111 275
imp 276 7
all 277
imp 278 7
* 5 275
+ 280 109
= 12 281
imp 282 7
all 283
imp 284 7
imp 285 7
imp 279 286
imp 287 7
s 252
= 125 289
imp 290 7
all 291
imp 292 7
imp 293 189
all 294
all 295
all 296
imp 297 7
imp 288 298
imp 299 7
imp 300 7
imp 234 301
imp 302 7
imp 303 7
all 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 58 309
imp 272 310
all 311
all 312
all 313
all 314
all 315
all 316
all 317
+ 235 85
* 319 319
+ 320 235
s 321
+ 322 5
= 323 93
imp 324 7
all 325
imp 326 7
+ 98 321
= 12 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 327 333
imp 334 7
s 86
* 336 3
s 337
= 111 338
imp 339 7
all 340
imp 341 7
* 5 338
+ 343 109
= 12 344
imp 345 7
all 346
imp 347 7
imp 348 7
imp 342 349
imp 350 7
= 125 217
imp 352 7
all 353
imp 354 7
imp 355 189
all 356
all 357
all 358
imp 359 7
imp 351 360
imp 361 7
imp 362 7
imp 335 363
imp 364 7
imp 365 7
all 366
imp 367 7
imp 368 7
all 369
imp 370 7
imp 371 7
all 372
imp 373 7
imp 374 7
all 375
imp 376 7
all 377
all 378
all 379
= 111 238
imp 381 7
all 382
imp 383 7
+ 243 109
= 12 385
imp 386 7
all 387
imp 388 7
imp 389 7
imp 384 390
imp 391 7
imp 392 261
imp 393 7
imp 394 7
imp 234 395
imp 396 7
imp 397 7
all 398
imp 399 7
imp 400 7
all 401
imp 402 7
imp 403 210
imp 272 404
all 405
all 406
all 407
all 408
all 409
all 410
all 411
imp 309 58
imp 272 413
all 414
all 415
all 416
all 417
all 418
all 419
all 420
+ 12 0
+ 422 5
= 423 86
imp 424 7
all 425
imp 426 7
imp 70 427
imp 371 428
all 429
all 430
all 431
all 432
all 433
imp 70 33
imp 309 435
imp 272 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
s 85
s 445
* 446 3
s 447
= 111 448
imp 449 7
all 450
imp 451 7
* 5 448
+ 453 109
= 12 454
imp 455 7
all 456
imp 457 7
imp 458 7
imp 452 459
imp 460 7
s 216
= 125 462
imp 463 7
all 464
imp 465 7
imp 466 189
all 467
all 468
all 469
imp 470 7
imp 461 471
imp 472 7
imp 473 7
imp 106 474
imp 475 7
imp 476 7
all 477
imp 478 7
imp 479 7
all 480
imp 481 7
imp 482 8
imp 483 7
imp 484 7
all 485
imp 486 7
imp 487 7
all 488
imp 489 7
all 490
all 491
imp 492 7
imp 444 493
imp 494 7
imp 495 7
imp 434 496
imp 497 7
imp 498 7
imp 421 499
imp 500 7
imp 501 7
imp 412 502
imp 503 7
imp 504 7
imp 380 505
imp 506 7
imp 507 7
imp 318 508
imp 509 7
imp 510 7
imp 215 511
imp 512 7
imp 513 7
imp 84 514
imp 515 7
imp 516 7
imp 66 517
imp 518 7"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 8 6
imp 105 89
all 106
imp 107 89
all 108
= 5 1
= 25 5
imp 111 89
all 112
imp 113 89
imp 110 114
all 115
all 116
v n3
+ 118 1
= 119 17
imp 120 89
all 121
imp 122 89
= 119 5
imp 124 89
all 125
imp 126 89
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 1
= 134 118
imp 135 89
all 136
imp 137 89
+ 133 17
+ 139 1
+ 118 5
= 140 141
imp 142 89
all 143
imp 144 89
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 17
+ 152 1
* 118 5
= 153 154
imp 155 89
all 156
imp 157 89
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 1
= 165 18
imp 166 89
all 167
imp 168 89
imp 169 123
all 170
all 171
all 172
s 17
+ 174 1
= 175 6
imp 176 89
all 177
imp 178 89
imp 114 179
all 180
all 181
= 7 5
imp 183 89
all 184
imp 185 89
imp 186 89
all 187
= 175 5
imp 189 89
all 190
imp 191 89
imp 110 89
imp 192 193
all 194
all 195
= 1 0
imp 197 89
s 1
= 5 199
imp 200 89
all 201
imp 202 89
imp 198 203
all 204
imp 114 89
= 8 17
imp 207 89
all 208
imp 209 89
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
+ 133 118
s 222
+ 223 1
= 224 18
imp 225 89
all 226
imp 227 89
* 222 222
+ 229 133
s 230
+ 231 1
* 18 18
+ 233 17
= 232 234
imp 235 89
all 236
imp 237 89
imp 228 238
all 239
all 240
all 241
all 242
+ 118 17
* 244 244
+ 245 118
* 8 8
+ 247 5
= 246 248
= 244 8
imp 249 250
all 251
all 252
all 253
all 254
= 118 5
= 17 1
imp 257 89
imp 256 258
imp 259 89
imp 249 260
all 261
all 262
all 263
all 264
+ 51 1
= 266 5
imp 267 89
all 268
imp 269 89
imp 270 203
all 271
= 266 6
imp 273 89
all 274
imp 275 89
all 276
s 118
= 7 278
imp 279 89
all 280
imp 281 89
* 278 1
+ 283 5
= 284 17
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
all 295
= 7 118
imp 297 89
all 298
imp 299 89
+ 69 1
= 301 118
imp 302 89
imp 300 303
imp 304 89
imp 305 89
all 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 270 311
all 312
all 313
= 17 0
= 1 118
imp 315 316
= 266 118
imp 318 89
all 319
imp 320 89
* 118 1
+ 322 5
= 323 133
imp 324 89
all 325
imp 326 89
imp 327 89
imp 300 328
imp 329 89
imp 321 330
imp 331 89
imp 317 332
imp 333 89
imp 305 334
all 335
all 336
all 337
all 338
= 5 0
= 1 17
imp 340 341
= 266 17
imp 343 89
all 344
imp 345 89
= 7 17
imp 347 89
all 348
imp 349 89
+ 70 5
= 351 118
imp 352 89
all 353
imp 354 89
imp 355 89
imp 350 356
imp 357 89
imp 346 358
imp 359 89
imp 342 360
imp 361 89
imp 362 89
all 363
imp 364 89
all 365
all 366
= 118 0
imp 340 198
imp 369 89
imp 368 370
imp 315 370
= 266 133
imp 373 89
all 374
imp 375 89
= 5 17
imp 368 377
= 175 133
imp 379 89
all 380
imp 381 89
* 133 1
+ 383 17
= 384 118
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 376 391
imp 392 89
imp 378 393
imp 394 89
imp 316 89
imp 395 396
imp 397 89
imp 321 398
imp 376 399
imp 400 89
imp 372 401
imp 402 89
imp 403 89
imp 371 404
imp 405 89
imp 406 89
all 407
imp 408 89
imp 409 89
all 410
imp 411 89
all 412
all 413
imp 382 396
imp 415 89
imp 416 89
imp 321 417
imp 418 89
imp 419 89
imp 376 420
imp 421 89
imp 270 422
imp 406 423
all 424
all 425
all 426
all 427
imp 206 350
all 429
all 430
s 133
+ 432 1
v n5
s 434
= 433 435
imp 436 89
all 437
imp 438 89
* 432 5
+ 440 118
= 441 434
* 432 1
+ 443 17
= 444 434
imp 445 210
imp 442 446
imp 439 447
all 448
all 449
all 450
all 451
all 452
all 453
= 175 278
imp 455 89
all 456
imp 457 89
+ 283 17
= 459 133
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
= 284 133
imp 467 89
all 468
imp 469 89
imp 470 89
imp 282 471
imp 472 89
imp 473 110
imp 466 474
all 475
all 476
all 477
all 478
* 174 118
s 480
= 7 481
imp 482 89
all 483
imp 484 89
* 1 481
+ 486 5
= 133 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
* 481 1
+ 495 5
= 496 133
imp 497 89
all 498
imp 499 89
imp 500 89
imp 485 501
imp 502 89
imp 494 503
all 504
all 505
all 506
all 507
* 278 133
s 509
= 175 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 17
= 434 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
= 7 510
imp 524 89
all 525
imp 526 89
+ 515 5
= 434 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 527 533
imp 534 89
imp 535 110
imp 523 536
all 537
all 538
all 539
all 540
all 541
* 51 5
s 543
= 433 544
imp 545 89
all 546
imp 547 89
* 1 544
+ 549 133
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 548 555
imp 556 89
+ 278 1
= 558 544
imp 559 89
all 560
imp 561 89
+ 549 118
= 17 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
= 558 0
imp 571 89
all 572
imp 573 89
s 278
* 575 133
s 576
= 7 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 5
= 434 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
= 434 246
= 133 248
imp 592 407
imp 593 89
imp 594 89
imp 591 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 590 609
imp 523 610
imp 574 611
all 612
all 613
all 614
imp 615 89
imp 570 616
imp 617 89
imp 618 89
imp 557 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 110
all 628
all 629
v n6
+ 631 434
* 632 632
+ 633 631
s 634
+ 635 1
= 636 544
imp 637 89
all 638
imp 639 89
+ 549 634
= 17 641
imp 642 89
all 643
imp 644 89
imp 645 89
imp 640 646
imp 647 89
= 232 544
imp 649 89
all 650
imp 651 89
+ 549 230
= 17 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 652 658
imp 659 89
imp 660 616
imp 661 89
imp 662 89
imp 648 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 260
all 672
all 673
all 674
all 675
= 266 69
imp 677 89
all 678
imp 679 89
imp 270 680
imp 346 681
all 682
all 683
= 322 17
imp 685 89
all 686
imp 687 89
= 322 69
imp 689 89
all 690
imp 691 89
imp 688 692
all 693
all 694
all 695
imp 179 114
all 697
all 698
= 25 69
imp 700 89
all 701
imp 702 89
imp 270 703
all 704
all 705
= 8 118
imp 707 89
all 708
imp 709 89
= 59 17
imp 711 89
all 712
imp 713 89
imp 710 714
imp 270 715
all 716
imp 127 89
imp 717 718
imp 719 89
imp 720 89
imp 270 721
imp 722 89
imp 723 89
all 724
imp 725 89
all 726
all 727
imp 503 494
all 729
all 730
all 731
all 732
imp 494 89
all 734
imp 735 89
all 736
all 737
all 738
* 5 5
* 5 740
s 741
= 58 742
imp 743 89
all 744
imp 745 89
imp 270 746
all 747
* 118 17
* 749 59
* 154 70
= 750 751
all 752
all 753
all 754
all 755
= 8 133
imp 757 89
all 758
imp 759 89
= 59 434
imp 761 89
all 762
imp 763 89
imp 760 764
imp 270 765
all 766
= 25 118
imp 768 89
all 769
imp 770 89
* 174 434
s 772
* 773 5
* 278 434
s 775
* 776 1
s 777
= 774 778
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 350 785
imp 771 786
imp 767 787
imp 376 788
all 789
all 790
all 791
all 792
s 70
* 5 794
+ 795 1
* 17 796
s 797
s 69
* 799 794
= 798 800
all 801
all 802
all 803
= 59 118
imp 805 89
all 806
imp 807 89
imp 210 808
imp 270 809
all 810
* 6 133
s 812
* 813 1
* 510 17
s 815
= 814 816
imp 817 89
all 818
imp 819 89
imp 300 820
all 821
imp 822 89
all 823
imp 824 89
imp 811 825
imp 346 826
all 827
all 828
s 283
+ 749 5
* 830 831
+ 17 832
* 1 831
+ 834 17
* 835 278
+ 836 5
= 833 837
all 838
all 839
all 840
all 841
* 510 1
= 843 5
imp 844 89
all 845
imp 846 89
+ 434 5
= 848 516
imp 849 89
all 850
imp 851 89
imp 852 89
imp 514 853
imp 854 89
imp 847 855
imp 523 856
all 857
all 858
all 859
all 860
all 861
= 59 133
imp 863 89
all 864
imp 865 89
imp 710 866
imp 270 867
all 868
= 5 516
imp 870 89
all 871
imp 872 89
imp 873 89
imp 514 874
imp 875 89
= 175 434
imp 877 89
all 878
imp 879 89
* 174 631
s 881
= 7 882
imp 883 89
all 884
imp 885 89
v n7
* 1 882
+ 888 5
= 887 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 886 894
imp 895 89
= 118 889
imp 897 89
all 898
imp 899 89
imp 900 89
imp 886 901
imp 902 89
imp 896 903
imp 880 904
all 905
all 906
imp 907 89
imp 876 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 710 913
imp 869 914
imp 321 915
all 916
all 917
all 918
all 919
imp 494 760
all 921
all 922
all 923
all 924
= 134 5
imp 926 89
all 927
imp 928 89
* 174 133
s 930
= 7 931
imp 932 89
all 933
imp 934 89
* 1 931
+ 936 5
= 118 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 935 942
imp 943 89
imp 896 944
imp 880 945
all 946
all 947
imp 948 89
all 949
imp 950 89
imp 929 951
imp 717 952
imp 270 953
all 954
all 955
all 956
all 957
s 440
= 558 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 118
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
= 175 631
imp 973 89
all 974
imp 975 89
* 174 887
s 977
= 7 978
imp 979 89
all 980
imp 981 89
v n8
* 1 978
+ 984 5
= 983 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 982 990
imp 991 89
imp 992 494
imp 976 993
all 994
all 995
imp 996 89
imp 972 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
all 1005
all 1006
all 1007
all 1008
* 174 983
s 1010
= 7 1011
imp 1012 89
all 1013
imp 1014 89
v n9
* 1 1011
+ 1017 5
= 1016 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1015 1023
imp 1024 89
imp 1025 896
imp 880 1026
all 1027
all 1028
= 175 118
imp 1030 89
all 1031
imp 1032 89
= 434 937
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 935 1038
imp 1039 89
imp 1040 896
imp 1033 1041
imp 1029 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
s 631
+ 1051 1
= 1052 544
imp 1053 89
all 1054
imp 1055 89
+ 549 631
= 17 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1056 1062
imp 1063 89
+ 435 1
* 278 5
s 1066
= 1065 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 434
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
= 558 631
imp 1081 89
all 1082
imp 1083 89
imp 1084 611
all 1085
all 1086
all 1087
imp 1088 89
imp 1080 1089
imp 1090 89
imp 1091 89
imp 1064 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
= 631 246
= 434 248
imp 1102 407
imp 1103 89
imp 1104 89
imp 1101 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
* 575 5
s 1120
= 433 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 133
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
= 558 1051
imp 1135 89
all 1136
imp 1137 89
imp 1138 611
all 1139
all 1140
all 1141
imp 1142 89
imp 1134 1143
imp 1144 89
imp 1145 89
imp 1064 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1119 1154
imp 1100 1155
all 1156
all 1157
all 1158
all 1159
+ 887 631
* 1161 1161
+ 1162 887
= 1163 246
+ 434 133
* 1165 1165
+ 1166 434
= 1167 248
imp 1168 407
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 406 1185
all 1186
all 1187
all 1188
all 1189
+ 1016 983
* 1191 1191
+ 1192 1016
s 1193
+ 1194 1
= 1195 544
imp 1196 89
all 1197
imp 1198 89
+ 549 1193
= 17 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1199 1205
imp 1206 89
s 887
* 1208 5
s 1209
= 636 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 634
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
v n10
= 558 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 611
all 1229
all 1230
all 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1235 89
imp 1207 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
s 1208
* 1245 5
s 1246
= 232 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 230
= 17 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
s 1224
= 558 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 611
all 1266
all 1267
all 1268
imp 1269 89
imp 1260 1270
imp 1271 89
imp 1272 89
imp 1207 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 406 1281
imp 1244 1282
all 1283
all 1284
all 1285
all 1286
all 1287
all 1288
all 1289
imp 570 619
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
all 1298
s 1163
+ 1300 1
= 1301 544
imp 1302 89
all 1303
imp 1304 89
+ 549 1163
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
* 435 5
s 1314
= 232 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 230
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
= 558 983
imp 1329 89
all 1330
imp 1331 89
imp 1332 611
all 1333
all 1334
all 1335
imp 1336 89
imp 1328 1337
imp 1338 89
imp 1339 89
imp 1313 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
all 1354
all 1355
all 1356
= 1065 544
imp 1358 89
all 1359
imp 1360 89
+ 549 434
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1361 1367
imp 1368 89
imp 1369 1146
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
= 558 887
imp 1378 89
all 1379
imp 1380 89
imp 1381 611
all 1382
all 1383
all 1384
imp 1385 89
imp 972 1386
imp 1387 89
imp 1388 89
imp 1064 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 133 246
= 631 248
imp 1399 407
imp 1400 89
imp 1401 89
imp 1398 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1397 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1377 1422
all 1423
all 1424
all 1425
s 435
* 1427 5
s 1428
= 232 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 230
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
s 983
= 558 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 611
all 1448
all 1449
all 1450
imp 1451 89
imp 1442 1452
imp 1453 89
imp 1454 89
imp 1313 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
= 232 1210
imp 1464 89
all 1465
imp 1466 89
+ 1215 230
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1467 1473
imp 1474 89
imp 1475 1233
imp 1476 89
imp 1477 89
imp 1207 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 315 89
imp 368 1487
imp 1488 89
imp 340 1489
imp 197 1489
= 118 1
imp 340 1492
= 433 17
imp 1494 89
all 1495
imp 1496 89
+ 70 133
= 1498 5
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 346 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 37 89
imp 1509 1510
imp 1511 89
imp 270 1512
imp 346 1513
imp 1514 89
imp 1491 1515
imp 1516 89
imp 1517 89
imp 1490 1518
imp 1519 89
imp 1520 89
imp 1486 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1463 1529
all 1530
all 1531
all 1532
all 1533
all 1534
= 558 434
imp 1536 89
all 1537
imp 1538 89
* 133 118
+ 1540 17
= 1541 434
imp 1542 89
imp 1539 1543
imp 1544 89
= 7 434
imp 1546 89
all 1547
imp 1548 89
* 133 5
+ 1550 1
= 1551 434
imp 1552 89
imp 1549 1553
imp 1554 89
imp 1555 260
imp 1545 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
= 5 118
imp 315 1564
+ 322 17
= 1566 133
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1033 1571
imp 1572 89
imp 321 1573
imp 1574 89
imp 1565 1575
imp 1576 89
imp 334 110
imp 1577 1578
all 1579
all 1580
all 1581
all 1582
= 434 0
imp 1584 1489
= 133 0
imp 1586 1489
= 266 631
imp 1588 89
all 1589
imp 1590 89
= 266 434
imp 1592 89
all 1593
imp 1594 89
= 118 133
imp 1584 1596
= 433 631
imp 1598 89
all 1599
imp 1600 89
* 631 1
+ 1602 133
= 1603 434
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1601 1608
imp 1609 89
imp 1591 1610
imp 1611 89
imp 1597 1612
imp 1613 89
= 17 434
imp 1615 89
imp 1614 1616
imp 1617 89
imp 1595 1618
imp 1591 1619
imp 1620 89
imp 1587 1621
imp 1622 89
imp 1623 89
imp 1585 1624
imp 1625 89
imp 1584 370
imp 1586 370
= 5 133
imp 1584 1629
+ 1602 17
= 1631 434
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 976 1636
imp 1637 89
imp 1591 1638
imp 1639 89
imp 1630 1640
imp 1641 89
= 1 434
imp 1643 89
imp 1642 1644
imp 1645 89
imp 1595 1646
imp 1591 1647
imp 1648 89
imp 1628 1649
imp 1650 89
imp 1651 89
imp 1627 1652
imp 1653 89
imp 1654 260
imp 1626 1655
all 1656
all 1657
all 1658
all 1659
all 1660
all 1661
imp 1486 260
imp 1244 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
imp 1281 406
imp 1244 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
all 1679
+ 17 118
+ 1681 1
= 1682 434
imp 1683 89
all 1684
imp 1685 89
imp 270 1686
imp 1348 1687
all 1688
all 1689
all 1690
all 1691
all 1692
imp 270 382
imp 1281 1694
imp 1244 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
s 1051
* 1704 5
s 1705
= 232 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 230
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
s 1016
= 558 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 611
all 1725
all 1726
all 1727
imp 1728 89
imp 1719 1729
imp 1730 89
imp 1731 89
imp 648 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 198
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
all 1748
all 1749
imp 1750 89
imp 1703 1751
imp 1752 89
imp 1753 89
imp 1693 1754
imp 1755 89
imp 1756 89
imp 1680 1757
imp 1758 89
imp 1759 89
imp 1671 1760
imp 1761 89
imp 1762 89
imp 1357 1763
imp 1764 89
imp 1765 89
imp 1290 1766
imp 1767 89
imp 1768 89
imp 676 1769
imp 1770 89
imp 1771 89
imp 428 1772
imp 1773 89
hyp
mp 414 1775 1775
mp 428 1775 1775
mp 676 1775 1775
mp 1290 1775 1775
mp 1357 1775 1775
mp 1671 1775 1775
mp 1680 1775 1775
mp 1693 1775 1775
mp 1703 1775 1775
mp 1750 1784 1775
intro 1785
mp 1753 1783 1786
intro 1787
mp 1756 1782 1788
intro 1789
mp 1759 1781 1790
intro 1791
mp 1762 1780 1792
intro 1793
mp 1765 1779 1794
intro 1795
mp 1768 1778 1796
intro 1797
mp 1771 1777 1798
intro 1799
mp 1774 1776 1800
intro 1801
intro 1802
imp 1740 89
all 1804
imp 1805 89
imp 1806 89
all 1807
+ 983 631
* 1809 1809
+ 1810 983
s 1811
+ 1812 1
= 1813 544
imp 1814 89
all 1815
imp 1816 89
+ 549 1811
= 17 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1817 1823
imp 1824 89
imp 1825 1340
imp 1826 89
imp 1827 89
all 1828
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
all 1839
spec 1356 5 1775
spec 1840 1 1841
spec 1354 6 1842
imp 1313 1273
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 198
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
+ 983 887
* 1860 1860
+ 1861 983
s 1862
+ 1863 1
= 1864 544
imp 1865 89
all 1866
imp 1867 89
+ 549 1862
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
s 1443
* 1877 5
s 1878
= 232 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 230
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
v n11
s 1893
= 558 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 611
all 1899
all 1900
all 1901
imp 1902 89
imp 1892 1903
imp 1904 89
imp 1905 89
imp 1876 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 198
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 433 133
imp 1923 89
all 1924
imp 1925 89
spec 187 118 1775
+ 17 432
+ 1928 1
= 1929 133
imp 1930 89
all 1931
imp 1932 89
= 433 1928
imp 1934 89
all 1935
imp 1936 89
+ 118 435
= 1065 1938
imp 1939 89
all 1940
imp 1941 89
+ 1938 1
= 1943 5
imp 1944 89
all 1945
imp 1946 89
= 1065 5
imp 1948 89
all 1949
imp 1950 89
imp 1947 1951
imp 1942 1952
= 1052 17
imp 1954 89
all 1955
imp 1956 89
= 1052 5
imp 1958 89
all 1959
imp 1960 89
imp 114 1961
imp 1957 1962
all 1963
+ 5 278
spec 131 278 1775
spec 1964 1965 1966
spec 1953 118 1967
= 433 432
imp 1969 89
all 1970
imp 1971 89
= 1065 435
imp 1973 89
all 1974
imp 1975 89
imp 1951 1951
imp 1976 1977
spec 1964 278 1966
spec 1978 1965 1979
= 278 278
= 432 1
imp 1982 1951
spec 116 278 1775
spec 1983 278 1984
refl 278
law 1986
mp 1981 1985 1987
mp 1972 1980 1988
+ 432 17
+ 1990 1
= 1991 1928
imp 1992 89
all 1993
imp 1994 89
= 433 1990
imp 1996 89
all 1997
imp 1998 89
+ 435 118
= 1065 2000
imp 2001 89
all 2002
imp 2003 89
+ 2000 1
= 2005 5
imp 2006 89
all 2007
imp 2008 89
imp 2009 1951
imp 2004 2010
+ 278 5
spec 1964 2012 1966
spec 2011 1965 2013
= 2012 2012
spec 1997 5 1775
refl 2012
law 2017
mp 2015 2016 2018
intro 2019
mp 1999 2014 2020
= 2012 1965
= 1990 1
imp 2023 2009
spec 116 2012 1775
spec 2024 1965 2025
+ 5 118
+ 51 2027
= 1 1928
= 1928 1
+ 51 118
+ 5 2031
+ 17 266
+ 51 25
= 2033 2034
+ 118 8
+ 5 119
= 2036 2037
all 2038
spec 34 5 1775
spec 2039 51 2040
spec 2035 118 2041
= 1928 25
+ 118 51
+ 1 133
= 134 2045
spec 15 118 1775
spec 2046 51 2047
+ 133 51
= 1 2049
= 2049 1
+ 118 0
s 2052
+ 133 0
s 2054
= 2055 199
add0 118
law 2057
refl 2053
law 2059
subst 2056 2052 118 2058 2060
addS 118 0
law 2062
subst 2051 2053 278 2061 2063
refl 2044
law 2065
subst 2050 2044 278 2064 2066
subst 1982 2044 2031 2048 2067
refl 1965
law 2069
subst 2043 278 2031 2068 2070
subst 2030 2032 2028 2042 2071
subst 2029 1965 2028 2072 2070
+ 2031 5
+ 51 133
+ 2075 17
= 2076 1
+ 51 141
+ 51 139
= 2079 266
spec 2046 5 2047
refl 2078
law 2082
subst 2080 141 2027 2081 2083
+ 2075 1
+ 51 134
= 2085 2086
+ 51 5
+ 2088 1
+ 51 8
= 2089 2090
all 2091
spec 23 51 1775
spec 2092 118 2093
spec 2087 5 2094
subst 2077 2078 2028 2084 2095
= 1990 42
subst 2097 278 2031 2068 2018
subst 2023 2074 2028 2096 2098
subst 2023 2028 1965 2073 2099
mp 2022 2026 2100
mp 1995 2021 2101
mp 1937 1989 2102
mp 1937 1968 2103
+ 434 118
* 2105 2105
+ 2106 434
s 2107
+ 2108 1
= 2109 1247
imp 2110 89
all 2111
imp 2112 89
+ 1252 2107
= 17 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2113 2119
imp 2120 89
imp 2121 1270
imp 2122 89
imp 2123 89
imp 1313 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
= 1943 434
imp 2133 89
all 2134
imp 2135 89
imp 270 2136
imp 2132 2137
+ 17 1051
+ 2139 1
= 2140 631
imp 2141 89
all 2142
imp 2143 89
imp 270 2144
imp 1914 2145
all 2146
imp 1207 1340
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
= 1682 887
imp 2156 89
all 2157
imp 2158 89
imp 270 2159
imp 2155 2160
all 2161
all 2162
+ 1224 631
* 2164 2164
+ 2165 1224
s 2166
+ 2167 1
= 2168 544
imp 2169 89
all 2170
imp 2171 89
+ 549 2166
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
imp 2180 1340
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
= 1682 983
imp 2189 89
all 2190
imp 2191 89
imp 270 2192
imp 2188 2193
all 2194
all 2195
all 2196
spec 1692 118 1775
spec 2197 17 2198
spec 2163 278 2199
spec 2147 5 2200
spec 2138 1 2201
mp 1740 2202 1775
mp 270 2203 1775
mp 1933 2104 2204
mp 1926 1927 2205
intro 2206
dne 2207
intro 2208
= 0 1
imp 2210 89
imp 2211 270
imp 97 2212
spec 216 0 1775
spec 2213 1 2214
spec 97 1 1775
mp 97 2215 2216
refl 0
law 2218
subst 197 0 1 1775 2219
mp 197 1775 2220
intro 2221
mp 2211 2217 2222
mp 270 2209 2223
mp 1922 1775 2224
intro 2225
imp 2132 198
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
spec 1920 5 1775
spec 2229 1 1775
mp 1740 1775 1775
mp 197 2234 1775
intro 2235
mp 1742 2233 2236
intro 2237
mp 2231 2232 2238
intro 2239
mp 1922 1775 2240
intro 2241
mp 198 2226 2242
intro 2243
dne 2244
mp 1922 1775 2245
intro 2246
gen 2247
mp 1805 1775 2248
intro 2249
dne 2250
mp 1859 1775 2251
intro 2252
gen 2253
mp 1808 1843 2254
intro 2255
dne 2256
gen 2257
gen 2258
mp 1750 1803 2259
intro 2260
intro 1775
mp 316 1775 1775
intro 2263
intro 2264
mp 415 1775 2265
intro 2266
dne 2267
mp 316 2262 2268
intro 2269
mp 382 1775 1775
intro 2271
intro 2272
mp 415 1775 2273
intro 2274
dne 2275
mp 382 2270 2276
intro 2277
mp 416 1775 1775
intro 2279
intro 2280
mp 418 1775 2281
intro 2282
dne 2283
mp 416 2278 2284
intro 2285
mp 321 1775 1775
intro 2287
intro 2288
mp 418 1775 2289
intro 2290
dne 2291
mp 321 2286 2292
intro 2293
mp 419 1775 1775
intro 2295
intro 2296
mp 421 1775 2297
intro 2298
dne 2299
mp 419 2294 2300
intro 2301
mp 376 1775 1775
intro 2303
intro 2304
mp 421 1775 2305
intro 2306
dne 2307
mp 376 2302 2308
intro 2309
imp 315 198
imp 2311 89
imp 1586 2312
imp 368 2312
= 17 118
imp 1586 2315
* 434 1
+ 2317 118
= 2318 133
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 1539 2323
imp 2324 89
imp 1595 2325
imp 2326 89
imp 2316 2327
imp 2328 89
= 1 133
imp 2330 89
imp 2329 2331
imp 2332 89
imp 376 2333
imp 1595 2334
imp 2335 89
imp 2314 2336
imp 2337 89
imp 2338 89
imp 2313 2339
imp 2340 89
imp 1539 2331
imp 2342 89
imp 2343 89
imp 376 2344
imp 2345 89
imp 2346 89
imp 1595 2347
imp 2348 89
imp 270 2349
imp 2341 2350
imp 976 1644
imp 2352 89
imp 2353 89
imp 1595 2354
imp 2355 89
imp 2356 89
imp 1591 2357
imp 2358 89
imp 270 2359
imp 1654 2360
all 2361
= 631 0
imp 2363 370
= 266 887
imp 2365 89
all 2366
imp 2367 89
imp 2363 377
= 175 887
imp 2370 89
all 2371
imp 2372 89
* 887 1
+ 2374 17
= 2375 118
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2368 2382
imp 2383 89
imp 2369 2384
imp 2385 89
= 1 631
imp 2387 89
imp 2386 2388
imp 2389 89
imp 321 2390
imp 2368 2391
imp 2392 89
imp 372 2393
imp 2394 89
imp 2395 89
imp 2364 2396
imp 2397 89
imp 2373 2388
imp 2399 89
imp 2400 89
imp 321 2401
imp 2402 89
imp 2403 89
imp 2368 2404
imp 2405 89
imp 270 2406
imp 2398 2407
all 2408
all 2409
spec 427 118 1775
spec 2410 17 2411
spec 2362 5 2412
spec 2351 1 2413
+ 1224 1016
* 2415 2415
+ 2416 1224
s 2417
+ 2418 1
= 2419 544
imp 2420 89
all 2421
imp 2422 89
+ 549 2417
= 17 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
* 1443 5
s 2432
= 1301 2433
imp 2434 89
all 2435
imp 2436 89
* 1 2433
+ 2438 1163
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2437 2444
imp 2445 89
= 558 1893
imp 2447 89
all 2448
imp 2449 89
imp 2450 611
all 2451
all 2452
all 2453
imp 2454 89
imp 2446 2455
imp 2456 89
imp 2457 89
imp 2431 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
= 2109 1879
imp 2467 89
all 2468
imp 2469 89
+ 1884 2107
= 17 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2470 2476
imp 2477 89
imp 2478 1903
imp 2479 89
imp 2480 89
imp 2431 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 2341
imp 2466 2490
+ 1893 1224
* 2492 2492
+ 2493 1893
s 2494
+ 2495 1
= 2496 544
imp 2497 89
all 2498
imp 2499 89
+ 549 2494
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
* 1720 5
s 2509
= 1864 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 1862
= 17 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
v n12
= 558 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 611
all 2529
all 2530
all 2531
imp 2532 89
imp 2523 2533
imp 2534 89
imp 2535 89
imp 2508 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
s 1720
* 2545 5
s 2546
= 232 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 230
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
s 2524
= 558 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 611
all 2566
all 2567
all 2568
imp 2569 89
imp 2560 2570
imp 2571 89
imp 2572 89
imp 2508 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 1654
imp 2544 2582
all 2583
+ 2524 1893
* 2585 2585
+ 2586 2524
s 2587
+ 2588 1
= 2589 544
imp 2590 89
all 2591
imp 2592 89
+ 549 2587
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
+ 1016 434
* 2602 2602
+ 2603 1016
s 2604
+ 2605 1
* 1261 5
s 2607
= 2606 2608
imp 2609 89
all 2610
imp 2611 89
* 1 2608
+ 2613 2604
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2612 2619
imp 2620 89
v n13
= 558 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 611
all 2627
all 2628
all 2629
imp 2630 89
imp 2621 2631
imp 2632 89
imp 2633 89
imp 2601 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
s 1261
* 2643 5
s 2644
= 232 2645
imp 2646 89
all 2647
imp 2648 89
* 1 2645
+ 2650 230
= 17 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2649 2656
imp 2657 89
s 2622
= 558 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 611
all 2664
all 2665
all 2666
imp 2667 89
imp 2658 2668
imp 2669 89
imp 2670 89
imp 2601 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 2398
imp 2642 2680
all 2681
all 2682
+ 2622 2524
* 2684 2684
+ 2685 2622
s 2686
+ 2687 1
= 2688 544
imp 2689 89
all 2690
imp 2691 89
+ 549 2686
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
* 1894 5
s 2701
= 636 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 634
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
v n14
= 558 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 611
all 2721
all 2722
all 2723
imp 2724 89
imp 2715 2725
imp 2726 89
imp 2727 89
imp 2700 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
s 1894
* 2737 5
s 2738
= 232 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 230
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
s 2716
= 558 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 611
all 2758
all 2759
all 2760
imp 2761 89
imp 2752 2762
imp 2763 89
imp 2764 89
imp 2700 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 406
imp 2736 2774
all 2775
all 2776
all 2777
+ 2716 2622
* 2779 2779
+ 2780 2716
s 2781
+ 2782 1
= 2783 544
imp 2784 89
all 2785
imp 2786 89
+ 549 2781
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
imp 2795 1236
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2795 1273
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 406
imp 2803 2812
all 2813
all 2814
all 2815
all 2816
v n15
+ 2818 983
* 2819 2819
+ 2820 2818
s 2821
+ 2822 1
= 2823 544
imp 2824 89
all 2825
imp 2826 89
+ 549 2821
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 1236
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2835 1273
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 406
imp 2843 2852
all 2853
all 2854
all 2855
all 2856
all 2857
spec 1679 631 1775
spec 2858 434 2859
spec 2817 133 2860
spec 2778 118 2861
spec 2683 17 2862
spec 2584 5 2863
spec 2491 1 2864
mp 1244 2865 1775
mp 1281 2866 1775
mp 406 2414 2867
mp 270 2868 1775
mp 422 2310 2869
intro 2870
intro 2871
intro 2872
gen 2873
gen 2874
gen 2875
gen 2876
gen 2877
gen 2878
gen 2879
mp 1703 2261 2880
intro 2881
+ 17 278
+ 2883 1
= 2884 434
imp 2885 89
all 2886
imp 2887 89
imp 270 2888
imp 1463 2889
all 2890
all 2891
imp 1690 2892
all 2893
+ 17 0
+ 2895 1
= 2896 133
imp 2897 89
all 2898
imp 2899 89
imp 270 2900
imp 671 2901
all 2902
all 2903
ind 1690
+ 5 0
= 2906 118
= 2895 1
+ 2052 1
= 2909 5
imp 2910 89
all 2911
imp 2912 89
imp 2908 2913
spec 116 2906 1775
spec 2914 118 2915
+ 1 0
= 2917 133
refl 118
law 2919
subst 2330 118 5 1775 2920
refl 5
law 2922
subst 341 5 118 2921 2923
subst 2918 118 5 2924 2058
mp 2907 2916 2925
intro 2926
mp 257 1775 1775
intro 2928
intro 2929
mp 259 1775 2930
intro 2931
dne 2932
mp 257 2927 2933
intro 2934
mp 256 1775 1775
intro 2936
intro 2937
mp 259 1775 2938
intro 2939
dne 2940
mp 256 2935 2941
intro 2942
= 2109 544
imp 2944 89
all 2945
imp 2946 89
+ 549 2107
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 616
imp 2956 89
imp 2957 89
imp 1313 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 133 17
imp 1492 89
imp 2967 2968
imp 2969 89
imp 2966 2970
imp 1876 663
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
= 434 5
= 133 1
imp 2981 89
imp 2980 2982
imp 2983 89
imp 2979 2984
all 2985
= 2606 544
imp 2987 89
all 2988
imp 2989 89
+ 549 2604
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 663
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
= 631 5
imp 3007 258
imp 3008 89
imp 3006 3009
all 3010
all 3011
spec 675 118 1775
spec 3012 17 3013
spec 2986 5 3014
spec 2971 1 3015
mp 671 3016 1775
mp 260 2943 3017
intro 3018
intro 3019
gen 3020
gen 3021
mp 2904 2905 3022
= 2109 1706
imp 3024 89
all 3025
imp 3026 89
+ 1711 2107
= 17 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3027 3033
imp 3034 89
imp 3035 1729
imp 3036 89
imp 3037 89
imp 1876 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
= 232 2433
imp 3047 89
all 3048
imp 3049 89
+ 2438 230
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 2455
imp 3059 89
imp 3060 89
imp 2431 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 1586 1487
imp 3070 89
imp 340 3071
imp 197 3071
imp 340 2981
= 1065 17
imp 3075 89
all 3076
imp 3077 89
+ 70 434
= 3079 5
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3078 3084
imp 3085 89
imp 346 3086
imp 3087 89
imp 3074 3088
imp 3089 89
imp 3090 1510
imp 3091 89
imp 270 3092
imp 346 3093
imp 3094 89
imp 3073 3095
imp 3096 89
imp 3097 89
imp 3072 3098
imp 3099 89
imp 3100 89
imp 3069 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3046 3109
= 232 2510
imp 3111 89
all 3112
imp 3113 89
+ 2515 230
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
imp 3122 2533
imp 3123 89
imp 3124 89
imp 2508 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 1521
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 1281 3141
all 3142
imp 2431 1455
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 2601 1478
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 1521
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3151 3167
all 3168
all 3169
+ 1893 631
* 3171 3171
+ 3172 1893
s 3173
+ 3174 1
= 3175 544
imp 3176 89
all 3177
imp 3178 89
+ 549 3173
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 1455
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
+ 2622 983
* 3196 3196
+ 3197 2622
s 3198
+ 3199 1
= 3200 544
imp 3201 89
all 3202
imp 3203 89
+ 549 3198
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 1478
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 1521
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3195 3228
all 3229
all 3230
all 3231
spec 1534 133 1775
spec 3232 118 3233
spec 3170 17 3234
spec 3143 5 3235
spec 3110 1 3236
mp 1463 3237 1775
+ 118 432
+ 3239 1
= 3240 631
imp 3241 89
all 3242
imp 3243 89
+ 133 435
+ 3245 1
= 3246 887
imp 3247 89
all 3248
imp 3249 89
imp 1497 1510
imp 3251 89
imp 3252 89
imp 270 3253
imp 3254 89
imp 3255 89
imp 346 3256
imp 3257 89
+ 17 434
+ 3259 1
= 3260 887
imp 3261 89
all 3262
imp 3263 89
= 3246 3259
imp 3265 89
all 3266
imp 3267 89
+ 434 1051
+ 3269 1
+ 118 631
= 3270 3271
imp 3272 89
all 3273
imp 3274 89
+ 3271 1
= 3276 5
imp 3277 89
all 3278
imp 3279 89
= 3270 5
imp 3281 89
all 3282
imp 3283 89
imp 3280 3284
imp 3275 3285
+ 631 1208
+ 3287 1
= 3288 17
imp 3289 89
all 3290
imp 3291 89
= 3288 5
imp 3293 89
all 3294
imp 3295 89
imp 114 3296
imp 3292 3297
all 3298
+ 5 133
spec 131 3239 1775
spec 3299 3300 3301
spec 3286 631 3302
+ 432 434
+ 3304 1
= 3305 3259
imp 3306 89
all 3307
imp 3308 89
= 3246 3304
imp 3310 89
all 3311
imp 3312 89
+ 435 631
= 3270 3314
imp 3315 89
all 3316
imp 3317 89
+ 3314 1
= 3319 5
imp 3320 89
all 3321
imp 3322 89
imp 3323 3284
imp 3318 3324
+ 278 133
spec 3299 3326 3301
spec 3325 3300 3327
= 3239 3326
= 3245 1
imp 3330 3284
spec 116 3239 1775
spec 3331 3326 3332
+ 118 133
+ 51 3334
= 1 3304
= 3304 1
+ 2031 133
spec 2087 133 2094
+ 1 434
= 3304 3340
refl 3326
law 3342
subst 3341 278 2031 2068 3343
subst 3337 3338 3335 3339 3344
subst 3336 3326 3335 3345 3343
+ 118 2075
+ 133 266
= 3348 2086
+ 434 8
+ 434 1
+ 5 3351
= 3350 3352
all 3353
spec 34 118 1775
spec 3354 51 3355
spec 3349 133 3356
= 3245 134
= 435 1
= 3351 3340
spec 15 133 1775
spec 3360 51 3361
+ 434 51
= 1 3363
= 3363 1
+ 434 0
s 3366
= 3367 199
add0 133
law 3369
refl 2055
law 3371
subst 3368 2054 133 3370 3372
addS 133 0
law 3374
subst 3365 2055 432 3373 3375
refl 2049
law 3377
subst 3364 2049 432 3376 3378
subst 3359 2049 2075 3362 3379
refl 3239
law 3381
subst 3358 432 2075 3380 3382
subst 3330 3347 3335 3357 3383
subst 3330 3335 3326 3346 3384
mp 3329 3333 3385
mp 3313 3328 3386
= 3260 3259
imp 3388 89
all 3389
imp 3390 89
= 3319 3271
imp 3392 89
all 3393
imp 3394 89
imp 3280 3323
imp 3395 3396
+ 1051 887
+ 3398 1
= 3399 17
imp 3400 89
all 3401
imp 3402 89
= 3399 5
imp 3404 89
all 3405
imp 3406 89
imp 114 3407
imp 3403 3408
all 3409
spec 131 3326 1775
spec 3410 3300 3411
spec 3397 3300 3412
= 3351 434
imp 3414 89
all 3415
imp 3416 89
= 1065 118
imp 3418 89
all 3419
imp 3420 89
+ 631 1
= 3422 5
imp 3423 89
all 3424
imp 3425 89
= 3319 141
imp 3427 89
all 3428
imp 3429 89
imp 3426 3430
imp 3421 3431
= 1052 133
imp 3433 89
all 3434
imp 3435 89
+ 1051 17
+ 3437 1
+ 133 5
= 3438 3439
imp 3440 89
all 3441
imp 3442 89
imp 114 3443
imp 3436 3444
all 3445
+ 1208 1
= 3447 118
imp 3448 89
all 3449
imp 3450 89
+ 1208 17
+ 3452 1
= 3453 141
imp 3454 89
all 3455
imp 3456 89
imp 114 3457
imp 3451 3458
all 3459
all 3460
spec 150 278 1775
spec 3461 5 3462
spec 3446 133 3463
spec 3432 133 3464
mp 1497 3465 1775
spec 92 133 1775
mp 3417 3466 3467
mp 3309 3413 3468
= 3300 3300
= 3259 1
imp 3471 3280
spec 116 3300 1775
spec 3472 3300 3473
refl 3300
law 3475
mp 3470 3474 3476
mp 3391 3469 3477
mp 3309 3387 3478
mp 3268 3303 3479
= 2109 2433
imp 3481 89
all 3482
imp 3483 89
+ 2438 2107
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3484 3490
imp 3491 89
imp 3492 2455
imp 3493 89
imp 3494 89
imp 2431 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
= 3276 983
imp 3504 89
all 3505
imp 3506 89
imp 270 3507
imp 3503 3508
+ 17 887
+ 3510 1
= 3511 1016
imp 3512 89
all 3513
imp 3514 89
imp 270 3515
imp 3133 3516
all 3517
spec 3518 5 1775
spec 3509 1 3519
mp 1486 3520 1775
mp 270 3521 1775
mp 3264 3480 3522
intro 3523
mp 37 1775 1775
intro 3525
intro 3526
mp 3251 1775 3527
intro 3528
dne 3529
mp 37 3524 3530
intro 3531
mp 1497 1775 1775
intro 3533
intro 3534
mp 3251 1775 3535
intro 3536
dne 3537
mp 1497 3532 3538
intro 3539
mp 3252 1775 1775
intro 3541
intro 3542
mp 3254 1775 3543
intro 3544
dne 3545
mp 3252 3540 3546
intro 3547
mp 270 1775 1775
intro 3549
intro 3550
mp 3254 1775 3551
intro 3552
dne 3553
mp 270 3548 3554
intro 3555
mp 3255 1775 1775
intro 3557
intro 3558
mp 3257 1775 3559
intro 3560
dne 3561
mp 3255 3556 3562
intro 3563
mp 346 1775 1775
intro 3565
intro 3566
mp 3257 1775 3567
intro 3568
dne 3569
mp 346 3564 3570
intro 3571
imp 1586 198
imp 3573 89
imp 315 3574
imp 340 3574
= 133 5
imp 315 3577
+ 322 434
= 3579 17
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3421 3584
imp 3585 89
imp 321 3586
imp 3587 89
imp 3578 3588
imp 3589 89
imp 341 89
imp 3590 3591
imp 3592 89
imp 346 3593
imp 321 3594
imp 3595 89
imp 3576 3596
imp 3597 89
imp 3598 89
imp 3575 3599
imp 3600 89
imp 3421 3591
imp 3602 89
imp 3603 89
imp 346 3604
imp 3605 89
imp 3606 89
imp 321 3607
imp 3608 89
imp 270 3609
imp 3601 3610
imp 1586 377
+ 2317 17
= 3613 118
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 880 3618
imp 3619 89
imp 1595 3620
imp 3621 89
imp 3612 3622
imp 3623 89
imp 3624 2331
imp 3625 89
imp 321 3626
imp 1595 3627
imp 3628 89
imp 372 3629
imp 3630 89
imp 3631 89
imp 1628 3632
imp 3633 89
imp 880 2331
imp 3635 89
imp 3636 89
imp 321 3637
imp 3638 89
imp 3639 89
imp 1595 3640
imp 3641 89
imp 270 3642
imp 3634 3643
all 3644
all 3645
spec 427 5 1775
spec 3646 1 3647
spec 425 118 3648
spec 3611 17 3649
mp 1520 3650 1775
mp 321 3651 1775
mp 3258 3572 3652
intro 3653
mp 1520 1775 1775
intro 3655
intro 3656
mp 1522 1775 3657
intro 3658
dne 3659
mp 1520 3654 3660
intro 3661
mp 1486 1775 1775
intro 3663
intro 3664
mp 1522 1775 3665
intro 3666
dne 3667
mp 1486 3662 3668
intro 3669
mp 1523 3670 1775
mp 3250 1775 3671
intro 3672
gen 3673
mp 1525 1775 3674
intro 3675
dne 3676
mp 3244 1775 3677
intro 3678
gen 3679
mp 1528 3238 3680
intro 3681
dne 3682
intro 3683
intro 3684
gen 3685
gen 3686
intro 3687
gen 3688
mp 2894 3023 3689
gen 3690
gen 3691
mp 1693 2882 3692
intro 3693
= 232 2608
imp 3695 89
all 3696
imp 3697 89
+ 2613 230
= 17 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3698 3704
imp 3705 89
imp 3706 2631
imp 3707 89
imp 3708 89
imp 2601 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 3101
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 2489 3725
= 232 2702
imp 3727 89
all 3728
imp 3729 89
+ 2707 230
= 17 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
imp 3738 2725
imp 3739 89
imp 3740 89
imp 2700 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 1521
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 2581 3757
all 3758
imp 2601 1455
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 2795 1478
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 1521
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3767 3783
all 3784
all 3785
+ 2622 631
* 3787 3787
+ 3788 2622
s 3789
+ 3790 1
= 3791 544
imp 3792 89
all 3793
imp 3794 89
+ 549 3789
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
imp 3803 1455
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 2835 1478
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 1521
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3811 3827
all 3828
all 3829
all 3830
spec 1534 631 1775
spec 3831 434 3832
spec 3786 133 3833
spec 3759 5 3834
spec 3726 1 3835
mp 1281 3836 1775
imp 340 89
imp 315 3838
imp 3839 89
imp 1586 3840
imp 368 3840
imp 1629 89
imp 2329 3843
imp 3844 89
imp 376 3845
imp 1595 3846
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
imp 3841 3851
imp 3852 89
imp 368 89
imp 1586 3854
imp 3855 89
imp 197 3856
imp 1584 3856
= 133 434
imp 197 3859
+ 59 434
= 3861 631
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 1951 3866
imp 3867 89
imp 270 3868
imp 3869 89
imp 3860 3870
imp 3871 89
imp 3872 2968
imp 3873 89
imp 1591 3874
imp 270 3875
imp 3876 89
imp 3858 3877
imp 3878 89
imp 3879 89
imp 3857 3880
imp 3881 89
refl 434
law 3883
subst 2387 434 5 1775 3884
imp 315 3856
imp 315 2981
= 3579 5
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3421 3892
imp 3893 89
imp 321 3894
imp 3895 89
imp 3887 3896
imp 3897 89
= 118 17
imp 3899 89
imp 3898 3900
imp 3901 89
imp 270 3902
imp 321 3903
imp 3904 89
imp 3857 3905
imp 3906 89
imp 3907 89
imp 3886 3908
imp 3909 89
refl 133
law 3911
subst 1643 133 1 1775 3912
subst 3910 1 133 3913 1775
subst 3882 5 434 3885 3914
intro 3915
mp 2981 1775 1775
intro 3917
intro 3918
mp 2983 1775 3919
intro 3920
dne 3921
mp 2981 3916 3922
intro 3923
mp 2980 1775 1775
intro 3925
intro 3926
mp 2983 1775 3927
intro 3928
dne 3929
mp 2980 3924 3930
intro 3931
= 1195 2608
imp 3933 89
all 3934
imp 3935 89
+ 2613 1193
= 17 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3936 3942
imp 3943 89
imp 3944 2631
imp 3945 89
imp 3946 89
imp 2601 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
= 2109 2608
imp 3956 89
all 3957
imp 3958 89
+ 2613 2107
= 17 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
imp 3967 2631
imp 3968 89
imp 3969 89
imp 2601 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
= 631 17
= 434 1
imp 3980 89
imp 3979 3981
imp 3982 89
imp 3978 3983
imp 3955 3984
= 2419 2702
imp 3986 89
all 3987
imp 3988 89
+ 2707 2417
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 2725
imp 3998 89
imp 3999 89
imp 2700 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
= 887 5
= 631 1
imp 4010 89
imp 4009 4011
imp 4012 89
imp 3749 4013
imp 4008 4014
all 4015
+ 1893 434
* 4017 4017
+ 4018 1893
s 4019
+ 4020 1
* 2561 5
s 4022
= 4021 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 4019
= 17 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
= 558 2818
imp 4037 89
all 4038
imp 4039 89
imp 4040 611
all 4041
all 4042
all 4043
imp 4044 89
imp 4036 4045
imp 4046 89
imp 4047 89
imp 2795 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
= 232 4023
imp 4057 89
all 4058
imp 4059 89
+ 4028 230
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
imp 4068 4045
imp 4069 89
imp 4070 89
imp 2795 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
= 983 5
imp 4080 258
imp 4081 89
imp 4079 4082
imp 4056 4083
all 4084
all 4085
+ 2818 2716
* 4087 4087
+ 4088 2818
s 4089
+ 4090 1
= 4091 544
imp 4092 89
all 4093
imp 4094 89
+ 549 4089
= 17 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4095 4101
imp 4102 89
* 2659 5
s 4104
= 636 4105
imp 4106 89
all 4107
imp 4108 89
* 1 4105
+ 4110 634
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4109 4116
imp 4117 89
v n16
= 558 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 611
all 4124
all 4125
all 4126
imp 4127 89
imp 4118 4128
imp 4129 89
imp 4130 89
imp 4103 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
= 232 4105
imp 4140 89
all 4141
imp 4142 89
+ 4110 230
= 17 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
imp 4151 4128
imp 4152 89
imp 4153 89
imp 4103 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 260
imp 4139 4163
all 4164
all 4165
all 4166
+ 4119 2818
* 4168 4168
+ 4169 4119
s 4170
+ 4171 1
= 4172 544
imp 4173 89
all 4174
imp 4175 89
+ 549 4170
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 1236
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4184 1478
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 260
imp 4192 4201
all 4202
all 4203
all 4204
all 4205
v n17
+ 4207 983
* 4208 4208
+ 4209 4207
s 4210
+ 4211 1
= 4212 544
imp 4213 89
all 4214
imp 4215 89
+ 549 4210
= 17 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 1236
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4224 1478
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 260
imp 4232 4241
all 4242
all 4243
all 4244
all 4245
all 4246
spec 1670 983 1775
spec 4247 887 4248
spec 4206 631 4249
spec 4167 434 4250
spec 4086 133 4251
spec 4016 5 4252
spec 3985 1 4253
mp 2544 4254 1775
mp 3133 4255 1775
mp 2984 3932 4256
intro 4257
mp 3134 1775 3657
intro 4259
dne 4260
mp 1520 4258 4261
intro 4262
mp 3133 1775 1775
intro 4264
intro 4265
mp 3134 1775 4266
intro 4267
dne 4268
mp 3133 4263 4269
intro 4270
mp 3135 4271 1775
mp 1626 1775 4272
intro 4273
gen 4274
mp 3137 1775 4275
intro 4276
dne 4277
mp 3853 1775 4278
intro 4279
gen 4280
mp 3140 3837 4281
intro 4282
dne 4283
intro 4284
intro 4285
gen 4286
gen 4287
gen 4288
gen 4289
gen 4290
gen 4291
gen 4292
mp 1680 3694 4293
intro 4294
= 636 1247
imp 4296 89
all 4297
imp 4298 89
+ 1252 634
= 17 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
imp 4307 1270
imp 4308 89
imp 4309 89
imp 1207 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 1281 260
imp 4318 4319
all 4320
all 4321
all 4322
all 4323
imp 1668 4324
all 4325
imp 648 616
imp 4327 89
imp 4328 89
imp 1876 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 2979 260
imp 4337 4338
all 4339
all 4340
all 4341
all 4342
ind 1668
= 434 118
imp 2967 89
imp 4345 4346
imp 4347 89
subst 2387 434 118 1775 3884
subst 2981 434 5 1775 4349
mp 256 1775 4350
subst 1643 133 17 1775 3912
subst 1492 133 1 1775 4352
mp 257 4351 4353
intro 4354
intro 4355
mp 2981 4356 3922
intro 4357
mp 2980 4358 3930
intro 4359
imp 1207 2958
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 3983
imp 2431 663
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 4013
all 4378
= 4021 544
imp 4380 89
all 4381
imp 4382 89
+ 549 4019
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
imp 4391 663
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 4082
all 4400
all 4401
spec 675 434 1775
spec 4402 133 4403
spec 4379 5 4404
spec 4369 1 4405
mp 2979 4406 1775
mp 2984 4360 4407
intro 4408
mp 2967 1775 1775
intro 4410
intro 4411
mp 4347 1775 4412
intro 4413
dne 4414
mp 2967 4409 4415
intro 4416
mp 4345 1775 1775
intro 4418
intro 4419
mp 4347 1775 4420
intro 4421
dne 4422
mp 4345 4417 4423
intro 4424
+ 887 118
* 4426 4426
+ 4427 887
s 4428
+ 4429 1
= 4430 544
imp 4431 89
all 4432
imp 4433 89
+ 549 4428
= 17 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4434 4440
imp 4441 89
imp 4442 616
imp 4443 89
imp 4444 89
imp 1207 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
= 631 133
imp 4454 3981
imp 4455 89
imp 4453 4456
spec 4379 118 4404
spec 4457 17 4458
mp 4337 4459 1775
mp 4348 4425 4460
intro 4461
intro 4462
gen 4463
gen 4464
gen 4465
gen 4466
mp 4343 4344 4467
imp 1586 89
imp 1584 4469
imp 4470 89
imp 340 4471
imp 197 4471
imp 340 3980
+ 70 631
= 4475 5
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 1957 4480
imp 4481 89
imp 346 4482
imp 4483 89
imp 4474 4484
imp 4485 89
imp 3577 89
imp 4486 4487
imp 4488 89
imp 270 4489
imp 346 4490
imp 4491 89
imp 4473 4492
imp 4493 89
imp 4494 89
imp 4472 4495
imp 4496 89
imp 4497 89
imp 3133 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
= 4430 1879
imp 4506 89
all 4507
imp 4508 89
+ 1884 4428
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
imp 4517 1903
imp 4518 89
imp 4519 89
imp 2431 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 2363 1487
imp 4529 89
imp 340 4530
imp 197 4530
imp 340 4010
= 3447 17
imp 4534 89
all 4535
imp 4536 89
+ 70 887
= 4538 5
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 346 4545
imp 4546 89
imp 4533 4547
imp 4548 89
imp 4549 1510
imp 4550 89
imp 270 4551
imp 346 4552
imp 4553 89
imp 4532 4554
imp 4555 89
imp 4556 89
imp 4531 4557
imp 4558 89
imp 4559 89
imp 3717 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4528 4568
spec 3759 118 3834
spec 4569 17 4570
mp 4318 4571 1775
imp 256 89
imp 2967 4573
imp 4574 89
imp 3749 4498
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
= 636 2547
imp 4583 89
all 4584
imp 4585 89
+ 2552 634
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
imp 4594 2570
imp 4595 89
imp 4596 89
imp 2508 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
= 4430 2645
imp 4606 89
all 4607
imp 4608 89
+ 2650 4428
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 2668
imp 4618 89
imp 4619 89
imp 2601 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4079 4560
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4628 4636
imp 4162 1521
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 2773 4645
all 4646
imp 2795 1455
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4200 1521
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4655 4663
all 4664
all 4665
+ 2818 631
* 4667 4667
+ 4668 2818
s 4669
+ 4670 1
= 4671 544
imp 4672 89
all 4673
imp 4674 89
+ 549 4669
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 1455
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4240 1521
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4691 4699
all 4700
all 4701
all 4702
spec 1534 983 1775
spec 4703 887 4704
spec 4666 631 4705
spec 4647 118 4706
spec 4637 17 4707
mp 4605 4708 1775
imp 4345 89
imp 4454 4710
imp 4711 89
= 887 434
imp 4454 89
imp 4713 4714
imp 4715 89
imp 368 4471
imp 315 4471
= 434 17
imp 368 4719
+ 383 631
= 4721 118
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 3436 4726
imp 4727 89
imp 376 4728
imp 4729 89
imp 4720 4730
imp 4731 89
= 133 118
imp 4733 89
imp 4732 4734
imp 4735 89
imp 321 4736
imp 376 4737
imp 4738 89
imp 4718 4739
imp 4740 89
imp 4741 89
imp 4717 4742
imp 4743 89
= 887 0
imp 2363 89
imp 4745 4746
imp 4747 89
imp 368 4748
imp 315 4748
= 887 17
imp 368 4751
+ 1443 1
= 4753 133
imp 4754 89
all 4755
imp 4756 89
+ 383 983
= 4758 118
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4757 4763
imp 4764 89
imp 376 4765
imp 4766 89
imp 4752 4767
imp 4768 89
= 631 118
imp 4770 89
imp 4769 4771
imp 4772 89
imp 321 4773
imp 376 4774
imp 4775 89
imp 4750 4776
imp 4777 89
imp 4778 89
imp 4749 4779
imp 4780 89
= 983 0
imp 4745 89
imp 4782 4783
imp 4784 89
imp 1586 4785
imp 368 4785
= 983 118
imp 1586 4788
+ 1720 1
= 4790 434
imp 4791 89
all 4792
imp 4793 89
+ 2317 1016
= 4795 133
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
imp 1595 4802
imp 4803 89
imp 4789 4804
imp 4805 89
= 887 133
imp 4807 89
imp 4806 4808
imp 4809 89
imp 376 4810
imp 1595 4811
imp 4812 89
imp 4787 4813
imp 4814 89
imp 4815 89
imp 4786 4816
imp 4817 89
imp 2363 198
imp 4819 89
imp 1586 4820
imp 368 4820
imp 1586 4770
= 3447 434
imp 4824 89
all 4825
imp 4826 89
+ 2317 887
= 4828 133
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 1595 4835
imp 4836 89
imp 4823 4837
imp 4838 89
imp 4839 2331
imp 4840 89
imp 376 4841
imp 1595 4842
imp 4843 89
imp 4822 4844
imp 4845 89
imp 4846 89
imp 4821 4847
imp 4848 89
= 983 631
= 887 1
imp 4851 89
imp 4850 4852
imp 4853 89
imp 4849 4854
imp 4818 4855
= 1016 0
imp 4782 89
imp 4857 4858
imp 4859 89
imp 1584 4860
imp 1586 4860
= 1016 133
imp 1584 4863
+ 1261 1
= 4865 631
imp 4866 89
all 4867
imp 4868 89
+ 1602 1224
= 4870 434
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 1591 4877
imp 4878 89
imp 4864 4879
imp 4880 89
= 983 434
imp 4882 89
imp 4881 4883
imp 4884 89
imp 1595 4885
imp 1591 4886
imp 4887 89
imp 4862 4888
imp 4889 89
imp 4890 89
imp 4861 4891
imp 4892 89
= 1016 5
= 983 1
imp 4895 89
imp 4894 4896
imp 4897 89
imp 1654 4898
imp 4893 4899
all 4900
= 1224 0
imp 4902 1487
imp 4903 89
imp 2363 4904
imp 1584 4904
= 1224 434
imp 2363 4907
+ 1894 1
= 4909 887
imp 4910 89
all 4911
imp 4912 89
+ 2374 1893
= 4914 631
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
imp 2368 4921
imp 4922 89
imp 4908 4923
imp 4924 89
= 17 631
imp 4926 89
imp 4925 4927
imp 4928 89
imp 1591 4929
imp 2368 4930
imp 4931 89
imp 4906 4932
imp 4933 89
imp 4934 89
imp 4905 4935
imp 4936 89
= 5 434
imp 2363 4938
= 2375 631
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 2373 4944
imp 4945 89
imp 2368 4946
imp 4947 89
imp 4939 4948
imp 4949 89
imp 4950 2388
imp 4951 89
imp 1591 4952
imp 2368 4953
imp 4954 89
imp 1627 4955
imp 4956 89
imp 4957 89
imp 2364 4958
imp 4959 89
= 1224 5
imp 4961 258
imp 4962 89
imp 4960 4963
imp 4937 4964
all 4965
all 4966
imp 4745 1489
imp 2363 1489
= 266 983
imp 4970 89
all 4971
imp 4972 89
= 118 631
imp 4745 4974
= 433 983
imp 4976 89
all 4977
imp 4978 89
* 983 1
+ 4980 133
= 4981 887
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4973 4988
imp 4989 89
imp 4975 4990
imp 4991 89
= 17 887
imp 4993 89
imp 4992 4994
imp 4995 89
imp 2368 4996
imp 4973 4997
imp 4998 89
imp 4969 4999
imp 5000 89
imp 5001 89
imp 4968 5002
imp 5003 89
imp 4745 370
= 5 631
imp 4745 5006
= 175 983
imp 5008 89
all 5009
imp 5010 89
+ 4980 17
= 5012 887
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5011 5017
imp 5018 89
imp 4973 5019
imp 5020 89
imp 5007 5021
imp 5022 89
= 1 887
imp 5024 89
imp 5023 5025
imp 5026 89
imp 2368 5027
imp 4973 5028
imp 5029 89
imp 2364 5030
imp 5031 89
imp 5032 89
imp 5005 5033
imp 5034 89
imp 5035 260
imp 5004 5036
all 5037
all 5038
all 5039
imp 4782 1489
= 266 1016
imp 5042 89
all 5043
imp 5044 89
imp 4782 1596
= 433 1016
imp 5047 89
all 5048
imp 5049 89
* 1016 1
+ 5051 133
= 5052 434
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5050 5057
imp 5058 89
imp 5045 5059
imp 5060 89
imp 5046 5061
imp 5062 89
= 17 983
imp 5064 89
imp 5063 5065
imp 5066 89
imp 1595 5067
imp 5045 5068
imp 5069 89
imp 1587 5070
imp 5071 89
imp 5072 89
imp 5041 5073
imp 5074 89
imp 4782 370
imp 4782 1629
= 175 1016
imp 5078 89
all 5079
imp 5080 89
+ 5051 17
= 5082 434
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5045 5089
imp 5090 89
imp 5077 5091
imp 5092 89
= 1 983
imp 5094 89
imp 5093 5095
imp 5096 89
imp 1595 5097
imp 5045 5098
imp 5099 89
imp 1628 5100
imp 5101 89
imp 5102 89
imp 5076 5103
imp 5104 89
imp 5105 260
imp 5075 5106
all 5107
all 5108
all 5109
all 5110
spec 1661 118 1775
spec 5111 17 5112
spec 5040 887 5113
spec 4967 631 5114
spec 4901 434 5115
spec 4856 133 5116
mp 4781 5117 1775
mp 4744 5118 1775
intro 5119
imp 1584 89
imp 2363 5121
imp 5122 89
imp 197 5123
imp 368 5123
imp 197 4770
= 3447 5
imp 5127 89
all 5128
imp 5129 89
+ 59 887
= 5131 133
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5130 5136
imp 5137 89
imp 270 5138
imp 5139 89
imp 5126 5140
imp 5141 89
imp 5142 3981
imp 5143 89
imp 376 5144
imp 270 5145
imp 5146 89
imp 5125 5147
imp 5148 89
imp 5149 89
imp 5124 5150
imp 5151 89
imp 315 5123
imp 315 4010
+ 322 887
= 5155 5
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 3451 5160
imp 5161 89
imp 321 5162
imp 5163 89
imp 5154 5164
imp 5165 89
imp 4719 89
imp 5166 5167
imp 5168 89
imp 270 5169
imp 321 5170
imp 5171 89
imp 5124 5172
imp 5173 89
imp 5174 89
imp 5153 5175
imp 5176 89
refl 17
law 5178
subst 316 17 1 1775 5179
subst 5177 1 17 5180 1775
subst 5152 5 118 2921 5181
mp 4744 5120 5182
intro 5183
mp 257 5184 2933
intro 5185
mp 256 5186 2941
intro 5187
= 1301 4023
imp 5189 89
all 5190
imp 5191 89
+ 4028 1163
= 17 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 5200 4045
imp 5201 89
imp 5202 89
imp 2795 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
= 2109 4023
imp 5212 89
all 5213
imp 5214 89
+ 4028 2107
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 4045
imp 5224 89
imp 5225 89
imp 2795 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 2970
imp 5211 5235
= 1864 4105
imp 5237 89
all 5238
imp 5239 89
+ 4110 1862
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 4128
imp 5249 89
imp 5250 89
imp 4103 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 4162 2984
imp 5259 5260
all 5261
* 2753 5
s 5263
= 2606 5264
imp 5265 89
all 5266
imp 5267 89
* 1 5264
+ 5269 2604
= 17 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5268 5275
imp 5276 89
= 558 4207
imp 5278 89
all 5279
imp 5280 89
imp 5281 611
all 5282
all 5283
all 5284
imp 5285 89
imp 5277 5286
imp 5287 89
imp 5288 89
imp 4184 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
= 232 5264
imp 5298 89
all 5299
imp 5300 89
+ 5269 230
= 17 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5301 5307
imp 5308 89
imp 5309 5286
imp 5310 89
imp 5311 89
imp 4184 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 3009
imp 5297 5321
all 5322
all 5323
+ 4207 4119
* 5325 5325
+ 5326 4207
s 5327
+ 5328 1
= 5329 544
imp 5330 89
all 5331
imp 5332 89
+ 549 5327
= 17 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
s 2818
* 5342 5
s 5343
= 636 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 634
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
v n18
= 558 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 611
all 5363
all 5364
all 5365
imp 5366 89
imp 5357 5367
imp 5368 89
imp 5369 89
imp 5341 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
= 232 5344
imp 5379 89
all 5380
imp 5381 89
+ 5349 230
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5382 5388
imp 5389 89
imp 5390 5367
imp 5391 89
imp 5392 89
imp 5341 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 260
imp 5378 5402
all 5403
all 5404
all 5405
spec 5406 118 1775
spec 5324 17 5407
spec 5262 5 5408
spec 5236 1 5409
mp 2736 5410 1775
mp 3749 5411 1775
mp 260 5188 5412
intro 5413
mp 4497 1775 1775
intro 5415
intro 5416
mp 4576 1775 5417
intro 5418
dne 5419
mp 4497 5414 5420
intro 5421
mp 3749 1775 1775
intro 5423
intro 5424
mp 4576 1775 5425
intro 5426
dne 5427
mp 3749 5422 5428
intro 5429
mp 4577 5430 1775
mp 4716 1775 5431
intro 5432
gen 5433
mp 4579 1775 5434
intro 5435
dne 5436
mp 4712 1775 5437
intro 5438
gen 5439
mp 4582 4709 5440
intro 5441
dne 5442
intro 5443
mp 4499 1775 5417
intro 5445
dne 5446
mp 4497 5444 5447
intro 5448
mp 4499 1775 4266
intro 5450
dne 5451
mp 3133 5449 5452
intro 5453
mp 4500 5454 1775
mp 4348 1775 5455
intro 5456
gen 5457
mp 4502 1775 5458
intro 5459
dne 5460
mp 4575 1775 5461
intro 5462
gen 5463
mp 4505 4572 5464
intro 5465
dne 5466
intro 5467
intro 5468
gen 5469
gen 5470
gen 5471
gen 5472
intro 5473
gen 5474
mp 4326 4468 5475
gen 5476
gen 5477
mp 1671 4295 5478
intro 5479
imp 2363 3859
= 1065 887
imp 5482 89
all 5483
imp 5484 89
+ 2374 434
= 5486 631
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 2368 5493
imp 5494 89
imp 5481 5495
imp 5496 89
imp 2363 1643
= 7 887
imp 5499 89
all 5500
imp 5501 89
+ 2374 5
= 5503 631
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 2368 5510
imp 5511 89
imp 5498 5512
imp 5513 89
imp 5514 2981
imp 5497 5515
imp 4745 2387
= 7 983
imp 5518 89
all 5519
imp 5520 89
+ 4980 5
= 5522 887
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
imp 4973 5529
imp 5530 89
imp 5517 5531
imp 5532 89
imp 5533 110
imp 5023 5534
all 5535
= 5 887
imp 315 5537
= 1566 983
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 1033 5543
imp 5544 89
imp 321 5545
imp 5546 89
imp 5538 5547
imp 5548 89
imp 315 5024
= 323 983
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 300 5555
imp 5556 89
imp 321 5557
imp 5558 89
imp 5550 5559
imp 5560 89
imp 5561 110
imp 5549 5562
all 5563
all 5564
spec 1582 133 1775
spec 5565 434 5566
spec 5536 118 5567
spec 5516 5 5568
mp 1614 5569 1775
mp 1642 5570 1775
mp 256 1775 5571
= 1 5
refl 1
law 5574
subst 5573 1 434 1775 5575
subst 1492 434 1 5576 1775
mp 257 5572 5577
intro 5578
intro 5579
mp 1643 1775 1775
intro 5581
intro 5582
mp 1645 1775 5583
intro 5584
dne 5585
mp 1643 5580 5586
intro 5587
mp 1642 1775 1775
intro 5589
intro 5590
mp 1645 1775 5591
intro 5592
dne 5593
mp 1642 5588 5594
intro 5595
mp 1651 1775 1775
intro 5597
intro 5598
mp 1653 1775 5599
intro 5600
dne 5601
mp 1648 1775 1775
intro 5603
intro 5604
mp 1650 5602 5605
intro 5606
dne 5607
mp 1591 5608 1775
mp 1595 5609 1775
mp 1646 5596 5610
intro 5611
mp 1615 1775 1775
intro 5613
intro 5614
mp 1617 1775 5615
intro 5616
dne 5617
mp 1615 5612 5618
intro 5619
mp 1614 1775 1775
intro 5621
intro 5622
mp 1617 1775 5623
intro 5624
dne 5625
mp 1614 5620 5626
intro 5627
mp 1623 1775 1775
intro 5629
intro 5630
mp 1625 1775 5631
intro 5632
dne 5633
mp 1620 1775 1775
intro 5635
intro 5636
mp 1622 5634 5637
intro 5638
dne 5639
mp 1591 5640 1775
mp 1595 5641 1775
mp 1618 5628 5642
intro 5643
= 0 133
imp 5645 89
= 2 434
imp 5647 89
all 5648
imp 5649 89
spec 2213 133 2214
spec 97 133 1775
mp 5650 5651 5652
subst 197 0 133 1775 2219
mp 1586 1775 5654
intro 5655
mp 5646 5653 5656
mp 1595 5644 5657
intro 5658
= 0 434
imp 5660 89
= 2 631
imp 5662 89
all 5663
imp 5664 89
spec 2213 434 2214
spec 97 434 1775
mp 5665 5666 5667
subst 197 0 434 1775 2219
mp 1584 1775 5669
intro 5670
mp 5661 5668 5671
mp 1591 5659 5672
mp 260 1775 5673
intro 5674
subst 341 5 0 1775 2923
subst 2981 0 5 5676 1775
mp 256 1775 5677
subst 5573 1 0 1775 5575
subst 1492 0 1 5679 1775
mp 257 5678 5680
intro 5681
intro 5682
mp 197 1775 1775
intro 5684
intro 5685
mp 369 1775 5686
intro 5687
dne 5688
mp 197 5683 5689
intro 5690
mp 340 1775 1775
intro 5692
intro 5693
mp 369 1775 5694
intro 5695
dne 5696
mp 340 5691 5697
intro 5698
mp 1628 1775 1775
intro 5700
intro 5701
mp 1650 5602 5702
intro 5703
dne 5704
mp 1586 5705 1775
mp 370 5699 5706
intro 5707
mp 315 1775 1775
intro 5709
intro 5710
mp 1488 1775 5711
intro 5712
dne 5713
mp 315 5708 5714
intro 5715
mp 368 1775 1775
intro 5717
intro 5718
mp 1488 1775 5719
intro 5720
dne 5721
mp 368 5716 5722
intro 5723
mp 1587 1775 1775
intro 5725
intro 5726
mp 1622 5634 5727
intro 5728
dne 5729
mp 1586 5730 1775
mp 1489 5724 5731
mp 260 1775 5732
intro 5733
mp 4469 5675 5734
intro 5735
dne 5736
mp 260 1775 5737
intro 5738
mp 1627 1775 1775
intro 5740
intro 5741
mp 1653 1775 5742
intro 5743
dne 5744
mp 1584 5745 1775
mp 370 5699 5746
intro 5747
mp 315 5748 5714
intro 5749
mp 368 5750 5722
intro 5751
mp 1585 1775 1775
intro 5753
intro 5754
mp 1625 1775 5755
intro 5756
dne 5757
mp 1584 5758 1775
mp 1489 5752 5759
mp 260 1775 5760
intro 5761
mp 5121 5739 5762
intro 5763
dne 5764
intro 5765
intro 5766
gen 5767
gen 5768
gen 5769
gen 5770
gen 5771
gen 5772
mp 1662 5480 5773
intro 5774
= 558 133
imp 5776 89
all 5777
imp 5778 89
imp 5779 1568
imp 5780 89
= 384 434
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 382 5786
imp 5787 89
imp 1539 5783
imp 5789 89
imp 110 3900
= 433 434
imp 5792 89
all 5793
imp 5794 89
+ 1550 118
= 5796 434
imp 5797 89
imp 5795 5798
imp 5799 89
= 1065 631
imp 5801 89
all 5802
imp 5803 89
* 434 17
+ 5805 133
= 5806 631
imp 5807 89
imp 5804 5808
imp 5809 89
= 7 631
imp 5811 89
all 5812
imp 5813 89
* 434 5
+ 5815 1
= 5816 631
imp 5817 89
imp 5814 5818
imp 5819 89
imp 37 2982
imp 5821 89
imp 5820 5822
imp 5810 5823
= 1052 887
imp 5825 89
all 5826
imp 5827 89
* 631 118
+ 5829 434
= 5830 887
imp 5831 89
imp 5828 5832
imp 5833 89
* 631 5
+ 5835 1
= 5836 887
imp 5837 89
imp 5502 5838
imp 5839 89
imp 256 3981
imp 5841 89
imp 5840 5842
imp 5834 5843
all 5844
* 887 133
+ 5846 17
= 5847 983
imp 5848 89
imp 1332 5849
imp 5850 89
* 887 5
+ 5852 1
= 5853 983
imp 5854 89
imp 5521 5855
imp 5856 89
imp 3577 258
imp 5858 89
imp 5857 5859
imp 5851 5860
all 5861
all 5862
= 558 1016
imp 5864 89
all 5865
imp 5866 89
* 983 118
+ 5868 17
= 5869 1016
imp 5870 89
imp 5867 5871
imp 5872 89
= 7 1016
imp 5874 89
all 5875
imp 5876 89
* 983 5
+ 5878 1
= 5879 1016
imp 5880 89
imp 5877 5881
imp 5882 89
imp 5883 260
imp 5873 5884
all 5885
all 5886
all 5887
= 1541 1224
imp 5889 89
imp 1539 5890
imp 5891 89
= 1551 1224
imp 5893 89
imp 1549 5894
imp 5895 89
imp 5896 260
imp 5892 5897
all 5898
all 5899
all 5900
all 5901
spec 1562 434 1775
spec 5902 133 5903
spec 5888 5 5904
spec 5863 118 5905
spec 5845 1 5906
spec 5824 17 5907
mp 5800 5908 1775
mp 5790 5909 1775
mp 3899 1775 1775
intro 5911
intro 5912
mp 5791 5910 5913
intro 5914
dne 5915
intro 5916
mp 1539 1775 1775
mp 5782 5918 1775
intro 5919
mp 5790 5917 5920
mp 3899 1775 5921
intro 5922
gen 5923
mp 5784 1775 5924
intro 5925
dne 5926
intro 5927
mp 5785 1775 1775
intro 5929
intro 5930
mp 5787 1775 5931
intro 5932
dne 5933
mp 5785 5928 5934
intro 5935
mp 5787 1775 2273
intro 5937
dne 5938
mp 382 5936 5939
intro 5940
imp 368 1629
imp 376 5788
imp 5943 89
imp 5942 5944
mp 5943 1775 1775
intro 5946
intro 5947
mp 5945 1775 5948
intro 5949
dne 5950
= 0 118
imp 5952 89
= 2 133
imp 5954 89
all 5955
imp 5956 89
spec 2213 118 2214
spec 97 118 1775
mp 5957 5958 5959
subst 197 0 118 1775 2219
mp 368 1775 5961
intro 5962
mp 5953 5960 5963
mp 376 5951 5964
mp 5788 5941 5965
intro 5966
mp 5779 1775 1775
mp 1567 5968 1775
intro 5969
mp 5781 5967 5970
mp 37 1775 5971
intro 5972
gen 5973
mp 1569 1775 5974
intro 5975
dne 5976
intro 5977
mp 1570 1775 1775
intro 5979
intro 5980
mp 1572 1775 5981
intro 5982
dne 5983
mp 1570 5978 5984
intro 5985
mp 1033 1775 1775
intro 5987
intro 5988
mp 1572 1775 5989
intro 5990
dne 5991
mp 1033 5986 5992
intro 5993
mp 1574 1775 1775
intro 5995
intro 5996
mp 1576 1775 5997
intro 5998
dne 5999
= 0 17
imp 6001 89
= 2 118
imp 6003 89
all 6004
imp 6005 89
spec 2213 17 2214
spec 97 17 1775
mp 6006 6007 6008
subst 197 0 17 1775 2219
mp 315 1775 6010
intro 6011
mp 6002 6009 6012
mp 321 6000 6013
mp 1573 5994 6014
mp 110 1775 6015
intro 6016
mp 317 1775 1775
intro 6018
intro 6019
mp 333 1775 6020
intro 6021
dne 6022
mp 315 6023 1775
subst 5573 1 118 6024 5575
mp 1565 1775 1775
intro 6026
intro 6027
mp 1576 1775 6028
intro 6029
dne 6030
mp 315 6031 1775
subst 257 118 1 6025 6032
mp 110 1775 6033
intro 6034
mp 1487 6017 6035
intro 6036
dne 6037
intro 6038
intro 6039
gen 6040
gen 6041
gen 6042
gen 6043
mp 1583 5775 6044
intro 6045
= 434 199
imp 6047 89
all 6048
spec 271 133 1775
= 266 278
imp 6051 89
all 6052
imp 6053 89
= 266 432
imp 6055 89
all 6056
imp 6057 89
= 433 5
imp 6059 89
all 6060
imp 6061 89
imp 6062 270
imp 6058 6063
imp 114 270
imp 346 6065
all 6066
spec 131 51 1775
spec 6067 174 6068
spec 6064 133 6069
imp 97 276
spec 181 0 1775
spec 6071 17 6072
mp 6006 6073 6008
mp 6054 6070 6074
intro 5918
intro 6076
mp 1544 1775 6077
intro 6078
dne 6079
mp 1539 6075 6080
mp 1595 6050 6081
= 433 6
imp 6083 89
all 6084
imp 6085 89
* 199 133
+ 6087 118
= 6088 631
imp 6089 89
imp 6086 6090
imp 6091 89
* 199 17
+ 6093 5
= 6094 631
imp 6095 89
imp 179 6096
imp 6097 89
= 119 434
imp 6099 89
all 6100
imp 6101 89
= 3351 118
imp 6103 89
all 6104
imp 6105 89
= 8 631
imp 6107 89
all 6108
imp 6109 89
imp 6110 3980
imp 3426 6111
spec 220 133 1775
spec 6112 17 6113
= 558 174
imp 6115 89
all 6116
imp 6117 89
* 6 118
+ 6119 17
= 6120 887
+ 58 133
= 6122 887
imp 6123 760
imp 6121 6124
imp 6118 6125
= 433 278
imp 6127 89
all 6128
imp 6129 89
* 174 5
+ 6131 118
= 6132 983
* 174 1
+ 6134 434
= 6135 983
imp 6136 210
imp 6133 6137
imp 6130 6138
all 6139
= 1065 432
imp 6141 89
all 6142
imp 6143 89
+ 1066 133
= 6145 1016
= 459 1016
imp 6147 210
imp 6146 6148
imp 6144 6149
all 6150
all 6151
= 441 1224
= 444 1224
imp 6154 210
imp 6153 6155
imp 439 6156
all 6157
all 6158
all 6159
= 441 1893
= 444 1893
imp 6162 210
imp 6161 6163
imp 439 6164
all 6165
all 6166
all 6167
all 6168
spec 453 631 1775
spec 6169 1 6170
spec 6160 5 6171
spec 6152 118 6172
spec 6140 17 6173
spec 6126 133 6174
mp 179 6175 1775
mp 6095 6176 1775
mp 6089 6177 1775
mp 6106 6114 6178
= 1065 174
imp 6180 89
all 6181
imp 6182 89
* 6 434
+ 6184 133
= 6185 887
+ 58 17
= 6187 887
imp 6188 6110
imp 6186 6189
imp 6183 6190
= 1052 278
imp 6192 89
all 6193
imp 6194 89
+ 6131 434
= 6196 983
+ 6134 118
= 6198 983
imp 6199 210
imp 6197 6200
imp 6195 6201
all 6202
= 3447 432
imp 6204 89
all 6205
imp 6206 89
+ 1066 631
= 6208 1016
imp 6209 6148
imp 6207 6210
all 6211
all 6212
spec 6160 118 6171
spec 6213 5 6214
spec 6203 133 6215
spec 6191 17 6216
mp 6086 6217 1775
mp 6089 6218 1775
mp 6095 6219 1775
mp 6102 6179 6220
mp 2967 1775 6221
+ 6087 5
= 6088 6223
= 2045 42
imp 6225 2967
= 3340 13
imp 6227 2980
all 6228
spec 46 118 1775
spec 6229 5 6230
spec 6226 6087 6231
= 6185 1
= 6120 6187
subst 1643 133 17 6221 3912
refl 6094
law 6236
subst 6234 17 133 6235 6237
= 1 6120
subst 6239 6094 631 1775 6237
subst 4851 6094 6223 6238 6240
subst 6233 631 6223 6241 1775
mp 6224 6232 6242
mp 256 6222 6243
intro 6244
intro 6245
mp 6095 1775 1775
intro 6247
intro 6248
mp 6097 1775 6249
intro 6250
dne 6251
mp 6095 6246 6252
intro 6253
mp 179 1775 1775
intro 6255
intro 6256
mp 6097 1775 6257
intro 6258
dne 6259
mp 179 6254 6260
intro 6261
= 558 5
imp 6263 89
all 6264
imp 6265 89
* 1 118
+ 6267 17
= 6268 887
imp 6269 89
imp 6266 6270
imp 6271 89
subst 6272 434 199 1775 1775
mp 6098 6262 6273
intro 6274
mp 6089 1775 1775
intro 6276
intro 6277
mp 6091 1775 6278
intro 6279
dne 6280
mp 6089 6275 6281
intro 6282
mp 6086 1775 1775
intro 6284
intro 6285
mp 6091 1775 6286
intro 6287
dne 6288
mp 6086 6283 6289
intro 6290
* 1 434
+ 6292 133
= 6293 887
imp 6294 89
imp 1951 6295
imp 6296 89
subst 6297 434 199 1775 1775
mp 6092 6291 6298
mp 4575 1775 6299
intro 6300
gen 6301
mp 6049 6082 6302
intro 6303
dne 6304
intro 6305
intro 6306
gen 6307
gen 6308
gen 6309
gen 6310
gen 6311
gen 6312
mp 1563 6046 6313
intro 6314
* 1051 5
s 6316
= 558 6317
imp 6318 89
all 6319
imp 6320 89
* 1 6317
+ 6322 118
= 17 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6321 6328
imp 6329 89
imp 5867 611
all 6331
all 6332
all 6333
imp 6334 89
imp 6330 6335
imp 6336 89
imp 6337 89
imp 1876 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
= 634 248
imp 6347 407
imp 6348 89
imp 6349 89
imp 1398 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6346 6365
imp 6366 89
imp 6367 89
all 6368
s 1167
+ 6370 1
= 6371 1121
imp 6372 89
all 6373
imp 6374 89
+ 1126 1167
= 17 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 1143
imp 6384 89
imp 6385 89
imp 1876 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 1207 1389
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
= 1163 248
imp 6403 407
imp 6404 89
imp 6405 89
imp 1398 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6402 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6394 6426
imp 1207 1146
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 2431 1389
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 1417
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6435 6448
all 6449
spec 1425 230 1775
spec 6450 248 6451
spec 6427 17 6452
mp 1463 6453 1775
imp 340 3856
imp 3090 4573
imp 6456 89
imp 270 6457
imp 346 6458
imp 6459 89
imp 3857 6460
imp 6461 89
imp 6462 89
imp 6455 6463
imp 6464 89
imp 6465 89
imp 3069 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 4505 89
imp 340 5123
imp 2980 89
imp 4549 6477
imp 6478 89
imp 270 6479
imp 346 6480
imp 6481 89
imp 5124 6482
imp 6483 89
imp 6484 89
imp 6476 6485
imp 6486 89
imp 6487 89
imp 3717 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 340 4748
imp 197 4748
imp 340 4851
= 4753 17
imp 6500 89
all 6501
imp 6502 89
+ 70 983
= 6504 5
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
imp 346 6511
imp 6512 89
imp 6499 6513
imp 6514 89
imp 3007 89
imp 6515 6516
imp 6517 89
imp 270 6518
imp 346 6519
imp 6520 89
imp 6498 6521
imp 6522 89
imp 6523 89
imp 6497 6524
imp 6525 89
imp 6526 89
imp 3749 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 340 4785
imp 197 4785
imp 340 4895
= 4790 17
imp 6539 89
all 6540
imp 6541 89
+ 70 1016
= 6543 5
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6542 6548
imp 6549 89
imp 346 6550
imp 6551 89
imp 6538 6552
imp 6553 89
imp 4009 89
imp 6554 6555
imp 6556 89
imp 270 6557
imp 346 6558
imp 6559 89
imp 6537 6560
imp 6561 89
imp 6562 89
imp 6536 6563
imp 6564 89
imp 6565 89
imp 4079 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 3007 3981
imp 6575 89
= 4430 2702
imp 6577 89
all 6578
imp 6579 89
+ 2707 4428
= 17 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 2725
imp 6589 89
imp 6590 89
imp 2700 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 1586 4748
imp 1586 4851
= 4753 434
imp 6602 89
all 6603
imp 6604 89
+ 2317 983
= 6606 5
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 1595 6613
imp 6614 89
imp 6601 6615
imp 6616 89
imp 6617 4714
imp 6618 89
imp 270 6619
imp 1595 6620
imp 6621 89
imp 6498 6622
imp 6623 89
imp 6624 89
imp 6600 6625
imp 6626 89
imp 6627 89
imp 6599 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
spec 6572 118 1775
= 636 2608
imp 6635 89
all 6636
imp 6637 89
+ 2613 634
= 17 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 6646 2631
imp 6647 89
imp 6648 89
imp 2601 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 368 3979
= 3447 133
imp 6659 89
all 6660
imp 6661 89
+ 383 887
= 6663 118
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
imp 376 6670
imp 6671 89
imp 6658 6672
imp 6673 89
imp 6674 4710
imp 6675 89
imp 321 6676
imp 376 6677
imp 6678 89
imp 5153 6679
imp 6680 89
imp 6681 89
imp 5125 6682
imp 6683 89
imp 6684 89
imp 6657 6685
imp 6686 89
spec 6631 17 1775
= 558 2702
imp 6689 89
all 6690
imp 6691 89
+ 2707 118
= 17 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6692 6698
imp 6699 89
imp 6700 2725
imp 6701 89
imp 6702 89
imp 2700 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
subst 6711 133 246 1775 1775
mp 6657 1775 6712
imp 197 4746
imp 6714 89
imp 1586 6715
imp 368 6715
imp 1586 316
+ 2317 5
= 6719 133
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 1549 6724
imp 6725 89
imp 1595 6726
imp 6727 89
imp 6718 6728
imp 6729 89
imp 6730 4714
imp 6731 89
imp 376 6732
imp 1595 6733
imp 6734 89
imp 6717 6735
imp 6736 89
imp 6737 89
imp 6716 6738
imp 6739 89
refl 631
law 6741
subst 5024 631 5 1775 6742
subst 2387 434 1 1775 3884
subst 2341 1 434 6744 1775
subst 6740 5 631 6743 6745
mp 6684 6713 6746
intro 6747
mp 6687 6688 6748
intro 6749
mp 6633 6634 6750
intro 6751
intro 6752
mp 3980 1775 1775
intro 6754
intro 6755
mp 6575 1775 6756
intro 6757
dne 6758
mp 3980 6753 6759
intro 6760
mp 3007 1775 1775
intro 6762
intro 6763
mp 6575 1775 6764
intro 6765
dne 6766
mp 3007 6761 6767
intro 6768
mp 6576 6769 1775
intro 6770
* 25 25
+ 6772 17
= 1163 6773
imp 4751 4011
imp 6775 89
imp 6774 6776
= 1862 248
imp 4080 4852
imp 6779 89
imp 6778 6780
all 6781
+ 1016 17
* 6783 6783
+ 6784 1016
= 6785 248
imp 4894 258
imp 6787 89
imp 6786 6788
all 6789
all 6790
spec 264 631 1775
spec 6791 434 6792
spec 6782 5 6793
spec 6777 1 6794
mp 6347 6795 1775
mp 6576 6771 6796
intro 6797
mp 406 1775 1775
intro 6799
intro 6800
mp 6348 1775 6801
intro 6802
dne 6803
mp 406 6798 6804
intro 6805
mp 6347 1775 1775
intro 6807
intro 6808
mp 6348 1775 6809
intro 6810
dne 6811
mp 6347 6806 6812
intro 6813
mp 6349 1775 1775
intro 6815
intro 6816
mp 6351 1775 6817
intro 6818
dne 6819
mp 6349 6814 6820
intro 6821
mp 1398 1775 1775
intro 6823
intro 6824
mp 6351 1775 6825
intro 6826
dne 6827
mp 1398 6822 6828
intro 6829
mp 6352 6830 1775
mp 6574 1775 6831
intro 6832
gen 6833
mp 6354 1775 6834
intro 6835
dne 6836
mp 6535 1775 6837
intro 6838
gen 6839
mp 6357 1775 6840
intro 6841
dne 6842
mp 6496 1775 6843
intro 6844
gen 6845
mp 6360 1775 6846
intro 6847
dne 6848
mp 6475 1775 6849
intro 6850
gen 6851
mp 6363 1775 6852
intro 6853
dne 6854
intro 6855
mp 6364 1775 1775
intro 6857
intro 6858
mp 6366 1775 6859
intro 6860
dne 6861
mp 6364 6856 6862
intro 6863
mp 6346 1775 1775
intro 6865
intro 6866
mp 6366 1775 6867
intro 6868
dne 6869
mp 6346 6864 6870
intro 6871
mp 6367 6872 1775
mp 6474 1775 6873
intro 6874
gen 6875
mp 6369 6454 6876
intro 6877
dne 6878
intro 6879
gen 6880
gen 6881
gen 6882
gen 6883
gen 6884
mp 1535 6315 6885
intro 6886
= 3447 544
imp 6888 89
all 6889
imp 6890 89
+ 549 887
= 17 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6891 6897
imp 6898 89
= 558 1315
imp 6900 89
all 6901
imp 6902 89
+ 1320 118
= 17 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 1337
imp 6912 89
imp 6913 89
imp 6899 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
= 887 248
imp 6923 407
imp 6924 89
imp 6925 89
imp 1398 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6922 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
= 4753 544
imp 6947 89
all 6948
imp 6949 89
+ 549 983
= 17 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6950 6956
imp 6957 89
imp 6958 6338
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
= 983 248
imp 6967 407
imp 6968 89
imp 6969 89
imp 1398 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6966 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
* 432 17
s 6991
= 7 6992
imp 6993 89
all 6994
imp 6995 89
* 1 6992
+ 6997 5
= 118 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6996 7003
imp 7004 89
imp 7005 89
all 7006
= 434 487
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 485 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
all 7017
spec 738 5 1775
spec 7018 1 7019
spec 736 17 7020
= 4790 544
imp 7022 89
all 7023
imp 7024 89
+ 549 1016
= 17 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7025 7031
imp 7032 89
= 558 1210
imp 7034 89
all 7035
imp 7036 89
+ 1215 118
= 17 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7037 7043
imp 7044 89
imp 7045 1233
imp 7046 89
imp 7047 89
imp 7033 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
= 1016 248
imp 7057 407
imp 7058 89
imp 7059 89
imp 1398 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7056 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
spec 7078 1 1775
= 133 6892
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 6891 7086
imp 7087 89
= 175 1315
imp 7089 89
all 7090
imp 7091 89
+ 1320 17
= 133 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
= 887 516
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 514 7105
imp 7106 89
= 887 583
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 581 7112
imp 7113 89
imp 7114 609
imp 7107 7115
imp 1332 7116
all 7117
all 7118
all 7119
imp 7120 89
imp 7100 7121
imp 7122 89
imp 7123 89
imp 7088 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
spec 6964 17 1775
* 51 17
s 7131
= 1052 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 631
= 118 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
= 175 776
imp 7146 89
all 7147
imp 7148 89
* 1 776
+ 7150 17
= 631 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
* 575 434
s 7159
= 7 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 5
= 631 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
imp 7173 609
imp 7158 7174
imp 1381 7175
all 7176
all 7177
all 7178
imp 7179 89
imp 7005 7180
imp 7181 89
imp 7182 89
imp 7145 7183
imp 7184 89
spec 7127 5 1775
mp 7145 1775 1775
mp 7005 1775 1775
= 558 1208
imp 7189 89
all 7190
imp 7191 89
= 433 1443
imp 7193 89
all 7194
imp 7195 89
* 432 631
s 7197
= 558 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 118
= 887 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
s 432
* 7212 631
s 7213
= 7 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 5
= 887 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 1101 595
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7227 7241
imp 7211 7242
imp 7196 7243
= 1065 1720
imp 7245 89
all 7246
imp 7247 89
* 435 887
s 7249
= 175 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 17
= 983 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
* 1427 887
s 7264
= 7 7265
imp 7266 89
all 7267
imp 7268 89
* 1 7265
+ 7270 5
= 983 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7269 7276
imp 7277 89
imp 7278 609
imp 7263 7279
imp 7248 7280
all 7281
* 278 983
s 7283
= 175 7284
imp 7285 89
all 7286
imp 7287 89
* 1 7284
+ 7289 17
= 1016 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7288 7295
imp 7296 89
* 575 983
s 7298
= 7 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 5
= 1016 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
imp 7312 609
imp 7297 7313
imp 1265 7314
all 7315
all 7316
spec 7317 17 1775
spec 7282 5 7318
spec 7244 1 7319
+ 887 1
= 7321 1208
imp 7322 89
all 7323
imp 7324 89
+ 983 1
= 7326 5
imp 7327 89
all 7328
imp 7329 89
imp 7330 6062
imp 4979 7331
imp 114 1951
imp 3078 7333
all 7334
spec 131 174 1775
spec 7335 631 7336
spec 7332 1051 7337
mp 1381 7338 1775
spec 108 631 1775
mp 7325 7339 7340
mp 7192 7320 7341
mp 7158 7342 1775
mp 7173 7343 1775
intro 7344
intro 7345
intro 7346
gen 7347
gen 7348
gen 7349
mp 7179 7188 7350
intro 7351
mp 7182 7187 7352
intro 7353
mp 7185 7186 7354
intro 7355
mp 7129 7130 7356
intro 7357
mp 6966 1775 7358
* 7212 17
s 7360
= 1065 7361
imp 7362 89
all 7363
imp 7364 89
* 1 7361
+ 7366 434
= 118 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7365 7372
imp 7373 89
* 435 118
s 7375
= 175 7376
imp 7377 89
all 7378
imp 7379 89
* 1 7376
+ 7381 17
= 133 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7380 7387
imp 7388 89
* 1427 118
s 7390
= 7 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 5
= 133 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
imp 7404 609
imp 7389 7405
imp 1976 7406
= 1052 1051
imp 7408 89
all 7409
imp 7410 89
* 1051 133
s 7412
= 175 7413
imp 7414 89
all 7415
imp 7416 89
* 1 7413
+ 7418 17
= 434 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7417 7424
imp 7425 89
* 1704 133
s 7427
= 7 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 5
= 434 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7441 609
imp 7426 7442
imp 7411 7443
all 7444
imp 7192 7175
all 7446
all 7447
spec 7448 118 1775
spec 7445 1 7449
spec 7407 133 7450
spec 92 278 1775
mp 1972 7451 7452
mp 7005 7453 1775
mp 7374 7454 1775
mp 6984 7359 7455
intro 7456
mp 6987 7081 7457
intro 7458
mp 7080 1775 7459
intro 7460
gen 7461
mp 7007 7021 7462
intro 7463
dne 7464
intro 7465
mp 1142 1775 1775
intro 7467
intro 7468
mp 1144 1775 7469
intro 7470
dne 7471
mp 1142 7466 7472
intro 7473
mp 1134 1775 1775
intro 7475
intro 7476
mp 1144 1775 7477
intro 7478
dne 7479
mp 1134 7474 7480
intro 7481
mp 1145 1775 1775
intro 7483
intro 7484
mp 1370 1775 7485
intro 7486
dne 7487
mp 1145 7482 7488
intro 7489
mp 1369 1775 1775
intro 7491
intro 7492
mp 1370 1775 7493
intro 7494
dne 7495
mp 1369 7490 7496
intro 7497
mp 1371 7498 1775
mp 6990 1775 7499
intro 7500
gen 7501
mp 1373 1775 7502
intro 7503
dne 7504
mp 6946 1775 7505
intro 7506
gen 7507
mp 1376 1775 7508
intro 7509
dne 7510
intro 7511
gen 7512
gen 7513
gen 7514
mp 1426 6887 7515
intro 7516
imp 1463 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 1354 7523
all 7524
imp 671 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
ind 1354
= 6371 544
imp 7533 89
all 7534
imp 7535 89
+ 549 1167
= 17 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7544 2958
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
spec 7529 5 1775
imp 660 663
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
spec 7553 1 1775
spec 1298 248 1775
mp 7564 7565 7566
intro 7567
mp 7555 7556 7568
intro 7569
mp 7531 7532 7570
imp 1876 1732
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 1281 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 3634 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
spec 413 5 1775
spec 7597 1 7598
imp 2431 1906
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 2581 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 2489 89
all 7620
imp 7621 89
spec 7617 5 1775
spec 7620 1 1775
imp 2341 2489
imp 2466 7625
imp 1654 2581
imp 2544 7627
all 7628
imp 2398 2679
imp 2642 7630
all 7631
all 7632
imp 406 2773
imp 2736 7634
all 7635
all 7636
all 7637
imp 406 2811
imp 2803 7639
all 7640
all 7641
all 7642
all 7643
imp 406 2851
imp 2843 7645
all 7646
all 7647
all 7648
all 7649
all 7650
spec 1289 631 1775
spec 7651 434 7652
spec 7644 133 7653
spec 7638 118 7654
spec 7633 17 7655
spec 7629 5 7656
spec 7626 1 7657
mp 1244 7658 1775
mp 406 7659 1775
mp 1281 7624 7660
intro 7661
mp 7622 7623 7662
intro 7663
mp 7619 1775 7664
intro 7665
gen 7666
mp 408 1775 7667
intro 7668
dne 7669
mp 7613 1775 7670
intro 7671
gen 7672
mp 411 7599 7673
intro 7674
dne 7675
mp 7591 1775 7676
intro 7677
gen 7678
mp 1350 1775 7679
intro 7680
dne 7681
mp 7585 1775 7682
intro 7683
gen 7684
mp 1353 1775 7685
intro 7686
dne 7687
intro 7688
gen 7689
mp 7525 7571 7690
gen 7691
gen 7692
mp 1357 7517 7693
intro 7694
= 175 544
imp 7696 89
all 7697
imp 7698 89
+ 549 17
= 17 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 616
imp 7708 89
imp 7709 89
imp 7707 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
spec 1296 1 1775
= 7 544
imp 7717 89
all 7718
imp 7719 89
+ 549 5
= 5 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
= 133 516
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 514 7733
imp 7734 89
= 133 583
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 581 7740
imp 7741 89
imp 7742 609
imp 7735 7743
imp 574 7744
all 7745
all 7746
all 7747
imp 7748 89
imp 7728 7749
imp 7750 89
imp 7751 89
imp 7728 7752
imp 7753 89
spec 7713 1 1775
s 55
= 6 1
= 1 544
= 544 1
+ 1 51
spec 15 1 1775
spec 14 51 7761
+ 5 51
= 1 7763
= 7763 1
s 2917
s 2906
= 7767 199
add0 1
law 7769
refl 7766
law 7771
subst 7768 2917 1 7770 7772
addS 1 0
law 7774
subst 7765 7766 199 7773 7775
refl 7760
law 7777
subst 7764 7760 199 7776 7778
= 544 199
spec 56 1 1775
refl 7756
law 7782
subst 7780 55 1 7781 7783
subst 7759 199 7760 7779 7784
subst 7759 7760 266 7762 7785
subst 7758 7756 266 7786 7783
subst 7757 7760 266 7762 7779
subst 7757 266 7756 7787 7788
spec 92 199 1775
subst 192 199 7756 7789 7790
mp 7720 1775 7791
* 0 7756
+ 7793 1
= 1 7794
spec 7723 0 1775
* 0 544
+ 7797 5
= 1 7798
= 7798 1
spec 3 1 1775
= 7798 13
= 7797 1
* 0 266
spec 49 266 1775
= 7797 48
refl 7793
law 7807
subst 7806 7756 266 7786 7808
subst 7803 7804 0 7805 7809
refl 7794
law 7811
subst 7802 7793 0 7810 7812
subst 7800 2 1 7801 7813
subst 7799 7794 1 7814 7812
mp 7795 7796 7815
intro 7816
mp 7725 7792 7817
intro 7818
mp 7728 1775 7819
= 558 118
imp 7821 89
all 7822
imp 7823 89
spec 187 17 1775
= 433 0
imp 7826 89
all 7827
imp 7828 89
imp 97 6062
imp 7829 7830
spec 7335 0 7336
spec 7831 17 7832
mp 574 7833 1775
mp 6006 7834 6008
mp 7824 7825 7835
intro 7836
dne 7837
intro 7838
intro 7839
intro 7840
gen 7841
gen 7842
gen 7843
mp 7748 7820 7844
intro 7845
mp 7751 7820 7846
intro 7847
mp 7754 7755 7848
intro 7849
mp 7715 7716 7850
intro 7851
gen 7852
mp 1299 7695 7853
intro 7854
= 1301 1067
imp 7856 89
all 7857
imp 7858 89
+ 1072 1163
= 17 7860
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 7859 7865
imp 7866 89
imp 7867 1089
imp 7868 89
imp 7869 89
imp 2431 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
= 1862 246
imp 7879 6350
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 2431 6386
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7893 7901
imp 7878 7902
= 1864 1067
imp 7904 89
all 7905
imp 7906 89
+ 1072 1862
= 17 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7907 7913
imp 7914 89
imp 7915 1089
imp 7916 89
imp 7917 89
imp 2508 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
= 1193 246
imp 7927 1105
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 2508 1146
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7941 7949
imp 7926 7950
all 7951
imp 2601 1092
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 2601 1146
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 1119 7968
imp 7960 7969
all 7970
all 7971
spec 1159 634 1775
spec 7972 246 7973
spec 7952 248 7974
spec 7903 133 7975
mp 1244 7976 1775
+ 631 133
* 7978 7978
+ 7979 631
= 7980 248
imp 7981 407
imp 7982 89
imp 7983 89
imp 7879 7984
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
imp 2341 7998
imp 7927 1171
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 1654 8013
all 8014
= 2166 246
imp 8016 1171
imp 8017 89
imp 8018 89
all 8019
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
imp 2398 8030
all 8031
all 8032
spec 1189 118 1775
spec 8033 17 8034
spec 8015 5 8035
spec 7999 1 8036
mp 406 8037 1775
mp 1185 7977 8038
intro 8039
intro 8040
gen 8041
gen 8042
gen 8043
gen 8044
gen 8045
gen 8046
gen 8047
mp 1290 7855 8048
intro 8049
+ 631 17
* 8051 8051
+ 8052 631
= 634 8053
= 230 248
imp 2398 89
imp 8055 8056
imp 8057 89
imp 8058 89
imp 8054 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
spec 1183 118 1775
= 1167 1167
imp 1654 89
imp 249 8073
imp 8074 89
imp 8075 89
imp 8072 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
spec 8068 17 1775
= 230 230
= 234 6773
imp 2341 89
imp 8087 8088
imp 8089 89
imp 8090 89
imp 8086 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
spec 8082 5 1775
= 246 246
= 248 248
imp 8099 407
imp 8100 89
imp 8101 89
imp 8098 8102
imp 8103 89
spec 8094 1 1775
refl 246
law 8106
mp 8098 1775 8107
refl 248
law 8109
mp 8099 1775 8110
mp 406 8111 1775
intro 8112
mp 8101 8108 8113
intro 8114
mp 8104 8105 8115
intro 8116
mp 8096 8097 8117
intro 8118
mp 8084 8085 8119
intro 8120
mp 8070 8071 8121
intro 8122
intro 8123
gen 8124
gen 8125
gen 8126
gen 8127
mp 1190 8050 8128
intro 8129
* 7212 5
s 8131
= 1065 8132
imp 8133 89
all 8134
imp 8135 89
* 1 8132
+ 8137 434
= 17 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8136 8143
imp 8144 89
imp 7192 611
all 8146
all 8147
all 8148
imp 8149 89
imp 8145 8150
imp 8151 89
imp 8152 89
imp 6899 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
= 1052 1429
imp 8162 89
all 8163
imp 8164 89
+ 1434 631
= 17 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 1452
imp 8174 89
imp 8175 89
imp 6958 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
= 175 1208
imp 8185 89
all 8186
imp 8187 89
= 7 773
imp 8189 89
all 8190
imp 8191 89
* 1 773
+ 8193 5
= 631 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8192 8199
imp 8200 89
imp 8201 494
imp 8188 8202
all 8203
all 8204
imp 8205 89
imp 8173 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
= 558 1706
imp 8214 89
all 8215
imp 8216 89
+ 1711 118
= 17 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8217 8223
imp 8224 89
= 175 1443
imp 8226 89
all 8227
imp 8228 89
imp 896 494
imp 8229 8230
all 8231
all 8232
imp 8233 89
imp 8225 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
= 1016 985
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 982 8247
imp 8248 89
imp 8249 494
imp 976 8250
all 8251
all 8252
imp 8253 89
imp 972 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
all 8262
all 8263
spec 1008 5 1775
spec 8264 1 8265
spec 1006 174 8266
spec 8242 118 8267
= 3447 1706
imp 8269 89
all 8270
imp 8271 89
+ 1711 887
= 17 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8272 8278
imp 8279 89
imp 8280 1729
imp 8281 89
imp 8282 89
imp 7033 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
= 4865 544
imp 8292 89
all 8293
imp 8294 89
+ 549 1224
= 17 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8295 8301
imp 8302 89
= 4753 1247
imp 8304 89
all 8305
imp 8306 89
+ 1252 983
= 17 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
imp 8315 1270
imp 8316 89
imp 8317 89
imp 8303 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
= 118 7026
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 7025 8331
imp 8332 89
= 118 8273
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8272 8338
imp 8339 89
= 631 516
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 514 8345
imp 8346 89
= 631 583
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 581 8352
imp 8353 89
imp 8354 609
imp 8347 8355
imp 1724 8356
all 8357
all 8358
all 8359
imp 8360 89
imp 8340 8361
imp 8362 89
imp 8363 89
imp 8333 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
spec 8324 5 1775
spec 8367 1 1775
* 51 118
s 8372
= 4753 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 983
= 133 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
= 266 435
imp 8387 89
all 8388
imp 8389 89
= 266 1051
imp 8391 89
all 8392
imp 8393 89
* 51 133
s 8395
= 7 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 5
= 434 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
= 7 7132
imp 8410 89
all 8411
imp 8412 89
+ 7137 5
= 118 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8413 8419
imp 8420 89
imp 8409 8421
imp 8394 8422
spec 8204 0 1775
spec 8423 887 8424
spec 276 133 1775
mp 8390 8425 8426
mp 8386 8427 1775
mp 6958 1775 8428
mp 8173 1775 1775
* 575 631
s 8431
= 7 8432
imp 8433 89
all 8434
imp 8435 89
* 1 8432
+ 8437 5
= 887 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
* 278 631
s 8446
= 175 8447
imp 8448 89
all 8449
imp 8450 89
* 1 8447
+ 8452 17
= 887 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8451 8458
imp 8459 89
* 432 887
s 8461
= 558 8462
imp 8463 89
all 8464
imp 8465 89
* 1 8462
+ 8467 118
= 983 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8466 8473
imp 8474 89
* 7212 887
s 8476
= 7 8477
imp 8478 89
all 8479
imp 8480 89
* 1 8477
+ 8482 5
= 983 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8481 8488
imp 8489 89
imp 8490 7241
imp 8475 8491
imp 5050 8492
= 1065 1224
imp 8494 89
all 8495
imp 8496 89
* 435 983
s 8498
= 175 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 17
= 1016 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
* 1427 983
s 8513
= 7 8514
imp 8515 89
all 8516
imp 8517 89
* 1 8514
+ 8519 5
= 1016 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 8518 8525
imp 8526 89
imp 8527 609
imp 8512 8528
imp 8497 8529
all 8530
* 278 1016
s 8532
= 175 8533
imp 8534 89
all 8535
imp 8536 89
* 1 8533
+ 8538 17
= 1224 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8537 8544
imp 8545 89
* 575 1016
s 8547
= 7 8548
imp 8549 89
all 8550
imp 8551 89
* 1 8548
+ 8553 5
= 1224 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8552 8559
imp 8560 89
imp 8561 609
imp 8546 8562
imp 2450 8563
all 8564
all 8565
spec 8566 17 1775
spec 8531 5 8567
spec 8493 1 8568
mp 1332 8569 1775
= 175 1261
imp 8571 89
all 8572
imp 8573 89
imp 8574 1026
all 8575
all 8576
= 175 1894
imp 8578 89
all 8579
imp 8580 89
* 174 1016
s 8582
= 7 8583
imp 8584 89
all 8585
imp 8586 89
* 1 8583
+ 8588 5
= 1224 8589
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 8587 8594
imp 8595 89
imp 8596 992
imp 8581 8597
all 8598
all 8599
= 433 1720
imp 8601 89
all 8602
imp 8603 89
* 432 434
s 8605
= 7 8606
imp 8607 89
all 8608
imp 8609 89
* 1 8606
+ 8611 5
= 631 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8610 8617
imp 8618 89
= 7 8462
imp 8620 89
all 8621
imp 8622 89
+ 8467 5
= 983 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8623 8629
imp 8630 89
imp 8619 8631
imp 8604 8632
imp 8600 8633
= 175 2561
imp 8635 89
all 8636
imp 8637 89
* 174 1224
s 8639
= 7 8640
imp 8641 89
all 8642
imp 8643 89
* 1 8640
+ 8645 5
= 1893 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8644 8651
imp 8652 89
imp 8653 1025
imp 8638 8654
all 8655
all 8656
imp 896 1025
imp 8574 8658
imp 8657 8659
all 8660
* 174 1893
s 8662
= 7 8663
imp 8664 89
all 8665
imp 8666 89
* 1 8663
+ 8668 5
= 2524 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8667 8674
imp 8675 89
imp 8676 8596
imp 880 8677
all 8678
all 8679
imp 992 8596
imp 1033 8681
imp 8680 8682
all 8683
all 8684
* 174 2524
s 8686
= 7 8687
imp 8688 89
all 8689
imp 8690 89
* 1 8687
+ 8692 5
= 2622 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8691 8698
imp 8699 89
= 1893 889
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 886 8705
imp 8706 89
imp 8700 8707
imp 880 8708
all 8709
all 8710
= 1016 937
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 935 8716
imp 8717 89
imp 8718 8653
imp 1033 8719
imp 8711 8720
all 8721
all 8722
all 8723
* 174 2622
s 8725
= 7 8726
imp 8727 89
all 8728
imp 8729 89
* 1 8726
+ 8731 5
= 2716 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8730 8737
imp 8738 89
imp 8739 896
imp 880 8740
all 8741
all 8742
imp 1040 8676
imp 1033 8744
imp 8743 8745
all 8746
all 8747
all 8748
all 8749
= 2818 1018
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 1015 8755
imp 8756 89
imp 8757 896
imp 880 8758
all 8759
all 8760
= 2622 889
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 886 8766
imp 8767 89
imp 1040 8768
imp 1033 8769
imp 8761 8770
all 8771
all 8772
all 8773
all 8774
all 8775
spec 1049 631 1775
spec 8776 434 8777
spec 8750 133 8778
spec 8724 118 8779
spec 8685 1208 8780
spec 8661 17 8781
spec 8634 5 8782
mp 8577 8783 1775
= 7326 1443
imp 8785 89
all 8786
imp 8787 89
+ 1016 1
= 8789 5
imp 8790 89
all 8791
imp 8792 89
imp 8793 6062
imp 5050 8794
spec 7335 887 7336
spec 8795 1208 8796
mp 1332 8797 1775
spec 108 887 1775
mp 8788 8798 8799
mp 1447 8784 8800
mp 523 8801 1775
mp 8460 8570 8802
+ 575 1
= 8804 1443
imp 8805 89
all 8806
imp 8807 89
+ 7212 1
= 8809 1720
imp 8810 89
all 8811
imp 8812 89
* 7212 434
s 8814
= 7 8815
imp 8816 89
all 8817
imp 8818 89
* 1 8815
+ 8820 5
= 631 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8819 8826
imp 8827 89
imp 8828 8490
imp 8813 8829
imp 8600 8830
spec 8661 174 8781
spec 8831 1 8832
mp 8577 8833 1775
= 8809 6
imp 8835 89
all 8836
imp 8837 89
imp 6062 8838
spec 181 174 1775
spec 8839 887 8840
mp 1332 8841 1775
mp 8808 8834 8842
mp 590 8843 1775
mp 8445 8803 8844
intro 8845
= 119 983
imp 8847 89
all 8848
imp 8849 89
imp 2968 6062
imp 929 8851
spec 216 17 1775
spec 8852 887 8853
imp 6086 929
spec 698 17 1775
spec 8855 887 8856
mp 1447 8857 1775
mp 8850 8854 8858
mp 4994 8859 1775
mp 1332 8846 8860
mp 609 1775 8861
intro 8862
imp 1398 1105
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
* 1443 133
s 8878
= 175 8879
imp 8880 89
all 8881
imp 8882 89
* 1 8879
+ 8884 17
= 434 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8883 8890
imp 8891 89
= 4865 8879
imp 8893 89
all 8894
imp 8895 89
+ 8884 1224
= 434 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8896 8902
imp 8903 89
* 1720 434
s 8905
= 4909 8906
imp 8907 89
all 8908
imp 8909 89
* 1 8906
+ 8911 1893
= 631 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8910 8917
imp 8918 89
= 7 8906
imp 8920 89
all 8921
imp 8922 89
+ 8911 5
= 631 8924
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 8923 8929
imp 8930 89
= 1224 1
imp 8931 8932
imp 8919 8933
* 1261 631
s 8935
= 175 8936
imp 8937 89
all 8938
imp 8939 89
* 1 8936
+ 8941 17
= 887 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8940 8947
imp 8948 89
= 7 8936
imp 8950 89
all 8951
imp 8952 89
+ 8941 5
= 887 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
imp 8961 110
imp 8949 8962
all 8963
* 278 887
s 8965
= 175 8966
imp 8967 89
all 8968
imp 8969 89
* 1 8966
+ 8971 17
= 983 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8970 8977
imp 8978 89
= 7 8966
imp 8980 89
all 8981
imp 8982 89
+ 8971 5
= 983 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8983 8989
imp 8990 89
imp 8991 110
imp 8979 8992
all 8993
all 8994
= 1016 516
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 514 9000
imp 9001 89
= 1016 528
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 527 9007
imp 9008 89
imp 9009 110
imp 9002 9010
all 9011
all 9012
all 9013
spec 541 133 1775
spec 9014 118 9015
spec 8995 887 9016
spec 8964 1016 9017
spec 8934 5 9018
* 1443 631
s 9020
= 4865 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 1224
= 887 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
= 4753 1443
imp 9035 89
all 9036
imp 9037 89
= 4790 1720
imp 9039 89
all 9040
imp 9041 89
* 1720 887
s 9043
= 7 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 5
= 983 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
imp 9057 8931
imp 9042 9058
spec 8576 887 1775
spec 9059 1016 9060
spec 92 1208 1775
mp 9038 9061 9062
mp 9034 9063 1775
mp 8904 9019 9064
s 6184
= 558 9066
imp 9067 89
all 9068
imp 9069 89
* 1 9066
+ 9071 118
= 631 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 9070 9077
imp 9078 89
subst 9079 17 887 1775 1775
mp 8892 9065 9080
= 2716 246
imp 9082 595
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
* 1877 133
s 9097
= 7 9098
imp 9099 89
all 9100
imp 9101 89
* 1 9098
+ 9103 5
= 434 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
= 4790 9098
imp 9112 89
all 9113
imp 9114 89
+ 9103 1016
= 434 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9115 9121
imp 9122 89
* 2545 434
s 9124
= 4865 9125
imp 9126 89
all 9127
imp 9128 89
* 1 9125
+ 9130 1224
= 631 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9129 9136
imp 9137 89
= 7 9125
imp 9139 89
all 9140
imp 9141 89
+ 9130 5
= 631 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9142 9148
imp 9149 89
= 1016 1
imp 9150 9151
imp 9138 9152
* 2643 631
s 9154
= 175 9155
imp 9156 89
all 9157
imp 9158 89
* 1 9155
+ 9160 17
= 887 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9159 9166
imp 9167 89
= 7 9155
imp 9169 89
all 9170
imp 9171 89
+ 9160 5
= 887 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9172 9178
imp 9179 89
imp 9180 110
imp 9168 9181
all 9182
spec 8995 1208 9016
spec 9183 983 9184
spec 9153 1 9185
mp 9123 9186 1775
s 6
* 9188 434
s 9189
= 175 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 17
= 631 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
subst 9203 17 887 1775 1775
mp 9111 9187 9204
subst 9096 983 1 9205 1775
subst 8877 1016 5 9081 9206
mp 609 1775 9207
intro 9208
mp 4994 8863 9209
intro 9210
dne 9211
intro 9212
intro 9213
intro 9214
gen 9215
gen 9216
gen 9217
mp 1451 8430 9218
intro 9219
mp 8175 8429 9220
intro 9221
mp 8178 8371 9222
intro 9223
mp 8369 8370 9224
intro 9225
intro 9226
mp 8205 1775 1775
intro 9228
intro 9229
mp 8207 1775 9230
intro 9231
dne 9232
mp 8205 9227 9233
intro 9234
intro 8430
intro 9236
mp 8207 1775 9237
intro 9238
dne 9239
mp 8173 9235 9240
intro 9241
mp 8208 9242 1775
mp 8326 1775 9243
intro 9244
gen 9245
mp 8210 1775 9246
intro 9247
dne 9248
mp 8291 1775 9249
intro 9250
gen 9251
mp 8213 8268 9252
intro 9253
dne 9254
intro 9255
mp 1088 1775 1775
intro 9257
intro 9258
mp 1090 1775 9259
intro 9260
dne 9261
mp 1088 9256 9262
intro 9263
mp 1080 1775 1775
intro 9265
intro 9266
mp 1090 1775 9267
intro 9268
dne 9269
mp 1080 9264 9270
intro 9271
mp 1091 1775 1775
intro 9273
intro 9274
mp 1093 1775 9275
intro 9276
dne 9277
mp 1091 9272 9278
intro 9279
mp 1064 1775 1775
intro 9281
intro 9282
mp 1093 1775 9283
intro 9284
dne 9285
mp 1064 9280 9286
intro 9287
mp 1094 9288 1775
mp 8184 1775 9289
intro 9290
gen 9291
mp 1096 1775 9292
intro 9293
dne 9294
mp 8161 1775 9295
intro 9296
gen 9297
mp 1099 1775 9298
intro 9299
dne 9300
intro 9301
intro 9302
gen 9303
gen 9304
gen 9305
gen 9306
mp 1160 8130 9307
intro 9308
imp 8991 89
all 9310
imp 1025 89
all 9312
imp 9313 89
= 1224 487
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 485 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
all 9324
spec 738 631 1775
spec 9325 434 9326
spec 9314 5 9327
* 432 983
s 9329
= 7 9330
imp 9331 89
all 9332
imp 9333 89
* 1 9330
+ 9335 5
= 1016 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9334 9341
imp 9342 89
= 7 776
imp 9344 89
all 9345
imp 9346 89
+ 7150 5
= 631 9348
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 9347 9353
imp 9354 89
= 175 7198
imp 9356 89
all 9357
imp 9358 89
+ 7203 17
= 887 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9359 9365
imp 9366 89
= 7 7198
imp 9368 89
all 9369
imp 9370 89
+ 7203 5
= 887 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9371 9377
imp 9378 89
imp 9379 110
imp 9367 9380
= 7 7250
imp 9382 89
all 9383
imp 9384 89
+ 7255 5
= 983 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 9385 9391
imp 9392 89
imp 9393 110
imp 7263 9394
all 9395
= 7 7284
imp 9397 89
all 9398
imp 9399 89
+ 7289 5
= 1016 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9400 9406
imp 9407 89
imp 9408 110
imp 7297 9409
all 9410
all 9411
= 1224 516
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 514 9417
imp 9418 89
= 1224 528
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 527 9424
imp 9425 89
imp 9426 110
imp 9419 9427
all 9428
all 9429
all 9430
spec 541 434 1775
spec 9431 133 9432
spec 9412 17 9433
spec 9396 1 9434
spec 9381 5 9435
imp 9343 9379
imp 5795 9437
imp 976 8597
all 9439
spec 9440 17 1775
spec 9438 1 9441
mp 5779 9442 1775
mp 8991 9443 1775
mp 9355 9436 9444
mp 7158 9445 1775
subst 9343 1 5 9446 1775
mp 8979 1775 9447
intro 9448
gen 9449
mp 9311 9328 9450
intro 9451
dne 9452
intro 9453
intro 9454
intro 9455
gen 9456
gen 9457
gen 9458
gen 9459
gen 9460
gen 9461
gen 9462
mp 1050 9309 9463
intro 9464
imp 760 714
imp 270 9466
all 9467
+ 434 17
+ 9469 1
= 9470 5
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9468 9475
imp 9476 89
imp 9477 89
imp 270 9478
imp 9479 89
imp 9480 89
all 9481
+ 631 118
+ 9483 1
= 9484 5
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 717 9489
imp 9490 89
imp 9491 89
imp 270 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
spec 727 119 1775
spec 9497 5 9498
= 433 1315
imp 9500 89
all 9501
imp 9502 89
+ 1320 133
= 17 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9503 9509
imp 9510 89
imp 1025 494
imp 2373 9512
all 9513
all 9514
imp 9515 89
imp 9511 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 992 944
imp 976 9525
all 9526
all 9527
imp 9528 89
all 9529
= 3351 5
imp 9531 89
all 9532
imp 9533 89
= 8 434
imp 9535 89
all 9536
imp 9537 89
imp 9538 714
imp 270 9539
all 9540
imp 1025 944
imp 2373 9542
all 9543
all 9544
imp 9545 89
all 9546
imp 9547 89
imp 3426 9548
imp 9541 9549
imp 270 9550
= 7321 5
imp 9552 89
all 9553
imp 9554 89
imp 8596 944
imp 880 9556
all 9557
all 9558
imp 9559 89
all 9560
imp 9561 89
imp 9555 9562
imp 717 9563
imp 270 9564
all 9565
imp 8707 944
imp 880 9567
all 9568
all 9569
imp 9570 89
all 9571
imp 9572 89
imp 7330 9573
imp 717 9574
imp 270 9575
all 9576
all 9577
spec 957 133 1775
spec 9578 118 9579
spec 9566 17 9580
spec 9551 1 9581
mp 270 9582 1775
mp 9468 9583 1775
= 3351 9469
imp 9585 89
all 9586
imp 9587 89
= 3422 9483
imp 9589 89
all 9590
imp 9591 89
imp 9488 3426
imp 9592 9593
= 7321 17
imp 9595 89
all 9596
imp 9597 89
imp 114 9555
imp 9598 9599
all 9600
spec 131 133 1775
spec 9601 3439 9602
spec 9594 1 9603
= 3439 3439
spec 9586 5 1775
refl 3439
law 9607
mp 9605 9606 9608
intro 9609
mp 9588 9604 9610
mp 9474 9611 1775
mp 9534 9584 9612
= 1065 6317
imp 9614 89
all 9615
imp 9616 89
+ 6322 434
= 17 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
imp 8596 494
imp 5011 9626
all 9627
all 9628
imp 9629 89
imp 9625 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
= 433 7376
imp 9639 89
all 9640
imp 9641 89
+ 7381 133
= 5 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9642 9648
imp 9649 89
= 133 8194
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 8192 9655
imp 9656 89
= 118 8194
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 8192 9662
imp 9663 89
imp 9657 9664
imp 2373 9665
all 9666
all 9667
imp 9668 89
imp 9650 9669
imp 9670 89
imp 9671 89
all 9672
imp 9538 808
imp 270 9674
all 9675
imp 6110 866
imp 270 9677
all 9678
= 5 7419
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 7417 9684
imp 9685 89
= 434 889
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 886 9691
imp 9692 89
imp 9693 903
imp 5011 9694
all 9695
all 9696
imp 9697 89
imp 9686 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 710 9703
imp 9679 9704
imp 321 9705
imp 710 764
imp 270 9707
all 9708
= 5 7151
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 7149 9714
imp 9715 89
= 631 985
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 982 9721
imp 9722 89
= 118 985
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
imp 982 9728
imp 9729 89
imp 9723 9730
imp 880 9731
all 9732
all 9733
imp 9734 89
imp 9716 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 760 9740
imp 9709 9741
imp 376 9742
all 9743
spec 919 1 1775
spec 918 5 9745
spec 9744 118 9746
spec 9706 17 9747
mp 346 9748 1775
mp 9676 9749 1775
= 9484 17
imp 9751 89
all 9752
imp 9753 89
= 119 9483
imp 9755 89
all 9756
imp 9757 89
+ 887 133
= 134 9759
imp 9760 89
all 9761
imp 9762 89
+ 9759 1
= 9764 5
imp 9765 89
all 9766
imp 9767 89
imp 9768 929
imp 9763 9769
= 3351 17
imp 9771 89
all 9772
imp 9773 89
imp 114 9534
imp 9774 9775
all 9776
spec 131 17 1775
spec 9777 9469 9778
spec 9770 5 9779
= 3259 9469
spec 9756 434 1775
+ 1 118
= 119 9783
spec 15 17 1775
spec 9784 434 9785
mp 9781 9782 9786
intro 9787
mp 9758 9780 9788
mp 9754 9789 1775
mp 123 9750 9790
= 1052 1210
imp 9792 89
all 9793
imp 9794 89
+ 1215 631
= 17 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9795 9801
imp 9802 89
imp 8653 494
imp 5081 9804
all 9805
all 9806
imp 9807 89
imp 9803 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
spec 9814 1 1775
imp 1025 9664
imp 2373 9818
all 9819
all 9820
imp 9821 89
imp 9650 9822
imp 9823 89
spec 9633 17 1775
mp 9650 1775 1775
= 7 8447
imp 9827 89
all 9828
imp 9829 89
+ 8452 5
= 434 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
= 133 9831
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9830 9843
imp 9844 89
imp 9838 9845
imp 1332 9846
= 434 985
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 982 9852
imp 9853 89
imp 9723 9854
imp 5081 9855
all 9856
spec 9857 5 1775
spec 9847 1 9858
mp 2373 9859 1775
= 7 8533
imp 9861 89
all 9862
imp 9863 89
+ 8538 5
= 1224 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 9838
imp 1332 9873
imp 8653 9723
imp 5081 9875
all 9876
spec 9877 5 1775
spec 9874 1 9878
mp 2373 9879 1775
mp 1025 9880 1775
mp 9657 9860 9881
intro 9882
intro 9883
gen 9884
gen 9885
mp 9821 9826 9886
intro 9887
mp 9824 9825 9888
intro 9889
mp 9635 9817 9890
intro 9891
intro 9892
mp 9668 1775 1775
intro 9894
intro 9895
mp 9670 1775 9896
intro 9897
dne 9898
mp 9668 9893 9899
intro 9900
intro 9826
intro 9902
mp 9670 1775 9903
intro 9904
dne 9905
mp 9650 9901 9906
intro 9907
mp 9671 9908 1775
mp 9816 1775 9909
intro 9910
gen 9911
mp 9673 9791 9912
intro 9913
dne 9914
mp 9638 1775 9915
intro 9916
gen 9917
mp 9530 9613 9918
intro 9919
dne 9920
intro 9921
mp 9474 1775 1775
intro 9923
intro 9924
mp 9476 1775 9925
intro 9926
dne 9927
mp 9474 9922 9928
intro 9929
mp 9468 1775 1775
intro 9931
intro 9932
mp 9476 1775 9933
intro 9934
dne 9935
mp 9468 9930 9936
intro 9937
mp 9477 1775 1775
intro 9939
intro 9940
mp 9479 1775 9941
intro 9942
dne 9943
mp 9477 9938 9944
intro 9945
mp 9479 1775 3551
intro 9947
dne 9948
mp 270 9946 9949
intro 9950
mp 9480 9951 1775
mp 9524 1775 9952
intro 9953
gen 9954
mp 9482 9499 9955
intro 9956
dne 9957
gen 9958
gen 9959
gen 9960
gen 9961
mp 1009 9465 9962
intro 9963
imp 992 9664
imp 382 9965
all 9966
all 9967
imp 9968 89
all 9969
imp 9970 89
imp 710 9971
all 9972
= 25 17
imp 9974 89
all 9975
imp 9976 89
spec 9972 5 1775
spec 92 5 1775
mp 9977 9978 9979
intro 9980
= 175 432
imp 9982 89
all 9983
imp 9984 89
imp 9985 9965
all 9986
all 9987
imp 9988 89
all 9989
imp 9990 89
imp 300 9991
imp 9972 9992
all 9993
= 2 17
imp 9995 89
all 9996
imp 9997 89
= 175 0
imp 9999 89
all 10000
imp 10001 89
imp 10002 945
all 10003
all 10004
imp 10005 89
all 10006
imp 10007 89
imp 9998 10008
ind 9972
= 0 487
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 485 10015
imp 10016 89
imp 8201 10017
imp 10002 10018
all 10019
all 10020
spec 10006 0 1775
= 175 17
imp 10023 89
all 10024
imp 10025 89
spec 187 5 1775
imp 97 6266
imp 574 10028
imp 114 6062
imp 1497 10030
all 10031
spec 131 6 1775
spec 10032 0 10033
spec 10029 5 10034
mp 10002 10035 1775
spec 97 5 1775
mp 9998 10036 10037
mp 10026 10027 10038
intro 10039
dne 10040
intro 10041
intro 10042
gen 10043
gen 10044
mp 10021 10022 10045
intro 10046
intro 10047
mp 10009 10010 10048
mp 710 1775 1775
= 175 435
imp 10051 89
all 10052
imp 10053 89
imp 1025 903
imp 10054 10055
all 10056
all 10057
imp 10058 89
all 10059
imp 10060 89
= 887 9831
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 9830 10066
imp 10067 89
imp 10068 89
all 10069
imp 992 89
all 10071
imp 10072 89
= 1016 487
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 485 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
all 10083
spec 738 434 1775
spec 10084 133 10085
spec 10073 5 10086
= 175 1051
imp 10088 89
all 10089
imp 10090 89
imp 8596 9730
imp 10091 10092
all 10093
all 10094
imp 10095 89
all 10096
imp 10097 89
= 175 8606
imp 10099 89
all 10100
imp 10101 89
+ 8611 17
= 5 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
imp 9854 9730
imp 976 10111
all 10112
all 10113
imp 10114 89
imp 10110 10115
imp 10116 89
imp 10117 89
all 10118
= 59 631
imp 10120 89
all 10121
imp 10122 89
imp 9538 10123
imp 270 10124
all 10125
* 435 631
s 10127
= 175 10128
imp 10129 89
all 10130
imp 10131 89
* 1 10128
+ 10133 17
= 5 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10132 10139
imp 10140 89
= 631 1018
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 1015 10146
imp 10147 89
= 118 1018
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 1015 10153
imp 10154 89
imp 10148 10155
imp 2373 10156
all 10157
all 10158
imp 10159 89
imp 10141 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 9538 10165
imp 10126 10166
imp 1595 10167
= 59 887
imp 10169 89
all 10170
imp 10171 89
imp 710 10172
imp 270 10173
all 10174
= 5 8972
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 8970 10180
imp 10181 89
= 887 8589
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 8587 10187
imp 10188 89
= 118 8589
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 8587 10194
imp 10195 89
imp 10189 10196
imp 880 10197
all 10198
all 10199
imp 10200 89
imp 10182 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 6110 10206
imp 10175 10207
imp 1591 10208
all 10209
= 983 889
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 886 10215
imp 10216 89
imp 10217 903
imp 880 10218
all 10219
all 10220
imp 10221 89
imp 876 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 710 10227
imp 869 10228
imp 321 10229
all 10230
all 10231
spec 919 5 1775
spec 10232 118 10233
spec 10210 17 10234
spec 10168 1 10235
mp 376 10236 1775
= 8 887
imp 10238 89
all 10239
imp 10240 89
imp 10241 10123
imp 270 10242
spec 10243 1 1775
mp 270 10244 1775
= 134 631
imp 10246 89
all 10247
imp 10248 89
= 25 434
imp 10250 89
all 10251
imp 10252 89
imp 9534 114
imp 10253 10254
spec 131 1 1775
spec 130 118 10256
spec 10255 434 10257
mp 760 10258 1775
mp 10249 10259 1775
mp 6110 10245 10260
intro 10261
intro 10262
gen 10263
mp 767 10237 10264
= 7321 133
imp 10266 89
all 10267
imp 10268 89
= 25 983
imp 10270 89
all 10271
imp 10272 89
imp 7330 114
imp 10273 10274
spec 130 631 10256
spec 10275 118 10276
= 8 983
imp 10278 89
all 10279
imp 10280 89
imp 8631 10281
= 8 1016
imp 10283 89
all 10284
imp 10285 89
imp 1025 10286
all 10287
= 8 1224
imp 10289 89
all 10290
imp 10291 89
imp 9321 10292
all 10293
all 10294
spec 924 631 1775
spec 10295 434 10296
spec 10288 17 10297
spec 10282 1 10298
mp 10068 10299 1775
mp 10241 10277 10300
mp 10269 10301 1775
mp 760 10265 10302
imp 8653 10155
imp 8188 10304
all 10305
all 10306
imp 10307 89
all 10308
imp 10309 89
spec 10308 1 1775
imp 4938 89
= 631 9401
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 9400 10317
imp 10318 89
= 133 9401
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 9400 10324
imp 10325 89
imp 10319 10326
imp 1381 10327
= 434 8589
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 8587 10333
imp 10334 89
imp 10189 10335
imp 5011 10336
all 10337
spec 10338 5 1775
spec 10328 1 10339
mp 976 10340 1775
* 278 1224
s 10342
= 7 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 5
= 1893 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
imp 10356 10319
imp 1381 10357
imp 8676 10189
imp 5011 10359
all 10360
spec 10361 5 1775
spec 10358 1 10362
mp 976 10363 1775
mp 8596 10364 1775
mp 9854 10341 10365
intro 10366
= 25 631
imp 10368 89
all 10369
imp 10370 89
imp 258 6266
imp 127 10372
spec 216 5 1775
spec 10373 434 10374
= 558 6
imp 10376 89
all 10377
imp 10378 89
imp 10379 127
spec 698 5 1775
spec 10380 434 10381
mp 10091 10382 1775
mp 10371 10375 10383
mp 10312 10384 1775
mp 976 10367 10385
mp 9730 1775 10386
intro 10387
* 6 983
s 10389
= 175 10390
imp 10391 89
all 10392
imp 10393 89
* 1 10390
+ 10395 17
= 133 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10394 10401
imp 10402 89
subst 341 5 434 1775 2923
* 1051 1016
s 10405
= 7 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 5
= 1224 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
* 1208 983
s 10420
= 7 10421
imp 10422 89
all 10423
imp 10424 89
* 1 10421
+ 10426 5
= 133 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10425 10432
imp 10433 89
= 433 10406
imp 10435 89
all 10436
imp 10437 89
+ 10411 133
= 1224 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10438 10444
imp 10445 89
* 1208 1224
s 10447
= 1065 10448
imp 10449 89
all 10450
imp 10451 89
* 1 10448
+ 10453 434
= 1893 10454
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 10452 10459
imp 10460 89
= 7 10448
imp 10462 89
all 10463
imp 10464 89
+ 10453 5
= 1893 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
imp 10473 2981
imp 10461 10474
* 1443 1893
s 10476
= 175 10477
imp 10478 89
all 10479
imp 10480 89
* 1 10477
+ 10482 17
= 2524 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10481 10488
imp 10489 89
= 7 10477
imp 10491 89
all 10492
imp 10493 89
+ 10482 5
= 2524 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
imp 10502 110
imp 10490 10503
all 10504
* 278 2524
s 10506
= 175 10507
imp 10508 89
all 10509
imp 10510 89
* 1 10507
+ 10512 17
= 2622 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10511 10518
imp 10519 89
= 7 10507
imp 10521 89
all 10522
imp 10523 89
+ 10512 5
= 2622 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10524 10530
imp 10531 89
imp 10532 110
imp 10520 10533
all 10534
all 10535
= 2716 516
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 514 10541
imp 10542 89
= 2716 528
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 527 10548
imp 10549 89
imp 10550 110
imp 10543 10551
all 10552
all 10553
all 10554
spec 541 1016 1775
spec 10555 983 10556
spec 10536 434 10557
spec 10505 118 10558
spec 10475 1 10559
mp 10446 10560 1775
mp 10419 10561 1775
subst 10434 118 1 10562 1775
intro 10563
* 6 1224
s 10565
= 175 10566
imp 10567 89
all 10568
imp 10569 89
* 1 10566
+ 10571 17
= 1893 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10570 10577
imp 10578 89
subst 2387 434 5 10404 3884
subst 10579 5 434 10580 1775
mp 10419 10564 10581
subst 10403 434 5 10404 10582
mp 9730 1775 10583
intro 10584
mp 10312 10388 10585
intro 10586
dne 10587
intro 10588
intro 10589
gen 10590
gen 10591
mp 10095 10311 10592
intro 10593
intro 10594
mp 10114 1775 1775
intro 10596
intro 10597
mp 10116 1775 10598
intro 10599
dne 10600
mp 10114 10595 10601
intro 10602
mp 10110 1775 1775
intro 10604
intro 10605
mp 10116 1775 10606
intro 10607
dne 10608
mp 10110 10603 10609
intro 10610
mp 10117 10611 1775
mp 10310 1775 10612
intro 10613
gen 10614
mp 10119 10303 10615
intro 10616
dne 10617
mp 10098 1775 10618
intro 10619
gen 10620
mp 10070 10087 10621
intro 10622
dne 10623
mp 10061 1775 10624
intro 10625
gen 10626
mp 9970 10050 10627
intro 10628
dne 10629
intro 10630
= 25 174
imp 10632 89
all 10633
imp 10634 89
imp 192 114
imp 10635 10636
spec 130 199 10256
spec 10637 17 10638
spec 108 1 1775
mp 108 10639 10640
mp 300 10641 1775
mp 710 10631 10642
intro 10643
intro 10644
gen 10645
mp 9994 10049 10646
mp 9973 9981 10647
intro 10648
intro 10649
intro 10650
gen 10651
gen 10652
gen 10653
gen 10654
mp 958 9964 10655
intro 10656
mp 491 1775 1775
intro 10658
intro 10659
mp 493 1775 10660
intro 10661
dne 10662
+ 5 486
= 10664 133
spec 10251 486 1775
* 5 510
+ 17 10667
= 10668 1
subst 1643 133 487 1775 3912
= 25 42
spec 15 5 1775
spec 10671 486 10672
subst 10669 487 133 10670 10673
mp 10665 10666 10674
intro 10675
mp 10253 1775 10676
intro 10677
gen 10678
mp 490 10663 10679
intro 10680
dne 10681
intro 10682
gen 10683
gen 10684
gen 10685
gen 10686
mp 925 10657 10687
intro 10688
= 7 133
imp 10690 89
all 10691
imp 10692 89
* 9066 1
* 8606 17
s 10695
= 10694 10696
imp 10697 89
all 10698
imp 10699 89
imp 10693 10700
all 10701
imp 10702 89
all 10703
imp 210 764
imp 270 10705
all 10706
* 6 631
s 10708
* 10709 1
* 8447 17
s 10711
= 10710 10712
imp 10713 89
all 10714
imp 10715 89
imp 300 10716
all 10717
imp 10718 89
all 10719
imp 10720 89
imp 10707 10721
imp 376 10722
spec 828 17 1775
spec 10723 5 10724
mp 321 10725 1775
mp 869 10726 1775
= 558 8606
imp 10728 89
all 10729
imp 10730 89
+ 8611 118
= 5 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10731 10737
imp 10738 89
imp 992 9730
imp 976 10740
all 10741
all 10742
imp 10743 89
imp 10739 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
* 510 5
s 10750
* 509 434
+ 10752 17
* 10751 10753
+ 434 10754
= 10755 516
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 514 10760
imp 10761 89
* 10128 118
s 10763
* 10127 887
+ 10765 133
* 10764 10766
+ 887 10767
= 10768 889
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 886 10773
imp 10774 89
imp 896 10775
imp 880 10776
all 10777
all 10778
imp 10779 89
imp 10762 10780
imp 10781 89
s 495
* 480 133
+ 10784 5
* 10783 10785
+ 133 10786
spec 10747 10787 1775
= 25 509
imp 10789 89
all 10790
imp 10791 89
imp 127 10379
spec 181 5 1775
spec 10793 480 10794
= 134 509
imp 10796 89
all 10797
imp 10798 89
= 25 133
imp 10800 89
all 10801
imp 10802 89
imp 9534 127
imp 6102 10804
= 134 17
imp 10806 89
all 10807
imp 10808 89
imp 114 929
imp 10809 10810
all 10811
spec 131 5 1775
spec 10812 118 10813
spec 10805 480 10814
mp 10803 10815 1775
+ 8395 1
= 10817 509
imp 10818 89
all 10819
imp 10820 89
= 134 8395
imp 10822 89
all 10823
imp 10824 89
* 51 434
= 3351 10826
imp 10827 89
all 10828
imp 10829 89
+ 10826 1
= 10831 5
imp 10832 89
all 10833
imp 10834 89
imp 10835 9534
imp 10830 10836
= 3422 17
imp 10838 89
all 10839
imp 10840 89
imp 114 3426
imp 10841 10842
all 10843
spec 131 118 1775
spec 10844 8372 10845
spec 10837 480 10846
= 118 8372
imp 2981 9534
spec 116 118 1775
spec 10849 8372 10850
= 1 8395
spec 56 118 1775
refl 8372
law 10854
subst 10852 8372 118 10853 10855
mp 10848 10851 10856
mp 10825 10847 10857
= 134 133
imp 10859 89
all 10860
imp 10861 89
= 10831 440
imp 10863 89
all 10864
imp 10865 89
imp 9534 10866
imp 6058 10867
+ 7131 1
= 10869 1314
imp 10870 89
all 10871
imp 10872 89
imp 114 10873
imp 8390 10874
all 10875
= 10869 154
imp 10877 89
all 10878
imp 10879 89
imp 114 10880
imp 321 10881
all 10882
all 10883
spec 163 51 1775
spec 10884 174 10885
spec 10876 118 10886
spec 10868 118 10887
spec 276 17 1775
mp 6054 10888 10889
spec 92 118 1775
mp 10862 10890 10891
mp 10821 10858 10892
mp 10799 10816 10893
mp 10792 10795 10894
mp 514 1775 10895
* 1 10785
+ 10897 133
* 10898 481
+ 10899 5
= 10787 10900
spec 10757 10898 1775
s 843
* 10903 10753
+ 434 10904
* 1 10753
+ 10906 434
* 10907 510
+ 10908 17
= 10905 10909
* 8606 1
s 10911
* 8605 631
+ 10913 5
* 10912 10914
+ 631 10915
* 1 10914
+ 10917 631
* 10918 8606
+ 10919 5
= 10916 10920
all 10921
* 10128 1
s 10923
* 10127 17
+ 10925 5
* 10924 10926
+ 17 10927
* 1 10926
+ 10929 17
* 10930 10128
+ 10931 5
= 10928 10932
all 10933
all 10934
spec 841 480 1775
spec 10935 133 10936
spec 10922 5 10937
spec 10910 1 10938
mp 10901 10902 10939
intro 10940
mp 10759 10896 10941
intro 10942
mp 10762 1775 10943
* 882 1
= 10945 10767
imp 10946 89
all 10947
imp 10948 89
* 8966 1
= 10950 5
imp 10951 89
all 10952
imp 10953 89
+ 983 5
= 10955 8972
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 8970 10960
imp 10961 89
imp 10954 10962
imp 8979 10963
+ 10913 118
* 10696 10965
= 175 9330
imp 10967 89
all 10968
imp 10969 89
+ 9335 17
= 1016 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10970 10976
imp 10977 89
* 9330 1
= 10979 5
imp 10980 89
all 10981
imp 10982 89
+ 1016 5
= 10984 10971
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10970 10989
imp 10990 89
imp 10983 10991
imp 10978 10992
all 10993
* 8533 1
= 10995 5
imp 10996 89
all 10997
imp 10998 89
+ 1224 5
= 11000 8539
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 8537 11005
imp 11006 89
imp 10999 11007
imp 8546 11008
all 11009
all 11010
= 1893 516
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
imp 514 11016
imp 11017 89
+ 1893 5
= 11019 516
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 514 11024
imp 11025 89
imp 847 11026
imp 11018 11027
all 11028
all 11029
all 11030
spec 861 631 1775
spec 11031 434 11032
spec 11011 5 11033
spec 10994 1 11034
spec 10964 10966 11035
mp 896 11036 1775
= 10945 10764
imp 11038 89
all 11039
imp 11040 89
* 1051 887
s 11042
* 11043 133
s 11044
= 10950 11045
imp 11046 89
all 11047
imp 11048 89
* 11045 5
= 10950 11050
imp 11051 89
all 11052
imp 11053 89
imp 11049 11054
= 10979 17
imp 11056 89
all 11057
imp 11058 89
= 10979 69
imp 11060 89
all 11061
imp 11062 89
imp 11059 11063
all 11064
spec 695 9066 1775
spec 11065 10696 11066
spec 11055 10965 11067
* 6 887
s 11069
* 11070 1
= 11071 11045
imp 11072 89
all 11073
imp 11074 89
imp 5814 11075
spec 11076 5 1775
mp 880 11077 1775
mp 11041 11068 11078
mp 10949 11037 11079
intro 11080
intro 11081
gen 11082
gen 11083
mp 10779 10944 11084
intro 11085
mp 10782 10788 11086
intro 11087
mp 10749 1775 11088
intro 11089
gen 11090
mp 10704 10727 11091
intro 11092
dne 11093
intro 11094
intro 11095
intro 11096
gen 11097
gen 11098
gen 11099
gen 11100
mp 920 10689 11101
intro 11102
mp 514 1775 1775
intro 11104
intro 11105
mp 522 1775 11106
intro 11107
dne 11108
mp 514 1775 11109
mp 520 1775 1775
intro 11111
intro 11112
mp 522 1775 11113
intro 11114
dne 11115
= 8051 10732
imp 11117 89
all 11118
imp 11119 89
= 10911 17
imp 11121 89
all 11122
+ 10133 133
= 4426 11124
imp 11125 89
all 11126
imp 11127 89
* 8 8606
+ 11129 118
= 8051 11130
spec 11126 8 1775
* 18 10128
+ 11133 133
= 9783 11134
* 5 8606
+ 11136 118
subst 5024 631 11137 1775 6742
* 17 10128
+ 11139 133
+ 11140 1
= 11141 11134
* 10128 5
= 1 11143
refl 10911
law 11145
subst 11144 10911 17 1775 11146
subst 316 17 10911 11147 5179
+ 11140 11143
= 11149 1
* 133 434
* 1 11151
* 5 11151
* 5 434
+ 11154 118
+ 11153 11155
+ 5 11156
+ 6292 11157
+ 11152 11158
+ 1 11159
= 1 11134
= 11134 1
+ 11153 11154
+ 5 11163
+ 6292 11164
+ 11152 11165
+ 1 11166
+ 11167 118
* 434 631
* 5 11169
* 5 631
* 17 11169
* 17 631
+ 11172 11173
+ 17 11174
+ 11171 11175
+ 11170 11176
+ 5 11177
+ 11178 133
= 11179 1
+ 11166 118
+ 1 11181
+ 11177 133
+ 5 11183
= 11184 8
= 11183 1
+ 11165 118
+ 11152 11187
+ 11176 133
+ 11170 11189
+ 11170 1
= 11190 11191
= 11189 1
+ 11164 118
+ 6292 11194
+ 11175 133
+ 11171 11196
+ 11171 1
= 11197 11198
= 11196 1
+ 11163 118
+ 5 11201
+ 11174 133
+ 17 11203
= 11204 25
+ 11174 1
+ 11173 1
+ 11172 11207
= 11206 11208
* 631 887
* 118 11210
+ 11211 5
+ 11212 1
+ 11211 8
= 11213 11214
all 11215
spec 23 11153 1775
spec 11216 11154 11217
spec 11209 118 11218
refl 11202
law 11220
subst 11205 11201 11156 11219 11221
+ 11175 1
+ 17 11206
= 11223 11224
= 165 2036
all 11226
spec 23 5 1775
spec 11227 11163 11228
spec 11225 118 11229
subst 11200 11202 11157 11222 11230
refl 11195
law 11232
subst 11199 11194 11157 11231 11233
+ 11176 1
+ 11171 11223
= 11235 11236
* 17 887
+ 11238 5
+ 11239 1
+ 11238 8
= 11240 11241
all 11242
spec 23 6292 1775
spec 11243 11164 11244
spec 11237 118 11245
subst 11193 11195 11158 11234 11246
refl 11188
law 11248
subst 11192 11187 11158 11247 11249
+ 11177 1
+ 11170 11235
= 11251 11252
* 17 11210
+ 11254 5
+ 11255 1
+ 11254 8
= 11256 11257
all 11258
spec 23 11152 1775
spec 11259 11165 11260
spec 11253 118 11261
subst 11186 11188 11159 11250 11262
refl 11182
law 11264
subst 11185 11181 11159 11263 11265
+ 11178 1
+ 5 11251
= 11267 11268
spec 23 1 1775
spec 22 11166 11270
spec 11269 118 11271
subst 11180 11182 11160 11266 11272
= 11134 2045
= 11133 1
+ 11151 434
+ 51 11276
* 13 11277
+ 5 17
+ 11169 631
+ 51 11280
* 11279 11281
= 11282 1
+ 11152 6292
+ 1 11284
+ 11285 11164
+ 11170 11171
+ 5 11287
+ 11288 11175
= 11289 1
+ 11284 11164
+ 1 11291
+ 11287 11175
+ 5 11293
= 11294 8
+ 11287 1
+ 11170 11198
= 11296 11297
spec 11259 6292 11260
spec 11298 11164 11299
refl 11292
law 11301
subst 11295 11291 11166 11300 11302
+ 11288 1
+ 5 11296
= 11304 11305
spec 22 11284 11270
spec 11306 11164 11307
subst 11290 11292 11167 11303 11308
* 1 11277
* 5 11277
+ 11310 11311
* 5 11281
* 17 11281
+ 11313 11314
= 11315 1
+ 11285 11311
+ 11288 11314
= 11318 11304
= 11314 1
* 5 51
* 5 11276
+ 11321 11322
* 17 51
* 17 11280
+ 11324 11325
= 11326 1
+ 5 11322
+ 17 11325
= 11329 25
+ 11169 1
* 17 11331
+ 11172 70
= 11332 11333
* 118 8
+ 154 322
= 11335 11336
all 11337
spec 74 5 1775
spec 11338 11151 11339
spec 11334 434 11340
refl 11328
law 11342
subst 11330 11322 11163 11341 11343
+ 1 11325
= 11326 11345
spec 53 5 1775
refl 11323
law 11348
subst 11346 11321 5 11347 11349
subst 11327 11328 11164 11344 11350
* 17 266
+ 11324 70
= 11352 11353
spec 11338 51 11339
spec 11354 11276 11355
subst 11320 11323 11164 11351 11356
refl 11317
law 11358
subst 11319 11311 11164 11357 11359
+ 1 11314
= 11315 11361
= 11313 1
* 1 11276
+ 52 11364
* 5 11280
+ 11321 11366
= 11367 1
+ 1 11364
+ 5 11366
= 11370 8
* 5 11331
+ 11170 59
= 11372 11373
spec 74 1 1775
spec 73 11151 11375
spec 11374 434 11376
refl 11369
law 11378
subst 11371 11364 11284 11377 11379
+ 1 11366
= 11367 11381
spec 53 1 1775
refl 11365
law 11384
subst 11382 52 1 11383 11385
subst 11368 11369 11285 11380 11386
* 5 266
+ 11321 59
= 11388 11389
spec 73 51 11375
spec 11390 11276 11391
subst 11363 11365 11285 11387 11392
refl 11312
law 11394
subst 11362 11310 11285 11393 11395
subst 11316 11317 11286 11360 11396
* 11279 1
+ 59 70
= 11398 11399
spec 80 1 1775
spec 79 5 11401
spec 11400 11277 11402
subst 11283 11312 11286 11397 11403
subst 11283 11286 11167 11309 11404
* 13 8606
* 11279 10128
= 11407 11398
= 10128 1
+ 11276 51
+ 11280 51
= 11411 1
+ 51 434
+ 11151 11413
+ 11169 266
+ 51 11331
= 11415 11416
+ 11210 8
+ 11210 1
+ 5 11419
= 11418 11420
all 11421
spec 34 11151 1775
spec 11422 51 11423
spec 11417 434 11424
+ 11151 3363
+ 631 51
+ 11169 11427
= 11428 11331
+ 1 631
= 3422 11430
spec 15 434 1775
spec 11431 51 11432
refl 11426
law 11434
subst 11429 3363 11413 11433 11435
+ 11280 1
+ 11169 3422
= 11437 11438
+ 11210 5
+ 11440 1
= 11441 11418
all 11442
spec 23 11151 1775
spec 11443 434 11444
spec 11439 51 11445
subst 11412 11426 11414 11436 11446
subst 11412 11414 11277 11425 11447
s 11276
= 1 11411
+ 11276 0
s 11451
+ 11280 0
s 11453
= 11454 199
add0 11276
law 11456
refl 11452
law 11458
subst 11455 11451 11276 11457 11459
addS 11276 0
law 11461
subst 11412 11452 11449 11460 11462
refl 11410
law 11464
subst 11450 11410 11449 11463 11465
= 10128 199
= 10127 1
* 2075 434
* 11413 631
= 11470 1
+ 434 11151
spec 11431 11151 11432
+ 10826 11151
* 51 631
+ 11475 11169
+ 1 11169
= 11476 11477
spec 56 434 1775
refl 11474
law 11480
subst 11478 10826 434 11479 11481
* 11413 1
+ 55 2317
= 11483 11484
* 2088 1
+ 55 59
= 11486 11487
all 11488
spec 80 51 1775
spec 11489 133 11490
spec 11485 434 11491
subst 11471 11474 11472 11482 11492
subst 11471 11472 11276 11473 11493
* 1 631
= 10127 11495
refl 8605
law 11497
subst 11496 432 2075 3380 11498
subst 11468 11469 11276 11494 11499
refl 8606
law 11501
subst 11467 8605 11276 11500 11502
subst 11409 11449 11410 11466 11503
subst 11409 11410 11277 11448 11504
refl 11406
law 11506
subst 11408 8606 11277 11505 11507
= 11133 10133
spec 10671 1 10672
refl 11129
law 11511
subst 11509 8 13 11510 11512
subst 11275 11406 11278 11508 11513
subst 11275 11278 11167 11405 11514
refl 11130
law 11516
subst 11274 11129 11167 11515 11517
subst 11162 11168 11160 11273 11518
subst 11161 11130 11160 11519 11517
+ 11157 11285
+ 11173 133
+ 11172 11522
+ 17 11523
+ 11524 11288
= 11525 1
+ 6292 11156
+ 11152 11527
+ 1 11528
+ 5 11529
+ 11171 11523
+ 11170 11531
+ 5 11532
+ 17 11533
= 11534 1
+ 5 11528
+ 1 11536
+ 17 11532
+ 5 11538
= 11539 8
= 11538 1
+ 5 11527
+ 11152 11542
+ 17 11531
+ 11170 11544
= 11545 11191
+ 17 11198
+ 11171 25
= 11547 11548
spec 2039 6292 2040
spec 11549 11156 11550
refl 11543
law 11552
subst 11546 11542 11158 11551 11553
+ 17 11191
+ 11170 25
= 11555 11556
spec 2039 11152 2040
spec 11557 11527 11558
subst 11541 11543 11159 11554 11559
refl 11537
law 11561
subst 11540 11536 11159 11560 11562
spec 2039 1 2040
spec 32 11528 11564
subst 11535 11537 11160 11563 11565
+ 11156 11285
+ 5 11567
+ 11523 11288
+ 17 11569
= 11570 25
= 11569 1
+ 6292 11155
+ 11152 11573
+ 1 11574
+ 11153 11575
+ 11171 11522
+ 11170 11577
+ 5 11578
+ 11172 11579
= 11580 1
+ 11153 11574
+ 1 11582
+ 11172 11578
+ 5 11584
= 11585 8
= 11584 1
+ 11153 11573
+ 11152 11588
+ 11172 11577
+ 11170 11590
= 11591 11191
+ 11172 11198
+ 11172 1
+ 11171 11594
= 11593 11595
+ 11211 1
+ 5 11597
= 11214 11598
all 11599
spec 34 11153 1775
spec 11600 6292 11601
spec 11596 11155 11602
refl 11589
law 11604
subst 11592 11588 11527 11603 11605
+ 11172 11191
+ 11170 11594
= 11607 11608
spec 11600 11152 11601
spec 11609 11573 11610
subst 11587 11589 11528 11606 11611
refl 11583
law 11613
subst 11586 11582 11528 11612 11614
+ 11172 8
+ 5 11594
= 11616 11617
spec 11600 1 11601
spec 11618 11574 11619
subst 11581 11583 11529 11615 11620
+ 11155 11285
+ 11153 11622
+ 11522 11288
+ 11172 11624
= 11625 11594
= 11624 1
+ 6292 118
+ 11152 11628
+ 1 11629
+ 11154 11630
+ 11171 133
+ 11170 11632
+ 5 11633
+ 11173 11634
= 11635 1
+ 11154 11629
+ 1 11637
+ 11173 11633
+ 5 11639
= 11640 8
= 11639 1
+ 11154 11628
+ 11152 11643
+ 11173 11632
+ 11170 11645
= 11646 11191
+ 11173 11198
+ 11171 11207
= 11648 11649
* 118 887
+ 11651 8
+ 11651 1
+ 5 11653
= 11652 11654
all 11655
spec 34 11154 1775
spec 11656 6292 11657
spec 11650 118 11658
refl 11644
law 11660
subst 11647 11643 11573 11659 11661
+ 11173 11191
+ 11170 11207
= 11663 11664
spec 11656 11152 11657
spec 11665 11628 11666
subst 11642 11644 11574 11662 11667
refl 11638
law 11669
subst 11641 11637 11574 11668 11670
+ 11173 8
+ 5 11207
= 11672 11673
spec 11656 1 11657
spec 11674 11629 11675
subst 11636 11638 11575 11671 11676
+ 118 11285
+ 11154 11678
+ 133 11288
+ 11173 11680
= 11681 11207
= 11680 1
+ 118 11284
+ 1 11684
+ 133 11287
+ 5 11686
= 11687 8
= 11686 1
+ 118 6292
+ 11152 11690
+ 133 11171
+ 11170 11692
= 11693 11191
spec 2046 6292 2047
refl 11691
law 11696
subst 11694 11690 11628 11695 11697
+ 133 11191
+ 11170 134
= 11699 11700
spec 3354 11152 3355
spec 11701 6292 11702
subst 11689 11691 11629 11698 11703
refl 11685
law 11705
subst 11688 11684 11629 11704 11706
+ 133 8
+ 5 134
= 11708 11709
spec 3354 1 3355
spec 11710 11284 11711
subst 11683 11685 11630 11707 11712
refl 11679
law 11714
subst 11682 11678 11630 11713 11715
+ 11522 1
+ 11173 134
= 11717 11718
+ 11651 5
+ 11720 1
= 11721 11652
all 11722
spec 23 11154 1775
spec 11723 118 11724
spec 11719 11285 11725
subst 11627 11679 11631 11716 11726
subst 11627 11631 11575 11677 11727
refl 11623
law 11729
subst 11626 11622 11575 11728 11730
+ 11523 1
+ 11172 11717
= 11732 11733
spec 11216 11155 11217
spec 11734 11285 11735
subst 11572 11623 11576 11731 11736
subst 11572 11576 11529 11621 11737
refl 11568
law 11739
subst 11571 11567 11529 11738 11740
+ 11524 1
+ 17 11732
= 11742 11743
spec 11227 11156 11228
spec 11744 11285 11745
subst 11526 11568 11530 11741 11746
subst 11526 11530 11160 11566 11747
+ 11157 10911
+ 11524 11143
= 11750 11742
= 11143 1
* 11277 1
* 11281 5
= 11754 1
* 11276 1
+ 55 11756
* 11280 5
+ 543 11758
= 11759 1
+ 1 11756
+ 5 11758
= 11762 8
= 11758 1
* 11151 1
+ 11765 2317
* 11169 5
+ 11767 5835
= 11768 1
+ 11152 2317
+ 11170 5835
= 11771 11191
= 1602 11495
spec 66 434 1775
spec 11773 1 11774
refl 11770
law 11776
subst 11772 2317 6292 11775 11777
+ 1 5835
= 11768 11779
= 11767 1
* 133 6292
* 434 11171
= 11783 1
* 1 133
* 11785 434
* 11154 1
* 5 2317
= 11787 11788
spec 86 1 1775
spec 85 133 11790
spec 11789 434 11791
* 383 434
* 5815 631
= 11794 11495
= 2317 6292
spec 66 133 1775
spec 11796 1 11797
refl 11793
law 11799
subst 11795 383 11785 11798 11800
= 1 11794
* 5815 1
* 434 59
= 11803 11804
* 5835 1
* 631 59
= 11806 11807
all 11808
spec 86 133 1775
spec 11809 1 11810
spec 11805 434 11811
subst 11802 11793 11782 11812 11800
subst 11784 11793 11786 11801 11813
subst 11784 11786 11152 11792 11814
* 133 2317
* 434 5835
= 11817 2317
refl 11816
law 11819
subst 11818 2317 6292 11775 11820
* 11169 1
* 434 1602
= 11822 11823
spec 11809 434 11810
spec 11824 1 11825
subst 11781 11816 11782 11821 11826
subst 11781 11782 11152 11815 11827
refl 11766
law 11829
subst 11780 11765 11152 11828 11830
subst 11769 11770 11284 11778 11831
* 11280 1
+ 11822 1602
= 11833 11834
* 11440 1
* 11210 1
+ 11837 59
= 11836 11838
all 11839
spec 80 11151 1775
spec 11840 434 11841
spec 11835 1 11842
subst 11764 11766 11284 11832 11843
refl 11761
law 11845
subst 11763 11756 11284 11844 11846
+ 1 11758
= 11759 11848
refl 11757
law 11850
subst 11849 55 1 7781 11851
subst 11760 11761 11285 11847 11852
* 11281 1
+ 55 11833
= 11854 11855
spec 11489 11276 11490
spec 11856 1 11857
subst 11755 11757 11285 11853 11858
= 11143 64
subst 11860 8606 11277 11505 11146
subst 11752 11753 11285 11859 11861
refl 11749
law 11863
subst 11751 10911 11285 11862 11864
+ 1 11143
= 11149 11866
= 11140 1
= 11140 2045
= 11139 1
= 11139 70
refl 11136
law 11872
subst 11871 8606 11277 11505 11873
subst 11870 11311 11164 11357 11874
refl 11137
law 11876
subst 11869 11136 11164 11875 11877
subst 11868 11194 11157 11231 11878
+ 11137 10911
refl 11880
law 11881
subst 11867 11137 11157 11879 11882
subst 11150 11749 11521 11865 11883
subst 11150 11521 11160 11748 11884
subst 11150 11160 11130 11520 11885
subst 11142 10911 17 11148 11886
subst 11135 11137 631 11138 11887
mp 11131 11132 11888
intro 11889
mp 11128 1775 11890
intro 11891
gen 11892
mp 11123 1775 11893
intro 11894
dne 11895
mp 11120 1775 11896
intro 11897
gen 11898
mp 519 11116 11899
intro 11900
dne 11901
mp 852 11110 11902
intro 11903
intro 11904
intro 11905
gen 11906
gen 11907
gen 11908
gen 11909
gen 11910
mp 862 11103 11911
intro 11912
* 959 1541
+ 118 11914
= 11915 1
* 5 118
* 1 11917
* 17 118
* 1 11919
* 118 118
* 17 11921
* 1 11922
+ 17 11919
+ 5 11924
+ 11923 11925
+ 11920 11926
+ 11918 11927
+ 64 11928
* 5 1541
+ 11930 118
* 11931 432
+ 11932 17
= 1 11933
= 11933 1
+ 11923 11924
+ 11920 11936
+ 11918 11937
+ 64 11938
+ 11939 5
* 5 17
* 17 133
* 5 11942
* 118 133
* 5 11944
* 133 133
* 118 11946
* 5 11947
+ 118 11944
+ 11948 11949
+ 11945 11950
+ 11943 11951
+ 11941 11952
+ 11953 17
= 11954 1
+ 11938 5
+ 64 11956
+ 11952 17
+ 11941 11958
+ 11941 1
= 11959 11960
= 11958 1
+ 11937 5
+ 11918 11963
+ 11951 17
+ 11943 11965
+ 11943 1
= 11966 11967
= 11965 1
+ 11936 5
+ 11920 11970
+ 11950 17
+ 11945 11972
+ 11945 1
= 11973 11974
= 11972 1
+ 11924 5
+ 11923 11977
+ 11949 17
+ 11948 11979
+ 11948 1
= 11980 11981
= 11979 1
+ 5 11919
+ 17 11984
+ 118 25
+ 17 119
= 11986 11987
all 11710
spec 34 17 1775
spec 11989 5 11990
spec 11988 11919 11991
+ 11919 5
+ 17 11993
+ 11944 17
+ 118 11995
= 11996 119
+ 11944 1
+ 1 11944
= 11998 11999
spec 15 11919 1775
spec 12000 5 12001
refl 11994
law 12003
subst 11997 11993 11984 12002 12004
+ 11949 1
+ 118 11998
= 12006 12007
+ 3439 1
= 12009 11708
all 12010
spec 23 17 1775
spec 12011 11919 12012
spec 12008 5 12013
subst 11983 11994 11985 12005 12014
subst 11983 11985 11925 11992 12015
refl 11978
law 12017
subst 11982 11977 11925 12016 12018
+ 11950 1
+ 11948 12006
= 12020 12021
* 434 434
* 133 12023
* 17 12024
+ 12025 5
+ 12026 1
+ 12025 8
= 12027 12028
all 12029
spec 23 11923 1775
spec 12030 11924 12031
spec 12022 5 12032
subst 11976 11978 11926 12019 12033
refl 11971
law 12035
subst 11975 11970 11926 12034 12036
+ 11951 1
+ 11945 12020
= 12038 12039
* 17 11151
+ 12041 5
+ 12042 1
+ 12041 8
= 12043 12044
all 12045
spec 23 11920 1775
spec 12046 11936 12047
spec 12040 5 12048
subst 11969 11971 11927 12037 12049
refl 11964
law 12051
subst 11968 11963 11927 12050 12052
+ 11952 1
+ 11943 12038
= 12054 12055
* 118 434
* 17 12057
+ 12058 5
+ 12059 1
+ 12058 8
= 12060 12061
all 12062
spec 23 11918 1775
spec 12063 11937 12064
spec 12056 5 12065
subst 11962 11964 11928 12053 12066
refl 11957
law 12068
subst 11961 11956 11928 12067 12069
+ 11953 1
+ 11941 12054
= 12071 12072
+ 11993 1
+ 11919 8
= 12074 12075
all 12076
spec 23 64 1775
spec 12077 11938 12078
spec 12073 5 12079
subst 11955 11957 11929 12070 12080
= 11933 42
= 11932 1
+ 11920 17
+ 64 12084
* 12085 2031
+ 11945 118
+ 11941 12087
* 12088 2075
= 12089 1
+ 64 11918
+ 12091 11937
+ 11941 11943
+ 12093 1
+ 11941 11967
= 12094 12095
spec 12077 11918 12078
spec 12096 11937 12097
* 64 2031
* 12084 2031
+ 12099 12100
* 11941 2075
* 12087 2075
+ 12102 12103
= 12104 1
+ 12091 12100
+ 12093 12103
= 12107 12094
= 12103 1
+ 11920 11923
+ 12110 11924
+ 11945 11948
+ 12112 1
+ 11945 11981
= 12113 12114
spec 12046 11923 12047
spec 12115 11924 12116
* 11920 2031
* 17 2031
+ 12118 12119
* 11945 2075
* 118 2075
+ 12121 12122
= 12123 1
+ 12110 12119
+ 12112 12122
= 12126 12113
= 12122 1
+ 11324 11919
* 118 51
+ 12130 11944
= 12131 11999
spec 53 17 1775
refl 12129
law 12134
subst 12132 11324 17 12133 12135
* 118 266
+ 12130 322
= 12137 12138
* 133 8
+ 1550 383
= 12140 12141
all 12142
spec 74 17 1775
spec 12143 51 12144
spec 12139 118 12145
subst 12128 12129 11924 12136 12146
refl 12125
law 12148
subst 12127 12119 11924 12147 12149
+ 1 12122
= 12123 12151
= 12121 1
* 11920 51
* 11920 118
+ 12154 12155
* 11945 51
* 11945 133
+ 12157 12158
= 12159 1
+ 11920 12155
+ 11945 12158
= 12162 11974
= 12158 1
* 11919 118
* 1 12165
* 11944 133
* 5 12167
= 12168 59
* 11944 1
* 118 383
= 12170 12171
* 1550 1
* 133 59
= 12173 12174
all 12175
spec 86 17 1775
spec 12176 118 12177
spec 12172 118 12178
refl 12166
law 12180
subst 12169 12165 11922 12179 12181
* 11945 1
* 5 12170
= 12183 12184
spec 85 11919 11790
spec 12185 118 12186
subst 12164 12166 11923 12182 12187
refl 12161
law 12189
subst 12163 12155 11923 12188 12190
+ 1 12158
= 12159 12192
spec 53 11920 1775
refl 12156
law 12195
subst 12193 12154 11920 12194 12196
subst 12160 12161 12110 12191 12197
* 11945 266
+ 12157 12183
= 12199 12200
* 12041 8
* 12041 5
* 12041 1
+ 12203 12204
= 12202 12205
all 12206
spec 74 11920 1775
spec 12207 51 12208
spec 12201 118 12209
subst 12153 12156 12110 12198 12210
refl 12120
law 12212
subst 12152 12118 12110 12211 12213
subst 12124 12125 12111 12150 12214
* 12087 1
+ 12183 322
= 12216 12217
* 12042 1
+ 12204 59
= 12219 12220
all 12221
spec 80 11920 1775
spec 12222 17 12223
spec 12218 2031 12224
subst 12109 12120 12111 12215 12225
subst 12109 12111 11937 12117 12226
refl 12106
law 12228
subst 12108 12100 11937 12227 12229
+ 1 12103
= 12104 12231
= 12102 1
* 64 51
* 64 118
+ 12234 12235
* 11941 51
* 11941 133
+ 12237 12238
= 12239 1
+ 64 12235
+ 11941 12238
= 12242 11960
* 11941 1
* 5 70
= 12244 12245
spec 85 5 11790
spec 12246 118 12247
refl 12241
law 12249
subst 12243 12235 11918 12248 12250
+ 1 12238
= 12239 12252
spec 53 64 1775
refl 12236
law 12255
subst 12253 12234 64 12254 12256
subst 12240 12241 12091 12251 12257
* 11941 266
+ 12237 12244
= 12259 12260
* 11919 8
* 11919 5
* 11919 1
+ 12263 12264
= 12262 12265
all 12266
spec 74 64 1775
spec 12267 51 12268
spec 12261 118 12269
subst 12233 12236 12091 12258 12270
refl 12101
law 12272
subst 12232 12099 12091 12271 12273
subst 12105 12106 12092 12230 12274
* 12088 1
+ 12244 12216
= 12276 12277
* 11993 1
+ 12264 59
= 12279 12280
all 12281
spec 80 64 1775
spec 12282 12084 12283
spec 12278 2031 12284
subst 12090 12101 12092 12275 12285
subst 12090 12092 11939 12098 12286
* 12085 278
* 12088 432
= 12289 12276
refl 12288
law 12291
subst 12290 278 2031 2068 12292
* 1 432
= 11932 12294
= 11931 1
+ 64 11920
+ 12297 17
+ 11941 11945
+ 12299 1
+ 11941 11974
= 12300 12301
spec 12077 11920 12078
spec 12302 17 12303
= 11931 9783
= 11930 1
* 1 11984
* 5 25
+ 11941 59
= 12308 12309
spec 73 5 11375
spec 12310 11919 12311
= 11930 59
= 1541 1
= 1541 42
= 383 11785
spec 66 118 1775
spec 12316 17 12317
refl 831
law 12319
subst 12315 749 11919 12318 12320
subst 12314 11993 11984 12002 12321
refl 834
law 12323
subst 12313 831 11984 12322 12324
subst 12306 12307 12297 12312 12325
refl 835
law 12327
subst 12305 834 12297 12326 12328
subst 12296 12298 12085 12304 12329
refl 836
law 12331
subst 12295 835 12085 12330 12332
subst 12083 12288 12086 12293 12333
subst 12083 12086 11939 12287 12334
refl 837
law 12336
subst 12082 836 11939 12335 12337
subst 11935 11940 11929 12081 12338
subst 11934 837 11929 12339 12337
+ 11923 11984
+ 11920 12341
+ 11918 12342
+ 64 12343
+ 17 12344
+ 17 11944
+ 11948 12346
+ 11945 12347
+ 11943 12348
+ 11941 12349
+ 118 12350
= 12351 1
+ 17 12343
+ 64 12353
+ 118 12349
+ 11941 12355
= 12356 11960
= 12355 1
+ 17 12342
+ 11918 12359
+ 118 12348
+ 11943 12361
= 12362 11967
= 12361 1
+ 17 12341
+ 11920 12365
+ 118 12347
+ 11945 12367
= 12368 11974
= 12367 1
+ 11923 11985
+ 118 12346
+ 11948 12372
= 12373 11981
refl 12371
law 12375
subst 12374 11985 11925 11992 12376
+ 118 11981
+ 11948 119
= 12378 12379
spec 11989 11923 11990
spec 12380 11984 12381
subst 12370 12371 11926 12377 12382
refl 12366
law 12384
subst 12369 12365 11926 12383 12385
+ 118 11974
+ 11945 119
= 12387 12388
spec 11989 11920 11990
spec 12389 12341 12390
subst 12364 12366 11927 12386 12391
refl 12360
law 12393
subst 12363 12359 11927 12392 12394
+ 118 11967
+ 11943 119
= 12396 12397
spec 11989 11918 11990
spec 12398 12342 12399
subst 12358 12360 11928 12395 12400
refl 12354
law 12402
subst 12357 12353 11928 12401 12403
+ 118 11960
+ 11941 119
= 12405 12406
spec 11989 64 11990
spec 12407 12343 12408
subst 12352 12354 11929 12404 12409
= 11915 119
= 11914 1
+ 1 6267
+ 51 12413
* 12414 11984
* 5 133
+ 5 12416
+ 51 12417
* 12418 12346
= 12419 1
+ 11918 12110
+ 64 12421
+ 11984 12422
+ 11943 12112
+ 11941 12424
+ 12346 12425
= 12426 1
+ 11923 11919
+ 11920 12428
+ 11918 12429
+ 64 12430
+ 5 12431
+ 11948 11944
+ 11945 12433
+ 11943 12434
+ 11941 12435
+ 17 12436
= 12437 1
+ 5 12430
+ 64 12439
+ 17 12435
+ 11941 12441
= 12442 11960
= 12441 1
+ 5 12429
+ 11918 12445
+ 17 12434
+ 11943 12447
= 12448 11967
= 12447 1
+ 5 12428
+ 11920 12451
+ 17 12433
+ 11945 12453
= 12454 11974
+ 17 11981
+ 11948 25
= 12456 12457
spec 2039 11923 2040
spec 12458 11919 12459
refl 12452
law 12461
subst 12455 12451 12341 12460 12462
+ 17 11974
+ 11945 25
= 12464 12465
spec 2039 11920 2040
spec 12466 12428 12467
subst 12450 12452 12342 12463 12468
refl 12446
law 12470
subst 12449 12445 12342 12469 12471
+ 17 11967
+ 11943 25
= 12473 12474
spec 2039 11918 2040
spec 12475 12429 12476
subst 12444 12446 12343 12472 12477
refl 12440
law 12479
subst 12443 12439 12343 12478 12480
+ 17 11960
+ 11941 25
= 12482 12483
spec 2039 64 2040
spec 12484 12430 12485
subst 12438 12440 12344 12481 12486
+ 11919 12422
+ 5 12488
+ 11944 12425
+ 17 12490
= 12491 25
= 12490 1
+ 11919 12421
+ 64 12494
+ 11944 12424
+ 11941 12496
= 12497 11960
= 12496 1
+ 11919 12110
+ 11918 12500
+ 11944 12112
+ 11943 12502
= 12503 11967
= 12502 1
+ 11919 11923
+ 11920 12506
+ 11944 11948
+ 11945 12508
= 12509 11974
spec 12000 11923 12001
refl 12507
law 12512
subst 12510 12506 12428 12511 12513
+ 11944 11974
+ 11945 11998
= 12515 12516
+ 11151 8
+ 11151 1
+ 5 12519
= 12518 12520
all 12521
spec 34 11919 1775
spec 12522 11920 12523
spec 12517 11923 12524
subst 12505 12507 12429 12514 12525
refl 12501
law 12527
subst 12504 12500 12429 12526 12528
+ 11944 11967
+ 11943 11998
= 12530 12531
spec 12522 11918 12523
spec 12532 12110 12533
subst 12499 12501 12430 12529 12534
refl 12495
law 12536
subst 12498 12494 12430 12535 12537
+ 11944 11960
+ 11941 11998
= 12539 12540
spec 12522 64 12523
spec 12541 12421 12542
subst 12493 12495 12431 12538 12543
refl 12489
law 12545
subst 12492 12488 12431 12544 12546
+ 12346 1
+ 17 11998
= 12548 12549
spec 11227 11919 11228
spec 12550 12422 12551
subst 12427 12489 12432 12547 12552
subst 12427 12432 12344 12487 12553
* 51 11984
* 12413 11984
+ 12555 12556
* 51 12346
* 12417 12346
+ 12558 12559
= 12560 1
+ 11984 12556
+ 12346 12559
= 12563 12548
= 12559 1
+ 11918 11923
+ 12297 12566
+ 11943 11948
+ 12299 12568
= 12569 1
+ 11920 12566
+ 64 12571
+ 11945 12568
+ 11941 12573
= 12574 11960
+ 11945 11967
+ 11943 11974
= 12576 12577
+ 12041 1
+ 5 12579
= 12044 12580
all 12581
spec 34 11920 1775
spec 12582 11918 12583
spec 12578 11923 12584
refl 12572
law 12586
subst 12575 12571 12421 12585 12587
spec 12302 12566 12303
subst 12570 12572 12422 12588 12589
* 6267 11984
+ 12307 12591
* 5 12346
* 12416 12346
+ 12593 12594
= 12595 1
+ 12297 12591
+ 12299 12594
= 12598 12300
= 12594 1
* 6267 5
* 6267 11919
+ 12601 12602
* 12416 17
* 12416 11944
+ 12604 12605
= 12606 1
+ 11918 12602
+ 11943 12605
= 12609 11967
= 12605 1
* 118 11919
* 1 12612
* 133 11944
* 5 12614
= 12615 59
= 12614 1
* 749 118
* 1540 133
= 12619 11785
refl 12618
law 12621
subst 12620 749 11919 12318 12622
= 1 12619
* 1540 1
* 133 322
= 12625 12626
all 11805
spec 86 118 1775
spec 12628 17 12629
spec 12627 118 12630
subst 12624 12618 12612 12631 12622
subst 12617 12618 12165 12623 12632
subst 12617 12165 11922 12179 12633
refl 12613
law 12635
subst 12616 12612 11922 12634 12636
* 12416 1
* 5 383
= 12638 12639
spec 85 118 11790
spec 12640 11919 12641
subst 12611 12613 11923 12637 12642
refl 12608
law 12644
subst 12610 12602 11923 12643 12645
+ 1 12605
= 12606 12647
= 12604 1
* 1 154
* 5 152
= 12651 59
spec 12316 5 12317
refl 12650
law 12654
subst 12652 154 11917 12653 12655
spec 12640 5 12641
subst 12649 12650 11918 12656 12657
refl 12603
law 12659
subst 12648 12601 11918 12658 12660
subst 12607 12608 12566 12646 12661
* 12416 25
+ 12604 12638
= 12663 12664
* 17 434
* 12666 8
* 12666 5
* 12666 1
+ 12668 12669
= 12667 12670
all 12671
spec 74 6267 1775
spec 12672 5 12673
spec 12665 11919 12674
subst 12600 12603 12566 12662 12675
refl 12597
law 12677
subst 12599 12591 12566 12676 12678
+ 1 12594
= 12595 12680
refl 12592
law 12682
subst 12681 12307 12297 12312 12683
subst 12596 12597 12567 12679 12684
* 12417 1
+ 59 12638
= 12686 12687
spec 79 6267 11401
spec 12688 11984 12689
subst 12565 12592 12567 12685 12690
subst 12565 12567 12422 12590 12691
refl 12562
law 12693
subst 12564 12556 12422 12692 12694
+ 1 12559
= 12560 12696
= 12558 1
* 51 11919
+ 543 12699
* 51 11944
+ 7131 12701
= 12702 1
+ 5 12699
+ 17 12701
= 12705 25
spec 56 11919 1775
refl 12704
law 12708
subst 12706 12699 11919 12707 12709
+ 1 12701
= 12702 12711
spec 56 5 1775
refl 12700
law 12714
subst 12712 543 5 12713 12715
subst 12703 12704 11984 12710 12716
* 51 25
+ 7131 55
= 12718 12719
* 51 8
+ 543 55
= 12721 12722
all 12723
spec 74 51 1775
spec 12724 5 12725
spec 12720 11919 12726
subst 12698 12700 11984 12717 12727
refl 12557
law 12729
subst 12697 12555 11984 12728 12730
subst 12561 12562 12423 12695 12731
* 12418 1
+ 55 12686
= 12733 12734
spec 11489 12413 11490
spec 12735 11984 12736
subst 12420 12557 12423 12732 12737
subst 12420 12423 12344 12554 12738
* 12414 831
* 12418 1541
= 12741 12733
refl 12740
law 12743
subst 12742 831 11984 12322 12744
* 1 1541
= 11914 12746
= 959 1
+ 12413 51
+ 12417 51
= 12750 1
+ 51 6267
+ 1 12752
+ 5 266
= 12754 2090
spec 34 1 1775
spec 33 51 12756
spec 12755 6267 12757
+ 6267 51
+ 1 12759
+ 12416 51
+ 5 12761
= 12762 8
+ 12416 1
+ 1 12416
= 12764 12765
spec 15 6267 1775
spec 12766 51 12767
refl 12760
law 12769
subst 12763 12759 12752 12768 12770
+ 12417 1
+ 5 12764
= 12772 12773
spec 22 6267 11270
spec 12774 51 12775
subst 12751 12760 12753 12771 12776
subst 12751 12753 12414 12758 12777
s 12413
= 1 12750
+ 12413 0
s 12781
+ 12417 0
s 12783
= 12784 199
add0 12413
law 12786
refl 12782
law 12788
subst 12785 12781 12413 12787 12789
addS 12413 0
law 12791
subst 12751 12782 12779 12790 12792
refl 12749
law 12794
subst 12780 12749 12779 12793 12795
= 959 199
= 440 1
* 2031 1
* 2075 5
= 12800 1
+ 55 322
+ 543 1550
= 12803 1
+ 1 322
+ 5 1550
= 12806 8
spec 12316 1 12317
refl 12805
law 12809
subst 12807 322 6267 12808 12810
+ 1 1550
= 12803 12812
refl 12802
law 12814
subst 12813 55 1 7781 12815
subst 12804 12805 12413 12811 12816
* 2075 1
+ 55 383
= 12818 12819
spec 11489 118 11490
spec 12820 1 12821
subst 12801 12802 12413 12817 12822
= 440 64
refl 283
law 12825
subst 12824 278 2031 2068 12826
subst 12798 12799 12413 12823 12827
refl 830
law 12829
subst 12797 283 12413 12828 12830
subst 12748 12779 12749 12796 12831
subst 12748 12749 12414 12778 12832
refl 832
law 12834
subst 12747 830 12414 12833 12835
subst 12412 12740 12415 12745 12836
subst 12412 12415 12344 12739 12837
refl 833
law 12839
subst 12411 832 12344 12838 12840
subst 11916 12345 11929 12410 12841
subst 11916 11929 837 12340 12842
gen 12843
gen 12844
gen 12845
gen 12846
mp 842 11913 12847
intro 12848
imp 300 10700
all 12850
imp 12851 89
all 12852
imp 12853 89
imp 210 12854
all 12855
spec 12855 1 1775
spec 92 1 1775
mp 92 12857 12858
intro 12859
imp 282 10700
all 12861
imp 12862 89
all 12863
imp 12864 89
imp 350 12865
imp 12855 12866
all 12867
= 7 0
imp 12869 89
all 12870
imp 12871 89
imp 12872 820
all 12873
imp 12874 89
all 12875
imp 12876 89
imp 97 12877
ind 12855
s 6119
* 12880 1
* 481 0
s 12882
= 12881 12883
imp 12884 89
all 12885
imp 12886 89
imp 12872 12887
all 12888
spec 12875 0 1775
spec 187 1 1775
imp 97 192
imp 10002 12892
= 558 17
imp 12894 89
all 12895
imp 12896 89
imp 114 6266
imp 12897 12898
all 12899
spec 131 199 1775
spec 12900 0 12901
spec 12893 1 12902
mp 12872 12903 1775
mp 97 12904 2216
mp 186 12891 12905
intro 12906
dne 12907
intro 12908
gen 12909
mp 12889 12890 12910
intro 12911
intro 12912
mp 12878 12879 12913
spec 10637 5 10638
mp 108 12915 10640
mp 350 12916 1775
mp 210 1775 12917
= 7 432
imp 12919 89
all 12920
imp 12921 89
* 10128 17
s 12923
= 10710 12924
imp 12925 89
all 12926
imp 12927 89
imp 12922 12928
all 12929
imp 12930 89
all 12931
imp 12932 89
* 776 5
= 12934 10912
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
= 119 118
imp 12941 89
all 12942
imp 12943 89
* 882 5
= 12945 10924
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 10693 12952
imp 10862 12953
imp 10126 12954
imp 1595 12955
imp 6110 10172
imp 270 12957
all 12958
* 978 5
s 10950
= 12960 12961
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 350 12968
imp 10253 12969
imp 12959 12970
imp 1591 12971
all 12972
= 59 983
imp 12974 89
all 12975
imp 12976 89
imp 760 12977
imp 270 12978
all 12979
* 1011 5
* 7284 1
s 12982
= 12981 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 350 12990
imp 771 12991
imp 12980 12992
imp 2368 12993
all 12994
all 12995
spec 792 118 1775
spec 12996 17 12997
spec 12973 17 12998
spec 12956 5 12999
mp 376 13000 1775
mp 767 13001 1775
spec 92 17 1775
mp 12944 13002 13003
mp 1033 13004 1775
= 7 435
imp 13006 89
all 13007
imp 13008 89
* 11043 17
s 13010
= 11071 13011
imp 13012 89
all 13013
imp 13014 89
imp 13009 13015
all 13016
imp 13017 89
all 13018
imp 13019 89
= 7 1051
imp 13021 89
all 13022
imp 13023 89
* 10390 1
* 10421 17
s 13026
= 13025 13027
imp 13028 89
all 13029
imp 13030 89
imp 13024 13031
all 13032
imp 13033 89
all 13034
imp 13035 89
* 133 13011
+ 13037 17
* 11043 13038
s 13039
= 11071 13040
imp 13041 89
all 13042
imp 13043 89
imp 13009 13044
all 13045
* 17 10912
+ 13047 1
spec 13034 13048 1775
* 1011 1
= 13050 5
imp 13051 89
all 13052
imp 13053 89
s 11143
* 10764 13055
* 118 13055
+ 13057 5
* 10128 13058
s 13059
= 1 13040
* 11043 1
s 13062
* 133 13063
+ 13064 1
* 11043 13065
s 13066
* 11045 13063
= 13067 13068
* 10421 1
s 13070
* 5 13071
+ 13072 1
* 10421 13073
s 13074
* 10421 5
s 13076
* 13077 13071
= 13075 13078
all 13079
spec 803 10128 1775
spec 13080 118 13081
spec 13069 5 13082
refl 13060
law 13084
subst 13061 13060 13056 13083 13085
* 11045 13011
= 11071 13087
imp 13088 89
all 13089
imp 13090 89
* 10421 434
s 13092
= 13050 13093
imp 13094 89
all 13095
imp 13096 89
* 13093 5
= 13050 13098
imp 13099 89
all 13100
imp 13101 89
imp 13097 13102
= 10995 17
imp 13104 89
all 13105
imp 13106 89
= 10995 69
imp 13108 89
all 13109
imp 13110 89
imp 13107 13111
all 13112
* 199 631
s 13114
spec 695 13115 1775
spec 13113 10764 13116
spec 13103 13055 13117
= 13025 13093
imp 13119 89
all 13120
imp 13121 89
imp 5814 13122
spec 13123 1 1775
spec 216 1 1775
spec 215 133 13125
spec 698 1 1775
spec 697 133 13127
mp 13009 13128 1775
mp 9538 13126 13129
mp 2331 13130 1775
mp 1549 13124 13131
mp 11075 13118 13132
mp 13091 1775 13133
intro 13134
* 10421 118
s 13136
* 13093 13137
= 13025 13138
imp 13139 89
all 13140
imp 13141 89
subst 5573 1 133 1775 5575
* 1051 983
s 13144
* 13145 1
= 13146 5
imp 13147 89
all 13148
imp 13149 89
* 13055 10764
= 1 13087
* 11045 1
* 1 11045
= 13153 13154
spec 66 10764 1775
spec 13155 13055 13156
refl 13056
law 13158
subst 13152 13056 13151 13157 13159
* 7250 1
= 13161 13011
imp 13162 89
all 13163
imp 13164 89
= 13146 13137
imp 13166 89
all 13167
imp 13168 89
* 13137 5
= 13146 13170
imp 13171 89
all 13172
imp 13173 89
imp 13169 13174
* 1208 1016
s 13176
* 13177 1
= 13178 17
imp 13179 89
all 13180
imp 13181 89
= 13178 69
imp 13183 89
all 13184
imp 13185 89
imp 13182 13186
all 13187
spec 695 7198 1775
spec 13188 13055 13189
spec 13175 10764 13190
* 7198 17
= 13192 13055
spec 13163 17 1775
mp 13193 13194 1775
intro 13195
mp 13165 13191 13196
subst 13150 13151 13056 13160 13197
subst 13142 133 1 13143 13198
mp 13091 1775 13199
intro 13200
mp 2331 13135 13201
intro 13202
dne 13203
subst 13054 13056 13060 13086 13204
intro 13205
gen 13206
mp 13046 13049 13207
intro 13208
mp 13036 1775 13209
intro 13210
gen 13211
mp 12937 1775 13212
intro 13213
dne 13214
mp 13020 1775 13215
intro 13216
gen 13217
mp 12940 13005 13218
intro 13219
dne 13220
mp 12933 1775 13221
intro 13222
gen 13223
mp 12853 12918 13224
intro 13225
dne 13226
intro 13227
intro 13228
gen 13229
mp 12868 12914 13230
mp 12856 12860 13231
intro 13232
intro 13233
gen 13234
gen 13235
mp 829 12849 13236
intro 13237
s 154
* 17 13239
+ 13240 5
* 118 13241
s 13242
= 13243 1
* 17 17
* 5 13245
* 1 13246
* 1 17
+ 13248 11941
+ 13247 13249
+ 51 13250
s 749
* 13252 13239
= 1 13253
= 13253 1
+ 51 11941
+ 51 13248
* 13256 13257
+ 51 11919
+ 51 11917
* 13259 13260
= 13261 1
+ 13247 11941
+ 13257 13263
* 5 11922
+ 13265 11919
+ 13260 13266
= 13267 1
+ 13248 13263
+ 51 13269
+ 11917 13266
+ 51 13271
= 13272 266
+ 13265 1
+ 11917 13274
+ 11917 1
+ 13265 13276
= 13275 13277
+ 11942 8
+ 11942 1
+ 5 13280
= 13279 13281
all 13282
spec 34 13248 1775
spec 13283 13247 13284
spec 13278 11941 13285
refl 13270
law 13287
subst 13273 13269 13250 13286 13288
+ 13260 1
+ 51 13276
= 13290 13291
spec 2092 13248 2093
spec 13292 13263 13293
subst 13268 13270 13251 13289 13294
* 51 13257
* 11941 13257
+ 13296 13297
* 51 13260
* 11919 13260
+ 13299 13300
= 13301 1
+ 13257 13297
+ 13260 13300
= 13304 13290
= 13300 1
+ 11941 13247
+ 11919 1
+ 1 11919
= 13308 13309
spec 15 11941 1775
spec 13310 13247 13311
* 11941 13248
+ 12237 13313
* 11919 51
* 11919 11917
+ 13315 13316
= 13317 1
+ 11941 13313
+ 11919 13316
= 13320 13308
= 13316 1
* 1 13245
* 5 13323
* 5 11921
* 17 13325
= 13326 1
* 64 13245
spec 12246 13245 12247
* 59 13245
* 69 11921
* 1 11921
= 13331 13332
= 70 13248
spec 66 5 1775
spec 13334 1 13335
refl 13330
law 13337
subst 13333 59 64 13336 13338
= 1 13331
* 154 1
* 118 59
= 13341 13342
all 13343
spec 86 5 1775
spec 13344 1 13345
spec 84 13245 13346
subst 13340 13330 13324 13347 13338
subst 13327 13330 13328 13339 13348
subst 13327 13328 13247 13329 13349
* 17 13248
* 5 13351
* 118 11917
* 17 13353
= 13354 70
= 13353 1
* 13248 17
* 11917 1
* 5 322
= 13358 13359
spec 85 17 11790
spec 13360 17 13361
* 70 17
* 154 118
= 13364 6267
= 322 6267
spec 66 17 1775
spec 13366 1 13367
refl 13363
law 13369
subst 13365 70 13248 13368 13370
= 1 13364
spec 12176 1 12177
spec 13343 17 13373
subst 13372 13363 13351 13374 13370
subst 13356 13363 13357 13371 13375
subst 13356 13357 13323 13362 13376
refl 13352
law 13378
subst 13355 13351 13323 13377 13379
* 17 322
= 12264 13381
spec 13344 17 13345
spec 13382 13248 13383
subst 13322 13352 13324 13380 13384
subst 13322 13324 13247 13350 13385
refl 13319
law 13387
subst 13321 13313 13247 13386 13388
+ 1 13316
= 13317 13390
spec 53 11941 1775
refl 13314
law 13393
subst 13391 12237 11941 13392 13394
subst 13318 13319 13307 13389 13395
* 11919 266
+ 13315 12264
= 13397 13398
* 11944 8
* 11944 5
+ 13401 12170
= 13400 13402
all 13403
spec 74 11941 1775
spec 13404 51 13405
spec 13399 13248 13406
subst 13306 13314 13307 13396 13407
subst 13306 13307 13263 13312 13408
refl 13303
law 13410
subst 13305 13297 13263 13409 13411
+ 1 13300
= 13301 13413
= 13299 1
* 51 51
* 51 13248
+ 13416 13417
* 51 11917
+ 13416 13419
= 13420 1
+ 51 13417
+ 51 13419
= 13423 266
spec 56 13248 1775
refl 13422
law 13426
subst 13424 13417 13248 13425 13427
+ 1 13419
= 13420 13429
spec 56 51 1775
refl 13418
law 13432
subst 13430 13416 51 13431 13433
subst 13421 13422 13257 13428 13434
* 51 266
+ 13416 55
= 13436 13437
spec 12724 51 12725
spec 13438 13248 13439
subst 13415 13418 13257 13435 13440
refl 13298
law 13442
subst 13414 13296 13257 13441 13443
subst 13302 13303 13264 13412 13444
* 13259 1
+ 55 12264
= 13446 13447
spec 11489 11941 11490
spec 13448 13257 13449
subst 13262 13298 13264 13445 13450
subst 13262 13264 13251 13295 13451
* 13256 794
* 13259 13239
= 13454 13446
= 13239 1
+ 13248 51
+ 1 11917
= 13276 13458
spec 15 13248 1775
spec 13459 51 13460
s 13248
+ 11917 51
= 1 13463
= 13463 1
+ 13248 0
s 13466
+ 11917 0
s 13468
= 13469 199
add0 13248
law 13471
refl 13467
law 13473
subst 13470 13466 13248 13472 13474
addS 13248 0
law 13476
subst 13465 13467 13462 13475 13477
refl 13457
law 13479
subst 13464 13457 13462 13478 13480
= 13239 199
refl 794
law 13483
subst 13482 70 13248 13368 13484
subst 13456 13462 13457 13481 13485
subst 13456 13457 13257 13461 13486
refl 13453
law 13488
subst 13455 794 13257 13487 13489
* 1 13239
= 13253 13491
= 13252 1
+ 11941 51
spec 13310 51 13311
s 11941
+ 11919 51
= 1 13497
= 13497 1
+ 11941 0
s 13500
+ 11919 0
s 13502
= 13503 199
add0 11941
law 13505
refl 13501
law 13507
subst 13504 13500 11941 13506 13508
addS 11941 0
law 13510
subst 13499 13501 13496 13509 13511
refl 13494
law 13513
subst 13498 13494 13496 13512 13514
= 13252 199
spec 13366 5 13367
refl 799
law 13518
subst 13516 69 11941 13517 13519
subst 13493 13496 13494 13515 13520
subst 13493 13494 13256 13495 13521
refl 800
law 13523
subst 13492 799 13256 13522 13524
subst 13255 13453 13258 13490 13525
subst 13255 13258 13251 13452 13526
subst 13254 800 13251 13527 13524
+ 13250 51
+ 11917 11919
+ 13265 13530
+ 13531 51
= 13532 1
+ 51 13249
+ 13247 13534
+ 13265 266
+ 51 13274
= 13536 13537
* 17 11947
+ 13539 8
+ 13539 1
+ 5 13541
= 13540 13542
all 13543
spec 34 13247 1775
spec 13544 51 13545
spec 13538 13249 13546
+ 13249 51
+ 13247 13548
+ 13530 51
+ 13265 13550
= 13551 13274
= 13550 1
+ 13248 13256
+ 11917 266
= 13555 13291
spec 13283 51 13284
spec 13556 11941 13557
+ 13248 13494
+ 11917 13497
= 13560 13276
refl 13559
law 13562
subst 13561 13494 13256 13495 13563
+ 13530 1
+ 11917 13308
= 13565 13566
+ 11942 5
+ 13568 1
= 13569 13279
all 13570
spec 23 13248 1775
spec 13571 11941 13572
spec 13567 51 13573
subst 13553 13559 13554 13564 13574
subst 13553 13554 13534 13558 13575
refl 13549
law 13577
subst 13552 13548 13534 13576 13578
+ 13531 1
+ 13265 13565
= 13580 13581
+ 13539 5
+ 13583 1
= 13584 13540
all 13585
spec 23 13247 1775
spec 13586 13249 13587
spec 13582 51 13588
subst 13533 13549 13535 13579 13589
subst 13533 13535 13251 13547 13590
s 13250
= 1 13532
+ 13250 0
s 13594
+ 13531 0
s 13596
= 13597 199
add0 13250
law 13599
refl 13595
law 13601
subst 13598 13594 13250 13600 13602
addS 13250 0
law 13604
subst 13533 13595 13592 13603 13605
refl 13529
law 13607
subst 13593 13529 13592 13606 13608
= 13243 199
= 13242 1
* 1 11941
+ 13612 5
+ 1 13613
* 17 13614
* 5 11919
+ 13616 17
+ 5 13617
* 118 13618
= 13619 1
* 17 13613
+ 70 13621
* 118 13617
+ 154 13623
= 13624 1
+ 13248 13621
+ 11917 13623
= 13627 13276
= 13623 1
* 17 13612
+ 13630 69
* 118 13616
+ 13632 749
= 13633 1
+ 13247 69
+ 13265 749
= 13636 13274
refl 13635
law 13638
subst 13637 69 11941 13517 13639
+ 1 749
= 13633 13641
= 13632 1
* 17 11941
* 1 13644
* 5 12612
= 13646 59
= 12612 1
* 11941 17
spec 13382 17 13383
* 69 17
= 12618 6267
refl 13651
law 13653
subst 13652 69 11941 13517 13654
= 1 12618
* 749 1
* 118 70
= 13657 13658
spec 12176 5 12177
spec 13659 17 13660
subst 13656 13651 13644 13661 13654
subst 13648 13651 13649 13655 13662
subst 13648 13649 13246 13650 13663
refl 13645
law 13665
subst 13647 13644 13246 13664 13666
* 13248 11941
spec 13360 11941 13361
* 70 11941
* 154 11919
= 13671 11920
refl 13670
law 13673
subst 13672 70 13248 13368 13674
= 1 13671
spec 13343 11941 13373
subst 13676 13670 13630 13677 13674
subst 13643 13670 13668 13675 13678
subst 13643 13668 13645 13669 13679
subst 13643 13645 13247 13667 13680
refl 13631
law 13682
subst 13642 13630 13247 13681 13683
subst 13634 13635 13263 13640 13684
+ 13616 1
* 118 13686
+ 13632 322
= 13687 13688
spec 12143 13612 12144
spec 13689 5 13690
subst 13629 13631 13263 13685 13691
refl 13626
law 13693
subst 13628 13621 13263 13692 13694
+ 1 13623
= 13624 13696
refl 13622
law 13698
subst 13697 70 13248 13368 13699
subst 13625 13626 13269 13695 13700
spec 12143 1 12144
spec 11337 13613 13702
subst 13620 13622 13269 13701 13703
subst 13620 13269 13250 13286 13704
= 13242 322
= 13241 1
+ 13613 1
+ 13617 5
= 13709 1
+ 13612 13
+ 13616 8
+ 5 13686
= 13712 13713
* 17 11944
+ 13715 8
+ 13715 1
+ 5 13717
= 13716 13718
all 13719
spec 34 13612 1775
spec 13720 1 13721
spec 13714 5 13722
+ 13612 8
+ 13616 18
= 13725 13686
refl 13724
law 13727
subst 13726 8 13 11510 13728
+ 13617 1
+ 13616 25
= 13730 13731
+ 13715 5
+ 13733 1
= 13734 13716
all 13735
spec 23 13612 1775
spec 13736 5 13737
spec 13732 1 13738
subst 13710 13724 13711 13729 13739
subst 13710 13711 13614 13723 13740
= 13241 13
= 13240 1
* 5 13257
* 17 13260
= 13745 1
+ 5 13612
spec 10671 13612 10672
* 5 13248
+ 11321 13749
* 17 11917
+ 11324 13751
= 13752 1
+ 5 13749
+ 17 13751
= 13755 25
= 13751 1
* 64 17
spec 12246 17 12247
* 59 17
* 69 118
= 13761 6267
refl 13760
law 13763
subst 13762 59 64 13336 13764
= 1 13761
spec 84 17 13346
subst 13766 13760 13749 13767 13764
subst 13757 13760 13758 13765 13768
subst 13757 13758 13612 13759 13769
refl 13754
law 13771
subst 13756 13749 13612 13770 13772
+ 1 13751
= 13752 13774
refl 13750
law 13776
subst 13775 11321 5 11347 13777
subst 13753 13754 13747 13773 13778
spec 11354 13248 11355
subst 13746 13750 13747 13779 13780
subst 13746 13747 13613 13748 13781
= 13240 70
refl 795
law 13784
subst 13783 794 13257 13487 13785
subst 13743 13744 13613 13782 13786
refl 796
law 13788
subst 13742 795 13613 13787 13789
subst 13707 13708 13614 13741 13790
refl 797
law 13792
subst 13706 796 13614 13791 13793
subst 13611 13615 13250 13705 13794
refl 798
law 13796
subst 13610 797 13250 13795 13797
subst 13244 13592 13529 13609 13798
subst 13244 13529 13251 13591 13799
subst 13244 13251 800 13528 13800
gen 13801
gen 13802
gen 13803
mp 804 13238 13804
intro 13805
* 8447 5
* 7198 1
s 13808
= 13807 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
= 58 434
imp 13817 89
all 13818
spec 10125 199 1775
spec 276 1 1775
mp 276 13820 13821
= 119 133
imp 13823 89
all 13824
imp 13825 89
imp 929 192
imp 382 13827
spec 12900 17 12901
spec 13828 118 13829
+ 199 5
= 13831 17
spec 298 5 1775
+ 6 17
= 13834 1
+ 51 13
+ 174 5
= 1 13837
= 13837 1
+ 51 17
+ 13840 5
= 13841 1
+ 51 18
= 13843 266
refl 2090
law 13845
subst 13844 8 13 11510 13846
+ 13840 1
= 13848 2034
spec 2092 5 2093
spec 13849 1 13850
subst 13842 2090 13836 13847 13851
= 13837 13
= 174 1
spec 10671 51 10672
+ 17 51
= 1 13856
= 13856 1
s 2895
= 13859 199
add0 5
law 13861
refl 7767
law 13863
subst 13860 2906 5 13862 13864
addS 5 0
law 13866
subst 13858 7767 6 13865 13867
refl 7763
law 13869
subst 13857 7763 6 13868 13870
subst 13854 7763 2088 13855 13871
refl 7
law 13873
subst 13853 6 2088 13872 13874
subst 13839 2089 13836 13852 13875
subst 13838 7 13836 13876 13874
+ 266 5
spec 2092 1 2093
spec 2091 5 13879
= 13834 42
refl 13831
law 13882
subst 13881 199 266 7788 13883
subst 13835 13878 13836 13880 13884
subst 13835 13836 7 13877 13885
subst 13835 7 17 1775 13886
mp 13832 13833 13887
intro 13888
mp 300 13830 13889
mp 13826 13890 1775
mp 10693 13822 13891
* 8462 5
s 13161
= 13893 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
* 8447 1
* 8446 8446
* 8446 13903
s 13904
= 13902 13905
imp 13906 89
all 13907
= 266 8446
imp 13909 89
all 13910
imp 13911 89
spec 747 772 1775
= 266 440
imp 13914 89
all 13915
imp 13916 89
imp 270 13917
imp 6058 13918
spec 683 174 1775
spec 13919 434 13920
mp 6054 13921 10889
mp 1591 13922 1775
mp 13912 13913 13923
* 8499 5
s 13146
= 13925 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
* 432 8461
* 6991 13934
+ 13935 5
* 8462 13936
= 13937 13894
imp 13938 89
all 13939
imp 13940 89
* 278 8446
* 1066 13942
+ 13943 1
spec 13931 13944 1775
* 8447 13944
* 7198 13943
s 13947
= 13946 13948
spec 13939 13943 1775
= 13937 1
* 8447 13943
+ 13952 13902
* 8462 13935
+ 13954 13893
= 13955 1
+ 13952 13905
* 8461 8461
* 8461 13958
s 13959
+ 13954 13960
= 13961 1
* 881 13943
s 13963
+ 13952 13964
* 8965 13935
s 13966
+ 13954 13967
= 13968 1
+ 8447 881
* 13970 13943
s 13971
+ 8462 8965
* 13973 13935
s 13974
* 1 13935
s 13976
= 13975 13977
= 1 7250
= 7250 1
+ 278 174
* 13981 631
s 13982
+ 432 278
* 13984 887
s 13985
= 13986 1
+ 8446 881
s 13988
= 1 13973
+ 8462 1
+ 8461 1
s 13992
= 13991 13993
spec 11 8446 1775
spec 13994 881 13995
refl 13970
law 13997
subst 13990 13970 13989 13996 13998
= 13986 199
* 13984 1
+ 443 283
= 14001 14002
+ 435 5
* 14004 1
* 435 1
+ 14006 59
= 14005 14007
all 14008
spec 80 278 1775
spec 14009 174 14010
spec 14003 631 14011
refl 13983
law 14013
subst 14000 13982 13988 14012 14014
subst 13987 13989 13970 13999 14015
* 1 887
s 14017
= 7250 14018
+ 278 17
s 14020
= 1 13984
addS 278 17
law 14023
refl 13981
law 14025
subst 14022 13981 14021 14024 14026
= 435 199
+ 432 118
= 1 14029
refl 14020
law 14031
subst 14030 14020 133 1775 14032
refl 432
law 14034
subst 14028 133 14020 14033 14035
subst 3359 14021 13981 14027 14036
refl 7198
law 14038
subst 14019 432 13981 14037 14039
subst 13980 13983 13970 14016 14040
subst 13979 7198 13970 14041 14039
refl 13972
law 14043
subst 13978 13970 7198 14042 14044
+ 13952 13963
s 14046
+ 13954 13966
s 14048
= 14049 199
= 1 13974
* 13973 1
* 8462 1
* 8965 1
+ 14053 14054
= 14052 14055
+ 8499 5
* 14057 1
* 8499 1
+ 14059 59
= 14058 14060
all 14061
spec 80 8447 1775
spec 14062 881 14063
spec 14056 13943 14064
refl 13971
law 14066
subst 14051 13971 14046 14065 14067
refl 14047
law 14069
subst 14050 14046 13971 14068 14070
addS 13952 13963
law 14072
subst 13969 14047 13972 14071 14073
subst 13969 13972 13948 14045 14074
+ 13954 199
= 13961 14076
= 1 13966
= 13966 1
* 174 1066
* 631 13942
* 14080 14081
* 887 13934
* 1 14083
= 14084 13959
* 278 6991
= 1 14086
= 14086 1
* 278 6131
* 278 17
* 432 14090
= 14091 443
refl 14089
law 14093
subst 14092 6131 631 1775 14094
+ 13616 11917
+ 11941 14096
+ 5 14097
= 1 14091
= 14091 1
+ 5 11941
* 2031 14101
* 2075 11924
= 14103 1
+ 14101 14096
+ 11924 1
+ 17 13308
= 14106 14107
spec 11227 11941 11228
spec 14108 14096 14109
* 51 14101
* 118 14101
+ 14111 14112
* 51 11924
* 133 11924
+ 14114 14115
= 14116 1
+ 14101 14112
+ 11924 14115
= 14119 14106
= 14115 1
+ 11917 13616
+ 1 11942
= 13280 14123
spec 15 11917 1775
spec 14124 13616 14125
* 118 11941
+ 154 14127
* 133 11919
+ 152 14129
= 14130 1
+ 11917 14127
+ 11942 14129
= 14133 13280
= 14129 1
* 5 749
* 17 1540
= 14137 70
refl 14136
law 14139
subst 14138 749 11919 12318 14140
* 11917 17
* 11942 1
* 17 383
= 14143 14144
spec 13344 118 13345
spec 14145 17 14146
* 154 17
* 152 118
= 14149 6267
refl 14148
law 14151
subst 14150 154 11917 12653 14152
= 1 14149
* 152 1
* 133 70
= 14155 14156
spec 12628 5 12629
spec 14157 17 14158
subst 14154 14148 14127 14159 14152
subst 14135 14148 14142 14153 14160
subst 14135 14142 14136 14147 14161
subst 14135 14136 13616 14141 14162
refl 14132
law 14164
subst 14134 14127 13616 14163 14165
+ 1 14129
= 14130 14167
refl 14128
law 14169
subst 14168 154 11917 12653 14170
subst 14131 14132 14122 14166 14171
* 133 25
+ 152 383
= 14173 14174
* 434 8
+ 5815 2317
= 14176 14177
all 14178
spec 74 118 1775
spec 14179 5 14180
spec 14175 11941 14181
subst 14121 14128 14122 14172 14182
subst 14121 14122 14096 14126 14183
refl 14118
law 14185
subst 14120 14112 14096 14184 14186
+ 1 14115
= 14116 14188
= 14114 1
* 51 11941
+ 543 14191
+ 7131 12699
= 14193 1
+ 5 14191
+ 17 12699
= 14196 25
spec 56 11941 1775
refl 14195
law 14199
subst 14197 14191 11941 14198 14200
+ 1 12699
= 14193 14202
refl 14192
law 14204
subst 14203 543 5 12713 14205
subst 14194 14195 14101 14201 14206
spec 12720 11941 12726
subst 14190 14192 14101 14207 14208
refl 14113
law 14210
subst 14189 14111 14101 14209 14211
subst 14117 14118 14105 14187 14212
spec 12820 14101 12821
subst 14104 14113 14105 14213 14214
subst 14104 14105 14098 14110 14215
* 2031 6131
* 2075 14090
= 14218 12818
= 14090 1
* 13840 5
* 2031 17
= 14222 1
+ 543 69
+ 7131 749
= 14225 1
+ 5 69
+ 17 749
= 14228 25
refl 14227
law 14230
subst 14229 69 11941 13517 14231
= 14225 13641
refl 14224
law 14234
subst 14233 543 5 12713 14235
subst 14226 14227 14101 14232 14236
= 12799 12802
spec 11489 17 11490
spec 14238 5 14239
subst 14223 14224 14101 14237 14240
= 14090 13248
= 278 1
spec 9784 51 9785
= 1 2044
= 2044 1
= 2053 199
add0 17
law 14248
refl 13859
law 14250
subst 14247 2895 17 14249 14251
addS 17 0
law 14253
subst 14246 13859 174 14252 14254
refl 13856
law 14256
subst 14245 13856 174 14255 14257
subst 14243 13856 13840 14244 14258
refl 6131
law 14260
subst 14242 174 13840 14259 14261
subst 14220 14221 14101 14241 14262
refl 14217
law 14264
subst 14219 6131 14101 14263 14265
* 1 14090
= 14091 14267
subst 14268 278 2031 2068 14094
subst 14100 14217 14102 14266 14269
subst 14100 14102 14098 14216 14270
subst 14099 14089 14098 14271 14094
+ 5 11917
* 13840 14273
+ 17 11942
* 2031 14275
= 14276 1
+ 11941 13616
+ 14273 14278
+ 11919 13715
+ 14275 14280
= 14281 1
+ 11917 14278
+ 5 14283
+ 11942 14280
+ 17 14285
= 14286 25
= 14285 1
+ 11941 14122
+ 11942 13715
+ 11919 14290
= 14291 13308
refl 14289
law 14293
subst 14292 14122 14096 14126 14294
+ 11942 13308
+ 11919 13280
= 14296 14297
+ 12057 8
+ 12057 1
+ 5 14300
= 14299 14301
all 14302
spec 34 11917 1775
spec 14303 11941 14304
spec 14298 13616 14305
subst 14288 14289 14097 14295 14306
refl 14284
law 14308
subst 14287 14283 14097 14307 14309
+ 14275 1
+ 17 13280
= 14311 14312
spec 11227 11917 11228
spec 14313 14278 14314
subst 14282 14284 14098 14310 14315
* 51 14273
* 17 14273
+ 14317 14318
* 51 14275
* 118 14275
+ 14320 14321
= 14322 1
+ 14273 14318
+ 14275 14321
= 14325 14311
= 14321 1
+ 69 13751
* 118 11942
+ 749 14329
= 14330 1
+ 11941 13751
+ 11919 14329
= 14333 13308
= 14329 1
* 11941 118
spec 13382 118 13383
* 749 133
= 14338 11785
refl 13761
law 14340
subst 14339 69 11941 13517 14341
= 1 14338
spec 13659 118 13660
subst 14343 13761 13751 14344 14341
subst 14335 13761 14336 14342 14345
subst 14335 14336 13616 14337 14346
refl 14332
law 14348
subst 14334 13751 13616 14347 14349
+ 1 14329
= 14330 14351
refl 14328
law 14353
subst 14352 69 11941 13517 14354
subst 14331 14332 14278 14350 14355
* 118 25
+ 749 322
= 14357 14358
spec 12143 5 12144
spec 14359 11917 14360
subst 14327 14328 14278 14356 14361
refl 14324
law 14363
subst 14326 14318 14278 14362 14364
+ 1 14321
= 14322 14366
= 14320 1
+ 543 13419
* 51 11942
+ 7131 14370
= 14371 1
+ 5 13419
+ 17 14370
= 14374 25
spec 56 11917 1775
refl 14373
law 14377
subst 14375 13419 11917 14376 14378
+ 1 14370
= 14371 14380
refl 14369
law 14382
subst 14381 543 5 12713 14383
subst 14372 14373 14273 14379 14384
spec 12720 11917 12726
subst 14368 14369 14273 14385 14386
refl 14319
law 14388
subst 14367 14317 14273 14387 14389
subst 14323 14324 14279 14365 14390
spec 14238 14273 14239
subst 14277 14319 14279 14391 14392
subst 14277 14279 14098 14316 14393
* 13840 1066
* 2031 6991
= 14396 12799
= 6991 1
* 2031 5
* 2075 17
= 14400 1
+ 543 154
+ 7131 152
= 14403 1
+ 5 154
+ 17 152
= 14406 25
refl 14405
law 14408
subst 14407 154 11917 12653 14409
+ 1 152
= 14403 14411
refl 14402
law 14413
subst 14412 543 5 12713 14414
subst 14404 14405 14273 14410 14415
spec 12820 5 12821
subst 14401 14402 14273 14416 14417
= 6991 13248
refl 1066
law 14420
subst 14419 278 2031 2068 14421
subst 14398 14399 14273 14418 14422
refl 14395
law 14424
subst 14397 1066 14273 14423 14425
* 1 6991
= 14086 14427
refl 14080
law 14429
subst 14428 174 13840 14259 14430
subst 14088 14395 14274 14426 14431
subst 14088 14274 14098 14394 14432
subst 14088 14098 14089 14272 14433
subst 14088 14089 8446 14095 14434
subst 14087 14080 8446 14435 14430
* 8461 1
= 14437 13959
= 1 14083
= 14083 1
* 631 278
* 14441 8446
* 887 432
* 14443 8461
* 1 8461
= 14444 14445
= 2374 14017
spec 66 631 1775
spec 14447 278 14448
refl 14442
law 14450
subst 14446 14441 8446 14449 14451
= 1 14444
* 14443 1
* 887 443
= 14454 14455
* 5878 1
* 983 59
= 14457 14458
all 14459
spec 86 631 1775
spec 14460 278 14461
spec 14456 8446 14462
subst 14453 14442 14081 14463 14451
subst 14440 14442 13903 14452 14464
refl 14081
law 14466
subst 14439 14081 13903 14465 14467
refl 13904
law 14469
subst 14438 13903 14081 14468 14470
subst 14085 8446 14080 14436 14471
* 6991 1
* 8965 14473
* 14086 2374
= 14474 14475
* 9329 59
* 440 4980
= 14477 14478
all 14479
* 435 17
* 14481 59
* 1314 70
= 14482 14483
all 14484
all 14485
spec 755 174 1775
spec 14486 631 14487
spec 14480 1066 14488
spec 14476 13942 14489
subst 14079 14082 13904 14472 14490
refl 13963
law 14492
subst 14078 13963 13904 14491 14493
refl 13957
law 14495
subst 14077 13904 13963 14494 14496
subst 13962 13965 13948 14075 14497
+ 13954 1
= 13955 14499
refl 13953
law 14501
subst 14500 13902 13905 1775 14502
subst 13956 13957 13948 14498 14503
+ 13935 1
* 8462 14505
+ 13954 14053
= 14506 14507
* 8499 8
+ 13925 14059
= 14509 14510
all 14511
spec 74 8447 1775
spec 14512 13943 14513
spec 14508 1 14514
subst 13951 13953 13948 14504 14515
mp 13949 13950 14516
intro 14517
mp 13941 13945 14518
intro 14519
mp 13933 1775 14520
intro 14521
gen 14522
mp 13908 13924 14523
intro 14524
dne 14525
mp 13901 1775 14526
intro 14527
gen 14528
mp 13819 13892 14529
intro 14530
dne 14531
mp 13816 1775 14532
intro 14533
gen 14534
mp 349 1775 14535
intro 14536
dne 14537
intro 14538
intro 14539
intro 14540
intro 14541
gen 14542
gen 14543
gen 14544
gen 14545
mp 793 13806 14546
intro 14547
* 1540 69
= 14549 1
* 118 83
* 118 69
* 133 14552
= 14553 1
* 118 12245
* 152 154
= 1 14556
spec 14157 70 14158
refl 751
law 14559
subst 14557 751 14555 14558 14560
= 14553 383
= 14552 1
* 17 154
= 1 14564
= 14564 1
= 14564 70
refl 12245
law 14568
subst 14567 70 13248 13368 14569
subst 14566 13749 13612 13770 14570
subst 14565 12245 13612 14571 14569
* 17 64
= 14127 1
* 1 69
= 14136 59
refl 14575
law 14577
subst 14576 69 11941 13517 14578
* 13248 5
spec 13360 5 13361
* 70 5
= 14148 13248
refl 14582
law 14584
subst 14583 70 13248 13368 14585
= 1 14148
spec 13343 5 13373
subst 14587 14582 14573 14588 14585
subst 14574 14582 14580 14586 14589
subst 14574 14580 14575 14581 14590
subst 14574 14575 13612 14579 14591
= 14552 322
refl 83
law 14594
subst 14593 59 64 13336 14595
subst 14563 14573 13612 14592 14596
subst 14563 13612 12245 14572 14597
refl 14551
law 14599
subst 14562 83 12245 14598 14600
subst 14554 14555 751 14561 14601
spec 12627 59 12630
subst 14550 14551 751 14602 14603
gen 14604
gen 14605
gen 14606
gen 14607
mp 756 14548 14608
intro 14609
spec 271 1 1775
mp 270 14611 1775
* 17 13245
s 14613
= 6134 14614
imp 14615 89
all 14616
imp 14617 89
s 59
* 6 14619
= 14620 742
spec 14616 14619 1775
s 64
* 199 14623
* 1 1
* 1 14625
s 14626
= 14624 14627
subst 341 5 199 1775 2923
* 6 5
s 14630
* 9188 14631
= 14632 1
+ 14625 14626
+ 14625 14634
+ 14625 14635
+ 1 14636
+ 1 14637
+ 1 14638
+ 51 14639
+ 51 14640
* 199 199
* 199 14642
s 14643
* 6 6
* 6 14645
s 14646
= 1 14647
= 14647 1
+ 14640 51
+ 740 741
+ 740 14651
+ 740 14652
+ 5 14653
+ 5 14654
+ 5 14655
+ 51 14656
+ 14657 51
= 14658 1
+ 14639 51
+ 51 14660
+ 14656 51
+ 51 14662
= 14663 266
= 14662 1
+ 51 14638
+ 1 14666
spec 12755 14638 12757
+ 14638 51
+ 1 14669
+ 14655 51
+ 5 14671
= 14672 8
= 14671 1
+ 51 14637
+ 1 14675
spec 12755 14637 12757
+ 14637 51
+ 1 14678
+ 14654 51
+ 5 14680
= 14681 8
= 14680 1
+ 51 14636
+ 1 14684
spec 12755 14636 12757
+ 14636 51
+ 1 14687
+ 14653 51
+ 5 14689
= 14690 8
= 14689 1
+ 51 14635
+ 14625 14693
+ 740 266
+ 740 1
+ 51 14696
= 14695 14697
+ 13245 8
+ 13245 1
+ 5 14700
= 14699 14701
all 14702
spec 34 14625 1775
spec 14703 51 14704
spec 14698 14635 14705
+ 14635 51
+ 14625 14707
+ 14652 51
+ 740 14709
= 14710 14696
= 14709 1
+ 51 14634
+ 14625 14713
spec 14698 14634 14705
+ 14634 51
+ 14625 14716
+ 14651 51
+ 740 14718
= 14719 14696
= 14718 1
+ 51 14626
+ 14625 14722
spec 14698 14626 14705
+ 14626 51
+ 14625 14725
+ 741 51
+ 740 14727
= 14728 14696
+ 741 1
+ 1 741
= 14730 14731
spec 15 14626 1775
spec 14732 51 14733
refl 14726
law 14735
subst 14729 14725 14722 14734 14736
+ 14651 1
+ 740 14730
= 14738 14739
+ 13245 5
+ 14741 1
= 14742 14699
all 14743
spec 23 14625 1775
spec 14744 14626 14745
spec 14740 51 14746
subst 14721 14726 14723 14737 14747
subst 14721 14723 14713 14724 14748
refl 14717
law 14750
subst 14720 14716 14713 14749 14751
+ 14652 1
+ 740 14738
= 14753 14754
spec 14744 14634 14745
spec 14755 51 14756
subst 14712 14717 14714 14752 14757
subst 14712 14714 14693 14715 14758
refl 14708
law 14760
subst 14711 14707 14693 14759 14761
+ 14653 1
+ 740 14753
= 14763 14764
spec 14744 14635 14745
spec 14765 51 14766
subst 14692 14708 14694 14762 14767
subst 14692 14694 14684 14706 14768
refl 14688
law 14770
subst 14691 14687 14684 14769 14771
+ 14654 1
+ 5 14763
= 14773 14774
spec 22 14636 11270
spec 14775 51 14776
subst 14683 14688 14685 14772 14777
subst 14683 14685 14675 14686 14778
refl 14679
law 14780
subst 14682 14678 14675 14779 14781
+ 14655 1
+ 5 14773
= 14783 14784
spec 22 14637 11270
spec 14785 51 14786
subst 14674 14679 14676 14782 14787
subst 14674 14676 14666 14677 14788
refl 14670
law 14790
subst 14673 14669 14666 14789 14791
+ 14656 1
+ 5 14783
= 14793 14794
spec 22 14638 11270
spec 14795 51 14796
subst 14665 14670 14667 14792 14797
subst 14665 14667 14640 14668 14798
refl 14661
law 14800
subst 14664 14660 14640 14799 14801
+ 14657 1
+ 51 14793
= 14803 14804
spec 2092 14639 2093
spec 14805 51 14806
subst 14659 14661 14641 14802 14807
s 14640
= 1 14658
+ 14640 0
s 14811
+ 14657 0
s 14813
= 14814 199
add0 14640
law 14816
refl 14812
law 14818
subst 14815 14811 14640 14817 14819
addS 14640 0
law 14821
subst 14659 14812 14809 14820 14822
refl 14650
law 14824
subst 14810 14650 14809 14823 14825
= 14647 199
= 14646 1
+ 1 14625
+ 1 14829
+ 51 14830
* 266 14831
+ 5 740
+ 5 14833
+ 51 14834
* 2088 14835
= 14836 1
+ 1 14635
+ 14831 14838
+ 5 14652
+ 14835 14840
= 14841 1
+ 14830 14838
+ 51 14843
+ 14834 14840
+ 51 14845
= 14846 266
= 14845 1
+ 14829 14838
+ 1 14849
+ 14833 14840
+ 5 14851
= 14852 8
= 14851 1
+ 14625 14838
+ 1 14855
+ 740 14840
+ 5 14857
= 14858 8
+ 740 8
+ 5 14696
= 14860 14861
spec 14703 1 14704
spec 14862 14635 14863
refl 14856
law 14865
subst 14859 14855 14637 14864 14866
+ 14833 1
= 14868 14861
spec 22 14625 11270
spec 14869 14838 14870
subst 14854 14856 14638 14867 14871
refl 14850
law 14873
subst 14853 14849 14638 14872 14874
+ 14834 1
+ 5 14868
= 14876 14877
spec 22 14829 11270
spec 14878 14838 14879
subst 14848 14850 14639 14875 14880
refl 14844
law 14882
subst 14847 14843 14639 14881 14883
+ 14835 1
+ 51 14876
= 14885 14886
spec 2092 14830 2093
spec 14887 14838 14888
subst 14842 14844 14640 14884 14889
* 51 14831
* 1 14831
+ 14891 14892
* 51 14835
* 5 14835
+ 14894 14895
= 14896 1
+ 14831 14892
+ 14835 14895
= 14899 14885
= 14895 1
* 1 14830
+ 52 14902
* 5 14834
+ 11321 14904
= 14905 1
+ 1 14902
+ 5 14904
= 14908 8
= 14904 1
* 1 14829
+ 14625 14911
* 5 14833
+ 740 14913
= 14914 14696
* 5 8
+ 740 59
= 14916 14917
spec 73 1 11375
spec 14918 14625 14919
refl 14912
law 14921
subst 14915 14911 14634 14920 14922
spec 14918 14829 14919
subst 14910 14912 14635 14923 14924
refl 14907
law 14926
subst 14909 14902 14635 14925 14927
+ 1 14904
= 14905 14929
refl 14903
law 14931
subst 14930 52 1 11383 14932
subst 14906 14907 14838 14928 14933
spec 11390 14830 11391
subst 14901 14903 14838 14934 14935
refl 14898
law 14937
subst 14900 14892 14838 14936 14938
+ 1 14895
= 14896 14940
= 14894 1
* 51 14830
+ 13416 14943
* 51 14834
+ 13416 14945
= 14946 1
+ 51 14943
+ 51 14945
= 14949 266
= 14945 1
* 51 14829
+ 55 14952
* 51 14833
+ 543 14954
= 14955 1
+ 1 14952
+ 5 14954
= 14958 8
= 14954 1
* 51 14625
+ 55 14961
* 51 740
+ 543 14963
= 14964 1
+ 1 14961
+ 5 14963
= 14967 8
spec 56 14625 1775
refl 14966
law 14970
subst 14968 14961 14625 14969 14971
+ 1 14963
= 14964 14973
refl 14962
law 14975
subst 14974 55 1 7781 14976
subst 14965 14966 14829 14972 14977
spec 12724 1 12725
spec 12723 14625 14979
subst 14960 14962 14829 14978 14980
refl 14957
law 14982
subst 14959 14952 14829 14981 14983
+ 1 14954
= 14955 14985
refl 14953
law 14987
subst 14986 55 1 7781 14988
subst 14956 14957 14830 14984 14989
spec 12723 14829 14979
subst 14951 14953 14830 14990 14991
refl 14948
law 14993
subst 14950 14943 14830 14992 14994
+ 1 14945
= 14946 14996
refl 14944
law 14998
subst 14997 13416 51 13431 14999
subst 14947 14948 14831 14995 15000
spec 13438 14830 13439
subst 14942 14944 14831 15001 15002
refl 14893
law 15004
subst 14941 14891 14831 15003 15005
subst 14897 14898 14839 14939 15006
spec 11489 1 11490
spec 11488 14831 15008
subst 14837 14893 14839 15007 15009
subst 14837 14839 14640 14890 15010
* 266 14642
* 2088 14645
= 15013 11486
= 14645 1
* 266 266
* 2088 2088
= 15017 1
+ 266 14829
spec 2091 14829 13879
* 1 266
+ 13436 15021
* 51 2088
* 5 2088
+ 15023 15024
= 15025 1
+ 266 15021
+ 2088 15024
= 15028 2089
= 15024 1
+ 52 14625
+ 11321 740
+ 1 740
= 15032 15033
refl 15031
law 15035
subst 15034 52 1 11383 15036
spec 11390 1 11391
subst 15030 15031 14829 15037 15038
refl 15027
law 15040
subst 15029 15021 14829 15039 15041
+ 1 15024
= 15025 15043
= 15023 1
+ 13416 543
= 15046 1
+ 51 55
+ 51 543
= 15049 266
refl 15048
law 15051
subst 15050 55 1 7781 15052
+ 1 543
= 15046 15054
refl 13437
law 15056
subst 15055 13416 51 13431 15057
subst 15047 15048 266 15053 15058
spec 13438 1 13439
subst 15045 13437 266 15059 15060
refl 15022
law 15062
subst 15044 13436 266 15061 15063
subst 15026 15027 15019 15042 15064
spec 11488 266 15008
subst 15018 15022 15019 15065 15066
subst 15018 15019 14831 15020 15067
* 266 199
* 2088 6
= 15070 11486
refl 15069
law 15072
subst 15071 199 266 7788 15073
* 1 6
= 14645 15075
refl 14642
law 15077
subst 15076 199 266 7788 15078
subst 15015 15069 15016 15074 15079
subst 15015 15016 14831 15068 15080
refl 15012
law 15082
subst 15014 14642 14831 15081 15083
* 1 14645
= 14646 15085
refl 14643
law 15087
subst 15086 199 266 7788 15088
subst 14828 15012 14832 15084 15089
subst 14828 14832 14640 15011 15090
refl 14644
law 15092
subst 14827 14643 14640 15091 15093
subst 14649 14809 14650 14826 15094
subst 14649 14650 14641 14808 15095
subst 14648 14644 14641 15096 15093
+ 51 266
+ 51 14829
* 15098 15099
+ 51 2088
+ 51 14833
* 15101 15102
= 15103 1
+ 1 14838
+ 51 15105
+ 15099 15106
+ 5 14840
+ 51 15108
+ 15102 15109
= 15110 1
+ 14829 15106
+ 51 15112
+ 14833 15109
+ 51 15114
= 15115 266
= 15114 1
+ 14625 15106
+ 1 15118
+ 740 15109
+ 5 15120
= 15121 8
= 15120 1
+ 14625 15105
+ 51 15124
+ 740 15108
+ 51 15126
= 15127 266
= 15126 1
spec 14862 14838 14863
subst 15129 14856 14638 14867 15130
refl 15125
law 15132
subst 15128 15124 14638 15131 15133
spec 14698 15105 14705
subst 15123 15125 14666 15134 15135
refl 15119
law 15137
subst 15122 15118 14666 15136 15138
spec 14869 15106 14870
subst 15117 15119 14667 15139 15140
subst 15117 14667 14640 14668 15141
refl 15113
law 15143
subst 15116 15112 14640 15142 15144
+ 15102 1
+ 51 14868
= 15146 15147
spec 2092 14829 2093
spec 15148 15106 15149
subst 15111 15113 14641 15145 15150
* 51 15099
* 266 15099
+ 15152 15153
* 51 15102
* 2088 15102
+ 15155 15156
= 15157 1
+ 15099 15153
+ 15102 15156
= 15160 15146
= 15156 1
+ 1 14634
+ 15099 15163
+ 5 14651
+ 15102 15165
= 15166 1
+ 14829 15163
+ 51 15168
+ 14833 15165
+ 51 15170
= 15171 266
= 15170 1
+ 14625 15163
+ 1 15174
+ 740 15165
+ 5 15176
= 15177 8
spec 14862 14634 14863
refl 15175
law 15180
subst 15178 15174 14838 15179 15181
spec 14869 15163 14870
subst 15173 15175 15105 15182 15183
refl 15169
law 15185
subst 15172 15168 15105 15184 15186
spec 15148 15163 15149
subst 15167 15169 15106 15187 15188
* 1 15099
+ 15152 15190
* 5 15102
+ 15155 15192
= 15193 1
+ 15099 15190
+ 15102 15192
= 15196 15146
= 15192 1
+ 52 14911
+ 11321 14913
= 15200 1
+ 1 14911
+ 5 14913
= 15203 8
refl 15202
law 15205
subst 15204 14911 14634 14920 15206
+ 1 14913
= 15200 15208
refl 15199
law 15210
subst 15209 52 1 11383 15211
subst 15201 15202 15163 15207 15212
spec 11390 14829 11391
subst 15198 15199 15163 15213 15214
refl 15195
law 15216
subst 15197 15190 15163 15215 15217
+ 1 15192
= 15193 15219
= 15155 1
+ 13416 14952
+ 13416 14954
= 15223 1
+ 51 14952
+ 51 14954
= 15226 266
refl 15225
law 15228
subst 15227 14952 14829 14981 15229
= 15223 14985
refl 15222
law 15232
subst 15231 13416 51 13431 15233
subst 15224 15225 15099 15230 15234
spec 13438 14829 13439
subst 15221 15222 15099 15235 15236
refl 15191
law 15238
subst 15220 15152 15099 15237 15239
subst 15194 15195 15164 15218 15240
spec 11488 15099 15008
subst 15162 15191 15164 15241 15242
subst 15162 15164 15106 15189 15243
refl 15159
law 15245
subst 15161 15153 15106 15244 15246
+ 1 15156
= 15157 15248
refl 15154
law 15250
subst 15249 15152 15099 15237 15251
subst 15158 15159 15107 15247 15252
* 15101 1
+ 55 11486
= 15254 15255
spec 11489 266 11490
spec 15256 15099 15257
subst 15104 15154 15107 15253 15258
subst 15104 15107 14641 15151 15259
* 199 1
s 15261
* 15098 15262
* 15101 14631
= 15264 15254
= 14631 1
+ 14829 51
+ 14833 51
= 15268 1
+ 51 14625
+ 1 15270
spec 12755 14625 12757
+ 14625 51
+ 1 15273
+ 740 51
+ 5 15275
= 15276 8
= 14696 15033
spec 15 14625 1775
spec 15278 51 15279
refl 15274
law 15281
subst 15277 15273 15270 15280 15282
spec 14869 51 14870
subst 15269 15274 15271 15283 15284
subst 15269 15271 15099 15272 15285
s 14829
= 1 15268
+ 14829 0
s 15289
+ 14833 0
s 15291
= 15292 199
add0 14829
law 15294
refl 15290
law 15296
subst 15293 15289 14829 15295 15297
addS 14829 0
law 15299
subst 15269 15290 15287 15298 15300
refl 15267
law 15302
subst 15288 15267 15287 15301 15303
= 14631 199
= 14630 1
* 266 1
* 2088 5
= 15308 1
+ 55 14625
+ 543 740
= 15311 15033
refl 15310
law 15313
subst 15312 55 1 7781 15314
spec 11488 1 15008
subst 15309 15310 14829 15315 15316
= 14630 64
refl 15261
law 15319
subst 15318 199 266 7788 15320
subst 15306 15307 14829 15317 15321
refl 15262
law 15323
subst 15305 15261 14829 15322 15324
subst 15266 15287 15267 15304 15325
subst 15266 15267 15099 15286 15326
refl 15263
law 15328
subst 15265 15262 15099 15327 15329
* 1 14631
= 14632 15331
s 199
= 9188 1
+ 266 51
+ 2088 51
= 15336 1
+ 51 7760
+ 51 7763
= 15339 266
refl 15338
law 15341
subst 15340 7760 266 7762 15342
spec 2091 51 13879
subst 15337 15338 15098 15343 15344
s 266
= 1 15336
+ 266 0
s 15348
+ 2088 0
s 15350
= 15351 199
add0 266
law 15353
refl 15349
law 15355
subst 15352 15348 266 15354 15356
addS 266 0
law 15358
subst 15337 15349 15346 15357 15359
refl 15335
law 15361
subst 15347 15335 15346 15360 15362
= 9188 199
refl 15333
law 15365
subst 15364 199 266 7788 15366
subst 15334 15346 15335 15363 15367
subst 15334 15335 15098 15345 15368
* 15333 15262
refl 15370
law 15371
subst 15332 15333 15098 15369 15372
subst 14633 15263 15100 15330 15373
subst 14633 15100 14641 15260 15374
subst 14633 14641 14644 15097 15375
subst 14628 199 5 14629 15376
mp 14621 14622 15377
intro 15378
mp 14618 1775 15379
intro 15380
gen 15381
mp 202 14612 15382
intro 15383
dne 15384
intro 15385
gen 15386
mp 748 14610 15387
intro 15388
imp 503 89
all 15390
+ 843 5
= 15392 17
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
imp 527 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
* 199 5
spec 295 15403 1775
spec 15402 17 15404
imp 535 89
all 15406
imp 15407 89
spec 15406 1 1775
= 15392 434
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 527 15414
imp 15415 89
imp 15416 535
* 773 1
+ 15418 5
= 15419 631
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 8192 15424
imp 15425 89
imp 15426 8201
all 15427
= 496 887
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 485 15433
imp 15434 89
= 887 487
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 485 15440
imp 15441 89
imp 15435 15442
all 15443
all 15444
spec 732 118 1775
spec 15445 17 15446
spec 15428 5 15447
spec 15417 1 15448
mp 503 15449 1775
mp 494 15409 15450
intro 15451
mp 15408 1775 15452
intro 15453
gen 15454
mp 15391 15405 15455
intro 15456
dne 15457
gen 15458
gen 15459
gen 15460
mp 739 15389 15461
intro 15462
mp 485 1775 1775
intro 15464
intro 15465
mp 502 1775 15466
intro 15467
dne 15468
mp 485 1775 15469
mp 500 1775 1775
intro 15471
intro 15472
mp 502 1775 15473
intro 15474
dne 15475
spec 518 1 1775
+ 10750 17
= 15478 42
= 843 515
spec 66 481 1775
spec 15480 1 15481
refl 496
law 15483
subst 15479 495 486 15482 15484
= 1 15478
subst 15486 496 133 1775 15484
subst 3980 496 487 15485 15487
mp 488 15477 15488
intro 15489
mp 520 1775 15490
intro 15491
gen 15492
mp 499 15476 15493
intro 15494
dne 15495
mp 491 15470 15496
intro 15497
intro 15498
gen 15499
gen 15500
gen 15501
gen 15502
mp 733 15463 15503
intro 15504
= 8 278
imp 15506 89
all 15507
imp 15508 89
imp 15509 714
imp 270 15510
all 15511
imp 15512 718
imp 15513 89
imp 15514 89
imp 270 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 726 15520
all 15521
= 8 0
imp 15523 89
all 15524
imp 15525 89
imp 15526 714
imp 270 15527
all 15528
imp 15529 206
imp 15530 89
imp 15531 89
imp 270 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
ind 726
= 59 174
imp 15539 89
all 15540
imp 15541 89
imp 15526 15542
imp 270 15543
all 15544
imp 108 89
imp 15545 15546
imp 15547 89
imp 15548 89
imp 276 15549
imp 15550 89
spec 15535 199 1775
mp 276 1775 13821
= 266 0
imp 15554 89
all 15555
imp 15556 89
spec 187 0 1775
spec 6067 1 6068
spec 6066 0 15559
mp 270 15560 1775
mp 15526 15561 1775
mp 15557 15558 15562
intro 15563
dne 15564
intro 15565
intro 15566
gen 15567
mp 15545 1775 15568
mp 108 15569 10640
intro 15570
mp 15548 15553 15571
intro 15572
mp 15551 15552 15573
intro 15574
mp 15537 15538 15575
= 8 432
imp 15577 89
all 15578
imp 15579 89
imp 15580 714
imp 270 15581
all 15582
imp 929 89
imp 15583 15584
imp 15585 89
imp 15586 89
imp 270 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
* 5 174
= 266 15593
imp 15594 89
all 15595
imp 15596 89
* 17 278
= 59 15598
imp 15599 89
all 15600
imp 15601 89
imp 15509 15602
imp 270 15603
all 15604
= 119 15593
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15605 15610
imp 15611 89
imp 15612 89
imp 15597 15613
imp 15614 89
spec 15590 15075 1775
= 266 174
imp 15617 89
all 15618
imp 15619 89
spec 683 1 1775
spec 682 6 15621
mp 270 15622 1775
spec 276 5 1775
mp 15620 15623 15624
mp 15597 1775 15625
= 1 174
imp 15627 89
= 70 118
imp 15629 89
all 15630
imp 15631 89
= 70 154
imp 15633 89
all 15634
imp 15635 89
imp 15632 15636
spec 695 1 1775
spec 694 5 15638
spec 15637 174 15639
imp 760 808
imp 270 15641
spec 15642 1 1775
mp 270 15643 1775
spec 697 17 13127
spec 215 174 13125
mp 15509 15646 1775
mp 15628 15647 1775
mp 282 15645 15648
mp 710 15644 15649
mp 714 15640 15650
mp 15602 1775 15651
intro 15652
= 64 15593
spec 15600 5 1775
= 13248 15598
subst 5573 1 174 1775 5575
* 1 278
= 283 15658
spec 66 174 1775
spec 15659 5 15660
subst 15656 174 1 15657 15661
mp 15654 15655 15662
intro 15663
mp 15602 1775 15664
intro 15665
mp 15628 15653 15666
intro 15667
dne 15668
intro 15669
intro 15670
gen 15671
mp 15605 1775 15672
= 8 15593
imp 15674 89
all 15675
imp 15676 89
spec 9777 1 9778
spec 10811 15075 15678
mp 127 15679 1775
spec 705 1 1775
spec 704 6 15681
mp 15620 15682 15624
mp 15677 15680 15683
mp 15609 15673 15684
intro 15685
mp 15612 15626 15686
intro 15687
mp 15615 15616 15688
intro 15689
intro 15690
mp 127 1775 1775
intro 15692
intro 15693
mp 719 1775 15694
intro 15695
dne 15696
mp 127 15691 15697
intro 15698
mp 717 1775 1775
intro 15700
intro 15701
mp 719 1775 15702
intro 15703
dne 15704
mp 717 15699 15705
intro 15706
mp 720 1775 1775
intro 15708
intro 15709
mp 722 1775 15710
intro 15711
dne 15712
mp 720 15707 15713
intro 15714
mp 722 1775 3551
intro 15716
dne 15717
mp 270 15715 15718
intro 15719
mp 723 15720 1775
mp 15592 1775 15721
intro 15722
gen 15723
mp 725 1775 15724
intro 15725
dne 15726
intro 15727
gen 15728
mp 15522 15576 15729
gen 15730
mp 728 15505 15731
intro 15732
+ 11324 1
= 15734 69
imp 15735 89
all 15736
imp 15737 89
= 25 11324
imp 15739 89
all 15740
imp 15741 89
= 119 12130
imp 15743 89
all 15744
imp 15745 89
+ 12130 1
= 15747 5
imp 15748 89
all 15749
imp 15750 89
imp 15751 127
imp 15746 15752
spec 10812 11321 10813
spec 15753 59 15754
= 5 11321
imp 257 127
spec 116 5 1775
spec 15757 11321 15758
= 1 11324
refl 11321
law 15761
subst 15760 11321 5 11347 15762
mp 15756 15759 15763
mp 15742 15755 15764
= 15747 154
imp 15766 89
all 15767
imp 15768 89
imp 270 15769
imp 12944 15770
= 153 1550
imp 15772 89
all 15773
imp 15774 89
imp 114 15775
imp 10862 15776
all 15777
+ 5805 1
= 15779 154
imp 15780 89
all 15781
imp 15782 89
imp 114 15783
imp 6106 15784
all 15785
all 15786
spec 163 5 1775
spec 15787 5 15788
spec 15778 51 15789
spec 15771 1 15790
mp 9977 15791 9979
mp 270 15792 1775
mp 15738 15765 15793
intro 15794
gen 15795
gen 15796
mp 706 15733 15797
intro 15798
+ 13856 1
= 15800 7763
imp 15801 89
all 15802
imp 15803 89
= 12009 18
imp 15805 89
all 15806
imp 15807 89
imp 15808 10809
all 15809
spec 172 5 1775
spec 15810 1 15811
spec 170 51 15812
= 175 7763
imp 15814 89
all 15815
imp 15816 89
= 15800 174
imp 15818 89
all 15819
imp 15820 89
+ 2044 1
= 15822 278
imp 15823 89
all 15824
imp 15825 89
= 15822 5
imp 15827 89
all 15828
imp 15829 89
imp 6266 15830
imp 15826 15831
+ 2049 1
= 15833 17
imp 15834 89
all 15835
imp 15836 89
= 15833 5
imp 15838 89
all 15839
imp 15840 89
imp 114 15841
imp 15837 15842
all 15843
spec 131 7763 1775
spec 15844 6 15845
spec 15832 7760 15846
= 7763 6
imp 13858 15830
spec 116 7763 1775
spec 15849 6 15850
refl 6
law 15852
subst 15627 6 2088 13872 15853
subst 13858 2088 6 15854 13855
mp 15848 15851 15855
mp 15821 15847 15856
= 7 7763
imp 15858 89
all 15859
imp 15860 89
imp 192 6266
imp 6118 15862
spec 10032 199 10033
spec 15863 7760 15864
mp 179 15865 1775
= 199 7760
imp 7757 192
spec 116 199 1775
spec 15868 7760 15869
subst 7764 7760 266 7762 7778
subst 7757 266 7760 15871 7788
mp 15867 15870 15872
mp 15861 15866 15873
mp 15817 15857 15874
mp 15804 15813 15875
intro 15876
gen 15877
gen 15878
mp 699 15799 15879
intro 15880
= 383 749
imp 15882 89
all 15883
imp 15884 89
* 118 64
= 15886 69
spec 15883 64 1775
* 133 11941
= 15889 1
* 322 5
* 1550 17
= 15892 13248
refl 15891
law 15894
subst 15893 322 17 1775 15895
= 1 15892
spec 12628 1 12629
spec 12175 5 15898
subst 15897 15891 15886 15899 15895
subst 15890 15891 69 15896 15900
mp 15887 15888 15901
intro 15902
mp 15885 1775 15903
intro 15904
gen 15905
mp 687 1775 15906
intro 15907
dne 15908
intro 15909
gen 15910
gen 15911
gen 15912
mp 696 15881 15913
intro 15914
+ 13416 1
= 15916 69
imp 15917 89
all 15918
imp 15919 89
= 266 13416
imp 15921 89
all 15922
imp 15923 89
= 15916 5
imp 15925 89
all 15926
imp 15927 89
imp 15928 270
imp 15924 15929
spec 6067 13416 6068
spec 15930 59 15931
= 51 13416
= 51 1
imp 15934 270
spec 116 51 1775
spec 15935 13416 15936
= 1 13416
refl 13416
law 15939
subst 15938 13416 51 13431 15940
mp 15933 15937 15941
mp 15924 15932 15942
= 15916 154
imp 15944 89
all 15945
imp 15946 89
imp 270 15947
imp 321 15948
= 10869 1550
imp 15950 89
all 15951
imp 15952 89
imp 114 15953
imp 376 15954
all 15955
spec 10884 5 10885
spec 15956 51 15957
spec 15949 1 15958
mp 346 15959 1775
mp 270 15960 1775
mp 15920 15943 15961
intro 15962
intro 15963
gen 15964
gen 15965
mp 684 15915 15966
intro 15967
= 230 6773
imp 15969 2970
imp 1168 2984
all 15971
= 8053 248
imp 15973 3009
all 15974
all 15975
spec 264 118 1775
spec 15976 17 15977
spec 15972 5 15978
spec 15970 1 15979
imp 1313 619
imp 15981 89
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
= 230 1
imp 15988 15989
spec 629 246 1775
spec 15990 248 15991
mp 671 15992 1775
mp 249 15980 15993
intro 15994
gen 15995
gen 15996
gen 15997
gen 15998
mp 676 15968 15999
intro 16000
= 1065 7132
imp 16002 89
all 16003
imp 16004 89
+ 7137 434
= 118 16006
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
imp 16005 16011
imp 16012 89
imp 8421 2981
imp 16013 16014
= 175 8373
imp 16016 89
all 16017
imp 16018 89
+ 8378 17
= 133 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 16019 16025
imp 16026 89
= 7 8373
imp 16028 89
all 16029
imp 16030 89
+ 8378 5
= 133 16032
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 16031 16037
imp 16038 89
imp 16039 110
imp 16027 16040
all 16041
= 631 528
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 527 16047
imp 16048 89
imp 16049 110
imp 8347 16050
all 16051
all 16052
all 16053
spec 541 5 1775
spec 16054 1 16055
spec 539 0 16056
spec 16042 118 16057
spec 16015 17 16058
mp 557 16059 1775
mp 570 16060 1775
intro 16061
mp 615 1775 1775
intro 16063
intro 16064
mp 617 1775 16065
intro 16066
dne 16067
mp 615 16062 16068
intro 16069
mp 570 1775 1775
intro 16071
intro 16072
mp 617 1775 16073
intro 16074
dne 16075
mp 570 16070 16076
intro 16077
mp 618 1775 1775
intro 16079
intro 16080
mp 620 1775 16081
intro 16082
dne 16083
mp 618 16078 16084
intro 16085
mp 557 1775 1775
intro 16087
intro 16088
mp 620 1775 16089
intro 16090
dne 16091
mp 557 16086 16092
intro 16093
mp 621 16094 1775
mp 3899 1775 16095
intro 16096
gen 16097
mp 623 1775 16098
intro 16099
dne 16100
mp 37 1775 16101
intro 16102
gen 16103
mp 626 1775 16104
intro 16105
dne 16106
intro 16107
gen 16108
gen 16109
mp 630 16001 16110
intro 16111
+ 843 17
= 16113 434
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 514 16118
imp 16119 89
+ 10911 118
= 16121 631
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 10731 16126
imp 16127 89
+ 10911 5
= 16129 631
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 8610 16134
imp 16135 89
imp 16136 257
imp 16128 16137
+ 10923 17
= 16139 887
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
imp 10132 16144
imp 16145 89
= 7 10128
imp 16147 89
all 16148
imp 16149 89
+ 10923 5
= 16151 887
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
imp 16150 16156
imp 16157 89
imp 16158 110
imp 16146 16159
all 16160
= 459 983
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 458 16166
imp 16167 89
= 284 983
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 282 16173
imp 16174 89
imp 16175 110
imp 16168 16176
all 16177
all 16178
spec 478 133 1775
spec 16179 480 16180
spec 16161 5 16181
spec 16138 1 16182
imp 8619 16136
+ 10945 5
= 16185 887
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
imp 886 16190
imp 16191 89
imp 896 16192
all 16193
= 983 487
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 485 16199
imp 16200 89
= 496 983
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
imp 485 16206
imp 16207 89
imp 16201 16208
all 16209
all 16210
spec 507 133 1775
spec 16211 118 16212
spec 16194 17 16213
spec 16184 5 16214
mp 523 16215 1775
mp 16120 16183 16216
spec 16184 1 16214
mp 535 16218 1775
mp 15416 16217 16219
intro 16220
intro 16221
gen 16222
gen 16223
gen 16224
gen 16225
gen 16226
mp 542 16112 16227
intro 16228
mp 493 1775 15466
intro 16230
dne 16231
mp 485 1775 16232
spec 16115 1 1775
= 15478 1
subst 16235 487 133 10670 15485
mp 497 16234 16236
intro 16237
mp 16117 1775 16238
intro 16239
gen 16240
mp 490 10663 16241
intro 16242
dne 16243
mp 500 16233 16244
intro 16245
intro 16246
gen 16247
gen 16248
gen 16249
gen 16250
mp 508 16229 16251
intro 16252
imp 445 89
all 16254
+ 440 17
= 441 16256
= 2045 9783
imp 16258 4733
spec 6229 17 6230
spec 16259 440 16260
+ 14481 133
= 16262 1
+ 14006 118
+ 14481 118
= 16264 16265
imp 710 257
imp 127 16267
spec 220 5 1775
spec 16268 1 16269
= 558 435
imp 16271 89
all 16272
imp 16273 89
= 433 1051
imp 16275 89
all 16276
imp 16277 89
+ 1314 118
= 16279 631
+ 14006 133
= 16281 631
imp 16282 210
imp 16280 16283
imp 16278 16284
= 1065 1208
imp 16286 89
all 16287
imp 16288 89
+ 6316 133
= 16290 887
* 1051 1
+ 16292 434
= 16293 887
imp 16294 210
imp 16291 16295
imp 16289 16296
all 16297
= 1052 1443
imp 16299 89
all 16300
imp 16301 89
+ 1209 434
= 16303 983
* 1208 1
+ 16305 17
= 16306 983
imp 16307 210
imp 16304 16308
imp 16302 16309
all 16310
all 16311
+ 2432 118
= 16313 1016
* 1443 1
+ 16315 17
= 16316 1016
imp 16317 210
imp 16314 16318
imp 8604 16319
all 16320
all 16321
all 16322
all 6160
spec 453 434 1775
spec 16324 133 16325
spec 16323 17 16326
spec 16312 118 16327
spec 16298 1 16328
spec 16285 5 16329
mp 16274 16330 1775
mp 445 16331 1775
mp 442 16332 1775
mp 114 16270 16333
= 1065 1051
imp 16335 89
all 16336
imp 16337 89
= 16262 631
= 16264 631
imp 16340 710
imp 16339 16341
imp 16338 16342
= 1052 1208
imp 16344 89
all 16345
imp 16346 89
+ 6316 434
= 16348 887
+ 16292 133
= 16350 887
imp 16351 210
imp 16349 16352
imp 16347 16353
all 16354
= 3447 1443
imp 16356 89
all 16357
imp 16358 89
+ 1209 631
= 16360 983
imp 16361 16308
imp 16359 16362
all 16363
all 16364
spec 16323 118 16326
spec 16365 17 16366
spec 16355 5 16367
spec 16343 1 16368
mp 439 16369 1775
mp 442 16370 1775
mp 445 16371 1775
mp 210 16334 16372
subst 341 5 1 16373 2923
subst 5573 1 5 16374 5575
refl 16256
law 16376
subst 16266 5 1 16375 16377
= 1 16279
refl 444
law 16380
subst 16379 444 434 1775 16381
subst 4010 444 16256 16378 16382
subst 16263 434 16256 16383 1775
mp 16257 16261 16384
mp 3899 1775 16385
intro 16386
gen 16387
mp 16255 1775 16388
intro 16389
dne 16390
mp 37 1775 16391
intro 16392
gen 16393
mp 462 1775 16394
intro 16395
dne 16396
intro 16397
mp 470 1775 1775
intro 16399
intro 16400
mp 472 1775 16401
intro 16402
dne 16403
mp 470 16398 16404
intro 16405
mp 282 1775 1775
intro 16407
intro 16408
mp 472 1775 16409
intro 16410
dne 16411
mp 282 16406 16412
intro 16413
mp 473 16414 1775
intro 16415
mp 463 1775 1775
intro 16417
intro 16418
mp 465 1775 16419
intro 16420
dne 16421
mp 463 16416 16422
intro 16423
mp 458 1775 1775
intro 16425
intro 16426
mp 465 1775 16427
intro 16428
dne 16429
mp 458 16424 16430
intro 16431
mp 466 16432 1775
intro 16433
intro 16434
gen 16435
gen 16436
gen 16437
gen 16438
mp 479 16253 16439
intro 16440
s 16262
+ 16442 1
= 16443 16262
imp 16444 89
all 16445
imp 16446 89
spec 187 441 1775
+ 16279 1
= 16449 16262
imp 16450 89
all 16451
imp 16452 89
= 16443 16279
imp 16454 89
all 16455
imp 16456 89
* 1051 118
+ 16458 434
s 16459
+ 16460 1
* 1051 17
+ 16462 133
= 16461 16463
imp 16464 89
all 16465
imp 16466 89
+ 16463 1
= 16468 5
imp 16469 89
all 16470
imp 16471 89
= 16461 5
imp 16473 89
all 16474
imp 16475 89
imp 16472 16476
imp 16467 16477
* 1208 133
+ 16479 631
s 16480
+ 16481 1
= 16482 17
imp 16483 89
all 16484
imp 16485 89
= 16482 5
imp 16487 89
all 16488
imp 16489 89
imp 114 16490
imp 16486 16491
all 16492
s 441
spec 131 16494 1775
spec 16493 444 16495
spec 16478 441 16496
+ 14481 435
+ 16498 1
= 16499 16279
imp 16500 89
all 16501
imp 16502 89
= 16443 16498
imp 16504 89
all 16505
imp 16506 89
+ 16458 1051
= 16461 16508
imp 16509 89
all 16510
imp 16511 89
+ 16508 1
= 16513 5
imp 16514 89
all 16515
imp 16516 89
imp 16517 16476
imp 16512 16518
+ 440 432
spec 16493 16520 16495
spec 16519 444 16521
+ 14481 432
+ 16523 1
= 16524 16498
imp 16525 89
all 16526
imp 16527 89
= 16443 16523
imp 16529 89
all 16530
imp 16531 89
+ 16458 435
= 16461 16533
imp 16534 89
all 16535
imp 16536 89
+ 16533 1
= 16538 5
imp 16539 89
all 16540
imp 16541 89
imp 16542 16476
imp 16537 16543
+ 440 278
spec 16493 16545 16495
spec 16544 16520 16546
= 16494 16545
= 16442 1
imp 16549 16476
spec 116 16494 1775
spec 16550 16545 16551
= 1 16523
addS 440 118
law 16554
refl 16545
law 16556
subst 16553 16545 16494 16555 16557
mp 16548 16552 16558
mp 16532 16547 16559
+ 14481 1
= 16561 14481
imp 16562 89
all 16563
imp 16564 89
+ 16458 1
= 16566 16458
imp 16567 89
all 16568
imp 16569 89
+ 16458 5
= 16538 16571
imp 16572 89
all 16573
imp 16574 89
imp 1951 16575
imp 16570 16576
+ 16479 1
= 16578 16479
imp 16579 89
all 16580
imp 16581 89
+ 16479 17
+ 16583 1
+ 16479 5
= 16584 16585
imp 16586 89
all 16587
imp 16588 89
imp 114 16589
imp 16582 16590
all 16591
* 1443 434
+ 16593 1
= 16594 118
imp 16595 89
all 16596
imp 16597 89
+ 16593 17
+ 16599 1
= 16600 141
imp 16601 89
all 16602
imp 16603 89
imp 114 16604
imp 16598 16605
all 16606
all 16607
spec 150 440 1775
spec 16608 440 16609
spec 16592 278 16610
spec 16577 432 16611
spec 92 440 1775
mp 16565 16612 16613
mp 439 16614 1775
mp 16528 16560 16615
mp 16507 16522 16616
+ 1314 1
= 16618 16279
imp 16619 89
all 16620
imp 16621 89
= 16499 1314
imp 16623 89
all 16624
imp 16625 89
= 16513 16462
imp 16627 89
all 16628
imp 16629 89
+ 16462 1
= 16631 5
imp 16632 89
all 16633
imp 16634 89
imp 16635 16517
imp 16630 16636
+ 16479 1208
+ 16638 1
= 16639 17
imp 16640 89
all 16641
imp 16642 89
= 16639 5
imp 16644 89
all 16645
imp 16646 89
imp 114 16647
imp 16643 16648
all 16649
spec 131 16520 1775
spec 16650 443 16651
spec 16637 444 16652
* 435 174
+ 16654 1
= 16655 1314
imp 16656 89
all 16657
imp 16658 89
= 16499 16654
imp 16660 89
all 16661
imp 16662 89
* 1051 278
= 16513 16664
imp 16665 89
all 16666
imp 16667 89
+ 16664 1
= 16669 5
imp 16670 89
all 16671
imp 16672 89
imp 16673 16517
imp 16668 16674
* 432 6
spec 16650 16676 16651
spec 16675 443 16677
= 16520 16676
= 16498 1
imp 16680 16517
spec 116 16520 1775
spec 16681 16676 16682
= 1 16654
mulS 432 5
law 16685
refl 16676
law 16687
subst 16684 16676 16520 16686 16688
mp 16679 16683 16689
mp 16663 16678 16690
= 16669 6316
imp 16692 89
all 16693
imp 16694 89
imp 6266 16695
imp 7411 16696
= 3447 1208
imp 16698 89
all 16699
imp 16700 89
* 1208 17
+ 16702 1
= 16703 1209
imp 16704 89
all 16705
imp 16706 89
imp 114 16707
imp 16701 16708
all 16709
= 4753 118
imp 16711 89
all 16712
imp 16713 89
* 1443 17
+ 16715 1
= 16716 154
imp 16717 89
all 16718
imp 16719 89
imp 114 16720
imp 16714 16721
all 16722
all 16723
spec 163 432 1775
spec 16724 432 16725
spec 16710 6 16726
spec 16697 1 16727
spec 92 432 1775
mp 1976 16728 16729
mp 192 16730 1775
mp 16659 16691 16731
mp 16626 16653 16732
= 444 444
spec 16620 17 1775
mp 16734 16735 16381
intro 16736
mp 16622 16733 16737
mp 16503 16617 16738
mp 16457 16497 16739
= 444 441
= 16279 1
imp 16742 16472
spec 116 444 1775
spec 16743 441 16744
= 1 16262
refl 441
law 16747
subst 16746 441 434 1775 16748
subst 16742 434 441 16749 1775
mp 16741 16745 16750
mp 16453 16740 16751
mp 16447 16448 16752
intro 16753
imp 210 89
spec 430 1 1775
spec 429 5 16756
mp 16755 16757 1775
mp 192 16754 16758
intro 16759
dne 16760
intro 16761
intro 16762
intro 16763
gen 16764
gen 16765
gen 16766
gen 16767
gen 16768
gen 16769
mp 454 16441 16770
intro 16771
imp 5573 89
spec 215 5 13125
imp 718 710
spec 212 5 1775
spec 16775 1 16776
mp 206 16777 1775
mp 210 16774 16778
spec 15757 1 15758
subst 5573 1 5 1775 5575
mp 110 16780 16781
mp 114 1775 16782
intro 16783
mp 16773 16779 16784
intro 16785
gen 16786
gen 16787
mp 431 16772 16788
intro 16789
mp 392 1775 1775
intro 16791
intro 16792
mp 394 1775 16793
intro 16794
dne 16795
mp 376 16796 1775
mp 390 16797 2273
intro 16798
dne 16799
mp 382 1775 16800
mp 316 16801 1775
intro 16802
mp 416 2287 16803
intro 16804
mp 419 2303 16805
intro 16806
intro 16807
mp 397 1775 2265
intro 16809
dne 16810
mp 316 16808 16811
intro 16812
mp 395 1775 1775
intro 16814
intro 16815
mp 397 1775 16816
intro 16817
dne 16818
mp 395 16813 16819
intro 16820
mp 403 1775 1775
intro 16822
intro 16823
mp 405 1775 16824
intro 16825
dne 16826
mp 400 1775 1775
intro 16828
intro 16829
mp 402 16827 16830
intro 16831
dne 16832
mp 376 16833 1775
mp 321 16834 1775
mp 398 16821 16835
intro 16836
imp 270 2211
spec 195 0 1775
spec 16838 1 16839
mp 270 16840 1775
mp 2210 16841 5679
intro 16842
mp 197 16843 5689
intro 16844
mp 340 16845 5697
intro 16846
mp 372 1775 1775
intro 16848
intro 16849
mp 402 16827 16850
intro 16851
dne 16852
mp 315 16853 1775
mp 370 16847 16854
intro 16855
mp 315 16856 6010
intro 16857
mp 6002 6009 16858
mp 321 16837 16859
intro 16860
mp 371 1775 1775
intro 16862
intro 16863
mp 405 1775 16864
intro 16865
dne 16866
mp 368 16867 1775
mp 370 16847 16868
intro 16869
mp 368 16870 5961
intro 16871
mp 5953 5960 16872
mp 376 16861 16873
intro 16874
intro 16875
gen 16876
gen 16877
gen 16878
gen 16879
mp 428 16790 16880
intro 16881
imp 315 5573
= 323 17
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 300 16888
imp 16889 89
imp 321 16890
imp 16891 89
imp 16883 16892
imp 16893 89
imp 16894 89
all 16895
spec 366 1 1775
spec 365 5 16897
imp 1586 1564
= 3613 133
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 880 16904
imp 16905 89
imp 1595 16906
imp 16907 89
imp 16899 16908
imp 16909 89
imp 16910 2331
imp 16911 89
imp 376 16912
imp 1595 16913
imp 16914 89
imp 371 16915
imp 16916 89
imp 16917 89
imp 1628 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
spec 16924 1 1775
imp 197 1487
imp 16928 89
imp 315 16929
imp 340 16929
= 17 17
imp 16932 89
imp 16894 16933
imp 16934 89
imp 346 16935
imp 321 16936
imp 16937 89
imp 16931 16938
imp 16939 89
imp 16940 89
imp 16930 16941
imp 16942 89
spec 407 17 1775
spec 16838 17 16839
mp 321 16945 1775
subst 316 17 0 1775 5179
mp 6001 16946 16947
intro 16948
dne 16949
intro 16950
mp 16930 1775 16951
= 0 5
spec 16838 5 16839
mp 346 16954 1775
mp 16953 16955 5676
intro 16956
dne 16957
intro 16958
mp 16931 1775 16959
mp 16894 1775 1775
mp 16932 16961 5179
intro 16962
intro 16963
intro 16964
mp 16937 16960 16965
intro 16966
mp 16940 16952 16967
intro 16968
mp 16943 16944 16969
intro 16970
mp 409 16927 16971
intro 16972
mp 16926 1775 16973
intro 16974
gen 16975
mp 16896 16898 16976
intro 16977
dne 16978
intro 16979
mp 270 16980 2223
intro 16981
imp 16953 89
spec 2213 5 2214
mp 9998 16984 10037
subst 197 0 5 1775 2219
mp 340 1775 16986
intro 16987
mp 16983 16985 16988
mp 346 16982 16989
mp 412 1775 16990
intro 16991
= 0 0
imp 16993 198
imp 16994 89
imp 315 16995
imp 340 16995
imp 315 16953
+ 322 0
= 16999 17
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 321 17004
imp 17005 89
imp 321 17006
imp 17007 89
imp 16998 17008
imp 17009 89
imp 17010 3591
imp 17011 89
imp 346 17012
imp 321 17013
imp 17014 89
imp 16997 17015
imp 17016 89
imp 17017 89
imp 16996 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
spec 410 0 1775
imp 16993 89
imp 16993 17025
imp 17026 89
imp 340 17027
imp 197 17027
imp 340 2210
+ 70 0
= 17031 5
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 346 17036
imp 17037 89
imp 346 17038
imp 17039 89
imp 17030 17040
imp 17041 89
imp 17042 16983
imp 17043 89
imp 270 17044
imp 346 17045
imp 17046 89
imp 17029 17047
imp 17048 89
imp 17049 89
imp 17028 17050
imp 17051 89
spec 17021 0 1775
mp 16993 1775 2219
mp 16993 17054 2219
intro 17055
intro 17056
mp 17028 1775 17057
mp 17029 1775 17057
dne 16843
intro 17060
intro 17061
mp 17046 17059 17062
intro 17063
mp 17049 17058 17064
intro 17065
mp 17052 17053 17066
intro 17067
mp 17023 17024 17068
intro 17069
mp 412 1775 17070
intro 17071
mp 198 16992 17072
intro 17073
dne 17074
mp 412 1775 17075
intro 17076
intro 16959
mp 17046 17059 17078
intro 17079
mp 17049 17058 17080
intro 17081
mp 17052 17053 17082
intro 17083
mp 17023 17024 17084
intro 17085
mp 412 1775 17086
intro 17087
mp 3838 17077 17088
intro 17089
dne 17090
gen 17091
gen 17092
mp 414 16882 17093
intro 17094
= 301 133
imp 17096 89
imp 300 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 270 17105
spec 313 5 1775
spec 17106 1 17107
mp 270 17108 2223
imp 334 89
all 17110
imp 17111 89
imp 368 2330
+ 383 5
= 17114 434
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
imp 10693 17119
imp 17120 89
imp 376 17121
imp 17122 89
imp 17113 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
spec 17126 1 1775
+ 749 1
= 17130 133
imp 17131 89
imp 10693 17132
imp 17133 89
imp 17134 17125
imp 1586 1643
= 6719 631
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
imp 1549 17141
imp 17142 89
imp 1595 17143
imp 17144 89
imp 17136 17145
imp 17146 89
imp 1555 17147
all 17148
= 301 631
imp 17150 89
imp 300 17151
imp 17152 89
imp 315 2387
= 323 887
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
imp 300 17159
imp 17160 89
imp 321 17161
imp 17162 89
imp 17154 17163
imp 17164 89
imp 17153 17165
all 17166
all 17167
spec 338 118 1775
spec 17168 17 17169
spec 17149 5 17170
spec 17135 1 17171
mp 305 17172 1775
mp 334 17129 17173
intro 17174
mp 17128 1775 17175
intro 17176
gen 17177
mp 307 1775 17178
intro 17179
dne 17180
mp 17112 1775 17181
intro 17182
gen 17183
mp 310 17109 17184
intro 17185
dne 17186
mp 365 1775 17187
intro 17188
= 5 5
imp 197 17190
+ 59 17
= 17192 17
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 192 17197
imp 17198 89
imp 270 17199
imp 17200 89
imp 17191 17201
imp 17202 89
spec 363 5 1775
intro 2923
mp 17191 1775 17205
mp 17200 17206 17061
intro 17207
mp 17203 17204 17208
intro 17209
mp 365 1775 17210
intro 17211
mp 198 17189 17212
intro 17213
dne 17214
gen 17215
gen 17216
mp 367 17095 17217
intro 17218
imp 192 270
imp 15620 17220
spec 6067 199 6068
spec 17221 17 17222
spec 6071 1 6072
mp 97 17224 2216
mp 276 17223 17225
mp 300 1775 1775
intro 17227
intro 17228
mp 304 1775 17229
intro 17230
dne 17231
mp 300 17226 17232
mp 321 16945 17233
mp 6001 17234 16947
intro 17235
dne 17236
intro 17237
mp 317 1775 17238
mp 300 1775 17232
spec 325 5 1775
mp 302 1775 1775
intro 17242
intro 17243
mp 304 1775 17244
intro 17245
dne 17246
mp 302 17241 17247
intro 17248
mp 327 17240 17249
intro 17250
intro 17251
mp 331 17239 17252
intro 17253
intro 17254
gen 17255
gen 17256
gen 17257
gen 17258
mp 339 17219 17259
intro 17260
+ 154 1
= 17262 133
imp 17263 89
imp 10693 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
= 301 434
imp 17273 89
imp 300 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
= 7 174
imp 17283 89
all 17284
imp 17285 89
+ 6134 5
= 17287 133
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
imp 17286 17292
imp 17293 89
imp 17294 89
all 17295
spec 295 1 1775
spec 294 17 17297
+ 1066 1
= 17299 434
imp 17300 89
imp 12922 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
+ 440 1
= 17310 631
imp 17311 89
imp 13009 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
spec 17318 1 1775
imp 458 17289
imp 17322 89
spec 17304 5 1775
mp 17288 16425 1775
intro 17325
mp 17323 17324 17326
intro 17327
mp 17306 17321 17328
intro 17329
mp 17320 1775 17330
intro 17331
gen 17332
mp 17290 1775 17333
intro 17334
dne 17335
intro 17336
mp 17291 1775 1775
intro 17338
intro 17339
mp 17293 1775 17340
intro 17341
dne 17342
mp 17291 17337 17343
intro 17344
mp 17286 1775 1775
intro 17346
intro 17347
mp 17293 1775 17348
intro 17349
dne 17350
mp 17286 17345 17351
intro 17352
mp 17294 17353 1775
mp 17309 1775 17354
intro 17355
gen 17356
mp 17296 17298 17357
intro 17358
dne 17359
subst 17282 199 5 14629 17360
mp 17272 1775 17361
intro 17362
gen 17363
mp 202 14612 17364
intro 17365
dne 17366
intro 17367
gen 17368
gen 17369
mp 314 17261 17370
intro 17371
= 284 174
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
imp 282 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 294 17382
all 17383
= 17287 0
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 17286 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
ind 294
+ 58 0
= 17396 0
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 276 17401
imp 17402 89
spec 17392 0 1775
* 199 0
+ 17405 0
= 17406 0
spec 17398 0 1775
* 6 0
+ 17409 0
= 17410 1
mul0 199
law 17412
add0 17405
law 17414
subst 17411 17405 0 17413 17415
mp 17407 17408 17416
intro 17417
mp 17400 15553 17418
intro 17419
mp 17403 17404 17420
intro 17421
mp 17394 17395 17422
+ 443 5
= 17424 278
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 12922 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
mp 288 1775 1775
intro 17435
intro 17436
mp 290 1775 17437
intro 17438
dne 17439
+ 14006 5
= 17441 432
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 13009 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
= 6 278
imp 17452 89
s 174
+ 17454 1
= 17455 432
imp 17456 89
all 17457
imp 17458 89
+ 443 174
= 17460 278
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 17459 17465
imp 17466 89
spec 17449 6 1775
imp 13854 89
= 8804 5
imp 17470 89
all 17471
imp 17472 89
imp 17469 17473
imp 6266 17474
spec 216 6 1775
spec 17475 278 17476
mp 9985 17477 1775
mp 17453 17478 1775
mp 17459 1775 17479
+ 283 6
= 17481 174
spec 17462 1 1775
+ 440 174
= 17484 1
s 284
s 16256
= 17487 199
refl 17486
law 17489
subst 17488 284 17 1775 17490
addS 283 5
law 17492
subst 17485 17486 174 17491 17493
mp 17482 17483 17494
intro 17495
mp 17464 17480 17496
intro 17497
mp 17467 17468 17498
intro 17499
mp 17451 1775 17500
intro 17501
+ 443 0
= 17503 278
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
imp 6058 17508
imp 17509 89
spec 17449 0 1775
spec 276 118 1775
mp 6058 1775 17512
* 278 199
+ 17514 0
= 17515 174
spec 17505 199 1775
+ 16676 0
= 17518 1
+ 283 278
= 16520 1
+ 64 1
+ 64 174
= 17522 17523
= 1 432
subst 15627 6 278 1775 15853
subst 17525 278 6 17526 1987
+ 58 6
refl 17528
law 17529
subst 17524 6 278 17527 17530
subst 17521 17481 174 17494 17531
mulS 278 1
law 17533
add0 17514
law 17535
subst 17519 17514 17520 17534 17536
subst 17519 17520 174 17532 17537
mp 17516 17517 17538
intro 17539
mp 17507 17513 17540
intro 17541
mp 17510 17511 17542
intro 17543
mp 17451 1775 17544
intro 17545
mp 17453 17502 17546
intro 17547
dne 17548
mp 17451 1775 17549
intro 17550
gen 17551
mp 287 17440 17552
intro 17553
dne 17554
intro 17555
mp 290 1775 16409
intro 17557
dne 17558
mp 282 17556 17559
mp 17434 1775 17560
intro 17561
gen 17562
mp 293 1775 17563
intro 17564
dne 17565
intro 17566
gen 17567
mp 17384 17423 17568
gen 17569
mp 296 17372 17570
intro 17571
gen 17225
mp 277 17572 17573
intro 17574
spec 204 1 1775
mp 198 17576 16843
intro 17577
gen 17578
mp 272 17575 17579
intro 17580
= 244 119
= 9783 13
imp 17583 256
= 2045 13
imp 17585 3577
all 17586
spec 46 17 1775
spec 17587 1 17588
spec 17584 118 17589
= 222 1
= 13 3439
refl 119
law 17593
subst 17592 118 5 2924 17594
subst 17591 8 119 17595 1775
mp 17582 17590 17596
mp 257 2936 17597
intro 17598
intro 17599
+ 245 5
= 246 17601
spec 6226 245 6231
+ 14625 17
+ 229 17
= 17604 17605
= 1 18
= 1 222
refl 244
law 17609
subst 17608 244 8 1775 17610
refl 8
law 17612
subst 17607 8 244 17611 17613
refl 17601
law 17615
subst 17606 244 8 17614 17616
subst 15989 248 17601 17617 1775
mp 17602 17603 17618
mp 256 17600 17619
intro 17620
= 222 25
imp 15969 17622
= 1165 8
imp 1168 17624
all 17625
= 8051 8
imp 15973 17627
all 17628
all 17629
spec 254 118 1775
spec 17630 17 17631
spec 17626 5 17632
spec 17623 1 17633
mp 249 17634 1775
mp 250 17621 17635
intro 17636
gen 17637
gen 17638
gen 17639
gen 17640
mp 265 17581 17641
intro 17642
+ 222 1
= 17644 18
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
= 248 246
s 234
+ 17651 1
= 17652 230
imp 17653 89
all 17654
imp 17655 89
s 246
+ 17657 1
= 17658 5
imp 17659 89
all 17660
imp 17661 89
= 234 1
imp 17663 89
imp 17662 17664
spec 195 248 1775
spec 17665 246 17666
s 18
+ 17668 1
= 17669 222
imp 17670 89
all 17671
imp 17672 89
s 244
+ 17674 1
= 17675 848
imp 17676 89
all 17677
imp 17678 89
* 848 848
+ 17680 434
= 17658 17681
imp 17682 89
all 17683
imp 17684 89
imp 17679 17685
s 2105
+ 17687 1
= 17688 18
imp 17689 89
all 17690
imp 17691 89
= 2109 234
imp 17693 89
all 17694
imp 17695 89
imp 17692 17696
all 17697
all 17698
spec 242 5 1775
spec 17699 1 17700
spec 240 118 17701
spec 17686 17 17702
= 8 244
imp 17704 89
= 19 222
imp 17706 89
all 17707
imp 17708 89
+ 244 1
= 17710 5
imp 17711 89
all 17712
imp 17713 89
= 18 1
imp 17715 89
= 17675 5
imp 17717 89
all 17718
imp 17719 89
imp 17716 17720
imp 17714 17721
spec 216 8 1775
spec 17722 244 17723
+ 1165 1
= 17725 5
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
= 8 1165
imp 17731 89
all 17732
imp 17733 89
imp 17730 17734
spec 212 244 1775
spec 17735 8 17736
mp 17649 17737 1775
mp 17709 17724 17738
subst 17607 8 244 1775 17613
mp 250 1775 17740
intro 17741
mp 17705 17739 17742
mp 17673 17703 17743
mp 17656 17667 17744
= 1 230
subst 17746 246 248 1775 8107
mp 17650 17745 17747
mp 89 1775 17748
intro 17749
= 6371 5
imp 17751 89
all 17752
imp 17753 89
imp 15989 89
imp 17754 17755
spec 195 246 1775
spec 17756 248 17757
s 1165
+ 17759 1
= 17760 141
imp 17761 89
all 17762
imp 17763 89
* 141 141
+ 17765 118
= 6371 17766
imp 17767 89
all 17768
imp 17769 89
imp 17764 17770
s 632
+ 17772 1
= 17773 18
imp 17774 89
all 17775
imp 17776 89
= 636 234
imp 17778 89
all 17779
imp 17780 89
imp 17777 17781
all 17782
s 4426
+ 17784 1
= 17785 18
imp 17786 89
all 17787
imp 17788 89
= 4430 234
imp 17790 89
all 17791
imp 17792 89
imp 17789 17793
all 17794
all 17795
spec 242 118 1775
spec 17796 17 17797
spec 17783 5 17798
spec 17771 1 17799
imp 250 89
imp 17591 89
= 17760 5
imp 17803 89
all 17804
imp 17805 89
imp 17802 17806
imp 17729 17807
spec 216 244 1775
spec 17808 8 17809
mp 17648 17810 1775
mp 17801 17811 1775
mp 228 17800 17812
mp 238 17758 17813
mp 249 17814 1775
mp 89 1775 17815
intro 17816
mp 17649 17750 17817
intro 17818
dne 17819
intro 17820
dne 17821
intro 17822
gen 17823
gen 17824
gen 17825
gen 17826
mp 255 17643 17827
intro 17828
+ 229 222
s 17830
+ 17831 1
= 17832 234
imp 17833 89
all 17834
imp 17835 89
= 232 17831
imp 17837 89
all 17838
imp 17839 89
+ 1166 1165
s 17841
= 6371 17842
imp 17843 89
all 17844
imp 17845 89
+ 17842 1
= 17847 5
imp 17848 89
all 17849
imp 17850 89
imp 17851 17754
imp 17846 17852
= 636 17
imp 17854 89
all 17855
imp 17856 89
= 636 5
imp 17858 89
all 17859
imp 17860 89
imp 114 17861
imp 17857 17862
all 17863
+ 245 244
s 17865
spec 131 17657 1775
spec 17864 17866 17867
spec 17853 248 17868
+ 230 1
= 17870 17830
imp 17871 89
all 17872
imp 17873 89
+ 1167 1
= 17875 5
imp 17876 89
all 17877
imp 17878 89
= 6371 6
imp 17880 89
all 17881
imp 17882 89
imp 17879 17883
spec 181 246 1775
spec 17884 17865 17885
= 134 222
imp 17887 89
all 17888
imp 17889 89
+ 229 1
= 17891 229
imp 17892 89
all 17893
imp 17894 89
+ 1166 1
= 17896 1166
imp 17897 89
all 17898
imp 17899 89
+ 1166 5
= 17875 17901
imp 17902 89
all 17903
imp 17904 89
imp 9534 17905
imp 17900 17906
+ 633 1
= 17908 633
imp 17909 89
all 17910
imp 17911 89
+ 633 17
+ 17913 1
+ 633 5
= 17914 17915
imp 17916 89
all 17917
imp 17918 89
imp 114 17919
imp 17912 17920
all 17921
+ 1162 1
= 17923 118
imp 17924 89
all 17925
imp 17926 89
+ 1162 17
+ 17928 1
= 17929 141
imp 17930 89
all 17931
imp 17932 89
imp 114 17933
imp 17927 17934
all 17935
all 17936
spec 150 245 1775
spec 17937 245 17938
spec 17922 118 17939
spec 17907 244 17940
spec 92 245 1775
mp 17895 17941 17942
= 3351 848
imp 17944 89
all 17945
imp 17946 89
spec 103 118 1775
spec 17947 17 17948
mp 17890 17943 17949
mp 17874 17886 17950
mp 17840 17869 17951
* 223 223
+ 17953 1
= 17954 234
imp 17955 89
all 17956
imp 17957 89
= 17832 17953
imp 17959 89
all 17960
imp 17961 89
* 17759 17759
= 17847 17963
imp 17964 89
all 17965
imp 17966 89
+ 17963 1
= 17968 5
imp 17969 89
all 17970
imp 17971 89
imp 17972 17851
imp 17967 17973
+ 633 632
s 17975
+ 17976 1
= 17977 17
imp 17978 89
all 17979
imp 17980 89
= 17977 5
imp 17982 89
all 17983
imp 17984 89
imp 114 17985
imp 17981 17986
all 17987
* 17674 17674
spec 131 17866 1775
spec 17988 17989 17990
spec 17974 248 17991
+ 17866 244
= 17993 17989
spec 17960 244 1775
+ 17831 222
= 17996 1
+ 118 11921
+ 118 17998
+ 11919 17999
+ 11919 18000
+ 13245 18001
+ 17 18002
+ 17 18003
+ 51 18004
= 1 17953
= 17953 1
+ 51 1681
* 18008 18008
* 3335 3335
= 18010 1
+ 11919 17998
+ 11919 18012
+ 13245 18013
+ 17 18014
+ 18008 18015
+ 133 11946
+ 11944 18017
+ 11944 18018
+ 11921 18019
+ 118 18020
+ 3335 18021
= 18022 1
+ 1681 18015
+ 51 18024
+ 3334 18021
+ 51 18026
= 18027 266
= 18026 1
+ 118 18015
+ 17 18030
+ 133 18021
+ 118 18032
= 18033 119
= 18032 1
+ 118 18014
+ 17 18036
+ 133 18020
+ 118 18038
= 18039 119
= 18038 1
+ 118 18013
+ 13245 18042
+ 133 18019
+ 11921 18044
+ 11921 1
= 18045 18046
= 18044 1
+ 118 18012
+ 11919 18049
+ 133 18018
+ 11944 18051
= 18052 11998
+ 133 11998
+ 11944 134
= 18054 18055
spec 3354 11919 3355
spec 18056 17998 18057
refl 18050
law 18059
subst 18053 18049 18000 18058 18060
spec 18056 18012 18057
subst 18048 18050 18001 18061 18062
refl 18043
law 18064
subst 18047 18042 18001 18063 18065
+ 133 18046
+ 11921 134
= 18067 18068
spec 3354 13245 3355
spec 18069 18013 18070
subst 18041 18043 18002 18066 18071
refl 18037
law 18073
subst 18040 18036 18002 18072 18074
+ 133 119
+ 118 134
= 18076 18077
spec 3354 17 3355
spec 18078 18014 18079
subst 18035 18037 18003 18075 18080
refl 18031
law 18082
subst 18034 18030 18003 18081 18083
+ 3334 1
= 18085 18077
spec 12011 118 12012
spec 18086 18015 18087
subst 18029 18031 18004 18084 18088
refl 18025
law 18090
subst 18028 18024 18004 18089 18091
+ 3335 1
+ 51 18085
= 18093 18094
spec 2092 1681 2093
spec 18095 18015 18096
subst 18023 18025 18005 18092 18097
* 51 18008
* 1681 18008
+ 18099 18100
* 51 3335
* 3334 3335
+ 18102 18103
= 18104 1
+ 18008 18100
+ 3335 18103
= 18107 18093
= 18103 1
+ 13245 11919
+ 17 18110
+ 18111 18012
+ 11921 11944
+ 118 18113
+ 18114 18018
= 18115 1
+ 18110 18012
+ 17 18117
+ 18113 18018
+ 118 18119
= 18120 119
+ 18113 1
+ 11921 11998
= 18122 18123
+ 11946 5
+ 18125 1
+ 11946 8
= 18126 18127
all 18128
spec 23 13245 1775
spec 18129 11919 18130
spec 18124 18012 18131
refl 18118
law 18133
subst 18121 18117 18014 18132 18134
+ 18114 1
+ 118 18122
= 18136 18137
spec 12011 18110 12012
spec 18138 18012 18139
subst 18116 18118 18015 18135 18140
* 17 18008
* 118 18008
+ 18142 18143
* 118 3335
* 133 3335
+ 18145 18146
= 18147 1
+ 18111 18143
+ 18114 18146
= 18150 18136
= 18146 1
+ 11919 11921
+ 118 18153
spec 18056 11921 18057
* 118 1681
+ 12130 18156
* 133 51
* 133 3334
+ 18158 18159
= 18160 1
+ 118 18156
+ 133 18159
= 18163 134
= 18159 1
+ 749 11921
+ 1540 11946
+ 1 11946
= 18167 18168
refl 18166
law 18170
subst 18169 749 11919 12318 18171
* 133 119
+ 1540 383
= 18173 18174
spec 14179 17 14180
spec 18175 118 18176
subst 18165 18166 18153 18172 18177
refl 18162
law 18179
subst 18164 18156 18153 18178 18180
+ 1 18159
= 18160 18182
spec 53 118 1775
refl 18157
law 18185
subst 18183 12130 118 18184 18186
subst 18161 18162 18154 18181 18187
* 133 266
+ 18158 383
= 18189 18190
spec 14179 51 14180
spec 18191 1681 18192
subst 18152 18157 18154 18188 18193
subst 18152 18154 18012 18155 18194
refl 18149
law 18196
subst 18151 18143 18012 18195 18197
+ 1 18146
= 18147 18199
= 18145 1
* 17 1681
+ 11324 18202
* 118 3334
+ 12130 18204
= 18205 1
+ 17 18202
+ 118 18204
= 18208 119
* 118 119
+ 11921 322
= 18210 18211
spec 12143 17 12144
spec 18212 118 18213
refl 18207
law 18215
subst 18209 18202 18110 18214 18216
+ 1 18204
= 18205 18218
refl 18203
law 18220
subst 18219 11324 17 12133 18221
subst 18206 18207 18111 18217 18222
spec 12139 1681 12145
subst 18201 18203 18111 18223 18224
refl 18144
law 18226
subst 18200 18142 18111 18225 18227
subst 18148 18149 18112 18198 18228
* 3334 1
+ 322 383
= 18230 18231
* 3439 1
+ 383 59
= 18233 18234
all 18235
spec 80 17 1775
spec 18236 118 18237
spec 18232 18008 18238
subst 18109 18144 18112 18229 18239
subst 18109 18112 18015 18141 18240
refl 18106
law 18242
subst 18108 18100 18015 18241 18243
+ 1 18103
= 18104 18245
= 18102 1
* 51 1681
+ 13416 18248
* 51 3334
+ 13416 18250
= 18251 1
+ 51 18248
+ 51 18250
= 18254 266
= 18250 1
+ 7131 8372
+ 8372 8395
= 18258 1
+ 17 8372
+ 118 8395
= 18261 119
refl 18260
law 18263
subst 18262 8372 118 10853 18264
+ 1 8395
= 18258 18266
spec 56 17 1775
refl 18257
law 18269
subst 18267 7131 17 18268 18270
subst 18259 18260 1681 18265 18271
* 51 119
+ 8372 55
= 18273 18274
spec 12724 17 12725
spec 18275 118 18276
subst 18256 18257 1681 18272 18277
refl 18253
law 18279
subst 18255 18248 1681 18278 18280
+ 1 18250
= 18251 18282
refl 18249
law 18284
subst 18283 13416 51 13431 18285
subst 18252 18253 18008 18281 18286
spec 13438 1681 13439
subst 18247 18249 18008 18287 18288
refl 18101
law 18290
subst 18246 18099 18008 18289 18291
subst 18105 18106 18016 18244 18292
* 3335 1
+ 55 18230
= 18294 18295
spec 11489 1681 11490
spec 18296 18008 18297
subst 18011 18101 18016 18293 18298
subst 18011 18016 18005 18098 18299
* 18008 17674
* 3335 223
= 18302 18294
= 223 1
+ 1681 51
+ 3334 51
= 18306 1
+ 17 2031
+ 118 266
+ 51 119
= 18309 18310
spec 11989 51 11990
spec 18311 118 18312
+ 17 2044
+ 118 2049
= 18315 119
refl 18314
law 18317
subst 18316 2044 2031 2048 18318
spec 18086 51 18087
subst 18307 18314 18308 18319 18320
subst 18307 18308 18008 18313 18321
s 1681
= 1 18306
+ 1681 0
s 18325
+ 3334 0
s 18327
= 18328 199
add0 1681
law 18330
refl 18326
law 18332
subst 18329 18325 1681 18331 18333
addS 1681 0
law 18335
subst 18307 18326 18323 18334 18336
refl 18305
law 18338
subst 18324 18305 18323 18337 18339
= 223 199
spec 2046 17 2047
refl 17674
law 18343
subst 18341 244 1681 18342 18344
subst 18304 18323 18305 18340 18345
subst 18304 18305 18008 18322 18346
refl 18301
law 18348
subst 18303 17674 18008 18347 18349
* 1 223
= 17953 18351
refl 17989
law 18353
subst 18352 17674 18008 18347 18354
subst 18007 18301 18009 18350 18355
subst 18007 18009 18005 18300 18356
subst 18006 17989 18005 18357 18354
+ 51 18015
+ 18359 1681
+ 51 18021
+ 18361 3334
= 18362 1
+ 18015 1681
+ 51 18364
+ 18021 3334
+ 51 18366
= 18367 266
= 18366 1
+ 18014 1681
+ 17 18370
+ 18020 3334
+ 118 18372
= 18373 119
= 18372 1
+ 17 18001
+ 13245 18376
+ 11921 119
+ 118 18046
= 18378 18379
+ 11946 1
+ 5 18381
= 18127 18382
all 18383
spec 34 13245 1775
spec 18384 17 18385
spec 18380 18001 18386
+ 18013 1681
+ 13245 18388
+ 18019 3334
+ 11921 18390
= 18391 18046
= 18390 1
+ 17 18000
+ 11919 18394
+ 11944 119
= 18396 12007
spec 12522 17 12523
spec 18397 18000 18398
+ 18012 1681
+ 11919 18400
+ 18018 3334
+ 11944 18402
= 18403 11998
= 18402 1
+ 17 17999
+ 11919 18406
spec 18397 17999 18398
+ 17998 1681
+ 11919 18409
+ 18017 3334
+ 11944 18411
= 18412 11998
= 18411 1
+ 17 17998
+ 118 18415
spec 18078 17998 18079
+ 11921 1681
+ 118 18418
+ 11946 3334
+ 133 18420
= 18421 134
= 18420 1
+ 11921 118
+ 17 18424
+ 11946 133
+ 118 18426
= 18427 119
= 18381 18168
spec 15 11921 1775
spec 18429 118 18430
refl 18425
law 18432
subst 18428 18424 17998 18431 18433
+ 11946 119
+ 118 18381
= 18435 18436
+ 12023 8
+ 12023 1
+ 5 18439
= 18438 18440
all 18441
spec 34 11921 1775
spec 18442 17 18443
spec 18437 118 18444
subst 18423 18425 18415 18434 18445
refl 18419
law 18447
subst 18422 18418 18415 18446 18448
+ 18017 1
+ 133 18381
= 18450 18451
+ 848 1
= 18453 3350
all 18454
spec 23 118 1775
spec 18455 11921 18456
spec 18452 1681 18457
subst 18414 18419 18416 18449 18458
subst 18414 18416 18406 18417 18459
refl 18410
law 18461
subst 18413 18409 18406 18460 18462
+ 18018 1
+ 11944 18450
= 18464 18465
+ 11151 5
+ 18467 1
= 18468 12518
all 18469
spec 23 11919 1775
spec 18470 17998 18471
spec 18466 1681 18472
subst 18405 18410 18407 18463 18473
subst 18405 18407 18394 18408 18474
refl 18401
law 18476
subst 18404 18400 18394 18475 18477
+ 18019 1
+ 11944 18464
= 18479 18480
spec 18470 18012 18471
spec 18481 1681 18482
subst 18393 18401 18395 18478 18483
subst 18393 18395 18376 18399 18484
refl 18389
law 18486
subst 18392 18388 18376 18485 18487
+ 18020 1
+ 11921 18479
= 18489 18490
spec 18129 18013 18130
spec 18491 1681 18492
subst 18375 18389 18377 18488 18493
subst 18375 18377 18003 18387 18494
refl 18371
law 18496
subst 18374 18370 18003 18495 18497
+ 18021 1
+ 118 18489
= 18499 18500
spec 12011 18014 12012
spec 18501 1681 18502
subst 18369 18371 18004 18498 18503
refl 18365
law 18505
subst 18368 18364 18004 18504 18506
+ 18361 1
+ 51 18499
= 18508 18509
spec 2092 18015 2093
spec 18510 1681 18511
subst 18363 18365 18005 18507 18512
+ 18359 244
+ 18361 222
= 18515 18508
refl 18514
law 18517
subst 18516 244 1681 18342 18518
+ 1 222
= 17996 18520
= 17831 1
+ 18015 51
+ 18021 51
= 18524 1
+ 51 18014
+ 17 18526
spec 18311 18014 18312
+ 18014 51
+ 17 18529
+ 18020 51
+ 118 18531
= 18532 119
= 18531 1
+ 51 18013
+ 13245 18535
+ 11921 266
+ 51 18046
= 18537 18538
spec 18384 51 18385
spec 18539 18013 18540
+ 18013 51
+ 13245 18542
+ 18019 51
+ 11921 18544
= 18545 18046
= 18544 1
+ 51 18012
+ 11919 18548
+ 11944 266
+ 51 11998
= 18550 18551
spec 12522 51 12523
spec 18552 18012 18553
+ 18012 51
+ 11919 18555
+ 18018 51
+ 11944 18557
= 18558 11998
= 18557 1
+ 51 17998
+ 11919 18561
spec 18552 17998 18553
+ 17998 51
+ 11919 18564
+ 18017 51
+ 11944 18566
= 18567 11998
= 18566 1
+ 51 11921
+ 118 18570
spec 3349 11921 3356
+ 11921 51
+ 118 18573
+ 11946 51
+ 133 18575
= 18576 134
spec 18429 51 18430
refl 18574
law 18579
subst 18577 18573 18570 18578 18580
spec 18452 51 18457
subst 18569 18574 18571 18581 18582
subst 18569 18571 18561 18572 18583
refl 18565
law 18585
subst 18568 18564 18561 18584 18586
spec 18466 51 18472
subst 18560 18565 18562 18587 18588
subst 18560 18562 18548 18563 18589
refl 18556
law 18591
subst 18559 18555 18548 18590 18592
spec 18481 51 18482
subst 18547 18556 18549 18593 18594
subst 18547 18549 18535 18554 18595
refl 18543
law 18597
subst 18546 18542 18535 18596 18598
spec 18491 51 18492
subst 18534 18543 18536 18599 18600
subst 18534 18536 18526 18541 18601
refl 18530
law 18603
subst 18533 18529 18526 18602 18604
spec 18501 51 18502
subst 18525 18530 18527 18605 18606
subst 18525 18527 18359 18528 18607
s 18015
= 1 18524
+ 18015 0
s 18611
+ 18021 0
s 18613
= 18614 199
add0 18015
law 18616
refl 18612
law 18618
subst 18615 18611 18015 18617 18619
addS 18015 0
law 18621
subst 18525 18612 18609 18620 18622
refl 18523
law 18624
subst 18610 18523 18609 18623 18625
= 17831 199
= 17830 1
+ 11919 18153
+ 13245 18629
+ 18630 1681
+ 11944 11946
+ 11944 18632
+ 11921 18633
+ 18634 3334
= 18635 1
+ 17 18013
+ 13245 18637
spec 18380 18013 18386
+ 18629 1681
+ 13245 18640
+ 18633 3334
+ 11921 18642
= 18643 18046
= 18642 1
+ 17 18012
+ 11919 18646
spec 18397 18012 18398
+ 18153 1681
+ 11919 18649
+ 18632 3334
+ 11944 18651
= 18652 11998
= 18651 1
+ 11919 18415
spec 18397 17998 18398
+ 11919 18418
+ 11944 18420
= 18658 11998
refl 18657
law 18660
subst 18659 18418 18415 18446 18661
+ 18632 1
+ 11944 18381
= 18663 18664
spec 18470 11921 18471
spec 18665 1681 18666
subst 18654 18657 18655 18662 18667
subst 18654 18655 18646 18656 18668
refl 18650
law 18670
subst 18653 18649 18646 18669 18671
+ 18633 1
+ 11944 18663
= 18673 18674
spec 18470 18153 18471
spec 18675 1681 18676
subst 18645 18650 18647 18672 18677
subst 18645 18647 18637 18648 18678
refl 18641
law 18680
subst 18644 18640 18637 18679 18681
+ 18634 1
+ 11921 18673
= 18683 18684
spec 18129 18629 18130
spec 18685 1681 18686
subst 18636 18641 18638 18682 18687
subst 18636 18638 18015 18639 18688
+ 18630 244
+ 18634 222
= 18691 18683
refl 18690
law 18693
subst 18692 244 1681 18342 18694
= 17830 18520
= 229 1
* 1681 1681
* 3334 3334
= 18699 1
+ 18110 18153
spec 18124 18153 18131
+ 18202 18156
+ 18204 18159
= 18704 1
+ 18110 18156
+ 18113 18159
= 18707 18122
refl 18706
law 18709
subst 18708 18156 18153 18178 18710
= 18704 18182
refl 18703
law 18713
subst 18712 18202 18110 18214 18714
subst 18705 18706 18701 18711 18715
spec 18232 1681 18238
subst 18700 18703 18701 18716 18717
subst 18700 18701 18630 18702 18718
* 1681 244
* 3334 222
= 18721 18230
refl 18720
law 18723
subst 18722 244 1681 18342 18724
* 1 222
= 229 18726
refl 245
law 18728
subst 18727 244 1681 18342 18729
subst 18697 18720 18698 18725 18730
subst 18697 18698 18630 18719 18731
refl 17865
law 18733
subst 18696 245 18630 18732 18734
subst 18628 18690 18631 18695 18735
subst 18628 18631 18015 18689 18736
refl 17866
law 18738
subst 18627 17865 18015 18737 18739
subst 18522 18609 18523 18626 18740
subst 18522 18523 18359 18608 18741
refl 17993
law 18743
subst 18521 17866 18359 18742 18744
subst 17997 18514 18360 18519 18745
subst 17997 18360 18005 18513 18746
subst 17997 18005 17989 18358 18747
mp 17994 17995 18748
intro 18749
mp 17962 17992 18750
+ 233 1
= 18752 234
imp 18753 89
all 18754
imp 18755 89
= 17954 233
imp 18757 89
all 18758
imp 18759 89
= 17968 245
imp 18761 89
all 18762
imp 18763 89
+ 245 1
= 18765 5
imp 18766 89
all 18767
imp 18768 89
imp 18769 17972
imp 18764 18770
* 17772 17772
+ 18772 1
= 18773 17
imp 18774 89
all 18775
imp 18776 89
= 18773 5
imp 18778 89
all 18779
imp 18780 89
imp 114 18781
imp 18777 18782
all 18783
spec 131 17989 1775
spec 18784 247 18785
spec 18771 248 18786
= 17760 244
imp 18788 89
all 18789
imp 18790 89
* 244 5
= 17968 18792
imp 18793 89
all 18794
imp 18795 89
imp 17806 18796
imp 18791 18797
= 17773 222
imp 18799 89
all 18800
imp 18801 89
* 17772 17
+ 18803 1
* 222 5
= 18804 18805
imp 18806 89
all 18807
imp 18808 89
imp 114 18809
imp 18802 18810
all 18811
s 1161
+ 18813 1
= 18814 118
imp 18815 89
all 18816
imp 18817 89
* 18813 17
+ 18819 1
= 18820 154
imp 18821 89
all 18822
imp 18823 89
imp 114 18824
imp 18818 18825
all 18826
all 18827
spec 163 17674 1775
spec 18828 8 18829
spec 18812 17674 18830
spec 18798 8 18831
mp 228 18832 1775
mp 228 18833 1775
mp 18760 18787 18834
= 18765 17601
imp 18836 89
all 18837
imp 18838 89
spec 103 247 1775
spec 18839 5 18840
mp 18756 18835 18841
mp 17958 18751 18842
mp 17836 17952 18843
intro 18844
gen 18845
gen 18846
gen 18847
gen 18848
mp 243 17829 18849
intro 18850
spec 10032 1 10033
spec 12899 5 18852
spec 10373 1 10374
mp 114 18854 1775
mp 193 18855 1775
mp 192 18853 18856
mp 210 18857 1775
mp 10026 10027 18858
intro 18859
dne 18860
intro 18861
intro 18862
gen 18863
gen 18864
mp 221 18851 18865
intro 18866
mp 198 17576 1775
= 433 118
imp 18869 89
all 18870
imp 18871 89
spec 18870 1 1775
+ 432 5
= 18874 1
= 1 139
refl 141
law 18877
subst 18876 141 17 1775 18878
subst 316 17 141 18879 5179
= 18874 134
+ 51 9783
+ 118 199
+ 133 6
= 1 18884
= 18884 1
+ 133 2088
= 18887 1
+ 51 3439
= 18889 266
spec 2046 1 2047
refl 18310
law 18892
subst 18890 119 9783 18891 18893
spec 3349 1 3356
subst 18888 18310 18882 18894 18895
= 18884 134
refl 18883
law 18898
subst 18897 199 266 7788 18899
subst 18886 18309 18882 18896 18900
subst 18885 18883 18882 18901 18899
+ 2031 1
+ 2075 5
= 18904 1
spec 2087 1 2094
subst 18905 18310 18882 18894 18906
= 18874 13
refl 558
law 18909
subst 18908 278 2031 2068 18910
subst 18875 18903 18882 18907 18911
subst 18875 18882 18883 18902 18912
subst 18881 199 5 14629 18913
subst 18875 141 17 18880 18914
mp 12894 18873 18915
intro 18916
mp 18872 1775 18917
intro 18918
gen 18919
mp 202 18868 18920
intro 18921
dne 18922
mp 12897 1775 18923
intro 18924
= 118 119
= 1 2052
refl 2895
law 18928
subst 18927 2895 17 14249 18929
subst 18926 0 1 5679 18930
subst 1492 25 5 1775 18931
mp 37 1775 18932
intro 18933
dne 18934
mp 12897 1775 18935
intro 18936
mp 198 18925 18937
intro 18938
dne 18939
mp 12897 1775 18940
intro 18941
gen 18942
mp 113 1775 18943
intro 18944
dne 18945
intro 18946
intro 18947
gen 18948
gen 18949
mp 217 18867 18950
intro 18951
imp 192 89
= 8 174
imp 18954 89
all 18955
imp 18956 89
imp 18953 18957
all 18958
imp 212 18959
all 18960
imp 97 89
imp 18962 15526
all 18963
ind 212
mp 97 1775 2216
intro 18966
dne 18967
intro 18968
gen 18969
mp 18964 18965 18970
= 25 278
imp 18972 89
all 18973
imp 18974 89
spec 181 1 1775
spec 180 17 18976
imp 15584 760
spec 18978 1 1775
imp 929 6086
spec 181 17 1775
spec 18980 1 18981
mp 127 18982 1775
subst 6062 199 5 14629 18983
mp 12897 1775 18984
intro 18985
mp 718 18979 18986
mp 710 18977 18987
subst 15580 199 5 14629 18988
mp 18975 1775 18989
intro 18990
gen 18991
mp 202 18868 18992
intro 18993
dne 18994
mp 18957 1775 18995
intro 18996
spec 97 6 1775
subst 15509 0 1 5679 18998
mp 18957 1775 18999
intro 19000
mp 198 18997 19001
intro 19002
dne 19003
intro 19004
gen 19005
intro 19006
gen 19007
mp 18961 18971 19008
mp 213 18952 19009
intro 19010
= 199 0
imp 19012 89
= 6 199
imp 19014 89
all 19015
imp 19016 89
imp 19013 19017
imp 204 19018
all 19019
= 0 199
imp 19021 89
all 19022
imp 19023 89
imp 17025 19024
ind 204
intro 17054
dne 19027
intro 19028
mp 19025 19026 19029
= 199 199
spec 19015 1 1775
refl 199
law 19033
mp 19031 19032 19034
intro 19035
intro 19036
intro 19037
gen 19038
mp 19020 19030 19039
mp 205 19011 19040
intro 19041
mp 192 18853 1775
spec 116 1 1775
spec 115 5 19044
subst 341 5 1 1775 2923
mp 5573 19045 19046
mp 210 19043 19047
mp 10026 10027 19048
intro 19049
intro 19050
gen 19051
gen 19052
mp 196 19042 19053
intro 19054
nz 1
law 19056
+ 5 199
= 19058 2906
+ 1 6
= 19060 2917
= 6 0
imp 19061 19062
+ 1 174
= 19064 13
= 174 5
imp 19065 19066
all 19067
spec 46 199 1775
spec 19068 0 19069
spec 19063 5 19070
+ 17 6
= 19072 1
= 1 2895
refl 2906
law 19075
subst 19074 2906 5 13862 19076
subst 13839 5 2906 19077 1775
+ 17 2088
= 19079 1
spec 2035 1 2041
subst 19080 2090 13836 13847 19081
= 19072 25
refl 19058
law 19084
subst 19083 199 266 7788 19085
subst 19073 12754 13836 19082 19086
subst 19073 13836 7 13877 19087
subst 19073 7 2906 19078 19088
mp 19059 19071 19089
mp 19012 19057 19090
mp 89 1775 19091
intro 19092
gen 19093
mp 185 1775 19094
intro 19095
dne 19096
intro 19097
gen 19098
mp 188 19055 19099
intro 19100
spec 6116 1 1775
= 2012 199
= 1 141
refl 25
law 19105
subst 19104 25 5 1775 19106
subst 341 5 25 19107 2923
= 2012 1
+ 51 42
s 25
s 141
= 1 19112
= 19112 1
+ 42 51
+ 2027 51
= 19116 1
+ 1 13840
spec 12755 17 12757
+ 1 13856
+ 5 2044
= 19121 8
refl 19120
law 19123
subst 19122 13856 13840 14244 19124
+ 2027 1
= 19126 2037
spec 22 17 11270
spec 19127 51 19128
subst 19117 19120 19118 19125 19129
subst 19117 19118 19110 19119 19130
s 42
= 1 19116
+ 42 0
s 19134
+ 2027 0
s 19136
= 19137 199
add0 42
law 19139
refl 19135
law 19141
subst 19138 19134 42 19140 19142
addS 42 0
law 19144
subst 19117 19135 19132 19143 19145
refl 19115
law 19147
subst 19133 19115 19132 19146 19148
= 19112 199
spec 9784 1 9785
refl 19111
law 19152
subst 19150 25 42 19151 19153
subst 19114 19132 19115 19149 19154
subst 19114 19115 19110 19131 19155
subst 19113 19111 19110 19156 19153
= 2074 1
= 2078 266
refl 2034
law 19160
subst 19159 25 42 19151 19161
= 18903 18310
spec 2092 17 2093
spec 19163 1 19164
subst 19158 2034 19110 19162 19165
= 2012 13
refl 175
law 19168
subst 19167 174 13840 14259 19169
subst 19109 13848 19110 19166 19170
subst 19109 19110 19111 19157 19171
subst 19103 25 5 19108 19172
mp 176 19102 19173
intro 19174
mp 6118 1775 19175
intro 19176
gen 19177
mp 113 1775 19178
intro 19179
dne 19180
intro 19181
gen 19182
gen 19183
mp 182 19101 19184
intro 19185
spec 136 1 1775
+ 119 5
= 19188 18
= 12009 119
= 3439 118
imp 19190 19191
= 9470 8
= 9469 5
imp 19193 19194
all 19195
spec 40 119 1775
spec 19196 17 19197
spec 19192 5 19198
+ 3439 17
= 19200 1
+ 1 2027
+ 139 5
= 1 19203
= 19203 1
+ 17 133
+ 19206 5
= 19207 1
+ 5 9783
spec 32 118 11564
+ 17 3439
= 19211 25
refl 2037
law 19213
subst 19212 119 9783 18891 19214
+ 19206 1
+ 17 134
= 19216 19217
spec 11227 118 11228
spec 19218 1 19219
subst 19208 2037 19209 19215 19220
subst 19208 19209 19202 19210 19221
= 19203 13
refl 165
law 19224
subst 19223 141 2027 2081 19225
subst 19205 19126 19202 19222 19226
subst 19204 165 19202 19227 19225
+ 9783 5
+ 3300 17
= 19230 1
+ 1 141
+ 5 139
= 19233 8
refl 19232
law 19235
subst 19234 141 2027 2081 19236
+ 3300 1
= 19238 11709
spec 22 118 11270
spec 19239 5 19240
subst 19231 19232 19202 19237 19241
= 19200 42
refl 19188
law 19244
subst 19243 119 9783 18891 19245
subst 19201 19229 19202 19242 19246
subst 19201 19202 165 19228 19247
subst 19201 165 18 1775 19248
mp 19189 19199 19249
mp 120 19187 19250
intro 19251
mp 138 1775 19252
intro 19253
gen 19254
mp 168 1775 19255
intro 19256
dne 19257
intro 19258
gen 19259
gen 19260
gen 19261
mp 173 19186 19262
intro 19263
* 434 118
+ 19265 1
= 19266 152
imp 19267 89
all 19268
imp 19269 89
* 631 133
+ 19271 1
= 19272 19265
imp 19273 89
all 19274
imp 19275 89
+ 11917 383
+ 19265 19277
= 19278 152
spec 19274 19277 1775
+ 11942 64
+ 19271 19281
= 19282 6267
= 1 8051
refl 848
law 19285
subst 19284 848 133 1775 19286
subst 1643 133 848 19287 3912
* 8051 5
+ 11942 19289
+ 19271 19290
* 8051 1
= 19291 19292
= 1 3439
subst 19294 119 17 1775 17594
subst 316 17 119 19295 5179
= 19291 1
+ 11917 12057
+ 6292 19298
+ 64 19299
* 848 119
* 8051 3439
= 1 19302
= 19302 1
+ 5 434
* 19305 9783
+ 17 631
* 19307 3300
= 19308 1
+ 64 11917
+ 6292 12057
+ 19310 19311
+ 11941 11942
* 133 631
+ 11171 19314
+ 19313 19315
= 19316 1
+ 11917 19311
+ 64 19318
+ 11942 19315
+ 11941 19320
= 19321 11960
+ 11942 11198
+ 11171 13280
= 19323 19324
spec 14303 6292 14304
spec 19325 12057 19326
refl 19319
law 19328
subst 19322 19318 19299 19327 19329
+ 19313 1
+ 11941 13280
= 19331 19332
spec 12077 11917 12078
spec 19333 19311 19334
subst 19317 19319 19300 19330 19335
* 5 9783
* 434 9783
+ 19337 19338
* 17 3300
* 631 3300
+ 19340 19341
= 19342 1
+ 19310 19338
+ 19313 19341
= 19345 19331
= 19341 1
+ 2317 19265
+ 5835 19271
= 19349 1
+ 6292 19265
+ 11171 19271
= 19352 11198
spec 11773 118 11774
refl 19351
law 19355
subst 19353 19265 12057 19354 19356
+ 1 19271
= 19349 19358
refl 19348
law 19360
subst 19359 2317 6292 11775 19361
subst 19350 19351 19311 19357 19362
* 631 8
+ 5835 1602
= 19364 19365
* 887 8
+ 5852 2374
= 19367 19368
all 19369
spec 74 434 1775
spec 19370 1 19371
spec 19366 118 19372
subst 19347 19348 19311 19363 19373
refl 19344
law 19375
subst 19346 19338 19311 19374 19376
+ 1 19341
= 19342 19378
= 19340 1
+ 59 11917
+ 69 11942
= 19382 14123
refl 19381
law 19384
subst 19383 59 64 13336 19385
spec 11338 1 11339
spec 72 118 19387
subst 19380 19381 19310 19386 19388
refl 19339
law 19390
subst 19379 19337 19310 19389 19391
subst 19343 19344 19312 19377 19392
* 19307 1
+ 70 1602
= 19394 19395
* 141 1
+ 322 59
= 19397 19398
all 19399
spec 80 5 1775
spec 19400 434 19401
spec 19396 9783 19402
subst 19309 19339 19312 19393 19403
subst 19309 19312 19300 19336 19404
* 19305 119
* 19307 3439
= 19407 19394
refl 19406
law 19409
subst 19408 119 9783 18891 19410
* 1 3439
= 19302 19412
spec 11431 5 11432
refl 19301
law 19415
subst 19413 848 19305 19414 19416
subst 19304 19406 19306 19411 19417
subst 19304 19306 19300 19405 19418
subst 19303 19301 19300 19419 19416
+ 6292 11917
+ 64 19421
+ 12057 19422
+ 11171 11942
+ 11941 19424
+ 19314 19425
= 19426 1
+ 12057 19421
+ 64 19428
+ 19314 19424
+ 11941 19430
= 19431 11960
= 19430 1
+ 12057 11917
+ 6292 19434
+ 19314 11942
+ 11171 19436
= 19437 11198
+ 19314 1
+ 1 19314
= 19439 19440
spec 15 12057 1775
spec 19441 11917 19442
refl 19435
law 19444
subst 19438 19434 19298 19443 19445
+ 19314 11198
+ 11171 19439
= 19447 19448
* 434 887
+ 19450 8
+ 19450 1
+ 5 19452
= 19451 19453
all 19454
spec 34 12057 1775
spec 19455 6292 19456
spec 19449 11917 19457
subst 19433 19435 19299 19446 19458
refl 19429
law 19460
subst 19432 19428 19299 19459 19461
+ 19314 11960
+ 11941 19439
= 19463 19464
spec 19455 64 19456
spec 19465 19421 19466
subst 19427 19429 19300 19462 19467
* 848 1
+ 11917 19469
+ 12057 19470
+ 19314 19290
= 19472 19439
= 19290 1
+ 64 6292
+ 11917 19475
+ 11941 11171
+ 11942 19477
= 19478 1
+ 11917 6292
+ 64 19480
+ 11942 11171
+ 11941 19482
= 19483 11960
spec 14124 6292 14125
refl 19481
law 19486
subst 19484 19480 19421 19485 19487
+ 11942 11960
= 19489 19332
spec 14303 64 14304
spec 19490 6292 19491
subst 19479 19481 19422 19488 19492
= 19290 13280
= 19289 1
* 19305 1
* 19307 5
= 19497 1
+ 59 2317
+ 69 5835
= 19500 1
+ 64 2317
+ 11941 5835
= 19503 11960
refl 19502
law 19505
subst 19504 2317 6292 11775 19506
= 19500 11779
refl 19499
law 19509
subst 19508 59 64 13336 19510
subst 19501 19502 19475 19507 19511
spec 19396 1 19402
subst 19498 19499 19475 19512 19513
= 19289 64
refl 19469
law 19516
subst 19515 848 19305 19414 19517
subst 19495 19496 19475 19514 19518
refl 19470
law 19520
subst 19494 19469 19475 19519 19521
subst 19474 19476 19422 19493 19522
refl 19471
law 19524
subst 19473 19470 19422 19523 19525
+ 1 19290
= 19291 19527
+ 19265 19470
refl 19529
law 19530
subst 19528 19265 12057 19354 19531
subst 19297 19471 19423 19526 19532
subst 19297 19423 19300 19468 19533
subst 19297 19300 19301 19420 19534
subst 19293 119 17 19296 19535
subst 19283 848 133 19288 19536
mp 19279 19280 19537
intro 19538
mp 19276 1775 19539
intro 19540
gen 19541
mp 122 1775 19542
intro 19543
dne 19544
mp 19270 1775 19545
intro 19546
gen 19547
mp 137 1775 19548
intro 19549
dne 19550
intro 19551
intro 19552
gen 19553
gen 19554
gen 19555
gen 19556
mp 164 19264 19557
intro 19558
+ 2105 1
= 19560 139
imp 19561 89
all 19562
imp 19563 89
+ 7978 1
= 19565 2105
imp 19566 89
all 19567
imp 19568 89
+ 2105 8
= 19570 139
spec 19567 8 1775
+ 7978 18
= 19573 9783
+ 8051 1
= 19573 19575
= 19573 1
+ 118 434
+ 5 19578
+ 1 19579
+ 848 119
+ 8051 3439
= 1 19582
= 19582 1
+ 19305 9783
+ 19307 3300
= 19586 1
+ 1 19578
+ 5 19588
spec 32 19578 11564
+ 434 9783
+ 5 19591
+ 631 3300
+ 17 19593
= 19594 25
= 19593 1
+ 1 2105
+ 5 7978
= 19598 8
spec 11431 118 11432
refl 19597
law 19601
subst 19599 2105 19578 19600 19602
+ 631 8
+ 5 3422
= 19604 19605
+ 887 8
+ 5 7321
= 19607 19608
all 19609
spec 34 434 1775
spec 19610 1 19611
spec 19606 118 19612
subst 19596 19597 19588 19603 19613
refl 19592
law 19615
subst 19595 19591 19588 19614 19616
+ 19307 1
+ 17 3422
= 19618 19619
spec 11227 434 11228
spec 19620 9783 19621
subst 19587 19592 19589 19617 19622
subst 19587 19589 19580 19590 19623
+ 19305 119
+ 19307 3439
= 19626 19618
refl 19625
law 19628
subst 19627 119 9783 18891 19629
+ 1 3439
= 19582 19631
refl 19581
law 19633
subst 19632 848 19305 19414 19634
subst 19584 19625 19585 19630 19635
subst 19584 19585 19580 19624 19636
subst 19583 19581 19580 19637 19634
+ 19578 13
+ 133 631
+ 19640 11279
= 19641 1
+ 1 19305
+ 118 19643
+ 5 19307
+ 133 19645
= 19646 1
+ 118 19305
+ 1 19648
+ 133 19307
+ 5 19650
= 19651 8
+ 133 25
= 19653 19217
spec 3354 5 3355
spec 19654 434 19655
refl 19649
law 19657
subst 19652 19648 19579 19656 19658
spec 11710 19305 11711
subst 19647 19649 19580 19659 19660
+ 434 13
+ 118 19662
+ 631 11279
+ 133 19664
= 19665 134
= 19664 1
+ 1 848
+ 5 8051
= 19669 8
refl 19668
law 19671
subst 19670 848 19305 19414 19672
spec 19606 5 19612
subst 19667 19668 19643 19673 19674
refl 19663
law 19676
subst 19666 19662 19643 19675 19677
+ 19640 1
+ 133 3422
= 19679 19680
spec 18455 434 18456
spec 19681 13 19682
subst 19642 19663 19644 19678 19683
subst 19642 19644 19580 19661 19684
+ 19578 8
+ 19640 18
= 19687 19679
refl 19686
law 19689
subst 19688 8 13 11510 19690
+ 1 18
= 19573 19692
refl 19570
law 19694
subst 19693 2105 19578 19600 19695
subst 19577 19686 19639 19691 19696
subst 19577 19639 19580 19685 19697
subst 19577 19580 19581 19638 19698
subst 19576 119 17 19296 19699
subst 19574 848 133 19288 19700
mp 19571 19572 19701
intro 19702
mp 19569 1775 19703
intro 19704
gen 19705
mp 122 1775 19706
intro 19707
dne 19708
mp 19564 1775 19709
intro 19710
gen 19711
mp 137 1775 19712
intro 19713
dne 19714
intro 19715
intro 19716
gen 19717
gen 19718
gen 19719
gen 19720
mp 151 19559 19721
intro 19722
= 11708 17
spec 6104 8 1775
+ 434 18
= 19726 1
= 19726 13
= 1 9469
subst 19729 3439 118 1775 9608
subst 2330 118 3439 19730 2920
+ 1 3300
+ 9469 5
= 1 19733
= 19733 1
+ 3259 5
= 19736 1
+ 5 2045
spec 32 133 11564
+ 17 848
= 19740 25
spec 3360 1 3361
refl 11709
law 19743
subst 19741 134 2045 19742 19744
+ 17 3351
= 3260 19746
spec 11227 133 11228
spec 19747 1 19748
subst 19737 11709 19738 19745 19749
subst 19737 19738 19732 19739 19750
= 19733 13
spec 3360 5 3361
refl 12009
law 19754
subst 19752 3439 3300 19753 19755
subst 19735 19238 19732 19751 19756
subst 19734 12009 19732 19757 19755
+ 133 13
+ 434 11279
= 19760 1
+ 5 9469
= 19762 8
refl 19631
law 19764
subst 19763 3439 3300 19753 19765
all 19606
spec 34 133 1775
spec 19767 1 19768
spec 3353 5 19769
subst 19761 19631 19732 19766 19770
= 19726 3351
refl 11708
law 19773
subst 19772 8 13 11510 19774
subst 19727 19759 19732 19771 19775
subst 19727 19732 12009 19758 19776
subst 19728 3439 118 19731 19777
subst 19727 119 17 19296 19778
mp 19724 19725 19779
intro 19780
mp 6106 1775 19781
intro 19782
gen 19783
mp 122 1775 19784
intro 19785
dne 19786
mp 10809 1775 19787
intro 19788
gen 19789
mp 122 1775 19790
intro 19791
dne 19792
intro 19793
intro 19794
gen 19795
gen 19796
gen 19797
mp 132 19723 19798
intro 19799
= 2906 1
spec 112 0 1775
subst 2908 5 1 1775 13862
mp 19801 19802 19803
intro 19804
intro 19805
gen 19806
gen 19807
mp 117 19800 19808
intro 19809
= 7760 199
spec 106 51 1775
= 1 6
subst 19813 199 266 7788 19034
subst 7765 266 199 19814 7762
mp 19811 19812 19815
intro 19816
gen 19817
mp 109 19810 19818
intro 19819
= 8 8
spec 100 1 1775
mp 19821 19822 17613
intro 19823
gen 19824
gen 19825
mp 104 19820 19826
intro 19827
spec 95 1 1775
mp 3 19829 7801
intro 19830
gen 19831
mp 98 19828 19832
intro 19833
= 2917 1
spec 90 0 1775
mp 19835 19836 7770
intro 19837
gen 19838
mp 93 19834 19839
intro 19840
* 69 199
* 5 199
* 17 19843
= 19842 19844
imp 84 19845
all 19846
* 59 0
* 1 0
* 5 19849
= 19848 19850
ind 84
* 69 0
= 19853 1
* 5 0
* 17 0
= 19856 70
= 1 19855
mul0 1
law 19859
refl 19849
law 19861
subst 19858 19849 0 19860 19862
refl 19855
law 19864
subst 19857 0 19849 19863 19865
= 1 19856
mul0 5
law 19868
subst 19867 19855 0 19869 19865
subst 2210 19855 19850 19866 19870
mul0 59
law 19872
subst 19854 0 19850 19871 19873
mp 19851 19852 19874
* 749 6
= 19876 1
+ 82 69
* 749 5
+ 19879 749
= 19880 1
+ 83 69
+ 14552 749
= 19883 1
+ 59 5
* 17 19885
+ 69 17
* 118 19887
= 19888 322
* 17 6
= 1 19890
mulS 5 1
law 19892
refl 19843
law 19894
subst 19891 19843 19885 19893 19895
refl 19886
law 19897
subst 19889 19885 19843 19896 19898
= 1 19888
* 118 301
+ 14552 322
= 19901 19902
spec 12143 59 12144
spec 19903 5 19904
subst 19900 19886 19882 19905 19898
subst 19884 19886 19844 19899 19906
= 19880 13641
refl 19878
law 19909
subst 19908 82 83 1775 19910
subst 19881 19882 19844 19907 19911
mulS 69 1
law 19913
subst 19877 19878 19844 19912 19914
intro 19915
gen 19916
mp 19847 19875 19917
gen 19918
gen 19919
mp 87 19841 19920
intro 19921
= 18792 1
* 1 18
* 5 244
= 19925 1
+ 13248 64
+ 11917 11941
= 19928 1
+ 70 64
+ 154 11941
= 19931 17262
spec 66 1 1775
spec 65 5 19933
refl 19930
law 19935
subst 19932 64 59 19934 19936
+ 1 11941
= 19928 19938
spec 65 17 19933
refl 19927
law 19941
subst 19939 13248 70 19940 19942
subst 19929 19930 77 19937 19943
* 5 119
+ 11917 59
= 19945 19946
spec 73 17 11375
spec 19947 5 19948
subst 19926 19927 77 19944 19949
* 244 1
* 1 244
= 19951 19952
spec 66 18 1775
spec 19953 1 19954
subst 19923 19924 77 19950 19955
gen 19956
gen 19957
gen 19958
mp 81 19922 19959
intro 19960
* 17 19058
* 17 199
+ 69 19963
= 19962 19964
imp 72 19965
all 19966
* 5 2917
+ 59 19855
= 19968 19969
ind 72
* 17 2906
= 19972 1
= 69 1
+ 59 0
+ 69 0
= 19976 301
refl 19975
law 19978
subst 19977 0 19855 19870 19979
= 1 19976
add0 59
law 19982
subst 19981 19975 59 19983 19979
subst 19974 19975 19969 19980 19984
= 19972 70
refl 19968
law 19987
subst 19986 2917 1 7770 19988
subst 19973 59 19969 19985 19989
mp 19970 19971 19990
* 118 19072
= 19992 1
* 17 9
* 118 17668
= 19995 1
+ 68 17
* 118 18
+ 19998 118
= 19999 1
+ 71 17
+ 749 154
+ 20002 118
= 20003 1
+ 70 17
+ 69 20005
+ 154 118
+ 749 20007
= 20008 17130
* 118 6
= 1 20010
mulS 17 1
law 20012
refl 19963
law 20014
subst 20011 19963 20005 20013 20015
refl 20006
law 20017
subst 20009 20005 19963 20016 20018
+ 20002 1
+ 749 17262
= 20020 20021
+ 1540 5
+ 20023 1
+ 1540 8
= 20024 20025
all 20026
spec 23 69 1775
spec 20027 70 20028
spec 20022 17 20029
subst 20004 20006 19964 20019 20030
= 19999 9783
refl 19997
law 20033
subst 20032 68 71 1775 20034
subst 20000 20001 19964 20031 20035
mulS 17 8
law 20037
subst 19996 19997 19964 20036 20038
= 19992 322
addS 5 1
law 20041
refl 19962
law 20043
subst 20040 19058 9 20042 20044
subst 19993 19994 19964 20039 20045
intro 20046
gen 20047
mp 19967 19991 20048
gen 20049
gen 20050
mp 75 19961 20051
intro 20052
= 19843 15403
imp 65 20054
all 20055
= 19849 48
ind 65
= 19855 1
* 0 5
= 1 20060
spec 49 1 1775
refl 48
law 20063
subst 20061 48 0 20062 20064
subst 20059 0 48 20065 19860
mp 20057 20058 20066
= 19890 1
= 19887 1
+ 64 5
* 6 17
= 1 20071
spec 62 1 1775
spec 61 5 20073
refl 15403
law 20075
subst 20072 15403 20070 20074 20076
= 19887 42
refl 19885
law 20079
subst 20078 59 64 1775 20080
subst 20069 20070 15403 20077 20081
subst 20068 19885 15403 20082 19893
intro 20083
gen 20084
mp 20056 20067 20085
gen 20086
mp 67 20053 20087
intro 20088
* 6 199
+ 19843 199
= 20090 20091
imp 61 20092
all 20093
+ 19849 0
= 17405 20095
ind 61
= 17409 1
+ 19855 0
= 1 20099
add0 19849
law 20101
refl 20095
law 20103
subst 20100 20095 19849 20102 20104
subst 2210 19849 20095 20105 19863
subst 20098 0 20095 20106 17413
mp 20096 20097 20107
* 174 6
= 20109 1
+ 6131 174
= 20111 1
+ 60 6
+ 69 5
+ 20114 174
= 20115 1
+ 60 5
s 20117
+ 20114 17
s 20119
= 20120 1
+ 19885 1
s 20122
+ 19887 5
s 20124
= 20125 1
+ 19885 199
+ 19887 6
= 20128 19060
refl 20127
law 20130
subst 20129 19885 19843 19896 20131
= 1 20128
addS 19885 1
law 20134
subst 20133 20127 20123 20135 20131
subst 20126 20127 20091 20132 20136
= 20120 199
+ 20114 1
+ 301 5
= 20139 20140
+ 831 1
+ 17130 5
= 20142 20143
all 20144
spec 29 59 1775
spec 20145 1 20146
spec 20141 5 20147
refl 20118
law 20149
subst 20138 20117 20122 20148 20150
subst 20121 20123 20091 20137 20151
addS 60 5
law 20153
subst 20116 20118 20091 20152 20154
= 20111 19064
subst 20156 58 60 1775 17530
subst 20112 20113 20091 20155 20157
mulS 6 1
law 20159
subst 20110 17528 20091 20158 20160
intro 20161
gen 20162
mp 20094 20108 20163
gen 20164
mp 63 20089 20165
intro 20166
* 51 199
= 20168 199
imp 56 20169
all 20170
* 51 0
= 20172 0
ind 56
mul0 51
law 20175
mp 20173 20174 20176
* 51 6
= 20178 1
+ 55 51
+ 543 51
= 20181 1
+ 55 0
s 20183
+ 543 0
s 20185
= 20186 1
subst 7780 55 1 1775 7783
= 20186 199
add0 55
law 20190
refl 20184
law 20192
subst 20189 20183 55 20191 20193
subst 20187 7756 199 20188 20194
addS 55 0
law 20196
subst 20182 20184 199 20195 20197
mulS 51 1
law 20199
subst 20179 20180 199 20198 20200
intro 20201
gen 20202
mp 20171 20177 20203
mp 57 20167 20204
intro 20205
= 11321 1
+ 19849 1
+ 19855 5
= 20209 1
= 20209 13
refl 20208
law 20212
subst 20211 19849 0 19860 20213
subst 20210 2 1 7801 20214
mulS 1 0
law 20216
subst 20207 20208 1 20215 20217
gen 20218
mp 54 20206 20219
intro 20220
* 0 199
= 20222 0
imp 49 20223
all 20224
* 0 0
= 20226 0
ind 49
mul0 0
law 20229
mp 20227 20228 20230
* 0 6
= 20232 1
+ 48 0
+ 20060 0
= 20235 1
add0 48
law 20237
subst 20236 48 0 1775 20238
mulS 0 1
law 20240
subst 20233 20234 0 20239 20241
intro 20242
gen 20243
mp 20225 20231 20244
mp 50 20221 20245
intro 20246
= 119 25
imp 20248 3899
= 134 8
imp 20250 3577
all 20251
spec 40 17 1775
spec 20252 5 20253
spec 20249 1 20254
= 141 1
= 2027 1
spec 14 5 7761
subst 20257 13 8 20258 1775
subst 20256 42 8 20259 19151
mp 36 20255 20260
intro 20261
gen 20262
gen 20263
gen 20264
mp 47 20247 20265
intro 20266
+ 17 199
= 20268 19058
imp 20269 37
imp 38 20270
all 20271
= 2906 2917
imp 20273 110
ind 38
subst 2908 2917 1 7770 1775
subst 257 2906 1 20276 19077
intro 20277
mp 20274 20275 20278
= 19111 9
inj 25 8
law 20281
+ 118 6
= 20283 1
subst 20284 19058 9 20042 1775
= 1 20283
addS 17 1
law 20287
refl 20268
law 20289
subst 20286 20268 19111 20288 20290
subst 19114 20268 9 20285 20291
mp 20280 20282 20292
mp 36 1775 20293
intro 20294
intro 20295
gen 20296
mp 20272 20279 20297
gen 20298
gen 20299
mp 41 20267 20300
intro 20301
+ 118 18
= 20303 1
+ 244 5
= 20305 1
+ 11279 1
= 1682 11987
spec 11227 17 11228
spec 20308 1 20309
= 20305 13
spec 9784 5 9785
refl 19
law 20313
subst 20311 18 11279 20312 20314
subst 20306 20307 31 20310 20315
= 1 20305
= 17710 11986
spec 12011 5 12012
spec 20318 1 20319
subst 20317 19 20 20320 20314
subst 20304 19 31 20316 20321
gen 20322
gen 20323
gen 20324
mp 35 20302 20325
intro 20326
+ 17 13
+ 141 17
= 1 20329
spec 12011 1 12012
spec 11226 5 20331
refl 26
law 20333
subst 20330 26 20328 20332 20334
= 20303 119
refl 20
law 20337
subst 20336 8 13 11510 20338
subst 20304 20328 26 20335 20339
subst 20306 20 26 20340 20320
gen 20341
gen 20342
gen 20343
mp 30 20327 20344
intro 20345
+ 18 199
+ 17 19058
= 20347 20348
imp 21 20349
all 20350
+ 8 0
+ 5 2917
= 20352 20353
ind 21
+ 18 0
= 20356 1
= 18 25
= 1 2906
refl 2917
law 20360
subst 20359 2917 1 7770 20361
subst 20358 1 2917 20362 17613
add0 8
law 20364
subst 20357 8 20353 20363 20365
mp 20354 20355 20366
+ 244 6
= 20368 1
s 19
s 20305
= 20371 1
s 20
s 20303
= 20374 1
+ 17 9
+ 118 17668
= 20377 119
= 1 19072
subst 20379 19058 9 20042 19085
refl 20376
law 20381
subst 20378 9 19058 20380 20382
= 1 20377
addS 17 8
law 20385
subst 20384 20376 20373 20386 20382
subst 20375 20376 20348 20383 20387
= 20371 199
refl 20370
law 20390
subst 20389 19 20 1775 20391
subst 20372 20373 20348 20388 20392
addS 18 1
law 20394
subst 20369 20370 20348 20393 20395
intro 20396
gen 20397
mp 20351 20367 20398
gen 20399
gen 20400
mp 24 20346 20401
intro 20402
= 19058 13831
imp 14 20404
all 20405
= 2917 2
ind 14
+ 0 5
= 1 20409
refl 2
law 20411
subst 20410 2 1 7801 20412
subst 19801 1 2 20413 7770
mp 20407 20408 20414
= 17668 1
s 13
= 1 13834
spec 11 1 1775
spec 10 5 20419
subst 20418 13831 20417 20420 13883
= 17668 199
refl 9
law 20423
subst 20422 8 13 1775 20424
subst 20416 20417 13831 20421 20425
subst 19073 9 13831 20426 20042
intro 20427
gen 20428
mp 20406 20415 20429
gen 20430
mp 16 20403 20431
intro 20432
+ 6 199
s 19058
= 20434 20435
imp 10 20436
all 20437
+ 199 0
= 20439 7766
ind 10
+ 6 0
= 20442 1
subst 19014 1 2917 20362 19034
add0 199
law 20445
subst 20443 199 7766 20444 20446
mp 20440 20441 20447
+ 174 6
= 20449 1
s 7
s 13837
= 20452 1
s 9
s 17668
= 20455 199
refl 20454
law 20457
subst 20456 9 19058 20380 20458
= 20452 199
refl 20451
law 20461
subst 20460 7 9 1775 20462
subst 20453 20454 20435 20459 20463
addS 6 1
law 20465
subst 20450 20451 20435 20464 20466
intro 20467
gen 20468
mp 20438 20448 20469
gen 20470
mp 12 20433 20471
intro 20472
+ 0 199
= 20474 199
imp 3 20475
all 20476
+ 0 0
= 20478 0
ind 3
add0 0
law 20481
mp 20479 20480 20482
+ 0 6
= 20484 1
s 2
s 20409
= 20487 199
refl 20486
law 20489
subst 20488 2 1 1775 20490
addS 0 1
law 20492
subst 20485 20486 199 20491 20493
intro 20494
gen 20495
mp 20477 20483 20496
mp 4 20473 20497"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((n0 = 0) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → (((((n1 = 0) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((((n0 = 0) → (n2 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = n0) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → (((((n1 = 0) → (((n2 = 0) → ((n3 = 0) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((((n0 = 0) → (n2 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = n0) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((n3 = n0) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (((n2 + n3) * (n2 + n3)) + n2))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = 0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 = (((n9 + n10) * (n9 + n10)) + n9)) → ((((n8 = (((n11 + n12) * (n11 + n12)) + n11)) → (((((n9 = 0) → (((n11 = 0) → ((n12 = 0) → False)) → False)) → (((((n10 = 0) → (((n11 = 0) → ((n12 = 0) → False)) → False)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n10) → False)) → False) → ((((((n9 = 0) → (n11 = n10)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((n9 * n13) + n11) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = n9) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n0 = n2) → ((n1 = n3) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (((n5 = 0) → ((n6 = 0) → False)) → False)) → (((((n4 = 0) → (((n5 = 0) → ((n6 = 0) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((((((n3 = 0) → (n5 = n4)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n3) → False)) → False) → (((∀ n7 : Nat, ((((n3 * n7) + n5) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = n3) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (((n3 + n4) * (n3 + n4)) + n3))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 = (((n10 + n11) * (n10 + n11)) + n10)) → ((((n9 = (((n12 + n13) * (n12 + n13)) + n12)) → (((((n10 = 0) → (((n12 = 0) → ((n13 = 0) → False)) → False)) → (((((n11 = 0) → (((n12 = 0) → ((n13 = 0) → False)) → False)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → ((((((n10 = 0) → (n12 = n11)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((n10 * n14) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = n10) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n5) → ((n4 = n6) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 = 0) → (((n5 = 0) → ((n6 = 0) → False)) → False)) → (((((n4 = 0) → (((n5 = 0) → ((n6 = 0) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((((((n3 = 0) → (n5 = n4)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n3) → False)) → False) → (((∀ n7 : Nat, ((((n3 * n7) + n5) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = n3) → False)) → False))) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (((n3 + n4) * (n3 + n4)) + n3))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 = (((n10 + n11) * (n10 + n11)) + n10)) → ((((n9 = (((n12 + n13) * (n12 + n13)) + n12)) → (((((n10 = 0) → (((n12 = 0) → ((n13 = 0) → False)) → False)) → (((((n11 = 0) → (((n12 = 0) → ((n13 = 0) → False)) → False)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → ((((((n10 = 0) → (n12 = n11)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((n10 * n14) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = n10) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((n3 + n2) + n5) = n0) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 = (((n12 + n13) * (n12 + n13)) + n12)) → ((((n11 = (((n14 + n15) * (n14 + n15)) + n14)) → (((((n12 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → (((((n13 = 0) → (((n14 = 0) → ((n15 = 0) → False)) → False)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((((((n12 = 0) → (n14 = n13)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n12) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, ((((n12 * n16) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = n12) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (((n0 + n1) * (n0 + n1)) + n0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + (((n2 + n3) * (n2 + n3)) + n2))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 = (((n9 + n10) * (n9 + n10)) + n9)) → ((((n8 = (((n11 + n12) * (n11 + n12)) + n11)) → (((((n9 = 0) → (((n11 = 0) → ((n12 = 0) → False)) → False)) → (((((n10 = 0) → (((n11 = 0) → ((n12 = 0) → False)) → False)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n10) → False)) → False) → ((((((n9 = 0) → (n11 = n10)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((n9 * n13) + n11) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = n9) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = 0) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((n0 = 0) → ((n2 = 0) ∧ (n3 = 0))) ∧ (((n1 = 0) → ((n2 = 0) ∧ (n3 = 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = n1))))) ∧ (n3 = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → ((n2 = 0) ∧ (n3 = 0))) ∧ (((n1 = 0) → ((n2 = 0) ∧ (n3 = 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = n1))))) ∧ (n3 = n0)))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (n3 = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n6 : Nat, (((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (((n2 + n3) * (n2 + n3)) + n2))))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = 0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((n7 = (((n9 + n10) * (n9 + n10)) + n9)) ∧ ((n8 = (((n11 + n12) * (n11 + n12)) + n11)) ∧ (((n9 = 0) → ((n11 = 0) ∧ (n12 = 0))) ∧ (((n10 = 0) → ((n11 = 0) ∧ (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n10)) → ((((n9 = 0) → (n11 = n10)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n9)) ∧ (∃ n13 : Nat, (((n9 * n13) + n11) = n10))))) ∧ (n12 = n9)))))))))))))))))))))) → ((n0 = n2) ∧ (n1 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12)))))))))))))))))))))) → ((((n3 = 0) → ((n5 = 0) ∧ (n6 = 0))) ∧ (((n4 = 0) → ((n5 = 0) ∧ (n6 = 0))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → ((((n3 = 0) → (n5 = n4)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n3)) ∧ (∃ n7 : Nat, (((n3 * n7) + n5) = n4))))) ∧ (n6 = n3)))))) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n7 : Nat, (((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (((n3 + n4) * (n3 + n4)) + n3))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((n8 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ ((n9 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ (((n10 = 0) → ((n12 = 0) ∧ (n13 = 0))) ∧ (((n11 = 0) → ((n12 = 0) ∧ (n13 = 0))) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → ((((n10 = 0) → (n12 = n11)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) → ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n10)) ∧ (∃ n14 : Nat, (((n10 * n14) + n12) = n11))))) ∧ (n13 = n10))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12)))))))))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12)))))))))))))))))))))) → ((n3 = n5) ∧ (n4 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12)))))))))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12)))))))))))))))))))))) → (((n3 = 0) → ((n5 = 0) ∧ (n6 = 0))) ∧ (((n4 = 0) → ((n5 = 0) ∧ (n6 = 0))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → ((((n3 = 0) → (n5 = n4)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n3)) ∧ (∃ n7 : Nat, (((n3 * n7) + n5) = n4))))) ∧ (n6 = n3))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n7 : Nat, (((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (((n3 + n4) * (n3 + n4)) + n3))))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((n8 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ ((n9 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ (((n10 = 0) → ((n12 = 0) ∧ (n13 = 0))) ∧ (((n11 = 0) → ((n12 = 0) ∧ (n13 = 0))) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → ((((n10 = 0) → (n12 = n11)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) → ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n10)) ∧ (∃ n14 : Nat, (((n10 * n14) + n12) = n11))))) ∧ (n13 = n10)))))))))))))))))))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (∃ n5 : Nat, (((n3 + n2) + n5) = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n3 + n4) * (n3 + n4)) + n3)) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + (((n3 + n4) * (n3 + n4)) + n3))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12)))))))))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n9 : Nat, (((Nat.succ (((n5 + n6) * (n5 + n6)) + n5)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + (((n5 + n6) * (n5 + n6)) + n5))))) ∧ (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((n10 = (((n12 + n13) * (n12 + n13)) + n12)) ∧ ((n11 = (((n14 + n15) * (n14 + n15)) + n14)) ∧ (((n12 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ (((n13 = 0) → ((n14 = 0) ∧ (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → ((((n12 = 0) → (n14 = n13)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n12)) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n12)) ∧ (∃ n16 : Nat, (((n12 * n16) + n14) = n13))))) ∧ (n15 = n12)))))))))))))))))))))) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → (∃ n7 : Nat, (((Nat.succ n5) + n7) = n3)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (((n0 + n1) * (n0 + n1)) + n0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (((n0 + n1) * (n0 + n1)) + n0))))) ∧ (((∃ n6 : Nat, (((Nat.succ (((n2 + n3) * (n2 + n3)) + n2)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + (((n2 + n3) * (n2 + n3)) + n2))))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((n7 = (((n9 + n10) * (n9 + n10)) + n9)) ∧ ((n8 = (((n11 + n12) * (n11 + n12)) + n11)) ∧ (((n9 = 0) → ((n11 = 0) ∧ (n12 = 0))) ∧ (((n10 = 0) → ((n11 = 0) ∧ (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n10)) → ((((n9 = 0) → (n11 = n10)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n9)) ∧ (∃ n13 : Nat, (((n9 * n13) + n11) = n10))))) ∧ (n12 = n9)))))))))))))))))))))) ∧ (n3 = 0))))))))))))))) :=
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
