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
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
* 0 0
z
s 10
+ 9 11
v n3
* 13 3
+ 12 14
* 13 1
+ 10 16
= 15 17
imp 18 5
all 19
imp 20 5
imp 21 5
all 22
imp 23 5
imp 24 5
all 25
imp 26 5
v n4
* 28 3
+ 12 29
* 28 1
+ 10 31
= 30 32
imp 33 5
all 34
imp 35 5
imp 36 5
all 37
imp 38 5
imp 39 5
all 40
imp 41 5
imp 27 42
imp 8 43
all 44
all 45
* 3 1
= 47 13
imp 48 5
all 49
imp 50 5
= 47 0
imp 52 5
all 53
imp 54 5
= 1 11
imp 55 56
imp 51 57
all 58
* 28 13
* 60 3
+ 12 61
* 60 1
+ 10 63
= 62 64
imp 65 5
all 66
imp 67 5
imp 68 5
all 69
imp 70 5
imp 71 5
all 72
imp 73 5
imp 27 74
imp 42 75
imp 59 76
all 77
all 78
imp 79 5
imp 46 80
imp 81 5"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
* 137 1
= 241 122
imp 242 89
all 243
imp 244 89
* 137 5
+ 122 246
+ 17 241
= 247 248
imp 249 89
all 250
imp 251 89
imp 252 89
all 253
imp 254 89
v n5
* 256 5
+ 122 257
* 256 1
+ 17 259
= 258 260
imp 261 89
all 262
imp 263 89
imp 264 89
all 265
imp 266 89
imp 255 267
imp 245 268
all 269
all 270
all 271
all 272
= 70 5
imp 274 89
all 275
imp 276 89
* 17 17
+ 278 51
+ 279 158
* 122 1
+ 0 281
= 280 282
imp 283 89
all 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
+ 279 246
+ 0 241
= 293 294
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 292 304
imp 277 305
all 306
all 307
+ 17 158
+ 17 281
= 309 310
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
all 318
* 0 5
+ 122 320
+ 17 48
= 321 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 114
imp 114 329
imp 331 89
imp 330 332
imp 333 89
all 334
all 335
= 5 0
imp 337 89
imp 289 338
all 339
all 340
= 59 122
imp 342 89
all 343
imp 344 89
= 59 17
imp 346 89
all 347
imp 348 89
= 1 51
imp 349 350
imp 345 351
all 352
imp 345 350
imp 349 354
all 355
imp 353 356
all 357
all 358
+ 51 1
= 360 5
imp 361 89
all 362
imp 363 89
= 25 69
imp 365 89
all 366
imp 367 89
imp 364 368
all 369
all 370
imp 202 118
imp 277 372
all 373
all 374
= 48 5
imp 376 89
all 377
imp 378 89
imp 379 201
all 380
imp 349 114
imp 277 382
all 383
all 384
= 70 137
imp 386 89
all 387
imp 388 89
= 70 122
imp 390 89
all 391
imp 392 89
= 59 256
imp 394 89
all 395
imp 396 89
= 59 137
imp 398 89
all 399
imp 400 89
imp 401 345
imp 397 402
all 403
imp 404 89
imp 393 405
imp 406 89
imp 407 89
imp 389 408
imp 409 89
imp 401 349
imp 397 411
all 412
imp 413 89
imp 345 414
imp 415 89
imp 416 89
imp 401 417
imp 418 89
imp 419 114
imp 410 420
all 421
all 422
all 423
all 424
imp 226 89
all 426
imp 427 89
imp 428 201
all 429
imp 349 349
imp 102 431
all 432
imp 433 89
imp 92 434
imp 435 89
imp 436 89
imp 102 437
imp 438 89
all 439
imp 364 207
all 441
= 360 6
imp 443 89
all 444
imp 445 89
all 446
s 122
= 7 448
imp 449 89
all 450
imp 451 89
* 448 1
+ 453 5
= 454 17
imp 455 89
all 456
imp 457 89
imp 458 89
imp 452 459
imp 460 89
imp 461 89
all 462
imp 463 89
all 464
all 465
= 7 122
imp 467 89
all 468
imp 469 89
+ 69 1
= 471 122
imp 472 89
imp 470 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 364 481
all 482
all 483
= 17 0
= 1 122
imp 485 486
= 360 122
imp 488 89
all 489
imp 490 89
+ 281 5
= 492 137
imp 493 89
all 494
imp 495 89
imp 496 89
imp 470 497
imp 498 89
imp 491 499
imp 500 89
imp 487 501
imp 502 89
imp 475 503
all 504
all 505
all 506
all 507
= 1 17
imp 337 509
= 360 17
imp 511 89
all 512
imp 513 89
= 7 17
imp 515 89
all 516
imp 517 89
+ 70 5
= 519 122
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 514 526
imp 527 89
imp 510 528
imp 529 89
imp 530 89
all 531
imp 532 89
all 533
all 534
imp 183 118
all 536
all 537
= 281 17
imp 539 89
all 540
imp 541 89
= 281 18
imp 543 89
all 544
imp 545 89
= 281 5
imp 547 89
all 548
imp 549 89
imp 546 550
imp 542 551
all 552
all 553
all 554
imp 546 542
imp 550 556
all 557
all 558
all 559
= 309 282
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 567 277
all 568
all 569
+ 137 257
+ 122 259
= 571 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
= 571 260
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 267 586
imp 579 587
all 588
all 589
all 590
all 591
+ 17 246
+ 122 241
= 593 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 255 601
all 602
all 603
all 604
imp 277 567
all 606
all 607
imp 397 349
imp 401 609
all 610
imp 611 89
imp 401 612
imp 613 89
imp 614 89
imp 345 615
imp 616 89
imp 345 609
all 618
imp 619 89
imp 401 620
imp 621 89
imp 622 89
imp 349 623
imp 624 89
imp 617 625
imp 579 626
all 627
all 628
all 629
all 630
imp 485 337
= 7 137
imp 633 89
all 634
imp 635 89
* 122 17
+ 637 1
= 638 137
imp 639 89
imp 636 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 491 645
imp 646 89
imp 632 647
imp 648 89
imp 475 649
all 650
all 651
all 652
all 653
imp 337 201
imp 514 478
imp 656 89
imp 655 657
imp 658 89
imp 659 89
all 660
imp 661 89
all 662
all 663
imp 210 518
all 665
all 666
s 137
+ 668 1
s 256
= 669 670
imp 671 89
all 672
imp 673 89
* 668 5
+ 675 122
= 676 256
* 668 1
+ 678 17
= 679 256
imp 680 214
imp 677 681
imp 674 682
all 683
all 684
all 685
all 686
all 687
all 688
+ 448 1
= 690 256
imp 691 89
all 692
imp 693 89
* 137 122
+ 695 17
= 696 256
imp 697 89
imp 694 698
imp 699 89
= 7 256
imp 701 89
all 702
imp 703 89
+ 246 1
= 705 256
imp 706 89
imp 704 707
imp 708 89
= 122 5
= 17 1
imp 711 89
imp 710 712
imp 713 89
imp 709 714
imp 700 715
all 716
all 717
all 718
all 719
all 720
all 721
imp 503 475
imp 649 723
imp 491 724
all 725
all 726
all 727
all 728
imp 503 472
imp 649 730
all 731
all 732
all 733
all 734
+ 137 281
= 309 736
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
imp 530 743
all 744
all 745
all 746
imp 345 349
imp 401 748
all 749
imp 750 89
imp 349 751
imp 752 89
imp 753 89
imp 345 754
imp 755 89
imp 345 411
all 757
imp 758 89
imp 345 759
imp 760 89
imp 761 89
imp 349 762
imp 763 89
imp 756 764
all 765
all 766
all 767
v n8
* 769 256
+ 770 137
v n7
= 771 772
* 769 17
+ 695 774
* 769 1
+ 246 776
v n6
+ 777 778
= 775 779
+ 17 257
* 769 781
* 772 122
+ 782 783
* 256 122
+ 1 785
* 769 786
* 772 5
+ 787 788
+ 789 778
= 784 790
imp 780 791
imp 773 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
= 123 137
imp 803 89
all 804
imp 805 89
* 778 122
* 256 17
+ 807 808
* 778 5
+ 810 259
+ 811 137
= 809 812
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 756 825
imp 806 826
all 827
all 828
all 829
all 830
all 826
all 832
all 833
+ 808 246
= 835 594
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 514 845
imp 756 846
all 847
all 848
all 849
* 17 137
+ 851 257
* 17 122
+ 853 259
= 852 854
imp 855 89
all 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 579 861
all 862
all 863
all 864
all 865
+ 156 257
+ 637 259
= 867 868
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 579 875
all 876
all 877
all 878
all 879
* 778 17
+ 881 257
= 882 572
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
imp 636 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 491 895
imp 277 896
imp 410 897
all 898
all 899
all 900
all 901
imp 114 277
all 903
all 904
= 55 17
imp 906 89
all 907
imp 908 89
= 59 51
imp 910 89
all 911
imp 912 89
imp 349 913
imp 345 914
all 915
imp 916 89
imp 97 917
imp 918 89
imp 919 89
imp 909 920
imp 921 89
imp 353 922
all 923
all 924
= 122 0
= 5 17
imp 926 927
= 360 137
imp 929 89
all 930
imp 931 89
= 179 137
imp 933 89
all 934
imp 935 89
+ 241 17
= 937 122
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 932 944
imp 945 89
imp 928 946
imp 947 89
imp 625 419
imp 948 949
all 950
all 951
all 952
all 953
= 25 122
imp 955 89
all 956
imp 957 89
imp 756 89
all 959
imp 960 89
imp 958 961
all 962
all 963
all 964
all 961
all 966
imp 277 550
imp 542 968
all 969
all 970
all 971
* 637 1
= 973 158
imp 974 89
all 975
imp 976 89
imp 277 977
all 978
all 979
all 980
imp 485 89
imp 977 277
imp 982 983
all 984
all 985
all 986
= 281 256
imp 988 89
all 989
imp 990 89
= 281 137
imp 992 89
all 993
imp 994 89
= 59 778
imp 996 89
all 997
imp 998 89
imp 397 401
imp 999 1000
all 1001
imp 1002 89
imp 995 1003
imp 1004 89
imp 1005 89
imp 991 1006
imp 1007 89
* 17 256
= 59 1009
imp 1010 89
all 1011
imp 1012 89
= 59 851
imp 1014 89
all 1015
imp 1016 89
= 59 853
imp 1018 89
all 1019
imp 1020 89
imp 1017 1021
imp 1013 1022
imp 1008 1023
all 1024
all 1025
all 1026
all 1027
all 1028
= 281 69
imp 1030 89
all 1031
imp 1032 89
imp 542 1033
all 1034
all 1035
all 1036
= 59 637
imp 1038 89
all 1039
imp 1040 89
imp 1041 345
imp 345 1041
imp 1043 89
imp 1042 1044
imp 1045 89
imp 356 1046
all 1047
all 1048
all 1049
imp 401 354
all 1051
= 973 5
imp 1053 89
all 1054
imp 1055 89
imp 277 1056
imp 550 1057
imp 1052 1058
all 1059
all 1060
all 1061
+ 143 257
+ 122 17
+ 1064 259
= 1063 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 579 1072
all 1073
all 1074
all 1075
all 1076
+ 256 810
* 778 1
+ 137 1079
= 1078 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
+ 122 810
+ 17 1079
= 1088 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
+ 785 810
+ 156 1079
= 1097 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1096 1105
imp 1087 1106
all 1107
all 1108
all 1109
all 1110
all 1111
+ 17 137
+ 1113 257
+ 17 122
+ 1115 259
= 1114 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 579 1123
all 1124
all 1125
all 1126
all 1127
+ 256 122
+ 1129 810
+ 143 1079
= 1130 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1096 1138
imp 1087 1139
all 1140
all 1141
all 1142
all 1143
all 1144
* 695 5
+ 279 1146
* 695 1
+ 0 1148
= 1147 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 292 1159
imp 304 1160
imp 353 1161
all 1162
all 1163
hyp
mp 308 1165 1165
mp 1164 1166 1165
intro 1167
intro 1168
* 256 137
* 1170 5
+ 279 1171
* 1170 1
+ 0 1173
= 1172 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 778 256
* 1185 5
+ 279 1186
* 1185 1
+ 0 1188
= 1187 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 397 350
imp 401 1200
all 1201
+ 808 810
+ 51 1079
= 1203 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 704 1212
imp 1213 89
imp 1214 89
all 1215
= 55 51
imp 1217 89
all 1218
imp 1219 89
= 55 122
imp 1221 89
all 1222
imp 1223 89
= 55 137
imp 1225 89
all 1226
imp 1227 89
imp 397 913
imp 401 1229
all 1230
imp 1231 89
imp 1228 1232
imp 1233 89
imp 1234 89
imp 1224 1235
imp 1236 89
= 55 256
imp 1238 89
all 1239
imp 1240 89
imp 999 913
imp 397 1242
all 1243
imp 1244 89
imp 1241 1245
imp 1246 89
imp 1247 89
imp 1228 1248
imp 1249 89
= 360 256
imp 1251 89
all 1252
imp 1253 89
= 7 778
imp 1255 89
all 1256
imp 1257 89
+ 881 788
* 772 1
+ 122 1260
= 1259 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1258 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1254 1274
imp 97 1275
imp 1250 1276
= 70 256
imp 1278 89
all 1279
imp 1280 89
= 70 778
imp 1282 89
all 1283
imp 1284 89
= 59 772
imp 1286 89
all 1287
imp 1288 89
imp 1289 345
imp 999 1290
all 1291
imp 1292 89
imp 1285 1293
imp 1294 89
imp 1295 89
imp 1281 1296
imp 1297 89
= 360 778
imp 1299 89
all 1300
imp 1301 89
= 7 772
imp 1303 89
all 1304
imp 1305 89
* 772 17
* 769 5
+ 1307 1308
+ 122 776
= 1309 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1306 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1302 1323
imp 277 1324
imp 1298 1325
all 1326
imp 1289 402
all 1328
imp 1329 89
imp 393 1330
imp 1331 89
imp 1332 89
imp 1285 1333
imp 1334 89
+ 774 257
= 1336 572
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 636 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 491 1349
imp 277 1350
imp 1335 1351
all 1352
all 1353
spec 901 17 1165
spec 1354 122 1355
spec 1327 51 1356
spec 1277 51 1357
imp 397 351
all 1359
imp 397 914
all 1361
imp 1362 89
imp 97 1363
imp 1364 89
imp 1365 89
imp 1228 1366
imp 1367 89
imp 1360 1368
spec 924 17 1165
spec 1369 122 1370
mp 1202 1371 1165
mp 1237 1358 1372
spec 97 51 1165
mp 1220 1373 1374
mp 932 1375 1165
* 772 778
* 1377 5
+ 279 1378
* 1377 1
+ 0 1380
= 1379 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
+ 1307 810
= 1392 1204
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 704 1400
imp 1401 89
imp 1402 89
all 1403
imp 999 1229
all 1405
imp 1406 89
imp 1228 1407
imp 1408 89
imp 1409 89
imp 1241 1410
imp 1411 89
= 55 778
imp 1413 89
all 1414
imp 1415 89
imp 1289 1242
all 1417
imp 1418 89
imp 1241 1419
imp 1420 89
imp 1421 89
imp 1416 1422
imp 1423 89
+ 774 788
= 1425 1261
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1258 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1254 1438
imp 97 1439
imp 1424 1440
= 70 772
imp 1442 89
all 1443
imp 1444 89
= 59 769
imp 1446 89
all 1447
imp 1448 89
imp 1449 1290
all 1450
imp 1451 89
imp 1285 1452
imp 1453 89
imp 1454 89
imp 1445 1455
imp 1456 89
v n9
* 1458 17
+ 1459 1308
= 1460 1310
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1306 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1302 1473
imp 277 1474
imp 1457 1475
all 1476
= 70 769
imp 1478 89
all 1479
imp 1480 89
= 59 1458
imp 1482 89
all 1483
imp 1484 89
imp 1485 402
all 1486
imp 1487 89
imp 393 1488
imp 1489 89
imp 1490 89
imp 1481 1491
imp 1492 89
v n10
* 1494 17
+ 1495 257
= 1496 572
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 636 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 491 1509
imp 277 1510
imp 1493 1511
all 1512
all 1513
spec 901 137 1165
spec 1514 122 1515
spec 1477 51 1516
spec 1441 51 1517
imp 999 1200
all 1519
imp 1289 351
all 1521
imp 1289 914
all 1523
imp 1524 89
imp 97 1525
imp 1526 89
imp 1527 89
imp 1416 1528
imp 1529 89
imp 1522 1530
spec 924 137 1165
spec 1531 122 1532
mp 1520 1533 1165
mp 1412 1518 1534
mp 1220 1535 1374
mp 932 1536 1165
* 769 772
* 1538 5
+ 279 1539
* 1538 1
+ 0 1541
= 1540 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
* 256 807
* 137 1307
+ 1553 1554
* 1555 1555
+ 1556 51
+ 1557 1378
= 1558 1381
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
* 122 246
* 17 259
+ 1566 1567
spec 1550 1568 1165
* 137 808
* 122 810
+ 1570 1571
* 1572 1572
+ 1573 51
= 1188 1574
imp 1575 89
all 1576
imp 1577 89
= 1380 5
imp 1579 89
all 1580
imp 1581 89
+ 17 1539
= 1583 1542
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1582 1590
* 1568 1568
+ 1592 51
spec 607 1170 1165
spec 1591 1593 1594
= 259 1574
imp 1596 89
all 1597
imp 1598 89
= 1079 1574
imp 1600 89
all 1601
imp 1602 89
imp 999 350
imp 1289 1604
all 1605
imp 1289 350
imp 1449 1607
all 1608
= 1260 5
imp 1610 89
all 1611
imp 1612 89
= 1079 5
imp 1614 89
all 1615
imp 1616 89
imp 1617 1582
imp 1613 1618
imp 1609 1619
imp 1485 354
all 1621
= 776 5
imp 1623 89
all 1624
imp 1625 89
* 774 1
= 1627 5
imp 1628 89
all 1629
imp 1630 89
imp 277 1631
imp 1626 1632
imp 1622 1633
all 1634
spec 1061 256 1165
spec 1635 137 1636
spec 1620 1593 1637
mp 1606 1638 1165
+ 1557 788
+ 0 1260
= 1640 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
+ 17 1308
+ 0 776
= 1649 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 1613
spec 569 256 1165
spec 1658 1593 1659
* 256 256
+ 1661 51
+ 1662 788
= 1663 1641
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
+ 1662 1260
= 1640 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
* 772 137
* 778 1679
* 769 122
* 256 1681
+ 1680 1682
* 1683 1683
+ 1684 51
+ 1685 1308
* 778 778
+ 1687 51
+ 1688 776
= 1686 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
+ 1688 1308
+ 17 776
= 1697 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
= 1686 1698
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1705 1712
imp 1696 1713
* 772 770
* 1458 137
* 778 1716
+ 1715 1717
* 1718 1718
+ 1719 51
* 1458 5
+ 1720 1721
* 1458 1
+ 122 1723
= 1722 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
+ 122 1721
+ 17 1723
= 1732 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 1722 1733
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1740 1747
imp 1731 1748
all 1749
* 122 122
+ 1751 51
* 1494 5
+ 137 1753
* 1494 1
+ 122 1755
= 1754 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
+ 122 1753
+ 17 1755
= 1764 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
= 1754 1765
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1772 1779
imp 1763 1780
all 1781
all 1782
spec 591 256 1165
spec 1783 1593 1784
spec 1750 1752 1785
spec 1714 0 1786
+ 1556 788
+ 1661 1260
= 1788 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
+ 1684 1308
+ 1687 776
= 1797 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
+ 1684 17
+ 1806 1308
+ 1687 17
+ 1808 776
= 1807 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1805 1816
+ 1719 1721
= 1818 1724
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
+ 1719 17
+ 1826 1721
+ 1064 1723
= 1827 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1825 1835
all 1836
+ 143 1753
+ 1064 1755
= 1838 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1763 1846
all 1847
all 1848
spec 1076 256 1165
spec 1849 1592 1850
spec 1837 1751 1851
spec 1817 51 1852
+ 1555 788
+ 256 1260
= 1854 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
+ 1683 1308
+ 778 776
= 1863 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
= 1863 1698
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
+ 881 776
= 1797 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1878 1886
imp 1871 1887
+ 1718 1721
+ 772 1723
= 1889 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
* 1718 122
+ 1898 1721
+ 1307 1723
= 1899 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1740 1907
imp 1897 1908
all 1909
* 1458 778
* 769 1911
* 1494 256
* 772 1913
+ 1912 1914
+ 1915 1753
+ 137 1755
= 1916 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
* 1915 122
+ 1925 1753
+ 156 1755
= 1926 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1772 1934
imp 1924 1935
all 1936
all 1937
v n11
* 1939 5
+ 256 1940
* 1939 1
+ 137 1942
= 1941 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
+ 122 1940
+ 17 1942
= 1951 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
+ 785 1940
+ 156 1942
= 1960 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1959 1968
imp 1950 1969
all 1970
all 1971
all 1972
spec 1111 256 1165
spec 1973 1568 1974
spec 1938 122 1975
spec 1910 1568 1976
spec 1888 122 1977
+ 122 0
add0 122
law 1980
+ 778 0
+ 1982 776
= 1649 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
refl 1568
law 1991
+ 1554 788
= 1993 1641
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
+ 1553 788
= 2001 1855
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
+ 1680 1308
= 2009 1864
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
+ 1682 1308
= 2017 1698
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
+ 778 17
+ 2025 776
= 1863 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2024 2033
imp 2016 2034
+ 1715 1721
= 2036 1890
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
+ 1715 122
+ 2044 1721
+ 772 17
+ 2046 1723
= 2045 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1740 2054
imp 2043 2055
all 2056
+ 1912 1753
= 2058 1917
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
+ 1912 122
+ 2066 1753
+ 143 1755
= 2067 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 1772 2075
imp 2065 2076
all 2077
all 2078
+ 1129 1940
+ 143 1942
= 2080 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 1959 2088
imp 1950 2089
all 2090
all 2091
all 2092
spec 1144 256 1165
spec 2093 1566 2094
spec 2079 122 2095
spec 2057 1567 2096
spec 2035 0 2097
= 2009 1698
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
* 122 51
spec 53 122 1165
* 778 51
+ 2108 776
= 1649 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
refl 1566
law 2117
+ 807 788
+ 51 1260
= 2119 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
+ 1679 1308
+ 51 776
= 2128 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
* 17 1679
+ 2137 1308
* 17 51
+ 2139 776
= 2138 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2136 2147
+ 770 1721
= 2149 1724
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
* 17 770
+ 2157 1721
+ 853 1723
= 2158 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2156 2166
all 2167
+ 851 1753
+ 853 1755
= 2169 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 1763 2177
all 2178
all 2179
spec 865 256 1165
spec 2180 246 2181
spec 2168 51 2182
spec 2148 122 2183
mp 2127 2184 1165
subst 2116 1566 1566 2118 2185
subst 2105 2106 122 2107 2186
mp 2008 2098 2187
= 1079 1571
imp 2189 89
all 2190
imp 2191 89
imp 1613 1657
spec 607 256 1165
spec 2193 1567 2194
* 256 70
= 2196 1567
spec 2190 70 1165
* 778 158
= 2199 1
* 1 1009
= 1 1571
= 1571 1
* 1 256
* 17 2204
* 5 778
* 122 2206
= 2207 1
* 1 17
* 2209 256
* 5 122
* 2211 1
* 5 281
= 2212 2213
spec 86 1 1165
spec 85 17 2215
spec 2214 256 2216
* 70 256
* 158 778
* 1 778
= 2219 2220
* 1 122
= 281 2222
spec 66 17 1165
spec 2223 1 2224
refl 2218
law 2226
subst 2221 70 2209 2225 2227
= 1 2219
* 158 1
* 122 59
= 2230 2231
* 246 1
* 137 59
= 2233 2234
all 2235
spec 86 17 1165
spec 2236 1 2237
spec 2232 256 2238
subst 2229 2218 2205 2239 2227
subst 2208 2218 2210 2228 2240
subst 2208 2210 2201 2217 2241
= 1571 281
= 1079 2220
spec 66 256 1165
spec 2244 1 2245
refl 1567
law 2247
subst 2243 259 2204 2246 2248
subst 2203 2205 2201 2242 2249
subst 2202 1567 2201 2250 2248
* 256 2209
* 778 2211
= 2253 1
* 1 808
* 5 807
= 2256 59
spec 2244 17 2245
refl 2255
law 2259
subst 2257 808 1009 2258 2260
* 2204 17
* 2206 1
* 5 1079
= 2263 2264
spec 85 256 2215
spec 2265 17 2266
* 259 17
* 810 122
= 2269 2222
refl 2268
law 2271
subst 2270 259 2204 2246 2272
= 1 2269
* 810 1
* 778 59
= 2275 2276
* 788 1
* 772 59
= 2278 2279
all 2280
spec 86 256 1165
spec 2281 1 2282
spec 2277 17 2283
subst 2274 2268 2252 2284 2272
subst 2254 2268 2262 2273 2285
subst 2254 2262 2255 2267 2286
subst 2254 2255 2201 2261 2287
= 2199 1079
refl 2196
law 2290
subst 2289 70 2209 2225 2291
subst 2200 2252 2201 2288 2292
subst 2200 2201 1567 2251 2293
mp 2197 2198 2294
intro 2295
mp 2192 2195 2296
mp 2000 2188 2297
subst 1990 1568 1568 1992 2298
subst 1878 1979 122 1981 2299
mp 1862 1978 2300
mp 1862 2301 2300
mp 1796 1853 2302
mp 1678 1787 2303
mp 1670 2304 1165
mp 1648 1660 2305
mp 1603 1639 2306
+ 1557 810
+ 0 1079
= 2308 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
+ 17 788
= 2317 1641
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 1617
spec 569 137 1165
spec 2325 1593 2326
* 137 137
+ 2328 51
+ 2329 810
= 2330 2309
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
+ 2329 1079
= 2308 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
+ 1685 788
= 2346 1671
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
+ 17 1260
= 1663 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
= 2346 2354
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2361 2368
imp 2353 2369
+ 1720 1308
= 2371 1310
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
+ 122 1308
= 2379 1698
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 2371 1698
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2386 2393
imp 2378 2394
all 2395
+ 137 1721
= 2397 1724
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
= 2397 1733
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 1740 2411
imp 2404 2412
all 2413
all 2414
spec 591 137 1165
spec 2415 1593 2416
spec 2396 279 2417
spec 2370 0 2418
+ 1556 810
+ 2328 1079
= 2420 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
+ 1684 788
= 2429 1789
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
+ 1806 788
+ 1661 17
+ 2438 1260
= 2437 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2436 2446
+ 1719 1308
= 2448 1310
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
+ 1826 1308
+ 1064 776
= 2456 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2455 2464
all 2465
+ 143 1721
= 2467 1828
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2404 2474
all 2475
all 2476
spec 1076 137 1165
spec 2477 1592 2478
spec 2466 278 2479
spec 2447 51 2480
+ 1555 810
= 2482 1080
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
+ 1683 788
= 2490 1855
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
= 2490 2354
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
+ 808 1260
= 2429 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2504 2512
imp 2497 2513
+ 1718 1308
= 2515 1864
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
+ 1898 1308
= 2523 1879
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2386 2530
imp 2522 2531
all 2532
+ 1915 1721
+ 137 1723
= 2534 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
+ 1925 1721
+ 156 1723
= 2543 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 1740 2551
imp 2542 2552
all 2553
all 2554
+ 256 1753
= 2556 1917
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
+ 785 1753
= 2564 1927
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 1772 2571
imp 2563 2572
all 2573
all 2574
all 2575
spec 1111 137 1165
spec 2576 1568 2577
spec 2555 17 2578
spec 2533 1568 2579
spec 2514 17 2580
refl 17
law 2582
= 2317 1855
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
+ 1567 1566
+ 1571 1570
= 2592 1
* 122 137
* 5 2594
+ 2201 2595
= 1 1572
= 1572 1
+ 2595 2201
* 137 256
* 17 2600
+ 2601 1
+ 1 2601
= 2602 2603
spec 15 2595 1165
spec 2604 2201 2605
+ 2595 1567
+ 2601 1571
= 2608 2602
refl 2607
law 2610
subst 2609 1567 2201 2250 2611
+ 1 1571
= 1572 2613
= 1570 1
* 5 137
* 122 2616
* 137 1009
= 2618 1
* 2211 137
* 851 1
* 17 241
= 2621 2622
all 2232
spec 86 5 1165
spec 2624 122 2625
spec 2623 137 2626
* 158 137
* 156 256
= 2629 2204
* 1 137
= 241 2631
spec 66 122 1165
spec 2632 5 2633
refl 2628
law 2635
subst 2630 158 2211 2634 2636
= 1 2629
* 156 1
* 137 70
= 2639 2640
* 257 1
* 256 59
= 2642 2643
all 2644
spec 86 122 1165
spec 2645 5 2646
spec 2641 137 2647
subst 2638 2628 2617 2648 2636
subst 2619 2628 2620 2637 2649
subst 2619 2620 2595 2627 2650
= 1570 241
= 259 2204
spec 66 137 1165
spec 2653 5 2654
subst 2652 246 2616 2655 2118
subst 2615 2617 2595 2651 2656
subst 2614 1566 2595 2657 1992
subst 2598 2607 2599 2612 2658
subst 2598 2599 2596 2606 2659
subst 2597 1568 2596 2660 1992
+ 2201 1566
* 122 778
* 5 2663
+ 2664 1570
+ 2664 1
= 2665 2666
refl 2662
law 2668
subst 2667 1566 2595 2657 2669
+ 1 1570
= 2592 2671
refl 2591
law 2673
subst 2672 1567 2201 2250 2674
subst 2593 2662 2596 2670 2675
subst 2593 2596 1568 2661 2676
+ 1682 1680
+ 2678 788
= 2679 2354
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
+ 17 0
add0 17
law 2688
+ 256 0
+ 2690 1260
= 2317 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
+ 1553 810
= 2699 2309
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
+ 1554 810
= 2707 1080
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
+ 1682 788
= 2715 1855
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
+ 1680 788
= 2723 2354
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
+ 256 17
+ 2731 1260
= 2679 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2730 2739
imp 2722 2740
+ 1717 1308
= 2742 1864
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
+ 1717 122
+ 2750 1308
= 2751 2026
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2386 2758
imp 2749 2759
all 2760
+ 1914 1721
= 2762 2535
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
+ 1914 122
+ 2770 1721
+ 143 1723
= 2771 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 1740 2779
imp 2769 2780
all 2781
all 2782
+ 1129 1753
= 2784 2068
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 1772 2791
imp 2563 2792
all 2793
all 2794
all 2795
spec 1144 137 1165
spec 2796 1567 2797
spec 2783 17 2798
spec 2761 1566 2799
spec 2741 0 2800
= 2715 2354
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
spec 53 17 1165
* 256 51
+ 2810 1260
= 2317 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
+ 1681 788
= 2819 2120
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
* 17 1681
+ 2827 788
+ 2139 1260
= 2828 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2826 2836
+ 1716 1308
= 2838 1310
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
* 17 1716
+ 2846 1308
+ 853 776
= 2847 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2845 2855
all 2856
+ 851 1721
= 2858 2159
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2404 2865
all 2866
all 2867
spec 865 137 1165
spec 2868 259 2869
spec 2857 51 2870
spec 2837 17 2871
mp 1399 2872 1165
subst 2818 1567 1567 2248 2873
subst 2808 2139 17 2809 2874
mp 2714 2801 2875
= 259 1570
imp 2877 89
all 2878
imp 2879 89
imp 1617 2324
spec 607 137 1165
spec 2881 1566 2882
* 137 158
= 2884 1566
spec 2878 158 1165
* 256 156
= 2887 1
= 1 1570
subst 2889 1566 2595 2657 2118
* 137 2211
* 256 851
= 2892 1
* 5 695
* 17 1170
= 2895 70
spec 2653 122 2654
refl 2894
law 2898
subst 2896 695 2594 2897 2899
* 2616 122
* 1009 1
= 2902 1567
spec 2624 137 2625
spec 2903 122 2904
* 246 122
* 808 137
= 2907 2631
refl 2906
law 2909
subst 2908 246 2616 2655 2910
= 1 2907
* 808 1
= 2913 2196
all 2277
spec 86 137 1165
spec 2915 5 2916
spec 2914 122 2917
subst 2912 2906 2891 2918 2910
subst 2893 2906 2901 2911 2919
subst 2893 2901 2894 2905 2920
subst 2893 2894 2595 2900 2921
= 2887 259
refl 2884
law 2924
subst 2923 158 2211 2634 2925
subst 2888 2891 2595 2922 2926
subst 2888 2595 1566 2890 2927
mp 2885 2886 2928
intro 2929
mp 2880 2883 2930
mp 2706 2876 2931
subst 2698 2591 2591 2674 2932
subst 2686 2687 17 2689 2933
subst 2590 2591 1568 2677 2934
subst 2504 17 17 2583 2935
mp 2489 2581 2936
mp 2489 2937 2936
mp 2428 2481 2938
mp 2345 2419 2939
mp 2337 2940 1165
mp 2316 2327 2941
mp 1599 2307 2942
mp 1578 1595 2943
mp 1565 1569 2944
intro 2945
intro 2946
mp 1399 1165 1165
intro 2948
intro 2949
mp 1401 1165 2950
intro 2951
dne 2952
mp 1399 2947 2953
intro 2954
mp 704 1165 1165
intro 2956
intro 2957
mp 1401 1165 2958
intro 2959
dne 2960
mp 704 2955 2961
intro 2962
mp 1402 2963 1165
mp 1552 1165 2964
intro 2965
gen 2966
mp 1404 1537 2967
intro 2968
dne 2969
intro 2970
mp 1211 1165 1165
intro 2972
intro 2973
mp 1213 1165 2974
intro 2975
dne 2976
mp 1211 2971 2977
intro 2978
mp 1213 1165 2958
intro 2980
dne 2981
mp 704 2979 2982
intro 2983
mp 1214 2984 1165
mp 1391 1165 2985
intro 2986
gen 2987
mp 1216 1376 2988
intro 2989
dne 2990
intro 2991
imp 401 350
imp 397 2993
all 2994
imp 999 351
all 2996
imp 349 1604
all 2998
imp 2997 2999
spec 358 122 1165
spec 3000 17 3001
mp 2995 3002 1165
mp 1202 2992 3003
intro 3004
= 0 17
imp 3006 89
= 2 122
imp 3008 89
all 3009
imp 3010 89
= 0 1
imp 3012 89
imp 3013 364
imp 112 3014
spec 220 0 1165
spec 3015 17 3016
spec 112 17 1165
mp 3011 3017 3018
+ 279 257
+ 0 259
= 3020 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 926 89
imp 3028 3029
spec 340 17 1165
spec 3030 1 3031
mp 301 3032 1165
refl 0
law 3034
subst 201 0 17 1165 3035
mp 485 3033 3036
intro 3037
mp 3007 3019 3038
mp 491 3005 3039
intro 3040
= 0 122
imp 3042 89
= 2 137
imp 3044 89
all 3045
imp 3046 89
spec 3015 122 3016
spec 112 122 1165
mp 3047 3048 3049
+ 1752 257
= 3051 3021
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
+ 279 810
= 3059 2309
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
= 137 0
imp 3067 89
imp 3066 3068
spec 340 122 1165
spec 3069 5 3070
mp 3058 3071 1165
subst 201 0 122 1165 3035
mp 926 3072 3073
intro 3074
mp 3043 3050 3075
mp 932 3041 3076
mp 1199 1165 3077
intro 3078
gen 3079
mp 303 1165 3080
intro 3081
dne 3082
mp 1184 1165 3083
intro 3084
gen 3085
mp 303 1165 3086
intro 3087
dne 3088
intro 3089
intro 3090
intro 3091
gen 3092
gen 3093
mp 1164 1169 3094
intro 3095
+ 137 122
+ 3097 810
= 3098 1131
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
+ 3097 1079
= 1130 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
+ 778 137
+ 3114 788
+ 256 137
+ 3116 1260
= 3115 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
+ 3116 788
= 3125 2354
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
= 3115 2354
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3132 3139
imp 3124 3140
+ 772 256
+ 3142 1308
= 3143 1310
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
= 3143 1698
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 2386 3157
imp 3150 3158
all 3159
spec 2415 145 2416
spec 3160 18 3161
spec 3141 25 3162
+ 778 788
= 3164 1855
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
+ 2025 788
= 3172 2732
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3171 3179
+ 772 1308
= 3181 1310
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
+ 2046 1308
= 3189 2457
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3188 3196
all 3197
spec 2477 122 2478
spec 3198 17 3199
spec 3180 5 3200
mp 1087 3201 1165
mp 3113 3163 3202
+ 137 788
= 3204 1261
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
+ 1113 788
+ 1115 1260
= 3212 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3211 3220
+ 256 1308
= 3222 1310
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
+ 17 256
+ 3230 1308
+ 1115 776
= 3231 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3229 3239
all 3240
+ 1113 1721
+ 1115 1723
= 3242 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 2404 3250
all 3251
all 3252
spec 1127 137 1165
spec 3253 5 3254
spec 3241 1 3255
spec 3221 17 3256
mp 1096 3257 1165
mp 3105 3203 3258
intro 3259
intro 3260
gen 3261
gen 3262
gen 3263
gen 3264
gen 3265
mp 1145 3096 3266
intro 3267
+ 122 256
+ 3269 810
+ 122 137
+ 3271 1079
= 3270 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
+ 137 778
+ 3280 788
+ 137 256
+ 3282 1260
= 3281 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
+ 3269 881
= 3291 3272
imp 3292 89
all 3293
imp 3294 89
spec 3288 5 1165
spec 3293 1 1165
= 3291 1
+ 17 571
+ 256 881
+ 122 3300
= 3301 1
+ 17 572
+ 137 810
+ 122 3304
= 3305 1
+ 2204 1115
+ 3271 810
= 1 3308
= 3308 1
+ 1115 2204
+ 3271 2206
= 3312 1
+ 2204 122
+ 17 3314
+ 2206 1
+ 122 3316
+ 2206 123
= 3317 3318
+ 137 8
+ 5 138
= 3320 3321
all 3322
spec 34 17 1165
spec 3323 2204 3324
spec 3319 122 3325
+ 122 2204
+ 17 3327
+ 137 2206
+ 122 3329
= 3330 123
+ 1 137
= 138 3332
spec 15 122 1165
spec 3333 2204 3334
refl 3328
law 3336
subst 3331 3327 3314 3335 3337
+ 3271 1
+ 122 138
= 3339 3340
+ 137 5
+ 3342 1
= 3343 3320
all 3344
spec 23 17 1165
spec 3345 122 3346
spec 3341 2204 3347
subst 3313 3328 3315 3338 3348
subst 3313 3315 3307 3326 3349
= 3308 3339
refl 1116
law 3352
subst 3351 259 2204 2246 3353
subst 3310 3311 3307 3350 3354
subst 3309 1116 3307 3355 3353
= 3305 123
= 3304 1
= 3304 138
refl 572
law 3360
subst 3359 259 2204 2246 3361
subst 3358 3327 3314 3335 3362
refl 3303
law 3364
subst 3357 572 3314 3363 3365
subst 3306 3315 3307 3326 3366
subst 3306 3307 1116 3356 3367
= 3301 123
refl 3299
law 3370
subst 3369 571 572 1165 3371
subst 3302 3303 1116 3368 3372
* 5 256
+ 3374 1113
= 1 3301
+ 3374 137
+ 17 3377
* 17 778
+ 3379 1
+ 122 3380
+ 3379 123
= 3381 3382
spec 3323 3374 3324
spec 3383 137 3384
= 3300 1
+ 137 3374
+ 256 1
+ 1 256
= 3388 3389
spec 15 137 1165
spec 3390 3374 3391
= 3300 3388
spec 2244 5 2245
refl 571
law 3395
subst 3393 257 3374 3394 3396
subst 3386 3387 3377 3392 3397
subst 3369 571 3377 3398 3371
subst 3302 3378 3375 3385 3399
subst 3376 3299 3375 3400 3371
+ 1113 3374
+ 3269 3379
= 3403 1
+ 17 3387
+ 256 3379
+ 122 3406
= 3407 123
refl 3405
law 3409
subst 3408 3387 3377 3392 3410
+ 3269 1
+ 122 3388
= 3412 3413
spec 3345 137 3346
spec 3414 3374 3415
subst 3404 3405 3378 3411 3416
subst 3404 3378 3375 3385 3417
= 3291 3412
refl 1114
law 3420
subst 3419 257 3374 3394 3421
subst 3298 3402 3375 3418 3422
subst 3298 3375 3299 3401 3423
subst 3298 3299 1116 3373 3424
mp 1117 3297 3425
intro 3426
mp 3295 3296 3427
intro 3428
mp 3290 1165 3429
intro 3430
gen 3431
mp 575 1165 3432
intro 3433
dne 3434
mp 3279 1165 3435
intro 3436
gen 3437
mp 578 1165 3438
intro 3439
dne 3440
intro 3441
gen 3442
gen 3443
gen 3444
gen 3445
mp 1128 3268 3446
intro 3447
+ 695 810
= 3449 1098
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
+ 695 1079
= 1097 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
* 778 137
+ 3465 788
+ 1170 1260
= 3466 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
+ 1170 788
= 3475 2354
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
= 3466 2354
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3482 3489
imp 3474 3490
* 772 256
+ 3492 1308
= 3493 1310
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
= 3493 1698
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 2386 3507
imp 3500 3508
all 3509
spec 2415 158 2416
spec 3510 69 3511
spec 3491 70 3512
= 1259 2505
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3171 3520
+ 637 776
= 1309 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3188 3529
all 3530
+ 156 1721
+ 637 1723
= 3532 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 2404 3540
all 3541
all 3542
spec 879 137 1165
spec 3543 122 3544
spec 3531 17 3545
spec 3521 5 3546
mp 1087 3547 1165
mp 3464 3513 3548
+ 851 788
+ 853 1260
= 3550 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3211 3558
+ 1009 1308
= 3560 2848
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3229 3567
all 3568
spec 2868 5 2869
spec 3569 1 3570
spec 3559 17 3571
mp 1096 3572 1165
mp 3456 3549 3573
intro 3574
intro 3575
gen 3576
gen 3577
gen 3578
gen 3579
gen 3580
mp 1112 3448 3581
intro 3582
+ 1129 881
= 3584 3106
imp 3585 89
all 3586
imp 3587 89
spec 3122 5 1165
spec 3586 1 1165
= 3584 1
+ 571 17
+ 3300 122
= 3593 1
+ 572 17
+ 3304 122
= 3596 1
= 1 3098
= 3098 1
+ 1 810
= 3098 3600
spec 3333 17 3334
refl 1065
law 3603
subst 3601 1064 1115 3602 3604
subst 3599 1116 3311 3354 3605
subst 3599 3311 3307 3350 3606
subst 3598 1065 3307 3607 3604
+ 3314 17
+ 2206 137
+ 3610 122
= 3611 1
+ 2204 1064
+ 2206 3097
= 3614 3316
refl 3613
law 3616
subst 3615 1064 1115 3602 3617
+ 3610 1
+ 2206 138
= 3619 3620
* 17 772
+ 3622 5
+ 3623 1
+ 3622 8
= 3624 3625
all 3626
spec 23 2204 1165
spec 3627 122 3628
spec 3621 17 3629
subst 3612 3613 3307 3618 3630
+ 1 122
= 3596 3632
refl 3595
law 3634
subst 3633 572 3314 3363 3635
subst 3597 3609 3307 3631 3636
subst 3597 3307 1065 3608 3637
= 3593 3632
refl 3592
law 3640
subst 3639 571 572 1165 3641
subst 3594 3595 1065 3638 3642
= 1 3593
+ 3377 17
+ 3379 256
+ 3646 122
= 3647 1
+ 3374 143
+ 3379 1129
= 3650 3380
spec 3390 17 3391
refl 3649
law 3653
subst 3651 143 1113 3652 3654
+ 3646 1
+ 3379 3388
= 3656 3657
* 122 772
+ 3659 5
+ 3660 1
+ 3659 8
= 3661 3662
all 3663
spec 23 3374 1165
spec 3664 137 3665
spec 3658 17 3666
subst 3648 3649 3375 3655 3667
subst 3639 571 3377 3398 3641
subst 3594 3645 3375 3668 3669
subst 3644 3592 3375 3670 3641
+ 1 881
= 3584 3672
refl 1063
law 3674
subst 3673 143 1113 3652 3675
subst 3591 1114 3402 3422 3676
subst 3591 3402 3375 3418 3677
subst 3591 3375 3592 3671 3678
subst 3591 3592 1065 3643 3679
mp 1066 3590 3680
intro 3681
mp 3588 3589 3682
intro 3683
mp 3124 1165 3684
intro 3685
gen 3686
mp 575 1165 3687
intro 3688
dne 3689
mp 3113 1165 3690
intro 3691
gen 3692
mp 578 1165 3693
intro 3694
dne 3695
intro 3696
gen 3697
gen 3698
gen 3699
gen 3700
mp 1077 3583 3701
intro 3702
= 1148 17
imp 3704 89
all 3705
imp 3706 89
= 281 2616
imp 3708 89
all 3709
imp 3710 89
= 1173 122
imp 3712 89
all 3713
imp 3714 89
spec 3713 1 1165
= 1171 1
* 137 281
* 256 246
= 3719 1
= 3719 259
refl 3718
law 3722
subst 3721 281 5 1165 3723
subst 3720 246 17 1165 3724
* 1 2594
= 1 3719
* 137 2222
* 256 2616
= 3729 1
* 1 695
* 5 1170
= 3732 59
refl 3731
law 3734
subst 3733 695 2594 2897 3735
* 2631 122
* 3374 1
* 5 259
= 3738 3739
spec 85 137 2215
spec 3740 122 3741
* 241 122
* 257 137
= 3744 2631
spec 2653 1 2654
refl 3743
law 3747
subst 3745 241 2631 3746 3748
= 1 3744
spec 2915 1 2916
spec 2644 122 3751
subst 3750 3743 3728 3752 3748
subst 3730 3743 3737 3749 3753
subst 3730 3737 3731 3742 3754
subst 3730 3731 3726 3736 3755
spec 2632 1 2633
subst 3721 281 2222 3757 3723
subst 3720 3728 3726 3756 3758
subst 3727 3718 3726 3759 3723
* 2594 1
* 2600 5
= 3762 1
* 122 2631
* 137 3374
= 3765 1
* 2222 137
* 2616 1
* 5 241
= 3768 3769
spec 85 122 2215
spec 3770 137 3771
* 281 137
* 246 256
= 3774 2204
refl 3773
law 3776
subst 3775 281 2222 3757 3777
= 1 3774
spec 2645 1 2646
spec 2235 137 3780
subst 3779 3773 3764 3781 3777
subst 3766 3773 3767 3778 3782
subst 3766 3767 3726 3772 3783
* 122 241
* 137 257
= 3786 241
refl 3785
law 3788
subst 3787 241 2631 3746 3789
* 2600 1
* 137 259
= 3791 3792
spec 2645 137 2646
spec 3793 1 3794
subst 3763 3785 3764 3790 3795
subst 3763 3764 3726 3784 3796
= 1171 64
refl 1148
law 3799
subst 3798 695 2594 2897 3800
subst 3717 3761 3726 3797 3801
subst 3717 3726 3718 3760 3802
subst 3717 3718 17 3725 3803
mp 3704 3716 3804
intro 3805
mp 3715 1165 3806
intro 3807
gen 3808
mp 549 1165 3809
intro 3810
dne 3811
intro 3812
imp 3711 550
imp 550 3711
imp 3815 89
imp 3814 3816
imp 1013 349
imp 349 1013
imp 3819 89
imp 3818 3820
imp 3821 89
imp 2999 3822
spec 1049 1 1165
spec 1048 122 3824
spec 3823 17 3825
mp 1202 3826 1165
mp 3814 1165 1165
intro 3828
intro 3829
mp 3817 3827 3830
intro 3831
dne 3832
mp 3711 3833 1165
mp 550 3813 3834
intro 3835
mp 1202 3836 3003
intro 3837
= 241 5
imp 3839 89
all 3840
imp 3841 89
= 1 246
refl 281
law 3844
subst 3843 281 5 1165 3845
subst 711 281 2222 3757 3846
subst 3842 5 2222 3847 1165
mp 3711 3838 3848
mp 3707 1165 3849
intro 3850
gen 3851
mp 549 1165 3852
intro 3853
dne 3854
intro 3855
intro 3856
intro 3857
gen 3858
gen 3859
gen 3860
mp 1062 3703 3861
intro 3862
= 59 158
imp 3864 89
all 3865
imp 3866 89
imp 345 913
imp 349 3868
all 3869
imp 3870 89
imp 909 3871
imp 3872 89
imp 3873 89
imp 97 3874
imp 3875 89
imp 401 913
imp 345 3877
all 3878
imp 3879 89
imp 1224 3880
imp 3881 89
imp 3882 89
imp 909 3883
imp 3884 89
= 59 156
imp 3886 89
all 3887
imp 3888 89
= 59 695
imp 3890 89
all 3891
imp 3892 89
* 137 51
= 59 3894
imp 3895 89
all 3896
imp 3897 89
imp 3893 3898
imp 3889 3899
imp 3885 3900
= 59 2139
imp 3902 89
all 3903
imp 3904 89
imp 1017 3905
imp 1021 3906
imp 1237 3907
all 3908
imp 999 401
imp 397 3910
all 3911
imp 3912 89
imp 991 3913
imp 3914 89
imp 3915 89
imp 995 3916
imp 3917 89
imp 1013 1021
imp 1017 3919
imp 3918 3920
all 3921
all 3922
spec 1028 1 1165
spec 1027 5 3924
spec 3923 51 3925
spec 3909 17 3926
spec 3901 1 3927
spec 924 1 1165
spec 923 5 3929
mp 356 3930 1165
mp 3876 3928 3931
= 2209 70
spec 3865 17 1165
= 1 158
refl 70
law 3936
subst 3935 70 2209 2225 3937
mp 3933 3934 3938
intro 3939
mp 3867 3932 3940
mp 1041 3941 1165
subst 277 2139 17 2809 3942
intro 3943
mp 1042 1165 3944
= 70 246
imp 3946 89
all 3947
imp 3948 89
imp 389 3949
spec 1036 1 1165
spec 1035 17 3951
spec 3950 5 3952
mp 345 3953 1165
intro 3954
mp 1043 3945 3955
intro 3956
intro 3957
gen 3958
gen 3959
gen 3960
mp 1050 3863 3961
intro 3962
= 241 637
imp 3964 89
all 3965
imp 3966 89
* 122 64
= 3968 69
spec 3965 64 1165
* 5 17
* 137 3971
= 3972 1
* 281 5
* 246 17
= 3975 2209
refl 3974
law 3977
subst 3976 281 17 1165 3978
= 1 3975
spec 2235 5 3780
subst 3980 3974 3968 3981 3978
subst 3973 3974 69 3979 3982
mp 3969 3970 3983
intro 3984
mp 3967 1165 3985
intro 3986
gen 3987
mp 541 1165 3988
intro 3989
dne 3990
intro 3991
gen 3992
gen 3993
gen 3994
mp 1037 3963 3995
intro 3996
= 59 2663
imp 3998 89
all 3999
imp 4000 89
* 122 256
= 59 4002
imp 4003 89
all 4004
imp 4005 89
* 137 772
= 59 4007
imp 4008 89
all 4009
imp 4010 89
* 137 778
= 59 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 349
imp 4011 4017
all 4018
imp 4019 89
imp 4006 4020
imp 4021 89
imp 4022 89
imp 4001 4023
imp 4024 89
imp 4025 89
all 4026
* 256 769
= 59 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 748
all 4033
imp 4034 89
imp 349 4035
imp 4036 89
imp 4037 89
imp 4011 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
spec 966 2616 1165
spec 4043 2211 4044
= 70 2594
imp 4046 89
all 4047
imp 4048 89
= 281 4002
imp 4050 89
all 4051
imp 4052 89
= 281 2663
imp 4054 89
all 4055
imp 4056 89
mp 4022 1165 1165
intro 4058
intro 4059
mp 4024 1165 4060
intro 4061
dne 4062
mp 4019 1165 1165
intro 4064
intro 4065
mp 4021 4063 4066
intro 4067
dne 4068
spec 4018 17 4069
= 1009 1009
spec 4055 256 1165
refl 1009
law 4073
mp 4071 4072 4074
intro 4075
mp 4057 4070 4076
= 851 851
spec 4051 137 1165
refl 851
law 4080
mp 4078 4079 4081
intro 4082
mp 4053 4077 4083
= 281 2600
imp 4085 89
all 4086
imp 4087 89
= 70 2600
imp 4089 89
all 4090
imp 4091 89
imp 550 3842
imp 245 4093
= 259 17
imp 4095 89
all 4096
imp 4097 89
= 259 5
imp 4099 89
all 4100
imp 4101 89
imp 277 4102
imp 4098 4103
all 4104
spec 971 17 1165
spec 4105 5 4106
spec 4094 2594 4107
= 281 4012
imp 4109 89
all 4110
imp 4111 89
= 281 4007
imp 4113 89
all 4114
imp 4115 89
* 256 772
= 59 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 345
imp 4032 4122
= 70 4012
imp 4124 89
all 4125
imp 4126 89
all 4123
imp 4128 89
imp 4127 4129
= 70 4007
imp 4131 89
all 4132
imp 4133 89
imp 4130 89
imp 4135 89
imp 4134 4136
mp 4135 1165 1165
intro 4138
intro 4139
mp 4137 1165 4140
intro 4141
dne 4142
mp 4128 1165 1165
intro 4144
intro 4145
mp 4130 4143 4146
intro 4147
dne 4148
spec 4123 17 4149
mp 4116 4150 1165
mp 4112 4151 1165
mp 542 4108 4152
* 256 778
= 59 4154
imp 4155 89
all 4156
imp 4157 89
= 2913 257
imp 4159 89
all 4160
imp 4161 89
imp 277 4162
* 881 1
= 4164 810
imp 4165 89
all 4166
imp 4167 89
imp 277 4168
all 4169
spec 980 122 1165
spec 4170 1 4171
spec 4163 137 4172
imp 1289 999
imp 1449 4174
= 259 778
imp 4176 89
all 4177
imp 4178 89
all 4175
imp 4180 89
imp 4179 4181
= 259 772
imp 4183 89
all 4184
imp 4185 89
imp 4182 89
imp 4187 89
imp 4186 4188
mp 4187 1165 1165
intro 4190
intro 4191
mp 4189 1165 4192
intro 4193
dne 4194
mp 4180 1165 1165
intro 4196
intro 4197
mp 4182 4195 4198
intro 4199
dne 4200
spec 4175 1 4201
= 2233 4007
imp 4203 89
all 4204
imp 4205 89
imp 4162 277
imp 3068 4207
= 256 0
imp 4209 89
imp 4168 277
imp 4210 4211
all 4212
spec 986 122 1165
spec 4213 1 4214
spec 4208 778 4215
mp 3029 4216 1165
mp 4134 1165 1165
intro 4218
intro 4219
mp 4137 1165 4220
intro 4221
dne 4222
subst 4032 5 281 3846 4223
mp 4206 4217 4224
mp 1289 4202 4225
= 2233 4012
imp 4227 89
all 4228
imp 4229 89
spec 4208 256 4215
mp 3029 4231 1165
mp 4127 1165 1165
intro 4233
intro 4234
mp 4130 4143 4235
intro 4236
dne 4237
subst 4121 5 281 3846 4238
mp 4230 4232 4239
mp 999 4226 4240
mp 397 4173 4241
subst 4158 281 5 1165 4242
mp 4092 4153 4243
mp 4088 1165 4244
intro 4245
gen 4246
mp 549 4084 4247
intro 4248
dne 4249
mp 4049 1165 4250
intro 4251
gen 4252
mp 4027 4045 4253
intro 4254
dne 4255
mp 1021 1165 4256
intro 4257
= 1 853
= 2222 0
refl 5
law 4261
subst 509 5 0 1165 4262
spec 49 17 1165
subst 4260 0 5 4263 4264
refl 3971
law 4266
subst 4259 3971 0 4265 4267
spec 102 1 1165
subst 277 0 3971 4268 4269
mp 1021 1165 4270
intro 4271
mp 338 4258 4272
intro 4273
dne 4274
intro 4275
intro 4276
intro 4277
gen 4278
gen 4279
gen 4280
gen 4281
gen 4282
mp 1029 3997 4283
intro 4284
spec 540 1 1165
= 137 203
imp 4287 89
all 4288
spec 208 122 1165
mp 3029 4290 1165
= 158 17
* 158 203
= 4293 230
* 156 203
* 122 203
= 4295 4296
= 156 122
imp 4297 4298
* 785 203
= 4300 231
= 785 5
imp 4301 4302
all 4303
spec 239 158 1165
spec 4304 17 4305
spec 4299 1 4306
= 2639 281
= 2629 1
* 1170 17
= 4310 1
spec 2653 17 2654
subst 4311 156 851 4312 1165
= 1 4310
* 2594 5
* 2600 17
= 4316 1
spec 3793 5 3794
subst 4317 1566 2617 2656 4318
subst 4317 2617 2595 2651 4319
= 4310 2209
refl 1146
law 4322
subst 4321 695 2594 2897 4323
subst 4311 4315 2595 4320 4324
subst 4314 1146 2595 4325 4323
subst 4309 2620 2595 2627 2637
subst 4309 2595 1146 4326 4327
subst 4309 1146 851 4313 4328
subst 4308 137 203 1165 4329
mp 4294 4307 4330
mp 4292 1165 4331
intro 4332
gen 4333
mp 4289 4291 4334
intro 4335
dne 4336
mp 274 4286 4337
intro 4338
mp 542 1165 4339
intro 4340
gen 4341
mp 976 1165 4342
intro 4343
dne 4344
intro 4345
intro 4346
gen 4347
gen 4348
gen 4349
mp 987 4285 4350
intro 4351
= 1148 156
imp 4353 89
all 4354
imp 4355 89
spec 4354 1 1165
= 1146 1
* 122 70
= 2884 241
refl 4359
law 4361
subst 4360 70 5 1165 4362
* 1 853
= 1 2884
= 2884 1
* 122 2209
= 2891 1
* 1 637
= 2894 59
spec 2632 17 2633
refl 4369
law 4372
subst 4370 637 853 4371 4373
* 2222 17
spec 3770 17 3771
* 281 17
= 2906 2222
refl 4377
law 4379
subst 4378 281 2222 3757 4380
= 1 2906
spec 2235 17 3780
subst 4382 4377 4367 4383 4380
subst 4368 4377 4375 4381 4384
subst 4368 4375 4369 4376 4385
subst 4368 4369 4364 4374 4386
subst 4360 70 2209 2225 4362
subst 4366 4367 4364 4387 4388
subst 4365 4359 4364 4389 4362
* 853 1
= 4315 1
* 17 2222
= 2617 1
* 2209 122
spec 2214 122 2216
* 70 122
= 2628 2631
refl 4397
law 4399
subst 4398 70 2209 2225 4400
= 1 2628
spec 2232 122 2238
subst 4402 4397 4393 4403 4400
subst 4394 4397 4395 4401 4404
subst 4394 4395 4364 4396 4405
* 17 281
= 1566 281
refl 4407
law 4409
subst 4408 281 2222 3757 4410
= 3761 3785
spec 2236 122 2237
spec 4412 1 4413
subst 4392 4407 4393 4411 4414
subst 4392 4393 4364 4406 4415
= 1146 64
refl 973
law 4418
subst 4417 637 853 4371 4419
subst 4358 4391 4364 4416 4420
subst 4358 4364 4359 4390 4421
subst 4358 4359 158 4363 4422
mp 974 4357 4423
intro 4424
mp 4356 1165 4425
intro 4426
gen 4427
mp 276 1165 4428
intro 4429
dne 4430
intro 4431
gen 4432
gen 4433
gen 4434
mp 981 4352 4435
intro 4436
= 241 17
imp 4438 89
all 4439
imp 4440 89
= 259 122
imp 4442 89
all 4443
imp 4444 89
= 2234 17
spec 4443 59 1165
* 256 69
= 4448 1
* 808 5
= 4450 1
= 4450 64
refl 2233
law 4453
subst 4452 246 122 1165 4454
subst 4451 281 17 1165 4455
= 1 4450
spec 2914 1 2917
subst 4457 2233 2234 4458 4454
subst 4449 2233 17 4456 4459
mp 4446 4447 4460
intro 4461
mp 4445 1165 4462
intro 4463
gen 4464
mp 541 1165 4465
intro 4466
dne 4467
mp 4441 1165 4468
intro 4469
gen 4470
mp 541 1165 4471
intro 4472
dne 4473
intro 4474
intro 4475
gen 4476
gen 4477
gen 4478
mp 972 4437 4479
intro 4480
= 25 17
imp 4482 89
all 4483
imp 4484 89
= 123 122
imp 4486 89
all 4487
imp 4488 89
imp 397 748
all 4490
imp 4491 89
imp 349 4492
imp 4493 89
imp 4494 89
imp 401 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4489 4500
= 25 137
imp 4502 89
all 4503
imp 4504 89
imp 4505 961
all 4506
spec 964 5 1165
spec 4507 5 4508
spec 4501 1 4509
spec 107 5 1165
mp 4485 4510 4511
gen 4512
gen 4513
mp 967 4481 4514
intro 4515
= 25 448
imp 4517 89
all 4518
imp 4519 89
imp 4520 961
all 4521
all 4522
imp 964 4523
all 4524
= 25 0
imp 4526 89
all 4527
imp 4528 89
imp 4529 961
all 4530
all 4531
ind 964
imp 345 431
all 4534
imp 4535 89
imp 92 4536
imp 4537 89
imp 4538 89
imp 349 4539
imp 4540 89
spec 959 1 1165
= 70 17
imp 4543 89
all 4544
imp 4545 89
imp 345 345
imp 349 4547
all 4548
imp 4549 89
imp 4546 4550
imp 4551 89
imp 4552 89
imp 277 4553
imp 4554 89
spec 429 5 1165
mp 4529 4556 1165
subst 509 5 0 4557 4262
spec 439 1 1165
subst 4555 0 5 4558 4559
mp 4541 4542 4560
intro 4561
intro 4562
gen 4563
gen 4564
mp 4532 4533 4565
= 1 5
imp 485 4567
= 492 17
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 470 4573
imp 4574 89
imp 491 4575
imp 4576 89
imp 4568 4577
imp 4578 89
imp 4579 89
all 4580
spec 534 1 1165
spec 533 5 4582
imp 419 89
all 4584
imp 4585 89
imp 625 89
all 4587
= 8 137
imp 4589 89
all 4590
imp 4591 89
= 25 256
imp 4593 89
all 4594
imp 4595 89
imp 4596 961
= 25 778
imp 4598 89
all 4599
imp 4600 89
imp 4601 961
all 4602
spec 4603 1 1165
spec 4597 17 4604
= 7 668
imp 4606 89
all 4607
imp 4608 89
spec 537 1 1165
spec 536 122 4610
= 123 668
imp 4612 89
all 4613
imp 4614 89
= 138 5
imp 4616 89
all 4617
imp 4618 89
imp 4619 196
imp 936 4620
= 690 17
imp 4622 89
all 4623
imp 4624 89
= 690 5
imp 4626 89
all 4627
imp 4628 89
imp 118 4629
imp 4625 4630
all 4631
spec 135 203 1165
spec 4632 17 4633
spec 4621 448 4634
mp 4576 1165 1165
intro 4636
intro 4637
mp 4578 1165 4638
intro 4639
dne 4640
mp 485 1165 3036
intro 4642
mp 3007 3019 4643
mp 491 4641 4644
mp 470 1165 1165
intro 4646
intro 4647
mp 4574 4645 4648
intro 4649
dne 4650
mp 470 4635 4651
mp 4615 4652 1165
mp 4609 4611 4653
mp 4592 4605 4654
imp 999 609
all 4656
imp 4657 89
imp 401 4658
imp 4659 89
imp 4660 89
imp 397 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
spec 4664 1 1165
= 17 122
imp 3067 4668
+ 259 122
= 4670 137
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 694 4675
imp 4676 89
imp 1254 4677
imp 4678 89
imp 4669 4679
imp 4680 89
imp 999 349
imp 401 4682
all 4683
imp 4684 89
imp 397 4685
imp 4686 89
imp 4687 89
imp 345 4688
imp 4689 89
imp 4690 4663
imp 4681 4691
= 5 137
imp 4209 4693
= 179 778
imp 4695 89
all 4696
imp 4697 89
+ 1079 17
= 4699 256
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
imp 1302 4706
imp 4707 89
imp 4694 4708
imp 4709 89
imp 1289 349
imp 345 4711
all 4712
imp 4713 89
imp 999 4714
imp 4715 89
imp 4716 89
imp 349 4717
imp 4718 89
imp 1289 4682
all 4720
imp 4721 89
imp 397 4722
imp 4723 89
imp 4724 89
imp 999 4725
imp 4726 89
imp 4719 4727
imp 4710 4728
all 4729
= 778 0
imp 4731 927
= 360 772
imp 4733 89
all 4734
imp 4735 89
= 179 772
imp 4737 89
all 4738
imp 4739 89
+ 1260 17
= 4741 122
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4740 4746
imp 4747 89
imp 4736 4748
imp 4749 89
imp 4732 4750
imp 4751 89
imp 1449 349
imp 345 4753
all 4754
imp 4755 89
imp 1289 4756
imp 4757 89
imp 4758 89
imp 349 4759
imp 4760 89
imp 1449 411
all 4762
imp 4763 89
imp 345 4764
imp 4765 89
imp 4766 89
imp 1289 4767
imp 4768 89
imp 4761 4769
imp 4752 4770
all 4771
all 4772
spec 953 122 1165
spec 4773 17 4774
spec 4730 5 4775
spec 4692 1 4776
mp 948 4777 1165
mp 625 4778 1165
mp 419 4667 4779
intro 4780
mp 4666 1165 4781
intro 4782
gen 4783
mp 4588 4655 4784
intro 4785
dne 4786
mp 4586 1165 4787
intro 4788
gen 4789
mp 4581 4583 4790
intro 4791
dne 4792
mp 961 1165 4793
intro 4794
subst 4555 0 5 4263 4559
mp 4541 4542 4796
intro 4797
mp 961 1165 4798
intro 4799
mp 338 4795 4800
intro 4801
dne 4802
intro 4803
gen 4804
gen 4805
intro 4806
gen 4807
mp 4525 4566 4808
mp 965 4516 4809
intro 4810
imp 397 4682
all 4812
imp 4813 89
imp 397 4814
imp 4815 89
imp 4816 89
imp 401 4817
imp 4818 89
imp 4819 4663
imp 999 748
all 4821
imp 4822 89
imp 349 4823
imp 4824 89
imp 4825 89
imp 397 4826
imp 4827 89
imp 345 4682
all 4829
imp 4830 89
imp 397 4831
imp 4832 89
imp 4833 89
imp 349 4834
imp 4835 89
imp 4828 4836
all 4837
spec 767 17 1165
spec 4838 122 4839
spec 4820 1 4840
+ 137 259
= 258 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
+ 256 1079
= 3304 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4690 4819
imp 4857 4858
+ 256 788
= 4860 1261
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 397 4711
all 4868
imp 4869 89
imp 999 4870
imp 4871 89
imp 4872 89
imp 401 4873
imp 4874 89
imp 4875 4719
imp 4867 4876
all 4877
+ 137 1308
= 4879 1310
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 401 4753
all 4887
imp 4888 89
imp 1289 4889
imp 4890 89
imp 4891 89
imp 345 4892
imp 4893 89
imp 4894 4761
imp 4886 4895
all 4896
all 4897
spec 630 122 1165
spec 4898 5 4899
spec 4878 17 4900
spec 4859 1 4901
imp 3067 486
+ 259 5
= 4904 137
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 704 4909
imp 4910 89
imp 1254 4911
imp 4912 89
imp 4903 4913
imp 4914 89
+ 17 810
= 4916 4850
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4915 4923
= 1 137
imp 337 4925
= 519 256
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 518 4931
imp 4932 89
imp 514 4933
imp 4934 89
imp 4926 4935
imp 4936 89
+ 778 281
= 309 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4937 4945
all 4946
spec 746 17 1165
spec 4947 122 4948
spec 4924 5 4949
mp 948 4950 1165
mp 4849 4902 4951
mp 625 4952 1165
mp 617 4841 4953
intro 4954
intro 4955
gen 4956
gen 4957
gen 4958
gen 4959
mp 954 4811 4960
intro 4961
spec 97 5 1165
mp 909 1165 4963
spec 97 1 1165
mp 97 1165 4965
spec 904 1 1165
spec 903 51 4967
spec 1051 1 1165
mp 345 4969 1165
mp 349 4970 1165
mp 350 4968 4971
intro 4972
intro 4973
gen 4974
mp 916 4966 4975
intro 4976
mp 919 4964 4977
intro 4978
intro 4979
gen 4980
gen 4981
mp 925 4962 4982
intro 4983
spec 92 5 1165
subst 550 5 1 1165 4985
intro 4986
gen 4987
gen 4988
mp 905 4984 4989
intro 4990
= 1392 1080
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 704 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
= 1392 4850
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
all 1433
imp 5014 89
imp 1254 5015
imp 4727 5016
imp 1449 748
all 5018
imp 5019 89
imp 349 5020
imp 5021 89
imp 5022 89
imp 1289 5023
imp 5024 89
+ 1459 246
= 5026 594
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 514 5036
imp 5025 5037
all 5038
spec 849 137 1165
spec 5039 122 5040
spec 5017 17 5041
mp 1008 5042 1165
mp 932 5043 1165
= 1425 1855
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 1258 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
= 1 3971
imp 4209 5058
+ 1079 5
= 5060 853
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 1258 5065
imp 5066 89
imp 1302 5067
imp 5068 89
imp 5059 5069
imp 5070 89
imp 5071 89
all 5072
imp 337 4259
= 519 2594
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 518 5079
imp 5080 89
imp 514 5081
imp 5082 89
imp 5074 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
spec 534 64 1165
spec 5088 137 5089
= 1460 1864
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 1306 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
spec 5101 1 1165
mp 5068 1165 1165
intro 5105
intro 5106
mp 5070 1165 5107
intro 5108
dne 5109
mp 1302 5110 1165
mp 1258 1165 1165
intro 5112
intro 5113
mp 5066 5111 5114
intro 5115
dne 5116
mp 1258 1165 5117
* 769 2594
+ 5119 788
= 5120 1855
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
+ 5119 1260
= 1425 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
* 1458 122
+ 5136 1308
* 1458 2600
+ 5138 776
= 5137 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
+ 5138 1308
= 5147 1698
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
= 5137 1698
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5154 5161
imp 5146 5162
* 1494 137
+ 5164 1721
= 5165 1724
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
= 5165 1733
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 1740 5179
imp 5172 5180
all 5181
* 778 3971
spec 1783 1079 1784
spec 5182 5183 5184
spec 5163 122 5185
+ 2594 1260
= 2317 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
+ 2600 776
= 2379 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
+ 853 1308
+ 2601 776
= 5203 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5202 5211
spec 2180 1 2181
spec 2867 3971 5213
spec 5212 778 5214
imp 4731 4259
+ 1260 5
= 5217 2594
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 1306 5222
imp 5223 89
imp 4736 5224
imp 5225 89
imp 5216 5226
imp 5227 89
= 1649 5195
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5228 5235
= 1 2594
imp 337 5237
= 519 2600
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 518 5243
imp 5244 89
imp 514 5245
imp 5246 89
imp 5238 5247
imp 5248 89
+ 4154 281
= 309 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5249 5257
all 5258
spec 746 3971 1165
spec 5259 256 5260
spec 5236 1 5261
mp 5071 5262 1165
mp 5194 5215 5263
mp 5135 5186 5264
+ 3492 776
= 1649 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
* 810 17
* 1307 122
= 5275 1
* 5 3379
* 772 853
= 1 5278
= 5278 1
* 5 881
* 17 783
= 5282 70
* 1 772
= 1260 5284
spec 66 778 1165
spec 5285 17 5286
refl 5281
law 5288
subst 5283 881 3379 5287 5289
* 2206 17
* 3622 1
* 17 1260
= 5292 5293
spec 2624 778 2625
spec 5294 17 5295
= 5275 2222
spec 5285 5 5286
refl 5274
law 5299
subst 5297 810 2206 5298 5300
= 1 5275
* 1307 1
* 772 70
= 5303 5304
* 1308 1
* 769 59
= 5306 5307
all 5308
spec 86 778 1165
spec 5309 5 5310
spec 5305 17 5311
subst 5302 5274 5183 5312 5300
subst 5280 5274 5291 5301 5313
subst 5280 5291 5281 5296 5314
subst 5280 5281 5277 5290 5315
refl 5183
law 5317
subst 5279 5183 5277 5316 5318
* 3622 122
= 5320 1
subst 5321 5281 5277 5290 5296
subst 5276 5291 5277 5322 5301
subst 5276 5277 5183 5319 5323
+ 778 1260
= 2819 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
+ 772 776
= 2838 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
* 1716 17
+ 5341 1308
+ 1307 776
= 5342 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5340 5350
+ 1913 1721
= 5352 1724
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
* 1913 17
+ 5360 1721
= 5361 3533
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5359 5368
all 5369
+ 156 1753
+ 637 1755
= 5371 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 1763 5379
all 5380
all 5381
spec 879 256 1165
spec 5382 810 5383
spec 5370 137 5384
spec 5351 17 5385
mp 5332 5386 1165
subst 5273 5274 5183 5324 5387
subst 5154 156 122 1165 5388
mp 5127 5265 5389
mp 5051 5118 5390
intro 5391
mp 5054 5104 5392
intro 5393
mp 5103 1165 5394
intro 5395
gen 5396
mp 5073 5090 5397
intro 5398
dne 5399
mp 5057 1165 5400
intro 5401
gen 5402
mp 5013 5044 5403
intro 5404
dne 5405
mp 5004 1165 5406
intro 5407
gen 5408
mp 276 1165 5409
intro 5410
dne 5411
intro 5412
intro 5413
intro 5414
gen 5415
gen 5416
gen 5417
gen 5418
mp 902 4991 5419
intro 5420
* 778 637
+ 785 5422
= 5423 3457
imp 5424 89
all 5425
imp 5426 89
spec 3472 69 1165
+ 156 4448
+ 637 2196
= 5429 5430
spec 5425 70 1165
= 5423 1
* 571 17
* 3300 122
= 5435 1
* 572 17
* 3304 122
= 5438 1
+ 2201 853
+ 695 2199
= 1 5441
= 5441 1
+ 853 2201
+ 2594 1
+ 1 2594
= 5445 5446
spec 15 853 1165
spec 5447 2201 5448
+ 853 2196
+ 2594 2199
= 5451 5445
refl 5450
law 5453
subst 5452 2196 2201 2293 5454
+ 1 2199
= 5441 5456
refl 5430
law 5458
subst 5457 637 853 4371 5459
subst 5443 5450 5444 5455 5460
subst 5443 5444 5440 5449 5461
subst 5442 5430 5440 5462 5459
* 3314 17
* 3610 122
= 5465 1
+ 2262 637
* 2206 122
+ 5468 695
= 5469 1
+ 2201 637
+ 2664 695
= 5472 2666
refl 5471
law 5474
subst 5473 637 853 4371 5475
+ 1 695
= 5469 5477
= 5468 1
subst 5479 2255 2201 2261 2267
refl 5467
law 5481
subst 5478 2262 2201 5480 5482
subst 5470 5471 5440 5476 5483
* 3610 1
+ 2263 241
= 5485 5486
* 3623 1
+ 5292 59
= 5488 5489
all 5490
spec 80 2204 1165
spec 5491 122 5492
spec 5487 17 5493
subst 5466 5467 5440 5484 5494
= 5438 2222
refl 5437
law 5497
subst 5496 572 3314 3363 5498
subst 5439 5464 5440 5495 5499
subst 5439 5440 5430 5463 5500
= 5435 2222
refl 5434
law 5503
subst 5502 571 572 1165 5504
subst 5436 5437 5430 5501 5505
* 5 1009
+ 5507 851
= 1 5435
* 3377 17
* 3646 122
= 5511 1
* 3374 17
+ 5513 156
* 3379 122
+ 5515 785
= 5516 1
+ 5507 156
* 17 2663
+ 5519 785
+ 5519 1
= 5520 5521
refl 5518
law 5523
subst 5522 156 851 4312 5524
= 5516 786
= 5515 1
* 5 808
* 17 807
= 5529 70
refl 5528
law 5531
subst 5530 808 1009 2258 5532
* 3379 1
* 17 1079
= 5534 5535
spec 2624 256 2625
spec 5536 17 5537
subst 5527 5528 5507 5533 5538
refl 5514
law 5540
subst 5526 5513 5507 5539 5541
subst 5517 5518 5508 5525 5542
* 3646 1
+ 5534 259
= 5544 5545
* 3660 1
* 3659 1
+ 5548 59
= 5547 5549
all 5550
spec 80 3374 1165
spec 5551 137 5552
spec 5546 17 5553
subst 5512 5514 5508 5543 5554
subst 5502 571 3377 3398 5504
subst 5436 5510 5508 5555 5556
subst 5509 5434 5508 5557 5504
+ 851 5507
+ 4002 1
+ 1 4002
= 5560 5561
spec 15 851 1165
spec 5562 5507 5563
+ 851 4448
+ 4002 5422
= 5566 5560
= 5422 1
* 256 3971
* 778 853
= 5570 1
* 257 17
* 881 122
= 5573 2222
refl 5572
law 5575
subst 5574 257 3374 3394 5576
= 1 5573
* 778 70
= 4164 5579
spec 2281 5 2282
spec 5580 17 5581
subst 5578 5572 5569 5582 5576
subst 5571 5572 5513 5577 5583
subst 5571 5513 5528 5538 5584
subst 5571 5528 5507 5533 5585
= 5422 1079
spec 2223 5 2224
refl 4448
law 5589
subst 5587 69 3971 5588 5590
subst 5568 5569 5507 5586 5591
refl 5565
law 5593
subst 5567 4448 5507 5592 5594
+ 1 5422
= 5423 5596
refl 5429
law 5598
subst 5597 156 851 4312 5599
subst 5433 5565 5559 5595 5600
subst 5433 5559 5508 5564 5601
subst 5433 5508 5434 5558 5602
subst 5433 5434 5430 5506 5603
mp 5431 5432 5604
intro 5605
mp 5427 5428 5606
intro 5607
mp 3474 1165 5608
intro 5609
gen 5610
mp 575 1165 5611
intro 5612
dne 5613
mp 3464 1165 5614
intro 5615
gen 5616
mp 578 1165 5617
intro 5618
dne 5619
intro 5620
gen 5621
gen 5622
gen 5623
gen 5624
mp 880 5421 5625
intro 5626
+ 4002 810
+ 2594 1079
= 5628 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
+ 4012 788
+ 2600 1260
= 5637 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
= 5566 5629
imp 5646 89
all 5647
imp 5648 89
spec 5643 69 1165
= 5565 5450
spec 5647 70 1165
= 5566 1
* 17 571
* 122 3300
= 5655 1
* 17 572
* 122 3304
= 5658 1
= 1 5451
= 5451 1
subst 5661 5444 5440 5449 5455
subst 5660 5450 5440 5662 5454
* 17 3314
* 122 3610
= 5665 1
+ 2205 853
+ 2207 2594
= 5668 5446
refl 5667
law 5670
subst 5669 2205 2201 2242 5671
* 122 3316
+ 2207 281
= 5673 5674
* 137 8
+ 246 241
= 5676 5677
all 5678
spec 74 17 1165
spec 5679 2204 5680
spec 5675 122 5681
subst 5666 5667 5440 5672 5682
= 5658 281
refl 5657
law 5685
subst 5684 572 3314 3363 5686
subst 5659 5664 5440 5683 5687
subst 5659 5440 5450 5663 5688
= 5655 281
refl 5654
law 5691
subst 5690 571 572 1165 5692
subst 5656 5657 5450 5689 5693
= 1 5655
* 17 3377
* 122 3646
= 5697 1
* 17 3374
+ 5699 851
* 122 3379
+ 5701 4002
= 5702 5561
= 5701 1
* 3971 256
= 4391 4407
spec 2624 17 2625
spec 5706 256 5707
* 69 256
* 637 778
= 5710 2220
refl 5709
law 5712
subst 5711 69 3971 5588 5713
= 1 5710
= 973 4359
spec 2236 5 2237
spec 5716 256 5717
subst 5715 5709 5699 5718 5713
subst 5704 5709 5705 5714 5719
subst 5704 5705 5507 5708 5720
refl 5700
law 5722
subst 5703 5699 5507 5721 5723
* 122 3380
+ 5701 281
= 5725 5726
spec 5679 3374 5680
spec 5727 137 5728
subst 5698 5700 5508 5724 5729
subst 5690 571 3377 3398 5692
subst 5656 5696 5508 5730 5731
subst 5695 5654 5508 5732 5692
subst 5653 5559 5508 5564 5595
subst 5653 5508 5654 5733 5734
subst 5653 5654 5450 5694 5735
mp 5651 5652 5736
intro 5737
mp 5649 5650 5738
intro 5739
mp 5645 1165 5740
intro 5741
gen 5742
mp 575 1165 5743
intro 5744
dne 5745
mp 5636 1165 5746
intro 5747
gen 5748
mp 578 1165 5749
intro 5750
dne 5751
intro 5752
gen 5753
gen 5754
gen 5755
gen 5756
mp 866 5627 5757
intro 5758
+ 783 881
+ 788 1079
+ 5761 137
= 5760 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 419 5775
+ 1681 808
+ 1308 259
+ 5778 137
= 5777 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 4828 5792
all 5793
spec 833 17 1165
spec 5794 5 5795
spec 5776 1 5796
mp 756 5797 1165
= 882 4842
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5013 89
= 1425 5325
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
= 1460 5333
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
= 778 203
imp 5830 89
all 5831
spec 441 256 1165
mp 1302 5833 1165
+ 1495 1721
+ 769 1723
= 5835 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
+ 778 851
* 1458 5847
+ 5848 1308
= 5849 5333
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
+ 137 2209
spec 5844 5857 1165
+ 256 2211
* 769 5859
+ 5860 1679
= 5861 5325
imp 5862 89
all 5863
imp 5864 89
spec 5854 122 1165
* 772 5857
+ 5867 807
+ 1307 5
* 778 5869
+ 256 5870
= 5868 5871
spec 5863 5869 1165
= 5861 1
+ 1679 807
* 1260 17
+ 5875 5876
+ 770 1679
* 1308 122
+ 5878 5879
= 5880 1
+ 1392 256
+ 5882 5876
+ 1681 2209
+ 5884 778
+ 5885 5879
+ 1681 17
* 1 5887
+ 778 5888
= 5886 5889
= 1 772
refl 778
law 5892
subst 5891 778 203 1165 5893
* 6 17
+ 1681 5895
+ 5896 778
+ 5897 5879
= 5898 1
* 1 3622
+ 3622 256
+ 5 5901
+ 5900 5902
+ 64 5903
* 203 5869
+ 256 5905
* 6 5887
+ 778 5907
= 1 5908
= 5908 1
+ 5 3622
+ 5900 5911
+ 64 5912
+ 256 5913
* 122 769
* 5 5915
+ 17 5915
+ 5916 5917
+ 3971 5918
+ 778 5919
= 5920 1
+ 256 5912
+ 64 5922
+ 778 5918
+ 3971 5924
+ 3971 1
= 5925 5926
= 5924 1
+ 256 5911
+ 5900 5929
+ 778 5917
+ 5916 5931
+ 5916 1
= 5932 5933
= 5931 1
+ 256 3622
+ 5 5936
+ 778 5915
+ 17 5938
= 5939 25
+ 778 1
+ 1 778
= 5941 5942
spec 15 256 1165
spec 5943 3622 5944
refl 5937
law 5946
subst 5940 5936 5901 5945 5947
+ 778 25
+ 17 5941
= 5949 5950
+ 772 8
+ 772 1
+ 5 5953
= 5952 5954
all 5955
spec 34 256 1165
spec 5956 5 5957
spec 5951 3622 5958
subst 5935 5937 5902 5948 5959
refl 5930
law 5961
subst 5934 5929 5902 5960 5962
+ 778 5933
+ 5916 5941
= 5964 5965
spec 5956 5900 5957
spec 5966 5911 5967
subst 5928 5930 5903 5963 5968
refl 5923
law 5970
subst 5927 5922 5903 5969 5971
+ 778 5926
+ 3971 5941
= 5973 5974
spec 5956 64 5957
spec 5975 5912 5976
subst 5921 5923 5904 5972 5977
= 5908 5941
= 5907 1
* 360 5911
+ 51 5
* 5982 5917
= 5983 1
+ 64 5900
+ 5911 5985
+ 3971 5916
+ 5917 5987
= 5988 1
+ 5900 3622
+ 64 5990
+ 5 5991
+ 5916 5915
+ 3971 5993
+ 17 5994
= 5995 1
+ 5 5990
+ 64 5997
+ 17 5993
+ 3971 5999
= 6000 5926
+ 17 5933
+ 5916 25
= 6002 6003
+ 122 8
+ 5 123
= 6005 6006
all 6007
spec 34 5 1165
spec 6008 5900 6009
spec 6004 3622 6010
refl 5998
law 6012
subst 6001 5997 5912 6011 6013
+ 17 5926
+ 3971 25
= 6015 6016
spec 6008 64 6009
spec 6017 5990 6018
subst 5996 5998 5913 6014 6019
+ 3622 5985
+ 5 6021
+ 5915 5987
+ 17 6023
= 6024 25
= 6023 1
+ 3622 5900
+ 64 6027
+ 5915 5916
+ 3971 6029
= 6030 5926
+ 5915 1
+ 1 5915
= 6032 6033
spec 15 3622 1165
spec 6034 5900 6035
refl 6028
law 6037
subst 6031 6027 5990 6036 6038
+ 5915 5926
+ 3971 6032
= 6040 6041
* 137 1458
+ 6043 8
+ 6043 1
+ 5 6045
= 6044 6046
all 6047
spec 34 3622 1165
spec 6048 64 6049
spec 6042 5900 6050
subst 6026 6028 5991 6039 6051
refl 6022
law 6053
subst 6025 6021 5991 6052 6054
+ 5917 1
+ 17 6032
= 6056 6057
= 169 6005
all 6059
spec 23 5 1165
spec 6060 3622 6061
spec 6058 5985 6062
subst 5989 6022 5992 6055 6063
subst 5989 5992 5913 6020 6064
* 51 5911
* 1 5911
+ 6066 6067
* 51 5917
* 5 5917
+ 6069 6070
= 6071 1
+ 5911 6067
+ 5917 6070
= 6074 6056
* 5 25
+ 3971 59
= 6076 6077
spec 74 1 1165
spec 73 5 6079
spec 6078 3622 6080
refl 6073
law 6082
subst 6075 6067 5985 6081 6083
+ 1 6070
= 6071 6085
= 6069 1
* 51 5
* 51 3622
+ 6088 6089
* 51 17
* 51 5915
+ 6091 6092
= 6093 1
+ 5 6089
+ 17 6092
= 6096 25
spec 56 3622 1165
refl 6095
law 6099
subst 6097 6089 3622 6098 6100
+ 1 6092
= 6093 6102
spec 56 5 1165
refl 6090
law 6105
subst 6103 6088 5 6104 6106
subst 6094 6095 5911 6101 6107
* 51 25
+ 6091 55
= 6109 6110
* 51 8
+ 6088 55
= 6112 6113
all 6114
spec 74 51 1165
spec 6115 5 6116
spec 6111 3622 6117
subst 6087 6090 5911 6108 6118
refl 6068
law 6120
subst 6086 6066 5911 6119 6121
subst 6072 6073 5986 6084 6122
* 5982 1
+ 55 59
= 6124 6125
all 6126
spec 80 51 1165
spec 6127 1 6128
spec 6126 5911 6129
subst 5984 6068 5986 6123 6130
subst 5984 5986 5913 6065 6131
* 360 5869
* 5982 5887
= 6134 6124
= 5887 1
spec 6034 5 6035
= 5887 42
* 1 769
= 776 6139
spec 66 772 1165
spec 6140 17 6141
refl 5869
law 6143
subst 6138 1307 3622 6142 6144
subst 6136 3623 5911 6137 6145
refl 6133
law 6147
subst 6135 5869 5911 6146 6148
= 5907 5888
= 6 1
+ 1 51
spec 15 1 1165
spec 14 51 6153
+ 5 51
= 1 6155
= 6155 1
+ 1 0
s 6158
+ 5 0
s 6160
= 6161 203
add0 1
law 6163
refl 6159
law 6165
subst 6162 6158 1 6164 6166
addS 1 0
law 6168
subst 6157 6159 203 6167 6169
refl 6152
law 6171
subst 6156 6152 203 6170 6172
subst 6151 6152 360 6154 6173
refl 5905
law 6175
subst 6150 203 360 6174 6176
subst 5980 6133 5981 6149 6177
subst 5980 5981 5913 6132 6178
refl 5906
law 6180
subst 5979 5905 5913 6179 6181
subst 5910 5914 5904 5978 6182
subst 5909 5906 5904 6183 6181
+ 64 5902
+ 6185 5900
+ 5915 778
+ 17 6187
+ 3971 6188
+ 6189 5916
= 6190 1
+ 5902 5900
+ 64 6192
+ 6188 5916
+ 3971 6194
= 6195 5926
= 6194 1
+ 5900 5901
+ 5 6198
spec 6004 5901 6010
+ 5901 5900
+ 5 6201
+ 6187 5916
+ 17 6203
= 6204 25
= 6203 1
+ 5900 256
+ 3622 6207
+ 5915 5933
+ 5916 6032
= 6209 6210
spec 6048 5900 6049
spec 6211 256 6212
+ 256 5900
+ 3622 6214
+ 778 5916
+ 5915 6216
= 6217 6032
spec 5943 5900 5944
refl 6215
law 6220
subst 6218 6214 6207 6219 6221
+ 6187 1
+ 5915 5941
= 6223 6224
+ 6043 5
+ 6226 1
= 6227 6044
all 6228
spec 23 3622 1165
spec 6229 256 6230
spec 6225 5900 6231
subst 6206 6215 6208 6222 6232
subst 6206 6208 6198 6213 6233
refl 6202
law 6235
subst 6205 6201 6198 6234 6236
+ 6188 1
+ 17 6223
= 6238 6239
spec 6060 5901 6061
spec 6240 5900 6241
subst 6197 6202 6199 6237 6242
subst 6197 6199 5903 6200 6243
refl 6193
law 6245
subst 6196 6192 5903 6244 6246
+ 6189 1
+ 3971 6238
= 6248 6249
+ 853 5
+ 6251 1
+ 853 8
= 6252 6253
all 6254
spec 23 64 1165
spec 6255 5902 6256
spec 6250 5900 6257
subst 6191 6193 5904 6247 6258
+ 6185 5876
+ 6189 5879
= 6261 6248
= 5879 1
* 5284 17
* 5 769
* 6265 122
= 6266 1
* 1 1307
* 5 1681
= 6269 59
refl 6268
law 6271
subst 6270 1307 3622 6142 6272
* 6265 1
* 5 776
= 6274 6275
spec 85 772 2215
spec 6276 17 6277
subst 6267 6268 5900 6273 6278
= 5879 2222
spec 6140 1 6141
refl 5876
law 6282
subst 6280 1260 5284 6281 6283
subst 6263 6264 5900 6279 6284
refl 6260
law 6286
subst 6262 5876 5900 6285 6287
+ 1 5879
= 5898 6289
* 203 5
+ 1307 6291
+ 6292 256
= 5897 1
+ 64 5911
+ 6295 256
+ 3971 5917
+ 6297 778
= 6298 1
+ 5911 256
+ 64 6300
+ 5917 778
+ 3971 6302
= 6303 5926
spec 6058 256 6062
refl 6301
law 6306
subst 6304 6300 5902 6305 6307
+ 6297 1
+ 3971 6056
= 6309 6310
spec 6255 5911 6256
spec 6311 256 6312
subst 6299 6301 6185 6308 6313
= 5897 5942
= 5896 1
+ 64 5
+ 3622 6317
+ 3971 17
+ 5915 6319
= 6320 1
+ 64 3623
+ 5915 17
+ 3971 6323
= 6324 5926
refl 6322
law 6326
subst 6325 3623 5911 6137 6327
spec 6042 5 6050
subst 6321 6322 6295 6328 6329
+ 3622 6291
+ 5915 5895
= 6332 6032
= 5895 1
* 360 5
* 5982 17
= 6336 1
+ 5 64
= 25 42
spec 15 5 1165
spec 6339 64 6340
+ 6088 64
+ 6091 3971
+ 1 3971
= 6343 6344
refl 6342
law 6346
subst 6345 6088 5 6104 6347
spec 6126 5 6129
subst 6337 6342 6338 6348 6349
subst 6337 6338 6317 6341 6350
= 5895 2209
refl 6291
law 6353
subst 6352 203 360 6174 6354
subst 6334 6335 6317 6351 6355
refl 6331
law 6357
subst 6333 6291 6317 6356 6358
+ 1 5895
= 5896 6360
refl 6292
law 6362
subst 6361 1307 3622 6142 6363
subst 6316 6331 6318 6359 6364
subst 6316 6318 6295 6330 6365
refl 6293
law 6367
subst 6315 6292 6295 6366 6368
subst 6294 6296 6185 6314 6369
+ 6293 5876
refl 6371
law 6372
subst 6290 6293 6185 6370 6373
subst 5899 6260 6186 6288 6374
subst 5899 6186 5904 6259 6375
subst 5899 5904 5906 6184 6376
subst 5890 203 778 5894 6377
= 5880 6289
refl 5877
law 6380
subst 6379 5875 5882 1165 6381
subst 5881 5883 5871 6378 6382
+ 2663 4007
+ 5900 6384
= 1 5880
+ 6384 5900
+ 4007 4028
+ 6388 5916
= 6389 1
+ 5900 4007
+ 2663 6391
+ 4007 5933
+ 4007 1
+ 5916 6394
= 6393 6395
+ 4028 8
+ 4028 1
+ 5 6398
= 6397 6399
all 6400
spec 34 2663 1165
spec 6401 5900 6402
spec 6396 4007 6403
+ 4007 5900
+ 2663 6405
+ 4028 5916
+ 4007 6407
= 6408 6394
+ 1 4028
= 6398 6410
spec 15 4007 1165
spec 6411 5900 6412
refl 6406
law 6414
subst 6409 6405 6391 6413 6415
+ 6388 1
+ 4007 6398
= 6417 6418
+ 4028 5
+ 6420 1
= 6421 6397
all 6422
spec 23 2663 1165
spec 6423 4007 6424
spec 6419 5900 6425
subst 6390 6406 6392 6416 6426
subst 6390 6392 6385 6404 6427
+ 6384 5876
+ 6388 5879
= 6430 6417
refl 6429
law 6432
subst 6431 5876 5900 6285 6433
= 5878 1
+ 4007 2663
spec 6411 2663 6412
+ 4007 807
+ 4028 1679
= 6439 6398
spec 5285 122 5286
refl 6438
law 6442
subst 6440 807 2663 6441 6443
+ 1 1679
= 5878 6445
spec 6140 137 6141
refl 5875
law 6448
subst 6446 1679 4007 6447 6449
subst 6435 6438 6436 6444 6450
subst 6435 6436 6384 6437 6451
subst 6379 5875 6384 6452 6381
subst 5881 6429 6387 6434 6453
subst 5881 6387 6385 6428 6454
subst 6386 5877 6385 6455 6381
+ 6391 2663
+ 5916 4028
+ 6458 4007
= 6459 1
+ 5900 6436
+ 4028 4007
+ 5916 6462
= 6463 5933
refl 6461
law 6465
subst 6464 6436 6384 6437 6466
+ 6458 1
+ 5916 6398
= 6468 6469
* 17 6043
+ 6471 5
+ 6472 1
+ 6471 8
= 6473 6474
all 6475
spec 23 5900 1165
spec 6476 4007 6477
spec 6470 2663 6478
subst 6460 6461 6385 6467 6479
+ 6391 807
+ 6458 1679
= 6482 6468
refl 6481
law 6484
subst 6483 807 2663 6441 6485
= 5861 6445
= 5860 1
+ 2209 137
* 772 6489
+ 2211 256
* 769 6491
= 6492 1
* 772 2209
+ 6494 1679
* 769 2211
+ 6496 770
= 6497 1
+ 5900 1679
+ 5916 770
= 6500 5933
refl 6499
law 6502
subst 6501 1679 4007 6447 6503
+ 1 770
= 6497 6505
= 6496 1
= 1 5879
* 1721 1
* 1458 59
= 6509 6510
all 6511
spec 86 772 1165
spec 6512 1 6513
spec 5308 17 6514
subst 6508 5876 6494 6515 6283
subst 6507 5876 6264 6284 6516
subst 6507 6264 6268 6278 6517
subst 6507 6268 5900 6273 6518
refl 6495
law 6520
subst 6506 6494 5900 6519 6521
subst 6498 6499 6391 6504 6522
+ 2211 1
* 769 6524
+ 6496 776
= 6525 6526
* 1458 8
+ 1721 1723
= 6528 6529
all 6530
spec 74 772 1165
spec 6531 2209 6532
spec 6527 137 6533
subst 6493 6495 6391 6523 6534
= 5860 776
spec 3390 2209 3391
refl 5867
law 6538
subst 6536 5857 6489 6537 6539
subst 6488 6490 6391 6535 6540
refl 5868
law 6542
subst 6487 5867 6391 6541 6543
subst 5874 6481 6457 6486 6544
subst 5874 6457 6385 6480 6545
subst 5874 6385 5877 6456 6546
subst 5874 5877 5871 6383 6547
mp 5872 5873 6548
intro 6549
mp 5865 5866 6550
intro 6551
mp 5856 5858 6552
intro 6553
mp 5846 1165 6554
intro 6555
gen 6556
mp 5832 5834 6557
intro 6558
dne 6559
mp 5829 1165 6560
intro 6561
gen 6562
mp 815 1165 6563
intro 6564
dne 6565
mp 5819 1165 6566
intro 6567
gen 6568
mp 818 1165 6569
intro 6570
dne 6571
mp 5809 1165 6572
intro 6573
gen 6574
mp 821 1165 6575
intro 6576
dne 6577
mp 5808 1165 6578
intro 6579
gen 6580
mp 824 5798 6581
intro 6582
dne 6583
intro 6584
intro 6585
gen 6586
gen 6587
gen 6588
mp 850 5759 6589
intro 6590
= 138 137
imp 6592 89
all 6593
imp 6594 89
imp 6595 5776
= 3388 256
imp 6597 89
all 6598
imp 6599 89
imp 6600 5793
all 6601
= 123 778
imp 6603 89
all 6604
imp 6605 89
imp 6606 826
all 6607
all 6608
spec 830 17 1165
spec 6609 17 6610
spec 6602 5 6611
spec 6596 1 6612
spec 107 17 1165
mp 4489 6613 6614
mp 756 6615 1165
intro 6616
gen 6617
gen 6618
gen 6619
mp 834 6591 6620
intro 6621
imp 4615 826
all 6623
all 6624
all 6625
imp 830 6626
all 6627
= 123 0
imp 6629 89
all 6630
imp 6631 89
imp 6632 826
all 6633
all 6634
all 6635
ind 830
* 256 0
+ 6638 156
+ 257 241
+ 6640 122
= 6639 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
spec 823 0 1165
* 137 0
+ 6653 2106
+ 246 281
+ 6655 17
= 6654 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
spec 6649 51 1165
* 122 0
+ 6665 2139
+ 6665 70
+ 6667 5
= 6666 6668
imp 6669 89
all 6670
imp 6671 89
spec 6661 0 1165
* 17 0
* 5 51
+ 6674 6675
* 5 0
+ 6674 6677
+ 6678 1
= 6676 6679
spec 6670 0 1165
+ 6665 6674
+ 6682 1
= 6666 6683
imp 401 4547
all 6685
imp 6686 89
imp 4546 6687
imp 6688 89
imp 6689 89
imp 393 6690
imp 6691 89
imp 397 345
imp 999 6693
all 6694
imp 6695 89
imp 389 6696
imp 6697 89
imp 6698 89
imp 1281 6699
imp 6700 89
imp 4663 114
imp 6701 6702
all 6703
imp 1289 411
all 6705
imp 6706 89
imp 345 6707
imp 6708 89
imp 6709 89
imp 999 6710
imp 6711 89
imp 6712 114
imp 1335 6713
all 6714
all 6715
spec 424 17 1165
spec 6716 5 6717
spec 6704 1 6718
spec 421 5 6719
mp 756 6720 1165
= 281 122
imp 6722 89
all 6723
imp 6724 89
imp 401 401
imp 349 6726
all 6727
imp 6728 89
imp 6725 6729
imp 6730 89
imp 6731 89
imp 550 6732
imp 6733 89
spec 429 17 1165
mp 6632 6735 1165
subst 486 17 0 6736 2583
spec 439 5 1165
subst 6734 0 17 6737 6738
mp 6692 6721 6739
refl 1
law 6741
subst 4567 1 5 6740 6742
= 6666 1
+ 6678 5
+ 6682 17
= 1 6746
= 6746 1
+ 0 5
spec 3 5 1165
= 6746 42
= 6682 1
+ 0 0
add0 0
law 6754
+ 0 6677
+ 0 6674
= 6757 2
mul0 5
law 6759
refl 6756
law 6761
subst 6758 6677 0 6760 6762
+ 1 6674
= 6682 6764
mul0 17
law 6766
refl 6678
law 6768
subst 6765 6674 0 6767 6769
subst 6752 6756 6753 6763 6770
subst 6752 6753 0 6755 6771
refl 6745
law 6773
subst 6751 6678 0 6772 6774
subst 6748 6749 5 6750 6775
subst 6747 6745 5 6776 6774
+ 0 6675
+ 0 2139
= 6779 2
spec 53 5 1165
refl 6778
law 6782
subst 6780 6675 5 6781 6783
+ 1 2139
= 6666 6785
refl 6676
law 6787
subst 6786 6674 0 6767 6788
subst 6744 6778 6749 6784 6789
subst 6744 6749 5 6750 6790
subst 6744 5 6745 6777 6791
subst 6684 5 1 6743 6792
mp 6680 6681 6793
intro 6794
mp 6672 6673 6795
intro 6796
mp 6663 6664 6797
intro 6798
mp 6651 6652 6799
intro 6800
intro 6801
intro 6802
gen 6803
gen 6804
gen 6805
mp 6636 6637 6806
imp 926 509
+ 241 5
= 6809 122
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 636 6814
imp 6815 89
imp 932 6816
imp 6817 89
imp 6808 6818
imp 6819 89
imp 6820 89
all 6821
imp 337 486
= 519 137
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 518 6828
imp 6829 89
imp 514 6830
imp 6831 89
imp 6823 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
spec 534 5 1165
spec 6837 17 6838
+ 5761 256
= 5760 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
+ 1681 1307
+ 1308 1260
+ 6855 778
= 6854 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
= 179 256
imp 6870 89
all 6871
imp 6872 89
imp 6873 6811
imp 6874 89
+ 785 774
+ 257 776
+ 6877 778
= 6876 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 345 3910
all 6891
imp 6892 89
imp 991 6893
imp 6894 89
imp 6895 89
imp 542 6896
imp 6897 89
= 123 772
imp 6899 89
all 6900
imp 6901 89
imp 401 4711
all 6903
imp 6904 89
imp 999 6905
imp 6906 89
imp 6907 89
imp 345 6908
imp 6909 89
+ 807 1459
+ 810 1723
+ 6912 137
= 6911 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6910 6926
imp 6902 6927
= 138 769
imp 6929 89
all 6930
imp 6931 89
+ 783 808
+ 788 259
+ 6934 137
= 6933 6935
imp 6936 89
all 6937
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
imp 4497 6948
imp 6932 6949
all 6950
= 123 1458
imp 6952 89
all 6953
imp 6954 89
imp 6955 826
all 6956
all 6957
spec 6958 5 1165
spec 6951 137 6959
spec 6928 17 6960
s 778
= 179 6962
imp 6963 89
all 6964
imp 6965 89
= 690 6
imp 6967 89
all 6968
imp 6969 89
imp 6970 131
spec 537 5 1165
spec 6971 256 6972
= 3388 6962
imp 6974 89
all 6975
imp 6976 89
= 690 778
imp 6978 89
all 6979
imp 6980 89
= 5941 5
imp 6982 89
all 6983
imp 6984 89
imp 6985 4629
imp 6981 6986
= 669 17
imp 6988 89
all 6989
imp 6990 89
= 669 5
imp 6992 89
all 6993
imp 6994 89
imp 118 6995
imp 6991 6996
all 6997
spec 135 6 1165
spec 6998 137 6999
spec 6987 670 7000
mp 6873 7001 1165
mp 6977 7002 1165
mp 6966 6973 7003
mp 4601 6961 7004
+ 122 1079
= 1078 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
+ 137 1260
= 3164 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 999 4711
all 7022
imp 7023 89
imp 999 7024
imp 7025 89
imp 7026 89
imp 397 7027
imp 7028 89
imp 7029 6910
imp 7021 7030
imp 1289 4753
all 7032
imp 7033 89
imp 1289 7034
imp 7035 89
imp 7036 89
imp 999 7037
imp 7038 89
imp 7039 4761
imp 3188 7040
all 7041
imp 1485 349
imp 401 7043
all 7044
imp 7045 89
imp 1449 7046
imp 7047 89
imp 7048 89
imp 345 7049
imp 7050 89
imp 345 7043
all 7052
imp 7053 89
imp 1449 7054
imp 7055 89
imp 7056 89
imp 349 7057
imp 7058 89
imp 7051 7059
imp 2404 7060
all 7061
all 7062
spec 630 137 1165
spec 7063 122 7064
spec 7042 5 7065
spec 7031 17 7066
= 1088 4850
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
= 3204 2354
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
= 2317 7014
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7081 7088
= 1649 1310
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 2386 7096
all 7097
spec 604 137 1165
spec 7098 5 7099
spec 7089 122 7100
= 5 122
imp 3067 7102
+ 259 17
= 7104 137
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 6873 7109
imp 7110 89
imp 1254 7111
imp 7112 89
imp 7103 7113
imp 7114 89
imp 4209 4925
= 5060 256
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 1258 7121
imp 7122 89
imp 1302 7123
imp 7124 89
imp 7116 7125
imp 7126 89
= 2317 5325
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7127 7134
= 1 256
imp 337 7136
= 519 778
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 518 7142
imp 7143 89
imp 514 7144
imp 7145 89
imp 7137 7146
imp 7147 89
+ 772 281
= 309 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7148 7156
all 7157
spec 746 122 1165
spec 7158 137 7159
spec 7135 5 7160
mp 7115 7161 1165
mp 7074 7101 7162
mp 7013 7067 7163
imp 4727 7029
imp 5025 4761
all 7166
spec 767 137 1165
spec 7167 122 7168
spec 7165 17 7169
mp 1008 7170 1165
mp 3918 7164 7171
mp 6898 7005 7172
+ 5136 774
+ 1721 776
+ 7175 772
= 7174 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
* 1494 122
+ 7190 1459
+ 1753 1723
+ 7192 769
= 7191 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
* 1939 122
+ 7207 1495
+ 1940 1755
+ 7209 1458
= 7208 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
v n12
* 7224 122
* 1939 17
+ 7225 7226
* 7224 5
+ 7228 1942
+ 7229 1494
= 7227 7230
imp 7231 89
all 7232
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
+ 256 1679
* 1939 7244
+ 7245 1495
= 7246 7210
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
spec 7241 593 1165
+ 137 807
* 1494 7258
* 1458 256
+ 7259 7260
= 7261 7193
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
spec 7254 122 1165
+ 122 808
* 1458 7270
* 769 137
+ 7271 7272
+ 5 1170
* 1458 7274
+ 7275 776
+ 7276 772
= 7273 7277
imp 7278 89
all 7279
imp 7280 89
spec 7266 5477 1165
* 769 593
+ 7283 783
* 769 5477
+ 7285 788
+ 7286 778
= 7284 7287
spec 7279 5 1165
+ 7272 256
= 7290 772
+ 7260 778
= 7292 769
+ 3465 5136
+ 881 1723
+ 7295 772
= 7294 7296
+ 1 1170
* 1458 7298
+ 7299 774
+ 7300 772
= 7273 7301
imp 7297 7302
imp 7293 7303
* 1494 778
+ 7305 772
= 7306 1458
+ 3492 5164
+ 788 1755
+ 7309 769
= 7308 7310
* 1494 3304
+ 7312 7260
+ 1 1185
* 1494 7314
+ 7315 1721
+ 7316 769
= 7313 7317
imp 7311 7318
imp 7307 7319
all 7320
* 1939 772
+ 7322 769
= 7323 1494
* 769 778
+ 7325 7226
+ 1308 1942
+ 7327 1458
= 7326 7328
* 1939 2317
+ 7330 7305
+ 1 1377
* 1939 7332
+ 7333 1753
+ 7334 1458
= 7331 7335
imp 7329 7336
imp 7324 7337
all 7338
all 7339
* 7224 769
+ 7341 1458
= 7342 1939
* 7224 17
+ 5136 7344
* 7224 1
+ 1721 7346
+ 7347 1494
= 7345 7348
* 7224 1649
+ 7350 7207
+ 1 1681
* 7224 7352
+ 7353 1940
+ 7354 1494
= 7351 7355
imp 7349 7356
imp 7343 7357
all 7358
all 7359
all 7360
v n13
* 7362 1458
+ 7363 137
= 7364 7224
* 7362 17
+ 695 7366
* 7362 1
+ 246 7368
+ 7369 1939
= 7367 7370
+ 17 1721
* 7362 7372
+ 7373 7225
+ 1 5136
* 7362 7375
+ 7376 7228
+ 7377 1939
= 7374 7378
imp 7371 7379
imp 7365 7380
all 7381
all 7382
all 7383
all 7384
v n14
* 7386 256
+ 7387 137
= 7388 7362
* 7386 17
+ 695 7390
* 7386 1
+ 246 7392
+ 7393 7224
= 7391 7394
* 7386 781
* 7362 122
+ 7396 7397
* 7386 786
* 7362 5
+ 7399 7400
+ 7401 7224
= 7398 7402
imp 7395 7403
imp 7389 7404
all 7405
all 7406
all 7407
all 7408
all 7409
v n15
* 7411 256
+ 7412 137
= 7413 7386
* 7411 17
+ 695 7415
* 7411 1
+ 246 7417
+ 7418 778
= 7416 7419
* 7411 781
* 7386 122
+ 7421 7422
* 7411 786
* 7386 5
+ 7424 7425
+ 7426 778
= 7423 7427
imp 7420 7428
imp 7414 7429
all 7430
all 7431
all 7432
all 7433
all 7434
all 7435
v n16
* 7437 256
+ 7438 137
= 7439 772
* 7437 17
+ 695 7441
* 7437 1
+ 246 7443
+ 7444 778
= 7442 7445
* 7437 781
+ 7447 783
* 7437 786
+ 7449 788
+ 7450 778
= 7448 7451
imp 7446 7452
imp 7440 7453
all 7454
all 7455
all 7456
all 7457
all 7458
all 7459
all 7460
spec 801 769 1165
spec 7461 772 7462
spec 7436 778 7463
spec 7410 137 7464
spec 7385 256 7465
spec 7361 122 7466
spec 7340 17 7467
spec 7321 5 7468
spec 7304 1 7469
mp 7291 7470 1165
mp 6879 7471 1165
mp 7288 7289 7472
intro 7473
mp 7281 7282 7474
intro 7475
mp 7268 7269 7476
intro 7477
mp 7256 7257 7478
intro 7479
mp 7243 1165 7480
intro 7481
gen 7482
mp 6881 1165 7483
intro 7484
dne 7485
mp 7223 1165 7486
intro 7487
gen 7488
mp 6884 1165 7489
intro 7490
dne 7491
mp 7206 1165 7492
intro 7493
gen 7494
mp 6887 1165 7495
intro 7496
dne 7497
mp 7189 1165 7498
intro 7499
gen 7500
mp 6890 7173 7501
intro 7502
dne 7503
intro 7504
mp 6873 1165 1165
mp 6810 7506 1165
intro 7507
mp 6875 7505 7508
mp 6869 1165 7509
intro 7510
gen 7511
mp 6812 1165 7512
intro 7513
dne 7514
intro 7515
mp 6813 1165 1165
intro 7517
intro 7518
mp 6815 1165 7519
intro 7520
dne 7521
mp 6813 7516 7522
intro 7523
mp 636 1165 1165
intro 7525
intro 7526
mp 6815 1165 7527
intro 7528
dne 7529
mp 636 7524 7530
intro 7531
mp 6817 1165 1165
intro 7533
intro 7534
mp 6819 1165 7535
intro 7536
dne 7537
mp 926 1165 3073
intro 7539
mp 3043 3050 7540
mp 932 7538 7541
mp 6816 7532 7542
mp 6853 1165 7543
intro 7544
gen 7545
mp 6822 6839 7546
intro 7547
dne 7548
mp 825 1165 7549
intro 7550
subst 486 17 0 1165 2583
subst 6734 0 17 7552 6738
mp 6692 6721 7553
subst 4567 1 5 7554 6742
subst 6684 5 1 7555 6792
mp 6680 6681 7556
intro 7557
mp 6672 6673 7558
intro 7559
mp 6663 6664 7560
intro 7561
mp 6651 6652 7562
intro 7563
mp 825 1165 7564
intro 7565
mp 982 7551 7566
intro 7567
dne 7568
intro 7569
intro 7570
gen 7571
gen 7572
gen 7573
intro 7574
gen 7575
mp 6628 6807 7576
mp 831 6622 7577
intro 7578
+ 122 881
* 1458 7580
+ 7581 2631
+ 5 3465
* 1458 7583
+ 7584 2209
+ 7585 772
= 7582 7586
= 1 769
+ 1911 256
= 1 7589
refl 771
law 7591
subst 7590 771 772 1165 7592
refl 772
law 7594
subst 7588 772 771 7593 7595
* 7589 137
+ 7581 7597
= 7598 1
* 770 145
+ 775 7600
* 771 5
+ 787 7602
+ 7603 778
+ 1170 5136
* 1911 143
+ 7605 7606
= 7607 1
+ 779 7600
+ 808 1721
+ 7610 772
+ 7611 7606
= 7612 1
* 5 4028
* 122 4028
+ 7615 778
+ 7614 7616
+ 2616 7617
+ 6139 7618
* 7589 17
+ 7584 7620
+ 7621 772
= 1 7622
= 7622 1
+ 7614 7615
+ 2616 7625
+ 6139 7626
+ 7627 778
* 5 1458
* 778 1458
* 17 7630
* 137 7630
+ 7631 7632
+ 1009 7633
+ 7629 7634
+ 7635 772
= 7636 1
+ 7626 778
+ 6139 7638
+ 7634 772
+ 7629 7640
+ 7629 1
= 7641 7642
= 7640 1
+ 7625 778
+ 2616 7645
+ 7633 772
+ 1009 7647
+ 1009 1
= 7648 7649
+ 7633 1
+ 7632 1
+ 7631 7652
= 7651 7653
* 772 1494
* 122 7655
+ 7656 5
+ 7657 1
+ 7656 8
= 7658 7659
all 7660
spec 23 7614 1165
spec 7661 7615 7662
spec 7654 778 7663
refl 7646
law 7665
subst 7650 7645 7617 7664 7666
+ 7634 1
+ 1009 7651
= 7668 7669
+ 2663 5
+ 7671 1
+ 2663 8
= 7672 7673
all 7674
spec 23 2616 1165
spec 7675 7625 7676
spec 7670 778 7677
subst 7644 7646 7618 7667 7678
refl 7639
law 7680
subst 7643 7638 7618 7679 7681
+ 7635 1
+ 7629 7668
= 7683 7684
* 17 1494
+ 7686 5
+ 7687 1
+ 7686 8
= 7688 7689
all 7690
spec 23 6139 1165
spec 7691 7626 7692
spec 7685 778 7693
subst 7637 7639 7619 7682 7694
+ 1 772
= 7622 7696
= 7621 1
+ 6139 7615
+ 2616 7614
+ 7699 7700
+ 7629 7632
+ 1009 7631
+ 7702 7703
= 7704 1
+ 7615 7700
+ 6139 7706
+ 7632 7703
+ 7629 7708
= 7709 7642
= 7708 1
+ 7615 7614
+ 2616 7712
+ 7632 7631
+ 1009 7714
= 7715 7649
+ 1 7632
= 7652 7717
spec 15 7615 1165
spec 7718 7614 7719
refl 7713
law 7721
subst 7716 7712 7625 7720 7722
+ 7632 7649
+ 1009 7652
= 7724 7725
* 256 7655
+ 7727 8
+ 7727 1
+ 5 7729
= 7728 7730
all 7731
spec 34 7615 1165
spec 7732 2616 7733
spec 7726 7614 7734
subst 7711 7713 7626 7723 7735
refl 7707
law 7737
subst 7710 7706 7626 7736 7738
+ 7702 1
+ 7629 7652
= 7740 7741
spec 7691 7615 7692
spec 7742 7700 7743
subst 7705 7707 7627 7739 7744
+ 7699 7602
+ 7702 7620
= 7747 7740
= 7620 1
+ 137 4028
* 7750 5
+ 256 7630
* 7752 17
= 7753 1
* 4028 5
+ 246 7755
* 7630 17
+ 808 7757
= 7758 1
+ 2616 7755
+ 1009 7757
= 7761 7649
= 7757 1
* 256 6265
* 17 1458
* 778 7765
= 7766 1
* 3374 769
spec 5536 769 5537
* 257 769
* 881 1458
* 1 1458
= 7771 7772
refl 7770
law 7774
subst 7773 257 3374 3394 7775
= 1 7771
spec 5580 769 5581
subst 7777 7770 7764 7778 7775
subst 7767 7770 7768 7776 7779
subst 7767 7768 7614 7769 7780
* 256 1308
* 778 1459
= 7783 1079
= 1723 7772
spec 66 769 1165
spec 7785 5 7786
refl 7782
law 7788
subst 7784 1308 6265 7787 7789
* 7630 1
* 778 1723
= 7791 7792
spec 2281 769 2282
spec 7793 5 7794
subst 7763 7782 7764 7790 7795
subst 7763 7764 7614 7781 7796
refl 7760
law 7798
subst 7762 7755 7614 7797 7799
+ 1 7757
= 7758 7801
refl 7756
law 7803
subst 7802 246 2616 2655 7804
subst 7759 7760 7700 7800 7805
* 7752 1
+ 259 7791
= 7807 7808
+ 778 5
* 7810 1
+ 1079 59
= 7811 7812
all 7813
spec 80 137 1165
spec 7814 4028 7815
spec 7809 5 7816
subst 7754 7756 7700 7806 7817
= 7620 2209
= 7589 1
+ 4028 137
+ 7630 1
+ 1 7630
= 7822 7823
spec 15 4028 1165
spec 7824 137 7825
= 7589 3389
spec 7785 256 7786
subst 7827 770 4028 7828 7592
subst 7820 7821 7750 7826 7829
refl 7602
law 7831
subst 7819 771 7750 7830 7832
subst 7749 7751 7700 7818 7833
refl 7746
law 7835
subst 7748 7602 7700 7834 7836
+ 1 7620
= 7621 7838
= 7584 1
* 769 5561
+ 5 4012
* 1458 7842
= 7843 1
* 769 4002
+ 776 7845
* 1458 4012
+ 1721 7847
= 7848 1
+ 6139 7845
+ 7629 7847
= 7851 7642
= 7847 1
* 122 770
* 137 1911
= 7855 241
refl 7854
law 7857
subst 7856 770 4028 7828 7858
* 5915 256
* 6043 1
* 137 1723
= 7861 7862
spec 2645 769 2646
spec 7863 256 7864
* 1681 256
* 1716 778
= 7867 2220
spec 7785 122 7786
refl 7866
law 7870
subst 7868 1681 5915 7869 7871
= 1 7867
* 1716 1
* 1458 241
= 7874 7875
* 1753 1
* 1494 59
= 7877 7878
all 7879
spec 86 769 1165
spec 7880 122 7881
spec 7876 256 7882
subst 7873 7866 7845 7883 7871
subst 7853 7866 7860 7872 7884
subst 7853 7860 7854 7865 7885
subst 7853 7854 7615 7859 7886
refl 7850
law 7888
subst 7852 7845 7615 7887 7889
+ 1 7847
= 7848 7891
spec 7785 1 7786
refl 7846
law 7894
subst 7892 776 6139 7893 7895
subst 7849 7850 7699 7890 7896
* 1494 8
+ 1753 1755
= 7898 7899
all 7900
spec 74 769 1165
spec 7901 1 7902
spec 6530 4002 7903
subst 7844 7846 7699 7897 7904
= 7584 1723
= 7583 8
spec 2244 122 2245
refl 786
law 7909
subst 7907 785 4002 7908 7910
refl 787
law 7912
subst 7906 786 5561 7911 7913
subst 7840 7841 7699 7905 7914
refl 7603
law 7916
subst 7839 787 7699 7915 7917
subst 7698 7746 7701 7837 7918
subst 7698 7701 7627 7745 7919
refl 7604
law 7921
subst 7697 7603 7627 7920 7922
subst 7624 7628 7619 7695 7923
subst 7623 7604 7619 7924 7922
+ 2616 778
+ 6139 7926
+ 7927 7625
+ 1009 772
+ 7629 7929
+ 7930 7633
= 7931 1
+ 7926 7625
+ 6139 7933
+ 7929 7633
+ 7629 7935
= 7936 7642
= 7935 1
+ 778 7625
+ 2616 7939
+ 772 7633
+ 1009 7941
= 7942 7649
= 7941 1
+ 778 7615
+ 7614 7945
+ 772 7632
+ 7631 7947
+ 7631 1
= 7948 7949
= 5953 7696
spec 15 778 1165
spec 7951 7615 7952
refl 7946
law 7954
subst 7950 7945 7616 7953 7955
+ 772 7949
+ 7631 5953
= 7957 7958
+ 769 8
+ 769 1
+ 5 7961
= 7960 7962
all 7963
spec 34 778 1165
spec 7964 7614 7965
spec 7959 7615 7966
subst 7944 7946 7617 7956 7967
refl 7940
law 7969
subst 7943 7939 7617 7968 7970
+ 7929 1
+ 1009 5953
= 7972 7973
spec 7675 778 7676
spec 7974 7625 7975
subst 7938 7940 7618 7971 7976
refl 7934
law 7978
subst 7937 7933 7618 7977 7979
+ 7930 1
+ 7629 7972
= 7981 7982
spec 7691 7926 7692
spec 7983 7625 7984
subst 7932 7934 7619 7980 7985
+ 7927 7600
+ 7930 7606
= 7988 7981
= 7606 1
+ 5 122
* 4028 7991
* 7630 1113
= 7993 1
* 4028 122
+ 7755 7995
* 7630 137
+ 7757 7997
= 7998 1
+ 7614 7995
+ 7631 7997
= 8001 7949
= 7997 1
* 256 5915
* 778 6043
= 8005 1
* 4002 769
* 4012 1
* 137 1079
= 8008 8009
spec 2645 256 2646
spec 8010 769 8011
* 785 769
* 3465 1458
= 8014 7772
refl 8013
law 8016
subst 8015 785 4002 7908 8017
= 1 8014
* 3465 1
* 778 241
= 8020 8021
spec 2281 122 2282
spec 8022 769 8023
subst 8019 8013 8004 8024 8017
subst 8006 8013 8007 8018 8025
subst 8006 8007 7615 8012 8026
= 1717 1079
refl 1682
law 8029
subst 8028 1681 5915 7869 8030
spec 7793 122 7794
subst 8003 1682 8004 8031 8032
subst 8003 8004 7615 8027 8033
refl 8000
law 8035
subst 8002 7995 7615 8034 8036
+ 1 7997
= 7998 8038
refl 7996
law 8040
subst 8039 7755 7614 7797 8041
subst 7999 8000 7625 8037 8042
* 7630 25
+ 7757 7791
= 8044 8045
* 7655 8
* 7655 5
* 7655 1
+ 8048 8049
= 8047 8050
all 8051
spec 74 4028 1165
spec 8052 5 8053
spec 8046 122 8054
subst 7994 7996 7625 8043 8055
* 4028 145
* 7630 143
= 8058 7791
spec 3333 5 3334
refl 8057
law 8061
subst 8059 145 7991 8060 8062
* 1 143
= 7606 8064
refl 7600
law 8066
subst 8065 770 4028 7828 8067
subst 7990 8057 7992 8063 8068
subst 7990 7992 7625 8056 8069
refl 7987
law 8071
subst 7989 7600 7625 8070 8072
+ 1 7606
= 7612 8074
= 7611 1
+ 6139 2616
+ 8077 778
+ 7629 1009
+ 8079 1
+ 7629 7649
= 8080 8081
spec 7691 2616 7692
spec 8082 778 8083
= 7611 7696
= 7610 1
+ 2616 6139
+ 1 1009
= 7649 8088
spec 15 2616 1165
spec 8089 6139 8090
+ 2616 776
+ 1009 1721
= 8093 7649
refl 8092
law 8095
subst 8094 776 6139 7893 8096
+ 1 1721
= 7610 8098
refl 777
law 8100
subst 8099 246 2616 2655 8101
subst 8086 8092 8087 8097 8102
subst 8086 8087 8077 8091 8103
refl 779
law 8105
subst 8085 777 8077 8104 8106
subst 8076 8078 7927 8084 8107
refl 7609
law 8109
subst 8075 779 7927 8108 8110
subst 7613 7987 7928 8073 8111
subst 7613 7928 7619 7986 8112
subst 7613 7619 7604 7925 8113
= 7607 8074
refl 7601
law 8116
subst 8115 775 779 1165 8117
subst 7608 7609 7604 8114 8118
* 17 769
+ 2594 7615
+ 8120 8121
+ 7614 8122
= 1 7607
+ 8120 2594
+ 8125 7625
* 122 1458
+ 8127 2600
+ 8128 7633
= 8129 1
+ 7614 8121
+ 8120 8131
+ 8127 7949
+ 8127 1
+ 7631 8134
= 8133 8135
* 137 1494
+ 8137 8
+ 8137 1
+ 5 8139
= 8138 8140
all 8141
spec 34 8120 1165
spec 8142 7614 8143
spec 8136 8121 8144
+ 2594 7625
+ 8120 8146
+ 2600 7633
+ 8127 8148
= 8149 8134
+ 2600 7949
+ 2600 1
+ 7631 8152
= 8151 8153
+ 4154 8
+ 4154 1
+ 5 8156
= 8155 8157
all 8158
spec 34 2594 1165
spec 8159 7614 8160
spec 8154 7615 8161
refl 8147
law 8163
subst 8150 8146 8131 8162 8164
+ 8128 1
+ 8127 8152
= 8166 8167
+ 8137 5
+ 8169 1
= 8170 8138
all 8171
spec 23 8120 1165
spec 8172 2594 8173
spec 8168 7625 8174
subst 8130 8147 8132 8165 8175
subst 8130 8132 8123 8145 8176
+ 8125 7600
+ 8128 7606
= 8179 8166
refl 8178
law 8181
subst 8180 7600 7625 8070 8182
= 7605 1
+ 2594 8120
+ 1 2600
= 8152 8186
spec 15 2594 1165
spec 8187 8120 8188
+ 2594 774
+ 2600 5136
= 8191 8152
spec 7785 17 7786
refl 8190
law 8194
subst 8192 774 8120 8193 8195
= 7605 7375
refl 775
law 8198
subst 8197 695 2594 2897 8199
subst 8184 8190 8185 8196 8200
subst 8184 8185 8125 8189 8201
subst 8115 775 8125 8202 8117
subst 7608 8178 8126 8183 8203
subst 7608 8126 8123 8177 8204
subst 8124 7601 8123 8205 8117
+ 7614 8120
+ 8207 8121
+ 7631 8127
+ 8209 1
= 8210 8135
spec 7661 8120 7662
spec 8211 8121 8212
* 771 122
+ 8207 8214
+ 8209 7597
= 8216 8210
= 7597 1
* 7750 122
* 7752 137
= 8220 1
+ 695 7995
+ 1170 7997
= 8223 1
+ 2594 7995
+ 2600 7997
= 8226 8152
refl 8225
law 8228
subst 8227 7995 7615 8034 8229
= 8223 8038
refl 8222
law 8232
subst 8231 695 2594 2897 8233
subst 8224 8225 8121 8230 8234
spec 7809 122 7816
subst 8221 8222 8121 8235 8236
= 7597 2631
refl 8214
law 8239
subst 8238 771 7750 7830 8240
subst 8218 8219 8121 8237 8241
refl 8215
law 8243
subst 8217 8214 8121 8242 8244
+ 1 7597
= 7598 8246
= 7581 1
+ 3374 17
* 769 8249
+ 3379 122
* 1458 8251
= 8252 1
* 769 3374
+ 8254 774
* 1458 3379
+ 8256 5136
= 8257 1
+ 7614 774
+ 7631 5136
= 8260 7949
refl 8259
law 8262
subst 8261 774 8120 8193 8263
= 8257 7375
= 8256 1
* 5 770
* 17 1911
= 8268 70
refl 8267
law 8270
subst 8269 770 4028 7828 8271
* 6265 256
* 7765 1
* 17 1723
= 8274 8275
spec 2624 769 2625
spec 8276 256 8277
* 1308 256
* 1459 778
= 8280 2220
refl 8279
law 8282
subst 8281 1308 6265 7787 8283
= 1 8280
* 1459 1
* 1458 70
= 8286 8287
spec 7880 5 7881
spec 8288 256 8289
subst 8285 8279 8254 8290 8283
subst 8266 8279 8273 8284 8291
subst 8266 8273 8267 8278 8292
subst 8266 8267 7614 8272 8293
refl 8255
law 8295
subst 8265 8254 7614 8294 8296
subst 8258 8259 8207 8264 8297
* 1458 3380
+ 8256 1723
= 8299 8300
spec 7901 3374 7902
spec 8301 17 8302
subst 8253 8255 8207 8298 8303
= 7581 1723
= 7580 1
+ 17 3374
= 123 3632
spec 15 17 1165
spec 8308 3374 8309
= 7580 123
refl 781
law 8312
subst 8311 257 3374 3394 8313
subst 8306 8307 8249 8310 8314
refl 782
law 8316
subst 8305 781 8249 8315 8317
subst 8248 8250 8207 8304 8318
+ 782 8214
refl 8320
law 8321
subst 8247 782 8207 8319 8322
subst 7599 8215 8208 8245 8323
subst 7599 8208 8123 8213 8324
subst 7599 8123 7601 8206 8325
subst 7599 7601 7604 8119 8326
subst 7587 771 772 7596 8327
intro 8328
intro 8329
gen 8330
gen 8331
gen 8332
gen 8333
gen 8334
gen 8335
gen 8336
gen 8337
gen 8338
mp 802 7579 8339
intro 8340
mp 753 1165 1165
intro 8342
intro 8343
mp 755 1165 8344
intro 8345
dne 8346
mp 349 1165 1165
intro 8348
intro 8349
mp 752 8347 8350
intro 8351
dne 8352
mp 349 1165 8353
mp 345 1165 1165
intro 8355
intro 8356
mp 755 1165 8357
intro 8358
dne 8359
mp 345 1165 8360
mp 407 1165 1165
intro 8362
intro 8363
mp 409 1165 8364
intro 8365
dne 8366
mp 404 1165 1165
intro 8368
intro 8369
mp 406 8367 8370
intro 8371
dne 8372
spec 403 1 8373
mp 401 8374 1165
mp 345 8375 1165
intro 8376
intro 8377
gen 8378
mp 758 8361 8379
intro 8380
mp 761 8354 8381
intro 8382
intro 8383
gen 8384
gen 8385
gen 8386
mp 768 8341 8387
intro 8388
imp 485 201
+ 158 1
= 8391 137
imp 8392 89
imp 636 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 491 8398
imp 8399 89
imp 8390 8400
imp 8401 89
imp 8402 89
all 8403
= 471 256
imp 8405 89
imp 470 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 514 8411
imp 8412 89
imp 655 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
spec 663 17 1165
spec 8418 5 8419
+ 256 241
= 247 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
spec 8426 1 1165
+ 5 70
+ 122 6674
= 8430 8431
spec 738 0 1165
= 309 1
+ 158 17
= 8435 1
+ 137 6665
= 1 8437
= 8437 1
= 8437 138
refl 8431
law 8441
subst 8440 6674 0 6767 8442
subst 8439 1979 122 1981 8443
subst 8438 8431 122 8444 8442
imp 485 7102
= 179 122
imp 8447 89
all 8448
imp 8449 89
+ 281 17
= 8451 137
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8450 8456
imp 8457 89
imp 491 8458
imp 8459 89
imp 8446 8460
imp 8461 89
imp 926 337
= 157 256
imp 8464 89
imp 704 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 932 8470
imp 8471 89
imp 8463 8472
imp 8473 89
imp 926 4925
= 6809 256
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 636 8480
imp 8481 89
imp 932 8482
imp 8483 89
imp 8475 8484
imp 8485 89
imp 8486 8392
imp 8474 8487
imp 3067 337
+ 808 1
= 8490 778
imp 8491 89
imp 1258 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 1254 8497
imp 8498 89
imp 8489 8499
imp 8500 89
imp 3067 7136
= 4904 778
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 704 8507
imp 8508 89
imp 1254 8509
imp 8510 89
imp 8502 8511
imp 8512 89
imp 8513 706
imp 8501 8514
all 8515
= 638 772
imp 8517 89
imp 636 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 491 8523
imp 8524 89
imp 632 8525
imp 8526 89
= 1 778
imp 485 8528
= 492 772
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 470 8534
imp 8535 89
imp 491 8536
imp 8537 89
imp 8529 8538
imp 8539 89
= 471 778
imp 8540 8541
imp 8527 8542
all 8543
all 8544
spec 734 122 1165
spec 8545 17 8546
spec 8516 1 8547
spec 8488 5 8548
mp 8402 8549 1165
mp 8462 8550 1165
subst 8436 122 8431 8445 8551
+ 2209 5
= 1 8435
= 8435 42
refl 519
law 8556
subst 8555 70 2209 2225 8557
subst 8554 519 8553 8558 8557
+ 5 2209
spec 6339 2209 6340
= 309 25
refl 8430
law 8563
subst 8562 70 2209 2225 8564
subst 8434 8560 8553 8561 8565
subst 8434 8553 519 8559 8566
subst 8434 519 8431 8552 8567
mp 8432 8433 8568
intro 8569
mp 740 8429 8570
intro 8571
mp 8428 1165 8572
intro 8573
gen 8574
mp 8404 8420 8575
intro 8576
dne 8577
intro 8578
gen 8579
gen 8580
gen 8581
mp 747 8389 8582
intro 8583
imp 926 485
+ 695 1
= 8586 256
imp 8587 89
imp 704 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 932 8593
imp 8594 89
imp 8585 8595
imp 8596 89
imp 8486 642
imp 8597 8598
imp 932 8599
imp 8513 709
imp 8501 8601
imp 1254 8602
all 8603
imp 8541 89
imp 470 8605
imp 8606 89
imp 8540 8607
imp 8527 8608
imp 491 8609
all 8610
all 8611
spec 728 122 1165
spec 8612 17 8613
spec 8604 5 8614
spec 8600 1 8615
mp 491 8616 4644
mp 649 8617 1165
mp 503 8618 1165
mp 472 1165 1165
intro 8620
intro 8621
mp 474 8619 8622
intro 8623
dne 8624
mp 472 1165 8625
intro 8626
+ 637 5
= 8628 1
mp 487 1165 1165
intro 8630
intro 8631
mp 502 1165 8632
intro 8633
dne 8634
mp 485 8635 1165
spec 3 1 1165
= 8628 13
= 637 1
spec 49 5 1165
= 637 2209
refl 69
law 8642
subst 8641 17 0 1165 8643
subst 8639 320 0 8640 8644
refl 471
law 8646
subst 8638 69 0 8645 8647
subst 8629 2 1 8637 8648
subst 8629 1 122 8636 8649
mp 472 1165 8650
intro 8651
mp 982 8627 8652
intro 8653
dne 8654
intro 8655
intro 8656
gen 8657
gen 8658
gen 8659
gen 8660
mp 735 8584 8661
intro 8662
mp 646 1165 1165
intro 8664
intro 8665
mp 648 1165 8666
intro 8667
dne 8668
mp 491 8669 1165
= 8628 137
imp 8671 89
imp 936 8672
imp 8673 89
= 937 256
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 936 8679
imp 8680 89
imp 694 8676
imp 8682 89
+ 1170 1
= 8684 778
imp 8685 89
imp 1258 8686
imp 8687 89
= 122 1
imp 927 89
imp 8689 8690
+ 695 5
= 8692 256
imp 8693 89
imp 6873 8694
imp 8695 89
+ 1170 17
= 8697 778
imp 8698 89
imp 6981 8699
imp 8700 89
+ 257 1
= 8702 778
imp 8703 89
imp 1258 8704
imp 8705 89
= 137 5
imp 8707 712
imp 8708 89
imp 8706 8709
imp 8701 8710
= 669 772
imp 8712 89
all 8713
imp 8714 89
+ 1185 122
= 8716 772
imp 8717 89
imp 8715 8718
imp 8719 89
+ 810 1
= 8721 772
imp 8722 89
imp 1306 8723
imp 8724 89
= 256 5
imp 8689 89
imp 8726 8727
imp 8728 89
imp 8725 8729
imp 8720 8730
all 8731
= 690 769
imp 8733 89
all 8734
imp 8735 89
+ 1377 17
= 8737 769
imp 8738 89
imp 8736 8739
imp 8740 89
= 7 769
imp 8742 89
all 8743
imp 8744 89
+ 788 1
= 8746 769
imp 8747 89
imp 8745 8748
imp 8749 89
= 778 5
imp 8751 712
imp 8752 89
imp 8750 8753
imp 8741 8754
all 8755
all 8756
= 690 1458
imp 8758 89
all 8759
imp 8760 89
= 5887 1458
imp 8762 89
imp 8761 8763
imp 8764 89
= 7 1458
imp 8766 89
all 8767
imp 8768 89
+ 1308 1
= 8770 1458
imp 8771 89
imp 8769 8772
imp 8773 89
imp 8774 714
imp 8765 8775
all 8776
all 8777
all 8778
= 696 1494
imp 8780 89
imp 694 8781
imp 8782 89
= 705 1494
imp 8784 89
imp 704 8785
imp 8786 89
imp 8787 714
imp 8783 8788
all 8789
all 8790
all 8791
all 8792
spec 721 256 1165
spec 8793 137 8794
spec 8779 122 8795
spec 8757 5 8796
spec 8732 1 8797
spec 8711 17 8798
mp 8696 8799 1165
mp 8683 8800 1165
mp 927 1165 1165
intro 8802
intro 8803
mp 8691 8801 8804
intro 8805
dne 8806
subst 8688 5 17 8807 1165
intro 8808
mp 694 1165 1165
mp 8675 8810 1165
intro 8811
mp 8683 8809 8812
mp 700 1165 8813
intro 8814
gen 8815
mp 8677 1165 8816
intro 8817
dne 8818
intro 8819
mp 8678 1165 1165
intro 8821
intro 8822
mp 8680 1165 8823
intro 8824
dne 8825
mp 8678 8820 8826
intro 8827
mp 936 1165 1165
intro 8829
intro 8830
mp 8680 1165 8831
intro 8832
dne 8833
mp 936 8828 8834
intro 8835
imp 926 4693
imp 932 8681
imp 8838 89
imp 8837 8839
mp 8838 1165 1165
intro 8841
intro 8842
mp 8840 1165 8843
intro 8844
dne 8845
mp 932 8846 1165
mp 8681 8836 8847
intro 8848
mp 639 1165 1165
intro 8850
intro 8851
mp 641 1165 8852
intro 8853
dne 8854
mp 639 8849 8855
intro 8856
mp 641 1165 7527
intro 8858
dne 8859
mp 636 8857 8860
intro 8861
mp 642 8862 1165
mp 8674 1165 8863
intro 8864
gen 8865
mp 644 8670 8866
intro 8867
dne 8868
intro 8869
intro 8870
intro 8871
gen 8872
gen 8873
gen 8874
gen 8875
mp 729 8663 8876
intro 8877
= 256 203
imp 8879 89
all 8880
spec 441 137 1165
= 360 448
imp 8883 89
all 8884
imp 8885 89
= 360 668
imp 8887 89
all 8888
imp 8889 89
imp 6995 364
imp 8890 8891
imp 118 364
imp 514 8893
all 8894
spec 135 51 1165
spec 8895 178 8896
spec 8892 137 8897
imp 112 446
spec 185 0 1165
spec 8899 17 8900
mp 3011 8901 3018
mp 8886 8898 8902
intro 8810
intro 8904
mp 699 1165 8905
intro 8906
dne 8907
mp 694 8903 8908
mp 1254 8882 8909
= 137 17
imp 710 89
imp 8911 8912
imp 8913 89
= 669 6
imp 8915 89
all 8916
imp 8917 89
* 203 137
+ 8919 122
= 8920 778
imp 8921 89
imp 8918 8922
imp 8923 89
* 203 17
+ 8925 5
= 8926 778
imp 8927 89
imp 183 8928
imp 8929 89
= 123 256
imp 8931 89
all 8932
imp 8933 89
= 3388 122
imp 8935 89
all 8936
imp 8937 89
= 8 778
imp 8939 89
all 8940
imp 8941 89
= 256 1
imp 8942 8943
imp 6985 8944
spec 224 137 1165
spec 8945 17 8946
= 690 178
imp 8948 89
all 8949
imp 8950 89
* 6 122
+ 8952 17
= 8953 772
+ 58 137
= 8955 772
imp 8956 4592
imp 8954 8957
imp 8951 8958
= 669 448
imp 8960 89
all 8961
imp 8962 89
* 178 5
+ 8964 122
= 8965 769
* 178 1
+ 8967 256
= 8968 769
imp 8969 214
imp 8966 8970
imp 8963 8971
all 8972
+ 670 1
= 8974 668
imp 8975 89
all 8976
imp 8977 89
* 448 5
+ 8979 137
= 8980 1458
+ 453 17
= 8982 1458
imp 8983 214
imp 8981 8984
imp 8978 8985
all 8986
all 8987
= 676 1494
= 679 1494
imp 8990 214
imp 8989 8991
imp 674 8992
all 8993
all 8994
all 8995
= 676 1939
= 679 1939
imp 8998 214
imp 8997 8999
imp 674 9000
all 9001
all 9002
all 9003
all 9004
spec 688 778 1165
spec 9005 1 9006
spec 8996 5 9007
spec 8988 122 9008
spec 8973 17 9009
spec 8959 137 9010
mp 183 9011 1165
mp 8927 9012 1165
mp 8921 9013 1165
mp 8938 8947 9014
= 8974 178
imp 9016 89
all 9017
imp 9018 89
* 6 256
+ 9020 137
= 9021 772
+ 58 17
= 9023 772
imp 9024 8942
imp 9022 9025
imp 9019 9026
+ 6962 1
= 9028 448
imp 9029 89
all 9030
imp 9031 89
+ 8964 256
= 9033 769
+ 8967 122
= 9035 769
imp 9036 214
imp 9034 9037
imp 9032 9038
all 9039
s 772
+ 9041 1
= 9042 668
imp 9043 89
all 9044
imp 9045 89
+ 8979 778
= 9047 1458
imp 9048 8984
imp 9046 9049
all 9050
all 9051
spec 8996 122 9007
spec 9052 5 9053
spec 9040 137 9054
spec 9027 17 9055
mp 8918 9056 1165
mp 8921 9057 1165
mp 8927 9058 1165
mp 8934 9015 9059
mp 8911 1165 9060
+ 8919 5
= 8920 9062
= 3332 42
imp 9064 8911
= 3389 13
imp 9066 8726
all 9067
spec 46 122 1165
spec 9068 5 9069
spec 9065 8919 9070
= 9021 1
= 772 1
= 8953 9023
refl 137
law 9075
subst 7136 137 17 9060 9076
refl 8926
law 9078
subst 9074 17 137 9077 9079
= 1 8953
subst 9081 8926 778 1165 9079
subst 9073 8926 9062 9080 9082
subst 9072 778 9062 9083 1165
mp 9063 9071 9084
mp 710 9061 9085
intro 9086
intro 9087
mp 8927 1165 1165
intro 9089
intro 9090
mp 8929 1165 9091
intro 9092
dne 9093
mp 8927 9088 9094
intro 9095
mp 183 1165 1165
intro 9097
intro 9098
mp 8929 1165 9099
intro 9100
dne 9101
mp 183 9096 9102
intro 9103
+ 2222 17
= 9105 772
imp 9106 89
imp 4629 9107
imp 9108 89
subst 9109 256 203 1165 1165
mp 8930 9104 9110
intro 9111
mp 8921 1165 1165
intro 9113
intro 9114
mp 8923 1165 9115
intro 9116
dne 9117
mp 8921 9112 9118
intro 9119
mp 8918 1165 1165
intro 9121
intro 9122
mp 8923 1165 9123
intro 9124
dne 9125
mp 8918 9120 9126
intro 9127
= 8974 5
imp 9129 89
all 9130
imp 9131 89
+ 2204 137
= 9133 772
imp 9134 89
imp 9132 9135
imp 9136 89
subst 9137 256 203 1165 1165
mp 8924 9128 9138
mp 8914 1165 9139
intro 9140
gen 9141
mp 8881 8910 9142
intro 9143
dne 9144
intro 9145
intro 9146
gen 9147
gen 9148
gen 9149
gen 9150
gen 9151
gen 9152
mp 722 8878 9153
intro 9154
* 670 17
+ 9156 137
s 9157
+ 9158 1
= 9159 9157
imp 9160 89
all 9161
imp 9162 89
spec 191 676 1165
* 670 5
+ 9165 122
+ 9166 1
= 9167 9157
imp 9168 89
all 9169
imp 9170 89
= 9159 9166
imp 9172 89
all 9173
imp 9174 89
* 6962 122
+ 9176 256
s 9177
+ 9178 1
* 6962 17
+ 9180 137
= 9179 9181
imp 9182 89
all 9183
imp 9184 89
+ 9181 1
= 9186 5
imp 9187 89
all 9188
imp 9189 89
= 9179 5
imp 9191 89
all 9192
imp 9193 89
imp 9190 9194
imp 9185 9195
* 9041 137
+ 9197 778
s 9198
+ 9199 1
= 9200 17
imp 9201 89
all 9202
imp 9203 89
= 9200 5
imp 9205 89
all 9206
imp 9207 89
imp 118 9208
imp 9204 9209
all 9210
s 676
spec 135 9212 1165
spec 9211 679 9213
spec 9196 676 9214
+ 9156 670
+ 9216 1
= 9217 9166
imp 9218 89
all 9219
imp 9220 89
= 9159 9216
imp 9222 89
all 9223
imp 9224 89
+ 9176 6962
= 9179 9226
imp 9227 89
all 9228
imp 9229 89
+ 9226 1
= 9231 5
imp 9232 89
all 9233
imp 9234 89
imp 9235 9194
imp 9230 9236
+ 675 668
spec 9211 9238 9213
spec 9237 679 9239
+ 9156 668
+ 9241 1
= 9242 9216
imp 9243 89
all 9244
imp 9245 89
= 9159 9241
imp 9247 89
all 9248
imp 9249 89
+ 9176 670
= 9179 9251
imp 9252 89
all 9253
imp 9254 89
+ 9251 1
= 9256 5
imp 9257 89
all 9258
imp 9259 89
imp 9260 9194
imp 9255 9261
+ 675 448
spec 9211 9263 9213
spec 9262 9238 9264
= 9212 9263
= 9158 1
imp 9267 9194
spec 120 9212 1165
spec 9268 9263 9269
= 1 9241
addS 675 122
law 9272
refl 9263
law 9274
subst 9271 9263 9212 9273 9275
mp 9266 9270 9276
mp 9250 9265 9277
+ 9156 1
= 9279 9156
imp 9280 89
all 9281
imp 9282 89
+ 9176 1
= 9284 9176
imp 9285 89
all 9286
imp 9287 89
+ 9176 5
= 9256 9289
imp 9290 89
all 9291
imp 9292 89
imp 9132 9293
imp 9288 9294
+ 9197 1
= 9296 9197
imp 9297 89
all 9298
imp 9299 89
+ 9197 17
+ 9301 1
+ 9197 5
= 9302 9303
imp 9304 89
all 9305
imp 9306 89
imp 118 9307
imp 9300 9308
all 9309
s 769
* 9311 256
+ 9312 1
= 9313 122
imp 9314 89
all 9315
imp 9316 89
+ 9312 17
+ 9318 1
= 9319 145
imp 9320 89
all 9321
imp 9322 89
imp 118 9323
imp 9317 9324
all 9325
all 9326
spec 154 675 1165
spec 9327 675 9328
spec 9310 448 9329
spec 9295 668 9330
spec 107 675 1165
mp 9283 9331 9332
mp 674 9333 1165
mp 9246 9278 9334
mp 9225 9240 9335
+ 9165 1
= 9337 9166
imp 9338 89
all 9339
imp 9340 89
= 9217 9165
imp 9342 89
all 9343
imp 9344 89
= 9231 9180
imp 9346 89
all 9347
imp 9348 89
+ 9180 1
= 9350 5
imp 9351 89
all 9352
imp 9353 89
imp 9354 9235
imp 9349 9355
+ 9197 9041
+ 9357 1
= 9358 17
imp 9359 89
all 9360
imp 9361 89
= 9358 5
imp 9363 89
all 9364
imp 9365 89
imp 118 9366
imp 9362 9367
all 9368
spec 135 9238 1165
spec 9369 678 9370
spec 9356 679 9371
* 670 178
+ 9373 1
= 9374 9165
imp 9375 89
all 9376
imp 9377 89
= 9217 9373
imp 9379 89
all 9380
imp 9381 89
* 6962 448
= 9231 9383
imp 9384 89
all 9385
imp 9386 89
+ 9383 1
= 9388 5
imp 9389 89
all 9390
imp 9391 89
imp 9392 9235
imp 9387 9393
* 668 6
spec 9369 9395 9370
spec 9394 678 9396
= 9238 9395
= 9216 1
imp 9399 9235
spec 120 9238 1165
spec 9400 9395 9401
= 1 9373
mulS 668 5
law 9404
refl 9395
law 9406
subst 9403 9395 9238 9405 9407
mp 9398 9402 9408
mp 9382 9397 9409
= 8974 670
imp 9411 89
all 9412
imp 9413 89
= 9028 6962
imp 9415 89
all 9416
imp 9417 89
* 6962 5
= 9388 9419
imp 9420 89
all 9421
imp 9422 89
imp 4629 9423
imp 9418 9424
= 9042 9041
imp 9426 89
all 9427
imp 9428 89
* 9041 17
+ 9430 1
* 9041 5
= 9431 9432
imp 9433 89
all 9434
imp 9435 89
imp 118 9436
imp 9429 9437
all 9438
+ 9311 1
= 9440 122
imp 9441 89
all 9442
imp 9443 89
* 9311 17
+ 9445 1
= 9446 158
imp 9447 89
all 9448
imp 9449 89
imp 118 9450
imp 9444 9451
all 9452
all 9453
spec 167 668 1165
spec 9454 668 9455
spec 9439 6 9456
spec 9425 1 9457
spec 107 668 1165
mp 9414 9458 9459
mp 196 9460 1165
mp 9378 9410 9461
mp 9345 9372 9462
= 679 679
spec 9339 17 1165
refl 679
law 9466
mp 9464 9465 9467
intro 9468
mp 9341 9463 9469
mp 9221 9336 9470
mp 9175 9215 9471
= 679 676
= 9166 1
imp 9474 9190
spec 120 679 1165
spec 9475 676 9476
= 1 9157
refl 676
law 9479
subst 9478 676 256 1165 9480
subst 9474 256 676 9481 1165
mp 9473 9477 9482
mp 9171 9472 9483
mp 9163 9164 9484
intro 9485
imp 214 89
spec 666 1 1165
spec 665 5 9488
mp 9487 9489 1165
mp 196 9486 9490
intro 9491
dne 9492
intro 9493
intro 9494
intro 9495
gen 9496
gen 9497
gen 9498
gen 9499
gen 9500
gen 9501
mp 689 9155 9502
intro 9503
imp 4567 89
spec 220 1 1165
spec 219 5 9506
imp 131 89
= 8 122
imp 9509 89
all 9510
imp 9511 89
imp 9508 9512
spec 216 5 1165
spec 9513 1 9514
mp 210 9515 1165
mp 214 9507 9516
imp 711 131
spec 120 5 1165
spec 9518 1 9519
subst 4567 1 5 1165 6742
mp 114 9520 9521
mp 118 1165 9522
intro 9523
mp 9505 9517 9524
intro 9525
gen 9526
gen 9527
mp 667 9504 9528
intro 9529
= 471 137
imp 9531 89
imp 470 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 364 9540
spec 483 5 1165
spec 9541 1 9542
spec 3015 1 3016
spec 112 1 1165
mp 112 9544 9545
subst 201 0 1 1165 3035
mp 201 1165 9547
intro 9548
mp 3013 9546 9549
mp 364 9543 9550
imp 8404 89
imp 926 201
imp 709 89
all 9554
imp 9555 89
imp 932 9556
imp 9557 89
imp 9553 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
spec 9561 5 1165
imp 642 8597
imp 709 8501
all 9566
imp 8607 8527
all 9568
all 9569
spec 653 122 1165
spec 9570 17 9571
spec 9567 5 9572
spec 9565 1 9573
mp 475 9574 1165
mp 649 9564 9575
intro 9576
mp 9563 1165 9577
intro 9578
gen 9579
mp 477 1165 9580
intro 9581
dne 9582
mp 9552 1165 9583
intro 9584
gen 9585
mp 480 9551 9586
intro 9587
dne 9588
mp 662 1165 9589
intro 9590
= 0 0
imp 201 9592
+ 6677 1
= 9594 17
imp 9595 89
imp 518 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 364 9601
imp 9602 89
imp 9593 9603
imp 9604 89
spec 660 0 1165
intro 3035
mp 9593 1165 9607
imp 364 3013
spec 199 0 1165
spec 9609 1 9610
mp 364 9611 1165
subst 4567 1 0 1165 6742
mp 3012 9612 9613
intro 9614
dne 9615
intro 9616
mp 9602 9608 9617
intro 9618
mp 9605 9606 9619
intro 9620
mp 662 1165 9621
intro 9622
mp 202 9591 9623
intro 9624
dne 9625
gen 9626
gen 9627
mp 664 9530 9628
intro 9629
spec 9609 17 9610
= 360 178
imp 9632 89
all 9633
imp 9634 89
imp 196 364
imp 9635 9636
spec 8895 203 8896
spec 9637 17 9638
spec 8899 1 8900
mp 112 9640 9545
mp 446 9639 9641
mp 474 1165 4648
intro 9643
dne 9644
mp 470 9642 9645
mp 491 9631 9646
mp 3006 9647 7552
intro 9648
dne 9649
intro 9650
mp 632 1165 9651
spec 643 1 1165
mp 475 9653 1165
intro 9654
intro 9655
mp 646 9652 9656
intro 9657
intro 9658
gen 9659
gen 9660
gen 9661
gen 9662
mp 654 9630 9663
intro 9664
+ 122 69
+ 0 70
= 9666 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
spec 569 1 1165
spec 568 5 9675
+ 137 69
= 9677 9667
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
+ 137 70
= 9666 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
+ 137 158
+ 256 281
= 9693 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
+ 256 158
= 9702 310
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
= 9693 310
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9709 9716
imp 9701 9717
+ 256 246
= 9719 594
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
= 9719 248
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 255 9733
imp 9726 9734
all 9735
spec 591 1 1165
spec 590 5 9737
spec 9736 17 9738
spec 9718 0 9739
+ 122 70
= 9677 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
= 309 9694
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9709 9755
spec 604 1 1165
spec 603 17 9757
spec 9756 5 9758
= 1078 1089
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 9709
imp 1281 9767
= 281 778
imp 9769 89
all 9770
imp 9771 89
+ 122 788
= 9773 2354
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 255
imp 9772 9781
all 9782
spec 272 1 1165
spec 271 122 9784
spec 9783 17 9785
spec 9768 5 9786
mp 614 1165 1165
intro 9788
intro 9789
mp 616 1165 9790
intro 9791
dne 9792
mp 401 1165 1165
intro 9794
intro 9795
mp 613 9793 9796
intro 9797
dne 9798
mp 401 9787 9799
mp 579 9800 1165
mp 9748 9759 9801
mp 9692 9740 9802
spec 607 1 1165
spec 606 17 9804
mp 616 1165 8357
intro 9806
dne 9807
mp 345 9805 9808
mp 9684 9803 9809
mp 9674 9676 9810
mp 349 1165 9811
mp 401 1165 9799
imp 999 345
imp 397 9814
all 9815
imp 9816 89
imp 1281 9817
imp 9818 89
imp 9819 89
imp 389 9820
mp 9819 1165 1165
intro 9822
intro 9823
mp 9821 1165 9824
intro 9825
dne 9826
mp 9816 1165 1165
intro 9828
intro 9829
mp 9818 9827 9830
intro 9831
dne 9832
spec 9815 1 9833
+ 256 69
= 9835 9667
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
spec 568 122 9675
= 9835 9685
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
+ 778 158
= 9851 9694
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
= 9851 310
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9709 9865
imp 9858 9866
+ 772 246
= 9868 594
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
= 9868 248
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 255 9882
imp 9875 9883
all 9884
spec 590 122 9737
spec 9885 17 9886
spec 9867 0 9887
+ 256 70
= 9677 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
spec 9756 122 9758
= 4860 2354
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 9709
imp 1285 9905
= 281 772
imp 9907 89
all 9908
imp 9909 89
imp 2386 255
imp 9910 9911
all 9912
spec 271 137 9784
spec 9913 17 9914
spec 9906 122 9915
mp 397 9916 1165
= 3164 2354
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 7134
spec 7098 122 7099
spec 9925 17 9926
mp 1087 9927 1165
mp 4857 9917 9928
mp 9896 9897 9929
mp 9850 9888 9930
mp 345 9805 1165
mp 9684 9931 9932
mp 9842 9843 9933
mp 401 9834 9934
mp 397 9935 1165
intro 9936
intro 9937
gen 9938
mp 619 9813 9939
intro 9940
mp 622 9812 9941
intro 9942
intro 9943
intro 9944
gen 9945
gen 9946
gen 9947
gen 9948
mp 631 9665 9949
intro 9950
= 247 294
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
+ 17 6665
= 9959 282
imp 9960 89
all 9961
imp 9962 89
spec 9956 0 1165
+ 5 6674
= 9965 9667
spec 9961 1 1165
= 9959 1
= 158 1
+ 0 158
= 1 9970
= 9970 1
+ 0 2209
spec 3 2209 1165
= 9970 2
refl 9667
law 9976
subst 9975 70 2209 2225 9977
subst 9972 9973 2209 9974 9978
subst 9971 9667 2209 9979 9977
subst 9969 2209 9667 9980 2225
subst 3935 70 5 1165 3937
subst 711 70 9667 9981 9982
add0 5
law 9984
= 9959 25
refl 9965
law 9987
subst 9986 6674 0 6767 9988
subst 9968 6160 5 9985 9989
subst 9968 5 9667 9983 9990
mp 9966 9967 9991
intro 9992
mp 9963 9964 9993
intro 9994
mp 9958 1165 9995
intro 9996
gen 9997
mp 276 1165 9998
intro 9999
dne 10000
intro 10001
gen 10002
gen 10003
mp 608 9951 10004
intro 10005
spec 4855 1 1165
= 248 247
spec 4844 5 1165
+ 137 808
= 1 10010
refl 247
law 10012
subst 10011 247 248 1165 10013
mp 10008 10009 10014
intro 10015
mp 4846 10007 10016
intro 10017
mp 4857 1165 10018
intro 10019
gen 10020
mp 251 1165 10021
intro 10022
dne 10023
mp 4849 1165 10024
intro 10025
gen 10026
mp 254 1165 10027
intro 10028
dne 10029
intro 10030
gen 10031
gen 10032
gen 10033
mp 605 10006 10034
intro 10035
= 4860 7014
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
+ 256 776
= 3181 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
+ 769 1721
+ 778 1723
= 10051 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
* 769 143
+ 772 10060
= 10061 10043
imp 10062 89
all 10063
imp 10064 89
spec 10057 145 1165
* 772 145
+ 778 10067
* 772 25
+ 137 10069
= 10068 10070
spec 10063 25 1165
= 10061 1
+ 778 783
+ 10074 788
+ 772 7272
+ 10076 774
= 10077 1
+ 256 1307
+ 10079 788
+ 778 1681
+ 10081 774
= 10082 1
+ 4860 1307
+ 778 774
+ 10085 1681
= 10086 1
+ 7014 1307
+ 3222 1681
= 10089 1
+ 3622 137
+ 5284 10091
* 769 145
+ 256 10093
= 1 10094
= 10094 1
+ 5284 3622
+ 137 10097
+ 6265 5915
+ 256 10099
= 10100 1
+ 137 3622
+ 5284 10102
+ 256 5915
+ 6265 10104
+ 6265 1
= 10105 10106
spec 3390 3622 3391
refl 10103
law 10109
subst 10107 10102 10091 10108 10110
+ 256 10106
+ 6265 3388
= 10112 10113
+ 778 8
+ 5 5941
= 10115 10116
all 10117
spec 34 137 1165
spec 10118 5284 10119
spec 10114 3622 10120
subst 10101 10103 10092 10111 10121
= 10094 3388
= 10093 1
* 772 42
* 769 7991
= 10126 1
+ 1260 1307
+ 1308 1681
= 10129 1
+ 5284 1307
+ 6265 1681
= 10132 10106
refl 10131
law 10134
subst 10133 1307 3622 6142 10135
= 10129 7352
refl 10128
law 10138
subst 10137 1260 5284 6281 10139
subst 10130 10131 10097 10136 10140
* 769 8
+ 1308 776
= 10142 10143
spec 6531 1 6532
spec 10144 17 10145
subst 10127 10128 10097 10141 10146
= 10093 776
spec 8308 1 8309
refl 10069
law 10150
subst 10148 25 42 10149 10151
subst 10124 10125 10097 10147 10152
refl 10070
law 10154
subst 10123 10069 10097 10153 10155
subst 10096 10098 10092 10122 10156
subst 10095 10070 10092 10157 10155
+ 5284 137
+ 10159 3622
+ 6265 256
+ 10161 5915
= 10162 1
+ 10161 1
= 10164 10113
+ 7765 5
+ 10166 1
+ 7765 8
= 10167 10168
all 10169
spec 23 5284 1165
spec 10170 137 10171
spec 10165 3622 10172
subst 10163 10103 10092 10111 10173
+ 10159 1307
+ 10161 1681
= 10176 10164
refl 10175
law 10178
subst 10177 1307 3622 6142 10179
= 10089 7352
= 3222 1
+ 137 5284
spec 3390 5284 3391
= 3222 3388
refl 7014
law 10186
subst 10185 1260 5284 6281 10187
subst 10182 10183 10159 10184 10188
refl 10088
law 10190
subst 10181 7014 10159 10189 10191
subst 10090 10175 10160 10180 10192
subst 10090 10160 10092 10174 10193
subst 10090 10092 10070 10158 10194
= 10086 7352
refl 10084
law 10197
subst 10196 4860 7014 1165 10198
subst 10087 10088 10070 10195 10199
* 5 772
+ 10201 5901
= 1 10086
+ 10201 256
+ 10204 3622
+ 8120 778
+ 10206 5915
= 10207 1
+ 10201 5936
+ 8120 5938
+ 8120 1
= 10210 10211
refl 10209
law 10213
subst 10212 5936 5901 5945 10214
+ 10206 1
+ 8120 5941
= 10216 10217
+ 8127 5
+ 10219 1
+ 8127 8
= 10220 10221
all 10222
spec 23 10201 1165
spec 10223 256 10224
spec 10218 3622 10225
subst 10208 10209 10202 10215 10226
+ 10204 1307
+ 10206 1681
= 10229 10216
refl 10228
law 10231
subst 10230 1307 3622 6142 10232
= 10085 1
+ 256 10201
spec 5943 10201 5944
= 10085 5941
spec 6140 5 6141
refl 4860
law 10239
subst 10237 788 10201 10238 10240
subst 10234 10235 10204 10236 10241
subst 10196 4860 10204 10242 10198
subst 10087 10228 10205 10233 10243
subst 10087 10205 10202 10227 10244
subst 10203 10084 10202 10245 10198
+ 5901 10201
+ 6187 8120
= 10248 1
+ 3622 10204
+ 5915 10211
+ 8120 6032
= 10251 10252
spec 6048 10201 6049
spec 10253 256 10254
+ 3622 10235
+ 778 8120
+ 5915 10257
= 10258 6032
refl 10256
law 10260
subst 10259 10235 10204 10236 10261
spec 6225 10201 6231
subst 10249 10256 10250 10262 10263
subst 10249 10250 10202 10255 10264
+ 5901 788
+ 6187 774
= 10267 6223
refl 10266
law 10269
subst 10268 788 10201 10238 10270
+ 1 774
= 10082 10272
= 10081 1
= 10081 5941
refl 10079
law 10276
subst 10275 1307 3622 6142 10277
subst 10274 5936 5901 5945 10278
refl 10080
law 10280
subst 10273 10079 5901 10279 10281
subst 10083 10266 10247 10271 10282
subst 10083 10247 10202 10265 10283
subst 10083 10202 10084 10246 10284
subst 10083 10084 10070 10200 10285
= 10077 10272
refl 10075
law 10288
subst 10287 10074 10079 1165 10289
subst 10078 10080 10070 10286 10290
+ 3659 778
+ 10201 10292
= 1 10077
+ 10292 10201
* 137 769
+ 10296 772
+ 10297 8120
= 10298 1
+ 10201 778
+ 3659 10300
+ 10296 10211
+ 10296 1
+ 8120 10303
= 10302 10304
* 256 1458
+ 10306 8
+ 10306 1
+ 5 10308
= 10307 10309
all 10310
spec 34 3659 1165
spec 10311 10201 10312
spec 10305 778 10313
+ 778 10201
+ 3659 10315
+ 772 8120
+ 10296 10317
= 10318 10303
spec 7951 10201 7952
refl 10316
law 10321
subst 10319 10315 10300 10320 10322
+ 10297 1
+ 10296 5953
= 10324 10325
+ 10306 5
+ 10327 1
= 10328 10307
all 10329
spec 23 3659 1165
spec 10330 778 10331
spec 10326 10201 10332
subst 10299 10316 10301 10323 10333
subst 10299 10301 10293 10314 10334
+ 10292 788
+ 10297 774
= 10337 10324
refl 10336
law 10339
subst 10338 788 10201 10238 10340
= 10076 1
+ 778 3659
spec 7951 3659 7952
= 10076 5953
spec 6140 122 6141
refl 10074
law 10347
subst 10345 783 3659 10346 10348
subst 10342 10343 10292 10344 10349
subst 10287 10074 10292 10350 10289
subst 10078 10336 10295 10341 10351
subst 10078 10295 10293 10335 10352
subst 10294 10075 10293 10353 10289
+ 10201 3659
+ 778 10355
+ 8120 10296
+ 772 10357
= 10358 1
+ 10201 10343
+ 772 10296
+ 8120 10361
= 10362 10211
refl 10360
law 10364
subst 10363 10343 10292 10344 10365
+ 772 10211
+ 8120 5953
= 10367 10368
spec 7964 10201 7965
spec 10369 3659 10370
subst 10359 10360 10293 10366 10371
= 10061 5953
= 10060 1
* 772 7991
* 769 1113
= 10376 1
+ 788 783
+ 774 7272
= 10379 1
+ 10201 783
+ 8120 7272
= 10382 10211
refl 10381
law 10384
subst 10383 783 3659 10346 10385
+ 1 7272
= 10379 10387
refl 10378
law 10389
subst 10388 788 10201 10238 10390
subst 10380 10381 10355 10386 10391
* 769 25
+ 774 776
= 10393 10394
spec 6531 5 6532
spec 10395 122 10396
subst 10377 10378 10355 10392 10397
= 10060 776
refl 10067
law 10400
subst 10399 145 7991 8060 10401
subst 10374 10375 10355 10398 10402
refl 10068
law 10404
subst 10373 10067 10355 10403 10405
subst 10073 10356 10293 10372 10406
subst 10073 10293 10075 10354 10407
subst 10073 10075 10070 10291 10408
mp 10071 10072 10409
intro 10410
mp 10065 10066 10411
intro 10412
mp 10059 1165 10413
intro 10414
gen 10415
mp 10039 1165 10416
intro 10417
dne 10418
mp 10050 1165 10419
intro 10420
gen 10421
mp 10042 1165 10422
intro 10423
dne 10424
mp 7021 1165 10425
intro 10426
gen 10427
mp 575 1165 10428
intro 10429
dne 10430
mp 7013 1165 10431
intro 10432
gen 10433
mp 578 1165 10434
intro 10435
dne 10436
intro 10437
intro 10438
gen 10439
gen 10440
gen 10441
gen 10442
mp 592 10036 10443
intro 10444
+ 122 156
= 241 10446
imp 10447 89
all 10448
imp 10449 89
= 241 156
imp 10451 89
all 10452
imp 10453 89
= 259 3342
imp 10455 89
all 10456
imp 10457 89
= 259 137
imp 10459 89
all 10460
imp 10461 89
imp 10458 10462
imp 4102 10463
= 1079 18
imp 10465 89
all 10466
imp 10467 89
= 1079 17
imp 10469 89
all 10470
imp 10471 89
imp 10468 10472
imp 1617 10473
all 10474
spec 559 122 1165
spec 10475 17 10476
spec 10464 158 10477
= 158 158
spec 10452 5 1165
refl 158
law 10481
mp 10479 10480 10482
intro 10483
mp 10454 10478 10484
= 281 309
spec 10448 1 1165
= 246 1
= 1 10446
refl 309
law 10490
subst 10489 309 282 1165 10491
+ 0 246
= 1 10493
= 10493 1
+ 0 2222
spec 3 2222 1165
= 10493 2
refl 282
law 10499
subst 10498 281 2222 3757 10500
subst 10495 10496 2222 10497 10501
subst 10494 282 2222 10502 10500
subst 10488 2222 282 10503 3757
subst 10488 282 309 10492 10504
mp 10486 10487 10505
intro 10506
mp 10450 10485 10507
mp 245 1165 10508
intro 10509
gen 10510
mp 563 1165 10511
intro 10512
dne 10513
mp 542 1165 10514
intro 10515
gen 10516
mp 566 1165 10517
intro 10518
dne 10519
intro 10520
gen 10521
gen 10522
mp 570 10445 10523
intro 10524
+ 5 17
= 281 10526
imp 10527 89
all 10528
imp 10529 89
= 241 18
imp 10531 89
all 10532
imp 10533 89
imp 10534 3842
imp 4441 10535
= 259 18
imp 10537 89
all 10538
imp 10539 89
imp 10540 4102
imp 4098 10541
all 10542
spec 554 17 1165
spec 10543 1 10544
spec 10536 5 10545
mp 550 10546 1165
spec 6339 1 6340
subst 3842 8 13 10548 1165
mp 10530 10547 10549
intro 10550
intro 10551
gen 10552
gen 10553
gen 10554
mp 560 10525 10555
intro 10556
= 241 1064
imp 10558 89
all 10559
+ 3097 1
= 10561 137
imp 10562 89
all 10563
imp 10564 89
spec 102 137 1165
subst 1617 0 17 7552 10566
intro 10567
+ 0 137
= 3339 10569
imp 10570 89
all 10571
imp 10572 89
= 3343 6749
imp 10574 89
all 10575
imp 10576 89
= 138 0
imp 10578 89
all 10579
imp 10580 89
imp 10577 10581
+ 256 5
+ 10583 1
= 10584 18
imp 10585 89
all 10586
imp 10587 89
= 3388 17
imp 10589 89
all 10590
imp 10591 89
imp 10588 10592
all 10593
spec 176 17 1165
spec 10594 0 10595
spec 10582 122 10596
= 10561 10569
imp 10598 89
all 10599
imp 10600 89
= 3339 3097
imp 10602 89
all 10603
imp 10604 89
+ 3282 1
= 10606 3116
imp 10607 89
all 10608
imp 10609 89
+ 3116 1
= 10611 5
imp 10612 89
all 10613
imp 10614 89
= 10606 5
imp 10616 89
all 10617
imp 10618 89
imp 10615 10619
imp 10610 10620
+ 0 122
+ 256 778
+ 10623 1
= 10624 17
imp 10625 89
all 10626
imp 10627 89
= 10624 5
imp 10629 89
all 10630
imp 10631 89
imp 118 10632
imp 10628 10633
all 10634
spec 135 1115 1165
spec 10635 1064 10636
spec 10621 10622 10637
= 1115 1064
= 3271 1
imp 10640 10619
spec 120 1115 1165
spec 10641 1064 10642
= 1 3097
refl 1064
law 10645
subst 10644 1064 1115 3602 10646
mp 10639 10643 10647
mp 10605 10638 10648
= 138 10569
imp 10650 89
all 10651
imp 10652 89
= 10611 256
imp 10654 89
all 10655
imp 10656 89
= 3388 5
imp 10658 89
all 10659
imp 10660 89
imp 10661 10615
imp 10657 10662
+ 778 256
+ 10664 1
= 10665 17
imp 10666 89
all 10667
imp 10668 89
= 10665 5
imp 10670 89
all 10671
imp 10672 89
imp 118 10673
imp 10669 10674
all 10675
spec 135 1064 1165
spec 10676 122 10677
spec 10663 10622 10678
mp 10565 10679 1165
= 122 10622
= 137 1
imp 10682 10661
spec 120 122 1165
spec 10683 10622 10684
= 1 10569
spec 3 122 1165
refl 10622
law 10688
subst 10686 10622 122 10687 10689
mp 10681 10685 10690
mp 10653 10680 10691
mp 10601 10649 10692
mp 10573 10597 10693
mp 6632 6735 10694
mp 485 10568 10695
intro 10696
= 8702 137
imp 10698 89
all 10699
imp 10700 89
= 10561 257
imp 10702 89
all 10703
imp 10704 89
= 10611 881
imp 10706 89
all 10707
imp 10708 89
+ 881 1
= 10710 5
imp 10711 89
all 10712
imp 10713 89
imp 10714 10615
imp 10709 10715
spec 10676 241 10677
spec 10716 122 10717
= 1064 241
= 3097 1
imp 10720 10615
spec 120 1064 1165
spec 10721 241 10722
= 1 257
refl 241
law 10725
subst 10724 241 1064 1165 10726
mp 10719 10723 10727
mp 10705 10718 10728
= 8490 137
imp 10730 89
all 10731
imp 10732 89
= 8702 808
imp 10734 89
all 10735
imp 10736 89
= 10710 807
imp 10738 89
all 10739
imp 10740 89
+ 807 1
= 10742 5
imp 10743 89
all 10744
imp 10745 89
imp 10746 10714
imp 10741 10747
+ 783 1
= 10749 17
imp 10750 89
all 10751
imp 10752 89
= 10749 5
imp 10754 89
all 10755
imp 10756 89
imp 118 10757
imp 10753 10758
all 10759
spec 135 241 1165
spec 10760 246 10761
spec 10748 122 10762
= 5941 778
imp 10764 89
all 10765
imp 10766 89
= 10710 810
imp 10768 89
all 10769
imp 10770 89
imp 118 10771
imp 10767 10772
= 5953 772
imp 10774 89
all 10775
imp 10776 89
+ 1307 1
= 10778 788
imp 10779 89
all 10780
imp 10781 89
imp 118 10782
imp 10777 10783
all 10784
= 7961 122
imp 10786 89
all 10787
imp 10788 89
+ 774 1
= 10790 158
imp 10791 89
all 10792
imp 10793 89
imp 118 10794
imp 10789 10795
all 10796
all 10797
spec 167 137 1165
spec 10798 137 10799
spec 10785 1 10800
spec 10773 5 10801
spec 107 137 1165
mp 6600 10802 10803
mp 214 10804 9516
mp 10737 10763 10805
= 246 122
= 808 1
imp 10808 10746
spec 120 246 1165
spec 10809 122 10810
mp 10807 10811 1165
mp 10733 10806 10812
mp 10701 10729 10813
mp 10565 10697 10814
mp 4445 1165 10815
intro 10816
= 1079 137
imp 10818 89
all 10819
imp 10820 89
spec 10819 1 1165
= 4842 3097
= 3600 3332
= 810 137
imp 10824 10825
+ 1 1307
= 10827 13
= 1307 5
imp 10828 10829
all 10830
spec 46 259 1165
spec 10831 122 10832
spec 10826 137 10833
= 1078 1
+ 808 259
+ 807 810
= 10837 1
* 256 25
* 778 145
= 10840 1
= 10840 1079
refl 10839
law 10843
subst 10842 25 5 1165 10844
subst 10841 257 3097 1165 10845
= 1 10840
* 778 123
+ 807 1079
= 10848 10849
* 772 8
+ 788 1260
= 10851 10852
all 10853
spec 74 256 1165
spec 10854 17 10855
spec 10850 1 10856
subst 10847 10839 10836 10857 10844
subst 10838 10839 3097 10846 10858
= 1078 3600
= 1 807
refl 808
law 10862
subst 10861 808 137 1165 10863
refl 4842
law 10865
subst 10860 137 808 10864 10866
subst 10835 10836 3097 10859 10867
mp 10823 10834 10868
mp 4442 10822 10869
intro 10870
mp 10821 1165 10871
intro 10872
gen 10873
mp 117 1165 10874
intro 10875
dne 10876
mp 4445 1165 10877
intro 10878
mp 210 10817 10879
intro 10880
dne 10881
mp 4445 1165 10882
intro 10883
gen 10884
mp 10560 1165 10885
intro 10886
dne 10887
mp 4441 1165 10888
intro 10889
gen 10890
mp 541 1165 10891
intro 10892
dne 10893
intro 10894
intro 10895
gen 10896
gen 10897
gen 10898
mp 555 10557 10899
intro 10900
+ 17 51
+ 10902 1
= 10903 6155
imp 10904 89
all 10905
imp 10906 89
= 3343 18
imp 10908 89
all 10909
imp 10910 89
= 138 17
imp 10912 89
all 10913
imp 10914 89
imp 10911 10915
all 10916
spec 176 5 1165
spec 10917 1 10918
spec 174 51 10919
= 179 6155
imp 10921 89
all 10922
imp 10923 89
= 10903 178
imp 10925 89
all 10926
imp 10927 89
+ 122 51
+ 10929 1
= 10930 448
imp 10931 89
all 10932
imp 10933 89
= 10930 5
imp 10935 89
all 10936
imp 10937 89
imp 4629 10938
imp 10934 10939
+ 137 51
+ 10941 1
= 10942 17
imp 10943 89
all 10944
imp 10945 89
= 10942 5
imp 10947 89
all 10948
imp 10949 89
imp 118 10950
imp 10946 10951
all 10952
spec 135 6155 1165
spec 10953 6 10954
spec 10940 6152 10955
= 6155 6
= 10902 1
imp 10958 10938
spec 120 6155 1165
spec 10959 6 10960
= 1 178
= 178 1
spec 6339 51 6340
= 1 10902
s 2687
= 10966 203
refl 6161
law 10968
subst 10967 6160 5 9985 10969
addS 5 0
law 10971
subst 10958 6161 6 10970 10972
refl 6155
law 10974
subst 10965 6155 6 10973 10975
subst 10963 6155 5982 10964 10976
refl 6
law 10978
subst 10962 6 5982 10977 10979
subst 10958 5982 6 10980 10964
mp 10957 10961 10981
mp 10928 10956 10982
= 7 6155
imp 10984 89
all 10985
imp 10986 89
imp 196 4629
imp 8951 10988
spec 6998 203 6999
spec 10989 6152 10990
mp 183 10991 1165
= 203 6152
imp 6151 196
spec 120 203 1165
spec 10994 6152 10995
subst 6156 6152 360 6154 6172
subst 6151 360 6152 10997 6174
mp 10993 10996 10998
mp 10987 10992 10999
mp 10924 10983 11000
mp 10907 10920 11001
intro 11002
gen 11003
gen 11004
mp 538 10901 11005
intro 11006
imp 503 89
all 11008
imp 11009 89
imp 8486 89
all 11011
imp 11012 89
spec 11011 1 1165
imp 642 8486
imp 709 8513
all 11016
imp 8607 8540
all 11018
all 11019
spec 507 122 1165
spec 11020 17 11021
spec 11017 5 11022
spec 11015 1 11023
mp 475 11024 1165
mp 503 11014 11025
intro 11026
mp 11013 1165 11027
intro 11028
gen 11029
mp 477 1165 11030
intro 11031
dne 11032
mp 11010 1165 11033
intro 11034
gen 11035
mp 480 9551 11036
intro 11037
dne 11038
mp 533 1165 11039
intro 11040
= 5 5
imp 201 11042
+ 59 17
= 11044 17
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 196 11049
imp 11050 89
imp 364 11051
imp 11052 89
imp 11043 11053
imp 11054 89
spec 531 5 1165
intro 4262
mp 11043 1165 11057
mp 11052 11058 9617
intro 11059
mp 11055 11056 11060
intro 11061
mp 533 1165 11062
intro 11063
mp 202 11041 11064
intro 11065
dne 11066
gen 11067
gen 11068
mp 535 11007 11069
intro 11070
mp 487 1165 9651
mp 470 1165 9645
spec 494 5 1165
mp 474 1165 8622
intro 11075
dne 11076
mp 472 11074 11077
intro 11078
mp 496 11073 11079
intro 11080
intro 11081
mp 500 11072 11082
intro 11083
intro 11084
gen 11085
gen 11086
gen 11087
gen 11088
mp 508 11071 11089
intro 11090
spec 441 1 1165
mp 364 11092 1165
imp 8398 89
all 11094
imp 11095 89
imp 8411 89
all 11097
imp 11098 89
subst 509 5 203 1165 4262
= 7 178
imp 11101 89
all 11102
imp 11103 89
+ 8967 5
= 11105 137
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11104 11110
imp 11111 89
imp 11112 89
all 11113
spec 465 1 1165
spec 464 17 11115
+ 8979 1
= 11117 256
imp 11118 89
imp 4609 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
= 7 670
imp 11128 89
all 11129
imp 11130 89
+ 675 1
= 11132 778
imp 11133 89
imp 11131 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
spec 11140 1 1165
= 179 448
imp 11144 89
all 11145
imp 11146 89
imp 11147 11107
imp 11148 89
spec 11122 5 1165
mp 11147 1165 1165
mp 11106 11151 1165
intro 11152
mp 11149 11150 11153
intro 11154
mp 11124 11143 11155
intro 11156
mp 11142 1165 11157
intro 11158
gen 11159
mp 11108 1165 11160
intro 11161
dne 11162
intro 11163
mp 11109 1165 1165
intro 11165
intro 11166
mp 11111 1165 11167
intro 11168
dne 11169
mp 11109 11164 11170
intro 11171
mp 11104 1165 1165
intro 11173
intro 11174
mp 11111 1165 11175
intro 11176
dne 11177
mp 11104 11172 11178
intro 11179
mp 11112 11180 1165
mp 11127 1165 11181
intro 11182
gen 11183
mp 11114 11116 11184
intro 11185
dne 11186
subst 11099 203 5 11100 11187
mp 11096 1165 11188
intro 11189
gen 11190
mp 206 11093 11191
intro 11192
dne 11193
intro 11194
gen 11195
gen 11196
mp 484 11091 11197
intro 11198
= 454 178
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 452 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 464 11209
all 11210
= 11105 0
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11104 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
ind 464
+ 58 0
= 11223 0
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
imp 446 11228
imp 11229 89
spec 11219 0 1165
spec 446 1 1165
mp 446 1165 11232
* 203 0
+ 11234 0
= 11235 0
spec 11225 0 1165
* 6 0
+ 11238 0
= 11239 1
mul0 203
law 11241
add0 11234
law 11243
subst 11240 11234 0 11242 11244
mp 11236 11237 11245
intro 11246
mp 11227 11233 11247
intro 11248
mp 11230 11231 11249
intro 11250
mp 11221 11222 11251
+ 678 5
= 11253 448
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 4609 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
mp 458 1165 1165
intro 11264
intro 11265
mp 460 1165 11266
intro 11267
dne 11268
* 670 1
+ 11270 5
= 11271 668
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11131 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
= 6 448
imp 11282 89
s 178
+ 11284 1
= 11285 668
imp 11286 89
all 11287
imp 11288 89
+ 678 178
= 11290 448
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11289 11295
imp 11296 89
spec 11279 6 1165
= 179 668
imp 11299 89
all 11300
imp 11301 89
imp 10963 89
s 448
+ 11304 1
= 11305 5
imp 11306 89
all 11307
imp 11308 89
imp 11303 11309
imp 4629 11310
spec 220 6 1165
spec 11311 448 11312
mp 11302 11313 1165
mp 11283 11314 1165
mp 11289 1165 11315
+ 453 6
= 11317 178
spec 11292 1 1165
+ 675 178
= 11320 1
s 454
+ 675 17
s 11323
= 11324 203
refl 11322
law 11326
subst 11325 454 17 1165 11327
addS 453 5
law 11329
subst 11321 11322 178 11328 11330
mp 11318 11319 11331
intro 11332
mp 11294 11316 11333
intro 11334
mp 11297 11298 11335
intro 11336
mp 11281 1165 11337
intro 11338
+ 678 0
= 11340 448
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 8890 11345
imp 11346 89
spec 11279 0 1165
spec 446 122 1165
mp 8890 1165 11349
* 448 203
+ 11351 0
= 11352 178
spec 11342 203 1165
+ 9395 0
= 11355 1
+ 453 448
= 9238 1
+ 64 1
+ 64 178
= 11359 11360
= 1 668
subst 10962 6 448 1165 10979
refl 448
law 11364
subst 11362 448 6 11363 11365
+ 58 6
refl 11367
law 11368
subst 11361 6 448 11366 11369
subst 11358 11317 178 11331 11370
mulS 448 1
law 11372
add0 11351
law 11374
subst 11356 11351 11357 11373 11375
subst 11356 11357 178 11371 11376
mp 11353 11354 11377
intro 11378
mp 11344 11350 11379
intro 11380
mp 11347 11348 11381
intro 11382
mp 11281 1165 11383
intro 11384
mp 11283 11339 11385
intro 11386
dne 11387
mp 11281 1165 11388
intro 11389
gen 11390
mp 457 11269 11391
intro 11392
dne 11393
intro 11394
mp 452 1165 1165
intro 11396
intro 11397
mp 460 1165 11398
intro 11399
dne 11400
mp 452 11395 11401
mp 11263 1165 11402
intro 11403
gen 11404
mp 463 1165 11405
intro 11406
dne 11407
intro 11408
gen 11409
mp 11211 11252 11410
gen 11411
mp 466 11199 11412
intro 11413
gen 9641
mp 447 11414 11415
intro 11416
spec 208 1 1165
mp 202 11418 9615
intro 11419
gen 11420
mp 442 11417 11421
intro 11422
mp 102 1165 4269
spec 92 1 1165
mp 92 1165 11425
intro 1165
intro 11427
gen 11428
mp 433 11426 11429
intro 11430
mp 436 11424 11431
intro 11432
gen 11433
mp 440 11423 11434
intro 11435
spec 224 1 1165
spec 223 0 11437
mp 428 11438 1165
mp 112 11439 9545
intro 11440
gen 11441
mp 430 11436 11442
intro 11443
imp 345 711
imp 550 11445
spec 384 5 1165
spec 11446 1 11447
mp 416 1165 1165
intro 11449
intro 11450
mp 418 1165 11451
intro 11452
dne 11453
mp 413 1165 1165
intro 11455
intro 11456
mp 415 11454 11457
intro 11458
dne 11459
spec 412 5 11460
mp 389 1165 1165
intro 11462
intro 11463
mp 409 1165 11464
intro 11465
dne 11466
mp 389 11461 11467
mp 393 1165 1165
intro 11469
intro 11470
mp 406 8367 11471
intro 11472
dne 11473
mp 393 11468 11474
mp 277 11448 11475
mp 418 1165 9796
intro 11477
dne 11478
mp 401 8374 11479
mp 415 11454 8357
intro 11481
dne 11482
mp 345 11480 11483
mp 349 11476 11484
intro 11485
intro 11486
gen 11487
gen 11488
gen 11489
gen 11490
mp 425 11444 11491
intro 11492
imp 9512 711
imp 131 11494
spec 224 5 1165
spec 11495 1 11496
imp 202 131
imp 550 11498
spec 374 5 1165
spec 11499 1 11500
mp 277 11501 1165
mp 202 11502 1165
mp 118 11497 11503
spec 374 1 1165
spec 373 5 11505
mp 349 11506 1165
mp 338 11507 1165
mp 214 11504 11508
mp 114 1165 11509
intro 11510
subst 114 0 5 4263 1165
intro 11512
= 48 17
imp 11514 89
all 11515
imp 11516 89
spec 380 5 1165
subst 345 1 0 1165 1165
mp 11517 11518 11519
mp 337 11513 11520
subst 4567 1 5 11521 6742
mp 114 1165 11522
intro 11523
mp 202 11511 11524
intro 11525
dne 11526
mp 114 1165 11527
intro 11528
subst 711 0 1 9613 1165
intro 11530
spec 380 1 1165
subst 349 5 0 1165 1165
mp 379 11532 11533
mp 201 11531 11534
mp 114 1165 11535
intro 11536
mp 338 11529 11537
intro 11538
dne 11539
intro 11540
intro 11541
gen 11542
gen 11543
mp 385 11493 11544
intro 11545
spec 49 1 1165
= 1 320
refl 48
law 11549
subst 11548 48 5 1165 11550
subst 711 48 0 11547 11551
mp 337 1165 11552
intro 11553
gen 11554
mp 378 1165 11555
intro 11556
dne 11557
intro 11558
gen 11559
mp 381 11546 11560
intro 11561
= 8391 17
imp 11563 89
all 11564
imp 11565 89
= 123 158
imp 11567 89
all 11568
imp 11569 89
= 138 156
imp 11571 89
all 11572
imp 11573 89
= 157 5
imp 11575 89
all 11576
imp 11577 89
imp 11578 4619
imp 11574 11579
imp 118 10661
imp 10592 11581
all 11582
spec 135 17 1165
spec 11583 70 11584
spec 11580 5 11585
= 138 246
imp 11587 89
all 11588
imp 11589 89
imp 364 11590
spec 370 17 1165
spec 11591 1 11592
mp 364 11593 9550
mp 11570 11586 11594
imp 9969 11578
spec 120 70 1165
spec 11596 5 11597
mp 274 11598 1165
mp 11566 11595 11599
intro 11600
= 158 281
subst 11602 1 0 1165 3937
subst 9969 6674 0 6767 11603
subst 711 70 0 11604 9982
mp 337 1165 11605
intro 11606
mp 202 11601 11607
mp 127 1165 11608
intro 11609
gen 11610
mp 276 1165 11611
intro 11612
dne 11613
intro 11614
intro 11615
gen 11616
gen 11617
mp 375 11562 11618
intro 11619
+ 2139 1
= 11621 69
imp 11622 89
all 11623
imp 11624 89
= 25 2139
imp 11626 89
all 11627
imp 11628 89
= 123 2106
imp 11630 89
all 11631
imp 11632 89
+ 2106 1
= 11634 5
imp 11635 89
all 11636
imp 11637 89
imp 11638 131
imp 11633 11639
imp 118 4619
imp 10915 11641
all 11642
spec 135 5 1165
spec 11643 6675 11644
spec 11640 59 11645
= 5 6675
spec 9518 6675 9519
= 1 2139
refl 6675
law 11650
subst 11649 6675 5 6781 11651
mp 11647 11648 11652
mp 11629 11646 11653
= 11634 158
imp 11655 89
all 11656
imp 11657 89
imp 364 11658
imp 4489 11659
= 157 246
imp 11661 89
all 11662
imp 11663 89
imp 118 11664
imp 6595 11665
all 11666
= 8490 158
imp 11668 89
all 11669
imp 11670 89
imp 118 11671
imp 8938 11672
all 11673
all 11674
spec 167 5 1165
spec 11675 5 11676
spec 11667 51 11677
spec 11660 1 11678
mp 4485 11679 4511
mp 364 11680 1165
mp 11625 11654 11681
intro 11682
gen 11683
gen 11684
mp 371 11620 11685
intro 11686
intro 4971
intro 11688
gen 11689
intro 11690
gen 11691
gen 11692
mp 359 11687 11693
intro 11694
* 1 1
+ 11696 51
= 0 11697
* 5 5
+ 11699 51
= 360 11700
imp 11701 89
all 11702
imp 11703 89
spec 9609 11697 9610
+ 51 11696
= 11706 11697
spec 11702 11696 1165
= 1 11700
+ 11699 1
+ 1 11699
= 11710 11711
spec 15 11696 1165
spec 11712 51 11713
refl 11697
law 11715
subst 11709 11697 11706 11714 11716
mp 11707 11708 11717
intro 11718
mp 11704 11705 11719
+ 279 320
+ 0 48
= 11721 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
= 11697 0
imp 11729 11730
imp 11730 11729
imp 11732 89
imp 11731 11733
+ 1752 320
= 11735 322
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
= 11700 1
imp 11742 11743
imp 11743 11742
imp 11745 89
imp 11744 11746
imp 11747 89
spec 335 11697 1165
spec 11748 0 11749
mp 11731 1165 1165
intro 11751
intro 11752
mp 11734 11750 11753
intro 11754
dne 11755
+ 1752 69
= 11757 9667
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
subst 11764 5 0 1165 1165
mp 11729 11756 11765
subst 11709 11697 0 11766 11716
mp 11698 11720 11767
intro 11768
intro 11769
gen 11770
gen 11771
mp 341 11695 11772
intro 11773
= 122 17
* 0 17
+ 137 11776
= 11777 1
= 321 1
= 321 123
refl 322
law 11781
subst 11780 48 0 11547 11782
subst 11779 2687 17 2689 11783
subst 11778 322 17 11784 1165
= 1 11777
= 11777 138
refl 321
law 11788
subst 11787 320 0 8640 11789
subst 11778 1979 122 1981 11790
subst 11786 321 122 11791 11789
subst 10682 321 17 11785 11792
mp 11775 1165 11793
intro 11794
gen 11795
mp 325 1165 11796
intro 11797
dne 11798
mp 37 1165 11799
intro 11800
gen 11801
mp 328 1165 11802
intro 11803
dne 11804
intro 11805
mp 330 1165 11806
+ 137 320
= 11808 322
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
+ 17 320
= 11816 322
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
spec 318 0 1165
spec 11823 5 11824
subst 11815 5 1 1165 11825
intro 11826
mp 331 11807 11827
intro 11828
gen 11829
gen 11830
mp 336 11774 11831
intro 11832
= 9965 8430
imp 11834 89
all 11835
imp 11836 89
spec 315 0 1165
+ 1 6677
= 11839 11839
spec 11835 0 1165
refl 11839
law 11842
mp 11840 11841 11843
intro 11844
mp 11837 11838 11845
intro 11846
gen 11847
gen 11848
mp 319 11833 11849
intro 11850
imp 3028 89
all 11852
imp 11853 89
spec 11852 1 1165
+ 1752 246
= 11856 248
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
= 3051 260
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11863 11870
imp 245 11871
imp 267 1096
imp 10462 11873
all 11874
= 1079 122
imp 11876 89
all 11877
imp 11878 89
imp 255 9780
imp 11879 11880
all 11881
all 11882
spec 272 17 1165
spec 11883 5 11884
spec 11875 11697 11885
spec 11872 0 11886
mp 542 11887 1165
mp 289 11888 1165
mp 301 11855 11889
intro 11890
mp 11854 1165 11891
intro 11892
gen 11893
mp 291 1165 11894
intro 11895
dne 11896
intro 11897
intro 11898
gen 11899
gen 11900
mp 308 11851 11901
intro 11902
= 3304 7006
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 10042 89
+ 778 1308
= 11912 10043
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
* 772 637
+ 256 11920
= 11921 7014
imp 11922 89
all 11923
imp 11924 89
spec 11917 69 1165
* 778 69
+ 137 11927
+ 122 5579
= 11928 11929
spec 11923 70 1165
= 11921 1
* 881 5
+ 137 11933
* 783 17
+ 256 11935
= 11936 1
+ 122 4164
* 783 5
+ 137 11939
= 11940 1
* 1 3379
+ 11942 122
* 772 158
+ 137 11944
= 1 11945
= 11945 1
+ 122 11942
spec 3333 11942 3334
= 11945 138
= 11944 1
* 778 2209
* 772 2211
= 11953 1
* 1 881
* 5 783
= 11956 59
refl 11955
law 11958
subst 11957 881 3379 5287 11959
* 2220 17
* 10201 1
* 5 1260
= 11962 11963
spec 85 778 2215
spec 11964 17 11965
* 1079 17
* 788 122
= 11968 2222
spec 5285 1 5286
refl 11967
law 11971
subst 11969 1079 2220 11970 11972
= 1 11968
spec 5309 1 5310
spec 2280 17 11975
subst 11974 11967 11952 11976 11972
subst 11954 11967 11961 11973 11977
subst 11954 11961 11955 11966 11978
subst 11954 11955 11942 11960 11979
= 11944 1260
refl 5579
law 11982
subst 11981 70 2209 2225 11983
subst 11951 11952 11942 11980 11984
refl 11929
law 11986
subst 11950 5579 11942 11985 11987
subst 11947 11948 11943 11949 11988
subst 11946 11929 11943 11989 11987
= 11940 138
= 11939 1
* 3659 5
= 11993 1
* 17 2220
* 122 10201
= 11996 1
* 2209 778
spec 2214 778 2216
* 70 778
* 158 772
= 12001 5284
refl 12000
law 12003
subst 12002 70 2209 2225 12004
= 1 12001
spec 2232 778 2238
subst 12006 12000 11995 12007 12004
subst 11997 12000 11998 12005 12008
subst 11997 11998 11942 11999 12009
* 122 788
= 12011 281
refl 5535
law 12013
subst 12012 1079 2220 11970 12014
* 122 1260
= 5548 12016
spec 2236 778 2237
spec 12017 1 12018
subst 11994 5535 11995 12015 12019
subst 11994 11995 11942 12010 12020
= 11939 64
refl 4164
law 12023
subst 12022 881 3379 5287 12024
subst 11992 5534 11942 12021 12025
refl 11938
law 12027
subst 11991 4164 11942 12026 12028
subst 11941 11948 11943 11949 12029
subst 11941 11943 11929 11990 12030
+ 137 64
= 3304 12032
= 1 783
refl 881
law 12035
subst 12034 881 256 1165 12036
subst 12033 256 881 12037 3361
subst 3358 11938 11929 12031 12038
subst 3386 572 11929 12039 1165
+ 256 2209
= 11936 12041
refl 11934
law 12043
subst 12042 881 256 1165 12044
subst 11937 571 11929 12040 12045
+ 5277 137
= 1 11936
+ 137 5277
spec 3390 5277 3391
= 11936 3388
= 11935 1
* 3379 5
* 3659 17
= 12054 1
* 17 2206
* 122 3622
= 12057 1
* 3971 778
spec 5706 778 5707
* 69 778
* 637 772
= 12062 5284
refl 12061
law 12064
subst 12063 69 3971 5588 12065
= 1 12062
spec 5716 778 5717
subst 12067 12061 12056 12068 12065
subst 12058 12061 12059 12066 12069
subst 12058 12059 5277 12060 12070
* 17 810
* 122 1307
= 12073 281
refl 12072
law 12075
subst 12074 810 2206 5298 12076
spec 12017 5 12018
subst 12055 12072 12056 12077 12078
subst 12055 12056 5277 12071 12079
= 11935 2209
refl 11933
law 12082
subst 12081 881 3379 5287 12083
subst 12052 12053 5277 12080 12084
subst 12051 11933 5277 12085 12044
subst 11937 12049 12047 12050 12086
subst 12048 11934 12047 12087 12044
= 11921 3388
= 11920 1
= 11920 1260
refl 11927
law 12092
subst 12091 69 3971 5588 12093
subst 12090 5183 5277 5316 12094
refl 11928
law 12096
subst 12089 11927 5277 12095 12097
subst 11932 12049 12047 12050 12098
subst 11932 12047 11934 12088 12099
subst 11932 11934 11929 12046 12100
mp 11930 11931 12101
intro 12102
mp 11925 11926 12103
intro 12104
mp 11919 1165 12105
intro 12106
gen 12107
mp 575 1165 12108
intro 12109
dne 12110
mp 11911 1165 12111
intro 12112
gen 12113
mp 578 1165 12114
intro 12115
dne 12116
mp 11910 1165 12117
intro 12118
gen 12119
mp 244 1165 12120
intro 12121
dne 12122
intro 12123
intro 12124
gen 12125
gen 12126
gen 12127
gen 12128
mp 273 11903 12129
intro 12130
imp 127 89
= 231 230
= 230 4296
imp 12134 4668
imp 806 12135
= 4296 231
imp 12137 710
imp 10915 12138
all 12139
spec 236 5 1165
spec 12140 17 12141
spec 12136 1 12142
imp 4619 89
imp 12144 4592
spec 216 17 1165
spec 12145 5 12146
mp 12132 12147 1165
mp 958 12143 12148
* 122 6
= 1 12150
refl 230
law 12152
subst 12151 230 231 1165 12153
mp 12133 12149 12154
subst 509 5 17 12155 4262
mp 37 1165 12156
intro 12157
= 4296 230
imp 12159 11775
imp 142 12160
* 137 203
= 12162 231
imp 12163 8707
imp 10592 12164
all 12165
spec 236 17 1165
spec 12166 5 12167
spec 12161 1 12168
mp 127 12169 1165
mp 232 12170 1165
mp 37 1165 12171
intro 12172
mp 12132 12158 12173
intro 12174
dne 12175
intro 12176
gen 12177
gen 12178
gen 12179
mp 240 12131 12180
intro 12181
* 1 6
= 12183 0
= 137 138
+ 137 0
= 1 12186
refl 1979
law 12188
subst 12187 1979 122 1981 12189
subst 12185 0 1 9613 12190
subst 10682 123 17 1165 12191
intro 12192
= 11359 0
= 5926 0
imp 12195 201
spec 228 64 1165
spec 12196 1 12197
+ 3971 5
= 12199 1
* 5 178
= 1 12201
mulS 1 5
law 12203
refl 12183
law 12205
subst 12202 12183 11359 12204 12206
subst 12200 12183 0 1165 12207
mp 12194 12198 12208
mp 201 12193 12209
intro 12210
+ 12150 12183
+ 12150 0
= 12212 12213
+ 1 12201
= 12215 6158
= 12201 0
imp 12216 12217
* 17 448
+ 1 12219
= 12220 13
= 12219 5
imp 12221 12222
all 12223
spec 46 12183 1165
spec 12224 0 12225
spec 12218 12150 12226
* 137 178
+ 12228 12201
= 12229 1
* 123 6
* 3342 178
= 12232 1
* 17 6
* 122 178
= 12235 1
+ 12228 0
= 1 12237
add0 12150
law 12239
refl 12213
law 12241
subst 12238 12213 12150 12240 12242
= 1 12228
refl 12150
law 12245
subst 12244 12150 12234 1165 12246
subst 12236 12150 12213 12243 12247
* 1 178
= 12232 12249
refl 12231
law 12251
subst 12250 123 17 1165 12252
subst 12233 12234 12213 12248 12253
+ 2211 122
+ 64 12255
+ 1 12256
= 1 12232
* 3632 5982
+ 5 137
+ 51 17
* 12260 12261
= 12262 1
+ 1 64
+ 12264 12255
+ 5 3971
+ 12266 1
+ 5 5926
= 12267 12268
spec 23 1 1165
spec 22 64 12270
spec 12269 12255 12271
* 1 5982
* 122 5982
+ 12273 12274
* 5 12261
* 137 12261
+ 12276 12277
= 12278 1
+ 12264 12274
+ 12266 12277
= 12281 12267
= 12277 1
+ 122 2211
spec 3333 2211 3334
+ 2106 158
+ 3894 156
= 12287 1
+ 122 158
+ 137 156
= 12290 138
refl 12289
law 12292
subst 12291 158 2211 2634 12293
+ 1 156
= 12287 12295
refl 12286
law 12297
subst 12296 2106 122 2107 12298
subst 12288 12289 12284 12294 12299
* 137 360
+ 3894 241
= 12301 12302
* 256 8
+ 257 259
= 12304 12305
all 12306
spec 74 122 1165
spec 12307 51 12308
spec 12303 5 12309
subst 12283 12286 12284 12300 12310
subst 12283 12284 12255 12285 12311
refl 12280
law 12313
subst 12282 12274 12255 12312 12314
+ 1 12277
= 12278 12316
= 12276 1
+ 52 64
+ 6675 3971
= 12320 6344
spec 53 1 1165
refl 12319
law 12323
subst 12321 52 1 12322 12324
* 5 360
+ 6675 59
= 12326 12327
spec 73 51 6079
spec 12328 5 12329
subst 12318 12319 12264 12325 12330
refl 12275
law 12332
subst 12317 12273 12264 12331 12333
subst 12279 12280 12265 12315 12334
* 12260 1
+ 59 241
= 12336 12337
spec 80 1 1165
spec 79 122 12339
spec 12338 5982 12340
subst 12263 12275 12265 12335 12341
subst 12263 12265 12257 12272 12342
* 3632 6
* 12260 178
= 12345 12336
refl 12344
law 12347
subst 12346 6 5982 10977 12348
spec 3333 1 3334
subst 12250 123 3632 12350 12252
subst 12233 12344 12259 12349 12351
subst 12233 12259 12257 12343 12352
subst 12258 12231 12257 12353 12252
+ 12255 12264
+ 851 137
+ 12356 12266
= 12357 1
+ 64 122
+ 1 12359
+ 2211 12360
+ 3971 137
+ 5 12362
+ 851 12363
= 12364 1
+ 2211 12359
+ 1 12366
+ 851 12362
+ 5 12368
= 12369 8
+ 851 5926
+ 851 1
+ 3971 12372
= 12371 12373
+ 4002 8
+ 5 5560
= 12375 12376
all 12377
spec 34 2211 1165
spec 12378 64 12379
spec 12374 122 12380
refl 12367
law 12382
subst 12370 12366 12256 12381 12383
+ 851 8
+ 5 12372
= 12385 12386
spec 12378 1 12379
spec 12387 12359 12388
subst 12365 12367 12257 12384 12389
+ 122 12264
+ 2211 12391
+ 137 12266
+ 851 12393
= 12394 12372
= 12393 1
+ 122 64
+ 1 12397
+ 137 3971
+ 5 12399
= 12400 8
spec 3333 64 3334
refl 12398
law 12403
subst 12401 12397 12359 12402 12404
+ 256 8
+ 5 3388
= 12406 12407
all 12408
spec 34 122 1165
spec 12409 1 12410
spec 3322 64 12411
subst 12396 12398 12360 12405 12412
refl 12392
law 12414
subst 12395 12391 12360 12413 12415
+ 12356 1
+ 851 138
= 12417 12418
+ 4002 5
+ 12420 1
= 12421 12375
all 12422
spec 23 2211 1165
spec 12423 122 12424
spec 12419 12264 12425
subst 12358 12392 12361 12416 12426
subst 12358 12361 12257 12390 12427
+ 12255 12183
+ 12356 12201
= 12430 12417
= 12201 1
= 12201 59
subst 12433 6 5982 10977 12206
subst 12432 12273 12264 12331 12434
refl 12429
law 12436
subst 12431 12183 12264 12435 12437
= 12229 12215
= 12228 1
= 12228 241
subst 12441 6 5982 10977 12246
subst 12440 12274 12255 12312 12442
refl 12212
law 12444
subst 12439 12150 12255 12443 12445
subst 12230 12429 12355 12438 12446
subst 12230 12355 12257 12428 12447
subst 12230 12257 12231 12354 12448
subst 12230 12231 12213 12254 12449
mp 12214 12227 12450
mp 12184 12211 12451
mp 11775 1165 12452
intro 12453
gen 12454
mp 126 1165 12455
intro 12456
dne 12457
intro 12458
intro 12459
gen 12460
gen 12461
gen 12462
mp 237 12182 12463
intro 12464
+ 5 203
= 12466 0
= 203 0
imp 12467 12468
imp 227 12469
all 12470
= 6158 0
imp 12472 9592
ind 227
mp 12473 12474 9607
= 9 0
nz 8
law 12477
s 18
= 12479 1
+ 17 6
= 1 12481
addS 5 1
law 12483
refl 12466
law 12485
subst 12482 12466 9 12484 12486
subst 12480 12466 0 1165 12487
mp 12476 12478 12488
intro 12489
dne 12490
intro 12491
intro 12492
gen 12493
mp 12471 12475 12494
gen 12495
mp 229 12465 12496
intro 12497
= 179 17
imp 12499 89
all 12500
imp 12501 89
spec 191 5 1165
spec 6998 1 6999
spec 4631 5 12504
imp 712 4629
imp 131 12506
spec 220 5 1165
spec 12507 1 12508
mp 118 12509 1165
mp 197 12510 1165
mp 196 12505 12511
mp 214 12512 1165
mp 12502 12503 12513
intro 12514
dne 12515
intro 12516
intro 12517
gen 12518
gen 12519
mp 225 12498 12520
intro 12521
mp 202 11418 1165
= 669 122
imp 12524 89
all 12525
imp 12526 89
spec 12525 1 1165
+ 668 5
= 12529 1
= 1 143
refl 145
law 12532
subst 12531 145 17 1165 12533
subst 486 17 145 12534 2583
= 12529 138
+ 51 3632
+ 122 203
+ 137 6
= 1 12539
= 12539 1
+ 122 360
+ 137 5982
= 12543 1
+ 51 123
+ 51 3342
= 12546 360
refl 12545
law 12548
subst 12547 123 3632 12350 12549
+ 137 360
+ 51 138
= 12551 12552
spec 12409 51 12410
spec 12553 1 12554
subst 12544 12545 12537 12550 12555
= 12539 138
refl 12538
law 12558
subst 12557 203 360 6174 12559
subst 12541 12542 12537 12556 12560
subst 12540 12538 12537 12561 12559
+ 51 122
+ 12563 1
+ 51 137
+ 12565 5
= 12566 1
+ 12565 1
= 12568 12552
+ 5982 1
+ 51 8
= 12570 12571
all 12572
spec 23 51 1165
spec 12573 122 12574
spec 12569 1 12575
subst 12567 12545 12537 12550 12576
= 12529 13
= 668 1
spec 3333 51 3334
= 1 10941
= 10941 1
s 1979
s 12186
= 12584 203
refl 12583
law 12586
subst 12585 1979 122 1981 12587
addS 122 0
law 12589
subst 12582 12583 448 12588 12590
refl 10929
law 12592
subst 12581 10929 448 12591 12593
subst 12579 10929 12563 12580 12594
refl 690
law 12596
subst 12578 448 12563 12595 12597
subst 12530 12564 12537 12577 12598
subst 12530 12537 12538 12562 12599
subst 12536 203 5 11100 12600
subst 12530 145 17 12535 12601
mp 4622 12528 12602
intro 12603
mp 12527 1165 12604
intro 12605
gen 12606
mp 206 12523 12607
intro 12608
dne 12609
mp 4625 1165 12610
intro 12611
= 122 123
= 1 1979
refl 2687
law 12615
subst 12614 2687 17 2689 12616
subst 12613 0 1 9613 12617
subst 8689 25 5 1165 12618
mp 37 1165 12619
intro 12620
dne 12621
mp 4625 1165 12622
intro 12623
mp 202 12612 12624
intro 12625
dne 12626
mp 4625 1165 12627
intro 12628
gen 12629
mp 117 1165 12630
intro 12631
dne 12632
intro 12633
intro 12634
gen 12635
gen 12636
mp 221 12522 12637
intro 12638
imp 196 89
= 8 178
imp 12641 89
all 12642
imp 12643 89
imp 12640 12644
all 12645
imp 216 12646
all 12647
imp 112 89
imp 12649 428
all 12650
ind 216
mp 112 1165 9545
intro 12653
dne 12654
intro 12655
gen 12656
mp 12651 12652 12657
= 8 668
imp 12659 89
all 12660
imp 12661 89
spec 185 1 1165
spec 184 17 12663
spec 12145 1 1165
imp 4619 8918
spec 185 17 1165
spec 12666 1 12667
mp 131 12668 1165
subst 6995 203 5 11100 12669
mp 4625 1165 12670
intro 12671
mp 9508 12665 12672
mp 9512 12664 12673
subst 12662 203 5 11100 12674
mp 4520 1165 12675
intro 12676
gen 12677
mp 206 12523 12678
intro 12679
dne 12680
mp 12644 1165 12681
intro 12682
= 8 448
imp 12684 89
all 12685
imp 12686 89
spec 112 6 1165
subst 12687 0 1 9613 12688
mp 12644 1165 12689
intro 12690
mp 202 12683 12691
intro 12692
dne 12693
intro 12694
gen 12695
intro 12696
gen 12697
mp 12648 12658 12698
mp 217 12639 12699
intro 12700
imp 12468 89
= 6 203
imp 12703 89
all 12704
imp 12705 89
imp 12702 12706
imp 208 12707
all 12708
imp 9592 89
= 0 203
imp 12711 89
all 12712
imp 12713 89
imp 12710 12714
ind 208
mp 9592 1165 3035
intro 12717
dne 12718
intro 12719
mp 12715 12716 12720
= 203 203
spec 12704 1 1165
refl 203
law 12724
mp 12722 12723 12725
intro 12726
intro 12727
intro 12728
gen 12729
mp 12709 12721 12730
mp 209 12701 12731
intro 12732
mp 196 12505 1165
spec 120 1 1165
spec 119 5 12735
subst 509 5 1 1165 4262
mp 4567 12736 12737
mp 214 12734 12738
mp 12502 12503 12739
intro 12740
intro 12741
gen 12742
gen 12743
mp 200 12733 12744
intro 12745
nz 1
law 12747
= 12466 6160
+ 1 6
= 12750 6158
= 6 0
imp 12751 12752
+ 1 178
= 12754 13
= 178 5
imp 12755 12756
all 12757
spec 46 203 1165
spec 12758 0 12759
spec 12753 5 12760
= 12481 1
+ 178 5
= 12763 1
= 1 2687
refl 6160
law 12766
subst 12765 6160 5 9985 12767
subst 12764 5 6160 12768 1165
+ 51 13
= 1 12763
+ 12261 5
= 12772 1
+ 51 18
= 12774 360
refl 12571
law 12776
subst 12775 8 13 10548 12777
+ 12261 1
+ 51 25
= 12779 12780
spec 12573 5 12574
spec 12781 1 12782
subst 12773 12571 12770 12778 12783
= 12763 13
refl 7
law 12786
subst 12785 6 5982 10977 12787
subst 12764 12570 12770 12784 12788
subst 12771 7 12770 12789 12787
+ 5 360
+ 17 5982
= 12792 1
+ 17 360
= 12794 12780
spec 6008 51 6009
spec 12795 1 12796
subst 12793 12571 12770 12778 12797
= 12481 25
subst 12799 203 360 6174 12486
subst 12762 12791 12770 12798 12800
subst 12762 12770 7 12790 12801
subst 12762 7 6160 12769 12802
mp 12749 12761 12803
mp 12468 12748 12804
mp 89 1165 12805
intro 12806
gen 12807
mp 189 1165 12808
intro 12809
dne 12810
intro 12811
gen 12812
mp 192 12746 12813
intro 12814
spec 8949 1 1165
+ 448 5
= 12817 203
= 1 145
refl 25
law 12820
subst 12819 25 5 1165 12821
subst 509 5 25 12822 4262
= 12817 1
+ 51 42
s 25
s 145
= 1 12827
= 12827 1
+ 42 51
+ 7991 51
= 12831 1
+ 1 12261
= 12791 12571
spec 34 1 1165
spec 33 51 12835
spec 12834 17 12836
+ 1 10902
+ 5 10929
= 12839 8
spec 8308 51 8309
refl 12838
law 12842
subst 12840 10902 12261 12841 12843
+ 7991 1
= 12845 6006
spec 22 17 12270
spec 12846 51 12847
subst 12832 12838 12833 12844 12848
subst 12832 12833 12825 12837 12849
s 42
= 1 12831
+ 42 0
s 12853
+ 7991 0
s 12855
= 12856 203
add0 42
law 12858
refl 12854
law 12860
subst 12857 12853 42 12859 12861
addS 42 0
law 12863
subst 12832 12854 12851 12862 12864
refl 12830
law 12866
subst 12852 12830 12851 12865 12867
= 12827 203
refl 12826
law 12870
subst 12869 25 42 10149 12871
subst 12829 12851 12830 12868 12872
subst 12829 12830 12825 12850 12873
subst 12828 12826 12825 12874 12871
+ 12563 5
= 12876 1
+ 51 145
= 12878 360
refl 12780
law 12880
subst 12879 25 42 10149 12881
= 12564 12545
spec 12573 17 12574
spec 12883 1 12884
subst 12877 12780 12825 12882 12885
= 12817 13
= 448 1
= 1 10929
= 10929 1
= 12583 203
refl 10966
law 12892
subst 12891 2687 17 2689 12893
addS 17 0
law 12895
subst 12890 10966 178 12894 12896
refl 10902
law 12898
subst 12889 10902 178 12897 12899
subst 12888 10902 12261 12841 12900
refl 179
law 12902
subst 12887 178 12261 12901 12903
subst 12824 12779 12825 12886 12904
subst 12824 12825 12826 12875 12905
subst 12818 25 5 12823 12906
mp 180 12816 12907
intro 12908
mp 8951 1165 12909
intro 12910
gen 12911
mp 117 1165 12912
intro 12913
dne 12914
intro 12915
gen 12916
gen 12917
mp 186 12815 12918
intro 12919
spec 140 1 1165
+ 123 5
= 12922 18
= 3343 123
= 3342 122
imp 12924 12925
+ 2731 1
= 12927 8
= 2731 5
imp 12928 12929
all 12930
spec 40 123 1165
spec 12931 17 12932
spec 12926 5 12933
+ 3342 17
= 12935 1
+ 1 7991
+ 143 5
= 1 12938
= 12938 1
+ 1113 5
= 12941 1
+ 5 3632
spec 6008 1 6009
spec 32 122 12944
+ 17 3342
= 12946 25
refl 6006
law 12948
subst 12947 123 3632 12350 12949
+ 1113 1
+ 17 138
= 12951 12952
spec 6060 122 6061
spec 12953 1 12954
subst 12942 6006 12943 12950 12955
subst 12942 12943 12937 12945 12956
= 12938 13
refl 169
law 12959
subst 12958 145 7991 8060 12960
subst 12940 12845 12937 12957 12961
subst 12939 169 12937 12962 12960
+ 3632 5
+ 12260 17
= 12965 1
+ 1 145
+ 5 143
= 12968 8
refl 12967
law 12970
subst 12969 145 7991 8060 12971
+ 12260 1
= 12973 3321
spec 22 122 12270
spec 12974 5 12975
subst 12966 12967 12937 12972 12976
= 12935 42
refl 12922
law 12979
subst 12978 123 3632 12350 12980
subst 12936 12964 12937 12977 12981
subst 12936 12937 169 12963 12982
subst 12936 169 18 1165 12983
mp 12923 12934 12984
mp 124 12921 12985
intro 12986
mp 142 1165 12987
intro 12988
gen 12989
mp 172 1165 12990
intro 12991
dne 12992
intro 12993
gen 12994
gen 12995
gen 12996
mp 177 12920 12997
intro 12998
+ 785 1
= 13000 156
imp 13001 89
all 13002
imp 13003 89
+ 3465 1
= 13005 785
imp 13006 89
all 13007
imp 13008 89
+ 2211 241
+ 785 13010
= 13011 156
spec 13007 13010 1165
+ 851 64
+ 3465 13014
= 13015 2222
= 1 2025
refl 10583
law 13018
subst 13017 10583 137 1165 13019
subst 7136 137 10583 13020 9076
* 2025 5
+ 851 13022
+ 3465 13023
* 2025 1
= 13024 13025
= 1 3342
refl 123
law 13028
subst 13027 123 17 1165 13029
subst 486 17 123 13030 2583
= 13024 1
+ 2211 4002
+ 2204 13033
+ 64 13034
* 10583 123
* 2025 3342
= 1 13037
= 13037 1
+ 5 256
* 13040 3632
+ 17 778
* 13042 12260
= 13043 1
+ 64 2211
+ 2204 4002
+ 13045 13046
+ 3971 851
+ 2206 4012
+ 13048 13049
= 13050 1
+ 2211 13046
+ 64 13052
+ 851 13049
+ 3971 13054
= 13055 5926
+ 851 3316
+ 2206 12372
= 13057 13058
spec 12378 2204 12379
spec 13059 4002 13060
refl 13053
law 13062
subst 13056 13052 13034 13061 13063
+ 13048 1
= 13065 12373
spec 6255 2211 6256
spec 13066 13046 13067
subst 13051 13053 13035 13064 13068
* 5 3632
* 256 3632
+ 13070 13071
* 17 12260
* 778 12260
+ 13073 13074
= 13075 1
+ 13045 13071
+ 13048 13074
= 13078 13065
= 13074 1
+ 259 785
+ 810 3465
= 13082 1
+ 2204 785
+ 2206 3465
= 13085 3316
refl 13084
law 13087
subst 13086 785 4002 7908 13088
+ 1 3465
= 13082 13090
refl 13081
law 13092
subst 13091 259 2204 2246 13093
subst 13083 13084 13046 13089 13094
* 778 8
+ 810 1079
= 13096 13097
spec 10854 1 10855
spec 13098 122 13099
subst 13080 13081 13046 13095 13100
refl 13077
law 13102
subst 13079 13071 13046 13101 13103
+ 1 13074
= 13075 13105
= 13073 1
+ 59 2211
+ 69 851
+ 1 851
= 13109 13110
= 70 2209
spec 66 5 1165
spec 13112 1 13113
refl 13108
law 13115
subst 13111 59 64 13114 13116
* 122 8
+ 158 281
= 13118 13119
all 13120
spec 74 5 1165
spec 13121 1 13122
spec 72 122 13123
subst 13107 13108 13045 13117 13124
refl 13072
law 13126
subst 13106 13070 13045 13125 13127
subst 13076 13077 13047 13104 13128
* 13042 1
+ 70 1079
= 13130 13131
* 145 1
+ 281 59
= 13133 13134
all 13135
spec 80 5 1165
spec 13136 256 13137
spec 13132 3632 13138
subst 13044 13072 13047 13129 13139
subst 13044 13047 13035 13069 13140
* 13040 123
* 13042 3342
= 13143 13130
refl 13142
law 13145
subst 13144 123 3632 12350 13146
* 1 3342
= 13037 13148
spec 5943 5 5944
refl 13036
law 13151
subst 13149 10583 13040 13150 13152
subst 13039 13142 13041 13147 13153
subst 13039 13041 13035 13141 13154
subst 13038 13036 13035 13155 13152
+ 2204 2211
+ 64 13157
+ 4002 13158
+ 2206 851
+ 3971 13160
+ 4012 13161
= 13162 1
+ 4002 13157
+ 64 13164
+ 4012 13160
+ 3971 13166
= 13167 5926
= 13166 1
+ 4002 2211
+ 2204 13170
+ 4012 851
+ 2206 13172
= 13173 3316
+ 4012 1
+ 1 4012
= 13175 13176
spec 15 4002 1165
spec 13177 2211 13178
refl 13171
law 13180
subst 13174 13170 13033 13179 13181
+ 4012 3316
+ 2206 13175
= 13183 13184
+ 4117 8
+ 4117 1
+ 5 13187
= 13186 13188
all 13189
spec 34 4002 1165
spec 13190 2204 13191
spec 13185 2211 13192
subst 13169 13171 13034 13182 13193
refl 13165
law 13195
subst 13168 13164 13034 13194 13196
+ 4012 5926
+ 3971 13175
= 13198 13199
spec 13190 64 13191
spec 13200 13157 13201
subst 13163 13165 13035 13197 13202
* 10583 1
+ 2211 13204
+ 4002 13205
+ 4012 13023
= 13207 13175
= 13023 1
+ 64 2204
+ 2211 13210
+ 3971 2206
+ 851 13212
= 13213 1
+ 2211 2204
+ 64 13215
+ 851 2206
+ 3971 13217
= 13218 5926
= 12372 13110
spec 15 2211 1165
spec 13220 2204 13221
refl 13216
law 13223
subst 13219 13215 13157 13222 13224
spec 12374 2204 12380
subst 13214 13216 13158 13225 13226
= 13023 12372
= 13022 1
* 13040 1
* 13042 5
= 13231 1
+ 59 259
+ 69 810
= 13234 1
+ 64 259
+ 3971 810
= 13237 5926
refl 13236
law 13239
subst 13238 259 2204 2246 13240
= 13234 3600
refl 13233
law 13243
subst 13242 59 64 13114 13244
subst 13235 13236 13210 13241 13245
spec 13132 1 13138
subst 13232 13233 13210 13246 13247
= 13022 64
refl 13204
law 13250
subst 13249 10583 13040 13150 13251
subst 13229 13230 13210 13248 13252
refl 13205
law 13254
subst 13228 13204 13210 13253 13255
subst 13209 13211 13158 13227 13256
refl 13206
law 13258
subst 13208 13205 13158 13257 13259
+ 1 13023
= 13024 13261
+ 785 13205
refl 13263
law 13264
subst 13262 785 4002 7908 13265
subst 13032 13206 13159 13260 13266
subst 13032 13159 13035 13203 13267
subst 13032 13035 13036 13156 13268
subst 13026 123 17 13031 13269
subst 13016 10583 137 13021 13270
mp 13012 13013 13271
intro 13272
mp 13009 1165 13273
intro 13274
gen 13275
mp 126 1165 13276
intro 13277
dne 13278
mp 13004 1165 13279
intro 13280
gen 13281
mp 141 1165 13282
intro 13283
dne 13284
intro 13285
intro 13286
gen 13287
gen 13288
gen 13289
gen 13290
mp 168 12999 13291
intro 13292
+ 1129 1
= 13294 143
imp 13295 89
all 13296
imp 13297 89
+ 3114 1
= 13299 1129
imp 13300 89
all 13301
imp 13302 89
+ 1129 8
= 13304 143
spec 13301 8 1165
+ 3114 18
= 13307 3632
+ 2025 1
= 13307 13309
= 13307 1
+ 5 3269
+ 1 13312
+ 10583 123
+ 2025 3342
= 1 13315
= 13315 1
+ 13040 3632
+ 13042 12260
= 13319 1
+ 1 3269
+ 5 13321
spec 32 3269 12944
+ 256 3632
+ 5 13324
+ 778 12260
+ 17 13326
= 13327 25
= 13326 1
+ 1 1129
+ 5 3114
= 13331 8
spec 5943 122 5944
refl 13330
law 13334
subst 13332 1129 3269 13333 13335
spec 5956 1 5957
spec 10117 122 13337
subst 13329 13330 13321 13336 13338
refl 13325
law 13340
subst 13328 13324 13321 13339 13341
+ 13042 1
= 13343 5950
spec 6060 256 6061
spec 13344 3632 13345
subst 13320 13325 13322 13342 13346
subst 13320 13322 13313 13323 13347
+ 13040 123
+ 13042 3342
= 13350 13343
refl 13349
law 13352
subst 13351 123 3632 12350 13353
+ 1 3342
= 13315 13355
refl 13314
law 13357
subst 13356 10583 13040 13150 13358
subst 13317 13349 13318 13354 13359
subst 13317 13318 13313 13348 13360
subst 13316 13314 13313 13361 13358
+ 3269 13
+ 3280 10526
= 13364 1
+ 1 13040
+ 122 13366
+ 5 13042
+ 137 13368
= 13369 1
+ 122 13040
+ 1 13371
+ 137 13042
+ 5 13373
= 13374 8
+ 137 25
= 13376 12952
spec 12409 5 12410
spec 13377 256 13378
refl 13372
law 13380
subst 13375 13371 13312 13379 13381
spec 3322 13040 12411
subst 13370 13372 13313 13382 13383
+ 256 13
+ 122 13385
+ 778 10526
+ 137 13387
= 13388 138
= 13387 1
+ 1 10583
+ 5 2025
= 13392 8
refl 13391
law 13394
subst 13393 10583 13040 13150 13395
spec 10117 5 13337
subst 13390 13391 13366 13396 13397
refl 13386
law 13399
subst 13389 13385 13366 13398 13400
+ 3280 1
+ 137 5941
= 13402 13403
= 10584 12406
all 13405
spec 23 122 1165
spec 13406 256 13407
spec 13404 13 13408
subst 13365 13386 13367 13401 13409
subst 13365 13367 13313 13384 13410
+ 3269 8
+ 3280 18
= 13413 13402
refl 13412
law 13415
subst 13414 8 13 10548 13416
+ 1 18
= 13307 13418
refl 13304
law 13420
subst 13419 1129 3269 13333 13421
subst 13311 13412 13363 13417 13422
subst 13311 13363 13313 13411 13423
subst 13311 13313 13314 13362 13424
subst 13310 123 17 13031 13425
subst 13308 10583 137 13021 13426
mp 13305 13306 13427
intro 13428
mp 13303 1165 13429
intro 13430
gen 13431
mp 126 1165 13432
intro 13433
dne 13434
mp 13298 1165 13435
intro 13436
gen 13437
mp 141 1165 13438
intro 13439
dne 13440
intro 13441
intro 13442
gen 13443
gen 13444
gen 13445
gen 13446
mp 155 13293 13447
intro 13448
= 3320 17
spec 8936 8 1165
+ 256 18
= 13452 1
= 13452 13
= 1 2731
refl 3342
law 13456
subst 13455 3342 122 1165 13457
refl 122
law 13459
subst 4925 122 3342 13458 13460
+ 1 12260
+ 2731 5
= 1 13463
= 13463 1
+ 3230 5
= 13466 1
+ 5 3332
spec 32 137 12944
+ 17 10583
= 13470 25
spec 3390 1 3391
refl 3321
law 13473
subst 13471 138 3332 13472 13474
+ 3230 1
+ 17 3388
= 13476 13477
spec 6060 137 6061
spec 13478 1 13479
subst 13467 3321 13468 13475 13480
subst 13467 13468 13462 13469 13481
= 13463 13
spec 3390 5 3391
refl 3343
law 13485
subst 13483 3342 12260 13484 13486
subst 13465 12973 13462 13482 13487
subst 13464 3343 13462 13488 13486
+ 137 13
+ 256 10526
= 13491 1
+ 5 2731
= 13493 8
refl 13355
law 13495
subst 13494 3342 12260 13484 13496
spec 10118 1 10119
spec 12408 5 13498
subst 13492 13355 13462 13497 13499
= 13452 3388
refl 3320
law 13502
subst 13501 8 13 10548 13503
subst 13453 13490 13462 13500 13504
subst 13453 13462 3343 13489 13505
subst 13454 3342 122 13461 13506
subst 13453 123 17 13031 13507
mp 13450 13451 13508
intro 13509
mp 8938 1165 13510
intro 13511
gen 13512
mp 126 1165 13513
intro 13514
dne 13515
mp 10915 1165 13516
intro 13517
gen 13518
mp 126 1165 13519
intro 13520
dne 13521
intro 13522
intro 13523
gen 13524
gen 13525
gen 13526
mp 136 13449 13527
intro 13528
= 6160 1
spec 116 0 1165
= 2687 1
subst 13532 5 1 1165 9985
mp 13530 13531 13533
intro 13534
intro 13535
gen 13536
gen 13537
mp 121 13529 13538
intro 13539
spec 110 1 1165
mp 3 13541 8637
intro 13542
gen 13543
mp 113 13540 13544
intro 13545
= 6158 1
spec 105 0 1165
mp 13547 13548 6164
intro 13549
gen 13550
mp 108 13546 13551
intro 13552
* 1 0
= 13554 0
spec 100 0 1165
mul0 1
law 13557
mp 13555 13556 13558
intro 13559
gen 13560
mp 103 13553 13561
intro 13562
spec 95 1 1165
spec 56 1 1165
mp 56 13564 13565
intro 13566
gen 13567
mp 98 13563 13568
intro 13569
spec 90 51 1165
mp 53 13571 12322
intro 13572
gen 13573
mp 93 13570 13574
intro 13575
* 69 203
* 17 231
= 13577 13578
imp 84 13579
all 13580
* 59 0
* 5 13554
= 13582 13583
ind 84
* 69 0
= 13586 1
= 6674 70
= 1 6677
refl 13554
law 13590
subst 13589 13554 0 13558 13591
refl 6677
law 13593
subst 13588 0 13554 13592 13594
= 1 6674
subst 13596 6677 0 6760 13594
subst 3012 6677 13583 13595 13597
mul0 59
law 13599
subst 13587 0 13583 13598 13600
mp 13584 13585 13601
* 637 6
= 13603 1
+ 82 69
* 637 5
+ 13606 637
= 13607 1
+ 83 69
* 122 69
+ 13610 637
= 13611 1
+ 59 5
* 17 13613
+ 69 17
* 122 13615
= 13616 281
= 1 12234
mulS 5 1
law 13619
refl 231
law 13621
subst 13618 231 13613 13620 13622
refl 13614
law 13624
subst 13617 13613 231 13623 13625
= 1 13616
* 122 471
+ 13610 281
= 13628 13629
spec 5679 59 5680
spec 13630 5 13631
subst 13627 13614 13609 13632 13625
subst 13612 13614 13578 13626 13633
+ 1 637
= 13607 13635
refl 13605
law 13637
subst 13636 82 83 1165 13638
subst 13608 13609 13578 13634 13639
mulS 69 1
law 13641
subst 13604 13605 13578 13640 13642
intro 13643
gen 13644
mp 13581 13602 13645
gen 13646
gen 13647
mp 87 13576 13648
intro 13649
* 1064 5
= 13651 1
* 1 18
* 5 1064
= 13654 1
+ 2209 64
+ 2211 3971
= 13657 1
+ 70 64
+ 158 3971
= 13660 8391
spec 66 1 1165
spec 65 5 13662
refl 13659
law 13664
subst 13661 64 59 13663 13665
= 13657 6344
spec 65 17 13662
refl 13656
law 13669
subst 13667 2209 70 13668 13670
subst 13658 13659 77 13666 13671
* 5 123
+ 2211 59
= 13673 13674
spec 73 17 6079
spec 13675 5 13676
subst 13655 13656 77 13672 13677
* 1064 1
* 1 1064
= 13679 13680
spec 66 18 1165
spec 13681 1 13682
subst 13652 13653 77 13678 13683
gen 13684
gen 13685
gen 13686
mp 81 13650 13687
intro 13688
* 17 12466
+ 69 230
= 13690 13691
imp 72 13692
all 13693
* 5 6158
+ 59 6677
= 13695 13696
ind 72
* 17 6160
= 13699 1
= 69 1
+ 59 0
+ 69 0
= 13703 471
refl 13702
law 13705
subst 13704 0 6677 13597 13706
= 1 13703
add0 59
law 13709
subst 13708 13702 59 13710 13706
subst 13701 13702 13696 13707 13711
= 13699 70
refl 13695
law 13714
subst 13713 6158 1 6164 13715
subst 13700 59 13696 13712 13716
mp 13697 13698 13717
* 122 12481
= 13719 1
* 17 9
* 122 12479
= 13722 1
+ 68 17
* 122 18
+ 13725 122
= 13726 1
+ 71 17
+ 637 158
+ 13729 122
= 13730 1
+ 70 17
+ 69 13732
+ 158 122
+ 637 13734
= 13735 638
mulS 17 1
law 13737
subst 12151 230 13732 13738 12153
refl 13733
law 13740
subst 13736 13732 230 13739 13741
+ 13729 1
+ 637 8391
= 13743 13744
+ 8692 1
+ 695 8
= 13746 13747
all 13748
spec 23 69 1165
spec 13749 70 13750
spec 13745 17 13751
subst 13731 13733 13691 13742 13752
= 13726 3632
refl 13724
law 13755
subst 13754 68 71 1165 13756
subst 13727 13728 13691 13753 13757
mulS 17 8
law 13759
subst 13723 13724 13691 13758 13760
= 13719 281
refl 13690
law 13763
subst 13762 12466 9 12484 13764
subst 13720 13721 13691 13761 13765
intro 13766
gen 13767
mp 13694 13718 13768
gen 13769
gen 13770
mp 75 13689 13771
intro 13772
= 231 6291
imp 65 13774
all 13775
= 13554 48
ind 65
= 6677 1
subst 11548 48 0 11547 11550
subst 13779 0 48 13780 13558
mp 13777 13778 13781
= 12234 1
= 13615 1
= 1 5895
spec 62 1 1165
spec 61 5 13786
subst 13785 6291 6317 13787 6354
= 13615 42
refl 13613
law 13790
subst 13789 59 64 1165 13791
subst 13784 6317 6291 13788 13792
subst 13783 13613 6291 13793 13620
intro 13794
gen 13795
mp 13776 13782 13796
gen 13797
mp 67 13773 13798
intro 13799
* 6 203
+ 231 203
= 13801 13802
imp 61 13803
all 13804
+ 13554 0
= 11234 13806
ind 61
= 11238 1
+ 6677 0
= 1 13810
add0 13554
law 13812
refl 13806
law 13814
subst 13811 13806 13554 13813 13815
subst 3012 13554 13806 13816 13592
subst 13809 0 13806 13817 11242
mp 13807 13808 13818
* 178 6
= 13820 1
+ 8964 178
= 13822 1
+ 60 6
+ 69 5
+ 13825 178
= 13826 1
+ 60 5
s 13828
+ 13825 17
s 13830
= 13831 1
+ 13613 1
s 13833
+ 13615 5
s 13835
= 13836 1
+ 13613 203
+ 13615 6
= 13839 12750
refl 13838
law 13841
subst 13840 13613 231 13623 13842
= 1 13839
addS 13613 1
law 13845
subst 13844 13838 13834 13846 13842
subst 13837 13838 13802 13843 13847
= 13831 203
+ 13825 1
+ 471 5
= 13850 13851
+ 8628 1
+ 638 5
= 13853 13854
all 13855
spec 29 59 1165
spec 13856 1 13857
spec 13852 5 13858
refl 13829
law 13860
subst 13849 13828 13833 13859 13861
subst 13832 13834 13802 13848 13862
addS 60 5
law 13864
subst 13827 13829 13802 13863 13865
= 13822 12754
subst 13867 58 60 1165 11369
subst 13823 13824 13802 13866 13868
mulS 6 1
law 13870
subst 13821 11367 13802 13869 13871
intro 13872
gen 13873
mp 13805 13819 13874
gen 13875
mp 63 13800 13876
intro 13877
* 51 203
= 13879 203
imp 56 13880
all 13881
* 51 0
= 13883 0
ind 56
mul0 51
law 13886
mp 13884 13885 13887
* 51 6
= 13889 1
+ 55 51
+ 6088 51
= 13892 1
+ 55 0
s 13894
+ 6088 0
s 13896
= 13897 1
s 55
s 6088
= 13900 203
refl 13899
law 13902
subst 13901 55 1 1165 13903
= 13897 203
add0 55
law 13906
refl 13895
law 13908
subst 13905 13894 55 13907 13909
subst 13898 13899 203 13904 13910
addS 55 0
law 13912
subst 13893 13895 203 13911 13913
mulS 51 1
law 13915
subst 13890 13891 203 13914 13916
intro 13917
gen 13918
mp 13882 13888 13919
mp 57 13878 13920
intro 13921
= 6675 1
+ 13554 1
+ 6677 5
= 13925 1
= 13925 13
refl 13924
law 13928
subst 13927 13554 0 13558 13929
subst 13926 2 1 8637 13930
mulS 1 0
law 13932
subst 13923 13924 1 13931 13933
gen 13934
mp 54 13922 13935
intro 13936
* 0 203
= 13938 0
imp 49 13939
all 13940
* 0 0
= 13942 0
ind 49
mul0 0
law 13945
mp 13943 13944 13946
* 0 6
= 13948 1
+ 48 0
+ 320 0
= 13951 1
add0 48
law 13953
subst 13952 48 0 1165 13954
mulS 0 1
law 13956
subst 13949 13950 0 13955 13957
intro 13958
gen 13959
mp 13941 13947 13960
mp 50 13937 13961
intro 13962
= 123 25
imp 13964 11775
= 138 8
imp 13966 8707
all 13967
spec 40 17 1165
spec 13968 5 13969
spec 13965 1 13970
= 145 1
= 7991 1
spec 14 5 6153
subst 13973 13 8 13974 1165
subst 13972 42 8 13975 10149
mp 36 13971 13976
intro 13977
gen 13978
gen 13979
gen 13980
mp 47 13963 13981
intro 13982
+ 17 203
= 13984 12466
imp 13985 37
imp 38 13986
all 13987
= 6160 6158
imp 13989 114
ind 38
subst 13532 6158 1 6164 1165
subst 711 6160 1 13992 12768
intro 13993
mp 13990 13991 13994
= 12826 9
inj 25 8
law 13997
+ 122 6
= 13999 1
subst 14000 12466 9 12484 1165
= 1 13999
addS 17 1
law 14003
refl 13984
law 14005
subst 14002 13984 12826 14004 14006
subst 12829 13984 9 14001 14007
mp 13996 13998 14008
mp 36 1165 14009
intro 14010
intro 14011
gen 14012
mp 13988 13995 14013
gen 14014
gen 14015
mp 41 13983 14016
intro 14017
+ 122 18
= 14019 1
+ 1064 5
= 14021 1
+ 10526 1
+ 1115 1
+ 17 123
= 14024 14025
spec 6060 17 6061
spec 14026 1 14027
= 14021 13
spec 8308 5 8309
refl 19
law 14031
subst 14029 18 10526 14030 14032
subst 14022 14023 31 14028 14033
= 1 14021
+ 1064 1
+ 122 25
= 14036 14037
spec 3345 5 3346
spec 14038 1 14039
subst 14035 19 20 14040 14032
subst 14020 19 31 14034 14041
gen 14042
gen 14043
gen 14044
mp 35 14018 14045
intro 14046
+ 17 13
+ 145 17
= 1 14049
spec 3345 1 3346
spec 6059 5 14051
refl 26
law 14053
subst 14050 26 14048 14052 14054
= 14019 123
refl 20
law 14057
subst 14056 8 13 10548 14058
subst 14020 14048 26 14055 14059
subst 14022 20 26 14060 14040
gen 14061
gen 14062
gen 14063
mp 30 14047 14064
intro 14065
+ 18 203
+ 17 12466
= 14067 14068
imp 21 14069
all 14070
+ 8 0
+ 5 6158
= 14072 14073
ind 21
+ 18 0
= 14076 1
= 18 25
= 1 6160
refl 6158
law 14080
subst 14079 6158 1 6164 14081
refl 8
law 14083
subst 14078 1 6158 14082 14084
add0 8
law 14086
subst 14077 8 14073 14085 14087
mp 14074 14075 14088
+ 1064 6
= 14090 1
s 19
s 14021
= 14093 1
s 20
s 14019
= 14096 1
+ 17 9
+ 122 12479
= 14099 123
refl 14098
law 14101
subst 14100 9 12466 12487 14102
= 1 14099
addS 17 8
law 14105
subst 14104 14098 14095 14106 14102
subst 14097 14098 14068 14103 14107
= 14093 203
refl 14092
law 14110
subst 14109 19 20 1165 14111
subst 14094 14095 14068 14108 14112
addS 18 1
law 14114
subst 14091 14092 14068 14113 14115
intro 14116
gen 14117
mp 14071 14089 14118
gen 14119
gen 14120
mp 24 14066 14121
intro 14122
+ 203 5
= 12466 14124
imp 14 14125
all 14126
= 6158 2
ind 14
= 1 6749
refl 2
law 14131
subst 14130 2 1 8637 14132
subst 13530 1 2 14133 6164
mp 14128 14129 14134
s 13
+ 6 17
= 1 14137
spec 11 1 1165
spec 10 5 14139
refl 14124
law 14141
subst 14138 14124 14136 14140 14142
= 12479 203
refl 9
law 14145
subst 14144 8 13 1165 14146
subst 12480 14136 14124 14143 14147
subst 12762 9 14124 14148 12484
intro 14149
gen 14150
mp 14127 14135 14151
gen 14152
mp 16 14123 14153
intro 14154
+ 6 203
s 12466
= 14156 14157
imp 10 14158
all 14159
+ 203 0
= 14161 6159
ind 10
+ 6 0
= 14164 1
subst 12703 1 6158 14082 12725
add0 203
law 14167
subst 14165 203 6159 14166 14168
mp 14162 14163 14169
+ 178 6
= 14171 1
s 7
s 12763
= 14174 1
s 9
s 12479
= 14177 203
refl 14176
law 14179
subst 14178 9 12466 12487 14180
= 14174 203
refl 14173
law 14183
subst 14182 7 9 1165 14184
subst 14175 14176 14157 14181 14185
addS 6 1
law 14187
subst 14172 14173 14157 14186 14188
intro 14189
gen 14190
mp 14160 14170 14191
gen 14192
mp 12 14155 14193
intro 14194
+ 0 203
= 14196 203
imp 3 14197
all 14198
= 6753 0
ind 3
mp 14200 14201 6755
+ 0 6
= 14203 1
s 2
s 6749
= 14206 203
refl 14205
law 14208
subst 14207 2 1 1165 14209
addS 0 1
law 14211
subst 14204 14205 203 14210 14212
intro 14213
gen 14214
mp 14199 14202 14215
mp 4 14195 14216"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + ((n0 * n1) * n3)) = (0 + ((n0 * n1) * n4))) → False)) → False) → False)) → False) → False)) → False)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4)))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + ((n0 * n1) * n3)) = (0 + ((n0 * n1) * n4)))))))))))) :=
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
