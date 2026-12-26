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
  peanis_table% "v n6
v n4
* 1 1
v n3
* 3 3
+ 2 4
= 0 5
v n5
v n2
* 8 8
v n1
* 10 10
+ 9 11
= 7 12
* 1 8
v n0
+ 14 15
* 3 10
= 16 17
* 0 7
* 15 15
* 1 10
* 3 8
+ 21 22
* 23 23
+ 20 24
= 19 25
imp 18 26
imp 13 27
imp 6 28
all 29
all 30
all 31
all 32
all 33
all 34
all 35
+ 17 15
= 37 14
imp 38 26
imp 13 39
imp 6 40
all 41
all 42
all 43
all 44
all 45
all 46
all 47
+ 4 9
= 7 49
+ 11 20
= 1 51
v n7
* 53 0
= 54 51
bot
imp 55 56
all 57
imp 58 56
imp 59 56
all 60
imp 61 56
imp 52 62
imp 50 63
all 64
all 65
all 66
all 67
all 68
all 69
imp 70 56
imp 48 71
imp 72 56
imp 73 56
imp 36 74
imp 75 56"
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
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
= 2 5
bot
imp 73 74
all 75
imp 76 74
all 77
= 8 6
imp 79 74
all 80
imp 81 74
all 82
= 5 1
= 25 5
imp 85 74
all 86
imp 87 74
imp 84 88
all 89
all 90
v n3
+ 92 1
= 93 17
imp 94 74
all 95
imp 96 74
= 93 5
imp 98 74
all 99
imp 100 74
imp 88 101
imp 97 102
all 103
all 104
all 105
s 17
+ 107 1
= 108 6
imp 109 74
all 110
imp 111 74
imp 88 112
all 113
all 114
= 1 0
imp 116 74
s 1
= 5 118
imp 119 74
all 120
imp 121 74
imp 117 122
all 123
imp 88 74
= 8 17
imp 126 74
all 127
imp 128 74
imp 125 129
all 130
all 131
imp 84 74
= 108 5
imp 134 74
all 135
imp 136 74
imp 133 137
imp 88 138
all 139
all 140
* 17 17
* 5 5
+ 142 143
* 1 1
s 39
* 146 54
+ 145 147
= 144 148
imp 85 149
all 150
all 151
all 152
v n6
v n4
* 155 155
* 92 92
+ 156 157
= 154 158
v n5
= 160 144
* 155 17
+ 162 1
* 92 5
= 163 164
* 154 160
* 155 5
* 92 17
+ 167 168
* 169 169
+ 145 170
= 166 171
imp 165 172
imp 161 173
imp 159 174
all 175
all 176
all 177
all 178
all 179
all 180
all 181
+ 164 1
= 183 162
imp 184 172
imp 161 185
imp 159 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193
= 7 17
imp 195 74
all 196
imp 197 74
imp 125 198
all 199
all 200
+ 157 142
= 160 202
+ 143 145
= 155 204
v n7
* 206 154
= 207 204
imp 208 74
all 209
imp 210 74
imp 211 74
all 212
imp 213 74
imp 205 214
imp 203 215
all 216
all 217
all 218
all 219
all 220
all 221
imp 222 74
imp 194 223
imp 224 74
hyp
mp 182 226 226
mp 194 226 226
mp 222 228 226
intro 229
mp 225 227 230
intro 231
intro 232
imp 165 74
all 234
imp 235 74
imp 236 74
imp 184 74
all 238
s 164
+ 240 1
= 241 162
imp 242 74
all 243
imp 244 74
= 183 240
imp 246 74
all 247
imp 248 74
s 162
= 163 250
imp 251 74
all 252
imp 253 74
+ 250 1
= 255 5
imp 256 74
all 257
imp 258 74
= 163 5
imp 260 74
all 261
imp 262 74
imp 259 263
imp 254 264
* 160 92
+ 266 1
= 267 17
imp 268 74
all 269
imp 270 74
= 267 5
imp 272 74
all 273
imp 274 74
imp 88 275
imp 271 276
all 277
s 55
spec 105 55 226
spec 278 279 280
spec 265 164 281
spec 82 55 226
mp 249 282 283
imp 275 74
= 7 266
imp 286 74
all 287
imp 288 74
imp 285 289
spec 200 164 226
spec 290 55 291
mp 237 292 226
mp 245 284 293
v n8
* 295 206
= 296 204
imp 297 74
all 298
imp 299 74
imp 300 74
all 301
imp 302 74
spec 301 1 226
spec 209 169 226
* 160 160
+ 306 156
= 206 307
= 154 202
= 163 266
* 160 17
* 155 92
+ 311 312
* 313 313
+ 145 314
= 207 315
imp 310 316
imp 309 317
imp 308 318
* 154 154
+ 320 306
= 295 321
+ 156 143
= 206 323
* 160 5
+ 325 1
* 154 155
= 326 327
* 154 5
* 160 155
+ 329 330
* 331 331
+ 145 332
= 296 333
imp 328 334
imp 324 335
imp 322 336
all 337
v n9
* 206 206
+ 340 320
= 339 341
= 295 144
+ 329 1
* 206 17
= 344 345
* 339 295
* 206 5
* 154 17
+ 348 349
* 350 350
+ 145 351
= 347 352
imp 346 353
imp 343 354
imp 342 355
all 356
all 357
v n10
* 295 295
+ 360 157
= 359 361
= 339 144
* 295 17
= 183 364
* 359 339
* 295 5
+ 367 168
* 368 368
+ 145 369
= 366 370
imp 365 371
imp 363 372
imp 362 373
all 374
all 375
all 376
v n11
= 378 158
= 359 144
* 378 359
= 381 171
imp 184 382
imp 380 383
imp 379 384
all 385
all 386
all 387
all 388
v n12
= 390 158
* 390 160
= 392 171
imp 184 393
imp 161 394
imp 391 395
all 396
all 397
all 398
all 399
all 400
spec 193 154 226
spec 401 160 402
spec 389 155 403
spec 377 92 404
spec 358 17 405
spec 338 5 406
spec 319 1 407
mp 159 408 226
mp 161 409 226
mp 184 410 226
mp 172 305 411
intro 412
mp 211 304 413
intro 414
mp 303 226 415
intro 416
gen 417
mp 239 294 418
intro 419
dne 420
mp 214 226 421
intro 422
= 267 162
imp 424 316
imp 309 425
imp 308 426
+ 327 1
= 428 325
imp 429 334
imp 324 430
imp 322 431
all 432
+ 345 1
= 434 329
imp 435 353
imp 343 436
imp 342 437
all 438
all 439
+ 364 1
= 441 164
imp 442 371
imp 363 443
imp 362 444
all 445
all 446
all 447
imp 165 382
imp 380 449
imp 379 450
all 451
all 452
all 453
all 454
imp 165 393
imp 161 456
imp 391 457
all 458
all 459
all 460
all 461
all 462
spec 181 154 226
spec 463 160 464
spec 455 155 465
spec 448 92 466
spec 440 17 467
spec 433 5 468
spec 427 1 469
mp 159 470 226
mp 161 471 226
mp 165 472 226
mp 172 305 473
intro 474
mp 211 304 475
intro 476
mp 303 226 477
intro 478
gen 479
mp 235 226 480
intro 481
dne 482
mp 214 226 483
intro 484
mp 237 423 485
intro 486
dne 487
intro 488
intro 489
gen 490
gen 491
gen 492
gen 493
gen 494
gen 495
mp 222 233 496
intro 497
= 1 5
imp 499 74
spec 140 1 226
spec 139 5 501
imp 101 74
= 8 92
imp 504 74
all 505
imp 506 74
imp 503 507
spec 131 5 226
spec 508 1 509
mp 125 510 226
mp 129 502 511
= 17 1
imp 513 101
spec 90 5 226
spec 514 1 515
refl 1
law 517
subst 499 1 5 226 518
mp 84 516 519
mp 88 226 520
intro 521
mp 500 512 522
intro 523
gen 524
gen 525
mp 201 498 526
intro 527
= 207 1
* 158 144
* 307 202
= 531 1
* 164 164
* 162 162
+ 533 534
* 167 167
* 168 168
+ 536 537
+ 535 538
* 266 266
+ 534 540
* 311 311
* 312 312
+ 542 543
+ 541 544
= 545 1
* 164 162
* 146 547
+ 145 548
+ 549 538
* 162 266
* 146 551
+ 143 552
+ 553 544
= 554 1
* 5 156
* 5 556
* 92 155
* 17 558
* 5 559
* 17 157
* 17 561
+ 560 562
+ 560 563
+ 557 564
+ 145 565
+ 143 314
= 1 567
+ 143 1
= 567 569
= 314 1
* 5 155
* 17 92
+ 572 573
* 574 574
* 17 160
+ 576 558
* 577 577
= 578 1
+ 557 560
+ 580 563
* 17 306
* 17 582
* 155 160
* 92 584
* 17 585
+ 583 586
+ 587 1
+ 586 1
+ 583 589
= 588 590
* 92 320
* 92 592
+ 593 5
+ 594 1
+ 593 8
= 595 596
all 597
spec 23 557 226
spec 598 560 599
spec 591 563 600
* 572 574
* 573 574
+ 602 603
* 576 577
* 558 577
+ 605 606
= 607 1
+ 580 603
+ 587 606
= 610 588
= 606 1
* 573 572
* 573 573
+ 613 614
* 558 576
* 558 558
+ 616 617
= 618 1
+ 560 614
+ 586 617
= 621 589
= 617 1
* 92 573
* 17 624
* 155 558
* 92 626
* 92 1
= 627 628
= 626 1
* 573 92
* 558 1
* 155 1
* 92 633
= 632 634
* 167 1
* 155 44
= 636 637
all 638
spec 71 17 226
spec 639 92 640
spec 635 92 641
* 168 92
* 312 155
* 1 155
= 644 645
= 633 645
spec 51 92 226
spec 647 17 648
refl 643
law 650
subst 646 168 573 649 651
= 1 644
* 312 1
* 155 628
= 654 655
* 325 1
* 160 44
= 657 658
all 659
spec 71 92 226
spec 660 17 661
spec 656 92 662
subst 653 643 624 663 651
subst 630 643 631 652 664
subst 630 631 561 642 665
refl 625
law 667
subst 629 624 561 666 668
spec 635 573 641
subst 623 625 562 669 670
refl 620
law 672
subst 622 614 562 671 673
+ 1 617
= 618 675
= 616 1
* 5 558
* 17 678
* 17 584
* 92 680
= 681 1
* 5 17
* 683 558
* 573 1
* 17 628
= 685 686
* 164 1
* 92 44
= 688 689
all 690
spec 71 5 226
spec 691 17 692
spec 687 558 693
* 54 558
* 168 584
* 1 584
= 696 697
* 1 92
= 628 699
spec 51 17 226
spec 700 5 701
refl 695
law 703
subst 698 54 683 702 704
= 1 696
* 168 1
* 92 55
= 707 708
spec 639 5 640
spec 709 558 710
subst 706 695 679 711 704
subst 682 695 684 705 712
subst 682 684 560 694 713
* 92 572
* 17 715
* 155 576
* 92 717
= 718 628
= 717 1
* 5 92
* 721 155
* 17 155
* 723 1
* 17 633
= 724 725
spec 691 92 692
spec 726 155 727
* 164 155
* 162 160
* 1 160
= 730 731
spec 647 5 648
refl 729
law 734
subst 732 164 721 733 735
= 1 730
* 162 1
* 155 55
= 738 739
spec 660 5 661
spec 740 155 741
subst 737 729 715 742 735
subst 720 729 722 736 743
subst 720 722 678 728 744
refl 716
law 746
subst 719 715 678 745 747
spec 635 572 641
subst 677 716 679 748 749
subst 677 679 560 714 750
refl 615
law 752
subst 676 613 560 751 753
subst 619 620 563 674 754
+ 576 1
* 558 756
+ 616 632
= 757 758
* 584 8
* 584 5
* 584 1
+ 761 762
= 760 763
all 764
spec 59 573 226
spec 765 572 766
spec 759 573 767
subst 612 615 563 755 768
refl 609
law 770
subst 611 603 563 769 771
+ 1 606
= 607 773
= 605 1
* 572 572
* 572 573
+ 776 777
* 576 576
* 576 558
+ 779 780
= 781 1
+ 557 777
+ 583 780
+ 583 1
= 784 785
= 780 1
* 155 573
* 5 788
* 160 558
* 17 790
= 791 55
= 790 1
* 17 312
* 92 330
= 795 628
* 160 1
= 797 731
spec 51 155 226
spec 798 92 799
refl 794
law 801
subst 796 312 558 800 802
* 723 92
* 92 160
* 805 1
* 92 797
= 806 807
spec 639 155 640
spec 808 92 809
* 162 92
* 266 155
= 812 645
spec 798 17 799
refl 811
law 815
subst 813 162 723 814 816
= 1 812
* 266 1
* 160 628
= 819 820
* 329 1
* 154 44
= 822 823
all 824
spec 71 155 226
spec 825 17 826
spec 821 92 827
subst 818 811 788 828 816
subst 793 811 804 817 829
subst 793 804 794 810 830
subst 793 794 559 803 831
refl 789
law 833
subst 792 788 559 832 834
* 576 1
* 17 797
= 836 837
spec 691 155 692
spec 838 573 839
subst 787 789 560 835 840
refl 783
law 842
subst 786 777 560 841 843
+ 1 780
= 781 845
= 779 1
* 155 572
* 5 848
* 160 576
* 17 850
= 851 55
= 850 1
* 572 155
spec 838 155 839
* 167 155
* 311 160
= 857 731
spec 798 5 799
refl 856
law 860
subst 858 167 572 859 861
= 1 857
* 311 1
* 160 55
= 864 865
spec 825 5 826
spec 866 155 867
subst 863 856 848 868 861
subst 853 856 854 862 869
subst 853 854 556 855 870
refl 849
law 872
subst 852 848 556 871 873
spec 838 572 839
subst 847 849 557 874 875
refl 778
law 877
subst 846 776 557 876 878
subst 782 783 580 844 879
* 576 756
+ 779 836
= 881 882
* 92 154
* 884 8
* 884 5
* 884 1
+ 886 887
= 885 888
all 889
spec 59 572 226
spec 890 572 891
spec 883 573 892
subst 775 778 580 880 893
refl 604
law 895
subst 774 602 580 894 896
subst 608 609 581 772 897
* 577 1
+ 836 632
= 899 900
+ 884 5
* 902 1
+ 887 44
= 903 904
all 905
spec 65 572 226
spec 906 573 907
spec 901 574 908
subst 579 604 581 898 909
subst 579 581 565 601 910
* 574 169
* 577 313
= 913 899
= 313 1
+ 572 168
+ 576 312
= 917 756
refl 916
law 919
subst 918 168 573 649 920
+ 1 312
= 313 922
refl 169
law 924
subst 923 167 572 859 925
subst 915 916 574 921 926
refl 912
law 928
subst 914 169 574 927 929
* 1 313
= 314 931
refl 170
law 933
subst 932 169 574 927 934
subst 571 912 575 930 935
subst 571 575 565 911 936
refl 171
law 938
subst 570 170 565 937 939
subst 568 171 566 940 939
+ 560 560
+ 145 942
+ 557 562
+ 943 944
+ 586 586
+ 143 946
* 92 156
* 92 948
+ 583 949
+ 947 950
= 951 1
+ 942 944
+ 145 953
+ 946 950
+ 143 955
= 956 569
= 955 1
+ 557 563
+ 560 959
+ 586 785
= 961 590
* 160 154
* 155 963
* 92 964
+ 965 8
+ 965 1
+ 5 967
= 966 968
all 969
spec 34 560 226
spec 970 557 971
spec 962 563 972
+ 560 944
+ 560 974
+ 586 950
+ 586 976
= 977 589
spec 962 562 972
refl 975
law 980
subst 978 974 959 979 981
+ 946 1
+ 586 589
= 983 984
+ 965 5
+ 986 1
= 987 966
all 988
spec 23 560 226
spec 989 560 990
spec 985 944 991
subst 958 975 960 982 992
subst 958 960 565 973 993
refl 954
law 995
subst 957 953 565 994 996
+ 947 1
+ 143 983
= 998 999
+ 142 5
+ 1001 1
+ 142 8
= 1002 1003
all 1004
spec 23 145 226
spec 1005 942 1006
spec 1000 944 1007
subst 952 954 566 997 1008
+ 943 538
+ 947 544
= 1011 998
= 544 1
+ 557 537
+ 583 543
= 1015 785
= 543 1
* 573 168
* 558 312
= 1019 632
refl 1018
law 1021
subst 1020 168 573 649 1022
* 1 312
= 543 1024
refl 537
law 1026
subst 1025 168 573 649 1027
subst 1017 1018 614 1023 1028
subst 1017 614 562 671 1029
refl 1014
law 1031
subst 1016 537 562 1030 1032
+ 1 543
= 544 1034
= 542 1
* 572 167
* 576 311
= 1038 836
refl 1037
law 1040
subst 1039 167 572 859 1041
* 1 311
= 542 1043
refl 536
law 1045
subst 1044 167 572 859 1046
subst 1036 1037 776 1042 1047
subst 1036 776 557 876 1048
refl 538
law 1050
subst 1035 536 557 1049 1051
subst 1013 1014 944 1033 1052
refl 1010
law 1054
subst 1012 538 944 1053 1055
+ 1 544
= 554 1057
= 553 569
= 552 1
+ 39 39
* 1061 560
* 1061 586
= 1063 1
* 39 560
+ 1065 1065
* 39 586
+ 1067 1067
= 1068 1
+ 560 1065
+ 586 1067
= 1071 589
spec 41 560 226
refl 1070
law 1074
subst 1072 1065 560 1073 1075
+ 1 1067
= 1068 1077
refl 1066
law 1079
subst 1078 1065 560 1073 1080
subst 1069 1070 942 1076 1081
* 1061 1
+ 40 40
= 1083 1084
+ 39 5
* 1086 1
+ 40 44
= 1087 1088
all 1089
spec 65 39 226
spec 1090 39 1091
spec 1085 560 1092
subst 1064 1066 942 1082 1093
* 1061 547
* 1061 551
= 1096 1083
= 551 1
* 721 723
* 723 805
= 1100 1
* 92 723
* 5 1102
* 155 805
* 17 1104
= 1105 55
= 1104 1
* 573 155
spec 635 155 641
* 168 155
* 312 160
= 1111 731
refl 1110
law 1113
subst 1112 168 573 649 1114
= 1 1111
spec 656 155 662
subst 1116 1110 1102 1117 1114
subst 1107 1110 1108 1115 1118
subst 1107 1108 559 1109 1119
refl 1103
law 1121
subst 1106 1102 559 1120 1122
spec 726 723 727
subst 1101 1103 560 1123 1124
* 721 162
* 723 266
= 1127 724
refl 1126
law 1129
subst 1128 162 723 814 1130
* 1 266
= 551 1132
refl 547
law 1134
subst 1133 164 721 733 1135
subst 1098 1126 1099 1131 1136
subst 1098 1099 560 1125 1137
refl 1095
law 1139
subst 1097 547 560 1138 1140
* 1 551
= 552 1142
= 1 1061
= 1061 1
+ 39 0
s 1146
= 1147 118
add0 39
law 1149
refl 1147
law 1151
subst 1148 1146 39 1150 1152
addS 39 0
law 1154
subst 1145 1147 146 1153 1155
refl 1061
law 1157
subst 1144 1061 146 1156 1158
refl 548
law 1160
subst 1143 146 1061 1159 1161
subst 1060 1095 1062 1141 1162
subst 1060 1062 942 1094 1163
refl 549
law 1165
subst 1059 548 942 1164 1166
refl 550
law 1168
subst 1058 549 943 1167 1169
subst 555 1010 945 1056 1170
subst 555 945 566 1009 1171
subst 555 566 171 941 1172
= 1057 554
= 1 541
+ 145 552
= 541 1176
imp 310 1177
+ 540 143
* 266 5
* 146 1180
+ 145 1181
= 1179 1182
imp 272 1183
all 1184
spec 152 164 226
spec 1185 162 1186
spec 1178 1 1187
mp 184 1188 226
refl 535
law 1190
subst 1175 535 549 1189 1191
subst 1174 549 535 1192 1169
subst 546 550 171 1173 1193
* 5 157
* 5 1195
* 17 156
* 17 1197
+ 562 1198
+ 557 1199
+ 1196 1200
= 1 545
+ 1196 1198
+ 1203 944
* 92 306
* 92 1205
+ 1198 1206
+ 1207 950
= 1208 1
+ 1198 944
+ 1196 1210
+ 1206 950
+ 1198 1212
+ 1198 1
= 1213 1214
= 1212 1
+ 1198 562
+ 557 1217
+ 1206 949
+ 583 1219
= 1220 785
+ 1206 1
+ 1 1206
= 1222 1223
spec 15 1198 226
spec 1224 562 1225
refl 1218
law 1227
subst 1221 1217 1199 1226 1228
+ 1206 785
+ 583 1222
= 1230 1231
* 155 320
* 155 1233
+ 1234 8
+ 1234 1
+ 5 1236
= 1235 1237
all 1238
spec 34 1198 226
spec 1239 557 1240
spec 1232 562 1241
subst 1216 1218 1200 1229 1242
refl 1211
law 1244
subst 1215 1210 1200 1243 1245
+ 1207 1
+ 1198 1222
= 1247 1248
+ 1206 5
+ 1250 1
+ 1206 8
= 1251 1252
all 1253
spec 23 1196 226
spec 1254 1198 1255
spec 1249 944 1256
subst 1209 1211 1201 1246 1257
+ 1203 538
+ 1207 544
= 1260 1247
refl 1259
law 1262
subst 1261 538 944 1053 1263
= 545 1057
= 541 1
+ 1196 534
+ 1198 540
= 1268 1214
= 540 1
* 723 723
* 805 805
= 1272 1
* 155 723
* 17 1274
* 160 805
* 92 1276
= 1277 628
= 1276 1
* 723 155
spec 808 155 809
* 162 155
* 266 160
= 1283 731
refl 1282
law 1285
subst 1284 162 723 814 1286
= 1 1283
spec 821 155 827
subst 1288 1282 1274 1289 1286
subst 1279 1282 1280 1287 1290
subst 1279 1280 1197 1281 1291
refl 1275
law 1293
subst 1278 1274 1197 1292 1294
spec 808 723 809
subst 1273 1275 1198 1295 1296
* 723 162
* 805 266
= 1299 806
refl 1298
law 1301
subst 1300 162 723 814 1302
= 540 1132
refl 534
law 1305
subst 1304 162 723 814 1306
subst 1270 1298 1271 1303 1307
subst 1270 1271 1198 1297 1308
refl 1267
law 1310
subst 1269 534 1198 1309 1311
+ 1 540
= 541 1313
= 534 1
* 721 721
= 1271 1
* 92 721
* 5 1318
= 1275 55
= 1274 1
* 721 92
spec 726 92 727
* 164 92
= 1282 645
refl 1324
law 1326
subst 1325 164 721 733 1327
= 1 1282
spec 740 92 741
subst 1329 1324 1318 1330 1327
subst 1321 1324 1322 1328 1331
subst 1321 1322 1195 1323 1332
refl 1319
law 1334
subst 1320 1318 1195 1333 1335
spec 726 721 727
subst 1317 1319 1196 1336 1337
* 721 164
= 1298 724
refl 1339
law 1341
subst 1340 164 721 733 1342
* 1 162
= 534 1344
refl 533
law 1346
subst 1345 164 721 733 1347
subst 1315 1339 1316 1343 1348
subst 1315 1316 1196 1338 1349
subst 1314 533 1196 1350 1191
subst 1266 1267 1203 1312 1351
refl 539
law 1353
subst 1265 535 1203 1352 1354
subst 546 1259 1204 1264 1355
subst 546 1204 1201 1258 1356
subst 1202 539 1201 1357 1354
+ 157 156
+ 143 142
* 1359 1360
+ 156 306
+ 142 157
* 1362 1363
= 1364 1
+ 1196 562
+ 557 1198
+ 1366 1367
+ 1198 949
+ 583 1206
+ 1369 1370
= 1371 1
+ 562 1367
+ 1196 1373
+ 949 1370
+ 1198 1375
= 1376 1214
+ 949 785
+ 949 1
+ 583 1379
= 1378 1380
* 155 306
* 155 1382
+ 1383 8
+ 1383 1
+ 5 1385
= 1384 1386
all 1387
spec 34 562 226
spec 1388 557 1389
spec 1381 1198 1390
refl 1374
law 1392
subst 1377 1373 1200 1391 1393
+ 1369 1
+ 1198 1379
= 1395 1396
spec 1254 562 1255
spec 1397 1367 1398
subst 1372 1374 1201 1394 1399
* 157 1360
* 156 1360
+ 1401 1402
* 156 1363
* 306 1363
+ 1404 1405
= 1406 1
+ 1366 1402
+ 1369 1405
= 1409 1395
= 1405 1
* 156 143
* 156 142
+ 1412 1413
* 306 142
* 306 157
+ 1415 1416
= 1417 1
+ 557 1413
+ 583 1416
= 1420 785
= 1416 1
* 17 723
* 155 1423
* 92 805
* 160 1425
= 1426 1
* 162 723
* 266 805
* 1 805
= 1429 1430
refl 1428
law 1432
subst 1431 162 723 814 1433
= 1 1429
spec 821 723 827
subst 1435 1428 1424 1436 1433
subst 1427 1428 1271 1434 1437
subst 1427 1271 1275 1296 1438
subst 1427 1275 1198 1295 1439
* 155 142
* 155 1441
* 160 157
* 160 1443
= 1444 797
= 1443 1
* 17 162
* 92 266
= 1448 628
refl 1447
law 1450
subst 1449 162 723 814 1451
* 723 17
spec 808 17 809
* 162 17
* 266 92
= 1456 699
refl 1455
law 1458
subst 1457 162 723 814 1459
= 1 1456
spec 821 17 827
subst 1461 1455 1441 1462 1459
subst 1446 1455 1453 1460 1463
subst 1446 1453 1447 1454 1464
subst 1446 1447 1423 1452 1465
refl 1442
law 1467
subst 1445 1441 1423 1466 1468
* 306 1
* 160 797
= 1470 1471
spec 825 155 826
spec 1472 142 1473
subst 1422 1442 1424 1469 1474
subst 1422 1424 1198 1440 1475
refl 1419
law 1477
subst 1421 1413 1198 1476 1478
+ 1 1416
= 1417 1480
= 1415 1
* 5 572
* 155 1483
* 17 576
* 160 1485
= 1486 1
* 167 572
* 311 576
* 1 576
= 1489 1490
refl 1488
law 1492
subst 1491 167 572 859 1493
= 1 1489
spec 866 572 867
subst 1495 1488 1484 1496 1493
subst 1487 1488 776 1494 1497
subst 1487 776 849 875 1498
subst 1487 849 557 874 1499
* 155 143
* 155 1501
* 160 142
* 160 1503
= 1504 797
= 1503 1
* 5 167
* 17 311
= 1508 55
refl 1507
law 1510
subst 1509 167 572 859 1511
* 572 5
spec 838 5 839
* 167 5
* 311 17
* 1 17
= 1516 1517
refl 1515
law 1519
subst 1518 167 572 859 1520
= 1 1516
spec 866 5 867
subst 1522 1515 1501 1523 1520
subst 1506 1515 1513 1521 1524
subst 1506 1513 1507 1514 1525
subst 1506 1507 1483 1512 1526
refl 1502
law 1528
subst 1505 1501 1483 1527 1529
spec 1472 143 1473
subst 1482 1502 1484 1530 1531
subst 1482 1484 557 1500 1532
refl 1414
law 1534
subst 1481 1412 557 1533 1535
subst 1418 1419 1367 1479 1536
+ 142 1
* 306 1538
+ 1415 1470
= 1539 1540
* 320 8
* 320 5
* 320 1
+ 1543 1544
= 1542 1545
all 1546
spec 59 156 226
spec 1547 143 1548
spec 1541 142 1549
subst 1411 1414 1367 1537 1550
refl 1408
law 1552
subst 1410 1402 1367 1551 1553
+ 1 1405
= 1406 1555
= 1404 1
* 157 143
* 157 142
+ 1558 1559
* 156 157
+ 1413 1561
= 1562 1
+ 1196 1559
+ 1198 1561
= 1565 1214
= 1561 1
* 17 573
* 92 1568
* 92 558
* 155 1570
= 1571 1
* 168 573
* 312 558
* 1 558
= 1574 1575
refl 1573
law 1577
subst 1576 168 573 649 1578
= 1 1574
spec 656 573 662
subst 1580 1573 1569 1581 1578
subst 1572 1573 614 1579 1582
subst 1572 614 625 670 1583
subst 1572 625 562 669 1584
* 92 142
* 92 1586
* 155 157
* 155 1588
= 1589 633
= 1588 1
* 17 168
* 92 312
= 1593 628
refl 1592
law 1595
subst 1594 168 573 649 1596
* 573 17
spec 635 17 641
* 168 17
* 312 92
= 1601 699
refl 1600
law 1603
subst 1602 168 573 649 1604
= 1 1601
spec 656 17 662
subst 1606 1600 1586 1607 1604
subst 1591 1600 1598 1605 1608
subst 1591 1598 1592 1599 1609
subst 1591 1592 1568 1597 1610
refl 1587
law 1612
subst 1590 1586 1568 1611 1613
* 156 1
* 155 633
= 1615 1616
spec 660 92 661
spec 1617 142 1618
subst 1567 1587 1569 1614 1619
subst 1567 1569 562 1585 1620
refl 1564
law 1622
subst 1566 1559 562 1621 1623
+ 1 1561
= 1562 1625
= 1413 1
* 5 721
* 92 1628
= 1424 1
* 164 721
* 1 723
= 1428 1632
refl 1631
law 1634
subst 1633 164 721 733 1635
= 1 1428
spec 740 721 741
subst 1637 1631 1629 1638 1635
subst 1630 1631 1316 1636 1639
subst 1630 1316 1319 1337 1640
subst 1630 1319 1196 1336 1641
* 92 143
* 92 1643
= 1442 633
= 1441 1
* 5 164
= 1447 55
refl 1647
law 1649
subst 1648 164 721 733 1650
* 721 5
spec 726 5 727
* 164 5
= 1455 1517
refl 1654
law 1656
subst 1655 164 721 733 1657
= 1 1455
spec 740 5 741
subst 1659 1654 1643 1660 1657
subst 1646 1654 1652 1658 1661
subst 1646 1652 1647 1653 1662
subst 1646 1647 1628 1651 1663
refl 1644
law 1665
subst 1645 1643 1628 1664 1666
spec 1617 143 1618
subst 1627 1644 1629 1667 1668
subst 1627 1629 1196 1642 1669
refl 1560
law 1671
subst 1626 1558 1196 1670 1672
subst 1563 1564 1366 1624 1673
* 156 1538
+ 1413 1615
= 1675 1676
* 306 8
* 306 5
+ 1679 1470
= 1678 1680
all 1681
spec 59 157 226
spec 1682 143 1683
spec 1677 142 1684
subst 1557 1560 1366 1674 1685
refl 1403
law 1687
subst 1556 1401 1366 1686 1688
subst 1407 1408 1368 1554 1689
* 1362 1
+ 1615 1470
= 1691 1692
+ 306 5
* 1694 1
+ 1470 44
= 1695 1696
all 1697
spec 65 157 226
spec 1698 156 1699
spec 1693 1360 1700
subst 1365 1403 1368 1690 1701
subst 1365 1368 1201 1400 1702
* 1359 144
* 1362 202
= 1705 1691
+ 157 1
+ 1 157
= 1707 1708
spec 15 142 226
spec 1709 143 1710
refl 1704
law 1712
subst 1706 144 1360 1711 1713
* 1 202
= 531 1715
+ 306 1
+ 1 306
= 1717 1718
spec 15 156 226
spec 1719 157 1720
refl 530
law 1722
subst 1716 158 1359 1721 1723
subst 532 1704 1361 1714 1724
subst 532 1361 1201 1703 1725
subst 532 1201 539 1358 1726
subst 532 539 171 1194 1727
* 1 154
= 1729 531
= 1 206
refl 154
law 1732
subst 1731 154 158 226 1733
* 307 1
= 1735 531
= 1 154
refl 160
law 1738
subst 1737 160 144 226 1739
subst 1736 144 160 1740 1723
subst 1730 158 154 1734 1741
subst 529 530 171 1728 1742
intro 1743
intro 1744
intro 1745
gen 1746
gen 1747
gen 1748
gen 1749
gen 1750
gen 1751
gen 1752
mp 194 528 1753
intro 1754
+ 534 533
+ 1756 538
+ 540 534
+ 1758 544
= 1759 1
* 162 164
* 146 1761
+ 145 1762
+ 1763 538
* 266 162
* 146 1765
+ 143 1766
+ 1767 544
= 1768 1
= 1768 1057
= 1767 569
= 1766 1
* 1061 1761
* 1061 1765
= 1774 1083
= 1765 1
* 723 721
* 805 723
= 1778 1
* 155 721
* 17 1780
* 160 723
* 92 1782
= 1783 628
= 1782 1
* 5 312
* 17 330
= 1787 55
refl 1786
law 1789
subst 1788 312 558 800 1790
* 572 92
spec 838 92 839
* 167 92
* 311 155
= 1795 645
refl 1794
law 1797
subst 1796 167 572 859 1798
= 1 1795
spec 866 92 867
subst 1800 1794 1780 1801 1798
subst 1785 1794 1792 1799 1802
subst 1785 1792 1786 1793 1803
subst 1785 1786 678 1791 1804
refl 1781
law 1806
subst 1784 1780 678 1805 1807
spec 808 721 809
subst 1779 1781 679 1808 1809
subst 1779 679 560 714 1810
* 723 164
* 805 162
= 1813 806
refl 1812
law 1815
subst 1814 164 721 733 1816
= 1765 1344
refl 1761
law 1819
subst 1818 162 723 814 1820
subst 1776 1812 1777 1817 1821
subst 1776 1777 560 1811 1822
refl 1773
law 1824
subst 1775 1761 560 1823 1825
* 1 1765
= 1766 1827
refl 1762
law 1829
subst 1828 146 1061 1159 1830
subst 1772 1773 1062 1826 1831
subst 1772 1062 942 1094 1832
refl 1763
law 1834
subst 1771 1762 942 1833 1835
refl 1764
law 1837
subst 1770 1763 943 1836 1838
subst 1769 1010 945 1056 1839
subst 1769 945 566 1009 1840
subst 1769 566 171 941 1841
= 1057 1768
= 1 1758
+ 145 1766
= 1758 1845
imp 424 1846
= 428 5
* 327 327
+ 1849 143
* 327 5
* 146 1851
+ 145 1852
= 1850 1853
imp 1848 1854
all 1855
spec 152 162 226
spec 1856 164 1857
spec 1847 1 1858
mp 165 1859 226
refl 1756
law 1861
subst 1844 1756 1763 1860 1862
subst 1843 1763 1756 1863 1838
subst 1760 1764 171 1842 1864
= 1 1759
= 1759 1057
= 1758 1
+ 1198 1196
spec 1224 1196 1225
+ 1198 533
+ 1206 534
= 1872 1222
refl 1871
law 1874
subst 1873 533 1196 1350 1875
+ 1 534
= 1758 1877
subst 1878 534 1198 1309 1862
subst 1868 1871 1869 1876 1879
subst 1868 1869 1203 1870 1880
refl 1757
law 1882
subst 1867 1756 1203 1881 1883
subst 1760 1259 1204 1264 1884
subst 1760 1204 1201 1258 1885
subst 1866 1757 1201 1886 1883
subst 532 1201 1757 1887 1726
subst 532 1757 171 1865 1888
subst 529 530 171 1889 1742
intro 1890
intro 1891
intro 1892
gen 1893
gen 1894
gen 1895
gen 1896
gen 1897
gen 1898
gen 1899
mp 182 1755 1900
intro 1901
= 202 1
* 25 25
+ 142 1904
+ 92 5
* 1906 1906
+ 157 1907
= 1908 1
* 17 25
* 146 1910
+ 145 1911
* 146 628
+ 143 1913
* 146 168
+ 143 1915
= 1914 1916
= 1 1906
refl 25
law 1919
subst 1918 25 5 226 1920
refl 148
law 1922
subst 1917 5 25 1921 1923
+ 142 142
+ 1517 1925
+ 1517 1926
+ 145 1927
* 92 1906
* 146 1929
+ 143 1930
= 1 1931
= 1931 569
= 1930 1
+ 1517 142
* 1061 1935
+ 721 157
* 1061 1937
= 1938 1
+ 1935 1935
+ 1937 1937
= 1941 1
+ 142 1935
+ 1517 1943
+ 157 1937
+ 721 1945
+ 721 1
= 1946 1947
+ 157 1947
+ 721 1707
= 1949 1950
+ 156 8
+ 156 1
+ 5 1953
= 1952 1954
all 1955
spec 34 142 226
spec 1956 1517 1957
spec 1951 142 1958
refl 1944
law 1960
subst 1948 1943 1926 1959 1961
+ 1937 1
= 1963 1950
+ 723 5
+ 1965 1
+ 723 8
= 1966 1967
all 1968
spec 23 1517 226
spec 1969 142 1970
spec 1964 1935 1971
subst 1942 1944 1927 1962 1972
* 39 1935
+ 1974 1974
* 39 1937
+ 1976 1976
= 1977 1
+ 1935 1974
+ 1937 1976
= 1980 1963
= 1976 1
* 39 1517
* 39 142
+ 1983 1984
* 39 721
* 39 157
+ 1986 1987
= 1988 1
+ 1517 1984
+ 721 1987
= 1991 1947
spec 41 142 226
refl 1990
law 1994
subst 1992 1984 142 1993 1995
+ 1 1987
= 1988 1997
spec 41 1517 226
refl 1985
law 2000
subst 1998 1983 1517 1999 2001
subst 1989 1990 1935 1996 2002
* 39 1947
+ 1986 40
= 2004 2005
* 39 8
* 39 5
+ 2008 40
= 2007 2009
all 2010
spec 59 39 226
spec 2011 1517 2012
spec 2006 142 2013
subst 1982 1985 1935 2003 2014
refl 1979
law 2016
subst 1981 1974 1935 2015 2017
+ 1 1976
= 1977 2019
refl 1975
law 2021
subst 2020 1974 1935 2015 2022
subst 1978 1979 1940 2018 2023
spec 1085 1935 1092
subst 1939 1975 1940 2024 2025
subst 1939 1940 1927 1973 2026
* 1061 1910
* 1061 1929
= 2029 1083
= 1929 1
+ 1 17
* 17 2032
+ 5 92
* 92 2034
= 2035 1
+ 55 142
+ 164 157
= 2038 1708
spec 700 1 701
refl 2037
law 2041
subst 2039 55 1517 2040 2042
* 92 8
+ 164 628
= 2044 2045
* 155 8
+ 167 633
= 2047 2048
all 2049
spec 59 17 226
spec 2050 1 2051
spec 2046 17 2052
subst 2036 2037 1935 2043 2053
= 1929 628
+ 1 92
= 93 2056
spec 15 17 226
spec 2057 1 2058
refl 1910
law 2060
subst 2055 25 2032 2059 2061
subst 2031 2033 1935 2054 2062
refl 2028
law 2064
subst 2030 1910 1935 2063 2065
* 1 1929
= 1930 2067
refl 1911
law 2069
subst 2068 146 1061 1159 2070
subst 1934 2028 1936 2066 2071
subst 1934 1936 1927 2027 2072
refl 1912
law 2074
subst 1933 1911 1927 2073 2075
subst 1932 1912 1928 2076 2075
+ 1517 1935
+ 145 2078
+ 142 2079
+ 721 1937
+ 143 2081
+ 157 2082
= 2083 1
+ 142 2078
+ 145 2085
+ 157 2081
+ 143 2087
= 2088 569
= 2087 1
spec 1951 1935 1958
subst 2090 1944 1927 1962 2091
refl 2086
law 2093
subst 2089 2085 1927 2092 2094
+ 157 569
+ 143 1707
= 2096 2097
spec 1956 145 1957
spec 2098 2078 2099
subst 2084 2086 1928 2095 2100
= 1908 1707
= 1907 1
* 2032 2032
* 2034 2034
= 2105 1
+ 145 1517
+ 2107 1935
+ 143 721
+ 2109 1
+ 143 1947
= 2110 2111
spec 1005 1517 1006
spec 2112 1935 2113
* 1 2032
+ 2115 2033
* 5 2034
+ 2117 2035
= 2118 1
+ 2107 2033
+ 2109 2035
= 2121 2110
refl 2120
law 2123
subst 2122 2033 1935 2054 2124
+ 1 2035
= 2118 2126
* 5 8
+ 143 44
= 2128 2129
spec 59 1 226
spec 58 1 2131
spec 2130 17 2132
refl 2116
law 2134
subst 2127 2115 2107 2133 2135
subst 2119 2120 2108 2125 2136
* 2034 1
+ 44 628
= 2138 2139
spec 65 1 226
spec 64 17 2141
spec 2140 2032 2142
subst 2106 2116 2108 2137 2143
subst 2106 2108 2079 2114 2144
* 2032 25
* 2034 1906
= 2147 2138
refl 2146
law 2149
subst 2148 25 2032 2059 2150
* 1 1906
= 1907 2152
refl 1904
law 2154
subst 2153 25 2032 2059 2155
subst 2103 2146 2104 2151 2156
subst 2103 2104 2079 2145 2157
refl 1905
law 2159
subst 2102 1904 2079 2158 2160
subst 1909 2080 1928 2101 2161
subst 1909 1928 1912 2077 2162
subst 1909 1912 148 1924 2163
+ 157 145
= 2165 1908
= 1 17
refl 5
law 2168
subst 2167 5 25 1921 2169
subst 2166 25 5 2170 2160
subst 1903 1905 148 2164 2171
intro 2172
gen 2173
gen 2174
gen 2175
mp 153 1902 2176
intro 2177
s 92
+ 2179 1
= 2180 17
imp 2181 74
all 2182
imp 2183 74
spec 123 1 226
mp 117 2185 226
s 155
+ 2187 1
= 2188 92
imp 2189 74
all 2190
imp 2191 74
spec 2190 1 226
+ 2187 5
= 2194 1
= 1 92
+ 155 17
= 1 2197
refl 1906
law 2199
subst 2198 1906 17 226 2200
refl 17
law 2202
subst 2196 17 1906 2201 2203
+ 155 1
= 2194 2205
subst 2167 5 118 226 2169
+ 39 2056
+ 92 118
+ 155 6
= 1 2210
= 2210 1
+ 39 1
+ 92 2213
+ 155 1086
= 2215 1
+ 39 93
+ 155 5
+ 39 2218
= 2219 2213
+ 1 155
= 2205 2221
spec 15 92 226
spec 2222 1 2223
refl 2217
law 2225
subst 2220 93 2056 2224 2226
+ 155 2213
+ 39 2205
= 2228 2229
+ 160 8
+ 160 1
+ 5 2232
= 2231 2233
all 2234
spec 34 92 226
spec 2235 39 2236
spec 2230 1 2237
subst 2216 2217 2208 2227 2238
= 2210 2205
= 6 1
+ 1 39
spec 15 1 226
spec 14 39 2243
+ 5 39
= 1 2245
= 2245 1
+ 1 0
s 2248
+ 5 0
s 2250
= 2251 118
add0 1
law 2253
refl 2249
law 2255
subst 2252 2248 1 2254 2256
addS 1 0
law 2258
subst 2247 2249 118 2257 2259
refl 2242
law 2261
subst 2246 2242 118 2260 2262
subst 2241 2242 2213 2244 2263
refl 2209
law 2265
subst 2240 118 2213 2264 2266
subst 2212 2214 2208 2239 2267
subst 2211 2209 2208 2268 2266
+ 39 92
+ 2270 1
+ 39 155
+ 2272 5
= 2273 1
+ 2272 1
= 2275 2229
+ 1086 1
+ 39 8
= 2277 2278
all 2279
spec 23 39 226
spec 2280 92 2281
spec 2276 1 2282
subst 2274 2217 2208 2227 2283
= 2194 13
= 2187 1
+ 92 39
spec 2222 39 2223
+ 155 39
= 1 2289
= 2289 1
+ 92 0
s 2292
+ 155 0
s 2294
= 2295 118
add0 92
law 2297
refl 2293
law 2299
subst 2296 2292 92 2298 2300
addS 92 0
law 2302
subst 2291 2293 2179 2301 2303
refl 2287
law 2305
subst 2290 2287 2179 2304 2306
subst 2286 2287 2270 2288 2307
refl 2180
law 2309
subst 2285 2179 2270 2308 2310
subst 2195 2271 2208 2284 2311
subst 2195 2208 2209 2269 2312
subst 2206 118 5 2207 2313
subst 2195 1906 17 2204 2314
mp 2181 2193 2315
intro 2316
mp 2192 226 2317
intro 2318
gen 2319
mp 121 2186 2320
intro 2321
dne 2322
mp 2184 226 2323
intro 2324
= 17 5
= 92 1
= 92 93
subst 499 1 0 226 518
= 1 2292
+ 17 0
add0 17
law 2332
refl 2331
law 2334
subst 2330 2331 17 2333 2335
subst 2328 0 1 2329 2336
subst 2327 25 5 226 2337
mp 2326 226 2338
intro 2339
dne 2340
mp 2184 226 2341
intro 2342
mp 117 2325 2343
intro 2344
dne 2345
mp 2184 226 2346
intro 2347
gen 2348
mp 87 226 2349
intro 2350
dne 2351
intro 2352
intro 2353
gen 2354
gen 2355
mp 141 2178 2356
intro 2357
imp 137 74
= 8 107
imp 2360 74
all 2361
imp 2362 74
imp 2359 2363
all 2364
imp 131 2365
all 2366
imp 77 74
= 8 0
imp 2369 74
all 2370
imp 2371 74
imp 2368 2372
all 2373
ind 131
spec 77 1 226
mp 77 226 2376
intro 2377
dne 2378
intro 2379
gen 2380
mp 2374 2375 2381
= 25 2179
imp 2383 74
all 2384
imp 2385 74
= 8 2187
imp 2387 74
all 2388
imp 2389 74
spec 114 1 226
spec 113 17 2391
= 2205 5
imp 2393 74
all 2394
imp 2395 74
imp 2396 74
= 8 155
imp 2398 74
all 2399
imp 2400 74
imp 2397 2401
spec 2402 1 226
= 2188 5
imp 2404 74
all 2405
imp 2406 74
= 2188 6
imp 2408 74
all 2409
imp 2410 74
imp 2396 2411
spec 114 17 226
spec 2412 1 2413
mp 101 2414 226
subst 2407 118 5 2207 2415
mp 2184 226 2416
intro 2417
mp 503 2403 2418
mp 507 2392 2419
subst 2390 118 5 2207 2420
mp 2386 226 2421
intro 2422
gen 2423
mp 121 2186 2424
intro 2425
dne 2426
mp 2363 226 2427
intro 2428
= 8 2179
imp 2430 74
all 2431
imp 2432 74
spec 77 6 226
subst 2433 0 1 2329 2434
mp 2363 226 2435
intro 2436
mp 117 2429 2437
intro 2438
dne 2439
intro 2440
gen 2441
intro 2442
gen 2443
mp 2367 2382 2444
mp 132 2358 2445
intro 2446
= 118 0
imp 2448 74
= 6 118
imp 2450 74
all 2451
imp 2452 74
imp 2449 2453
imp 123 2454
all 2455
= 0 0
imp 2457 74
= 0 118
imp 2459 74
all 2460
imp 2461 74
imp 2458 2462
ind 123
refl 0
law 2465
mp 2457 226 2466
intro 2467
dne 2468
intro 2469
mp 2463 2464 2470
= 118 118
spec 2451 1 226
refl 118
law 2474
mp 2472 2473 2475
intro 2476
intro 2477
intro 2478
gen 2479
mp 2456 2471 2480
mp 124 2447 2481
intro 2482
= 2180 107
imp 2484 74
all 2485
imp 2486 74
spec 2485 1 226
+ 2179 5
= 2489 118
= 2489 1
+ 39 2032
s 25
s 1906
= 1 2494
= 2494 1
+ 2032 39
+ 2034 39
= 2498 1
+ 39 17
+ 1 2500
+ 5 2213
= 2502 2278
spec 34 1 226
spec 33 39 2504
spec 2503 17 2505
+ 17 39
+ 1 2507
+ 5 2287
= 2509 8
spec 2057 39 2058
refl 2508
law 2512
subst 2510 2507 2500 2511 2513
+ 2034 1
+ 5 93
= 2515 2516
spec 23 1 226
spec 22 17 2518
spec 2517 39 2519
subst 2499 2508 2501 2514 2520
subst 2499 2501 2492 2506 2521
s 2032
= 1 2498
+ 2032 0
s 2525
+ 2034 0
s 2527
= 2528 118
add0 2032
law 2530
refl 2526
law 2532
subst 2529 2525 2032 2531 2533
addS 2032 0
law 2535
subst 2499 2526 2523 2534 2536
refl 2497
law 2538
subst 2524 2497 2523 2537 2539
= 2494 118
refl 2493
law 2542
subst 2541 25 2032 2059 2543
subst 2496 2523 2497 2540 2544
subst 2496 2497 2492 2522 2545
subst 2495 2493 2492 2546 2543
+ 2500 1
+ 2270 5
= 2549 1
+ 39 25
+ 39 1906
= 2552 2213
refl 2551
law 2554
subst 2553 25 2032 2059 2555
= 2271 2217
spec 2280 17 2281
spec 2557 1 2558
subst 2550 2551 2492 2556 2559
= 2489 13
= 2179 1
= 1 2287
= 2287 1
s 2331
= 2293 118
refl 2565
law 2567
subst 2566 2331 17 2333 2568
addS 17 0
law 2570
subst 2564 2565 107 2569 2571
refl 2507
law 2573
subst 2563 2507 107 2572 2574
subst 2562 2507 2500 2511 2575
refl 108
law 2577
subst 2561 107 2500 2576 2578
subst 2491 2548 2492 2560 2579
subst 2491 2492 2493 2547 2580
subst 2490 25 5 2170 2581
mp 109 2488 2582
intro 2583
mp 2487 226 2584
intro 2585
gen 2586
mp 87 226 2587
intro 2588
dne 2589
intro 2590
gen 2591
gen 2592
mp 115 2483 2593
intro 2594
= 2205 17
imp 2596 74
all 2597
imp 2598 74
= 2232 92
imp 2600 74
all 2601
imp 2602 74
+ 155 8
= 2604 17
spec 2601 8 226
+ 160 18
= 2607 1
= 1 2218
refl 93
law 2610
subst 2609 93 17 226 2611
subst 2196 17 93 2612 2203
= 2607 13
= 1 155
+ 160 17
= 1 2616
refl 2218
law 2618
subst 2617 2218 92 226 2619
refl 92
law 2621
subst 2615 92 2218 2620 2622
+ 5 155
+ 1 2624
+ 2218 1
+ 2616 5
= 1 2627
= 2627 1
+ 2624 1
+ 17 160
+ 2631 5
= 2632 1
+ 5 2221
+ 92 8
= 2635 2516
all 2636
spec 34 5 226
spec 2637 1 2638
spec 32 155 2639
+ 5 2205
+ 160 5
+ 17 2642
= 2643 25
+ 1 160
= 2232 2645
spec 15 155 226
spec 2646 1 2647
refl 2641
law 2649
subst 2644 2205 2221 2648 2650
+ 2631 1
+ 17 2232
= 2652 2653
+ 1906 1
= 2655 2635
all 2656
spec 23 5 226
spec 2657 155 2658
spec 2654 1 2659
subst 2633 2641 2634 2651 2660
subst 2633 2634 2625 2640 2661
= 2627 13
spec 2646 5 2647
refl 2626
law 2665
subst 2663 2218 2624 2664 2666
subst 2629 2630 2625 2662 2667
subst 2628 2626 2625 2668 2666
+ 155 13
+ 5 17
+ 160 2671
= 2672 1
+ 1 2218
+ 5 2616
= 2675 8
refl 2674
law 2677
subst 2676 2218 2624 2664 2678
+ 154 8
+ 154 1
+ 5 2681
= 2680 2682
all 2683
spec 34 155 226
spec 2684 1 2685
spec 2234 5 2686
subst 2673 2674 2625 2679 2687
= 2607 2232
= 25 2032
spec 15 5 226
spec 2690 1 2691
refl 2604
law 2693
subst 2689 8 13 2692 2694
subst 2608 2670 2625 2688 2695
subst 2608 2625 2626 2669 2696
subst 2614 2218 92 2623 2697
subst 2608 93 17 2613 2698
mp 2605 2606 2699
intro 2700
mp 2603 226 2701
intro 2702
gen 2703
mp 96 226 2704
intro 2705
dne 2706
mp 2599 226 2707
intro 2708
gen 2709
mp 96 226 2710
intro 2711
dne 2712
intro 2713
intro 2714
gen 2715
gen 2716
gen 2717
mp 106 2595 2718
intro 2719
= 2250 1
spec 86 0 226
= 2331 1
add0 5
law 2724
subst 2723 5 1 226 2725
mp 2721 2722 2726
intro 2727
intro 2728
gen 2729
gen 2730
mp 91 2720 2731
intro 2732
= 2242 118
spec 80 39 226
= 1 6
subst 2736 118 2213 2264 2475
subst 2247 2213 118 2737 2244
mp 2734 2735 2738
intro 2739
gen 2740
mp 83 2733 2741
intro 2742
spec 75 1 226
spec 3 1 226
mp 3 2744 2745
intro 2746
gen 2747
mp 78 2743 2748
intro 2749
* 54 118
* 5 118
* 17 2752
= 2751 2753
imp 69 2754
all 2755
* 44 0
* 1 0
* 5 2758
= 2757 2759
ind 69
* 54 0
= 2762 1
= 0 1
* 5 0
* 17 0
= 2766 55
= 1 2765
mul0 1
law 2769
refl 2758
law 2771
subst 2768 2758 0 2770 2772
refl 2765
law 2774
subst 2767 0 2758 2773 2775
= 1 2766
mul0 5
law 2778
subst 2777 2765 0 2779 2775
subst 2764 2765 2759 2776 2780
mul0 44
law 2782
subst 2763 0 2759 2781 2783
mp 2760 2761 2784
* 168 6
= 2786 1
+ 67 54
* 168 5
+ 2789 168
= 2790 1
+ 68 54
* 92 54
+ 2793 168
= 2794 1
+ 44 5
* 17 2796
+ 54 17
* 92 2798
= 2799 628
* 17 6
= 1 2801
mulS 5 1
law 2803
refl 2752
law 2805
subst 2802 2752 2796 2804 2806
refl 2797
law 2808
subst 2800 2796 2752 2807 2809
= 1 2799
+ 54 1
* 92 2812
+ 2793 628
= 2813 2814
spec 2050 44 2051
spec 2815 5 2816
subst 2811 2797 2792 2817 2809
subst 2795 2797 2753 2810 2818
+ 1 168
= 2790 2820
refl 2788
law 2822
subst 2821 67 68 226 2823
subst 2791 2792 2753 2819 2824
mulS 54 1
law 2826
subst 2787 2788 2753 2825 2827
intro 2828
gen 2829
mp 2756 2785 2830
gen 2831
gen 2832
mp 72 2750 2833
intro 2834
+ 92 17
* 2836 5
= 2837 1
* 1 18
* 5 2836
= 2840 1
+ 1517 49
+ 721 683
= 2843 1
+ 55 49
+ 164 683
= 2846 183
spec 51 1 226
spec 50 5 2848
refl 2845
law 2850
subst 2847 49 44 2849 2851
+ 1 683
= 2843 2853
spec 50 17 2848
refl 2842
law 2856
subst 2854 1517 55 2855 2857
subst 2844 2845 62 2852 2858
* 5 93
+ 721 44
= 2860 2861
spec 58 17 2131
spec 2862 5 2863
subst 2841 2842 62 2859 2864
* 2836 1
* 1 2836
= 2866 2867
spec 51 18 226
spec 2868 1 2869
subst 2838 2839 62 2865 2870
gen 2871
gen 2872
gen 2873
mp 66 2835 2874
intro 2875
+ 5 118
* 17 2877
* 17 118
+ 54 2879
= 2878 2880
imp 57 2881
all 2882
* 5 2248
+ 44 2765
= 2884 2885
ind 57
* 17 2250
= 2888 1
= 54 1
+ 44 0
+ 54 0
= 2892 2812
refl 2891
law 2894
subst 2893 0 2765 2780 2895
= 1 2892
add0 44
law 2898
subst 2897 2891 44 2899 2895
subst 2890 2891 2885 2896 2900
= 2888 55
refl 2884
law 2903
subst 2902 2248 1 2254 2904
subst 2889 44 2885 2901 2905
mp 2886 2887 2906
+ 17 6
* 92 2908
= 2909 1
* 17 9
s 18
* 92 2912
= 2913 1
+ 53 17
* 92 18
+ 2916 92
= 2917 1
+ 56 17
+ 168 164
+ 2920 92
= 2921 1
+ 55 17
+ 54 2923
+ 164 92
+ 168 2925
+ 168 1
= 2926 2927
* 92 6
= 1 2929
mulS 17 1
law 2931
refl 2879
law 2933
subst 2930 2879 2923 2932 2934
refl 2924
law 2936
subst 2928 2923 2879 2935 2937
+ 2920 1
+ 168 183
= 2939 2940
+ 312 5
+ 2942 1
+ 312 8
= 2943 2944
all 2945
spec 23 54 226
spec 2946 55 2947
spec 2941 17 2948
subst 2922 2924 2880 2938 2949
= 2917 2056
refl 2915
law 2952
subst 2951 53 56 226 2953
subst 2918 2919 2880 2950 2954
mulS 17 8
law 2956
subst 2914 2915 2880 2955 2957
= 2909 628
addS 5 1
law 2960
refl 2878
law 2962
subst 2959 2877 9 2961 2963
subst 2910 2911 2880 2958 2964
intro 2965
gen 2966
mp 2883 2907 2967
gen 2968
gen 2969
mp 60 2876 2970
intro 2971
* 118 5
= 2752 2973
imp 50 2974
all 2975
= 2758 36
ind 50
= 2765 1
* 0 5
= 1 2980
spec 37 1 226
refl 36
law 2983
subst 2981 36 0 2982 2984
subst 2979 0 36 2985 2770
mp 2977 2978 2986
= 2801 1
= 2798 1
+ 49 5
* 6 17
= 1 2991
spec 47 1 226
spec 46 5 2993
refl 2973
law 2995
subst 2992 2973 2990 2994 2996
= 2798 2032
refl 2796
law 2999
subst 2998 44 49 226 3000
subst 2989 2990 2973 2997 3001
subst 2988 2796 2973 3002 2804
intro 3003
gen 3004
mp 2976 2987 3005
gen 3006
mp 52 2972 3007
intro 3008
* 6 118
+ 2752 118
= 3010 3011
imp 46 3012
all 3013
* 118 0
+ 2758 0
= 3015 3016
ind 46
* 6 0
= 3019 1
+ 2765 0
= 1 3021
add0 2758
law 3023
refl 3016
law 3025
subst 3022 3016 2758 3024 3026
subst 2764 2758 3016 3027 2773
mul0 118
law 3029
subst 3020 0 3016 3028 3030
mp 3017 3018 3031
* 107 6
= 3033 1
+ 43 6
* 107 5
+ 3036 107
= 3037 1
+ 45 6
+ 54 5
+ 3040 107
= 3041 1
+ 45 5
s 3043
+ 3040 17
s 3045
= 3046 1
+ 2796 1
s 3048
+ 2798 5
s 3050
= 3051 1
+ 2796 118
+ 2798 6
+ 1 6
= 3054 3055
refl 3053
law 3057
subst 3056 2796 2752 2807 3058
= 1 3054
addS 2796 1
law 3061
subst 3060 3053 3049 3062 3058
subst 3052 3053 3011 3059 3063
= 3046 118
+ 3040 1
+ 2812 5
= 3066 3067
+ 168 5
+ 3069 1
+ 2927 5
= 3070 3071
all 3072
spec 29 44 226
spec 3073 1 3074
spec 3068 5 3075
refl 3044
law 3077
subst 3065 3043 3048 3076 3078
subst 3047 3049 3011 3064 3079
addS 45 5
law 3081
subst 3042 3044 3011 3080 3082
+ 1 107
= 3037 3084
refl 3035
law 3086
subst 3085 43 45 226 3087
subst 3038 3039 3011 3083 3088
mulS 6 1
law 3090
subst 3034 3035 3011 3089 3091
intro 3092
gen 3093
mp 3014 3032 3094
gen 3095
mp 48 3009 3096
intro 3097
* 39 118
= 3099 118
imp 41 3100
all 3101
* 39 0
= 3103 0
ind 41
mul0 39
law 3106
mp 3104 3105 3107
* 39 6
= 3109 1
+ 40 39
+ 2008 39
= 3112 1
+ 40 0
s 3114
+ 2008 0
s 3116
= 3117 1
s 40
s 2008
= 3120 118
refl 3119
law 3122
subst 3121 40 1 226 3123
= 3117 118
add0 40
law 3126
refl 3115
law 3128
subst 3125 3114 40 3127 3129
subst 3118 3119 118 3124 3130
addS 40 0
law 3132
subst 3113 3115 118 3131 3133
mulS 39 1
law 3135
subst 3110 3111 118 3134 3136
intro 3137
gen 3138
mp 3102 3108 3139
mp 42 3098 3140
intro 3141
* 0 118
= 3143 0
imp 37 3144
all 3145
* 0 0
= 3147 0
ind 37
mul0 0
law 3150
mp 3148 3149 3151
* 0 6
= 3153 1
+ 36 0
+ 2980 0
= 3156 1
add0 36
law 3158
subst 3157 36 0 226 3159
mulS 0 1
law 3161
subst 3154 3155 0 3160 3162
intro 3163
gen 3164
mp 3146 3152 3165
mp 38 3142 3166
intro 3167
+ 92 18
= 3169 1
+ 2836 5
= 3171 1
+ 2671 1
+ 17 92
+ 3174 1
+ 17 93
= 3175 3176
spec 2657 17 2658
spec 3177 1 3178
= 3171 13
spec 2057 5 2058
refl 19
law 3182
subst 3180 18 2671 3181 3183
subst 3172 3173 31 3179 3184
= 1 3171
+ 2836 1
+ 92 25
= 3187 3188
= 2626 2604
all 3190
spec 23 17 226
spec 3191 5 3192
spec 3189 1 3193
subst 3186 19 20 3194 3183
subst 3170 19 31 3185 3195
gen 3196
gen 3197
gen 3198
mp 35 3168 3199
intro 3200
+ 17 13
+ 1906 17
= 1 3203
spec 3191 1 3192
spec 2656 5 3205
refl 26
law 3207
subst 3204 26 3202 3206 3208
= 3169 93
refl 20
law 3211
subst 3210 8 13 2692 3212
subst 3170 3202 26 3209 3213
subst 3172 20 26 3214 3194
gen 3215
gen 3216
gen 3217
mp 30 3201 3218
intro 3219
+ 18 118
+ 17 2877
= 3221 3222
imp 21 3223
all 3224
+ 8 0
+ 5 2248
= 3226 3227
ind 21
+ 18 0
= 3230 1
= 18 25
= 1 2250
refl 2248
law 3234
subst 3233 2248 1 2254 3235
refl 8
law 3237
subst 3232 1 2248 3236 3238
add0 8
law 3240
subst 3231 8 3227 3239 3241
mp 3228 3229 3242
+ 2836 6
= 3244 1
s 19
s 3171
= 3247 1
s 20
s 3169
= 3250 1
+ 17 9
+ 92 2912
= 3253 93
= 1 2908
refl 2877
law 3256
subst 3255 2877 9 2961 3257
refl 3252
law 3259
subst 3254 9 2877 3258 3260
= 1 3253
addS 17 8
law 3263
subst 3262 3252 3249 3264 3260
subst 3251 3252 3222 3261 3265
= 3247 118
refl 3246
law 3268
subst 3267 19 20 226 3269
subst 3248 3249 3222 3266 3270
addS 18 1
law 3272
subst 3245 3246 3222 3271 3273
intro 3274
gen 3275
mp 3225 3243 3276
gen 3277
gen 3278
mp 24 3220 3279
intro 3280
+ 118 5
= 2877 3282
imp 14 3283
all 3284
= 2248 2
ind 14
+ 0 5
= 1 3288
refl 2
law 3290
subst 3289 2 1 2745 3291
subst 2721 1 2 3292 2254
mp 3286 3287 3293
= 2908 1
= 2912 1
s 13
+ 6 17
= 1 3298
spec 11 1 226
spec 10 5 3300
refl 3282
law 3302
subst 3299 3282 3297 3301 3303
= 2912 118
refl 9
law 3306
subst 3305 8 13 226 3307
subst 3296 3297 3282 3304 3308
subst 3295 9 3282 3309 2961
intro 3310
gen 3311
mp 3285 3294 3312
gen 3313
mp 16 3281 3314
intro 3315
+ 6 118
s 2877
= 3317 3318
imp 10 3319
all 3320
+ 118 0
= 3322 2249
ind 10
+ 6 0
= 3325 1
subst 2450 1 2248 3236 2475
add0 118
law 3328
subst 3326 118 2249 3327 3329
mp 3323 3324 3330
+ 107 6
= 3332 1
s 7
+ 107 5
s 3335
= 3336 1
s 9
s 2912
= 3339 118
refl 3338
law 3341
subst 3340 9 2877 3258 3342
= 3336 118
refl 3334
law 3345
subst 3344 7 9 226 3346
subst 3337 3338 3318 3343 3347
addS 6 1
law 3349
subst 3333 3334 3318 3348 3350
intro 3351
gen 3352
mp 3321 3331 3353
gen 3354
mp 12 3316 3355
intro 3356
+ 0 118
= 3358 118
imp 3 3359
all 3360
+ 0 0
= 3362 0
ind 3
add0 0
law 3365
mp 3363 3364 3366
+ 0 6
= 3368 1
s 2
s 3288
= 3371 118
refl 3370
law 3373
subst 3372 2 1 226 3374
addS 0 1
law 3376
subst 3369 3370 118 3375 3377
intro 3378
gen 3379
mp 3361 3367 3380
mp 4 3357 3381"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → ((n1 = ((n4 * n4) + (n5 * n5))) → ((((n2 * n4) + n6) = (n3 * n5)) → ((n0 * n1) = ((n6 * n6) + (((n2 * n5) + (n3 * n4)) * ((n2 * n5) + (n3 * n4))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → ((n1 = ((n4 * n4) + (n5 * n5))) → ((((n3 * n5) + n6) = (n2 * n4)) → ((n0 * n1) = ((n6 * n6) + (((n2 * n5) + (n3 * n4)) * ((n2 * n5) + (n3 * n4))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → ((n1 = ((n4 * n4) + (n5 * n5))) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n0 * n1) = ((n6 * n6) + (n7 * n7))) → False)) → False) → False)) → False))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → ((n1 = ((n4 * n4) + (n5 * n5))) → ((((n2 * n4) + n6) = (n3 * n5)) → ((n0 * n1) = ((n6 * n6) + (((n2 * n5) + (n3 * n4)) * ((n2 * n5) + (n3 * n4))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → ((n1 = ((n4 * n4) + (n5 * n5))) → ((((n3 * n5) + n6) = (n2 * n4)) → ((n0 * n1) = ((n6 * n6) + (((n2 * n5) + (n3 * n4)) * ((n2 * n5) + (n3 * n4))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 = ((n2 * n2) + (n3 * n3))) → ((n1 = ((n4 * n4) + (n5 * n5))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n0 * n1) = ((n6 * n6) + (n7 * n7))))))))))))))) :=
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
