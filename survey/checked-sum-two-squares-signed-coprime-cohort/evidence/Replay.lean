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
  peanis_table% "v n8
v n7
v n6
+ 1 2
* 3 3
v n5
v n4
+ 5 6
* 7 7
+ 4 8
= 0 9
* 1 2
z
= 11 12
* 5 6
= 14 12
v n3
* 16 1
v n2
* 18 2
+ 17 19
v n1
* 21 5
v n0
* 23 6
+ 22 24
+ 20 25
* 18 1
* 16 2
+ 27 28
* 23 5
* 21 6
+ 30 31
+ 29 32
s 12
+ 33 34
= 26 35
* 18 18
+ 37 34
v n11
* 39 21
+ 38 40
* 39 23
+ 12 42
= 41 43
bot
imp 44 45
all 46
imp 47 45
imp 48 45
all 49
imp 50 45
imp 51 45
all 52
imp 53 45
imp 36 54
imp 15 55
imp 13 56
imp 10 57
all 58
all 59
all 60
all 61
all 62
all 63
all 64
all 65
all 66"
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
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
imp 510 494
imp 267 549
all 550
imp 258 259
imp 510 552
all 553
imp 551 554
all 555
all 556
imp 231 89
all 558
imp 559 89
imp 560 206
all 561
imp 258 258
imp 102 563
all 564
imp 565 89
imp 92 566
imp 567 89
imp 568 89
imp 102 569
imp 570 89
all 571
imp 302 212
all 573
= 298 6
imp 575 89
all 576
imp 577 89
all 578
= 7 394
imp 580 89
all 581
imp 582 89
* 394 1
+ 584 5
= 585 17
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
imp 592 89
all 593
imp 594 89
all 595
all 596
= 7 127
imp 598 89
all 599
imp 600 89
+ 69 1
= 602 127
imp 603 89
imp 601 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 302 612
all 613
all 614
= 17 0
= 1 127
imp 616 617
= 298 127
imp 619 89
all 620
imp 621 89
+ 330 5
= 623 142
imp 624 89
all 625
imp 626 89
imp 627 89
imp 601 628
imp 629 89
imp 622 630
imp 631 89
imp 618 632
imp 633 89
imp 606 634
all 635
all 636
all 637
all 638
imp 292 515
+ 70 5
= 641 127
imp 642 89
all 643
imp 644 89
imp 645 89
imp 317 646
imp 647 89
imp 443 648
imp 649 89
imp 640 650
imp 651 89
imp 652 89
all 653
imp 654 89
all 655
all 656
= 59 142
imp 658 89
all 659
imp 660 89
imp 510 258
imp 661 662
all 663
imp 664 89
imp 258 665
imp 666 89
imp 667 89
imp 510 668
imp 669 89
imp 661 258
imp 510 671
all 672
imp 673 89
imp 510 674
imp 675 89
imp 676 89
imp 258 677
imp 678 89
imp 670 679
all 680
all 681
all 682
= 330 18
imp 684 89
all 685
imp 686 89
imp 687 338
imp 334 688
all 689
all 690
all 691
imp 687 334
imp 338 693
all 694
all 695
all 696
+ 17 163
+ 0 330
= 698 699
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 291
all 707
all 708
v n5
* 710 5
+ 142 711
* 710 1
+ 127 713
= 712 714
imp 715 89
all 716
imp 717 89
imp 718 89
all 719
imp 720 89
+ 127 711
+ 17 713
= 722 723
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
= 712 723
imp 731 89
all 732
imp 733 89
imp 734 89
all 735
imp 736 89
imp 730 737
imp 721 738
all 739
all 740
all 741
all 742
* 142 5
+ 127 744
* 142 1
+ 17 746
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
+ 17 744
+ 127 746
= 755 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 754 763
all 764
all 765
all 766
= 746 127
imp 768 89
all 769
imp 770 89
imp 754 730
imp 771 772
all 773
all 774
all 775
all 776
imp 291 706
all 778
all 779
= 59 710
imp 781 89
all 782
imp 783 89
imp 784 258
imp 661 785
all 786
imp 787 89
imp 661 788
imp 789 89
imp 790 89
imp 510 791
imp 792 89
imp 510 785
all 794
imp 795 89
imp 661 796
imp 797 89
imp 798 89
imp 258 799
imp 800 89
imp 793 801
imp 721 802
all 803
all 804
all 805
all 806
imp 616 292
= 7 142
imp 809 89
all 810
imp 811 89
* 127 17
+ 813 1
= 814 142
imp 815 89
imp 812 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 622 821
imp 822 89
imp 808 823
imp 824 89
imp 606 825
all 826
all 827
all 828
all 829
imp 292 206
imp 443 609
imp 832 89
imp 831 833
imp 834 89
imp 835 89
all 836
imp 837 89
all 838
all 839
s 710
= 435 841
imp 842 89
all 843
imp 844 89
* 434 5
+ 846 127
= 847 710
* 434 1
+ 849 17
= 850 710
imp 851 219
imp 848 852
imp 845 853
all 854
all 855
all 856
all 857
all 858
all 859
= 480 710
imp 861 89
all 862
imp 863 89
* 142 127
+ 865 17
= 866 710
imp 867 89
imp 864 868
imp 869 89
= 7 710
imp 871 89
all 872
imp 873 89
+ 744 1
= 875 710
imp 876 89
imp 874 877
imp 878 89
= 127 5
= 17 1
imp 881 89
imp 880 882
imp 883 89
imp 879 884
imp 870 885
all 886
all 887
all 888
all 889
all 890
all 891
imp 634 606
imp 825 893
imp 622 894
all 895
all 896
all 897
all 898
imp 634 603
imp 825 900
all 901
all 902
all 903
all 904
+ 142 330
= 698 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 652 913
all 914
all 915
all 916
= 127 0
= 5 17
imp 918 919
= 298 142
imp 921 89
all 922
imp 923 89
= 184 142
imp 925 89
all 926
imp 927 89
+ 746 17
= 929 127
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 924 936
imp 937 89
imp 920 938
imp 939 89
imp 784 671
all 941
imp 942 89
imp 510 943
imp 944 89
imp 945 89
imp 661 946
imp 947 89
imp 801 948
imp 940 949
all 950
all 951
all 952
all 953
= 25 127
imp 955 89
all 956
imp 957 89
imp 670 89
all 959
imp 960 89
imp 958 961
all 962
all 963
all 964
all 961
all 966
* 813 1
= 968 163
imp 969 89
all 970
imp 971 89
imp 291 972
all 973
all 974
all 975
imp 616 89
imp 972 291
imp 977 978
all 979
all 980
all 981
= 330 710
imp 983 89
all 984
imp 985 89
= 330 142
imp 987 89
all 988
imp 989 89
v n6
= 59 991
imp 992 89
all 993
imp 994 89
imp 784 661
imp 995 996
all 997
imp 998 89
imp 990 999
imp 1000 89
imp 1001 89
imp 986 1002
imp 1003 89
* 17 710
= 59 1005
imp 1006 89
all 1007
imp 1008 89
* 17 142
= 59 1010
imp 1011 89
all 1012
imp 1013 89
* 17 127
= 59 1015
imp 1016 89
all 1017
imp 1018 89
imp 1014 1019
imp 1009 1020
imp 1004 1021
all 1022
all 1023
all 1024
all 1025
all 1026
imp 119 291
all 1028
all 1029
= 55 17
imp 1031 89
all 1032
imp 1033 89
= 59 51
imp 1035 89
all 1036
imp 1037 89
imp 258 1038
imp 510 1039
all 1040
imp 1041 89
imp 97 1042
imp 1043 89
imp 1044 89
imp 1034 1045
imp 1046 89
imp 554 1047
all 1048
all 1049
= 330 69
imp 1051 89
all 1052
imp 1053 89
imp 334 1054
all 1055
all 1056
all 1057
imp 510 259
imp 258 1059
all 1060
= 59 813
imp 1062 89
all 1063
imp 1064 89
imp 1065 510
imp 510 1065
imp 1067 89
imp 1066 1068
imp 1069 89
imp 1061 1070
all 1071
all 1072
all 1073
imp 661 259
imp 258 1075
all 1076
imp 1065 258
imp 258 1065
imp 1079 89
imp 1078 1080
imp 1081 89
imp 1077 1082
all 1083
all 1084
all 1085
* 1 1
+ 365 1087
= 17 1088
imp 510 1075
all 1090
imp 554 1091
imp 1089 1092
all 1093
all 1094
all 1095
imp 258 119
imp 291 1097
all 1098
all 1099
= 70 142
imp 1101 89
all 1102
imp 1103 89
= 70 127
imp 1105 89
all 1106
imp 1107 89
imp 661 510
imp 784 1109
all 1110
imp 1111 89
imp 1108 1112
imp 1113 89
imp 1114 89
imp 1104 1115
imp 1116 89
imp 948 119
imp 1117 1118
all 1119
all 1120
all 1121
all 1122
v n8
* 1124 710
+ 1125 142
v n7
= 1126 1127
* 1124 17
+ 865 1129
* 1124 1
+ 744 1131
+ 1132 991
= 1130 1133
+ 17 711
* 1124 1135
* 1127 127
+ 1136 1137
* 710 127
+ 1 1139
* 1124 1140
* 1127 5
+ 1141 1142
+ 1143 991
= 1138 1144
imp 1134 1145
imp 1128 1146
all 1147
all 1148
all 1149
all 1150
all 1151
all 1152
all 1153
all 1154
all 1155
= 128 142
imp 1157 89
all 1158
imp 1159 89
* 991 127
* 710 17
+ 1161 1162
* 991 5
+ 1164 713
+ 1165 142
= 1163 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 670 1179
imp 1160 1180
all 1181
all 1182
all 1183
all 1184
all 1180
all 1186
all 1187
+ 1162 744
= 1189 756
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 443 1199
imp 670 1200
all 1201
all 1202
all 1203
+ 1010 711
+ 1015 713
= 1205 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 721 1213
all 1214
all 1215
all 1216
all 1217
+ 161 711
+ 813 713
= 1219 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 721 1227
all 1228
all 1229
all 1230
all 1231
* 991 17
+ 1233 711
= 1234 714
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 812 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 622 1247
imp 291 1248
imp 1117 1249
all 1250
all 1251
all 1252
all 1253
= 8 365
imp 1255 89
all 1256
imp 1257 89
all 1258
= 0 1088
imp 292 207
imp 1261 89
imp 1260 1262
all 1263
all 1264
imp 102 259
imp 102 1266
all 1267
imp 1268 89
imp 554 622
imp 1089 1270
all 1271
all 1272
all 1273
+ 148 711
+ 127 17
+ 1276 713
= 1275 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 721 1284
all 1285
all 1286
all 1287
all 1288
+ 710 1164
* 991 1
+ 142 1291
= 1290 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
+ 127 1164
+ 17 1291
= 1300 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
+ 1139 1164
+ 161 1291
= 1309 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1308 1317
imp 1299 1318
all 1319
all 1320
all 1321
all 1322
all 1323
+ 470 51
+ 1325 711
+ 0 713
= 1326 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 554 1337
imp 1089 1338
all 1339
all 1340
all 1341
= 298 69
imp 1343 89
all 1344
imp 1345 89
imp 302 1346
imp 443 1347
all 1348
all 1349
imp 207 100
imp 293 1351
all 1352
all 1353
imp 338 89
imp 334 1355
imp 1356 89
imp 687 1357
imp 99 1358
all 1359
all 1360
all 1361
imp 1038 259
all 1363
imp 338 687
imp 334 1365
all 1366
all 1367
all 1368
* 1127 991
= 1370 0
* 710 142
= 1372 0
* 127 1127
* 17 991
+ 1374 1375
* 5 710
* 1 142
+ 1377 1378
+ 1376 1379
* 17 1127
* 127 991
+ 1381 1382
* 1 710
* 5 142
+ 1384 1385
+ 1383 1386
+ 1387 51
= 1380 1388
v n9
+ 1390 1124
= 59 1391
imp 1392 89
all 1393
imp 1394 89
+ 1127 991
= 59 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 259
imp 1395 1401
all 1402
imp 1389 1403
imp 1373 1404
imp 1371 1405
all 1406
all 1407
all 1408
all 1409
all 1410
all 1411
all 1412
all 1413
* 1396 1396
+ 710 142
* 1416 1416
+ 1415 1417
= 1124 1418
+ 1124 1127
* 1420 1420
+ 1421 1087
= 1390 1422
v n10
+ 1424 1390
= 59 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 552
all 1430
v n12
* 1432 5
+ 1325 1433
* 1432 1
+ 0 1435
= 1434 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1431 1446
imp 1423 1447
= 1424 1088
v n13
* 1450 5
+ 1325 1451
* 1450 1
+ 0 1453
= 1452 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 554 1464
imp 1449 1465
all 1466
hyp
spec 1341 1124 1468
spec 1467 1396 1469
spec 1448 1416 1470
mp 1419 1471 1468
* 1124 1127
= 1473 0
* 991 710
= 1475 0
* 142 1124
+ 1477 1374
+ 1375 1384
+ 1478 1479
* 127 1124
* 142 1127
+ 1481 1482
* 1 991
+ 1484 1005
+ 1483 1485
+ 1486 51
= 1480 1487
= 59 1420
imp 1489 89
all 1490
imp 1491 89
imp 1492 259
imp 1429 1493
all 1494
imp 1488 1495
imp 1476 1496
imp 1474 1497
* 1390 1124
= 1499 0
* 710 1390
+ 1501 1477
* 5 1127
+ 1503 1484
+ 1502 1504
* 142 1390
* 710 1124
+ 1506 1507
* 1 1127
* 5 991
+ 1509 1510
+ 1508 1511
+ 1512 51
= 1505 1513
v n11
+ 1515 1424
= 59 1516
imp 1517 89
all 1518
imp 1519 89
imp 1395 259
imp 1520 1521
all 1522
imp 1514 1523
imp 1371 1524
imp 1500 1525
all 1526
* 1424 1390
= 1528 0
* 991 1424
* 17 1390
+ 1530 1531
* 5 1124
+ 1533 1509
+ 1532 1534
* 17 1424
* 991 1390
+ 1536 1537
* 1 1124
+ 1539 1503
+ 1538 1540
+ 1541 51
= 1535 1542
+ 1432 1515
= 59 1544
imp 1545 89
all 1546
imp 1547 89
imp 1429 259
imp 1548 1549
all 1550
imp 1543 1551
imp 1474 1552
imp 1529 1553
all 1554
all 1555
* 1515 1424
= 1557 0
* 127 1515
+ 1559 1536
* 5 1390
+ 1561 1539
+ 1560 1562
* 17 1515
* 127 1424
+ 1564 1565
* 1 1390
+ 1567 1533
+ 1566 1568
+ 1569 51
= 1563 1570
+ 1450 1432
= 59 1572
imp 1573 89
all 1574
imp 1575 89
imp 1520 259
imp 1576 1577
all 1578
imp 1571 1579
imp 1500 1580
imp 1558 1581
all 1582
all 1583
all 1584
* 1432 1515
= 1586 0
* 1424 142
= 1588 0
* 127 1432
+ 1590 1564
* 5 1424
+ 1592 1378
+ 1591 1593
* 17 1432
+ 1595 1559
* 1 1424
+ 1597 1385
+ 1596 1598
+ 1599 51
= 1594 1600
v n14
+ 1602 1450
= 59 1603
imp 1604 89
all 1605
imp 1606 89
+ 1432 991
= 59 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 259
imp 1607 1613
all 1614
imp 1601 1615
imp 1589 1616
imp 1587 1617
all 1618
all 1619
all 1620
all 1621
* 1450 1432
= 1623 0
* 127 1450
+ 1625 1595
+ 1626 1379
* 17 1450
+ 1628 1590
+ 1629 1386
+ 1630 51
= 1627 1631
v n15
+ 1633 1602
= 59 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 1401
all 1639
imp 1632 1640
imp 1373 1641
imp 1624 1642
all 1643
all 1644
all 1645
all 1646
all 1647
* 1602 991
= 1649 0
* 127 1602
+ 1651 1375
+ 1652 1379
* 17 1602
+ 1654 1382
+ 1655 1386
+ 1656 51
= 1653 1657
v n16
+ 1659 1124
= 59 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 1401
all 1665
imp 1658 1666
imp 1373 1667
imp 1650 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
spec 1413 1127 1468
spec 1675 991 1676
spec 1648 710 1677
spec 1622 142 1678
spec 1585 127 1679
spec 1556 17 1680
spec 1527 5 1681
spec 1498 1 1682
mp 1371 1683 1468
mp 1373 1684 1468
mp 1389 1685 1468
mp 1403 1472 1686
intro 1687
intro 1688
intro 1689
intro 1690
gen 1691
gen 1692
gen 1693
gen 1694
gen 1695
gen 1696
gen 1697
gen 1698
gen 1699
intro 1700
= 59 1390
imp 1702 89
all 1703
imp 1704 89
= 59 1124
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1705 1710
imp 1711 89
= 59 1127
imp 1713 89
all 1714
imp 1715 89
imp 995 89
imp 1716 1717
imp 1718 89
spec 1363 1 1468
+ 1508 1383
+ 1721 51
= 59 1722
imp 1723 89
all 1724
imp 1725 89
= 59 1721
imp 1727 89
all 1728
imp 1729 89
* 710 1424
+ 1731 1537
+ 1732 1483
= 70 1733
imp 1734 89
all 1735
imp 1736 89
+ 1733 5
= 70 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 291
imp 1737 1743
+ 1510 1005
+ 1483 1745
spec 691 1 1468
spec 690 1746 1747
spec 1744 51 1748
= 59 1383
imp 1750 89
all 1751
imp 1752 89
= 59 1508
imp 1754 89
all 1755
imp 1756 89
= 70 1732
imp 1758 89
all 1759
imp 1760 89
+ 1732 5
= 70 1762
imp 1763 89
all 1764
imp 1765 89
imp 291 1766
imp 1761 1767
spec 1368 1 1468
spec 1367 1483 1769
spec 1768 1745 1770
= 59 1507
imp 1772 89
all 1773
imp 1774 89
= 59 1506
imp 1776 89
all 1777
imp 1778 89
= 70 1731
imp 1780 89
all 1781
imp 1782 89
+ 1731 5
= 70 1784
imp 1785 89
all 1786
imp 1787 89
imp 291 1788
imp 1783 1789
spec 1367 1481 1769
spec 1790 1482 1791
* 1124 127
* 1390 1
= 1794 1567
spec 66 1124 1468
spec 1795 127 1796
= 70 1424
imp 1798 89
all 1799
imp 1800 89
* 1424 5
= 70 1802
imp 1803 89
all 1804
imp 1805 89
imp 1801 1806
spec 1057 1 1468
spec 1056 1124 1808
spec 1807 127 1809
mp 1705 1810 1468
subst 291 1793 1481 1797 1811
mp 1779 1792 1812
* 1127 142
= 1131 1539
spec 66 1127 1468
spec 1815 142 1816
= 70 1390
imp 1818 89
all 1819
imp 1820 89
* 1390 5
= 70 1822
imp 1823 89
all 1824
imp 1825 89
imp 1821 1826
spec 1056 1127 1808
spec 1827 142 1828
mp 1709 1829 1468
subst 291 1814 1482 1817 1830
mp 1775 1813 1831
mp 1757 1771 1832
= 59 1382
imp 1834 89
all 1835
imp 1836 89
= 59 1381
imp 1838 89
all 1839
imp 1840 89
= 70 1481
imp 1842 89
all 1843
imp 1844 89
+ 1481 5
= 70 1846
imp 1847 89
all 1848
imp 1849 89
imp 291 1850
imp 1845 1851
spec 1367 1510 1769
spec 1852 1005 1853
* 1127 1
= 1855 1509
spec 66 991 1468
spec 1856 5 1857
= 70 1124
imp 1859 89
all 1860
imp 1861 89
* 1124 5
= 70 1863
imp 1864 89
all 1865
imp 1866 89
imp 1862 1867
spec 1056 991 1808
spec 1868 5 1869
mp 1716 1870 1468
subst 291 1164 1510 1858 1871
mp 1841 1854 1872
= 1291 1484
spec 66 710 1468
spec 1874 17 1875
= 70 1127
imp 1877 89
all 1878
imp 1879 89
= 70 1142
imp 1881 89
all 1882
imp 1883 89
imp 1880 1884
spec 1056 710 1808
spec 1885 17 1886
mp 995 1887 1468
subst 291 1162 1005 1876 1888
mp 1837 1873 1889
mp 1753 1833 1890
mp 1730 1749 1891
+ 1375 1377
+ 1478 1893
+ 1746 51
= 59 1376
imp 1896 89
all 1897
imp 1898 89
= 59 1502
imp 1900 89
all 1901
imp 1902 89
+ 1530 1501
= 70 1904
imp 1905 89
all 1906
imp 1907 89
+ 1904 5
= 70 1909
imp 1910 89
all 1911
imp 1912 89
imp 291 1913
imp 1908 1914
spec 1367 1478 1769
spec 1915 1893 1916
= 59 1477
imp 1918 89
all 1919
imp 1920 89
= 59 1501
imp 1922 89
all 1923
imp 1924 89
= 70 1530
imp 1926 89
all 1927
imp 1928 89
+ 1530 5
= 70 1930
imp 1931 89
all 1932
imp 1933 89
imp 291 1934
imp 1929 1935
spec 1367 1477 1769
spec 1936 1374 1937
* 1124 142
spec 1795 142 1796
spec 1807 142 1809
mp 1705 1941 1468
subst 291 1939 1477 1940 1942
mp 1925 1938 1943
spec 1815 127 1816
spec 1827 127 1828
mp 1709 1946 1468
subst 291 1137 1374 1945 1947
mp 1921 1944 1948
mp 1903 1917 1949
= 59 1375
imp 1951 89
all 1952
imp 1953 89
= 59 1374
imp 1955 89
all 1956
imp 1957 89
= 70 1477
imp 1959 89
all 1960
imp 1961 89
+ 1477 5
= 70 1963
imp 1964 89
all 1965
imp 1966 89
imp 291 1967
imp 1962 1968
spec 1367 1375 1769
spec 1969 1377 1970
spec 1856 17 1857
spec 1868 17 1869
mp 1716 1973 1468
subst 291 1233 1375 1972 1974
mp 1958 1971 1975
spec 1874 5 1875
spec 1885 5 1886
mp 995 1978 1468
subst 291 711 1377 1977 1979
mp 1954 1976 1980
mp 1899 1950 1981
subst 291 1894 1895 1468 1982
mp 1726 1892 1983
mp 1038 1720 1984
intro 1985
mp 995 1468 1468
intro 1987
intro 1988
mp 1718 1468 1989
intro 1990
dne 1991
mp 995 1986 1992
intro 1993
mp 1716 1468 1468
intro 1995
intro 1996
mp 1718 1468 1997
intro 1998
dne 1999
mp 1716 1994 2000
intro 2001
= 1855 0
+ 1124 5
= 70 2004
imp 2005 89
all 2006
imp 2007 89
imp 291 89
imp 1862 2009
imp 2010 89
imp 2008 2011
imp 2003 2012
spec 1361 1 1468
spec 1360 991 2014
spec 2013 710 2015
mp 1476 2016 1468
mp 1400 2017 1468
mp 1719 2002 2018
intro 2019
mp 1709 1468 1468
intro 2021
intro 2022
mp 1711 1468 2023
intro 2024
dne 2025
mp 1709 2020 2026
intro 2027
mp 1705 1468 1468
intro 2029
intro 2030
mp 1711 1468 2031
intro 2032
dne 2033
mp 1705 2028 2034
intro 2035
= 1794 0
+ 1424 5
= 70 2038
imp 2039 89
all 2040
imp 2041 89
imp 1801 2009
imp 2043 89
imp 2042 2044
imp 2037 2045
spec 1360 1124 2014
spec 2046 1127 2047
mp 1474 2048 1468
mp 1395 2049 1468
mp 1712 2036 2050
intro 2051
intro 2052
gen 2053
intro 2054
intro 2055
intro 2056
gen 2057
gen 2058
gen 2059
gen 2060
gen 2061
gen 2062
gen 2063
gen 2064
mp 1414 1701 2065
intro 2066
= 746 1276
imp 2068 89
all 2069
imp 2070 89
= 746 17
imp 2072 89
all 2073
+ 142 127
= 713 2075
imp 2076 89
all 2077
imp 2078 89
* 142 8
= 2080 1276
spec 2077 8 1468
* 710 18
= 2083 1
+ 744 746
+ 1162 711
= 2086 1
= 712 143
refl 756
law 2089
subst 2088 746 17 1468 2090
+ 1 711
= 2086 2092
refl 2085
law 2094
subst 2093 744 127 1468 2095
subst 2087 756 1276 2091 2096
* 710 25
+ 1162 713
= 2098 2099
* 991 8
+ 1164 1291
= 2101 2102
all 2103
spec 74 142 1468
spec 2104 5 2105
spec 2100 1 2106
subst 2084 2085 1276 2097 2107
mp 2081 2082 2108
intro 2109
mp 2079 1468 2110
intro 2111
gen 2112
mp 2074 1468 2113
intro 2114
dne 2115
mp 2071 1468 2116
intro 2117
gen 2118
mp 333 1468 2119
intro 2120
dne 2121
intro 2122
intro 2123
gen 2124
gen 2125
gen 2126
mp 1369 2067 2127
intro 2128
spec 1099 1 1468
spec 1098 51 2130
mp 1038 2131 1468
spec 97 1 1468
mp 97 2132 2133
intro 2134
gen 2135
mp 1364 2129 2136
intro 2137
= 746 5
imp 2139 89
all 2140
imp 2141 89
= 25 17
refl 1
law 2144
subst 261 1 0 1468 2145
add0 5
law 2147
subst 2143 0 1 2146 2148
subst 2142 8 5 2149 1468
mp 334 1468 2150
spec 102 17 1468
subst 2142 0 1 2146 2152
mp 338 2151 2153
intro 2154
intro 2155
= 70 0
imp 2157 89
imp 207 2158
imp 977 2159
spec 1353 5 1468
spec 2160 1 2161
mp 293 2162 1468
mp 207 2163 1468
mp 99 2164 1468
intro 2165
dne 2166
mp 206 2156 2167
mp 1357 1468 2168
intro 2169
refl 5
law 2171
subst 515 5 0 1468 2172
subst 2142 0 5 2173 2152
mp 334 1468 2174
= 13 5
spec 3 1 1468
subst 2176 0 5 2173 2177
subst 2142 8 1 2178 1468
mp 338 2175 2179
intro 2180
mp 1357 1468 2181
intro 2182
mp 293 2170 2183
intro 2184
dne 2185
intro 2186
intro 2187
gen 2188
gen 2189
gen 2190
mp 1362 2138 2191
intro 2192
= 0 59
= 0 1
imp 2195 89
imp 302 2196
spec 204 0 1468
spec 2197 59 2198
= 298 163
imp 2200 89
all 2201
imp 2202 89
imp 302 2203
imp 622 2204
spec 1349 5 1468
spec 2205 1 2206
= 0 5
imp 2208 89
= 2 17
imp 2210 89
all 2211
imp 2212 89
imp 2196 302
imp 112 2214
spec 225 0 1468
spec 2215 5 2216
spec 112 5 1468
mp 2213 2217 2218
refl 0
law 2220
subst 206 0 5 1468 2221
mp 292 1468 2222
intro 2223
mp 2209 2219 2224
mp 443 2207 2225
spec 2215 1 2216
spec 112 1 1468
mp 112 2227 2228
subst 206 0 1 1468 2221
mp 206 1468 2230
intro 2231
mp 2196 2229 2232
mp 302 2226 2233
mp 1346 2199 2234
= 1 69
refl 59
law 2237
subst 2236 59 0 1468 2238
mp 2194 2235 2239
intro 2240
intro 2241
intro 2242
gen 2243
gen 2244
mp 1354 2193 2245
intro 2246
+ 350 1
= 2248 69
imp 2249 89
all 2250
imp 2251 89
= 2248 5
imp 2253 89
all 2254
imp 2255 89
imp 2256 302
imp 354 2257
imp 123 302
imp 443 2259
all 2260
spec 140 51 1468
spec 2261 350 2262
spec 2258 59 2263
= 51 350
= 51 1
imp 2266 302
spec 125 51 1468
spec 2267 350 2268
= 1 350
spec 56 51 1468
refl 350
law 2272
subst 2270 350 51 2271 2273
mp 2265 2269 2274
mp 354 2264 2275
= 2248 163
imp 2277 89
all 2278
imp 2279 89
imp 302 2280
imp 622 2281
* 51 17
+ 2283 1
= 2284 744
imp 2285 89
all 2286
imp 2287 89
imp 123 2288
imp 924 2289
all 2290
= 2284 163
imp 2292 89
all 2293
imp 2294 89
imp 123 2295
imp 622 2296
all 2297
all 2298
spec 172 51 1468
spec 2299 5 2300
spec 2291 51 2301
spec 2282 1 2302
mp 443 2303 1468
mp 302 2304 1468
mp 2252 2276 2305
intro 2306
intro 2307
gen 2308
gen 2309
mp 1350 2247 2310
intro 2311
+ 51 713
= 1219 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 812 2321
imp 2322 89
imp 2323 89
all 2324
= 55 51
imp 2326 89
all 2327
imp 2328 89
= 55 127
imp 2330 89
all 2331
imp 2332 89
imp 661 1038
imp 510 2334
all 2335
imp 2336 89
imp 2333 2337
imp 2338 89
imp 2339 89
imp 1034 2340
imp 2341 89
= 55 142
imp 2343 89
all 2344
imp 2345 89
imp 784 1038
imp 661 2347
all 2348
imp 2349 89
imp 2346 2350
imp 2351 89
imp 2352 89
imp 2333 2353
imp 2354 89
+ 1162 1164
+ 127 1291
= 2356 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 874 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 924 2370
imp 97 2371
imp 2355 2372
= 70 710
imp 2374 89
all 2375
imp 2376 89
imp 995 510
imp 784 2378
all 2379
imp 2380 89
imp 2377 2381
imp 2382 89
imp 2383 89
imp 1104 2384
imp 2385 89
= 298 710
imp 2387 89
all 2388
imp 2389 89
= 7 991
imp 2391 89
all 2392
imp 2393 89
+ 1233 1142
+ 127 1855
= 2395 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2394 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2390 2409
imp 291 2410
imp 2386 2411
all 2412
imp 995 1109
all 2414
imp 2415 89
imp 1108 2416
imp 2417 89
imp 2418 89
imp 2377 2419
imp 2420 89
* 1127 17
+ 2422 711
= 2423 714
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 812 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 622 2436
imp 291 2437
imp 2421 2438
all 2439
all 2440
spec 1253 5 1468
spec 2441 17 2442
spec 2413 51 2443
spec 2373 51 2444
imp 661 552
all 2446
imp 661 1039
all 2448
imp 2449 89
imp 97 2450
imp 2451 89
imp 2452 89
imp 2333 2453
imp 2454 89
imp 2447 2455
spec 1049 5 1468
spec 2456 17 2457
mp 1091 2458 1468
mp 2342 2445 2459
spec 97 51 1468
mp 2329 2460 2461
+ 470 1087
= 127 2463
imp 2447 924
imp 2464 2465
= 142 1088
imp 554 2390
imp 2467 2468
all 2469
spec 1273 17 1468
spec 2470 5 2471
spec 2466 1 2472
mp 1089 2473 1468
mp 554 2474 1468
mp 622 2462 2475
+ 1325 1164
+ 0 1291
= 2477 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
* 813 813
+ 2489 51
+ 2490 711
= 2491 1327
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
spec 2486 59 1468
* 161 161
+ 2500 2489
+ 2501 711
= 2502 1327
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
+ 2501 713
= 2491 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
* 865 865
+ 2518 51
+ 2519 1164
* 1139 1139
+ 2521 2518
+ 2522 1291
= 2520 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
+ 2522 1164
= 2531 1301
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
= 2520 1301
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2538 2545
imp 2530 2546
* 1372 1372
+ 2548 51
+ 2549 1142
= 2550 2396
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
+ 127 1142
+ 17 1855
= 2558 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
= 2550 2559
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2566 2573
imp 2557 2574
all 2575
* 70 70
* 59 59
+ 2577 2578
+ 142 1863
+ 127 1131
= 2580 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
+ 127 1863
+ 17 1131
= 2589 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
= 2580 2590
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2597 2604
imp 2588 2605
all 2606
all 2607
+ 2578 51
spec 742 127 1468
spec 2608 2609 2610
spec 2576 2579 2611
spec 2547 0 2612
+ 2490 713
= 2502 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
+ 17 1164
= 2622 2523
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2538 2629
+ 17 1142
= 2631 2396
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2566 2638
all 2639
spec 766 127 1468
spec 2640 2579 2641
spec 2630 2609 2642
+ 51 2578
* 69 69
+ 51 2645
= 2646 1
* 1 365
* 1 2648
+ 51 2649
+ 2645 51
= 1 2651
= 2651 1
+ 2649 51
* 5 470
* 5 2655
+ 2656 1
+ 1 2656
= 2657 2658
spec 15 2649 1468
spec 2659 51 2660
+ 1 51
= 2651 2662
= 2645 1
* 64 64
* 5 17
* 2666 2666
= 2667 1
* 5 64
* 1 2669
* 17 2666
* 5 2671
= 2672 59
= 2671 1
* 64 5
* 2666 1
* 5 70
= 2676 2677
spec 86 1 1468
spec 85 5 2679
spec 2678 5 2680
* 59 5
* 69 17
* 1 17
= 2683 2684
= 70 2684
spec 66 5 1468
spec 2686 1 2687
refl 2682
law 2689
subst 2685 59 64 2688 2690
= 1 2683
* 163 1
* 127 59
= 2693 2694
all 2695
spec 86 5 1468
spec 2696 1 2697
spec 84 5 2698
subst 2692 2682 2669 2699 2690
subst 2674 2682 2675 2691 2700
subst 2674 2675 2648 2681 2701
refl 2670
law 2703
subst 2673 2669 2648 2702 2704
spec 2678 64 2680
subst 2668 2670 2649 2705 2706
* 64 59
* 2666 69
= 2709 2676
refl 2708
law 2711
subst 2710 59 64 2688 2712
* 1 69
= 2645 2714
refl 2578
law 2716
subst 2715 59 64 2688 2717
subst 2664 2708 2665 2713 2718
subst 2664 2665 2649 2707 2719
refl 2609
law 2721
subst 2663 2578 2649 2720 2722
subst 2653 2654 2650 2661 2723
subst 2652 2609 2650 2724 2722
= 2646 298
refl 2644
law 2727
subst 2726 2578 2649 2720 2728
subst 2647 2650 2609 2725 2729
+ 51 2518
+ 2731 1291
= 2622 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
refl 2579
law 2740
+ 2500 711
= 2742 2313
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
+ 2521 1164
+ 51 1291
= 2750 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
+ 2521 17
+ 2759 1164
+ 51 17
+ 2761 1291
= 2760 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2758 2769
* 991 142
* 2771 2771
+ 2772 1142
= 2773 2396
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
+ 2772 17
+ 2781 1142
+ 1276 1855
= 2782 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2780 2790
all 2791
+ 148 1863
+ 1276 1131
= 2793 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2588 2801
all 2802
all 2803
spec 1288 127 1468
spec 2804 2577 2805
spec 2792 51 2806
spec 2770 2578 2807
= 2750 1301
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
+ 350 1291
= 2622 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
refl 2577
law 2824
= 1309 2751
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
= 1309 1301
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
+ 2283 1291
= 2750 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2839 2847
imp 2832 2848
+ 2771 1142
+ 51 1855
= 2850 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
* 2771 127
+ 2859 1142
+ 2283 1855
= 2860 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2566 2868
imp 2858 2869
all 2870
* 1127 710
+ 2872 1863
+ 142 1131
= 2873 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
* 2872 127
+ 2882 1863
+ 161 1131
= 2883 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2597 2891
imp 2881 2892
all 2893
all 2894
+ 710 1822
+ 142 1794
= 2896 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
+ 127 1822
+ 17 1794
= 2905 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
+ 1139 1822
+ 161 1794
= 2914 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2913 2922
imp 2904 2923
all 2924
all 2925
all 2926
spec 1323 127 1468
spec 2927 70 2928
spec 2895 51 2929
spec 2871 70 2930
spec 2849 51 2931
mp 2320 2932 1468
mp 2320 2933 1468
subst 2823 2577 2577 2825 2934
subst 2815 350 51 2271 2935
mp 2749 2808 2936
subst 2739 2579 2579 2741 2937
subst 2538 2644 2609 2730 2938
mp 2621 2643 2939
mp 2517 2613 2940
* 163 163
+ 2942 2645
= 746 2943
imp 2944 89
all 2945
imp 2946 89
= 713 5
imp 2948 89
all 2949
imp 2950 89
= 2622 2478
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2951 2958
spec 779 127 1468
spec 2959 2579 2960
* 127 1087
= 2962 2579
spec 2945 1087 1468
* 142 365
= 2965 1
+ 470 365
* 2967 1087
* 127 127
+ 2969 470
* 2970 365
= 2971 1
* 1 470
* 1 2973
+ 2649 2974
= 1 2943
= 2943 1
+ 2974 2649
* 5 2969
* 5 2979
+ 2980 1
+ 1 2980
= 2981 2982
spec 15 2974 1468
spec 2983 2649 2984
+ 2974 2578
+ 2980 2645
= 2987 2981
refl 2986
law 2989
subst 2988 2578 2649 2720 2990
+ 1 2645
= 2943 2992
= 2942 1
* 2684 2684
* 5 127
* 2996 2996
= 2997 1
* 17 2684
* 1 2999
* 127 2996
* 5 3001
= 3002 59
= 3001 1
* 2684 17
* 2996 1
* 5 330
= 3006 3007
spec 85 17 2679
spec 3008 17 3009
* 70 17
* 163 127
* 1 127
= 3012 3013
= 330 3013
spec 66 17 1468
spec 3015 1 3016
refl 3011
law 3018
subst 3014 70 2684 3017 3019
= 1 3012
* 744 1
* 142 59
= 3022 3023
all 3024
spec 86 17 1468
spec 3025 1 3026
spec 2695 17 3027
subst 3021 3011 2999 3028 3019
subst 3004 3011 3005 3020 3029
subst 3004 3005 2973 3010 3030
refl 3000
law 3032
subst 3003 2999 2973 3031 3033
spec 3008 2684 3009
subst 2998 3000 2974 3034 3035
* 2684 70
* 2996 163
= 3038 3006
refl 3037
law 3040
subst 3039 70 2684 3017 3041
* 1 163
= 2942 3043
subst 3044 70 2684 3017 2825
subst 2994 3037 2995 3042 3045
subst 2994 2995 2974 3036 3046
subst 2993 2577 2974 3047 2741
subst 2977 2986 2978 2991 3048
subst 2977 2978 2975 2985 3049
subst 2976 2579 2975 3050 2741
+ 365 470
* 3052 1087
+ 470 2969
* 3054 365
= 3055 1
* 365 1087
* 470 1087
+ 3057 3058
* 470 365
* 2969 365
+ 3060 3061
= 3062 1
+ 2649 3058
+ 2656 3061
= 3065 2657
= 3061 1
* 1 2684
* 17 3068
* 5 2996
* 127 3070
= 3071 1
* 70 2684
* 163 2996
* 1 2996
= 3074 3075
refl 3073
law 3077
subst 3076 70 2684 3017 3078
= 1 3074
spec 2695 2684 3027
subst 3080 3073 3069 3081 3078
subst 3072 3073 2995 3079 3082
subst 3072 2995 3000 3035 3083
subst 3072 3000 2974 3034 3084
* 17 1087
* 17 3086
* 127 365
* 127 3088
= 3089 330
= 3088 1
* 1 70
* 5 163
= 3093 59
refl 3092
law 3095
subst 3094 70 2684 3017 3096
* 2684 1
spec 3008 1 3009
* 70 1
* 163 5
= 3101 64
refl 3100
law 3103
subst 3102 70 2684 3017 3104
= 1 3101
spec 2695 1 3027
subst 3106 3100 3086 3107 3104
subst 3091 3100 3098 3105 3108
subst 3091 3098 3092 3099 3109
subst 3091 3092 3068 3097 3110
refl 3087
law 3112
subst 3090 3086 3068 3111 3113
* 2969 1
* 127 330
= 3115 3116
spec 3025 17 3026
spec 3117 1087 3118
subst 3067 3087 3069 3114 3119
subst 3067 3069 2974 3085 3120
refl 3064
law 3122
subst 3066 3058 2974 3121 3123
+ 1 3061
= 3062 3125
= 3060 1
* 1 64
* 5 3128
* 5 2666
* 17 3130
= 3131 1
* 59 64
* 69 2666
* 1 2666
= 3134 3135
refl 3133
law 3137
subst 3136 59 64 2688 3138
= 1 3134
spec 84 64 2698
subst 3140 3133 3129 3141 3138
subst 3132 3133 2665 3139 3142
subst 3132 2665 2670 2706 3143
subst 3132 2670 2649 2705 3144
* 5 1087
* 5 3146
* 17 365
* 17 3148
= 3149 70
= 3148 1
* 1 59
* 5 69
= 3153 59
refl 3152
law 3155
subst 3154 59 64 2688 3156
* 64 1
spec 2678 1 2680
* 59 1
* 69 5
= 3161 64
refl 3160
law 3163
subst 3162 59 64 2688 3164
= 1 3161
spec 84 1 2698
subst 3166 3160 3146 3167 3164
subst 3151 3160 3158 3165 3168
subst 3151 3158 3152 3159 3169
subst 3151 3152 3128 3157 3170
refl 3147
law 3172
subst 3150 3146 3128 3171 3173
* 470 1
* 17 70
= 3175 3176
spec 2696 5 2697
spec 3177 1087 3178
subst 3127 3147 3129 3174 3179
subst 3127 3129 2649 3145 3180
refl 3059
law 3182
subst 3126 3057 2649 3181 3183
subst 3063 3064 2975 3124 3184
* 3054 1
+ 3175 3115
= 3186 3187
+ 2969 5
* 3189 1
+ 3115 59
= 3190 3191
all 3192
spec 80 365 1468
spec 3193 470 3194
spec 3188 1087 3195
subst 3056 3059 2975 3185 3196
= 2971 2648
+ 2969 1
+ 1 2969
= 3199 3200
spec 15 470 1468
spec 3201 365 3202
refl 2968
law 3204
subst 3198 2967 3052 3203 3205
subst 2972 3053 2975 3197 3206
subst 2972 2975 2579 3051 3207
= 2648 2971
= 1 142
refl 127
law 3211
subst 3210 127 2967 1468 3212
subst 3209 2967 127 3213 3205
subst 2966 2968 2579 3208 3214
mp 2963 2964 3215
intro 3216
mp 2947 2961 3217
mp 2509 2941 3218
mp 2498 2499 3219
intro 3220
intro 3221
mp 2320 1468 1468
intro 3223
intro 3224
mp 2322 1468 3225
intro 3226
dne 3227
mp 2320 3222 3228
intro 3229
mp 812 1468 1468
intro 3231
intro 3232
mp 2322 1468 3233
intro 3234
dne 3235
mp 812 3230 3236
intro 3237
mp 2323 3238 1468
mp 2488 1468 3239
intro 3240
gen 3241
mp 2325 2476 3242
intro 3243
dne 3244
intro 3245
imp 784 259
imp 661 3247
all 3248
imp 2447 3249
imp 2464 3250
imp 995 259
imp 510 3252
all 3253
imp 554 3254
imp 2467 3255
all 3256
spec 1095 17 1468
spec 3257 5 3258
spec 3251 1 3259
mp 1089 3260 1468
mp 554 3261 1468
mp 1091 3246 3262
intro 3263
intro 3264
gen 3265
gen 3266
gen 3267
mp 1342 2312 3268
intro 3269
+ 865 1164
= 3271 1310
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
+ 865 1291
= 1309 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
+ 1372 1855
= 2850 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
+ 1372 1142
= 3295 2559
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
= 2850 2559
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3302 3309
imp 3294 3310
= 2873 2581
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 2873 2590
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 2597 3325
imp 3318 3326
all 3327
+ 142 1822
+ 127 1794
= 3329 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 3329 2906
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 2913 3344
imp 3337 3345
all 3346
all 3347
spec 742 142 1468
spec 3348 163 3349
spec 3328 69 3350
spec 3311 70 3351
+ 991 1142
+ 710 1855
= 3353 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
+ 1162 1855
= 2395 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3361 3369
+ 1127 1863
= 3371 2581
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
+ 2422 1863
+ 813 1131
= 3379 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3378 3387
all 3388
+ 161 1822
+ 813 1794
= 3390 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3337 3398
all 3399
all 3400
spec 1231 142 1468
spec 3401 127 3402
spec 3389 17 3403
spec 3370 5 3404
mp 1299 3405 1468
mp 3286 3352 3406
+ 142 1142
= 3408 2396
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
+ 1010 1142
+ 1015 1855
= 3416 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3415 3424
+ 710 1863
= 3426 2581
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
+ 1005 1863
+ 1015 1131
= 3434 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3433 3442
all 3443
+ 1010 1822
+ 1015 1794
= 3445 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3337 3453
all 3454
all 3455
spec 1217 142 1468
spec 3456 5 3457
spec 3444 1 3458
spec 3425 17 3459
mp 1308 3460 1468
mp 3278 3407 3461
intro 3462
intro 3463
gen 3464
gen 3465
gen 3466
gen 3467
gen 3468
mp 1324 3270 3469
intro 3470
+ 710 127
+ 3472 1164
+ 2075 1291
= 3473 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
+ 991 142
+ 3482 1142
+ 1416 1855
= 3483 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
+ 3472 1233
= 3492 3474
imp 3493 89
all 3494
imp 3495 89
spec 3489 5 1468
spec 3494 1 1468
= 3492 1
+ 712 17
+ 710 1233
+ 3501 127
= 3502 1
+ 714 17
+ 142 1164
+ 3505 127
= 3506 1
+ 17 127
+ 1384 3508
+ 2075 1164
= 1 3510
= 3510 1
+ 3508 1384
+ 127 142
+ 3514 1510
= 3515 1
+ 1384 127
+ 17 3517
+ 1510 1
+ 127 3519
+ 1510 128
= 3520 3521
+ 142 8
+ 5 143
= 3523 3524
all 3525
spec 34 17 1468
spec 3526 1384 3527
spec 3522 127 3528
+ 127 1384
+ 17 3530
+ 142 1510
+ 127 3532
= 3533 128
+ 1 142
= 143 3535
spec 15 127 1468
spec 3536 1384 3537
refl 3531
law 3539
subst 3534 3530 3517 3538 3540
+ 3514 1
+ 127 143
= 3542 3543
+ 142 5
+ 3545 1
= 3546 3523
all 3547
spec 23 17 1468
spec 3548 127 3549
spec 3544 1384 3550
subst 3516 3531 3518 3541 3551
subst 3516 3518 3509 3529 3552
+ 3508 713
+ 3514 1164
= 3555 3542
spec 1874 1 1875
refl 3554
law 3558
subst 3556 713 1384 3557 3559
+ 1 1164
= 3510 3561
spec 3536 17 3537
refl 1277
law 3564
subst 3562 1276 3508 3563 3565
subst 3512 3554 3513 3560 3566
subst 3512 3513 3509 3553 3567
subst 3511 1277 3509 3568 3565
+ 3517 17
+ 1510 142
+ 3571 127
= 3572 1
+ 1384 1276
+ 1510 2075
= 3575 3519
refl 3574
law 3577
subst 3576 1276 3508 3563 3578
+ 3571 1
+ 1510 143
= 3580 3581
+ 1381 5
+ 3583 1
+ 1381 8
= 3584 3585
all 3586
spec 23 1384 1468
spec 3587 127 3588
spec 3582 17 3589
subst 3573 3574 3509 3579 3590
+ 1 127
= 3506 3592
= 3505 1
= 3505 143
refl 714
law 3596
subst 3595 713 1384 3557 3597
subst 3594 3530 3517 3538 3598
refl 3504
law 3600
subst 3593 714 3517 3599 3601
subst 3507 3570 3509 3591 3602
subst 3507 3509 1277 3569 3603
= 3502 3592
refl 3500
law 3606
subst 3605 712 714 1468 3607
subst 3503 3504 1277 3604 3608
+ 17 142
+ 1377 3610
= 1 3502
+ 1377 142
+ 3613 17
+ 1375 710
+ 3615 127
= 3616 1
+ 1377 148
+ 1375 3472
+ 1375 1
= 3619 3620
+ 710 1
+ 1 710
= 3622 3623
spec 15 142 1468
spec 3624 17 3625
refl 3618
law 3627
subst 3621 148 3610 3626 3628
+ 3615 1
+ 1375 3622
= 3630 3631
+ 1374 5
+ 3633 1
+ 1374 8
= 3634 3635
all 3636
spec 23 1377 1468
spec 3637 142 3638
spec 3632 17 3639
subst 3617 3618 3611 3629 3640
= 3501 1
+ 142 1377
spec 3624 1377 3625
= 3501 3622
refl 712
law 3646
subst 3645 711 1377 1977 3647
subst 3642 3643 3613 3644 3648
subst 3605 712 3613 3649 3607
subst 3503 3614 3611 3641 3650
subst 3612 3500 3611 3651 3607
+ 3610 1377
+ 127 710
+ 3654 1375
= 3655 1
+ 17 3613
+ 127 3620
+ 1375 128
= 3658 3659
spec 3526 1377 3527
spec 3660 142 3661
+ 17 3643
+ 710 1375
+ 127 3664
= 3665 128
refl 3663
law 3667
subst 3666 3643 3613 3644 3668
+ 3654 1
+ 127 3622
= 3670 3671
spec 3548 142 3549
spec 3672 1377 3673
subst 3656 3663 3657 3669 3674
subst 3656 3657 3611 3662 3675
+ 3610 711
+ 3654 1233
= 3678 3670
refl 3677
law 3680
subst 3679 711 1377 1977 3681
+ 1 1233
= 3492 3683
refl 1275
law 3685
subst 3684 148 3610 3626 3686
subst 3499 3677 3653 3682 3687
subst 3499 3653 3611 3676 3688
subst 3499 3611 3500 3652 3689
subst 3499 3500 1277 3609 3690
mp 1278 3498 3691
intro 3692
mp 3496 3497 3693
intro 3694
mp 3491 1468 3695
intro 3696
gen 3697
mp 717 1468 3698
intro 3699
dne 3700
mp 3481 1468 3701
intro 3702
gen 3703
mp 720 1468 3704
intro 3705
dne 3706
intro 3707
gen 3708
gen 3709
gen 3710
gen 3711
mp 1289 3471 3712
intro 3713
= 0 17
imp 3715 89
= 2 127
imp 3717 89
all 3718
imp 3719 89
spec 2215 17 2216
spec 112 17 1468
mp 3720 3721 3722
imp 258 1266
all 3724
subst 2447 1 0 1468 1468
subst 3725 5 0 1468 3726
mp 1268 1468 3727
intro 3728
mp 206 1468 1468
intro 3730
intro 3731
mp 1261 1468 3732
intro 3733
dne 3734
mp 206 3729 3735
intro 3736
mp 292 1468 1468
intro 3738
intro 3739
mp 1261 1468 3740
intro 3741
dne 3742
mp 292 3737 3743
intro 3744
= 0 2463
imp 616 207
imp 3747 89
imp 3746 3748
spec 1264 5 1468
spec 3749 1 3750
refl 17
law 3752
subst 617 17 0 1468 3753
subst 2195 17 1088 1468 3754
mp 1260 3751 3755
mp 1262 3745 3756
intro 3757
subst 206 0 17 1468 2221
mp 616 3758 3759
intro 3760
mp 3716 3723 3761
intro 3762
intro 3763
gen 3764
gen 3765
gen 3766
mp 1274 3714 3767
intro 3768
= 0 51
= 298 51
imp 3771 89
all 3772
imp 3773 89
spec 2197 51 2198
spec 578 0 1468
mp 3774 3775 3776
imp 49 89
all 3778
imp 3779 89
spec 1267 0 1468
spec 92 0 1468
mp 3780 3781 3782
mp 3780 3783 3782
mp 3770 3777 3784
intro 3785
mp 1269 3769 3786
intro 3787
= 25 0
imp 3789 89
all 3790
imp 3791 89
= 8 127
imp 3793 89
all 3794
imp 3795 89
imp 3796 881
imp 136 3797
spec 229 5 1468
spec 3798 0 3799
= 471 0
imp 3801 89
all 3802
imp 3803 89
= 25 470
imp 3805 89
all 3806
imp 3807 89
= 128 2969
imp 3809 89
all 3810
imp 3811 89
= 3199 5
imp 3813 89
all 3814
imp 3815 89
imp 3816 136
imp 3812 3817
= 143 17
imp 3819 89
all 3820
imp 3821 89
= 143 5
imp 3823 89
all 3824
imp 3825 89
imp 123 3826
imp 3822 3827
all 3828
spec 140 5 1468
spec 3829 365 3830
spec 3818 0 3831
spec 1258 5 1468
mp 3808 3832 3833
+ 2967 1
= 3835 0
imp 3836 89
all 3837
imp 3838 89
= 471 2967
imp 3840 89
all 3841
imp 3842 89
= 3199 2970
imp 3844 89
all 3845
imp 3846 89
+ 2970 1
= 3848 5
imp 3849 89
all 3850
imp 3851 89
imp 3852 3816
imp 3847 3853
* 142 142
+ 3855 1
= 3856 17
imp 3857 89
all 3858
imp 3859 89
= 3856 5
imp 3861 89
all 3862
imp 3863 89
imp 123 3864
imp 3860 3865
all 3866
spec 140 365 1468
spec 3867 1088 3868
spec 3854 0 3869
= 1088 1088
spec 3841 1087 1468
refl 1088
law 3873
mp 3871 3872 3874
intro 3875
mp 3843 3870 3876
= 1088 0
= 2967 1
imp 3879 3852
spec 125 1088 1468
spec 3880 0 3881
subst 206 0 1088 1468 2221
subst 3879 1088 0 3883 3874
mp 3878 3882 3884
mp 3839 3877 3885
mp 3804 3834 3886
mp 3792 3800 3887
mp 2213 3888 2218
mp 292 1468 3889
spec 229 1 1468
spec 228 0 3891
= 374 0
imp 3893 89
all 3894
imp 3895 89
= 471 5
imp 3897 89
all 3898
imp 3899 89
imp 3900 123
imp 3808 3901
spec 140 1 1468
spec 139 1087 3903
spec 3902 0 3904
spec 1258 1 1468
mp 1258 3905 3906
+ 3052 1
= 3908 0
imp 3909 89
all 3910
imp 3911 89
= 374 3052
imp 3913 89
all 3914
imp 3915 89
= 471 3054
imp 3917 89
all 3918
imp 3919 89
+ 3054 1
= 3921 5
imp 3922 89
all 3923
imp 3924 89
imp 3925 3900
imp 3920 3926
= 3199 17
imp 3928 89
all 3929
imp 3930 89
imp 123 3816
imp 3931 3932
all 3933
+ 1087 365
spec 140 1087 1468
spec 3934 3935 3936
spec 3927 0 3937
= 3935 3935
spec 3914 365 1468
refl 3935
law 3941
mp 3939 3940 3942
intro 3943
mp 3916 3938 3944
= 3935 0
= 3052 1
imp 3947 3925
spec 125 3935 1468
spec 3948 0 3949
= 1 2967
+ 1 470
= 471 3952
spec 15 365 1468
spec 3953 1087 3954
subst 3951 1088 3935 3955 3874
subst 3947 1088 0 3883 3956
mp 3946 3950 3957
mp 3912 3945 3958
mp 3896 3907 3959
mp 560 3892 3960
mp 112 3961 2228
mp 206 3890 3962
intro 3963
intro 3964
gen 3965
gen 3966
mp 1265 3788 3967
intro 3968
* 5 51
+ 3970 1
= 3971 365
imp 3972 89
all 3973
imp 3974 89
= 8 3970
imp 3976 89
all 3977
imp 3978 89
* 17 51
= 25 3980
imp 3981 89
all 3982
imp 3983 89
+ 3980 1
= 3985 5
imp 3986 89
all 3987
imp 3988 89
imp 3989 123
imp 3984 3990
spec 139 52 3903
spec 3991 1087 3992
= 1 52
spec 125 1 1468
spec 124 52 3995
= 1 3970
spec 53 1 1468
refl 52
law 3999
subst 3997 52 1 3998 4000
mp 3994 3996 4001
mp 3979 3993 4002
= 3985 470
imp 4004 89
all 4005
imp 4006 89
imp 3900 3989
imp 4007 4008
* 127 51
+ 4010 1
= 4011 17
imp 4012 89
all 4013
imp 4014 89
= 4011 5
imp 4016 89
all 4017
imp 4018 89
imp 123 4019
imp 4015 4020
all 4021
spec 140 52 1468
spec 4022 1087 4023
spec 4009 1087 4024
imp 2143 89
all 4026
imp 4027 89
= 3985 69
imp 4029 89
all 4030
imp 4031 89
imp 302 4032
imp 4028 4033
= 128 127
imp 4035 89
all 4036
imp 4037 89
= 814 163
imp 4039 89
all 4040
imp 4041 89
imp 123 4042
imp 4038 4043
all 4044
spec 172 1 1468
spec 171 1 4046
spec 4045 51 4047
spec 4034 1 4048
spec 107 1 1468
mp 107 4049 4050
mp 302 4051 2233
mp 3975 4025 4052
= 1087 1087
= 365 1
imp 4055 3900
spec 125 1087 1468
spec 4056 1087 4057
refl 1087
law 4059
mp 4054 4058 4060
mp 378 4053 4061
mp 3975 4003 4062
mp 1258 1468 4063
intro 4064
= 1 1087
spec 124 1087 3995
= 1 344
mul0 0
law 4069
refl 344
law 4071
subst 4068 344 0 4070 4072
subst 4066 0 1 2146 4073
mp 4066 4067 4074
mp 1258 1468 4075
intro 4076
mp 207 4065 4077
intro 4078
dne 4079
gen 4080
mp 1259 3969 4081
intro 4082
+ 2422 1164
= 4084 1292
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 874 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
+ 710 1291
= 4084 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 995 258
imp 1716 4108
all 4109
imp 4110 89
imp 784 4111
imp 4112 89
imp 4113 89
imp 995 4114
imp 4115 89
+ 1129 1142
= 4117 2396
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 2390 4127
imp 4116 4128
imp 1709 662
all 4130
imp 4131 89
imp 258 4132
imp 4133 89
imp 4134 89
imp 1716 4135
imp 4136 89
* 1390 17
+ 4138 744
= 4139 756
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 443 4149
imp 4137 4150
all 4151
spec 1203 142 1468
spec 4152 127 4153
spec 4129 17 4154
mp 1004 4155 1468
mp 924 4156 1468
= 4117 3354
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 2394 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
= 710 0
= 1 2666
imp 4171 4172
= 298 991
imp 4174 89
all 4175
imp 4176 89
+ 1291 5
= 4178 1015
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 2394 4183
imp 4184 89
imp 4177 4185
imp 4186 89
imp 4173 4187
imp 4188 89
imp 4189 89
all 4190
= 1 1015
imp 292 4192
* 127 142
= 641 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 317 4199
imp 4200 89
imp 443 4201
imp 4202 89
imp 4193 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
spec 656 64 1468
spec 4208 142 4209
= 7 1127
imp 4211 89
all 4212
imp 4213 89
+ 4138 1863
+ 991 1131
= 4215 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4214 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
spec 4227 1 1468
mp 4186 1468 1468
intro 4231
intro 4232
mp 4188 1468 4233
intro 4234
dne 4235
mp 4177 4236 1468
mp 2394 1468 1468
intro 4238
intro 4239
mp 4184 4237 4240
intro 4241
dne 4242
mp 2394 1468 4243
* 1124 4194
+ 4245 1142
= 4246 3354
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
+ 4245 1855
= 4117 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
* 1390 127
+ 4262 1863
* 142 710
* 1390 4264
+ 4265 1131
= 4263 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
+ 4265 1863
= 4274 2590
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
= 4263 2590
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4281 4288
imp 4273 4289
+ 1588 1822
= 4291 3330
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
= 4291 2906
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 2913 4305
imp 4298 4306
all 4307
* 991 2666
+ 142 1802
* 1424 1
+ 127 4311
= 4310 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
+ 127 1802
+ 17 4311
= 4320 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
= 4310 4321
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4328 4335
imp 4319 4336
all 4337
all 4338
spec 742 710 1468
spec 4339 1291 4340
spec 4308 4309 4341
spec 4290 127 4342
+ 4194 1855
= 2631 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
+ 4264 1131
= 2589 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
+ 1015 1863
* 17 4264
+ 4361 1131
= 4360 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4359 4369
+ 1010 1802
+ 1015 4311
= 4371 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4319 4379
all 4380
all 4381
spec 1217 710 1468
spec 4382 1 4383
spec 3455 2666 4384
spec 4370 991 4385
= 991 0
imp 4387 4192
= 298 1127
imp 4389 89
all 4390
imp 4391 89
+ 1855 5
= 4393 4194
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4214 4398
imp 4399 89
imp 4392 4400
imp 4401 89
imp 4388 4402
imp 4403 89
+ 17 1863
= 4405 4352
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4404 4412
= 1 4194
imp 292 4414
= 641 4264
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 317 4420
imp 4421 89
imp 443 4422
imp 4423 89
imp 4415 4424
imp 4425 89
* 710 991
+ 4427 330
= 698 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4426 4435
all 4436
spec 916 2666 1468
spec 4437 710 4438
spec 4413 1 4439
mp 4189 4440 1468
mp 4351 4386 4441
mp 4261 4343 4442
+ 2872 1131
= 4405 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
* 1164 17
* 2422 127
= 4453 1
* 5 1375
* 1127 1015
= 1 4456
= 4456 1
* 5 1233
* 17 1137
= 4460 70
refl 4459
law 4462
subst 4461 1233 1375 1972 4463
* 1510 17
* 1381 1
* 17 1855
= 4466 4467
spec 2696 991 2697
spec 4468 17 4469
= 4453 3013
refl 4452
law 4472
subst 4471 1164 1510 1858 4473
= 1 4453
* 2422 1
* 1127 70
= 4476 4477
* 1863 1
* 1124 59
= 4479 4480
all 4481
spec 86 991 1468
spec 4482 5 4483
spec 4478 17 4484
subst 4475 4452 4309 4485 4473
subst 4458 4452 4465 4474 4486
subst 4458 4465 4459 4470 4487
subst 4458 4459 4455 4464 4488
refl 4309
law 4490
subst 4457 4309 4455 4489 4491
* 1381 127
= 4493 1
subst 4494 4459 4455 4464 4470
subst 4454 4465 4455 4495 4474
subst 4454 4455 4309 4492 4496
+ 1793 1142
+ 991 1855
= 4498 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
* 1390 142
+ 4507 1863
+ 1127 1131
= 4508 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
* 4507 17
+ 4517 1863
+ 2422 1131
= 4518 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4516 4526
* 1424 710
+ 4528 1822
= 4529 3330
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
* 4528 17
+ 4537 1822
= 4538 3391
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4536 4545
all 4546
+ 161 1802
+ 813 4311
= 4548 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4319 4556
all 4557
all 4558
spec 1231 710 1468
spec 4559 1164 4560
spec 4547 142 4561
spec 4527 17 4562
mp 4506 4563 1468
subst 4451 4452 4309 4497 4564
subst 4281 161 127 1468 4565
mp 4253 4443 4566
mp 4164 4244 4567
intro 4568
mp 4167 4230 4569
intro 4570
mp 4229 1468 4571
intro 4572
gen 4573
mp 4191 4210 4574
intro 4575
dne 4576
mp 4170 1468 4577
intro 4578
gen 4579
mp 4107 4157 4580
intro 4581
dne 4582
mp 4097 1468 4583
intro 4584
gen 4585
mp 290 1468 4586
intro 4587
dne 4588
intro 4589
intro 4590
intro 4591
gen 4592
gen 4593
gen 4594
gen 4595
mp 1254 4083 4596
intro 4597
* 991 813
+ 1139 4599
= 4600 3279
imp 4601 89
all 4602
imp 4603 89
spec 3292 69 1468
* 710 69
+ 161 4606
* 710 70
+ 813 4608
= 4607 4609
spec 4602 70 1468
= 4600 1
* 712 17
* 3501 127
= 4614 1
* 714 17
* 3505 127
= 4617 1
* 1 1005
+ 4619 1015
* 991 163
+ 865 4621
= 1 4622
= 4622 1
+ 1015 4619
+ 4194 1
+ 1 4194
= 4626 4627
spec 15 1015 1468
spec 4628 4619 4629
+ 1015 4608
+ 4194 4621
= 4632 4626
= 4621 1
* 710 2684
* 991 2996
= 4636 1
* 1 1162
* 5 1161
= 4639 59
refl 4638
law 4641
subst 4640 1162 1005 1876 4642
* 1384 17
* 1510 1
* 5 1291
= 4645 4646
spec 85 710 2679
spec 4647 17 4648
* 713 17
* 1164 127
= 4651 3013
refl 4650
law 4653
subst 4652 713 1384 3557 4654
= 1 4651
* 1164 1
* 991 59
= 4657 4658
* 1142 1
* 1127 59
= 4660 4661
all 4662
spec 86 710 1468
spec 4663 1 4664
spec 4659 17 4665
subst 4656 4650 4635 4666 4654
subst 4637 4650 4644 4655 4667
subst 4637 4644 4638 4649 4668
subst 4637 4638 4619 4643 4669
= 4621 1291
refl 4608
law 4672
subst 4671 70 2684 3017 4673
subst 4634 4635 4619 4670 4674
refl 4631
law 4676
subst 4633 4608 4619 4675 4677
+ 1 4621
= 4622 4679
= 746 1378
spec 66 127 1468
spec 4681 17 4682
refl 4609
law 4684
subst 4680 813 1015 4683 4685
subst 4624 4631 4625 4678 4686
subst 4624 4625 4620 4630 4687
subst 4623 4609 4620 4688 4685
* 3517 17
* 3571 127
= 4691 1
+ 4644 813
* 1510 127
+ 4694 865
= 4695 1
+ 4619 813
* 5 1382
+ 4698 865
+ 4698 1
= 4699 4700
refl 4697
law 4702
subst 4701 813 1015 4683 4703
+ 1 865
= 4695 4705
= 4694 1
subst 4707 4638 4619 4643 4649
refl 4693
law 4709
subst 4706 4644 4619 4708 4710
subst 4696 4697 4620 4704 4711
* 3571 1
+ 4645 746
= 4713 4714
* 3583 1
+ 4466 59
= 4716 4717
all 4718
spec 80 1384 1468
spec 4719 127 4720
spec 4715 17 4721
subst 4692 4693 4620 4712 4722
= 4617 3013
refl 4616
law 4725
subst 4724 714 3517 3599 4726
subst 4618 4690 4620 4723 4727
subst 4618 4620 4609 4689 4728
= 4614 3013
refl 4613
law 4731
subst 4730 712 714 1468 4732
subst 4615 4616 4609 4729 4733
* 5 1005
+ 4735 1010
= 1 4614
* 3613 17
* 3615 127
= 4739 1
* 1377 17
+ 4741 161
* 1375 127
+ 4743 1139
= 4744 1
+ 4735 161
* 17 1382
+ 4747 1139
+ 4747 1
= 4748 4749
= 713 1384
spec 66 142 1468
spec 4751 17 4752
refl 4746
law 4754
subst 4750 161 1010 4753 4755
= 4744 1140
= 4743 1
* 5 1162
* 17 1161
= 4760 70
refl 4759
law 4762
subst 4761 1162 1005 1876 4763
* 1375 1
* 17 1291
= 4765 4766
spec 2696 710 2697
spec 4767 17 4768
subst 4758 4759 4735 4764 4769
refl 4742
law 4771
subst 4757 4741 4735 4770 4772
subst 4745 4746 4736 4756 4773
* 3615 1
+ 4765 713
= 4775 4776
* 3633 1
* 1374 1
+ 4779 59
= 4778 4780
all 4781
spec 80 1377 1468
spec 4782 142 4783
spec 4777 17 4784
subst 4740 4742 4736 4774 4785
subst 4730 712 3613 3649 4732
subst 4615 4738 4736 4786 4787
subst 4737 4613 4736 4788 4732
+ 1010 4735
* 127 710
+ 4791 1
+ 1 4791
= 4792 4793
spec 15 1010 1468
spec 4794 4735 4795
+ 1010 4606
+ 4791 4599
= 4798 4792
= 4599 1
* 710 2666
* 991 1015
= 4802 1
* 711 17
* 1233 127
= 4805 3013
refl 4804
law 4807
subst 4806 711 1377 1977 4808
= 1 4805
* 1233 1
* 991 70
= 4811 4812
spec 4663 5 4664
spec 4813 17 4814
subst 4810 4804 4801 4815 4808
subst 4803 4804 4741 4809 4816
subst 4803 4741 4759 4769 4817
subst 4803 4759 4735 4764 4818
= 4599 1291
spec 3015 5 3016
refl 4606
law 4822
subst 4820 69 2666 4821 4823
subst 4800 4801 4735 4819 4824
refl 4797
law 4826
subst 4799 4606 4735 4825 4827
+ 1 4599
= 4600 4829
refl 4607
law 4831
subst 4830 161 1010 4753 4832
subst 4612 4797 4790 4828 4833
subst 4612 4790 4736 4796 4834
subst 4612 4736 4613 4789 4835
subst 4612 4613 4609 4734 4836
mp 4610 4611 4837
intro 4838
mp 4604 4605 4839
intro 4840
mp 3294 1468 4841
intro 4842
gen 4843
mp 717 1468 4844
intro 4845
dne 4846
mp 3286 1468 4847
intro 4848
gen 4849
mp 720 1468 4850
intro 4851
dne 4852
intro 4853
gen 4854
gen 4855
gen 4856
gen 4857
mp 1232 4598 4858
intro 4859
+ 4791 1164
+ 4194 1291
= 4861 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
* 142 991
+ 4870 1142
+ 4264 1855
= 4871 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
= 4798 4862
imp 4880 89
all 4881
imp 4882 89
spec 4877 69 1468
= 4797 4631
spec 4881 70 1468
= 4798 1
* 17 712
* 127 3501
= 4889 1
* 17 714
* 127 3505
= 4892 1
= 1 4632
= 4632 1
subst 4895 4625 4620 4630 4678
subst 4894 4631 4620 4896 4677
* 17 3517
* 127 3571
= 4899 1
* 17 1384
+ 4901 1015
* 127 1510
+ 4903 4194
= 4904 4627
= 4903 1
* 2684 710
spec 3008 710 3009
* 70 710
* 163 991
= 4910 1484
refl 4909
law 4912
subst 4911 70 2684 3017 4913
= 1 4910
spec 2695 710 3027
subst 4915 4909 4901 4916 4913
subst 4906 4909 4907 4914 4917
subst 4906 4907 4619 4908 4918
refl 4902
law 4920
subst 4905 4901 4619 4919 4921
* 127 3519
+ 4903 330
= 4923 4924
= 2080 2085
all 4926
spec 74 17 1468
spec 4927 1384 4928
spec 4925 127 4929
subst 4900 4902 4620 4922 4930
= 4892 330
refl 4891
law 4933
subst 4932 714 3517 3599 4934
subst 4893 4898 4620 4931 4935
subst 4893 4620 4631 4897 4936
= 4889 330
refl 4888
law 4939
subst 4938 712 714 1468 4940
subst 4890 4891 4631 4937 4941
= 1 4889
* 17 3613
* 127 3615
= 4945 1
* 17 1377
+ 4947 1010
* 127 1375
+ 4949 4791
= 4950 4793
= 4949 1
* 2666 710
* 1015 1
* 17 330
= 4954 4955
spec 2696 17 2697
spec 4956 710 4957
* 69 710
* 813 991
= 4960 1484
refl 4959
law 4962
subst 4961 69 2666 4821 4963
= 1 4960
* 127 70
= 968 4966
spec 3025 5 3026
spec 4967 710 4968
subst 4965 4959 4947 4969 4963
subst 4952 4959 4953 4964 4970
subst 4952 4953 4735 4958 4971
refl 4948
law 4973
subst 4951 4947 4735 4972 4974
* 127 3620
+ 4949 330
= 4976 4977
spec 4927 1377 4928
spec 4978 142 4979
subst 4946 4948 4736 4975 4980
subst 4938 712 3613 3649 4940
subst 4890 4944 4736 4981 4982
subst 4943 4888 4736 4983 4940
subst 4887 4790 4736 4796 4828
subst 4887 4736 4888 4984 4985
subst 4887 4888 4631 4942 4986
mp 4885 4886 4987
intro 4988
mp 4883 4884 4989
intro 4990
mp 4879 1468 4991
intro 4992
gen 4993
mp 717 1468 4994
intro 4995
dne 4996
mp 4869 1468 4997
intro 4998
gen 4999
mp 720 1468 5000
intro 5001
dne 5002
intro 5003
gen 5004
gen 5005
gen 5006
gen 5007
mp 1218 4860 5008
intro 5009
+ 1137 1233
+ 1142 1291
+ 5012 142
= 5011 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 948 5026
imp 995 662
all 5028
imp 5029 89
imp 258 5030
imp 5031 89
imp 5032 89
imp 784 5033
imp 5034 89
+ 1793 1162
+ 1863 713
+ 5037 142
= 5036 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5035 5051
all 5052
spec 1187 17 1468
spec 5053 5 5054
spec 5027 1 5055
mp 670 5056 1468
+ 142 713
= 1234 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 4107 89
= 4117 4499
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
= 4215 4509
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
= 991 208
imp 5090 89
all 5091
spec 573 710 1468
mp 4177 5093 1468
* 1424 17
+ 5095 1822
+ 1124 1794
= 5096 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
+ 991 1010
* 1390 5108
+ 5109 1863
= 5110 4509
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
+ 142 2684
spec 5105 5118 1468
+ 710 2996
* 1124 5120
+ 5121 1814
= 5122 4499
imp 5123 89
all 5124
imp 5125 89
spec 5115 127 1468
* 1127 5118
+ 5128 1161
+ 2422 5
* 991 5130
+ 710 5131
= 5129 5132
spec 5124 5130 1468
= 5122 1
+ 1814 1161
* 1855 17
+ 5136 5137
+ 1125 1814
* 1863 127
+ 5139 5140
= 5141 1
+ 4084 710
+ 5143 5137
+ 1793 2684
+ 5145 991
+ 5146 5140
+ 1793 17
* 1 5148
+ 991 5149
= 5147 5150
= 1 1127
refl 991
law 5153
subst 5152 991 208 1468 5154
* 6 17
+ 1793 5156
+ 5157 991
+ 5158 5140
= 5159 1
* 1 1381
+ 1381 710
+ 5 5162
+ 5161 5163
+ 64 5164
* 208 5130
+ 710 5166
* 6 5148
+ 991 5168
= 1 5169
= 5169 1
+ 5 1381
+ 5161 5172
+ 64 5173
+ 710 5174
* 5 1481
+ 17 1481
+ 5176 5177
+ 2666 5178
+ 991 5179
= 5180 1
+ 710 5173
+ 64 5182
+ 991 5178
+ 2666 5184
+ 2666 1
= 5185 5186
= 5184 1
+ 710 5172
+ 5161 5189
+ 991 5177
+ 5176 5191
+ 5176 1
= 5192 5193
= 5191 1
+ 710 1381
+ 5 5196
+ 991 1481
+ 17 5198
= 5199 25
+ 991 1
+ 1 991
= 5201 5202
spec 15 710 1468
spec 5203 1381 5204
refl 5197
law 5206
subst 5200 5196 5162 5205 5207
+ 991 25
+ 17 5201
= 5209 5210
+ 1127 8
+ 1127 1
+ 5 5213
= 5212 5214
all 5215
spec 34 710 1468
spec 5216 5 5217
spec 5211 1381 5218
subst 5195 5197 5163 5208 5219
refl 5190
law 5221
subst 5194 5189 5163 5220 5222
+ 991 5193
+ 5176 5201
= 5224 5225
spec 5216 5161 5217
spec 5226 5172 5227
subst 5188 5190 5164 5223 5228
refl 5183
law 5230
subst 5187 5182 5164 5229 5231
+ 991 5186
+ 2666 5201
= 5233 5234
spec 5216 64 5217
spec 5235 5173 5236
subst 5181 5183 5165 5232 5237
= 5169 5201
= 5168 1
* 298 5172
+ 51 5
* 5242 5177
= 5243 1
+ 64 5161
+ 5172 5245
+ 2666 5176
+ 5177 5247
= 5248 1
+ 5161 1381
+ 64 5250
+ 5 5251
+ 5176 1481
+ 2666 5253
+ 17 5254
= 5255 1
+ 5 5250
+ 64 5257
+ 17 5253
+ 2666 5259
= 5260 5186
+ 17 5193
+ 5176 25
= 5262 5263
+ 127 8
+ 5 128
= 5265 5266
all 5267
spec 34 5 1468
spec 5268 5161 5269
spec 5264 1381 5270
refl 5258
law 5272
subst 5261 5257 5173 5271 5273
+ 17 5186
+ 2666 25
= 5275 5276
spec 5268 64 5269
spec 5277 5250 5278
subst 5256 5258 5174 5274 5279
+ 1381 5245
+ 5 5281
+ 1481 5247
+ 17 5283
= 5284 25
= 5283 1
+ 1381 5161
+ 64 5287
+ 1481 5176
+ 2666 5289
= 5290 5186
+ 1481 1
+ 1 1481
= 5292 5293
spec 15 1381 1468
spec 5294 5161 5295
refl 5288
law 5297
subst 5291 5287 5250 5296 5298
+ 1481 5186
+ 2666 5292
= 5300 5301
+ 1506 8
+ 1506 1
+ 5 5304
= 5303 5305
all 5306
spec 34 1381 1468
spec 5307 64 5308
spec 5302 5161 5309
subst 5286 5288 5251 5299 5310
refl 5282
law 5312
subst 5285 5281 5251 5311 5313
+ 5177 1
+ 17 5292
= 5315 5316
= 174 5265
all 5318
spec 23 5 1468
spec 5319 1381 5320
spec 5317 5245 5321
subst 5249 5282 5252 5314 5322
subst 5249 5252 5174 5280 5323
* 51 5172
* 1 5172
+ 5325 5326
* 51 5177
* 5 5177
+ 5328 5329
= 5330 1
+ 5172 5326
+ 5177 5329
= 5333 5315
* 5 25
+ 2666 59
= 5335 5336
spec 74 1 1468
spec 73 5 5338
spec 5337 1381 5339
refl 5332
law 5341
subst 5334 5326 5245 5340 5342
+ 1 5329
= 5330 5344
= 5328 1
* 51 5
* 51 1381
+ 5347 5348
* 51 1481
+ 2283 5350
= 5351 1
+ 5 5348
+ 17 5350
= 5354 25
spec 56 1381 1468
refl 5353
law 5357
subst 5355 5348 1381 5356 5358
+ 1 5350
= 5351 5360
spec 56 5 1468
refl 5349
law 5363
subst 5361 5347 5 5362 5364
subst 5352 5353 5172 5359 5365
* 51 25
+ 2283 55
= 5367 5368
* 51 8
+ 5347 55
= 5370 5371
all 5372
spec 74 51 1468
spec 5373 5 5374
spec 5369 1381 5375
subst 5346 5349 5172 5366 5376
refl 5327
law 5378
subst 5345 5325 5172 5377 5379
subst 5331 5332 5246 5343 5380
* 5242 1
+ 55 59
= 5382 5383
all 5384
spec 80 51 1468
spec 5385 1 5386
spec 5384 5172 5387
subst 5244 5327 5246 5381 5388
subst 5244 5246 5174 5324 5389
* 298 5130
* 5242 5148
= 5392 5382
= 5148 1
spec 5294 5 5295
= 5148 42
spec 1815 17 1816
refl 5130
law 5398
subst 5396 2422 1381 5397 5399
subst 5394 3583 5172 5395 5400
refl 5391
law 5402
subst 5393 5130 5172 5401 5403
= 5168 5149
= 6 1
spec 15 1 1468
spec 14 51 5407
+ 5 51
= 1 5409
= 5409 1
+ 1 0
s 5412
+ 5 0
s 5414
= 5415 208
add0 1
law 5417
refl 5413
law 5419
subst 5416 5412 1 5418 5420
addS 1 0
law 5422
subst 5411 5413 208 5421 5423
refl 2662
law 5425
subst 5410 2662 208 5424 5426
subst 5406 2662 298 5408 5427
refl 5166
law 5429
subst 5405 208 298 5428 5430
subst 5240 5391 5241 5404 5431
subst 5240 5241 5174 5390 5432
refl 5167
law 5434
subst 5239 5166 5174 5433 5435
subst 5171 5175 5165 5238 5436
subst 5170 5167 5165 5437 5435
+ 64 5163
+ 5439 5161
+ 1481 991
+ 17 5441
+ 2666 5442
+ 5443 5176
= 5444 1
+ 5163 5161
+ 64 5446
+ 5442 5176
+ 2666 5448
= 5449 5186
= 5448 1
+ 5161 5162
+ 5 5452
spec 5264 5162 5270
+ 5162 5161
+ 5 5455
+ 5441 5176
+ 17 5457
= 5458 25
= 5457 1
+ 5161 710
+ 1381 5461
+ 1481 5193
+ 5176 5292
= 5463 5464
spec 5307 5161 5308
spec 5465 710 5466
+ 710 5161
+ 1381 5468
+ 991 5176
+ 1481 5470
= 5471 5292
spec 5203 5161 5204
refl 5469
law 5474
subst 5472 5468 5461 5473 5475
+ 5441 1
+ 1481 5201
= 5477 5478
+ 1506 5
+ 5480 1
= 5481 5303
all 5482
spec 23 1381 1468
spec 5483 710 5484
spec 5479 5161 5485
subst 5460 5469 5462 5476 5486
subst 5460 5462 5452 5467 5487
refl 5456
law 5489
subst 5459 5455 5452 5488 5490
+ 5442 1
+ 17 5477
= 5492 5493
spec 5319 5162 5320
spec 5494 5161 5495
subst 5451 5456 5453 5491 5496
subst 5451 5453 5164 5454 5497
refl 5447
law 5499
subst 5450 5446 5164 5498 5500
+ 5443 1
+ 2666 5492
= 5502 5503
+ 1015 5
+ 5505 1
+ 1015 8
= 5506 5507
all 5508
spec 23 64 1468
spec 5509 5163 5510
spec 5504 5161 5511
subst 5445 5447 5165 5501 5512
+ 5439 5137
+ 5443 5140
= 5515 5502
= 5140 1
* 1509 17
* 1533 127
= 5519 1
* 1 2422
* 5 1793
= 5522 59
refl 5521
law 5524
subst 5523 2422 1381 5397 5525
* 1533 1
* 5 1131
= 5527 5528
spec 85 1127 2679
spec 5529 17 5530
subst 5520 5521 5161 5526 5531
= 5140 3013
spec 1815 1 1816
refl 5137
law 5535
subst 5533 1855 1509 5534 5536
subst 5517 5518 5161 5532 5537
refl 5514
law 5539
subst 5516 5137 5161 5538 5540
+ 1 5140
= 5159 5542
* 208 5
+ 2422 5544
+ 5545 710
= 5158 1
+ 64 5172
+ 5548 710
+ 2666 5177
+ 5550 991
= 5551 1
+ 5172 710
+ 64 5553
+ 5177 991
+ 2666 5555
= 5556 5186
spec 5317 710 5321
refl 5554
law 5559
subst 5557 5553 5163 5558 5560
+ 5550 1
+ 2666 5315
= 5562 5563
spec 5509 5172 5510
spec 5564 710 5565
subst 5552 5554 5439 5561 5566
= 5158 5202
= 5157 1
+ 64 5
+ 1381 5570
+ 2666 17
+ 1481 5572
= 5573 1
+ 64 3583
+ 1481 17
+ 2666 5576
= 5577 5186
refl 5575
law 5579
subst 5578 3583 5172 5395 5580
spec 5302 5 5309
subst 5574 5575 5548 5581 5582
+ 1381 5544
+ 1481 5156
= 5585 5292
= 5156 1
* 298 5
* 5242 17
= 5589 1
+ 5 64
= 25 42
spec 15 5 1468
spec 5592 64 5593
+ 5347 64
+ 2283 2666
+ 1 2666
= 5596 5597
refl 5595
law 5599
subst 5598 5347 5 5362 5600
spec 5384 5 5387
subst 5590 5595 5591 5601 5602
subst 5590 5591 5570 5594 5603
= 5156 2684
refl 5544
law 5606
subst 5605 208 298 5428 5607
subst 5587 5588 5570 5604 5608
refl 5584
law 5610
subst 5586 5544 5570 5609 5611
+ 1 5156
= 5157 5613
refl 5545
law 5615
subst 5614 2422 1381 5397 5616
subst 5569 5584 5571 5612 5617
subst 5569 5571 5548 5583 5618
refl 5546
law 5620
subst 5568 5545 5548 5619 5621
subst 5547 5549 5439 5567 5622
+ 5546 5137
refl 5624
law 5625
subst 5543 5546 5439 5623 5626
subst 5160 5514 5440 5541 5627
subst 5160 5440 5165 5513 5628
subst 5160 5165 5167 5438 5629
subst 5151 208 991 5155 5630
= 5141 5542
refl 5138
law 5633
subst 5632 5136 5143 1468 5634
subst 5142 5144 5132 5631 5635
+ 1382 1482
+ 5161 5637
= 1 5141
+ 5637 5161
+ 1482 1507
+ 5641 5176
= 5642 1
+ 5161 1482
+ 1382 5644
+ 1482 5193
+ 1482 1
+ 5176 5647
= 5646 5648
+ 1507 8
+ 1507 1
+ 5 5651
= 5650 5652
all 5653
spec 34 1382 1468
spec 5654 5161 5655
spec 5649 1482 5656
+ 1482 5161
+ 1382 5658
+ 1507 5176
+ 1482 5660
= 5661 5647
+ 1 1507
= 5651 5663
spec 15 1482 1468
spec 5664 5161 5665
refl 5659
law 5667
subst 5662 5658 5644 5666 5668
+ 5641 1
+ 1482 5651
= 5670 5671
+ 1507 5
+ 5673 1
= 5674 5650
all 5675
spec 23 1382 1468
spec 5676 1482 5677
spec 5672 5161 5678
subst 5643 5659 5645 5669 5679
subst 5643 5645 5638 5657 5680
+ 5637 5137
+ 5641 5140
= 5683 5670
refl 5682
law 5685
subst 5684 5137 5161 5538 5686
= 5139 1
+ 1482 1382
spec 5664 1382 5665
+ 1482 1161
+ 1507 1814
= 5692 5651
spec 1856 127 1857
refl 5691
law 5695
subst 5693 1161 1382 5694 5696
+ 1 1814
= 5139 5698
refl 5136
law 5700
subst 5699 1814 1482 1817 5701
subst 5688 5691 5689 5697 5702
subst 5688 5689 5637 5690 5703
subst 5632 5136 5637 5704 5634
subst 5142 5682 5640 5687 5705
subst 5142 5640 5638 5681 5706
subst 5639 5138 5638 5707 5634
+ 5644 1382
+ 5176 1507
+ 5710 1482
= 5711 1
+ 5161 5689
+ 1507 1482
+ 5176 5714
= 5715 5193
refl 5713
law 5717
subst 5716 5689 5637 5690 5718
+ 5710 1
+ 5176 5651
= 5720 5721
* 17 1506
+ 5723 5
+ 5724 1
+ 5723 8
= 5725 5726
all 5727
spec 23 5161 1468
spec 5728 1482 5729
spec 5722 1382 5730
subst 5712 5713 5638 5719 5731
+ 5644 1161
+ 5710 1814
= 5734 5720
refl 5733
law 5736
subst 5735 1161 1382 5694 5737
= 5122 5698
= 5121 1
+ 2684 142
* 1127 5741
+ 2996 710
* 1124 5743
= 5744 1
* 1127 2684
+ 5746 1814
* 1124 2996
+ 5748 1125
= 5749 1
+ 5161 1814
+ 5176 1125
= 5752 5193
refl 5751
law 5754
subst 5753 1814 1482 1817 5755
+ 1 1125
= 5749 5757
= 5748 1
= 1 5140
* 1822 1
* 1390 59
= 5761 5762
all 5763
spec 86 1127 1468
spec 5764 1 5765
spec 4481 17 5766
subst 5760 5137 5746 5767 5536
subst 5759 5137 5518 5537 5768
subst 5759 5518 5521 5531 5769
subst 5759 5521 5161 5526 5770
refl 5747
law 5772
subst 5758 5746 5161 5771 5773
subst 5750 5751 5644 5756 5774
+ 2996 1
* 1124 5776
+ 5748 1131
= 5777 5778
* 1390 8
+ 1822 1794
= 5780 5781
all 5782
spec 74 1127 1468
spec 5783 2684 5784
spec 5779 142 5785
subst 5745 5747 5644 5775 5786
= 5121 1131
spec 3624 2684 3625
refl 5128
law 5790
subst 5788 5118 5741 5789 5791
subst 5740 5742 5644 5787 5792
refl 5129
law 5794
subst 5739 5128 5644 5793 5795
subst 5135 5733 5709 5738 5796
subst 5135 5709 5638 5732 5797
subst 5135 5638 5138 5708 5798
subst 5135 5138 5132 5636 5799
mp 5133 5134 5800
intro 5801
mp 5126 5127 5802
intro 5803
mp 5117 5119 5804
intro 5805
mp 5107 1468 5806
intro 5807
gen 5808
mp 5092 5094 5809
intro 5810
dne 5811
mp 5089 1468 5812
intro 5813
gen 5814
mp 1169 1468 5815
intro 5816
dne 5817
mp 5079 1468 5818
intro 5819
gen 5820
mp 1172 1468 5821
intro 5822
dne 5823
mp 5069 1468 5824
intro 5825
gen 5826
mp 1175 1468 5827
intro 5828
dne 5829
mp 5068 1468 5830
intro 5831
gen 5832
mp 1178 5057 5833
intro 5834
dne 5835
intro 5836
intro 5837
gen 5838
gen 5839
gen 5840
mp 1204 5010 5841
intro 5842
= 143 142
imp 5844 89
all 5845
imp 5846 89
imp 5847 5027
= 3622 710
imp 5849 89
all 5850
imp 5851 89
imp 5852 5052
all 5853
= 128 991
imp 5855 89
all 5856
imp 5857 89
imp 5858 1180
all 5859
all 5860
spec 1184 17 1468
spec 5861 17 5862
spec 5854 5 5863
spec 5848 1 5864
spec 107 17 1468
mp 4038 5865 5866
mp 670 5867 1468
intro 5868
gen 5869
gen 5870
gen 5871
mp 1188 5843 5872
intro 5873
= 128 434
imp 5875 89
all 5876
imp 5877 89
imp 5878 1180
all 5879
all 5880
all 5881
imp 1184 5882
all 5883
= 128 0
imp 5885 89
all 5886
imp 5887 89
imp 5888 1180
all 5889
all 5890
all 5891
ind 1184
* 710 0
+ 5894 161
+ 711 746
+ 5896 127
= 5895 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
spec 1177 0 1468
* 142 0
+ 5909 4010
+ 744 330
+ 5911 17
= 5910 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
spec 5905 51 1468
* 127 0
+ 5921 3980
+ 5921 70
+ 5923 5
= 5922 5924
imp 5925 89
all 5926
imp 5927 89
spec 5917 0 1468
* 17 0
+ 5930 3970
* 5 0
+ 5930 5932
+ 5933 1
= 5931 5934
spec 5926 0 1468
+ 5921 5930
+ 5937 1
= 5922 5938
= 70 17
imp 5940 89
all 5941
imp 5942 89
imp 510 510
imp 661 5944
all 5945
imp 5946 89
imp 5943 5947
imp 5948 89
imp 5949 89
imp 1108 5950
imp 5951 89
imp 784 510
imp 995 5953
all 5954
imp 5955 89
imp 1104 5956
imp 5957 89
imp 5958 89
imp 2377 5959
imp 5960 89
imp 995 785
all 5962
imp 5963 89
imp 661 5964
imp 5965 89
imp 5966 89
imp 784 5967
imp 5968 89
imp 5969 119
imp 5961 5970
all 5971
= 70 991
imp 5973 89
all 5974
imp 5975 89
imp 1716 1109
all 5977
imp 5978 89
imp 1108 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 1716 671
all 5985
imp 5986 89
imp 510 5987
imp 5988 89
imp 5989 89
imp 995 5990
imp 5991 89
imp 5992 119
imp 5984 5993
all 5994
all 5995
spec 1122 17 1468
spec 5996 5 5997
spec 5972 1 5998
spec 1119 5 5999
mp 670 6000 1468
= 330 127
imp 6002 89
all 6003
imp 6004 89
imp 661 661
imp 258 6006
all 6007
imp 6008 89
imp 6005 6009
imp 6010 89
imp 6011 89
imp 338 6012
imp 6013 89
spec 561 17 1468
mp 5888 6015 1468
subst 617 17 0 6016 3753
spec 571 5 1468
subst 6014 0 17 6017 6018
mp 5952 6001 6019
subst 261 1 5 6020 2145
= 5922 1
+ 5933 5
+ 5937 17
= 1 6024
= 6024 1
+ 0 5
spec 3 5 1468
= 6024 42
= 5937 1
+ 0 0
add0 0
law 6032
+ 0 5932
+ 0 5930
= 6035 2
mul0 5
law 6037
refl 6034
law 6039
subst 6036 5932 0 6038 6040
+ 1 5930
= 5937 6042
mul0 17
law 6044
refl 5933
law 6046
subst 6043 5930 0 6045 6047
subst 6030 6034 6031 6041 6048
subst 6030 6031 0 6033 6049
refl 6023
law 6051
subst 6029 5933 0 6050 6052
subst 6026 6027 5 6028 6053
subst 6025 6023 5 6054 6052
+ 0 3970
+ 0 3980
= 6057 2
spec 53 5 1468
refl 6056
law 6060
subst 6058 3970 5 6059 6061
+ 1 3980
= 5922 6063
refl 5931
law 6065
subst 6064 5930 0 6045 6066
subst 6022 6056 6027 6062 6067
subst 6022 6027 5 6028 6068
subst 6022 5 6023 6055 6069
subst 5939 5 1 6021 6070
mp 5935 5936 6071
intro 6072
mp 5928 5929 6073
intro 6074
mp 5919 5920 6075
intro 6076
mp 5907 5908 6077
intro 6078
intro 6079
intro 6080
gen 6081
gen 6082
gen 6083
mp 5892 5893 6084
imp 918 515
+ 746 5
= 6087 127
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 812 6092
imp 6093 89
imp 924 6094
imp 6095 89
imp 6086 6096
imp 6097 89
imp 6098 89
all 6099
imp 292 617
= 641 142
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 317 6106
imp 6107 89
imp 443 6108
imp 6109 89
imp 6101 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
spec 656 5 1468
spec 6115 17 6116
+ 5012 710
= 5011 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
+ 1793 2422
+ 1863 1855
+ 6133 991
= 6132 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
= 184 710
imp 6148 89
all 6149
imp 6150 89
imp 6151 6089
imp 6152 89
+ 1139 1129
+ 711 1131
+ 6155 991
= 6154 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 995 661
imp 510 6169
all 6170
imp 6171 89
imp 986 6172
imp 6173 89
imp 6174 89
imp 334 6175
imp 6176 89
= 25 991
imp 6178 89
all 6179
imp 6180 89
= 128 1127
imp 6182 89
all 6183
imp 6184 89
imp 1716 258
imp 661 6186
all 6187
imp 6188 89
imp 995 6189
imp 6190 89
imp 6191 89
imp 510 6192
imp 6193 89
+ 1161 4138
+ 1164 1794
+ 6196 142
= 6195 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6194 6210
imp 6185 6211
= 143 1124
imp 6213 89
all 6214
imp 6215 89
imp 784 662
all 6217
imp 6218 89
imp 258 6219
imp 6220 89
imp 6221 89
imp 661 6222
imp 6223 89
+ 1137 1162
+ 1142 713
+ 6226 142
= 6225 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6224 6240
imp 6216 6241
all 6242
= 128 1390
imp 6244 89
all 6245
imp 6246 89
imp 6247 1180
all 6248
all 6249
spec 6250 5 1468
spec 6243 142 6251
spec 6212 17 6252
s 991
= 184 6254
imp 6255 89
all 6256
imp 6257 89
= 480 6
imp 6259 89
all 6260
imp 6261 89
imp 6262 136
spec 247 5 1468
spec 6263 710 6264
= 3622 6254
imp 6266 89
all 6267
imp 6268 89
= 480 991
imp 6270 89
all 6271
imp 6272 89
= 5201 5
imp 6274 89
all 6275
imp 6276 89
= 480 5
imp 6278 89
all 6279
imp 6280 89
imp 6277 6281
imp 6273 6282
= 435 17
imp 6284 89
all 6285
imp 6286 89
= 435 5
imp 6288 89
all 6289
imp 6290 89
imp 123 6291
imp 6287 6292
all 6293
spec 140 6 1468
spec 6294 142 6295
spec 6283 841 6296
mp 6151 6297 1468
mp 6269 6298 1468
mp 6258 6265 6299
mp 6181 6253 6300
imp 784 6169
all 6302
imp 6303 89
imp 986 6304
imp 6305 89
imp 6306 89
imp 990 6307
imp 6308 89
= 1290 2357
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
+ 142 1855
= 3353 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 995 6186
all 6325
imp 6326 89
imp 995 6327
imp 6328 89
imp 6329 89
imp 784 6330
imp 6331 89
imp 6332 6194
imp 6324 6333
imp 1709 258
imp 1716 6335
all 6336
imp 6337 89
imp 1716 6338
imp 6339 89
imp 6340 89
imp 995 6341
imp 6342 89
imp 510 6335
all 6344
imp 6345 89
imp 1716 6346
imp 6347 89
imp 6348 89
imp 258 6349
imp 6350 89
imp 6343 6351
imp 3378 6352
all 6353
imp 1705 258
imp 661 6355
all 6356
imp 6357 89
imp 1709 6358
imp 6359 89
imp 6360 89
imp 510 6361
imp 6362 89
imp 510 6355
all 6364
imp 6365 89
imp 1709 6366
imp 6367 89
imp 6368 89
imp 258 6369
imp 6370 89
imp 6363 6371
imp 3337 6372
all 6373
all 6374
spec 806 142 1468
spec 6375 127 6376
spec 6354 5 6377
spec 6334 17 6378
= 1300 4098
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
= 3408 2559
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
= 2631 6317
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6393 6400
= 4405 2581
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 2597 6408
all 6409
spec 766 142 1468
spec 6410 5 6411
spec 6401 127 6412
= 142 0
= 5 127
imp 6414 6415
+ 713 17
= 6417 142
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6151 6422
imp 6423 89
imp 2390 6424
imp 6425 89
imp 6416 6426
imp 6427 89
imp 4171 3210
= 4178 710
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 2394 6434
imp 6435 89
imp 4177 6436
imp 6437 89
imp 6429 6438
imp 6439 89
= 2631 4499
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6440 6447
= 1 710
imp 292 6449
= 641 991
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 317 6455
imp 6456 89
imp 443 6457
imp 6458 89
imp 6450 6459
imp 6460 89
+ 1127 330
= 698 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6461 6469
all 6470
spec 916 127 1468
spec 6471 142 6472
spec 6448 5 6473
mp 6428 6474 1468
mp 6386 6413 6475
mp 6316 6379 6476
imp 4116 6332
imp 4137 6351
all 6479
spec 682 142 1468
spec 6480 127 6481
spec 6478 17 6482
mp 1004 6483 1468
mp 6309 6477 6484
mp 6177 6301 6485
+ 4262 1129
+ 1822 1131
+ 6488 1127
= 6487 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
* 1424 127
+ 6503 4138
+ 1802 1794
+ 6505 1124
= 6504 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
* 1515 127
+ 6520 5095
* 1515 5
+ 6522 4311
+ 6523 1390
= 6521 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
* 1432 127
* 1515 17
+ 6538 6539
* 1515 1
+ 1433 6541
+ 6542 1424
= 6540 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
+ 710 1814
* 1515 6557
+ 6558 5095
= 6559 6524
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
spec 6554 755 1468
+ 142 1161
* 1424 6571
* 1390 710
+ 6572 6573
= 6574 6506
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
spec 6567 127 1468
+ 127 1162
* 1390 6583
+ 6584 1939
+ 5 1372
* 1390 6586
+ 6587 1131
+ 6588 1127
= 6585 6589
imp 6590 89
all 6591
imp 6592 89
spec 6579 4705 1468
* 1124 755
+ 6595 1137
* 1124 4705
+ 6597 1142
+ 6598 991
= 6596 6599
spec 6591 5 1468
+ 1939 710
= 6602 1127
+ 6573 991
= 6604 1124
+ 2771 4262
+ 1233 1794
+ 6607 1127
= 6606 6608
+ 1 1372
* 1390 6610
+ 6611 1129
+ 6612 1127
= 6585 6613
imp 6609 6614
imp 6605 6615
* 1424 991
+ 6617 1127
= 6618 1390
+ 2872 1588
+ 1142 4311
+ 6621 1124
= 6620 6622
* 1424 3505
+ 6624 6573
+ 1 1475
* 1424 6626
+ 6627 1822
+ 6628 1124
= 6625 6629
imp 6623 6630
imp 6619 6631
all 6632
* 1515 1127
+ 6634 1124
= 6635 1424
* 1124 991
+ 6637 6539
+ 1863 6541
+ 6639 1390
= 6638 6640
* 1515 2631
+ 6642 6617
+ 1 1370
* 1515 6644
+ 6645 1802
+ 6646 1390
= 6643 6647
imp 6641 6648
imp 6636 6649
all 6650
all 6651
* 1432 1124
+ 6653 1390
= 6654 1515
* 1432 17
+ 4262 6656
+ 1822 1435
+ 6658 1424
= 6657 6659
* 1432 4405
+ 6661 6520
+ 1 1793
* 1432 6663
+ 6664 6522
+ 6665 1424
= 6662 6666
imp 6660 6667
imp 6655 6668
all 6669
all 6670
all 6671
* 1450 1390
+ 6673 142
= 6674 1432
* 1450 17
+ 865 6676
+ 744 1453
+ 6678 1515
= 6677 6679
+ 17 1822
* 1450 6681
+ 6682 6538
+ 1 4262
* 1450 6684
+ 6685 1433
+ 6686 1515
= 6683 6687
imp 6680 6688
imp 6675 6689
all 6690
all 6691
all 6692
all 6693
* 1602 710
+ 6695 142
= 6696 1450
* 1602 17
+ 865 6698
* 1602 1
+ 744 6700
+ 6701 1432
= 6699 6702
* 1602 1135
* 1450 127
+ 6704 6705
* 1602 1140
+ 6707 1451
+ 6708 1432
= 6706 6709
imp 6703 6710
imp 6697 6711
all 6712
all 6713
all 6714
all 6715
all 6716
* 1633 710
+ 6718 142
= 6719 1602
* 1633 17
+ 865 6721
* 1633 1
+ 744 6723
+ 6724 991
= 6722 6725
* 1633 1135
* 1602 127
+ 6727 6728
* 1633 1140
* 1602 5
+ 6730 6731
+ 6732 991
= 6729 6733
imp 6726 6734
imp 6720 6735
all 6736
all 6737
all 6738
all 6739
all 6740
all 6741
* 1659 710
+ 6743 142
= 6744 1127
* 1659 17
+ 865 6746
* 1659 1
+ 744 6748
+ 6749 991
= 6747 6750
* 1659 1135
+ 6752 1137
* 1659 1140
+ 6754 1142
+ 6755 991
= 6753 6756
imp 6751 6757
imp 6745 6758
all 6759
all 6760
all 6761
all 6762
all 6763
all 6764
all 6765
spec 1155 1124 1468
spec 6766 1127 6767
spec 6742 991 6768
spec 6717 142 6769
spec 6694 710 6770
spec 6672 127 6771
spec 6652 17 6772
spec 6633 5 6773
spec 6616 1 6774
mp 6603 6775 1468
mp 6157 6776 1468
mp 6600 6601 6777
intro 6778
mp 6593 6594 6779
intro 6780
mp 6581 6582 6781
intro 6782
mp 6569 6570 6783
intro 6784
mp 6556 1468 6785
intro 6786
gen 6787
mp 6159 1468 6788
intro 6789
dne 6790
mp 6537 1468 6791
intro 6792
gen 6793
mp 6162 1468 6794
intro 6795
dne 6796
mp 6519 1468 6797
intro 6798
gen 6799
mp 6165 1468 6800
intro 6801
dne 6802
mp 6502 1468 6803
intro 6804
gen 6805
mp 6168 6486 6806
intro 6807
dne 6808
intro 6809
mp 6151 1468 1468
mp 6088 6811 1468
intro 6812
mp 6153 6810 6813
mp 6147 1468 6814
intro 6815
gen 6816
mp 6090 1468 6817
intro 6818
dne 6819
intro 6820
mp 6091 1468 1468
intro 6822
intro 6823
mp 6093 1468 6824
intro 6825
dne 6826
mp 6091 6821 6827
intro 6828
mp 6093 1468 3233
intro 6830
dne 6831
mp 812 6829 6832
intro 6833
mp 6095 1468 1468
intro 6835
intro 6836
mp 6097 1468 6837
intro 6838
dne 6839
= 0 127
imp 6841 89
= 2 142
imp 6843 89
all 6844
imp 6845 89
spec 2215 127 2216
spec 112 127 1468
mp 6846 6847 6848
subst 206 0 127 1468 2221
mp 918 1468 6850
intro 6851
mp 6842 6849 6852
mp 924 6840 6853
mp 6094 6834 6854
mp 6131 1468 6855
intro 6856
gen 6857
mp 6100 6117 6858
intro 6859
dne 6860
mp 1179 1468 6861
intro 6862
subst 6014 0 17 3754 6018
mp 5952 6001 6864
subst 261 1 5 6865 2145
subst 5939 5 1 6866 6070
mp 5935 5936 6867
intro 6868
mp 5928 5929 6869
intro 6870
mp 5919 5920 6871
intro 6872
mp 5907 5908 6873
intro 6874
mp 1179 1468 6875
intro 6876
mp 977 6863 6877
intro 6878
dne 6879
intro 6880
intro 6881
gen 6882
gen 6883
gen 6884
intro 6885
gen 6886
mp 5884 6085 6887
mp 1185 5874 6888
intro 6889
+ 127 1233
* 1390 6891
+ 6892 1378
+ 5 2771
* 1390 6894
+ 6895 2684
+ 6896 1127
= 6893 6897
= 1 1124
* 1390 991
+ 6900 710
= 1 6901
refl 1126
law 6903
subst 6902 1126 1127 1468 6904
refl 1127
law 6906
subst 6899 1127 1126 6905 6907
* 6901 142
+ 6892 6909
= 6910 1
* 1125 150
+ 1130 6912
* 1126 5
+ 1141 6914
+ 6915 991
+ 1372 4262
* 6900 148
+ 6917 6918
= 6919 1
+ 1133 6912
+ 1162 1822
+ 6922 1127
+ 6923 6918
= 6924 1
* 5 1507
* 127 1507
+ 6927 991
+ 6926 6928
+ 1385 6929
+ 1539 6930
* 6901 17
+ 6895 6932
+ 6933 1127
= 1 6934
= 6934 1
+ 6926 6927
+ 1385 6937
+ 1539 6938
+ 6939 991
* 17 1537
* 142 1537
+ 6941 6942
+ 1005 6943
+ 1561 6944
+ 6945 1127
= 6946 1
+ 6938 991
+ 1539 6948
+ 6944 1127
+ 1561 6950
+ 1561 1
= 6951 6952
= 6950 1
+ 6937 991
+ 1385 6955
+ 6943 1127
+ 1005 6957
+ 1005 1
= 6958 6959
+ 6943 1
+ 6942 1
+ 6941 6962
= 6961 6963
* 1127 1424
* 127 6965
+ 6966 5
+ 6967 1
+ 6966 8
= 6968 6969
all 6970
spec 23 6926 1468
spec 6971 6927 6972
spec 6964 991 6973
refl 6956
law 6975
subst 6960 6955 6929 6974 6976
+ 6944 1
+ 1005 6961
= 6978 6979
+ 1382 5
+ 6981 1
+ 1382 8
= 6982 6983
all 6984
spec 23 1385 1468
spec 6985 6937 6986
spec 6980 991 6987
subst 6954 6956 6930 6977 6988
refl 6949
law 6990
subst 6953 6948 6930 6989 6991
+ 6945 1
+ 1561 6978
= 6993 6994
+ 1536 5
+ 6996 1
+ 1536 8
= 6997 6998
all 6999
spec 23 1539 1468
spec 7000 6938 7001
spec 6995 991 7002
subst 6947 6949 6931 6992 7003
+ 1 1127
= 6934 7005
= 6933 1
+ 1539 6927
+ 1385 6926
+ 7008 7009
+ 1561 6942
+ 1005 6941
+ 7011 7012
= 7013 1
+ 6927 7009
+ 1539 7015
+ 6942 7012
+ 1561 7017
= 7018 6952
= 7017 1
+ 6927 6926
+ 1385 7021
+ 6942 6941
+ 1005 7023
= 7024 6959
+ 1 6942
= 6962 7026
spec 15 6927 1468
spec 7027 6926 7028
refl 7022
law 7030
subst 7025 7021 6937 7029 7031
+ 6942 6959
+ 1005 6962
= 7033 7034
* 710 6965
+ 7036 8
+ 7036 1
+ 5 7038
= 7037 7039
all 7040
spec 34 6927 1468
spec 7041 1385 7042
spec 7035 6926 7043
subst 7020 7022 6938 7032 7044
refl 7016
law 7046
subst 7019 7015 6938 7045 7047
+ 7011 1
+ 1561 6962
= 7049 7050
spec 7000 6927 7001
spec 7051 7009 7052
subst 7014 7016 6939 7048 7053
+ 7008 6914
+ 7011 6932
= 7056 7049
= 6932 1
+ 142 1507
* 7059 5
+ 710 1537
* 7061 17
= 7062 1
* 1507 5
+ 744 7064
* 1537 17
+ 1162 7066
= 7067 1
+ 1385 7064
+ 1005 7066
= 7070 6959
= 7066 1
* 710 1533
* 991 1531
= 7074 1
* 1377 1124
spec 4767 1124 4768
* 711 1124
* 1233 1390
= 7079 1567
refl 7078
law 7081
subst 7080 711 1377 1977 7082
= 1 7079
spec 4813 1124 4814
subst 7084 7078 7073 7085 7082
subst 7075 7078 7076 7083 7086
subst 7075 7076 6926 7077 7087
* 710 1863
* 991 4138
= 7090 1291
spec 1795 5 1796
refl 7089
law 7093
subst 7091 1863 1533 7092 7094
* 1537 1
* 991 1794
= 7096 7097
spec 4663 1124 4664
spec 7098 5 7099
subst 7072 7089 7073 7095 7100
subst 7072 7073 6926 7088 7101
refl 7069
law 7103
subst 7071 7064 6926 7102 7104
+ 1 7066
= 7067 7106
spec 4751 5 4752
refl 7065
law 7109
subst 7107 744 1385 7108 7110
subst 7068 7069 7009 7105 7111
* 7061 1
+ 713 7096
= 7113 7114
+ 991 5
* 7116 1
+ 1291 59
= 7117 7118
all 7119
spec 80 142 1468
spec 7120 1507 7121
spec 7115 5 7122
subst 7063 7065 7009 7112 7123
= 6932 2684
= 6901 1
+ 1507 142
+ 1537 1
+ 1 1537
= 7128 7129
spec 15 1507 1468
spec 7130 142 7131
= 6901 3623
spec 1795 710 1796
subst 7133 1125 1507 7134 6904
subst 7126 7127 7059 7132 7135
refl 6914
law 7137
subst 7125 1126 7059 7136 7138
subst 7058 7060 7009 7124 7139
refl 7055
law 7141
subst 7057 6914 7009 7140 7142
+ 1 6932
= 6933 7144
= 6895 1
* 1124 4793
+ 5 4870
* 1390 7148
= 7149 1
* 1124 4791
+ 1131 7151
* 1390 4870
+ 1822 7153
= 7154 1
+ 1539 7151
+ 1561 7153
= 7157 6952
= 7153 1
* 127 1125
* 142 6900
= 7161 746
refl 7160
law 7163
subst 7162 1125 1507 7134 7164
* 1481 710
* 1506 1
* 142 1794
= 7167 7168
* 711 1
* 710 59
= 7170 7171
all 7172
spec 86 127 1468
spec 7173 1124 7174
spec 7169 710 7175
* 1793 710
* 4507 991
= 7178 1484
refl 7177
law 7180
subst 7179 1793 1481 1797 7181
= 1 7178
* 4507 1
* 1390 746
= 7184 7185
* 1802 1
* 1424 59
= 7187 7188
all 7189
spec 86 1124 1468
spec 7190 127 7191
spec 7186 710 7192
subst 7183 7177 7151 7193 7181
subst 7159 7177 7166 7182 7194
subst 7159 7166 7160 7176 7195
subst 7159 7160 6927 7165 7196
refl 7156
law 7198
subst 7158 7151 6927 7197 7199
+ 1 7153
= 7154 7201
spec 1795 1 1796
refl 7152
law 7204
subst 7202 1131 1539 7203 7205
subst 7155 7156 7008 7200 7206
* 1424 8
+ 1802 4311
= 7208 7209
all 7210
spec 74 1124 1468
spec 7211 1 7212
spec 5782 4791 7213
subst 7150 7152 7008 7207 7214
= 6895 1794
= 6894 8
spec 1874 127 1875
refl 1140
law 7219
subst 7217 1139 4791 7218 7220
refl 1141
law 7222
subst 7216 1140 4793 7221 7223
subst 7146 7147 7008 7215 7224
refl 6915
law 7226
subst 7145 1141 7008 7225 7227
subst 7007 7055 7010 7143 7228
subst 7007 7010 6939 7054 7229
refl 6916
law 7231
subst 7006 6915 6939 7230 7232
subst 6936 6940 6931 7004 7233
subst 6935 6916 6931 7234 7232
+ 1385 991
+ 1539 7236
+ 7237 6937
+ 1005 1127
+ 1561 7239
+ 7240 6943
= 7241 1
+ 7236 6937
+ 1539 7243
+ 7239 6943
+ 1561 7245
= 7246 6952
= 7245 1
+ 991 6937
+ 1385 7249
+ 1127 6943
+ 1005 7251
= 7252 6959
= 7251 1
+ 991 6927
+ 6926 7255
+ 1127 6942
+ 6941 7257
+ 6941 1
= 7258 7259
= 5213 7005
spec 15 991 1468
spec 7261 6927 7262
refl 7256
law 7264
subst 7260 7255 6928 7263 7265
+ 1127 7259
+ 6941 5213
= 7267 7268
+ 1124 8
+ 1124 1
+ 5 7271
= 7270 7272
all 7273
spec 34 991 1468
spec 7274 6926 7275
spec 7269 6927 7276
subst 7254 7256 6929 7266 7277
refl 7250
law 7279
subst 7253 7249 6929 7278 7280
+ 7239 1
+ 1005 5213
= 7282 7283
spec 6985 991 6986
spec 7284 6937 7285
subst 7248 7250 6930 7281 7286
refl 7244
law 7288
subst 7247 7243 6930 7287 7289
+ 7240 1
+ 1561 7282
= 7291 7292
spec 7000 7236 7001
spec 7293 6937 7294
subst 7242 7244 6931 7290 7295
+ 7237 6912
+ 7240 6918
= 7298 7291
= 6918 1
+ 5 127
* 1507 7301
* 1537 3610
= 7303 1
* 1507 127
+ 7064 7305
* 1537 142
+ 7066 7307
= 7308 1
+ 6926 7305
+ 6941 7307
= 7311 7259
= 7307 1
* 710 1481
* 991 1506
= 7315 1
* 4791 1124
* 4870 1
* 142 1291
= 7318 7319
spec 7173 710 7174
spec 7320 1124 7321
* 1139 1124
* 2771 1390
= 7324 1567
refl 7323
law 7326
subst 7325 1139 4791 7218 7327
= 1 7324
* 2771 1
* 991 746
= 7330 7331
spec 4663 127 4664
spec 7332 1124 7333
subst 7329 7323 7314 7334 7327
subst 7316 7323 7317 7328 7335
subst 7316 7317 6927 7322 7336
* 710 1793
* 991 4507
= 7339 1291
refl 7338
law 7341
subst 7340 1793 1481 1797 7342
spec 7098 127 7099
subst 7313 7338 7314 7343 7344
subst 7313 7314 6927 7337 7345
refl 7310
law 7347
subst 7312 7305 6927 7346 7348
+ 1 7307
= 7308 7350
refl 7306
law 7352
subst 7351 7064 6926 7102 7353
subst 7309 7310 6937 7349 7354
* 1537 25
+ 7066 7096
= 7356 7357
* 6965 8
* 6965 5
* 6965 1
+ 7360 7361
= 7359 7362
all 7363
spec 74 1507 1468
spec 7364 5 7365
spec 7358 127 7366
subst 7304 7306 6937 7355 7367
* 1507 150
* 1537 148
= 7370 7096
spec 3536 5 3537
refl 7369
law 7373
subst 7371 150 7301 7372 7374
* 1 148
= 6918 7376
refl 6912
law 7378
subst 7377 1125 1507 7134 7379
subst 7300 7369 7302 7375 7380
subst 7300 7302 6937 7368 7381
refl 7297
law 7383
subst 7299 6912 6937 7382 7384
+ 1 6918
= 6924 7386
= 6923 1
+ 1539 1385
+ 7389 991
+ 1561 1005
+ 7391 1
+ 1561 6959
= 7392 7393
spec 7000 1385 7001
spec 7394 991 7395
= 6923 7005
= 6922 1
+ 1385 1539
+ 1 1005
= 6959 7400
spec 15 1385 1468
spec 7401 1539 7402
+ 1385 1131
+ 1005 1822
= 7405 6959
refl 7404
law 7407
subst 7406 1131 1539 7203 7408
+ 1 1822
= 6922 7410
refl 1132
law 7412
subst 7411 744 1385 7108 7413
subst 7398 7404 7399 7409 7414
subst 7398 7399 7389 7403 7415
refl 1133
law 7417
subst 7397 1132 7389 7416 7418
subst 7388 7390 7237 7396 7419
refl 6921
law 7421
subst 7387 1133 7237 7420 7422
subst 6925 7297 7238 7385 7423
subst 6925 7238 6931 7296 7424
subst 6925 6931 6916 7235 7425
= 6919 7386
refl 6913
law 7428
subst 7427 1130 1133 1468 7429
subst 6920 6921 6916 7426 7430
* 17 1124
+ 4194 6927
+ 7432 7433
+ 6926 7434
= 1 6919
+ 7432 4194
+ 7437 6937
* 127 1390
+ 7439 4264
+ 7440 6943
= 7441 1
+ 6926 7433
+ 7432 7443
+ 7439 7259
+ 7439 1
+ 6941 7446
= 7445 7447
* 142 1424
+ 7449 8
+ 7449 1
+ 5 7451
= 7450 7452
all 7453
spec 34 7432 1468
spec 7454 6926 7455
spec 7448 7433 7456
+ 4194 6937
+ 7432 7458
+ 4264 6943
+ 7439 7460
= 7461 7446
+ 4264 7259
+ 4264 1
+ 6941 7464
= 7463 7465
+ 4427 8
+ 4427 1
+ 5 7468
= 7467 7469
all 7470
spec 34 4194 1468
spec 7471 6926 7472
spec 7466 6927 7473
refl 7459
law 7475
subst 7462 7458 7443 7474 7476
+ 7440 1
+ 7439 7464
= 7478 7479
+ 7449 5
+ 7481 1
= 7482 7450
all 7483
spec 23 7432 1468
spec 7484 4194 7485
spec 7480 6937 7486
subst 7442 7459 7444 7477 7487
subst 7442 7444 7435 7457 7488
+ 7437 6912
+ 7440 6918
= 7491 7478
refl 7490
law 7493
subst 7492 6912 6937 7382 7494
= 6917 1
+ 4194 7432
+ 1 4264
= 7464 7498
spec 15 4194 1468
spec 7499 7432 7500
+ 4194 1129
+ 4264 4262
= 7503 7464
spec 1795 17 1796
refl 7502
law 7506
subst 7504 1129 7432 7505 7507
= 6917 6684
spec 4751 127 4752
refl 1130
law 7511
subst 7509 865 4194 7510 7512
subst 7496 7502 7497 7508 7513
subst 7496 7497 7437 7501 7514
subst 7427 1130 7437 7515 7429
subst 6920 7490 7438 7495 7516
subst 6920 7438 7435 7489 7517
subst 7436 6913 7435 7518 7429
+ 6926 7432
+ 7520 7433
+ 6941 7439
+ 7522 1
= 7523 7447
spec 6971 7432 6972
spec 7524 7433 7525
* 1126 127
+ 7520 7527
+ 7522 6909
= 7529 7523
= 6909 1
* 7059 127
* 7061 142
= 7533 1
+ 865 7305
+ 1372 7307
= 7536 1
+ 4194 7305
+ 4264 7307
= 7539 7464
refl 7538
law 7541
subst 7540 7305 6927 7346 7542
= 7536 7350
refl 7535
law 7545
subst 7544 865 4194 7510 7546
subst 7537 7538 7433 7543 7547
spec 7115 127 7122
subst 7534 7535 7433 7548 7549
= 6909 1378
refl 7527
law 7552
subst 7551 1126 7059 7136 7553
subst 7531 7532 7433 7550 7554
refl 7528
law 7556
subst 7530 7527 7433 7555 7557
+ 1 6909
= 6910 7559
= 6892 1
+ 1377 17
* 1124 7562
+ 1375 127
* 1390 7564
= 7565 1
* 1124 1377
+ 7567 1129
* 1390 1375
+ 7569 4262
= 7570 1
+ 6926 1129
+ 6941 4262
= 7573 7259
refl 7572
law 7575
subst 7574 1129 7432 7505 7576
= 7570 6684
= 7569 1
* 5 1125
* 17 6900
= 7581 70
refl 7580
law 7583
subst 7582 1125 1507 7134 7584
* 1533 710
* 1531 1
* 17 1794
= 7587 7588
spec 2696 1124 2697
spec 7589 710 7590
* 1863 710
* 4138 991
= 7593 1484
refl 7592
law 7595
subst 7594 1863 1533 7092 7596
= 1 7593
* 4138 1
* 1390 70
= 7599 7600
spec 7190 5 7191
spec 7601 710 7602
subst 7598 7592 7567 7603 7596
subst 7579 7592 7586 7597 7604
subst 7579 7586 7580 7591 7605
subst 7579 7580 6926 7585 7606
refl 7568
law 7608
subst 7578 7567 6926 7607 7609
subst 7571 7572 7520 7577 7610
* 1390 3620
+ 7569 1794
= 7612 7613
spec 7211 1377 7212
spec 7614 17 7615
subst 7566 7568 7520 7611 7616
= 6892 1794
= 6891 1
+ 17 1377
= 128 3592
spec 15 17 1468
spec 7621 1377 7622
= 6891 128
refl 1135
law 7625
subst 7624 711 1377 1977 7626
subst 7619 7620 7562 7623 7627
refl 1136
law 7629
subst 7618 1135 7562 7628 7630
subst 7561 7563 7520 7617 7631
+ 1136 7527
refl 7633
law 7634
subst 7560 1136 7520 7632 7635
subst 6911 7528 7521 7558 7636
subst 6911 7521 7435 7526 7637
subst 6911 7435 6913 7519 7638
subst 6911 6913 6916 7431 7639
subst 6898 1126 1127 6908 7640
intro 7641
intro 7642
gen 7643
gen 7644
gen 7645
gen 7646
gen 7647
gen 7648
gen 7649
gen 7650
gen 7651
mp 1156 6890 7652
intro 7653
imp 510 881
imp 338 7655
spec 1099 5 1468
spec 7656 1 7657
mp 945 1468 1468
intro 7659
intro 7660
mp 947 1468 7661
intro 7662
dne 7663
mp 942 1468 1468
intro 7665
intro 7666
mp 944 7664 7667
intro 7668
dne 7669
spec 941 5 7670
mp 1104 1468 1468
intro 7672
intro 7673
mp 1116 1468 7674
intro 7675
dne 7676
mp 1104 7671 7677
mp 1114 1468 1468
intro 7679
intro 7680
mp 1116 1468 7681
intro 7682
dne 7683
mp 1108 1468 1468
intro 7685
intro 7686
mp 1113 7684 7687
intro 7688
dne 7689
mp 1108 7678 7690
mp 291 7658 7691
mp 1111 1468 1468
intro 7693
intro 7694
mp 1113 7684 7695
intro 7696
dne 7697
spec 1110 1 7698
mp 661 1468 1468
intro 7700
intro 7701
mp 947 1468 7702
intro 7703
dne 7704
mp 661 7699 7705
mp 510 1468 1468
intro 7707
intro 7708
mp 944 7664 7709
intro 7710
dne 7711
mp 510 7706 7712
mp 258 7692 7713
intro 7714
intro 7715
gen 7716
gen 7717
gen 7718
gen 7719
mp 1123 7654 7720
intro 7721
spec 3798 1 3799
imp 207 136
imp 338 7724
spec 312 5 1468
spec 7725 1 7726
mp 291 7727 1468
mp 207 7728 1468
mp 123 7723 7729
spec 312 1 1468
spec 311 5 7731
mp 258 7732 1468
mp 293 7733 1468
mp 219 7730 7734
mp 119 1468 7735
intro 7736
subst 119 0 5 2173 1468
intro 7738
= 48 17
imp 7740 89
all 7741
imp 7742 89
spec 286 5 1468
subst 510 1 0 1468 1468
mp 7743 7744 7745
mp 292 7739 7746
subst 261 1 5 7747 2145
mp 119 1468 7748
intro 7749
mp 207 7737 7750
intro 7751
dne 7752
mp 119 1468 7753
intro 7754
subst 881 0 1 2146 1468
intro 7756
spec 286 1 1468
subst 258 5 0 1468 1468
mp 285 7758 7759
mp 206 7757 7760
mp 119 1468 7761
intro 7762
mp 293 7755 7763
intro 7764
dne 7765
intro 7766
intro 7767
gen 7768
gen 7769
mp 1100 7722 7770
intro 7771
imp 661 89
imp 510 7773
imp 267 7774
all 7775
imp 661 494
imp 267 7777
all 7778
imp 7779 2447
spec 556 5 1468
spec 7780 17 7781
imp 2266 89
imp 254 7783
spec 204 51 1468
spec 7784 1 7785
mp 254 1468 1468
intro 7787
intro 7788
mp 266 1468 7789
intro 7790
dne 7791
mp 254 7786 7792
subst 261 1 51 1468 2145
mp 2266 7793 7794
intro 7795
imp 661 1059
spec 7797 1 1468
mp 510 7798 1468
= 59 470
imp 7800 89
all 7801
imp 7802 89
imp 7803 258
imp 258 7803
imp 7805 89
imp 7804 7806
= 59 2969
imp 7808 89
all 7809
imp 7810 89
imp 7811 510
imp 510 7811
imp 7813 89
imp 7812 7814
imp 7815 89
imp 1077 7816
imp 258 3247
all 7818
= 59 161
imp 7820 89
all 7821
imp 7822 89
imp 7823 258
imp 258 7823
imp 7825 89
imp 7824 7826
imp 7827 89
imp 7819 7828
all 7829
spec 1085 5 1468
spec 7830 5 7831
spec 7817 1 7832
mp 518 1468 1468
intro 7834
intro 7835
mp 520 1468 7836
intro 7837
dne 7838
spec 517 1 7839
mp 258 7840 1468
mp 260 7841 1468
subst 661 1 5 7842 1468
mp 1108 1468 7843
intro 7844
dne 7845
intro 7846
intro 7847
gen 7848
mp 1061 7833 7849
mp 7804 1468 1468
intro 7851
intro 7852
mp 7807 7850 7853
intro 7854
dne 7855
= 59 2970
imp 7857 89
all 7858
imp 7859 89
= 70 3855
imp 7861 89
all 7862
imp 7863 89
+ 3855 5
= 70 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 291
imp 7864 7870
spec 690 470 1747
spec 7871 365 7872
= 70 744
imp 7874 89
all 7875
imp 7876 89
imp 1104 7877
spec 1056 17 1808
spec 7878 17 7879
mp 510 7880 1468
mp 7811 7873 7881
subst 291 127 2967 1468 1468
mp 7860 7882 7883
mp 7803 7856 7884
mp 258 1468 7885
intro 7886
mp 258 1468 1468
intro 7888
mp 494 7887 7889
intro 7890
dne 7891
mp 258 7799 7892
mp 259 7796 7893
intro 7894
intro 7895
intro 7896
gen 7897
mp 7776 7782 7898
intro 7899
intro 7900
gen 7901
gen 7902
gen 7903
mp 1096 7772 7904
intro 7905
imp 1019 258
imp 258 1019
imp 7908 89
imp 7907 7909
= 59 4194
imp 7911 89
all 7912
imp 7913 89
imp 7914 510
imp 510 7914
imp 7916 89
imp 7915 7917
imp 7918 89
imp 7819 7919
imp 7823 661
imp 661 7823
imp 7922 89
imp 7921 7923
imp 7924 89
imp 1061 7925
all 7926
spec 1073 5 1468
spec 7927 17 7928
spec 7920 1 7929
mp 1077 7930 1468
mp 7907 1468 1468
intro 7932
intro 7933
mp 7910 7931 7934
intro 7935
dne 7936
subst 291 69 2666 4821 1468
mp 1019 7937 7938
intro 7939
mp 1078 1468 7940
= 1 813
refl 69
law 7943
subst 7942 69 2666 4821 7944
= 70 163
imp 7946 89
all 7947
imp 7948 89
imp 1108 7949
spec 1056 5 1808
spec 7950 17 7951
mp 258 7952 1468
subst 291 2666 69 7945 7953
intro 7954
mp 1079 7941 7955
intro 7956
intro 7957
gen 7958
gen 7959
gen 7960
mp 1086 7906 7961
intro 7962
spec 53 17 1468
= 59 163
imp 7965 89
all 7966
imp 7967 89
imp 510 1038
imp 258 7969
all 7970
imp 7971 89
imp 1034 7972
imp 7973 89
imp 7974 89
imp 97 7975
imp 7976 89
= 59 865
imp 7978 89
all 7979
imp 7980 89
* 142 51
= 59 7982
imp 7983 89
all 7984
imp 7985 89
imp 7981 7986
imp 7823 7987
imp 2342 7988
= 59 3980
imp 7990 89
all 7991
imp 7992 89
imp 1014 7993
imp 1019 7994
imp 2355 7995
all 7996
imp 1009 1019
imp 1014 7998
imp 6309 7999
all 8000
all 8001
spec 1026 1 1468
spec 1025 5 8003
spec 8002 51 8004
spec 7997 17 8005
spec 7989 1 8006
spec 1049 1 1468
spec 1048 5 8008
mp 1061 8009 1468
mp 7977 8007 8010
= 2684 70
spec 7966 17 1468
= 1 163
refl 70
law 8015
subst 8014 70 2684 3017 8016
mp 8012 8013 8017
intro 8018
mp 7968 8011 8019
mp 1065 8020 1468
subst 291 3980 17 7964 8021
intro 8022
mp 1066 1468 8023
spec 7878 5 7879
mp 510 8025 1468
intro 8026
mp 1067 8024 8027
intro 8028
intro 8029
gen 8030
gen 8031
gen 8032
mp 1074 7963 8033
intro 8034
= 746 813
imp 8036 89
all 8037
imp 8038 89
* 127 64
= 8040 69
spec 8037 64 1468
* 142 2666
= 8043 1
* 330 5
* 744 17
= 8046 2684
refl 8045
law 8048
subst 8047 330 17 1468 8049
= 1 8046
spec 7173 1 7174
spec 3024 5 8052
subst 8051 8045 8040 8053 8049
subst 8044 8045 69 8050 8054
mp 8041 8042 8055
intro 8056
mp 8039 1468 8057
intro 8058
gen 8059
mp 333 1468 8060
intro 8061
dne 8062
intro 8063
gen 8064
gen 8065
gen 8066
mp 1058 8035 8067
intro 8068
spec 97 5 1468
mp 1034 1468 8070
mp 97 1468 2133
spec 1029 1 1468
spec 1028 51 8073
mp 258 7799 1468
mp 259 8074 8075
intro 8076
intro 8077
gen 8078
mp 1041 8072 8079
intro 8080
mp 1044 8071 8081
intro 8082
intro 8083
gen 8084
gen 8085
mp 1050 8069 8086
intro 8087
spec 92 5 1468
subst 338 5 1 1468 8089
intro 8090
gen 8091
gen 8092
mp 1030 8088 8093
intro 8094
= 59 4791
imp 8096 89
all 8097
imp 8098 89
= 59 1482
imp 8100 89
all 8101
imp 8102 89
= 59 4870
imp 8104 89
all 8105
imp 8106 89
imp 8107 258
imp 8103 8108
all 8109
imp 8110 89
imp 8099 8111
imp 8112 89
imp 8113 89
imp 1837 8114
imp 8115 89
imp 8116 89
all 8117
imp 1775 662
all 8119
imp 8120 89
imp 258 8121
imp 8122 89
imp 8123 89
imp 8103 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
spec 966 1385 1468
spec 8129 2996 8130
= 70 4194
imp 8132 89
all 8133
imp 8134 89
= 330 4791
imp 8136 89
all 8137
imp 8138 89
= 330 1382
imp 8140 89
all 8141
imp 8142 89
mp 8113 1468 1468
intro 8144
intro 8145
mp 8115 1468 8146
intro 8147
dne 8148
mp 8110 1468 1468
intro 8150
intro 8151
mp 8112 8149 8152
intro 8153
dne 8154
spec 8109 17 8155
= 1005 1005
spec 8141 710 1468
refl 1005
law 8159
mp 8157 8158 8160
intro 8161
mp 8143 8156 8162
= 1010 1010
spec 8137 142 1468
refl 1010
law 8166
mp 8164 8165 8167
intro 8168
mp 8139 8163 8169
= 330 4264
imp 8171 89
all 8172
imp 8173 89
= 70 4264
imp 8175 89
all 8176
imp 8177 89
imp 338 2142
imp 771 8179
= 713 17
imp 8181 89
all 8182
imp 8183 89
imp 291 2951
imp 8184 8185
all 8186
spec 342 17 1468
spec 8187 5 8188
spec 8180 4194 8189
= 330 4870
imp 8191 89
all 8192
imp 8193 89
= 330 1482
imp 8195 89
all 8196
imp 8197 89
* 710 1127
= 59 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 510
imp 1775 8204
= 70 4870
imp 8206 89
all 8207
imp 8208 89
all 8205
imp 8210 89
imp 8209 8211
= 70 1482
imp 8213 89
all 8214
imp 8215 89
imp 8212 89
imp 8217 89
imp 8216 8218
mp 8217 1468 1468
intro 8220
intro 8221
mp 8219 1468 8222
intro 8223
dne 8224
mp 8210 1468 1468
intro 8226
intro 8227
mp 8212 8225 8228
intro 8229
dne 8230
spec 8205 17 8231
mp 8198 8232 1468
mp 8194 8233 1468
mp 334 8190 8234
= 59 4427
imp 8236 89
all 8237
imp 8238 89
* 1162 1
= 8240 711
imp 8241 89
all 8242
imp 8243 89
imp 291 8244
= 4811 1164
imp 8246 89
all 8247
imp 8248 89
imp 291 8249
all 8250
spec 975 127 1468
spec 8251 1 8252
spec 8245 142 8253
imp 1716 995
imp 1709 8255
= 713 991
imp 8257 89
all 8258
imp 8259 89
all 8256
imp 8261 89
imp 8260 8262
= 713 1127
imp 8264 89
all 8265
imp 8266 89
imp 8263 89
imp 8268 89
imp 8267 8269
mp 8268 1468 1468
intro 8271
intro 8272
mp 8270 1468 8273
intro 8274
dne 8275
mp 8261 1468 1468
intro 8277
intro 8278
mp 8263 8276 8279
intro 8280
dne 8281
spec 8256 1 8282
= 3022 1482
imp 8284 89
all 8285
imp 8286 89
imp 918 89
imp 6414 89
imp 8244 291
imp 8289 8290
imp 4171 89
imp 8249 291
imp 8292 8293
all 8294
spec 981 127 1468
spec 8295 1 8296
spec 8291 991 8297
mp 8288 8298 1468
= 1 744
refl 330
law 8301
subst 8300 330 5 1468 8302
mp 8216 1468 1468
intro 8304
intro 8305
mp 8219 1468 8306
intro 8307
dne 8308
subst 1775 5 330 8303 8309
mp 8287 8299 8310
mp 1716 8283 8311
= 3022 4870
imp 8313 89
all 8314
imp 8315 89
spec 8291 710 8297
mp 8288 8317 1468
mp 8209 1468 1468
intro 8319
intro 8320
mp 8212 8225 8321
intro 8322
dne 8323
subst 8203 5 330 8303 8324
mp 8316 8318 8325
mp 995 8312 8326
mp 784 8254 8327
subst 8239 330 5 1468 8328
mp 8178 8235 8329
mp 8174 1468 8330
intro 8331
gen 8332
mp 337 8170 8333
intro 8334
dne 8335
mp 8135 1468 8336
intro 8337
gen 8338
mp 8118 8131 8339
intro 8340
dne 8341
mp 1019 1468 8342
intro 8343
= 3013 0
spec 49 17 1468
subst 8345 0 5 2173 8346
refl 2666
law 8348
subst 4192 2666 0 8347 8349
spec 102 1 1468
subst 291 0 2666 8350 8351
mp 1019 1468 8352
intro 8353
mp 293 8344 8354
intro 8355
dne 8356
intro 8357
intro 8358
intro 8359
gen 8360
gen 8361
gen 8362
gen 8363
gen 8364
mp 1027 8095 8365
intro 8366
spec 332 1 1468
= 142 208
imp 8369 89
all 8370
spec 213 127 1468
mp 8288 8372 1468
= 163 17
* 163 208
= 8375 235
* 161 208
* 127 208
= 8377 8378
= 161 127
imp 8379 8380
* 1139 208
= 8382 236
= 1139 5
imp 8383 8384
all 8385
spec 244 163 1468
spec 8386 17 8387
spec 8381 1 8388
* 161 1
= 8390 330
* 161 710
= 8392 1
* 865 5
* 1372 17
= 8395 1
subst 8396 161 1010 4753 1468
* 5 4194
= 1 8395
* 4194 5
* 4264 17
= 8401 1
* 127 1385
* 142 1005
= 8404 1
* 2996 142
* 1010 1
* 17 746
= 8407 8408
spec 2696 127 2697
spec 8409 142 8410
* 163 142
= 8392 1384
spec 4681 5 4682
refl 8412
law 8415
subst 8413 163 2996 8414 8416
= 1 8392
* 142 70
= 8390 8419
spec 7173 5 7174
spec 8420 142 8421
subst 8418 8412 8403 8422 8416
subst 8405 8412 8406 8417 8423
subst 8405 8406 8398 8411 8424
* 127 744
* 142 1162
= 8427 746
refl 8426
law 8429
subst 8428 744 1385 7108 8430
* 4264 1
* 142 713
= 8432 8433
spec 7173 142 7174
spec 8434 5 8435
subst 8402 8426 8403 8431 8436
subst 8402 8403 8398 8425 8437
= 8395 2684
refl 8394
law 8440
subst 8439 865 4194 7510 8441
subst 8396 8400 8398 8438 8442
subst 8399 8394 8398 8443 8441
subst 8393 8406 8398 8411 8417
subst 8393 8398 8394 8444 8445
subst 8393 8394 1010 8397 8446
subst 8391 142 208 1468 8447
mp 8376 8389 8448
mp 8374 1468 8449
intro 8450
gen 8451
mp 8371 8373 8452
intro 8453
dne 8454
mp 288 8368 8455
intro 8456
mp 334 1468 8457
intro 8458
gen 8459
mp 971 1468 8460
intro 8461
dne 8462
intro 8463
intro 8464
gen 8465
gen 8466
gen 8467
mp 982 8367 8468
intro 8469
* 865 1
= 8471 161
imp 8472 89
all 8473
imp 8474 89
spec 8473 1 1468
= 8394 1
* 142 163
= 8478 746
refl 4966
law 8480
subst 8479 70 5 1468 8481
* 1 1015
= 1 8478
= 8478 1
* 127 2684
* 142 2996
= 8487 1
* 1 813
* 5 865
= 8490 59
refl 8489
law 8492
subst 8491 813 1015 4683 8493
* 3013 17
* 1385 1
* 5 746
= 8496 8497
spec 85 127 2679
spec 8498 17 8499
* 330 17
* 744 127
= 8502 3013
spec 4681 1 4682
refl 8501
law 8505
subst 8503 330 3013 8504 8506
= 1 8502
spec 3024 17 8052
subst 8508 8501 8486 8509 8506
subst 8488 8501 8495 8507 8510
subst 8488 8495 8489 8500 8511
subst 8488 8489 8483 8494 8512
subst 8479 70 2684 3017 8481
subst 8485 8486 8483 8513 8514
subst 8484 4966 8483 8515 8481
= 8400 1
* 17 3013
= 8403 1
* 2684 127
spec 3008 127 3009
* 70 127
= 8412 1378
refl 8522
law 8524
subst 8523 70 2684 3017 8525
= 1 8412
spec 2695 127 3027
subst 8527 8522 8518 8528 8525
subst 8519 8522 8520 8526 8529
subst 8519 8520 8483 8521 8530
= 8426 330
refl 4955
law 8533
subst 8532 330 3013 8504 8534
* 4194 1
* 127 746
= 8536 8537
spec 3025 127 3026
spec 8538 1 8539
subst 8517 4955 8518 8535 8540
subst 8517 8518 8483 8531 8541
= 8394 64
refl 968
law 8544
subst 8543 813 1015 4683 8545
subst 8477 4954 8483 8542 8546
subst 8477 8483 4966 8516 8547
subst 8477 4966 163 8482 8548
mp 969 8476 8549
intro 8550
mp 8475 1468 8551
intro 8552
gen 8553
mp 290 1468 8554
intro 8555
dne 8556
intro 8557
gen 8558
gen 8559
gen 8560
mp 976 8470 8561
intro 8562
imp 6224 89
all 8564
imp 8565 89
imp 4038 8566
= 25 142
imp 8568 89
all 8569
imp 8570 89
imp 8571 961
all 8572
spec 964 5 1468
spec 8573 5 8574
spec 8567 1 8575
spec 107 5 1468
mp 4028 8576 8577
gen 8578
gen 8579
mp 967 8563 8580
intro 8581
= 25 394
imp 8583 89
all 8584
imp 8585 89
imp 8586 961
all 8587
all 8588
imp 964 8589
all 8590
imp 3792 961
all 8592
all 8593
ind 964
imp 510 563
all 8596
imp 8597 89
imp 92 8598
imp 8599 89
imp 8600 89
imp 258 8601
imp 8602 89
spec 959 1 1468
imp 258 5944
all 8605
imp 8606 89
imp 5943 8607
imp 8608 89
imp 8609 89
imp 291 8610
imp 8611 89
spec 561 5 1468
mp 3792 8613 1468
subst 515 5 0 8614 2172
spec 571 1 1468
subst 8612 0 5 8615 8616
mp 8603 8604 8617
intro 8618
intro 8619
gen 8620
gen 8621
mp 8594 8595 8622
imp 616 261
= 623 17
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 601 8629
imp 8630 89
imp 622 8631
imp 8632 89
imp 8624 8633
imp 8634 89
imp 8635 89
all 8636
spec 656 1 1468
spec 655 5 8638
imp 948 89
all 8640
imp 8641 89
imp 801 89
all 8643
= 8 142
imp 8645 89
all 8646
imp 8647 89
= 25 710
imp 8649 89
all 8650
imp 8651 89
imp 8652 961
imp 6181 961
all 8654
spec 8655 1 1468
spec 8653 17 8656
= 7 434
imp 8658 89
all 8659
imp 8660 89
spec 247 1 1468
spec 246 127 8662
imp 3826 201
imp 928 8664
= 480 17
imp 8666 89
all 8667
imp 8668 89
imp 123 6281
imp 8669 8670
all 8671
spec 140 208 1468
spec 8672 17 8673
spec 8665 394 8674
mp 8632 1468 1468
intro 8676
intro 8677
mp 8634 1468 8678
intro 8679
dne 8680
mp 616 1468 3759
intro 8682
mp 3716 3723 8683
mp 622 8681 8684
mp 601 1468 1468
intro 8686
intro 8687
mp 8630 8685 8688
intro 8689
dne 8690
mp 601 8675 8691
mp 5878 8692 1468
mp 8661 8663 8693
mp 8648 8657 8694
imp 5969 89
all 8696
imp 8697 89
spec 8696 1 1468
= 17 127
imp 6414 8700
+ 713 127
= 8702 142
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
imp 864 8707
imp 8708 89
imp 2390 8709
imp 8710 89
imp 8701 8711
imp 8712 89
imp 661 4108
all 8714
imp 8715 89
imp 784 8716
imp 8717 89
imp 8718 89
imp 510 8719
imp 8720 89
imp 8721 5969
imp 8713 8722
= 5 142
imp 4171 8724
= 184 991
imp 8726 89
all 8727
imp 8728 89
+ 1291 17
= 8730 710
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 4177 8737
imp 8738 89
imp 8725 8739
imp 8740 89
imp 510 6186
all 8742
imp 8743 89
imp 995 8744
imp 8745 89
imp 8746 89
imp 258 8747
imp 8748 89
imp 8749 4116
imp 8741 8750
all 8751
imp 4387 919
= 184 1127
imp 8754 89
all 8755
imp 8756 89
+ 1855 17
= 8758 127
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8757 8763
imp 8764 89
imp 4392 8765
imp 8766 89
imp 8753 8767
imp 8768 89
imp 1709 671
all 8770
imp 8771 89
imp 510 8772
imp 8773 89
imp 8774 89
imp 1716 8775
imp 8776 89
imp 6351 8777
imp 8769 8778
all 8779
all 8780
spec 953 127 1468
spec 8781 17 8782
spec 8752 5 8783
spec 8723 1 8784
mp 940 8785 1468
mp 801 8786 1468
mp 948 8699 8787
intro 8788
mp 8698 1468 8789
intro 8790
gen 8791
mp 8644 8695 8792
intro 8793
dne 8794
mp 8642 1468 8795
intro 8796
gen 8797
mp 8637 8639 8798
intro 8799
dne 8800
mp 961 1468 8801
intro 8802
subst 8612 0 5 2173 8616
mp 8603 8604 8804
intro 8805
mp 961 1468 8806
intro 8807
mp 293 8803 8808
intro 8809
dne 8810
intro 8811
gen 8812
gen 8813
intro 8814
gen 8815
mp 8591 8623 8816
mp 965 8582 8817
intro 8818
imp 784 4108
all 8820
imp 8821 89
imp 784 8822
imp 8823 89
imp 8824 89
imp 661 8825
imp 8826 89
imp 8827 5969
imp 510 4108
all 8829
imp 8830 89
imp 784 8831
imp 8832 89
imp 8833 89
imp 258 8834
imp 8835 89
imp 5035 8836
all 8837
spec 682 17 1468
spec 8838 127 8839
spec 8828 1 8840
= 722 5058
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
= 3505 4098
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8721 8827
imp 8855 8856
+ 710 1142
= 8858 2396
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 784 6186
all 8866
imp 8867 89
imp 995 8868
imp 8869 89
imp 8870 89
imp 661 8871
imp 8872 89
imp 8873 8749
imp 8865 8874
all 8875
imp 661 6335
all 8877
imp 8878 89
imp 1716 8879
imp 8880 89
imp 8881 89
imp 510 8882
imp 8883 89
imp 8884 6351
imp 2588 8885
all 8886
all 8887
spec 806 127 1468
spec 8888 5 8889
spec 8876 17 8890
spec 8857 1 8891
imp 6414 617
+ 713 5
= 8894 142
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 874 8899
imp 8900 89
imp 2390 8901
imp 8902 89
imp 8893 8903
imp 8904 89
= 2622 4098
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8905 8912
imp 292 3210
= 641 710
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 317 8919
imp 8920 89
imp 443 8921
imp 8922 89
imp 8914 8923
imp 8924 89
+ 991 330
= 698 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8925 8933
all 8934
spec 916 17 1468
spec 8935 127 8936
spec 8913 5 8937
mp 940 8938 1468
mp 8848 8892 8939
mp 801 8940 1468
mp 793 8841 8941
intro 8942
intro 8943
gen 8944
gen 8945
gen 8946
gen 8947
mp 954 8819 8948
intro 8949
imp 616 206
+ 163 1
= 8952 142
imp 8953 89
imp 812 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 622 8959
imp 8960 89
imp 8951 8961
imp 8962 89
imp 8963 89
all 8964
= 602 710
imp 8966 89
imp 601 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 443 8972
imp 8973 89
imp 831 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
spec 839 17 1468
spec 8979 5 8980
+ 710 746
= 745 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
spec 8987 1 1468
+ 5 70
+ 127 5930
= 8991 8992
spec 908 0 1468
= 698 1
+ 163 17
= 8996 1
+ 142 5921
= 1 8998
= 8998 1
+ 127 0
add0 127
law 9002
= 8998 143
refl 8992
law 9005
subst 9004 5930 0 6045 9006
subst 9000 9001 127 9003 9007
subst 8999 8992 127 9008 9006
imp 616 6415
= 184 127
imp 9011 89
all 9012
imp 9013 89
+ 330 17
= 9015 142
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9014 9020
imp 9021 89
imp 622 9022
imp 9023 89
imp 9010 9024
imp 9025 89
imp 918 292
= 162 710
imp 9028 89
imp 874 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 924 9034
imp 9035 89
imp 9027 9036
imp 9037 89
imp 918 3210
= 6087 710
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 812 9044
imp 9045 89
imp 924 9046
imp 9047 89
imp 9039 9048
imp 9049 89
imp 9050 8953
imp 9038 9051
imp 6414 292
+ 1162 1
= 9054 991
imp 9055 89
imp 2394 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 2390 9061
imp 9062 89
imp 9053 9063
imp 9064 89
imp 6414 6449
= 8894 991
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 874 9071
imp 9072 89
imp 2390 9073
imp 9074 89
imp 9066 9075
imp 9076 89
imp 9077 876
imp 9065 9078
all 9079
= 814 1127
imp 9081 89
imp 812 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 622 9087
imp 9088 89
imp 808 9089
imp 9090 89
= 1 991
imp 616 9092
= 623 1127
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 601 9098
imp 9099 89
imp 622 9100
imp 9101 89
imp 9093 9102
imp 9103 89
= 602 991
imp 9104 9105
imp 9091 9106
all 9107
all 9108
spec 904 127 1468
spec 9109 17 9110
spec 9080 1 9111
spec 9052 5 9112
mp 8963 9113 1468
mp 9026 9114 1468
subst 8997 127 8992 9009 9115
+ 2684 5
= 1 8996
= 8996 42
refl 641
law 9120
subst 9119 70 2684 3017 9121
subst 9118 641 9117 9122 9121
+ 5 2684
spec 5592 2684 5593
= 698 25
refl 8991
law 9127
subst 9126 70 2684 3017 9128
subst 8995 9124 9117 9125 9129
subst 8995 9117 641 9123 9130
subst 8995 641 8992 9116 9131
mp 8993 8994 9132
intro 9133
mp 910 8990 9134
intro 9135
mp 8989 1468 9136
intro 9137
gen 9138
mp 8965 8981 9139
intro 9140
dne 9141
intro 9142
gen 9143
gen 9144
gen 9145
mp 917 8950 9146
intro 9147
imp 918 616
+ 865 1
= 9150 710
imp 9151 89
imp 874 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 924 9157
imp 9158 89
imp 9149 9159
imp 9160 89
imp 9050 818
imp 9161 9162
imp 924 9163
imp 9077 879
imp 9065 9165
imp 2390 9166
all 9167
imp 9105 89
imp 601 9169
imp 9170 89
imp 9104 9171
imp 9091 9172
imp 622 9173
all 9174
all 9175
spec 898 127 1468
spec 9176 17 9177
spec 9168 5 9178
spec 9164 1 9179
mp 622 9180 8684
mp 825 9181 1468
mp 634 9182 1468
mp 603 1468 1468
intro 9184
intro 9185
mp 605 9183 9186
intro 9187
dne 9188
mp 603 1468 9189
intro 9190
+ 813 5
= 9192 1
mp 618 1468 1468
intro 9194
intro 9195
mp 633 1468 9196
intro 9197
dne 9198
mp 616 9199 1468
= 9192 13
= 813 1
* 0 5
spec 49 5 1468
= 813 2684
subst 9205 17 0 1468 7944
subst 9202 9203 0 9204 9206
refl 602
law 9208
subst 9201 69 0 9207 9209
subst 9193 2 1 2177 9210
subst 9193 1 127 9200 9211
mp 603 1468 9212
intro 9213
mp 977 9191 9214
intro 9215
dne 9216
intro 9217
intro 9218
gen 9219
gen 9220
gen 9221
gen 9222
mp 905 9148 9223
intro 9224
mp 822 1468 1468
intro 9226
intro 9227
mp 824 1468 9228
intro 9229
dne 9230
mp 622 9231 1468
= 9192 142
imp 9233 89
imp 928 9234
imp 9235 89
= 929 710
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 928 9241
imp 9242 89
imp 864 9238
imp 9244 89
+ 1372 1
= 9246 991
imp 9247 89
imp 2394 9248
imp 9249 89
= 127 1
imp 919 89
imp 9251 9252
+ 865 5
= 9254 710
imp 9255 89
imp 6151 9256
imp 9257 89
+ 1372 17
= 9259 991
imp 9260 89
imp 6273 9261
imp 9262 89
+ 711 1
= 9264 991
imp 9265 89
imp 2394 9266
imp 9267 89
= 142 5
imp 9269 882
imp 9270 89
imp 9268 9271
imp 9263 9272
= 435 1127
imp 9274 89
all 9275
imp 9276 89
+ 1475 127
= 9278 1127
imp 9279 89
imp 9277 9280
imp 9281 89
+ 1164 1
= 9283 1127
imp 9284 89
imp 4214 9285
imp 9286 89
= 710 5
imp 9251 89
imp 9288 9289
imp 9290 89
imp 9287 9291
imp 9282 9292
all 9293
= 480 1124
imp 9295 89
all 9296
imp 9297 89
+ 1370 17
= 9299 1124
imp 9300 89
imp 9298 9301
imp 9302 89
= 7 1124
imp 9304 89
all 9305
imp 9306 89
+ 1142 1
= 9308 1124
imp 9309 89
imp 9307 9310
imp 9311 89
= 991 5
imp 9313 882
imp 9314 89
imp 9312 9315
imp 9303 9316
all 9317
all 9318
= 480 1390
imp 9320 89
all 9321
imp 9322 89
= 5148 1390
imp 9324 89
imp 9323 9325
imp 9326 89
= 7 1390
imp 9328 89
all 9329
imp 9330 89
+ 1863 1
= 9332 1390
imp 9333 89
imp 9331 9334
imp 9335 89
imp 9336 884
imp 9327 9337
all 9338
all 9339
all 9340
= 866 1424
imp 9342 89
imp 864 9343
imp 9344 89
= 875 1424
imp 9346 89
imp 874 9347
imp 9348 89
imp 9349 884
imp 9345 9350
all 9351
all 9352
all 9353
all 9354
spec 891 710 1468
spec 9355 142 9356
spec 9341 127 9357
spec 9319 5 9358
spec 9294 1 9359
spec 9273 17 9360
mp 9258 9361 1468
mp 9245 9362 1468
mp 919 1468 1468
intro 9364
intro 9365
mp 9253 9363 9366
intro 9367
dne 9368
subst 9250 5 17 9369 1468
intro 9370
mp 864 1468 1468
mp 9237 9372 1468
intro 9373
mp 9245 9371 9374
mp 870 1468 9375
intro 9376
gen 9377
mp 9239 1468 9378
intro 9379
dne 9380
intro 9381
mp 9240 1468 1468
intro 9383
intro 9384
mp 9242 1468 9385
intro 9386
dne 9387
mp 9240 9382 9388
intro 9389
mp 928 1468 1468
intro 9391
intro 9392
mp 9242 1468 9393
intro 9394
dne 9395
mp 928 9390 9396
intro 9397
imp 918 8724
imp 924 9243
imp 9400 89
imp 9399 9401
mp 9400 1468 1468
intro 9403
intro 9404
mp 9402 1468 9405
intro 9406
dne 9407
mp 924 9408 1468
mp 9243 9398 9409
intro 9410
mp 815 1468 1468
intro 9412
intro 9413
mp 817 1468 9414
intro 9415
dne 9416
mp 815 9411 9417
intro 9418
mp 817 1468 3233
intro 9420
dne 9421
mp 812 9419 9422
intro 9423
mp 818 9424 1468
mp 9236 1468 9425
intro 9426
gen 9427
mp 820 9232 9428
intro 9429
dne 9430
intro 9431
intro 9432
intro 9433
gen 9434
gen 9435
gen 9436
gen 9437
mp 899 9225 9438
intro 9439
= 710 208
imp 9441 89
all 9442
spec 573 142 1468
= 298 394
imp 9445 89
all 9446
imp 9447 89
= 298 434
imp 9449 89
all 9450
imp 9451 89
imp 6291 302
imp 9452 9453
spec 2261 183 2262
spec 9454 142 9455
imp 112 578
spec 190 0 1468
spec 9457 17 9458
mp 3720 9459 3722
mp 9448 9456 9460
intro 9372
intro 9462
mp 869 1468 9463
intro 9464
dne 9465
mp 864 9461 9466
mp 2390 9444 9467
= 142 17
imp 880 89
imp 9469 9470
imp 9471 89
= 435 6
imp 9473 89
all 9474
imp 9475 89
* 208 142
+ 9477 127
= 9478 991
imp 9479 89
imp 9476 9480
imp 9481 89
* 208 17
+ 9483 5
= 9484 991
imp 9485 89
imp 188 9486
imp 9487 89
= 128 710
imp 9489 89
all 9490
imp 9491 89
= 3622 127
imp 9493 89
all 9494
imp 9495 89
= 8 991
imp 9497 89
all 9498
imp 9499 89
= 710 1
imp 9500 9501
imp 6277 9502
spec 229 142 1468
spec 9503 17 9504
= 480 183
imp 9506 89
all 9507
imp 9508 89
* 6 127
+ 9510 17
= 9511 1127
+ 58 142
= 9513 1127
imp 9514 8648
imp 9512 9515
imp 9509 9516
= 435 394
imp 9518 89
all 9519
imp 9520 89
* 183 5
+ 9522 127
= 9523 1124
* 183 1
+ 9525 710
= 9526 1124
imp 9527 219
imp 9524 9528
imp 9521 9529
all 9530
+ 841 1
= 9532 434
imp 9533 89
all 9534
imp 9535 89
* 394 5
+ 9537 142
= 9538 1390
+ 584 17
= 9540 1390
imp 9541 219
imp 9539 9542
imp 9536 9543
all 9544
all 9545
= 847 1424
= 850 1424
imp 9548 219
imp 9547 9549
imp 845 9550
all 9551
all 9552
all 9553
= 847 1515
= 850 1515
imp 9556 219
imp 9555 9557
imp 845 9558
all 9559
all 9560
all 9561
all 9562
spec 859 991 1468
spec 9563 1 9564
spec 9554 5 9565
spec 9546 127 9566
spec 9531 17 9567
spec 9517 142 9568
mp 188 9569 1468
mp 9485 9570 1468
mp 9479 9571 1468
mp 9496 9505 9572
= 9532 183
imp 9574 89
all 9575
imp 9576 89
* 6 710
+ 9578 142
= 9579 1127
+ 58 17
= 9581 1127
imp 9582 9500
imp 9580 9583
imp 9577 9584
+ 6254 1
= 9586 394
imp 9587 89
all 9588
imp 9589 89
+ 9522 710
= 9591 1124
+ 9525 127
= 9593 1124
imp 9594 219
imp 9592 9595
imp 9590 9596
all 9597
s 1127
+ 9599 1
= 9600 434
imp 9601 89
all 9602
imp 9603 89
+ 9537 991
= 9605 1390
imp 9606 9542
imp 9604 9607
all 9608
all 9609
spec 9554 127 9565
spec 9610 5 9611
spec 9598 142 9612
spec 9585 17 9613
mp 9476 9614 1468
mp 9479 9615 1468
mp 9485 9616 1468
mp 9492 9573 9617
mp 9469 1468 9618
+ 9477 5
= 9478 9620
= 3535 42
imp 9622 9469
= 3623 13
imp 9624 9288
all 9625
spec 46 127 1468
spec 9626 5 9627
spec 9623 9477 9628
= 9579 1
= 1127 1
= 9511 9581
refl 142
law 9633
subst 6449 142 17 9618 9634
refl 9484
law 9636
subst 9632 17 142 9635 9637
= 1 9511
subst 9639 9484 991 1468 9637
subst 9631 9484 9620 9638 9640
subst 9630 991 9620 9641 1468
mp 9621 9629 9642
mp 880 9619 9643
intro 9644
intro 9645
mp 9485 1468 1468
intro 9647
intro 9648
mp 9487 1468 9649
intro 9650
dne 9651
mp 9485 9646 9652
intro 9653
mp 188 1468 1468
intro 9655
intro 9656
mp 9487 1468 9657
intro 9658
dne 9659
mp 188 9654 9660
intro 9661
+ 3013 17
= 9663 1127
imp 9664 89
imp 6281 9665
imp 9666 89
subst 9667 710 208 1468 1468
mp 9488 9662 9668
intro 9669
mp 9479 1468 1468
intro 9671
intro 9672
mp 9481 1468 9673
intro 9674
dne 9675
mp 9479 9670 9676
intro 9677
mp 9476 1468 1468
intro 9679
intro 9680
mp 9481 1468 9681
intro 9682
dne 9683
mp 9476 9678 9684
intro 9685
= 9532 5
imp 9687 89
all 9688
imp 9689 89
+ 1384 142
= 9691 1127
imp 9692 89
imp 9690 9693
imp 9694 89
subst 9695 710 208 1468 1468
mp 9482 9686 9696
mp 9472 1468 9697
intro 9698
gen 9699
mp 9443 9468 9700
intro 9701
dne 9702
intro 9703
intro 9704
gen 9705
gen 9706
gen 9707
gen 9708
gen 9709
gen 9710
mp 892 9440 9711
intro 9712
* 841 17
+ 9714 142
s 9715
+ 9716 1
= 9717 9715
imp 9718 89
all 9719
imp 9720 89
spec 196 847 1468
* 841 5
+ 9723 127
+ 9724 1
= 9725 9715
imp 9726 89
all 9727
imp 9728 89
= 9717 9724
imp 9730 89
all 9731
imp 9732 89
* 6254 127
+ 9734 710
s 9735
+ 9736 1
* 6254 17
+ 9738 142
= 9737 9739
imp 9740 89
all 9741
imp 9742 89
+ 9739 1
= 9744 5
imp 9745 89
all 9746
imp 9747 89
= 9737 5
imp 9749 89
all 9750
imp 9751 89
imp 9748 9752
imp 9743 9753
* 9599 142
+ 9755 991
s 9756
+ 9757 1
= 9758 17
imp 9759 89
all 9760
imp 9761 89
= 9758 5
imp 9763 89
all 9764
imp 9765 89
imp 123 9766
imp 9762 9767
all 9768
s 847
spec 140 9770 1468
spec 9769 850 9771
spec 9754 847 9772
+ 9714 841
+ 9774 1
= 9775 9724
imp 9776 89
all 9777
imp 9778 89
= 9717 9774
imp 9780 89
all 9781
imp 9782 89
+ 9734 6254
= 9737 9784
imp 9785 89
all 9786
imp 9787 89
+ 9784 1
= 9789 5
imp 9790 89
all 9791
imp 9792 89
imp 9793 9752
imp 9788 9794
+ 846 434
spec 9769 9796 9771
spec 9795 850 9797
+ 9714 434
+ 9799 1
= 9800 9774
imp 9801 89
all 9802
imp 9803 89
= 9717 9799
imp 9805 89
all 9806
imp 9807 89
+ 9734 841
= 9737 9809
imp 9810 89
all 9811
imp 9812 89
+ 9809 1
= 9814 5
imp 9815 89
all 9816
imp 9817 89
imp 9818 9752
imp 9813 9819
+ 846 394
spec 9769 9821 9771
spec 9820 9796 9822
= 9770 9821
= 9716 1
imp 9825 9752
spec 125 9770 1468
spec 9826 9821 9827
= 1 9799
addS 846 127
law 9830
refl 9821
law 9832
subst 9829 9821 9770 9831 9833
mp 9824 9828 9834
mp 9808 9823 9835
+ 9714 1
= 9837 9714
imp 9838 89
all 9839
imp 9840 89
+ 9734 1
= 9842 9734
imp 9843 89
all 9844
imp 9845 89
+ 9734 5
= 9814 9847
imp 9848 89
all 9849
imp 9850 89
imp 9690 9851
imp 9846 9852
+ 9755 1
= 9854 9755
imp 9855 89
all 9856
imp 9857 89
+ 9755 17
+ 9859 1
+ 9755 5
= 9860 9861
imp 9862 89
all 9863
imp 9864 89
imp 123 9865
imp 9858 9866
all 9867
s 1124
* 9869 710
+ 9870 1
= 9871 127
imp 9872 89
all 9873
imp 9874 89
+ 9870 17
+ 9876 1
= 9877 150
imp 9878 89
all 9879
imp 9880 89
imp 123 9881
imp 9875 9882
all 9883
all 9884
spec 159 846 1468
spec 9885 846 9886
spec 9868 394 9887
spec 9853 434 9888
spec 107 846 1468
mp 9841 9889 9890
mp 845 9891 1468
mp 9804 9836 9892
mp 9783 9798 9893
+ 9723 1
= 9895 9724
imp 9896 89
all 9897
imp 9898 89
= 9775 9723
imp 9900 89
all 9901
imp 9902 89
= 9789 9738
imp 9904 89
all 9905
imp 9906 89
+ 9738 1
= 9908 5
imp 9909 89
all 9910
imp 9911 89
imp 9912 9793
imp 9907 9913
+ 9755 9599
+ 9915 1
= 9916 17
imp 9917 89
all 9918
imp 9919 89
= 9916 5
imp 9921 89
all 9922
imp 9923 89
imp 123 9924
imp 9920 9925
all 9926
spec 140 9796 1468
spec 9927 849 9928
spec 9914 850 9929
* 841 183
+ 9931 1
= 9932 9723
imp 9933 89
all 9934
imp 9935 89
= 9775 9931
imp 9937 89
all 9938
imp 9939 89
* 6254 394
= 9789 9941
imp 9942 89
all 9943
imp 9944 89
+ 9941 1
= 9946 5
imp 9947 89
all 9948
imp 9949 89
imp 9950 9793
imp 9945 9951
* 434 6
spec 9927 9953 9928
spec 9952 849 9954
= 9796 9953
= 9774 1
imp 9957 9793
spec 125 9796 1468
spec 9958 9953 9959
= 1 9931
mulS 434 5
law 9962
refl 9953
law 9964
subst 9961 9953 9796 9963 9965
mp 9956 9960 9966
mp 9940 9955 9967
= 9532 841
imp 9969 89
all 9970
imp 9971 89
= 9586 6254
imp 9973 89
all 9974
imp 9975 89
* 6254 5
= 9946 9977
imp 9978 89
all 9979
imp 9980 89
imp 6281 9981
imp 9976 9982
= 9600 9599
imp 9984 89
all 9985
imp 9986 89
* 9599 17
+ 9988 1
* 9599 5
= 9989 9990
imp 9991 89
all 9992
imp 9993 89
imp 123 9994
imp 9987 9995
all 9996
+ 9869 1
= 9998 127
imp 9999 89
all 10000
imp 10001 89
* 9869 17
+ 10003 1
= 10004 163
imp 10005 89
all 10006
imp 10007 89
imp 123 10008
imp 10002 10009
all 10010
all 10011
spec 172 434 1468
spec 10012 434 10013
spec 9997 6 10014
spec 9983 1 10015
spec 107 434 1468
mp 9972 10016 10017
mp 201 10018 1468
mp 9936 9968 10019
mp 9903 9930 10020
= 850 850
spec 9897 17 1468
refl 850
law 10024
mp 10022 10023 10025
intro 10026
mp 9899 10021 10027
mp 9779 9894 10028
mp 9733 9773 10029
= 850 847
= 9724 1
imp 10032 9748
spec 125 850 1468
spec 10033 847 10034
= 1 9715
refl 847
law 10037
subst 10036 847 710 1468 10038
subst 10032 710 847 10039 1468
mp 10031 10035 10040
mp 9729 10030 10041
mp 9721 9722 10042
intro 10043
imp 219 89
spec 359 1 1468
spec 358 5 10046
mp 10045 10047 1468
mp 201 10044 10048
intro 10049
dne 10050
intro 10051
intro 10052
intro 10053
gen 10054
gen 10055
gen 10056
gen 10057
gen 10058
gen 10059
mp 860 9713 10060
intro 10061
= 602 142
imp 10063 89
imp 601 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 302 10072
spec 614 5 1468
spec 10073 1 10074
mp 302 10075 2233
imp 8965 89
imp 918 206
imp 879 89
all 10079
imp 10080 89
imp 924 10081
imp 10082 89
imp 10078 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
spec 10086 5 1468
imp 818 9161
imp 879 9065
all 10091
imp 9171 9091
all 10093
all 10094
spec 829 127 1468
spec 10095 17 10096
spec 10092 5 10097
spec 10090 1 10098
mp 606 10099 1468
mp 825 10089 10100
intro 10101
mp 10088 1468 10102
intro 10103
gen 10104
mp 608 1468 10105
intro 10106
dne 10107
mp 10077 1468 10108
intro 10109
gen 10110
mp 611 10076 10111
intro 10112
dne 10113
mp 838 1468 10114
intro 10115
= 0 0
imp 206 10117
+ 5932 1
= 10119 17
imp 10120 89
imp 317 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 302 10126
imp 10127 89
imp 10118 10128
imp 10129 89
spec 836 0 1468
intro 2221
mp 10118 1468 10132
spec 2197 1 2198
mp 302 10134 1468
mp 2195 10135 2146
intro 10136
dne 10137
intro 10138
mp 10127 10133 10139
intro 10140
mp 10130 10131 10141
intro 10142
mp 838 1468 10143
intro 10144
mp 207 10116 10145
intro 10146
dne 10147
gen 10148
gen 10149
mp 840 10062 10150
intro 10151
spec 2197 17 2198
= 298 183
imp 10154 89
all 10155
imp 10156 89
imp 201 302
imp 10157 10158
spec 2261 208 2262
spec 10159 17 10160
spec 9457 1 9458
mp 112 10162 2228
mp 578 10161 10163
mp 605 1468 8688
intro 10165
dne 10166
mp 601 10164 10167
mp 622 10153 10168
mp 3715 10169 3754
intro 10170
dne 10171
intro 10172
mp 808 1468 10173
spec 819 1 1468
mp 606 10175 1468
intro 10176
intro 10177
mp 822 10174 10178
intro 10179
intro 10180
gen 10181
gen 10182
gen 10183
gen 10184
mp 830 10152 10185
intro 10186
+ 127 69
+ 0 70
= 10188 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
spec 708 1 1468
spec 707 5 10197
+ 142 69
= 10199 10189
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
+ 142 70
= 10188 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
+ 142 163
+ 710 330
= 10215 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
+ 710 163
+ 17 330
= 10224 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
= 10215 10225
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10232 10239
imp 10223 10240
+ 710 744
= 10242 756
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
= 10242 747
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 754 10256
imp 10249 10257
all 10258
spec 742 1 1468
spec 741 5 10260
spec 10259 17 10261
spec 10241 0 10262
+ 127 70
= 10199 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
= 698 10216
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10232 10278
spec 766 1 1468
spec 765 17 10280
spec 10279 5 10281
= 1290 1301
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 10232
imp 2377 10290
= 330 991
imp 10292 89
all 10293
imp 10294 89
imp 2566 754
imp 10295 10296
all 10297
spec 776 1 1468
spec 775 127 10299
spec 10298 17 10300
spec 10291 5 10301
mp 790 1468 1468
intro 10303
intro 10304
mp 792 1468 10305
intro 10306
dne 10307
mp 789 10308 7702
intro 10309
dne 10310
mp 661 10302 10311
mp 721 10312 1468
mp 10271 10282 10313
mp 10214 10263 10314
spec 779 1 1468
spec 778 17 10316
mp 792 1468 7709
intro 10318
dne 10319
mp 510 10317 10320
mp 10206 10315 10321
mp 10196 10198 10322
mp 258 1468 10323
mp 661 1468 10311
mp 2383 1468 1468
intro 10326
intro 10327
mp 2385 1468 10328
intro 10329
dne 10330
mp 2380 1468 1468
intro 10332
intro 10333
mp 2382 10331 10334
intro 10335
dne 10336
spec 2379 1 10337
+ 710 69
= 10339 10189
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
spec 707 127 10197
= 10339 10207
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
+ 991 163
= 10355 10216
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
= 10355 10225
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10232 10369
imp 10362 10370
+ 1127 744
= 10372 756
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
= 10372 747
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 754 10386
imp 10379 10387
all 10388
spec 741 127 10260
spec 10389 17 10390
spec 10371 0 10391
+ 710 70
= 10199 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
spec 10279 127 10281
= 8858 2559
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 10232
imp 5976 10409
= 330 1127
imp 10411 89
all 10412
imp 10413 89
imp 2597 754
imp 10414 10415
all 10416
spec 775 142 10299
spec 10417 17 10418
spec 10410 127 10419
mp 784 10420 1468
= 3353 2559
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 6447
spec 6410 127 6411
spec 10429 17 10430
mp 1299 10431 1468
mp 8855 10421 10432
mp 10400 10401 10433
mp 10354 10392 10434
mp 510 10317 1468
mp 10206 10435 10436
mp 10346 10347 10437
mp 661 10338 10438
mp 784 10439 1468
intro 10440
intro 10441
gen 10442
mp 795 10325 10443
intro 10444
mp 798 10324 10445
intro 10446
intro 10447
intro 10448
gen 10449
gen 10450
gen 10451
gen 10452
mp 807 10187 10453
intro 10454
+ 0 746
= 745 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
+ 17 5921
= 10464 699
imp 10465 89
all 10466
imp 10467 89
spec 10461 0 1468
+ 5 5930
= 10470 10189
spec 10466 1 1468
= 10464 1
= 163 1
+ 0 163
= 1 10475
= 10475 1
+ 0 2684
spec 3 2684 1468
= 10475 2
refl 10189
law 10481
subst 10480 70 2684 3017 10482
subst 10477 10478 2684 10479 10483
subst 10476 10189 2684 10484 10482
subst 10474 2684 10189 10485 3017
subst 8014 70 5 1468 8016
subst 881 70 10189 10486 10487
= 10464 25
refl 10470
law 10490
subst 10489 5930 0 6045 10491
subst 10473 5414 5 2148 10492
subst 10473 5 10189 10488 10493
mp 10471 10472 10494
intro 10495
mp 10468 10469 10496
intro 10497
mp 10463 1468 10498
intro 10499
gen 10500
mp 290 1468 10501
intro 10502
dne 10503
intro 10504
gen 10505
gen 10506
mp 780 10455 10507
intro 10508
= 3505 2357
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
= 8858 6317
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
+ 991 1863
+ 710 1131
= 10524 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
* 1127 813
+ 710 10533
= 10534 6317
imp 10535 89
all 10536
imp 10537 89
spec 10530 69 1468
* 991 69
+ 142 10540
+ 127 4812
= 10541 10542
spec 10536 70 1468
= 10534 1
* 1233 5
+ 142 10546
* 1137 17
+ 710 10548
= 10549 1
+ 127 4811
* 1137 5
+ 142 10552
= 10553 1
* 1 1375
+ 10555 127
* 1127 163
+ 142 10557
= 1 10558
= 10558 1
+ 127 10555
spec 3536 10555 3537
= 10558 143
= 10557 1
* 991 2684
* 1127 2996
= 10566 1
* 1 1233
* 5 1137
= 10569 59
refl 10568
law 10571
subst 10570 1233 1375 1972 10572
* 1484 17
* 1503 1
* 5 1855
= 10575 10576
spec 85 991 2679
spec 10577 17 10578
* 1291 17
* 1142 127
= 10581 3013
spec 1856 1 1857
refl 10580
law 10584
subst 10582 1291 1484 10583 10585
= 1 10581
spec 4482 1 4483
spec 4662 17 10588
subst 10587 10580 10565 10589 10585
subst 10567 10580 10574 10586 10590
subst 10567 10574 10568 10579 10591
subst 10567 10568 10555 10573 10592
= 10557 1855
refl 4812
law 10595
subst 10594 70 2684 3017 10596
subst 10564 10565 10555 10593 10597
refl 10542
law 10599
subst 10563 4812 10555 10598 10600
subst 10560 10561 10556 10562 10601
subst 10559 10542 10556 10602 10600
= 10553 143
= 10552 1
* 1374 5
= 10606 1
* 17 1484
* 127 1503
= 10609 1
* 2684 991
spec 3008 991 3009
* 70 991
* 163 1127
= 10614 1509
refl 10613
law 10616
subst 10615 70 2684 3017 10617
= 1 10614
spec 2695 991 3027
subst 10619 10613 10608 10620 10617
subst 10610 10613 10611 10618 10621
subst 10610 10611 10555 10612 10622
* 127 1142
= 10624 330
refl 4766
law 10626
subst 10625 1291 1484 10583 10627
* 127 1855
= 4779 10629
spec 3025 991 3026
spec 10630 1 10631
subst 10607 4766 10608 10628 10632
subst 10607 10608 10555 10623 10633
= 10552 64
refl 4811
law 10636
subst 10635 1233 1375 1972 10637
subst 10605 4765 10555 10634 10638
refl 10551
law 10640
subst 10604 4811 10555 10639 10641
subst 10554 10561 10556 10562 10642
subst 10554 10556 10542 10603 10643
+ 142 64
= 3505 10645
= 1 1137
refl 1233
law 10648
subst 10647 1233 710 1468 10649
subst 10646 710 1233 10650 3597
subst 3594 10551 10542 10644 10651
subst 3642 714 10542 10652 1468
+ 710 2684
= 10549 10654
refl 10547
law 10656
subst 10655 1233 710 1468 10657
subst 10550 712 10542 10653 10658
+ 4455 142
= 1 10549
+ 142 4455
spec 3624 4455 3625
= 10549 3622
= 10548 1
* 1375 5
* 1374 17
= 10667 1
* 17 1510
* 127 1381
= 10670 1
* 2666 991
spec 4956 991 4957
* 69 991
* 813 1127
= 10675 1509
refl 10674
law 10677
subst 10676 69 2666 4821 10678
= 1 10675
spec 4967 991 4968
subst 10680 10674 10669 10681 10678
subst 10671 10674 10672 10679 10682
subst 10671 10672 4455 10673 10683
* 17 1164
* 127 2422
= 10686 330
refl 10685
law 10688
subst 10687 1164 1510 1858 10689
spec 10630 5 10631
subst 10668 10685 10669 10690 10691
subst 10668 10669 4455 10684 10692
= 10548 2684
refl 10546
law 10695
subst 10694 1233 1375 1972 10696
subst 10665 10666 4455 10693 10697
subst 10664 10546 4455 10698 10657
subst 10550 10662 10660 10663 10699
subst 10661 10547 10660 10700 10657
= 10534 3622
= 10533 1
= 10533 1855
refl 10540
law 10705
subst 10704 69 2666 4821 10706
subst 10703 4309 4455 4489 10707
refl 10541
law 10709
subst 10702 10540 4455 10708 10710
subst 10545 10662 10660 10663 10711
subst 10545 10660 10547 10701 10712
subst 10545 10547 10542 10659 10713
mp 10543 10544 10714
intro 10715
mp 10538 10539 10716
intro 10717
mp 10532 1468 10718
intro 10719
gen 10720
mp 717 1468 10721
intro 10722
dne 10723
mp 10523 1468 10724
intro 10725
gen 10726
mp 720 1468 10727
intro 10728
dne 10729
mp 10516 1468 10730
intro 10731
gen 10732
mp 770 1468 10733
intro 10734
dne 10735
intro 10736
intro 10737
gen 10738
gen 10739
gen 10740
gen 10741
mp 777 10509 10742
intro 10743
spec 8853 1 1468
= 747 745
spec 8843 5 1468
+ 142 1162
= 1 10748
refl 745
law 10750
subst 10749 745 747 1468 10751
mp 10746 10747 10752
intro 10753
mp 8845 10745 10754
intro 10755
mp 8855 1468 10756
intro 10757
gen 10758
mp 750 1468 10759
intro 10760
dne 10761
mp 8848 1468 10762
intro 10763
gen 10764
mp 753 1468 10765
intro 10766
dne 10767
intro 10768
gen 10769
gen 10770
gen 10771
mp 767 10744 10772
intro 10773
= 3371 10525
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
+ 1124 1822
+ 991 1794
= 10782 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
* 1124 148
+ 1127 10791
= 10792 10525
imp 10793 89
all 10794
imp 10795 89
spec 10788 150 1468
* 1127 150
+ 991 10798
* 1127 25
+ 142 10800
= 10799 10801
spec 10794 25 1468
= 10792 1
+ 991 1137
+ 10805 1142
+ 1127 1939
+ 10807 1129
= 10808 1
+ 710 2422
+ 10810 1142
+ 991 1793
+ 10812 1129
= 10813 1
+ 8858 2422
+ 991 1129
+ 10816 1793
= 10817 1
+ 6317 2422
+ 3426 1793
= 10820 1
+ 1381 142
+ 1509 10822
* 1124 150
+ 710 10824
= 1 10825
= 10825 1
+ 1509 1381
+ 142 10828
+ 1533 1481
+ 710 10830
= 10831 1
+ 142 1381
+ 1509 10833
+ 710 1481
+ 1533 10835
+ 1533 1
= 10836 10837
spec 3624 1381 3625
refl 10834
law 10840
subst 10838 10833 10822 10839 10841
+ 710 10837
+ 1533 3622
= 10843 10844
+ 991 8
+ 5 5201
= 10846 10847
all 10848
spec 34 142 1468
spec 10849 1509 10850
spec 10845 1381 10851
subst 10832 10834 10823 10842 10852
= 10825 3622
= 10824 1
* 1127 42
* 1124 7301
= 10857 1
+ 1855 2422
+ 1863 1793
= 10860 1
+ 1509 2422
+ 1533 1793
= 10863 10837
refl 10862
law 10865
subst 10864 2422 1381 5397 10866
= 10860 6663
refl 10859
law 10869
subst 10868 1855 1509 5534 10870
subst 10861 10862 10828 10867 10871
* 1124 8
+ 1863 1131
= 10873 10874
spec 5783 1 5784
spec 10875 17 10876
subst 10858 10859 10828 10872 10877
= 10824 1131
spec 7621 1 7622
refl 10800
law 10881
subst 10879 25 42 10880 10882
subst 10855 10856 10828 10878 10883
refl 10801
law 10885
subst 10854 10800 10828 10884 10886
subst 10827 10829 10823 10853 10887
subst 10826 10801 10823 10888 10886
+ 1509 142
+ 10890 1381
+ 1533 710
+ 10892 1481
= 10893 1
+ 10892 1
= 10895 10844
+ 1531 5
+ 10897 1
+ 1531 8
= 10898 10899
all 10900
spec 23 1509 1468
spec 10901 142 10902
spec 10896 1381 10903
subst 10894 10834 10823 10842 10904
+ 10890 2422
+ 10892 1793
= 10907 10895
refl 10906
law 10909
subst 10908 2422 1381 5397 10910
= 10820 6663
= 3426 1
+ 142 1509
spec 3624 1509 3625
= 3426 3622
refl 6317
law 10917
subst 10916 1855 1509 5534 10918
subst 10913 10914 10890 10915 10919
refl 10819
law 10921
subst 10912 6317 10890 10920 10922
subst 10821 10906 10891 10911 10923
subst 10821 10891 10823 10905 10924
subst 10821 10823 10801 10889 10925
= 10817 6663
refl 10815
law 10928
subst 10927 8858 6317 1468 10929
subst 10818 10819 10801 10926 10930
+ 1503 5162
= 1 10817
+ 1503 710
+ 10934 1381
+ 7432 991
+ 10936 1481
= 10937 1
+ 1503 5196
+ 7432 5198
+ 7432 1
= 10940 10941
refl 10939
law 10943
subst 10942 5196 5162 5205 10944
+ 10936 1
+ 7432 5201
= 10946 10947
+ 7439 5
+ 10949 1
+ 7439 8
= 10950 10951
all 10952
spec 23 1503 1468
spec 10953 710 10954
spec 10948 1381 10955
subst 10938 10939 10932 10945 10956
+ 10934 2422
+ 10936 1793
= 10959 10946
refl 10958
law 10961
subst 10960 2422 1381 5397 10962
= 10816 1
+ 710 1503
spec 5203 1503 5204
= 10816 5201
spec 1815 5 1816
refl 8858
law 10969
subst 10967 1142 1503 10968 10970
subst 10964 10965 10934 10966 10971
subst 10927 8858 10934 10972 10929
subst 10818 10958 10935 10963 10973
subst 10818 10935 10932 10957 10974
subst 10933 10815 10932 10975 10929
+ 5162 1503
+ 5441 7432
= 10978 1
+ 1381 10934
+ 1481 10941
+ 7432 5292
= 10981 10982
spec 5307 1503 5308
spec 10983 710 10984
+ 1381 10965
+ 991 7432
+ 1481 10987
= 10988 5292
refl 10986
law 10990
subst 10989 10965 10934 10966 10991
spec 5479 1503 5485
subst 10979 10986 10980 10992 10993
subst 10979 10980 10932 10985 10994
+ 5162 1142
+ 5441 1129
= 10997 5477
refl 10996
law 10999
subst 10998 1142 1503 10968 11000
+ 1 1129
= 10813 11002
= 10812 1
= 10812 5201
refl 10810
law 11006
subst 11005 2422 1381 5397 11007
subst 11004 5196 5162 5205 11008
refl 10811
law 11010
subst 11003 10810 5162 11009 11011
subst 10814 10996 10977 11001 11012
subst 10814 10977 10932 10995 11013
subst 10814 10932 10815 10976 11014
subst 10814 10815 10801 10931 11015
= 10808 11002
refl 10806
law 11018
subst 11017 10805 10810 1468 11019
subst 10809 10811 10801 11016 11020
+ 1374 991
+ 1503 11022
= 1 10808
+ 11022 1503
+ 1477 1127
+ 11026 7432
= 11027 1
+ 1503 991
+ 1374 11029
+ 1477 10941
+ 1477 1
+ 7432 11032
= 11031 11033
+ 1501 8
+ 1501 1
+ 5 11036
= 11035 11037
all 11038
spec 34 1374 1468
spec 11039 1503 11040
spec 11034 991 11041
+ 991 1503
+ 1374 11043
+ 1127 7432
+ 1477 11045
= 11046 11032
spec 7261 1503 7262
refl 11044
law 11049
subst 11047 11043 11029 11048 11050
+ 11026 1
+ 1477 5213
= 11052 11053
+ 1501 5
+ 11055 1
= 11056 11035
all 11057
spec 23 1374 1468
spec 11058 991 11059
spec 11054 1503 11060
subst 11028 11044 11030 11051 11061
subst 11028 11030 11023 11042 11062
+ 11022 1142
+ 11026 1129
= 11065 11052
refl 11064
law 11067
subst 11066 1142 1503 10968 11068
= 10807 1
+ 991 1374
spec 7261 1374 7262
= 10807 5213
refl 10805
law 11074
subst 11073 1137 1374 1945 11075
subst 11070 11071 11022 11072 11076
subst 11017 10805 11022 11077 11019
subst 10809 11064 11025 11069 11078
subst 10809 11025 11023 11063 11079
subst 11024 10806 11023 11080 11019
+ 1503 1374
+ 991 11082
+ 7432 1477
+ 1127 11084
= 11085 1
+ 1503 11071
+ 1127 1477
+ 7432 11088
= 11089 10941
refl 11087
law 11091
subst 11090 11071 11022 11072 11092
+ 1127 10941
+ 7432 5213
= 11094 11095
spec 7274 1503 7275
spec 11096 1374 11097
subst 11086 11087 11023 11093 11098
= 10792 5213
= 10791 1
* 1127 7301
* 1124 3610
= 11103 1
+ 1142 1137
+ 1129 1939
= 11106 1
+ 1503 1137
+ 7432 1939
= 11109 10941
refl 11108
law 11111
subst 11110 1137 1374 1945 11112
+ 1 1939
= 11106 11114
refl 11105
law 11116
subst 11115 1142 1503 10968 11117
subst 11107 11108 11082 11113 11118
* 1124 25
+ 1129 1131
= 11120 11121
spec 5783 5 5784
spec 11122 127 11123
subst 11104 11105 11082 11119 11124
= 10791 1131
refl 10798
law 11127
subst 11126 150 7301 7372 11128
subst 11101 11102 11082 11125 11129
refl 10799
law 11131
subst 11100 10798 11082 11130 11132
subst 10804 11083 11023 11099 11133
subst 10804 11023 10806 11081 11134
subst 10804 10806 10801 11021 11135
mp 10802 10803 11136
intro 11137
mp 10796 10797 11138
intro 11139
mp 10790 1468 11140
intro 11141
gen 11142
mp 10519 1468 11143
intro 11144
dne 11145
mp 10781 1468 11146
intro 11147
gen 11148
mp 10522 1468 11149
intro 11150
dne 11151
mp 6324 1468 11152
intro 11153
gen 11154
mp 717 1468 11155
intro 11156
dne 11157
mp 6316 1468 11158
intro 11159
gen 11160
mp 720 1468 11161
intro 11162
dne 11163
intro 11164
intro 11165
gen 11166
gen 11167
gen 11168
gen 11169
mp 743 10774 11170
intro 11171
+ 127 161
= 746 11173
imp 11174 89
all 11175
imp 11176 89
= 746 161
imp 11178 89
all 11179
imp 11180 89
= 713 3545
imp 11182 89
all 11183
imp 11184 89
= 713 142
imp 11186 89
all 11187
imp 11188 89
imp 11185 11189
imp 2951 11190
= 1291 5
imp 11192 89
all 11193
imp 11194 89
= 1291 18
imp 11196 89
all 11197
imp 11198 89
= 1291 17
imp 11200 89
all 11201
imp 11202 89
imp 11199 11203
imp 11195 11204
all 11205
spec 696 127 1468
spec 11206 17 11207
spec 11191 163 11208
= 163 163
spec 11179 5 1468
refl 163
law 11212
mp 11210 11211 11213
intro 11214
mp 11181 11209 11215
= 330 698
spec 11175 1 1468
= 744 1
= 1 11173
refl 698
law 11221
subst 11220 698 699 1468 11222
+ 0 744
= 1 11224
= 11224 1
+ 0 3013
spec 3 3013 1468
= 11224 2
refl 699
law 11230
subst 11229 330 3013 8504 11231
subst 11226 11227 3013 11228 11232
subst 11225 699 3013 11233 11231
subst 11219 3013 699 11234 8504
subst 11219 699 698 11223 11235
mp 11217 11218 11236
intro 11237
mp 11177 11216 11238
mp 771 1468 11239
intro 11240
gen 11241
mp 702 1468 11242
intro 11243
dne 11244
mp 334 1468 11245
intro 11246
gen 11247
mp 705 1468 11248
intro 11249
dne 11250
intro 11251
gen 11252
gen 11253
mp 709 11172 11254
intro 11255
+ 5 17
= 330 11257
imp 11258 89
all 11259
imp 11260 89
imp 2074 89
= 746 18
imp 11263 89
all 11264
imp 11265 89
imp 11266 2142
imp 11262 11267
= 713 18
imp 11269 89
all 11270
imp 11271 89
imp 11272 2951
imp 8184 11273
all 11274
spec 691 17 1468
spec 11275 1 11276
spec 11268 5 11277
mp 338 11278 1468
spec 5592 1 5593
subst 2142 8 13 11280 1468
mp 11261 11279 11281
intro 11282
intro 11283
gen 11284
gen 11285
gen 11286
mp 697 11256 11287
intro 11288
= 713 127
imp 11290 89
all 11291
imp 11292 89
+ 2075 1
= 11294 142
imp 11295 89
all 11296
imp 11297 89
spec 102 142 1468
subst 11195 0 17 3754 11299
intro 11300
+ 0 142
= 3542 11302
imp 11303 89
all 11304
imp 11305 89
= 3546 6027
imp 11307 89
all 11308
imp 11309 89
= 143 0
imp 11311 89
all 11312
imp 11313 89
imp 11310 11314
+ 710 5
+ 11316 1
= 11317 18
imp 11318 89
all 11319
imp 11320 89
= 3622 17
imp 11322 89
all 11323
imp 11324 89
imp 11321 11325
all 11326
spec 181 17 1468
spec 11327 0 11328
spec 11315 127 11329
= 11294 11302
imp 11331 89
all 11332
imp 11333 89
= 3542 2075
imp 11335 89
all 11336
imp 11337 89
+ 142 710
+ 11339 1
= 11340 1416
imp 11341 89
all 11342
imp 11343 89
+ 1416 1
= 11345 5
imp 11346 89
all 11347
imp 11348 89
= 11340 5
imp 11350 89
all 11351
imp 11352 89
imp 11349 11353
imp 11344 11354
+ 0 127
+ 710 991
+ 11357 1
= 11358 17
imp 11359 89
all 11360
imp 11361 89
= 11358 5
imp 11363 89
all 11364
imp 11365 89
imp 123 11366
imp 11362 11367
all 11368
spec 140 3508 1468
spec 11369 1276 11370
spec 11355 11356 11371
= 3508 1276
= 3514 1
imp 11374 11353
spec 125 3508 1468
spec 11375 1276 11376
= 1 2075
refl 1276
law 11379
subst 11378 1276 3508 3563 11380
mp 11373 11377 11381
mp 11338 11372 11382
= 143 11302
imp 11384 89
all 11385
imp 11386 89
= 11345 710
imp 11388 89
all 11389
imp 11390 89
= 3622 5
imp 11392 89
all 11393
imp 11394 89
imp 11395 11349
imp 11391 11396
+ 991 710
+ 11398 1
= 11399 17
imp 11400 89
all 11401
imp 11402 89
= 11399 5
imp 11404 89
all 11405
imp 11406 89
imp 123 11407
imp 11403 11408
all 11409
spec 140 1276 1468
spec 11410 127 11411
spec 11397 11356 11412
mp 11298 11413 1468
= 127 11356
= 142 1
imp 11416 11395
spec 125 127 1468
spec 11417 11356 11418
= 1 11302
spec 3 127 1468
refl 11356
law 11422
subst 11420 11356 127 11421 11423
mp 11415 11419 11424
mp 11387 11414 11425
mp 11334 11383 11426
mp 11306 11330 11427
mp 5888 6015 11428
mp 616 11301 11429
intro 11430
= 9264 142
imp 11432 89
all 11433
imp 11434 89
= 11294 711
imp 11436 89
all 11437
imp 11438 89
= 11345 1233
imp 11440 89
all 11441
imp 11442 89
+ 1233 1
= 11444 5
imp 11445 89
all 11446
imp 11447 89
imp 11448 11349
imp 11443 11449
spec 11410 746 11411
spec 11450 127 11451
= 1276 746
= 2075 1
imp 11454 11349
spec 125 1276 1468
spec 11455 746 11456
= 1 711
refl 746
law 11459
subst 11458 746 1276 1468 11460
mp 11453 11457 11461
mp 11439 11452 11462
= 9054 142
imp 11464 89
all 11465
imp 11466 89
= 9264 1162
imp 11468 89
all 11469
imp 11470 89
= 11444 1161
imp 11472 89
all 11473
imp 11474 89
+ 1161 1
= 11476 5
imp 11477 89
all 11478
imp 11479 89
imp 11480 11448
imp 11475 11481
+ 1137 1
= 11483 17
imp 11484 89
all 11485
imp 11486 89
= 11483 5
imp 11488 89
all 11489
imp 11490 89
imp 123 11491
imp 11487 11492
all 11493
spec 140 746 1468
spec 11494 744 11495
spec 11482 127 11496
= 5201 991
imp 11498 89
all 11499
imp 11500 89
= 11444 1164
imp 11502 89
all 11503
imp 11504 89
imp 123 11505
imp 11501 11506
= 5213 1127
imp 11508 89
all 11509
imp 11510 89
+ 2422 1
= 11512 1142
imp 11513 89
all 11514
imp 11515 89
imp 123 11516
imp 11511 11517
all 11518
= 7271 127
imp 11520 89
all 11521
imp 11522 89
+ 1129 1
= 11524 163
imp 11525 89
all 11526
imp 11527 89
imp 123 11528
imp 11523 11529
all 11530
all 11531
spec 172 142 1468
spec 11532 142 11533
spec 11519 1 11534
spec 11507 5 11535
spec 107 142 1468
mp 5852 11536 11537
imp 136 89
imp 11539 3796
spec 221 5 1468
spec 11540 1 11541
mp 215 11542 1468
mp 219 11538 11543
mp 11471 11497 11544
= 744 127
= 1162 1
imp 11547 11480
spec 125 744 1468
spec 11548 127 11549
mp 11546 11550 1468
mp 11467 11545 11551
mp 11435 11463 11552
mp 11298 11431 11553
mp 11293 1468 11554
intro 11555
= 1291 142
imp 11557 89
all 11558
imp 11559 89
spec 11558 1 1468
= 5058 2075
= 3561 3535
= 1164 142
imp 11563 11564
+ 1 2422
= 11566 13
= 2422 5
imp 11567 11568
all 11569
spec 46 713 1468
spec 11570 127 11571
spec 11565 142 11572
= 1290 1
+ 1161 1164
= 11575 1
* 991 150
= 11577 1
= 11577 1291
refl 2098
law 11580
subst 11579 25 5 1468 11581
subst 11578 711 2075 1468 11582
= 1 11577
* 991 128
+ 1161 1291
= 11585 11586
* 1127 8
+ 1142 1855
= 11588 11589
all 11590
spec 74 710 1468
spec 11591 17 11592
spec 11587 1 11593
subst 11584 2098 2099 11594 11581
subst 11576 2098 2075 11583 11595
= 1290 3561
= 1 1161
refl 1162
law 11599
subst 11598 1162 142 1468 11600
refl 5058
law 11602
subst 11597 142 1162 11601 11603
subst 11574 2099 2075 11596 11604
mp 11562 11573 11605
mp 11290 11561 11606
intro 11607
mp 11560 1468 11608
intro 11609
gen 11610
mp 122 1468 11611
intro 11612
dne 11613
mp 11293 1468 11614
intro 11615
mp 215 11556 11616
intro 11617
dne 11618
mp 11293 1468 11619
intro 11620
gen 11621
mp 2070 1468 11622
intro 11623
dne 11624
mp 11262 1468 11625
intro 11626
gen 11627
mp 333 1468 11628
intro 11629
dne 11630
intro 11631
intro 11632
gen 11633
gen 11634
gen 11635
mp 692 11289 11636
intro 11637
mp 667 1468 1468
intro 11639
intro 11640
mp 669 1468 11641
intro 11642
dne 11643
intro 7889
mp 666 11644 11645
intro 11646
dne 11647
mp 258 1468 11648
mp 669 1468 7709
intro 11650
dne 11651
mp 510 1468 11652
mp 661 7699 1468
mp 510 11654 1468
intro 11655
intro 11656
gen 11657
mp 673 11653 11658
intro 11659
mp 676 11649 11660
intro 11661
intro 11662
gen 11663
gen 11664
gen 11665
mp 683 11638 11666
intro 11667
imp 634 89
all 11669
imp 11670 89
imp 9050 89
all 11672
imp 11673 89
spec 11672 1 1468
imp 818 9050
imp 879 9077
all 11677
imp 9171 9104
all 11679
all 11680
spec 638 127 1468
spec 11681 17 11682
spec 11678 5 11683
spec 11676 1 11684
mp 606 11685 1468
mp 634 11675 11686
intro 11687
mp 11674 1468 11688
intro 11689
gen 11690
mp 608 1468 11691
intro 11692
dne 11693
mp 11671 1468 11694
intro 11695
gen 11696
mp 611 10076 11697
intro 11698
dne 11699
mp 655 1468 11700
intro 11701
= 5 5
imp 206 11703
+ 59 17
= 11705 17
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 201 11710
imp 11711 89
imp 302 11712
imp 11713 89
imp 11704 11714
imp 11715 89
spec 653 5 1468
intro 2172
mp 11704 1468 11718
mp 11713 11719 10139
intro 11720
mp 11716 11717 11721
intro 11722
mp 655 1468 11723
intro 11724
mp 207 11702 11725
intro 11726
dne 11727
gen 11728
gen 11729
mp 657 11668 11730
intro 11731
mp 618 1468 10173
mp 601 1468 10167
spec 625 5 1468
mp 605 1468 9186
intro 11736
dne 11737
mp 603 11735 11738
intro 11739
mp 627 11734 11740
intro 11741
intro 11742
mp 631 11733 11743
intro 11744
intro 11745
gen 11746
gen 11747
gen 11748
gen 11749
mp 639 11732 11750
intro 11751
spec 573 1 1468
mp 302 11753 1468
imp 8959 89
all 11755
imp 11756 89
imp 8972 89
all 11758
imp 11759 89
subst 515 5 208 1468 2172
= 7 183
imp 11762 89
all 11763
imp 11764 89
+ 9525 5
= 11766 142
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11765 11771
imp 11772 89
imp 11773 89
all 11774
spec 596 1 1468
spec 595 17 11776
+ 9537 1
= 11778 710
imp 11779 89
imp 8661 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
= 7 841
imp 11789 89
all 11790
imp 11791 89
+ 846 1
= 11793 991
imp 11794 89
imp 11792 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
spec 11801 1 1468
= 184 394
imp 11805 89
all 11806
imp 11807 89
imp 11808 11768
imp 11809 89
spec 11783 5 1468
mp 11808 1468 1468
mp 11767 11812 1468
intro 11813
mp 11810 11811 11814
intro 11815
mp 11785 11804 11816
intro 11817
mp 11803 1468 11818
intro 11819
gen 11820
mp 11769 1468 11821
intro 11822
dne 11823
intro 11824
mp 11770 1468 1468
intro 11826
intro 11827
mp 11772 1468 11828
intro 11829
dne 11830
mp 11770 11825 11831
intro 11832
mp 11765 1468 1468
intro 11834
intro 11835
mp 11772 1468 11836
intro 11837
dne 11838
mp 11765 11833 11839
intro 11840
mp 11773 11841 1468
mp 11788 1468 11842
intro 11843
gen 11844
mp 11775 11777 11845
intro 11846
dne 11847
subst 11760 208 5 11761 11848
mp 11757 1468 11849
intro 11850
gen 11851
mp 211 11754 11852
intro 11853
dne 11854
intro 11855
gen 11856
gen 11857
mp 615 11752 11858
intro 11859
= 585 183
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 583 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 595 11870
all 11871
= 11766 0
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11765 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
ind 595
+ 58 0
= 11884 0
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 578 11889
imp 11890 89
spec 11880 0 1468
spec 578 1 1468
mp 578 1468 11893
* 208 0
+ 11895 0
= 11896 0
spec 11886 0 1468
* 6 0
+ 11899 0
= 11900 1
mul0 208
law 11902
add0 11895
law 11904
subst 11901 11895 0 11903 11905
mp 11897 11898 11906
intro 11907
mp 11888 11894 11908
intro 11909
mp 11891 11892 11910
intro 11911
mp 11882 11883 11912
+ 849 5
= 11914 394
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 8661 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
mp 589 1468 1468
intro 11925
intro 11926
mp 591 1468 11927
intro 11928
dne 11929
* 841 1
+ 11931 5
= 11932 434
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 11792 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
= 6 394
imp 11943 89
s 183
+ 11945 1
= 11946 434
imp 11947 89
all 11948
imp 11949 89
+ 849 183
= 11951 394
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11950 11956
imp 11957 89
spec 11940 6 1468
= 184 434
imp 11960 89
all 11961
imp 11962 89
= 183 1
imp 11964 89
= 400 5
imp 11966 89
all 11967
imp 11968 89
imp 11965 11969
imp 6281 11970
spec 225 6 1468
spec 11971 394 11972
mp 11963 11973 1468
mp 11944 11974 1468
mp 11950 1468 11975
+ 584 6
= 11977 183
spec 11953 1 1468
+ 846 183
= 11980 1
s 585
+ 846 17
s 11983
= 11984 208
refl 11982
law 11986
subst 11985 585 17 1468 11987
addS 584 5
law 11989
subst 11981 11982 183 11988 11990
mp 11978 11979 11991
intro 11992
mp 11955 11976 11993
intro 11994
mp 11958 11959 11995
intro 11996
mp 11942 1468 11997
intro 11998
+ 849 0
= 12000 394
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 9452 12005
imp 12006 89
spec 11940 0 1468
spec 578 127 1468
mp 9452 1468 12009
* 394 208
+ 12011 0
= 12012 183
spec 12002 208 1468
+ 9953 0
= 12015 1
+ 584 394
= 9796 1
+ 64 1
+ 64 183
= 12019 12020
= 1 434
= 1 183
refl 6
law 12024
subst 12023 6 394 1468 12025
refl 394
law 12027
subst 12022 394 6 12026 12028
+ 58 6
refl 12030
law 12031
subst 12021 6 394 12029 12032
subst 12018 11977 183 11991 12033
mulS 394 1
law 12035
add0 12011
law 12037
subst 12016 12011 12017 12036 12038
subst 12016 12017 183 12034 12039
mp 12013 12014 12040
intro 12041
mp 12004 12010 12042
intro 12043
mp 12007 12008 12044
intro 12045
mp 11942 1468 12046
intro 12047
mp 11944 11999 12048
intro 12049
dne 12050
mp 11942 1468 12051
intro 12052
gen 12053
mp 588 11930 12054
intro 12055
dne 12056
intro 12057
mp 583 1468 1468
intro 12059
intro 12060
mp 591 1468 12061
intro 12062
dne 12063
mp 583 12058 12064
mp 11924 1468 12065
intro 12066
gen 12067
mp 594 1468 12068
intro 12069
dne 12070
intro 12071
gen 12072
mp 11872 11913 12073
gen 12074
mp 597 11860 12075
intro 12076
gen 10163
mp 579 12077 12078
intro 12079
spec 213 1 1468
mp 207 12081 10137
intro 12082
gen 12083
mp 574 12080 12084
intro 12085
mp 102 1468 8351
spec 92 1 1468
mp 92 1468 12088
intro 1468
intro 12090
gen 12091
mp 565 12089 12092
intro 12093
mp 568 12087 12094
intro 12095
gen 12096
mp 572 12086 12097
intro 12098
mp 560 3892 1468
mp 112 12100 2228
intro 12101
gen 12102
mp 562 12099 12103
intro 12104
spec 547 1 1468
mp 260 12106 1468
imp 784 7773
imp 267 12108
spec 12109 1 1468
mp 267 12110 1468
imp 338 291
imp 1108 12112
spec 342 1 1468
spec 341 5 12114
spec 12113 127 12115
mp 258 12116 1468
mp 1104 12117 1468
mp 661 12111 12118
spec 12113 17 12115
mp 258 12120 1468
mp 1108 12121 1468
mp 510 12119 12122
intro 12123
mp 542 1468 11645
intro 12125
dne 12126
mp 258 12124 12127
intro 12128
mp 267 1468 1468
intro 12130
intro 12131
mp 542 1468 12132
intro 12133
dne 12134
mp 267 12129 12135
intro 12136
mp 543 12137 1468
mp 89 1468 12138
intro 12139
gen 12140
mp 545 12107 12141
intro 12142
dne 12143
intro 12144
dne 12145
intro 12146
intro 12147
gen 12148
intro 12149
gen 12150
gen 12151
mp 557 12105 12152
intro 12153
imp 317 547
all 12155
all 12156
= 7 6
imp 12158 89
all 12159
imp 12160 89
imp 11765 547
spec 12156 208 1468
spec 12162 1 12163
spec 107 208 1468
mp 12161 12164 12165
gen 12166
intro 12167
all 12162
imp 12156 12169
all 12170
= 7 0
imp 12172 89
all 12173
imp 12174 89
imp 12175 547
all 12176
ind 12156
spec 196 1 1468
= 184 0
imp 12180 89
all 12181
imp 12182 89
imp 112 201
imp 12183 12184
spec 8672 0 8673
spec 12185 1 12186
mp 12175 12187 1468
mp 112 12188 2228
mp 195 12179 12189
intro 12190
dne 12191
intro 12192
gen 12193
mp 12177 12178 12194
spec 328 1 1468
imp 7783 254
imp 302 12197
spec 225 51 1468
spec 12198 1 12199
mp 302 12200 2233
refl 51
law 12202
subst 259 51 1 1468 12203
mp 259 1468 12204
intro 12205
mp 7783 12201 12206
mp 254 12196 12207
mp 268 12208 1468
imp 267 511
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 601 547
spec 12215 1 1468
mp 317 12216 1468
mp 254 7786 1468
mp 2266 12218 7794
intro 12219
mp 260 12217 12220
imp 267 7773
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
spec 12224 1 1468
mp 510 12130 12122
intro 12228
mp 12211 12227 12229
intro 12230
intro 12231
mp 258 12232 12127
intro 12233
mp 267 12234 12135
intro 12235
mp 543 12236 1468
mp 12226 1468 12237
intro 12238
gen 12239
mp 545 12221 12240
intro 12241
dne 12242
intro 12243
mp 317 1468 1468
intro 12245
intro 12246
mp 319 1468 12247
intro 12248
dne 12249
mp 317 12244 12250
intro 12251
mp 319 1468 7789
intro 12253
dne 12254
mp 254 12252 12255
intro 12256
mp 320 1468 1468
intro 12258
intro 12259
mp 322 1468 12260
intro 12261
dne 12262
mp 320 12257 12263
intro 12264
mp 322 1468 11645
intro 12266
dne 12267
mp 258 12265 12268
intro 12269
mp 323 12270 1468
mp 12214 1468 12271
intro 12272
gen 12273
mp 325 12209 12274
intro 12275
dne 12276
mp 546 1468 12277
intro 12278
imp 92 89
imp 267 12280
imp 12281 89
spec 544 1 1468
mp 92 12130 12088
intro 12284
mp 12282 12283 12285
intro 12286
mp 546 1468 12287
intro 12288
mp 268 12279 12289
intro 12290
dne 12291
mp 546 1468 12292
intro 12293
* 249 1
= 12295 5
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
imp 541 12300
imp 12301 89
spec 544 249 1468
mp 541 1468 1468
spec 102 249 1468
subst 12299 0 1 2146 12305
mp 12299 12304 12306
intro 12307
mp 12302 12303 12308
intro 12309
mp 546 1468 12310
intro 12311
mp 207 12294 12312
intro 12313
dne 12314
intro 12315
intro 12316
imp 812 547
spec 12318 1 1468
imp 136 201
imp 9014 12320
spec 8672 5 8673
spec 12321 17 12322
mp 317 12323 1468
spec 6263 17 6264
mp 11808 12325 1468
mp 958 12324 12326
mp 601 12319 12327
intro 12328
gen 12329
mp 12156 12317 12330
intro 12331
gen 12332
intro 12333
gen 12334
mp 12171 12195 12335
mp 12157 12168 12336
mp 548 12154 12337
intro 12338
= 8 51
imp 12340 89
all 12341
imp 12342 89
imp 534 89
imp 12343 12344
imp 254 12345
all 12346
s 249
+ 12348 1
* 249 249
= 12349 12350
imp 12351 89
all 12352
imp 12353 89
= 12349 368
imp 12355 89
all 12356
imp 12357 89
imp 219 12344
imp 254 12359
all 12360
imp 12361 541
imp 12358 12362
imp 530 12363
spec 525 249 1468
spec 12364 51 12365
+ 249 0
= 12367 249
spec 528 0 1468
= 12367 1
+ 51 51
= 1 12371
= 12371 1
+ 51 0
s 12374
= 12375 208
add0 51
law 12377
refl 12375
law 12379
subst 12376 12374 51 12378 12380
addS 51 0
law 12382
subst 12373 12375 249 12381 12383
refl 12371
law 12385
subst 12372 12371 249 12384 12386
refl 249
law 12388
subst 535 249 12371 12387 12389
+ 12371 0
add0 12371
law 12392
= 12367 5412
refl 12367
law 12395
subst 12394 249 12371 12387 12396
subst 12370 12391 12371 12393 12397
subst 12370 12371 249 12390 12398
mp 12368 12369 12399
intro 12400
mp 530 12366 12401
+ 12348 51
= 12403 12350
spec 12352 51 1468
= 12403 1
+ 51 12371
+ 51 12407
= 1 12350
= 12350 1
* 12371 12371
= 12411 1
+ 12371 12371
+ 12371 1
+ 51 298
= 12414 12415
+ 5242 1
+ 51 8
= 12417 12418
all 12419
spec 23 51 1468
spec 12420 51 12421
spec 12416 12371 12422
* 51 12371
+ 12424 12424
= 12425 1
+ 12371 12424
= 12427 12414
= 12424 1
+ 350 350
= 12430 1
+ 51 350
= 12432 298
refl 12432
law 12434
subst 12433 350 51 2271 12435
+ 1 350
= 12430 12437
refl 12430
law 12439
subst 12438 350 51 2271 12440
subst 12431 12432 12371 12436 12441
* 51 298
+ 350 55
= 12443 12444
spec 5373 51 5374
spec 12445 51 12446
subst 12429 12430 12371 12442 12447
refl 12427
law 12449
subst 12428 12424 12371 12448 12450
+ 1 12424
= 12425 12452
refl 12425
law 12454
subst 12453 12424 12371 12448 12455
subst 12426 12427 12413 12451 12456
* 12371 1
+ 55 55
= 12458 12459
spec 5385 51 5386
spec 12460 12371 12461
subst 12412 12425 12413 12457 12462
subst 12412 12413 12408 12423 12463
* 12371 249
= 12465 12458
refl 12465
law 12467
subst 12466 249 12371 12387 12468
* 1 249
= 12350 12470
refl 12350
law 12472
subst 12471 249 12371 12387 12473
subst 12410 12465 12411 12469 12474
subst 12410 12411 12408 12464 12475
subst 12409 12350 12408 12476 12473
+ 12407 51
= 12478 1
+ 12371 51
+ 51 12480
= 12481 298
spec 12416 51 12422
refl 12481
law 12484
subst 12482 12480 12407 12483 12485
+ 12407 1
+ 51 12414
= 12487 12488
spec 12420 12371 12421
spec 12489 51 12490
subst 12479 12481 12408 12486 12491
= 12403 2662
= 12348 1
s 12371
= 1 12480
= 12480 1
s 12391
= 12498 208
refl 12498
law 12500
subst 12499 12391 12371 12393 12501
addS 12371 0
law 12503
subst 12497 12498 12495 12502 12504
refl 12480
law 12506
subst 12496 12480 12495 12505 12507
= 12348 208
refl 12348
law 12510
subst 12509 249 12371 12387 12511
subst 12494 12495 12480 12508 12512
subst 12494 12480 12407 12483 12513
refl 12403
law 12515
subst 12493 12348 12407 12514 12516
subst 12406 12478 12408 12492 12517
subst 12406 12408 12350 12477 12518
mp 12404 12405 12519
intro 12520
mp 12354 12402 12521
= 250 51
imp 12523 89
all 12524
imp 12525 89
spec 196 51 1468
imp 123 254
imp 428 12528
all 12529
spec 140 249 1468
spec 12530 1 12531
spec 12529 51 12532
mp 254 12533 1468
mp 12343 12534 1468
mp 12526 12527 12535
intro 12536
intro 12537
intro 12538
gen 12539
mp 12347 12522 12540
mp 541 12339 12541
intro 12542
= 374 142
imp 12544 89
all 12545
imp 12546 89
= 435 368
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12547 12552
imp 12553 89
imp 12554 123
all 12555
imp 12556 511
imp 254 12557
all 12558
imp 12559 89
imp 428 12560
imp 12561 89
imp 521 12562
imp 12562 521
imp 12564 89
imp 12563 12565
spec 505 5 1468
mp 12564 1468 1468
intro 12568
intro 12569
mp 12566 12567 12570
intro 12571
dne 12572
mp 428 1468 1468
imp 3796 7773
imp 254 12575
spec 12576 1 1468
mp 254 12577 1468
imp 6281 89
imp 12579 3796
spec 363 5 1468
spec 12580 1 12581
imp 12554 89
all 12583
spec 416 17 1468
= 435 142
imp 12586 89
all 12587
imp 12588 89
spec 196 127 1468
* 394 394
+ 12591 1
= 12592 142
imp 12593 89
all 12594
imp 12595 89
= 435 12591
imp 12597 89
all 12598
imp 12599 89
* 434 434
= 9532 12601
imp 12602 89
all 12603
imp 12604 89
+ 12601 1
= 12606 5
imp 12607 89
all 12608
imp 12609 89
imp 12610 9690
imp 12605 12611
= 9586 17
imp 12613 89
all 12614
imp 12615 89
= 9586 5
imp 12617 89
all 12618
imp 12619 89
imp 123 12620
imp 12616 12621
all 12622
* 183 183
spec 140 394 1468
spec 12623 12624 12625
spec 12612 127 12626
mp 12600 12627 1468
= 12592 365
imp 12629 89
all 12630
imp 12631 89
= 12606 470
imp 12633 89
all 12634
imp 12635 89
imp 3900 12610
imp 12636 12637
* 841 841
+ 12639 1
= 12640 17
imp 12641 89
all 12642
imp 12643 89
= 12640 5
imp 12645 89
all 12646
imp 12647 89
imp 123 12648
imp 12644 12649
all 12650
spec 140 12624 1468
spec 12651 1087 12652
spec 12638 127 12653
= 12606 69
imp 12655 89
all 12656
imp 12657 89
imp 6291 12658
imp 6287 12659
= 9532 127
imp 12661 89
all 12662
imp 12663 89
= 9837 163
imp 12665 89
all 12666
imp 12667 89
imp 123 12668
imp 12664 12669
all 12670
= 9586 127
imp 12672 89
all 12673
imp 12674 89
= 9908 163
imp 12676 89
all 12677
imp 12678 89
imp 123 12679
imp 12675 12680
all 12681
all 12682
spec 172 183 1468
spec 12683 1 12684
spec 12671 183 12685
spec 12660 1 12686
imp 136 6291
imp 439 12688
= 9532 17
imp 12690 89
all 12691
imp 12692 89
imp 123 9690
imp 12693 12694
all 12695
spec 140 183 1468
spec 12696 5 12697
spec 12689 1 12698
mp 8669 12699 1468
= 374 710
imp 12701 89
all 12702
imp 12703 89
= 9532 368
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 12704 12709
imp 12710 89
imp 12711 136
spec 12712 1 1468
mp 12554 12713 1468
mp 123 12700 12714
mp 6281 12687 12715
mp 6281 12716 12715
mp 12632 12654 12717
mp 12547 1468 1468
intro 12719
intro 12720
mp 12553 1468 12721
intro 12722
dne 12723
mp 12547 12718 12724
mp 12596 12628 12725
mp 12589 12590 12726
mp 89 1468 12727
intro 12728
gen 12729
mp 12584 12585 12730
intro 12731
dne 12732
intro 12733
mp 361 12582 12734
mp 219 12578 12735
mp 510 12736 1468
intro 12737
intro 12738
intro 12739
gen 12740
mp 12559 12574 12741
intro 12742
mp 12562 12573 12743
intro 12744
intro 12745
intro 12746
gen 12747
gen 12748
mp 526 12543 12749
intro 12750
mp 254 1468 7792
imp 487 89
all 12753
spec 416 5 1468
= 250 127
imp 12756 89
all 12757
imp 12758 89
imp 260 617
imp 661 12760
all 12761
imp 12762 89
imp 12759 12763
imp 12764 89
imp 6281 268
imp 12759 12766
imp 338 12767
spec 432 5 1468
spec 12768 17 12769
mp 1108 12770 1468
mp 428 12771 1468
imp 201 6281
imp 9509 12773
spec 6294 208 6295
spec 12774 17 12775
imp 136 6262
spec 190 5 1468
spec 12777 1 12778
imp 12554 136
spec 12780 1 1468
mp 487 12781 1468
mp 123 12779 12782
mp 188 12776 12783
imp 12554 812
spec 468 17 1468
mp 12759 1468 1468
intro 12787
intro 12788
mp 12764 1468 12789
intro 12790
dne 12791
mp 12759 12786 12792
spec 12785 1 12793
mp 487 12794 1468
mp 601 12784 12795
mp 9014 12772 12796
mp 12765 12797 1468
mp 89 1468 12798
intro 12799
gen 12800
mp 12754 12755 12801
intro 12802
dne 12803
intro 12804
intro 12805
intro 12806
gen 12807
mp 497 12752 12808
intro 12809
intro 12810
mp 501 1468 12811
mp 254 12196 1468
mp 268 12813 1468
imp 12711 123
all 12815
imp 12816 7773
imp 254 12817
spec 12818 1 1468
spec 296 1 1468
spec 295 17 12820
= 64 17
spec 508 5 1468
= 2666 1
subst 2236 59 64 2688 2238
subst 12824 59 17 1468 12825
mp 12822 12823 12826
intro 12827
mp 510 12821 12828
= 298 249
imp 12830 89
all 12831
imp 12832 89
imp 254 302
imp 12833 12834
spec 2261 249 2262
spec 12835 17 12836
spec 117 51 1468
mp 12833 12837 12838
mp 12759 12839 1468
mp 622 10153 12840
mp 3715 12841 3754
intro 12842
mp 977 12829 12843
mp 206 12844 2230
intro 12845
mp 2196 2229 12846
mp 302 12200 12847
imp 6281 882
spec 204 5 1468
spec 12849 17 12850
mp 9014 12851 1468
subst 5940 51 1 7794 6059
subst 2236 59 5 12853 2238
subst 881 59 17 1468 12854
mp 919 12852 12855
intro 12856
mp 259 12857 12204
intro 12858
mp 7783 12848 12859
mp 254 12819 12860
= 471 142
imp 12862 89
all 12863
imp 12864 89
= 3199 710
imp 12866 89
all 12867
imp 12868 89
imp 12869 12712
= 471 991
imp 12871 89
all 12872
imp 12873 89
= 374 991
imp 12875 89
all 12876
imp 12877 89
= 9586 368
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 12878 12883
imp 12884 89
imp 12885 123
imp 12874 12886
all 12887
spec 491 127 1468
spec 12888 5 12889
spec 12870 1 12890
all 816
imp 12892 89
= 471 813
imp 12894 89
all 12895
imp 12896 89
= 3199 865
imp 12898 89
all 12899
imp 12900 89
= 9150 5
imp 12902 89
all 12903
imp 12904 89
imp 12905 3816
imp 12901 12906
spec 3867 69 3868
spec 12907 127 12908
= 3199 744
imp 12910 89
all 12911
imp 12912 89
imp 136 12913
imp 1160 12914
= 143 710
imp 12916 89
all 12917
imp 12918 89
= 162 711
imp 12920 89
all 12921
imp 12922 89
imp 123 12923
imp 12919 12924
all 12925
= 9054 163
imp 12927 89
all 12928
imp 12929 89
imp 123 12930
imp 9496 12931
all 12932
all 12933
spec 172 5 1468
spec 12934 17 12935
spec 12926 5 12936
spec 12915 5 12937
imp 132 89
imp 3826 89
imp 12940 8648
spec 221 17 1468
spec 12941 5 12942
mp 12939 12943 1468
mp 958 12938 12944
mp 4028 12945 8577
mp 12897 12909 12946
= 69 127
imp 9202 12905
spec 125 69 1468
spec 12949 127 12950
mp 12948 12951 1468
mp 12893 12947 12952
mp 12865 12891 12953
mp 12554 12954 1468
intro 12955
gen 12956
mp 12556 12861 12957
mp 510 12958 12828
mp 89 1468 12959
intro 12960
all 12780
spec 12818 5 1468
mp 428 12963 1468
= 3199 142
imp 12965 89
all 12966
imp 12967 89
= 3856 710
imp 12969 89
all 12970
imp 12971 89
imp 12711 3826
imp 12972 12973
spec 12888 17 12889
spec 12974 1 12975
= 3199 813
imp 12977 89
all 12978
imp 12979 89
= 3856 865
imp 12981 89
all 12982
imp 12983 89
imp 12905 3864
imp 12984 12985
* 710 710
+ 12987 1
= 12988 17
imp 12989 89
all 12990
imp 12991 89
= 12988 5
imp 12993 89
all 12994
imp 12995 89
imp 123 12996
imp 12992 12997
all 12998
spec 140 470 1468
spec 12999 69 13000
spec 12986 127 13001
= 3856 744
imp 13003 89
all 13004
imp 13005 89
imp 3826 13006
imp 5847 13007
= 9054 711
imp 13009 89
all 13010
imp 13011 89
imp 123 13012
imp 5852 13013
all 13014
= 5201 127
imp 13016 89
all 13017
imp 13018 89
= 11444 163
imp 13020 89
all 13021
imp 13022 89
imp 123 13023
imp 13019 13024
all 13025
all 13026
spec 172 17 1468
spec 13027 17 13028
spec 13015 17 13029
spec 13008 5 13030
mp 4038 13031 5866
mp 132 13032 1468
mp 12980 13002 13033
mp 12893 13034 12952
mp 12968 12976 13035
mp 12554 13036 1468
intro 13037
gen 13038
mp 12962 12964 13039
mp 1108 13040 1468
mp 89 1468 13041
intro 13042
mp 215 12961 13043
intro 13044
dne 13045
mp 89 1468 13046
intro 13047
gen 13048
mp 257 1468 13049
intro 13050
dne 13051
intro 13052
mp 317 13053 12250
intro 13054
mp 254 13055 12255
intro 13056
mp 320 13057 12263
intro 13058
mp 258 13059 12268
intro 13060
mp 323 13061 1468
mp 89 1468 13062
intro 13063
gen 13064
mp 325 12814 13065
intro 13066
dne 13067
intro 13068
dne 13069
intro 13070
mp 497 1468 1468
intro 13072
intro 13073
mp 499 1468 13074
intro 13075
dne 13076
mp 497 13071 13077
intro 13078
mp 499 1468 7789
intro 13080
dne 13081
mp 254 13079 13082
intro 13083
mp 500 13084 1468
intro 13085
mp 502 12812 13086
intro 13087
gen 13088
mp 506 12751 13089
intro 13090
spec 363 1 1468
spec 362 5 13092
= 480 127
imp 13094 89
all 13095
imp 13096 89
spec 196 17 1468
+ 368 1
= 13099 127
imp 13100 89
all 13101
imp 13102 89
= 435 12624
imp 13104 89
all 13105
imp 13106 89
+ 12624 1
= 13108 5
imp 13109 89
all 13110
imp 13111 89
imp 13112 6291
imp 13107 13113
* 208 208
spec 12696 13115 12697
spec 13114 17 13116
mp 484 1468 1468
intro 13118
intro 13119
mp 486 1468 13120
intro 13121
dne 13122
mp 484 13117 13123
= 13099 470
imp 13125 89
all 13126
imp 13127 89
= 13108 2969
imp 13129 89
all 13130
imp 13131 89
imp 3816 13112
imp 13132 13133
= 12592 17
imp 13135 89
all 13136
imp 13137 89
= 12592 5
imp 13139 89
all 13140
imp 13141 89
imp 123 13142
imp 13138 13143
all 13144
spec 140 13115 1468
spec 13145 365 13146
spec 13134 17 13147
= 13108 163
imp 13149 89
all 13150
imp 13151 89
imp 201 13152
imp 9014 13153
= 480 142
imp 13155 89
all 13156
imp 13157 89
* 394 17
+ 13159 1
= 13160 744
imp 13161 89
all 13162
imp 13163 89
imp 123 13164
imp 13158 13165
all 13166
* 434 17
+ 13168 1
= 13169 163
imp 13170 89
all 13171
imp 13172 89
imp 123 13173
imp 439 13174
all 13175
all 13176
spec 172 208 1468
spec 13177 5 13178
spec 13167 208 13179
spec 13154 5 13180
mp 317 13181 1468
mp 317 13182 1468
mp 13128 13148 13183
mp 475 13184 1468
mp 13103 13124 13185
mp 13097 13098 13186
intro 13187
mp 318 13093 13188
intro 13189
intro 13190
gen 13191
gen 13192
gen 13193
mp 492 13091 13194
intro 13195
imp 487 601
imp 12759 13197
spec 465 5 1468
spec 13198 1 13199
mp 428 13200 1468
mp 393 13201 1468
intro 13202
gen 13203
intro 13204
gen 13205
mp 469 13196 13206
intro 13207
imp 11539 601
spec 359 5 1468
spec 13209 1 13210
= 184 17
imp 13212 89
all 13213
imp 13214 89
spec 196 5 1468
= 471 17
imp 13217 89
all 13218
imp 13219 89
= 184 470
imp 13221 89
all 13222
imp 13223 89
= 480 2969
imp 13225 89
all 13226
imp 13227 89
imp 3816 6281
imp 13228 13229
spec 6294 365 6295
spec 13230 5 13231
spec 461 5 1468
mp 428 13233 1468
mp 13224 13232 13234
= 471 365
imp 13236 89
all 13237
imp 13238 89
= 3199 470
imp 13240 89
all 13241
imp 13242 89
imp 3900 3816
imp 13243 13244
spec 3867 1087 3868
spec 13245 5 13246
= 3199 69
imp 13248 89
all 13249
imp 13250 89
imp 136 13251
imp 132 13252
spec 12934 1 12935
spec 170 5 13254
spec 13253 1 13255
mp 123 13256 1468
mp 123 13257 1468
mp 13239 13247 13258
mp 386 1468 1468
intro 13260
intro 13261
mp 392 1468 13262
intro 13263
dne 13264
mp 386 13259 13265
mp 13220 13235 13266
mp 13215 13216 13267
intro 13268
mp 215 13211 13269
intro 13270
intro 13271
gen 13272
gen 13273
mp 466 13208 13274
intro 13275
s 5347
+ 13277 1
= 13278 365
imp 13279 89
all 13280
imp 13281 89
= 7 13277
imp 13283 89
all 13284
imp 13285 89
s 2283
= 184 13287
imp 13288 89
all 13289
imp 13290 89
+ 13287 1
= 13292 5
imp 13293 89
all 13294
imp 13295 89
imp 13296 201
imp 13291 13297
s 55
spec 8672 13299 8673
spec 13298 1087 13300
= 208 13299
imp 5406 201
spec 125 208 1468
spec 13303 13299 13304
= 1 13277
= 13277 1
= 13277 208
spec 56 1 1468
refl 13299
law 13310
subst 13308 55 1 13309 13311
subst 13307 208 2662 5427 13312
subst 13307 2662 298 5408 13313
subst 13306 13299 298 13314 13311
subst 5406 298 13299 13315 5428
mp 13302 13305 13316
mp 13286 13301 13317
= 13292 470
imp 13319 89
all 13320
imp 13321 89
imp 3900 13296
imp 13322 13323
* 51 127
s 13325
+ 13326 1
= 13327 17
imp 13328 89
all 13329
imp 13330 89
= 13327 5
imp 13332 89
all 13333
imp 13334 89
imp 123 13335
imp 13331 13336
all 13337
spec 140 13299 1468
spec 13338 1087 13339
spec 13324 1087 13340
= 13292 69
imp 13342 89
all 13343
imp 13344 89
imp 123 13345
imp 443 13346
imp 428 13347
= 13292 163
imp 13349 89
all 13350
imp 13351 89
imp 123 13352
imp 443 13353
imp 12759 13354
all 13355
all 13356
spec 455 51 1468
spec 13357 1 13358
spec 13356 1 13359
spec 13348 1 13360
mp 254 13361 1468
spec 12835 1 12836
mp 12833 13363 12838
mp 254 13364 1468
mp 302 13362 13365
mp 107 13366 4050
mp 13282 13341 13367
mp 378 13368 4061
mp 13282 13318 13369
intro 13370
gen 13371
mp 462 13276 13372
intro 13373
= 445 13168
imp 13375 89
all 13376
imp 13377 89
s 1139
+ 13379 1
* 841 127
= 13380 13381
imp 13382 89
all 13383
imp 13384 89
+ 13381 1
= 13386 5
imp 13387 89
all 13388
imp 13389 89
= 13380 5
imp 13391 89
all 13392
imp 13393 89
imp 13390 13394
imp 13385 13395
s 2771
+ 13397 1
= 13398 17
imp 13399 89
all 13400
imp 13401 89
= 13398 5
imp 13403 89
all 13404
imp 13405 89
imp 123 13406
imp 13402 13407
all 13408
s 163
spec 140 13410 1468
spec 13409 9537 13411
spec 13396 70 13412
+ 161 51
+ 13414 1
= 13415 13168
imp 13416 89
all 13417
imp 13418 89
= 445 13414
imp 13420 89
all 13421
imp 13422 89
+ 1139 51
= 13380 13424
imp 13425 89
all 13426
imp 13427 89
+ 13424 1
= 13429 5
imp 13430 89
all 13431
imp 13432 89
imp 13433 13394
imp 13428 13434
+ 163 51
spec 13409 13436 13411
spec 13435 9537 13437
= 13410 13436
= 444 1
imp 13440 13394
spec 125 13410 1468
spec 13441 13436 13442
+ 51 2996
= 1 13414
= 13414 1
+ 2996 51
+ 1010 1
+ 1 1010
= 13448 13449
spec 15 2996 1468
spec 13450 51 13451
= 13414 2662
refl 13436
law 13454
subst 13453 163 2996 8414 13455
subst 13446 13447 13444 13452 13456
subst 13445 13436 13444 13457 13455
s 2996
+ 1010 51
= 1 13460
= 13460 1
+ 2996 0
s 13463
+ 1010 0
s 13465
= 13466 208
add0 2996
law 13468
refl 13464
law 13470
subst 13467 13463 2996 13469 13471
addS 2996 0
law 13473
subst 13462 13464 13459 13472 13474
refl 13447
law 13476
subst 13461 13447 13459 13475 13477
= 444 208
refl 13410
law 13480
subst 13479 163 2996 8414 13481
subst 13440 13459 13447 13478 13482
subst 13440 13447 13444 13452 13483
subst 13440 13444 13436 13458 13484
mp 13439 13443 13485
mp 13423 13438 13486
+ 161 17
+ 13488 1
= 13489 13168
imp 13490 89
all 13491
imp 13492 89
= 13415 13488
imp 13494 89
all 13495
imp 13496 89
+ 1139 127
= 13429 13498
imp 13499 89
all 13500
imp 13501 89
+ 13498 1
= 13503 5
imp 13504 89
all 13505
imp 13506 89
imp 13507 13433
imp 13502 13508
+ 2771 51
+ 13510 1
= 13511 17
imp 13512 89
all 13513
imp 13514 89
= 13511 5
imp 13516 89
all 13517
imp 13518 89
imp 123 13519
imp 13515 13520
all 13521
+ 163 5
spec 140 13436 1468
spec 13522 13523 13524
spec 13509 9537 13525
= 162 161
imp 13527 89
all 13528
imp 13529 89
+ 1139 1
= 13531 1139
imp 13532 89
all 13533
imp 13534 89
+ 1139 5
= 13429 13536
imp 13537 89
all 13538
imp 13539 89
imp 302 13540
imp 13535 13541
+ 2771 1
= 13543 2771
imp 13544 89
all 13545
imp 13546 89
+ 2771 17
+ 13548 1
+ 2771 5
= 13549 13550
imp 13551 89
all 13552
imp 13553 89
imp 123 13554
imp 13547 13555
all 13556
+ 2872 1
= 13558 127
imp 13559 89
all 13560
imp 13561 89
+ 2872 17
+ 13563 1
= 13564 150
imp 13565 89
all 13566
imp 13567 89
imp 123 13568
imp 13562 13569
all 13570
all 13571
spec 159 163 1468
spec 13572 163 13573
spec 13557 51 13574
spec 13542 5 13575
spec 107 163 1468
mp 13530 13576 13577
mp 443 13578 1468
mp 13497 13526 13579
= 13523 9537
= 13488 1
imp 13582 13507
spec 125 13523 1468
spec 13583 9537 13584
+ 5 2996
= 1 13168
= 13168 1
+ 51 127
* 13589 5
+ 51 142
* 13591 17
= 13592 1
+ 5347 163
+ 2283 161
= 13595 1
+ 5 163
+ 17 161
= 13598 25
refl 13597
law 13600
subst 13599 163 2996 8414 13601
+ 1 161
= 13595 13603
refl 13594
law 13605
subst 13604 5347 5 5362 13606
subst 13596 13597 13586 13602 13607
* 13591 1
+ 55 746
= 13609 13610
spec 5385 127 5386
spec 13611 5 13612
subst 13593 13594 13586 13608 13613
= 13168 2684
= 434 1
+ 127 51
spec 3536 51 3537
+ 142 51
= 1 13619
= 13619 1
s 9001
+ 142 0
s 13623
= 13624 208
refl 13622
law 13626
subst 13625 9001 127 9003 13627
addS 127 0
law 13629
subst 13621 13622 394 13628 13630
refl 13617
law 13632
subst 13620 13617 394 13631 13633
subst 13616 13617 13589 13618 13634
refl 9537
law 13636
subst 13615 394 13589 13635 13637
subst 13588 13590 13586 13614 13638
subst 13587 9537 13586 13639 13637
+ 2996 5
spec 13450 5 13451
= 13488 42
refl 13523
law 13644
subst 13643 163 2996 8414 13645
subst 13582 13641 13586 13642 13646
subst 13582 13586 9537 13640 13647
mp 13581 13585 13648
mp 13493 13580 13649
mp 13419 13487 13650
mp 13378 13413 13651
= 9532 142
imp 13653 89
all 13654
imp 13655 89
= 13386 744
imp 13657 89
all 13658
imp 13659 89
imp 136 13660
imp 13656 13661
= 9586 710
imp 13663 89
all 13664
imp 13665 89
= 9908 711
imp 13667 89
all 13668
imp 13669 89
imp 123 13670
imp 13666 13671
all 13672
= 9600 127
imp 13674 89
all 13675
imp 13676 89
= 9989 163
imp 13678 89
all 13679
imp 13680 89
imp 123 13681
imp 13677 13682
all 13683
all 13684
spec 172 394 1468
spec 13685 17 13686
spec 13673 5 13687
spec 13662 1 13688
mp 439 13689 1468
mp 123 13690 1468
mp 13173 13652 13691
intro 13692
intro 13693
intro 13694
gen 13695
gen 13696
gen 13697
gen 13698
mp 456 13374 13699
intro 13700
= 17 51
imp 13702 89
imp 882 268
imp 13703 13704
imp 338 13705
spec 423 5 1468
spec 13706 1 13707
mp 291 13708 1468
= 51 5
spec 7784 5 7785
mp 428 13711 1468
subst 515 5 51 1468 2172
mp 13710 13712 13713
intro 13714
mp 419 13709 13715
spec 12849 1 12850
mp 201 13717 1468
mp 202 13716 13718
intro 13719
intro 13720
intro 13721
gen 13722
gen 13723
mp 433 13701 13724
intro 13725
mp 264 1468 1468
intro 13727
intro 13728
mp 266 1468 13729
intro 13730
dne 13731
spec 263 5 13732
mp 291 13733 1468
mp 419 13734 1468
mp 119 1468 13735
intro 13736
intro 13737
intro 13738
intro 13739
gen 13740
gen 13741
mp 424 13726 13742
intro 13743
= 374 183
imp 13745 89
all 13746
imp 13747 89
= 11946 368
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13748 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 416 13758
all 13759
= 298 368
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 3896 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
ind 416
spec 13768 0 1468
mp 357 13772 1468
intro 13773
mp 13770 13771 13774
= 374 434
imp 13776 89
all 13777
imp 13778 89
s 434
+ 13780 1
= 13781 368
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 487 13791
spec 412 5 1468
spec 13792 1 13793
mp 393 13794 1468
mp 410 1468 13795
intro 13796
gen 13797
mp 415 1468 13798
intro 13799
dne 13800
intro 13801
gen 13802
mp 13760 13775 13803
mp 417 13744 13804
intro 13805
= 13099 183
imp 13807 89
all 13808
imp 13809 89
s 6
* 13811 13811
= 11946 13812
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 13810 13817
imp 13818 89
spec 408 208 1468
* 11945 11945
= 7 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13112 13826
imp 13827 89
= 8 12624
imp 13829 89
all 13830
imp 13831 89
= 368 1
imp 13832 13833
imp 13112 13834
spec 229 13115 1468
spec 13835 6 13836
imp 11969 89
= 8 394
imp 13839 89
all 13840
imp 13841 89
imp 13838 13842
spec 363 6 1468
spec 13843 13115 13844
mp 13753 13845 1468
mp 13810 13837 13846
mp 390 1468 1468
intro 13848
intro 13849
mp 392 1468 13850
intro 13851
dne 13852
mp 390 13847 13853
spec 381 208 1468
subst 13828 13115 6 13854 13855
mp 13819 13820 13856
intro 13857
mp 410 1468 13858
intro 13859
spec 408 1 1468
= 25 183
imp 13862 89
all 13863
imp 13864 89
imp 136 3900
imp 475 13866
spec 3934 5 3936
spec 13867 6 13868
mp 386 13869 13265
spec 117 5 1468
mp 13865 13870 13871
mp 13748 1468 13872
mp 13752 13873 1468
intro 13874
mp 13755 13861 13875
intro 13876
mp 410 1468 13877
intro 13878
mp 13753 13860 13879
intro 13880
dne 13881
intro 13882
gen 13883
gen 13884
mp 413 13806 13885
intro 13886
spec 107 1087 1468
mp 378 1468 13888
spec 372 1 1468
mp 372 13889 13890
intro 13891
gen 13892
mp 382 13887 13893
intro 13894
s 1087
+ 1 1
+ 13896 13897
= 13898 13115
spec 370 13897 1468
+ 5 5
+ 366 13901
= 13902 1
+ 1 1087
+ 1 13904
+ 51 13905
= 1 368
* 298 298
* 5242 5242
= 13909 1
+ 298 13904
spec 12420 1 12421
spec 12419 13904 13912
* 1 298
+ 12443 13914
* 51 5242
* 5 5242
+ 13916 13917
= 13918 1
+ 298 13914
+ 5242 13917
= 13921 12417
= 13917 1
+ 52 1087
+ 3970 365
+ 1 365
= 13925 13926
refl 13924
law 13928
subst 13927 52 1 3998 13929
* 5 298
+ 3970 59
= 13931 13932
spec 73 51 5338
spec 13933 1 13934
subst 13923 13924 13904 13930 13935
refl 13920
law 13937
subst 13922 13914 13904 13936 13938
+ 1 13917
= 13918 13940
= 13916 1
+ 350 5347
= 13943 1
+ 51 55
+ 51 5347
= 13946 298
refl 13945
law 13948
subst 13947 55 1 13309 13949
+ 1 5347
= 13943 13951
refl 12444
law 13953
subst 13952 350 51 2271 13954
subst 13944 13945 298 13950 13955
spec 12445 1 12446
subst 13942 12444 298 13956 13957
refl 13915
law 13959
subst 13941 12443 298 13958 13960
subst 13919 13920 13911 13939 13961
spec 5384 298 5387
subst 13910 13915 13911 13962 13963
subst 13910 13911 13906 13913 13964
* 298 208
* 5242 6
= 13967 5382
refl 13966
law 13969
subst 13968 208 298 5428 13970
* 1 6
= 368 13972
refl 13115
law 13974
subst 13973 208 298 5428 13975
subst 13833 13966 13908 13971 13976
subst 13833 13908 13906 13965 13977
subst 13907 13115 13906 13978 13975
+ 51 1087
+ 13980 13897
+ 51 365
+ 13982 13901
= 13983 1
+ 1087 13897
+ 51 13985
+ 365 13901
+ 51 13987
= 13988 298
= 13987 1
+ 1087 1
+ 1 13991
+ 365 5
+ 5 13993
= 13994 8
= 374 13926
spec 15 1087 1468
spec 13996 1 13997
refl 13992
law 13999
subst 13995 13991 13904 13998 14000
+ 365 8
+ 5 374
= 14002 14003
+ 470 8
+ 5 471
= 14005 14006
all 14007
spec 34 1087 1468
spec 14008 1 14009
spec 14004 1 14010
subst 13990 13992 13905 14001 14011
refl 13986
law 14013
subst 13989 13985 13905 14012 14014
+ 13982 1
+ 51 374
= 14016 14017
spec 12420 1087 12421
spec 14018 13897 14019
subst 13984 13986 13906 14015 14020
+ 1 13901
= 13902 14022
= 366 1
+ 1087 51
spec 13996 51 13997
+ 365 51
= 1 14027
= 14027 1
+ 1087 0
s 14030
+ 365 0
s 14032
= 14033 208
add0 1087
law 14035
refl 14031
law 14037
subst 14034 14030 1087 14036 14038
addS 1087 0
law 14040
subst 14029 14031 13896 14039 14041
refl 14025
law 14043
subst 14028 14025 13896 14042 14044
subst 14024 14025 13980 14026 14045
refl 13898
law 14047
subst 14023 13896 13980 14046 14048
subst 13903 13981 13906 14021 14049
subst 13903 13906 13115 13979 14050
mp 13899 13900 14051
intro 14052
gen 14053
mp 373 13895 14054
intro 14055
mp 201 1468 10048
intro 14057
dne 14058
intro 14059
gen 14060
gen 14061
mp 364 14056 14062
intro 14063
spec 225 1 1468
spec 224 5 14065
mp 219 14066 11543
imp 881 136
spec 125 5 1468
spec 14068 1 14069
subst 261 1 5 1468 2145
mp 119 14070 14071
mp 123 1468 14072
intro 14073
mp 269 14067 14074
intro 14075
gen 14076
gen 14077
mp 360 14064 14078
intro 14079
+ 344 0
= 14081 0
spec 347 0 1468
= 14081 1
= 14081 5412
refl 14081
law 14086
subst 14085 344 0 4070 14087
subst 14084 6031 0 6033 14088
mp 14082 14083 14089
intro 14090
mp 349 1468 14091
= 12374 350
spec 352 0 1468
= 12374 1
subst 14095 51 350 2274 12378
mp 14093 14094 14096
intro 14097
mp 354 14092 14098
intro 14099
mp 357 14080 14100
intro 14101
= 3023 17
spec 11291 59 1468
= 4606 1
* 1162 5
= 14106 1
= 14106 64
refl 3022
law 14109
subst 14108 744 127 1468 14110
subst 14107 330 17 1468 14111
= 1 14106
= 8240 4608
all 4659
spec 86 142 1468
spec 14115 5 14116
spec 14114 1 14117
subst 14113 3022 3023 14118 14110
subst 14105 3022 17 14112 14119
mp 14103 14104 14120
intro 14121
mp 11293 1468 14122
intro 14123
gen 14124
mp 333 1468 14125
intro 14126
dne 14127
mp 11262 1468 14128
intro 14129
gen 14130
mp 333 1468 14131
intro 14132
dne 14133
intro 14134
intro 14135
gen 14136
gen 14137
gen 14138
mp 343 14102 14139
intro 14140
spec 280 1 1468
mp 254 14142 1468
mp 268 14143 1468
imp 601 89
imp 254 14145
imp 14146 89
imp 14147 89
imp 510 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
spec 14151 1 1468
spec 295 5 12820
mp 258 14155 1468
spec 2197 5 2198
spec 12835 5 12836
mp 12833 14158 12838
mp 428 14159 1468
mp 443 14157 14160
mp 2208 14161 2173
intro 14162
mp 293 14156 14163
mp 206 14164 2230
intro 14165
mp 2196 2229 14166
mp 302 12200 14167
mp 7783 14168 12206
mp 254 1468 14169
mp 293 7733 14163
mp 219 14066 14171
mp 269 14172 1468
mp 317 14170 14173
intro 14174
mp 320 7888 14175
intro 14176
mp 323 14154 14177
intro 14178
intro 14179
mp 269 1468 1468
intro 14181
intro 14182
mp 271 1468 14183
intro 14184
dne 14185
mp 269 14180 14186
intro 14187
mp 260 1468 1468
intro 14189
intro 14190
mp 271 1468 14191
intro 14192
dne 14193
mp 260 14188 14194
intro 14195
mp 272 1468 1468
intro 14197
intro 14198
mp 274 1468 14199
intro 14200
dne 14201
mp 272 14196 14202
intro 14203
mp 274 1468 11645
intro 14205
dne 14206
mp 258 14204 14207
intro 14208
mp 275 14209 1468
mp 14153 1468 14210
intro 14211
gen 14212
mp 277 14144 14213
intro 14214
dne 14215
intro 14216
intro 14217
gen 14218
mp 329 14141 14219
intro 14220
= 8952 17
imp 14222 89
all 14223
imp 14224 89
= 128 163
imp 14226 89
all 14227
imp 14228 89
= 143 161
imp 14230 89
all 14231
imp 14232 89
= 162 5
imp 14234 89
all 14235
imp 14236 89
imp 14237 3826
imp 14233 14238
imp 123 11395
imp 11325 14240
all 14241
spec 140 17 1468
spec 14242 70 14243
spec 14239 5 14244
= 143 744
imp 14246 89
all 14247
imp 14248 89
imp 302 14249
spec 308 17 1468
spec 14250 1 14251
mp 302 14252 2233
mp 14229 14245 14253
imp 10474 14237
spec 125 70 1468
spec 14255 5 14256
mp 288 14257 1468
mp 14225 14254 14258
intro 14259
= 163 330
subst 14261 1 0 1468 8016
subst 10474 5930 0 6045 14262
subst 881 70 0 14263 10487
mp 292 1468 14264
intro 14265
mp 207 14260 14266
mp 132 1468 14267
intro 14268
gen 14269
mp 290 1468 14270
intro 14271
dne 14272
intro 14273
intro 14274
gen 14275
gen 14276
mp 313 14221 14277
intro 14278
= 128 4010
imp 14280 89
all 14281
imp 14282 89
imp 4019 136
imp 14283 14284
spec 3829 3970 3830
spec 14285 59 14286
= 5 3970
spec 14068 3970 14069
= 1 3980
refl 3970
law 14291
subst 14290 3970 5 6059 14292
mp 14288 14289 14293
mp 3984 14287 14294
= 4011 163
imp 14296 89
all 14297
imp 14298 89
imp 302 14299
imp 4038 14300
= 162 744
imp 14302 89
all 14303
imp 14304 89
imp 123 14305
imp 5847 14306
all 14307
spec 12934 5 12935
spec 14308 51 14309
spec 14301 1 14310
mp 4028 14311 8577
mp 302 14312 1468
mp 4032 14295 14313
intro 14314
gen 14315
gen 14316
mp 309 14279 14317
intro 14318
mp 206 1468 7760
intro 14320
intro 14321
intro 14322
gen 14323
gen 14324
mp 297 14319 14325
intro 14326
spec 49 1 1468
= 1 9203
refl 48
law 14330
subst 14329 48 5 1468 14331
subst 881 48 0 14328 14332
mp 292 1468 14333
intro 14334
gen 14335
mp 284 1468 14336
intro 14337
dne 14338
intro 14339
gen 14340
mp 287 14327 14341
intro 14342
imp 515 89
imp 14344 89
imp 260 14345
imp 14346 89
imp 14347 89
imp 510 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
spec 14351 1 1468
mp 269 14189 1468
intro 14355
mp 272 7888 14356
intro 14357
mp 275 14354 14358
intro 14359
mp 14353 1468 14360
intro 14361
dne 14362
intro 14363
intro 14364
gen 14365
mp 264 7787 14366
intro 14367
mp 267 1468 14368
intro 14369
dne 14370
intro 14371
intro 14372
gen 14373
mp 281 14343 14374
intro 14375
+ 17 51
+ 14377 1
= 14378 5409
imp 14379 89
all 14380
imp 14381 89
= 3546 18
imp 14383 89
all 14384
imp 14385 89
imp 14386 3822
all 14387
spec 181 5 1468
spec 14388 1 14389
spec 179 51 14390
= 184 5409
imp 14392 89
all 14393
imp 14394 89
= 14378 183
imp 14396 89
all 14397
imp 14398 89
+ 13617 1
= 14400 394
imp 14401 89
all 14402
imp 14403 89
= 14400 5
imp 14405 89
all 14406
imp 14407 89
imp 6281 14408
imp 14404 14409
+ 13619 1
= 14411 17
imp 14412 89
all 14413
imp 14414 89
= 14411 5
imp 14416 89
all 14417
imp 14418 89
imp 123 14419
imp 14415 14420
all 14421
spec 140 5409 1468
spec 14422 6 14423
spec 14410 2662 14424
= 5409 6
= 14377 1
imp 14427 14408
spec 125 5409 1468
spec 14428 6 14429
spec 5592 51 5593
= 1 14377
+ 17 0
s 14433
= 14434 208
refl 5415
law 14436
subst 14435 5414 5 2148 14437
addS 5 0
law 14439
subst 14427 5415 6 14438 14440
refl 5409
law 14442
subst 14432 5409 6 14441 14443
subst 11964 5409 5242 14431 14444
subst 12023 6 5242 14445 12025
subst 14427 5242 6 14446 14431
mp 14426 14430 14447
mp 14399 14425 14448
= 7 5409
imp 14450 89
all 14451
imp 14452 89
spec 12774 2662 12775
mp 188 14454 1468
= 208 2662
spec 13303 2662 13304
subst 5410 2662 298 5408 5426
subst 5406 298 2662 14458 5428
mp 14456 14457 14459
mp 14453 14455 14460
mp 14395 14449 14461
mp 14382 14391 14462
intro 14463
gen 14464
gen 14465
mp 248 14376 14466
intro 14467
= 236 235
= 235 8378
imp 14470 8700
imp 1160 14471
= 8378 236
imp 14473 880
imp 3822 14474
all 14475
spec 241 5 1468
spec 14476 17 14477
spec 14472 1 14478
mp 958 14479 12944
* 127 6
= 1 14481
refl 235
law 14483
subst 14482 235 236 1468 14484
mp 14469 14480 14485
subst 515 5 17 14486 2172
mp 37 1468 14487
intro 14488
= 8378 235
= 127 17
imp 14490 14491
imp 147 14492
* 142 208
= 14494 236
imp 14495 9269
imp 11325 14496
all 14497
spec 241 17 1468
spec 14498 5 14499
spec 14493 1 14500
mp 132 14501 1468
mp 237 14502 1468
mp 37 1468 14503
intro 14504
mp 12939 14489 14505
intro 14506
dne 14507
intro 14508
gen 14509
gen 14510
gen 14511
mp 245 14468 14512
intro 14513
= 13972 0
= 142 143
= 1 13623
refl 9001
law 14518
subst 14517 9001 127 9003 14519
subst 14516 0 1 2146 14520
subst 11416 128 17 1468 14521
intro 14522
= 12019 0
= 5186 0
imp 14525 206
spec 233 64 1468
spec 14526 1 14527
+ 2666 5
= 14529 1
* 5 183
= 1 14531
mulS 1 5
law 14533
refl 13972
law 14535
subst 14532 13972 12019 14534 14536
subst 14530 13972 0 1468 14537
mp 14524 14528 14538
mp 206 14523 14539
intro 14540
+ 14481 13972
+ 14481 0
= 14542 14543
+ 1 14531
= 14545 5412
= 14531 0
imp 14546 14547
* 17 394
+ 1 14549
= 14550 13
= 14549 5
imp 14551 14552
all 14553
spec 46 13972 1468
spec 14554 0 14555
spec 14548 14481 14556
* 142 183
+ 14558 14531
= 14559 1
* 128 6
* 3545 183
= 14562 1
* 17 6
* 127 183
= 14565 1
+ 14558 0
= 1 14567
add0 14481
law 14569
refl 14543
law 14571
subst 14568 14543 14481 14570 14572
= 1 14558
refl 14481
law 14575
subst 14574 14481 14564 1468 14576
subst 14566 14481 14543 14573 14577
* 1 183
= 14562 14579
refl 14561
law 14581
subst 14580 128 17 1468 14582
subst 14563 14564 14543 14578 14583
+ 2996 127
+ 64 14585
+ 1 14586
= 1 14562
* 3592 5242
+ 5 142
* 14590 2761
= 14591 1
+ 1 64
+ 14593 14585
+ 5 2666
+ 14595 1
+ 5 5186
= 14596 14597
spec 23 1 1468
spec 22 64 14599
spec 14598 14585 14600
* 1 5242
* 127 5242
+ 14602 14603
* 5 2761
* 142 2761
+ 14605 14606
= 14607 1
+ 14593 14603
+ 14595 14606
= 14610 14596
= 14606 1
+ 127 2996
spec 3536 2996 3537
+ 4010 163
+ 7982 161
= 14616 1
+ 127 163
+ 142 161
= 14619 143
refl 14618
law 14621
subst 14620 163 2996 8414 14622
= 14616 13603
spec 53 127 1468
refl 14615
law 14626
subst 14624 4010 127 14625 14627
subst 14617 14618 14613 14623 14628
* 142 298
+ 7982 746
= 14630 14631
* 710 8
+ 711 713
= 14633 14634
all 14635
spec 74 127 1468
spec 14636 51 14637
spec 14632 5 14638
subst 14612 14615 14613 14629 14639
subst 14612 14613 14585 14614 14640
refl 14609
law 14642
subst 14611 14603 14585 14641 14643
+ 1 14606
= 14607 14645
= 14605 1
+ 52 64
+ 3970 2666
= 14649 5597
refl 14648
law 14651
subst 14650 52 1 3998 14652
spec 13933 5 13934
subst 14647 14648 14593 14653 14654
refl 14604
law 14656
subst 14646 14602 14593 14655 14657
subst 14608 14609 14594 14644 14658
* 14590 1
+ 59 746
= 14660 14661
spec 80 1 1468
spec 79 127 14663
spec 14662 5242 14664
subst 14592 14604 14594 14659 14665
subst 14592 14594 14587 14601 14666
* 3592 6
* 14590 183
= 14669 14660
refl 14668
law 14671
subst 14670 6 5242 14445 14672
spec 3536 1 3537
subst 14580 128 3592 14674 14582
subst 14563 14668 14589 14673 14675
subst 14563 14589 14587 14667 14676
subst 14588 14561 14587 14677 14582
+ 14585 14593
+ 1010 142
+ 14680 14595
= 14681 1
+ 64 127
+ 1 14683
+ 2996 14684
+ 2666 142
+ 5 14686
+ 1010 14687
= 14688 1
+ 2996 14683
+ 1 14690
+ 1010 14686
+ 5 14692
= 14693 8
+ 1010 5186
+ 2666 13448
= 14695 14696
+ 4791 8
+ 5 4792
= 14698 14699
all 14700
spec 34 2996 1468
spec 14701 64 14702
spec 14697 127 14703
refl 14691
law 14705
subst 14694 14690 14586 14704 14706
+ 1010 8
+ 5 13448
= 14708 14709
spec 14701 1 14702
spec 14710 14683 14711
subst 14689 14691 14587 14707 14712
+ 127 14593
+ 2996 14714
+ 142 14595
+ 1010 14716
= 14717 13448
= 14716 1
+ 127 64
+ 1 14720
+ 142 2666
+ 5 14722
= 14723 8
spec 3536 64 3537
refl 14721
law 14726
subst 14724 14720 14683 14725 14727
+ 710 8
+ 5 3622
= 14729 14730
all 14731
spec 34 127 1468
spec 14732 1 14733
spec 3525 64 14734
subst 14719 14721 14684 14728 14735
refl 14715
law 14737
subst 14718 14714 14684 14736 14738
+ 14680 1
+ 1010 143
= 14740 14741
+ 4791 5
+ 14743 1
= 14744 14698
all 14745
spec 23 2996 1468
spec 14746 127 14747
spec 14742 14593 14748
subst 14682 14715 14685 14739 14749
subst 14682 14685 14587 14713 14750
+ 14585 13972
+ 14680 14531
= 14753 14740
= 14531 1
= 14531 59
subst 14756 6 5242 14445 14536
subst 14755 14602 14593 14655 14757
refl 14752
law 14759
subst 14754 13972 14593 14758 14760
= 14559 14545
= 14558 1
= 14558 746
subst 14764 6 5242 14445 14576
subst 14763 14603 14585 14641 14765
refl 14542
law 14767
subst 14762 14481 14585 14766 14768
subst 14560 14752 14679 14761 14769
subst 14560 14679 14587 14751 14770
subst 14560 14587 14561 14678 14771
subst 14560 14561 14543 14584 14772
mp 14544 14557 14773
mp 14515 14541 14774
mp 14491 1468 14775
intro 14776
gen 14777
mp 131 1468 14778
intro 14779
dne 14780
intro 14781
intro 14782
gen 14783
gen 14784
gen 14785
mp 242 14514 14786
intro 14787
+ 5 208
= 14789 0
= 208 0
imp 14790 14791
imp 232 14792
all 14793
= 5412 0
imp 14795 10117
ind 232
mp 14796 14797 10132
= 9 0
nz 8
law 14800
s 18
= 14802 1
+ 17 6
= 1 14804
addS 5 1
law 14806
refl 14789
law 14808
subst 14805 14789 9 14807 14809
subst 14803 14789 0 1468 14810
mp 14799 14801 14811
intro 14812
dne 14813
intro 14814
intro 14815
gen 14816
mp 14794 14798 14817
gen 14818
mp 234 14788 14819
intro 14820
spec 6294 1 6295
spec 8671 5 14822
imp 882 6281
imp 136 14824
spec 225 5 1468
spec 14825 1 14826
mp 123 14827 1468
mp 202 14828 1468
mp 201 14823 14829
mp 219 14830 1468
mp 13215 13216 14831
intro 14832
dne 14833
intro 14834
intro 14835
gen 14836
gen 14837
mp 230 14821 14838
intro 14839
mp 207 12081 1468
spec 437 1 1468
+ 434 5
= 14843 1
= 1 148
refl 150
law 14846
subst 14845 150 17 1468 14847
subst 617 17 150 14848 3753
= 14843 143
+ 51 3592
+ 127 208
+ 142 6
= 1 14853
= 14853 1
+ 127 298
+ 142 5242
= 14857 1
+ 51 128
+ 51 3545
= 14860 298
refl 14859
law 14862
subst 14861 128 3592 14674 14863
+ 142 298
+ 51 143
= 14865 14866
spec 14732 51 14733
spec 14867 1 14868
subst 14858 14859 14851 14864 14869
= 14853 143
refl 14852
law 14872
subst 14871 208 298 5428 14873
subst 14855 14856 14851 14870 14874
subst 14854 14852 14851 14875 14873
+ 13589 1
+ 13591 5
= 14878 1
+ 13591 1
= 14880 14866
spec 12420 127 12421
spec 14881 1 14882
subst 14879 14859 14851 14864 14883
= 14843 13
refl 480
law 14886
subst 14885 394 13589 13635 14887
subst 14844 14877 14851 14884 14888
subst 14844 14851 14852 14876 14889
subst 14850 208 5 11761 14890
subst 14844 150 17 14849 14891
mp 8666 14842 14892
intro 14893
mp 439 1468 14894
intro 14895
gen 14896
mp 211 14841 14897
intro 14898
dne 14899
mp 8669 1468 14900
intro 14901
= 127 128
= 1 9001
add0 17
law 14905
refl 14433
law 14907
subst 14904 14433 17 14906 14908
subst 14903 0 1 2146 14909
subst 9251 25 5 1468 14910
mp 37 1468 14911
intro 14912
dne 14913
mp 8669 1468 14914
intro 14915
mp 207 14902 14916
intro 14917
dne 14918
mp 8669 1468 14919
intro 14920
gen 14921
mp 122 1468 14922
intro 14923
dne 14924
intro 14925
intro 14926
gen 14927
gen 14928
mp 226 14840 14929
intro 14930
= 8 183
imp 14932 89
all 14933
imp 14934 89
imp 361 14935
all 14936
imp 221 14937
all 14938
imp 112 89
imp 14940 560
all 14941
ind 221
mp 112 1468 2228
intro 14944
dne 14945
intro 14946
gen 14947
mp 14942 14943 14948
= 8 434
imp 14950 89
all 14951
imp 14952 89
spec 190 1 1468
spec 189 17 14954
spec 12941 1 1468
imp 3826 9476
spec 190 17 1468
spec 14957 1 14958
mp 136 14959 1468
subst 6291 208 5 11761 14960
mp 8669 1468 14961
intro 14962
mp 11539 14956 14963
mp 3796 14955 14964
subst 14953 208 5 11761 14965
mp 8586 1468 14966
intro 14967
gen 14968
mp 211 14841 14969
intro 14970
dne 14971
mp 14935 1468 14972
intro 14973
spec 112 6 1468
subst 13842 0 1 2146 14975
mp 14935 1468 14976
intro 14977
mp 207 14974 14978
intro 14979
dne 14980
intro 14981
gen 14982
intro 14983
gen 14984
mp 14939 14949 14985
mp 222 14931 14986
intro 14987
imp 14791 89
= 6 208
imp 14990 89
all 14991
imp 14992 89
imp 14989 14993
imp 213 14994
all 14995
imp 10117 89
= 0 208
imp 14998 89
all 14999
imp 15000 89
imp 14997 15001
ind 213
mp 10117 1468 2221
intro 15004
dne 15005
intro 15006
mp 15002 15003 15007
= 208 208
spec 14991 1 1468
refl 208
law 15011
mp 15009 15010 15012
intro 15013
intro 15014
intro 15015
gen 15016
mp 14996 15008 15017
mp 214 14988 15018
intro 15019
mp 201 14823 1468
spec 124 5 3995
subst 515 5 1 1468 2172
mp 261 15022 15023
mp 219 15021 15024
mp 13215 13216 15025
intro 15026
intro 15027
gen 15028
gen 15029
mp 205 15020 15030
intro 15031
nz 1
law 15033
= 14789 5414
+ 1 6
= 15036 5412
= 6 0
imp 15037 15038
+ 1 183
= 15040 13
= 183 5
imp 15041 15042
all 15043
spec 46 208 1468
spec 15044 0 15045
spec 15039 5 15046
= 14804 1
+ 183 5
= 15049 1
= 1 14433
refl 5414
law 15052
subst 15051 5414 5 2148 15053
subst 15050 5 5414 15054 1468
+ 51 13
= 1 15049
+ 2761 5
= 15058 1
+ 51 18
= 15060 298
refl 12418
law 15062
subst 15061 8 13 11280 15063
+ 2761 1
+ 51 25
= 15065 15066
spec 12420 5 12421
spec 15067 1 15068
subst 15059 12418 15056 15064 15069
= 15049 13
refl 7
law 15072
subst 15071 6 5242 14445 15073
subst 15050 12417 15056 15070 15074
subst 15057 7 15056 15075 15073
+ 5 298
+ 17 5242
= 15078 1
+ 17 298
= 15080 15066
spec 5268 51 5269
spec 15081 1 15082
subst 15079 12418 15056 15064 15083
= 14804 25
subst 15085 208 298 5428 14809
subst 15048 15077 15056 15084 15086
subst 15048 15056 7 15076 15087
subst 15048 7 5414 15055 15088
mp 15035 15047 15089
mp 14791 15034 15090
mp 89 1468 15091
intro 15092
gen 15093
mp 194 1468 15094
intro 15095
dne 15096
intro 15097
gen 15098
mp 197 15032 15099
intro 15100
spec 9507 1 1468
+ 394 5
= 15103 208
= 1 150
refl 25
law 15106
subst 15105 25 5 1468 15107
subst 515 5 25 15108 2172
= 15103 1
+ 51 42
s 25
s 150
= 1 15113
= 15113 1
+ 42 51
+ 7301 51
= 15117 1
+ 1 2761
= 15077 12418
spec 34 1 1468
spec 33 51 15121
spec 15120 17 15122
+ 1 14377
+ 5 13617
= 15125 8
spec 7621 51 7622
refl 15124
law 15128
subst 15126 14377 2761 15127 15129
+ 7301 1
= 15131 5266
spec 22 17 14599
spec 15132 51 15133
subst 15118 15124 15119 15130 15134
subst 15118 15119 15111 15123 15135
s 42
= 1 15117
+ 42 0
s 15139
+ 7301 0
s 15141
= 15142 208
add0 42
law 15144
refl 15140
law 15146
subst 15143 15139 42 15145 15147
addS 42 0
law 15149
subst 15118 15140 15137 15148 15150
refl 15116
law 15152
subst 15138 15116 15137 15151 15153
= 15113 208
refl 15112
law 15156
subst 15155 25 42 10880 15157
subst 15115 15137 15116 15154 15158
subst 15115 15116 15111 15136 15159
subst 15114 15112 15111 15160 15157
+ 13589 5
= 15162 1
+ 51 150
= 15164 298
refl 15066
law 15166
subst 15165 25 42 10880 15167
= 14877 14859
spec 12420 17 12421
spec 15169 1 15170
subst 15163 15066 15111 15168 15171
= 15103 13
= 394 1
= 1 13617
= 13617 1
= 13622 208
refl 14434
law 15178
subst 15177 14433 17 14906 15179
addS 17 0
law 15181
subst 15176 14434 183 15180 15182
refl 14377
law 15184
subst 15175 14377 183 15183 15185
subst 15174 14377 2761 15127 15186
refl 184
law 15188
subst 15173 183 2761 15187 15189
subst 15110 15065 15111 15172 15190
subst 15110 15111 15112 15161 15191
subst 15104 25 5 15109 15192
mp 185 15102 15193
intro 15194
mp 9509 1468 15195
intro 15196
gen 15197
mp 122 1468 15198
intro 15199
dne 15200
intro 15201
gen 15202
gen 15203
mp 191 15101 15204
intro 15205
spec 145 1 1468
+ 128 5
= 15208 18
= 3546 128
= 3545 127
imp 15210 15211
+ 710 17
+ 15213 1
= 15214 8
= 15213 5
imp 15215 15216
all 15217
spec 40 128 1468
spec 15218 17 15219
spec 15212 5 15220
+ 3545 17
= 15222 1
+ 1 7301
+ 148 5
= 1 15225
= 15225 1
+ 3610 5
= 15228 1
+ 5 3592
spec 5268 1 5269
spec 32 127 15231
+ 17 3545
= 15233 25
refl 5266
law 15235
subst 15234 128 3592 14674 15236
+ 3610 1
+ 17 143
= 15238 15239
spec 5319 127 5320
spec 15240 1 15241
subst 15229 5266 15230 15237 15242
subst 15229 15230 15224 15232 15243
= 15225 13
refl 174
law 15246
subst 15245 150 7301 7372 15247
subst 15227 15131 15224 15244 15248
subst 15226 174 15224 15249 15247
+ 3592 5
+ 14590 17
= 15252 1
+ 1 150
+ 5 148
= 15255 8
refl 15254
law 15257
subst 15256 150 7301 7372 15258
+ 14590 1
= 15260 3524
spec 22 127 14599
spec 15261 5 15262
subst 15253 15254 15224 15259 15263
= 15222 42
refl 15208
law 15266
subst 15265 128 3592 14674 15267
subst 15223 15251 15224 15264 15268
subst 15223 15224 174 15250 15269
subst 15223 174 18 1468 15270
mp 15209 15221 15271
mp 129 15207 15272
intro 15273
mp 147 1468 15274
intro 15275
gen 15276
mp 177 1468 15277
intro 15278
dne 15279
intro 15280
gen 15281
gen 15282
gen 15283
mp 182 15206 15284
intro 15285
= 13531 161
imp 15287 89
all 15288
imp 15289 89
= 13543 1139
imp 15291 89
all 15292
imp 15293 89
+ 2996 746
+ 1139 15295
= 15296 161
spec 15292 15295 1468
+ 1010 64
+ 2771 15299
= 15300 3013
+ 991 17
= 1 15302
refl 11316
law 15304
subst 15303 11316 142 1468 15305
subst 6449 142 11316 15306 9634
* 15302 5
+ 1010 15308
+ 2771 15309
* 15302 1
= 15310 15311
= 1 3545
refl 128
law 15314
subst 15313 128 17 1468 15315
subst 617 17 128 15316 3753
= 15310 1
+ 2996 4791
+ 1384 15319
+ 64 15320
* 11316 128
* 15302 3545
= 1 15323
= 15323 1
+ 5 710
* 15326 3592
+ 17 991
* 15328 14590
= 15329 1
+ 64 2996
+ 1384 4791
+ 15331 15332
+ 2666 1010
+ 1510 4870
+ 15334 15335
= 15336 1
+ 2996 15332
+ 64 15338
+ 1010 15335
+ 2666 15340
= 15341 5186
+ 1010 3519
+ 1510 13448
= 15343 15344
spec 14701 1384 14702
spec 15345 4791 15346
refl 15339
law 15348
subst 15342 15338 15320 15347 15349
+ 15334 1
= 15351 14696
spec 5509 2996 5510
spec 15352 15332 15353
subst 15337 15339 15321 15350 15354
* 5 3592
* 710 3592
+ 15356 15357
* 17 14590
* 991 14590
+ 15359 15360
= 15361 1
+ 15331 15357
+ 15334 15360
= 15364 15351
= 15360 1
+ 713 1139
+ 1164 2771
= 15368 1
+ 1384 1139
+ 1510 2771
= 15371 3519
refl 15370
law 15373
subst 15372 1139 4791 7218 15374
+ 1 2771
= 15368 15376
refl 15367
law 15378
subst 15377 713 1384 3557 15379
subst 15369 15370 15332 15375 15380
spec 11591 1 11592
spec 2103 127 15382
subst 15366 15367 15332 15381 15383
refl 15363
law 15385
subst 15365 15357 15332 15384 15386
+ 1 15360
= 15361 15388
= 15359 1
+ 59 2996
+ 69 1010
= 15392 13449
refl 15391
law 15394
subst 15393 59 64 2688 15395
* 127 8
+ 163 330
= 15397 15398
all 15399
spec 74 5 1468
spec 15400 1 15401
spec 72 127 15402
subst 15390 15391 15331 15396 15403
refl 15358
law 15405
subst 15389 15356 15331 15404 15406
subst 15362 15363 15333 15387 15407
* 15328 1
+ 70 1291
= 15409 15410
* 150 1
+ 330 59
= 15412 15413
all 15414
spec 80 5 1468
spec 15415 710 15416
spec 15411 3592 15417
subst 15330 15358 15333 15408 15418
subst 15330 15333 15321 15355 15419
* 15326 128
* 15328 3545
= 15422 15409
refl 15421
law 15424
subst 15423 128 3592 14674 15425
* 1 3545
= 15323 15427
spec 5203 5 5204
refl 15322
law 15430
subst 15428 11316 15326 15429 15431
subst 15325 15421 15327 15426 15432
subst 15325 15327 15321 15420 15433
subst 15324 15322 15321 15434 15431
+ 1384 2996
+ 64 15436
+ 4791 15437
+ 1510 1010
+ 2666 15439
+ 4870 15440
= 15441 1
+ 4791 15436
+ 64 15443
+ 4870 15439
+ 2666 15445
= 15446 5186
= 15445 1
+ 4791 2996
+ 1384 15449
+ 4870 1010
+ 1510 15451
= 15452 3519
+ 4870 1
+ 1 4870
= 15454 15455
spec 15 4791 1468
spec 15456 2996 15457
refl 15450
law 15459
subst 15453 15449 15319 15458 15460
+ 4870 3519
+ 1510 15454
= 15462 15463
+ 8199 8
+ 8199 1
+ 5 15466
= 15465 15467
all 15468
spec 34 4791 1468
spec 15469 1384 15470
spec 15464 2996 15471
subst 15448 15450 15320 15461 15472
refl 15444
law 15474
subst 15447 15443 15320 15473 15475
+ 4870 5186
+ 2666 15454
= 15477 15478
spec 15469 64 15470
spec 15479 15436 15480
subst 15442 15444 15321 15476 15481
* 11316 1
+ 2996 15483
+ 4791 15484
+ 4870 15309
= 15486 15454
= 15309 1
+ 64 1384
+ 2996 15489
+ 2666 1510
+ 1010 15491
= 15492 1
+ 2996 1384
+ 64 15494
+ 1010 1510
+ 2666 15496
= 15497 5186
spec 13450 1384 13451
refl 15495
law 15500
subst 15498 15494 15436 15499 15501
spec 14697 1384 14703
subst 15493 15495 15437 15502 15503
= 15309 13448
= 15308 1
* 15326 1
* 15328 5
= 15508 1
+ 59 713
+ 69 1164
= 15511 1
+ 64 713
+ 2666 1164
= 15514 5186
refl 15513
law 15516
subst 15515 713 1384 3557 15517
= 15511 3561
refl 15510
law 15520
subst 15519 59 64 2688 15521
subst 15512 15513 15489 15518 15522
spec 15411 1 15417
subst 15509 15510 15489 15523 15524
= 15308 64
refl 15483
law 15527
subst 15526 11316 15326 15429 15528
subst 15506 15507 15489 15525 15529
refl 15484
law 15531
subst 15505 15483 15489 15530 15532
subst 15488 15490 15437 15504 15533
refl 15485
law 15535
subst 15487 15484 15437 15534 15536
+ 1 15309
= 15310 15538
+ 1139 15484
refl 15540
law 15541
subst 15539 1139 4791 7218 15542
subst 15318 15485 15438 15537 15543
subst 15318 15438 15321 15482 15544
subst 15318 15321 15322 15435 15545
subst 15312 128 17 15317 15546
subst 15301 11316 142 15307 15547
mp 15297 15298 15548
intro 15549
mp 15294 1468 15550
intro 15551
gen 15552
mp 131 1468 15553
intro 15554
dne 15555
mp 15290 1468 15556
intro 15557
gen 15558
mp 146 1468 15559
intro 15560
dne 15561
intro 15562
intro 15563
gen 15564
gen 15565
gen 15566
gen 15567
mp 173 15286 15568
intro 15569
+ 3472 1
= 15571 148
imp 15572 89
all 15573
imp 15574 89
+ 3482 1
= 15576 3472
imp 15577 89
all 15578
imp 15579 89
+ 3472 8
= 15581 148
spec 15578 8 1468
+ 3482 18
= 15584 3592
+ 15302 1
= 15584 15586
= 15584 1
+ 5 3654
+ 1 15589
+ 11316 128
+ 15302 3545
= 1 15592
= 15592 1
+ 15326 3592
+ 15328 14590
= 15596 1
+ 1 3654
+ 5 15598
spec 32 3654 15231
+ 710 3592
+ 5 15601
+ 991 14590
+ 17 15603
= 15604 25
= 15603 1
+ 1 3472
+ 5 3482
= 15608 8
spec 5203 127 5204
refl 15607
law 15611
subst 15609 3472 3654 15610 15612
spec 5216 1 5217
spec 10848 127 15614
subst 15606 15607 15598 15613 15615
refl 15602
law 15617
subst 15605 15601 15598 15616 15618
+ 15328 1
= 15620 5210
spec 5319 710 5320
spec 15621 3592 15622
subst 15597 15602 15599 15619 15623
subst 15597 15599 15590 15600 15624
+ 15326 128
+ 15328 3545
= 15627 15620
refl 15626
law 15629
subst 15628 128 3592 14674 15630
+ 1 3545
= 15592 15632
refl 15591
law 15634
subst 15633 11316 15326 15429 15635
subst 15594 15626 15595 15631 15636
subst 15594 15595 15590 15625 15637
subst 15593 15591 15590 15638 15635
+ 3654 13
+ 142 991
+ 15641 11257
= 15642 1
+ 1 15326
+ 127 15644
+ 5 15328
+ 142 15646
= 15647 1
+ 127 15326
+ 1 15649
+ 142 15328
+ 5 15651
= 15652 8
+ 142 25
= 15654 15239
spec 14732 5 14733
spec 15655 710 15656
refl 15650
law 15658
subst 15653 15649 15589 15657 15659
spec 3525 15326 14734
subst 15648 15650 15590 15660 15661
+ 710 13
+ 127 15663
+ 991 11257
+ 142 15665
= 15666 143
= 15665 1
+ 1 11316
+ 5 15302
= 15670 8
refl 15669
law 15672
subst 15671 11316 15326 15429 15673
spec 10848 5 15614
subst 15668 15669 15644 15674 15675
refl 15664
law 15677
subst 15667 15663 15644 15676 15678
+ 15641 1
+ 142 5201
= 15680 15681
= 11317 14729
all 15683
spec 23 127 1468
spec 15684 710 15685
spec 15682 13 15686
subst 15643 15664 15645 15679 15687
subst 15643 15645 15590 15662 15688
+ 3654 8
+ 15641 18
= 15691 15680
refl 15690
law 15693
subst 15692 8 13 11280 15694
+ 1 18
= 15584 15696
refl 15581
law 15698
subst 15697 3472 3654 15610 15699
subst 15588 15690 15640 15695 15700
subst 15588 15640 15590 15689 15701
subst 15588 15590 15591 15639 15702
subst 15587 128 17 15317 15703
subst 15585 11316 142 15307 15704
mp 15582 15583 15705
intro 15706
mp 15580 1468 15707
intro 15708
gen 15709
mp 131 1468 15710
intro 15711
dne 15712
mp 15575 1468 15713
intro 15714
gen 15715
mp 146 1468 15716
intro 15717
dne 15718
intro 15719
intro 15720
gen 15721
gen 15722
gen 15723
gen 15724
mp 160 15570 15725
intro 15726
= 3523 17
spec 9494 8 1468
+ 710 18
= 15730 1
= 15730 13
= 1 15213
refl 3545
law 15734
subst 15733 3545 127 1468 15735
subst 3210 127 3545 15736 3212
+ 1 14590
+ 15213 5
= 1 15739
= 15739 1
+ 17 710
+ 15742 5
= 15743 1
+ 5 3535
spec 32 142 15231
+ 17 11316
= 15747 25
spec 3624 1 3625
refl 3524
law 15750
subst 15748 143 3535 15749 15751
+ 15742 1
+ 17 3622
= 15753 15754
spec 5319 142 5320
spec 15755 1 15756
subst 15744 3524 15745 15752 15757
subst 15744 15745 15738 15746 15758
= 15739 13
spec 3624 5 3625
refl 3546
law 15762
subst 15760 3545 14590 15761 15763
subst 15741 15260 15738 15759 15764
subst 15740 3546 15738 15765 15763
+ 142 13
+ 710 11257
= 15768 1
+ 5 15213
= 15770 8
refl 15632
law 15772
subst 15771 3545 14590 15761 15773
spec 10849 1 10850
spec 14731 5 15775
subst 15769 15632 15738 15774 15776
= 15730 3622
refl 3523
law 15779
subst 15778 8 13 11280 15780
subst 15731 15767 15738 15777 15781
subst 15731 15738 3546 15766 15782
subst 15732 3545 127 15737 15783
subst 15731 128 17 15317 15784
mp 15728 15729 15785
intro 15786
mp 9496 1468 15787
intro 15788
gen 15789
mp 131 1468 15790
intro 15791
dne 15792
mp 3822 1468 15793
intro 15794
gen 15795
mp 131 1468 15796
intro 15797
dne 15798
intro 15799
intro 15800
gen 15801
gen 15802
gen 15803
mp 141 15727 15804
intro 15805
= 5414 1
spec 121 0 1468
= 14433 1
subst 15809 5 1 1468 2148
mp 15807 15808 15810
intro 15811
intro 15812
gen 15813
gen 15814
mp 126 15806 15815
intro 15816
= 2662 208
spec 115 51 1468
= 1 6
subst 15820 208 298 5428 15012
subst 5411 298 208 15821 5408
mp 15818 15819 15822
intro 15823
gen 15824
mp 118 15817 15825
intro 15826
spec 110 1 1468
mp 3 15828 2177
intro 15829
gen 15830
mp 113 15827 15831
intro 15832
= 5412 1
spec 105 0 1468
mp 15834 15835 5418
intro 15836
gen 15837
mp 108 15833 15838
intro 15839
* 1 0
= 15841 0
spec 100 0 1468
mul0 1
law 15844
mp 15842 15843 15845
intro 15846
gen 15847
mp 103 15840 15848
intro 15849
spec 95 1 1468
mp 56 15851 13309
intro 15852
gen 15853
mp 98 15850 15854
intro 15855
spec 90 51 1468
mp 53 15857 3998
intro 15858
gen 15859
mp 93 15856 15860
intro 15861
* 69 208
* 17 236
= 15863 15864
imp 84 15865
all 15866
* 59 0
* 5 15841
= 15868 15869
ind 84
* 69 0
= 15872 1
= 5930 70
= 1 5932
refl 15841
law 15876
subst 15875 15841 0 15845 15877
refl 5932
law 15879
subst 15874 0 15841 15878 15880
= 1 5930
subst 15882 5932 0 6038 15880
subst 2195 5932 15869 15881 15883
mul0 59
law 15885
subst 15873 0 15869 15884 15886
mp 15870 15871 15887
* 813 6
= 15889 1
+ 82 69
* 813 5
+ 15892 813
= 15893 1
+ 83 69
* 127 69
+ 15896 813
= 15897 1
+ 59 5
* 17 15899
+ 69 17
* 127 15901
= 15902 330
= 1 14564
mulS 5 1
law 15905
refl 236
law 15907
subst 15904 236 15899 15906 15908
refl 15900
law 15910
subst 15903 15899 236 15909 15911
= 1 15902
* 127 602
+ 15896 330
= 15914 15915
spec 4927 59 4928
spec 15916 5 15917
subst 15913 15900 15895 15918 15911
subst 15898 15900 15864 15912 15919
+ 1 813
= 15893 15921
refl 15891
law 15923
subst 15922 82 83 1468 15924
subst 15894 15895 15864 15920 15925
mulS 69 1
law 15927
subst 15890 15891 15864 15926 15928
intro 15929
gen 15930
mp 15867 15888 15931
gen 15932
gen 15933
mp 87 15862 15934
intro 15935
* 1276 5
= 15937 1
* 1 18
* 5 1276
= 15940 1
+ 2684 64
+ 2996 2666
= 15943 1
+ 70 64
+ 163 2666
= 15946 8952
spec 66 1 1468
spec 65 5 15948
refl 15945
law 15950
subst 15947 64 59 15949 15951
= 15943 5597
spec 65 17 15948
refl 15942
law 15955
subst 15953 2684 70 15954 15956
subst 15944 15945 77 15952 15957
* 5 128
+ 2996 59
= 15959 15960
spec 73 17 5338
spec 15961 5 15962
subst 15941 15942 77 15958 15963
* 1276 1
* 1 1276
= 15965 15966
spec 66 18 1468
spec 15967 1 15968
subst 15938 15939 77 15964 15969
gen 15970
gen 15971
gen 15972
mp 81 15936 15973
intro 15974
* 17 14789
+ 69 235
= 15976 15977
imp 72 15978
all 15979
* 5 5412
+ 59 5932
= 15981 15982
ind 72
* 17 5414
= 15985 1
= 69 1
+ 59 0
+ 69 0
= 15989 602
refl 15988
law 15991
subst 15990 0 5932 15883 15992
= 1 15989
add0 59
law 15995
subst 15994 15988 59 15996 15992
subst 15987 15988 15982 15993 15997
= 15985 70
refl 15981
law 16000
subst 15999 5412 1 5418 16001
subst 15986 59 15982 15998 16002
mp 15983 15984 16003
* 127 14804
= 16005 1
* 17 9
* 127 14802
= 16008 1
+ 68 17
* 127 18
+ 16011 127
= 16012 1
+ 71 17
+ 813 163
+ 16015 127
= 16016 1
+ 70 17
+ 69 16018
+ 163 127
+ 813 16020
= 16021 814
mulS 17 1
law 16023
subst 14482 235 16018 16024 14484
refl 16019
law 16026
subst 16022 16018 235 16025 16027
+ 16015 1
+ 813 8952
= 16029 16030
+ 9254 1
+ 865 8
= 16032 16033
all 16034
spec 23 69 1468
spec 16035 70 16036
spec 16031 17 16037
subst 16017 16019 15977 16028 16038
= 16012 3592
refl 16010
law 16041
subst 16040 68 71 1468 16042
subst 16013 16014 15977 16039 16043
mulS 17 8
law 16045
subst 16009 16010 15977 16044 16046
= 16005 330
refl 15976
law 16049
subst 16048 14789 9 14807 16050
subst 16006 16007 15977 16047 16051
intro 16052
gen 16053
mp 15980 16004 16054
gen 16055
gen 16056
mp 75 15975 16057
intro 16058
= 236 5544
imp 65 16060
all 16061
= 15841 48
ind 65
= 5932 1
subst 14329 48 0 14328 14331
subst 16065 0 48 16066 15845
mp 16063 16064 16067
= 14564 1
= 15901 1
= 1 5156
spec 62 1 1468
spec 61 5 16072
subst 16071 5544 5570 16073 5607
= 15901 42
refl 15899
law 16076
subst 16075 59 64 1468 16077
subst 16070 5570 5544 16074 16078
subst 16069 15899 5544 16079 15906
intro 16080
gen 16081
mp 16062 16068 16082
gen 16083
mp 67 16059 16084
intro 16085
* 6 208
+ 236 208
= 16087 16088
imp 61 16089
all 16090
+ 15841 0
= 11895 16092
ind 61
= 11899 1
+ 5932 0
= 1 16096
add0 15841
law 16098
refl 16092
law 16100
subst 16097 16092 15841 16099 16101
subst 2195 15841 16092 16102 15878
subst 16095 0 16092 16103 11903
mp 16093 16094 16104
* 183 6
= 16106 1
+ 9522 183
= 16108 1
+ 60 6
+ 69 5
+ 16111 183
= 16112 1
+ 60 5
s 16114
+ 16111 17
s 16116
= 16117 1
+ 15899 1
s 16119
+ 15901 5
s 16121
= 16122 1
+ 15899 208
+ 15901 6
= 16125 15036
refl 16124
law 16127
subst 16126 15899 236 15909 16128
= 1 16125
addS 15899 1
law 16131
subst 16130 16124 16120 16132 16128
subst 16123 16124 16088 16129 16133
= 16117 208
+ 16111 1
+ 602 5
= 16136 16137
+ 9192 1
+ 814 5
= 16139 16140
all 16141
spec 29 59 1468
spec 16142 1 16143
spec 16138 5 16144
refl 16115
law 16146
subst 16135 16114 16119 16145 16147
subst 16118 16120 16088 16134 16148
addS 60 5
law 16150
subst 16113 16115 16088 16149 16151
= 16108 15040
subst 16153 58 60 1468 12032
subst 16109 16110 16088 16152 16154
mulS 6 1
law 16156
subst 16107 12030 16088 16155 16157
intro 16158
gen 16159
mp 16091 16105 16160
gen 16161
mp 63 16086 16162
intro 16163
* 51 208
= 16165 208
imp 56 16166
all 16167
* 51 0
= 16169 0
ind 56
mul0 51
law 16172
mp 16170 16171 16173
* 51 6
= 16175 1
+ 55 51
+ 5347 51
= 16178 1
+ 55 0
s 16180
+ 5347 0
s 16182
= 16183 1
subst 13308 55 1 1468 13311
= 16183 208
add0 55
law 16187
refl 16181
law 16189
subst 16186 16180 55 16188 16190
subst 16184 13299 208 16185 16191
addS 55 0
law 16193
subst 16179 16181 208 16192 16194
mulS 51 1
law 16196
subst 16176 16177 208 16195 16197
intro 16198
gen 16199
mp 16168 16174 16200
mp 57 16164 16201
intro 16202
= 3970 1
+ 15841 1
+ 5932 5
= 16206 1
= 16206 13
refl 16205
law 16209
subst 16208 15841 0 15845 16210
subst 16207 2 1 2177 16211
mulS 1 0
law 16213
subst 16204 16205 1 16212 16214
gen 16215
mp 54 16203 16216
intro 16217
* 0 208
= 16219 0
imp 49 16220
all 16221
= 344 0
ind 49
mp 16223 16224 4070
* 0 6
= 16226 1
+ 48 0
+ 9203 0
= 16229 1
add0 48
law 16231
subst 16230 48 0 1468 16232
mulS 0 1
law 16234
subst 16227 16228 0 16233 16235
intro 16236
gen 16237
mp 16222 16225 16238
mp 50 16218 16239
intro 16240
= 128 25
imp 16242 14491
= 143 8
imp 16244 9269
all 16245
spec 40 17 1468
spec 16246 5 16247
spec 16243 1 16248
= 150 1
= 7301 1
spec 14 5 5407
subst 16251 13 8 16252 1468
subst 16250 42 8 16253 10880
mp 36 16249 16254
intro 16255
gen 16256
gen 16257
gen 16258
mp 47 16241 16259
intro 16260
+ 17 208
= 16262 14789
imp 16263 37
imp 38 16264
all 16265
= 5414 5412
imp 16267 119
ind 38
subst 15809 5412 1 5418 1468
subst 881 5414 1 16270 15054
intro 16271
mp 16268 16269 16272
= 15112 9
inj 25 8
law 16275
+ 127 6
= 16277 1
subst 16278 14789 9 14807 1468
= 1 16277
addS 17 1
law 16281
refl 16262
law 16283
subst 16280 16262 15112 16282 16284
subst 15115 16262 9 16279 16285
mp 16274 16276 16286
mp 36 1468 16287
intro 16288
intro 16289
gen 16290
mp 16266 16273 16291
gen 16292
gen 16293
mp 41 16261 16294
intro 16295
+ 127 18
= 16297 1
+ 1276 5
= 16299 1
+ 11257 1
+ 3508 1
+ 17 128
= 16302 16303
spec 5319 17 5320
spec 16304 1 16305
= 16299 13
spec 7621 5 7622
refl 19
law 16309
subst 16307 18 11257 16308 16310
subst 16300 16301 31 16306 16311
= 1 16299
+ 1276 1
+ 127 25
= 16314 16315
spec 3548 5 3549
spec 16316 1 16317
subst 16313 19 20 16318 16310
subst 16298 19 31 16312 16319
gen 16320
gen 16321
gen 16322
mp 35 16296 16323
intro 16324
+ 17 13
+ 150 17
= 1 16327
spec 3548 1 3549
spec 5318 5 16329
refl 26
law 16331
subst 16328 26 16326 16330 16332
= 16297 128
refl 20
law 16335
subst 16334 8 13 11280 16336
subst 16298 16326 26 16333 16337
subst 16300 20 26 16338 16318
gen 16339
gen 16340
gen 16341
mp 30 16325 16342
intro 16343
+ 18 208
+ 17 14789
= 16345 16346
imp 21 16347
all 16348
+ 8 0
+ 5 5412
= 16350 16351
ind 21
+ 18 0
= 16354 1
= 18 25
= 1 5414
refl 5412
law 16358
subst 16357 5412 1 5418 16359
refl 8
law 16361
subst 16356 1 5412 16360 16362
add0 8
law 16364
subst 16355 8 16351 16363 16365
mp 16352 16353 16366
+ 1276 6
= 16368 1
s 19
s 16299
= 16371 1
s 20
s 16297
= 16374 1
+ 17 9
+ 127 14802
= 16377 128
refl 16376
law 16379
subst 16378 9 14789 14810 16380
= 1 16377
addS 17 8
law 16383
subst 16382 16376 16373 16384 16380
subst 16375 16376 16346 16381 16385
= 16371 208
refl 16370
law 16388
subst 16387 19 20 1468 16389
subst 16372 16373 16346 16386 16390
addS 18 1
law 16392
subst 16369 16370 16346 16391 16393
intro 16394
gen 16395
mp 16349 16367 16396
gen 16397
gen 16398
mp 24 16344 16399
intro 16400
+ 208 5
= 14789 16402
imp 14 16403
all 16404
= 5412 2
ind 14
= 1 6027
refl 2
law 16409
subst 16408 2 1 2177 16410
subst 15807 1 2 16411 5418
mp 16406 16407 16412
s 13
+ 6 17
= 1 16415
spec 11 1 1468
spec 10 5 16417
refl 16402
law 16419
subst 16416 16402 16414 16418 16420
= 14802 208
refl 9
law 16423
subst 16422 8 13 1468 16424
subst 14803 16414 16402 16421 16425
subst 15048 9 16402 16426 14807
intro 16427
gen 16428
mp 16405 16413 16429
gen 16430
mp 16 16401 16431
intro 16432
+ 6 208
s 14789
= 16434 16435
imp 10 16436
all 16437
+ 208 0
= 16439 5413
ind 10
+ 6 0
= 16442 1
subst 14990 1 5412 16360 15012
add0 208
law 16445
subst 16443 208 5413 16444 16446
mp 16440 16441 16447
+ 183 6
= 16449 1
s 7
s 15049
= 16452 1
s 9
s 14802
= 16455 208
refl 16454
law 16457
subst 16456 9 14789 14810 16458
= 16452 208
refl 16451
law 16461
subst 16460 7 9 1468 16462
subst 16453 16454 16435 16459 16463
addS 6 1
law 16465
subst 16450 16451 16435 16464 16466
intro 16467
gen 16468
mp 16438 16448 16469
gen 16470
mp 12 16433 16471
intro 16472
+ 0 208
= 16474 208
imp 3 16475
all 16476
= 6031 0
ind 3
mp 16478 16479 6033
+ 0 6
= 16481 1
s 2
s 6027
= 16484 208
refl 16483
law 16486
subst 16485 2 1 1468 16487
addS 0 1
law 16489
subst 16482 16483 208 16488 16490
intro 16491
gen 16492
mp 16477 16480 16493
mp 4 16473 16494"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n0 = (((n1 + n2) * (n1 + n2)) + ((n3 + n4) * (n3 + n4)))) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n5 * n1) + (n6 * n2)) + ((n7 * n3) + (n8 * n4))) = ((((n6 * n1) + (n5 * n2)) + ((n8 * n3) + (n7 * n4))) + (Nat.succ 0))) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n9 * n9) + (Nat.succ 0)) + (n0 * n10)) = (0 + (n0 * n11))) → False)) → False) → False)) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((n0 = (((n1 + n2) * (n1 + n2)) + ((n3 + n4) * (n3 + n4)))) → (((n1 * n2) = 0) → (((n3 * n4) = 0) → (((((n5 * n1) + (n6 * n2)) + ((n7 * n3) + (n8 * n4))) = ((((n6 * n1) + (n5 * n2)) + ((n8 * n3) + (n7 * n4))) + (Nat.succ 0))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((n9 * n9) + (Nat.succ 0)) + (n0 * n10)) = (0 + (n0 * n11))))))))))))))))))) :=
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
