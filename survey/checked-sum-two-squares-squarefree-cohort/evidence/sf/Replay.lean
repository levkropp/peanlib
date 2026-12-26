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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n2
s 27
v n3
= 28 29
= 2 0
= 11 0
imp 31 32
+ 1 3
= 34 2
imp 35 7
all 36
imp 37 7
s 11
+ 39 3
= 40 2
imp 41 7
all 42
imp 43 7
* 2 27
+ 45 3
= 46 5
imp 47 7
imp 44 48
imp 49 7
imp 50 7
all 51
imp 52 7
imp 38 53
imp 54 7
imp 33 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 27 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
+ 28 3
v n6
= 73 74
imp 75 7
all 76
imp 77 7
* 28 29
s 79
= 40 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 11
= 5 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
v n7
* 11 94
s 95
+ 96 3
s 28
* 98 29
s 99
= 97 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 95
= 5 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 93 113
imp 78 114
all 115
all 116
s 29
+ 118 3
s 5
* 120 11
s 121
= 119 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 29
= 27 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 117 136
imp 137 7
imp 138 7
imp 72 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
* 27 27
* 74 11
+ 148 149
* 74 3
+ 13 151
= 150 152
imp 153 7
all 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 159 7
all 160
imp 161 7
s 2
s 163
* 164 11
+ 13 165
* 164 3
+ 163 167
= 166 168
imp 169 7
all 170
imp 171 7
imp 172 7
all 173
imp 174 7
imp 175 7
imp 162 176
imp 176 162
imp 178 7
imp 177 179
imp 180 7
imp 147 181
imp 57 182
imp 30 183
imp 26 184
all 185
all 186
all 187
all 188
* 27 3
= 190 11
imp 191 7
all 192
imp 193 7
+ 148 1
* 29 11
+ 195 196
* 29 3
+ 0 198
= 197 199
imp 200 7
all 201
imp 202 7
imp 203 7
all 204
imp 205 7
imp 206 7
all 207
imp 208 7
* 5 11
+ 195 210
* 5 3
+ 0 212
= 211 213
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
imp 209 223
imp 194 224
all 225
all 226
= 12 29
imp 228 7
all 229
imp 230 7
= 12 27
imp 232 7
all 233
imp 234 7
imp 235 18
imp 231 236
all 237
* 5 29
* 239 11
+ 195 240
* 239 3
+ 0 242
= 241 243
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
imp 250 7
all 251
imp 252 7
imp 209 253
imp 223 254
imp 238 255
all 256
all 257
imp 258 7
imp 227 259
imp 260 7
= 4 27
imp 262 7
all 263
imp 264 7
= 3 27
imp 19 266
imp 231 267
all 268
imp 269 7
imp 265 270
imp 271 7
+ 29 165
= 273 168
imp 274 7
all 275
imp 276 7
imp 277 7
all 278
imp 279 7
imp 280 7
imp 209 281
imp 194 282
imp 272 283
all 284
all 285
* 11 11
* 287 3
= 288 27
imp 289 7
all 290
imp 291 7
imp 292 18
all 293
= 4 11
imp 295 7
all 296
imp 297 7
= 3 11
imp 19 299
imp 235 300
all 301
imp 302 7
imp 298 303
imp 304 7
+ 27 165
= 306 168
imp 307 7
all 308
imp 309 7
imp 310 7
all 311
imp 312 7
imp 313 7
imp 235 314
imp 305 315
all 316
imp 317 209
imp 294 318
all 319
imp 320 7
imp 286 321
imp 322 7
imp 261 323
imp 189 324"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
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
+ 51 1
= 226 5
imp 227 89
all 228
imp 229 89
imp 230 207
all 231
= 226 6
imp 233 89
all 234
imp 235 89
all 236
s 122
= 7 238
imp 239 89
all 240
imp 241 89
* 238 1
+ 243 5
= 244 17
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
imp 251 89
all 252
imp 253 89
all 254
all 255
= 7 122
imp 257 89
all 258
imp 259 89
+ 69 1
= 261 122
imp 262 89
imp 260 263
imp 264 89
imp 265 89
all 266
imp 267 89
imp 268 89
all 269
imp 270 89
imp 230 271
all 272
all 273
= 17 0
= 5 0
imp 275 276
= 226 122
imp 278 89
all 279
imp 280 89
= 7 137
imp 282 89
all 283
imp 284 89
* 122 17
+ 286 1
= 287 137
imp 288 89
imp 285 289
imp 290 89
imp 291 89
all 292
imp 293 89
imp 281 294
imp 295 89
imp 277 296
imp 297 89
imp 265 298
all 299
all 300
all 301
all 302
imp 276 201
= 226 17
imp 305 89
all 306
imp 307 89
imp 308 268
imp 309 89
imp 304 310
imp 311 89
imp 312 89
all 313
imp 314 89
all 315
all 316
s 51
+ 318 1
* 51 5
s 320
= 319 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 51
= 17 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
= 179 0
imp 335 89
all 336
imp 337 89
* 178 122
s 339
= 7 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 5
= 137 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
v n5
* 5 354
s 355
+ 356 1
s 178
* 358 122
s 359
= 357 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 355
= 137 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
imp 353 373
imp 338 374
all 375
all 376
imp 334 89
imp 377 378
imp 379 89
imp 380 89
imp 334 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
= 226 69
imp 391 89
all 392
imp 393 89
imp 230 394
imp 308 395
all 396
all 397
* 122 1
= 399 17
imp 400 89
all 401
imp 402 89
= 399 69
imp 404 89
all 405
imp 406 89
imp 403 407
all 408
all 409
all 410
imp 183 118
all 412
all 413
= 25 69
imp 415 89
all 416
imp 417 89
imp 230 418
all 419
all 420
= 8 122
imp 422 89
all 423
imp 424 89
= 59 17
imp 426 89
all 427
imp 428 89
imp 425 429
imp 230 430
all 431
imp 131 89
imp 432 433
imp 434 89
imp 435 89
imp 230 436
imp 437 89
imp 438 89
all 439
imp 440 89
all 441
all 442
* 340 1
+ 444 5
= 445 137
imp 446 89
all 447
imp 448 89
imp 449 89
imp 344 450
imp 451 89
imp 452 353
all 453
all 454
all 455
all 456
imp 353 89
all 458
imp 459 89
all 460
all 461
all 462
* 5 5
* 5 464
s 465
= 58 466
imp 467 89
all 468
imp 469 89
imp 230 470
all 471
* 286 59
* 158 70
= 473 474
all 475
all 476
all 477
all 478
= 226 137
imp 480 89
all 481
imp 482 89
= 8 137
imp 484 89
all 485
imp 486 89
= 59 354
imp 488 89
all 489
imp 490 89
imp 487 491
imp 230 492
all 493
= 25 122
imp 495 89
all 496
imp 497 89
= 7 17
imp 499 89
all 500
imp 501 89
* 178 354
s 503
* 504 5
* 238 354
s 506
* 507 1
s 508
= 505 509
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 502 516
imp 498 517
imp 494 518
imp 483 519
all 520
all 521
all 522
all 523
s 70
* 5 525
+ 526 1
* 17 527
s 528
s 69
* 530 525
= 529 531
all 532
all 533
all 534
= 59 122
imp 536 89
all 537
imp 538 89
imp 214 539
imp 230 540
all 541
* 6 137
s 543
* 544 1
* 238 137
s 546
* 547 17
s 548
= 545 549
imp 550 89
all 551
imp 552 89
imp 260 553
all 554
imp 555 89
all 556
imp 557 89
imp 542 558
imp 308 559
all 560
all 561
s 243
+ 286 5
* 563 564
+ 17 565
* 1 564
+ 567 17
* 568 238
+ 569 5
= 566 570
all 571
all 572
all 573
all 574
= 179 547
imp 576 89
all 577
imp 578 89
* 1 547
+ 580 17
= 354 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 579 586
imp 587 89
* 547 1
= 589 5
imp 590 89
all 591
imp 592 89
+ 354 5
= 594 581
imp 595 89
all 596
imp 597 89
imp 598 89
imp 579 599
imp 600 89
imp 593 601
imp 588 602
all 603
all 604
all 605
all 606
all 607
= 59 137
imp 609 89
all 610
imp 611 89
imp 425 612
imp 230 613
all 614
= 5 581
imp 616 89
all 617
imp 618 89
imp 619 89
imp 579 620
imp 621 89
= 179 354
imp 623 89
all 624
imp 625 89
v n6
* 178 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 122 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 425 660
imp 615 661
imp 281 662
all 663
all 664
all 665
all 666
imp 353 487
all 668
all 669
all 670
all 671
imp 210 502
all 673
all 674
s 137
+ 676 1
s 354
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 122
= 684 354
* 676 1
+ 686 17
= 687 354
imp 688 214
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 179 238
imp 698 89
all 699
imp 700 89
+ 243 17
= 702 137
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 244 137
imp 710 89
all 711
imp 712 89
imp 713 89
imp 242 714
imp 715 89
imp 716 114
imp 709 717
all 718
all 719
all 720
all 721
imp 353 452
all 723
all 724
all 725
all 726
= 7 547
imp 728 89
all 729
imp 730 89
+ 580 5
= 354 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 114
imp 588 740
all 741
all 742
all 743
all 744
all 745
= 138 5
imp 747 89
all 748
imp 749 89
* 178 137
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 122 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 432 773
imp 230 774
all 775
all 776
all 777
all 778
+ 238 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 122
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 179 627
imp 795 89
all 796
imp 797 89
* 178 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 353
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 178 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 179 122
imp 852 89
all 853
imp 854 89
= 354 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
* 5 634
s 873
+ 874 1
= 875 360
imp 876 89
all 877
imp 878 89
+ 365 873
= 137 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 879 885
imp 886 89
imp 353 887
imp 798 888
all 889
all 890
imp 794 89
imp 891 892
imp 893 89
imp 894 89
imp 334 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 900 89
all 901
imp 902 89
s 627
= 179 904
imp 905 89
all 906
imp 907 89
imp 908 888
all 909
all 910
* 122 354
s 912
+ 913 1
s 676
* 915 5
s 916
= 914 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 912
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 89
imp 911 931
imp 932 89
imp 933 89
imp 334 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 903 942
all 943
all 944
all 945
imp 903 89
all 947
imp 948 89
all 949
all 950
* 354 5
+ 143 952
+ 122 17
* 354 1
+ 954 955
= 953 956
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
+ 137 952
+ 122 955
= 964 965
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 963 972
all 973
all 974
all 975
all 976
+ 122 952
+ 17 955
= 978 979
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
= 964 979
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 986 993
imp 972 994
all 995
all 996
all 997
all 998
* 137 5
+ 122 1000
* 137 1
+ 17 1002
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
+ 17 1000
+ 122 1002
= 1011 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1010 1019
all 1020
all 1021
all 1022
+ 17 69
+ 0 70
= 1024 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
all 1032
imp 972 963
all 1034
all 1035
all 1036
all 1037
= 319 137
imp 1039 89
all 1040
imp 1041 89
= 1 51
imp 1043 89
= 1 137
imp 1044 1045
imp 491 1046
all 1047
imp 1048 89
imp 1042 1049
imp 1050 89
= 178 122
= 318 0
imp 1053 276
= 226 318
imp 1055 89
all 1056
imp 1057 89
= 7 318
imp 1059 89
all 1060
imp 1061 89
* 318 17
+ 1063 1
= 1064 137
imp 1065 89
imp 1062 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1058 1071
imp 1072 89
imp 1054 1073
imp 1074 89
* 17 17
* 627 5
+ 1076 1077
* 627 1
+ 354 1079
= 1078 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
s 318
s 1091
* 1092 5
+ 354 1093
* 1092 1
+ 1091 1095
= 1094 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1090 1104
imp 1104 1090
imp 1106 89
imp 1105 1107
imp 1108 89
imp 903 1109
imp 1075 1110
imp 1052 1111
imp 1051 1112
all 1113
all 1114
all 1115
all 1116
= 319 5
imp 1118 89
all 1119
imp 1120 89
= 1 5
imp 1044 1122
imp 429 1123
all 1124
imp 1125 89
imp 1121 1126
imp 1127 89
+ 1076 51
+ 1129 158
+ 0 399
= 1130 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
+ 17 1093
= 1142 1096
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1141 1150
imp 1150 1141
imp 1152 89
imp 1151 1153
imp 1154 89
imp 1128 1155
imp 1117 1156
all 1157
= 70 5
imp 1159 89
all 1160
imp 1161 89
+ 1129 1000
+ 0 1002
= 1163 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1141 1174
imp 1162 1175
all 1176
all 1177
imp 429 1043
imp 539 1179
all 1180
* 137 122
* 1182 5
+ 1129 1183
* 1182 1
+ 0 1185
= 1184 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1141 1196
imp 1174 1197
imp 1181 1198
all 1199
all 1200
imp 1201 89
imp 1178 1202
imp 1203 89
= 319 17
imp 1205 89
all 1206
imp 1207 89
= 1 17
imp 1044 1209
imp 539 1210
all 1211
imp 1212 89
imp 1208 1213
imp 1214 89
+ 122 1093
= 1216 1096
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1141 1224
imp 1162 1225
imp 1215 1226
imp 1204 1227
imp 1117 1228
all 1229
all 1230
imp 1128 89
imp 1122 89
imp 1233 89
imp 1044 1234
imp 1235 89
imp 1236 89
imp 429 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1232 1242
imp 1121 1243
all 1244
= 48 5
imp 1246 89
all 1247
imp 1248 89
imp 1249 201
all 1250
imp 276 89
imp 202 1252
imp 1162 1253
all 1254
all 1255
imp 202 118
imp 1162 1257
all 1258
all 1259
imp 502 89
imp 1121 1261
imp 1262 89
imp 1263 89
imp 429 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1232 1269
imp 1121 1270
all 1271
= 399 5
imp 1273 89
all 1274
imp 1275 89
imp 1162 1276
imp 403 1277
all 1278
all 1279
all 1280
* 0 0
+ 1282 1
= 1283 0
imp 1284 89
all 1285
imp 1286 89
* 51 51
= 226 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 196 89
imp 1296 214
all 1297
all 1298
s 464
+ 1300 1
* 6 6
= 1301 1302
imp 1303 89
all 1304
imp 1305 89
all 1306
+ 464 1
= 1308 464
imp 1309 89
all 1310
imp 1311 89
imp 1306 89
imp 1312 1313
imp 1314 89
all 1315
= 1308 17
imp 1317 89
all 1318
imp 1319 89
= 179 1302
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1320 1325
imp 1326 89
= 1308 238
imp 1328 89
all 1329
imp 1330 89
s 238
+ 1332 1
= 1333 1302
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1331 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1327 1343
all 1344
all 1345
imp 1327 89
all 1347
imp 1348 89
all 1349
= 5 51
imp 1351 89
imp 197 1232
imp 1352 1353
imp 1162 1354
all 1355
all 1356
imp 196 1232
imp 1208 1358
imp 1162 1359
all 1360
all 1361
= 677 122
imp 1363 89
all 1364
imp 1365 89
s 156
+ 1367 1
= 1368 158
imp 1369 89
all 1370
imp 1371 89
imp 118 1372
imp 308 1373
imp 1366 1374
all 1375
all 1376
all 1377
all 1378
= 7 464
imp 1380 89
all 1381
imp 1382 89
imp 1121 1383
all 1384
imp 1327 502
imp 1208 1386
all 1387
all 1388
all 1386
imp 1121 1390
all 1391
+ 1076 1
= 1393 122
imp 1394 89
all 1395
imp 1396 89
= 1308 122
imp 1398 89
all 1399
imp 1400 89
= 780 1302
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1401 1406
imp 1407 89
imp 1408 118
imp 1397 1409
all 1410
all 1411
all 1412
all 1409
imp 429 89
imp 1414 1415
imp 1121 1416
all 1417
imp 1418 89
imp 1121 1419
imp 1420 89
imp 1128 1421
imp 1421 1128
imp 1423 89
imp 1422 1424
imp 1425 89
all 1426
imp 539 89
imp 214 1428
imp 1121 1429
all 1430
imp 1431 1215
imp 1324 1432
imp 1208 1433
all 1434
all 1435
= 319 318
imp 1437 89
all 1438
imp 1439 89
= 59 318
imp 1441 89
all 1442
imp 1443 89
= 1 318
imp 1044 1445
imp 1444 1446
all 1447
imp 1448 89
imp 1440 1449
imp 1450 89
imp 1128 1415
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1044 1456
all 1457
* 464 1
= 1459 137
imp 1460 89
all 1461
imp 1462 89
imp 1463 1043
all 1464
= 1459 17
imp 1466 89
all 1467
imp 1468 89
imp 1469 1043
all 1470
imp 426 1471
imp 1465 1472
all 1473
all 1474
all 1475
imp 612 1150
imp 1128 1477
all 1478
imp 429 1150
imp 1128 1480
all 1481
imp 426 1482
imp 1479 1483
all 1484
all 1485
all 1486
imp 1471 202
all 1488
imp 426 260
imp 1215 1490
imp 1465 1491
all 1492
all 1493
all 1494
imp 1162 89
imp 1181 1496
imp 1496 1181
imp 1498 89
imp 1497 1499
imp 1500 89
imp 1215 1501
all 1502
all 1503
imp 426 1181
imp 1215 1505
imp 1465 1506
all 1507
all 1508
all 1509
+ 122 320
+ 17 55
= 1511 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
all 1519
all 1520
imp 1482 1141
imp 1471 1522
all 1523
imp 1204 1524
imp 1117 1525
all 1227
all 1527
hyp
= 319 122
imp 1530 89
all 1531
imp 1532 89
= 1 122
imp 1044 1534
imp 612 1535
all 1536
imp 1537 89
imp 1533 1538
imp 1539 89
+ 137 1093
= 1541 1096
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1141 1549
imp 1276 1550
imp 1540 1551
imp 1204 1552
imp 1117 1553
spec 1230 5 1529
spec 1554 1 1555
mp 1117 1556 1529
mp 1204 1557 1529
mp 1215 1558 1529
mp 1162 1559 1529
mp 1141 1560 1529
intro 1561
intro 1562
intro 1563
gen 1564
gen 1565
mp 1528 1529 1566
mp 1117 1529 1529
mp 1204 1568 1529
mp 1524 1567 1569
intro 1570
intro 1571
intro 1572
intro 1573
imp 502 1523
all 1575
all 1576
= 7 6
imp 1578 89
all 1579
imp 1580 89
= 7 178
imp 1582 89
all 1583
imp 1584 89
imp 1585 1523
spec 1576 203 1529
spec 1586 1 1587
spec 102 203 1529
mp 1581 1588 1589
gen 1590
intro 1591
all 1586
imp 1576 1593
all 1594
= 7 0
imp 1596 89
all 1597
imp 1598 89
imp 1599 1523
all 1600
ind 1576
spec 191 1 1529
imp 107 196
imp 338 1604
= 780 17
imp 1606 89
all 1607
imp 1608 89
= 780 5
imp 1610 89
all 1611
imp 1612 89
imp 118 1613
imp 1609 1614
all 1615
spec 135 203 1529
spec 1616 0 1617
spec 1605 1 1618
mp 1599 1619 1529
spec 107 1 1529
mp 107 1620 1621
mp 190 1603 1622
intro 1623
dne 1624
intro 1625
gen 1626
mp 1601 1602 1627
spec 1457 1 1529
mp 1044 1629 1529
+ 1129 952
+ 0 955
= 1631 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 612 1179
all 1643
* 354 122
* 1645 5
+ 1129 1646
* 1645 1
+ 0 1648
= 1647 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1141 1659
imp 1642 1660
imp 1644 1661
mp 1201 1529 1529
intro 1663
intro 1664
mp 1203 1529 1665
intro 1666
dne 1667
spec 1200 5 1668
spec 1662 1 1669
mp 1181 1670 1529
mp 1174 1671 1529
mp 1141 1672 1529
subst 1141 59 17 1529 1673
intro 1674
imp 1174 1224
imp 1224 1174
imp 1677 89
imp 1676 1678
spec 1157 5 1529
mp 1117 1680 1529
mp 1215 1681 1529
mp 1677 1529 1529
intro 1683
intro 1684
mp 1679 1682 1685
intro 1686
dne 1687
= 70 122
imp 1689 89
all 1690
imp 1691 89
spec 1478 5 1529
mp 1215 1693 1529
mp 1692 1694 1529
mp 1224 1688 1695
mp 1174 1675 1696
intro 1697
= 1459 354
imp 1699 89
all 1700
imp 1701 89
imp 1702 1043
all 1703
imp 1689 1644
imp 1540 1705
imp 1704 1706
= 1459 627
imp 1708 89
all 1709
imp 1710 89
imp 1711 1043
all 1712
imp 609 1181
imp 1215 1714
imp 1713 1715
all 1716
spec 1509 17 1529
spec 1717 5 1718
spec 1707 1 1719
mp 1465 1720 1529
mp 1215 1721 1529
mp 426 1722 1529
mp 1181 1698 1723
intro 1724
imp 285 1523
spec 1726 1 1529
imp 1689 285
imp 1540 1728
imp 1704 1729
= 7 354
imp 1731 89
all 1732
imp 1733 89
imp 609 1734
imp 1215 1735
imp 1713 1736
all 1737
spec 1494 17 1529
spec 1738 5 1739
spec 1730 1 1740
mp 1465 1741 1529
mp 1215 1742 1529
mp 426 1743 1529
mp 260 1727 1744
mp 1471 1745 1529
mp 1482 1746 1529
mp 1141 1725 1747
intro 1748
imp 491 1150
imp 1128 1750
all 1751
imp 1689 1482
imp 1752 1753
= 59 627
imp 1755 89
all 1756
imp 1757 89
imp 1758 1150
imp 1128 1759
all 1760
imp 609 1482
imp 1761 1762
all 1763
spec 1486 17 1529
spec 1764 5 1765
spec 1754 1 1766
mp 1479 1767 1529
mp 426 1768 1529
mp 1482 1749 1769
intro 1770
imp 1689 1471
imp 1704 1772
imp 609 1471
imp 1713 1774
all 1775
spec 1475 17 1529
spec 1776 5 1777
spec 1773 1 1778
mp 1465 1779 1529
mp 426 1780 1529
mp 1471 1771 1781
mp 1642 1529 1782
intro 1783
gen 1784
mp 428 1529 1785
intro 1786
dne 1787
intro 1788
mp 429 1529 1529
intro 1790
intro 1791
mp 1452 1529 1792
intro 1793
dne 1794
mp 429 1789 1795
intro 1796
mp 1128 1529 1529
intro 1798
intro 1799
mp 1452 1529 1800
intro 1801
dne 1802
mp 1128 1797 1803
intro 1804
mp 1453 1805 1529
mp 1174 1529 1806
intro 1807
gen 1808
mp 1455 1630 1809
intro 1810
dne 1811
mp 1141 1529 1812
intro 1813
refl 1
law 1815
subst 1122 1 51 1529 1816
+ 1282 51
+ 1818 320
+ 0 55
= 1819 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
+ 1129 320
= 1828 1820
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
spec 1836 0 1529
= 1819 1512
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
spec 1520 1818 1529
spec 1844 0 1845
mp 1827 1837 1846
intro 1847
subst 1141 51 1 1817 1848
mp 1141 1529 1849
intro 1850
mp 1044 1814 1851
intro 1852
dne 1853
intro 1854
intro 1855
intro 1856
imp 131 196
imp 855 1858
spec 1616 5 1617
spec 1859 17 1860
mp 502 1861 1529
= 780 6
imp 1863 89
all 1864
imp 1865 89
imp 1866 131
spec 413 5 1529
spec 1867 17 1868
mp 701 1869 1529
mp 498 1862 1870
mp 260 1727 1871
intro 1872
gen 1873
mp 1576 1857 1874
intro 1875
gen 1876
intro 1877
gen 1878
mp 1595 1628 1879
mp 1577 1592 1880
intro 1881
intro 1882
mp 1526 1574 1883
intro 1884
+ 17 320
+ 5 55
= 1886 1887
imp 1888 89
all 1889
imp 1890 89
spec 1517 1 1529
+ 1 320
= 1887 1893
spec 1889 5 1529
= 1886 1
* 51 17
+ 5 1897
= 1 1898
= 1898 8
spec 56 5 1529
refl 1893
law 1902
subst 1900 320 5 1901 1903
subst 1899 1893 13 1904 1903
= 25 42
spec 15 5 1529
spec 1906 1 1907
= 1886 25
spec 56 1 1529
refl 1887
law 1911
subst 1909 55 1 1910 1912
subst 1896 8 13 1908 1913
subst 1896 13 1893 1905 1914
mp 1894 1895 1915
intro 1916
mp 1891 1892 1917
intro 1918
gen 1919
gen 1920
mp 1521 1885 1921
intro 1922
imp 1276 89
imp 1644 1924
imp 1924 1644
imp 1926 89
imp 1925 1927
imp 1928 89
imp 1540 1929
spec 1503 5 1529
spec 1930 1 1931
mp 1215 1932 1529
mp 1498 1529 1529
intro 1934
intro 1935
mp 1500 1933 1936
intro 1937
dne 1938
= 17 51
= 51 17
= 51 1
imp 1942 89
imp 1121 1943
spec 199 51 1529
spec 1944 17 1945
mp 1533 1529 1529
intro 1947
intro 1948
mp 1539 1529 1949
intro 1950
dne 1951
mp 1533 1946 1952
refl 17
law 1954
subst 1534 17 51 1529 1955
mp 1941 1953 1956
intro 1957
* 122 122
* 1959 1
= 1960 137
imp 1961 89
all 1962
imp 1963 89
spec 1703 17 1529
* 1076 1
= 1966 122
spec 1962 1 1529
* 1959 5
= 1969 1
* 17 70
* 122 158
= 1972 1
= 399 286
= 1 158
refl 70
law 1976
subst 1975 70 5 1529 1977
refl 69
law 1979
subst 1974 5 70 1978 1980
subst 1973 69 122 1529 1981
* 1 1076
= 1 1972
* 1 17
* 17 1985
* 5 122
* 122 1987
= 1988 1
* 1985 17
* 1987 1
* 5 399
= 1991 1992
spec 86 1 1529
spec 85 17 1994
spec 1993 17 1995
* 70 17
* 158 122
* 1 122
= 1998 1999
= 399 1999
spec 66 17 1529
spec 2001 1 2002
refl 1997
law 2004
subst 2000 70 1985 2003 2005
= 1 1998
* 158 1
* 122 59
= 2008 2009
* 1000 1
* 137 59
= 2011 2012
all 2013
spec 86 17 1529
spec 2014 1 2015
spec 2010 17 2016
subst 2007 1997 1986 2017 2005
subst 1989 1997 1990 2006 2018
subst 1989 1990 1983 1996 2019
= 1972 399
refl 1971
law 2022
subst 2021 70 1985 2003 2023
subst 1973 1986 1983 2020 2024
subst 1984 1971 1983 2025 2023
* 122 399
= 1960 2027
spec 2014 17 2015
spec 2028 1 2029
subst 1970 1971 1986 2024 2030
subst 1970 1986 1983 2020 2031
subst 1970 1983 1971 2026 2032
subst 1970 1971 122 1982 2033
mp 1967 1968 2034
intro 2035
mp 1964 1965 2036
mp 1940 1958 2037
mp 89 1529 2038
intro 2039
gen 2040
mp 1161 1529 2041
intro 2042
dne 2043
intro 2044
mp 1496 1939 2045
intro 2046
intro 2047
intro 2048
gen 2049
gen 2050
gen 2051
mp 1510 1923 2052
intro 2053
= 51 5
spec 1944 5 1945
mp 1208 1529 1529
intro 2057
intro 2058
mp 1214 1529 2059
intro 2060
dne 2061
mp 1208 2056 2062
refl 5
law 2064
subst 1209 5 51 1529 2065
mp 2055 2063 2066
intro 2067
= 70 17
imp 2069 89
all 2070
imp 2071 89
spec 1180 5 1529
spec 92 5 1529
mp 2072 2073 2074
mp 1162 2075 1529
mp 1351 2068 2076
intro 2077
intro 2078
mp 1497 1529 2079
mp 1537 1529 1529
intro 2081
intro 2082
mp 1539 1529 2083
intro 2084
dne 2085
spec 1536 1 2086
mp 539 2087 1529
mp 1044 2088 1529
subst 539 1 17 2089 1529
mp 403 1529 2090
intro 2091
dne 2092
intro 2093
intro 2094
gen 2095
intro 2096
mp 1498 2080 2097
intro 2098
intro 2099
gen 2100
gen 2101
mp 1504 2054 2102
intro 2103
s 1897
+ 2105 1
= 2106 5
imp 2107 89
all 2108
imp 2109 89
= 2106 158
imp 2111 89
all 2112
imp 2113 89
imp 118 2114
imp 308 2115
imp 1533 2116
= 2106 1000
imp 2118 89
all 2119
imp 2120 89
imp 118 2121
imp 308 2122
imp 1042 2123
all 2124
all 2117
all 2126
spec 1378 51 1529
spec 2127 5 2128
spec 2125 1 2129
spec 2117 1 2130
mp 1208 2131 2062
= 0 1
imp 2133 89
imp 2134 230
imp 107 2135
spec 220 0 1529
spec 2136 1 2137
mp 107 2138 1621
spec 1488 17 1529
mp 1465 2140 1529
= 122 1
= 70 0
subst 1122 1 0 1529 1816
mul0 5
law 2145
subst 2143 0 1 2144 2146
= 1 69
refl 59
law 2149
subst 2148 59 17 1529 2150
subst 2142 59 0 2147 2151
mp 275 2141 2152
intro 2153
refl 0
law 2155
subst 201 0 1 1529 2156
mp 201 2154 2157
intro 2158
mp 2134 2139 2159
mp 230 2132 2160
spec 102 1 1529
mp 102 2161 2162
subst 2110 59 17 1529 2163
subst 285 55 1 1910 2164
intro 2165
intro 2166
intro 2167
gen 2168
gen 2169
gen 2170
mp 1495 2104 2171
intro 2172
= 0 51
= 226 51
imp 2175 89
all 2176
imp 2177 89
imp 230 2134
spec 199 0 1529
spec 2179 51 2180
+ 51 0
= 2182 51
spec 2176 0 1529
add0 51
law 2185
mp 2183 2184 2186
intro 2187
mp 2178 2181 2188
* 1282 1
= 2190 5
imp 2191 89
all 2192
imp 2193 89
spec 1470 0 1529
* 1282 0
= 2196 0
= 2190 0
imp 2198 89
spec 2199 0 1529
= 2196 1
mul0 0
law 2202
* 1 0
= 2196 2204
refl 2196
law 2206
subst 2205 1282 0 2203 2207
subst 2201 1282 0 2203 2208
mp 2197 2200 2209
intro 2210
subst 2194 0 1 2144 2211
mp 2194 2195 2212
mp 2174 2189 2213
intro 2214
intro 2215
gen 2216
mp 1489 2173 2217
intro 2218
spec 1751 1 1529
mp 1128 2220 1529
= 70 137
imp 2222 89
all 2223
imp 2224 89
imp 1276 1162
imp 1692 2226
spec 1280 1 1529
spec 1279 5 2228
spec 2227 122 2229
mp 429 2230 1529
* 5 17
= 2232 122
spec 2223 17 1529
* 17 122
= 2235 1
= 1 286
spec 2001 5 2002
subst 2237 69 2232 2238 1980
subst 2236 69 122 1529 2239
mp 2233 2234 2240
intro 2241
mp 2225 2231 2242
mp 612 2221 2243
intro 2244
intro 2245
gen 2246
intro 2247
intro 2248
gen 2249
gen 2250
gen 2251
mp 1487 2219 2252
intro 2253
spec 1703 1 1529
imp 1967 89
all 2256
imp 2257 89
= 1966 5
imp 2259 89
all 2260
imp 2261 89
imp 1276 2262
imp 2258 2263
= 1960 17
imp 2265 89
all 2266
imp 2267 89
= 1960 5
imp 2269 89
all 2270
imp 2271 89
imp 1162 2272
imp 2268 2273
all 2274
* 1 1
spec 1280 2276 1529
spec 2275 5 2277
spec 2264 122 2278
mp 1469 2279 1529
mp 2225 2280 2242
mp 1463 2255 2281
intro 2282
gen 2283
intro 2284
intro 2285
gen 2286
gen 2287
gen 2288
mp 1476 2254 2289
intro 2290
imp 502 1457
all 2292
all 2293
imp 1585 1457
spec 2293 203 1529
spec 2295 1 2296
mp 1581 2297 1589
gen 2298
intro 2299
all 2295
imp 2293 2301
all 2302
imp 1599 1457
all 2304
ind 2293
mp 2305 2306 1627
spec 1271 1 1529
imp 1943 1121
imp 230 2309
spec 220 51 1529
spec 2310 1 2311
mp 201 1529 2157
intro 2313
mp 2134 2139 2314
mp 230 2312 2315
refl 51
law 2317
subst 1043 51 1 1529 2318
mp 1043 1529 2319
intro 2320
mp 1943 2316 2321
mp 1121 2308 2322
mp 1232 2323 1529
imp 1128 1428
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 260 1457
spec 2330 1 1529
mp 502 2331 1529
spec 1944 1 1945
mp 1121 2333 1529
mp 1942 2334 1817
intro 2335
mp 1044 2332 2336
imp 612 89
imp 1128 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
spec 2341 1 1529
spec 2227 17 2229
mp 429 2345 1529
mp 1692 2346 1529
mp 539 1798 2347
intro 2348
mp 2326 2344 2349
intro 2350
intro 2351
mp 429 2352 1795
intro 2353
mp 1128 2354 1803
intro 2355
mp 1453 2356 1529
mp 2343 1529 2357
intro 2358
gen 2359
mp 1455 2337 2360
intro 2361
dne 2362
intro 2363
mp 502 1529 1529
intro 2365
intro 2366
mp 1262 1529 2367
intro 2368
dne 2369
mp 502 2364 2370
intro 2371
mp 1121 1529 1529
intro 2373
intro 2374
mp 1262 1529 2375
intro 2376
dne 2377
mp 1121 2372 2378
intro 2379
mp 1263 1529 1529
intro 2381
intro 2382
mp 1265 1529 2383
intro 2384
dne 2385
mp 1263 2380 2386
intro 2387
mp 1265 1529 1792
intro 2389
dne 2390
mp 429 2388 2391
intro 2392
mp 1266 2393 1529
mp 2329 1529 2394
intro 2395
gen 2396
mp 1268 2324 2397
intro 2398
dne 2399
mp 1456 1529 2400
intro 2401
imp 92 89
imp 1128 2403
imp 2404 89
spec 1454 1 1529
spec 92 1 1529
mp 92 1798 2407
intro 2408
mp 2405 2406 2409
intro 2410
mp 1456 1529 2411
intro 2412
mp 1232 2402 2413
intro 2414
dne 2415
mp 1456 1529 2416
intro 2417
* 318 1
= 2419 5
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 1451 2424
imp 2425 89
spec 1454 318 1529
mp 1451 1529 1529
spec 97 318 1529
subst 2423 0 1 2144 2429
mp 2423 2428 2430
intro 2431
mp 2426 2427 2432
intro 2433
mp 1456 1529 2434
intro 2435
mp 202 2418 2436
intro 2437
dne 2438
intro 2439
intro 2440
imp 285 1457
spec 2442 1 1529
mp 260 2443 1871
intro 2444
gen 2445
mp 2293 2441 2446
intro 2447
gen 2448
intro 2449
gen 2450
mp 2303 2307 2451
mp 2294 2300 2452
mp 1458 2291 2453
intro 2454
= 8 51
imp 2456 89
all 2457
imp 2458 89
imp 1444 89
imp 2459 2460
imp 1121 2461
all 2462
+ 1091 1
* 318 318
= 2464 2465
imp 2466 89
all 2467
imp 2468 89
= 2464 1302
imp 2470 89
all 2471
imp 2472 89
imp 214 2460
imp 1121 2474
all 2475
imp 2476 1451
imp 2473 2477
imp 1440 2478
spec 1435 318 1529
spec 2479 51 2480
+ 318 0
= 2482 318
spec 1438 0 1529
= 2482 1
+ 51 51
= 1 2486
= 2486 1
s 2182
= 2489 203
refl 2489
law 2491
subst 2490 2182 51 2186 2492
addS 51 0
law 2494
subst 2488 2489 318 2493 2495
refl 2486
law 2497
subst 2487 2486 318 2496 2498
refl 318
law 2500
subst 1445 318 2486 2499 2501
+ 2486 0
add0 2486
law 2504
+ 1 0
= 2482 2506
refl 2482
law 2508
subst 2507 318 2486 2499 2509
subst 2485 2503 2486 2505 2510
subst 2485 2486 318 2502 2511
mp 2483 2484 2512
intro 2513
mp 1440 2481 2514
+ 1091 51
= 2516 2465
spec 2467 51 1529
= 2516 1
+ 51 2486
+ 51 2520
= 1 2465
= 2465 1
* 2486 2486
= 2524 1
+ 2486 2486
+ 2486 1
+ 51 226
= 2527 2528
+ 51 5
+ 2530 1
+ 51 8
= 2531 2532
all 2533
spec 23 51 1529
spec 2534 51 2535
spec 2529 2486 2536
* 51 2486
+ 2538 2538
= 2539 1
+ 2486 2538
= 2541 2527
= 2538 1
+ 1288 1288
= 2544 1
+ 51 1288
= 2546 226
spec 56 51 1529
refl 2546
law 2549
subst 2547 1288 51 2548 2550
+ 1 1288
= 2544 2552
refl 2544
law 2554
subst 2553 1288 51 2548 2555
subst 2545 2546 2486 2551 2556
* 51 226
+ 1288 55
= 2558 2559
* 51 8
+ 320 55
= 2561 2562
all 2563
spec 74 51 1529
spec 2564 51 2565
spec 2560 51 2566
subst 2543 2544 2486 2557 2567
refl 2541
law 2569
subst 2542 2538 2486 2568 2570
+ 1 2538
= 2539 2572
refl 2539
law 2574
subst 2573 2538 2486 2568 2575
subst 2540 2541 2526 2571 2576
* 2486 1
+ 55 55
= 2578 2579
* 2530 1
+ 55 59
= 2581 2582
all 2583
spec 80 51 1529
spec 2584 51 2585
spec 2580 2486 2586
subst 2525 2539 2526 2577 2587
subst 2525 2526 2521 2537 2588
* 2486 318
= 2590 2578
refl 2590
law 2592
subst 2591 318 2486 2499 2593
* 1 318
= 2465 2595
refl 2465
law 2597
subst 2596 318 2486 2499 2598
subst 2523 2590 2524 2594 2599
subst 2523 2524 2521 2589 2600
subst 2522 2465 2521 2601 2598
+ 2520 51
= 2603 1
+ 2486 51
+ 51 2605
= 2606 226
spec 2529 51 2536
refl 2606
law 2609
subst 2607 2605 2520 2608 2610
+ 2520 1
+ 51 2527
= 2612 2613
spec 2534 2486 2535
spec 2614 51 2615
subst 2604 2606 2521 2611 2616
+ 1 51
= 2516 2618
= 1091 1
s 2486
= 1 2605
= 2605 1
s 2503
= 2624 203
refl 2624
law 2626
subst 2625 2503 2486 2505 2627
addS 2486 0
law 2629
subst 2623 2624 2621 2628 2630
refl 2605
law 2632
subst 2622 2605 2621 2631 2633
= 1091 203
refl 1091
law 2636
subst 2635 318 2486 2499 2637
subst 2620 2621 2605 2634 2638
subst 2620 2605 2520 2608 2639
refl 2516
law 2641
subst 2619 1091 2520 2640 2642
subst 2519 2603 2521 2617 2643
subst 2519 2521 2465 2602 2644
mp 2517 2518 2645
intro 2646
mp 2469 2515 2647
= 319 51
imp 2649 89
all 2650
imp 2651 89
spec 191 51 1529
imp 118 1121
imp 1208 2654
all 2655
spec 135 318 1529
spec 2656 1 2657
spec 2655 51 2658
mp 1121 2659 1529
mp 2459 2660 1529
mp 2652 2653 2661
intro 2662
intro 2663
intro 2664
gen 2665
mp 2463 2648 2666
mp 1451 2455 2667
intro 2668
= 1308 137
imp 2670 89
all 2671
imp 2672 89
= 677 1302
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2673 2678
imp 2679 89
imp 2680 118
all 2681
imp 2682 1428
imp 1121 2683
all 2684
imp 2685 89
imp 1208 2686
imp 2687 89
imp 1215 2688
imp 2688 1215
imp 2690 89
imp 2689 2691
spec 1426 5 1529
mp 2690 1529 1529
intro 2694
intro 2695
mp 2692 2693 2696
intro 2697
dne 2698
imp 425 2338
imp 1121 2700
spec 2701 1 1529
mp 1121 2702 1529
imp 1613 89
imp 2704 425
spec 1298 5 1529
spec 2705 1 2706
imp 2680 89
all 2708
spec 1349 17 1529
= 677 137
imp 2711 89
all 2712
imp 2713 89
spec 191 122 1529
* 238 238
+ 2716 1
= 2717 137
imp 2718 89
all 2719
imp 2720 89
= 677 2716
imp 2722 89
all 2723
imp 2724 89
+ 678 1
* 676 676
= 2726 2727
imp 2728 89
all 2729
imp 2730 89
+ 2727 1
= 2732 5
imp 2733 89
all 2734
imp 2735 89
= 2726 5
imp 2737 89
all 2738
imp 2739 89
imp 2736 2740
imp 2731 2741
+ 904 1
= 2743 17
imp 2744 89
all 2745
imp 2746 89
= 2743 5
imp 2748 89
all 2749
imp 2750 89
imp 118 2751
imp 2747 2752
all 2753
* 178 178
spec 135 238 1529
spec 2754 2755 2756
spec 2742 122 2757
mp 2725 2758 1529
= 2717 464
imp 2760 89
all 2761
imp 2762 89
= 2732 1076
imp 2764 89
all 2765
imp 2766 89
= 1393 5
imp 2768 89
all 2769
imp 2770 89
imp 2771 2736
imp 2767 2772
* 678 678
+ 2774 1
= 2775 17
imp 2776 89
all 2777
imp 2778 89
= 2775 5
imp 2780 89
all 2781
imp 2782 89
imp 118 2783
imp 2779 2784
all 2785
spec 135 2755 1529
spec 2786 2276 2787
spec 2773 122 2788
= 677 17
imp 2790 89
all 2791
imp 2792 89
= 677 5
imp 2794 89
all 2795
imp 2796 89
= 2732 69
imp 2798 89
all 2799
imp 2800 89
imp 2797 2801
imp 2793 2802
= 2726 122
imp 2804 89
all 2805
imp 2806 89
* 678 17
+ 2808 1
= 2809 158
imp 2810 89
all 2811
imp 2812 89
imp 118 2813
imp 2807 2814
all 2815
= 2743 122
imp 2817 89
all 2818
imp 2819 89
* 904 17
+ 2821 1
= 2822 158
imp 2823 89
all 2824
imp 2825 89
imp 118 2826
imp 2820 2827
all 2828
all 2829
spec 167 178 1529
spec 2830 1 2831
spec 2816 178 2832
spec 2803 1 2833
imp 131 2797
imp 1366 2835
= 2726 17
imp 2837 89
all 2838
imp 2839 89
imp 118 2740
imp 2840 2841
all 2842
spec 135 178 1529
spec 2843 5 2844
spec 2836 1 2845
mp 1609 2846 1529
= 1308 354
imp 2848 89
all 2849
imp 2850 89
= 2726 1302
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2851 2856
imp 2857 89
imp 2858 131
spec 2859 1 1529
mp 2680 2860 1529
mp 118 2847 2861
mp 1613 2834 2862
mp 1613 2863 2862
mp 2763 2789 2864
mp 2673 1529 1529
intro 2866
intro 2867
mp 2679 1529 2868
intro 2869
dne 2870
mp 2673 2865 2871
mp 2721 2759 2872
mp 2714 2715 2873
mp 89 1529 2874
intro 2875
gen 2876
mp 2709 2710 2877
intro 2878
dne 2879
intro 2880
mp 1296 2707 2881
mp 214 2703 2882
mp 539 2883 1529
intro 2884
intro 2885
intro 2886
gen 2887
mp 2685 2057 2888
intro 2889
mp 2688 2699 2890
intro 2891
intro 2892
intro 2893
gen 2894
gen 2895
mp 1436 2669 2896
intro 2897
mp 1127 1529 2375
intro 2899
dne 2900
mp 1121 1529 2901
imp 1408 89
all 2903
spec 1349 5 1529
imp 1613 1232
imp 1533 2906
imp 1276 2907
spec 1361 5 1529
spec 2908 17 2909
mp 1692 2910 1529
mp 1208 2911 1529
= 780 178
imp 2913 89
all 2914
imp 2915 89
imp 196 1613
imp 2916 2917
imp 118 2797
imp 2793 2919
all 2920
spec 135 6 1529
spec 2921 203 2922
spec 2918 17 2923
imp 131 1866
spec 185 5 1529
spec 2925 1 2926
imp 2680 131
spec 2928 1 1529
mp 1408 2929 1529
mp 118 2927 2930
mp 183 2924 2931
imp 2680 285
spec 1391 17 1529
mp 1533 2934 1952
spec 2933 1 2935
mp 1408 2936 1529
mp 260 2932 2937
mp 855 2912 2938
mp 1540 2939 1529
mp 89 1529 2940
intro 2941
gen 2942
mp 2904 2905 2943
intro 2944
dne 2945
intro 2946
intro 2947
intro 2948
gen 2949
mp 1418 2902 2950
intro 2951
intro 2952
mp 1422 1529 2953
mp 1121 2308 1529
mp 1232 2955 1529
imp 2858 118
all 2957
imp 2958 2338
imp 1121 2959
spec 2960 1 1529
imp 275 89
spec 1255 1 1529
spec 1254 17 2963
= 64 17
spec 537 5 1529
= 2232 1
= 70 1985
spec 66 5 1529
spec 2968 1 2969
subst 2148 59 64 2970 2150
subst 2967 59 17 1529 2971
mp 2965 2966 2972
intro 2973
mp 539 2964 2974
= 0 17
spec 2179 17 2180
imp 1121 230
imp 1058 2978
imp 118 230
imp 308 2980
all 2981
spec 135 51 1529
spec 2982 318 2983
spec 2979 17 2984
spec 112 51 1529
mp 1058 2985 2986
mp 1533 2987 1529
mp 281 2977 2988
subst 1534 17 0 1529 1955
mp 2976 2989 2990
intro 2991
mp 2962 2975 2992
mp 201 2993 2157
intro 2994
mp 2134 2139 2995
mp 230 2312 2996
= 5 17
= 17 1
imp 2999 89
imp 1613 3000
spec 199 5 1529
spec 3001 17 3002
mp 855 3003 1529
spec 53 5 1529
subst 2069 51 1 1817 3005
subst 2148 59 5 3006 2150
subst 2999 59 17 1529 3007
mp 2998 3004 3008
intro 3009
mp 1043 3010 2319
intro 3011
mp 1943 2997 3012
mp 1121 2961 3013
= 1393 137
imp 3015 89
all 3016
imp 3017 89
+ 1959 1
= 3019 354
imp 3020 89
all 3021
imp 3022 89
imp 3023 2859
= 1393 627
imp 3025 89
all 3026
imp 3027 89
= 1308 627
imp 3029 89
all 3030
imp 3031 89
= 2743 1302
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3032 3037
imp 3038 89
imp 3039 118
imp 3028 3040
all 3041
spec 1412 122 1529
spec 3042 5 3043
spec 3024 1 3044
all 289
imp 3046 89
= 1393 286
imp 3048 89
all 3049
imp 3050 89
= 3019 1182
imp 3052 89
all 3053
imp 3054 89
+ 1182 1
= 3056 5
imp 3057 89
all 3058
imp 3059 89
= 3019 5
imp 3061 89
all 3062
imp 3063 89
imp 3060 3064
imp 3055 3065
* 137 137
+ 3067 1
= 3068 17
imp 3069 89
all 3070
imp 3071 89
= 3068 5
imp 3073 89
all 3074
imp 3075 89
imp 118 3076
imp 3072 3077
all 3078
spec 135 464 1529
spec 3079 69 3080
spec 3066 122 3081
= 25 17
imp 3083 89
all 3084
imp 3085 89
= 123 137
imp 3087 89
all 3088
imp 3089 89
= 3019 1000
imp 3091 89
all 3092
imp 3093 89
imp 131 3094
imp 3090 3095
= 138 354
imp 3097 89
all 3098
imp 3099 89
= 157 952
imp 3101 89
all 3102
imp 3103 89
imp 118 3104
imp 3100 3105
all 3106
+ 354 1
= 3108 122
imp 3109 89
all 3110
imp 3111 89
* 354 17
+ 3113 1
= 3114 158
imp 3115 89
all 3116
imp 3117 89
imp 118 3118
imp 3112 3119
all 3120
all 3121
spec 167 5 1529
spec 3122 17 3123
spec 3107 5 3124
spec 3096 5 3125
imp 127 89
imp 750 89
imp 3128 487
spec 216 17 1529
spec 3129 5 3130
mp 3127 3131 1529
mp 498 3126 3132
spec 102 5 1529
mp 3086 3133 3134
mp 3051 3082 3135
= 69 122
= 286 1
imp 3138 3060
spec 120 69 1529
spec 3139 122 3140
mp 3137 3141 1529
mp 3047 3136 3142
mp 3018 3045 3143
mp 2680 3144 1529
intro 3145
gen 3146
mp 2682 3014 3147
mp 539 3148 2974
mp 89 1529 3149
intro 3150
all 2928
spec 2960 5 1529
mp 1208 3153 1529
= 3019 137
imp 3155 89
all 3156
imp 3157 89
= 3068 354
imp 3159 89
all 3160
imp 3161 89
imp 2858 750
imp 3162 3163
spec 3042 17 3043
spec 3164 1 3165
= 3019 286
imp 3167 89
all 3168
imp 3169 89
= 3068 1182
imp 3171 89
all 3172
imp 3173 89
imp 3060 3076
imp 3174 3175
* 354 354
+ 3177 1
= 3178 17
imp 3179 89
all 3180
imp 3181 89
= 3178 5
imp 3183 89
all 3184
imp 3185 89
imp 118 3186
imp 3182 3187
all 3188
spec 135 1076 1529
spec 3189 69 3190
spec 3176 122 3191
= 123 122
imp 3193 89
all 3194
imp 3195 89
= 138 137
imp 3197 89
all 3198
imp 3199 89
= 3068 1000
imp 3201 89
all 3202
imp 3203 89
imp 750 3204
imp 3200 3205
= 3108 354
imp 3207 89
all 3208
imp 3209 89
= 3114 952
imp 3211 89
all 3212
imp 3213 89
imp 118 3214
imp 3210 3215
all 3216
+ 627 1
= 3218 122
imp 3219 89
all 3220
imp 3221 89
* 627 17
+ 3223 1
= 3224 158
imp 3225 89
all 3226
imp 3227 89
imp 118 3228
imp 3222 3229
all 3230
all 3231
spec 167 17 1529
spec 3232 17 3233
spec 3217 17 3234
spec 3206 5 3235
spec 102 17 1529
mp 3196 3236 3237
mp 127 3238 1529
mp 3170 3192 3239
mp 3047 3240 3142
mp 3158 3166 3241
mp 2680 3242 1529
intro 3243
gen 3244
mp 3152 3154 3245
mp 1692 3246 1529
mp 89 1529 3247
intro 3248
mp 210 3151 3249
intro 3250
dne 3251
mp 89 1529 3252
intro 3253
gen 3254
mp 428 1529 3255
intro 3256
dne 3257
intro 3258
mp 502 3259 2370
intro 3260
mp 1121 3261 2378
intro 3262
mp 1263 3263 2386
intro 3264
mp 429 3265 2391
intro 3266
mp 1266 3267 1529
mp 89 1529 3268
intro 3269
gen 3270
mp 1268 2956 3271
intro 3272
dne 3273
intro 3274
dne 3275
intro 3276
mp 1418 1529 1529
intro 3278
intro 3279
mp 1420 1529 3280
intro 3281
dne 3282
mp 1418 3277 3283
intro 3284
mp 1420 1529 2375
intro 3286
dne 3287
mp 1121 3285 3288
intro 3289
mp 1421 3290 1529
intro 3291
mp 1423 2954 3292
intro 3293
gen 3294
mp 1427 2898 3295
intro 3296
spec 1298 1 1529
spec 1297 5 3298
= 780 122
imp 3300 89
all 3301
imp 3302 89
spec 191 17 1529
+ 1302 1
= 3305 122
imp 3306 89
all 3307
imp 3308 89
= 677 2755
imp 3310 89
all 3311
imp 3312 89
+ 2755 1
= 3314 5
imp 3315 89
all 3316
imp 3317 89
imp 3318 2797
imp 3313 3319
* 203 203
spec 2843 3321 2844
spec 3320 17 3322
mp 1405 1529 1529
intro 3324
intro 3325
mp 1407 1529 3326
intro 3327
dne 3328
mp 1405 3323 3329
= 3305 1076
imp 3331 89
all 3332
imp 3333 89
= 3314 1959
imp 3335 89
all 3336
imp 3337 89
imp 3064 3318
imp 3338 3339
= 2717 17
imp 3341 89
all 3342
imp 3343 89
= 2717 5
imp 3345 89
all 3346
imp 3347 89
imp 118 3348
imp 3344 3349
all 3350
spec 135 3321 1529
spec 3351 464 3352
spec 3340 17 3353
= 3314 158
imp 3355 89
all 3356
imp 3357 89
imp 196 3358
imp 855 3359
= 780 137
imp 3361 89
all 3362
imp 3363 89
* 238 17
+ 3365 1
= 3366 1000
imp 3367 89
all 3368
imp 3369 89
imp 118 3370
imp 3364 3371
all 3372
* 676 17
+ 3374 1
= 3375 158
imp 3376 89
all 3377
imp 3378 89
imp 118 3379
imp 1366 3380
all 3381
all 3382
spec 167 203 1529
spec 3383 5 3384
spec 3373 203 3385
spec 3360 5 3386
mp 502 3387 1529
mp 502 3388 1529
mp 3334 3354 3389
mp 1397 3390 1529
mp 3309 3330 3391
mp 3303 3304 3392
intro 3393
mp 1261 3299 3394
intro 3395
intro 3396
gen 3397
gen 3398
gen 3399
mp 1413 3297 3400
intro 3401
imp 1408 260
imp 1533 3403
spec 1388 5 1529
spec 3404 1 3405
mp 1208 3406 1529
mp 1327 3407 1529
intro 3408
gen 3409
intro 3410
gen 3411
mp 1392 3402 3412
intro 3413
imp 433 260
spec 674 5 1529
spec 3415 1 3416
= 179 17
imp 3418 89
all 3419
imp 3420 89
spec 191 5 1529
= 1393 17
imp 3423 89
all 3424
imp 3425 89
= 179 1076
imp 3427 89
all 3428
imp 3429 89
= 780 1959
imp 3431 89
all 3432
imp 3433 89
imp 3064 1613
imp 3434 3435
spec 2921 464 2922
spec 3436 5 3437
spec 1384 5 1529
mp 1208 3439 1529
mp 3430 3438 3440
= 1393 464
imp 3442 89
all 3443
imp 3444 89
= 3019 1076
imp 3446 89
all 3447
imp 3448 89
imp 2771 3064
imp 3449 3450
spec 3079 2276 3080
spec 3451 5 3452
= 3019 69
imp 3454 89
all 3455
imp 3456 89
imp 131 3457
imp 127 3458
spec 3122 1 3123
spec 165 5 3460
spec 3459 1 3461
mp 118 3462 1529
mp 118 3463 1529
mp 3445 3453 3464
mp 1320 1529 1529
intro 3466
intro 3467
mp 1326 1529 3468
intro 3469
dne 3470
mp 1320 3465 3471
mp 3426 3441 3472
mp 3421 3422 3473
intro 3474
mp 210 3417 3475
intro 3476
intro 3477
gen 3478
gen 3479
mp 1389 3414 3480
intro 3481
+ 321 1
= 3483 464
imp 3484 89
all 3485
imp 3486 89
= 7 321
imp 3488 89
all 3489
imp 3490 89
= 179 2105
imp 3492 89
all 3493
imp 3494 89
imp 2110 196
imp 3495 3496
s 55
spec 1616 3498 1617
spec 3497 2276 3499
= 203 3498
= 6 1
imp 3502 196
spec 120 203 1529
spec 3503 3498 3504
= 1 321
= 321 1
spec 15 1 1529
spec 14 51 3508
+ 5 51
= 1 3510
= 3510 1
s 2506
+ 5 0
s 3514
= 3515 203
add0 1
law 3517
refl 3513
law 3519
subst 3516 2506 1 3518 3520
addS 1 0
law 3522
subst 3512 3513 203 3521 3523
refl 2618
law 3525
subst 3511 2618 203 3524 3526
= 321 203
refl 3498
law 3529
subst 3528 55 1 1910 3530
subst 3507 203 2618 3527 3531
subst 3507 2618 226 3509 3532
subst 3506 3498 226 3533 3530
subst 3502 2618 226 3509 3527
subst 3502 226 3498 3534 3535
mp 3501 3505 3536
mp 3491 3500 3537
= 2106 1076
imp 3539 89
all 3540
imp 3541 89
imp 2771 2110
imp 3542 3543
* 51 122
s 3545
+ 3546 1
= 3547 17
imp 3548 89
all 3549
imp 3550 89
= 3547 5
imp 3552 89
all 3553
imp 3554 89
imp 118 3555
imp 3551 3556
all 3557
spec 135 3498 1529
spec 3558 2276 3559
spec 3544 2276 3560
= 2106 69
imp 3562 89
all 3563
imp 3564 89
imp 118 3565
imp 308 3566
imp 1208 3567
spec 2127 1 2128
spec 2126 1 3569
spec 3568 1 3570
mp 1121 3571 1529
spec 2979 1 2984
mp 1058 3573 2986
mp 1121 3574 1529
mp 230 3572 3575
mp 102 3576 2162
mp 3487 3561 3577
= 2276 2276
= 464 1
imp 3580 2771
spec 120 2276 1529
spec 3581 2276 3582
refl 2276
law 3584
mp 3579 3583 3585
mp 1312 3578 3586
mp 3487 3538 3587
intro 3588
gen 3589
mp 1385 3482 3590
intro 3591
= 1368 3374
imp 3593 89
all 3594
imp 3595 89
s 1645
+ 3597 1
* 678 122
= 3598 3599
imp 3600 89
all 3601
imp 3602 89
+ 3599 1
= 3604 5
imp 3605 89
all 3606
imp 3607 89
= 3598 5
imp 3609 89
all 3610
imp 3611 89
imp 3608 3612
imp 3603 3613
* 627 137
s 3615
+ 3616 1
= 3617 17
imp 3618 89
all 3619
imp 3620 89
= 3617 5
imp 3622 89
all 3623
imp 3624 89
imp 118 3625
imp 3621 3626
all 3627
* 238 5
s 158
spec 135 3630 1529
spec 3628 3629 3631
spec 3614 70 3632
+ 156 51
+ 3634 1
= 3635 3374
imp 3636 89
all 3637
imp 3638 89
= 1368 3634
imp 3640 89
all 3641
imp 3642 89
+ 1645 51
= 3598 3644
imp 3645 89
all 3646
imp 3647 89
+ 3644 1
= 3649 5
imp 3650 89
all 3651
imp 3652 89
imp 3653 3612
imp 3648 3654
+ 158 51
spec 3628 3656 3631
spec 3655 3629 3657
= 3630 3656
= 1367 1
imp 3660 3612
spec 120 3630 1529
spec 3661 3656 3662
+ 51 1987
= 1 3634
= 3634 1
+ 1987 51
* 17 137
+ 3668 1
+ 1 3668
= 3669 3670
spec 15 1987 1529
spec 3671 51 3672
= 3634 2618
* 1 137
= 1002 3675
spec 66 122 1529
spec 3676 5 3677
refl 3656
law 3679
subst 3674 158 1987 3678 3680
subst 3666 3667 3664 3673 3681
subst 3665 3656 3664 3682 3680
s 1987
+ 3668 51
= 1 3685
= 3685 1
+ 1987 0
s 3688
+ 3668 0
s 3690
= 3691 203
add0 1987
law 3693
refl 3689
law 3695
subst 3692 3688 1987 3694 3696
addS 1987 0
law 3698
subst 3687 3689 3684 3697 3699
refl 3667
law 3701
subst 3686 3667 3684 3700 3702
= 1367 203
refl 3630
law 3705
subst 3704 158 1987 3678 3706
subst 3660 3684 3667 3703 3707
subst 3660 3667 3664 3673 3708
subst 3660 3664 3656 3683 3709
mp 3659 3663 3710
mp 3643 3658 3711
+ 156 17
+ 3713 1
= 3714 3374
imp 3715 89
all 3716
imp 3717 89
= 3635 3713
imp 3719 89
all 3720
imp 3721 89
+ 1645 122
= 3649 3723
imp 3724 89
all 3725
imp 3726 89
+ 3723 1
= 3728 5
imp 3729 89
all 3730
imp 3731 89
imp 3732 3653
imp 3727 3733
+ 3615 51
+ 3735 1
= 3736 17
imp 3737 89
all 3738
imp 3739 89
= 3736 5
imp 3741 89
all 3742
imp 3743 89
imp 118 3744
imp 3740 3745
all 3746
+ 158 5
spec 135 3656 1529
spec 3747 3748 3749
spec 3734 3629 3750
= 157 156
imp 3752 89
all 3753
imp 3754 89
+ 1645 1
= 3756 1645
imp 3757 89
all 3758
imp 3759 89
+ 1645 5
= 3649 3761
imp 3762 89
all 3763
imp 3764 89
imp 230 3765
imp 3760 3766
+ 3615 1
= 3768 3615
imp 3769 89
all 3770
imp 3771 89
+ 3615 17
+ 3773 1
+ 3615 5
= 3774 3775
imp 3776 89
all 3777
imp 3778 89
imp 118 3779
imp 3772 3780
all 3781
* 634 354
+ 3783 1
= 3784 122
imp 3785 89
all 3786
imp 3787 89
+ 3783 17
+ 3789 1
= 3790 145
imp 3791 89
all 3792
imp 3793 89
imp 118 3794
imp 3788 3795
all 3796
all 3797
spec 154 158 1529
spec 3798 158 3799
spec 3782 51 3800
spec 3767 5 3801
spec 102 158 1529
mp 3755 3802 3803
mp 308 3804 1529
mp 3722 3751 3805
= 3748 3629
= 3713 1
imp 3808 3732
spec 120 3748 1529
spec 3809 3629 3810
+ 5 1987
= 1 3374
= 3374 1
+ 51 122
* 3815 5
+ 51 137
* 3817 17
= 3818 1
+ 320 158
+ 1897 156
= 3821 1
+ 5 158
+ 17 156
= 3824 25
refl 3823
law 3826
subst 3825 158 1987 3678 3827
+ 1 156
= 3821 3829
refl 3820
law 3831
subst 3830 320 5 1901 3832
subst 3822 3823 3812 3828 3833
* 3817 1
+ 55 1002
= 3835 3836
spec 2584 122 2585
spec 3837 5 3838
subst 3819 3820 3812 3834 3839
= 3374 1985
= 676 1
+ 122 51
+ 1 137
= 138 3844
spec 15 122 1529
spec 3845 51 3846
+ 137 51
= 1 3848
= 3848 1
+ 122 0
s 3851
+ 137 0
s 3853
= 3854 203
add0 122
law 3856
refl 3852
law 3858
subst 3855 3851 122 3857 3859
addS 122 0
law 3861
subst 3850 3852 238 3860 3862
refl 3843
law 3864
subst 3849 3843 238 3863 3865
subst 3842 3843 3815 3847 3866
refl 3629
law 3868
subst 3841 238 3815 3867 3869
subst 3814 3816 3812 3840 3870
subst 3813 3629 3812 3871 3869
+ 1987 5
spec 3671 5 3672
= 3713 42
refl 3748
law 3876
subst 3875 158 1987 3678 3877
subst 3808 3873 3812 3874 3878
subst 3808 3812 3629 3872 3879
mp 3807 3811 3880
mp 3718 3806 3881
mp 3639 3712 3882
mp 3596 3633 3883
= 2726 137
imp 3885 89
all 3886
imp 3887 89
= 3604 1000
imp 3889 89
all 3890
imp 3891 89
imp 131 3892
imp 3888 3893
= 2743 354
imp 3895 89
all 3896
imp 3897 89
= 2822 952
imp 3899 89
all 3900
imp 3901 89
imp 118 3902
imp 3898 3903
all 3904
s 634
+ 3906 1
= 3907 122
imp 3908 89
all 3909
imp 3910 89
* 3906 17
+ 3912 1
= 3913 158
imp 3914 89
all 3915
imp 3916 89
imp 118 3917
imp 3911 3918
all 3919
all 3920
spec 167 238 1529
spec 3921 17 3922
spec 3905 5 3923
spec 3894 1 3924
mp 1366 3925 1529
mp 118 3926 1529
mp 3379 3884 3927
intro 3928
intro 3929
intro 3930
gen 3931
gen 3932
gen 3933
gen 3934
mp 1379 3592 3935
intro 3936
imp 1940 89
imp 3000 1232
imp 3938 3939
imp 1276 3940
spec 1356 5 1529
spec 3941 1 3942
mp 1162 3943 1529
mp 1208 2056 1529
mp 2055 3945 2066
intro 3946
mp 1352 3944 3947
spec 3001 1 3002
mp 196 3949 1529
mp 197 3948 3950
intro 3951
intro 3952
intro 3953
gen 3954
gen 3955
mp 1362 3937 3956
intro 3957
mp 1125 1529 1529
intro 3959
intro 3960
mp 1127 1529 3961
intro 3962
dne 3963
spec 1124 5 3964
mp 1162 3965 1529
mp 1352 3966 1529
mp 114 1529 3967
intro 3968
intro 3969
intro 3970
intro 3971
gen 3972
gen 3973
mp 1357 3958 3974
intro 3975
= 1308 178
imp 3977 89
all 3978
imp 3979 89
+ 358 1
= 3981 1302
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 1349 3991
all 3992
= 1308 0
imp 3994 89
all 3995
imp 3996 89
= 226 1302
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3997 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
ind 1349
spec 4005 0 1529
mp 1295 4009 1529
intro 4010
mp 4007 4008 4011
= 1308 676
imp 4013 89
all 4014
imp 4015 89
+ 915 1
= 4017 1302
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4016 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 1408 4027
spec 1345 5 1529
spec 4028 1 4029
mp 1327 4030 1529
mp 1343 1529 4031
intro 4032
gen 4033
mp 1348 1529 4034
intro 4035
dne 4036
intro 4037
gen 4038
mp 3993 4012 4039
mp 1350 3976 4040
intro 4041
= 3305 178
imp 4043 89
all 4044
imp 4045 89
s 6
* 4047 4047
= 3981 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
spec 1341 203 1529
* 358 358
= 7 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 3318 4062
imp 4063 89
= 8 2755
imp 4065 89
all 4066
imp 4067 89
= 1302 1
imp 4068 4069
imp 3318 4070
spec 224 3321 1529
spec 4071 6 4072
= 1333 5
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
= 8 238
imp 4079 89
all 4080
imp 4081 89
imp 4078 4082
spec 1298 6 1529
spec 4083 3321 4084
mp 3986 4085 1529
mp 4046 4073 4086
mp 1324 1529 1529
intro 4088
intro 4089
mp 1326 1529 4090
intro 4091
dne 4092
mp 1324 4087 4093
spec 1315 203 1529
subst 4064 3321 6 4094 4095
mp 4055 4056 4096
intro 4097
mp 1343 1529 4098
intro 4099
spec 1341 1 1529
= 25 178
imp 4102 89
all 4103
imp 4104 89
imp 131 2771
imp 1397 4106
= 3019 17
imp 4108 89
all 4109
imp 4110 89
imp 118 3064
imp 4111 4112
all 4113
spec 135 2276 1529
spec 4114 5 4115
spec 4107 6 4116
mp 1320 4117 3471
spec 112 5 1529
mp 4105 4118 4119
mp 3980 1529 4120
mp 3985 4121 1529
intro 4122
mp 3988 4101 4123
intro 4124
mp 1343 1529 4125
intro 4126
mp 3986 4100 4127
intro 4128
dne 4129
intro 4130
gen 4131
gen 4132
mp 1346 4042 4133
intro 4134
spec 102 2276 1529
mp 1312 1529 4136
spec 1306 1 1529
mp 1306 4137 4138
intro 4139
gen 4140
mp 1316 4135 4141
intro 4142
s 2276
+ 1 1
+ 4144 4145
= 4146 3321
spec 1304 4145 1529
+ 5 5
+ 1300 4149
= 4150 1
+ 1 2276
+ 1 4152
+ 51 4153
= 1 1302
* 226 226
* 2530 2530
= 4157 1
+ 226 4152
spec 2534 1 2535
spec 2533 4152 4160
* 1 226
+ 2558 4162
* 51 2530
* 5 2530
+ 4164 4165
= 4166 1
+ 226 4162
+ 2530 4165
= 4169 2531
= 4165 1
+ 52 2276
* 5 51
+ 4173 464
+ 1 464
= 4174 4175
spec 53 1 1529
refl 4172
law 4178
subst 4176 52 1 4177 4179
* 5 226
+ 4173 59
= 4181 4182
spec 74 1 1529
spec 73 51 4184
spec 4183 1 4185
subst 4171 4172 4152 4180 4186
refl 4168
law 4188
subst 4170 4162 4152 4187 4189
+ 1 4165
= 4166 4191
= 4164 1
+ 1288 320
= 4194 1
+ 51 55
+ 51 320
= 4197 226
refl 4196
law 4199
subst 4198 55 1 1910 4200
= 4194 1893
refl 2559
law 4203
subst 4202 1288 51 2548 4204
subst 4195 4196 226 4201 4205
spec 2560 1 2566
subst 4193 2559 226 4206 4207
refl 4163
law 4209
subst 4192 2558 226 4208 4210
subst 4167 4168 4159 4190 4211
spec 2584 1 2585
spec 2583 226 4213
subst 4158 4163 4159 4212 4214
subst 4158 4159 4154 4161 4215
* 226 203
* 2530 6
= 4218 2581
refl 4217
law 4220
subst 4219 203 226 3535 4221
* 1 6
= 1302 4223
refl 3321
law 4225
subst 4224 203 226 3535 4226
subst 4069 4217 4156 4222 4227
subst 4069 4156 4154 4216 4228
subst 4155 3321 4154 4229 4226
+ 51 2276
+ 4231 4145
+ 51 464
+ 4233 4149
= 4234 1
+ 2276 4145
+ 51 4236
+ 464 4149
+ 51 4238
= 4239 226
= 4238 1
+ 2276 1
+ 1 4242
+ 464 5
+ 5 4244
= 4245 8
= 1308 4175
spec 15 2276 1529
spec 4247 1 4248
refl 4243
law 4250
subst 4246 4242 4152 4249 4251
+ 464 8
+ 5 1308
= 4253 4254
+ 1076 8
+ 5 1393
= 4256 4257
all 4258
spec 34 2276 1529
spec 4259 1 4260
spec 4255 1 4261
subst 4241 4243 4153 4252 4262
refl 4237
law 4264
subst 4240 4236 4153 4263 4265
+ 4233 1
+ 51 1308
= 4267 4268
spec 2534 2276 2535
spec 4269 4145 4270
subst 4235 4237 4154 4266 4271
+ 1 4149
= 4150 4273
= 1300 1
+ 2276 51
spec 4247 51 4248
+ 464 51
= 1 4278
= 4278 1
+ 2276 0
s 4281
+ 464 0
s 4283
= 4284 203
add0 2276
law 4286
refl 4282
law 4288
subst 4285 4281 2276 4287 4289
addS 2276 0
law 4291
subst 4280 4282 4144 4290 4292
refl 4276
law 4294
subst 4279 4276 4144 4293 4295
subst 4275 4276 4231 4277 4296
refl 4146
law 4298
subst 4274 4144 4231 4297 4299
subst 4151 4232 4154 4272 4300
subst 4151 4154 3321 4230 4301
mp 4147 4148 4302
intro 4303
gen 4304
mp 1307 4143 4305
intro 4306
imp 214 89
spec 674 1 1529
spec 673 5 4309
mp 4308 4310 1529
mp 196 1529 4311
intro 4312
dne 4313
intro 4314
gen 4315
gen 4316
mp 1299 4307 4317
intro 4318
+ 1282 0
= 4320 0
spec 1285 0 1529
= 4320 1
+ 0 0
add0 0
law 4325
= 4320 2506
refl 4320
law 4328
subst 4327 1282 0 2203 4329
subst 4323 4324 0 4326 4330
mp 4321 4322 4331
intro 4332
mp 1287 1529 4333
= 2182 1288
spec 1290 0 1529
= 2182 1
= 1 1288
refl 1288
law 4339
subst 4338 1288 51 2548 4340
subst 4337 51 1288 4341 2186
mp 4335 4336 4342
intro 4343
mp 1292 4334 4344
intro 4345
mp 1295 4319 4346
intro 4347
= 1002 17
imp 4349 89
all 4350
imp 4351 89
= 955 122
imp 4353 89
all 4354
imp 4355 89
= 2012 17
spec 4354 59 1529
* 354 69
= 4359 1
* 3113 5
= 4361 1
= 4361 64
refl 2011
law 4364
subst 4363 1000 122 1529 4365
subst 4362 399 17 1529 4366
= 1 4361
* 3113 1
* 354 70
= 4369 4370
* 1077 1
* 627 59
= 4372 4373
all 4374
spec 86 137 1529
spec 4375 5 4376
spec 4371 1 4377
subst 4368 2011 2012 4378 4365
subst 4360 2011 17 4367 4379
mp 4357 4358 4380
intro 4381
mp 4356 1529 4382
intro 4383
gen 4384
mp 402 1529 4385
intro 4386
dne 4387
mp 4352 1529 4388
intro 4389
gen 4390
mp 402 1529 4391
intro 4392
dne 4393
intro 4394
intro 4395
gen 4396
gen 4397
gen 4398
mp 1281 4348 4399
intro 4400
spec 1244 1 1529
mp 1121 4402 1529
mp 1232 4403 1529
imp 260 89
imp 1121 4405
imp 4406 89
imp 4407 89
imp 539 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
spec 4411 1 1529
spec 1254 5 2963
mp 429 4415 1529
= 0 5
spec 2179 5 2180
spec 2979 5 2984
mp 1058 4419 2986
mp 1208 4420 1529
mp 308 4418 4421
subst 1209 5 0 1529 2065
mp 4417 4422 4423
intro 4424
mp 1252 4416 4425
mp 201 4426 2157
intro 4427
mp 2134 2139 4428
mp 230 2312 4429
mp 1943 4430 2321
mp 1121 1529 4431
spec 220 1 1529
spec 219 5 4433
spec 1259 1 1529
spec 1258 5 4435
mp 429 4436 1529
mp 1252 4437 4425
mp 214 4434 4438
mp 1233 4439 1529
mp 502 4432 4440
intro 4441
mp 1263 1790 4442
intro 4443
mp 1266 4414 4444
intro 4445
intro 4446
mp 1233 1529 1529
intro 4448
intro 4449
mp 1235 1529 4450
intro 4451
dne 4452
mp 1233 4447 4453
intro 4454
mp 1044 1529 1529
intro 4456
intro 4457
mp 1235 1529 4458
intro 4459
dne 4460
mp 1044 4455 4461
intro 4462
mp 1236 1529 1529
intro 4464
intro 4465
mp 1238 1529 4466
intro 4467
dne 4468
mp 1236 4463 4469
intro 4470
mp 1238 1529 1792
intro 4472
dne 4473
mp 429 4471 4474
intro 4475
mp 1239 4476 1529
mp 4413 1529 4477
intro 4478
gen 4479
mp 1241 4404 4480
intro 4481
dne 4482
intro 4483
intro 4484
gen 4485
mp 1272 4401 4486
intro 4487
+ 158 1
= 4489 17
imp 4490 89
all 4491
imp 4492 89
= 123 158
imp 4494 89
all 4495
imp 4496 89
= 138 156
imp 4498 89
all 4499
imp 4500 89
= 157 5
imp 4502 89
all 4503
imp 4504 89
imp 4505 750
imp 4501 4506
= 3108 17
imp 4508 89
all 4509
imp 4510 89
= 3108 5
imp 4512 89
all 4513
imp 4514 89
imp 118 4515
imp 4511 4516
all 4517
spec 135 17 1529
spec 4518 70 4519
spec 4507 5 4520
= 138 1000
imp 4522 89
all 4523
imp 4524 89
imp 230 4525
spec 420 17 1529
spec 4526 1 4527
mp 230 4528 2315
mp 4497 4521 4529
= 158 1
imp 4531 4505
spec 120 70 1529
spec 4532 5 4533
mp 1159 4534 1529
mp 4493 4530 4535
intro 4536
* 17 0
mul0 17
law 4539
= 158 399
subst 4541 1 0 1529 1977
subst 4531 4538 0 4540 4542
subst 2999 70 0 4543 1978
mp 276 1529 4544
intro 4545
mp 202 4537 4546
mp 127 1529 4547
intro 4548
gen 4549
mp 1161 1529 4550
intro 4551
dne 4552
intro 4553
intro 4554
gen 4555
gen 4556
mp 1260 4488 4557
intro 4558
spec 1250 1 1529
subst 429 5 0 1529 1529
mp 1249 4560 4561
mp 201 1529 4562
intro 4563
intro 4564
intro 4565
gen 4566
gen 4567
mp 1256 4559 4568
intro 4569
spec 49 1 1529
* 0 5
= 1 4572
refl 48
law 4574
subst 4573 48 5 1529 4575
subst 2999 48 0 4571 4576
mp 276 1529 4577
intro 4578
gen 4579
mp 1248 1529 4580
intro 4581
dne 4582
intro 4583
gen 4584
mp 1251 4570 4585
intro 4586
imp 1209 89
imp 4588 89
imp 1044 4589
imp 4590 89
imp 4591 89
imp 539 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
spec 4595 1 1529
mp 1233 4456 1529
intro 4599
mp 1236 1790 4600
intro 4601
mp 1239 4598 4602
intro 4603
mp 4597 1529 4604
intro 4605
dne 4606
intro 4607
intro 4608
gen 4609
mp 1125 2373 4610
intro 4611
mp 1128 1529 4612
intro 4613
dne 4614
intro 4615
intro 4616
gen 4617
mp 1245 4587 4618
intro 4619
mp 1676 1529 1529
intro 4621
intro 4622
mp 1679 1682 4623
intro 4624
dne 4625
imp 1141 1642
imp 1276 4627
mp 1178 1529 1529
intro 4629
intro 4630
mp 1203 1529 4631
intro 4632
dne 4633
spec 1177 5 4634
spec 4628 1 4635
mp 1162 4636 1529
mp 1141 4637 1529
mp 1174 4626 4638
intro 4639
intro 4640
intro 4641
intro 4642
intro 4643
gen 4644
gen 4645
mp 1231 4620 4646
intro 4647
spec 231 1 1529
= 2 51
imp 4650 89
all 4651
imp 4652 89
imp 107 236
spec 185 0 1529
spec 4654 51 4655
spec 107 51 1529
mp 4653 4656 4657
mp 1058 3573 4658
mp 1121 4659 2901
mp 230 4649 4660
imp 1679 89
= 203 5
imp 1053 201
* 318 5
+ 4665 1
= 4666 122
imp 4667 89
imp 1062 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 1058 4673
imp 4674 89
imp 4664 4675
imp 4676 89
imp 4677 89
all 4678
= 261 137
imp 4680 89
imp 260 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 308 4686
imp 4687 89
imp 304 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
spec 316 5 1529
spec 4693 318 4694
imp 1642 1549
imp 1549 1642
imp 4697 89
imp 4696 4698
imp 4699 89
* 5 805
s 4701
+ 4702 1
= 4703 360
imp 4704 89
all 4705
imp 4706 89
+ 365 4701
= 137 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
imp 353 4715
imp 798 4716
all 4717
all 4718
imp 4719 892
imp 4720 89
imp 4721 89
imp 334 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
spec 950 5 1529
spec 4733 1 4734
+ 1129 1077
+ 0 1079
= 4736 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 1104
imp 1104 4747
imp 4749 89
imp 4748 4750
imp 4751 89
= 319 354
imp 4753 89
all 4754
imp 4755 89
= 1 354
imp 1044 4757
imp 1758 4758
all 4759
imp 4760 89
imp 4756 4761
imp 4762 89
= 238 137
imp 1053 275
* 318 122
+ 4766 1
= 4767 354
imp 4768 89
imp 1062 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 1058 4774
imp 4775 89
imp 4765 4776
imp 4777 89
= 179 634
imp 4779 89
all 4780
imp 4781 89
imp 4782 4716
all 4783
all 4784
* 678 5
s 4786
= 780 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 122
= 17 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
imp 4800 89
imp 4785 4801
imp 4802 89
imp 4803 89
imp 334 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
* 634 5
+ 1076 4813
* 634 1
+ 627 4815
= 4814 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
+ 627 1093
= 4827 1096
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4826 4835
imp 4835 4826
imp 4837 89
imp 4836 4838
imp 4839 89
imp 4812 4840
imp 4778 4841
imp 4764 4842
imp 4763 4843
= 319 627
imp 4845 89
all 4846
imp 4847 89
= 59 634
imp 4849 89
all 4850
imp 4851 89
= 1 627
imp 1044 4853
imp 4852 4854
all 4855
imp 4856 89
imp 4848 4857
imp 4858 89
= 676 354
= 1064 627
imp 4861 89
imp 1062 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 1058 4867
imp 4868 89
imp 1054 4869
imp 4870 89
* 5 838
s 4872
+ 4873 1
= 4874 360
imp 4875 89
all 4876
imp 4877 89
+ 365 4872
= 137 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4878 4884
imp 4885 89
imp 353 4886
imp 798 4887
all 4888
all 4889
imp 4890 892
imp 4891 89
imp 4892 89
imp 334 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
* 805 5
+ 1076 4902
* 805 1
+ 634 4904
= 4903 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
+ 634 1093
= 4916 1096
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4915 4924
imp 4924 4915
imp 4926 89
imp 4925 4927
imp 4928 89
imp 4901 4929
imp 4871 4930
imp 4860 4931
imp 4859 4932
all 4933
= 319 634
imp 4935 89
all 4936
imp 4937 89
= 59 805
imp 4939 89
all 4940
imp 4941 89
= 1 634
imp 1044 4943
imp 4942 4944
all 4945
imp 4946 89
imp 4938 4947
imp 4948 89
= 178 627
= 1064 634
imp 4951 89
imp 1062 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 1058 4957
imp 4958 89
imp 1054 4959
imp 4960 89
* 838 5
+ 1076 4962
* 838 1
+ 354 4964
= 4963 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
+ 805 1093
= 4976 1096
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4975 4984
imp 4984 4975
imp 4986 89
imp 4985 4987
imp 4988 89
imp 903 4989
imp 4961 4990
imp 4950 4991
imp 4949 4992
all 4993
all 4994
spec 1116 122 1529
spec 4995 17 4996
spec 4934 5 4997
spec 4844 1 4998
mp 1051 4999 1529
mp 1052 5000 1529
mp 1075 5001 1529
mp 903 5002 1529
mp 1105 1529 1529
intro 5004
intro 5005
mp 1108 5003 5006
intro 5007
dne 5008
spec 4824 1 1529
+ 354 51
+ 5011 1079
= 4736 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
+ 1959 17
+ 5020 4813
+ 627 17
+ 5022 4815
= 5021 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
+ 1959 4813
= 5031 4816
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5030 5038
+ 3067 17
+ 5040 4902
+ 954 4904
= 5041 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
+ 3067 4902
+ 122 4904
= 5050 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5049 5058
all 5059
+ 143 4962
+ 954 4964
= 5061 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
+ 137 4962
+ 122 4964
= 5070 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5069 5078
all 5079
all 5080
spec 976 137 1529
spec 5081 2276 5082
spec 5060 122 5083
spec 5039 51 5084
+ 0 1077
= 5086 5012
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
+ 1959 51
+ 5094 4813
+ 0 4815
= 5095 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
+ 0 4813
+ 17 4815
= 5104 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
= 5095 5105
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5112 5119
imp 5103 5120
+ 3067 51
+ 5122 4902
= 5123 5051
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
+ 122 4902
+ 17 4904
= 5131 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
= 5123 5132
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5139 5146
imp 5130 5147
all 5148
+ 122 4962
+ 17 4964
= 5150 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
= 5070 5151
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5158 5165
imp 5078 5166
all 5167
all 5168
spec 998 137 1529
spec 5169 4276 5170
spec 5149 0 5171
spec 5121 3843 5172
mp 4744 5173 1529
+ 5011 1077
= 5175 4737
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
+ 627 51
+ 5183 4813
= 5184 5105
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
+ 17 4813
+ 5183 4815
= 5192 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5191 5200
+ 17 4902
= 5202 5051
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5139 5209
all 5210
spec 1022 137 1529
spec 5211 3843 5212
spec 5201 0 5213
= 5192 5096
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 354 1
subst 3849 3843 3815 3847 3865
subst 3842 3815 3843 5223 3867
= 1 676
refl 238
law 5226
subst 5225 238 137 1529 5227
subst 5222 238 3843 5224 5228
spec 1032 137 1529
subst 5221 137 3843 5229 5230
mp 5182 5214 5231
mp 5093 5174 5232
mp 5019 5085 5233
mp 1087 5010 5234
intro 5235
mp 4826 1529 5236
intro 5237
gen 5238
mp 4746 1529 5239
intro 5240
dne 5241
mp 1090 5009 5242
intro 5243
mp 4748 1529 5244
mp 1106 1529 1529
intro 5246
intro 5247
mp 1108 5003 5248
intro 5249
dne 5250
mp 1104 5251 1529
+ 1129 4813
= 5253 5096
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
spec 5261 1 1529
= 5095 5193
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5191 5119
imp 5271 5272
spec 5149 3843 5171
spec 5273 0 5274
imp 5038 5030
imp 5058 5049
all 5277
imp 5078 5069
all 5279
all 5280
spec 1037 137 1529
spec 5281 2276 5282
spec 5278 122 5283
spec 5276 51 5284
mp 1087 5285 1529
mp 5019 5275 5286
mp 5182 5287 5231
mp 4744 5264 5288
intro 5289
mp 5263 1529 5290
intro 5291
gen 5292
mp 1089 5252 5293
intro 5294
dne 5295
intro 5296
mp 4749 5245 5297
intro 5298
mp 4752 1529 5299
intro 5300
gen 5301
mp 948 4735 5302
intro 5303
dne 5304
mp 4700 1529 5305
intro 5306
gen 5307
mp 4679 4695 5308
intro 5309
dne 5310
intro 5311
subst 1209 5 203 1529 2065
mp 4663 5312 5313
mp 4662 1529 5314
intro 5315
gen 5316
mp 206 4661 5317
intro 5318
dne 5319
intro 5320
intro 5321
gen 5322
mp 1158 4648 5323
intro 5324
+ 354 122
+ 5326 1077
+ 137 122
+ 5328 1079
= 5327 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
+ 627 137
+ 5337 4813
+ 354 137
+ 5339 4815
= 5338 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
+ 5326 3223
= 5348 5329
imp 5349 89
all 5350
imp 5351 89
spec 5345 5 1529
spec 5350 1 1529
= 5348 1
+ 964 17
+ 354 3223
+ 5357 122
= 5358 1
+ 965 17
+ 137 1077
+ 5361 122
= 5362 1
* 1 354
+ 17 122
+ 5364 5365
+ 5328 1077
= 1 5367
= 5367 1
+ 5365 5364
+ 122 137
* 5 627
+ 5371 5372
= 5373 1
+ 5364 122
+ 17 5375
+ 5372 1
+ 122 5377
+ 5372 123
= 5378 5379
+ 137 8
+ 5 138
= 5381 5382
all 5383
spec 34 17 1529
spec 5384 5364 5385
spec 5380 122 5386
+ 122 5364
+ 17 5388
+ 137 5372
+ 122 5390
= 5391 123
spec 3845 5364 3846
refl 5389
law 5394
subst 5392 5388 5375 5393 5395
+ 5371 1
+ 122 138
= 5397 5398
+ 137 5
+ 5400 1
= 5401 5381
all 5402
spec 23 17 1529
spec 5403 122 5404
spec 5399 5364 5405
subst 5374 5389 5376 5396 5406
subst 5374 5376 5366 5387 5407
+ 5365 955
+ 5371 1077
= 5410 5397
* 1 627
= 1079 5412
spec 66 354 1529
spec 5413 1 5414
refl 5409
law 5416
subst 5411 955 5364 5415 5417
+ 1 1077
= 5367 5419
spec 3845 17 3846
refl 956
law 5422
subst 5420 954 5365 5421 5423
subst 5369 5409 5370 5418 5424
subst 5369 5370 5366 5408 5425
subst 5368 956 5366 5426 5423
+ 5375 17
+ 5372 137
+ 5429 122
= 5430 1
+ 5364 954
+ 5372 5328
= 5433 5377
refl 5432
law 5435
subst 5434 954 5365 5421 5436
+ 5429 1
+ 5372 138
= 5438 5439
* 17 634
+ 5441 5
+ 5442 1
+ 5441 8
= 5443 5444
all 5445
spec 23 5364 1529
spec 5446 122 5447
spec 5440 17 5448
subst 5431 5432 5366 5437 5449
+ 1 122
= 5362 5451
= 5361 1
= 5361 138
refl 965
law 5455
subst 5454 955 5364 5415 5456
subst 5453 5388 5375 5393 5457
refl 5360
law 5459
subst 5452 965 5375 5458 5460
subst 5363 5428 5366 5450 5461
subst 5363 5366 956 5427 5462
= 5358 5451
refl 5356
law 5465
subst 5464 964 965 1529 5466
subst 5359 5360 956 5463 5467
+ 17 137
+ 355 5469
= 1 5358
+ 355 137
+ 5472 17
* 17 627
+ 5474 354
+ 5475 122
= 5476 1
+ 355 143
+ 5474 5326
+ 5474 1
= 5479 5480
+ 1 354
= 3108 5482
spec 15 137 1529
spec 5483 17 5484
refl 5478
law 5486
subst 5481 143 5469 5485 5487
+ 5475 1
+ 5474 3108
= 5489 5490
* 122 634
+ 5492 5
+ 5493 1
+ 5492 8
= 5494 5495
all 5496
spec 23 355 1529
spec 5497 137 5498
spec 5491 17 5499
subst 5477 5478 5470 5488 5500
= 5357 1
+ 137 355
spec 5483 355 5484
= 5357 3108
spec 5413 5 5414
refl 964
law 5507
subst 5505 952 355 5506 5508
subst 5502 5503 5472 5504 5509
subst 5464 964 5472 5510 5466
subst 5359 5473 5470 5501 5511
subst 5471 5356 5470 5512 5466
+ 5469 355
+ 122 354
+ 5515 5474
= 5516 1
+ 17 5472
+ 122 5480
+ 5474 123
= 5519 5520
spec 5384 355 5385
spec 5521 137 5522
+ 17 5503
+ 354 5474
+ 122 5525
= 5526 123
refl 5524
law 5528
subst 5527 5503 5472 5504 5529
+ 5515 1
+ 122 3108
= 5531 5532
spec 5403 137 5404
spec 5533 355 5534
subst 5517 5524 5518 5530 5535
subst 5517 5518 5470 5523 5536
+ 5469 952
+ 5515 3223
= 5539 5531
refl 5538
law 5541
subst 5540 952 355 5506 5542
+ 1 3223
= 5348 5544
refl 953
law 5546
subst 5545 143 5469 5485 5547
subst 5355 5538 5514 5543 5548
subst 5355 5514 5470 5537 5549
subst 5355 5470 5356 5513 5550
subst 5355 5356 956 5468 5551
mp 957 5354 5552
intro 5553
mp 5352 5353 5554
intro 5555
mp 5347 1529 5556
intro 5557
gen 5558
mp 968 1529 5559
intro 5560
dne 5561
mp 5336 1529 5562
intro 5563
gen 5564
mp 971 1529 5565
intro 5566
dne 5567
intro 5568
gen 5569
gen 5570
gen 5571
gen 5572
mp 1038 5325 5573
intro 5574
* 5 0
+ 5 5576
+ 0 59
= 5577 5578
imp 5579 89
all 5580
imp 5581 89
spec 1030 0 1529
+ 1 2204
+ 0 52
= 5584 5585
spec 5580 51 1529
= 5577 1
+ 0 4173
= 1 5589
= 5589 1
spec 3 1 1529
= 5589 2
refl 5585
law 5594
subst 5593 52 1 4177 5595
subst 5591 2 1 5592 5596
subst 5590 5585 1 5597 5595
= 5577 8
mul0 1
law 5600
refl 5584
law 5602
subst 5599 2204 0 5601 5603
subst 5588 2506 1 3518 5604
subst 5588 1 5585 5598 5605
mp 5586 5587 5606
intro 5607
mp 5582 5583 5608
intro 5609
gen 5610
mp 1033 5575 5611
intro 5612
+ 137 955
= 978 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 5361 1080
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
spec 5626 1 1529
= 1003 1001
spec 5616 5 1529
+ 137 3113
= 1 5632
refl 1001
law 5634
subst 5633 1001 1003 1529 5635
mp 5630 5631 5636
intro 5637
mp 5618 5629 5638
intro 5639
mp 5628 1529 5640
intro 5641
gen 5642
mp 1006 1529 5643
intro 5644
dne 5645
mp 5621 1529 5646
intro 5647
gen 5648
mp 1009 1529 5649
intro 5650
dne 5651
intro 5652
gen 5653
gen 5654
gen 5655
mp 1023 5613 5656
intro 5657
+ 354 1077
+ 122 1079
= 5659 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
+ 627 4813
+ 137 4815
= 5668 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
+ 354 4813
= 5677 5669
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
+ 634 4902
+ 354 4904
= 5684 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
+ 805 4962
+ 627 4964
= 5693 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
* 805 143
+ 634 5702
= 5703 5685
imp 5704 89
all 5705
imp 5706 89
spec 5699 145 1529
* 634 145
+ 627 5709
* 634 25
+ 137 5711
= 5710 5712
spec 5705 25 1529
= 5703 1
* 634 122
+ 627 5716
+ 5717 4813
* 805 137
+ 634 5719
* 805 17
+ 5720 5721
= 5722 1
* 634 17
+ 354 5724
+ 5725 4813
* 805 122
+ 627 5727
+ 5728 5721
= 5729 1
+ 5677 5724
+ 627 5721
+ 5732 5727
= 5733 1
+ 5669 5724
+ 354 4902
+ 5736 5727
= 5737 1
* 1 634
+ 5441 137
+ 5739 5740
* 805 145
+ 354 5742
= 1 5743
= 5743 1
+ 5739 5441
+ 137 5746
* 122 805
+ 4701 5748
+ 354 5749
= 5750 1
+ 137 5441
+ 5739 5752
+ 354 5748
+ 4701 5754
+ 4701 1
= 5755 5756
spec 5483 5441 5484
refl 5753
law 5759
subst 5757 5752 5740 5758 5760
+ 354 5756
+ 4701 3108
= 5762 5763
+ 627 8
+ 5 3218
= 5765 5766
all 5767
spec 34 137 1529
spec 5768 5739 5769
spec 5764 5441 5770
subst 5751 5753 5741 5761 5771
= 5743 3108
= 5742 1
* 634 42
+ 5 122
* 805 5776
= 5777 1
+ 4815 5724
+ 4902 5727
= 5780 1
+ 5739 5724
+ 4701 5727
= 5783 5756
* 1 805
= 4904 5785
spec 66 634 1529
spec 5786 17 5787
refl 5782
law 5789
subst 5784 5724 5441 5788 5790
+ 1 5727
= 5780 5792
spec 5786 1 5787
refl 5779
law 5795
subst 5793 4815 5739 5794 5796
subst 5781 5782 5746 5791 5797
* 805 8
+ 4902 4904
= 5799 5800
* 838 8
+ 4962 4964
= 5802 5803
all 5804
spec 74 634 1529
spec 5805 1 5806
spec 5801 17 5807
subst 5778 5779 5746 5798 5808
= 5742 4904
= 123 5451
spec 15 17 1529
spec 5811 1 5812
refl 5711
law 5814
subst 5810 25 42 5813 5815
subst 5774 5775 5746 5809 5816
refl 5712
law 5818
subst 5773 5711 5746 5817 5819
subst 5745 5747 5741 5772 5820
subst 5744 5712 5741 5821 5819
+ 5739 137
+ 5823 5441
+ 4701 354
+ 5825 5748
= 5826 1
+ 5825 1
= 5828 5763
* 17 838
+ 5830 5
+ 5831 1
+ 5830 8
= 5832 5833
all 5834
spec 23 5739 1529
spec 5835 137 5836
spec 5829 5441 5837
subst 5827 5753 5741 5761 5838
+ 5823 5724
+ 5825 5727
= 5841 5828
refl 5840
law 5843
subst 5842 5724 5441 5788 5844
= 5737 5792
= 5736 1
+ 137 5739
spec 5483 5739 5484
= 5736 3108
refl 5669
law 5851
subst 5850 4815 5739 5794 5852
subst 5847 5848 5823 5849 5853
refl 5735
law 5855
subst 5846 5669 5823 5854 5856
subst 5738 5840 5824 5845 5857
subst 5738 5824 5741 5839 5858
subst 5738 5741 5712 5822 5859
= 5733 5792
refl 5731
law 5862
subst 5861 5677 5669 1529 5863
subst 5734 5735 5712 5860 5864
+ 5441 354
+ 873 5866
= 1 5733
+ 873 354
+ 5869 5441
* 17 805
+ 5871 627
+ 5872 5748
= 5873 1
+ 354 5441
+ 873 5875
+ 627 5748
+ 5871 5877
+ 5871 1
= 5878 5879
+ 1 627
= 3218 5881
spec 15 354 1529
spec 5882 5441 5883
refl 5876
law 5885
subst 5880 5875 5866 5884 5886
+ 5872 1
+ 5871 3218
= 5888 5889
* 122 838
+ 5891 5
+ 5892 1
+ 5891 8
= 5893 5894
all 5895
spec 23 873 1529
spec 5896 354 5897
spec 5890 5441 5898
subst 5874 5876 5867 5887 5899
+ 5869 5724
+ 5872 5727
= 5902 5888
refl 5901
law 5904
subst 5903 5724 5441 5788 5905
= 5732 1
+ 354 873
spec 5882 873 5883
= 5732 3218
spec 5786 5 5787
refl 5677
law 5912
subst 5910 4813 873 5911 5913
subst 5907 5908 5869 5909 5914
subst 5861 5677 5869 5915 5863
subst 5734 5901 5870 5906 5916
subst 5734 5870 5867 5900 5917
subst 5868 5731 5867 5918 5863
+ 5866 873
+ 5748 627
+ 5921 5871
= 5922 1
+ 5441 5869
+ 5748 5879
+ 5748 1
+ 5871 5926
= 5925 5927
* 137 838
+ 5929 8
+ 5929 1
+ 5 5931
= 5930 5932
all 5933
spec 34 5441 1529
spec 5934 873 5935
spec 5928 354 5936
+ 5441 5908
+ 627 5871
+ 5748 5939
= 5940 5926
refl 5938
law 5942
subst 5941 5908 5869 5909 5943
+ 5921 1
+ 5748 3218
= 5945 5946
+ 5929 5
+ 5948 1
= 5949 5930
all 5950
spec 23 5441 1529
spec 5951 354 5952
spec 5947 873 5953
subst 5923 5938 5924 5944 5954
subst 5923 5924 5867 5937 5955
+ 5866 4813
+ 5921 5721
= 5958 5945
refl 5957
law 5960
subst 5959 4813 873 5911 5961
+ 1 5721
= 5729 5963
= 5728 1
= 5728 3218
refl 5725
law 5967
subst 5966 5724 5441 5788 5968
subst 5965 5875 5866 5884 5969
refl 5726
law 5971
subst 5964 5725 5866 5970 5972
subst 5730 5957 5920 5962 5973
subst 5730 5920 5867 5956 5974
subst 5730 5867 5731 5919 5975
subst 5730 5731 5712 5865 5976
= 5722 5963
refl 5718
law 5979
subst 5978 5717 5725 1529 5980
subst 5723 5726 5712 5977 5981
+ 5492 627
+ 873 5983
= 1 5722
+ 5983 873
* 137 805
+ 5987 634
+ 5988 5871
= 5989 1
+ 873 627
+ 5492 5991
+ 5987 5879
+ 5987 1
+ 5871 5994
= 5993 5995
* 354 838
+ 5997 8
+ 5997 1
+ 5 5999
= 5998 6000
all 6001
spec 34 5492 1529
spec 6002 873 6003
spec 5996 627 6004
+ 627 873
+ 5492 6006
+ 634 5871
+ 5987 6008
= 6009 5994
+ 634 1
+ 1 634
= 6011 6012
spec 15 627 1529
spec 6013 873 6014
refl 6007
law 6016
subst 6010 6006 5991 6015 6017
+ 5988 1
+ 5987 6011
= 6019 6020
+ 5997 5
+ 6022 1
= 6023 5998
all 6024
spec 23 5492 1529
spec 6025 627 6026
spec 6021 873 6027
subst 5990 6007 5992 6018 6028
subst 5990 5992 5984 6005 6029
+ 5983 4813
+ 5988 5721
= 6032 6019
refl 6031
law 6034
subst 6033 4813 873 5911 6035
= 5720 1
+ 627 5492
spec 6013 5492 6014
= 5720 6011
spec 5786 122 5787
refl 5717
law 6042
subst 6040 5716 5492 6041 6043
subst 6037 6038 5983 6039 6044
subst 5978 5717 5983 6045 5980
subst 5723 6031 5986 6036 6046
subst 5723 5986 5984 6030 6047
subst 5985 5718 5984 6048 5980
+ 873 5492
+ 627 6050
+ 5871 5987
+ 634 6052
= 6053 1
+ 873 6038
+ 634 5987
+ 5871 6056
= 6057 5879
refl 6055
law 6059
subst 6058 6038 5983 6039 6060
+ 634 5879
+ 5871 6011
= 6062 6063
+ 805 8
+ 805 1
+ 5 6066
= 6065 6067
all 6068
spec 34 627 1529
spec 6069 873 6070
spec 6064 5492 6071
subst 6054 6055 5984 6061 6072
= 5703 6011
= 5702 1
* 634 5776
* 805 5469
= 6077 1
+ 4813 5716
+ 5721 5719
= 6080 1
+ 873 5716
+ 5871 5719
= 6083 5879
refl 6082
law 6085
subst 6084 5716 5492 6041 6086
+ 1 5719
= 6080 6088
refl 6079
law 6090
subst 6089 4813 873 5911 6091
subst 6081 6082 6050 6087 6092
* 805 25
+ 5721 4904
= 6094 6095
spec 5805 5 5806
spec 6096 122 6097
subst 6078 6079 6050 6093 6098
= 5702 4904
spec 3845 5 3846
refl 5709
law 6102
subst 6100 145 5776 6101 6103
subst 6075 6076 6050 6099 6104
refl 5710
law 6106
subst 6074 5709 6050 6105 6107
subst 5715 6051 5984 6073 6108
subst 5715 5984 5718 6049 6109
subst 5715 5718 5712 5982 6110
mp 5713 5714 6111
intro 6112
mp 5707 5708 6113
intro 6114
mp 5701 1529 6115
intro 6116
gen 6117
mp 5680 1529 6118
intro 6119
dne 6120
mp 5692 1529 6121
intro 6122
gen 6123
mp 5683 1529 6124
intro 6125
dne 6126
mp 5676 1529 6127
intro 6128
gen 6129
mp 968 1529 6130
intro 6131
dne 6132
mp 5667 1529 6133
intro 6134
gen 6135
mp 971 1529 6136
intro 6137
dne 6138
intro 6139
intro 6140
gen 6141
gen 6142
gen 6143
gen 6144
mp 999 5658 6145
intro 6146
+ 137 1079
= 5659 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
+ 354 4815
= 5668 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
= 5357 6148
imp 6164 89
all 6165
imp 6166 89
spec 6161 5 1529
spec 6165 1 1529
+ 17 964
+ 17 965
= 6170 6171
+ 1 5357
+ 1 5361
= 6173 6174
= 5357 5361
imp 6175 6176
+ 1 5717
= 6178 13
= 5717 5
imp 6179 6180
all 6181
spec 46 964 1529
spec 6182 965 6183
spec 6177 17 6184
+ 122 5357
= 6186 1
+ 122 5361
= 1 6188
= 6188 1
= 6188 123
refl 6171
law 6192
subst 6191 965 5375 5458 6193
subst 6190 5376 5366 5387 6194
subst 6189 6171 5366 6195 6193
subst 5369 5366 6171 6196 5426
subst 5355 956 6171 6197 1529
= 1 5348
subst 6199 953 5470 5550 5547
= 6186 123
refl 6170
law 6202
subst 6201 964 5472 5510 6203
subst 6187 5518 5470 5523 6204
subst 6187 5470 953 6200 6205
subst 6187 953 6171 6198 6206
mp 6172 6185 6207
mp 966 6169 6208
intro 6209
mp 6167 6168 6210
intro 6211
mp 6163 1529 6212
intro 6213
gen 6214
mp 959 1529 6215
intro 6216
dne 6217
mp 6155 1529 6218
intro 6219
gen 6220
mp 962 1529 6221
intro 6222
dne 6223
intro 6224
gen 6225
gen 6226
gen 6227
gen 6228
mp 977 6147 6229
intro 6230
= 780 917
imp 6232 89
all 6233
imp 6234 89
+ 922 122
= 17 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6235 6241
imp 6242 89
imp 6243 89
imp 911 6244
imp 6245 89
imp 6246 89
imp 334 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 949 6258
all 6259
s 5372
+ 6261 1
= 6262 360
imp 6263 89
all 6264
imp 6265 89
+ 365 5372
= 137 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
imp 353 6274
imp 338 6275
all 6276
all 6277
= 780 321
imp 6279 89
all 6280
imp 6281 89
+ 326 122
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 89
imp 6278 6291
imp 6292 89
imp 6293 89
imp 334 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
ind 949
spec 6303 51 1529
spec 389 1 1529
mp 389 6307 6308
intro 6309
mp 6305 6306 6310
= 179 3906
imp 6312 89
all 6313
imp 6314 89
imp 6315 4716
all 6316
all 6317
s 678
* 6319 5
s 6320
= 780 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 122
= 17 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
imp 6334 89
imp 6318 6335
imp 6336 89
imp 6337 89
imp 334 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
spec 6347 1985 1529
* 122 627
s 6351
+ 6352 1
= 6353 6321
imp 6354 89
all 6355
imp 6356 89
+ 6326 6351
= 17 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
imp 6365 89
imp 6318 6366
imp 6367 89
imp 6368 89
imp 334 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 4812 6377
imp 908 4887
all 6379
all 6380
s 5492
+ 6382 1
= 6383 917
imp 6384 89
all 6385
imp 6386 89
+ 922 5492
= 17 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
imp 6395 89
imp 6381 6396
imp 6397 89
imp 6398 89
imp 334 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 4901 6407
all 6408
spec 945 17 1529
spec 6409 5 6410
spec 6378 1 6411
mp 903 6412 1529
mp 942 6350 6413
intro 6414
mp 6349 1529 6415
intro 6416
gen 6417
mp 948 1529 6418
intro 6419
dne 6420
intro 6421
gen 6422
mp 6260 6311 6423
gen 6424
mp 951 6231 6425
intro 6426
* 137 627
s 6428
+ 6429 1
= 6430 6321
imp 6431 89
all 6432
imp 6433 89
+ 6326 6428
= 17 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6434 6440
imp 6441 89
imp 6442 89
imp 6318 6443
imp 6444 89
imp 6445 89
imp 334 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
s 805
= 179 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 4887
all 6460
all 6461
* 354 634
s 6463
+ 6464 1
s 904
* 6466 5
s 6467
= 6465 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 6463
= 17 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
imp 6481 89
imp 6462 6482
imp 6483 89
imp 6484 89
imp 334 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
= 7 504
imp 6494 89
all 6495
imp 6496 89
* 1 504
+ 6498 5
= 627 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
imp 6506 353
imp 6459 6507
all 6508
all 6509
imp 6510 89
imp 6481 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
s 3906
* 6519 5
s 6520
= 780 6521
imp 6522 89
all 6523
imp 6524 89
* 1 6521
+ 6526 122
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6525 6532
imp 6533 89
s 838
= 179 6535
imp 6536 89
all 6537
imp 6538 89
imp 643 353
imp 6539 6540
all 6541
all 6542
imp 6543 89
imp 6534 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 838 807
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 804 6557
imp 6558 89
imp 6559 353
imp 798 6560
all 6561
all 6562
imp 6563 89
imp 794 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
all 6572
all 6573
spec 830 5 1529
spec 6574 1 6575
spec 828 238 6576
spec 6552 3668 6577
v n10
* 5 6579
s 6580
+ 6581 1
= 6582 360
imp 6583 89
all 6584
imp 6585 89
+ 365 6580
= 137 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6586 6592
imp 6593 89
imp 353 6594
imp 6539 6595
all 6596
all 6597
* 627 805
s 6599
+ 6600 1
= 6601 6521
imp 6602 89
all 6603
imp 6604 89
+ 6526 6599
= 17 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 89
imp 6598 6614
imp 6615 89
imp 6616 89
imp 334 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
s 6579
= 179 6626
imp 6627 89
all 6628
imp 6629 89
v n11
* 5 6631
s 6632
+ 6633 1
= 6634 360
imp 6635 89
all 6636
imp 6637 89
+ 365 6632
= 137 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 353 6646
imp 6630 6647
all 6648
all 6649
* 634 838
s 6651
+ 6652 1
s 6455
* 6654 5
s 6655
= 6653 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 6651
= 17 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
imp 6669 89
imp 6650 6670
imp 6671 89
imp 6672 89
imp 334 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
= 122 327
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 325 6686
imp 6687 89
= 354 346
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 344 6693
imp 6694 89
= 354 6587
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6586 6700
imp 6701 89
imp 6695 6702
imp 6539 6703
all 6704
all 6705
= 122 6606
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6605 6711
imp 6712 89
imp 6713 89
imp 6706 6714
imp 6715 89
imp 6716 89
imp 6688 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
spec 6679 5 1529
spec 6720 1 1529
= 319 3546
imp 6725 89
all 6726
imp 6727 89
* 1 3546
+ 6729 51
= 137 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6728 6735
imp 6736 89
= 226 904
imp 6738 89
all 6739
imp 6740 89
= 226 3906
imp 6742 89
all 6743
imp 6744 89
* 51 137
s 6746
= 7 6747
imp 6748 89
all 6749
imp 6750 89
* 1 6747
+ 6752 5
= 354 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6751 6758
imp 6759 89
= 7 2105
imp 6761 89
all 6762
imp 6763 89
* 1 2105
+ 6765 5
= 122 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6764 6771
imp 6772 89
imp 6760 6773
imp 6745 6774
spec 6509 0 1529
spec 6775 51 6776
spec 236 354 1529
mp 6741 6777 6778
mp 6737 6779 1529
mp 334 1529 6780
= 5 634
imp 6782 89
= 179 805
imp 6784 89
all 6785
imp 6786 89
* 358 354
s 6788
= 4874 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 4872
= 627 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
= 3981 6455
imp 6803 89
all 6804
imp 6805 89
= 1333 6535
imp 6807 89
all 6808
imp 6809 89
* 1332 627
s 6811
= 7 6812
imp 6813 89
all 6814
imp 6815 89
* 1 6812
+ 6817 5
= 634 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
* 1332 137
s 6826
= 7 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 5
= 354 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
imp 6825 6840
imp 6810 6841
imp 814 6506
imp 6630 6843
all 6844
spec 6845 6 1529
spec 6842 5785 6846
= 1333 6
imp 6848 89
all 6849
imp 6850 89
imp 1613 6851
spec 185 6 1529
spec 6852 634 6853
mp 6787 6854 1529
mp 6806 6847 6855
= 780 838
imp 6857 89
all 6858
imp 6859 89
* 238 627
s 6861
= 7 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 5
= 634 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
= 6582 6812
imp 6876 89
all 6877
imp 6878 89
+ 6817 6580
= 634 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
imp 6875 6887
imp 6860 6888
= 179 6579
imp 6890 89
all 6891
imp 6892 89
* 358 634
s 6894
= 6634 6895
imp 6896 89
all 6897
imp 6898 89
* 1 6895
+ 6900 6632
= 805 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6899 6906
imp 6907 89
imp 814 6908
imp 6893 6909
all 6910
spec 6911 5 1529
spec 6889 1 6912
mp 6787 6913 1529
all 6845
s 6631
= 179 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 848
all 6921
all 6922
= 780 6535
imp 6924 89
all 6925
imp 6926 89
imp 739 6875
imp 6927 6928
imp 6923 6929
v n12
s 6931
= 179 6932
imp 6933 89
all 6934
imp 6935 89
* 178 838
s 6937
= 7 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 5
= 6579 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
imp 6951 814
imp 6936 6952
all 6953
all 6954
imp 6506 814
imp 6630 6956
imp 6955 6957
all 6958
* 178 6579
s 6960
= 7 6961
imp 6962 89
all 6963
imp 6964 89
* 1 6961
+ 6966 5
= 6631 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6965 6972
imp 6973 89
imp 6974 847
imp 626 6975
all 6976
all 6977
imp 643 847
imp 855 6979
imp 6978 6980
all 6981
all 6982
* 178 6631
s 6984
= 7 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 5
= 6931 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
= 6579 636
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 633 7003
imp 7004 89
imp 6998 7005
imp 626 7006
all 7007
all 7008
= 805 758
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 756 7014
imp 7015 89
imp 7016 6951
imp 855 7017
imp 7009 7018
all 7019
all 7020
all 7021
* 178 6931
s 7023
= 7 7024
imp 7025 89
all 7026
imp 7027 89
v n13
* 1 7024
+ 7030 5
= 7029 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7028 7036
imp 7037 89
imp 7038 643
imp 626 7039
all 7040
all 7041
imp 862 6974
imp 855 7043
imp 7042 7044
all 7045
all 7046
all 7047
all 7048
v n14
= 7050 840
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 837 7055
imp 7056 89
imp 7057 643
imp 626 7058
all 7059
all 7060
= 6931 636
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 633 7066
imp 7067 89
imp 862 7068
imp 855 7069
imp 7061 7070
all 7071
all 7072
all 7073
all 7074
all 7075
spec 871 354 1529
spec 7076 137 7077
spec 7049 122 7078
spec 7022 17 7079
spec 6983 3906 7080
spec 6959 5 7081
spec 6930 1 7082
mp 6915 7083 1529
mp 6459 7084 1529
mp 353 7085 1529
mp 6506 6914 7086
mp 6802 6856 7087
intro 7088
= 25 805
imp 7090 89
all 7091
imp 7092 89
imp 3000 1613
imp 131 7094
spec 220 5 1529
spec 7095 634 7096
spec 1867 634 1868
mp 6459 7098 1529
mp 7093 7097 7099
mp 6783 7100 1529
mp 6787 7089 7101
mp 4886 1529 7102
intro 7103
* 17 6579
s 7105
+ 7106 1
* 4047 137
s 7108
= 7107 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 7105
= 354 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
subst 1209 5 634 1529 2065
s 6535
* 7124 137
s 7125
= 6582 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 6580
= 354 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
* 6455 122
s 7140
= 7 7141
imp 7142 89
all 7143
imp 7144 89
* 1 7141
+ 7146 5
= 137 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
= 3907 7141
imp 7155 89
all 7156
imp 7157 89
+ 7146 634
= 137 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7158 7164
imp 7165 89
+ 6455 1
* 6535 137
s 7168
= 7167 7169
imp 7170 89
all 7171
imp 7172 89
* 1 7169
+ 7174 805
= 354 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7173 7180
imp 7181 89
= 7 7169
imp 7183 89
all 7184
imp 7185 89
+ 7174 5
= 354 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7186 7192
imp 7193 89
= 634 1
imp 7194 7195
imp 7182 7196
* 6626 354
s 7198
= 179 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 17
= 627 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
= 7 7199
imp 7213 89
all 7214
imp 7215 89
+ 7204 5
= 627 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7216 7222
imp 7223 89
imp 7224 114
imp 7212 7225
all 7226
= 179 6862
imp 7228 89
all 7229
imp 7230 89
+ 6867 17
= 634 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7231 7237
imp 7238 89
imp 6875 114
imp 7239 7240
all 7241
all 7242
= 805 581
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 579 7248
imp 7249 89
= 805 732
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 731 7255
imp 7256 89
imp 7257 114
imp 7250 7258
all 7259
all 7260
all 7261
spec 745 122 1529
spec 7262 17 7263
spec 7243 634 7264
spec 7227 627 7265
spec 7197 1 7266
* 6455 354
s 7268
= 3907 7269
imp 7270 89
all 7271
imp 7272 89
* 1 7269
+ 7274 634
= 627 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
= 7167 6455
imp 7283 89
all 7284
imp 7285 89
+ 6535 1
= 7287 6535
imp 7288 89
all 7289
imp 7290 89
* 6535 627
s 7292
= 7 7293
imp 7294 89
all 7295
imp 7296 89
* 1 7293
+ 7298 5
= 634 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
imp 7306 7194
imp 7291 7307
spec 6845 634 1529
spec 7308 627 7309
spec 102 3906 1529
mp 7286 7310 7311
mp 7282 7312 1529
mp 7166 7267 7313
= 179 544
imp 7315 89
all 7316
imp 7317 89
* 1 544
+ 7319 17
= 354 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
subst 7327 5 634 1529 1529
mp 7154 7314 7328
subst 7139 627 1 7329 1529
subst 7122 634 5 7123 7330
mp 4886 1529 7331
intro 7332
mp 6783 7104 7333
intro 7334
dne 7335
intro 7336
intro 7337
gen 7338
gen 7339
mp 6462 1529 7340
mp 6481 7341 1529
intro 7342
mp 6484 6781 7343
intro 7344
mp 6487 6724 7345
intro 7346
mp 6722 6723 7347
intro 7348
intro 7349
mp 6510 1529 1529
intro 7351
intro 7352
mp 6512 1529 7353
intro 7354
dne 7355
mp 6510 7350 7356
intro 7357
mp 6481 1529 1529
intro 7359
intro 7360
mp 6512 1529 7361
intro 7362
dne 7363
mp 6481 7358 7364
intro 7365
mp 6513 7366 1529
mp 6681 1529 7367
intro 7368
gen 7369
mp 6515 1529 7370
intro 7371
dne 7372
mp 6625 1529 7373
intro 7374
gen 7375
mp 6518 6578 7376
intro 7377
dne 7378
intro 7379
mp 794 1529 1529
intro 7381
intro 7382
mp 893 1529 7383
intro 7384
dne 7385
mp 794 7380 7386
intro 7387
mp 891 1529 1529
intro 7389
intro 7390
mp 893 1529 7391
intro 7392
dne 7393
mp 891 7388 7394
intro 7395
mp 894 1529 1529
intro 7397
intro 7398
mp 896 1529 7399
intro 7400
dne 7401
mp 894 7396 7402
intro 7403
mp 334 1529 1529
intro 7405
intro 7406
mp 896 1529 7407
intro 7408
dne 7409
mp 334 7404 7410
intro 7411
mp 897 7412 1529
mp 6493 1529 7413
intro 7414
gen 7415
mp 899 1529 7416
intro 7417
dne 7418
mp 6454 1529 7419
intro 7420
gen 7421
mp 902 1529 7422
intro 7423
dne 7424
intro 7425
gen 7426
gen 7427
gen 7428
mp 946 6427 7429
intro 7430
* 238 634
s 7432
= 7 7433
imp 7434 89
all 7435
imp 7436 89
* 1 7433
+ 7438 5
= 805 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7437 7444
imp 7445 89
imp 7446 89
all 7447
imp 847 89
all 7449
imp 7450 89
= 6579 346
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 344 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
all 7461
spec 462 627 1529
spec 7462 354 7463
spec 7451 5 7464
= 179 7433
imp 7466 89
all 7467
imp 7468 89
+ 7438 17
= 805 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7469 7475
imp 7476 89
* 676 805
s 7478
= 7 7479
imp 7480 89
all 7481
imp 7482 89
* 1 7479
+ 7484 5
= 838 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7483 7490
imp 7491 89
= 179 507
imp 7493 89
all 7494
imp 7495 89
* 1 507
+ 7497 17
= 627 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7496 7503
imp 7504 89
= 7 507
imp 7506 89
all 7507
imp 7508 89
+ 7497 5
= 627 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7509 7515
imp 7516 89
* 676 627
s 7518
= 179 7519
imp 7520 89
all 7521
imp 7522 89
* 1 7519
+ 7524 17
= 634 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7523 7530
imp 7531 89
= 7 7519
imp 7533 89
all 7534
imp 7535 89
+ 7524 5
= 634 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7544 114
imp 7532 7545
* 678 634
s 7547
= 179 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 17
= 805 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
= 7 7548
imp 7562 89
all 7563
imp 7564 89
+ 7553 5
= 805 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 114
imp 7561 7574
all 7575
* 238 805
s 7577
= 179 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 17
= 838 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
= 7 7578
imp 7592 89
all 7593
imp 7594 89
+ 7583 5
= 838 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7595 7601
imp 7602 89
imp 7603 114
imp 7591 7604
all 7605
all 7606
= 6579 581
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 579 7612
imp 7613 89
= 6579 732
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 731 7619
imp 7620 89
imp 7621 114
imp 7614 7622
all 7623
all 7624
all 7625
spec 745 354 1529
spec 7626 137 7627
spec 7607 17 7628
spec 7576 1 7629
spec 7546 5 7630
= 677 354
imp 7632 89
all 7633
imp 7634 89
imp 7492 7544
imp 7635 7636
imp 798 6952
all 7638
spec 7639 17 1529
spec 7637 1 7640
mp 3364 7641 1529
mp 7446 7642 1529
mp 7517 7631 7643
mp 7505 7644 1529
subst 7492 1 5 7645 1529
mp 7477 1529 7646
intro 7647
gen 7648
mp 7448 7465 7649
intro 7650
dne 7651
intro 7652
intro 7653
intro 7654
gen 7655
gen 7656
gen 7657
gen 7658
gen 7659
gen 7660
gen 7661
mp 872 7431 7662
intro 7663
imp 487 429
imp 230 7665
all 7666
+ 354 17
+ 7668 1
= 7669 5
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7667 7674
imp 7675 89
imp 7676 89
imp 230 7677
imp 7678 89
imp 7679 89
all 7680
+ 627 122
+ 7682 1
= 7683 5
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 432 7688
imp 7689 89
imp 7690 89
imp 230 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
spec 442 123 1529
spec 7696 5 7697
= 677 4787
imp 7699 89
all 7700
imp 7701 89
+ 4792 137
= 17 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 847 353
imp 4782 7711
all 7712
all 7713
imp 7714 89
imp 7710 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 814 765
imp 798 7724
all 7725
all 7726
imp 7727 89
all 7728
= 8 354
imp 7730 89
all 7731
imp 7732 89
imp 7733 429
imp 230 7734
all 7735
= 3218 5
imp 7737 89
all 7738
imp 7739 89
imp 847 765
imp 4782 7741
all 7742
all 7743
imp 7744 89
all 7745
imp 7746 89
imp 7740 7747
imp 7736 7748
imp 230 7749
= 6011 5
imp 7751 89
all 7752
imp 7753 89
imp 6951 765
imp 626 7755
all 7756
all 7757
imp 7758 89
all 7759
imp 7760 89
imp 7754 7761
imp 432 7762
imp 230 7763
all 7764
= 6066 5
imp 7766 89
all 7767
imp 7768 89
= 6631 636
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 633 7774
imp 7775 89
imp 7776 765
imp 626 7777
all 7778
all 7779
imp 7780 89
all 7781
imp 7782 89
imp 7769 7783
imp 432 7784
imp 230 7785
all 7786
all 7787
spec 778 137 1529
spec 7788 122 7789
spec 7765 17 7790
spec 7750 1 7791
mp 230 7792 1529
mp 7667 7793 1529
= 3108 7668
imp 7795 89
all 7796
imp 7797 89
= 3218 7682
imp 7799 89
all 7800
imp 7801 89
imp 7687 7740
imp 7802 7803
= 6011 17
imp 7805 89
all 7806
imp 7807 89
imp 118 7754
imp 7808 7809
all 7810
spec 135 137 1529
spec 7811 5400 7812
spec 7804 1 7813
= 5400 5400
spec 7796 5 1529
refl 5400
law 7817
mp 7815 7816 7818
intro 7819
mp 7798 7814 7820
mp 7673 7821 1529
mp 4515 7794 7822
* 904 5
s 7824
= 2726 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 354
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
imp 6951 353
imp 6787 7839
all 7840
all 7841
imp 7842 89
imp 7838 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
s 3599
= 677 7852
imp 7853 89
all 7854
imp 7855 89
* 1 7852
+ 7857 137
= 5 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7856 7863
imp 7864 89
= 137 6499
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 6497 7870
imp 7871 89
= 122 6499
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 6497 7877
imp 7878 89
imp 7872 7879
imp 4782 7880
all 7881
all 7882
imp 7883 89
imp 7865 7884
imp 7885 89
imp 7886 89
all 7887
imp 7733 539
imp 230 7889
all 7890
= 8 627
imp 7892 89
all 7893
imp 7894 89
imp 7895 612
imp 230 7896
all 7897
* 904 137
s 7899
= 179 7900
imp 7901 89
all 7902
imp 7903 89
* 1 7900
+ 7905 17
= 5 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7904 7911
imp 7912 89
= 354 636
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 633 7918
imp 7919 89
imp 7920 650
imp 6787 7921
all 7922
all 7923
imp 7924 89
imp 7913 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 425 7930
imp 7898 7931
imp 281 7932
imp 425 491
imp 230 7934
all 7935
= 5 7498
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7496 7941
imp 7942 89
= 627 807
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 804 7948
imp 7949 89
= 122 807
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 804 7955
imp 7956 89
imp 7950 7957
imp 626 7958
all 7959
all 7960
imp 7961 89
imp 7943 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 487 7967
imp 7936 7968
imp 483 7969
all 7970
spec 666 1 1529
spec 665 5 7972
spec 7971 122 7973
spec 7933 17 7974
mp 308 7975 1529
mp 7891 7976 1529
= 7683 17
imp 7978 89
all 7979
imp 7980 89
= 123 7682
imp 7982 89
all 7983
imp 7984 89
+ 634 137
= 138 7986
imp 7987 89
all 7988
imp 7989 89
+ 7986 1
= 7991 5
imp 7992 89
all 7993
imp 7994 89
imp 7995 750
imp 7990 7996
spec 4518 7668 4519
spec 7997 5 7998
+ 17 354
= 8000 7668
spec 7983 354 1529
spec 5811 354 5812
mp 8001 8002 8003
intro 8004
mp 7985 7999 8005
mp 7981 8006 1529
mp 127 7977 8007
* 3906 5
s 8009
= 2743 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 627
= 17 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
= 179 838
imp 8024 89
all 8025
imp 8026 89
imp 6974 353
imp 8027 8028
all 8029
all 8030
imp 8031 89
imp 8023 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
spec 8038 1 1529
imp 847 7879
imp 4782 8042
all 8043
all 8044
imp 8045 89
imp 7865 8046
imp 8047 89
spec 7846 17 1529
mp 7865 1529 1529
= 780 805
imp 8051 89
all 8052
imp 8053 89
= 354 6868
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 6866 8059
imp 8060 89
= 137 6868
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 6866 8066
imp 8067 89
imp 8061 8068
imp 8054 8069
= 354 807
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 804 8075
imp 8076 89
imp 7950 8077
imp 8027 8078
all 8079
spec 8080 5 1529
spec 8070 1 8081
mp 4782 8082 1529
* 238 838
s 8084
= 7 8085
imp 8086 89
all 8087
imp 8088 89
* 1 8085
+ 8090 5
= 6579 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8089 8096
imp 8097 89
imp 8098 8061
imp 8054 8099
imp 6974 7950
imp 8027 8101
all 8102
spec 8103 5 1529
spec 8100 1 8104
mp 4782 8105 1529
mp 847 8106 1529
mp 7872 8083 8107
intro 8108
intro 8109
gen 8110
gen 8111
mp 8045 8050 8112
intro 8113
mp 8048 8049 8114
intro 8115
mp 7848 8041 8116
intro 8117
intro 8118
mp 7883 1529 1529
intro 8120
intro 8121
mp 7885 1529 8122
intro 8123
dne 8124
mp 7883 8119 8125
intro 8126
intro 8050
intro 8128
mp 7885 1529 8129
intro 8130
dne 8131
mp 7865 8127 8132
intro 8133
mp 7886 8134 1529
mp 8040 1529 8135
intro 8136
gen 8137
mp 7888 8008 8138
intro 8139
dne 8140
mp 7851 1529 8141
intro 8142
gen 8143
mp 7729 7823 8144
intro 8145
dne 8146
intro 8147
mp 7673 1529 1529
intro 8149
intro 8150
mp 7675 1529 8151
intro 8152
dne 8153
mp 7673 8148 8154
intro 8155
mp 7667 1529 1529
intro 8157
intro 8158
mp 7675 1529 8159
intro 8160
dne 8161
mp 7667 8156 8162
intro 8163
mp 7676 1529 1529
intro 8165
intro 8166
mp 7678 1529 8167
intro 8168
dne 8169
mp 7676 8164 8170
intro 8171
mp 230 1529 1529
intro 8173
intro 8174
mp 7678 1529 8175
intro 8176
dne 8177
mp 230 8172 8178
intro 8179
mp 7679 8180 1529
mp 7723 1529 8181
intro 8182
gen 8183
mp 7681 7698 8184
intro 8185
dne 8186
gen 8187
gen 8188
gen 8189
gen 8190
mp 831 7664 8191
intro 8192
= 179 137
imp 8194 89
all 8195
imp 8196 89
imp 814 7879
imp 8197 8198
all 8199
all 8200
imp 8201 89
all 8202
imp 8203 89
imp 425 8204
all 8205
spec 8205 5 1529
mp 3086 8207 3134
intro 8208
= 179 676
imp 8210 89
all 8211
imp 8212 89
imp 8213 8198
all 8214
all 8215
imp 8216 89
all 8217
imp 8218 89
imp 260 8219
imp 8205 8220
all 8221
= 2 17
imp 8223 89
all 8224
imp 8225 89
imp 338 766
all 8227
all 8228
imp 8229 89
all 8230
imp 8231 89
imp 8226 8232
ind 8205
= 0 346
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 344 8239
imp 8240 89
imp 6506 8241
imp 338 8242
all 8243
all 8244
spec 8230 0 1529
= 780 0
imp 8247 89
all 8248
imp 8249 89
imp 107 1613
imp 8250 8251
spec 2921 0 2922
spec 8252 5 8253
mp 338 8254 1529
spec 107 5 1529
mp 8226 8255 8256
mp 3421 3422 8257
intro 8258
dne 8259
intro 8260
intro 8261
gen 8262
gen 8263
mp 8245 8246 8264
intro 8265
intro 8266
mp 8233 8234 8267
mp 425 1529 1529
= 179 678
imp 8270 89
all 8271
imp 8272 89
imp 847 650
imp 8273 8274
all 8275
all 8276
imp 8277 89
all 8278
imp 8279 89
imp 6875 89
all 8281
imp 814 89
all 8283
imp 8284 89
= 838 346
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 344 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
all 8295
spec 462 354 1529
spec 8296 137 8297
spec 8285 5 8298
imp 6951 7957
imp 908 8300
all 8301
all 8302
imp 8303 89
all 8304
imp 8305 89
* 676 354
s 8307
= 179 8308
imp 8309 89
all 8310
imp 8311 89
* 1 8308
+ 8313 17
= 5 8314
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 8312 8319
imp 8320 89
imp 8077 7957
imp 798 8322
all 8323
all 8324
imp 8325 89
imp 8321 8326
imp 8327 89
imp 8328 89
all 8329
= 226 354
imp 8331 89
all 8332
imp 8333 89
imp 7733 1758
imp 230 8335
all 8336
* 678 627
s 8338
= 179 8339
imp 8340 89
all 8341
imp 8342 89
* 1 8339
+ 8344 17
= 5 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
= 627 840
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 837 8357
imp 8358 89
= 122 840
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 837 8364
imp 8365 89
imp 8359 8366
imp 4782 8367
all 8368
all 8369
imp 8370 89
imp 8352 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 7733 8376
imp 8337 8377
imp 8334 8378
= 226 627
imp 8380 89
all 8381
imp 8382 89
imp 425 4852
imp 230 8384
all 8385
= 5 7470
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 7469 8391
imp 8392 89
= 634 6944
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 6942 8398
imp 8399 89
= 122 6944
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 6942 8405
imp 8406 89
imp 8400 8407
imp 626 8408
all 8409
all 8410
imp 8411 89
imp 8393 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 7895 8417
imp 8386 8418
imp 8383 8419
all 8420
= 805 636
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 633 8426
imp 8427 89
imp 8428 650
imp 626 8429
all 8430
all 8431
imp 8432 89
imp 622 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 425 8438
imp 615 8439
imp 281 8440
all 8441
all 8442
spec 666 5 1529
spec 8443 122 8444
spec 8421 17 8445
spec 8379 1 8446
mp 483 8447 1529
= 8 634
imp 8449 89
all 8450
imp 8451 89
imp 8452 1758
imp 230 8453
spec 8454 1 1529
mp 230 8455 1529
= 138 627
imp 8457 89
all 8458
imp 8459 89
= 25 354
imp 8461 89
all 8462
imp 8463 89
imp 4515 118
imp 8464 8465
spec 135 1 1529
spec 134 122 8467
spec 8466 354 8468
mp 487 8469 1529
mp 8460 8470 1529
mp 7895 8456 8471
intro 8472
intro 8473
gen 8474
mp 494 8448 8475
= 6011 137
imp 8477 89
all 8478
imp 8479 89
imp 7769 118
imp 7093 8481
spec 134 627 8467
spec 8482 122 8483
* 676 634
s 8485
= 7 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 5
= 805 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
= 8 805
imp 8500 89
all 8501
imp 8502 89
imp 8499 8503
= 8 838
imp 8505 89
all 8506
imp 8507 89
imp 847 8508
all 8509
= 8 6579
imp 8511 89
all 8512
imp 8513 89
imp 7458 8514
all 8515
all 8516
spec 671 627 1529
spec 8517 354 8518
spec 8510 17 8519
spec 8504 1 8520
mp 6875 8521 1529
mp 8452 8484 8522
mp 8480 8523 1529
mp 487 8476 8524
imp 6974 8366
imp 6315 8526
all 8527
all 8528
imp 8529 89
all 8530
imp 8531 89
spec 8530 1 1529
= 5 354
imp 8534 89
= 780 634
imp 8536 89
all 8537
imp 8538 89
= 627 7596
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 7595 8544
imp 8545 89
= 137 7596
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 7595 8551
imp 8552 89
imp 8546 8553
imp 8539 8554
= 354 6944
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 6942 8560
imp 8561 89
imp 8400 8562
imp 6787 8563
all 8564
spec 8565 5 1529
spec 8555 1 8566
mp 798 8567 1529
* 238 6579
s 8569
= 7 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 5
= 6631 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
imp 8583 8546
imp 8539 8584
imp 6998 8400
imp 6787 8586
all 8587
spec 8588 5 1529
spec 8585 1 8589
mp 798 8590 1529
mp 6951 8591 1529
mp 8077 8568 8592
intro 8593
= 25 627
imp 8595 89
all 8596
imp 8597 89
spec 7095 354 7096
spec 1867 354 1868
mp 908 8600 1529
mp 8598 8599 8601
mp 8535 8602 1529
mp 798 8594 8603
mp 7957 1529 8604
intro 8605
* 6 805
s 8607
= 179 8608
imp 8609 89
all 8610
imp 8611 89
* 1 8608
+ 8613 17
= 137 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
subst 1209 5 354 1529 2065
* 904 838
s 8623
= 7 8624
imp 8625 89
all 8626
imp 8627 89
* 1 8624
+ 8629 5
= 6579 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8628 8635
imp 8636 89
* 3906 805
s 8638
= 7 8639
imp 8640 89
all 8641
imp 8642 89
* 1 8639
+ 8644 5
= 137 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8643 8650
imp 8651 89
= 677 8624
imp 8653 89
all 8654
imp 8655 89
+ 8629 137
= 6579 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8656 8662
imp 8663 89
* 3906 6579
s 8665
= 2726 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 354
= 6631 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
= 7 8666
imp 8680 89
all 8681
imp 8682 89
+ 8671 5
= 6631 8684
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 8683 8689
imp 8690 89
= 137 1
imp 8691 8692
imp 8679 8693
* 6455 6631
s 8695
= 179 8696
imp 8697 89
all 8698
imp 8699 89
* 1 8696
+ 8701 17
= 6931 8702
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
imp 8700 8707
imp 8708 89
= 7 8696
imp 8710 89
all 8711
imp 8712 89
+ 8701 5
= 6931 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8713 8719
imp 8720 89
imp 8721 114
imp 8709 8722
all 8723
* 238 6931
s 8725
= 179 8726
imp 8727 89
all 8728
imp 8729 89
* 1 8726
+ 8731 17
= 7029 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8730 8737
imp 8738 89
= 7 8726
imp 8740 89
all 8741
imp 8742 89
+ 8731 5
= 7029 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8743 8749
imp 8750 89
imp 8751 114
imp 8739 8752
all 8753
all 8754
= 7050 581
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 579 8760
imp 8761 89
= 7050 732
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 731 8767
imp 8768 89
imp 8769 114
imp 8762 8770
all 8771
all 8772
all 8773
spec 745 838 1529
spec 8774 805 8775
spec 8755 354 8776
spec 8724 122 8777
spec 8694 1 8778
mp 8664 8779 1529
mp 8637 8780 1529
subst 8652 122 1 8781 1529
intro 8782
* 6 6579
s 8784
= 179 8785
imp 8786 89
all 8787
imp 8788 89
* 1 8785
+ 8790 17
= 6631 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 8789 8796
imp 8797 89
refl 354
law 8799
subst 4853 354 5 8622 8800
subst 8798 5 354 8801 1529
mp 8637 8783 8802
subst 8621 354 5 8622 8803
mp 7957 1529 8804
intro 8805
mp 8535 8606 8806
intro 8807
dne 8808
intro 8809
intro 8810
gen 8811
gen 8812
mp 8303 8533 8813
intro 8814
intro 8815
mp 8325 1529 1529
intro 8817
intro 8818
mp 8327 1529 8819
intro 8820
dne 8821
mp 8325 8816 8822
intro 8823
mp 8321 1529 1529
intro 8825
intro 8826
mp 8327 1529 8827
intro 8828
dne 8829
mp 8321 8824 8830
intro 8831
mp 8328 8832 1529
mp 8532 1529 8833
intro 8834
gen 8835
mp 8330 8525 8836
intro 8837
dne 8838
mp 8306 1529 8839
intro 8840
gen 8841
mp 8282 8299 8842
intro 8843
dne 8844
mp 8280 1529 8845
intro 8846
gen 8847
mp 8203 8269 8848
intro 8849
dne 8850
intro 8851
imp 196 118
imp 4105 8853
spec 134 203 8467
spec 8854 17 8855
spec 112 1 1529
mp 112 8856 8857
mp 260 8858 1529
mp 425 8852 8859
intro 8860
intro 8861
gen 8862
mp 8222 8268 8863
mp 8206 8209 8864
intro 8865
intro 8866
intro 8867
gen 8868
gen 8869
gen 8870
gen 8871
mp 779 8193 8872
intro 8873
+ 589 5
= 8875 354
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 731 8880
imp 8881 89
+ 589 17
= 8883 354
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 579 8888
imp 8889 89
= 780 8308
imp 8891 89
all 8892
imp 8893 89
* 8308 1
+ 8895 122
= 8896 627
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8894 8901
imp 8902 89
= 7 8308
imp 8904 89
all 8905
imp 8906 89
+ 8895 5
= 8908 627
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8907 8913
imp 8914 89
imp 8915 2999
imp 8903 8916
* 8339 1
+ 8918 17
= 8919 634
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8343 8924
imp 8925 89
= 7 8339
imp 8927 89
all 8928
imp 8929 89
+ 8918 5
= 8931 634
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8930 8936
imp 8937 89
imp 8938 114
imp 8926 8939
all 8940
= 702 805
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 701 8946
imp 8947 89
= 244 805
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 242 8953
imp 8954 89
imp 8955 114
imp 8948 8956
all 8957
all 8958
spec 721 137 1529
spec 8959 339 8960
spec 8941 5 8961
spec 8917 1 8962
+ 8313 5
= 627 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8907 8969
imp 8970 89
imp 8971 8915
* 629 1
+ 8973 5
= 8974 634
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 633 8979
imp 8980 89
imp 643 8981
all 8982
= 805 346
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 344 8988
imp 8989 89
= 445 805
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 344 8995
imp 8996 89
imp 8990 8997
all 8998
all 8999
spec 726 137 1529
spec 9000 122 9001
spec 8983 17 9002
spec 8972 5 9003
mp 588 9004 1529
mp 8890 8963 9005
spec 8972 1 9003
mp 739 9007 1529
mp 8882 9006 9008
intro 9009
intro 9010
gen 9011
gen 9012
gen 9013
gen 9014
gen 9015
mp 746 8874 9016
intro 9017
mp 344 1529 1529
intro 9019
intro 9020
mp 352 1529 9021
intro 9022
dne 9023
mp 344 1529 9024
mp 350 1529 1529
intro 9026
intro 9027
mp 352 1529 9028
intro 9029
dne 9030
spec 8885 1 1529
* 547 5
+ 9033 17
= 9034 1
refl 137
law 9036
subst 4757 137 346 1529 9037
= 9034 42
= 589 580
spec 66 340 1529
spec 9040 1 9041
refl 445
law 9043
subst 9039 444 345 9042 9044
subst 9035 346 137 9038 9045
mp 446 9032 9046
intro 9047
mp 8887 1529 9048
intro 9049
gen 9050
mp 349 9031 9051
intro 9052
dne 9053
mp 449 9025 9054
intro 9055
intro 9056
gen 9057
gen 9058
gen 9059
gen 9060
mp 727 9018 9061
intro 9062
imp 688 89
all 9064
= 122 17
+ 683 17
= 684 9067
= 3844 5451
= 137 122
imp 9069 9070
= 5482 13
= 354 5
imp 9072 9073
all 9074
spec 46 122 1529
spec 9075 17 9076
spec 9071 683 9077
+ 2808 137
= 9079 1
= 627 1
* 678 1
+ 9082 122
+ 2808 122
= 9083 9084
imp 425 2999
imp 131 9086
spec 224 5 1529
spec 9087 1 9088
= 780 678
imp 9090 89
all 9091
imp 9092 89
= 677 904
imp 9094 89
all 9095
imp 9096 89
+ 4786 122
= 9098 627
+ 9082 137
= 9100 627
imp 9101 214
imp 9099 9102
imp 9097 9103
= 2726 3906
imp 9105 89
all 9106
imp 9107 89
+ 7824 137
= 9109 634
* 904 1
+ 9111 354
= 9112 634
imp 9113 214
imp 9110 9114
imp 9108 9115
all 9116
= 2743 6455
imp 9118 89
all 9119
imp 9120 89
+ 8009 354
= 9122 805
* 3906 1
+ 9124 17
= 9125 805
imp 9126 214
imp 9123 9127
imp 9121 9128
all 9129
all 9130
= 677 6535
imp 9132 89
all 9133
imp 9134 89
* 6455 5
+ 9136 122
= 9137 838
* 6455 1
+ 9139 17
= 9140 838
imp 9141 214
imp 9138 9142
imp 9135 9143
all 9144
all 9145
all 9146
= 684 6579
= 687 6579
imp 9149 214
imp 9148 9150
imp 682 9151
all 9152
all 9153
all 9154
all 9155
spec 696 354 1529
spec 9156 137 9157
spec 9147 17 9158
spec 9131 122 9159
spec 9117 1 9160
spec 9104 5 9161
mp 9093 9162 1529
mp 688 9163 1529
mp 685 9164 1529
mp 118 9089 9165
= 2726 904
imp 9167 89
all 9168
imp 9169 89
= 9079 627
= 9083 627
imp 9172 425
imp 9171 9173
imp 9170 9174
= 2743 3906
imp 9176 89
all 9177
imp 9178 89
+ 7824 354
= 9180 634
+ 9111 137
= 9182 634
imp 9183 214
imp 9181 9184
imp 9179 9185
all 9186
= 3907 6455
imp 9188 89
all 9189
imp 9190 89
+ 8009 627
= 9192 805
imp 9193 9127
imp 9191 9194
all 9195
all 9196
spec 9147 122 9158
spec 9197 17 9198
spec 9187 5 9199
spec 9175 1 9200
mp 682 9201 1529
mp 685 9202 1529
mp 688 9203 1529
mp 214 9166 9204
subst 1209 5 1 9205 2065
subst 1122 1 5 9206 1816
refl 9067
law 9208
subst 9085 5 1 9207 9209
= 1 9098
refl 687
law 9212
subst 9211 687 354 1529 9213
subst 9081 687 9067 9210 9214
subst 9080 354 9067 9215 1529
mp 9068 9078 9216
mp 9066 1529 9217
intro 9218
gen 9219
mp 9065 1529 9220
intro 9221
dne 9222
mp 37 1529 9223
intro 9224
gen 9225
mp 705 1529 9226
intro 9227
dne 9228
intro 9229
mp 713 1529 1529
intro 9231
intro 9232
mp 715 1529 9233
intro 9234
dne 9235
mp 713 9230 9236
intro 9237
mp 242 1529 1529
intro 9239
intro 9240
mp 715 1529 9241
intro 9242
dne 9243
mp 242 9238 9244
intro 9245
mp 716 9246 1529
intro 9247
mp 706 1529 1529
intro 9249
intro 9250
mp 708 1529 9251
intro 9252
dne 9253
mp 706 9248 9254
intro 9255
mp 701 1529 1529
intro 9257
intro 9258
mp 708 1529 9259
intro 9260
dne 9261
mp 701 9256 9262
intro 9263
mp 709 9264 1529
intro 9265
intro 9266
gen 9267
gen 9268
gen 9269
gen 9270
mp 722 9063 9271
intro 9272
s 9079
+ 9274 1
= 9275 9079
imp 9276 89
all 9277
imp 9278 89
spec 191 684 1529
+ 9098 1
= 9281 9079
imp 9282 89
all 9283
imp 9284 89
= 9275 9098
imp 9286 89
all 9287
imp 9288 89
* 904 122
+ 9290 354
s 9291
+ 9292 1
+ 2821 137
= 9293 9294
imp 9295 89
all 9296
imp 9297 89
+ 9294 1
= 9299 5
imp 9300 89
all 9301
imp 9302 89
= 9293 5
imp 9304 89
all 9305
imp 9306 89
imp 9303 9307
imp 9298 9308
* 3906 137
+ 9310 627
s 9311
+ 9312 1
= 9313 17
imp 9314 89
all 9315
imp 9316 89
= 9313 5
imp 9318 89
all 9319
imp 9320 89
imp 118 9321
imp 9317 9322
all 9323
s 684
spec 135 9325 1529
spec 9324 687 9326
spec 9309 684 9327
+ 2808 678
+ 9329 1
= 9330 9098
imp 9331 89
all 9332
imp 9333 89
= 9275 9329
imp 9335 89
all 9336
imp 9337 89
+ 9290 904
= 9293 9339
imp 9340 89
all 9341
imp 9342 89
+ 9339 1
= 9344 5
imp 9345 89
all 9346
imp 9347 89
imp 9348 9307
imp 9343 9349
+ 683 676
spec 9324 9351 9326
spec 9350 687 9352
+ 2808 676
+ 9354 1
= 9355 9329
imp 9356 89
all 9357
imp 9358 89
= 9275 9354
imp 9360 89
all 9361
imp 9362 89
+ 9290 678
= 9293 9364
imp 9365 89
all 9366
imp 9367 89
+ 9364 1
= 9369 5
imp 9370 89
all 9371
imp 9372 89
imp 9373 9307
imp 9368 9374
+ 683 238
spec 9324 9376 9326
spec 9375 9351 9377
= 9325 9376
= 9274 1
imp 9380 9307
spec 120 9325 1529
spec 9381 9376 9382
= 1 9354
addS 683 122
law 9385
refl 9376
law 9387
subst 9384 9376 9325 9386 9388
mp 9379 9383 9389
mp 9363 9378 9390
= 2809 2808
imp 9392 89
all 9393
imp 9394 89
+ 9290 1
= 9396 9290
imp 9397 89
all 9398
imp 9399 89
+ 9290 5
= 9369 9401
imp 9402 89
all 9403
imp 9404 89
imp 2740 9405
imp 9400 9406
+ 9310 1
= 9408 9310
imp 9409 89
all 9410
imp 9411 89
+ 9310 17
+ 9413 1
+ 9310 5
= 9414 9415
imp 9416 89
all 9417
imp 9418 89
imp 118 9419
imp 9412 9420
all 9421
+ 7268 1
= 9423 122
imp 9424 89
all 9425
imp 9426 89
+ 7268 17
+ 9428 1
= 9429 145
imp 9430 89
all 9431
imp 9432 89
imp 118 9433
imp 9427 9434
all 9435
all 9436
spec 154 683 1529
spec 9437 683 9438
spec 9422 238 9439
spec 9407 676 9440
spec 102 683 1529
mp 9395 9441 9442
mp 682 9443 1529
mp 9359 9391 9444
mp 9338 9353 9445
+ 4786 1
= 9447 9098
imp 9448 89
all 9449
imp 9450 89
= 9330 4786
imp 9452 89
all 9453
imp 9454 89
= 9344 2821
imp 9456 89
all 9457
imp 9458 89
= 2822 5
imp 9460 89
all 9461
imp 9462 89
imp 9463 9348
imp 9459 9464
+ 9310 3906
+ 9466 1
= 9467 17
imp 9468 89
all 9469
imp 9470 89
= 9467 5
imp 9472 89
all 9473
imp 9474 89
imp 118 9475
imp 9471 9476
all 9477
spec 135 9351 1529
spec 9478 686 9479
spec 9465 687 9480
* 678 178
+ 9482 1
= 9483 4786
imp 9484 89
all 9485
imp 9486 89
= 9330 9482
imp 9488 89
all 9489
imp 9490 89
* 904 238
= 9344 9492
imp 9493 89
all 9494
imp 9495 89
+ 9492 1
= 9497 5
imp 9498 89
all 9499
imp 9500 89
imp 9501 9348
imp 9496 9502
* 676 6
spec 9478 9504 9479
spec 9503 686 9505
= 9351 9504
= 9329 1
imp 9508 9348
spec 120 9351 1529
spec 9509 9504 9510
= 1 9482
mulS 676 5
law 9513
refl 9504
law 9515
subst 9512 9504 9351 9514 9516
mp 9507 9511 9517
mp 9491 9506 9518
= 2726 678
imp 9520 89
all 9521
imp 9522 89
= 2743 904
imp 9524 89
all 9525
imp 9526 89
= 9497 7824
imp 9528 89
all 9529
imp 9530 89
imp 1613 9531
imp 9527 9532
= 3907 3906
imp 9534 89
all 9535
imp 9536 89
= 3913 8009
imp 9538 89
all 9539
imp 9540 89
imp 118 9541
imp 9537 9542
all 9543
= 7167 122
imp 9545 89
all 9546
imp 9547 89
* 6455 17
+ 9549 1
= 9550 158
imp 9551 89
all 9552
imp 9553 89
imp 118 9554
imp 9548 9555
all 9556
all 9557
spec 167 676 1529
spec 9558 676 9559
spec 9544 6 9560
spec 9533 1 9561
spec 102 676 1529
mp 9523 9562 9563
mp 196 9564 1529
mp 9487 9519 9565
mp 9455 9481 9566
= 687 687
spec 9449 17 1529
mp 9568 9569 9213
intro 9570
mp 9451 9567 9571
mp 9334 9446 9572
mp 9289 9328 9573
= 687 684
= 9098 1
imp 9576 9303
spec 120 687 1529
spec 9577 684 9578
= 1 9079
refl 684
law 9581
subst 9580 684 354 1529 9582
subst 9576 354 684 9583 1529
mp 9575 9579 9584
mp 9285 9574 9585
mp 9279 9280 9586
intro 9587
mp 196 9588 4311
intro 9589
dne 9590
intro 9591
intro 9592
intro 9593
gen 9594
gen 9595
gen 9596
gen 9597
gen 9598
gen 9599
mp 697 9273 9600
intro 9601
imp 433 425
spec 216 5 1529
spec 9603 1 9604
mp 210 9605 1529
mp 214 4434 9606
imp 2999 131
spec 120 5 1529
spec 9608 1 9609
subst 1122 1 5 1529 1816
mp 114 9610 9611
mp 118 1529 9612
intro 9613
mp 1233 9607 9614
intro 9615
gen 9616
gen 9617
mp 675 9602 9618
intro 9619
+ 5 345
= 9621 137
spec 8462 345 1529
* 5 547
+ 17 9624
= 9625 1
spec 1906 345 1907
subst 9626 346 137 9038 9627
mp 9622 9623 9628
intro 9629
mp 8464 1529 9630
intro 9631
gen 9632
mp 349 9031 9633
intro 9634
dne 9635
intro 9636
gen 9637
gen 9638
gen 9639
gen 9640
mp 672 9620 9641
intro 9642
* 6 354
s 9644
* 9645 1
* 8308 17
s 9647
= 9646 9648
imp 9649 89
all 9650
imp 9651 89
imp 285 9652
all 9653
imp 9654 89
all 9655
imp 214 491
imp 230 9657
all 9658
* 6 627
s 9660
* 9661 1
* 6862 17
s 9663
= 9662 9664
imp 9665 89
all 9666
imp 9667 89
imp 260 9668
all 9669
imp 9670 89
all 9671
imp 9672 89
imp 9659 9673
imp 483 9674
spec 561 17 1529
spec 9675 5 9676
mp 281 9677 1529
mp 615 9678 1529
+ 8313 122
= 5 9680
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 8894 9685
imp 9686 89
imp 814 7957
imp 798 9688
all 9689
all 9690
imp 9691 89
imp 9687 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
s 9033
* 546 354
+ 9699 17
* 9698 9700
+ 354 9701
= 9702 581
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 579 9707
imp 9708 89
* 8339 122
s 9710
* 8338 634
+ 9712 137
* 9711 9713
+ 634 9714
= 9715 636
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 633 9720
imp 9721 89
imp 643 9722
imp 626 9723
all 9724
all 9725
imp 9726 89
imp 9709 9727
imp 9728 89
s 444
* 339 137
+ 9731 5
* 9730 9732
+ 137 9733
spec 9695 9734 1529
= 25 546
imp 9736 89
all 9737
imp 9738 89
spec 2925 339 2926
= 138 546
imp 9741 89
all 9742
imp 9743 89
= 25 137
imp 9745 89
all 9746
imp 9747 89
= 123 354
imp 9749 89
all 9750
imp 9751 89
imp 4515 131
imp 9752 9753
= 138 17
imp 9755 89
all 9756
imp 9757 89
imp 118 750
imp 9758 9759
all 9760
spec 135 5 1529
spec 9761 122 9762
spec 9754 339 9763
mp 9748 9764 1529
+ 6746 1
= 9766 546
imp 9767 89
all 9768
imp 9769 89
= 138 6746
imp 9771 89
all 9772
imp 9773 89
* 51 354
= 3108 9775
imp 9776 89
all 9777
imp 9778 89
+ 9775 1
= 9780 5
imp 9781 89
all 9782
imp 9783 89
imp 9784 4515
imp 9779 9785
= 3218 17
imp 9787 89
all 9788
imp 9789 89
imp 118 7740
imp 9790 9791
all 9792
spec 135 122 1529
spec 9793 3545 9794
spec 9786 339 9795
= 122 3545
imp 8692 4515
spec 120 122 1529
spec 9798 3545 9799
= 1 6746
spec 56 122 1529
refl 3545
law 9803
subst 9801 3545 122 9802 9804
mp 9797 9800 9805
mp 9774 9796 9806
= 226 238
imp 9808 89
all 9809
imp 9810 89
= 226 676
imp 9812 89
all 9813
imp 9814 89
= 9780 683
imp 9816 89
all 9817
imp 9818 89
imp 4515 9819
imp 9815 9820
= 226 678
imp 9822 89
all 9823
imp 9824 89
+ 1897 1
= 9826 4786
imp 9827 89
all 9828
imp 9829 89
imp 118 9830
imp 9825 9831
all 9832
= 9826 158
imp 9834 89
all 9835
imp 9836 89
imp 118 9837
imp 281 9838
all 9839
all 9840
spec 167 51 1529
spec 9841 178 9842
spec 9833 122 9843
spec 9821 122 9844
spec 236 17 1529
mp 9811 9845 9846
spec 102 122 1529
mp 3200 9847 9848
mp 9770 9807 9849
mp 9744 9765 9850
mp 9739 9740 9851
mp 579 1529 9852
* 1 9732
+ 9854 137
* 9855 340
+ 9856 5
= 9734 9857
spec 9704 9855 1529
s 589
* 9860 9700
+ 354 9861
* 1 9700
+ 9863 354
* 9864 547
+ 9865 17
= 9862 9866
s 8895
* 8307 627
+ 9869 5
* 9868 9870
+ 627 9871
* 1 9870
+ 9873 627
* 9874 8308
+ 9875 5
= 9872 9876
all 9877
s 8918
* 8338 17
+ 9880 5
* 9879 9881
+ 17 9882
* 1 9881
+ 9884 17
* 9885 8339
+ 9886 5
= 9883 9887
all 9888
all 9889
spec 574 339 1529
spec 9890 137 9891
spec 9878 5 9892
spec 9867 1 9893
mp 9858 9859 9894
intro 9895
mp 9706 9853 9896
intro 9897
mp 9709 1529 9898
= 8973 9714
imp 9900 89
all 9901
imp 9902 89
* 7433 1
= 9904 5
imp 9905 89
all 9906
imp 9907 89
+ 805 5
= 9909 7470
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 7469 9914
imp 9915 89
imp 9908 9916
imp 7477 9917
+ 9869 122
* 9648 9919
= 179 7479
imp 9921 89
all 9922
imp 9923 89
+ 7484 17
= 838 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9924 9930
imp 9931 89
* 7479 1
= 9933 5
imp 9934 89
all 9935
imp 9936 89
+ 838 5
= 9938 9925
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9924 9943
imp 9944 89
imp 9937 9945
imp 9932 9946
all 9947
= 179 8085
imp 9949 89
all 9950
imp 9951 89
+ 8090 17
= 6579 9953
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 9952 9958
imp 9959 89
* 8085 1
= 9961 5
imp 9962 89
all 9963
imp 9964 89
+ 6579 5
= 9966 9953
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9952 9971
imp 9972 89
imp 9965 9973
imp 9960 9974
all 9975
all 9976
= 6631 581
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 579 9982
imp 9983 89
+ 6631 5
= 9985 581
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 579 9990
imp 9991 89
imp 593 9992
imp 9984 9993
all 9994
all 9995
all 9996
spec 607 627 1529
spec 9997 354 9998
spec 9977 5 9999
spec 9948 1 10000
spec 9918 9920 10001
mp 643 10002 1529
= 8973 9711
imp 10004 89
all 10005
imp 10006 89
* 904 634
s 10008
* 10009 137
s 10010
= 9904 10011
imp 10012 89
all 10013
imp 10014 89
* 10011 5
= 9904 10016
imp 10017 89
all 10018
imp 10019 89
imp 10015 10020
= 9933 17
imp 10022 89
all 10023
imp 10024 89
= 9933 69
imp 10026 89
all 10027
imp 10028 89
imp 10025 10029
all 10030
spec 410 9645 1529
spec 10031 9648 10032
spec 10021 9919 10033
= 7 627
imp 10035 89
all 10036
imp 10037 89
* 6 634
s 10039
* 10040 1
= 10041 10011
imp 10042 89
all 10043
imp 10044 89
imp 10038 10045
spec 10046 5 1529
mp 626 10047 1529
mp 10007 10034 10048
mp 9903 10003 10049
intro 10050
intro 10051
gen 10052
gen 10053
mp 9726 9899 10054
intro 10055
mp 9729 9735 10056
intro 10057
mp 9697 1529 10058
intro 10059
gen 10060
mp 9656 9679 10061
intro 10062
dne 10063
intro 10064
intro 10065
intro 10066
gen 10067
gen 10068
gen 10069
gen 10070
mp 667 9643 10071
intro 10072
mp 579 1529 1529
intro 10074
intro 10075
mp 587 1529 10076
intro 10077
dne 10078
mp 579 1529 10079
mp 585 1529 1529
intro 10081
intro 10082
mp 587 1529 10083
intro 10084
dne 10085
= 5022 9680
imp 10087 89
all 10088
imp 10089 89
= 8895 17
imp 10091 89
all 10092
+ 634 122
+ 8344 137
= 10094 10095
imp 10096 89
all 10097
imp 10098 89
* 8 8308
+ 10100 122
= 5022 10101
spec 10097 8 1529
* 18 8339
+ 10104 137
= 5451 10105
* 5 8308
+ 10107 122
refl 627
law 10109
subst 4943 627 10108 1529 10110
* 17 8339
+ 10112 137
+ 10113 1
= 10114 10105
* 8339 5
= 1 10116
refl 8895
law 10118
subst 10117 8895 17 1529 10119
subst 1534 17 8895 10120 1955
+ 10113 10116
= 10122 1
* 137 354
* 1 10124
* 5 10124
+ 355 122
+ 10126 10127
+ 5 10128
+ 5364 10129
+ 10125 10130
+ 1 10131
= 1 10105
= 10105 1
+ 10126 355
+ 5 10135
+ 5364 10136
+ 10125 10137
+ 1 10138
+ 10139 122
* 354 627
* 5 10141
* 17 10141
+ 10143 5474
+ 17 10144
+ 5372 10145
+ 10142 10146
+ 5 10147
+ 10148 137
= 10149 1
+ 10138 122
+ 1 10151
+ 10147 137
+ 5 10153
= 10154 8
= 10153 1
+ 10137 122
+ 10125 10157
+ 10146 137
+ 10142 10159
+ 10142 1
= 10160 10161
= 10159 1
+ 10136 122
+ 5364 10164
+ 10145 137
+ 5372 10166
= 10167 5377
= 10166 1
+ 10135 122
+ 5 10170
+ 10144 137
+ 17 10172
= 10173 25
+ 10144 1
+ 10143 5480
= 10175 10176
* 627 634
* 122 10178
+ 10179 5
+ 10180 1
+ 10179 8
= 10181 10182
all 10183
spec 23 10126 1529
spec 10184 355 10185
spec 10177 122 10186
refl 10171
law 10188
subst 10174 10170 10128 10187 10189
+ 10145 1
+ 17 10175
= 10191 10192
+ 122 8
= 169 10194
all 10195
spec 23 5 1529
spec 10196 10135 10197
spec 10193 122 10198
subst 10169 10171 10129 10190 10199
refl 10165
law 10201
subst 10168 10164 10129 10200 10202
+ 10146 1
+ 5372 10191
= 10204 10205
spec 5446 10136 5447
spec 10206 122 10207
subst 10163 10165 10130 10203 10208
refl 10158
law 10210
subst 10162 10157 10130 10209 10211
+ 10147 1
+ 10142 10204
= 10213 10214
* 17 10178
+ 10216 5
+ 10217 1
+ 10216 8
= 10218 10219
all 10220
spec 23 10125 1529
spec 10221 10137 10222
spec 10215 122 10223
subst 10156 10158 10131 10212 10224
refl 10152
law 10226
subst 10155 10151 10131 10225 10227
+ 10148 1
+ 5 10213
= 10229 10230
spec 23 1 1529
spec 22 10138 10232
spec 10231 122 10233
subst 10150 10152 10132 10228 10234
= 10105 3844
= 10104 1
+ 10124 354
+ 51 10238
* 13 10239
+ 5 17
+ 10141 627
+ 51 10242
* 10241 10243
= 10244 1
+ 10125 5364
+ 1 10246
+ 10247 10136
+ 10142 5372
+ 5 10249
+ 10250 10145
= 10251 1
+ 10246 10136
+ 1 10253
+ 10249 10145
+ 5 10255
= 10256 8
+ 10249 1
+ 10142 5377
= 10258 10259
spec 10221 5364 10222
spec 10260 10136 10261
refl 10254
law 10263
subst 10257 10253 10138 10262 10264
+ 10250 1
+ 5 10258
= 10266 10267
spec 22 10246 10232
spec 10268 10136 10269
subst 10252 10254 10139 10265 10270
* 1 10239
* 5 10239
+ 10272 10273
* 5 10243
* 17 10243
+ 10275 10276
= 10277 1
+ 10247 10273
+ 10250 10276
= 10280 10266
= 10276 1
* 5 10238
+ 4173 10283
* 17 51
* 17 10242
+ 10285 10286
= 10287 1
+ 5 10283
+ 17 10286
= 10290 25
+ 10141 1
* 17 10292
+ 10143 70
= 10293 10294
* 122 8
+ 158 399
= 10296 10297
all 10298
spec 74 5 1529
spec 10299 10124 10300
spec 10295 354 10301
refl 10289
law 10303
subst 10291 10283 10135 10302 10304
+ 1 10286
= 10287 10306
refl 10284
law 10308
subst 10307 4173 5 3005 10309
subst 10288 10289 10136 10305 10310
* 17 226
+ 10285 70
= 10312 10313
spec 10299 51 10300
spec 10314 10238 10315
subst 10282 10284 10136 10311 10316
refl 10279
law 10318
subst 10281 10273 10136 10317 10319
+ 1 10276
= 10277 10321
= 10275 1
* 1 10238
+ 52 10324
* 5 10242
+ 4173 10326
= 10327 1
+ 1 10324
+ 5 10326
= 10330 8
* 5 10292
+ 10142 59
= 10332 10333
spec 73 10124 4184
spec 10334 354 10335
refl 10329
law 10337
subst 10331 10324 10246 10336 10338
+ 1 10326
= 10327 10340
refl 10325
law 10342
subst 10341 52 1 4177 10343
subst 10328 10329 10247 10339 10344
spec 4183 10238 4185
subst 10323 10325 10247 10345 10346
refl 10274
law 10348
subst 10322 10272 10247 10347 10349
subst 10278 10279 10248 10320 10350
* 10241 1
+ 59 70
= 10352 10353
spec 80 1 1529
spec 79 5 10355
spec 10354 10239 10356
subst 10245 10274 10248 10351 10357
subst 10245 10248 10139 10271 10358
* 13 8308
* 10241 8339
= 10361 10352
= 8339 1
+ 10238 51
+ 10242 51
= 10365 1
+ 51 354
+ 10124 10367
+ 10141 226
+ 51 10292
= 10369 10370
+ 10178 8
+ 10178 1
+ 5 10373
= 10372 10374
all 10375
spec 34 10124 1529
spec 10376 51 10377
spec 10371 354 10378
+ 10124 5011
+ 10141 5183
= 10381 10292
spec 5882 51 5883
refl 10380
law 10384
subst 10382 5011 10367 10383 10385
+ 10242 1
+ 10141 3218
= 10387 10388
+ 10178 5
+ 10390 1
= 10391 10372
all 10392
spec 23 10124 1529
spec 10393 354 10394
spec 10389 51 10395
subst 10366 10380 10368 10386 10396
subst 10366 10368 10239 10379 10397
s 10238
= 1 10365
+ 10238 0
s 10401
+ 10242 0
s 10403
= 10404 203
add0 10238
law 10406
refl 10402
law 10408
subst 10405 10401 10238 10407 10409
addS 10238 0
law 10411
subst 10366 10402 10399 10410 10412
refl 10364
law 10414
subst 10400 10364 10399 10413 10415
= 8339 203
= 8338 1
* 3817 354
* 10367 627
= 10420 1
+ 354 10124
spec 5882 10124 5883
+ 9775 10124
* 51 627
+ 10425 10141
+ 1 10141
= 10426 10427
spec 56 354 1529
refl 10424
law 10430
subst 10428 9775 354 10429 10431
* 10367 1
+ 55 955
= 10433 10434
spec 2584 137 2585
spec 10435 354 10436
subst 10421 10424 10422 10432 10437
subst 10421 10422 10238 10423 10438
= 8338 5412
= 678 1
spec 5483 51 5484
= 1 5011
= 5011 1
+ 354 0
s 10445
= 10446 203
add0 137
law 10448
refl 3854
law 10450
subst 10447 3853 137 10449 10451
addS 137 0
law 10453
subst 10444 3854 676 10452 10454
refl 3848
law 10456
subst 10443 3848 676 10455 10457
subst 10441 3848 3817 10442 10458
refl 8307
law 10460
subst 10440 676 3817 10459 10461
subst 10418 10419 10238 10439 10462
refl 8308
law 10464
subst 10417 8307 10238 10463 10465
subst 10363 10399 10364 10416 10466
subst 10363 10364 10239 10398 10467
refl 10360
law 10469
subst 10362 8308 10239 10468 10470
= 10104 8344
refl 10100
law 10473
subst 10472 8 13 1908 10474
subst 10237 10360 10240 10471 10475
subst 10237 10240 10139 10359 10476
refl 10101
law 10478
subst 10236 10100 10139 10477 10479
subst 10134 10140 10132 10235 10480
subst 10133 10101 10132 10481 10479
+ 10129 10247
+ 5474 137
+ 10143 10484
+ 17 10485
+ 10486 10250
= 10487 1
+ 5364 10128
+ 10125 10489
+ 1 10490
+ 5 10491
+ 5372 10485
+ 10142 10493
+ 5 10494
+ 17 10495
= 10496 1
+ 5 10490
+ 1 10498
+ 17 10494
+ 5 10500
= 10501 8
= 10500 1
+ 5 10489
+ 10125 10504
+ 17 10493
+ 10142 10506
= 10507 10161
+ 17 5377
+ 5372 25
= 10509 10510
+ 5 123
= 10194 10512
all 10513
spec 34 5 1529
spec 10514 5364 10515
spec 10511 10128 10516
refl 10505
law 10518
subst 10508 10504 10130 10517 10519
+ 17 10161
+ 10142 25
= 10521 10522
spec 10514 10125 10515
spec 10523 10489 10524
subst 10503 10505 10131 10520 10525
refl 10499
law 10527
subst 10502 10498 10131 10526 10528
spec 10514 1 10515
spec 32 10490 10530
subst 10497 10499 10132 10529 10531
+ 10128 10247
+ 5 10533
+ 10485 10250
+ 17 10535
= 10536 25
= 10535 1
+ 5364 10127
+ 10125 10539
+ 1 10540
+ 10126 10541
+ 5372 10484
+ 10142 10543
+ 5 10544
+ 10143 10545
= 10546 1
+ 10126 10540
+ 1 10548
+ 10143 10544
+ 5 10550
= 10551 8
= 10550 1
+ 10126 10539
+ 10125 10554
+ 10143 10543
+ 10142 10556
= 10557 10161
+ 10143 5377
+ 10143 1
+ 5372 10560
= 10559 10561
+ 10179 1
+ 5 10563
= 10182 10564
all 10565
spec 34 10126 1529
spec 10566 5364 10567
spec 10562 10127 10568
refl 10555
law 10570
subst 10558 10554 10489 10569 10571
+ 10143 10161
+ 10142 10560
= 10573 10574
spec 10566 10125 10567
spec 10575 10539 10576
subst 10553 10555 10490 10572 10577
refl 10549
law 10579
subst 10552 10548 10490 10578 10580
+ 10143 8
+ 5 10560
= 10582 10583
spec 10566 1 10567
spec 10584 10540 10585
subst 10547 10549 10491 10581 10586
+ 10127 10247
+ 10126 10588
+ 10484 10250
+ 10143 10590
= 10591 10560
= 10590 1
+ 10125 5375
+ 1 10594
+ 355 10595
+ 10142 5429
+ 5 10597
+ 5474 10598
= 10599 1
+ 355 10594
+ 1 10601
+ 5474 10597
+ 5 10603
= 10604 8
= 10603 1
+ 355 5375
+ 10125 10607
+ 5474 5429
+ 10142 10609
= 10610 10161
+ 5474 5377
+ 5372 5480
= 10612 10613
+ 5492 1
+ 5 10615
= 5495 10616
all 10617
spec 34 355 1529
spec 10618 5364 10619
spec 10614 122 10620
refl 10608
law 10622
subst 10611 10607 10539 10621 10623
+ 5474 10161
+ 10142 5480
= 10625 10626
spec 10618 10125 10619
spec 10627 5375 10628
subst 10606 10608 10540 10624 10629
refl 10602
law 10631
subst 10605 10601 10540 10630 10632
+ 5474 8
+ 5 5480
= 10634 10635
spec 10618 1 10619
spec 10636 10594 10637
subst 10600 10602 10541 10633 10638
+ 122 10247
+ 355 10640
+ 137 10250
+ 5474 10642
= 10643 5480
= 10642 1
+ 122 10246
+ 1 10646
+ 137 10249
+ 5 10648
= 10649 8
= 10648 1
+ 10125 5388
+ 10142 5390
= 10653 10161
refl 10652
law 10655
subst 10654 5388 5375 5393 10656
+ 137 10161
+ 10142 138
= 10658 10659
+ 354 8
+ 5 3108
= 10661 10662
all 10663
spec 34 122 1529
spec 10664 10125 10665
spec 10660 5364 10666
subst 10651 10652 10594 10657 10667
refl 10647
law 10669
subst 10650 10646 10594 10668 10670
spec 10664 1 10665
spec 5383 10246 10672
subst 10645 10647 10595 10671 10673
refl 10641
law 10675
subst 10644 10640 10595 10674 10676
+ 10484 1
+ 5474 138
= 10678 10679
spec 5497 122 5498
spec 10680 10247 10681
subst 10593 10641 10596 10677 10682
subst 10593 10596 10541 10639 10683
refl 10589
law 10685
subst 10592 10588 10541 10684 10686
+ 10485 1
+ 10143 10678
= 10688 10689
spec 10184 10127 10185
spec 10690 10247 10691
subst 10538 10589 10542 10687 10692
subst 10538 10542 10491 10587 10693
refl 10534
law 10695
subst 10537 10533 10491 10694 10696
+ 10486 1
+ 17 10688
= 10698 10699
spec 10196 10128 10197
spec 10700 10247 10701
subst 10488 10534 10492 10697 10702
subst 10488 10492 10132 10532 10703
+ 10129 8895
+ 10486 10116
= 10706 10698
= 10116 1
* 10239 1
* 10243 5
= 10710 1
* 10238 1
+ 55 10712
* 10242 5
+ 320 10714
= 10715 1
+ 1 10712
+ 5 10714
= 10718 8
= 10714 1
* 10124 1
+ 10721 955
* 10141 5
+ 10723 1077
= 10724 1
+ 10125 955
+ 10142 1077
= 10727 10161
refl 10726
law 10729
subst 10728 955 5364 5415 10730
= 10724 5419
= 10723 1
* 137 5364
* 354 5372
= 10735 1
* 3675 354
* 355 1
* 5 955
= 10738 10739
spec 85 137 1994
spec 10740 354 10741
* 1002 354
* 952 627
= 10744 5412
= 955 5364
spec 66 137 1529
spec 10746 1 10747
refl 10743
law 10749
subst 10745 1002 3675 10748 10750
= 1 10744
* 952 1
* 354 59
= 10753 10754
spec 4375 1 4376
spec 10755 354 10756
subst 10752 10743 10734 10757 10750
subst 10736 10743 10737 10751 10758
subst 10736 10737 10125 10742 10759
* 137 955
* 354 1077
= 10762 955
refl 10761
law 10764
subst 10763 955 5364 5415 10765
* 10141 1
* 354 1079
= 10767 10768
spec 4375 354 4376
spec 10769 1 10770
subst 10733 10761 10734 10766 10771
subst 10733 10734 10125 10760 10772
refl 10722
law 10774
subst 10732 10721 10125 10773 10775
subst 10725 10726 10246 10731 10776
* 10242 1
+ 10767 1079
= 10778 10779
* 10390 1
* 10178 1
+ 10782 59
= 10781 10783
all 10784
spec 80 10124 1529
spec 10785 354 10786
spec 10780 1 10787
subst 10720 10722 10246 10777 10788
refl 10717
law 10790
subst 10719 10712 10246 10789 10791
+ 1 10714
= 10715 10793
refl 10713
law 10795
subst 10794 55 1 1910 10796
subst 10716 10717 10247 10792 10797
* 10243 1
+ 55 10778
= 10799 10800
spec 2584 10238 2585
spec 10801 1 10802
subst 10711 10713 10247 10798 10803
= 10116 64
subst 10805 8308 10239 10468 10119
subst 10708 10709 10247 10804 10806
refl 10705
law 10808
subst 10707 8895 10247 10807 10809
+ 1 10116
= 10122 10811
= 10113 1
= 10113 3844
= 10112 1
= 10112 70
refl 10107
law 10817
subst 10816 8308 10239 10468 10818
subst 10815 10273 10136 10317 10819
refl 10108
law 10821
subst 10814 10107 10136 10820 10822
subst 10813 10164 10129 10200 10823
+ 10108 8895
refl 10825
law 10826
subst 10812 10108 10129 10824 10827
subst 10123 10705 10483 10810 10828
subst 10123 10483 10132 10704 10829
subst 10123 10132 10101 10482 10830
subst 10115 8895 17 10121 10831
subst 10106 10108 627 10111 10832
mp 10102 10103 10833
intro 10834
mp 10099 1529 10835
intro 10836
gen 10837
mp 10093 1529 10838
intro 10839
dne 10840
mp 10090 1529 10841
intro 10842
gen 10843
mp 584 10086 10844
intro 10845
dne 10846
mp 598 10080 10847
intro 10848
intro 10849
intro 10850
gen 10851
gen 10852
gen 10853
gen 10854
gen 10855
mp 608 10073 10856
intro 10857
+ 1182 17
* 781 10859
+ 122 10860
= 10861 1
* 1 1987
* 1 2235
* 17 1959
* 1 10865
+ 17 2235
+ 5 10867
+ 10866 10868
+ 10864 10869
+ 10863 10870
+ 64 10871
* 5 10859
+ 10873 122
* 10874 676
+ 10875 17
= 1 10876
= 10876 1
+ 10866 10867
+ 10864 10879
+ 10863 10880
+ 64 10881
+ 10882 5
* 5 3668
* 122 137
* 5 10885
* 122 3067
* 5 10887
+ 122 10885
+ 10888 10889
+ 10886 10890
+ 10884 10891
+ 2232 10892
+ 10893 17
= 10894 1
+ 10881 5
+ 64 10896
+ 10892 17
+ 2232 10898
+ 2232 1
= 10899 10900
= 10898 1
+ 10880 5
+ 10863 10903
+ 10891 17
+ 10884 10905
+ 10884 1
= 10906 10907
= 10905 1
+ 10879 5
+ 10864 10910
+ 10890 17
+ 10886 10912
+ 10886 1
= 10913 10914
= 10912 1
+ 10867 5
+ 10866 10917
+ 10889 17
+ 10888 10919
+ 10888 1
= 10920 10921
= 10919 1
+ 5 2235
+ 17 10924
+ 122 25
+ 17 123
= 10926 10927
spec 5384 5 5385
spec 10928 2235 10929
+ 2235 5
+ 17 10931
+ 10885 17
+ 122 10933
= 10934 123
+ 10885 1
+ 1 10885
= 10936 10937
spec 15 2235 1529
spec 10938 5 10939
refl 10932
law 10941
subst 10935 10931 10924 10940 10942
+ 10889 1
+ 122 10936
= 10944 10945
spec 5403 2235 5404
spec 10946 5 10947
subst 10923 10932 10925 10943 10948
subst 10923 10925 10868 10930 10949
refl 10918
law 10951
subst 10922 10917 10868 10950 10952
+ 10890 1
+ 10888 10944
= 10954 10955
* 137 3177
* 17 10957
+ 10958 5
+ 10959 1
+ 10958 8
= 10960 10961
all 10962
spec 23 10866 1529
spec 10963 10867 10964
spec 10956 5 10965
subst 10916 10918 10869 10953 10966
refl 10911
law 10968
subst 10915 10910 10869 10967 10969
+ 10891 1
+ 10886 10954
= 10971 10972
* 17 10124
+ 10974 5
+ 10975 1
+ 10974 8
= 10976 10977
all 10978
spec 23 10864 1529
spec 10979 10879 10980
spec 10973 5 10981
subst 10909 10911 10870 10970 10982
refl 10904
law 10984
subst 10908 10903 10870 10983 10985
+ 10892 1
+ 10884 10971
= 10987 10988
* 17 912
+ 10990 5
+ 10991 1
+ 10990 8
= 10992 10993
all 10994
spec 23 10863 1529
spec 10995 10880 10996
spec 10989 5 10997
subst 10902 10904 10871 10986 10998
refl 10897
law 11000
subst 10901 10896 10871 10999 11001
+ 10893 1
+ 2232 10987
= 11003 11004
+ 10931 1
+ 2235 8
= 11006 11007
all 11008
spec 23 64 1529
spec 11009 10881 11010
spec 11005 5 11011
subst 10895 10897 10872 11002 11012
= 10876 42
= 10875 1
+ 10864 17
+ 64 11016
* 11017 3815
+ 10886 122
+ 2232 11019
* 11020 3817
= 11021 1
+ 64 10863
+ 11023 10880
+ 2232 10884
+ 11025 1
+ 2232 10907
= 11026 11027
spec 11009 10863 11010
spec 11028 10880 11029
* 64 3815
* 11016 3815
+ 11031 11032
* 2232 3817
* 11019 3817
+ 11034 11035
= 11036 1
+ 11023 11032
+ 11025 11035
= 11039 11026
= 11035 1
+ 10864 10866
+ 11042 10867
+ 10886 10888
+ 11044 1
+ 10886 10921
= 11045 11046
spec 10979 10866 10980
spec 11047 10867 11048
* 10864 3815
* 17 3815
+ 11050 11051
* 10886 3817
* 122 3817
+ 11053 11054
= 11055 1
+ 11042 11051
+ 11044 11054
= 11058 11045
= 11054 1
+ 10285 2235
* 122 51
+ 11062 10885
= 11063 10937
spec 53 17 1529
refl 11061
law 11066
subst 11064 10285 17 11065 11067
* 122 226
+ 11062 399
= 11069 11070
* 137 8
+ 1000 1002
= 11072 11073
all 11074
spec 74 17 1529
spec 11075 51 11076
spec 11071 122 11077
subst 11060 11061 10867 11068 11078
refl 11057
law 11080
subst 11059 11051 10867 11079 11081
+ 1 11054
= 11055 11083
= 11053 1
* 10864 51
* 10864 122
+ 11086 11087
* 10886 51
* 10886 137
+ 11089 11090
= 11091 1
+ 10864 11087
+ 10886 11090
= 11094 10914
= 11090 1
* 2235 122
* 1 11097
* 10885 137
* 5 11099
= 11100 59
* 10885 1
* 122 1002
= 11102 11103
spec 2014 122 2015
spec 11104 122 11105
refl 11098
law 11107
subst 11101 11097 10865 11106 11108
* 10886 1
* 5 11102
= 11110 11111
spec 85 2235 1994
spec 11112 122 11113
subst 11096 11098 10866 11109 11114
refl 11093
law 11116
subst 11095 11087 10866 11115 11117
+ 1 11090
= 11091 11119
spec 53 10864 1529
refl 11088
law 11122
subst 11120 11086 10864 11121 11123
subst 11092 11093 11042 11118 11124
* 10886 226
+ 11089 11110
= 11126 11127
* 10974 8
* 10974 5
* 10974 1
+ 11130 11131
= 11129 11132
all 11133
spec 74 10864 1529
spec 11134 51 11135
spec 11128 122 11136
subst 11085 11088 11042 11125 11137
refl 11052
law 11139
subst 11084 11050 11042 11138 11140
subst 11056 11057 11043 11082 11141
* 11019 1
+ 11110 399
= 11143 11144
* 10975 1
+ 11131 59
= 11146 11147
all 11148
spec 80 10864 1529
spec 11149 17 11150
spec 11145 3815 11151
subst 11041 11052 11043 11142 11152
subst 11041 11043 10880 11049 11153
refl 11038
law 11155
subst 11040 11032 10880 11154 11156
+ 1 11035
= 11036 11158
= 11034 1
* 64 51
* 64 122
+ 11161 11162
* 2232 51
* 2232 137
+ 11164 11165
= 11166 1
+ 64 11162
+ 2232 11165
= 11169 10900
* 2232 1
* 5 70
= 11171 11172
spec 85 5 1994
spec 11173 122 11174
refl 11168
law 11176
subst 11170 11162 10863 11175 11177
+ 1 11165
= 11166 11179
spec 53 64 1529
refl 11163
law 11182
subst 11180 11161 64 11181 11183
subst 11167 11168 11023 11178 11184
* 2232 226
+ 11164 11171
= 11186 11187
* 2235 8
* 2235 5
* 2235 1
+ 11190 11191
= 11189 11192
all 11193
spec 74 64 1529
spec 11194 51 11195
spec 11188 122 11196
subst 11160 11163 11023 11185 11197
refl 11033
law 11199
subst 11159 11031 11023 11198 11200
subst 11037 11038 11024 11157 11201
* 11020 1
+ 11171 11143
= 11203 11204
* 10931 1
+ 11191 59
= 11206 11207
all 11208
spec 80 64 1529
spec 11209 11016 11210
spec 11205 3815 11211
subst 11022 11033 11024 11202 11212
subst 11022 11024 10882 11030 11213
* 11017 238
* 11020 676
= 11216 11203
refl 11215
law 11218
subst 11217 238 3815 3867 11219
* 1 676
= 10875 11221
= 10874 1
+ 64 10864
+ 11224 17
+ 2232 10886
+ 11226 1
+ 2232 10914
= 11227 11228
spec 11009 10864 11010
spec 11229 17 11230
= 10874 5451
= 10873 1
* 1 10924
* 5 25
+ 2232 59
= 11235 11236
spec 73 5 4184
spec 11237 2235 11238
= 10873 59
= 10859 1
= 10859 42
spec 3676 17 3677
refl 564
law 11244
subst 11242 286 2235 11243 11245
subst 11241 10931 10924 10940 11246
refl 567
law 11248
subst 11240 564 10924 11247 11249
subst 11233 11234 11224 11239 11250
refl 568
law 11252
subst 11232 567 11224 11251 11253
subst 11223 11225 11017 11231 11254
refl 569
law 11256
subst 11222 568 11017 11255 11257
subst 11015 11215 11018 11220 11258
subst 11015 11018 10882 11214 11259
refl 570
law 11261
subst 11014 569 10882 11260 11262
subst 10878 10883 10872 11013 11263
subst 10877 570 10872 11264 11262
+ 10866 10924
+ 10864 11266
+ 10863 11267
+ 64 11268
+ 17 11269
+ 17 10885
+ 10888 11271
+ 10886 11272
+ 10884 11273
+ 2232 11274
+ 122 11275
= 11276 1
+ 17 11268
+ 64 11278
+ 122 11274
+ 2232 11280
= 11281 10900
= 11280 1
+ 17 11267
+ 10863 11284
+ 122 11273
+ 10884 11286
= 11287 10907
= 11286 1
+ 17 11266
+ 10864 11290
+ 122 11272
+ 10886 11292
= 11293 10914
= 11292 1
+ 10866 10925
+ 122 11271
+ 10888 11297
= 11298 10921
refl 11296
law 11300
subst 11299 10925 10868 10930 11301
+ 122 10921
+ 10888 123
= 11303 11304
spec 5384 10866 5385
spec 11305 10924 11306
subst 11295 11296 10869 11302 11307
refl 11291
law 11309
subst 11294 11290 10869 11308 11310
+ 122 10914
+ 10886 123
= 11312 11313
spec 5384 10864 5385
spec 11314 11266 11315
subst 11289 11291 10870 11311 11316
refl 11285
law 11318
subst 11288 11284 10870 11317 11319
+ 122 10907
+ 10884 123
= 11321 11322
spec 5384 10863 5385
spec 11323 11267 11324
subst 11283 11285 10871 11320 11325
refl 11279
law 11327
subst 11282 11278 10871 11326 11328
+ 122 10900
+ 2232 123
= 11330 11331
spec 5384 64 5385
spec 11332 11268 11333
subst 11277 11279 10872 11329 11334
= 10861 123
= 10860 1
+ 1 1999
+ 51 11338
* 11339 10924
* 5 137
+ 5 11341
+ 51 11342
* 11343 11271
= 11344 1
+ 10863 11042
+ 64 11346
+ 10924 11347
+ 10884 11044
+ 2232 11349
+ 11271 11350
= 11351 1
+ 10866 2235
+ 10864 11353
+ 10863 11354
+ 64 11355
+ 5 11356
+ 10888 10885
+ 10886 11358
+ 10884 11359
+ 2232 11360
+ 17 11361
= 11362 1
+ 5 11355
+ 64 11364
+ 17 11360
+ 2232 11366
= 11367 10900
= 11366 1
+ 5 11354
+ 10863 11370
+ 17 11359
+ 10884 11372
= 11373 10907
= 11372 1
+ 5 11353
+ 10864 11376
+ 17 11358
+ 10886 11378
= 11379 10914
+ 17 10921
+ 10888 25
= 11381 11382
spec 10514 10866 10515
spec 11383 2235 11384
refl 11377
law 11386
subst 11380 11376 11266 11385 11387
+ 17 10914
+ 10886 25
= 11389 11390
spec 10514 10864 10515
spec 11391 11353 11392
subst 11375 11377 11267 11388 11393
refl 11371
law 11395
subst 11374 11370 11267 11394 11396
+ 17 10907
+ 10884 25
= 11398 11399
spec 10514 10863 10515
spec 11400 11354 11401
subst 11369 11371 11268 11397 11402
refl 11365
law 11404
subst 11368 11364 11268 11403 11405
+ 17 10900
+ 2232 25
= 11407 11408
spec 10514 64 10515
spec 11409 11355 11410
subst 11363 11365 11269 11406 11411
+ 2235 11347
+ 5 11413
+ 10885 11350
+ 17 11415
= 11416 25
= 11415 1
+ 2235 11346
+ 64 11419
+ 10885 11349
+ 2232 11421
= 11422 10900
= 11421 1
+ 2235 11042
+ 10863 11425
+ 10885 11044
+ 10884 11427
= 11428 10907
= 11427 1
+ 2235 10866
+ 10864 11431
+ 10885 10888
+ 10886 11433
= 11434 10914
spec 10938 10866 10939
refl 11432
law 11437
subst 11435 11431 11353 11436 11438
+ 10885 10914
+ 10886 10936
= 11440 11441
+ 10124 8
+ 10124 1
+ 5 11444
= 11443 11445
all 11446
spec 34 2235 1529
spec 11447 10864 11448
spec 11442 10866 11449
subst 11430 11432 11354 11439 11450
refl 11426
law 11452
subst 11429 11425 11354 11451 11453
+ 10885 10907
+ 10884 10936
= 11455 11456
spec 11447 10863 11448
spec 11457 11042 11458
subst 11424 11426 11355 11454 11459
refl 11420
law 11461
subst 11423 11419 11355 11460 11462
+ 10885 10900
+ 2232 10936
= 11464 11465
spec 11447 64 11448
spec 11466 11346 11467
subst 11418 11420 11356 11463 11468
refl 11414
law 11470
subst 11417 11413 11356 11469 11471
+ 11271 1
+ 17 10936
= 11473 11474
spec 10196 2235 10197
spec 11475 11347 11476
subst 11352 11414 11357 11472 11477
subst 11352 11357 11269 11412 11478
* 51 10924
* 11338 10924
+ 11480 11481
* 51 11271
* 11342 11271
+ 11483 11484
= 11485 1
+ 10924 11481
+ 11271 11484
= 11488 11473
= 11484 1
+ 10863 10866
+ 11224 11491
+ 10884 10888
+ 11226 11493
= 11494 1
+ 10864 11491
+ 64 11496
+ 10886 11493
+ 2232 11498
= 11499 10900
+ 10886 10907
+ 10884 10914
= 11501 11502
+ 10974 1
+ 5 11504
= 10977 11505
all 11506
spec 34 10864 1529
spec 11507 10863 11508
spec 11503 10866 11509
refl 11497
law 11511
subst 11500 11496 11346 11510 11512
spec 11229 11491 11230
subst 11495 11497 11347 11513 11514
* 1999 10924
+ 11234 11516
* 5 11271
* 11341 11271
+ 11518 11519
= 11520 1
+ 11224 11516
+ 11226 11519
= 11523 11227
= 11519 1
* 1999 5
* 1999 2235
+ 11526 11527
* 11341 17
* 11341 10885
+ 11529 11530
= 11531 1
+ 10863 11527
+ 10884 11530
= 11534 10907
= 11530 1
* 122 2235
* 1 11537
* 137 10885
* 5 11539
= 11540 59
= 11539 1
* 286 122
* 1182 137
= 11544 3675
refl 11543
law 11546
subst 11545 286 2235 11243 11547
= 1 11544
* 137 399
= 1185 11550
all 10755
spec 86 122 1529
spec 11552 17 11553
spec 11551 122 11554
subst 11549 11543 11537 11555 11547
subst 11542 11543 11097 11548 11556
subst 11542 11097 10865 11106 11557
refl 11538
law 11559
subst 11541 11537 10865 11558 11560
* 11341 1
* 5 1002
= 11562 11563
spec 85 122 1994
spec 11564 2235 11565
subst 11536 11538 10866 11561 11566
refl 11533
law 11568
subst 11535 11527 10866 11567 11569
+ 1 11530
= 11531 11571
= 11529 1
* 1 158
* 5 156
= 11575 59
refl 11574
law 11577
subst 11576 158 1987 3678 11578
spec 11564 5 11565
subst 11573 11574 10863 11579 11580
refl 11528
law 11582
subst 11572 11526 10863 11581 11583
subst 11532 11533 11491 11570 11584
* 11341 25
+ 11529 11562
= 11586 11587
* 17 354
* 11589 8
* 11589 5
* 11589 1
+ 11591 11592
= 11590 11593
all 11594
spec 74 1999 1529
spec 11595 5 11596
spec 11588 2235 11597
subst 11525 11528 11491 11585 11598
refl 11522
law 11600
subst 11524 11516 11491 11599 11601
+ 1 11519
= 11520 11603
refl 11517
law 11605
subst 11604 11234 11224 11239 11606
subst 11521 11522 11492 11602 11607
* 11342 1
+ 59 11562
= 11609 11610
spec 79 1999 10355
spec 11611 10924 11612
subst 11490 11517 11492 11608 11613
subst 11490 11492 11347 11515 11614
refl 11487
law 11616
subst 11489 11481 11347 11615 11617
+ 1 11484
= 11485 11619
= 11483 1
* 51 2235
+ 320 11622
* 51 10885
+ 1897 11624
= 11625 1
+ 5 11622
+ 17 11624
= 11628 25
spec 56 2235 1529
refl 11627
law 11631
subst 11629 11622 2235 11630 11632
+ 1 11624
= 11625 11634
refl 11623
law 11636
subst 11635 320 5 1901 11637
subst 11626 11627 10924 11633 11638
* 51 25
+ 1897 55
= 11640 11641
spec 2564 5 2565
spec 11642 2235 11643
subst 11621 11623 10924 11639 11644
refl 11482
law 11646
subst 11620 11480 10924 11645 11647
subst 11486 11487 11348 11618 11648
* 11343 1
+ 55 11609
= 11650 11651
spec 2584 11338 2585
spec 11652 10924 11653
subst 11345 11482 11348 11649 11654
subst 11345 11348 11269 11479 11655
* 11339 564
* 11343 10859
= 11658 11650
refl 11657
law 11660
subst 11659 564 10924 11247 11661
* 1 10859
= 10860 11663
= 781 1
+ 11338 51
+ 11342 51
= 11667 1
+ 51 1999
+ 1 11669
+ 5 226
= 11671 2532
spec 34 1 1529
spec 33 51 11673
spec 11672 1999 11674
+ 1999 51
+ 1 11676
+ 11341 51
+ 5 11678
= 11679 8
+ 11341 1
+ 1 11341
= 11681 11682
spec 15 1999 1529
spec 11683 51 11684
refl 11677
law 11686
subst 11680 11676 11669 11685 11687
+ 11342 1
+ 5 11681
= 11689 11690
spec 22 1999 10232
spec 11691 51 11692
subst 11668 11677 11670 11688 11693
subst 11668 11670 11339 11675 11694
s 11338
= 1 11667
+ 11338 0
s 11698
+ 11342 0
s 11700
= 11701 203
add0 11338
law 11703
refl 11699
law 11705
subst 11702 11698 11338 11704 11706
addS 11338 0
law 11708
subst 11668 11699 11696 11707 11709
refl 11666
law 11711
subst 11697 11666 11696 11710 11712
= 781 203
= 683 1
* 3815 1
* 3817 5
= 11717 1
+ 55 399
+ 320 1000
= 11720 1
+ 1 399
+ 5 1000
= 11723 8
spec 3676 1 3677
refl 11722
law 11726
subst 11724 399 1999 11725 11727
+ 1 1000
= 11720 11729
refl 11719
law 11731
subst 11730 55 1 1910 11732
subst 11721 11722 11338 11728 11733
spec 3837 1 3838
subst 11718 11719 11338 11734 11735
= 683 64
refl 243
law 11738
subst 11737 238 3815 3867 11739
subst 11715 11716 11338 11736 11740
refl 563
law 11742
subst 11714 243 11338 11741 11743
subst 11665 11696 11666 11713 11744
subst 11665 11666 11339 11695 11745
refl 565
law 11747
subst 11664 563 11339 11746 11748
subst 11337 11657 11340 11662 11749
subst 11337 11340 11269 11656 11750
refl 566
law 11752
subst 11336 565 11269 11751 11753
subst 10862 11270 10872 11335 11754
subst 10862 10872 570 11265 11755
gen 11756
gen 11757
gen 11758
gen 11759
mp 575 10858 11760
intro 11761
imp 260 9652
all 11763
imp 11764 89
all 11765
imp 11766 89
imp 214 11767
all 11768
spec 11768 1 1529
mp 102 11770 2162
intro 11771
imp 242 9652
all 11773
imp 11774 89
all 11775
imp 11776 89
imp 502 11777
imp 11768 11778
all 11779
imp 1599 553
all 11781
imp 11782 89
all 11783
imp 11784 89
imp 107 11785
ind 11768
* 6 122
s 11788
* 11789 1
* 340 0
s 11791
= 11790 11792
imp 11793 89
all 11794
imp 11795 89
imp 1599 11796
all 11797
spec 11783 0 1529
mp 11798 11799 1627
intro 11800
intro 11801
mp 11786 11787 11802
spec 8854 5 8855
mp 112 11804 8857
mp 502 11805 1529
mp 214 1529 11806
= 7 676
imp 11808 89
all 11809
imp 11810 89
* 8339 17
s 11812
= 9662 11813
imp 11814 89
all 11815
imp 11816 89
imp 11811 11817
all 11818
imp 11819 89
all 11820
imp 11821 89
* 507 5
= 11823 9868
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
* 629 5
= 11830 9879
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 285 11837
imp 3200 11838
imp 8337 11839
imp 8334 11840
imp 7895 4852
imp 230 11842
all 11843
* 800 5
s 9904
= 11845 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 502 11853
imp 8464 11854
imp 11844 11855
imp 8383 11856
all 11857
= 226 634
imp 11859 89
all 11860
imp 11861 89
imp 487 4942
imp 230 11863
all 11864
* 833 5
* 7578 1
s 11867
= 11866 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 502 11875
imp 498 11876
imp 11865 11877
imp 11862 11878
all 11879
all 11880
spec 523 122 1529
spec 11881 17 11882
spec 11858 17 11883
spec 11841 5 11884
mp 483 11885 1529
mp 494 11886 1529
mp 3196 11887 3237
mp 855 11888 1529
= 7 678
imp 11890 89
all 11891
imp 11892 89
* 10009 17
s 11894
= 10041 11895
imp 11896 89
all 11897
imp 11898 89
imp 11893 11899
all 11900
imp 11901 89
all 11902
imp 11903 89
= 7 904
imp 11905 89
all 11906
imp 11907 89
* 8608 1
* 8639 17
s 11910
= 11909 11911
imp 11912 89
all 11913
imp 11914 89
imp 11908 11915
all 11916
imp 11917 89
all 11918
imp 11919 89
* 137 11895
+ 11921 17
* 10009 11922
s 11923
= 10041 11924
imp 11925 89
all 11926
imp 11927 89
imp 11893 11928
all 11929
* 17 9868
+ 11931 1
spec 11918 11932 1529
* 833 1
= 11934 5
imp 11935 89
all 11936
imp 11937 89
s 10116
* 9711 11939
* 122 11939
+ 11941 5
* 8339 11942
s 11943
= 1 11924
* 10009 1
s 11946
* 137 11947
+ 11948 1
* 10009 11949
s 11950
* 10011 11947
= 11951 11952
* 8639 1
s 11954
* 5 11955
+ 11956 1
* 8639 11957
s 11958
* 8639 5
s 11960
* 11961 11955
= 11959 11962
all 11963
spec 534 8339 1529
spec 11964 122 11965
spec 11953 5 11966
refl 11944
law 11968
subst 11945 11944 11940 11967 11969
imp 1045 89
* 10011 11895
= 10041 11972
imp 11973 89
all 11974
imp 11975 89
* 8639 354
s 11977
= 11934 11978
imp 11979 89
all 11980
imp 11981 89
* 11978 5
= 11934 11983
imp 11984 89
all 11985
imp 11986 89
imp 11982 11987
= 9961 17
imp 11989 89
all 11990
imp 11991 89
= 9961 69
imp 11993 89
all 11994
imp 11995 89
imp 11992 11996
all 11997
* 203 627
s 11999
spec 410 12000 1529
spec 11998 9711 12001
spec 11988 11939 12002
= 11909 11978
imp 12004 89
all 12005
imp 12006 89
imp 10038 12007
spec 12008 1 1529
spec 219 137 4433
spec 413 1 1529
spec 412 137 12011
mp 11893 12012 1529
mp 7733 12010 12013
mp 11971 12014 1529
mp 1734 12009 12015
mp 10045 12003 12016
mp 11976 1529 12017
intro 12018
* 8639 122
s 12020
* 11978 12021
= 11909 12022
imp 12023 89
all 12024
imp 12025 89
subst 1122 1 137 1529 1816
* 904 805
s 12028
* 12029 1
= 12030 5
imp 12031 89
all 12032
imp 12033 89
* 11939 9711
= 1 11972
* 10011 1
* 1 10011
= 12037 12038
spec 66 9711 1529
spec 12039 11939 12040
refl 11940
law 12042
subst 12036 11940 12035 12041 12043
* 7548 1
= 12045 11895
imp 12046 89
all 12047
imp 12048 89
= 12030 12021
imp 12050 89
all 12051
imp 12052 89
* 12021 5
= 12030 12054
imp 12055 89
all 12056
imp 12057 89
imp 12053 12058
* 3906 838
s 12060
* 12061 1
= 12062 17
imp 12063 89
all 12064
imp 12065 89
= 12062 69
imp 12067 89
all 12068
imp 12069 89
imp 12066 12070
all 12071
spec 410 7519 1529
spec 12072 11939 12073
spec 12059 9711 12074
* 7519 17
= 12076 11939
spec 12047 17 1529
mp 12077 12078 1529
intro 12079
mp 12049 12075 12080
subst 12034 12035 11940 12044 12081
subst 12026 137 1 12027 12082
mp 11976 1529 12083
intro 12084
mp 11971 12019 12085
intro 12086
dne 12087
subst 11938 11940 11944 11970 12088
intro 12089
gen 12090
mp 11930 11933 12091
intro 12092
mp 11920 1529 12093
intro 12094
gen 12095
mp 11826 1529 12096
intro 12097
dne 12098
mp 11904 1529 12099
intro 12100
gen 12101
mp 11829 11889 12102
intro 12103
dne 12104
mp 11822 1529 12105
intro 12106
gen 12107
mp 11766 11807 12108
intro 12109
dne 12110
intro 12111
intro 12112
gen 12113
mp 11780 11803 12114
mp 11769 11772 12115
intro 12116
intro 12117
gen 12118
gen 12119
mp 562 11762 12120
intro 12121
* 17 3630
+ 12123 5
* 122 12124
s 12125
= 12126 1
* 5 1076
* 1 12128
+ 1985 2232
+ 12129 12130
+ 51 12131
s 286
* 12133 3630
= 1 12134
= 12134 1
+ 51 2232
+ 51 1985
* 12137 12138
+ 51 2235
* 12140 3664
= 12141 1
+ 12129 2232
+ 12138 12143
* 5 10865
+ 12145 2235
+ 3664 12146
= 12147 1
+ 1985 12143
+ 51 12149
+ 1987 12146
+ 51 12151
= 12152 226
+ 12145 1
+ 1987 12154
+ 1987 1
+ 12145 12156
= 12155 12157
+ 3668 8
+ 5 3669
= 12159 12160
all 12161
spec 34 1985 1529
spec 12162 12129 12163
spec 12158 2232 12164
refl 12150
law 12166
subst 12153 12149 12131 12165 12167
+ 3664 1
+ 51 12156
= 12169 12170
spec 2534 1985 2535
spec 12171 12143 12172
subst 12148 12150 12132 12168 12173
* 51 12138
* 2232 12138
+ 12175 12176
* 51 3664
* 2235 3664
+ 12178 12179
= 12180 1
+ 12138 12176
+ 3664 12179
= 12183 12169
= 12179 1
+ 2232 12129
+ 2235 1
+ 1 2235
= 12187 12188
spec 15 2232 1529
spec 12189 12129 12190
* 2232 1985
+ 11164 12192
* 2235 51
* 2235 1987
+ 12194 12195
= 12196 1
+ 2232 12192
+ 2235 12195
= 12199 12187
= 12195 1
* 5 1983
* 5 1959
* 17 12203
= 12204 1
* 64 1076
spec 11173 1076 11174
* 59 1076
* 69 1959
* 1 1959
= 12209 12210
refl 12208
law 12212
subst 12211 59 64 2970 12213
= 1 12209
all 2010
spec 86 5 1529
spec 12216 1 12217
spec 84 1076 12218
subst 12215 12208 12202 12219 12213
subst 12205 12208 12206 12214 12220
subst 12205 12206 12129 12207 12221
* 5 1986
* 17 1988
= 12224 70
refl 12223
law 12226
subst 12225 1986 1983 2020 12227
* 17 399
= 11191 12229
spec 12216 17 12217
spec 12230 1985 12231
subst 12201 12223 12202 12228 12232
subst 12201 12202 12129 12222 12233
refl 12198
law 12235
subst 12200 12192 12129 12234 12236
+ 1 12195
= 12196 12238
spec 53 2232 1529
refl 12193
law 12241
subst 12239 11164 2232 12240 12242
subst 12197 12198 12186 12237 12243
* 2235 226
+ 12194 11191
= 12245 12246
* 10885 8
* 10885 5
+ 12249 11102
= 12248 12250
all 12251
spec 74 2232 1529
spec 12252 51 12253
spec 12247 1985 12254
subst 12185 12193 12186 12244 12255
subst 12185 12186 12143 12191 12256
refl 12182
law 12258
subst 12184 12176 12143 12257 12259
+ 1 12179
= 12180 12261
= 12178 1
* 51 1985
+ 1288 12264
* 51 1987
+ 1288 12266
= 12267 1
+ 51 12264
+ 51 12266
= 12270 226
spec 56 1985 1529
refl 12269
law 12273
subst 12271 12264 1985 12272 12274
+ 1 12266
= 12267 12276
refl 12265
law 12278
subst 12277 1288 51 2548 12279
subst 12268 12269 12138 12275 12280
spec 2560 1985 2566
subst 12263 12265 12138 12281 12282
refl 12177
law 12284
subst 12262 12175 12138 12283 12285
subst 12181 12182 12144 12260 12286
* 12140 1
+ 55 11191
= 12288 12289
spec 2584 2232 2585
spec 12290 12138 12291
subst 12142 12177 12144 12287 12292
subst 12142 12144 12132 12174 12293
* 12137 525
* 12140 3630
= 12296 12288
= 3630 1
+ 1985 51
+ 1 1987
= 12156 12300
spec 15 1985 1529
spec 12301 51 12302
s 1985
= 1 3667
= 3667 1
+ 1985 0
s 12307
= 3689 203
add0 1985
law 12310
refl 12308
law 12312
subst 12309 12307 1985 12311 12313
addS 1985 0
law 12315
subst 12306 12308 12304 12314 12316
refl 12299
law 12318
subst 12305 12299 12304 12317 12319
= 3630 203
refl 525
law 12322
subst 12321 70 1985 2003 12323
subst 12298 12304 12299 12320 12324
subst 12298 12299 12138 12303 12325
refl 12295
law 12327
subst 12297 525 12138 12326 12328
* 1 3630
= 12134 12330
= 12133 1
+ 2232 51
spec 12189 51 12190
s 2232
+ 2235 51
= 1 12336
= 12336 1
+ 2232 0
s 12339
+ 2235 0
s 12341
= 12342 203
add0 2232
law 12344
refl 12340
law 12346
subst 12343 12339 2232 12345 12347
addS 2232 0
law 12349
subst 12338 12340 12335 12348 12350
refl 12333
law 12352
subst 12337 12333 12335 12351 12353
= 12133 203
refl 530
law 12356
subst 12355 69 2232 2238 12357
subst 12332 12335 12333 12354 12358
subst 12332 12333 12137 12334 12359
refl 531
law 12361
subst 12331 530 12137 12360 12362
subst 12136 12295 12139 12329 12363
subst 12136 12139 12132 12294 12364
subst 12135 531 12132 12365 12362
+ 12131 51
+ 1987 2235
+ 12145 12368
+ 12369 51
= 12370 1
+ 51 12130
+ 12129 12372
+ 12145 226
+ 51 12154
= 12374 12375
* 17 10887
+ 12377 8
+ 12377 1
+ 5 12379
= 12378 12380
all 12381
spec 34 12129 1529
spec 12382 51 12383
spec 12376 12130 12384
+ 12130 51
+ 12129 12386
+ 12368 51
+ 12145 12388
= 12389 12154
= 12388 1
+ 1985 12137
+ 1987 226
= 12393 12170
spec 12162 51 12163
spec 12394 2232 12395
+ 1985 12333
+ 1987 12336
= 12398 12156
refl 12397
law 12400
subst 12399 12333 12137 12334 12401
+ 12368 1
+ 1987 12187
= 12403 12404
+ 3668 5
+ 12406 1
= 12407 12159
all 12408
spec 23 1985 1529
spec 12409 2232 12410
spec 12405 51 12411
subst 12391 12397 12392 12402 12412
subst 12391 12392 12372 12396 12413
refl 12387
law 12415
subst 12390 12386 12372 12414 12416
+ 12369 1
+ 12145 12403
= 12418 12419
+ 12377 5
+ 12421 1
= 12422 12378
all 12423
spec 23 12129 1529
spec 12424 12130 12425
spec 12420 51 12426
subst 12371 12387 12373 12417 12427
subst 12371 12373 12132 12385 12428
s 12131
= 1 12370
+ 12131 0
s 12432
+ 12369 0
s 12434
= 12435 203
add0 12131
law 12437
refl 12433
law 12439
subst 12436 12432 12131 12438 12440
addS 12131 0
law 12442
subst 12371 12433 12430 12441 12443
refl 12367
law 12445
subst 12431 12367 12430 12444 12446
= 12126 203
= 12125 1
* 1 2232
+ 12450 5
+ 1 12451
* 17 12452
* 5 2235
+ 12454 17
+ 5 12455
* 122 12456
= 12457 1
* 17 12451
+ 70 12459
* 122 12455
+ 158 12461
= 12462 1
+ 1985 12459
+ 1987 12461
= 12465 12156
= 12461 1
* 17 12450
+ 12468 69
* 122 12454
+ 12470 286
= 12471 1
+ 12129 69
+ 12145 286
= 12474 12154
refl 12473
law 12476
subst 12475 69 2232 2238 12477
+ 1 286
= 12471 12479
= 12470 1
* 17 2232
* 1 12482
* 5 11537
= 12484 59
= 11537 1
* 2232 17
spec 12230 17 12231
* 69 17
= 11543 1999
refl 12489
law 12491
subst 12490 69 2232 2238 12492
= 1 11543
* 286 1
* 122 70
= 12495 12496
spec 2014 5 2015
spec 12497 17 12498
subst 12494 12489 12482 12499 12492
subst 12486 12489 12487 12493 12500
subst 12486 12487 12128 12488 12501
refl 12483
law 12503
subst 12485 12482 12128 12502 12504
* 1985 2232
spec 1993 2232 1995
* 70 2232
* 158 2235
= 12509 10864
refl 12508
law 12511
subst 12510 70 1985 2003 12512
= 1 12509
spec 2010 2232 2016
subst 12514 12508 12468 12515 12512
subst 12481 12508 12506 12513 12516
subst 12481 12506 12483 12507 12517
subst 12481 12483 12129 12505 12518
refl 12469
law 12520
subst 12480 12468 12129 12519 12521
subst 12472 12473 12143 12478 12522
+ 12454 1
* 122 12524
+ 12470 399
= 12525 12526
spec 11075 12450 11076
spec 12527 5 12528
subst 12467 12469 12143 12523 12529
refl 12464
law 12531
subst 12466 12459 12143 12530 12532
+ 1 12461
= 12462 12534
refl 12460
law 12536
subst 12535 70 1985 2003 12537
subst 12463 12464 12149 12533 12538
spec 11075 1 11076
spec 10298 12451 12540
subst 12458 12460 12149 12539 12541
subst 12458 12149 12131 12165 12542
= 12125 399
= 12124 1
+ 12451 1
+ 12455 5
= 12547 1
+ 12450 13
+ 12454 8
+ 5 12524
= 12550 12551
* 17 10885
+ 12553 8
+ 12553 1
+ 5 12555
= 12554 12556
all 12557
spec 34 12450 1529
spec 12558 1 12559
spec 12552 5 12560
+ 12450 8
+ 12454 18
= 12563 12524
refl 12562
law 12565
subst 12564 8 13 1908 12566
+ 12455 1
+ 12454 25
= 12568 12569
+ 12553 5
+ 12571 1
= 12572 12554
all 12573
spec 23 12450 1529
spec 12574 5 12575
spec 12570 1 12576
subst 12548 12562 12549 12567 12577
subst 12548 12549 12452 12561 12578
= 12124 13
= 12123 1
* 5 12138
* 17 3664
= 12583 1
+ 5 12450
spec 1906 12450 1907
* 5 1985
+ 4173 12587
* 17 1987
+ 10285 12589
= 12590 1
+ 5 12587
+ 17 12589
= 12593 25
= 12589 1
* 64 17
spec 11173 17 11174
* 59 17
* 69 122
= 12599 1999
refl 12598
law 12601
subst 12600 59 64 2970 12602
= 1 12599
spec 84 17 12218
subst 12604 12598 12587 12605 12602
subst 12595 12598 12596 12603 12606
subst 12595 12596 12450 12597 12607
refl 12592
law 12609
subst 12594 12587 12450 12608 12610
+ 1 12589
= 12590 12612
refl 12588
law 12614
subst 12613 4173 5 3005 12615
subst 12591 12592 12585 12611 12616
spec 10314 1985 10315
subst 12584 12588 12585 12617 12618
subst 12584 12585 12451 12586 12619
= 12123 70
refl 526
law 12622
subst 12621 525 12138 12326 12623
subst 12581 12582 12451 12620 12624
refl 527
law 12626
subst 12580 526 12451 12625 12627
subst 12545 12546 12452 12579 12628
refl 528
law 12630
subst 12544 527 12452 12629 12631
subst 12449 12453 12131 12543 12632
refl 529
law 12634
subst 12448 528 12131 12633 12635
subst 12127 12430 12367 12447 12636
subst 12127 12367 12132 12429 12637
subst 12127 12132 531 12366 12638
gen 12639
gen 12640
gen 12641
mp 535 12122 12642
intro 12643
* 6862 5
* 7519 1
s 12646
= 12645 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
= 58 354
imp 12655 89
all 12656
spec 8336 203 1529
spec 236 1 1529
mp 236 12658 12659
imp 750 196
imp 8197 12661
spec 1616 17 1617
spec 12662 122 12663
+ 203 5
= 12665 17
spec 258 5 1529
+ 6 17
= 12668 1
+ 51 13
+ 178 5
= 1 12671
= 12671 1
+ 51 17
+ 12674 5
= 12675 1
+ 51 18
= 12677 226
refl 2532
law 12679
subst 12678 8 13 1908 12680
+ 12674 1
+ 51 25
= 12682 12683
spec 2534 5 2535
spec 12684 1 12685
subst 12676 2532 12670 12681 12686
= 12671 13
= 178 1
spec 1906 51 1907
+ 17 51
= 1 12691
= 12691 1
+ 17 0
s 12694
= 12695 203
add0 5
law 12697
refl 3515
law 12699
subst 12696 3514 5 12698 12700
addS 5 0
law 12702
subst 12693 3515 6 12701 12703
refl 3510
law 12705
subst 12692 3510 6 12704 12706
subst 12689 3510 2530 12690 12707
refl 7
law 12709
subst 12688 6 2530 12708 12710
subst 12673 2531 12670 12687 12711
subst 12672 7 12670 12712 12710
+ 226 5
spec 2533 5 4160
= 12668 42
refl 12665
law 12717
subst 12716 203 226 3535 12718
subst 12669 12714 12670 12715 12719
subst 12669 12670 7 12713 12720
subst 12669 7 17 1529 12721
mp 12666 12667 12722
intro 12723
mp 260 12664 12724
mp 3090 12725 1529
mp 285 12660 12726
* 8486 5
s 12045
= 12728 12729
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
* 6862 1
* 6861 6861
* 6861 12738
s 12739
= 12737 12740
imp 12741 89
all 12742
= 226 6861
imp 12744 89
all 12745
imp 12746 89
spec 471 503 1529
= 226 683
imp 12749 89
all 12750
imp 12751 89
imp 230 12752
imp 9815 12753
spec 397 178 1529
spec 12754 354 12755
mp 9811 12756 9846
mp 8383 12757 1529
mp 12747 12748 12758
* 678 805
s 12760
* 12761 5
s 12030
= 12762 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
* 676 8485
* 3374 12771
+ 12772 5
* 8486 12773
= 12774 12729
imp 12775 89
all 12776
imp 12777 89
* 238 6861
* 3629 12779
+ 12780 1
spec 12768 12781 1529
* 6862 12781
* 7519 12780
s 12784
= 12783 12785
spec 12776 12780 1529
= 12774 1
* 6862 12780
+ 12789 12737
* 8486 12772
+ 12791 12728
= 12792 1
+ 12789 12740
* 8485 8485
* 8485 12795
s 12796
+ 12791 12797
= 12798 1
* 628 12780
s 12800
+ 12789 12801
* 7432 12772
s 12803
+ 12791 12804
= 12805 1
+ 6862 628
* 12807 12780
s 12808
+ 8486 7432
* 12810 12772
s 12811
* 1 12772
s 12813
= 12812 12814
= 1 7548
= 7548 1
+ 238 178
* 12818 627
s 12819
+ 676 238
* 12821 634
s 12822
= 12823 1
+ 6861 628
s 12825
= 1 12810
+ 8486 1
+ 8485 1
s 12829
= 12828 12830
spec 11 6861 1529
spec 12831 628 12832
refl 12807
law 12834
subst 12827 12807 12826 12833 12835
= 12823 203
* 12821 1
+ 686 243
= 12838 12839
+ 678 5
* 12841 1
+ 9082 59
= 12842 12843
all 12844
spec 80 238 1529
spec 12845 178 12846
spec 12840 627 12847
refl 12820
law 12849
subst 12837 12819 12825 12848 12850
subst 12824 12826 12807 12836 12851
s 5739
= 7548 12853
+ 238 17
s 12855
= 1 12821
addS 238 17
law 12858
refl 12818
law 12860
subst 12857 12818 12856 12859 12861
= 678 203
+ 676 122
= 1 12864
refl 12855
law 12866
subst 12865 12855 137 1529 12867
refl 676
law 12869
subst 12863 137 12855 12868 12870
subst 10441 12856 12818 12862 12871
refl 7519
law 12873
subst 12854 676 12818 12872 12874
subst 12817 12820 12807 12852 12875
subst 12816 7519 12807 12876 12874
refl 12809
law 12878
subst 12815 12807 7519 12877 12879
+ 12789 12800
s 12881
+ 12791 12803
s 12883
= 12884 203
= 1 12811
* 12810 1
* 8486 1
* 7432 1
+ 12888 12889
= 12887 12890
+ 12761 5
* 12892 1
* 12761 1
+ 12894 59
= 12893 12895
all 12896
spec 80 6862 1529
spec 12897 628 12898
spec 12891 12780 12899
refl 12808
law 12901
subst 12886 12808 12881 12900 12902
refl 12882
law 12904
subst 12885 12881 12808 12903 12905
addS 12789 12800
law 12907
subst 12806 12882 12809 12906 12908
subst 12806 12809 12785 12880 12909
+ 12791 203
= 12798 12911
= 1 12803
= 12803 1
* 178 3629
* 627 12779
* 12915 12916
* 634 12771
* 1 12918
= 12919 12796
* 238 3374
= 1 12921
= 12921 1
* 178 5
* 238 12924
* 676 3365
= 12926 686
refl 12925
law 12928
subst 12927 12924 627 1529 12929
+ 12454 1987
+ 2232 12931
+ 5 12932
= 1 12926
= 12926 1
+ 5 2232
* 3815 12936
* 3817 10867
= 12938 1
+ 12936 12931
+ 10867 1
+ 17 12187
= 12941 12942
spec 10196 2232 10197
spec 12943 12931 12944
* 51 12936
* 122 12936
+ 12946 12947
* 51 10867
* 137 10867
+ 12949 12950
= 12951 1
+ 12936 12947
+ 10867 12950
= 12954 12941
= 12950 1
+ 1987 12454
spec 3671 12454 3672
* 122 2232
+ 158 12959
* 137 2235
+ 156 12961
= 12962 1
+ 1987 12959
+ 3668 12961
= 12965 3669
= 12961 1
* 5 286
* 17 1182
= 12969 70
refl 12968
law 12971
subst 12970 286 2235 11243 12972
* 1987 17
* 3668 1
* 17 1002
= 12975 12976
spec 12216 122 12217
spec 12977 17 12978
* 158 17
* 156 122
= 12981 1999
refl 12980
law 12983
subst 12982 158 1987 3678 12984
= 1 12981
* 156 1
* 137 70
= 12987 12988
spec 11552 5 11553
spec 12989 17 12990
subst 12986 12980 12959 12991 12984
subst 12967 12980 12974 12985 12992
subst 12967 12974 12968 12979 12993
subst 12967 12968 12454 12973 12994
refl 12964
law 12996
subst 12966 12959 12454 12995 12997
+ 1 12961
= 12962 12999
refl 12960
law 13001
subst 13000 158 1987 3678 13002
subst 12963 12964 12957 12998 13003
* 137 25
+ 156 1002
= 13005 13006
* 354 8
+ 952 955
= 13008 13009
all 13010
spec 74 122 1529
spec 13011 5 13012
spec 13007 2232 13013
subst 12956 12960 12957 13004 13014
subst 12956 12957 12931 12958 13015
refl 12953
law 13017
subst 12955 12947 12931 13016 13018
+ 1 12950
= 12951 13020
= 12949 1
* 51 2232
+ 320 13023
+ 1897 11622
= 13025 1
+ 5 13023
+ 17 11622
= 13028 25
spec 56 2232 1529
refl 13027
law 13031
subst 13029 13023 2232 13030 13032
+ 1 11622
= 13025 13034
refl 13024
law 13036
subst 13035 320 5 1901 13037
subst 13026 13027 12936 13033 13038
spec 11642 2232 11643
subst 13022 13024 12936 13039 13040
refl 12948
law 13042
subst 13021 12946 12936 13041 13043
subst 12952 12953 12940 13019 13044
spec 3837 12936 3838
subst 12939 12948 12940 13045 13046
subst 12939 12940 12933 12945 13047
* 3815 12924
* 3817 3365
= 13050 3835
= 3365 1
* 12674 5
* 3815 17
= 13054 1
+ 320 69
+ 1897 286
= 13057 1
+ 5 69
+ 17 286
= 13060 25
refl 13059
law 13062
subst 13061 69 2232 2238 13063
= 13057 12479
refl 13056
law 13066
subst 13065 320 5 1901 13067
subst 13058 13059 12936 13064 13068
= 11716 11719
spec 2584 17 2585
spec 13070 5 13071
subst 13055 13056 12936 13069 13072
= 3365 1985
= 238 1
spec 5811 51 5812
= 1 3843
= 3843 1
= 3852 203
add0 17
law 13080
refl 12695
law 13082
subst 13079 12694 17 13081 13083
addS 17 0
law 13085
subst 13078 12695 178 13084 13086
refl 12691
law 13088
subst 13077 12691 178 13087 13089
subst 13075 12691 12674 13076 13090
refl 12924
law 13092
subst 13074 178 12674 13091 13093
subst 13052 13053 12936 13073 13094
refl 13049
law 13096
subst 13051 12924 12936 13095 13097
* 1 3365
= 12926 13099
subst 13100 238 3815 3867 12929
subst 12935 13049 12937 13098 13101
subst 12935 12937 12933 13048 13102
subst 12934 12925 12933 13103 12929
* 12674 3812
+ 17 3668
* 3815 13106
= 13107 1
+ 2232 12454
+ 3812 13109
+ 2235 12553
+ 13106 13111
= 13112 1
+ 1987 13109
+ 5 13114
+ 3668 13111
+ 17 13116
= 13117 25
= 13116 1
+ 2232 12957
+ 3668 12553
+ 2235 13121
= 13122 12187
refl 13120
law 13124
subst 13123 12957 12931 12958 13125
+ 3668 12187
+ 2235 3669
= 13127 13128
+ 912 8
+ 912 1
+ 5 13131
= 13130 13132
all 13133
spec 34 1987 1529
spec 13134 2232 13135
spec 13129 12454 13136
subst 13119 13120 12932 13126 13137
refl 13115
law 13139
subst 13118 13114 12932 13138 13140
+ 13106 1
+ 17 3669
= 13142 13143
spec 10196 1987 10197
spec 13144 13109 13145
subst 13113 13115 12933 13141 13146
* 51 3812
* 17 3812
+ 13148 13149
* 51 13106
* 122 13106
+ 13151 13152
= 13153 1
+ 3812 13149
+ 13106 13152
= 13156 13142
= 13152 1
+ 69 12589
* 122 3668
+ 286 13160
= 13161 1
+ 2232 12589
+ 2235 13160
= 13164 12187
= 13160 1
* 2232 122
spec 12230 122 12231
* 286 137
= 13169 3675
refl 12599
law 13171
subst 13170 69 2232 2238 13172
= 1 13169
spec 12497 122 12498
subst 13174 12599 12589 13175 13172
subst 13166 12599 13167 13173 13176
subst 13166 13167 12454 13168 13177
refl 13163
law 13179
subst 13165 12589 12454 13178 13180
+ 1 13160
= 13161 13182
refl 13159
law 13184
subst 13183 69 2232 2238 13185
subst 13162 13163 13109 13181 13186
* 122 25
+ 286 399
= 13188 13189
spec 11075 5 11076
spec 13190 1987 13191
subst 13158 13159 13109 13187 13192
refl 13155
law 13194
subst 13157 13149 13109 13193 13195
+ 1 13152
= 13153 13197
= 13151 1
+ 320 12266
* 51 3668
+ 1897 13201
= 13202 1
+ 5 12266
+ 17 13201
= 13205 25
spec 56 1987 1529
refl 13204
law 13208
subst 13206 12266 1987 13207 13209
+ 1 13201
= 13202 13211
refl 13200
law 13213
subst 13212 320 5 1901 13214
subst 13203 13204 3812 13210 13215
spec 11642 1987 11643
subst 13199 13200 3812 13216 13217
refl 13150
law 13219
subst 13198 13148 3812 13218 13220
subst 13154 13155 13110 13196 13221
spec 13070 3812 13071
subst 13108 13150 13110 13222 13223
subst 13108 13110 12933 13147 13224
* 12674 3629
* 3815 3374
= 13227 11716
refl 13226
law 13229
subst 13228 3629 3812 3871 13230
* 1 3374
= 12921 13232
refl 12915
law 13234
subst 13233 178 12674 13091 13235
subst 12923 13226 13105 13231 13236
subst 12923 13105 12933 13225 13237
subst 12923 12933 12925 13104 13238
subst 12923 12925 6861 12930 13239
subst 12922 12915 6861 13240 13235
* 8485 1
= 13242 12796
= 1 12918
= 12918 1
* 627 238
* 13246 6861
* 634 676
* 13248 8485
* 1 8485
= 13249 13250
= 4815 5739
spec 66 627 1529
spec 13252 238 13253
refl 13247
law 13255
subst 13251 13246 6861 13254 13256
= 1 13249
* 13248 1
* 634 686
= 13259 13260
* 4902 1
* 805 59
= 13262 13263
all 13264
spec 86 627 1529
spec 13265 238 13266
spec 13261 6861 13267
subst 13258 13247 12916 13268 13256
subst 13245 13247 12738 13257 13269
refl 12916
law 13271
subst 13244 12916 12738 13270 13272
refl 12739
law 13274
subst 13243 12738 12916 13273 13275
subst 12920 6861 12915 13241 13276
* 3374 1
* 7432 13278
* 12921 4815
= 13279 13280
* 7478 59
* 683 4904
= 13282 13283
all 13284
* 2808 59
* 4786 70
= 13286 13287
all 13288
all 13289
spec 478 178 1529
spec 13290 627 13291
spec 13285 3629 13292
spec 13281 12779 13293
subst 12914 12917 12739 13277 13294
refl 12800
law 13296
subst 12913 12800 12739 13295 13297
refl 12794
law 13299
subst 12912 12739 12800 13298 13300
subst 12799 12802 12785 12910 13301
+ 12791 1
= 12792 13303
refl 12790
law 13305
subst 13304 12737 12740 1529 13306
subst 12793 12794 12785 13302 13307
+ 12772 1
* 8486 13309
+ 12791 12888
= 13310 13311
* 12761 8
+ 12762 12894
= 13313 13314
all 13315
spec 74 6862 1529
spec 13316 12780 13317
spec 13312 1 13318
subst 12788 12790 12785 13308 13319
mp 12786 12787 13320
intro 13321
mp 12778 12782 13322
intro 13323
mp 12770 1529 13324
intro 13325
gen 13326
mp 12743 12759 13327
intro 13328
dne 13329
mp 12736 1529 13330
intro 13331
gen 13332
mp 12657 12727 13333
intro 13334
dne 13335
mp 12654 1529 13336
intro 13337
gen 13338
mp 501 1529 13339
intro 13340
dne 13341
intro 13342
intro 13343
intro 13344
intro 13345
gen 13346
gen 13347
gen 13348
gen 13349
mp 524 12644 13350
intro 13351
* 1182 69
= 13353 1
* 122 83
* 122 69
* 137 13356
= 13357 1
* 122 11172
* 156 158
= 1 13360
spec 12989 70 12990
refl 474
law 13363
subst 13361 474 13359 13362 13364
= 13357 1002
= 13356 1
* 17 158
= 1 13368
= 13368 1
= 13368 70
refl 11172
law 13372
subst 13371 70 1985 2003 13373
subst 13370 12587 12450 12608 13374
subst 13369 11172 12450 13375 13373
* 17 64
= 12959 1
* 1 69
= 12968 59
refl 13379
law 13381
subst 13380 69 2232 2238 13382
* 1985 5
spec 1993 5 1995
* 70 5
= 12980 1985
refl 13386
law 13388
subst 13387 70 1985 2003 13389
= 1 12980
spec 2010 5 2016
subst 13391 13386 13377 13392 13389
subst 13378 13386 13384 13390 13393
subst 13378 13384 13379 13385 13394
subst 13378 13379 12450 13383 13395
= 13356 399
refl 83
law 13398
subst 13397 59 64 2970 13399
subst 13367 13377 12450 13396 13400
subst 13367 12450 11172 13376 13401
refl 13355
law 13403
subst 13366 83 11172 13402 13404
subst 13358 13359 474 13365 13405
spec 11551 59 11554
subst 13354 13355 474 13406 13407
gen 13408
gen 13409
gen 13410
gen 13411
mp 479 13352 13412
intro 13413
mp 230 4649 1529
* 178 1
* 17 1076
s 13417
= 13416 13418
imp 13419 89
all 13420
imp 13421 89
s 59
* 6 13423
= 13424 466
spec 13420 13423 1529
s 64
* 203 13427
* 1 2276
s 13429
= 13428 13430
* 6 5
s 13432
* 4047 13433
= 13434 1
+ 2276 13429
+ 2276 13436
+ 2276 13437
+ 1 13438
+ 1 13439
+ 1 13440
+ 51 13441
+ 51 13442
* 203 3321
s 13444
* 6 1302
s 13446
= 1 13447
= 13447 1
+ 13442 51
+ 464 465
+ 464 13451
+ 464 13452
+ 5 13453
+ 5 13454
+ 5 13455
+ 51 13456
+ 13457 51
= 13458 1
+ 13441 51
+ 51 13460
+ 13456 51
+ 51 13462
= 13463 226
= 13462 1
+ 51 13440
+ 1 13466
spec 11672 13440 11674
+ 13440 51
+ 1 13469
+ 13455 51
+ 5 13471
= 13472 8
= 13471 1
+ 51 13439
+ 1 13475
spec 11672 13439 11674
+ 13439 51
+ 1 13478
+ 13454 51
+ 5 13480
= 13481 8
= 13480 1
+ 51 13438
+ 1 13484
spec 11672 13438 11674
+ 13438 51
+ 1 13487
+ 13453 51
+ 5 13489
= 13490 8
= 13489 1
+ 51 13437
+ 2276 13493
+ 464 226
= 13495 4268
spec 4259 51 4260
spec 13496 13437 13497
+ 13437 51
+ 2276 13499
+ 13452 51
+ 464 13501
= 13502 1308
= 13501 1
+ 51 13436
+ 2276 13505
spec 13496 13436 13497
+ 13436 51
+ 2276 13508
+ 13451 51
+ 464 13510
= 13511 1308
= 13510 1
+ 51 13429
+ 2276 13514
spec 13496 13429 13497
+ 13429 51
+ 2276 13517
+ 465 51
+ 464 13519
= 13520 1308
+ 465 1
+ 1 465
= 13522 13523
spec 15 13429 1529
spec 13524 51 13525
refl 13518
law 13527
subst 13521 13517 13514 13526 13528
+ 13451 1
+ 464 13522
= 13530 13531
+ 1076 5
+ 13533 1
= 13534 4256
all 13535
spec 23 2276 1529
spec 13536 13429 13537
spec 13532 51 13538
subst 13513 13518 13515 13529 13539
subst 13513 13515 13505 13516 13540
refl 13509
law 13542
subst 13512 13508 13505 13541 13543
+ 13452 1
+ 464 13530
= 13545 13546
spec 13536 13436 13537
spec 13547 51 13548
subst 13504 13509 13506 13544 13549
subst 13504 13506 13493 13507 13550
refl 13500
law 13552
subst 13503 13499 13493 13551 13553
+ 13453 1
+ 464 13545
= 13555 13556
spec 13536 13437 13537
spec 13557 51 13558
subst 13492 13500 13494 13554 13559
subst 13492 13494 13484 13498 13560
refl 13488
law 13562
subst 13491 13487 13484 13561 13563
+ 13454 1
+ 5 13555
= 13565 13566
spec 22 13438 10232
spec 13567 51 13568
subst 13483 13488 13485 13564 13569
subst 13483 13485 13475 13486 13570
refl 13479
law 13572
subst 13482 13478 13475 13571 13573
+ 13455 1
+ 5 13565
= 13575 13576
spec 22 13439 10232
spec 13577 51 13578
subst 13474 13479 13476 13574 13579
subst 13474 13476 13466 13477 13580
refl 13470
law 13582
subst 13473 13469 13466 13581 13583
+ 13456 1
+ 5 13575
= 13585 13586
spec 22 13440 10232
spec 13587 51 13588
subst 13465 13470 13467 13584 13589
subst 13465 13467 13442 13468 13590
refl 13461
law 13592
subst 13464 13460 13442 13591 13593
+ 13457 1
+ 51 13585
= 13595 13596
spec 2534 13441 2535
spec 13597 51 13598
subst 13459 13461 13443 13594 13599
s 13442
= 1 13458
+ 13442 0
s 13603
+ 13457 0
s 13605
= 13606 203
add0 13442
law 13608
refl 13604
law 13610
subst 13607 13603 13442 13609 13611
addS 13442 0
law 13613
subst 13459 13604 13601 13612 13614
refl 13450
law 13616
subst 13602 13450 13601 13615 13617
= 13447 203
= 13446 1
* 226 4154
+ 5 464
+ 5 13622
+ 51 13623
* 2530 13624
= 13625 1
+ 1 13437
+ 4154 13627
+ 5 13452
+ 13624 13629
= 13630 1
+ 4153 13627
+ 51 13632
+ 13623 13629
+ 51 13634
= 13635 226
= 13634 1
+ 4152 13627
+ 1 13638
+ 13622 13629
+ 5 13640
= 13641 8
= 13640 1
+ 2276 13627
+ 1 13644
+ 464 13629
+ 5 13646
= 13647 8
spec 4255 13437 4261
refl 13645
law 13650
subst 13648 13644 13439 13649 13651
+ 13622 1
= 13653 4254
spec 22 2276 10232
spec 13654 13627 13655
subst 13643 13645 13440 13652 13656
refl 13639
law 13658
subst 13642 13638 13440 13657 13659
+ 13623 1
+ 5 13653
= 13661 13662
spec 22 4152 10232
spec 13663 13627 13664
subst 13637 13639 13441 13660 13665
refl 13633
law 13667
subst 13636 13632 13441 13666 13668
+ 13624 1
+ 51 13661
= 13670 13671
spec 2534 4153 2535
spec 13672 13627 13673
subst 13631 13633 13442 13669 13674
* 51 4154
* 1 4154
+ 13676 13677
* 51 13624
* 5 13624
+ 13679 13680
= 13681 1
+ 4154 13677
+ 13624 13680
= 13684 13670
= 13680 1
* 1 4153
+ 52 13687
* 5 13623
+ 4173 13689
= 13690 1
+ 1 13687
+ 5 13689
= 13693 8
= 13689 1
* 1 4152
+ 2276 13696
* 5 13622
+ 464 13698
= 13699 1308
* 5 8
+ 464 59
= 13701 13702
spec 73 1 4184
spec 13703 2276 13704
refl 13697
law 13706
subst 13700 13696 13436 13705 13707
spec 13703 4152 13704
subst 13695 13697 13437 13708 13709
refl 13692
law 13711
subst 13694 13687 13437 13710 13712
+ 1 13689
= 13690 13714
refl 13688
law 13716
subst 13715 52 1 4177 13717
subst 13691 13692 13627 13713 13718
spec 4183 4153 4185
subst 13686 13688 13627 13719 13720
refl 13683
law 13722
subst 13685 13677 13627 13721 13723
+ 1 13680
= 13681 13725
= 13679 1
* 51 4153
+ 1288 13728
* 51 13623
+ 1288 13730
= 13731 1
+ 51 13728
+ 51 13730
= 13734 226
= 13730 1
* 51 4152
+ 55 13737
* 51 13622
+ 320 13739
= 13740 1
+ 1 13737
+ 5 13739
= 13743 8
= 13739 1
* 51 2276
+ 55 13746
* 51 464
+ 320 13748
= 13749 1
+ 1 13746
+ 5 13748
= 13752 8
spec 56 2276 1529
refl 13751
law 13755
subst 13753 13746 2276 13754 13756
+ 1 13748
= 13749 13758
refl 13747
law 13760
subst 13759 55 1 1910 13761
subst 13750 13751 4152 13757 13762
spec 2564 1 2565
spec 2563 2276 13764
subst 13745 13747 4152 13763 13765
refl 13742
law 13767
subst 13744 13737 4152 13766 13768
+ 1 13739
= 13740 13770
refl 13738
law 13772
subst 13771 55 1 1910 13773
subst 13741 13742 4153 13769 13774
spec 2563 4152 13764
subst 13736 13738 4153 13775 13776
refl 13733
law 13778
subst 13735 13728 4153 13777 13779
+ 1 13730
= 13731 13781
refl 13729
law 13783
subst 13782 1288 51 2548 13784
subst 13732 13733 4154 13780 13785
spec 2560 4153 2566
subst 13727 13729 4154 13786 13787
refl 13678
law 13789
subst 13726 13676 4154 13788 13790
subst 13682 13683 13628 13724 13791
spec 2583 4154 4213
subst 13626 13678 13628 13792 13793
subst 13626 13628 13442 13675 13794
* 226 3321
* 2530 1302
= 13797 2581
refl 13796
law 13799
subst 13798 3321 4154 4229 13800
* 1 1302
= 13446 13802
refl 13444
law 13804
subst 13803 203 226 3535 13805
subst 13620 13796 13621 13801 13806
subst 13620 13621 13442 13795 13807
refl 13445
law 13809
subst 13619 13444 13442 13808 13810
subst 13449 13601 13450 13618 13811
subst 13449 13450 13443 13600 13812
subst 13448 13445 13443 13813 13810
+ 51 4152
* 2528 13815
+ 51 2530
+ 51 13622
* 13817 13818
= 13819 1
+ 1 13627
+ 51 13821
+ 13815 13822
+ 5 13629
+ 51 13824
+ 13818 13825
= 13826 1
+ 4152 13822
+ 51 13828
+ 13622 13825
+ 51 13830
= 13831 226
= 13830 1
+ 2276 13822
+ 1 13834
+ 464 13825
+ 5 13836
= 13837 8
= 13836 1
+ 2276 13821
+ 51 13840
+ 464 13824
+ 51 13842
= 13843 226
= 13842 1
spec 4255 13627 4261
subst 13845 13645 13440 13652 13846
refl 13841
law 13848
subst 13844 13840 13440 13847 13849
spec 13496 13821 13497
subst 13839 13841 13466 13850 13851
refl 13835
law 13853
subst 13838 13834 13466 13852 13854
spec 13654 13822 13655
subst 13833 13835 13467 13855 13856
subst 13833 13467 13442 13468 13857
refl 13829
law 13859
subst 13832 13828 13442 13858 13860
+ 13818 1
+ 51 13653
= 13862 13863
spec 2534 4152 2535
spec 13864 13822 13865
subst 13827 13829 13443 13861 13866
* 51 13815
* 226 13815
+ 13868 13869
* 51 13818
* 2530 13818
+ 13871 13872
= 13873 1
+ 13815 13869
+ 13818 13872
= 13876 13862
= 13872 1
+ 1 13436
+ 13815 13879
+ 5 13451
+ 13818 13881
= 13882 1
+ 4152 13879
+ 51 13884
+ 13622 13881
+ 51 13886
= 13887 226
= 13886 1
+ 2276 13879
+ 1 13890
+ 464 13881
+ 5 13892
= 13893 8
spec 4255 13436 4261
refl 13891
law 13896
subst 13894 13890 13627 13895 13897
spec 13654 13879 13655
subst 13889 13891 13821 13898 13899
refl 13885
law 13901
subst 13888 13884 13821 13900 13902
spec 13864 13879 13865
subst 13883 13885 13822 13903 13904
* 1 13815
+ 13868 13906
* 5 13818
+ 13871 13908
= 13909 1
+ 13815 13906
+ 13818 13908
= 13912 13862
= 13908 1
+ 52 13696
+ 4173 13698
= 13916 1
+ 1 13696
+ 5 13698
= 13919 8
refl 13918
law 13921
subst 13920 13696 13436 13705 13922
+ 1 13698
= 13916 13924
refl 13915
law 13926
subst 13925 52 1 4177 13927
subst 13917 13918 13879 13923 13928
spec 4183 4152 4185
subst 13914 13915 13879 13929 13930
refl 13911
law 13932
subst 13913 13906 13879 13931 13933
+ 1 13908
= 13909 13935
= 13871 1
+ 1288 13737
+ 1288 13739
= 13939 1
+ 51 13737
+ 51 13739
= 13942 226
refl 13941
law 13944
subst 13943 13737 4152 13766 13945
= 13939 13770
refl 13938
law 13948
subst 13947 1288 51 2548 13949
subst 13940 13941 13815 13946 13950
spec 2560 4152 2566
subst 13937 13938 13815 13951 13952
refl 13907
law 13954
subst 13936 13868 13815 13953 13955
subst 13910 13911 13880 13934 13956
spec 2583 13815 4213
subst 13878 13907 13880 13957 13958
subst 13878 13880 13822 13905 13959
refl 13875
law 13961
subst 13877 13869 13822 13960 13962
+ 1 13872
= 13873 13964
refl 13870
law 13966
subst 13965 13868 13815 13953 13967
subst 13874 13875 13823 13963 13968
* 13817 1
+ 55 2581
= 13970 13971
spec 2584 226 2585
spec 13972 13815 13973
subst 13820 13870 13823 13969 13974
subst 13820 13823 13443 13867 13975
* 203 1
s 13977
* 2528 13978
* 13817 13433
= 13980 13970
= 13433 1
+ 4152 51
+ 13622 51
= 13984 1
+ 1 4231
spec 11672 2276 11674
+ 1 4276
+ 5 4278
= 13989 8
refl 13988
law 13991
subst 13990 4276 4231 4277 13992
spec 13654 51 13655
subst 13985 13988 13986 13993 13994
subst 13985 13986 13815 13987 13995
s 4152
= 1 13984
+ 4152 0
s 13999
+ 13622 0
s 14001
= 14002 203
add0 4152
law 14004
refl 14000
law 14006
subst 14003 13999 4152 14005 14007
addS 4152 0
law 14009
subst 13985 14000 13997 14008 14010
refl 13983
law 14012
subst 13998 13983 13997 14011 14013
= 13433 203
= 13432 1
* 226 1
* 2530 5
= 14018 1
+ 55 2276
+ 320 464
= 14021 4175
refl 14020
law 14023
subst 14022 55 1 1910 14024
spec 2583 1 4213
subst 14019 14020 4152 14025 14026
= 13432 64
refl 13977
law 14029
subst 14028 203 226 3535 14030
subst 14016 14017 4152 14027 14031
refl 13978
law 14033
subst 14015 13977 4152 14032 14034
subst 13982 13997 13983 14014 14035
subst 13982 13983 13815 13996 14036
refl 13979
law 14038
subst 13981 13978 13815 14037 14039
* 1 13433
= 13434 14041
s 203
= 4047 1
+ 226 51
+ 2530 51
= 14046 1
+ 51 2618
+ 51 3510
= 14049 226
refl 14048
law 14051
subst 14050 2618 226 3509 14052
spec 2533 51 4160
subst 14047 14048 2528 14053 14054
s 226
= 1 14046
+ 226 0
s 14058
+ 2530 0
s 14060
= 14061 203
add0 226
law 14063
refl 14059
law 14065
subst 14062 14058 226 14064 14066
addS 226 0
law 14068
subst 14047 14059 14056 14067 14069
refl 14045
law 14071
subst 14057 14045 14056 14070 14072
= 4047 203
refl 14043
law 14075
subst 14074 203 226 3535 14076
subst 14044 14056 14045 14073 14077
subst 14044 14045 2528 14055 14078
* 14043 13978
refl 14080
law 14081
subst 14042 14043 2528 14079 14082
subst 13435 13979 13816 14040 14083
subst 13435 13816 13443 13976 14084
subst 13435 13443 13445 13814 14085
subst 13431 203 5 5313 14086
mp 13425 13426 14087
intro 14088
mp 13422 1529 14089
intro 14090
gen 14091
mp 206 13415 14092
intro 14093
dne 14094
intro 14095
gen 14096
mp 472 13414 14097
intro 14098
imp 452 89
all 14100
= 8875 17
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 731 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
* 203 5
spec 255 14112 1529
spec 14111 17 14113
imp 739 89
all 14115
imp 14116 89
spec 14115 1 1529
imp 8882 739
* 504 1
+ 14120 5
= 14121 627
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 6497 14126
imp 14127 89
imp 14128 6506
all 14129
= 445 634
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 344 14135
imp 14136 89
= 634 346
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 344 14142
imp 14143 89
imp 14137 14144
all 14145
all 14146
spec 456 122 1529
spec 14147 17 14148
spec 14130 5 14149
spec 14119 1 14150
mp 452 14151 1529
mp 353 14118 14152
intro 14153
mp 14117 1529 14154
intro 14155
gen 14156
mp 14101 14114 14157
intro 14158
dne 14159
gen 14160
gen 14161
gen 14162
mp 463 14099 14163
intro 14164
mp 451 1529 9021
intro 14166
dne 14167
mp 344 1529 14168
mp 449 1529 1529
intro 14170
intro 14171
mp 451 1529 14172
intro 14173
dne 14174
spec 583 1 1529
= 1 9034
subst 14177 445 137 1529 9044
subst 5222 445 346 9045 14178
mp 347 14176 14179
intro 14180
mp 585 1529 14181
intro 14182
gen 14183
mp 448 14175 14184
intro 14185
dne 14186
mp 350 14169 14187
intro 14188
intro 14189
gen 14190
gen 14191
gen 14192
gen 14193
mp 457 14165 14194
intro 14195
imp 4082 429
imp 230 14197
all 14198
imp 14199 433
imp 14200 89
imp 14201 89
imp 230 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 441 14207
all 14208
= 8 0
imp 14210 89
all 14211
imp 14212 89
imp 14213 429
imp 230 14214
all 14215
imp 14216 210
imp 14217 89
imp 14218 89
imp 230 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
ind 441
= 59 178
imp 14226 89
all 14227
imp 14228 89
imp 14213 14229
imp 230 14230
all 14231
imp 112 89
imp 14232 14233
imp 14234 89
imp 14235 89
imp 236 14236
imp 14237 89
spec 14222 203 1529
mp 236 1529 12659
= 226 0
imp 14241 89
all 14242
imp 14243 89
spec 191 0 1529
spec 2982 1 2983
spec 2981 0 14246
mp 230 14247 1529
mp 14213 14248 1529
mp 14244 14245 14249
intro 14250
dne 14251
intro 14252
intro 14253
gen 14254
mp 14232 1529 14255
mp 112 14256 8857
intro 14257
mp 14235 14240 14258
intro 14259
mp 14238 14239 14260
intro 14261
mp 14224 14225 14262
= 8 676
imp 14264 89
all 14265
imp 14266 89
imp 14267 429
imp 230 14268
all 14269
imp 14270 3128
imp 14271 89
imp 14272 89
imp 230 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
* 5 178
= 226 14279
imp 14280 89
all 14281
imp 14282 89
* 17 238
= 59 14284
imp 14285 89
all 14286
imp 14287 89
imp 4082 14288
imp 230 14289
all 14290
= 123 14279
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14291 14296
imp 14297 89
imp 14298 89
imp 14283 14299
imp 14300 89
spec 14276 4223 1529
= 226 178
imp 14303 89
all 14304
imp 14305 89
spec 397 1 1529
spec 396 6 14307
mp 230 14308 1529
spec 236 5 1529
mp 14306 14309 14310
mp 14283 1529 14311
= 1 178
imp 14313 89
= 70 158
imp 14315 89
all 14316
imp 14317 89
imp 1692 14318
spec 410 1 1529
spec 409 5 14320
spec 14319 178 14321
imp 487 539
imp 230 14323
spec 14324 1 1529
mp 230 14325 1529
spec 412 17 12011
spec 219 178 4433
mp 4082 14328 1529
mp 14314 14329 1529
mp 242 14327 14330
mp 425 14326 14331
mp 429 14322 14332
mp 14288 1529 14333
intro 14334
= 64 14279
spec 14286 5 1529
= 1985 14284
subst 1122 1 178 1529 1816
* 1 238
= 243 14340
spec 66 178 1529
spec 14341 5 14342
subst 14338 178 1 14339 14343
mp 14336 14337 14344
intro 14345
mp 14288 1529 14346
intro 14347
mp 14314 14335 14348
intro 14349
dne 14350
intro 14351
intro 14352
gen 14353
mp 14291 1529 14354
= 8 14279
imp 14356 89
all 14357
imp 14358 89
spec 4518 1 4519
spec 9760 4223 14360
mp 131 14361 1529
spec 420 1 1529
spec 419 6 14363
mp 14306 14364 14310
mp 14359 14362 14365
mp 14295 14355 14366
intro 14367
mp 14298 14312 14368
intro 14369
mp 14301 14302 14370
intro 14371
intro 14372
mp 131 1529 1529
intro 14374
intro 14375
mp 434 1529 14376
intro 14377
dne 14378
mp 131 14373 14379
intro 14380
mp 432 1529 1529
intro 14382
intro 14383
mp 434 1529 14384
intro 14385
dne 14386
mp 432 14381 14387
intro 14388
mp 435 1529 1529
intro 14390
intro 14391
mp 437 1529 14392
intro 14393
dne 14394
mp 435 14389 14395
intro 14396
mp 437 1529 8175
intro 14398
dne 14399
mp 230 14397 14400
intro 14401
mp 438 14402 1529
mp 14278 1529 14403
intro 14404
gen 14405
mp 440 1529 14406
intro 14407
dne 14408
intro 14409
gen 14410
mp 14209 14263 14411
gen 14412
mp 443 14196 14413
intro 14414
+ 10285 1
= 14416 69
imp 14417 89
all 14418
imp 14419 89
= 25 10285
imp 14421 89
all 14422
imp 14423 89
= 123 11062
imp 14425 89
all 14426
imp 14427 89
+ 11062 1
= 14429 5
imp 14430 89
all 14431
imp 14432 89
imp 14433 131
imp 14428 14434
spec 9761 4173 9762
spec 14435 59 14436
= 5 4173
spec 9608 4173 9609
= 1 10285
refl 4173
law 14441
subst 14440 4173 5 3005 14442
mp 14438 14439 14443
mp 14424 14437 14444
= 14429 158
imp 14446 89
all 14447
imp 14448 89
imp 230 14449
imp 3196 14450
= 157 1000
imp 14452 89
all 14453
imp 14454 89
imp 118 14455
imp 3200 14456
all 14457
spec 3122 5 3123
spec 14458 51 14459
spec 14451 1 14460
mp 3086 14461 3134
mp 230 14462 1529
mp 14420 14445 14463
intro 14464
gen 14465
gen 14466
mp 421 14415 14467
intro 14468
+ 12691 1
= 14470 3510
imp 14471 89
all 14472
imp 14473 89
= 5401 18
imp 14475 89
all 14476
imp 14477 89
imp 14478 9758
all 14479
spec 176 5 1529
spec 14480 1 14481
spec 174 51 14482
= 179 3510
imp 14484 89
all 14485
imp 14486 89
= 14470 178
imp 14488 89
all 14489
imp 14490 89
+ 3843 1
= 14492 238
imp 14493 89
all 14494
imp 14495 89
= 14492 5
imp 14497 89
all 14498
imp 14499 89
imp 1613 14500
imp 14496 14501
+ 3848 1
= 14503 17
imp 14504 89
all 14505
imp 14506 89
= 14503 5
imp 14508 89
all 14509
imp 14510 89
imp 118 14511
imp 14507 14512
all 14513
spec 135 3510 1529
spec 14514 6 14515
spec 14502 2618 14516
= 3510 6
imp 12693 14500
spec 120 3510 1529
spec 14519 6 14520
refl 6
law 14522
subst 14313 6 2530 12708 14523
subst 12693 2530 6 14524 12690
mp 14518 14521 14525
mp 14491 14517 14526
= 7 3510
imp 14528 89
all 14529
imp 14530 89
spec 2918 2618 2923
mp 183 14532 1529
= 203 2618
spec 3503 2618 3504
subst 3511 2618 226 3509 3526
subst 3502 226 2618 14536 3535
mp 14534 14535 14537
mp 14531 14533 14538
mp 14487 14527 14539
mp 14474 14483 14540
intro 14541
gen 14542
gen 14543
mp 414 14469 14544
intro 14545
= 1002 286
imp 14547 89
all 14548
imp 14549 89
* 122 64
= 14551 69
spec 14548 64 1529
* 137 2232
= 14554 1
* 399 5
* 1000 17
= 14557 1985
refl 14556
law 14559
subst 14558 399 17 1529 14560
= 1 14557
spec 11552 1 11553
spec 2013 5 14563
subst 14562 14556 14551 14564 14560
subst 14555 14556 69 14561 14565
mp 14552 14553 14566
intro 14567
mp 14550 1529 14568
intro 14569
gen 14570
mp 402 1529 14571
intro 14572
dne 14573
intro 14574
gen 14575
gen 14576
gen 14577
mp 411 14546 14578
intro 14579
+ 1288 1
= 14581 69
imp 14582 89
all 14583
imp 14584 89
= 14581 5
imp 14586 89
all 14587
imp 14588 89
imp 14589 230
imp 1292 14590
spec 2982 1288 2983
spec 14591 59 14592
= 51 1288
imp 1942 230
spec 120 51 1529
spec 14595 1288 14596
mp 14594 14597 4341
mp 1292 14593 14598
= 14581 158
imp 14600 89
all 14601
imp 14602 89
imp 230 14603
imp 281 14604
= 9826 1000
imp 14606 89
all 14607
imp 14608 89
imp 118 14609
imp 483 14610
all 14611
spec 9841 5 9842
spec 14612 51 14613
spec 14605 1 14614
mp 308 14615 1529
mp 230 14616 1529
mp 14585 14599 14617
intro 14618
intro 14619
gen 14620
gen 14621
mp 398 14580 14622
intro 14623
= 51 327
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 325 14629
imp 14630 89
= 51 346
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 344 14636
imp 14637 89
s 11341
+ 14639 1
= 14640 360
imp 14641 89
all 14642
imp 14643 89
+ 365 11341
= 51 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14644 14650
imp 14651 89
imp 14638 14652
imp 338 14653
all 14654
all 14655
imp 14631 89
imp 14656 14657
imp 14658 89
imp 14659 89
imp 14631 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
spec 387 51 1529
s 1288
= 319 14667
imp 14668 89
all 14669
imp 14670 89
* 1 14667
+ 14672 51
= 51 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14671 14678
imp 14679 89
* 178 51
s 14681
= 7 14682
imp 14683 89
all 14684
imp 14685 89
* 1 14682
+ 14687 5
= 51 14688
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 14686 14693
imp 14694 89
+ 3684 1
* 358 51
s 14697
= 14696 14698
imp 14699 89
all 14700
imp 14701 89
* 1 14698
+ 14703 1987
= 51 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14702 14709
imp 14710 89
imp 14695 14711
imp 338 14712
all 14713
all 14714
imp 14680 89
imp 14715 14716
imp 14717 89
imp 14718 89
imp 14680 14719
imp 14720 89
spec 14663 51 1529
= 2482 14667
spec 14669 0 1529
= 1 14667
= 14667 1
= 14667 203
refl 14667
law 14728
subst 14727 1288 51 2548 14729
subst 14726 318 2486 2499 14730
subst 14725 14667 2486 14731 14729
subst 2485 2486 14667 14732 2511
mp 14723 14724 14733
intro 14734
mp 14671 1529 14735
* 0 14667
+ 14737 51
= 51 14738
spec 14675 0 1529
= 1 14738
= 14738 1
+ 0 51
spec 3 51 1529
= 14738 2618
= 14737 1
* 0 2486
spec 49 2486 1529
= 14737 48
refl 14737
law 14750
subst 14749 14667 2486 14731 14751
subst 14746 14747 0 14748 14752
refl 14738
law 14754
subst 14745 14737 0 14753 14755
subst 14742 14743 51 14744 14756
subst 14741 14738 51 14757 14755
mp 14739 14740 14758
intro 14759
mp 14677 14736 14760
intro 14761
mp 14680 1529 14762
mp 14715 1529 8264
mp 14680 14764 14762
intro 14765
mp 14718 14763 14766
intro 14767
mp 14721 14722 14768
intro 14769
mp 14665 14666 14770
intro 14771
gen 14772
mp 390 14624 14773
intro 14774
imp 4686 89
all 14776
imp 14777 89
imp 230 14778
spec 273 5 1529
spec 14779 1 14780
mp 230 14781 2315
imp 275 201
= 4489 137
imp 14784 89
imp 285 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 281 14790
imp 14791 89
imp 14783 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
= 122 0
imp 14798 201
+ 1000 1
= 14800 354
imp 14801 89
imp 1734 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 483 14807
imp 14808 89
imp 14799 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
spec 14812 5 1529
imp 14798 275
= 3056 354
imp 14817 89
imp 1734 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 483 14823
imp 14824 89
imp 14816 14825
imp 14826 89
imp 291 14827
= 137 0
imp 14829 276
= 3114 627
imp 14831 89
imp 10038 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 8334 14837
imp 14838 89
imp 14830 14839
imp 14840 89
imp 14804 14841
all 14842
= 261 627
imp 14844 89
imp 260 14845
imp 14846 89
= 287 634
imp 14848 89
imp 285 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 281 14854
imp 14855 89
imp 277 14856
imp 14857 89
imp 14847 14858
all 14859
all 14860
spec 302 122 1529
spec 14861 17 14862
spec 14843 5 14863
spec 14828 1 14864
mp 265 14865 1529
mp 298 14815 14866
intro 14867
mp 14814 1529 14868
intro 14869
gen 14870
mp 267 1529 14871
intro 14872
dne 14873
mp 14797 1529 14874
intro 14875
gen 14876
mp 270 14782 14877
intro 14878
dne 14879
mp 315 1529 14880
intro 14881
= 0 0
imp 201 14883
+ 5576 1
= 14885 17
imp 14886 89
imp 502 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 230 14892
imp 14893 89
imp 14884 14894
imp 14895 89
spec 313 0 1529
intro 2156
mp 14884 1529 14898
spec 2179 1 2180
mp 230 14900 1529
mp 2133 14901 2144
intro 14902
dne 14903
intro 14904
mp 14893 14899 14905
intro 14906
mp 14896 14897 14907
intro 14908
mp 315 1529 14909
intro 14910
mp 202 14882 14911
intro 14912
dne 14913
gen 14914
gen 14915
mp 317 14775 14916
intro 14917
imp 196 230
imp 14306 14919
spec 2982 203 2983
spec 14920 17 14921
spec 4654 1 4655
mp 107 14923 1621
mp 236 14922 14924
mp 260 1529 1529
intro 14926
intro 14927
mp 264 1529 14928
intro 14929
dne 14930
mp 260 14925 14931
mp 281 2977 14932
mp 2976 14933 2990
intro 14934
dne 14935
intro 14936
mp 277 1529 14937
spec 292 1 1529
mp 265 14939 1529
intro 14940
intro 14941
mp 295 14938 14942
intro 14943
intro 14944
gen 14945
gen 14946
gen 14947
gen 14948
mp 303 14918 14949
intro 14950
imp 14790 89
all 14952
imp 14953 89
= 261 354
imp 14955 89
imp 260 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
+ 13416 5
= 14965 137
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
imp 1585 14970
imp 14971 89
imp 14972 89
all 14973
spec 255 1 1529
spec 254 17 14975
+ 3629 1
= 14977 354
imp 14978 89
imp 11811 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
+ 683 1
= 14988 627
imp 14989 89
imp 11893 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
spec 14996 1 1529
imp 701 14967
imp 15000 89
spec 14982 5 1529
mp 14966 9257 1529
intro 15003
mp 15001 15002 15004
intro 15005
mp 14984 14999 15006
intro 15007
mp 14998 1529 15008
intro 15009
gen 15010
mp 14968 1529 15011
intro 15012
dne 15013
intro 15014
mp 14969 1529 1529
intro 15016
intro 15017
mp 14971 1529 15018
intro 15019
dne 15020
mp 14969 15015 15021
intro 15022
mp 1585 1529 1529
intro 15024
intro 15025
mp 14971 1529 15026
intro 15027
dne 15028
mp 1585 15023 15029
intro 15030
mp 14972 15031 1529
mp 14987 1529 15032
intro 15033
gen 15034
mp 14974 14976 15035
intro 15036
dne 15037
subst 14964 203 5 5313 15038
mp 14954 1529 15039
intro 15040
gen 15041
mp 206 13415 15042
intro 15043
dne 15044
intro 15045
gen 15046
gen 15047
mp 274 14951 15048
intro 15049
= 244 178
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 242 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 254 15060
all 15061
= 14965 0
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 1585 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
ind 254
+ 58 0
= 15074 0
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 236 15079
imp 15080 89
spec 15070 0 1529
* 203 0
+ 15083 0
= 15084 0
spec 15076 0 1529
* 6 0
+ 15087 0
= 15088 1
mul0 203
law 15090
add0 15083
law 15092
subst 15089 15083 0 15091 15093
mp 15085 15086 15094
intro 15095
mp 15078 14240 15096
intro 15097
mp 15081 15082 15098
intro 15099
mp 15072 15073 15100
+ 686 5
= 15102 238
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 11811 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
mp 248 1529 1529
intro 15113
intro 15114
mp 250 1529 15115
intro 15116
dne 15117
+ 9082 5
= 15119 676
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 11893 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
= 6 238
imp 15130 89
= 3981 676
imp 15132 89
all 15133
imp 15134 89
+ 686 178
= 15136 238
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15135 15141
imp 15142 89
spec 15127 6 1529
imp 12689 89
imp 15145 4077
imp 1613 15146
spec 220 6 1529
spec 15147 238 15148
mp 8213 15149 1529
mp 15131 15150 1529
mp 15135 1529 15151
+ 243 6
= 15153 178
spec 15138 1 1529
+ 683 178
= 15156 1
s 244
s 9067
= 15159 203
refl 15158
law 15161
subst 15160 244 17 1529 15162
addS 243 5
law 15164
subst 15157 15158 178 15163 15165
mp 15154 15155 15166
intro 15167
mp 15140 15152 15168
intro 15169
mp 15143 15144 15170
intro 15171
mp 15129 1529 15172
intro 15173
+ 686 0
= 15175 238
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 9815 15180
imp 15181 89
spec 15127 0 1529
spec 236 122 1529
mp 9815 1529 15184
* 238 203
+ 15186 0
= 15187 178
spec 15177 203 1529
+ 9504 0
= 15190 1
+ 243 238
= 9351 1
+ 64 1
+ 64 178
= 15194 15195
subst 14313 6 238 1529 14523
subst 5225 238 6 15197 5227
+ 58 6
refl 15199
law 15200
subst 15196 6 238 15198 15201
subst 15193 15153 178 15166 15202
mulS 238 1
law 15204
add0 15186
law 15206
subst 15191 15186 15192 15205 15207
subst 15191 15192 178 15203 15208
mp 15188 15189 15209
intro 15210
mp 15179 15185 15211
intro 15212
mp 15182 15183 15213
intro 15214
mp 15129 1529 15215
intro 15216
mp 15131 15174 15217
intro 15218
dne 15219
mp 15129 1529 15220
intro 15221
gen 15222
mp 247 15118 15223
intro 15224
dne 15225
intro 15226
mp 250 1529 9241
intro 15228
dne 15229
mp 242 15227 15230
mp 15112 1529 15231
intro 15232
gen 15233
mp 253 1529 15234
intro 15235
dne 15236
intro 15237
gen 15238
mp 15062 15101 15239
gen 15240
mp 256 15050 15241
intro 15242
gen 14924
mp 237 15243 15244
intro 15245
spec 208 1 1529
mp 202 15247 14903
intro 15248
gen 15249
mp 232 15246 15250
intro 15251
spec 2921 1 2922
spec 1615 5 15253
spec 7095 1 7096
mp 118 15255 1529
mp 197 15256 1529
mp 196 15254 15257
mp 214 15258 1529
mp 3421 3422 15259
intro 15260
dne 15261
intro 15262
intro 15263
gen 15264
gen 15265
mp 225 15252 15266
intro 15267
mp 202 15247 1529
spec 1364 1 1529
+ 676 5
= 15271 1
= 1 143
refl 145
law 15274
subst 15273 145 17 1529 15275
subst 1534 17 145 15276 1955
= 15271 138
+ 51 5451
+ 122 203
+ 137 6
= 1 15281
= 15281 1
+ 122 226
+ 137 2530
= 15285 1
+ 51 123
+ 51 5400
= 15288 226
spec 3845 1 3846
refl 15287
law 15291
subst 15289 123 5451 15290 15292
+ 137 226
+ 51 138
= 15294 15295
spec 10664 51 10665
spec 15296 1 15297
subst 15286 15287 15279 15293 15298
= 15281 138
refl 15280
law 15301
subst 15300 203 226 3535 15302
subst 15283 15284 15279 15299 15303
subst 15282 15280 15279 15304 15302
+ 3815 1
+ 3817 5
= 15307 1
+ 3817 1
= 15309 15295
spec 2534 122 2535
spec 15310 1 15311
subst 15308 15287 15279 15293 15312
= 15271 13
refl 780
law 15315
subst 15314 238 3815 3867 15316
subst 15272 15306 15279 15313 15317
subst 15272 15279 15280 15305 15318
subst 15278 203 5 5313 15319
subst 15272 145 17 15277 15320
mp 1606 15270 15321
intro 15322
mp 1366 1529 15323
intro 15324
gen 15325
mp 206 15269 15326
intro 15327
dne 15328
mp 1609 1529 15329
intro 15330
= 122 123
= 1 3851
refl 12694
law 15334
subst 15333 12694 17 13081 15335
subst 15332 0 1 2144 15336
subst 2142 25 5 1529 15337
mp 37 1529 15338
intro 15339
dne 15340
mp 1609 1529 15341
intro 15342
mp 202 15331 15343
intro 15344
dne 15345
mp 1609 1529 15346
intro 15347
gen 15348
mp 117 1529 15349
intro 15350
dne 15351
intro 15352
intro 15353
gen 15354
gen 15355
mp 221 15268 15356
intro 15357
= 8 178
imp 15359 89
all 15360
imp 15361 89
imp 1296 15362
all 15363
imp 216 15364
all 15365
imp 107 89
imp 15367 14213
all 15368
ind 216
mp 107 1529 1621
intro 15371
dne 15372
intro 15373
gen 15374
mp 15369 15370 15375
= 25 238
imp 15377 89
all 15378
imp 15379 89
spec 185 1 1529
spec 184 17 15381
spec 3129 1 1529
= 677 6
imp 15384 89
all 15385
imp 15386 89
imp 750 15387
spec 185 17 1529
spec 15388 1 15389
mp 131 15390 1529
subst 2797 203 5 5313 15391
mp 1609 1529 15392
intro 15393
mp 433 15383 15394
mp 425 15382 15395
subst 14267 203 5 5313 15396
mp 15380 1529 15397
intro 15398
gen 15399
mp 206 15269 15400
intro 15401
dne 15402
mp 15362 1529 15403
intro 15404
spec 107 6 1529
subst 4082 0 1 2144 15406
mp 15362 1529 15407
intro 15408
mp 202 15405 15409
intro 15410
dne 15411
intro 15412
gen 15413
intro 15414
gen 15415
mp 15366 15376 15416
mp 217 15358 15417
intro 15418
= 203 0
imp 15420 89
= 6 203
imp 15422 89
all 15423
imp 15424 89
imp 15421 15425
imp 208 15426
all 15427
imp 14883 89
= 0 203
imp 15430 89
all 15431
imp 15432 89
imp 15429 15433
ind 208
mp 14883 1529 2156
intro 15436
dne 15437
intro 15438
mp 15434 15435 15439
= 203 203
spec 15423 1 1529
refl 203
law 15443
mp 15441 15442 15444
intro 15445
intro 15446
intro 15447
gen 15448
mp 15428 15440 15449
mp 209 15419 15450
intro 15451
mp 196 15254 1529
spec 120 1 1529
spec 119 5 15454
subst 1209 5 1 1529 2065
mp 1122 15455 15456
mp 214 15453 15457
mp 3421 3422 15458
intro 15459
intro 15460
gen 15461
gen 15462
mp 200 15452 15463
intro 15464
nz 1
law 15466
+ 5 203
= 15468 3514
+ 1 6
= 15470 2506
= 6 0
imp 15471 15472
+ 1 178
= 15474 13
= 178 5
imp 15475 15476
all 15477
spec 46 203 1529
spec 15478 0 15479
spec 15473 5 15480
+ 17 6
= 15482 1
= 1 12694
refl 3514
law 15485
subst 15484 3514 5 12698 15486
subst 12673 5 3514 15487 1529
+ 17 2530
= 15489 1
+ 17 226
= 15491 12683
spec 10514 51 10515
spec 15492 1 15493
subst 15490 2532 12670 12681 15494
= 15482 25
refl 15468
law 15497
subst 15496 203 226 3535 15498
subst 15483 11671 12670 15495 15499
subst 15483 12670 7 12713 15500
subst 15483 7 3514 15488 15501
mp 15469 15481 15502
mp 15420 15467 15503
mp 89 1529 15504
intro 15505
gen 15506
mp 189 1529 15507
intro 15508
dne 15509
intro 15510
gen 15511
mp 192 15465 15512
intro 15513
spec 2914 1 1529
+ 238 5
= 15516 203
= 1 145
refl 25
law 15519
subst 15518 25 5 1529 15520
subst 1209 5 25 15521 2065
= 15516 1
+ 51 42
s 25
s 145
= 1 15526
= 15526 1
+ 42 51
+ 5776 51
= 15530 1
+ 1 12674
spec 11672 17 11674
+ 1 12691
+ 5 3843
= 15535 8
refl 15534
law 15537
subst 15536 12691 12674 13076 15538
+ 5776 1
= 15540 10512
spec 22 17 10232
spec 15541 51 15542
subst 15531 15534 15532 15539 15543
subst 15531 15532 15524 15533 15544
s 42
= 1 15530
+ 42 0
s 15548
+ 5776 0
s 15550
= 15551 203
add0 42
law 15553
refl 15549
law 15555
subst 15552 15548 42 15554 15556
addS 42 0
law 15558
subst 15531 15549 15546 15557 15559
refl 15529
law 15561
subst 15547 15529 15546 15560 15562
= 15526 203
refl 15525
law 15565
subst 15564 25 42 5813 15566
subst 15528 15546 15529 15563 15567
subst 15528 15529 15524 15545 15568
subst 15527 15525 15524 15569 15566
+ 3815 5
= 15571 1
+ 51 145
= 15573 226
refl 12683
law 15575
subst 15574 25 42 5813 15576
= 15306 15287
spec 2534 17 2535
spec 15578 1 15579
subst 15572 12683 15524 15577 15580
= 15516 13
refl 179
law 15583
subst 15582 178 12674 13091 15584
subst 15523 12682 15524 15581 15585
subst 15523 15524 15525 15570 15586
subst 15517 25 5 15522 15587
mp 180 15515 15588
intro 15589
mp 2916 1529 15590
intro 15591
gen 15592
mp 117 1529 15593
intro 15594
dne 15595
intro 15596
gen 15597
gen 15598
mp 186 15514 15599
intro 15600
spec 140 1 1529
+ 123 5
= 15603 18
= 5401 123
= 5400 122
imp 15605 15606
= 7669 8
= 7668 5
imp 15608 15609
all 15610
spec 40 123 1529
spec 15611 17 15612
spec 15607 5 15613
+ 5400 17
= 15615 1
+ 1 5776
+ 143 5
= 1 15618
= 15618 1
+ 5469 5
= 15621 1
+ 5 5451
spec 32 122 10530
+ 17 5400
= 15625 25
refl 10512
law 15627
subst 15626 123 5451 15290 15628
+ 5469 1
+ 17 138
= 15630 15631
spec 10196 122 10197
spec 15632 1 15633
subst 15622 10512 15623 15629 15634
subst 15622 15623 15617 15624 15635
= 15618 13
refl 169
law 15638
subst 15637 145 5776 6101 15639
subst 15620 15540 15617 15636 15640
subst 15619 169 15617 15641 15639
+ 5451 5
+ 5 137
+ 15644 17
= 15645 1
+ 1 145
+ 5 143
= 15648 8
refl 15647
law 15650
subst 15649 145 5776 6101 15651
+ 15644 1
= 15653 5382
spec 22 122 10232
spec 15654 5 15655
subst 15646 15647 15617 15652 15656
= 15615 42
refl 15603
law 15659
subst 15658 123 5451 15290 15660
subst 15616 15643 15617 15657 15661
subst 15616 15617 169 15642 15662
subst 15616 169 18 1529 15663
mp 15604 15614 15664
mp 124 15602 15665
intro 15666
mp 142 1529 15667
intro 15668
gen 15669
mp 172 1529 15670
intro 15671
dne 15672
intro 15673
gen 15674
gen 15675
gen 15676
mp 177 15601 15677
intro 15678
= 3756 156
imp 15680 89
all 15681
imp 15682 89
= 3768 1645
imp 15684 89
all 15685
imp 15686 89
+ 1987 1002
+ 1645 15688
= 15689 156
spec 15685 15688 1529
+ 3668 64
+ 3615 15692
= 15693 1999
= 1 5022
refl 594
law 15696
subst 15695 594 137 1529 15697
subst 4757 137 594 15698 9037
* 5022 5
+ 3668 15700
+ 3615 15701
* 5022 1
= 15702 15703
= 1 5400
refl 123
law 15706
subst 15705 123 17 1529 15707
subst 1534 17 123 15708 1955
= 15702 1
+ 1987 912
+ 5364 15711
+ 64 15712
* 594 123
* 5022 5400
= 1 15715
= 15715 1
+ 5 354
* 15718 5451
+ 17 627
* 15720 15644
= 15721 1
+ 64 1987
+ 5364 912
+ 15723 15724
+ 2232 3668
+ 5372 6428
+ 15726 15727
= 15728 1
+ 1987 15724
+ 64 15730
+ 3668 15727
+ 2232 15732
= 15733 10900
+ 3668 5377
+ 5372 3669
= 15735 15736
spec 13134 5364 13135
spec 15737 912 15738
refl 15731
law 15740
subst 15734 15730 15712 15739 15741
+ 15726 1
+ 2232 3669
= 15743 15744
spec 11009 1987 11010
spec 15745 15724 15746
subst 15729 15731 15713 15742 15747
* 5 5451
* 354 5451
+ 15749 15750
* 17 15644
* 627 15644
+ 15752 15753
= 15754 1
+ 15723 15750
+ 15726 15753
= 15757 15743
= 15753 1
+ 955 1645
+ 1077 3615
= 15761 1
+ 5364 1645
+ 5372 3615
= 15764 5377
spec 5413 122 5414
refl 15763
law 15767
subst 15765 1645 912 15766 15768
+ 1 3615
= 15761 15770
refl 15760
law 15772
subst 15771 955 5364 5415 15773
subst 15762 15763 15724 15769 15774
* 627 8
+ 1077 1079
= 15776 15777
* 634 8
+ 4813 4815
= 15779 15780
all 15781
spec 74 354 1529
spec 15782 1 15783
spec 15778 122 15784
subst 15759 15760 15724 15775 15785
refl 15756
law 15787
subst 15758 15750 15724 15786 15788
+ 1 15753
= 15754 15790
= 15752 1
+ 59 1987
+ 69 3668
= 15794 3670
refl 15793
law 15796
subst 15795 59 64 2970 15797
spec 10299 1 10300
spec 72 122 15799
subst 15792 15793 15723 15798 15800
refl 15751
law 15802
subst 15791 15749 15723 15801 15803
subst 15755 15756 15725 15789 15804
* 15720 1
+ 70 1079
= 15806 15807
* 145 1
+ 399 59
= 15809 15810
all 15811
spec 80 5 1529
spec 15812 354 15813
spec 15808 5451 15814
subst 15722 15751 15725 15805 15815
subst 15722 15725 15713 15748 15816
* 15718 123
* 15720 5400
= 15819 15806
refl 15818
law 15821
subst 15820 123 5451 15290 15822
* 1 5400
= 15715 15824
spec 5882 5 5883
refl 15714
law 15827
subst 15825 594 15718 15826 15828
subst 15717 15818 15719 15823 15829
subst 15717 15719 15713 15817 15830
subst 15716 15714 15713 15831 15828
+ 5364 1987
+ 64 15833
+ 912 15834
+ 5372 3668
+ 2232 15836
+ 6428 15837
= 15838 1
+ 912 15833
+ 64 15840
+ 6428 15836
+ 2232 15842
= 15843 10900
= 15842 1
+ 912 1987
+ 5364 15846
+ 6428 3668
+ 5372 15848
= 15849 5377
+ 6428 1
+ 1 6428
= 15851 15852
spec 15 912 1529
spec 15853 1987 15854
refl 15847
law 15856
subst 15850 15846 15711 15855 15857
+ 6428 5377
+ 5372 15851
= 15859 15860
+ 6463 8
+ 6463 1
+ 5 15863
= 15862 15864
all 15865
spec 34 912 1529
spec 15866 5364 15867
spec 15861 1987 15868
subst 15845 15847 15712 15858 15869
refl 15841
law 15871
subst 15844 15840 15712 15870 15872
+ 6428 10900
+ 2232 15851
= 15874 15875
spec 15866 64 15867
spec 15876 15833 15877
subst 15839 15841 15713 15873 15878
* 594 1
+ 1987 15880
+ 912 15881
+ 6428 15701
= 15883 15851
= 15701 1
+ 64 5364
+ 1987 15886
+ 2232 5372
+ 3668 15888
= 15889 1
+ 1987 5364
+ 64 15891
+ 3668 5372
+ 2232 15893
= 15894 10900
spec 3671 5364 3672
refl 15892
law 15897
subst 15895 15891 15833 15896 15898
+ 3668 10900
= 15900 15744
spec 13134 64 13135
spec 15901 5364 15902
subst 15890 15892 15834 15899 15903
= 15701 3669
= 15700 1
* 15718 1
* 15720 5
= 15908 1
+ 59 955
+ 69 1077
= 15911 1
+ 64 955
+ 2232 1077
= 15914 10900
refl 15913
law 15916
subst 15915 955 5364 5415 15917
= 15911 5419
refl 15910
law 15920
subst 15919 59 64 2970 15921
subst 15912 15913 15886 15918 15922
spec 15808 1 15814
subst 15909 15910 15886 15923 15924
= 15700 64
refl 15880
law 15927
subst 15926 594 15718 15826 15928
subst 15906 15907 15886 15925 15929
refl 15881
law 15931
subst 15905 15880 15886 15930 15932
subst 15885 15887 15834 15904 15933
refl 15882
law 15935
subst 15884 15881 15834 15934 15936
+ 1 15701
= 15702 15938
+ 1645 15881
refl 15940
law 15941
subst 15939 1645 912 15766 15942
subst 15710 15882 15835 15937 15943
subst 15710 15835 15713 15879 15944
subst 15710 15713 15714 15832 15945
subst 15704 123 17 15709 15946
subst 15694 594 137 15699 15947
mp 15690 15691 15948
intro 15949
mp 15687 1529 15950
intro 15951
gen 15952
mp 126 1529 15953
intro 15954
dne 15955
mp 15683 1529 15956
intro 15957
gen 15958
mp 141 1529 15959
intro 15960
dne 15961
intro 15962
intro 15963
gen 15964
gen 15965
gen 15966
gen 15967
mp 168 15679 15968
intro 15969
+ 5326 1
= 15971 143
imp 15972 89
all 15973
imp 15974 89
+ 5337 1
= 15976 5326
imp 15977 89
all 15978
imp 15979 89
+ 5326 8
= 15981 143
spec 15978 8 1529
+ 5337 18
= 15984 5451
+ 5022 1
= 15984 15986
= 15984 1
+ 5 5515
+ 1 15989
+ 594 123
+ 5022 5400
= 1 15992
= 15992 1
+ 15718 5451
+ 15720 15644
= 15996 1
+ 1 5515
+ 5 15998
spec 32 5515 10530
+ 354 5451
+ 5 16001
+ 627 15644
+ 17 16003
= 16004 25
= 16003 1
+ 1 5326
+ 5 5337
= 16008 8
spec 5882 122 5883
refl 16007
law 16011
subst 16009 5326 5515 16010 16012
+ 634 8
+ 5 6011
= 16014 16015
all 16016
spec 34 354 1529
spec 16017 1 16018
spec 5767 122 16019
subst 16006 16007 15998 16013 16020
refl 16002
law 16022
subst 16005 16001 15998 16021 16023
+ 15720 1
+ 17 3218
= 16025 16026
spec 10196 354 10197
spec 16027 5451 16028
subst 15997 16002 15999 16024 16029
subst 15997 15999 15990 16000 16030
+ 15718 123
+ 15720 5400
= 16033 16025
refl 16032
law 16035
subst 16034 123 5451 15290 16036
+ 1 5400
= 15992 16038
refl 15991
law 16040
subst 16039 594 15718 15826 16041
subst 15994 16032 15995 16037 16042
subst 15994 15995 15990 16031 16043
subst 15993 15991 15990 16044 16041
+ 5515 13
+ 137 627
+ 16047 10241
= 16048 1
+ 1 15718
+ 122 16050
+ 5 15720
+ 137 16052
= 16053 1
+ 122 15718
+ 1 16055
+ 137 15720
+ 5 16057
= 16058 8
+ 137 25
= 16060 15631
spec 10664 5 10665
spec 16061 354 16062
refl 16056
law 16064
subst 16059 16055 15989 16063 16065
spec 5383 15718 10672
subst 16054 16056 15990 16066 16067
+ 354 13
+ 122 16069
+ 627 10241
+ 137 16071
= 16072 138
= 16071 1
+ 1 594
+ 5 5022
= 16076 8
refl 16075
law 16078
subst 16077 594 15718 15826 16079
spec 5767 5 16019
subst 16074 16075 16050 16080 16081
refl 16070
law 16083
subst 16073 16069 16050 16082 16084
+ 16047 1
+ 137 3218
= 16086 16087
+ 594 1
= 16089 10661
all 16090
spec 23 122 1529
spec 16091 354 16092
spec 16088 13 16093
subst 16049 16070 16051 16085 16094
subst 16049 16051 15990 16068 16095
+ 5515 8
+ 16047 18
= 16098 16086
refl 16097
law 16100
subst 16099 8 13 1908 16101
+ 1 18
= 15984 16103
refl 15981
law 16105
subst 16104 5326 5515 16010 16106
subst 15988 16097 16046 16102 16107
subst 15988 16046 15990 16096 16108
subst 15988 15990 15991 16045 16109
subst 15987 123 17 15709 16110
subst 15985 594 137 15699 16111
mp 15982 15983 16112
intro 16113
mp 15980 1529 16114
intro 16115
gen 16116
mp 126 1529 16117
intro 16118
dne 16119
mp 15975 1529 16120
intro 16121
gen 16122
mp 141 1529 16123
intro 16124
dne 16125
intro 16126
intro 16127
gen 16128
gen 16129
gen 16130
gen 16131
mp 155 15970 16132
intro 16133
= 5381 17
spec 3110 8 1529
+ 354 18
= 16137 1
= 16137 13
= 1 7668
subst 16140 5400 122 1529 7818
refl 122
law 16142
subst 1045 122 5400 16141 16143
+ 1 15644
+ 7668 5
= 1 16146
= 16146 1
+ 8000 5
= 16149 1
+ 5 3844
spec 32 137 10530
+ 17 594
= 16153 25
spec 5483 1 5484
refl 5382
law 16156
subst 16154 138 3844 16155 16157
+ 8000 1
+ 17 3108
= 16159 16160
spec 10196 137 10197
spec 16161 1 16162
subst 16150 5382 16151 16158 16163
subst 16150 16151 16145 16152 16164
= 16146 13
spec 5483 5 5484
refl 5401
law 16168
subst 16166 5400 15644 16167 16169
subst 16148 15653 16145 16165 16170
subst 16147 5401 16145 16171 16169
+ 137 13
+ 354 10241
= 16174 1
+ 5 7668
= 16176 8
refl 16038
law 16178
subst 16177 5400 15644 16167 16179
spec 5768 1 5769
spec 10663 5 16181
subst 16175 16038 16145 16180 16182
= 16137 3108
refl 5381
law 16185
subst 16184 8 13 1908 16186
subst 16138 16173 16145 16183 16187
subst 16138 16145 5401 16172 16188
subst 16139 5400 122 16144 16189
subst 16138 123 17 15709 16190
mp 16135 16136 16191
intro 16192
mp 3112 1529 16193
intro 16194
gen 16195
mp 126 1529 16196
intro 16197
dne 16198
mp 9758 1529 16199
intro 16200
gen 16201
mp 126 1529 16202
intro 16203
dne 16204
intro 16205
intro 16206
gen 16207
gen 16208
gen 16209
mp 136 16134 16210
intro 16211
= 3514 1
spec 116 0 1529
= 12694 1
subst 16215 5 1 1529 12698
mp 16213 16214 16216
intro 16217
intro 16218
gen 16219
gen 16220
mp 121 16212 16221
intro 16222
= 2618 203
spec 110 51 1529
= 1 6
subst 16226 203 226 3535 15444
subst 3512 226 203 16227 3509
mp 16224 16225 16228
intro 16229
gen 16230
mp 113 16223 16231
intro 16232
spec 105 1 1529
mp 3 16234 5592
intro 16235
gen 16236
mp 108 16233 16237
intro 16238
= 2506 1
spec 100 0 1529
mp 16240 16241 3518
intro 16242
gen 16243
mp 103 16239 16244
intro 16245
= 2204 0
spec 95 0 1529
mp 16247 16248 5601
intro 16249
gen 16250
mp 98 16246 16251
intro 16252
spec 90 51 1529
mp 53 16254 4177
intro 16255
gen 16256
mp 93 16253 16257
intro 16258
* 69 203
* 5 203
* 17 16261
= 16260 16262
imp 84 16263
all 16264
* 59 0
* 5 2204
= 16266 16267
ind 84
* 69 0
= 16270 1
= 4538 70
= 1 5576
refl 2204
law 16274
subst 16273 2204 0 5601 16275
refl 5576
law 16277
subst 16272 0 2204 16276 16278
= 1 4538
subst 16280 5576 0 2146 16278
subst 2133 5576 16267 16279 16281
mul0 59
law 16283
subst 16271 0 16267 16282 16284
mp 16268 16269 16285
* 286 6
= 16287 1
+ 82 69
* 286 5
+ 16290 286
= 16291 1
+ 83 69
+ 13356 286
= 16294 1
+ 59 5
* 17 16296
+ 69 17
* 122 16298
= 16299 399
* 17 6
= 1 16301
mulS 5 1
law 16303
refl 16261
law 16305
subst 16302 16261 16296 16304 16306
refl 16297
law 16308
subst 16300 16296 16261 16307 16309
= 1 16299
* 122 261
+ 13356 399
= 16312 16313
spec 11075 59 11076
spec 16314 5 16315
subst 16311 16297 16293 16316 16309
subst 16295 16297 16262 16310 16317
= 16291 12479
refl 16289
law 16320
subst 16319 82 83 1529 16321
subst 16292 16293 16262 16318 16322
mulS 69 1
law 16324
subst 16288 16289 16262 16323 16325
intro 16326
gen 16327
mp 16265 16286 16328
gen 16329
gen 16330
mp 87 16259 16331
intro 16332
* 954 5
= 16334 1
* 1 18
* 5 954
= 16337 1
+ 1985 64
+ 1987 2232
= 16340 1
+ 70 64
+ 158 2232
= 16343 4489
spec 66 1 1529
spec 65 5 16345
refl 16342
law 16347
subst 16344 64 59 16346 16348
+ 1 2232
= 16340 16350
spec 65 17 16345
refl 16339
law 16353
subst 16351 1985 70 16352 16354
subst 16341 16342 77 16349 16355
* 5 123
+ 1987 59
= 16357 16358
spec 73 17 4184
spec 16359 5 16360
subst 16338 16339 77 16356 16361
* 954 1
* 1 954
= 16363 16364
spec 66 18 1529
spec 16365 1 16366
subst 16335 16336 77 16362 16367
gen 16368
gen 16369
gen 16370
mp 81 16333 16371
intro 16372
* 17 15468
* 17 203
+ 69 16375
= 16374 16376
imp 72 16377
all 16378
* 5 2506
+ 59 5576
= 16380 16381
ind 72
* 17 3514
= 16384 1
= 69 1
+ 59 0
+ 69 0
= 16388 261
refl 16387
law 16390
subst 16389 0 5576 16281 16391
= 1 16388
add0 59
law 16394
subst 16393 16387 59 16395 16391
subst 16386 16387 16381 16392 16396
= 16384 70
refl 16380
law 16399
subst 16398 2506 1 3518 16400
subst 16385 59 16381 16397 16401
mp 16382 16383 16402
* 122 15482
= 16404 1
* 17 9
s 18
* 122 16407
= 16408 1
+ 68 17
* 122 18
+ 16411 122
= 16412 1
+ 71 17
+ 286 158
+ 16415 122
= 16416 1
+ 70 17
+ 69 16418
+ 158 122
+ 286 16420
= 16421 287
* 122 6
= 1 16423
mulS 17 1
law 16425
refl 16375
law 16427
subst 16424 16375 16418 16426 16428
refl 16419
law 16430
subst 16422 16418 16375 16429 16431
+ 16415 1
+ 286 4489
= 16433 16434
+ 1182 5
+ 16436 1
+ 1182 8
= 16437 16438
all 16439
spec 23 69 1529
spec 16440 70 16441
spec 16435 17 16442
subst 16417 16419 16376 16432 16443
= 16412 5451
refl 16410
law 16446
subst 16445 68 71 1529 16447
subst 16413 16414 16376 16444 16448
mulS 17 8
law 16450
subst 16409 16410 16376 16449 16451
= 16404 399
addS 5 1
law 16454
refl 16374
law 16456
subst 16453 15468 9 16455 16457
subst 16405 16406 16376 16452 16458
intro 16459
gen 16460
mp 16379 16403 16461
gen 16462
gen 16463
mp 75 16373 16464
intro 16465
= 16261 14112
imp 65 16467
all 16468
= 2204 48
ind 65
= 5576 1
subst 4573 48 0 4571 4575
subst 16472 0 48 16473 5601
mp 16470 16471 16474
= 16301 1
= 16298 1
+ 64 5
* 6 17
= 1 16479
spec 62 1 1529
spec 61 5 16481
refl 14112
law 16483
subst 16480 14112 16478 16482 16484
= 16298 42
refl 16296
law 16487
subst 16486 59 64 1529 16488
subst 16477 16478 14112 16485 16489
subst 16476 16296 14112 16490 16304
intro 16491
gen 16492
mp 16469 16475 16493
gen 16494
mp 67 16466 16495
intro 16496
* 6 203
+ 16261 203
= 16498 16499
imp 61 16500
all 16501
+ 2204 0
= 15083 16503
ind 61
= 15087 1
+ 5576 0
= 1 16507
add0 2204
law 16509
refl 16503
law 16511
subst 16508 16503 2204 16510 16512
subst 2133 2204 16503 16513 16276
subst 16506 0 16503 16514 15091
mp 16504 16505 16515
* 178 6
= 16517 1
+ 12924 178
= 16519 1
+ 60 6
+ 69 5
+ 16522 178
= 16523 1
+ 60 5
s 16525
+ 16522 17
s 16527
= 16528 1
+ 16296 1
s 16530
+ 16298 5
s 16532
= 16533 1
+ 16296 203
+ 16298 6
= 16536 15470
refl 16535
law 16538
subst 16537 16296 16261 16307 16539
= 1 16536
addS 16296 1
law 16542
subst 16541 16535 16531 16543 16539
subst 16534 16535 16499 16540 16544
= 16528 203
+ 16522 1
+ 261 5
= 16547 16548
+ 564 1
+ 287 5
= 16550 16551
all 16552
spec 29 59 1529
spec 16553 1 16554
spec 16549 5 16555
refl 16526
law 16557
subst 16546 16525 16530 16556 16558
subst 16529 16531 16499 16545 16559
addS 60 5
law 16561
subst 16524 16526 16499 16560 16562
= 16519 15474
subst 16564 58 60 1529 15201
subst 16520 16521 16499 16563 16565
mulS 6 1
law 16567
subst 16518 15199 16499 16566 16568
intro 16569
gen 16570
mp 16502 16516 16571
gen 16572
mp 63 16497 16573
intro 16574
* 51 203
= 16576 203
imp 56 16577
all 16578
* 51 0
= 16580 0
ind 56
mul0 51
law 16583
mp 16581 16582 16584
* 51 6
= 16586 1
+ 55 51
+ 320 51
= 16589 1
+ 55 0
s 16591
+ 320 0
s 16593
= 16594 1
subst 3528 55 1 1529 3530
= 16594 203
add0 55
law 16598
refl 16592
law 16600
subst 16597 16591 55 16599 16601
subst 16595 3498 203 16596 16602
addS 55 0
law 16604
subst 16590 16592 203 16603 16605
mulS 51 1
law 16607
subst 16587 16588 203 16606 16608
intro 16609
gen 16610
mp 16579 16585 16611
mp 57 16575 16612
intro 16613
= 4173 1
+ 2204 1
+ 5576 5
= 16617 1
= 16617 13
refl 16616
law 16620
subst 16619 2204 0 5601 16621
subst 16618 2 1 5592 16622
mulS 1 0
law 16624
subst 16615 16616 1 16623 16625
gen 16626
mp 54 16614 16627
intro 16628
* 0 203
= 16630 0
imp 49 16631
all 16632
= 1282 0
ind 49
mp 16634 16635 2203
* 0 6
= 16637 1
+ 48 0
+ 4572 0
= 16640 1
add0 48
law 16642
subst 16641 48 0 1529 16643
mulS 0 1
law 16645
subst 16638 16639 0 16644 16646
intro 16647
gen 16648
mp 16633 16636 16649
mp 50 16629 16650
intro 16651
= 123 25
imp 16653 9066
= 138 8
= 137 5
imp 16655 16656
all 16657
spec 40 17 1529
spec 16658 5 16659
spec 16654 1 16660
= 145 1
= 5776 1
spec 14 5 3508
subst 16663 13 8 16664 1529
subst 16662 42 8 16665 5813
mp 36 16661 16666
intro 16667
gen 16668
gen 16669
gen 16670
mp 47 16652 16671
intro 16672
+ 17 203
= 16674 15468
imp 16675 37
imp 38 16676
all 16677
= 3514 2506
imp 16679 114
ind 38
subst 16215 2506 1 3518 1529
subst 2999 3514 1 16682 15487
intro 16683
mp 16680 16681 16684
= 15525 9
inj 25 8
law 16687
+ 122 6
= 16689 1
subst 16690 15468 9 16455 1529
= 1 16689
addS 17 1
law 16693
refl 16674
law 16695
subst 16692 16674 15525 16694 16696
subst 15528 16674 9 16691 16697
mp 16686 16688 16698
mp 36 1529 16699
intro 16700
intro 16701
gen 16702
mp 16678 16685 16703
gen 16704
gen 16705
mp 41 16673 16706
intro 16707
+ 122 18
= 16709 1
+ 954 5
= 16711 1
+ 10241 1
+ 5365 1
= 16714 10927
spec 10196 17 10197
spec 16715 1 16716
= 16711 13
spec 5811 5 5812
refl 19
law 16720
subst 16718 18 10241 16719 16721
subst 16712 16713 31 16717 16722
= 1 16711
+ 954 1
= 16725 10926
spec 5403 5 5404
spec 16726 1 16727
subst 16724 19 20 16728 16721
subst 16710 19 31 16723 16729
gen 16730
gen 16731
gen 16732
mp 35 16708 16733
intro 16734
+ 17 13
+ 145 17
= 1 16737
spec 5403 1 5404
spec 10195 5 16739
refl 26
law 16741
subst 16738 26 16736 16740 16742
= 16709 123
refl 20
law 16745
subst 16744 8 13 1908 16746
subst 16710 16736 26 16743 16747
subst 16712 20 26 16748 16728
gen 16749
gen 16750
gen 16751
mp 30 16735 16752
intro 16753
+ 18 203
+ 17 15468
= 16755 16756
imp 21 16757
all 16758
+ 8 0
+ 5 2506
= 16760 16761
ind 21
+ 18 0
= 16764 1
= 18 25
= 1 3514
refl 2506
law 16768
subst 16767 2506 1 3518 16769
refl 8
law 16771
subst 16766 1 2506 16770 16772
add0 8
law 16774
subst 16765 8 16761 16773 16775
mp 16762 16763 16776
+ 954 6
= 16778 1
s 19
s 16711
= 16781 1
s 20
s 16709
= 16784 1
+ 17 9
+ 122 16407
= 16787 123
= 1 15482
subst 16789 15468 9 16455 15498
refl 16786
law 16791
subst 16788 9 15468 16790 16792
= 1 16787
addS 17 8
law 16795
subst 16794 16786 16783 16796 16792
subst 16785 16786 16756 16793 16797
= 16781 203
refl 16780
law 16800
subst 16799 19 20 1529 16801
subst 16782 16783 16756 16798 16802
addS 18 1
law 16804
subst 16779 16780 16756 16803 16805
intro 16806
gen 16807
mp 16759 16777 16808
gen 16809
gen 16810
mp 24 16754 16811
intro 16812
= 15468 12665
imp 14 16814
all 16815
= 2506 2
ind 14
+ 0 5
= 1 16819
refl 2
law 16821
subst 16820 2 1 5592 16822
subst 16213 1 2 16823 3518
mp 16817 16818 16824
= 16407 1
s 13
= 1 12668
spec 11 1 1529
spec 10 5 16829
subst 16828 12665 16827 16830 12718
= 16407 203
refl 9
law 16833
subst 16832 8 13 1529 16834
subst 16826 16827 12665 16831 16835
subst 15483 9 12665 16836 16455
intro 16837
gen 16838
mp 16816 16825 16839
gen 16840
mp 16 16813 16841
intro 16842
+ 6 203
s 15468
= 16844 16845
imp 10 16846
all 16847
+ 203 0
= 16849 3513
ind 10
+ 6 0
= 16852 1
subst 15422 1 2506 16770 15444
add0 203
law 16855
subst 16853 203 3513 16854 16856
mp 16850 16851 16857
+ 178 6
= 16859 1
s 7
s 12671
= 16862 1
s 9
s 16407
= 16865 203
refl 16864
law 16867
subst 16866 9 15468 16790 16868
= 16862 203
refl 16861
law 16871
subst 16870 7 9 1529 16872
subst 16863 16864 16845 16869 16873
addS 6 1
law 16875
subst 16860 16861 16845 16874 16876
intro 16877
gen 16878
mp 16848 16858 16879
gen 16880
mp 12 16843 16881
intro 16882
+ 0 203
= 16884 203
imp 3 16885
all 16886
= 4324 0
ind 3
mp 16888 16889 4326
+ 0 6
= 16891 1
s 2
s 16819
= 16894 203
refl 16893
law 16896
subst 16895 2 1 1529 16897
addS 0 1
law 16899
subst 16892 16893 203 16898 16900
intro 16901
gen 16902
mp 16887 16890 16903
mp 4 16883 16904"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((Nat.succ n1) = n0) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False)) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + ((n0 * n1) * n3)) = (0 + ((n0 * n1) * n4))) → False)) → False) → False)) → False) → False)) → False)))))) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((Nat.succ n1) = n0) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False)) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n0 * n3)) = (0 + (n0 * n4)))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4)))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + ((n0 * n1) * n3)) = (0 + ((n0 * n1) * n4)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4)))))) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False)))))) ∧ (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False)))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3)))))))))))) :=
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
