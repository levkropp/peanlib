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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
* 5 5
+ 32 1
* 13 11
+ 33 34
* 13 3
+ 0 36
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
all 42
imp 43 7
imp 44 7
all 45
imp 46 7
s 2
s 48
* 49 11
+ 13 50
* 49 3
+ 48 52
= 51 53
imp 54 7
all 55
imp 56 7
imp 57 7
all 58
imp 59 7
imp 60 7
imp 47 61
imp 31 62
imp 26 63
all 64
all 65
* 11 11
* 67 3
= 68 5
imp 69 7
all 70
imp 71 7
imp 72 18
all 73
= 4 11
imp 75 7
all 76
imp 77 7
= 12 5
imp 79 7
all 80
imp 81 7
= 3 11
imp 19 83
imp 82 84
all 85
imp 86 7
imp 78 87
imp 88 7
+ 5 50
= 90 53
imp 91 7
all 92
imp 93 7
imp 94 7
all 95
imp 96 7
imp 97 7
imp 82 98
imp 89 99
all 100
imp 101 47
imp 74 102
all 103
imp 104 7
imp 66 105
imp 106 7
* 3 3
+ 67 108
= 5 109
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
= 5 68
imp 47 7
imp 117 118
imp 119 7
imp 120 7
all 121
imp 122 7
imp 123 7
all 124
imp 125 7
imp 116 126
imp 126 116
imp 128 7
imp 127 129
imp 130 7
all 131
+ 1 3
= 133 11
imp 134 7
all 135
imp 136 7
= 133 5
imp 138 7
all 139
imp 140 7
* 108 11
= 142 5
= 68 13
imp 144 7
all 145
imp 146 7
imp 147 18
all 148
imp 149 7
imp 143 150
imp 151 7
imp 152 7
imp 137 153
imp 154 7
imp 155 7
imp 141 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 161 7
all 162
imp 163 7
imp 137 164
all 165
= 27 13
imp 167 7
all 168
imp 169 7
= 5 0
imp 171 7
+ 13 3
= 173 1
imp 174 7
all 175
imp 176 7
= 11 0
imp 177 178
= 13 0
imp 180 178
* 1 11
s 182
= 4 183
imp 184 7
all 185
imp 186 7
* 3 183
+ 188 1
= 5 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 187 194
imp 195 7
s 5
+ 197 3
v n7
= 198 199
imp 200 7
all 201
imp 202 7
s 11
+ 204 3
* 197 13
s 206
= 205 207
imp 208 7
all 209
imp 210 7
v n4
* 3 207
+ 213 11
= 212 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 211 219
imp 220 7
v n8
* 11 222
s 223
+ 224 3
s 197
* 226 13
s 227
= 225 228
imp 229 7
all 230
imp 231 7
* 3 228
+ 233 223
= 212 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 232 239
imp 240 7
imp 221 241
imp 203 242
all 243
all 244
s 13
+ 246 3
v n5
s 248
* 249 11
s 250
= 247 251
imp 252 7
all 253
imp 254 7
* 3 251
+ 256 13
= 5 257
imp 258 7
all 259
imp 260 7
imp 261 7
imp 255 262
imp 263 7
imp 264 7
imp 245 265
imp 266 7
imp 267 7
imp 196 268
imp 269 7
imp 270 7
all 271
imp 272 7
imp 273 7
all 274
imp 275 7
* 3 11
= 277 212
imp 278 7
imp 276 279
imp 280 7
imp 281 7
all 282
imp 283 7
= 4 13
imp 285 7
all 286
imp 287 7
imp 180 7
= 36 11
imp 290 7
all 291
imp 292 7
imp 293 7
imp 289 294
imp 288 295
imp 296 7
imp 284 297
imp 298 7
imp 299 7
imp 181 300
imp 301 7
imp 302 7
imp 179 303
imp 304 7
imp 305 7
all 306
imp 307 7
+ 3 3
= 11 309
imp 310 7
all 311
imp 312 7
imp 308 313
imp 60 314
imp 172 315
imp 170 316
imp 26 317
all 318
all 319
imp 116 320
imp 320 116
imp 322 7
imp 321 323
imp 324 7
all 325
v n6
= 198 327
imp 328 7
all 329
imp 330 7
* 11 199
s 332
+ 333 3
= 334 228
imp 335 7
all 336
imp 337 7
+ 233 332
= 212 339
imp 340 7
all 341
imp 342 7
imp 343 7
imp 338 344
imp 345 7
imp 221 346
imp 331 347
all 348
all 349
s 212
* 351 11
s 352
= 247 353
imp 354 7
all 355
imp 356 7
* 3 353
+ 358 13
= 5 359
imp 360 7
all 361
imp 362 7
imp 363 7
imp 357 364
imp 365 7
imp 366 7
imp 350 367
imp 368 7
imp 369 7
imp 196 370
imp 371 7
imp 372 7
all 373
imp 374 7
imp 375 7
all 376
imp 377 7
imp 378 7
all 379
imp 380 7
all 381
all 382
imp 383 7
imp 326 384
imp 385 7
imp 166 386
imp 132 387
imp 107 388"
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
* 51 5
s 251
= 250 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 51
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 184 0
imp 266 89
all 267
imp 268 89
* 183 127
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 142 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
* 5 285
s 286
+ 287 1
s 183
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 142 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
imp 265 89
imp 308 309
imp 310 89
imp 311 89
imp 265 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
s 142
+ 322 1
= 323 127
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 17
imp 329 89
all 330
imp 331 89
s 161
+ 333 1
= 334 163
imp 335 89
all 336
imp 337 89
imp 123 338
imp 332 339
imp 327 340
all 341
all 342
all 343
all 344
= 7 17
imp 346 89
all 347
imp 348 89
imp 215 349
all 350
all 351
= 328 6
imp 353 89
all 354
imp 355 89
all 356
= 328 5
imp 358 89
all 359
imp 360 89
= 328 69
imp 362 89
all 363
imp 364 89
imp 361 365
imp 332 366
all 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 69
imp 375 89
all 376
imp 377 89
imp 374 378
all 379
all 380
all 381
= 25 69
imp 383 89
all 384
imp 385 89
imp 361 386
all 387
all 388
= 8 127
imp 390 89
all 391
imp 392 89
= 59 17
imp 394 89
all 395
imp 396 89
imp 393 397
imp 361 398
all 399
imp 136 89
imp 400 401
imp 402 89
imp 403 89
imp 361 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
* 271 1
+ 431 5
= 432 142
imp 433 89
all 434
imp 435 89
imp 436 89
imp 275 437
imp 438 89
imp 439 284
all 440
all 441
all 442
all 443
imp 284 89
all 445
imp 446 89
all 447
all 448
all 449
imp 361 212
all 451
* 5 5
* 5 453
s 454
= 58 455
imp 456 89
all 457
imp 458 89
imp 361 459
all 460
* 127 17
* 462 59
* 163 70
= 463 464
all 465
all 466
all 467
all 468
= 328 142
imp 470 89
all 471
imp 472 89
= 8 142
imp 474 89
all 475
imp 476 89
= 59 285
imp 478 89
all 479
imp 480 89
imp 477 481
imp 361 482
all 483
= 25 127
imp 485 89
all 486
imp 487 89
* 183 285
s 489
* 490 5
* 412 285
s 492
* 493 1
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 349 502
imp 488 503
imp 484 504
imp 473 505
all 506
all 507
all 508
all 509
s 70
* 5 511
+ 512 1
* 17 513
s 514
s 69
* 516 511
= 515 517
all 518
all 519
all 520
= 59 127
imp 522 89
all 523
imp 524 89
imp 219 525
imp 361 526
all 527
= 7 127
imp 529 89
all 530
imp 531 89
* 6 142
s 533
* 534 1
* 412 142
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 532 543
all 544
imp 545 89
all 546
imp 547 89
imp 528 548
imp 332 549
all 550
all 551
s 417
+ 462 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 412
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 184 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 285 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 285 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 328 127
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 393 606
imp 361 607
all 608
= 5 571
imp 610 89
all 611
imp 612 89
imp 613 89
imp 569 614
imp 615 89
= 184 285
imp 617 89
all 618
imp 619 89
v n6
* 183 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n7
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
= 127 630
imp 638 89
all 639
imp 640 89
imp 641 89
imp 627 642
imp 643 89
imp 637 644
imp 620 645
all 646
all 647
imp 648 89
imp 616 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 393 654
imp 609 655
imp 602 656
all 657
all 658
all 659
all 660
imp 284 477
all 662
all 663
all 664
all 665
s 285
= 323 667
imp 668 89
all 669
imp 670 89
* 322 5
+ 672 127
= 673 285
* 322 1
+ 675 17
= 676 285
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 412
imp 687 89
all 688
imp 689 89
+ 417 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 418 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 416 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 284 439
all 712
all 713
all 714
all 715
= 7 537
imp 717 89
all 718
imp 719 89
+ 570 5
= 285 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 578 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 637 754
imp 620 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 400 762
imp 361 763
all 764
all 765
all 766
all 767
+ 412 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 621
imp 784 89
all 785
imp 786 89
* 183 628
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 284
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 183 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 637
imp 620 837
all 838
all 839
= 184 127
imp 841 89
all 842
imp 843 89
= 285 747
imp 845 89
all 846
imp 847 89
imp 848 89
imp 745 849
imp 850 89
imp 851 637
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 628
s 862
+ 863 1
= 864 291
imp 865 89
all 866
imp 867 89
+ 296 862
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 284 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 265 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 621
= 184 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 127 285
s 901
+ 902 1
s 322
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 265 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
= 143 51
imp 936 89
all 937
imp 938 89
= 5 0
imp 939 940
= 17 0
imp 942 940
= 184 628
imp 944 89
all 945
imp 946 89
* 5 827
s 948
+ 949 1
= 950 291
imp 951 89
all 952
imp 953 89
+ 296 948
= 142 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 284 962
imp 947 963
all 964
all 965
* 667 5
s 967
= 769 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 127
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 981 89
imp 966 982
imp 983 89
imp 984 89
imp 265 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 64 127
imp 994 89
imp 993 995
imp 996 89
imp 997 89
all 998
imp 999 89
= 250 142
imp 1001 89
all 1002
imp 1003 89
imp 942 89
* 142 1
= 1006 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1004 1012
imp 1013 89
imp 1000 1014
imp 1015 89
imp 1016 89
imp 943 1017
imp 1018 89
imp 1019 89
imp 941 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
all 1028
all 1029
imp 940 89
imp 207 100
imp 1031 1032
all 1033
all 1034
imp 892 89
all 1036
imp 1037 89
all 1038
all 1039
= 70 5
imp 1041 89
all 1042
imp 1043 89
= 370 5
imp 1045 89
all 1046
imp 1047 89
imp 1044 1048
imp 374 1049
all 1050
all 1051
all 1052
* 5 621
s 1054
+ 1055 1
= 1056 291
imp 1057 89
all 1058
imp 1059 89
+ 296 1054
= 142 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 284 1068
imp 269 1069
all 1070
all 1071
= 769 252
imp 1073 89
all 1074
imp 1075 89
+ 257 127
= 17 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1076 1082
imp 1083 89
imp 1084 89
imp 1072 1085
imp 1086 89
imp 1087 89
imp 265 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
= 1 51
imp 1096 1097
all 1098
all 1099
= 769 906
imp 1101 89
all 1102
imp 1103 89
+ 911 127
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1104 1110
imp 1111 89
imp 1112 89
imp 900 1113
imp 1114 89
imp 1115 89
imp 265 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
* 5 794
s 1125
+ 1126 1
= 1127 291
imp 1128 89
all 1129
imp 1130 89
+ 296 1125
= 142 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
imp 284 1139
imp 947 1140
all 1141
all 1142
imp 1143 982
imp 1144 89
imp 1145 89
imp 265 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
* 1 127
= 5 1155
imp 1156 89
imp 1154 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1124 1162
all 1163
all 1164
all 1165
= 323 968
imp 1167 89
all 1168
imp 1169 89
+ 973 142
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1170 1176
imp 1177 89
imp 1178 89
imp 1143 1179
imp 1180 89
imp 1181 89
imp 265 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1154 119
imp 1190 1191
all 1192
all 1193
all 1194
all 1195
imp 787 963
all 1197
all 1198
imp 1199 881
imp 1200 89
imp 1201 89
imp 265 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
+ 794 621
= 184 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 963
all 1216
all 1217
* 285 127
s 1219
+ 1220 1
+ 621 142
s 1222
* 1223 5
s 1224
= 1221 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 1219
= 17 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1218 1239
imp 1240 89
imp 1241 89
imp 265 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1210 1250
all 1251
all 1252
imp 892 1253
all 1254
all 1255
all 1256
= 184 794
imp 1258 89
all 1259
imp 1260 89
imp 1261 963
all 1262
all 1263
* 893 5
s 1265
= 323 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 142
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1264 1280
imp 1281 89
imp 1282 89
imp 265 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 993 1044
imp 1291 1292
imp 147 1293
all 1294
all 1295
all 1296
all 1297
all 1298
* 462 1
= 1300 163
imp 1301 89
all 1302
imp 1303 89
imp 1304 1044
imp 1005 1305
all 1306
all 1307
all 1308
= 250 285
imp 1310 89
all 1311
imp 1312 89
v n10
* 5 1314
s 1315
+ 1316 1
= 1317 291
imp 1318 89
all 1319
imp 1320 89
+ 296 1315
= 142 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 284 1329
imp 947 1330
all 1331
all 1332
imp 1333 982
imp 1334 89
imp 1335 89
imp 265 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 994
all 1345
* 285 1
= 1347 5
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
= 184 827
imp 1353 89
all 1354
imp 1355 89
imp 1356 1330
all 1357
all 1358
s 628
* 1360 5
s 1361
= 769 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 127
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 1359 1376
imp 1377 89
imp 1378 89
imp 265 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 606
all 1388
= 143 17
imp 1390 89
all 1391
imp 1392 89
imp 1389 1393
imp 1393 1389
imp 1395 89
imp 1394 1396
imp 1397 89
imp 1352 1398
imp 1346 1399
imp 1005 1400
imp 1313 1401
all 1402
all 1403
all 1404
all 1405
all 1406
+ 285 1
= 1408 51
imp 1409 89
all 1410
imp 1411 89
imp 1412 942
= 127 0
imp 1414 942
imp 1261 1330
all 1416
all 1417
= 769 1266
imp 1419 89
all 1420
imp 1421 89
+ 1271 127
= 17 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
imp 1430 89
imp 1418 1431
imp 1432 89
imp 1433 89
imp 265 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
* 1 17
= 1443 142
imp 1444 89
imp 1442 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1414 89
= 1347 17
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1451 1456
imp 1313 1457
imp 1458 89
imp 1450 1459
imp 1460 89
imp 1461 89
imp 1415 1462
imp 1463 89
imp 1464 89
imp 1413 1465
imp 1466 89
imp 993 994
imp 1467 1468
all 1469
all 1470
all 1471
all 1472
all 1473
all 1468
imp 1022 1475
all 1476
all 1477
all 1478
all 1479
imp 1022 1013
all 1481
all 1482
all 1483
all 1484
imp 993 606
all 1486
imp 1022 1487
all 1488
all 1489
all 1490
all 1491
= 128 51
imp 1493 89
all 1494
imp 1495 89
imp 1496 940
= 0 0
imp 1498 940
= 64 0
imp 1500 89
imp 1154 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
= 250 127
imp 1507 89
all 1508
imp 1509 89
imp 1498 89
imp 1048 89
imp 1511 1512
imp 1510 1513
imp 1514 89
imp 1506 1515
imp 1516 89
imp 1517 89
imp 1499 1518
imp 1519 89
imp 1520 89
imp 1497 1521
imp 1522 89
imp 1523 940
all 1524
all 1525
all 1526
imp 1022 941
all 1528
all 1529
all 1530
all 1531
+ 621 1
= 1533 51
imp 1534 89
all 1535
imp 1536 89
imp 1537 1414
= 142 0
imp 1539 1414
v n11
* 5 1541
s 1542
+ 1543 1
= 1544 291
imp 1545 89
all 1546
imp 1547 89
+ 296 1542
= 142 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 284 1556
imp 1356 1557
all 1558
all 1559
imp 1560 1376
imp 1561 89
imp 1562 89
imp 265 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 1155 285
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 250 621
imp 1579 89
all 1580
imp 1581 89
imp 1539 89
* 621 1
= 1584 127
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1582 1590
imp 1591 89
imp 1578 1592
imp 1593 89
imp 1594 89
imp 1540 1595
imp 1596 89
imp 1597 89
imp 1538 1598
imp 1599 89
imp 1537 940
imp 1539 940
imp 947 1557
all 1603
all 1604
imp 1605 982
imp 1606 89
imp 1607 89
imp 265 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
= 64 285
imp 1617 89
imp 1616 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
= 1584 5
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1583 1628
imp 1582 1629
imp 1630 89
imp 1623 1631
imp 1632 89
imp 1633 89
imp 1602 1634
imp 1635 89
imp 1636 89
imp 1601 1637
imp 1638 89
= 127 5
imp 1639 1640
imp 1600 1641
all 1642
all 1643
all 1644
all 1645
all 1646
all 1647
imp 1639 89
all 1649
imp 1650 89
= 1 17
imp 1651 1652
all 1653
imp 1022 1654
all 1655
all 1656
all 1657
all 1658
imp 231 89
all 1660
imp 1661 89
imp 1662 206
all 1663
imp 397 397
imp 102 1665
all 1666
imp 1667 89
imp 92 1668
imp 1669 89
imp 1670 89
imp 102 1671
imp 1672 89
all 1673
+ 69 1
= 1675 127
imp 1676 89
imp 532 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 361 1685
all 1686
all 1687
= 1 127
imp 942 1689
+ 370 5
= 1691 142
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 532 1696
imp 1697 89
imp 602 1698
imp 1699 89
imp 1690 1700
imp 1701 89
imp 1679 1702
all 1703
all 1704
all 1705
all 1706
imp 940 1652
+ 70 5
= 1709 127
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 349 1714
imp 1715 89
imp 332 1716
imp 1717 89
imp 1708 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
all 1723
all 1724
imp 525 397
imp 606 1726
all 1727
imp 1728 89
imp 397 1729
imp 1730 89
imp 1731 89
imp 525 1732
imp 1733 89
imp 606 397
imp 525 1735
all 1736
imp 1737 89
imp 525 1738
imp 1739 89
imp 1740 89
imp 397 1741
imp 1742 89
imp 1734 1743
all 1744
all 1745
all 1746
= 370 18
imp 1748 89
all 1749
imp 1750 89
imp 1751 1048
imp 374 1752
all 1753
all 1754
all 1755
imp 1751 374
imp 1048 1757
all 1758
all 1759
all 1760
+ 17 163
+ 0 370
= 1762 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 1044
all 1771
all 1772
* 285 5
+ 142 1774
+ 127 1347
= 1775 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
+ 127 1774
+ 17 1347
= 1784 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 1775 1785
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1792 1799
imp 1783 1800
all 1801
all 1802
all 1803
all 1804
* 142 5
+ 127 1806
+ 17 1006
= 1807 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
+ 17 1806
+ 127 1006
= 1816 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1815 1824
all 1825
all 1826
all 1827
= 1006 127
imp 1829 89
all 1830
imp 1831 89
imp 1815 1792
imp 1832 1833
all 1834
all 1835
all 1836
all 1837
imp 1044 1770
all 1839
all 1840
imp 481 397
imp 606 1842
all 1843
imp 1844 89
imp 606 1845
imp 1846 89
imp 1847 89
imp 525 1848
imp 1849 89
imp 525 1842
all 1851
imp 1852 89
imp 606 1853
imp 1854 89
imp 1855 89
imp 397 1856
imp 1857 89
imp 1850 1858
imp 1783 1859
all 1860
all 1861
all 1862
all 1863
= 7 142
imp 1865 89
all 1866
imp 1867 89
+ 462 1
= 1869 142
imp 1870 89
imp 1868 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 602 1876
imp 1877 89
imp 943 1878
imp 1879 89
imp 1679 1880
all 1881
all 1882
all 1883
all 1884
imp 940 206
imp 332 1682
imp 1887 89
imp 1886 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
all 1893
all 1894
= 769 285
imp 1896 89
all 1897
imp 1898 89
* 142 127
+ 1900 17
= 1901 285
imp 1902 89
imp 1899 1903
imp 1904 89
= 7 285
imp 1906 89
all 1907
imp 1908 89
+ 1806 1
= 1910 285
imp 1911 89
imp 1909 1912
imp 1913 89
= 17 1
imp 1915 89
imp 1640 1916
imp 1917 89
imp 1914 1918
imp 1905 1919
all 1920
all 1921
all 1922
all 1923
all 1924
all 1925
imp 1702 1679
imp 1880 1927
imp 602 1928
all 1929
all 1930
all 1931
all 1932
imp 1702 1676
imp 1880 1934
all 1935
all 1936
all 1937
all 1938
+ 142 370
= 1762 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1720 1947
all 1948
all 1949
all 1950
= 5 17
imp 1414 1952
= 184 142
imp 1954 89
all 1955
imp 1956 89
+ 1006 17
= 1958 127
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 473 1965
imp 1966 89
imp 1953 1967
imp 1968 89
imp 481 1735
all 1970
imp 1971 89
imp 525 1972
imp 1973 89
imp 1974 89
imp 606 1975
imp 1976 89
imp 1858 1977
imp 1969 1978
all 1979
all 1980
all 1981
all 1982
imp 1734 89
all 1984
imp 1985 89
imp 488 1986
all 1987
all 1988
all 1989
all 1986
all 1991
imp 1044 1304
all 1993
all 1994
all 1995
= 370 285
imp 1997 89
all 1998
imp 1999 89
= 370 142
imp 2001 89
all 2002
imp 2003 89
= 59 621
imp 2005 89
all 2006
imp 2007 89
imp 481 606
imp 2008 2009
all 2010
imp 2011 89
imp 2004 2012
imp 2013 89
imp 2014 89
imp 2000 2015
imp 2016 89
* 17 285
= 59 2018
imp 2019 89
all 2020
imp 2021 89
* 17 142
= 59 2023
imp 2024 89
all 2025
imp 2026 89
* 17 127
= 59 2028
imp 2029 89
all 2030
imp 2031 89
imp 2027 2032
imp 2022 2033
imp 2017 2034
all 2035
all 2036
all 2037
all 2038
all 2039
imp 119 1044
all 2041
all 2042
imp 397 1097
imp 525 2044
all 2045
= 55 17
imp 2047 89
all 2048
imp 2049 89
= 59 51
imp 2051 89
all 2052
imp 2053 89
imp 397 2054
imp 525 2055
all 2056
imp 2057 89
imp 97 2058
imp 2059 89
imp 2060 89
imp 2050 2061
imp 2062 89
imp 2046 2063
all 2064
all 2065
imp 525 1097
imp 397 2067
all 2068
= 59 462
imp 2070 89
all 2071
imp 2072 89
imp 2073 525
imp 525 2073
imp 2075 89
imp 2074 2076
imp 2077 89
imp 2069 2078
all 2079
all 2080
all 2081
imp 606 1097
imp 397 2083
all 2084
imp 2073 397
imp 397 2073
imp 2087 89
imp 2086 2088
imp 2089 89
imp 2085 2090
all 2091
all 2092
all 2093
imp 1097 89
imp 2095 1689
imp 606 2096
all 2097
imp 2098 89
imp 1510 2099
imp 2100 89
imp 374 89
imp 378 89
imp 1512 2103
imp 2102 2104
imp 2101 2105
all 2106
all 2107
all 2108
= 250 628
imp 2110 89
all 2111
imp 2112 89
= 59 794
imp 2114 89
all 2115
imp 2116 89
= 1 628
imp 2095 2118
imp 2117 2119
all 2120
imp 2121 89
imp 2113 2122
imp 2123 89
= 285 0
imp 2125 89
+ 628 1
= 2127 51
imp 2128 89
all 2129
imp 2130 89
imp 2131 1414
imp 2125 1414
v n12
* 5 2134
s 2135
+ 2136 1
= 2137 291
imp 2138 89
all 2139
imp 2140 89
+ 296 2135
= 142 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 284 2149
imp 1356 2150
all 2151
all 2152
imp 2153 1376
imp 2154 89
imp 2155 89
imp 265 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
= 1443 621
imp 2165 89
imp 2164 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
* 628 1
= 2172 17
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2126 2177
imp 2113 2178
imp 2179 89
imp 2171 2180
imp 2181 89
imp 2182 89
imp 2133 2183
imp 2184 89
imp 2185 89
imp 2132 2186
imp 2187 89
imp 2131 942
imp 1539 942
imp 1261 2150
all 2191
all 2192
imp 2193 1431
imp 2194 89
imp 2195 89
imp 265 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 1618
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 2172 5
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 1583 2214
imp 2113 2215
imp 2216 89
imp 2209 2217
imp 2218 89
imp 2219 89
imp 2190 2220
imp 2221 89
imp 2222 89
imp 2189 2223
imp 2224 89
+ 127 17
= 2226 0
imp 2131 2227
* 285 142
= 2229 0
imp 2230 2227
+ 827 794
= 184 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 2150
all 2237
all 2238
+ 628 621
s 2240
* 2241 5
s 2242
= 769 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 127
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 89
imp 2239 2257
imp 2258 89
imp 2259 89
imp 265 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
* 1 69
* 621 285
= 2269 2270
imp 2271 89
imp 2268 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2230 89
= 2172 69
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2278 2283
imp 2113 2284
imp 2285 89
imp 2277 2286
imp 2287 89
imp 2288 89
imp 2231 2289
imp 2290 89
imp 2291 89
imp 2228 2292
imp 2293 89
imp 2225 2294
imp 2188 2295
imp 1583 2296
imp 2126 2297
imp 2124 2298
all 2299
all 2300
all 2301
all 2302
all 2303
all 2304
all 2305
imp 2230 1414
= 64 2270
imp 2308 89
imp 2164 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2278 2214
imp 2113 2315
imp 2316 89
imp 2314 2317
imp 2318 89
imp 2319 89
imp 2307 2320
imp 2321 89
imp 2322 89
imp 2132 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2125 942
= 64 621
imp 2330 89
imp 2204 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2126 2214
imp 2113 2337
imp 2338 89
imp 2336 2339
imp 2340 89
imp 2341 89
imp 2329 2342
imp 2343 89
imp 2344 89
imp 2189 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2131 940
imp 947 2150
all 2352
all 2353
imp 2354 982
imp 2355 89
imp 2356 89
imp 265 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 1618
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 2217
imp 2371 89
imp 2372 89
imp 1602 2373
imp 2374 89
imp 2375 89
imp 2351 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
= 17 8
imp 2381 2382
imp 2350 2383
imp 2328 2384
all 2385
all 2386
all 2387
imp 207 2388
imp 1031 2389
imp 2101 2390
all 2391
all 2392
all 2393
* 142 142
* 2395 127
= 285 2396
+ 794 1
= 2398 51
imp 2399 89
all 2400
imp 2401 89
imp 2402 1414
= 621 0
imp 2404 1414
v n13
* 5 2406
s 2407
+ 2408 1
= 2409 291
imp 2410 89
all 2411
imp 2412 89
+ 296 2407
= 142 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 284 2421
imp 1356 2422
all 2423
all 2424
imp 2425 1376
imp 2426 89
imp 2427 89
imp 265 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
= 64 628
imp 2437 89
imp 2436 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
= 250 794
imp 2444 89
all 2445
imp 2446 89
imp 2404 89
* 794 1
= 2449 5
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2447 2455
imp 2456 89
imp 2443 2457
imp 2458 89
imp 2459 89
imp 2405 2460
imp 2461 89
imp 2462 89
imp 2403 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2402 942
imp 1261 2422
all 2470
all 2471
imp 2472 1431
imp 2473 89
imp 2474 89
imp 265 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 2331
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2126 2454
imp 2447 2489
imp 2490 89
imp 2488 2491
imp 2492 89
imp 2493 89
imp 2329 2494
imp 2495 89
imp 2496 89
imp 2469 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2402 940
imp 947 2422
all 2504
all 2505
imp 2506 982
imp 2507 89
imp 2508 89
imp 265 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 1618
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 1583 2454
imp 2447 2523
imp 2524 89
imp 2522 2525
imp 2526 89
imp 2527 89
imp 1602 2528
imp 2529 89
imp 2530 89
imp 2503 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
+ 5 5
+ 2537 1
= 17 2538
imp 2536 2539
imp 2502 2540
imp 2468 2541
imp 2397 2542
imp 2126 2543
imp 2124 2544
all 2545
all 2546
all 2547
all 2548
all 2549
all 2550
all 2551
imp 1044 89
imp 1025 206
all 2554
imp 2553 2555
all 2556
all 2557
= 250 17
imp 2559 89
all 2560
imp 2561 89
imp 2095 1652
imp 525 2563
all 2564
imp 2565 89
imp 2562 2566
imp 2567 89
* 17 17
+ 2569 51
+ 2570 163
= 2571 1763
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
s 249
s 2582
* 2583 5
+ 127 2584
* 2583 1
+ 2582 2586
= 2585 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2581 2595
imp 1044 2596
imp 2568 2597
all 2598
all 2599
* 453 1
= 2601 17
imp 2602 89
all 2603
imp 2604 89
imp 2605 1097
all 2606
= 250 5
imp 2608 89
all 2609
imp 2610 89
= 1 5
imp 2095 2612
imp 397 2613
all 2614
imp 2615 89
imp 2611 2616
imp 2617 89
+ 17 2584
= 2619 2587
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 397 2627
imp 2618 2628
all 2629
imp 2630 2581
imp 2607 2631
all 2632
imp 2633 89
imp 2600 2634
imp 2635 89
* 1 1
+ 453 2637
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
= 17 2601
imp 2581 89
imp 2646 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2645 2655
imp 2655 2645
imp 2657 89
imp 2656 2658
imp 2659 89
all 2660
= 70 127
imp 2662 89
all 2663
imp 2664 89
imp 1414 940
= 64 142
imp 2667 89
imp 1154 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 1451 1512
imp 1510 2674
imp 2675 89
imp 2673 2676
imp 2677 89
imp 2678 89
imp 2666 2679
imp 2680 89
imp 2681 89
imp 1497 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
+ 1 1
= 5 2688
imp 2689 89
all 2690
imp 2691 89
imp 2687 2692
imp 2594 2693
imp 1005 2694
imp 2665 2695
imp 2568 2696
all 2697
all 2698
imp 2645 2699
imp 2661 2700
imp 2636 2701
all 2702
* 249 1
* 249 5
+ 2705 51
= 2704 2706
imp 2707 89
all 2708
all 2709
imp 2709 89
imp 2711 89
all 2712
imp 1154 397
all 2714
imp 1412 940
imp 1344 995
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 1005 1352
imp 1313 2722
imp 2723 89
imp 2721 2724
imp 2725 89
imp 2726 89
imp 943 2727
imp 2728 89
imp 2729 89
imp 2716 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 136
all 2736
imp 2715 2737
imp 2737 2715
imp 2739 89
imp 2738 2740
imp 2741 89
imp 207 2742
imp 1510 2743
all 2744
all 2745
all 2746
imp 787 1140
all 2748
all 2749
imp 2750 881
imp 2751 89
imp 2752 89
imp 265 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 525
all 2762
imp 1344 2668
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 1451 1352
imp 1313 2769
imp 2770 89
imp 2768 2771
imp 2772 89
imp 2773 89
imp 2666 2774
imp 2775 89
imp 2776 89
imp 2716 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 123
all 2783
imp 2763 2784
imp 2784 2763
imp 2786 89
imp 2785 2787
imp 2788 89
imp 1031 2789
imp 2101 2790
all 2791
all 2792
all 2793
imp 1442 2668
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 2771
imp 2800 89
imp 2801 89
imp 1415 2802
imp 2803 89
imp 2804 89
imp 1413 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2782 119
imp 2810 2811
all 2812
all 2813
all 2814
all 2815
= 184 51
imp 2817 89
all 2818
imp 2819 89
imp 2820 305
all 2821
all 2822
s 2705
= 769 2824
imp 2825 89
all 2826
imp 2827 89
* 1 2824
+ 2829 127
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2828 2835
imp 2836 89
imp 2837 89
imp 2823 2838
imp 2839 89
imp 2840 89
imp 265 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
all 2849
= 184 249
imp 2851 89
all 2852
imp 2853 89
imp 2854 305
all 2855
all 2856
* 127 127
s 2858
+ 2859 1
* 2582 5
s 2861
= 2860 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 2858
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
imp 2875 89
imp 2857 2876
imp 2877 89
imp 2878 89
imp 265 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
all 2887
= 2601 127
imp 2889 89
all 2890
imp 2891 89
imp 2892 1097
all 2893
imp 1025 1097
imp 374 2895
imp 1031 2896
imp 2894 2897
imp 2101 2898
all 2899
all 2900
all 2901
= 2704 5
imp 2903 89
all 2904
imp 2905 89
imp 2692 2906
imp 2906 2692
imp 2908 89
imp 2907 2909
imp 2910 89
all 2911
* 2637 5
= 2913 17
imp 2894 89
imp 2914 2915
imp 2916 89
imp 2917 89
imp 361 2918
imp 2919 89
imp 2920 89
imp 332 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 361 2929
all 2930
imp 2699 2645
imp 2931 2932
imp 2661 2933
imp 2636 2934
all 2935
imp 2932 89
imp 2700 2937
imp 2938 89
all 2939
hyp
spec 2702 1 2941
mp 2636 2942 2941
mp 2661 2943 2941
mp 2645 2944 2941
intro 2945
mp 2700 2941 2946
spec 2935 1 2941
mp 2636 2948 2941
mp 2661 2949 2941
mp 2931 2950 2941
mp 2699 2951 2941
intro 2952
mp 2932 2947 2953
intro 2954
gen 2955
mp 2940 2941 2956
imp 2761 89
all 2958
imp 2959 89
spec 1039 5 2941
spec 2960 1 2961
gen 2962
gen 2963
mp 1040 2957 2964
intro 2965
intro 2966
intro 2967
intro 2968
intro 2969
spec 2930 1 2941
= 0 1
imp 2972 89
imp 2973 361
imp 112 2974
spec 225 0 2941
spec 2975 1 2976
spec 112 1 2941
mp 112 2977 2978
refl 0
law 2980
subst 206 0 1 2941 2981
mp 206 2941 2982
intro 2983
mp 2973 2979 2984
mp 361 2971 2985
= 127 2638
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
= 142 2638
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 17 2913
imp 525 2627
imp 2618 3002
all 3003
+ 2570 1806
+ 0 1006
= 3005 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 142 2601
imp 3017 2647
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3000 3025
imp 3025 3000
imp 3027 89
imp 3026 3028
spec 2660 17 2941
mp 3027 2941 2941
intro 3031
intro 3032
mp 3029 3030 3033
intro 3034
dne 3035
= 127 2601
imp 3037 2647
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
spec 3023 1 2941
imp 3016 89
imp 3001 3044
imp 3045 89
spec 3040 5 2941
mp 3001 2941 2941
mp 3016 3048 2941
intro 3049
mp 3046 3047 3050
intro 3051
mp 3042 3043 3052
intro 3053
mp 3025 3036 3054
intro 3055
mp 2633 2941 2941
intro 3057
intro 3058
mp 2635 2941 3059
intro 3060
dne 3061
spec 2632 5 3062
mp 2894 3063 2941
mp 3004 3064 2941
mp 3016 3056 3065
intro 3066
imp 2687 89
all 3068
spec 1029 1 2941
spec 1028 5 3070
imp 2125 940
imp 993 2331
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 2126 1011
imp 1004 3078
imp 3079 89
imp 3077 3080
imp 3081 89
imp 3082 89
imp 3072 3083
imp 3084 89
imp 3085 89
imp 941 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 2735 89
all 3094
imp 3095 89
spec 1029 5 2941
spec 3096 127 3097
= 628 0
imp 3099 940
= 64 794
imp 3101 89
imp 1344 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3099 89
imp 3108 1352
imp 1313 3109
imp 3110 89
imp 3107 3111
imp 3112 89
imp 3113 89
imp 3100 3114
imp 3115 89
imp 3116 89
imp 2716 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 1616 995
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 1005 1628
imp 1582 3130
imp 3131 89
imp 3129 3132
imp 3133 89
imp 3134 89
imp 943 3135
imp 3136 89
imp 3137 89
imp 1601 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
spec 1029 17 2941
spec 3146 285 3147
* 249 127
+ 3149 51
= 2704 3150
imp 3151 89
all 3152
imp 3153 89
spec 2712 17 2941
* 249 17
+ 3156 51
+ 17 17
+ 3158 5
+ 127 127
+ 3160 1
= 3161 3150
imp 2404 942
imp 1442 2438
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 2448 1352
imp 1313 3169
imp 3170 89
imp 3168 3171
imp 3172 89
imp 3173 89
imp 3163 3174
imp 3175 89
imp 3176 89
imp 1413 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
= 1006 621
imp 3183 89
all 3184
imp 3185 89
= 2601 628
imp 3187 89
all 3188
imp 3189 89
imp 3190 1097
all 3191
= 1 142
imp 2095 3193
imp 481 3194
all 3195
imp 3196 89
imp 1004 3197
imp 3198 89
= 1 285
imp 2095 3200
imp 2008 3201
all 3202
imp 3203 89
imp 1313 3204
imp 3205 89
= 2601 794
imp 3207 89
all 3208
imp 3209 89
imp 3210 1097
all 3211
= 1347 628
imp 3213 89
all 3214
imp 3215 89
imp 1616 3102
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3108 1628
imp 1582 3222
imp 3223 89
imp 3221 3224
imp 3225 89
imp 3226 89
imp 3100 3227
imp 3228 89
imp 3229 89
imp 1601 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 1097
imp 3216 3236
imp 2448 3237
imp 3212 3238
imp 3206 3239
= 59 628
imp 3241 89
all 3242
imp 3243 89
= 1 621
imp 2095 3245
imp 3244 3246
all 3247
imp 3248 89
imp 1582 3249
imp 3250 89
= 1584 17
imp 3252 89
all 3253
imp 3254 89
imp 2365 995
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 1005 2214
imp 2113 3261
imp 3262 89
imp 3260 3263
imp 3264 89
imp 3265 89
imp 943 3266
imp 3267 89
imp 3268 89
imp 2351 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 1097
imp 3255 3275
imp 1031 3276
imp 2894 3277
imp 3251 3278
all 3279
spec 2901 127 2941
spec 3280 285 3281
spec 3240 5 3282
mp 3199 3283 2941
mp 3192 3284 2941
= 628 1
* 2395 285
* 285 285
* 3288 1
= 3289 0
refl 285
law 3291
subst 3245 285 0 2941 3292
mul0 2395
law 3294
subst 3290 0 285 3293 3295
subst 3286 3287 0 3296 2941
mp 2404 2941 3297
intro 3298
mp 2126 3285 3299
mp 3186 3300 2941
mp 3182 3301 2941
refl 5
law 3303
subst 1652 5 51 3302 3304
+ 1 51
= 3306 3150
= 1 3160
= 1 3149
= 3149 1
+ 51 51
* 3311 17
* 3311 127
= 3313 1
* 51 17
+ 3315 3315
* 51 127
+ 3317 3317
= 3318 1
+ 17 3315
+ 127 3317
= 3321 128
spec 56 17 2941
refl 3320
law 3324
subst 3322 3315 17 3323 3325
+ 1 3317
= 3318 3327
refl 3316
law 3329
subst 3328 3315 17 3323 3330
subst 3319 3320 3158 3326 3331
* 3311 1
+ 55 55
= 3333 3334
+ 51 5
* 3336 1
+ 55 59
= 3337 3338
all 3339
spec 80 51 2941
spec 3340 51 3341
spec 3335 17 3342
subst 3314 3316 3158 3332 3343
= 3149 1155
= 1 3311
= 3311 1
+ 51 0
s 3348
= 3349 208
add0 51
law 3351
refl 3349
law 3353
subst 3350 3348 51 3352 3354
addS 51 0
law 3356
subst 3347 3349 249 3355 3357
refl 3311
law 3359
subst 3346 3311 249 3358 3360
refl 3156
law 3362
subst 3345 249 3311 3361 3363
subst 3310 3312 3158 3344 3364
subst 3309 3156 3158 3365 3363
refl 3158
law 3367
subst 3308 3158 3156 3366 3368
refl 3157
law 3370
subst 3307 3156 3158 3369 3371
subst 3162 51 5 3305 3372
imp 1412 1414
imp 1387 2331
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2126 1352
imp 1313 3380
imp 3381 89
imp 3379 3382
imp 3383 89
imp 3384 89
imp 2133 3385
imp 3386 89
imp 3387 89
imp 3374 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
= 621 3287
* 3288 621
= 628 3395
imp 1537 942
= 794 0
imp 3398 942
imp 1261 1557
all 3400
all 3401
imp 3402 1431
imp 3403 89
imp 3404 89
imp 265 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
= 64 827
imp 3414 89
imp 3413 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3398 89
imp 3421 1628
imp 1582 3422
imp 3423 89
imp 3420 3424
imp 3425 89
imp 3426 89
imp 3399 3427
imp 3428 89
imp 3429 89
imp 3397 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 1537 1539
imp 2404 1539
= 184 1314
imp 3438 89
all 3439
imp 3440 89
imp 3441 1557
all 3442
all 3443
s 794
* 3445 5
s 3446
= 769 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 127
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 89
imp 3444 3461
imp 3462 89
imp 3463 89
imp 265 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 2438
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 2448 1628
imp 1582 3478
imp 3479 89
imp 3477 3480
imp 3481 89
imp 3482 89
imp 3437 3483
imp 3484 89
imp 3485 89
imp 3436 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
= 5 3161
imp 3235 3492
imp 3491 3493
imp 3435 3494
imp 3396 3495
imp 3108 3496
imp 3206 3497
* 621 621
* 3499 628
= 794 3500
= 827 0
imp 3502 1414
= 64 1314
imp 3504 89
imp 2164 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3502 89
imp 3511 2214
imp 2113 3512
imp 3513 89
imp 3510 3514
imp 3515 89
imp 3516 89
imp 3503 3517
imp 3518 89
imp 3519 89
imp 2132 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3099 942
imp 2204 3102
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3108 2214
imp 2113 3532
imp 3533 89
imp 3531 3534
imp 3535 89
imp 3536 89
imp 3526 3537
imp 3538 89
imp 3539 89
imp 2189 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3398 940
imp 2365 3415
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3421 2214
imp 2113 3552
imp 3553 89
imp 3551 3554
imp 3555 89
imp 3556 89
imp 3546 3557
imp 3558 89
imp 3559 89
imp 2351 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 2539
imp 3545 3566
imp 3525 3567
imp 3501 3568
imp 3421 3569
imp 3251 3570
all 3571
* 628 628
* 3573 794
= 827 3574
= 1314 0
imp 3576 1414
= 64 1541
imp 3578 89
imp 2436 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3576 89
imp 3585 2454
imp 2447 3586
imp 3587 89
imp 3584 3588
imp 3589 89
imp 3590 89
imp 3577 3591
imp 3592 89
imp 3593 89
imp 2403 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 2483 3415
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3421 2454
imp 2447 3605
imp 3606 89
imp 3604 3607
imp 3608 89
imp 3609 89
imp 3399 3610
imp 3611 89
imp 3612 89
imp 2469 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3502 940
imp 2517 3505
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3511 2454
imp 2447 3625
imp 3626 89
imp 3624 3627
imp 3628 89
imp 3629 89
imp 3619 3630
imp 3631 89
imp 3632 89
imp 2503 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 2539
imp 3618 3639
imp 3599 3640
imp 3575 3641
imp 3511 3642
imp 2124 3643
all 3644
all 3645
= 59 827
imp 3647 89
all 3648
imp 3649 89
= 1 794
imp 2095 3651
imp 3650 3652
all 3653
imp 3654 89
imp 2447 3655
imp 3656 89
* 794 794
* 3658 127
= 1314 3659
+ 827 1
= 3661 51
imp 3662 89
all 3663
imp 3664 89
imp 3665 1414
= 1541 0
imp 3667 1414
v n14
* 5 3669
s 3670
+ 3671 1
= 3672 291
imp 3673 89
all 3674
imp 3675 89
+ 296 3670
= 142 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3676 3682
imp 3683 89
imp 284 3684
imp 1356 3685
all 3686
all 3687
imp 3688 1376
imp 3689 89
imp 3690 89
imp 265 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 64 2134
imp 3700 89
imp 3699 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
= 250 827
imp 3707 89
all 3708
imp 3709 89
imp 3667 89
* 827 1
= 3712 5
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3710 3718
imp 3719 89
imp 3706 3720
imp 3721 89
imp 3722 89
imp 3668 3723
imp 3724 89
imp 3725 89
imp 3666 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3665 942
imp 3502 942
imp 1261 3685
all 3734
all 3735
imp 3736 1431
imp 3737 89
imp 3738 89
imp 265 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 3505
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3511 3717
imp 3710 3753
imp 3754 89
imp 3752 3755
imp 3756 89
imp 3757 89
imp 3733 3758
imp 3759 89
imp 3760 89
imp 3732 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3665 940
imp 947 3685
all 3768
all 3769
imp 3770 982
imp 3771 89
imp 3772 89
imp 265 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 1618
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 1583 3717
imp 3710 3787
imp 3788 89
imp 3786 3789
imp 3790 89
imp 3791 89
imp 1602 3792
imp 3793 89
imp 3794 89
imp 3767 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 2539
imp 3766 3801
imp 3731 3802
imp 3660 3803
imp 3585 3804
imp 3657 3805
all 3806
all 3807
all 3808
= 59 1314
imp 3810 89
all 3811
imp 3812 89
= 1 827
imp 2095 3814
imp 3813 3815
all 3816
imp 3817 89
imp 3710 3818
imp 3819 89
= 1541 2396
+ 1314 1
= 3822 51
imp 3823 89
all 3824
imp 3825 89
imp 3826 1414
= 2134 0
imp 3828 1414
v n15
* 5 3830
s 3831
+ 3832 1
= 3833 291
imp 3834 89
all 3835
imp 3836 89
+ 296 3831
= 142 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3837 3843
imp 3844 89
imp 284 3845
imp 1356 3846
all 3847
all 3848
imp 3849 1376
imp 3850 89
imp 3851 89
imp 265 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 64 2406
imp 3861 89
imp 3860 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
= 250 1314
imp 3868 89
all 3869
imp 3870 89
imp 3828 89
* 1314 1
= 3873 5
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3872 3878
imp 3871 3879
imp 3880 89
imp 3867 3881
imp 3882 89
imp 3883 89
imp 3829 3884
imp 3885 89
imp 3886 89
imp 3827 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3826 942
imp 1261 3846
all 3894
all 3895
imp 3896 1431
imp 3897 89
imp 3898 89
imp 265 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 2331
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 2126 3878
imp 3871 3913
imp 3914 89
imp 3912 3915
imp 3916 89
imp 3917 89
imp 2329 3918
imp 3919 89
imp 3920 89
imp 3893 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3826 940
imp 947 3846
all 3928
all 3929
imp 3930 982
imp 3931 89
imp 3932 89
imp 265 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 1618
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 1583 3878
imp 3871 3947
imp 3948 89
imp 3946 3949
imp 3950 89
imp 3951 89
imp 1602 3952
imp 3953 89
imp 3954 89
imp 3927 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 2539
imp 3926 3961
imp 3892 3962
imp 3821 3963
imp 3711 3964
imp 3820 3965
all 3966
all 3967
all 3968
all 3969
= 59 1541
imp 3971 89
all 3972
imp 3973 89
= 1 1314
imp 2095 3975
imp 3974 3976
all 3977
imp 3978 89
imp 3871 3979
imp 3980 89
+ 1541 1
= 3982 51
imp 3983 89
all 3984
imp 3985 89
imp 3986 1414
v n16
* 5 3988
s 3989
+ 3990 1
= 3991 291
imp 3992 89
all 3993
imp 3994 89
+ 296 3989
= 142 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
imp 3995 4001
imp 4002 89
imp 284 4003
imp 1356 4004
all 4005
all 4006
imp 4007 1376
imp 4008 89
imp 4009 89
imp 265 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 2438
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 250 1541
imp 4024 89
all 4025
imp 4026 89
* 1541 1
= 4028 5
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 2448 4033
imp 4027 4034
imp 4035 89
imp 4023 4036
imp 4037 89
imp 4038 89
imp 2405 4039
imp 4040 89
imp 4041 89
imp 3987 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 3986 942
imp 1261 4004
all 4049
all 4050
imp 4051 1431
imp 4052 89
imp 4053 89
imp 265 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 2331
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 2126 4033
imp 4027 4068
imp 4069 89
imp 4067 4070
imp 4071 89
imp 4072 89
imp 2329 4073
imp 4074 89
imp 4075 89
imp 4048 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 3986 940
imp 947 4004
all 4083
all 4084
imp 4085 982
imp 4086 89
imp 4087 89
imp 265 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 1618
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 1583 4033
imp 4027 4102
imp 4103 89
imp 4101 4104
imp 4105 89
imp 4106 89
imp 1602 4107
imp 4108 89
imp 4109 89
imp 4082 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 2539
imp 4081 4116
imp 4047 4117
imp 2397 4118
imp 2126 4119
imp 3981 4120
all 4121
all 4122
all 4123
all 4124
all 4125
spec 2551 127 2941
spec 4126 621 4127
spec 3970 142 4128
spec 3809 285 4129
spec 3646 1 4130
spec 3572 17 4131
spec 3498 5 4132
mp 3199 4133 2941
mp 2448 4134 2941
mp 3394 4135 2941
mp 3122 4136 2941
mp 3393 4137 2941
mp 3182 4138 2941
subst 119 3159 3157 3373 4139
spec 2911 1 2941
mp 2907 2941 2941
intro 4142
intro 4143
mp 2910 4141 4144
intro 4145
dne 4146
+ 285 2584
= 4148 2587
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
= 1006 628
imp 4156 89
all 4157
imp 4158 89
= 1347 794
imp 4160 89
all 4161
imp 4162 89
+ 621 2584
= 4164 2587
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 1616 3415
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 3424
imp 4177 89
imp 4178 89
imp 3546 4179
imp 4180 89
imp 4181 89
imp 1601 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 2692
imp 4171 4188
imp 3108 4189
imp 4163 4190
imp 3206 4191
= 70 827
imp 4193 89
all 4194
imp 4195 89
imp 1154 3505
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 3511 1512
imp 1510 4202
imp 4203 89
imp 4201 4204
imp 4205 89
imp 4206 89
imp 3619 4207
imp 4208 89
imp 4209 89
imp 1497 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 2692
imp 2594 4216
imp 3421 4217
imp 4196 4218
imp 2568 4219
all 4220
spec 4221 127 2941
spec 4192 1 4222
mp 3199 4223 2941
= 1584 628
imp 4225 89
all 4226
imp 4227 89
imp 2213 1351
imp 3216 4229
imp 1044 1627
imp 3255 4231
all 4232
spec 1052 127 2941
spec 4233 285 4234
spec 4230 621 4235
mp 3186 4236 2941
* 285 2395
= 4238 621
spec 4226 2395 2941
* 621 3288
= 4241 1
refl 621
law 4243
subst 2118 621 3287 2941 4244
* 142 285
* 142 4246
= 1 3395
* 285 1347
= 3289 4249
* 621 5
* 4251 1
* 621 59
= 4252 4253
all 4254
spec 86 142 2941
spec 4255 142 4256
spec 4250 285 4257
refl 3287
law 4259
subst 4248 3287 4247 4258 4260
* 142 2229
* 285 2270
= 4263 1347
* 1 621
= 1584 4265
spec 66 285 2941
spec 4266 142 4267
refl 4262
law 4269
subst 4264 2229 4246 4268 4270
* 4246 142
* 285 621
* 4273 1
* 285 1584
= 4274 4275
spec 4255 285 4256
spec 4276 142 4277
* 2229 142
* 2270 285
* 1 285
= 4280 4281
refl 4279
law 4283
subst 4282 2229 4246 4268 4284
= 1 4280
* 2270 1
* 621 1347
= 4287 4288
* 628 5
* 4290 1
* 628 59
= 4291 4292
all 4293
spec 86 285 2941
spec 4294 142 4295
spec 4289 142 4296
subst 4286 4279 4238 4297 4284
subst 4242 4279 4272 4285 4298
subst 4242 4272 4262 4278 4299
subst 4242 4262 4247 4271 4300
subst 4242 4247 3287 4261 4301
subst 4242 3287 621 4245 4302
mp 4239 4240 4303
intro 4304
mp 4228 4237 4305
mp 4159 4224 4306
mp 2448 4307 2941
mp 4155 4308 2941
mp 3122 4309 2941
mp 2692 4147 4310
subst 2906 1 3157 4140 4311
mp 3154 3155 4312
mp 89 2941 4313
intro 4314
gen 4315
mp 3124 3148 4316
intro 4317
dne 4318
mp 89 2941 4319
intro 4320
gen 4321
mp 3093 3098 4322
intro 4323
dne 4324
mp 89 2941 4325
intro 4326
gen 4327
mp 3069 3071 4328
intro 4329
dne 4330
intro 4331
intro 4332
intro 4333
gen 4334
mp 3004 3067 4335
intro 4336
* 453 17
= 1 4338
refl 2913
law 4340
subst 4339 2913 17 2941 4341
mp 3001 4337 4342
intro 4343
mp 2894 2941 2941
intro 4345
intro 4346
mp 2916 2941 4347
intro 4348
dne 4349
mp 2894 4344 4350
intro 4351
mp 2914 2941 2941
intro 4353
intro 4354
mp 2916 2941 4355
intro 4356
dne 4357
mp 2914 4352 4358
intro 4359
mp 2917 2941 2941
intro 4361
intro 4362
mp 2919 2941 4363
intro 4364
dne 4365
mp 2917 4360 4366
intro 4367
mp 361 2941 2941
intro 4369
intro 4370
mp 2919 2941 4371
intro 4372
dne 4373
mp 361 4368 4374
intro 4375
mp 2920 2941 2941
intro 4377
intro 4378
mp 2922 2941 4379
intro 4380
dne 4381
mp 2920 4376 4382
intro 4383
mp 332 2941 2941
intro 4385
intro 4386
mp 2922 2941 4387
intro 4388
dne 4389
mp 332 4384 4390
intro 4391
mp 2923 4392 2941
mp 3000 2941 4393
intro 4394
gen 4395
mp 2925 2941 4396
intro 4397
dne 4398
mp 2993 2941 4399
intro 4400
gen 4401
mp 2928 2986 4402
intro 4403
dne 4404
mp 2645 2941 4405
intro 4406
* 0 0
+ 4408 2637
= 5 4409
imp 4410 89
all 4411
imp 4412 89
spec 2643 0 2941
+ 4408 4408
= 1 4415
spec 4411 0 2941
= 4415 1
+ 0 0
add0 0
law 4420
+ 0 4408
= 4422 2
mul0 0
law 4424
refl 4422
law 4426
subst 4423 4408 0 4425 4427
+ 1 4408
= 4415 4429
refl 4415
law 4431
subst 4430 4408 0 4425 4432
subst 4418 4422 4419 4428 4433
subst 4418 4419 0 4421 4434
subst 4416 4415 0 4435 4432
subst 119 0 4415 4436 2941
mp 4416 4417 4437
intro 4438
mp 4413 4414 4439
intro 4440
mp 2645 2941 4441
intro 4442
mp 207 4407 4443
intro 4444
dne 4445
intro 4446
intro 4447
intro 4448
intro 4449
gen 4450
mp 2936 2970 4451
intro 4452
= 2704 17
imp 4454 89
all 4455
imp 4456 89
spec 4455 1 2941
= 2705 1
subst 1652 5 2688 2941 3304
* 3311 5
= 4461 1
+ 251 251
= 4463 1
+ 1 55
+ 5 251
= 4466 8
spec 56 1 2941
refl 4465
law 4469
subst 4467 55 1 4468 4470
+ 1 251
= 4463 4472
refl 3334
law 4474
subst 4473 55 1 4468 4475
subst 4464 4465 2688 4471 4476
spec 3335 1 3342
subst 4462 3334 2688 4477 4478
= 2705 64
refl 2704
law 4481
subst 4480 249 3311 3361 4482
subst 4459 3333 2688 4479 4483
subst 4459 2688 5 4460 4484
mp 2903 4458 4485
intro 4486
mp 4457 2941 4487
intro 4488
gen 4489
mp 2691 2941 4490
intro 4491
dne 4492
intro 4493
mp 2907 2941 4494
= 17 2688
imp 4496 89
all 4497
imp 4498 89
spec 4497 1 2941
= 1 2705
subst 4501 2704 5 2941 4482
subst 1915 2704 2688 4484 4502
mp 2689 4500 4503
intro 4504
mp 4499 2941 4505
intro 4506
gen 4507
mp 2905 2941 4508
intro 4509
dne 4510
intro 4511
mp 2908 4495 4512
intro 4513
gen 4514
mp 2912 4453 4515
intro 4516
= 8 51
imp 4518 89
all 4519
imp 4520 89
spec 229 1 2941
spec 228 51 4522
= 7 249
imp 4524 89
all 4525
imp 4526 89
spec 247 1 2941
spec 246 51 4528
imp 2611 89
imp 4530 4527
spec 351 249 2941
spec 4531 1 4532
= 17 51
= 51 17
= 51 1
imp 4536 89
imp 2611 4537
spec 204 51 2941
spec 4538 17 4539
mp 1510 2941 2941
intro 4541
intro 4542
mp 2100 2941 4543
intro 4544
dne 4545
mp 1510 4540 4546
refl 17
law 4548
subst 1689 17 51 2941 4549
mp 4535 4547 4550
intro 4551
* 2858 1
= 4553 17
imp 4554 89
all 4555
imp 4556 89
spec 2893 17 2941
imp 2854 877
all 4559
all 4560
s 3288
+ 4562 1
= 4563 2862
imp 4564 89
all 4565
imp 4566 89
+ 2867 3288
= 17 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
imp 4575 89
imp 4561 4576
imp 4577 89
imp 4578 89
imp 265 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 2854 1140
all 4588
all 4589
= 769 2862
imp 4591 89
all 4592
imp 4593 89
+ 2867 127
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 89
imp 4590 4603
imp 4604 89
imp 4605 89
imp 265 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 525
imp 2782 2611
all 4616
all 4615
imp 4618 4617
imp 4617 4618
imp 4620 89
imp 4619 4621
imp 1210 606
all 4623
imp 1651 123
all 4625
imp 4624 4626
imp 4626 4624
imp 4628 89
imp 4627 4629
imp 4630 89
imp 1005 4631
imp 3199 4632
imp 787 1330
all 4634
all 4635
imp 4636 881
imp 4637 89
imp 4638 89
imp 265 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 525
all 4648
imp 2365 2668
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 1451 2214
imp 2113 4655
imp 4656 89
imp 4654 4657
imp 4658 89
imp 4659 89
imp 2666 4660
imp 4661 89
imp 4662 89
imp 2351 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 123
all 4669
imp 4649 4670
imp 4670 4649
imp 4672 89
imp 4671 4673
imp 4674 89
imp 1031 4675
imp 3206 4676
all 4677
spec 2793 17 2941
spec 4678 5 4679
spec 4633 249 4680
mp 2101 4681 2941
mp 1031 4682 2941
mp 4620 2941 2941
intro 4684
intro 4685
mp 4622 4683 4686
intro 4687
dne 4688
imp 3413 1618
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 1631
imp 4695 89
imp 4696 89
imp 2190 4697
imp 4698 89
imp 4699 89
imp 3397 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 1651 119
imp 4705 4706
imp 2365 2331
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 2339
imp 4713 89
imp 4714 89
imp 3072 4715
imp 4716 89
imp 4717 89
imp 2351 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 119
imp 2350 4724
all 4725
imp 2483 2668
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 1451 2454
imp 2447 4732
imp 4733 89
imp 4731 4734
imp 4735 89
imp 4736 89
imp 1415 4737
imp 4738 89
imp 4739 89
imp 2469 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 2517 2668
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 4734
imp 4751 89
imp 4752 89
imp 2666 4753
imp 4754 89
imp 4755 89
imp 2503 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 119
imp 4745 4762
all 4763
all 4764
spec 2815 127 2941
spec 4765 17 4766
spec 4726 1 4767
spec 4707 5 4768
mp 2782 4769 2941
mp 2810 4770 2941
refl 1
law 4772
subst 2612 1 5 4771 4773
subst 2611 5 1 4774 2941
intro 4775
gen 4776
mp 4617 4689 4777
spec 4615 2569 4778
spec 2887 17 2941
mp 4587 4779 4780
mp 4557 4558 4781
mp 4534 4552 4782
intro 4783
mp 4530 4533 4784
mp 4527 4529 4785
mp 4521 4523 4786
imp 2782 361
imp 2820 1140
all 4789
all 4790
imp 4791 2838
imp 4792 89
imp 4793 89
imp 265 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 525
all 4803
all 4788
imp 4804 4805
imp 4805 4804
imp 4807 89
imp 4806 4808
spec 4633 51 4680
mp 2101 4810 2941
mp 1031 4811 2941
mp 4806 2941 2941
intro 4813
intro 4814
mp 4809 4812 4815
intro 4816
dne 4817
+ 893 1
= 4819 2824
imp 4820 89
all 4821
imp 4822 89
+ 2829 621
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 89
imp 4791 4832
imp 4833 89
imp 4834 89
imp 265 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 2820 963
all 4844
all 4845
+ 1360 1
= 4847 2824
imp 4848 89
all 4849
imp 4850 89
+ 2829 628
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4851 4857
imp 4858 89
imp 4859 89
imp 4846 4860
imp 4861 89
imp 4862 89
imp 265 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4846 2838
imp 4872 89
imp 4873 89
imp 265 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
= 142 1
imp 4882 4883
imp 4871 4884
imp 2820 1330
all 4886
all 4887
= 323 2824
imp 4889 89
all 4890
imp 4891 89
+ 2829 142
= 17 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4892 4898
imp 4899 89
imp 4900 89
imp 4888 4901
imp 4902 89
imp 4903 89
imp 265 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4888 2838
imp 4913 89
imp 4914 89
imp 265 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 119
imp 4912 4924
all 4925
imp 1605 1179
imp 4927 89
imp 4928 89
imp 265 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 1616 119
imp 4937 4938
all 4939
all 4940
spec 1195 127 2941
spec 4941 51 4942
spec 4926 127 4943
spec 4885 1 4944
spec 2849 127 2941
mp 4843 4945 4946
mp 4802 4947 2941
subst 606 127 1 4948 2941
intro 4949
gen 4950
mp 4804 4818 4951
spec 4788 1 4952
mp 1025 4953 2941
mp 361 4787 4954
intro 4955
intro 4956
intro 4957
intro 4958
intro 4959
gen 4960
gen 4961
gen 4962
mp 2902 4517 4963
intro 4964
imp 2820 1069
all 4966
all 4967
imp 4968 2838
imp 4969 89
imp 4970 89
imp 265 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 2854 1069
all 4980
all 4981
* 127 142
s 4983
+ 4984 1
= 4985 2862
imp 4986 89
all 4987
imp 4988 89
+ 2867 4983
= 17 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4989 4995
imp 4996 89
imp 4997 89
imp 4982 4998
imp 4999 89
imp 5000 89
imp 265 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 4979 5009
spec 934 1 2941
spec 933 51 5011
spec 5010 1 5012
spec 2849 1 2941
mp 2849 5013 5014
gen 5015
mp 2888 4965 5016
intro 5017
= 4985 2824
imp 5019 89
all 5020
imp 5021 89
+ 2829 4983
= 17 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5022 5028
imp 5029 89
imp 5030 89
imp 4968 5031
imp 5032 89
imp 5033 89
imp 265 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 1096 5042
spec 933 0 5011
spec 5043 51 5044
spec 320 1 2941
mp 320 5045 5046
subst 4979 55 1 4468 5047
gen 5048
mp 2850 5018 5049
intro 5050
= 127 17
= 1443 285
imp 5053 89
imp 1571 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 3255 89
imp 1583 5060
imp 1582 5061
imp 5062 89
imp 5059 5063
imp 5064 89
imp 5065 89
imp 1540 5066
imp 5067 89
imp 5068 89
imp 1538 5069
imp 5070 89
imp 2131 1539
imp 2125 1539
imp 3441 2150
all 5074
all 5075
imp 5076 3461
imp 5077 89
imp 5078 89
imp 265 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
= 1155 621
imp 5088 89
imp 5087 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
= 2172 127
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 2126 5099
imp 2113 5100
imp 5101 89
imp 5094 5102
imp 5103 89
imp 5104 89
imp 5073 5105
imp 5106 89
imp 5107 89
imp 5072 5108
imp 5109 89
imp 2164 2331
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 2339
imp 5116 89
imp 5117 89
imp 2133 5118
imp 5119 89
imp 5120 89
imp 2132 5121
imp 5122 89
= 142 127
imp 5123 5124
imp 5110 5125
imp 2402 2125
imp 2404 2125
= 184 1541
imp 5129 89
all 5130
imp 5131 89
imp 5132 2422
all 5133
all 5134
s 827
* 5136 5
s 5137
= 769 5138
imp 5139 89
all 5140
imp 5141 89
* 1 5138
+ 5143 127
= 17 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5142 5149
imp 5150 89
imp 5151 89
imp 5135 5152
imp 5153 89
imp 5154 89
imp 265 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
* 1 142
= 5164 628
imp 5165 89
imp 5163 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
= 2449 142
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 2448 5176
imp 2447 5177
imp 5178 89
imp 5171 5179
imp 5180 89
imp 5181 89
imp 5128 5182
imp 5183 89
imp 5184 89
imp 5127 5185
imp 5186 89
imp 2404 940
imp 2517 2438
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 2457
imp 5194 89
imp 5195 89
imp 5188 5196
imp 5197 89
imp 5198 89
imp 2503 5199
imp 5200 89
= 285 5
imp 5201 5202
imp 5187 5203
all 5204
imp 3665 2404
imp 3099 2404
= 184 2134
imp 5208 89
all 5209
imp 5210 89
imp 5211 3685
all 5212
all 5213
s 1314
* 5215 5
s 5216
= 769 5217
imp 5218 89
all 5219
imp 5220 89
* 1 5217
+ 5222 127
= 17 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5221 5228
imp 5229 89
imp 5230 89
imp 5214 5231
imp 5232 89
imp 5233 89
imp 265 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
= 1155 794
imp 5243 89
imp 5242 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
= 3712 127
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 3108 5254
imp 3710 5255
imp 5256 89
imp 5249 5257
imp 5258 89
imp 5259 89
imp 5207 5260
imp 5261 89
imp 5262 89
imp 5206 5263
imp 5264 89
imp 3781 3102
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 3108 3717
imp 3710 5271
imp 5272 89
imp 5270 5273
imp 5274 89
imp 5275 89
imp 3100 5276
imp 5277 89
imp 5278 89
imp 3767 5279
imp 5280 89
= 621 5
imp 5281 5282
imp 5265 5283
all 5284
all 5285
imp 3398 1414
= 1155 827
imp 5288 89
imp 3860 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
= 3873 127
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 3421 5299
imp 3871 5300
imp 5301 89
imp 5294 5302
imp 5303 89
imp 5304 89
imp 5287 5305
imp 5306 89
imp 5307 89
imp 3827 5308
imp 5309 89
imp 3941 3415
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 3421 3878
imp 3871 5316
imp 5317 89
imp 5315 5318
imp 5319 89
imp 5320 89
imp 3546 5321
imp 5322 89
imp 5323 89
imp 3927 5324
imp 5325 89
imp 5326 1640
imp 5310 5327
all 5328
all 5329
all 5330
imp 4018 1573
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
= 4028 127
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 1583 5341
imp 4027 5342
imp 5343 89
imp 5336 5344
imp 5345 89
imp 5346 89
imp 1540 5347
imp 5348 89
imp 5349 89
imp 3987 5350
imp 5351 89
imp 4112 1640
imp 5352 5353
all 5354
all 5355
all 5356
all 5357
spec 1647 285 2941
spec 5358 142 5359
spec 5331 127 5360
spec 5286 5 5361
spec 5205 17 5362
spec 5126 1 5363
mp 5071 5364 2941
mp 4702 5365 2941
mp 5052 2941 5366
intro 5367
gen 5368
mp 4704 2941 5369
intro 5370
dne 5371
mp 37 2941 5372
intro 5373
gen 5374
mp 2809 2941 5375
intro 5376
dne 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
gen 5383
mp 2816 5051 5384
intro 5385
imp 993 397
all 5387
imp 3143 136
all 5389
imp 5388 5390
imp 5390 5388
imp 5392 89
imp 5391 5393
imp 5394 89
imp 207 5395
imp 1004 5396
imp 1344 397
all 5398
imp 3274 136
all 5400
imp 5399 5401
imp 5401 5399
imp 5403 89
imp 5402 5404
imp 5405 89
imp 207 5406
imp 1313 5407
all 5408
spec 2746 17 2941
spec 5409 1 5410
spec 5397 5 5411
mp 1510 5412 4546
mp 1031 5413 2941
intro 5414
intro 5415
gen 5416
gen 5417
gen 5418
mp 2794 5386 5419
intro 5420
imp 3413 2667
all 5422
imp 3472 481
all 5424
= 1408 127
imp 5426 89
all 5427
imp 5428 89
imp 5425 5429
imp 5429 5425
imp 5431 89
imp 5430 5432
imp 5433 89
imp 1628 5434
imp 5423 5435
imp 1451 5436
imp 1582 5437
imp 2365 1617
all 5439
imp 5132 2150
all 5441
all 5442
imp 5443 5152
imp 5444 89
imp 5445 89
imp 265 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 2008
all 5455
= 1533 17
imp 5457 89
all 5458
imp 5459 89
imp 5456 5460
imp 5460 5456
imp 5462 89
imp 5461 5463
imp 5464 89
imp 2214 5465
imp 5440 5466
imp 1583 5467
imp 2113 5468
all 5469
imp 2517 994
all 5471
imp 5211 2422
all 5473
all 5474
imp 5475 5231
imp 5476 89
imp 5477 89
imp 265 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 606
all 5487
= 2127 17
imp 5489 89
all 5490
imp 5491 89
imp 5488 5492
imp 5492 5488
imp 5494 89
imp 5493 5495
imp 5496 89
imp 2454 5497
imp 5472 5498
imp 1005 5499
imp 2447 5500
all 5501
all 5502
imp 3781 994
all 5504
imp 3699 606
all 5506
imp 5507 1393
imp 1393 5507
imp 5509 89
imp 5508 5510
imp 5511 89
imp 3717 5512
imp 5505 5513
imp 1005 5514
imp 3710 5515
all 5516
all 5517
all 5518
spec 1406 142 2941
spec 5519 127 5520
spec 5503 17 5521
spec 5470 5 5522
spec 5438 1 5523
mp 1313 5524 2941
mp 1005 5525 2941
imp 3413 2668
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 1451 1628
imp 1582 5532
imp 5533 89
imp 5531 5534
imp 5535 89
imp 5536 89
imp 1415 5537
imp 5538 89
imp 5539 89
imp 3397 5540
imp 5541 89
imp 5542 5423
imp 2378 5440
all 5544
imp 2517 995
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 1005 2454
imp 2447 5551
imp 5552 89
imp 5550 5553
imp 5554 89
imp 5555 89
imp 943 5556
imp 5557 89
imp 5558 89
imp 2503 5559
imp 5560 89
imp 5561 5472
all 5562
all 5563
spec 1479 142 2941
spec 5564 17 5565
spec 5545 5 5566
spec 5543 1 5567
mp 2732 5568 2941
mp 1346 5526 5569
imp 5542 5533
imp 2378 2216
all 5572
imp 5561 5552
all 5574
all 5575
spec 1484 142 2941
spec 5576 17 5577
spec 5573 5 5578
spec 5571 1 5579
mp 2732 5580 2941
mp 1313 5581 2941
mp 1005 5582 2941
mp 1352 5570 5583
mp 1394 2941 2941
intro 5585
intro 5586
mp 1397 5584 5587
intro 5588
dne 5589
mp 1389 5590 2941
mp 1393 2941 5591
intro 5592
gen 5593
mp 2734 2941 5594
intro 5595
dne 5596
intro 5597
gen 5598
intro 5599
mp 2738 2941 5600
spec 3146 1 3147
imp 1264 1431
imp 5603 89
imp 5604 89
imp 265 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 525
all 5614
mp 1395 2941 2941
intro 5616
intro 5617
mp 1397 5584 5618
intro 5619
dne 5620
imp 5542 89
all 5622
imp 5623 89
= 1408 5
imp 5625 89
all 5626
imp 5627 89
imp 2381 5628
spec 5629 5 2941
spec 5622 1 2941
mp 2732 5631 2941
intro 5632
mp 5624 5630 5633
mp 1393 5621 5634
mp 1389 2941 5635
intro 5636
gen 5637
mp 2734 2941 5638
intro 5639
dne 5640
mp 5615 2941 5641
intro 5642
gen 5643
mp 3095 5602 5644
intro 5645
dne 5646
intro 5647
mp 2739 5601 5648
intro 5649
intro 5650
intro 5651
gen 5652
gen 5653
gen 5654
mp 2747 5421 5655
intro 5656
spec 2712 1 2941
gen 5658
mp 2713 5657 5659
intro 5660
= 2704 3157
imp 5662 89
spec 2709 5 2941
spec 5663 1 5664
mp 2707 5665 2941
mp 89 2941 5666
intro 5667
gen 5668
mp 2709 2941 5669
intro 5670
dne 5671
intro 5672
gen 5673
mp 2713 5661 5674
intro 5675
imp 219 89
s 3157
+ 5678 1
= 5679 3157
imp 5680 89
all 5681
imp 5682 89
spec 196 2706 2941
+ 3157 1
= 5685 3157
imp 5686 89
all 5687
imp 5688 89
s 3150
+ 5690 1
= 5691 3150
imp 5692 89
all 5693
imp 5694 89
+ 3150 1
= 5696 5
imp 5697 89
all 5698
imp 5699 89
= 5691 5
imp 5701 89
all 5702
imp 5703 89
imp 5700 5704
imp 5695 5705
* 249 142
+ 5707 51
s 5708
+ 5709 1
= 5710 17
imp 5711 89
all 5712
imp 5713 89
= 5710 5
imp 5715 89
all 5716
imp 5717 89
imp 123 5718
imp 5714 5719
all 5720
s 2706
spec 140 5722 2941
spec 5721 2706 5723
spec 5706 2706 5724
* 249 183
+ 5726 1
= 5727 3157
imp 5728 89
all 5729
imp 5730 89
= 5679 5726
imp 5732 89
all 5733
imp 5734 89
* 249 412
= 5691 5736
imp 5737 89
all 5738
imp 5739 89
+ 5736 1
= 5741 5
imp 5742 89
all 5743
imp 5744 89
imp 5745 5704
imp 5740 5746
* 249 6
spec 5721 5748 5723
spec 5747 2706 5749
= 5722 5748
= 5678 1
imp 5752 5704
spec 125 5722 2941
spec 5753 5748 5754
+ 51 2537
+ 51 5756
= 1 5726
= 5726 1
* 3311 3336
+ 51 17
* 3311 5761
= 5762 1
+ 3336 3336
+ 5761 5761
= 5765 1
+ 5 3336
+ 51 5767
+ 17 5761
+ 51 5769
= 5770 328
+ 17 328
+ 51 25
= 5772 5773
+ 127 8
+ 5 128
= 5775 5776
all 5777
spec 34 5 2941
spec 5778 51 5779
spec 5774 5 5780
refl 5768
law 5782
subst 5771 5767 5756 5781 5783
+ 5761 1
= 5785 5773
+ 3336 1
+ 51 8
= 5787 5788
all 5789
spec 23 51 2941
spec 5790 5 5791
spec 5786 3336 5792
subst 5766 5768 5757 5784 5793
* 51 3336
+ 5795 5795
* 51 5761
+ 5797 5797
= 5798 1
+ 3336 5795
+ 5761 5797
= 5801 5785
= 5797 1
* 51 51
+ 5804 251
+ 5804 3315
= 5806 1
+ 51 251
+ 51 3315
= 5809 328
spec 56 5 2941
refl 5808
law 5812
subst 5810 251 5 5811 5813
+ 1 3315
= 5806 5815
spec 56 51 2941
refl 5805
law 5818
subst 5816 5804 51 5817 5819
subst 5807 5808 3336 5814 5820
* 51 328
+ 5804 55
= 5822 5823
* 51 8
+ 251 55
= 5825 5826
all 5827
spec 74 51 2941
spec 5828 51 5829
spec 5824 5 5830
subst 5803 5805 3336 5821 5831
refl 5800
law 5833
subst 5802 5795 3336 5832 5834
+ 1 5797
= 5798 5836
refl 5796
law 5838
subst 5837 5795 3336 5832 5839
subst 5799 5800 5764 5835 5840
spec 3335 3336 3342
subst 5763 5796 5764 5841 5842
subst 5763 5764 5757 5794 5843
* 3311 6
* 3311 183
= 5846 3333
= 183 1
+ 5 51
= 25 42
spec 15 5 2941
spec 5850 51 5851
+ 17 51
= 1 5853
= 5853 1
+ 5 0
s 5856
+ 17 0
s 5858
= 5859 208
add0 5
law 5861
refl 5857
law 5863
subst 5860 5856 5 5862 5864
addS 5 0
law 5866
subst 5855 5857 6 5865 5867
refl 5849
law 5869
subst 5854 5849 6 5868 5870
subst 5848 5849 3336 5852 5871
refl 5845
law 5873
subst 5847 6 3336 5872 5874
* 1 183
= 5726 5876
refl 5748
law 5878
subst 5877 249 3311 3361 5879
subst 5759 5845 5760 5875 5880
subst 5759 5760 5757 5844 5881
subst 5758 5748 5757 5882 5879
+ 5756 51
+ 51 3158
+ 5885 51
= 5886 1
+ 2537 51
+ 51 5888
+ 3158 51
+ 51 5890
= 5891 328
= 5890 1
+ 5 5849
+ 17 5853
= 5895 25
refl 5894
law 5897
subst 5896 5849 3336 5852 5898
+ 3158 1
+ 17 25
= 5900 5901
= 174 5775
all 5903
spec 23 5 2941
spec 5904 5 5905
spec 5902 51 5906
subst 5893 5894 5767 5899 5907
subst 5893 5767 5756 5781 5908
refl 5889
law 5910
subst 5892 5888 5756 5909 5911
+ 5885 1
+ 51 5900
= 5913 5914
spec 5790 2537 5791
spec 5915 51 5916
subst 5887 5889 5757 5912 5917
s 5756
= 1 5886
+ 5756 0
s 5921
+ 5885 0
s 5923
= 5924 208
add0 5756
law 5926
refl 5922
law 5928
subst 5925 5921 5756 5927 5929
addS 5756 0
law 5931
subst 5887 5922 5919 5930 5932
refl 5884
law 5934
subst 5920 5884 5919 5933 5935
= 5678 208
= 3157 1
= 3157 3306
= 3156 1
= 3312 1
= 3316 1
= 3320 25
refl 4466
law 5944
subst 5943 251 5 5811 5945
= 3316 5815
refl 4463
law 5948
subst 5947 251 5 5811 5949
subst 5942 4466 2537 5946 5950
spec 3335 5 3342
subst 5941 4463 2537 5951 5952
= 3156 1443
refl 2705
law 5955
subst 5954 249 3311 3361 5956
subst 5940 4461 2537 5953 5957
refl 2706
law 5959
subst 5939 2705 2537 5958 5960
subst 5938 5888 5756 5909 5961
refl 5722
law 5963
subst 5937 2706 5756 5962 5964
subst 5752 5919 5884 5936 5965
subst 5752 5884 5757 5918 5966
subst 5752 5757 5748 5883 5967
mp 5751 5755 5968
mp 5735 5750 5969
+ 2705 1
= 5971 3157
imp 5972 89
all 5973
imp 5974 89
= 5727 2705
imp 5976 89
all 5977
imp 5978 89
= 5741 3156
imp 5980 89
all 5981
imp 5982 89
+ 3156 1
= 5984 5
imp 5985 89
all 5986
imp 5987 89
imp 5988 5745
imp 5983 5989
* 249 322
+ 5991 1
= 5992 17
imp 5993 89
all 5994
imp 5995 89
= 5992 5
imp 5997 89
all 5998
imp 5999 89
imp 123 6000
imp 5996 6001
all 6002
spec 140 5748 2941
spec 6003 2704 6004
spec 5990 2706 6005
= 250 249
imp 6007 89
all 6008
imp 6009 89
= 769 5
imp 6011 89
all 6012
imp 6013 89
= 5741 2705
imp 6015 89
all 6016
imp 6017 89
imp 6014 6018
imp 6010 6019
= 5984 2705
imp 6021 89
all 6022
imp 6023 89
imp 123 6024
imp 6010 6025
all 6026
= 5984 163
imp 6028 89
all 6029
imp 6030 89
imp 123 6031
imp 1510 6032
all 6033
all 6034
spec 172 249 2941
spec 6035 249 6036
spec 6027 6 6037
spec 6020 1 6038
spec 107 249 2941
mp 6010 6039 6040
spec 351 1 2941
spec 350 5 6042
mp 5677 6043 2941
mp 201 6041 6044
mp 5979 6006 6045
imp 4459 5988
spec 125 2704 2941
spec 6047 2706 6048
mp 2707 6049 2941
mp 5975 6046 6050
mp 5731 5970 6051
mp 5683 5725 6052
spec 107 2706 2941
mp 5689 6053 6054
mp 5683 5684 6055
mp 89 2941 6056
intro 6057
s 3156
+ 6059 1
= 6060 3156
imp 6061 89
all 6062
imp 6063 89
spec 196 2705 2941
= 5984 3156
imp 6066 89
all 6067
imp 6068 89
s 3149
+ 6070 1
= 6071 3149
imp 6072 89
all 6073
imp 6074 89
+ 3149 1
= 6076 5
imp 6077 89
all 6078
imp 6079 89
= 6071 5
imp 6081 89
all 6082
imp 6083 89
imp 6080 6084
imp 6075 6085
s 5707
+ 6087 1
= 6088 17
imp 6089 89
all 6090
imp 6091 89
= 6088 5
imp 6093 89
all 6094
imp 6095 89
imp 123 6096
imp 6092 6097
all 6098
spec 140 2824 2941
spec 6099 2705 6100
spec 6086 2705 6101
= 5971 3156
imp 6103 89
all 6104
imp 6105 89
= 6060 2705
imp 6107 89
all 6108
imp 6109 89
= 6071 3156
imp 6111 89
all 6112
imp 6113 89
imp 5988 6084
imp 6114 6115
spec 6099 2704 6100
spec 6116 2705 6117
= 2824 2704
= 6059 1
imp 6120 6084
spec 125 2824 2941
spec 6121 2704 6122
subst 4501 2704 2706 2941 4482
= 1 3157
subst 6125 2706 5756 5962 5960
s 2537
= 1 5890
+ 2537 0
s 6129
+ 3158 0
s 6131
= 6132 208
add0 2537
law 6134
refl 6130
law 6136
subst 6133 6129 2537 6135 6137
addS 2537 0
law 6139
subst 5893 6130 6127 6138 6140
refl 5888
law 6142
subst 6128 5888 6127 6141 6143
= 6059 208
refl 2824
law 6146
subst 6145 2705 2537 5958 6147
subst 6120 6127 5888 6144 6148
subst 6120 5888 5756 5909 6149
subst 6120 5756 2706 6126 6150
subst 6120 2706 2704 6124 6151
mp 6119 6123 6152
mp 6110 6118 6153
spec 6027 1 6037
spec 6026 5 6155
mp 6010 6156 6040
mp 219 6157 2941
mp 6106 6154 6158
mp 6064 6102 6159
spec 107 2705 2941
mp 6069 6160 6161
mp 6064 6065 6162
mp 89 2941 6163
intro 6164
mp 5677 6058 6165
intro 6166
dne 6167
intro 6168
gen 6169
gen 6170
mp 2710 5676 6171
intro 6172
mp 3026 2941 2941
intro 6174
intro 6175
mp 3029 3030 6176
intro 6177
dne 6178
mp 3000 6179 2941
= 127 2688
imp 6181 89
all 6182
imp 6183 89
imp 1616 2668
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 5534
imp 6190 89
imp 6191 89
imp 2666 6192
imp 6193 89
imp 6194 89
imp 1601 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 3274 89
all 6203
imp 6204 89
spec 1029 127 2941
spec 6205 5 6206
= 142 2688
imp 6208 89
all 6209
imp 6210 89
imp 4668 89
all 6212
imp 5561 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
spec 1029 142 2941
spec 6219 5 6220
= 285 2688
imp 6222 89
all 6223
imp 6224 89
= 142 2537
spec 6223 5 2941
= 285 1
= 5900 3158
imp 2536 206
imp 3781 995
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 1005 3717
imp 3710 6236
imp 6237 89
imp 6235 6238
imp 6239 89
imp 6240 89
imp 943 6241
imp 6242 89
imp 6243 89
imp 3767 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 206
all 6250
imp 2214 6251
spec 2557 285 2941
spec 6252 17 6253
+ 628 2584
= 6255 2587
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
+ 2570 1774
+ 0 1347
= 6263 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
+ 794 2584
= 6275 2587
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 2581 6283
imp 2213 6284
imp 2124 6285
mp 2600 2941 2941
intro 6287
intro 6288
mp 2635 2941 6289
intro 6290
dne 6291
spec 2599 285 6292
spec 6286 17 6293
mp 3251 6294 2941
mp 1588 6295 2941
mp 6274 6296 2941
mp 6262 6297 2941
intro 6298
mp 1589 6254 6299
spec 6230 1 6300
mp 4668 6301 2941
subst 2612 1 0 6302 4773
subst 6229 0 1 6303 6135
imp 2225 89
all 6305
imp 6306 89
imp 2131 2125
imp 3099 2125
imp 5454 3102
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 3534
imp 6315 89
imp 6316 89
imp 6309 6317
imp 6318 89
imp 6319 89
imp 6308 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
* 2858 17
= 621 6326
= 628 2396
imp 2402 2404
imp 3398 2404
imp 5486 3415
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 3607
imp 6336 89
imp 6337 89
imp 6330 6338
imp 6339 89
imp 6340 89
imp 6329 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 2436 2331
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 2491
imp 6352 89
imp 6353 89
imp 2133 6354
imp 6355 89
imp 6356 89
imp 2403 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
= 285 5900
imp 2536 6363
imp 6362 6364
imp 6346 6365
imp 6328 6366
imp 3108 6367
imp 2124 6368
* 3288 142
= 794 6370
imp 3665 3099
imp 3502 3099
= 184 2406
imp 6374 89
all 6375
imp 6376 89
imp 6377 3685
all 6378
all 6379
s 1541
* 6381 5
s 6382
= 769 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 127
= 17 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6396 89
imp 6380 6397
imp 6398 89
imp 6399 89
imp 265 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 3505
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 3755
imp 6414 89
imp 6415 89
imp 6373 6416
imp 6417 89
imp 6418 89
imp 6372 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 3747 2438
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 2448 3717
imp 3710 6430
imp 6431 89
imp 6429 6432
imp 6433 89
imp 6434 89
imp 3163 6435
imp 6436 89
imp 6437 89
imp 3732 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 3781 2331
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 2126 3717
imp 3710 6449
imp 6450 89
imp 6448 6451
imp 6452 89
imp 6453 89
imp 3072 6454
imp 6455 89
imp 6456 89
imp 3767 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
= 621 2538
imp 6462 6463
imp 6443 6464
imp 6424 6465
imp 6371 6466
imp 3421 6467
imp 3657 6468
all 6469
* 3499 285
= 827 6471
imp 3860 3579
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 3585 3878
imp 3871 6478
imp 6479 89
imp 6477 6480
imp 6481 89
imp 6482 89
imp 3577 6483
imp 6484 89
imp 6485 89
imp 3827 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 3907 3102
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 3108 3878
imp 3871 6497
imp 6498 89
imp 6496 6499
imp 6500 89
imp 6501 89
imp 3526 6502
imp 6503 89
imp 6504 89
imp 3893 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 3941 2438
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 2448 3878
imp 3871 6516
imp 6517 89
imp 6515 6518
imp 6519 89
imp 6520 89
imp 5188 6521
imp 6522 89
imp 6523 89
imp 3927 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 2539
imp 6510 6530
imp 6491 6531
imp 6472 6532
imp 3511 6533
imp 3820 6534
all 6535
all 6536
* 3573 127
= 1314 6538
imp 4018 3701
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 3711 4033
imp 4027 6545
imp 6546 89
imp 6544 6547
imp 6548 89
imp 6549 89
imp 3668 6550
imp 6551 89
imp 6552 89
imp 3987 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 4062 3415
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 3421 4033
imp 4027 6564
imp 6565 89
imp 6563 6566
imp 6567 89
imp 6568 89
imp 3399 6569
imp 6570 89
imp 6571 89
imp 4048 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 4116
imp 6558 6578
imp 6539 6579
imp 3585 6580
imp 3981 6581
all 6582
all 6583
all 6584
= 59 2134
imp 6586 89
all 6587
imp 6588 89
= 1 1541
imp 2095 6590
imp 6589 6591
all 6592
imp 6593 89
imp 4027 6594
imp 6595 89
+ 2134 1
= 6597 51
imp 6598 89
all 6599
imp 6600 89
imp 6601 1414
v n17
* 5 6603
s 6604
+ 6605 1
= 6606 291
imp 6607 89
all 6608
imp 6609 89
+ 296 6604
= 142 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 284 6618
imp 1356 6619
all 6620
all 6621
imp 6622 1376
imp 6623 89
imp 6624 89
imp 265 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 3862
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
= 250 2134
imp 6639 89
all 6640
imp 6641 89
* 2134 1
= 6643 5
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 3872 6648
imp 6642 6649
imp 6650 89
imp 6638 6651
imp 6652 89
imp 6653 89
imp 3829 6654
imp 6655 89
imp 6656 89
imp 6602 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6601 942
imp 1261 6619
all 6664
all 6665
imp 6666 1431
imp 6667 89
imp 6668 89
imp 265 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 2331
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 2126 6648
imp 6642 6683
imp 6684 89
imp 6682 6685
imp 6686 89
imp 6687 89
imp 2329 6688
imp 6689 89
imp 6690 89
imp 6663 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6601 940
imp 947 6619
all 6698
all 6699
imp 6700 982
imp 6701 89
imp 6702 89
imp 265 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 1618
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 1583 6648
imp 6642 6717
imp 6718 89
imp 6716 6719
imp 6720 89
imp 6721 89
imp 1602 6722
imp 6723 89
imp 6724 89
imp 6697 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 2539
imp 6696 6731
imp 6662 6732
imp 3821 6733
imp 3711 6734
imp 6596 6735
all 6736
all 6737
all 6738
all 6739
= 59 2406
imp 6741 89
all 6742
imp 6743 89
= 1 2134
imp 2095 6745
imp 6744 6746
all 6747
imp 6748 89
imp 6642 6749
imp 6750 89
+ 2406 1
= 6752 51
imp 6753 89
all 6754
imp 6755 89
imp 6756 1414
v n18
* 5 6758
s 6759
+ 6760 1
= 6761 291
imp 6762 89
all 6763
imp 6764 89
+ 296 6759
= 142 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 284 6773
imp 1356 6774
all 6775
all 6776
imp 6777 1376
imp 6778 89
imp 6779 89
imp 265 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 2438
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
= 250 2406
imp 6794 89
all 6795
imp 6796 89
* 2406 1
= 6798 5
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 2448 6803
imp 6797 6804
imp 6805 89
imp 6793 6806
imp 6807 89
imp 6808 89
imp 2405 6809
imp 6810 89
imp 6811 89
imp 6757 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6756 942
imp 1261 6774
all 6819
all 6820
imp 6821 1431
imp 6822 89
imp 6823 89
imp 265 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 2331
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 2126 6803
imp 6797 6838
imp 6839 89
imp 6837 6840
imp 6841 89
imp 6842 89
imp 2329 6843
imp 6844 89
imp 6845 89
imp 6818 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6756 940
imp 947 6774
all 6853
all 6854
imp 6855 982
imp 6856 89
imp 6857 89
imp 265 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 1618
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 1583 6803
imp 6797 6872
imp 6873 89
imp 6871 6874
imp 6875 89
imp 6876 89
imp 1602 6877
imp 6878 89
imp 6879 89
imp 6852 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 2539
imp 6851 6886
imp 6817 6887
imp 2397 6888
imp 2126 6889
imp 6751 6890
all 6891
all 6892
all 6893
all 6894
all 6895
spec 2551 285 2941
spec 6896 621 6897
spec 6740 127 6898
spec 6585 17 6899
spec 6537 142 6900
spec 6470 5 6901
spec 6369 1 6902
mp 3251 6903 2941
mp 2448 6904 2941
mp 6327 6905 2941
mp 6325 6906 2941
mp 6307 6907 2941
mp 4668 6908 2941
subst 6228 2538 2537 6304 6909
mp 6226 6227 6910
intro 6911
mp 6225 2941 6912
intro 6913
gen 6914
mp 6213 6221 6915
intro 6916
dne 6917
mp 6211 2941 6918
intro 6919
gen 6920
mp 6202 6207 6921
intro 6922
dne 6923
intro 6924
mp 2581 2941 2941
intro 6926
intro 6927
mp 3018 2941 6928
intro 6929
dne 6930
mp 2581 6925 6931
intro 6932
mp 3017 2941 2941
intro 6934
intro 6935
mp 3018 2941 6936
intro 6937
dne 6938
mp 3017 6933 6939
intro 6940
mp 3019 6941 2941
mp 6184 2941 6942
intro 6943
gen 6944
mp 3021 2941 6945
intro 6946
dne 6947
mp 4499 2941 6948
intro 6949
gen 6950
mp 3024 6180 6951
intro 6952
dne 6953
intro 6954
intro 6955
intro 6956
intro 6957
intro 6958
gen 6959
gen 6960
intro 6961
intro 6962
intro 6963
gen 6964
mp 2703 6173 6965
intro 6966
imp 939 1498
imp 942 1498
imp 269 963
all 6970
all 6971
imp 6972 1085
imp 6973 89
imp 6974 89
imp 265 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
= 1155 127
imp 6984 89
imp 6983 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 1832 89
imp 1005 6991
imp 1004 6992
imp 6993 89
imp 6990 6994
imp 6995 89
imp 6996 89
imp 6969 6997
imp 6998 89
imp 6999 89
imp 6968 7000
imp 7001 89
imp 1412 1498
imp 1414 1498
imp 269 1330
all 7005
all 7006
imp 7007 1085
imp 7008 89
imp 7009 89
imp 265 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 2668
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 2771
imp 7024 89
imp 7025 89
imp 7004 7026
imp 7027 89
imp 7028 89
imp 7003 7029
imp 7030 89
imp 7031 942
imp 1467 7032
= 142 5
imp 4720 7034
imp 5110 7035
all 7036
all 7037
= 1155 628
imp 7039 89
imp 2436 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
= 2449 127
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 2448 7050
imp 2447 7051
imp 7052 89
imp 7045 7053
imp 7054 89
imp 7055 89
imp 2405 7056
imp 7057 89
imp 7058 89
imp 2403 7059
imp 7060 89
imp 5201 1640
imp 7061 7062
all 7063
all 7064
all 7065
imp 3699 1573
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 1583 5254
imp 3710 7072
imp 7073 89
imp 7071 7074
imp 7075 89
imp 7076 89
imp 1540 7077
imp 7078 89
imp 7079 89
imp 3666 7080
imp 7081 89
imp 3797 1640
imp 7082 7083
all 7084
all 7085
all 7086
all 7087
spec 1647 127 2941
spec 7088 17 7089
spec 7066 5 7090
spec 7038 1 7091
spec 1643 0 7092
spec 7033 17 7093
mp 1022 7094 2941
intro 2981
mp 6968 2941 7096
mp 6969 2941 7096
imp 269 1140
all 7099
all 7100
imp 7101 309
imp 7102 89
imp 7103 89
imp 265 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
= 3315 17
imp 7113 89
imp 7112 7114
imp 7115 89
spec 6988 51 2941
spec 320 127 2941
mp 7112 2941 7118
mp 7113 7119 3323
intro 7120
mp 7116 7117 7121
intro 7122
mp 6990 2941 7123
intro 2941
intro 7125
mp 6993 7124 7126
intro 7127
mp 6996 7098 7128
intro 7129
mp 6999 7097 7130
intro 7131
mp 7002 7095 7132
mp 940 2941 7133
intro 7134
gen 7135
mp 1024 2941 7136
intro 7137
dne 7138
intro 7139
gen 7140
intro 7141
gen 7142
gen 7143
mp 2558 6967 7144
intro 7145
= 2395 0
imp 7147 89
= 6370 0
imp 7149 1414
= 64 6471
imp 7151 89
imp 2436 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7149 89
imp 7158 2454
imp 2447 7159
imp 7160 89
imp 7157 7161
imp 7162 89
imp 7163 89
imp 7150 7164
imp 7165 89
imp 7166 89
imp 2403 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
= 3499 0
imp 7173 940
= 64 3573
imp 7175 89
imp 3781 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7173 89
imp 7182 3717
imp 3710 7183
imp 7184 89
imp 7181 7185
imp 7186 89
imp 7187 89
imp 7174 7188
imp 7189 89
imp 7190 89
imp 3767 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 3941 995
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 1005 3878
imp 3871 7204
imp 7205 89
imp 7203 7206
imp 7207 89
imp 7208 89
imp 943 7209
imp 7210 89
imp 7211 89
imp 3927 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
spec 1029 621 2941
spec 7220 2395 7221
= 127 3159
+ 3160 17
= 42 7224
imp 3699 2438
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 6432
imp 7231 89
imp 7232 89
imp 2405 7233
imp 7234 89
imp 7235 89
imp 3666 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
= 3573 0
imp 7242 942
= 64 3658
imp 7244 89
imp 3907 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7242 89
imp 7251 3878
imp 3871 7252
imp 7253 89
imp 7250 7254
imp 7255 89
imp 7256 89
imp 7243 7257
imp 7258 89
imp 7259 89
imp 3893 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 3826 1539
imp 3099 1539
imp 3441 3846
all 7268
all 7269
imp 7270 3461
imp 7271 89
imp 7272 89
imp 265 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 3102
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 6499
imp 7287 89
imp 7288 89
imp 7267 7289
imp 7290 89
imp 7291 89
imp 7266 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 3941 3102
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 6499
imp 7303 89
imp 7304 89
imp 3100 7305
imp 7306 89
imp 7307 89
imp 3927 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
= 5 128
imp 7313 7314
imp 7297 7315
imp 7265 7316
= 3658 0
imp 7318 1414
* 827 827
= 64 7320
imp 7321 89
imp 4018 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7318 89
imp 7328 4033
imp 4027 7329
imp 7330 89
imp 7327 7331
imp 7332 89
imp 7333 89
imp 7319 7334
imp 7335 89
imp 7336 89
imp 3987 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 4096 3415
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 6566
imp 7348 89
imp 7349 89
imp 3546 7350
imp 7351 89
imp 7352 89
imp 4082 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 2382
imp 6577 7359
imp 7342 7360
all 7361
= 7320 0
imp 7363 1414
* 1314 1314
= 64 7365
imp 7366 89
imp 6633 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7363 89
imp 7373 6648
imp 6642 7374
imp 7375 89
imp 7372 7376
imp 7377 89
imp 7378 89
imp 7364 7379
imp 7380 89
imp 7381 89
imp 6602 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 6677 3505
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 3511 6648
imp 6642 7393
imp 7394 89
imp 7392 7395
imp 7396 89
imp 7397 89
imp 3733 7398
imp 7399 89
imp 7400 89
imp 6663 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 6711 3505
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 7395
imp 7412 89
imp 7413 89
imp 3619 7414
imp 7415 89
imp 7416 89
imp 6697 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 2382
imp 7406 7423
imp 7387 7424
all 7425
all 7426
* 1314 142
= 7428 0
imp 7429 1414
* 1541 285
= 64 7431
imp 7432 89
imp 6788 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7429 89
imp 7439 6803
imp 6797 7440
imp 7441 89
imp 7438 7442
imp 7443 89
imp 7444 89
imp 7430 7445
imp 7446 89
imp 7447 89
imp 6757 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 3576 942
imp 6832 3579
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 3585 6803
imp 6797 7460
imp 7461 89
imp 7459 7462
imp 7463 89
imp 7464 89
imp 7454 7465
imp 7466 89
imp 7467 89
imp 6818 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 6885 2382
imp 7473 7474
imp 7453 7475
all 7476
all 7477
all 7478
imp 207 7479
imp 2448 7480
imp 3820 7481
+ 3669 1
= 7483 51
imp 7484 89
all 7485
imp 7486 89
imp 7487 1414
v n19
* 5 7489
s 7490
+ 7491 1
= 7492 291
imp 7493 89
all 7494
imp 7495 89
+ 296 7490
= 142 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
imp 284 7504
imp 1356 7505
all 7506
all 7507
imp 7508 1376
imp 7509 89
imp 7510 89
imp 265 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 2309
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
= 250 3669
imp 7525 89
all 7526
imp 7527 89
* 3669 1
= 7529 5
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 2278 7534
imp 7528 7535
imp 7536 89
imp 7524 7537
imp 7538 89
imp 7539 89
imp 2307 7540
imp 7541 89
imp 7542 89
imp 7488 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7487 942
imp 1261 7505
all 7550
all 7551
imp 7552 1431
imp 7553 89
imp 7554 89
imp 265 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 2331
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 2126 7534
imp 7528 7569
imp 7570 89
imp 7568 7571
imp 7572 89
imp 7573 89
imp 2329 7574
imp 7575 89
imp 7576 89
imp 7549 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7487 940
imp 947 7505
all 7584
all 7585
imp 7586 982
imp 7587 89
imp 7588 89
imp 265 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 1618
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 1583 7534
imp 7528 7603
imp 7604 89
imp 7602 7605
imp 7606 89
imp 7607 89
imp 1602 7608
imp 7609 89
imp 7610 89
imp 7583 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 2382
imp 7582 7617
imp 7548 7618
all 7619
all 7620
all 7621
imp 207 7622
imp 1031 7623
imp 3981 7624
all 7625
spec 2393 628 2941
spec 7626 285 7627
spec 7482 285 7628
mp 3657 7629 2941
mp 2126 7630 2941
mp 2126 7631 2941
spec 7427 1 7632
spec 7362 17 7633
spec 7317 17 7634
mp 7196 7635 2941
mp 7241 7636 2941
mp 7241 7637 2941
subst 2612 1 3158 7638 4773
refl 3159
law 7640
subst 7225 3158 1 7639 7641
imp 3747 2331
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 6451
imp 7648 89
imp 7649 89
imp 2329 7650
imp 7651 89
imp 7652 89
imp 3732 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 3665 1539
= 6471 0
imp 7660 1539
imp 3441 3685
all 7662
all 7663
imp 7664 3461
imp 7665 89
imp 7666 89
imp 265 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
* 3573 621
= 64 7676
imp 7677 89
imp 7675 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7660 89
imp 7684 3717
imp 3710 7685
imp 7686 89
imp 7683 7687
imp 7688 89
imp 7689 89
imp 7661 7690
imp 7691 89
imp 7692 89
imp 7659 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 3826 2125
= 7676 0
imp 7700 2125
imp 5132 3846
all 7702
all 7703
imp 7704 5152
imp 7705 89
imp 7706 89
imp 265 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
* 3658 628
= 64 7716
imp 7717 89
imp 7715 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7700 89
imp 7724 3878
imp 3871 7725
imp 7726 89
imp 7723 7727
imp 7728 89
imp 7729 89
imp 7701 7730
imp 7731 89
imp 7732 89
imp 7699 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
= 142 8
imp 6529 7739
imp 7265 7740
imp 7738 7741
imp 3986 2404
= 7716 0
imp 7744 2404
imp 5211 4004
all 7746
all 7747
imp 7748 5231
imp 7749 89
imp 7750 89
imp 265 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
* 7320 794
= 64 7760
imp 7761 89
imp 7759 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7744 89
imp 7768 4033
imp 4027 7769
imp 7770 89
imp 7767 7771
imp 7772 89
imp 7773 89
imp 7745 7774
imp 7775 89
imp 7776 89
imp 7743 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7318 942
imp 4062 7322
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 7331
imp 7789 89
imp 7790 89
imp 7783 7791
imp 7792 89
imp 7793 89
imp 4048 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 4096 3102
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 3108 4033
imp 4027 7805
imp 7806 89
imp 7804 7807
imp 7808 89
imp 7809 89
imp 3100 7810
imp 7811 89
imp 7812 89
imp 4082 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
= 285 8
imp 7818 7819
imp 7799 7820
imp 7782 7821
all 7822
= 7760 0
imp 7824 1414
* 7365 827
= 64 7826
imp 7827 89
imp 6633 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7824 89
imp 7834 6648
imp 6642 7835
imp 7836 89
imp 7833 7837
imp 7838 89
imp 7839 89
imp 7825 7840
imp 7841 89
imp 7842 89
imp 6602 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7363 942
imp 6677 7367
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 7376
imp 7855 89
imp 7856 89
imp 7849 7857
imp 7858 89
imp 7859 89
imp 6663 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 6711 3415
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 3421 6648
imp 6642 7871
imp 7872 89
imp 7870 7873
imp 7874 89
imp 7875 89
imp 3546 7876
imp 7877 89
imp 7878 89
imp 6697 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 2382
imp 7865 7885
imp 7848 7886
all 7887
all 7888
= 3288 0
imp 7890 89
* 7365 142
= 7892 0
imp 7893 1414
* 1541 1541
* 7895 285
= 64 7896
imp 7897 89
imp 6788 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7893 89
imp 7904 6803
imp 6797 7905
imp 7906 89
imp 7903 7907
imp 7908 89
imp 7909 89
imp 7894 7910
imp 7911 89
imp 7912 89
imp 6757 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
= 7365 0
imp 7919 942
= 64 7895
imp 7921 89
imp 6832 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7919 89
imp 7928 6803
imp 6797 7929
imp 7930 89
imp 7927 7931
imp 7932 89
imp 7933 89
imp 7920 7934
imp 7935 89
imp 7936 89
imp 6818 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 7474
imp 7918 7943
all 7944
all 7945
all 7946
imp 207 7947
imp 7182 7948
imp 3820 7949
spec 7626 3288 7627
spec 7950 142 7951
mp 3657 7952 2941
mp 7891 7953 2941
mp 1583 7954 2941
spec 7889 127 7955
spec 7823 1 7956
spec 7742 5 7957
mp 7698 7958 2941
mp 7196 7959 2941
mp 7658 7960 2941
subst 4883 13 3159 7642 7961
mp 7223 2941 7962
intro 7963
gen 7964
mp 7198 7222 7965
intro 7966
dne 7967
intro 7968
imp 940 1539
= 64 17
imp 7971 89
imp 7675 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 1031 3717
imp 3710 7978
imp 7979 89
imp 7977 7980
imp 7981 89
imp 7982 89
imp 7970 7983
imp 7984 89
imp 7985 89
imp 7659 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
subst 7991 285 2396 2941 2941
mp 7172 7969 7992
intro 7993
= 1347 0
imp 7995 89
imp 207 7996
imp 2126 7997
spec 1034 142 2941
spec 7998 142 7999
mp 1583 8000 2941
mp 1583 8001 2941
mp 7148 7994 8002
intro 8003
= 621 1
refl 127
law 8006
subst 3193 127 0 2941 8007
subst 3290 0 127 8008 3295
subst 8005 2396 0 8009 2941
mp 2125 2941 8010
intro 8011
mp 1451 8004 8012
intro 8013
* 2637 142
= 8015 0
refl 142
law 8017
subst 3200 142 0 2941 8018
* 4408 142
= 8020 1
* 0 127
spec 49 127 2941
= 8020 5164
* 4408 127
refl 8025
law 8026
subst 8024 4408 0 4425 8027
subst 8021 8022 0 8023 8028
subst 8016 0 142 8019 8029
subst 8005 2396 0 8030 2941
mp 2125 2941 8031
intro 8032
mp 1583 8014 8033
intro 8034
intro 8035
intro 8036
intro 8037
intro 8038
intro 8039
gen 8040
gen 8041
gen 8042
gen 8043
gen 8044
gen 8045
gen 8046
mp 2552 7146 8047
intro 8048
= 127 18
= 142 2226
imp 3665 2125
* 628 621
= 8053 0
imp 8054 2125
imp 5132 3685
all 8056
all 8057
imp 8058 5152
imp 8059 89
imp 8060 89
imp 265 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
* 794 628
= 64 8070
imp 8071 89
imp 8069 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8054 89
imp 8078 3717
imp 3710 8079
imp 8080 89
imp 8077 8081
imp 8082 89
imp 8083 89
imp 8055 8084
imp 8085 89
imp 8086 89
imp 8052 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
= 8070 0
imp 8093 940
* 827 794
= 64 8095
imp 8096 89
imp 3941 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8093 89
imp 8103 3878
imp 3871 8104
imp 8105 89
imp 8102 8106
imp 8107 89
imp 8108 89
imp 8094 8109
imp 8110 89
imp 8111 89
imp 3927 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
+ 142 127
= 1 8118
imp 8117 8119
imp 2402 2227
= 2270 0
imp 8122 2227
imp 2236 2422
all 8124
all 8125
imp 8126 2257
imp 8127 89
imp 8128 89
imp 265 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
= 2269 8053
imp 8138 89
imp 8137 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8122 89
= 2449 69
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8145 8150
imp 2447 8151
imp 8152 89
imp 8144 8153
imp 8154 89
imp 8155 89
imp 8123 8156
imp 8157 89
imp 8158 89
imp 8121 8159
imp 8160 89
= 8118 0
imp 3665 8162
imp 8054 8162
+ 1314 827
= 184 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 3685
all 8170
all 8171
+ 794 628
s 8173
* 8174 5
s 8175
= 769 8176
imp 8177 89
all 8178
imp 8179 89
* 1 8176
+ 8181 127
= 17 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8180 8187
imp 8188 89
imp 8189 89
imp 8172 8190
imp 8191 89
imp 8192 89
imp 265 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 8072
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 8081
imp 8207 89
imp 8208 89
imp 8164 8209
imp 8210 89
imp 8211 89
imp 8163 8212
imp 8213 89
= 8095 0
imp 8215 940
* 1314 827
= 64 8217
imp 8218 89
imp 4096 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8215 89
imp 8225 4033
imp 4027 8226
imp 8227 89
imp 8224 8228
imp 8229 89
imp 8230 89
imp 8216 8231
imp 8232 89
imp 8233 89
imp 4082 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
+ 285 142
= 1 8240
imp 8239 8241
all 8242
imp 8214 8243
= 8217 0
imp 8245 940
* 1541 1314
= 64 8247
imp 8248 89
imp 6711 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8245 89
imp 8255 6648
imp 6642 8256
imp 8257 89
imp 8254 8258
imp 8259 89
imp 8260 89
imp 8246 8261
imp 8262 89
imp 8263 89
imp 6697 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 1652
all 8270
imp 8114 8271
all 8272
imp 4096 995
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 1005 4033
imp 4027 8279
imp 8280 89
imp 8278 8281
imp 8282 89
imp 8283 89
imp 943 8284
imp 8285 89
imp 8286 89
imp 4082 8287
imp 8288 89
imp 6885 1652
all 8290
imp 8289 8291
all 8292
all 8293
spec 1658 628 2941
spec 8294 2270 8295
spec 8273 2226 8296
spec 8244 59 8297
= 1443 628
imp 8299 89
imp 2436 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
= 2449 17
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 2448 8310
imp 2447 8311
imp 8312 89
imp 8305 8313
imp 8314 89
imp 8315 89
imp 2405 8316
imp 8317 89
imp 8318 89
imp 2403 8319
imp 8320 89
imp 7675 5244
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 5257
imp 8327 89
imp 8328 89
imp 7267 8329
imp 8330 89
imp 8331 89
imp 7659 8332
imp 8333 89
* 1 163
= 8335 8070
imp 8336 89
imp 8201 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
= 3712 163
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8078 8347
imp 3710 8348
imp 8349 89
imp 8342 8350
imp 8351 89
imp 8352 89
imp 8164 8353
imp 8354 89
imp 8355 89
imp 8163 8356
imp 8357 89
imp 7238 8358
imp 8334 8359
imp 2448 8360
imp 3108 8361
imp 3820 8362
imp 3398 2125
= 1443 827
imp 8365 89
imp 7715 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
= 3873 17
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 3421 8376
imp 3871 8377
imp 8378 89
imp 8371 8379
imp 8380 89
imp 8381 89
imp 8364 8382
imp 8383 89
imp 8384 89
imp 7699 8385
imp 8386 89
= 8240 0
imp 3826 8388
imp 8093 8388
+ 1541 1314
= 184 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 3846
all 8396
all 8397
s 2232
* 8399 5
s 8400
= 769 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 127
= 17 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
imp 8414 89
imp 8398 8415
imp 8416 89
imp 8417 89
imp 265 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
= 2269 8095
imp 8427 89
imp 8426 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
= 3873 69
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8103 8438
imp 3871 8439
imp 8440 89
imp 8433 8441
imp 8442 89
imp 8443 89
imp 8390 8444
imp 8445 89
imp 8446 89
imp 8389 8447
imp 8448 89
imp 7294 8449
imp 8387 8450
imp 3108 8451
imp 3421 8452
imp 3981 8453
all 8454
imp 3502 2404
= 1443 1314
imp 8457 89
imp 7759 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
= 4028 17
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 3511 8468
imp 4027 8469
imp 8470 89
imp 8463 8471
imp 8472 89
imp 8473 89
imp 8456 8474
imp 8475 89
imp 8476 89
imp 7743 8477
imp 8478 89
+ 621 17
= 8480 0
imp 3986 8481
imp 8215 8481
+ 2134 794
= 184 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 4004
all 8489
all 8490
+ 1314 621
s 8492
* 8493 5
s 8494
= 769 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 127
= 17 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
imp 8508 89
imp 8491 8509
imp 8510 89
imp 8511 89
imp 265 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
= 2269 8217
imp 8521 89
imp 8520 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
= 4028 69
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8225 8532
imp 4027 8533
imp 8534 89
imp 8527 8535
imp 8536 89
imp 8537 89
imp 8483 8538
imp 8539 89
imp 8540 89
imp 8482 8541
imp 8542 89
imp 6574 8543
imp 8479 8544
imp 3421 8545
imp 3511 8546
imp 6596 8547
all 8548
all 8549
= 1443 1541
imp 8551 89
imp 6633 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
= 6643 17
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
imp 3585 8562
imp 6642 8563
imp 8564 89
imp 8557 8565
imp 8566 89
imp 8567 89
imp 3577 8568
imp 8569 89
imp 8570 89
imp 6602 8571
imp 8572 89
imp 6601 2227
imp 8245 2227
imp 2236 6619
all 8576
all 8577
imp 8578 2257
imp 8579 89
imp 8580 89
imp 265 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
= 2269 8247
imp 8590 89
imp 8589 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
= 6643 69
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8255 8601
imp 6642 8602
imp 8603 89
imp 8596 8604
imp 8605 89
imp 8606 89
imp 8575 8607
imp 8608 89
imp 8609 89
imp 8574 8610
imp 8611 89
imp 7403 8612
imp 8573 8613
imp 3511 8614
imp 3585 8615
imp 6751 8616
all 8617
all 8618
all 8619
= 59 3669
imp 8621 89
all 8622
imp 8623 89
= 1 2406
imp 2095 8625
imp 8624 8626
all 8627
imp 8628 89
imp 6797 8629
imp 8630 89
= 1443 2134
imp 8632 89
imp 6788 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
= 6798 17
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 3711 8643
imp 6797 8644
imp 8645 89
imp 8638 8646
imp 8647 89
imp 8648 89
imp 3668 8649
imp 8650 89
imp 8651 89
imp 6757 8652
imp 8653 89
imp 6832 1618
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 6874
imp 8660 89
imp 8661 89
imp 2190 8662
imp 8663 89
imp 8664 89
imp 6818 8665
imp 8666 89
imp 6756 2227
* 1541 142
= 8669 0
imp 8670 2227
imp 2236 6774
all 8672
all 8673
imp 8674 2257
imp 8675 89
imp 8676 89
imp 265 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
* 2134 285
= 2269 8686
imp 8687 89
imp 8685 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8670 89
= 6798 69
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8694 8699
imp 6797 8700
imp 8701 89
imp 8693 8702
imp 8703 89
imp 8704 89
imp 8671 8705
imp 8706 89
imp 8707 89
imp 8668 8708
imp 8709 89
imp 8667 8710
imp 8654 8711
imp 1583 8712
imp 3711 8713
imp 8631 8714
all 8715
all 8716
all 8717
all 8718
= 59 3830
imp 8720 89
all 8721
imp 8722 89
= 1 3669
imp 2095 8724
imp 8723 8725
all 8726
imp 8727 89
imp 7528 8728
imp 8729 89
imp 7519 2166
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
= 7529 17
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 2126 8740
imp 7528 8741
imp 8742 89
imp 8735 8743
imp 8744 89
imp 8745 89
imp 2133 8746
imp 8747 89
imp 8748 89
imp 7488 8749
imp 8750 89
imp 7563 1618
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 7605
imp 8757 89
imp 8758 89
imp 2190 8759
imp 8760 89
imp 8761 89
imp 7549 8762
imp 8763 89
imp 7487 2227
imp 2236 7505
all 8766
all 8767
imp 8768 2257
imp 8769 89
imp 8770 89
imp 265 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 2272
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
= 7529 69
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 2278 8789
imp 7528 8790
imp 8791 89
imp 8784 8792
imp 8793 89
imp 8794 89
imp 2231 8795
imp 8796 89
imp 8797 89
imp 8765 8798
imp 8799 89
imp 8764 8800
imp 8751 8801
imp 1583 8802
imp 2126 8803
imp 8730 8804
all 8805
all 8806
all 8807
all 8808
all 8809
spec 2305 628 2941
spec 8810 621 8811
spec 8719 285 8812
spec 8620 127 8813
spec 8550 17 8814
spec 8455 5 8815
spec 8363 1 8816
mp 3657 8817 2941
mp 2448 8818 2941
mp 2126 8819 2941
mp 8321 8820 2941
mp 2499 8821 2941
mp 8161 8298 8822
spec 8120 142 8823
mp 8092 8824 2941
mp 8051 2941 8825
intro 8826
gen 8827
mp 2501 2941 8828
intro 8829
dne 8830
mp 8050 2941 8831
intro 8832
gen 8833
mp 2349 2941 8834
intro 8835
dne 8836
intro 8837
intro 8838
intro 8839
gen 8840
gen 8841
gen 8842
intro 8843
intro 8844
intro 8845
gen 8846
gen 8847
gen 8848
mp 2394 8049 8849
intro 8850
imp 2402 8162
imp 8122 8162
imp 8169 2422
all 8854
all 8855
imp 8856 8190
imp 8857 89
imp 8858 89
imp 265 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
* 1 462
= 8868 8053
imp 8869 89
imp 8867 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
= 2449 462
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8145 8880
imp 2447 8881
imp 8882 89
imp 8875 8883
imp 8884 89
imp 8885 89
imp 8853 8886
imp 8887 89
imp 8888 89
imp 8852 8889
imp 8890 89
imp 2436 2166
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 2126 8310
imp 2447 8897
imp 8898 89
imp 8896 8899
imp 8900 89
imp 8901 89
imp 2133 8902
imp 8903 89
imp 8904 89
imp 2403 8905
imp 8906 89
imp 3665 8388
imp 8054 8388
imp 8395 3685
all 8910
all 8911
imp 8912 8415
imp 8913 89
imp 8914 89
imp 265 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
* 1 1900
= 8924 8070
imp 8925 89
imp 8923 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 3712 1900
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8078 8936
imp 3710 8937
imp 8938 89
imp 8931 8939
imp 8940 89
imp 8941 89
imp 8909 8942
imp 8943 89
imp 8944 89
imp 8908 8945
imp 8946 89
= 250 51
imp 8948 89
all 8949
imp 8950 89
spec 196 51 2941
= 3822 5
imp 8953 89
all 8954
imp 8955 89
imp 8956 2611
imp 3871 8957
imp 123 2611
imp 2562 8959
all 8960
spec 140 249 2941
spec 8961 794 8962
spec 8958 51 8963
mp 3710 2941 2941
intro 8965
intro 8966
mp 3819 2941 8967
intro 8968
dne 8969
mp 3710 8964 8970
mp 3665 8971 2941
mp 8951 8952 8972
intro 8973
dne 8974
intro 8975
mp 8908 2941 8976
= 0 8053
= 328 8070
imp 8979 89
all 8980
imp 8981 89
imp 361 2973
spec 204 0 2941
spec 8983 8053 8984
= 328 628
imp 8986 89
all 8987
imp 8988 89
= 328 794
imp 8990 89
all 8991
imp 8992 89
= 328 827
imp 8994 89
all 8995
imp 8996 89
* 827 5
= 328 8998
imp 8999 89
all 9000
imp 9001 89
imp 361 9002
imp 8997 9003
spec 368 628 2941
spec 9004 621 9005
= 0 628
imp 9007 89
= 2 794
imp 9009 89
all 9010
imp 9011 89
spec 2975 628 2976
spec 112 628 2941
mp 9012 9013 9014
subst 206 0 628 2941 2981
mp 3099 2941 9016
intro 9017
mp 9008 9015 9018
mp 8993 9006 9019
= 0 621
imp 9021 89
= 2 628
imp 9023 89
all 9024
imp 9025 89
spec 2975 621 2976
spec 112 621 2941
mp 9026 9027 9028
subst 206 0 621 2941 2981
mp 2404 2941 9030
intro 9031
mp 9022 9029 9032
mp 8989 9020 9033
mp 8982 8985 9034
= 1 8070
refl 8053
law 9037
subst 9036 8053 0 2941 9038
mp 8978 9035 9039
intro 9040
mp 8054 9041 2941
intro 9042
dne 9043
intro 9044
mp 8909 2941 9045
s 1900
+ 9047 1
= 9048 8176
imp 9049 89
all 9050
imp 9051 89
+ 8181 1900
= 17 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9052 9058
imp 9059 89
imp 9060 89
imp 8856 9061
imp 9062 89
imp 9063 89
imp 265 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
* 59 462
= 9073 8053
imp 9074 89
imp 9072 9075
imp 9076 89
spec 8929 59 2941
= 1221 8401
imp 9079 89
all 9080
imp 9081 89
+ 8406 1219
= 17 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9082 9088
imp 9089 89
imp 9090 89
imp 8912 9091
imp 9092 89
imp 9093 89
imp 265 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 7675 9102
imp 787 3846
all 9104
all 9105
imp 9106 881
imp 9107 89
imp 9108 89
imp 265 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
+ 2134 621
= 184 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 3846
all 9123
all 9124
* 621 127
s 9126
+ 9127 1
+ 1314 142
s 9129
* 9130 5
s 9131
= 9128 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 9126
= 17 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
imp 9145 89
imp 9125 9146
imp 9147 89
imp 9148 89
imp 265 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9117 9157
all 9158
imp 3441 2422
all 9160
all 9161
= 323 3447
imp 9163 89
all 9164
imp 9165 89
+ 3452 142
= 17 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9166 9172
imp 9173 89
imp 9174 89
imp 9162 9175
imp 9176 89
imp 9177 89
imp 265 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 787 4004
all 9187
all 9188
imp 9189 881
imp 9190 89
imp 9191 89
imp 265 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
+ 2406 621
= 184 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 4004
all 9206
all 9207
+ 1541 142
s 9209
* 9210 5
s 9211
= 1221 9212
imp 9213 89
all 9214
imp 9215 89
* 1 9212
+ 9217 1219
= 17 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9216 9223
imp 9224 89
imp 9225 89
imp 9208 9226
imp 9227 89
imp 9228 89
imp 265 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9200 9237
all 9238
all 9239
imp 8069 9240
imp 787 6619
all 9242
all 9243
imp 9244 881
imp 9245 89
imp 9246 89
imp 265 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 1215 6619
all 9256
all 9257
imp 9258 1239
imp 9259 89
imp 9260 89
imp 265 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9255 9269
all 9270
all 9271
imp 9117 9272
all 9273
spec 1256 794 2941
spec 9274 285 9275
spec 9241 5 9276
mp 9186 9277 2941
spec 9159 142 9278
spec 9103 1 9279
mp 2436 9280 2941
mp 9072 2941 9281
* 69 1900
= 9283 1
* 5 127
* 9285 1443
* 2023 9285
= 9287 1
* 628 1443
* 794 9285
= 9290 2449
refl 9289
law 9292
subst 9291 1443 621 2941 9293
* 1 9285
= 9287 9295
refl 9286
law 9297
subst 9296 9285 628 2941 9298
subst 9288 9289 8053 9294 9299
* 5 2028
* 1 9301
= 1 9287
* 1 2028
* 5 9304
* 5 4983
* 17 9306
= 9307 1
* 64 2028
* 5 17
* 9310 1
* 5 70
= 9311 9312
spec 86 1 2941
spec 85 5 9314
spec 9313 2028 9315
* 59 2028
* 69 4983
* 1 4983
= 9318 9319
= 70 1443
spec 66 5 2941
spec 9321 1 9322
refl 9317
law 9324
subst 9320 59 64 9323 9325
= 1 9318
* 163 1
* 127 59
= 9328 9329
all 9330
spec 86 5 2941
spec 9331 1 9332
spec 84 2028 9333
subst 9327 9317 9305 9334 9325
subst 9308 9317 9309 9326 9335
subst 9308 9309 9302 9316 9336
* 127 1443
* 5 9338
* 142 9285
* 17 9340
= 9341 70
= 9340 1
* 5 1900
= 9344 59
= 1006 5164
spec 66 127 2941
spec 9346 17 9347
refl 8868
law 9349
subst 9345 462 2028 9348 9350
* 1155 17
* 5 142
* 9353 1
* 5 1006
= 9354 9355
spec 85 127 9314
spec 9356 17 9357
* 370 17
* 1806 127
= 9360 1155
spec 9346 1 9347
refl 9359
law 9363
subst 9361 370 1155 9362 9364
= 1 9360
* 1806 1
* 142 59
= 9367 9368
* 1774 1
* 285 59
= 9370 9371
all 9372
spec 86 127 2941
spec 9373 1 9374
spec 9369 17 9375
subst 9366 9359 9338 9376 9364
subst 9343 9359 9352 9365 9377
subst 9343 9352 8868 9358 9378
subst 9343 8868 9304 9351 9379
refl 9339
law 9381
subst 9342 9338 9304 9380 9382
* 2023 1
* 17 1006
= 9384 9385
spec 9331 127 9332
spec 9386 1443 9387
subst 9288 9339 9305 9383 9388
subst 9288 9305 9302 9337 9389
subst 9303 9286 9302 9390 9298
* 64 462
* 9310 1900
= 9393 9311
refl 9392
law 9395
subst 9394 462 2028 9348 9396
= 9283 8924
refl 9073
law 9399
subst 9398 59 64 9323 9400
subst 9284 9392 9309 9397 9401
subst 9284 9309 9302 9316 9402
subst 9284 9302 9286 9391 9403
subst 9284 9286 8053 9300 9404
mp 9074 9282 9405
intro 9406
mp 9077 9078 9407
intro 9408
mp 8931 2941 9409
= 3712 142
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
= 3873 285
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
= 3873 1774
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 3878 9425
imp 9420 9426
imp 3981 9427
imp 4033 8532
imp 8468 9429
imp 6596 9430
all 9431
spec 2108 794 2941
spec 9432 127 9433
spec 9428 17 9434
mp 3820 9435 2941
= 5164 794
imp 9437 89
imp 8069 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 3108 9415
imp 3710 9444
imp 9445 89
imp 9443 9446
imp 9447 89
imp 9448 89
imp 6309 9449
imp 9450 89
imp 9451 89
imp 8052 9452
imp 9453 89
imp 3826 2404
imp 5211 3846
all 9456
all 9457
imp 9458 5231
imp 9459 89
imp 9460 89
imp 265 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 3415
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 5318
imp 9475 89
imp 9476 89
imp 6330 9477
imp 9478 89
imp 9479 89
imp 9455 9480
imp 9481 89
imp 9482 5317
imp 4096 3505
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 3511 4033
imp 4027 9489
imp 9490 89
imp 9488 9491
imp 9492 89
imp 9493 89
imp 3619 9494
imp 9495 89
imp 9496 89
imp 4082 9497
imp 9498 89
imp 9499 9490
all 9500
imp 6711 995
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 1005 6648
imp 6642 9507
imp 9508 89
imp 9506 9509
imp 9510 89
imp 9511 89
imp 943 9512
imp 9513 89
imp 9514 89
imp 6697 9515
imp 9516 89
imp 9517 9508
all 9518
all 9519
spec 1484 794 2941
spec 9520 628 9521
spec 9501 285 9522
spec 9483 127 9523
mp 9454 9524 2941
mp 3710 9525 8970
mp 3108 9526 2941
mp 9415 9436 9527
imp 7675 7040
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 2448 5254
imp 3710 9534
imp 9535 89
imp 9533 9536
imp 9537 89
imp 9538 89
imp 3437 9539
imp 9540 89
imp 9541 89
imp 7659 9542
imp 9543 89
imp 7715 3102
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 6499
imp 9550 89
imp 9551 89
imp 6309 9552
imp 9553 89
imp 9554 89
imp 7699 9555
imp 9556 89
imp 9557 6498
imp 7355 6565
all 9559
spec 9520 621 9521
spec 9560 142 9561
spec 9558 17 9562
mp 9544 9563 2941
mp 3710 9564 8970
mp 2448 9565 2941
mp 5254 9528 9566
intro 9567
intro 9568
mp 8938 9410 9569
intro 9570
mp 8941 9046 9571
intro 9572
mp 8944 8977 9573
intro 9574
intro 9575
mp 2165 2941 2941
intro 9577
intro 9578
mp 8892 2941 9579
intro 9580
dne 9581
mp 2165 9576 9582
intro 9583
mp 2436 2941 2941
intro 9585
intro 9586
mp 8892 2941 9587
intro 9588
dne 9589
mp 2436 9584 9590
intro 9591
mp 8893 9592 2941
mp 8947 2941 9593
intro 9594
gen 9595
mp 8895 2941 9596
intro 9597
dne 9598
intro 9599
mp 8898 2941 2941
intro 9601
intro 9602
mp 8900 2941 9603
intro 9604
dne 9605
mp 8898 9600 9606
intro 9607
mp 8896 2941 2941
intro 9609
intro 9610
mp 8900 2941 9611
intro 9612
dne 9613
mp 8896 9608 9614
intro 9615
mp 8901 2941 2941
intro 9617
intro 9618
mp 8903 2941 9619
intro 9620
dne 9621
mp 8901 9616 9622
intro 9623
mp 2133 2941 2941
intro 9625
intro 9626
mp 8903 2941 9627
intro 9628
dne 9629
mp 2133 9624 9630
intro 9631
mp 8904 2941 2941
intro 9633
intro 9634
mp 8906 2941 9635
intro 9636
dne 9637
mp 8904 9632 9638
intro 9639
mp 2403 2941 2941
intro 9641
intro 9642
mp 8906 2941 9643
intro 9644
dne 9645
mp 2403 9640 9646
intro 9647
mp 8907 9648 2941
intro 9649
mp 2167 2941 9579
intro 9651
dne 9652
mp 2165 9650 9653
intro 9654
mp 2164 2941 2941
intro 9656
intro 9657
mp 2167 2941 9658
intro 9659
dne 9660
mp 2164 9655 9661
intro 9662
mp 2168 9663 2941
mp 8891 2941 9664
intro 9665
gen 9666
mp 2170 2941 9667
intro 9668
dne 9669
intro 9670
mp 2179 2941 2941
intro 9672
intro 9673
mp 2181 2941 9674
intro 9675
dne 9676
mp 2179 9671 9677
intro 9678
mp 2171 2941 2941
intro 9680
intro 9681
mp 2181 2941 9682
intro 9683
dne 9684
mp 2171 9679 9685
intro 9686
mp 2182 2941 2941
intro 9688
intro 9689
mp 2184 2941 9690
intro 9691
dne 9692
mp 2182 9687 9693
intro 9694
mp 2184 2941 9627
intro 9696
dne 9697
mp 2133 9695 9698
intro 9699
mp 2185 2941 2941
intro 9701
intro 9702
mp 2187 2941 9703
intro 9704
dne 9705
mp 2185 9700 9706
intro 9707
mp 2132 2941 2941
intro 9709
intro 9710
mp 2187 2941 9711
intro 9712
dne 9713
mp 2132 9708 9714
intro 9715
mp 2188 9716 2941
intro 9717
intro 9718
intro 9719
intro 9720
intro 9721
gen 9722
gen 9723
gen 9724
gen 9725
gen 9726
gen 9727
gen 9728
mp 2306 8851 9729
intro 9730
imp 378 1048
imp 1048 378
imp 9733 89
imp 9732 9734
imp 606 2067
all 9736
imp 481 1097
imp 397 9738
all 9739
= 59 161
imp 9741 89
all 9742
imp 9743 89
imp 9744 397
imp 397 9744
imp 9746 89
imp 9745 9747
imp 9748 89
imp 9740 9749
all 9750
spec 2093 5 2941
spec 9751 1 9752
spec 2091 17 9753
mp 3196 2941 2941
intro 9755
intro 9756
mp 3198 2941 9757
intro 9758
dne 9759
spec 3195 1 9760
mp 606 9761 2941
mp 2095 9762 2941
subst 606 1 127 9763 2941
mp 1832 2941 9764
intro 9765
dne 9766
intro 9767
intro 9768
gen 9769
mp 9737 9754 9770
mp 9732 2941 2941
intro 9772
intro 9773
mp 9735 9771 9774
intro 9775
dne 9776
mp 378 9777 2941
mp 1048 2941 9778
intro 9779
intro 9780
intro 9781
intro 9782
gen 9783
gen 9784
gen 9785
mp 2109 9731 9786
intro 9787
imp 2032 397
imp 397 2032
imp 9790 89
imp 9789 9791
= 59 4983
imp 9793 89
all 9794
imp 9795 89
imp 9796 525
imp 525 9796
imp 9798 89
imp 9797 9799
imp 9800 89
imp 9740 9801
imp 9744 606
imp 606 9744
imp 9804 89
imp 9803 9805
imp 9806 89
imp 2069 9807
all 9808
spec 2081 5 2941
spec 9809 17 9810
spec 9802 1 9811
mp 2085 9812 2941
mp 9789 2941 2941
intro 9814
intro 9815
mp 9792 9813 9816
intro 9817
dne 9818
= 370 1155
spec 66 17 2941
spec 9820 5 9821
subst 1044 69 9310 9822 2941
mp 2032 9819 9823
intro 9824
mp 2086 2941 9825
= 1 462
refl 69
law 9828
subst 9827 69 9310 9822 9829
= 70 163
imp 9831 89
all 9832
imp 9833 89
imp 2665 9834
spec 381 1 2941
spec 380 5 9836
spec 9835 17 9837
mp 397 9838 2941
subst 1044 9310 69 9830 9839
intro 9840
mp 2087 9826 9841
intro 9842
intro 9843
gen 9844
gen 9845
gen 9846
mp 2094 9788 9847
intro 9848
* 17 51
spec 53 17 2941
= 59 163
imp 9852 89
all 9853
imp 9854 89
imp 525 2054
imp 397 9856
all 9857
imp 9858 89
imp 2050 9859
imp 9860 89
imp 9861 89
imp 97 9862
imp 9863 89
= 55 127
imp 9865 89
all 9866
imp 9867 89
imp 606 2054
imp 525 9869
all 9870
imp 9871 89
imp 9868 9872
imp 9873 89
imp 9874 89
imp 2050 9875
imp 9876 89
= 59 1900
imp 9878 89
all 9879
imp 9880 89
* 142 51
= 59 9882
imp 9883 89
all 9884
imp 9885 89
imp 9881 9886
imp 9744 9887
imp 9877 9888
= 55 142
imp 9890 89
all 9891
imp 9892 89
imp 481 2054
imp 606 9894
all 9895
imp 9896 89
imp 9893 9897
imp 9898 89
imp 9899 89
imp 9868 9900
imp 9901 89
= 59 9850
imp 9903 89
all 9904
imp 9905 89
imp 2027 9906
imp 2032 9907
imp 9902 9908
all 9909
imp 2008 606
imp 481 9911
all 9912
imp 9913 89
imp 2000 9914
imp 9915 89
imp 9916 89
imp 2004 9917
imp 9918 89
imp 2022 2032
imp 2027 9920
imp 9919 9921
all 9922
all 9923
spec 2039 1 2941
spec 2038 5 9925
spec 9924 51 9926
spec 9910 17 9927
spec 9889 1 9928
spec 2065 1 2941
spec 2064 5 9930
mp 2069 9931 2941
mp 9864 9929 9932
= 1443 70
spec 9853 17 2941
= 1 163
spec 9820 1 9821
refl 70
law 9938
subst 9936 70 1443 9937 9939
mp 9934 9935 9940
intro 9941
mp 9855 9933 9942
mp 2073 9943 2941
subst 1044 9850 17 9851 9944
intro 9945
mp 2074 2941 9946
= 70 142
imp 9948 89
all 9949
imp 9950 89
= 70 1806
imp 9952 89
all 9953
imp 9954 89
imp 9951 9955
spec 380 17 9836
spec 9956 5 9957
mp 525 9958 2941
intro 9959
mp 2075 9947 9960
intro 9961
intro 9962
gen 9963
gen 9964
gen 9965
mp 2082 9849 9966
intro 9967
spec 97 5 2941
mp 2050 2941 9969
spec 97 1 2941
mp 97 2941 9971
spec 2042 1 2941
spec 2041 51 9973
spec 9736 1 2941
mp 525 9975 2941
mp 397 9976 2941
mp 1097 9974 9977
intro 9978
intro 9979
gen 9980
mp 2057 9972 9981
intro 9982
mp 2060 9970 9983
intro 9984
intro 9985
gen 9986
gen 9987
mp 2066 9968 9988
intro 9989
spec 92 5 2941
subst 1048 5 1 2941 9991
intro 9992
gen 9993
gen 9994
mp 2043 9990 9995
intro 9996
* 127 621
= 59 9998
imp 9999 89
all 10000
imp 10001 89
= 59 901
imp 10003 89
all 10004
imp 10005 89
* 142 628
= 59 10007
imp 10008 89
all 10009
imp 10010 89
* 142 621
= 59 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 397
imp 10011 10017
all 10018
imp 10019 89
imp 10006 10020
imp 10021 89
imp 10022 89
imp 10002 10023
imp 10024 89
imp 10025 89
all 10026
* 285 794
= 59 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 1726
all 10033
imp 10034 89
imp 397 10035
imp 10036 89
imp 10037 89
imp 10011 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
spec 1991 9353 2941
spec 10043 9285 10044
= 70 4983
imp 10046 89
all 10047
imp 10048 89
= 370 901
imp 10050 89
all 10051
imp 10052 89
= 370 9998
imp 10054 89
all 10055
imp 10056 89
mp 10022 2941 2941
intro 10058
intro 10059
mp 10024 2941 10060
intro 10061
dne 10062
mp 10019 2941 2941
intro 10064
intro 10065
mp 10021 10063 10066
intro 10067
dne 10068
spec 10018 17 10069
= 2018 2018
spec 10055 285 2941
refl 2018
law 10073
mp 10071 10072 10074
intro 10075
mp 10057 10070 10076
= 2023 2023
spec 10051 142 2941
refl 2023
law 10080
mp 10078 10079 10081
intro 10082
mp 10053 10077 10083
= 370 4246
imp 10085 89
all 10086
imp 10087 89
= 70 4246
imp 10089 89
all 10090
imp 10091 89
imp 1048 1010
imp 1832 10093
imp 1044 1351
imp 1455 10095
all 10096
spec 1052 17 2941
spec 10097 5 10098
spec 10094 4983 10099
= 370 10012
imp 10101 89
all 10102
imp 10103 89
= 370 10007
imp 10105 89
all 10106
imp 10107 89
* 285 628
= 59 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 525
imp 10032 10114
= 70 10012
imp 10116 89
all 10117
imp 10118 89
all 10115
imp 10120 89
imp 10119 10121
= 70 10007
imp 10123 89
all 10124
imp 10125 89
imp 10122 89
imp 10127 89
imp 10126 10128
mp 10127 2941 2941
intro 10130
intro 10131
mp 10129 2941 10132
intro 10133
dne 10134
mp 10120 2941 2941
intro 10136
intro 10137
mp 10122 10135 10138
intro 10139
dne 10140
spec 10115 17 10141
mp 10108 10142 2941
mp 10104 10143 2941
mp 374 10100 10144
= 59 4273
imp 10146 89
all 10147
imp 10148 89
* 285 17
* 10150 1
= 10151 1774
imp 10152 89
all 10153
imp 10154 89
imp 1044 10155
* 621 17
* 10157 1
= 10158 4251
imp 10159 89
all 10160
imp 10161 89
imp 1044 10162
all 10163
spec 1995 127 2941
spec 10164 1 10165
spec 10156 142 10166
imp 3244 2008
imp 2117 10168
= 1347 621
imp 10170 89
all 10171
imp 10172 89
all 10169
imp 10174 89
imp 10173 10175
imp 10176 89
imp 10177 89
imp 3216 10178
mp 10177 2941 2941
intro 10180
intro 10181
mp 10179 2941 10182
intro 10183
dne 10184
mp 10174 2941 2941
intro 10186
intro 10187
mp 10176 10185 10188
intro 10189
dne 10190
spec 10169 1 10191
= 9367 10007
imp 10193 89
all 10194
imp 10195 89
imp 10155 1044
imp 1583 10197
imp 10162 1044
imp 2126 10199
all 10200
spec 1308 127 2941
spec 10201 1 10202
spec 10198 621 10203
mp 1451 10204 2941
= 1 1806
refl 370
law 10207
subst 10206 370 5 2941 10208
mp 10126 2941 2941
intro 10210
intro 10211
mp 10129 2941 10212
intro 10213
dne 10214
subst 10032 5 370 10209 10215
mp 10196 10205 10216
mp 3244 10192 10217
= 9367 10012
imp 10219 89
all 10220
imp 10221 89
spec 10198 285 10203
mp 1451 10223 2941
mp 10119 2941 2941
intro 10225
intro 10226
mp 10122 10135 10227
intro 10228
dne 10229
subst 10113 5 370 10209 10230
mp 10222 10224 10231
mp 2008 10218 10232
mp 481 10167 10233
subst 10149 370 5 2941 10234
mp 10092 10145 10235
mp 10088 2941 10236
intro 10237
gen 10238
mp 1047 10084 10239
intro 10240
dne 10241
mp 10049 2941 10242
intro 10243
gen 10244
mp 10027 10045 10245
intro 10246
dne 10247
mp 2032 2941 10248
intro 10249
= 1 2028
= 1155 0
subst 1652 5 0 2941 3304
spec 49 17 2941
subst 10252 0 5 10253 10254
refl 9310
law 10256
subst 10251 9310 0 10255 10257
spec 102 1 2941
subst 1044 0 9310 10258 10259
mp 2032 2941 10260
intro 10261
mp 1031 10250 10262
intro 10263
dne 10264
intro 10265
intro 10266
intro 10267
gen 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 2040 9997 10273
intro 10274
* 1900 1
= 10276 161
imp 10277 89
all 10278
imp 10279 89
spec 10278 1 2941
* 1900 5
= 10282 1
* 127 70
* 142 163
= 10285 1006
refl 10284
law 10287
subst 10286 70 5 2941 10288
= 1 10285
= 10285 1
subst 10286 70 1443 9937 10288
subst 10291 9338 9304 9380 10292
subst 10290 10284 9304 10293 10288
* 2028 1
* 4983 5
= 10296 1
* 17 1155
* 127 9353
= 10299 1
* 1443 127
* 9285 1
* 5 370
= 10302 10303
spec 85 17 9314
spec 10304 127 10305
* 70 127
* 163 142
= 10308 5164
refl 10307
law 10310
subst 10309 70 1443 9937 10311
= 1 10308
all 9369
spec 86 17 2941
spec 10314 1 10315
spec 9330 127 10316
subst 10313 10307 10298 10317 10311
subst 10300 10307 10301 10312 10318
subst 10300 10301 9304 10306 10319
* 17 370
* 127 1806
= 10322 370
refl 10321
law 10324
subst 10323 370 1155 9362 10325
* 4983 1
* 127 1006
= 10327 10328
spec 10314 127 10315
spec 10329 1 10330
subst 10297 10321 10298 10326 10331
subst 10297 10298 9304 10320 10332
= 10282 64
refl 1300
law 10335
subst 10334 462 2028 9348 10336
subst 10283 10295 9304 10333 10337
subst 10283 9304 10284 10294 10338
subst 10283 10284 163 10289 10339
mp 1301 10281 10340
intro 10341
mp 10280 2941 10342
intro 10343
gen 10344
mp 1043 2941 10345
intro 10346
dne 10347
intro 10348
gen 10349
gen 10350
gen 10351
mp 1996 10275 10352
intro 10353
= 25 17
imp 10355 89
all 10356
imp 10357 89
= 128 127
imp 10359 89
all 10360
imp 10361 89
imp 481 1726
all 10363
imp 10364 89
imp 397 10365
imp 10366 89
imp 10367 89
imp 606 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10362 10373
= 25 142
imp 10375 89
all 10376
imp 10377 89
imp 10378 1986
all 10379
spec 1989 5 2941
spec 10380 5 10381
spec 10374 1 10382
spec 107 5 2941
mp 10358 10383 10384
gen 10385
gen 10386
mp 1992 10354 10387
intro 10388
= 25 412
imp 10390 89
all 10391
imp 10392 89
imp 10393 1986
all 10394
all 10395
imp 1989 10396
all 10397
= 25 0
imp 10399 89
all 10400
imp 10401 89
imp 10402 1986
all 10403
all 10404
ind 1989
imp 525 1665
all 10407
imp 10408 89
imp 92 10409
imp 10410 89
imp 10411 89
imp 397 10412
imp 10413 89
spec 1984 1 2941
= 70 17
imp 10416 89
all 10417
imp 10418 89
imp 525 525
imp 397 10420
all 10421
imp 10422 89
imp 10419 10423
imp 10424 89
imp 10425 89
imp 1044 10426
imp 10427 89
spec 1663 5 2941
mp 10402 10429 2941
subst 1652 5 0 10430 3304
spec 1673 1 2941
subst 10428 0 5 10431 10432
mp 10414 10415 10433
intro 10434
intro 10435
gen 10436
gen 10437
mp 10405 10406 10438
imp 942 2612
= 1691 17
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 532 10445
imp 10446 89
imp 602 10447
imp 10448 89
imp 10440 10449
imp 10450 89
imp 10451 89
all 10452
spec 1724 1 2941
spec 1723 5 10454
imp 1977 89
all 10456
imp 10457 89
imp 1858 89
all 10459
= 25 285
imp 10461 89
all 10462
imp 10463 89
imp 10464 1986
= 25 621
imp 10466 89
all 10467
imp 10468 89
imp 10469 1986
all 10470
spec 10471 1 2941
spec 10465 17 10472
= 7 322
imp 10474 89
all 10475
imp 10476 89
spec 246 127 4528
= 128 322
imp 10479 89
all 10480
imp 10481 89
imp 739 201
imp 1957 10483
= 769 17
imp 10485 89
all 10486
imp 10487 89
imp 123 6014
imp 10488 10489
all 10490
spec 140 208 2941
spec 10491 17 10492
spec 10484 412 10493
mp 10448 2941 2941
intro 10495
intro 10496
mp 10450 2941 10497
intro 10498
dne 10499
= 0 17
imp 10501 89
= 2 127
imp 10503 89
all 10504
imp 10505 89
spec 2975 17 2976
spec 112 17 2941
mp 10506 10507 10508
subst 206 0 17 2941 2981
mp 942 2941 10510
intro 10511
mp 10502 10509 10512
mp 602 10500 10513
mp 532 2941 2941
intro 10515
intro 10516
mp 10446 10514 10517
intro 10518
dne 10519
mp 532 10494 10520
mp 10482 10521 2941
mp 10477 10478 10522
mp 477 10473 10523
imp 2008 1842
all 10525
imp 10526 89
imp 606 10527
imp 10528 89
imp 10529 89
imp 481 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
spec 10533 1 2941
= 17 127
imp 1539 10537
= 328 285
imp 10539 89
all 10540
imp 10541 89
+ 1347 127
= 10543 142
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 1899 10548
imp 10549 89
imp 10542 10550
imp 10551 89
imp 10538 10552
imp 10553 89
imp 2008 397
imp 606 10555
all 10556
imp 10557 89
imp 481 10558
imp 10559 89
imp 10560 89
imp 525 10561
imp 10562 89
imp 10563 10532
imp 10554 10564
= 5 142
imp 2125 10566
= 328 621
imp 10568 89
all 10569
imp 10570 89
+ 1584 17
= 10572 285
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 787 10577
imp 10578 89
imp 10571 10579
imp 10580 89
imp 10567 10581
imp 10582 89
imp 3244 397
imp 525 10584
all 10585
imp 10586 89
imp 2008 10587
imp 10588 89
imp 10589 89
imp 397 10590
imp 10591 89
imp 3244 10555
all 10593
imp 10594 89
imp 481 10595
imp 10596 89
imp 10597 89
imp 2008 10598
imp 10599 89
imp 10592 10600
imp 10583 10601
all 10602
imp 2404 1952
+ 2172 17
= 10605 127
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 947 10610
imp 10611 89
imp 8989 10612
imp 10613 89
imp 10604 10614
imp 10615 89
imp 2117 397
imp 525 10617
all 10618
imp 10619 89
imp 3244 10620
imp 10621 89
imp 10622 89
imp 397 10623
imp 10624 89
imp 2117 1735
all 10626
imp 10627 89
imp 525 10628
imp 10629 89
imp 10630 89
imp 3244 10631
imp 10632 89
imp 10625 10633
imp 10616 10634
all 10635
all 10636
spec 1982 127 2941
spec 10637 17 10638
spec 10603 5 10639
spec 10565 1 10640
mp 1969 10641 2941
mp 1858 10642 2941
mp 1977 10536 10643
intro 10644
mp 10535 2941 10645
intro 10646
gen 10647
mp 10460 10524 10648
intro 10649
dne 10650
mp 10458 2941 10651
intro 10652
gen 10653
mp 10453 10455 10654
intro 10655
dne 10656
mp 1986 2941 10657
intro 10658
subst 10428 0 5 10253 10432
mp 10414 10415 10660
intro 10661
mp 1986 2941 10662
intro 10663
mp 1031 10659 10664
intro 10665
dne 10666
intro 10667
gen 10668
gen 10669
intro 10670
gen 10671
mp 10398 10439 10672
mp 1990 10389 10673
intro 10674
imp 481 10555
all 10676
imp 10677 89
imp 481 10678
imp 10679 89
imp 10680 89
imp 606 10681
imp 10682 89
imp 10683 10532
imp 2008 1726
all 10685
imp 10686 89
imp 397 10687
imp 10688 89
imp 10689 89
imp 481 10690
imp 10691 89
imp 525 10555
all 10693
imp 10694 89
imp 481 10695
imp 10696 89
imp 10697 89
imp 397 10698
imp 10699 89
imp 10692 10700
all 10701
spec 1746 17 2941
spec 10702 127 10703
spec 10684 1 10704
+ 142 1347
= 1784 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
+ 142 4251
+ 285 1584
= 10714 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10563 10683
imp 10722 10723
+ 285 4290
+ 127 2172
= 10725 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 481 10584
all 10734
imp 10735 89
imp 2008 10736
imp 10737 89
imp 10738 89
imp 606 10739
imp 10740 89
imp 10741 10592
imp 10733 10742
all 10743
* 794 5
+ 142 10745
+ 127 2449
= 10746 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 606 10617
all 10755
imp 10756 89
imp 3244 10757
imp 10758 89
imp 10759 89
imp 525 10760
imp 10761 89
imp 10762 10625
imp 10754 10763
all 10764
all 10765
spec 1863 127 2941
spec 10766 5 10767
spec 10744 17 10768
spec 10724 1 10769
imp 1539 1689
+ 1347 5
= 10772 142
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 1909 10777
imp 10778 89
imp 10542 10779
imp 10780 89
imp 10771 10781
imp 10782 89
+ 17 4251
= 10784 10715
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10783 10791
imp 940 3193
= 1709 285
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 349 10798
imp 10799 89
imp 332 10800
imp 10801 89
imp 10793 10802
imp 10803 89
+ 621 370
= 1762 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10804 10812
all 10813
spec 1950 17 2941
spec 10814 127 10815
spec 10792 5 10816
mp 1969 10817 2941
mp 10713 10770 10818
mp 1858 10819 2941
mp 1850 10705 10820
intro 10821
intro 10822
gen 10823
gen 10824
gen 10825
gen 10826
mp 1983 10675 10827
intro 10828
imp 942 206
+ 163 1
= 10831 142
imp 10832 89
imp 1868 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 602 10838
imp 10839 89
imp 10830 10840
imp 10841 89
imp 10842 89
all 10843
= 1675 285
imp 10845 89
imp 532 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 332 10851
imp 10852 89
imp 1886 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
spec 1894 17 2941
spec 10858 5 10859
+ 285 1006
= 1807 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
spec 10866 1 2941
+ 5 70
* 17 0
+ 127 10871
= 10870 10872
spec 1942 0 2941
= 1762 1
+ 163 17
= 10876 1
* 127 0
+ 142 10878
= 1 10879
= 10879 1
+ 127 0
add0 127
law 10883
= 10879 143
mul0 17
law 10886
refl 10872
law 10888
subst 10885 10871 0 10887 10889
subst 10881 10882 127 10884 10890
subst 10880 10872 127 10891 10889
= 5 127
imp 942 10893
+ 370 17
= 10895 142
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 844 10900
imp 10901 89
imp 602 10902
imp 10903 89
imp 10894 10904
imp 10905 89
= 162 285
imp 10907 89
imp 1909 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 473 10913
imp 10914 89
imp 2666 10915
imp 10916 89
imp 1414 3193
+ 1006 5
= 10919 285
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 1868 10924
imp 10925 89
imp 473 10926
imp 10927 89
imp 10918 10928
imp 10929 89
imp 10930 10832
imp 10917 10931
= 7 621
imp 10933 89
all 10934
imp 10935 89
+ 10150 1
= 10937 621
imp 10938 89
imp 10936 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10542 10944
imp 10945 89
imp 1602 10946
imp 10947 89
imp 1539 3200
= 10772 621
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 1909 10954
imp 10955 89
imp 10542 10956
imp 10957 89
imp 10949 10958
imp 10959 89
imp 10960 1911
imp 10948 10961
all 10962
= 1869 628
imp 10964 89
imp 1868 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 602 10970
imp 10971 89
imp 943 10972
imp 10973 89
imp 942 3245
= 1691 628
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 532 10980
imp 10981 89
imp 602 10982
imp 10983 89
imp 10975 10984
imp 10985 89
= 1675 621
imp 10986 10987
imp 10974 10988
all 10989
all 10990
spec 1938 127 2941
spec 10991 17 10992
spec 10963 1 10993
spec 10932 5 10994
mp 10842 10995 2941
mp 10906 10996 2941
subst 10877 127 10872 10892 10997
+ 1443 5
= 1 10876
= 10876 42
refl 1709
law 11002
subst 11001 70 1443 9937 11003
subst 11000 1709 10999 11004 11003
+ 5 1443
spec 5850 1443 5851
= 1762 25
refl 10870
law 11009
subst 11008 70 1443 9937 11010
subst 10875 11006 10999 11007 11011
subst 10875 10999 1709 11005 11012
subst 10875 1709 10872 10998 11013
mp 10873 10874 11014
intro 11015
mp 1944 10869 11016
intro 11017
mp 10868 2941 11018
intro 11019
gen 11020
mp 10844 10860 11021
intro 11022
dne 11023
intro 11024
gen 11025
gen 11026
gen 11027
mp 1951 10829 11028
intro 11029
+ 1900 1
= 11031 285
imp 11032 89
imp 1909 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 473 11038
imp 11039 89
imp 1415 11040
imp 11041 89
imp 10930 1873
imp 11042 11043
imp 473 11044
imp 10960 1914
imp 10948 11046
imp 10542 11047
all 11048
imp 10987 89
imp 532 11050
imp 11051 89
imp 10986 11052
imp 10974 11053
imp 602 11054
all 11055
all 11056
spec 1932 127 2941
spec 11057 17 11058
spec 11049 5 11059
spec 11045 1 11060
mp 602 11061 10513
mp 1880 11062 2941
mp 1702 11063 2941
mp 1676 2941 2941
intro 11065
intro 11066
mp 1678 11064 11067
intro 11068
dne 11069
mp 1676 2941 11070
intro 11071
= 554 1
mp 1690 2941 2941
intro 11074
intro 11075
mp 1701 2941 11076
intro 11077
dne 11078
mp 942 11079 2941
spec 3 1 2941
= 554 13
= 462 1
* 0 5
spec 49 5 2941
= 462 1443
subst 11086 17 0 2941 9829
subst 11083 11084 0 11085 11087
refl 1675
law 11089
subst 11082 69 0 11088 11090
subst 11073 2 1 11081 11091
subst 11073 1 127 11080 11092
mp 1676 2941 11093
intro 11094
mp 1005 11072 11095
intro 11096
dne 11097
intro 11098
intro 11099
gen 11100
gen 11101
gen 11102
gen 11103
mp 1939 11030 11104
intro 11105
mp 1877 2941 2941
intro 11107
intro 11108
mp 1879 2941 11109
intro 11110
dne 11111
mp 602 11112 2941
= 554 142
imp 11114 89
imp 1957 11115
imp 11116 89
= 1958 285
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 1957 11122
imp 11123 89
imp 1899 11119
imp 11125 89
+ 2229 1
= 11127 621
imp 11128 89
imp 10936 11129
imp 11130 89
= 127 1
imp 1952 89
imp 11132 11133
+ 1900 5
= 11135 285
imp 11136 89
imp 620 11137
imp 11138 89
= 769 621
imp 11140 89
all 11141
imp 11142 89
+ 2229 17
= 11144 621
imp 11145 89
imp 11143 11146
imp 11147 89
+ 1774 1
= 11149 621
imp 11150 89
imp 10936 11151
imp 11152 89
imp 7034 1916
imp 11154 89
imp 11153 11155
imp 11148 11156
= 323 628
imp 11158 89
all 11159
imp 11160 89
+ 2270 127
= 11162 628
imp 11163 89
imp 11161 11164
imp 11165 89
= 7 628
imp 11167 89
all 11168
imp 11169 89
+ 4251 1
= 11171 628
imp 11172 89
imp 11170 11173
imp 11174 89
imp 11132 89
imp 5202 11176
imp 11177 89
imp 11175 11178
imp 11166 11179
all 11180
= 769 794
imp 11182 89
all 11183
imp 11184 89
+ 8053 17
= 11186 794
imp 11187 89
imp 11185 11188
imp 11189 89
= 7 794
imp 11191 89
all 11192
imp 11193 89
+ 4290 1
= 11195 794
imp 11196 89
imp 11194 11197
imp 11198 89
imp 5282 1916
imp 11200 89
imp 11199 11201
imp 11190 11202
all 11203
all 11204
= 769 827
imp 11206 89
all 11207
imp 11208 89
* 794 127
+ 11210 17
= 11211 827
imp 11212 89
imp 11209 11213
imp 11214 89
= 7 827
imp 11216 89
all 11217
imp 11218 89
+ 10745 1
= 11220 827
imp 11221 89
imp 11219 11222
imp 11223 89
imp 11224 1918
imp 11215 11225
all 11226
all 11227
all 11228
= 1901 1314
imp 11230 89
imp 1899 11231
imp 11232 89
= 1910 1314
imp 11234 89
imp 1909 11235
imp 11236 89
imp 11237 1918
imp 11233 11238
all 11239
all 11240
all 11241
all 11242
spec 1925 285 2941
spec 11243 142 11244
spec 11229 127 11245
spec 11205 5 11246
spec 11181 1 11247
spec 11157 17 11248
mp 11139 11249 2941
mp 11126 11250 2941
mp 1952 2941 2941
intro 11252
intro 11253
mp 11134 11251 11254
intro 11255
dne 11256
subst 11131 5 17 11257 2941
intro 11258
mp 1899 2941 2941
mp 11118 11260 2941
intro 11261
mp 11126 11259 11262
mp 1905 2941 11263
intro 11264
gen 11265
mp 11120 2941 11266
intro 11267
dne 11268
intro 11269
mp 11121 2941 2941
intro 11271
intro 11272
mp 11123 2941 11273
intro 11274
dne 11275
mp 11121 11270 11276
intro 11277
mp 1957 2941 2941
intro 11279
intro 11280
mp 11123 2941 11281
intro 11282
dne 11283
mp 1957 11278 11284
intro 11285
imp 1414 10566
imp 473 11124
imp 11288 89
imp 11287 11289
mp 11288 2941 2941
intro 11291
intro 11292
mp 11290 2941 11293
intro 11294
dne 11295
mp 473 11296 2941
mp 11124 11286 11297
intro 11298
mp 1870 2941 2941
intro 11300
intro 11301
mp 1872 2941 11302
intro 11303
dne 11304
mp 1870 11299 11305
intro 11306
mp 1868 2941 2941
intro 11308
intro 11309
mp 1872 2941 11310
intro 11311
dne 11312
mp 1868 11307 11313
intro 11314
mp 1873 11315 2941
mp 11117 2941 11316
intro 11317
gen 11318
mp 1875 11113 11319
intro 11320
dne 11321
intro 11322
intro 11323
intro 11324
gen 11325
gen 11326
gen 11327
gen 11328
mp 1933 11106 11329
intro 11330
= 285 208
imp 11332 89
all 11333
spec 451 142 2941
= 328 412
imp 11336 89
all 11337
imp 11338 89
= 328 322
imp 11340 89
all 11341
imp 11342 89
= 323 5
imp 11344 89
all 11345
imp 11346 89
imp 11347 361
imp 11343 11348
imp 123 361
imp 332 11350
all 11351
spec 140 51 2941
spec 11352 183 11353
spec 11349 142 11354
imp 112 356
spec 190 0 2941
spec 11356 17 11357
mp 10506 11358 10508
mp 11339 11355 11359
intro 11260
intro 11361
mp 1904 2941 11362
intro 11363
dne 11364
mp 1899 11360 11365
mp 10542 11335 11366
= 142 17
imp 1640 89
imp 11368 11369
imp 11370 89
= 323 6
imp 11372 89
all 11373
imp 11374 89
* 208 142
+ 11376 127
= 11377 621
imp 11378 89
imp 11375 11379
imp 11380 89
* 208 17
+ 11382 5
= 11383 621
imp 11384 89
imp 188 11385
imp 11386 89
= 128 285
imp 11388 89
all 11389
imp 11390 89
= 1533 5
imp 11392 89
all 11393
imp 11394 89
= 8 621
imp 11396 89
all 11397
imp 11398 89
imp 11399 6228
imp 11395 11400
spec 229 142 2941
spec 11401 17 11402
= 769 183
imp 11404 89
all 11405
imp 11406 89
* 6 127
+ 11408 17
= 11409 628
+ 58 142
= 11411 628
imp 11412 477
imp 11410 11413
imp 11407 11414
= 323 412
imp 11416 89
all 11417
imp 11418 89
* 183 5
+ 11420 127
= 11421 794
* 183 1
+ 11423 285
= 11424 794
imp 11425 219
imp 11422 11426
imp 11419 11427
all 11428
+ 667 1
= 11430 322
imp 11431 89
all 11432
imp 11433 89
* 412 5
+ 11435 142
= 11436 827
= 691 827
imp 11438 219
imp 11437 11439
imp 11434 11440
all 11441
all 11442
= 673 1314
= 676 1314
imp 11445 219
imp 11444 11446
imp 671 11447
all 11448
all 11449
all 11450
= 673 1541
= 676 1541
imp 11453 219
imp 11452 11454
imp 671 11455
all 11456
all 11457
all 11458
all 11459
spec 685 621 2941
spec 11460 1 11461
spec 11451 5 11462
spec 11443 127 11463
spec 11429 17 11464
spec 11415 142 11465
mp 188 11466 2941
mp 11384 11467 2941
mp 11378 11468 2941
mp 5429 11403 11469
= 11430 183
imp 11471 89
all 11472
imp 11473 89
* 6 285
+ 11475 142
= 11476 628
+ 58 17
= 11478 628
imp 11479 11399
imp 11477 11480
imp 11474 11481
= 4819 412
imp 11483 89
all 11484
imp 11485 89
+ 11420 285
= 11487 794
+ 11423 127
= 11489 794
imp 11490 219
imp 11488 11491
imp 11486 11492
all 11493
= 4847 322
imp 11495 89
all 11496
imp 11497 89
+ 11435 621
= 11499 827
imp 11500 11439
imp 11498 11501
all 11502
all 11503
spec 11451 127 11462
spec 11504 5 11505
spec 11494 142 11506
spec 11482 17 11507
mp 11375 11508 2941
mp 11378 11509 2941
mp 11384 11510 2941
mp 11391 11470 11511
mp 11368 2941 11512
+ 11376 5
= 11377 11514
+ 1 142
= 11516 42
imp 11517 11368
+ 1 285
= 11519 13
imp 11520 5202
all 11521
spec 46 127 2941
spec 11522 5 11523
spec 11518 11376 11524
= 11476 1
= 11409 11478
subst 3200 142 17 11512 8018
refl 11383
law 11529
subst 11527 17 142 11528 11530
= 1 11409
subst 11532 11383 621 2941 11530
subst 3286 11383 11514 11531 11533
subst 11526 621 11514 11534 2941
mp 11515 11525 11535
mp 1640 11513 11536
intro 11537
intro 11538
mp 11384 2941 2941
intro 11540
intro 11541
mp 11386 2941 11542
intro 11543
dne 11544
mp 11384 11539 11545
intro 11546
mp 188 2941 2941
intro 11548
intro 11549
mp 11386 2941 11550
intro 11551
dne 11552
mp 188 11547 11553
intro 11554
+ 1155 17
= 11556 628
imp 11557 89
imp 6014 11558
imp 11559 89
subst 11560 285 208 2941 2941
mp 11387 11555 11561
intro 11562
mp 11378 2941 2941
intro 11564
intro 11565
mp 11380 2941 11566
intro 11567
dne 11568
mp 11378 11563 11569
intro 11570
mp 11375 2941 2941
intro 11572
intro 11573
mp 11380 2941 11574
intro 11575
dne 11576
mp 11375 11571 11577
intro 11578
= 11430 5
imp 11580 89
all 11581
imp 11582 89
+ 4281 142
= 11584 628
imp 11585 89
imp 11583 11586
imp 11587 89
subst 11588 285 208 2941 2941
mp 11381 11579 11589
mp 11371 2941 11590
intro 11591
gen 11592
mp 11334 11367 11593
intro 11594
dne 11595
intro 11596
intro 11597
gen 11598
gen 11599
gen 11600
gen 11601
gen 11602
gen 11603
mp 1926 11331 11604
intro 11605
= 1675 142
imp 11607 89
imp 532 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 361 11616
spec 1687 5 2941
spec 11617 1 11618
mp 361 11619 2985
imp 10844 89
imp 1414 206
imp 1914 89
all 11623
imp 11624 89
imp 473 11625
imp 11626 89
imp 11622 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
spec 11630 5 2941
imp 1873 11042
imp 1914 10948
all 11635
imp 11052 10974
all 11637
all 11638
spec 1884 127 2941
spec 11639 17 11640
spec 11636 5 11641
spec 11634 1 11642
mp 1679 11643 2941
mp 1880 11633 11644
intro 11645
mp 11632 2941 11646
intro 11647
gen 11648
mp 1681 2941 11649
intro 11650
dne 11651
mp 11621 2941 11652
intro 11653
gen 11654
mp 1684 11620 11655
intro 11656
dne 11657
mp 1893 2941 11658
intro 11659
imp 206 1498
* 5 0
+ 11662 1
= 11663 17
imp 11664 89
imp 349 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 361 11670
imp 11671 89
imp 11661 11672
imp 11673 89
spec 1891 0 2941
mp 11661 2941 7096
spec 8983 1 8984
mp 361 11677 2941
subst 2612 1 0 2941 4773
mp 2972 11678 11679
intro 11680
dne 11681
intro 11682
mp 11671 11676 11683
intro 11684
mp 11674 11675 11685
intro 11686
mp 1893 2941 11687
intro 11688
mp 207 11660 11689
intro 11690
dne 11691
gen 11692
gen 11693
mp 1895 11606 11694
intro 11695
spec 8983 17 8984
= 328 183
imp 11698 89
all 11699
imp 11700 89
imp 201 361
imp 11701 11702
spec 11352 208 11353
spec 11703 17 11704
spec 11356 1 11357
mp 112 11706 2978
mp 356 11705 11707
mp 1678 2941 10517
intro 11709
dne 11710
mp 532 11708 11711
mp 602 11697 11712
subst 1689 17 0 2941 4549
mp 10501 11713 11714
intro 11715
dne 11716
intro 11717
mp 943 2941 11718
spec 1874 1 2941
mp 1679 11720 2941
intro 11721
intro 11722
mp 1877 11719 11723
intro 11724
intro 11725
gen 11726
gen 11727
gen 11728
gen 11729
mp 1885 11696 11730
intro 11731
+ 127 69
+ 0 70
= 11733 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
spec 1772 1 2941
spec 1771 5 11742
+ 142 69
= 11744 11734
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
+ 142 70
= 11733 11752
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
+ 142 163
+ 285 370
= 11760 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
+ 285 163
+ 17 370
= 11769 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
= 11760 11770
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11777 11784
imp 11768 11785
+ 285 1806
= 11787 1817
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
= 11787 1808
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 1815 11801
imp 11794 11802
all 11803
spec 1804 1 2941
spec 1803 5 11805
spec 11804 17 11806
spec 11786 0 11807
+ 127 70
= 11744 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
= 1762 11761
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11777 11823
spec 1827 1 2941
spec 1826 17 11825
spec 11824 5 11826
= 70 285
imp 11828 89
all 11829
imp 11830 89
+ 285 4251
+ 17 1584
= 11832 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 11777
imp 11831 11841
= 370 621
imp 11843 89
all 11844
imp 11845 89
+ 127 4290
+ 17 2172
= 11847 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 1815
imp 11846 11856
all 11857
spec 1837 1 2941
spec 1836 127 11859
spec 11858 17 11860
spec 11842 5 11861
mp 1847 2941 2941
intro 11863
intro 11864
mp 1849 2941 11865
intro 11866
dne 11867
mp 606 2941 2941
intro 11869
intro 11870
mp 1846 11868 11871
intro 11872
dne 11873
mp 606 11862 11874
mp 1783 11875 2941
mp 11816 11827 11876
mp 11759 11808 11877
spec 1840 1 2941
spec 1839 17 11879
mp 525 2941 2941
intro 11881
intro 11882
mp 1849 2941 11883
intro 11884
dne 11885
mp 525 11880 11886
mp 11751 11878 11887
mp 11741 11743 11888
mp 397 2941 11889
mp 606 2941 11874
imp 2008 525
imp 481 11892
all 11893
imp 11894 89
imp 11831 11895
imp 11896 89
imp 11897 89
imp 9951 11898
mp 11897 2941 2941
intro 11900
intro 11901
mp 11899 2941 11902
intro 11903
dne 11904
mp 11894 2941 2941
intro 11906
intro 11907
mp 11896 11905 11908
intro 11909
dne 11910
spec 11893 1 11911
+ 285 69
= 11913 11734
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
spec 1771 127 11742
= 11913 11752
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
+ 621 163
= 11929 11761
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
= 11929 11770
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11777 11943
imp 11936 11944
+ 628 1806
= 11946 1817
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
= 11946 1808
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 1815 11960
imp 11953 11961
all 11962
spec 1803 127 11805
spec 11963 17 11964
spec 11945 0 11965
+ 285 70
= 11744 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
spec 11824 127 11826
= 70 621
imp 11976 89
all 11977
imp 11978 89
= 10725 11848
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 11777
imp 11979 11987
= 370 628
imp 11989 89
all 11990
imp 11991 89
+ 127 10745
+ 17 2449
= 11993 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 1815
imp 11992 12002
all 12003
spec 1836 142 11859
spec 12004 17 12005
spec 11988 127 12006
mp 481 12007 2941
+ 142 1584
= 11832 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
+ 621 4290
= 12017 11848
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
+ 17 4290
+ 621 2172
= 12025 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12024 12033
+ 17 10745
= 12035 10747
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12001 12042
all 12043
spec 1827 142 2941
spec 12044 127 12045
spec 12034 17 12046
mp 12016 12047 2941
mp 10722 12008 12048
mp 11974 11975 12049
mp 11928 11966 12050
mp 525 11880 2941
mp 11751 12051 12052
mp 11920 11921 12053
mp 606 11912 12054
mp 481 12055 2941
intro 12056
intro 12057
gen 12058
mp 1852 11891 12059
intro 12060
mp 1855 11890 12061
intro 12062
intro 12063
intro 12064
gen 12065
gen 12066
gen 12067
gen 12068
mp 1864 11732 12069
intro 12070
= 1807 3006
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
+ 17 10878
= 12079 1763
imp 12080 89
all 12081
imp 12082 89
spec 12076 0 2941
+ 5 10871
= 12085 11734
spec 12081 1 2941
= 12079 1
= 163 1
+ 0 163
= 1 12090
= 12090 1
+ 0 1443
spec 3 1443 2941
= 12090 2
refl 11734
law 12096
subst 12095 70 1443 9937 12097
subst 12092 12093 1443 12094 12098
subst 12091 11734 1443 12099 12097
subst 12089 1443 11734 12100 9937
subst 9936 70 5 2941 9939
subst 1915 70 11734 12101 12102
= 12079 25
refl 12085
law 12105
subst 12104 10871 0 10887 12106
subst 12088 5856 5 5862 12107
subst 12088 5 11734 12103 12108
mp 12086 12087 12109
intro 12110
mp 12083 12084 12111
intro 12112
mp 12078 2941 12113
intro 12114
gen 12115
mp 1043 2941 12116
intro 12117
dne 12118
intro 12119
gen 12120
gen 12121
mp 1841 12071 12122
intro 12123
+ 127 1584
= 10714 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
+ 142 2172
= 10725 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
+ 621 10745
+ 285 2449
= 12141 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
* 628 462
+ 285 12150
= 12151 12133
imp 12152 89
all 12153
imp 12154 89
spec 12147 69 2941
* 621 69
+ 142 12157
* 621 70
+ 127 12159
= 12158 12160
spec 12153 70 2941
= 12151 1
* 10157 5
+ 142 12164
* 628 127
* 12166 17
+ 285 12167
= 12168 1
+ 285 10157
= 12170 1
= 10714 1
+ 127 10158
* 12166 5
+ 142 12174
= 12175 1
* 17 621
* 1 12177
+ 12178 127
* 628 163
+ 142 12180
= 1 12181
= 12181 1
+ 127 12178
= 143 11516
spec 15 127 2941
spec 12185 12178 12186
= 12181 143
= 12180 1
* 621 1443
* 628 9285
= 12191 1
* 1 10157
* 5 12166
= 12194 59
* 1 628
= 2172 12196
spec 66 621 2941
spec 12197 17 12198
refl 12193
law 12200
subst 12195 10157 12177 12199 12201
* 4265 17
* 862 1
* 5 2172
= 12204 12205
spec 85 621 9314
spec 12206 17 12207
* 1584 17
* 4290 127
= 12210 1155
spec 12197 1 12198
refl 12209
law 12213
subst 12211 1584 4265 12212 12214
= 1 12210
* 10745 1
* 794 59
= 12217 12218
all 12219
spec 86 621 2941
spec 12220 1 12221
spec 4293 17 12222
subst 12216 12209 12190 12223 12214
subst 12192 12209 12203 12215 12224
subst 12192 12203 12193 12208 12225
subst 12192 12193 12178 12202 12226
= 12180 2172
refl 12159
law 12229
subst 12228 70 1443 9937 12230
subst 12189 12190 12178 12227 12231
refl 12160
law 12233
subst 12188 12159 12178 12232 12234
subst 12183 12184 12179 12187 12235
subst 12182 12160 12179 12236 12234
= 12175 143
= 12174 1
* 12177 1
* 127 628
* 12241 5
= 12242 1
* 17 4265
* 127 862
= 12245 1
* 1443 621
spec 10304 621 10305
* 70 621
* 163 628
= 12250 12196
refl 12249
law 12252
subst 12251 70 1443 9937 12253
= 1 12250
spec 9330 621 10316
subst 12255 12249 12244 12256 12253
subst 12246 12249 12247 12254 12257
subst 12246 12247 12178 12248 12258
* 17 1584
* 127 4290
= 12261 370
refl 12260
law 12263
subst 12262 1584 4265 12212 12264
* 12241 1
* 127 2172
= 12266 12267
spec 10314 621 10315
spec 12268 1 12269
subst 12243 12260 12244 12265 12270
subst 12243 12244 12178 12259 12271
= 12174 64
refl 10158
law 12274
subst 12273 10157 12177 12199 12275
subst 12239 12240 12178 12272 12276
refl 12173
law 12278
subst 12238 10158 12178 12277 12279
subst 12176 12184 12179 12187 12280
subst 12176 12179 12160 12237 12281
+ 142 64
= 10714 12283
= 1 12166
refl 10157
law 12286
subst 12285 10157 285 2941 12287
refl 1776
law 12289
subst 12284 285 10157 12288 12290
subst 12172 12173 12160 12282 12291
subst 12171 1776 12160 12292 2941
+ 285 1443
= 12168 12294
refl 12165
law 12296
subst 12295 10157 285 2941 12297
subst 12169 1775 12160 12293 12298
* 5 12177
+ 12300 142
= 1 12168
+ 142 12300
= 1408 11519
spec 15 142 2941
spec 12304 12300 12305
= 12168 1408
= 12167 1
* 12177 5
* 12241 17
= 12310 1
* 17 1054
* 17 628
* 127 12313
= 12314 1
* 9310 621
= 10295 10321
spec 9331 17 9332
spec 12317 621 12318
* 69 621
* 462 628
= 12321 12196
refl 12320
law 12323
subst 12322 69 9310 9822 12324
= 1 12321
= 1300 10284
spec 10314 5 10315
spec 12327 621 12328
subst 12326 12320 12312 12329 12324
subst 12315 12320 12316 12325 12330
subst 12315 12316 12300 12319 12331
* 17 4251
* 628 17
* 127 12334
= 12335 370
spec 12197 5 12198
refl 12333
law 12338
subst 12336 4251 1054 12337 12339
spec 12268 5 12269
subst 12311 12333 12312 12340 12341
subst 12311 12312 12300 12332 12342
= 12167 1443
refl 12164
law 12345
subst 12344 10157 12177 12199 12346
subst 12308 12309 12300 12343 12347
subst 12307 12164 12300 12348 12297
subst 12169 12303 12301 12306 12349
subst 12302 12165 12301 12350 12297
= 12151 1408
= 12150 1
* 621 9310
* 628 2028
= 12355 1
* 5 10157
* 17 12166
= 12358 70
refl 12357
law 12360
subst 12359 10157 12177 12199 12361
* 1054 17
* 12313 1
* 17 2172
= 12364 12365
spec 9331 621 9332
spec 12366 17 12367
* 4251 17
* 12334 127
= 12370 1155
refl 12369
law 12372
subst 12371 4251 1054 12337 12373
= 1 12370
* 12334 1
* 628 70
= 12376 12377
spec 12220 5 12221
spec 12378 17 12379
subst 12375 12369 12354 12380 12373
subst 12356 12369 12363 12374 12381
subst 12356 12363 12357 12368 12382
subst 12356 12357 12300 12362 12383
= 12150 2172
refl 12157
law 12386
subst 12385 69 9310 9822 12387
subst 12353 12354 12300 12384 12388
refl 12158
law 12390
subst 12352 12157 12300 12389 12391
subst 12163 12303 12301 12306 12392
subst 12163 12301 12165 12351 12393
subst 12163 12165 12160 12299 12394
mp 12161 12162 12395
intro 12396
mp 12155 12156 12397
intro 12398
mp 12149 2941 12399
intro 12400
gen 12401
mp 1779 2941 12402
intro 12403
dne 12404
mp 12140 2941 12405
intro 12406
gen 12407
mp 1782 2941 12408
intro 12409
dne 12410
mp 12132 2941 12411
intro 12412
gen 12413
mp 1831 2941 12414
intro 12415
dne 12416
intro 12417
intro 12418
gen 12419
gen 12420
gen 12421
gen 12422
mp 1838 12124 12423
intro 12424
spec 10720 1 2941
= 1808 1807
spec 10708 5 2941
+ 142 10150
= 1 12429
refl 1807
law 12431
subst 12430 1807 1808 2941 12432
mp 12427 12428 12433
intro 12434
mp 10710 12426 12435
intro 12436
mp 10722 2941 12437
intro 12438
gen 12439
mp 1811 2941 12440
intro 12441
dne 12442
mp 10713 2941 12443
intro 12444
gen 12445
mp 1814 2941 12446
intro 12447
dne 12448
intro 12449
gen 12450
gen 12451
gen 12452
mp 1828 12425 12453
intro 12454
= 11832 12125
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
= 12017 12133
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
+ 628 10745
= 12470 12142
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
+ 794 8998
+ 621 3712
= 12478 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
* 794 148
+ 628 12487
= 12488 12142
imp 12489 89
all 12490
imp 12491 89
spec 12484 150 2941
* 628 150
+ 621 12494
* 628 25
+ 142 12496
= 12495 12497
spec 12490 25 2941
= 12488 1
+ 621 12166
+ 12501 4290
* 794 142
+ 628 12503
* 794 17
+ 12504 12505
= 12506 1
+ 285 12334
+ 12508 4290
+ 621 11210
+ 12510 12505
= 12511 1
+ 10725 12334
+ 621 12505
+ 12514 11210
= 12515 1
+ 12133 12334
+ 285 10745
+ 12518 11210
= 12519 1
+ 12313 142
+ 12196 12521
* 794 150
+ 285 12523
= 1 12524
= 12524 1
+ 12196 12313
+ 142 12527
* 127 794
+ 1125 12529
+ 285 12530
= 12531 1
+ 142 12313
+ 12196 12533
+ 285 12529
+ 1125 12535
+ 1125 1
= 12536 12537
spec 12304 12313 12305
refl 12534
law 12540
subst 12538 12533 12521 12539 12541
+ 285 12537
+ 1125 1408
= 12543 12544
+ 621 8
+ 5 1533
= 12546 12547
all 12548
spec 34 142 2941
spec 12549 12196 12550
spec 12545 12313 12551
subst 12532 12534 12522 12542 12552
= 12524 1408
= 12523 1
* 628 42
+ 5 127
* 794 12557
= 12558 1
+ 2172 12334
+ 10745 11210
= 12561 1
+ 12196 12334
+ 1125 11210
= 12564 12537
* 1 794
= 2449 12566
spec 66 628 2941
spec 12567 17 12568
refl 12563
law 12570
subst 12565 12334 12313 12569 12571
+ 1 11210
= 12561 12573
spec 12567 1 12568
refl 12560
law 12576
subst 12574 2172 12196 12575 12577
subst 12562 12563 12527 12572 12578
* 794 8
+ 10745 2449
= 12580 12581
* 827 8
+ 8998 3712
= 12583 12584
all 12585
spec 74 628 2941
spec 12586 1 12587
spec 12582 17 12588
subst 12559 12560 12527 12579 12589
= 12523 2449
+ 1 127
= 128 12592
spec 15 17 2941
spec 12593 1 12594
refl 12496
law 12596
subst 12591 25 42 12595 12597
subst 12555 12556 12527 12590 12598
refl 12497
law 12600
subst 12554 12496 12527 12599 12601
subst 12526 12528 12522 12553 12602
subst 12525 12497 12522 12603 12601
+ 12196 142
+ 12605 12313
+ 1125 285
+ 12607 12529
= 12608 1
+ 12607 1
= 12610 12544
* 17 827
+ 12612 5
+ 12613 1
+ 12612 8
= 12614 12615
all 12616
spec 23 12196 2941
spec 12617 142 12618
spec 12611 12313 12619
subst 12609 12534 12522 12542 12620
+ 12605 12334
+ 12607 11210
= 12623 12610
refl 12622
law 12625
subst 12624 12334 12313 12569 12626
= 12519 12573
= 12518 1
+ 142 12196
spec 12304 12196 12305
= 12518 1408
refl 12133
law 12633
subst 12632 2172 12196 12575 12634
subst 12629 12630 12605 12631 12635
refl 12517
law 12637
subst 12628 12133 12605 12636 12638
subst 12520 12622 12606 12627 12639
subst 12520 12606 12522 12621 12640
subst 12520 12522 12497 12604 12641
= 12515 12573
refl 12513
law 12644
subst 12643 10725 12133 2941 12645
subst 12516 12517 12497 12642 12646
+ 12313 285
+ 862 12648
= 1 12515
+ 862 285
+ 12651 12313
* 17 794
+ 12653 621
+ 12654 12529
= 12655 1
+ 285 12313
+ 862 12657
+ 621 12529
+ 12653 12659
+ 12653 1
= 12660 12661
+ 1 621
= 1533 12663
spec 15 285 2941
spec 12664 12313 12665
refl 12658
law 12667
subst 12662 12657 12648 12666 12668
+ 12654 1
+ 12653 1533
= 12670 12671
* 127 827
+ 12673 5
+ 12674 1
+ 12673 8
= 12675 12676
all 12677
spec 23 862 2941
spec 12678 285 12679
spec 12672 12313 12680
subst 12656 12658 12649 12669 12681
+ 12651 12334
+ 12654 11210
= 12684 12670
refl 12683
law 12686
subst 12685 12334 12313 12569 12687
= 12514 1
+ 285 862
spec 12664 862 12665
= 12514 1533
spec 12567 5 12568
refl 10725
law 12694
subst 12692 4290 862 12693 12695
subst 12689 12690 12651 12691 12696
subst 12643 10725 12651 12697 12645
subst 12516 12683 12652 12688 12698
subst 12516 12652 12649 12682 12699
subst 12650 12513 12649 12700 12645
+ 12648 862
+ 12529 621
+ 12703 12653
= 12704 1
+ 12313 12651
+ 12529 12661
+ 12529 1
+ 12653 12708
= 12707 12709
* 142 827
+ 12711 8
+ 12711 1
+ 5 12713
= 12712 12714
all 12715
spec 34 12313 2941
spec 12716 862 12717
spec 12710 285 12718
+ 12313 12690
+ 621 12653
+ 12529 12721
= 12722 12708
refl 12720
law 12724
subst 12723 12690 12651 12691 12725
+ 12703 1
+ 12529 1533
= 12727 12728
+ 12711 5
+ 12730 1
= 12731 12712
all 12732
spec 23 12313 2941
spec 12733 285 12734
spec 12729 862 12735
subst 12705 12720 12706 12726 12736
subst 12705 12706 12649 12719 12737
+ 12648 4290
+ 12703 12505
= 12740 12727
refl 12739
law 12742
subst 12741 4290 862 12693 12743
+ 1 12505
= 12511 12745
= 12510 1
= 12510 1533
refl 12508
law 12749
subst 12748 12334 12313 12569 12750
subst 12747 12657 12648 12666 12751
refl 12509
law 12753
subst 12746 12508 12648 12752 12754
subst 12512 12739 12702 12744 12755
subst 12512 12702 12649 12738 12756
subst 12512 12649 12513 12701 12757
subst 12512 12513 12497 12647 12758
= 12506 12745
refl 12502
law 12761
subst 12760 12501 12508 2941 12762
subst 12507 12509 12497 12759 12763
+ 12241 621
+ 862 12765
= 1 12506
+ 12765 862
* 142 794
+ 12769 628
+ 12770 12653
= 12771 1
+ 862 621
+ 12241 12773
+ 12769 12661
+ 12769 1
+ 12653 12776
= 12775 12777
* 285 827
+ 12779 8
+ 12779 1
+ 5 12781
= 12780 12782
all 12783
spec 34 12241 2941
spec 12784 862 12785
spec 12778 621 12786
+ 621 862
+ 12241 12788
+ 628 12653
+ 12769 12790
= 12791 12776
+ 1 628
= 2127 12793
spec 15 621 2941
spec 12794 862 12795
refl 12789
law 12797
subst 12792 12788 12773 12796 12798
+ 12770 1
+ 12769 2127
= 12800 12801
+ 12779 5
+ 12803 1
= 12804 12780
all 12805
spec 23 12241 2941
spec 12806 621 12807
spec 12802 862 12808
subst 12772 12789 12774 12799 12809
subst 12772 12774 12766 12787 12810
+ 12765 4290
+ 12770 12505
= 12813 12800
refl 12812
law 12815
subst 12814 4290 862 12693 12816
= 12504 1
+ 621 12241
spec 12794 12241 12795
= 12504 2127
spec 12567 127 12568
refl 12501
law 12823
subst 12821 12166 12241 12822 12824
subst 12818 12819 12765 12820 12825
subst 12760 12501 12765 12826 12762
subst 12507 12812 12768 12817 12827
subst 12507 12768 12766 12811 12828
subst 12767 12502 12766 12829 12762
+ 862 12241
+ 621 12831
+ 12653 12769
+ 628 12833
= 12834 1
+ 862 12819
+ 628 12769
+ 12653 12837
= 12838 12661
refl 12836
law 12840
subst 12839 12819 12765 12820 12841
+ 628 12661
+ 12653 2127
= 12843 12844
+ 794 8
+ 5 2398
= 12846 12847
all 12848
spec 34 621 2941
spec 12849 862 12850
spec 12845 12241 12851
subst 12835 12836 12766 12842 12852
= 12488 2127
= 12487 1
* 628 12557
+ 17 142
* 794 12857
= 12858 1
+ 4290 12166
+ 12505 12503
= 12861 1
+ 862 12166
+ 12653 12503
= 12864 12661
refl 12863
law 12866
subst 12865 12166 12241 12822 12867
+ 1 12503
= 12861 12869
refl 12860
law 12871
subst 12870 4290 862 12693 12872
subst 12862 12863 12831 12868 12873
* 794 25
+ 12505 2449
= 12875 12876
spec 12586 5 12587
spec 12877 127 12878
subst 12859 12860 12831 12874 12879
= 12487 2449
spec 12185 5 12186
refl 12494
law 12883
subst 12881 150 12557 12882 12884
subst 12855 12856 12831 12880 12885
refl 12495
law 12887
subst 12854 12494 12831 12886 12888
subst 12500 12832 12766 12853 12889
subst 12500 12766 12502 12830 12890
subst 12500 12502 12497 12764 12891
mp 12498 12499 12892
intro 12893
mp 12492 12493 12894
intro 12895
mp 12486 2941 12896
intro 12897
gen 12898
mp 12136 2941 12899
intro 12900
dne 12901
mp 12477 2941 12902
intro 12903
gen 12904
mp 12139 2941 12905
intro 12906
dne 12907
mp 12469 2941 12908
intro 12909
gen 12910
mp 1779 2941 12911
intro 12912
dne 12913
mp 12462 2941 12914
intro 12915
gen 12916
mp 1782 2941 12917
intro 12918
dne 12919
intro 12920
intro 12921
gen 12922
gen 12923
gen 12924
gen 12925
mp 1805 12455 12926
intro 12927
+ 127 161
= 1006 12929
imp 12930 89
all 12931
imp 12932 89
= 1006 161
imp 12934 89
all 12935
imp 12936 89
+ 142 5
= 1347 12938
imp 12939 89
all 12940
imp 12941 89
= 1347 142
imp 12943 89
all 12944
imp 12945 89
imp 12942 12946
imp 1351 12947
= 1584 18
imp 12949 89
all 12950
imp 12951 89
imp 12952 3255
imp 1627 12953
all 12954
spec 1760 127 2941
spec 12955 17 12956
spec 12948 163 12957
= 163 163
spec 12935 5 2941
refl 163
law 12961
mp 12959 12960 12962
intro 12963
mp 12937 12958 12964
= 370 1762
spec 12931 1 2941
= 1806 1
= 1 12929
refl 1762
law 12970
subst 12969 1762 1763 2941 12971
+ 0 1806
= 1 12973
= 12973 1
+ 0 1155
spec 3 1155 2941
= 12973 2
refl 1763
law 12979
subst 12978 370 1155 9362 12980
subst 12975 12976 1155 12977 12981
subst 12974 1763 1155 12982 12980
subst 12968 1155 1763 12983 9362
subst 12968 1763 1762 12972 12984
mp 12966 12967 12985
intro 12986
mp 12933 12965 12987
mp 1832 2941 12988
intro 12989
gen 12990
mp 1766 2941 12991
intro 12992
dne 12993
mp 374 2941 12994
intro 12995
gen 12996
mp 1769 2941 12997
intro 12998
dne 12999
intro 13000
gen 13001
gen 13002
mp 1773 12928 13003
intro 13004
+ 5 17
= 370 13006
imp 13007 89
all 13008
imp 13009 89
= 1006 17
imp 13011 89
all 13012
imp 13013 89
= 1006 18
imp 13015 89
all 13016
imp 13017 89
imp 13018 1010
imp 13014 13019
= 1347 18
imp 13021 89
all 13022
imp 13023 89
imp 13024 1351
imp 1455 13025
all 13026
spec 1755 17 2941
spec 13027 1 13028
spec 13020 5 13029
mp 1048 13030 2941
spec 5850 1 5851
subst 1010 8 13 13032 2941
mp 13010 13031 13033
intro 13034
intro 13035
gen 13036
gen 13037
gen 13038
mp 1761 13005 13039
intro 13040
= 1006 2226
imp 13042 89
all 13043
= 1347 127
imp 13045 89
all 13046
imp 13047 89
+ 8118 1
= 13049 142
imp 13050 89
all 13051
imp 13052 89
spec 102 142 2941
subst 1627 0 17 11714 13054
intro 13055
= 128 0
imp 13057 89
all 13058
imp 13059 89
spec 1663 17 2941
+ 127 142
+ 13062 1
+ 0 142
= 13063 13064
imp 13065 89
all 13066
imp 13067 89
+ 12938 1
+ 0 5
= 13069 13070
imp 13071 89
all 13072
imp 13073 89
= 143 0
imp 13075 89
all 13076
imp 13077 89
imp 13074 13078
+ 584 1
= 13080 18
imp 13081 89
all 13082
imp 13083 89
= 1408 17
imp 13085 89
all 13086
imp 13087 89
imp 13084 13088
all 13089
spec 181 17 2941
spec 13090 0 13091
spec 13079 127 13092
= 13049 13064
imp 13094 89
all 13095
imp 13096 89
= 13063 8118
imp 13098 89
all 13099
imp 13100 89
+ 142 285
+ 13102 1
= 13103 8240
imp 13104 89
all 13105
imp 13106 89
+ 8240 1
= 13108 5
imp 13109 89
all 13110
imp 13111 89
= 13103 5
imp 13113 89
all 13114
imp 13115 89
imp 13112 13116
imp 13107 13117
+ 0 127
+ 285 621
+ 13120 1
= 13121 17
imp 13122 89
all 13123
imp 13124 89
= 13121 5
imp 13126 89
all 13127
imp 13128 89
imp 123 13129
imp 13125 13130
all 13131
+ 17 127
spec 140 13133 2941
spec 13132 2226 13134
spec 13118 13119 13135
= 13133 2226
= 13062 1
imp 13138 13116
spec 125 13133 2941
spec 13139 2226 13140
spec 12185 17 12186
refl 2226
law 13143
subst 8119 2226 13133 13142 13144
mp 13137 13141 13145
mp 13101 13136 13146
= 143 13064
imp 13148 89
all 13149
imp 13150 89
= 13108 285
imp 13152 89
all 13153
imp 13154 89
imp 5628 13112
imp 13155 13156
+ 621 285
+ 13158 1
= 13159 17
imp 13160 89
all 13161
imp 13162 89
= 13159 5
imp 13164 89
all 13165
imp 13166 89
imp 123 13167
imp 13163 13168
all 13169
spec 140 2226 2941
spec 13170 127 13171
spec 13157 13119 13172
mp 13053 13173 2941
= 127 13119
imp 4883 5628
spec 125 127 2941
spec 13176 13119 13177
= 1 13064
spec 3 127 2941
refl 13119
law 13181
subst 13179 13119 127 13180 13182
mp 13175 13178 13183
mp 13151 13174 13184
mp 13097 13147 13185
mp 13068 13093 13186
mp 13060 13061 13187
mp 942 13056 13188
intro 13189
= 11149 142
imp 13191 89
all 13192
imp 13193 89
= 13049 1774
imp 13195 89
all 13196
imp 13197 89
= 13108 10157
imp 13199 89
all 13200
imp 13201 89
+ 10157 1
= 13203 5
imp 13204 89
all 13205
imp 13206 89
imp 13207 13112
imp 13202 13208
spec 13170 1006 13171
spec 13209 127 13210
= 2226 1006
= 8118 1
imp 13213 13112
spec 125 2226 2941
spec 13214 1006 13215
= 1 1774
refl 1006
law 13218
subst 13217 1006 2226 2941 13219
mp 13212 13216 13220
mp 13198 13211 13221
= 10937 142
imp 13223 89
all 13224
imp 13225 89
= 11149 10150
imp 13227 89
all 13228
imp 13229 89
= 13203 9126
imp 13231 89
all 13232
imp 13233 89
+ 9126 1
= 13235 5
imp 13236 89
all 13237
imp 13238 89
imp 13239 13207
imp 13234 13240
+ 12166 1
= 13242 17
imp 13243 89
all 13244
imp 13245 89
= 13242 5
imp 13247 89
all 13248
imp 13249 89
imp 123 13250
imp 13246 13251
all 13252
spec 140 1006 2941
spec 13253 1806 13254
spec 13241 127 13255
= 1408 285
imp 13257 89
all 13258
imp 13259 89
= 1533 621
imp 13261 89
all 13262
imp 13263 89
= 13203 4251
imp 13265 89
all 13266
imp 13267 89
imp 123 13268
imp 13264 13269
= 2127 628
imp 13271 89
all 13272
imp 13273 89
+ 12334 1
= 13275 4290
imp 13276 89
all 13277
imp 13278 89
imp 123 13279
imp 13274 13280
all 13281
= 2398 127
imp 13283 89
all 13284
imp 13285 89
+ 12505 1
= 13287 163
imp 13288 89
all 13289
imp 13290 89
imp 123 13291
imp 13286 13292
all 13293
all 13294
spec 172 142 2941
spec 13295 142 13296
spec 13282 1 13297
spec 13270 5 13298
spec 107 142 2941
mp 13260 13299 13300
imp 401 393
spec 221 5 2941
spec 13302 1 13303
mp 215 13304 2941
mp 219 13301 13305
mp 13230 13256 13306
= 1806 127
= 10150 1
imp 13309 13239
spec 125 1806 2941
spec 13310 127 13311
mp 13308 13312 2941
mp 13226 13307 13313
mp 13194 13222 13314
mp 13053 13190 13315
mp 13048 2941 13316
intro 13317
= 1584 142
imp 13319 89
all 13320
imp 13321 89
spec 13320 1 2941
= 10706 8118
+ 1 4251
= 13325 11516
= 4251 142
imp 13326 13327
+ 1 12334
= 13329 13
= 12334 5
imp 13330 13331
all 13332
spec 46 1347 2941
spec 13333 127 13334
spec 13328 142 13335
= 11832 1
+ 10150 1347
+ 9126 4251
= 13339 1
* 285 25
* 621 150
= 13342 1
= 13342 1584
refl 13341
law 13345
subst 13344 25 5 2941 13346
subst 13343 1774 8118 2941 13347
= 1 13342
* 621 128
+ 9126 1584
= 13350 13351
* 628 8
+ 4290 2172
= 13353 13354
all 13355
spec 74 285 2941
spec 13356 17 13357
spec 13352 1 13358
subst 13349 13341 13338 13359 13346
subst 13340 13341 8118 13348 13360
= 11832 13325
= 1 9126
refl 10150
law 13364
subst 13363 10150 142 2941 13365
refl 10706
law 13367
subst 13362 142 10150 13366 13368
subst 13337 13338 8118 13361 13369
mp 13324 13336 13370
mp 13045 13323 13371
intro 13372
mp 13322 2941 13373
intro 13374
gen 13375
mp 122 2941 13376
intro 13377
dne 13378
mp 13048 2941 13379
intro 13380
mp 215 13318 13381
intro 13382
dne 13383
mp 13048 2941 13384
intro 13385
gen 13386
mp 13044 2941 13387
intro 13388
dne 13389
mp 13014 2941 13390
intro 13391
gen 13392
mp 373 2941 13393
intro 13394
dne 13395
intro 13396
intro 13397
gen 13398
gen 13399
gen 13400
mp 1756 13041 13401
intro 13402
mp 1731 2941 2941
intro 13404
intro 13405
mp 1733 2941 13406
intro 13407
dne 13408
mp 397 2941 2941
intro 13410
intro 13411
mp 1730 13409 13412
intro 13413
dne 13414
mp 397 2941 13415
mp 1733 2941 11883
intro 13417
dne 13418
mp 525 2941 13419
imp 606 525
imp 481 13421
all 13422
imp 13423 89
imp 2665 13424
imp 13425 89
imp 13426 89
imp 9951 13427
mp 13426 2941 2941
intro 13429
intro 13430
mp 13428 2941 13431
intro 13432
dne 13433
mp 13423 2941 2941
intro 13435
intro 13436
mp 13425 13434 13437
intro 13438
dne 13439
spec 13422 1 13440
mp 606 13441 2941
mp 525 13442 2941
intro 13443
intro 13444
gen 13445
mp 1737 13420 13446
intro 13447
mp 1740 13416 13448
intro 13449
intro 13450
gen 13451
gen 13452
gen 13453
mp 1747 13403 13454
intro 13455
imp 1702 89
all 13457
imp 13458 89
imp 10930 89
all 13460
imp 13461 89
spec 13460 1 2941
imp 1873 10930
imp 1914 10960
all 13465
imp 11052 10986
all 13467
all 13468
spec 1706 127 2941
spec 13469 17 13470
spec 13466 5 13471
spec 13464 1 13472
mp 1679 13473 2941
mp 1702 13463 13474
intro 13475
mp 13462 2941 13476
intro 13477
gen 13478
mp 1681 2941 13479
intro 13480
dne 13481
mp 13459 2941 13482
intro 13483
gen 13484
mp 1684 11620 13485
intro 13486
dne 13487
mp 1723 2941 13488
intro 13489
= 5 5
imp 206 13491
+ 59 17
= 13493 17
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 201 13498
imp 13499 89
imp 361 13500
imp 13501 89
imp 13492 13502
imp 13503 89
spec 1721 5 2941
intro 3304
mp 13492 2941 13506
mp 13501 13507 11683
intro 13508
mp 13504 13505 13509
intro 13510
mp 1723 2941 13511
intro 13512
mp 207 13490 13513
intro 13514
dne 13515
gen 13516
gen 13517
mp 1725 13456 13518
intro 13519
mp 1690 2941 11718
mp 532 2941 11711
spec 1693 5 2941
mp 1678 2941 11067
intro 13524
dne 13525
mp 1676 13523 13526
intro 13527
mp 1695 13522 13528
intro 13529
intro 13530
mp 1699 13521 13531
intro 13532
intro 13533
gen 13534
gen 13535
gen 13536
gen 13537
mp 1707 13520 13538
intro 13539
spec 451 1 2941
mp 361 13541 2941
imp 10838 89
all 13543
imp 13544 89
imp 10851 89
all 13546
imp 13547 89
subst 1652 5 208 2941 3304
= 7 183
imp 13550 89
all 13551
imp 13552 89
+ 11423 5
= 13554 142
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13553 13559
imp 13560 89
imp 13561 89
all 13562
spec 429 1 2941
spec 428 17 13564
+ 11435 1
= 13566 285
imp 13567 89
imp 10477 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
= 7 667
imp 13577 89
all 13578
imp 13579 89
+ 672 1
= 13581 621
imp 13582 89
imp 13580 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
spec 13589 1 2941
imp 690 13556
imp 13593 89
spec 13571 5 2941
mp 690 2941 2941
mp 13555 13596 2941
intro 13597
mp 13594 13595 13598
intro 13599
mp 13573 13592 13600
intro 13601
mp 13591 2941 13602
intro 13603
gen 13604
mp 13557 2941 13605
intro 13606
dne 13607
intro 13608
mp 13558 2941 2941
intro 13610
intro 13611
mp 13560 2941 13612
intro 13613
dne 13614
mp 13558 13609 13615
intro 13616
mp 13553 2941 2941
intro 13618
intro 13619
mp 13560 2941 13620
intro 13621
dne 13622
mp 13553 13617 13623
intro 13624
mp 13561 13625 2941
mp 13576 2941 13626
intro 13627
gen 13628
mp 13563 13565 13629
intro 13630
dne 13631
subst 13548 208 5 13549 13632
mp 13545 2941 13633
intro 13634
gen 13635
mp 211 13542 13636
intro 13637
dne 13638
intro 13639
gen 13640
gen 13641
mp 1688 13540 13642
intro 13643
mp 102 2941 10259
spec 92 1 2941
mp 92 2941 13646
gen 7126
mp 1667 13647 13648
intro 13649
mp 1670 13645 13650
intro 13651
gen 13652
mp 1674 13644 13653
intro 13654
spec 228 0 4522
mp 1662 13656 2941
mp 112 13657 2978
intro 13658
gen 13659
mp 1664 13655 13660
intro 13661
imp 2204 2166
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 2180
imp 13668 89
imp 13669 89
imp 2329 13670
imp 13671 89
imp 13672 89
imp 2189 13673
imp 13674 89
imp 5087 2331
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 2339
imp 13681 89
imp 13682 89
imp 5073 13683
imp 13684 89
imp 13685 89
imp 5072 13686
imp 13687 89
= 17 142
imp 13688 13689
imp 13675 13690
imp 5281 7034
imp 8334 13692
all 13693
all 13694
spec 5331 5 5360
spec 13695 1 13696
spec 7064 127 13697
spec 13691 17 13698
mp 1639 13699 2941
mp 1600 13700 2941
mp 10893 2941 13701
intro 13702
gen 13703
mp 1650 2941 13704
intro 13705
dne 13706
intro 13707
gen 13708
intro 13709
gen 13710
gen 13711
gen 13712
gen 13713
mp 1659 13662 13714
intro 13715
imp 1537 89
= 8 285
imp 13718 89
all 13719
imp 13720 89
imp 13721 4883
imp 5628 13722
spec 229 127 2941
spec 13723 5 13724
imp 1571 2008
all 13726
imp 13727 1393
imp 1393 13727
imp 13729 89
imp 13728 13730
imp 1616 1617
all 13732
imp 2204 2330
all 13734
imp 5087 3244
all 13736
imp 13737 5429
imp 5429 13737
imp 13739 89
imp 13738 13740
imp 13741 89
imp 2214 13742
imp 13735 13743
imp 2126 13744
imp 2113 13745
imp 2517 2437
all 13747
imp 5163 2117
all 13749
imp 13750 5460
imp 5460 13750
imp 13752 89
imp 13751 13753
imp 13754 89
imp 2454 13755
imp 13748 13756
imp 2448 13757
imp 2447 13758
all 13759
imp 5242 606
all 13761
imp 13762 5492
imp 5492 13762
imp 13764 89
imp 13763 13765
imp 13766 89
imp 3717 13767
imp 5505 13768
imp 1005 13769
imp 3710 13770
all 13771
all 13772
imp 3941 994
all 13774
imp 3860 606
all 13776
imp 13777 1393
imp 1393 13777
imp 13779 89
imp 13778 13780
imp 13781 89
imp 3878 13782
imp 13775 13783
imp 1005 13784
imp 3871 13785
all 13786
all 13787
all 13788
spec 1406 285 2941
spec 13789 127 13790
spec 13773 142 13791
spec 13760 5 13792
spec 13746 1 13793
= 2127 5
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13799 11170
spec 351 285 2941
spec 13800 51 13801
mp 13717 13802 2941
mp 1582 13794 13803
mp 1583 13804 2941
imp 2347 13735
imp 5201 13748
all 13807
imp 6246 5505
all 13809
all 13810
spec 1479 285 2941
spec 13811 142 13812
spec 13808 5 13813
spec 13806 1 13814
mp 1639 13815 2941
mp 13733 13805 13816
imp 2347 2338
imp 5201 2456
all 13819
imp 6246 6237
all 13821
all 13822
spec 1484 285 2941
spec 13823 142 13824
spec 13820 5 13825
spec 13818 1 13826
mp 1639 13827 2941
mp 1582 13828 13803
mp 1583 13829 2941
mp 1628 13817 13830
mp 13728 2941 2941
intro 13832
intro 13833
mp 13731 13831 13834
intro 13835
dne 13836
imp 13688 13737
imp 2517 2117
all 13839
imp 5201 13840
all 13841
imp 3781 606
all 13843
imp 6246 13844
all 13845
all 13846
spec 1491 285 2941
spec 13847 142 13848
spec 13842 127 13849
spec 13838 17 13850
mp 1600 13851 2941
mp 13727 13837 13852
mp 1393 13725 13853
imp 1616 2008
all 13855
imp 13856 10378
imp 10378 13856
imp 13858 89
imp 13857 13859
imp 1571 1572
all 13861
imp 5087 2330
all 13863
imp 2204 3244
all 13865
imp 13866 11391
imp 11391 13866
imp 13868 89
imp 13867 13869
imp 13870 89
imp 2214 13871
imp 13864 13872
imp 2126 13873
imp 2113 13874
imp 2436 2117
all 13876
imp 13877 1393
imp 1393 13877
imp 13879 89
imp 13878 13880
imp 13881 89
imp 2454 13882
imp 13748 13883
imp 2448 13884
imp 2447 13885
all 13886
imp 7675 606
all 13888
imp 13889 13088
imp 13088 13889
imp 13891 89
imp 13890 13892
imp 13893 89
imp 3717 13894
imp 5505 13895
imp 1005 13896
imp 3710 13897
all 13898
all 13899
spec 13789 5 13790
spec 13900 142 13901
spec 13887 127 13902
spec 13875 17 13903
mp 1582 13904 13803
mp 1583 13905 2941
imp 13688 13864
spec 13808 127 13813
spec 13907 17 13908
mp 1600 13909 2941
mp 13862 13906 13910
imp 13688 2338
spec 13820 127 13825
spec 13912 17 13913
mp 1600 13914 2941
mp 1582 13915 13803
mp 1583 13916 2941
mp 1589 13911 13917
mp 13857 2941 2941
intro 13919
intro 13920
mp 13860 13918 13921
intro 13922
dne 13923
imp 2347 13866
spec 13842 5 13849
spec 13925 1 13926
mp 1639 13927 2941
mp 13856 13924 13928
mp 10378 13854 13929
mp 1640 2941 13930
intro 13931
imp 1616 1501
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 1511 1628
imp 1582 13938
imp 13939 89
imp 13937 13940
imp 13941 89
imp 13942 89
imp 1499 13943
imp 13944 89
imp 13945 89
imp 1601 13946
imp 13947 89
imp 1498 942
imp 2204 1501
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 1511 2214
imp 2113 13955
imp 13956 89
imp 13954 13957
imp 13958 89
imp 13959 89
imp 13949 13960
imp 13961 89
imp 13962 89
imp 2189 13963
imp 13964 89
imp 13965 942
imp 2517 1501
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 1511 2454
imp 2447 13972
imp 13973 89
imp 13971 13974
imp 13975 89
imp 13976 89
imp 1499 13977
imp 13978 89
imp 13979 89
imp 2503 13980
imp 13981 89
imp 13982 940
all 13983
spec 1526 285 2941
spec 13984 5 13985
spec 13966 1 13986
imp 206 942
= 1443 5
imp 13989 89
imp 2204 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 207 2177
imp 2113 13996
imp 13997 89
imp 13995 13998
imp 13999 89
imp 14000 89
imp 13988 14001
imp 14002 89
imp 14003 89
imp 2189 14004
imp 14005 89
subst 14006 142 0 2941 2941
mp 13948 13987 14007
subst 1652 5 0 14008 3304
imp 1498 1414
imp 10252 89
imp 1571 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 1511 1589
imp 1582 14017
imp 14018 89
imp 14016 14019
imp 14020 89
imp 14021 89
imp 14010 14022
imp 14023 89
imp 14024 89
imp 1538 14025
imp 14026 89
imp 1498 1539
imp 5087 1501
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
imp 14033 13957
imp 14034 89
imp 14035 89
imp 14028 14036
imp 14037 89
imp 14038 89
imp 5072 14039
imp 14040 89
imp 14041 1539
spec 13984 127 13985
spec 14042 17 14043
imp 206 1539
= 5164 5
imp 14046 89
imp 5087 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
= 2172 142
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
imp 207 14057
imp 2113 14058
imp 14059 89
imp 14052 14060
imp 14061 89
imp 14062 89
imp 14045 14063
imp 14064 89
imp 14065 89
imp 5072 14066
imp 14067 89
subst 14068 142 0 2941 2941
mp 14027 14044 14069
subst 4883 0 5 14009 14070
mp 1640 2941 14071
intro 14072
mp 1583 13932 14073
intro 14074
dne 14075
mp 1640 2941 14076
intro 14077
imp 2347 2189
imp 5201 2503
all 14080
imp 6246 3767
all 14082
all 14083
spec 1531 285 2941
spec 14084 142 14085
spec 14081 5 14086
spec 14079 1 14087
mp 1639 14088 2941
mp 1537 14089 2941
subst 1652 5 0 14090 3304
imp 13688 5072
spec 14081 127 14086
spec 14092 17 14093
mp 1600 14094 2941
mp 1537 14095 2941
subst 4883 0 5 14091 14096
mp 1640 2941 14097
intro 14098
mp 13717 14078 14099
intro 14100
dne 14101
intro 14102
intro 14103
gen 14104
gen 14105
gen 14106
gen 14107
gen 14108
gen 14109
mp 1648 13716 14110
intro 14111
mp 939 2941 2941
intro 14113
mp 1013 2941 2941
intro 14115
intro 14116
mp 1015 2941 14117
intro 14118
dne 14119
mp 1013 14114 14120
intro 14121
mp 1000 2941 2941
intro 14123
intro 14124
mp 1015 2941 14125
intro 14126
dne 14127
mp 1000 14122 14128
intro 14129
mp 1016 2941 2941
intro 14131
intro 14132
mp 1018 2941 14133
intro 14134
dne 14135
mp 1016 14130 14136
intro 14137
mp 943 2941 2941
intro 14139
intro 14140
mp 1018 2941 14141
intro 14142
dne 14143
mp 943 14138 14144
intro 14145
mp 1019 2941 2941
intro 14147
intro 14148
mp 1021 2941 14149
intro 14150
dne 14151
mp 1019 14146 14152
intro 14153
mp 941 2941 2941
intro 14155
intro 14156
mp 1021 2941 14157
intro 14158
dne 14159
mp 941 14154 14160
intro 14161
mp 1022 14162 2941
intro 14163
intro 14164
gen 14165
gen 14166
gen 14167
gen 14168
mp 1532 14112 14169
intro 14170
mp 1498 2941 2981
intro 14172
mp 1514 2941 2941
intro 14174
intro 14175
mp 1516 2941 14176
intro 14177
dne 14178
mp 1514 14173 14179
intro 14180
mp 1506 2941 2941
intro 14182
intro 14183
mp 1516 2941 14184
intro 14185
dne 14186
mp 1506 14181 14187
intro 14188
mp 1517 2941 2941
intro 14190
intro 14191
mp 1519 2941 14192
intro 14193
dne 14194
mp 1517 14189 14195
intro 14196
mp 1499 2941 2941
intro 14198
intro 14199
mp 1519 2941 14200
intro 14201
dne 14202
mp 1499 14197 14203
intro 14204
mp 1520 2941 2941
intro 14206
intro 14207
mp 1522 2941 14208
intro 14209
dne 14210
mp 1520 14205 14211
intro 14212
mp 1497 2941 2941
intro 14214
intro 14215
mp 1522 2941 14216
intro 14217
dne 14218
mp 1497 14213 14219
intro 14220
mp 1523 14221 2941
intro 14222
gen 14223
gen 14224
gen 14225
mp 1527 14171 14226
intro 14227
spec 604 5 2941
imp 1442 1444
imp 1600 14230
imp 5087 2166
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 2180
imp 14237 89
imp 14238 89
imp 5073 14239
imp 14240 89
imp 14241 89
imp 5072 14242
imp 14243 89
imp 1571 1617
imp 14244 14245
all 14246
imp 2483 8300
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 8313
imp 14253 89
imp 14254 89
imp 3163 14255
imp 14256 89
imp 14257 89
imp 2469 14258
imp 14259 89
imp 2365 2330
imp 14260 14261
all 14262
all 14263
imp 3747 1445
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
= 3712 17
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 1451 14274
imp 3710 14275
imp 14276 89
imp 14269 14277
imp 14278 89
imp 14279 89
imp 1415 14280
imp 14281 89
imp 14282 89
imp 3732 14283
imp 14284 89
imp 14285 5471
all 14286
all 14287
all 14288
spec 1473 142 2941
spec 14289 127 14290
spec 14264 17 14291
spec 14247 5 14292
spec 14231 1 14293
mp 1467 14294 2941
mp 993 14295 2941
mp 994 14229 14296
intro 14297
intro 14298
gen 14299
intro 14300
gen 14301
gen 14302
gen 14303
gen 14304
mp 1492 14228 14305
intro 14306
mp 1004 2941 2941
mp 1005 14308 2941
intro 14309
mp 1013 14310 14120
intro 14311
mp 1000 14312 14128
intro 14313
mp 1016 14314 14136
intro 14315
mp 943 14316 14144
intro 14317
mp 1019 14318 14152
intro 14319
mp 941 14320 14160
intro 14321
mp 1022 14322 2941
intro 14323
intro 14324
intro 14325
gen 14326
gen 14327
gen 14328
gen 14329
mp 1485 14307 14330
intro 14331
intro 14296
gen 14333
intro 14334
gen 14335
gen 14336
gen 14337
gen 14338
mp 1480 14332 14339
intro 14340
= 9310 142
imp 1418 1280
imp 14343 89
imp 14344 89
imp 265 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
= 323 1362
imp 14354 89
all 14355
imp 14356 89
+ 1367 142
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14357 14363
imp 14364 89
imp 14365 89
imp 1560 14366
imp 14367 89
imp 14368 89
imp 265 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 1571 119
imp 14377 14378
imp 5076 9175
imp 14380 89
imp 14381 89
imp 265 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 5087 119
imp 14390 14391
all 14392
imp 2506 1179
imp 14394 89
imp 14395 89
imp 265 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 2517 119
imp 14404 14405
all 14406
all 14407
spec 1195 285 2941
spec 14408 127 14409
spec 14393 1 14410
spec 14379 5 14411
mp 1442 14412 2941
mp 14353 14413 2941
subst 1572 1 5 14414 2941
intro 14415
mp 1444 2941 2941
intro 14417
intro 14418
mp 1446 2941 14419
intro 14420
dne 14421
mp 1444 14416 14422
intro 14423
mp 1442 2941 2941
intro 14425
intro 14426
mp 1446 2941 14427
intro 14428
dne 14429
mp 1442 14424 14430
intro 14431
mp 1447 14432 2941
mp 14342 2941 14433
intro 14434
gen 14435
mp 1449 2941 14436
intro 14437
dne 14438
intro 14439
mp 1458 2941 2941
intro 14441
intro 14442
mp 1460 2941 14443
intro 14444
dne 14445
mp 1458 14440 14446
intro 14447
mp 1450 2941 2941
intro 14449
intro 14450
mp 1460 2941 14451
intro 14452
dne 14453
mp 1450 14448 14454
intro 14455
mp 1461 2941 2941
intro 14457
intro 14458
mp 1463 2941 14459
intro 14460
dne 14461
mp 1461 14456 14462
intro 14463
mp 1415 2941 2941
intro 14465
intro 14466
mp 1463 2941 14467
intro 14468
dne 14469
mp 1415 14464 14470
intro 14471
mp 1464 2941 2941
intro 14473
intro 14474
mp 1466 2941 14475
intro 14476
dne 14477
mp 1464 14472 14478
intro 14479
mp 1413 2941 2941
intro 14481
intro 14482
mp 1466 2941 14483
intro 14484
dne 14485
mp 1413 14480 14486
intro 14487
mp 1467 14488 2941
intro 14489
intro 14490
gen 14491
gen 14492
gen 14493
gen 14494
gen 14495
mp 1474 14341 14496
intro 14497
imp 1344 89
all 14499
imp 787 1557
all 14501
all 14502
imp 14503 881
imp 14504 89
imp 14505 89
imp 265 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
spec 1039 142 2941
spec 14517 5 14518
imp 3472 89
all 14520
imp 787 2150
all 14522
all 14523
imp 14524 881
imp 14525 89
imp 14526 89
imp 265 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
spec 1039 285 2941
spec 14538 142 14539
= 12364 285
imp 14541 89
all 14542
imp 14543 89
= 12364 2028
imp 14545 89
all 14546
imp 14547 89
* 12529 1
= 14549 163
imp 14550 89
all 14551
imp 14552 89
imp 14553 2453
imp 1005 14554
* 161 1
= 14556 1806
imp 14557 89
all 14558
imp 14559 89
imp 14560 1044
imp 1451 14561
all 14562
spec 1308 5 2941
spec 14563 621 14564
spec 14555 17 14565
subst 10251 9310 142 2941 10257
subst 6228 9310 0 10255 14567
mp 1539 2941 14568
intro 14569
mp 1031 14566 14570
= 14549 5
imp 14572 89
all 14573
imp 14574 89
subst 14575 142 9310 14567 2941
mp 14548 14571 14576
mp 5098 2941 14577
intro 14578
= 12364 5
imp 14580 89
all 14581
imp 14582 89
= 14549 17
imp 14584 89
all 14585
imp 14586 89
imp 1044 14575
imp 14587 14588
* 12711 1
= 14590 17
imp 14591 89
all 14592
imp 14593 89
= 14590 5
imp 14595 89
all 14596
imp 14597 89
imp 1044 14598
imp 14594 14599
all 14600
spec 1052 1054 2941
spec 14601 1 14602
spec 14589 142 14603
= 184 3445
imp 14605 89
all 14606
imp 14607 89
imp 14608 1557
all 14609
all 14610
s 12711
+ 14612 1
s 893
* 14614 5
s 14615
= 14613 14616
imp 14617 89
all 14618
imp 14619 89
* 1 14616
+ 14621 12711
= 17 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14620 14627
imp 14628 89
imp 14629 89
imp 14611 14630
imp 14631 89
imp 14632 89
imp 265 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
= 323 621
imp 14642 89
all 14643
imp 14644 89
= 11430 628
imp 14646 89
all 14647
imp 14648 89
= 184 5136
imp 14650 89
all 14651
imp 14652 89
imp 14653 2150
all 14654
all 14655
* 285 1314
s 14657
+ 14658 1
s 1360
* 14660 5
s 14661
= 14659 14662
imp 14663 89
all 14664
imp 14665 89
* 1 14662
+ 14667 14657
= 17 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14666 14673
imp 14674 89
imp 14675 89
imp 14656 14676
imp 14677 89
imp 14678 89
imp 265 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 5454 14575
imp 14687 14688
imp 14649 14689
= 4819 794
imp 14691 89
all 14692
imp 14693 89
= 184 5215
imp 14695 89
all 14696
imp 14697 89
imp 14698 2422
all 14699
all 14700
s 3445
* 14702 5
s 14703
= 323 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 142
= 17 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
imp 14717 89
imp 14701 14718
imp 14719 89
imp 14720 89
imp 265 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 5486 1044
imp 14729 14730
imp 14694 14731
all 14732
= 4847 127
imp 14734 89
all 14735
imp 14736 89
= 184 6381
imp 14738 89
all 14739
imp 14740 89
imp 14741 3685
all 14742
all 14743
s 5136
* 14745 5
s 14746
= 323 14747
imp 14748 89
all 14749
imp 14750 89
* 1 14747
+ 14752 142
= 17 14753
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14751 14758
imp 14759 89
imp 14760 89
imp 14744 14761
imp 14762 89
imp 14763 89
imp 265 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 3781 1044
imp 14772 14773
imp 14737 14774
all 14775
all 14776
imp 3896 1280
imp 14778 89
imp 14779 89
imp 265 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 3941 1044
imp 14788 14789
imp 147 14790
all 14791
all 14792
all 14793
spec 1298 621 2941
spec 14794 412 14795
spec 14777 285 14796
spec 14733 1054 14797
spec 14690 1 14798
= 1533 142
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
spec 13800 127 13801
mp 14804 14805 2941
mp 14645 14799 14806
imp 3402 1280
imp 14808 89
imp 14809 89
imp 265 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
* 127 1314
s 14819
+ 14820 1
= 14821 14662
imp 14822 89
all 14823
imp 14824 89
+ 14667 14819
= 17 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
imp 14833 89
imp 14656 14834
imp 14835 89
imp 14836 89
imp 265 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 2164 14845
imp 787 2422
all 14847
all 14848
imp 14849 881
imp 14850 89
imp 14851 89
imp 265 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 897 2422
all 14861
all 14862
* 127 1541
s 14864
+ 14865 1
= 14866 906
imp 14867 89
all 14868
imp 14869 89
+ 911 14864
= 17 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14870 14876
imp 14877 89
imp 14878 89
imp 14863 14879
imp 14880 89
imp 14881 89
imp 265 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14860 14890
all 14891
spec 934 621 2941
spec 14892 127 14893
spec 14846 5 14894
mp 14818 14895 2941
mp 14641 14807 14896
mp 3472 14897 2941
mp 14583 14604 14898
spec 5455 1 2941
mp 3472 14900 2941
mp 481 14899 14901
mp 14544 14579 14902
intro 14903
imp 2164 1572
spec 14905 5 2941
mp 14818 14906 2941
mp 14342 14904 14907
mp 89 2941 14908
intro 14909
gen 14910
mp 14521 14540 14911
intro 14912
dne 14913
mp 89 2941 14914
intro 14915
gen 14916
mp 14500 14519 14917
intro 14918
dne 14919
intro 14920
dne 14921
intro 14922
mp 1394 2941 14923
imp 3413 89
all 14925
spec 14538 17 14539
imp 1044 1010
imp 13014 14928
all 14929
spec 1052 5 2941
spec 14930 1 14931
spec 1050 142 14932
imp 3444 9175
imp 14934 89
imp 14935 89
imp 265 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
= 2127 285
imp 14945 89
all 14946
imp 14947 89
= 11430 5138
imp 14949 89
all 14950
imp 14951 89
+ 5143 285
= 17 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 14952 14958
imp 14959 89
imp 14960 89
imp 5443 14961
imp 14962 89
imp 14963 89
imp 265 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 2164 1048
imp 14972 14973
imp 14948 14974
= 2398 621
imp 14976 89
all 14977
imp 14978 89
= 323 5217
imp 14980 89
all 14981
imp 14982 89
+ 5222 142
= 17 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
imp 14991 89
imp 5475 14992
imp 14993 89
imp 14994 89
imp 265 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 9162 3461
imp 15004 89
imp 15005 89
imp 265 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 1044
imp 15003 15015
imp 14979 15016
all 15017
= 3661 127
imp 15019 89
all 15020
imp 15021 89
= 323 6383
imp 15023 89
all 15024
imp 15025 89
+ 6388 142
= 17 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15026 15032
imp 15033 89
imp 15034 89
imp 6380 15035
imp 15036 89
imp 15037 89
imp 265 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 14773
imp 15022 15047
all 15048
all 15049
spec 14794 285 14795
spec 15050 127 15051
spec 15018 5 15052
spec 14975 1 15053
mp 14803 15054 2941
mp 14944 15055 2941
mp 3413 15056 2941
mp 1044 14933 15057
spec 479 17 2941
spec 14905 1 2941
mp 3413 15060 2941
mp 1444 15059 15061
intro 15062
mp 481 15058 15063
mp 11831 2941 15064
intro 15065
gen 15066
mp 14926 14927 15067
intro 15068
dne 15069
intro 15070
gen 15071
intro 15072
mp 1395 14924 15073
intro 15074
intro 15075
intro 15076
intro 15077
intro 15078
gen 15079
gen 15080
gen 15081
gen 15082
gen 15083
mp 1407 14498 15084
intro 15085
spec 372 1 2941
= 142 208
imp 15088 89
all 15089
spec 213 127 2941
mp 1451 15091 2941
= 163 17
* 163 208
= 15094 235
* 161 208
* 127 208
= 15096 15097
= 161 127
imp 15098 15099
* 1219 208
= 15101 236
= 1219 5
imp 15102 15103
all 15104
spec 244 163 2941
spec 15105 17 15106
spec 15100 1 15107
= 14556 370
* 161 285
= 15110 1
* 2229 17
= 15112 1
= 1347 4281
spec 66 142 2941
spec 15114 17 15115
subst 15113 161 2023 15116 2941
= 1 15112
* 4246 17
= 15119 1
* 142 2018
= 15121 1
* 9285 142
spec 9386 142 9387
= 15110 4281
spec 9346 5 9347
refl 10308
law 15127
subst 15125 163 9285 15126 15128
= 1 15110
* 142 70
= 14556 15131
spec 9373 5 9374
spec 15132 142 15133
subst 15130 10308 10299 15134 15128
subst 15122 10308 15123 15129 15135
subst 15122 15123 9306 15124 15136
* 142 10150
= 15138 1006
spec 15114 5 15115
refl 10322
law 15141
subst 15139 1806 9353 15140 15142
* 4246 1
* 142 1347
= 15144 15145
spec 9373 142 9374
spec 15146 5 15147
subst 15120 10322 10299 15143 15148
subst 15120 10299 9306 15137 15149
= 15112 1443
spec 15114 127 15115
refl 10282
law 15153
subst 15151 1900 4983 15152 15154
subst 15113 10296 9306 15150 15155
subst 15118 10282 9306 15156 15154
subst 15111 15123 9306 15124 15129
subst 15111 9306 10282 15157 15158
subst 15111 10282 2023 15117 15159
subst 15109 142 208 2941 15160
mp 15095 15108 15161
mp 15093 2941 15162
intro 15163
gen 15164
mp 15090 15092 15165
intro 15166
dne 15167
mp 1041 15087 15168
intro 15169
mp 374 2941 15170
intro 15171
gen 15172
mp 1303 2941 15173
intro 15174
dne 15175
intro 15176
intro 15177
gen 15178
gen 15179
gen 15180
mp 1309 15086 15181
intro 15182
spec 14538 1 14539
= 11430 1362
imp 15185 89
all 15186
imp 15187 89
+ 1367 285
= 17 15189
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 15188 15194
imp 15195 89
imp 15196 89
imp 1560 15197
imp 15198 89
imp 15199 89
imp 265 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
= 9128 1362
imp 15209 89
all 15210
imp 15211 89
+ 1367 9126
= 17 15213
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 15212 15218
imp 15219 89
imp 15220 89
imp 1560 15221
imp 15222 89
imp 15223 89
imp 265 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
* 628 142
s 15233
+ 15234 1
= 15235 3447
imp 15236 89
all 15237
imp 15238 89
+ 3452 15233
= 17 15240
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
imp 15239 15245
imp 15246 89
imp 15247 89
imp 5076 15248
imp 15249 89
imp 15250 89
imp 265 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 5087 12968
imp 15259 15260
= 323 5138
imp 15262 89
all 15263
imp 15264 89
+ 5143 142
= 17 15266
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 15265 15271
imp 15272 89
imp 15273 89
imp 5135 15274
imp 15275 89
imp 15276 89
imp 265 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 5163 119
imp 15285 15286
all 15287
imp 3770 1179
imp 15289 89
imp 15290 89
imp 265 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 3781 119
imp 15299 15300
all 15301
all 15302
spec 1195 621 2941
spec 15303 142 15304
spec 15288 370 15305
spec 15261 17 15306
imp 620 2150
all 15308
all 15309
s 11435
= 15235 15311
imp 15312 89
all 15313
imp 15314 89
* 1 15311
+ 15316 15233
= 17 15317
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 15315 15322
imp 15323 89
imp 15324 89
imp 15310 15325
imp 15326 89
imp 15327 89
imp 265 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
+ 1541 628
= 184 15337
imp 15338 89
all 15339
imp 15340 89
imp 15341 2150
all 15342
all 15343
s 12166
+ 15345 1
+ 827 285
s 15347
* 15348 5
s 15349
= 15346 15350
imp 15351 89
all 15352
imp 15353 89
* 1 15350
+ 15355 12166
= 17 15356
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 15354 15361
imp 15362 89
imp 15363 89
imp 15344 15364
imp 15365 89
imp 15366 89
imp 265 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 2365 15375
imp 9122 2422
all 15377
all 15378
s 11210
+ 15380 1
= 15381 9132
imp 15382 89
all 15383
imp 15384 89
+ 9137 11210
= 17 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 15385 15391
imp 15392 89
imp 15393 89
imp 15379 15394
imp 15395 89
imp 15396 89
imp 265 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 14860 15405
all 15406
= 4819 3447
imp 15408 89
all 15409
imp 15410 89
+ 3452 621
= 17 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15411 15417
imp 15418 89
imp 15419 89
imp 3444 15420
imp 15421 89
imp 15422 89
imp 265 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 787 3685
all 15432
all 15433
imp 15434 881
imp 15435 89
imp 15436 89
imp 265 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 9205 3685
all 15446
all 15447
imp 15448 9226
imp 15449 89
imp 15450 89
imp 265 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15445 15459
all 15460
all 15461
imp 5454 15462
imp 1215 3846
all 15464
all 15465
imp 15466 1239
imp 15467 89
imp 15468 89
imp 265 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 9117 15477
all 15478
all 15479
imp 14860 15480
all 15481
spec 1256 621 2941
spec 15482 285 15483
spec 15463 127 15484
mp 15431 15485 2941
spec 15407 5 15486
spec 15376 1 15487
mp 14514 15488 2941
subst 15336 584 142 2941 15489
mp 15232 15307 15490
mp 15208 15491 2941
= 370 370
= 1006 1806
imp 15494 89
spec 15495 1 2941
mp 15493 15496 10208
intro 15497
subst 1351 370 17 15492 15498
mp 1832 2941 15499
intro 15500
gen 15501
mp 14516 15184 15502
intro 15503
dne 15504
mp 374 2941 15505
intro 15506
gen 15507
mp 146 2941 15508
intro 15509
dne 15510
intro 15511
intro 15512
intro 15513
gen 15514
gen 15515
gen 15516
gen 15517
gen 15518
mp 1299 15183 15519
intro 15520
imp 897 963
all 15522
all 15523
imp 15524 1113
imp 15525 89
imp 15526 89
imp 265 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
+ 794 893
= 184 15536
imp 15537 89
all 15538
imp 15539 89
imp 15540 963
all 15541
all 15542
+ 621 322
s 15544
* 15545 5
s 15546
= 1221 15547
imp 15548 89
all 15549
imp 15550 89
* 1 15547
+ 15552 1219
= 17 15553
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 15551 15558
imp 15559 89
imp 15560 89
imp 15543 15561
imp 15562 89
imp 15563 89
imp 265 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15535 15572
all 15573
imp 1252 15574
all 15575
imp 7101 1085
imp 15577 89
imp 15578 89
imp 265 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
+ 628 0
= 184 15588
imp 15589 89
all 15590
imp 15591 89
imp 15592 1140
all 15593
all 15594
+ 285 0
s 15596
* 15597 5
s 15598
= 9048 15599
imp 15600 89
all 15601
imp 15602 89
* 1 15599
+ 15604 1900
= 17 15605
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15603 15610
imp 15611 89
imp 15612 89
imp 15595 15613
imp 15614 89
imp 15615 89
imp 265 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15587 15624
all 15625
ind 1252
+ 794 0
= 184 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 963
all 15633
all 15634
+ 621 0
s 15636
* 15637 5
s 15638
= 769 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 127
= 17 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
imp 15652 89
imp 15635 15653
imp 15654 89
imp 15655 89
imp 265 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
= 1 69
imp 6983 1097
spec 1099 127 2941
spec 15666 1 15667
mp 15587 15668 2941
subst 2612 1 51 15669 4773
spec 53 5 2941
subst 10416 51 1 15670 15671
refl 59
law 15673
subst 15665 59 5 15672 15674
imp 620 963
all 15676
all 15677
= 11430 15311
imp 15679 89
all 15680
imp 15681 89
+ 15316 285
= 17 15683
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 15682 15688
imp 15689 89
imp 15690 89
imp 15678 15691
imp 15692 89
imp 15693 89
imp 265 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
= 1 10882
add0 17
law 15704
refl 5858
law 15706
subst 15703 5858 17 15705 15707
subst 15702 17 5858 15708 2941
subst 15664 5 59 15675 15709
intro 15710
gen 15711
mp 15626 15627 15712
= 5 4281
imp 15714 89
imp 1344 15715
imp 15716 89
imp 15717 89
all 15718
= 184 1360
imp 15720 89
all 15721
imp 15722 89
imp 15723 1330
all 15724
all 15725
s 667
* 15727 5
s 15728
= 769 15729
imp 15730 89
all 15731
imp 15732 89
* 1 15729
+ 15734 127
= 17 15735
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
imp 15733 15740
imp 15741 89
imp 15742 89
imp 15726 15743
imp 15744 89
imp 15745 89
imp 265 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
= 5 4265
imp 15755 89
imp 3413 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15754 15761
imp 897 1557
all 15763
all 15764
imp 15765 1113
imp 15766 89
imp 15767 89
imp 265 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
= 5 12196
imp 15777 89
imp 2365 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 15776 15783
all 15784
spec 1165 142 2941
spec 15785 5 15786
spec 15762 1 15787
mp 15535 15788 2941
+ 827 1360
= 184 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 1330
all 15795
all 15796
* 621 142
s 15798
+ 15799 1
+ 628 667
s 15801
* 15802 5
s 15803
= 15800 15804
imp 15805 89
all 15806
imp 15807 89
* 1 15804
+ 15809 15798
= 17 15810
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
imp 15808 15815
imp 15816 89
imp 15817 89
imp 15797 15818
imp 15819 89
imp 15820 89
imp 265 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
+ 1314 3445
= 184 15830
imp 15831 89
all 15832
imp 15833 89
imp 15834 1557
all 15835
all 15836
s 15536
* 15838 5
s 15839
= 769 15840
imp 15841 89
all 15842
imp 15843 89
* 1 15840
+ 15845 127
= 17 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15844 15851
imp 15852 89
imp 15853 89
imp 15837 15854
imp 15855 89
imp 15856 89
imp 265 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
* 370 285
* 1806 621
= 15867 1
* 127 4281
* 142 1054
= 15870 1006
subst 1652 5 4281 2941 3304
refl 15869
law 15873
subst 15871 4281 5 15872 15874
* 1 901
= 1 15870
= 15870 1
* 1155 285
spec 9356 285 9357
= 15867 4265
refl 15866
law 15882
subst 15881 370 1155 9362 15883
= 1 15867
spec 9369 285 9375
subst 15885 15866 15869 15886 15883
subst 15878 15866 15879 15884 15887
subst 15878 15879 15876 15880 15888
subst 15877 15869 15876 15889 15874
subst 15868 15879 15876 15880 15884
subst 15868 15876 15869 15890 15891
subst 15868 15869 163 15875 15892
imp 620 1557
all 15894
all 15895
* 15233 827
s 15897
+ 15898 1
= 15899 15311
imp 15900 89
all 15901
imp 15902 89
+ 15316 15897
= 17 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 15903 15909
imp 15910 89
imp 15911 89
imp 15896 15912
imp 15913 89
imp 15914 89
imp 265 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
s 148
+ 142 183
+ 285 127
s 15926
= 15927 1
+ 51 12857
+ 285 412
= 1 15930
= 15930 1
+ 142 5761
+ 51 127
+ 285 15934
= 15935 1
+ 51 148
+ 51 15926
= 15938 328
spec 12304 17 12305
refl 15937
law 15941
subst 15939 148 12857 15940 15942
+ 285 328
+ 51 1408
= 15944 15945
spec 12549 51 12550
spec 15946 17 15947
subst 15936 15937 15929 15943 15948
= 15930 1408
= 412 1
spec 12593 51 12594
+ 127 51
= 1 15953
= 15953 1
s 10882
= 15956 208
refl 5859
law 15958
subst 15957 5858 17 15705 15959
addS 17 0
law 15961
subst 15955 5859 183 15960 15962
refl 5853
law 15964
subst 15954 5853 183 15963 15965
subst 15951 5853 5761 15952 15966
refl 15925
law 15968
subst 15950 183 5761 15967 15969
subst 15932 15933 15929 15949 15970
subst 15931 15925 15929 15971 15969
+ 12857 51
+ 127 285
+ 15974 51
= 15975 1
+ 51 142
+ 17 15977
+ 127 328
+ 51 128
= 15979 15980
+ 142 8
+ 5 143
= 15982 15983
all 15984
spec 34 17 2941
spec 15985 51 15986
spec 15981 142 15987
+ 142 51
+ 17 15989
+ 285 51
+ 127 15991
= 15992 128
spec 12304 51 12305
refl 15990
law 15995
subst 15993 15989 15977 15994 15996
+ 15974 1
+ 127 1408
= 15998 15999
= 13069 15982
all 16001
spec 23 17 2941
spec 16002 142 16003
spec 16000 51 16004
subst 15976 15990 15978 15997 16005
subst 15976 15978 15929 15988 16006
s 12857
= 1 15975
+ 12857 0
s 16010
+ 15974 0
s 16012
= 16013 208
add0 12857
law 16015
refl 16011
law 16017
subst 16014 16010 12857 16016 16018
addS 12857 0
law 16020
subst 15976 16011 16008 16019 16021
refl 15973
law 16023
subst 16009 15973 16008 16022 16024
= 15927 208
refl 15924
law 16027
subst 16026 148 12857 15940 16028
subst 15928 16008 15973 16025 16029
subst 15928 15973 15929 16007 16030
subst 15928 15929 15925 15972 16031
+ 827 628
= 184 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 1330
all 16038
all 16039
+ 628 285
s 16041
* 16042 5
s 16043
= 9128 16044
imp 16045 89
all 16046
imp 16047 89
* 1 16044
+ 16049 9126
= 17 16050
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
imp 16048 16055
imp 16056 89
imp 16057 89
imp 16040 16058
imp 16059 89
imp 16060 89
imp 265 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
+ 1314 794
= 184 16070
imp 16071 89
all 16072
imp 16073 89
imp 16074 1557
all 16075
all 16076
s 1211
* 16078 5
s 16079
= 769 16080
imp 16081 89
all 16082
imp 16083 89
* 1 16080
+ 16085 127
= 17 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 16084 16091
imp 16092 89
imp 16093 89
imp 16077 16094
imp 16095 89
imp 16096 89
imp 265 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
s 16070
= 184 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 1557
all 16111
all 16112
s 12673
+ 16114 1
s 16078
* 16116 5
s 16117
= 16115 16118
imp 16119 89
all 16120
imp 16121 89
* 1 16118
+ 16123 12673
= 17 16124
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
imp 16122 16129
imp 16130 89
imp 16131 89
imp 16113 16132
imp 16133 89
imp 16134 89
imp 265 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16105 16143
imp 897 2150
all 16145
all 16146
= 14821 906
imp 16148 89
all 16149
imp 16150 89
+ 911 14819
= 17 16152
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 16151 16157
imp 16158 89
imp 16159 89
imp 16147 16160
imp 16161 89
imp 16162 89
imp 265 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 14535 16171
all 16172
spec 934 285 2941
spec 16173 148 16174
spec 16144 370 16175
= 15346 16080
imp 16177 89
all 16178
imp 16179 89
+ 16085 12166
= 17 16181
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
imp 16180 16186
imp 16187 89
imp 16188 89
imp 16077 16189
imp 16190 89
imp 16191 89
imp 265 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 3413 16200
spec 16201 1 2941
mp 1344 16202 2941
mp 16069 16176 16203
subst 15923 15924 15925 16032 16204
subst 15865 15866 163 15893 16205
intro 16206
mp 15714 2941 2941
intro 16208
intro 16209
mp 15716 2941 16210
intro 16211
dne 16212
mp 15714 16207 16213
intro 16214
mp 1344 2941 2941
intro 16216
intro 16217
mp 15716 2941 16218
intro 16219
dne 16220
mp 1344 16215 16221
intro 16222
mp 15717 16223 2941
mp 15829 2941 16224
intro 16225
gen 16226
mp 15719 15789 16227
intro 16228
dne 16229
intro 16230
gen 16231
intro 16232
gen 16233
mp 15576 15713 16234
intro 16235
gen 16236
gen 16237
gen 16238
mp 1257 15521 16239
intro 16240
imp 15723 1140
all 16242
all 16243
= 323 15729
imp 16245 89
all 16246
imp 16247 89
+ 15734 142
= 17 16249
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 16248 16254
imp 16255 89
imp 16256 89
imp 16244 16257
imp 16258 89
imp 16259 89
imp 265 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16244 15743
imp 16269 89
imp 16270 89
imp 265 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 119
imp 16268 16280
all 16281
all 16282
imp 1194 16283
all 16284
imp 269 877
all 16286
all 16287
= 323 252
imp 16289 89
all 16290
imp 16291 89
+ 257 142
= 17 16293
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
imp 16292 16298
imp 16299 89
imp 16300 89
imp 16288 16301
imp 16302 89
imp 16303 89
imp 265 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16288 1085
imp 16313 89
imp 16314 89
imp 265 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 119
imp 16312 16324
all 16325
all 16326
ind 1194
imp 15587 1097
spec 1099 17 2941
spec 16329 1 16330
mp 16323 16331 2941
subst 2612 1 51 16332 4773
spec 16329 5 16330
mp 16312 16334 2941
subst 1915 51 1 16333 16335
intro 16336
intro 16337
gen 16338
gen 16339
mp 16327 16328 16340
= 17 5164
imp 16342 89
imp 5613 16343
imp 16344 89
imp 16345 89
all 16346
imp 14608 963
all 16348
all 16349
= 769 14616
imp 16351 89
all 16352
imp 16353 89
+ 14621 127
= 17 16355
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 16354 16360
imp 16361 89
imp 16362 89
imp 16350 16363
imp 16364 89
imp 16365 89
imp 265 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
imp 1387 15715
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16374 16379
imp 897 1330
all 16381
all 16382
imp 16383 1113
imp 16384 89
imp 16385 89
imp 265 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 1616 15756
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16394 16399
all 16400
spec 1165 127 2941
spec 16401 17 16402
spec 16380 5 16403
mp 16268 16404 2941
= 17 4281
imp 16406 89
imp 1387 16407
imp 16408 89
imp 16409 89
all 16410
= 323 14616
imp 16412 89
all 16413
imp 16414 89
+ 14621 142
= 17 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16415 16421
imp 16422 89
imp 16423 89
imp 16350 16424
imp 16425 89
imp 16426 89
imp 265 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 14653 1330
all 16436
all 16437
= 769 14662
imp 16439 89
all 16440
imp 16441 89
+ 14667 127
= 17 16443
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
imp 16442 16448
imp 16449 89
imp 16450 89
imp 16438 16451
imp 16452 89
imp 16453 89
imp 265 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 3472 15756
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
imp 16462 16467
spec 15785 127 15786
spec 16468 5 16469
mp 16435 16470 2941
= 12177 1
mp 16406 2941 2941
intro 16473
intro 16474
mp 16408 2941 16475
intro 16476
dne 16477
subst 1689 17 4281 16478 4549
= 12177 4265
imp 1359 14366
imp 16481 89
imp 16482 89
imp 265 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
= 11430 3447
imp 16492 89
all 16493
imp 16494 89
+ 3452 285
= 17 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16495 16501
imp 16502 89
imp 16503 89
imp 3444 16504
imp 16505 89
imp 16506 89
imp 265 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 3472 1915
imp 16515 16516
imp 5443 15274
imp 16518 89
imp 16519 89
imp 265 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 5454 119
imp 16528 16529
all 16530
spec 16531 5 2941
spec 16517 1 16532
= 127 286
imp 16534 89
imp 16491 16535
mp 16491 2941 2941
intro 16537
intro 16538
mp 16536 2941 16539
intro 16540
dne 16541
mp 16491 16533 16542
mp 1387 2941 2941
intro 16544
intro 16545
mp 16408 2941 16546
intro 16547
dne 16548
mp 1387 16543 16549
refl 286
law 16551
subst 16480 5 1 16550 16552
subst 16472 4281 17 16479 16553
mp 16534 2941 2941
intro 16555
intro 16556
mp 16536 2941 16557
intro 16558
dne 16559
subst 4883 286 17 16554 16560
mp 5052 2941 16561
intro 16562
gen 16563
mp 16411 16471 16564
intro 16565
dne 16566
mp 37 2941 16567
intro 16568
gen 16569
mp 16347 16405 16570
intro 16571
dne 16572
intro 16573
intro 16574
gen 16575
gen 16576
intro 16577
gen 16578
mp 16285 16341 16579
gen 16580
mp 1196 16241 16581
intro 16582
imp 16347 89
= 127 4281
imp 16585 89
imp 1387 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
* 667 17
s 16592
= 7 16593
imp 16594 89
all 16595
imp 16596 89
* 1 16593
+ 16598 5
= 127 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 16597 16604
imp 16605 89
imp 16606 89
all 16607
= 285 277
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
imp 275 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
all 16618
spec 449 5 2941
spec 16619 1 16620
spec 447 127 16621
= 142 4265
imp 16623 89
imp 3472 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
spec 16627 1 2941
= 142 258
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
imp 256 16635
imp 16636 89
= 621 277
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 275 16642
imp 16643 89
= 621 955
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
imp 954 16649
imp 16650 89
imp 16644 16651
imp 1261 16652
all 16653
all 16654
= 184 1266
imp 16656 89
all 16657
imp 16658 89
+ 1271 17
= 142 16660
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 16659 16665
imp 16666 89
imp 16667 89
imp 16655 16668
imp 16669 89
imp 16670 89
imp 16637 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
spec 1385 17 2941
s 3315
= 250 16678
imp 16679 89
all 16680
imp 16681 89
* 1 16678
+ 16683 51
= 127 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16682 16689
imp 16690 89
* 289 142
s 16692
= 1127 16693
imp 16694 89
all 16695
imp 16696 89
* 1 16693
+ 16698 1125
= 285 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16697 16704
imp 16705 89
imp 851 16706
imp 947 16707
all 16708
all 16709
imp 16710 16607
imp 16711 89
imp 16712 89
imp 16691 16713
imp 16714 89
spec 16674 5 2941
mp 16691 2941 2941
= 769 3445
imp 16718 89
all 16719
imp 16720 89
= 7 493
imp 16722 89
all 16723
imp 16724 89
* 1 493
+ 16726 5
= 621 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 16725 16732
imp 16733 89
s 412
* 16735 285
s 16736
= 950 16737
imp 16738 89
all 16739
imp 16740 89
* 1 16737
+ 16742 948
= 621 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16741 16748
imp 16749 89
imp 16734 16750
imp 16721 16751
* 289 621
s 16753
= 1317 16754
imp 16755 89
all 16756
imp 16757 89
* 1 16754
+ 16759 1315
= 628 16760
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 16758 16765
imp 16766 89
imp 637 16767
imp 14653 16768
all 16769
spec 16770 5 2941
spec 16752 1 16771
= 2127 1360
imp 16773 89
all 16774
imp 16775 89
= 2398 5
imp 16777 89
all 16778
imp 16779 89
imp 16780 6014
imp 11185 16781
= 323 17
imp 16783 89
all 16784
imp 16785 89
imp 123 11347
imp 16786 16787
all 16788
spec 140 6 2941
spec 16789 621 16790
spec 16782 893 16791
mp 947 16792 2941
spec 117 621 2941
mp 16776 16793 16794
mp 15723 16772 16795
mp 851 16796 2941
intro 16797
intro 16798
gen 16799
gen 16800
mp 16710 2941 16801
mp 16606 16802 2941
intro 16803
mp 16712 16717 16804
intro 16805
mp 16715 16716 16806
intro 16807
mp 16676 16677 16808
intro 16809
mp 1387 2941 16810
* 15727 17
s 16812
= 1056 16813
imp 16814 89
all 16815
imp 16816 89
* 1 16813
+ 16818 1054
= 127 16819
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 16817 16824
imp 16825 89
= 323 16813
imp 16827 89
all 16828
imp 16829 89
+ 16818 142
= 127 16831
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 16830 16836
imp 16837 89
* 14614 127
s 16839
= 11430 16840
imp 16841 89
all 16842
imp 16843 89
* 1 16840
+ 16845 285
= 142 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16844 16851
imp 16852 89
= 7 16840
imp 16854 89
all 16855
imp 16856 89
+ 16845 5
= 142 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16857 16863
imp 16864 89
imp 16865 4883
imp 16853 16866
* 14660 142
s 16868
= 184 16869
imp 16870 89
all 16871
imp 16872 89
* 1 16869
+ 16874 17
= 285 16875
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
imp 16873 16880
imp 16881 89
= 7 16869
imp 16883 89
all 16884
imp 16885 89
+ 16874 5
= 285 16887
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
imp 16886 16892
imp 16893 89
imp 16894 119
imp 16882 16895
all 16896
= 184 493
imp 16898 89
all 16899
imp 16900 89
+ 16726 17
= 621 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 16901 16907
imp 16908 89
imp 16734 119
imp 16909 16910
all 16911
all 16912
= 628 571
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 569 16918
imp 16919 89
= 628 721
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 720 16925
imp 16926 89
imp 16927 119
imp 16920 16928
all 16929
all 16930
all 16931
spec 734 17 2941
spec 16932 5 16933
spec 16913 322 16934
spec 16897 127 16935
spec 16867 4281 16936
mp 16838 16937 2941
= 11430 667
imp 16939 89
all 16940
imp 16941 89
= 4819 893
imp 16943 89
all 16944
imp 16945 89
* 893 127
s 16947
= 7 16948
imp 16949 89
all 16950
imp 16951 89
* 1 16948
+ 16953 5
= 142 16954
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
imp 16952 16959
imp 16960 89
= 864 16840
imp 16962 89
all 16963
imp 16964 89
+ 16845 862
= 142 16966
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
imp 16965 16971
imp 16972 89
imp 16961 16973
imp 16946 16974
imp 15723 16707
all 16976
spec 16977 142 2941
spec 16975 1 16978
spec 107 322 2941
mp 16942 16979 16980
mp 16606 16981 2941
mp 16826 16938 16982
mp 16585 16811 16983
intro 16984
mp 16588 16630 16985
intro 16986
mp 16629 2941 16987
intro 16988
gen 16989
mp 16608 16622 16990
intro 16991
dne 16992
intro 16993
mp 1112 2941 2941
intro 16995
intro 16996
mp 1114 2941 16997
intro 16998
dne 16999
mp 1112 16994 17000
intro 17001
mp 900 2941 2941
intro 17003
intro 17004
mp 1114 2941 17005
intro 17006
dne 17007
mp 900 17002 17008
intro 17009
mp 1115 2941 2941
intro 17011
intro 17012
mp 1117 2941 17013
intro 17014
dne 17015
mp 1115 17010 17016
intro 17017
mp 265 2941 2941
intro 17019
intro 17020
mp 1117 2941 17021
intro 17022
dne 17023
mp 265 17018 17024
intro 17025
mp 1118 17026 2941
mp 16591 2941 17027
intro 17028
gen 17029
mp 1120 2941 17030
intro 17031
dne 17032
mp 16584 2941 17033
intro 17034
gen 17035
mp 1123 2941 17036
intro 17037
dne 17038
intro 17039
gen 17040
gen 17041
gen 17042
mp 1166 16583 17043
intro 17044
= 5 51
= 323 16678
imp 17047 89
all 17048
imp 17049 89
+ 16683 142
= 127 17051
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
imp 17050 17056
imp 17057 89
= 7 16678
imp 17059 89
all 17060
imp 17061 89
+ 16683 5
= 127 17063
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
imp 17062 17068
imp 17069 89
imp 17070 11132
imp 17058 17071
s 3317
= 184 17073
imp 17074 89
all 17075
imp 17076 89
* 1 17073
+ 17078 17
= 142 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
= 7 17073
imp 17087 89
all 17088
imp 17089 89
+ 17078 5
= 142 17091
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 17090 17096
imp 17097 89
imp 17098 119
imp 17086 17099
all 17100
= 621 571
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 569 17106
imp 17107 89
= 621 721
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 720 17113
imp 17114 89
imp 17115 119
imp 17108 17116
all 17117
all 17118
all 17119
spec 734 5 2941
spec 17120 1 17121
spec 732 0 17122
spec 17101 17 17123
spec 17072 51 17124
mp 1084 17125 2941
mp 265 17126 2941
intro 17127
mp 1084 2941 2941
intro 17129
intro 17130
mp 1086 2941 17131
intro 17132
dne 17133
mp 1084 17128 17134
intro 17135
mp 1072 2941 2941
intro 17137
intro 17138
mp 1086 2941 17139
intro 17140
dne 17141
mp 1072 17136 17142
intro 17143
mp 1087 2941 2941
intro 17145
intro 17146
mp 1089 2941 17147
intro 17148
dne 17149
mp 1087 17144 17150
intro 17151
mp 1089 2941 17021
intro 17153
dne 17154
mp 265 17152 17155
intro 17156
mp 1090 17157 2941
mp 4534 2941 17158
intro 17159
gen 17160
mp 1092 2941 17161
intro 17162
dne 17163
mp 17046 2941 17164
intro 17165
gen 17166
mp 1095 2941 17167
intro 17168
dne 17169
intro 17170
gen 17171
gen 17172
mp 1100 17045 17173
intro 17174
= 9368 17
spec 13046 59 2941
* 285 69
= 17178 1
* 10150 5
= 17180 1
= 17180 64
refl 9367
law 17183
subst 17182 1806 127 2941 17184
subst 17181 370 17 2941 17185
= 1 17180
* 285 70
= 10151 17188
spec 4255 5 4256
spec 17189 1 17190
subst 17187 9367 9368 17191 17184
subst 17179 9367 17 17186 17192
mp 17176 17177 17193
intro 17194
mp 13048 2941 17195
intro 17196
gen 17197
mp 373 2941 17198
intro 17199
dne 17200
mp 13014 2941 17201
intro 17202
gen 17203
mp 373 2941 17204
intro 17205
dne 17206
intro 17207
intro 17208
gen 17209
gen 17210
gen 17211
mp 1053 17175 17212
intro 17213
imp 1124 89
all 17215
imp 17216 89
imp 1038 17217
all 17218
imp 1096 89
all 17220
imp 17221 89
ind 1038
spec 17220 51 2941
mp 320 17224 5046
intro 17225
mp 17222 17223 17226
imp 16279 89
all 17228
imp 17229 89
spec 17228 1443 2941
s 9998
+ 17232 1
= 17233 15729
imp 17234 89
all 17235
imp 17236 89
+ 15734 9998
= 17 17238
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
imp 17237 17243
imp 17244 89
imp 17245 89
imp 16244 17246
imp 17247 89
imp 17248 89
imp 265 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 1154 17257
s 12241
+ 17259 1
= 17260 906
imp 17261 89
all 17262
imp 17263 89
+ 911 12241
= 17 17265
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 17264 17270
imp 17271 89
imp 17272 89
imp 15524 17273
imp 17274 89
imp 17275 89
imp 265 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 1210 17284
all 17285
spec 934 17 2941
spec 17286 5 17287
spec 17258 1 17288
mp 892 17289 2941
mp 931 17231 17290
intro 17291
mp 17230 2941 17292
intro 17293
gen 17294
mp 1037 2941 17295
intro 17296
dne 17297
intro 17298
gen 17299
mp 17219 17227 17300
gen 17301
mp 1040 17214 17302
intro 17303
= 0 59
spec 8983 59 8984
= 328 163
imp 17307 89
all 17308
imp 17309 89
imp 361 17310
imp 602 17311
spec 368 5 2941
spec 17312 1 17313
= 0 5
imp 17315 89
= 2 17
imp 17317 89
all 17318
imp 17319 89
spec 2975 5 2976
spec 112 5 2941
mp 17320 17321 17322
subst 206 0 5 2941 2981
mp 940 2941 17324
intro 17325
mp 17316 17323 17326
mp 332 17314 17327
mp 361 17328 2985
mp 365 17306 17329
subst 15665 59 0 2941 15674
mp 17305 17330 17331
intro 17332
intro 17333
intro 17334
gen 17335
gen 17336
mp 1035 17304 17337
intro 17338
spec 3096 1 3097
imp 2782 89
all 17341
imp 17342 89
imp 1651 89
all 17344
imp 17345 89
spec 17344 5 2941
spec 2808 1 2941
mp 1022 17348 2941
intro 17349
mp 2810 17347 17350
intro 17351
mp 17346 2941 17352
intro 17353
gen 17354
mp 1024 2941 17355
intro 17356
dne 17357
mp 17343 2941 17358
intro 17359
gen 17360
mp 1027 17340 17361
intro 17362
dne 17363
gen 17364
gen 17365
mp 1030 17339 17366
intro 17367
imp 349 3096
all 17369
all 17370
= 7 6
imp 17372 89
all 17373
imp 17374 89
imp 13553 3096
imp 349 3146
all 17377
spec 17378 208 2941
spec 17376 1 17379
spec 107 208 2941
mp 17375 17380 17381
gen 17382
intro 17383
all 17376
imp 17370 17385
all 17386
= 7 0
imp 17388 89
all 17389
imp 17390 89
imp 17391 1028
all 17392
ind 17370
spec 196 1 2941
imp 112 201
imp 269 17396
spec 10491 0 10492
spec 17397 1 17398
mp 17391 17399 2941
mp 112 17400 2978
mp 195 17395 17401
intro 17402
dne 17403
intro 17404
gen 17405
mp 17393 17394 17406
imp 1496 89
imp 940 1498
imp 6983 7972
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 1031 1011
imp 1004 17415
imp 17416 89
imp 17414 17417
imp 17418 89
imp 17419 89
imp 17409 17420
imp 17421 89
imp 17422 89
imp 6968 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
spec 3094 0 2941
imp 1496 1498
= 64 5
imp 17431 89
imp 15587 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 207 1512
imp 1510 17438
imp 17439 89
imp 17437 17440
imp 17441 89
imp 17442 89
imp 11661 17443
imp 17444 89
imp 17445 89
imp 17430 17446
imp 17447 89
spec 17426 1 2941
mp 17430 2941 7096
imp 16288 309
imp 17451 89
imp 17452 89
imp 265 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 56 89
imp 17461 17462
imp 17463 89
spec 17435 51 2941
spec 320 17 2941
mp 17461 2941 17466
mp 56 17467 4468
intro 17468
mp 17464 17465 17469
intro 17470
mp 17437 2941 17471
mp 17439 17472 7126
intro 17473
mp 17442 11676 17474
intro 17475
mp 17445 17450 17476
intro 17477
mp 17448 17449 17478
intro 17479
mp 17428 17429 17480
intro 17481
mp 3096 2941 17482
intro 17483
imp 6202 89
imp 532 6205
spec 17486 1 2941
+ 252 1
= 17488 17
imp 17489 89
all 17490
imp 17491 89
= 7 252
imp 17493 89
all 17494
imp 17495 89
= 184 16678
imp 17497 89
all 17498
imp 17499 89
+ 16678 1
= 17501 5
imp 17502 89
all 17503
imp 17504 89
imp 17505 201
imp 17500 17506
s 55
spec 10491 17508 10492
spec 17507 5 17509
= 208 17508
= 6 1
imp 17512 201
spec 125 208 2941
spec 17513 17508 17514
= 1 252
= 252 1
spec 15 1 2941
spec 14 51 17518
= 1 5849
= 5849 1
+ 1 0
s 17522
= 5857 208
add0 1
law 17525
refl 17523
law 17527
subst 17524 17522 1 17526 17528
addS 1 0
law 17530
subst 17521 17523 208 17529 17531
refl 3306
law 17533
subst 17520 3306 208 17532 17534
= 252 208
refl 17508
law 17537
subst 17536 55 1 4468 17538
subst 17517 208 3306 17535 17539
subst 17517 3306 328 17519 17540
subst 17516 17508 328 17541 17538
subst 17512 3306 328 17519 17535
subst 17512 328 17508 17542 17543
mp 17511 17515 17544
mp 17496 17510 17545
= 1910 17
imp 17547 89
all 17548
imp 17549 89
= 17488 1806
imp 17551 89
all 17552
imp 17553 89
= 17501 10150
imp 17555 89
all 17556
imp 17557 89
= 10937 5
imp 17559 89
all 17560
imp 17561 89
imp 17562 17505
imp 17558 17563
+ 17073 1
= 17565 17
imp 17566 89
all 17567
imp 17568 89
= 17565 5
imp 17570 89
all 17571
imp 17572 89
imp 123 17573
imp 17569 17574
all 17575
spec 140 17508 2941
spec 17576 370 17577
spec 17564 5 17578
= 17501 1774
imp 17580 89
all 17581
imp 17582 89
imp 123 17583
imp 332 17584
imp 1313 17585
= 17501 4251
imp 17587 89
all 17588
imp 17589 89
imp 123 17590
imp 332 17591
imp 1582 17592
all 17593
= 17501 163
imp 17595 89
all 17596
imp 17597 89
imp 123 17598
imp 332 17599
imp 1510 17600
all 17601
all 17602
spec 344 51 2941
spec 17603 127 17604
spec 17594 1 17605
spec 17586 1 17606
imp 939 89
imp 5628 89
imp 17609 1909
spec 351 127 2941
spec 17610 51 17611
mp 17608 17612 2941
mp 1004 17607 17613
= 1006 0
mul0 127
law 17616
subst 17615 0 1 11679 17617
subst 1915 370 0 17618 10209
mp 940 2941 17619
intro 17620
mp 206 17621 2982
intro 17622
mp 2973 2979 17623
mp 361 17614 17624
spec 107 1 2941
mp 107 17625 17626
mp 17554 17579 17627
imp 12968 17562
spec 125 370 2941
spec 17629 5 17630
mp 1045 17631 2941
mp 17550 17628 17632
mp 17492 17546 17633
mp 349 17487 17634
imp 2381 89
all 17636
imp 17637 89
imp 2517 2331
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 2491
imp 17644 89
imp 17645 89
imp 3072 17646
imp 17647 89
imp 17648 89
imp 2503 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 3781 2438
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 6432
imp 17663 89
imp 17664 89
imp 5188 17665
imp 17666 89
imp 17667 89
imp 3767 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
all 17674
imp 17675 89
= 412 0
imp 2402 17677
imp 2125 17677
imp 14653 2422
all 17680
all 17681
imp 17682 16451
imp 17683 89
imp 17684 89
imp 265 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 2331
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
imp 17698 2491
imp 17699 89
imp 17700 89
imp 17679 17701
imp 17702 89
imp 17703 89
imp 17678 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
spec 17674 183 2941
= 183 0
imp 2131 17711
imp 1539 17711
imp 14608 2150
all 17714
all 17715
imp 17716 16363
imp 17717 89
imp 17718 89
imp 265 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 5054
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 1583 2177
imp 2113 17733
imp 17734 89
imp 17732 17735
imp 17736 89
imp 17737 89
imp 17713 17738
imp 17739 89
imp 17740 89
imp 17712 17741
imp 17742 89
spec 17707 5 2941
mp 2131 2941 2941
intro 17745
dne 17746
intro 17747
mp 17712 2941 17748
mp 1539 2941 2941
intro 17750
dne 17751
intro 17752
mp 17713 2941 17753
imp 15723 1557
all 17755
all 17756
= 16115 15729
imp 17758 89
all 17759
imp 17760 89
+ 15734 12673
= 17 17762
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
imp 17761 17767
imp 17768 89
imp 17769 89
imp 17757 17770
imp 17771 89
imp 17772 89
imp 265 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
* 4265 5
= 17782 142
imp 17783 89
imp 17781 17784
imp 17785 89
spec 17730 4265 2941
= 14821 14616
imp 17788 89
all 17789
imp 17790 89
+ 14621 14819
= 17 17792
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
imp 17791 17797
imp 17798 89
imp 17799 89
imp 17716 17800
imp 17801 89
imp 17802 89
imp 265 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 2204 17811
spec 14892 17 14893
spec 17812 1 17813
mp 1616 17814 2941
mp 17781 2941 17815
* 862 17
= 17817 1
* 621 64
* 628 9310
= 17820 1
= 17820 2172
refl 17819
law 17823
subst 17822 64 127 2941 17824
subst 17821 9126 142 2941 17825
* 1 1054
= 1 17820
* 1 4251
* 5 12334
= 17830 59
refl 17829
law 17832
subst 17831 4251 1054 12337 17833
spec 12206 5 12207
* 1584 5
* 4290 17
= 17837 1443
refl 17836
law 17839
subst 17838 1584 4265 12212 17840
= 1 17837
spec 4293 5 12222
subst 17842 17836 17819 17843 17840
subst 17821 17836 17782 17841 17844
subst 17821 17782 17829 17835 17845
subst 17821 17829 17827 17834 17846
subst 17828 17819 17827 17847 17824
subst 17818 17829 17827 17834 17835
subst 17818 17827 17819 17848 17849
subst 17818 17819 142 17826 17850
mp 17783 17816 17851
intro 17852
mp 17786 17787 17853
intro 17854
mp 17732 2941 17855
mp 2113 2941 2941
= 2172 0
mul0 621
law 17859
subst 17858 0 127 8008 17860
= 1 15233
refl 9126
law 17863
subst 17862 9126 142 2941 17864
subst 6228 9126 0 17861 17865
mp 1539 2941 17866
intro 17867
mp 1451 17857 17868
intro 17869
intro 17870
mp 17734 17856 17871
intro 17872
mp 17737 17754 17873
intro 17874
mp 17740 17749 17875
intro 17876
mp 17743 17744 17877
intro 17878
mp 17709 17710 17879
intro 17880
intro 17881
mp 994 2941 2941
intro 17883
intro 17884
mp 3125 2941 17885
intro 17886
dne 17887
mp 994 17882 17888
intro 17889
mp 1616 2941 2941
intro 17891
intro 17892
mp 3125 2941 17893
intro 17894
dne 17895
mp 1616 17890 17896
intro 17897
mp 3126 17898 2941
mp 17676 2941 17899
intro 17900
gen 17901
mp 3128 2941 17902
intro 17903
dne 17904
intro 17905
mp 3131 2941 2941
intro 17907
intro 17908
mp 3133 2941 17909
intro 17910
dne 17911
mp 3131 17906 17912
intro 17913
mp 3129 2941 2941
intro 17915
intro 17916
mp 3133 2941 17917
intro 17918
dne 17919
mp 3129 17914 17920
intro 17921
mp 3134 2941 2941
intro 17923
intro 17924
mp 3136 2941 17925
intro 17926
dne 17927
mp 3134 17922 17928
intro 17929
mp 3136 2941 14141
intro 17931
dne 17932
mp 943 17930 17933
intro 17934
mp 3137 2941 2941
intro 17936
intro 17937
mp 3139 2941 17938
intro 17939
dne 17940
mp 3137 17935 17941
intro 17942
mp 1601 2941 2941
intro 17944
intro 17945
mp 3139 2941 17946
intro 17947
dne 17948
mp 1601 17943 17949
intro 17950
mp 3140 17951 2941
mp 17657 2941 17952
intro 17953
gen 17954
mp 3142 2941 17955
intro 17956
dne 17957
mp 17638 2941 17958
intro 17959
gen 17960
mp 3145 17635 17961
intro 17962
dne 17963
mp 17485 2941 17964
intro 17965
gen 17966
mp 1047 2941 17967
intro 17968
dne 17969
mp 3096 2941 17970
intro 17971
mp 1512 17484 17972
intro 17973
dne 17974
mp 3096 2941 17975
intro 17976
mp 206 2941 2941
intro 17978
dne 17979
intro 17980
intro 17981
mp 17439 17472 17982
intro 17983
mp 17442 11676 17984
intro 17985
mp 17445 17450 17986
intro 17987
mp 17448 17449 17988
intro 17989
mp 17428 17429 17990
intro 17991
mp 3096 2941 17992
intro 17993
mp 207 17977 17994
intro 17995
dne 17996
mp 3096 2941 17997
intro 17998
imp 739 2611
imp 1004 18000
spec 8961 17 8962
spec 18001 51 18002
mp 1510 18003 2941
mp 1496 18004 2941
mp 8951 8952 18005
intro 18006
dne 18007
intro 18008
intro 18009
mp 17439 17472 18010
intro 18011
mp 17442 11676 18012
intro 18013
mp 17445 17450 18014
intro 18015
mp 17448 17449 18016
intro 18017
mp 17428 17429 18018
intro 18019
mp 3096 2941 18020
intro 18021
mp 17408 17999 18022
intro 18023
dne 18024
intro 18025
imp 1868 6205
spec 18027 1 2941
imp 136 201
imp 844 18029
spec 10491 5 10492
spec 18030 17 18031
mp 349 18032 2941
= 769 6
imp 18034 89
all 18035
imp 18036 89
imp 18037 136
spec 247 5 2941
spec 18038 17 18039
mp 690 18040 2941
mp 488 18033 18041
mp 532 18028 18042
intro 18043
gen 18044
mp 17378 18026 18045
intro 18046
gen 18047
intro 18048
gen 18049
mp 17387 17407 18050
mp 17371 17384 18051
gen 18052
mp 1030 17368 18053
intro 18054
s 10012
+ 18056 1
= 18057 15729
imp 18058 89
all 18059
imp 18060 89
+ 15734 10012
= 17 18062
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
imp 18061 18067
imp 18068 89
imp 18069 89
imp 16244 18070
imp 18071 89
imp 18072 89
imp 265 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
s 10109
+ 18082 1
= 18083 14616
imp 18084 89
all 18085
imp 18086 89
+ 14621 10109
= 17 18088
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18087 18093
imp 18094 89
imp 18095 89
imp 16350 18096
imp 18097 89
imp 18098 89
imp 265 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
= 7 490
imp 18108 89
all 18109
imp 18110 89
* 1 490
+ 18112 5
= 621 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 18111 18118
imp 18119 89
imp 18120 284
imp 14608 18121
all 18122
all 18123
imp 18124 89
imp 18095 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 637 284
imp 14653 18133
all 18134
all 18135
imp 18136 89
imp 16450 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
= 827 796
imp 18146 89
all 18147
imp 18148 89
imp 18149 89
imp 793 18150
imp 18151 89
imp 18152 284
imp 787 18153
all 18154
all 18155
imp 18156 89
imp 783 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
all 18165
all 18166
spec 819 5 2941
spec 18167 1 18168
spec 817 412 18169
spec 18145 2023 18170
* 621 794
s 18172
+ 18173 1
= 18174 14662
imp 18175 89
all 18176
imp 18177 89
+ 14667 18172
= 17 18179
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
imp 18178 18184
imp 18185 89
imp 18186 89
imp 16438 18187
imp 18188 89
imp 18189 89
imp 265 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 14698 1557
all 18199
all 18200
* 628 827
s 18202
+ 18203 1
= 18204 14704
imp 18205 89
all 18206
imp 18207 89
+ 14709 18202
= 17 18209
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
imp 18208 18214
imp 18215 89
imp 18216 89
imp 18201 18217
imp 18218 89
imp 18219 89
imp 265 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
= 127 258
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 256 18233
imp 18234 89
= 285 1322
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
imp 1321 18240
imp 18241 89
imp 16615 18242
imp 14653 18243
all 18244
all 18245
= 127 18179
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 18178 18251
imp 18252 89
imp 18253 89
imp 18246 18254
imp 18255 89
imp 18256 89
imp 18235 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
spec 18226 5 2941
spec 18260 1 2941
= 250 17073
imp 18265 89
all 18266
imp 18267 89
+ 17078 51
= 142 18269
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
imp 18268 18274
imp 18275 89
= 328 893
imp 18277 89
all 18278
imp 18279 89
= 328 1360
imp 18281 89
all 18282
imp 18283 89
* 51 142
s 18285
= 7 18286
imp 18287 89
all 18288
imp 18289 89
* 1 18286
+ 18291 5
= 285 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 18290 18297
imp 18298 89
imp 18299 17070
imp 18284 18300
spec 18123 0 2941
spec 18301 51 18302
spec 356 285 2941
mp 18280 18303 18304
mp 18276 18305 2941
mp 265 2941 18306
= 5 628
imp 18308 89
* 289 285
s 18310
= 950 18311
imp 18312 89
all 18313
imp 18314 89
* 1 18311
+ 18316 948
= 621 18317
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 18315 18322
imp 18323 89
+ 289 1
= 18325 3445
imp 18326 89
all 18327
imp 18328 89
+ 16735 1
= 18330 5136
imp 18331 89
all 18332
imp 18333 89
* 16735 621
s 18335
= 7 18336
imp 18337 89
all 18338
imp 18339 89
* 1 18336
+ 18341 5
= 628 18342
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 18340 18347
imp 18348 89
* 16735 142
s 18350
= 7 18351
imp 18352 89
all 18353
imp 18354 89
* 1 18351
+ 18356 5
= 285 18357
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 18355 18362
imp 18363 89
imp 18349 18364
imp 18334 18365
imp 803 18120
imp 14698 18367
all 18368
spec 18369 6 2941
spec 18366 12566 18370
= 18330 6
imp 18372 89
all 18373
imp 18374 89
imp 6014 18375
spec 190 6 2941
spec 18376 628 18377
mp 1261 18378 2941
mp 18329 18371 18379
* 412 621
s 18381
= 7 18382
imp 18383 89
all 18384
imp 18385 89
* 1 18382
+ 18387 5
= 628 18388
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
imp 18386 18393
imp 18394 89
= 1317 18336
imp 18396 89
all 18397
imp 18398 89
+ 18341 1315
= 628 18400
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 18399 18405
imp 18406 89
imp 18395 18407
imp 11209 18408
* 289 628
s 18410
= 1544 18411
imp 18412 89
all 18413
imp 18414 89
* 1 18411
+ 18416 1542
= 794 18417
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 18415 18422
imp 18423 89
imp 803 18424
imp 3441 18425
all 18426
spec 18427 5 2941
spec 18409 1 18428
mp 1261 18429 2941
all 18369
imp 14741 837
all 18432
all 18433
= 769 5136
imp 18435 89
all 18436
imp 18437 89
imp 728 18395
imp 18438 18439
imp 18434 18440
s 2134
= 184 18442
imp 18443 89
all 18444
imp 18445 89
* 183 827
s 18447
= 7 18448
imp 18449 89
all 18450
imp 18451 89
* 1 18448
+ 18453 5
= 1314 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 18452 18459
imp 18460 89
imp 18461 803
imp 18446 18462
all 18463
all 18464
imp 18120 803
imp 14698 18466
imp 18465 18467
all 18468
* 183 1314
s 18470
= 7 18471
imp 18472 89
all 18473
imp 18474 89
* 1 18471
+ 18476 5
= 1541 18477
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
imp 18475 18482
imp 18483 89
imp 18484 836
imp 620 18485
all 18486
all 18487
imp 637 836
imp 844 18489
imp 18488 18490
all 18491
all 18492
* 183 1541
s 18494
= 7 18495
imp 18496 89
all 18497
imp 18498 89
* 1 18495
+ 18500 5
= 2134 18501
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
imp 18499 18506
imp 18507 89
= 1314 630
imp 18509 89
all 18510
imp 18511 89
imp 18512 89
imp 627 18513
imp 18514 89
imp 18508 18515
imp 620 18516
all 18517
all 18518
= 794 747
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 745 18524
imp 18525 89
imp 18526 18461
imp 844 18527
imp 18519 18528
all 18529
all 18530
all 18531
* 183 2134
s 18533
= 7 18534
imp 18535 89
all 18536
imp 18537 89
* 1 18534
+ 18539 5
= 2406 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18538 18545
imp 18546 89
imp 18547 637
imp 620 18548
all 18549
all 18550
imp 851 18484
imp 844 18552
imp 18551 18553
all 18554
all 18555
all 18556
all 18557
= 3669 829
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 826 18563
imp 18564 89
imp 18565 637
imp 620 18566
all 18567
all 18568
= 2134 630
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 627 18574
imp 18575 89
imp 851 18576
imp 844 18577
imp 18569 18578
all 18579
all 18580
all 18581
all 18582
all 18583
spec 860 285 2941
spec 18584 142 18585
spec 18558 127 18586
spec 18532 17 18587
spec 18493 1360 18588
spec 18469 5 18589
spec 18441 1 18590
mp 18431 18591 2941
mp 14608 18592 2941
mp 284 18593 2941
mp 18120 18430 18594
mp 18324 18380 18595
intro 18596
= 25 794
imp 18598 89
all 18599
imp 18600 89
imp 1916 6014
imp 136 18602
spec 225 5 2941
spec 18603 628 18604
spec 18038 628 18039
mp 14608 18606 2941
mp 18601 18605 18607
mp 18309 18608 2941
mp 1261 18597 18609
mp 962 2941 18610
intro 18611
* 17 1314
s 18613
+ 18614 1
s 6
* 18616 142
s 18617
= 18615 18618
imp 18619 89
all 18620
imp 18621 89
* 1 18618
+ 18623 18613
= 285 18624
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 18622 18629
imp 18630 89
subst 1652 5 628 2941 3304
* 14745 142
s 18633
= 1317 18634
imp 18635 89
all 18636
imp 18637 89
* 1 18634
+ 18639 1315
= 285 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 18638 18645
imp 18646 89
* 3445 127
s 18648
= 7 18649
imp 18650 89
all 18651
imp 18652 89
* 1 18649
+ 18654 5
= 142 18655
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 18653 18660
imp 18661 89
= 4847 18649
imp 18663 89
all 18664
imp 18665 89
+ 18654 628
= 142 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 18666 18672
imp 18673 89
+ 3445 1
* 5136 142
s 18676
= 18675 18677
imp 18678 89
all 18679
imp 18680 89
* 1 18677
+ 18682 794
= 285 18683
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 18681 18688
imp 18689 89
= 7 18677
imp 18691 89
all 18692
imp 18693 89
+ 18682 5
= 285 18695
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
imp 18694 18700
imp 18701 89
imp 18702 3286
imp 18690 18703
* 5215 285
s 18705
= 184 18706
imp 18707 89
all 18708
imp 18709 89
* 1 18706
+ 18711 17
= 621 18712
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 18710 18717
imp 18718 89
= 7 18706
imp 18720 89
all 18721
imp 18722 89
+ 18711 5
= 621 18724
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
imp 18723 18729
imp 18730 89
imp 18731 119
imp 18719 18732
all 18733
= 184 18382
imp 18735 89
all 18736
imp 18737 89
+ 18387 17
= 628 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 18738 18744
imp 18745 89
imp 18395 119
imp 18746 18747
all 18748
all 18749
= 794 571
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 569 18755
imp 18756 89
= 794 721
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
imp 720 18762
imp 18763 89
imp 18764 119
imp 18757 18765
all 18766
all 18767
all 18768
spec 734 127 2941
spec 18769 17 18770
spec 18750 628 18771
spec 18734 621 18772
spec 18704 1 18773
* 3445 285
s 18775
= 4847 18776
imp 18777 89
all 18778
imp 18779 89
* 1 18776
+ 18781 628
= 621 18782
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
imp 18780 18787
imp 18788 89
= 18675 3445
imp 18790 89
all 18791
imp 18792 89
+ 5136 1
= 18794 5136
imp 18795 89
all 18796
imp 18797 89
* 5136 621
s 18799
= 7 18800
imp 18801 89
all 18802
imp 18803 89
* 1 18800
+ 18805 5
= 628 18806
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
imp 18804 18811
imp 18812 89
imp 18813 18702
imp 18798 18814
spec 18369 628 2941
spec 18815 621 18816
spec 107 1360 2941
mp 18793 18817 18818
mp 18789 18819 2941
mp 18674 18774 18820
= 184 534
imp 18822 89
all 18823
imp 18824 89
* 1 534
+ 18826 17
= 285 18827
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 18825 18832
imp 18833 89
subst 18834 5 628 2941 2941
mp 18662 18821 18835
subst 18647 621 1 18836 2941
subst 18631 628 5 18632 18837
mp 962 2941 18838
intro 18839
mp 18309 18612 18840
intro 18841
dne 18842
intro 18843
intro 18844
gen 18845
gen 18846
mp 16350 2941 18847
mp 18095 18848 2941
intro 18849
mp 18098 18307 18850
intro 18851
mp 18101 18264 18852
intro 18853
mp 18262 18263 18854
intro 18855
intro 18856
mp 18124 2941 2941
intro 18858
intro 18859
mp 18126 2941 18860
intro 18861
dne 18862
mp 18124 18857 18863
intro 18864
mp 18095 2941 2941
intro 18866
intro 18867
mp 18126 2941 18868
intro 18869
dne 18870
mp 18095 18865 18871
intro 18872
mp 18127 18873 2941
mp 18228 2941 18874
intro 18875
gen 18876
mp 18129 2941 18877
intro 18878
dne 18879
mp 18198 2941 18880
intro 18881
gen 18882
mp 18132 18171 18883
intro 18884
dne 18885
intro 18886
mp 783 2941 2941
intro 18888
intro 18889
mp 882 2941 18890
intro 18891
dne 18892
mp 783 18887 18893
intro 18894
mp 880 2941 2941
intro 18896
intro 18897
mp 882 2941 18898
intro 18899
dne 18900
mp 880 18895 18901
intro 18902
mp 883 2941 2941
intro 18904
intro 18905
mp 885 2941 18906
intro 18907
dne 18908
mp 883 18903 18909
intro 18910
mp 885 2941 17021
intro 18912
dne 18913
mp 265 18911 18914
intro 18915
mp 886 18916 2941
mp 18107 2941 18917
intro 18918
gen 18919
mp 888 2941 18920
intro 18921
dne 18922
mp 18081 2941 18923
intro 18924
gen 18925
mp 891 2941 18926
intro 18927
dne 18928
intro 18929
gen 18930
gen 18931
gen 18932
mp 935 18055 18933
intro 18934
* 412 628
s 18936
= 7 18937
imp 18938 89
all 18939
imp 18940 89
* 1 18937
+ 18942 5
= 794 18943
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
imp 18941 18948
imp 18949 89
imp 18950 89
all 18951
imp 836 89
all 18953
imp 18954 89
= 1314 277
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
imp 275 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
all 18965
spec 449 621 2941
spec 18966 285 18967
spec 18955 5 18968
= 184 18937
imp 18970 89
all 18971
imp 18972 89
+ 18942 17
= 794 18974
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
imp 18973 18979
imp 18980 89
* 322 794
s 18982
= 7 18983
imp 18984 89
all 18985
imp 18986 89
* 1 18983
+ 18988 5
= 827 18989
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
imp 18987 18994
imp 18995 89
* 322 621
s 18997
= 184 18998
imp 18999 89
all 19000
imp 19001 89
* 1 18998
+ 19003 17
= 628 19004
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
imp 19002 19009
imp 19010 89
= 7 18998
imp 19012 89
all 19013
imp 19014 89
+ 19003 5
= 628 19016
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
imp 19015 19021
imp 19022 89
imp 19023 119
imp 19011 19024
* 667 628
s 19026
= 184 19027
imp 19028 89
all 19029
imp 19030 89
* 1 19027
+ 19032 17
= 794 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
imp 19031 19038
imp 19039 89
= 7 19027
imp 19041 89
all 19042
imp 19043 89
+ 19032 5
= 794 19045
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
imp 19044 19050
imp 19051 89
imp 19052 119
imp 19040 19053
all 19054
* 412 794
s 19056
= 184 19057
imp 19058 89
all 19059
imp 19060 89
* 1 19057
+ 19062 17
= 827 19063
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
imp 19061 19068
imp 19069 89
= 7 19057
imp 19071 89
all 19072
imp 19073 89
+ 19062 5
= 827 19075
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
imp 19074 19080
imp 19081 89
imp 19082 119
imp 19070 19083
all 19084
all 19085
= 1314 571
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
imp 569 19091
imp 19092 89
= 1314 721
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
imp 720 19098
imp 19099 89
imp 19100 119
imp 19093 19101
all 19102
all 19103
all 19104
spec 734 285 2941
spec 19105 142 19106
spec 19086 17 19107
spec 19055 1 19108
spec 19025 5 19109
= 769 142
imp 19111 89
all 19112
imp 19113 89
= 323 285
imp 19115 89
all 19116
imp 19117 89
imp 18996 19023
imp 19118 19119
imp 787 18462
all 19121
spec 19122 17 2941
spec 19120 1 19123
mp 19114 19124 2941
mp 18950 19125 2941
mp 16734 19110 19126
mp 16909 19127 2941
subst 18996 1 5 19128 2941
mp 18981 2941 19129
intro 19130
gen 19131
mp 18952 18969 19132
intro 19133
dne 19134
intro 19135
intro 19136
intro 19137
gen 19138
gen 19139
gen 19140
gen 19141
gen 19142
gen 19143
gen 19144
mp 861 18935 19145
intro 19146
imp 477 397
imp 361 19148
all 19149
+ 285 17
+ 19151 1
= 19152 5
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
imp 19150 19157
imp 19158 89
imp 19159 89
imp 361 19160
imp 19161 89
imp 19162 89
all 19163
+ 621 127
+ 19165 1
= 19166 5
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 400 19171
imp 19172 89
imp 19173 89
imp 361 19174
imp 19175 89
imp 19176 89
all 19177
imp 19178 89
spec 410 128 2941
spec 19179 5 19180
imp 836 284
imp 947 19182
all 19183
all 19184
imp 19185 89
imp 1178 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 803 754
imp 787 19195
all 19196
all 19197
imp 19198 89
all 19199
imp 13721 397
imp 361 19201
all 19202
imp 836 754
imp 947 19204
all 19205
all 19206
imp 19207 89
all 19208
imp 19209 89
imp 11395 19210
imp 19203 19211
imp 361 19212
imp 18461 754
imp 620 19214
all 19215
all 19216
imp 19217 89
all 19218
imp 19219 89
imp 13798 19220
imp 400 19221
imp 361 19222
all 19223
= 1541 630
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 627 19229
imp 19230 89
imp 19231 754
imp 620 19232
all 19233
all 19234
imp 19235 89
all 19236
imp 19237 89
imp 16780 19238
imp 400 19239
imp 361 19240
all 19241
all 19242
spec 767 142 2941
spec 19243 127 19244
spec 19224 17 19245
spec 19213 1 19246
mp 361 19247 2941
mp 19150 19248 2941
= 1408 19151
imp 19250 89
all 19251
imp 19252 89
= 1533 19165
imp 19254 89
all 19255
imp 19256 89
imp 19170 11395
imp 19257 19258
imp 123 13798
imp 5492 19260
all 19261
spec 140 142 2941
spec 19262 12938 19263
spec 19259 1 19264
= 12938 12938
spec 19251 5 2941
refl 12938
law 19268
mp 19266 19267 19269
intro 19270
mp 19253 19265 19271
mp 19156 19272 2941
mp 5628 19249 19273
= 11430 1266
imp 19275 89
all 19276
imp 19277 89
+ 1271 285
= 17 19279
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 19278 19284
imp 19285 89
imp 18461 284
imp 1261 19287
all 19288
all 19289
imp 19290 89
imp 19286 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
* 667 127
s 19300
= 323 19301
imp 19302 89
all 19303
imp 19304 89
* 1 19301
+ 19306 142
= 5 19307
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 19305 19312
imp 19313 89
= 142 18113
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
imp 18111 19319
imp 19320 89
= 127 18113
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
imp 18111 19326
imp 19327 89
imp 19321 19328
imp 947 19329
all 19330
all 19331
imp 19332 89
imp 19314 19333
imp 19334 89
imp 19335 89
all 19336
imp 13721 525
imp 361 19338
all 19339
imp 11399 606
imp 361 19341
all 19342
* 893 142
s 19344
= 184 19345
imp 19346 89
all 19347
imp 19348 89
* 1 19345
+ 19350 17
= 5 19351
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
imp 19349 19356
imp 19357 89
= 285 630
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
imp 627 19363
imp 19364 89
imp 19365 644
imp 1261 19366
all 19367
all 19368
imp 19369 89
imp 19358 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 393 19375
imp 19343 19376
imp 602 19377
imp 393 481
imp 361 19379
all 19380
= 5 16902
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
imp 16901 19386
imp 19387 89
= 621 796
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
imp 793 19393
imp 19394 89
= 127 796
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 793 19400
imp 19401 89
imp 19395 19402
imp 620 19403
all 19404
all 19405
imp 19406 89
imp 19388 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 477 19412
imp 19381 19413
imp 473 19414
all 19415
spec 660 1 2941
spec 659 5 19417
spec 19416 127 19418
spec 19378 17 19419
mp 332 19420 2941
mp 19340 19421 2941
= 19166 17
imp 19423 89
all 19424
imp 19425 89
= 128 19165
imp 19427 89
all 19428
imp 19429 89
+ 628 142
= 143 19431
imp 19432 89
all 19433
imp 19434 89
+ 19431 1
= 19436 5
imp 19437 89
all 19438
imp 19439 89
imp 19440 739
imp 19435 19441
imp 123 5628
imp 13088 19443
all 19444
spec 140 17 2941
spec 19445 19151 19446
spec 19442 5 19447
+ 17 285
= 19449 19151
spec 19428 285 2941
spec 12593 285 12594
mp 19450 19451 19452
intro 19453
mp 19430 19448 19454
mp 19426 19455 2941
mp 132 19422 19456
= 4819 1362
imp 19458 89
all 19459
imp 19460 89
+ 1367 621
= 17 19462
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
imp 19461 19467
imp 19468 89
imp 18484 284
imp 1356 19470
all 19471
all 19472
imp 19473 89
imp 19469 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
spec 19480 1 2941
imp 836 19328
imp 947 19484
all 19485
all 19486
imp 19487 89
imp 19314 19488
imp 19489 89
spec 19294 17 2941
mp 19314 2941 2941
= 285 18388
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
imp 18386 19497
imp 19498 89
= 142 18388
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
imp 18386 19504
imp 19505 89
imp 19499 19506
imp 11185 19507
= 285 796
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 793 19513
imp 19514 89
imp 19395 19515
imp 1356 19516
all 19517
spec 19518 5 2941
spec 19508 1 19519
mp 947 19520 2941
* 412 827
s 19522
= 7 19523
imp 19524 89
all 19525
imp 19526 89
* 1 19523
+ 19528 5
= 1314 19529
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
imp 19527 19534
imp 19535 89
imp 19536 19499
imp 11185 19537
imp 18484 19395
imp 1356 19539
all 19540
spec 19541 5 2941
spec 19538 1 19542
mp 947 19543 2941
mp 836 19544 2941
mp 19321 19521 19545
intro 19546
intro 19547
gen 19548
gen 19549
mp 19487 19492 19550
intro 19551
mp 19490 19491 19552
intro 19553
mp 19296 19483 19554
intro 19555
intro 19556
mp 19332 2941 2941
intro 19558
intro 19559
mp 19334 2941 19560
intro 19561
dne 19562
mp 19332 19557 19563
intro 19564
intro 19492
intro 19566
mp 19334 2941 19567
intro 19568
dne 19569
mp 19314 19565 19570
intro 19571
mp 19335 19572 2941
mp 19482 2941 19573
intro 19574
gen 19575
mp 19337 19457 19576
intro 19577
dne 19578
mp 19299 2941 19579
intro 19580
gen 19581
mp 19200 19274 19582
intro 19583
dne 19584
intro 19585
mp 19156 2941 2941
intro 19587
intro 19588
mp 19158 2941 19589
intro 19590
dne 19591
mp 19156 19586 19592
intro 19593
mp 19150 2941 2941
intro 19595
intro 19596
mp 19158 2941 19597
intro 19598
dne 19599
mp 19150 19594 19600
intro 19601
mp 19159 2941 2941
intro 19603
intro 19604
mp 19161 2941 19605
intro 19606
dne 19607
mp 19159 19602 19608
intro 19609
mp 19161 2941 4371
intro 19611
dne 19612
mp 361 19610 19613
intro 19614
mp 19162 19615 2941
mp 19194 2941 19616
intro 19617
gen 19618
mp 19164 19181 19619
intro 19620
dne 19621
gen 19622
gen 19623
gen 19624
gen 19625
mp 820 19147 19626
intro 19627
imp 803 19328
imp 1957 19629
all 19630
all 19631
imp 19632 89
all 19633
imp 19634 89
imp 393 19635
all 19636
spec 19636 5 2941
mp 10358 19638 10384
intro 19639
= 184 322
imp 19641 89
all 19642
imp 19643 89
imp 19644 19629
all 19645
all 19646
imp 19647 89
all 19648
imp 19649 89
imp 532 19650
imp 19636 19651
all 19652
imp 269 755
all 19654
all 19655
imp 19656 89
all 19657
imp 19658 89
imp 17320 19659
ind 19636
= 0 277
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 275 19666
imp 19667 89
imp 18120 19668
imp 269 19669
all 19670
all 19671
spec 19657 0 2941
= 184 17
imp 19674 89
all 19675
imp 19676 89
spec 196 5 2941
= 769 0
imp 19679 89
all 19680
imp 19681 89
imp 112 6014
imp 19682 19683
spec 16789 0 16790
spec 19684 5 19685
mp 269 19686 2941
mp 17320 19687 17322
mp 19677 19678 19688
intro 19689
dne 19690
intro 19691
intro 19692
gen 19693
gen 19694
mp 19672 19673 19695
intro 19696
intro 19697
mp 19660 19661 19698
mp 393 2941 2941
= 184 667
imp 19701 89
all 19702
imp 19703 89
imp 836 644
imp 19704 19705
all 19706
all 19707
imp 19708 89
all 19709
imp 19710 89
imp 18395 89
all 19712
imp 803 89
all 19714
imp 19715 89
= 827 277
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 275 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
all 19726
spec 449 285 2941
spec 19727 142 19728
spec 19716 5 19729
imp 18461 19402
imp 897 19731
all 19732
all 19733
imp 19734 89
all 19735
imp 19736 89
* 322 285
s 19738
= 184 19739
imp 19740 89
all 19741
imp 19742 89
* 1 19739
+ 19744 17
= 5 19745
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
imp 19743 19750
imp 19751 89
imp 19515 19402
imp 787 19753
all 19754
all 19755
imp 19756 89
imp 19752 19757
imp 19758 89
imp 19759 89
all 19760
imp 13721 2008
imp 361 19762
all 19763
* 667 621
s 19765
= 184 19766
imp 19767 89
all 19768
imp 19769 89
* 1 19766
+ 19771 17
= 5 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19770 19777
imp 19778 89
= 621 829
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 826 19784
imp 19785 89
= 127 829
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
imp 826 19791
imp 19792 89
imp 19786 19793
imp 947 19794
all 19795
all 19796
imp 19797 89
imp 19779 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 13721 19803
imp 19764 19804
imp 10542 19805
imp 393 3244
imp 361 19807
all 19808
= 5 18974
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 18973 19814
imp 19815 89
= 628 18454
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
imp 18452 19821
imp 19822 89
= 127 18454
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
imp 18452 19828
imp 19829 89
imp 19823 19830
imp 620 19831
all 19832
all 19833
imp 19834 89
imp 19816 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
imp 11399 19840
imp 19809 19841
imp 10571 19842
all 19843
= 794 630
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 627 19849
imp 19850 89
imp 19851 644
imp 620 19852
all 19853
all 19854
imp 19855 89
imp 616 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 393 19861
imp 609 19862
imp 602 19863
all 19864
all 19865
spec 660 5 2941
spec 19866 127 19867
spec 19844 17 19868
spec 19806 1 19869
mp 473 19870 2941
= 8 628
imp 19872 89
all 19873
imp 19874 89
imp 19875 2008
imp 361 19876
spec 19877 1 2941
mp 361 19878 2941
= 143 621
imp 19880 89
all 19881
imp 19882 89
imp 5628 123
imp 10464 19884
spec 140 1 2941
spec 139 127 19886
spec 19885 285 19887
mp 477 19888 2941
mp 19883 19889 2941
mp 11399 19879 19890
intro 19891
intro 19892
gen 19893
mp 484 19871 19894
= 2127 142
imp 19896 89
all 19897
imp 19898 89
imp 16780 123
imp 18601 19900
spec 139 621 19886
spec 19901 127 19902
* 322 628
s 19904
= 7 19905
imp 19906 89
all 19907
imp 19908 89
* 1 19905
+ 19910 5
= 794 19911
imp 19912 89
all 19913
imp 19914 89
imp 19915 89
imp 19909 19916
imp 19917 89
= 8 794
imp 19919 89
all 19920
imp 19921 89
imp 19918 19922
= 8 827
imp 19924 89
all 19925
imp 19926 89
imp 836 19927
all 19928
= 8 1314
imp 19930 89
all 19931
imp 19932 89
imp 18962 19933
all 19934
all 19935
spec 665 621 2941
spec 19936 285 19937
spec 19929 17 19938
spec 19923 1 19939
mp 18395 19940 2941
mp 19875 19903 19941
mp 19899 19942 2941
mp 477 19895 19943
imp 18484 19793
imp 15723 19945
all 19946
all 19947
imp 19948 89
all 19949
imp 19950 89
spec 19949 1 2941
= 5 285
imp 19953 89
= 769 628
imp 19955 89
all 19956
imp 19957 89
= 621 19075
imp 19959 89
all 19960
imp 19961 89
imp 19962 89
imp 19074 19963
imp 19964 89
= 142 19075
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
imp 19074 19970
imp 19971 89
imp 19965 19972
imp 19958 19973
= 285 18454
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 18452 19979
imp 19980 89
imp 19823 19981
imp 1261 19982
all 19983
spec 19984 5 2941
spec 19974 1 19985
mp 787 19986 2941
* 412 1314
s 19988
= 7 19989
imp 19990 89
all 19991
imp 19992 89
* 1 19989
+ 19994 5
= 1541 19995
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
imp 19993 20000
imp 20001 89
imp 20002 19965
imp 19958 20003
imp 18508 19823
imp 1261 20005
all 20006
spec 20007 5 2941
spec 20004 1 20008
mp 787 20009 2941
mp 18461 20010 2941
mp 19515 19987 20011
intro 20012
spec 18603 285 18604
spec 18038 285 18039
mp 897 20015 2941
mp 10469 20014 20016
mp 19954 20017 2941
mp 787 20013 20018
mp 19402 2941 20019
intro 20020
* 6 794
s 20022
= 184 20023
imp 20024 89
all 20025
imp 20026 89
* 1 20023
+ 20028 17
= 142 20029
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 20027 20034
imp 20035 89
subst 1652 5 285 2941 3304
* 893 827
s 20038
= 7 20039
imp 20040 89
all 20041
imp 20042 89
* 1 20039
+ 20044 5
= 1314 20045
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
imp 20043 20050
imp 20051 89
* 1360 794
s 20053
= 7 20054
imp 20055 89
all 20056
imp 20057 89
* 1 20054
+ 20059 5
= 142 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20058 20065
imp 20066 89
= 323 20039
imp 20068 89
all 20069
imp 20070 89
+ 20044 142
= 1314 20072
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
imp 20071 20077
imp 20078 89
* 1360 1314
s 20080
= 11430 20081
imp 20082 89
all 20083
imp 20084 89
* 1 20081
+ 20086 285
= 1541 20087
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
imp 20085 20092
imp 20093 89
= 7 20081
imp 20095 89
all 20096
imp 20097 89
+ 20086 5
= 1541 20099
imp 20100 89
all 20101
imp 20102 89
imp 20103 89
imp 20098 20104
imp 20105 89
imp 20106 4883
imp 20094 20107
* 3445 1541
s 20109
= 184 20110
imp 20111 89
all 20112
imp 20113 89
* 1 20110
+ 20115 17
= 2134 20116
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
imp 20114 20121
imp 20122 89
= 7 20110
imp 20124 89
all 20125
imp 20126 89
+ 20115 5
= 2134 20128
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
imp 20127 20133
imp 20134 89
imp 20135 119
imp 20123 20136
all 20137
* 412 2134
s 20139
= 184 20140
imp 20141 89
all 20142
imp 20143 89
* 1 20140
+ 20145 17
= 2406 20146
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
imp 20144 20151
imp 20152 89
= 7 20140
imp 20154 89
all 20155
imp 20156 89
+ 20145 5
= 2406 20158
imp 20159 89
all 20160
imp 20161 89
imp 20162 89
imp 20157 20163
imp 20164 89
imp 20165 119
imp 20153 20166
all 20167
all 20168
= 3669 571
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
imp 569 20174
imp 20175 89
= 3669 721
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
imp 720 20181
imp 20182 89
imp 20183 119
imp 20176 20184
all 20185
all 20186
all 20187
spec 734 827 2941
spec 20188 794 20189
spec 20169 285 20190
spec 20138 127 20191
spec 20108 1 20192
mp 20079 20193 2941
mp 20052 20194 2941
subst 20067 127 1 20195 2941
intro 20196
* 6 1314
s 20198
= 184 20199
imp 20200 89
all 20201
imp 20202 89
* 1 20199
+ 20204 17
= 1541 20205
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
imp 20203 20210
imp 20211 89
subst 3245 285 5 20037 3292
subst 20212 5 285 20213 2941
mp 20052 20197 20214
subst 20036 285 5 20037 20215
mp 19402 2941 20216
intro 20217
mp 19954 20021 20218
intro 20219
dne 20220
intro 20221
intro 20222
gen 20223
gen 20224
mp 19734 19952 20225
intro 20226
intro 20227
mp 19756 2941 2941
intro 20229
intro 20230
mp 19758 2941 20231
intro 20232
dne 20233
mp 19756 20228 20234
intro 20235
mp 19752 2941 2941
intro 20237
intro 20238
mp 19758 2941 20239
intro 20240
dne 20241
mp 19752 20236 20242
intro 20243
mp 19759 20244 2941
mp 19951 2941 20245
intro 20246
gen 20247
mp 19761 19944 20248
intro 20249
dne 20250
mp 19737 2941 20251
intro 20252
gen 20253
mp 19713 19730 20254
intro 20255
dne 20256
mp 19711 2941 20257
intro 20258
gen 20259
mp 19634 19700 20260
intro 20261
dne 20262
intro 20263
= 25 183
imp 20265 89
all 20266
imp 20267 89
imp 201 123
imp 20268 20269
spec 139 208 19886
spec 20270 17 20271
spec 117 1 2941
mp 117 20272 20273
mp 532 20274 2941
mp 393 20264 20275
intro 20276
intro 20277
gen 20278
mp 19653 19699 20279
mp 19637 19640 20280
intro 20281
intro 20282
intro 20283
gen 20284
gen 20285
gen 20286
gen 20287
mp 768 19628 20288
intro 20289
+ 579 5
= 20291 285
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
imp 720 20296
imp 20297 89
+ 579 17
= 20299 285
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
imp 569 20304
imp 20305 89
= 769 19739
imp 20307 89
all 20308
imp 20309 89
* 19739 1
+ 20311 127
= 20312 621
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
imp 20310 20317
imp 20318 89
= 7 19739
imp 20320 89
all 20321
imp 20322 89
+ 20311 5
= 20324 621
imp 20325 89
all 20326
imp 20327 89
imp 20328 89
imp 20323 20329
imp 20330 89
imp 20331 1915
imp 20319 20332
* 19766 1
+ 20334 17
= 20335 628
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
imp 19770 20340
imp 20341 89
= 7 19766
imp 20343 89
all 20344
imp 20345 89
+ 20334 5
= 20347 628
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
imp 20346 20352
imp 20353 89
imp 20354 119
imp 20342 20355
all 20356
= 691 794
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 690 20362
imp 20363 89
= 418 794
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
imp 416 20369
imp 20370 89
imp 20371 119
imp 20364 20372
all 20373
all 20374
spec 710 142 2941
spec 20375 270 20376
spec 20357 5 20377
spec 20333 1 20378
+ 19744 5
= 621 20380
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
imp 20323 20385
imp 20386 89
imp 20387 20331
* 623 1
+ 20389 5
= 20390 628
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 627 20395
imp 20396 89
imp 637 20397
all 20398
= 794 277
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 275 20404
imp 20405 89
= 432 794
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 275 20411
imp 20412 89
imp 20406 20413
all 20414
all 20415
spec 715 142 2941
spec 20416 127 20417
spec 20399 17 20418
spec 20388 5 20419
mp 578 20420 2941
mp 20306 20379 20421
spec 20388 1 20419
mp 728 20423 2941
mp 20298 20422 20424
intro 20425
intro 20426
gen 20427
gen 20428
gen 20429
gen 20430
gen 20431
mp 735 20290 20432
intro 20433
mp 275 2941 2941
intro 20435
intro 20436
mp 283 2941 20437
intro 20438
dne 20439
mp 275 2941 20440
mp 281 2941 2941
intro 20442
intro 20443
mp 283 2941 20444
intro 20445
dne 20446
spec 20301 1 2941
* 537 5
+ 20449 17
= 20450 1
subst 3200 142 277 2941 8018
= 20450 42
= 579 570
spec 66 271 2941
spec 20454 1 20455
refl 432
law 20457
subst 20453 431 276 20456 20458
subst 20451 277 142 20452 20459
mp 433 20448 20460
intro 20461
mp 20303 2941 20462
intro 20463
gen 20464
mp 280 20447 20465
intro 20466
dne 20467
mp 436 20441 20468
intro 20469
intro 20470
gen 20471
gen 20472
gen 20473
gen 20474
mp 716 20434 20475
intro 20476
imp 677 89
all 20478
+ 672 17
= 673 20480
= 11516 12592
imp 20482 5124
spec 11522 17 11523
spec 20483 672 20484
+ 16592 142
= 20486 1
* 667 1
+ 20488 127
+ 16592 127
= 20489 20490
imp 393 1915
imp 136 20492
spec 229 5 2941
spec 20493 1 20494
= 769 667
imp 20496 89
all 20497
imp 20498 89
= 323 893
imp 20500 89
all 20501
imp 20502 89
+ 967 127
= 20504 621
+ 20488 142
= 20506 621
imp 20507 219
imp 20505 20508
imp 20503 20509
= 11430 1360
imp 20511 89
all 20512
imp 20513 89
+ 1265 142
= 20515 628
* 893 1
+ 20517 285
= 20518 628
imp 20519 219
imp 20516 20520
imp 20514 20521
all 20522
= 4819 3445
imp 20524 89
all 20525
imp 20526 89
+ 1361 285
= 20528 794
* 1360 1
+ 20530 17
= 20531 794
imp 20532 219
imp 20529 20533
imp 20527 20534
all 20535
all 20536
= 323 5136
imp 20538 89
all 20539
imp 20540 89
+ 3446 127
= 20542 827
* 3445 1
+ 20544 17
= 20545 827
imp 20546 219
imp 20543 20547
imp 20541 20548
all 20549
all 20550
all 20551
all 11451
spec 685 285 2941
spec 20553 142 20554
spec 20552 17 20555
spec 20537 127 20556
spec 20523 1 20557
spec 20510 5 20558
mp 20499 20559 2941
mp 677 20560 2941
mp 674 20561 2941
mp 123 20495 20562
= 11430 893
imp 20564 89
all 20565
imp 20566 89
= 20486 621
= 20489 621
imp 20569 393
imp 20568 20570
imp 20567 20571
= 4819 1360
imp 20573 89
all 20574
imp 20575 89
+ 1265 285
= 20577 628
+ 20517 142
= 20579 628
imp 20580 219
imp 20578 20581
imp 20576 20582
all 20583
= 4847 3445
imp 20585 89
all 20586
imp 20587 89
+ 1361 621
= 20589 794
imp 20590 20533
imp 20588 20591
all 20592
all 20593
spec 20552 127 20555
spec 20594 17 20595
spec 20584 5 20596
spec 20572 1 20597
mp 671 20598 2941
mp 674 20599 2941
mp 677 20600 2941
mp 219 20563 20601
subst 1652 5 1 20602 3304
subst 2612 1 5 20603 4773
refl 20480
law 20605
subst 20491 5 1 20604 20606
= 1 20504
refl 676
law 20609
subst 20608 676 285 2941 20610
subst 8005 676 20480 20607 20611
subst 20487 285 20480 20612 2941
mp 20481 20485 20613
mp 5052 2941 20614
intro 20615
gen 20616
mp 20479 2941 20617
intro 20618
dne 20619
mp 37 2941 20620
intro 20621
gen 20622
mp 694 2941 20623
intro 20624
dne 20625
intro 20626
mp 702 2941 2941
intro 20628
intro 20629
mp 704 2941 20630
intro 20631
dne 20632
mp 702 20627 20633
intro 20634
mp 416 2941 2941
intro 20636
intro 20637
mp 704 2941 20638
intro 20639
dne 20640
mp 416 20635 20641
intro 20642
mp 705 20643 2941
intro 20644
mp 695 2941 2941
intro 20646
intro 20647
mp 697 2941 20648
intro 20649
dne 20650
mp 695 20645 20651
intro 20652
intro 13596
intro 20654
mp 697 2941 20655
intro 20656
dne 20657
mp 690 20653 20658
intro 20659
mp 698 20660 2941
intro 20661
intro 20662
gen 20663
gen 20664
gen 20665
gen 20666
mp 711 20477 20667
intro 20668
s 20486
+ 20670 1
= 20671 20486
imp 20672 89
all 20673
imp 20674 89
spec 196 673 2941
+ 20504 1
= 20677 20486
imp 20678 89
all 20679
imp 20680 89
= 20671 20504
imp 20682 89
all 20683
imp 20684 89
+ 16947 285
s 20686
+ 20687 1
* 893 17
+ 20689 142
= 20688 20690
imp 20691 89
all 20692
imp 20693 89
+ 20690 1
= 20695 5
imp 20696 89
all 20697
imp 20698 89
= 20688 5
imp 20700 89
all 20701
imp 20702 89
imp 20699 20703
imp 20694 20704
* 1360 142
+ 20706 621
s 20707
+ 20708 1
= 20709 17
imp 20710 89
all 20711
imp 20712 89
= 20709 5
imp 20714 89
all 20715
imp 20716 89
imp 123 20717
imp 20713 20718
all 20719
s 673
spec 140 20721 2941
spec 20720 676 20722
spec 20705 673 20723
+ 16592 667
+ 20725 1
= 20726 20504
imp 20727 89
all 20728
imp 20729 89
= 20671 20725
imp 20731 89
all 20732
imp 20733 89
+ 16947 893
= 20688 20735
imp 20736 89
all 20737
imp 20738 89
+ 20735 1
= 20740 5
imp 20741 89
all 20742
imp 20743 89
imp 20744 20703
imp 20739 20745
+ 672 322
spec 20720 20747 20722
spec 20746 676 20748
+ 16592 322
+ 20750 1
= 20751 20725
imp 20752 89
all 20753
imp 20754 89
= 20671 20750
imp 20756 89
all 20757
imp 20758 89
+ 16947 667
= 20688 20760
imp 20761 89
all 20762
imp 20763 89
+ 20760 1
= 20765 5
imp 20766 89
all 20767
imp 20768 89
imp 20769 20703
imp 20764 20770
+ 672 412
spec 20720 20772 20722
spec 20771 20747 20773
= 20721 20772
= 20670 1
imp 20776 20703
spec 125 20721 2941
spec 20777 20772 20778
= 1 20750
addS 672 127
law 20781
refl 20772
law 20783
subst 20780 20772 20721 20782 20784
mp 20775 20779 20785
mp 20759 20774 20786
+ 16592 1
= 20788 16592
imp 20789 89
all 20790
imp 20791 89
+ 16947 1
= 20793 16947
imp 20794 89
all 20795
imp 20796 89
+ 16947 5
= 20765 20798
imp 20799 89
all 20800
imp 20801 89
imp 11583 20802
imp 20797 20803
+ 20706 1
= 20805 20706
imp 20806 89
all 20807
imp 20808 89
+ 20706 17
+ 20810 1
+ 20706 5
= 20811 20812
imp 20813 89
all 20814
imp 20815 89
imp 123 20816
imp 20809 20817
all 20818
+ 18775 1
= 20820 127
imp 20821 89
all 20822
imp 20823 89
+ 18775 17
+ 20825 1
= 20826 150
imp 20827 89
all 20828
imp 20829 89
imp 123 20830
imp 20824 20831
all 20832
all 20833
spec 159 672 2941
spec 20834 672 20835
spec 20819 412 20836
spec 20804 322 20837
spec 107 672 2941
mp 20792 20838 20839
mp 671 20840 2941
mp 20755 20787 20841
mp 20734 20749 20842
+ 967 1
= 20844 20504
imp 20845 89
all 20846
imp 20847 89
= 20726 967
imp 20849 89
all 20850
imp 20851 89
= 20740 20689
imp 20853 89
all 20854
imp 20855 89
+ 20689 1
= 20857 5
imp 20858 89
all 20859
imp 20860 89
imp 20861 20744
imp 20856 20862
+ 20706 1360
+ 20864 1
= 20865 17
imp 20866 89
all 20867
imp 20868 89
= 20865 5
imp 20870 89
all 20871
imp 20872 89
imp 123 20873
imp 20869 20874
all 20875
spec 140 20747 2941
spec 20876 675 20877
spec 20863 676 20878
* 667 183
+ 20880 1
= 20881 967
imp 20882 89
all 20883
imp 20884 89
= 20726 20880
imp 20886 89
all 20887
imp 20888 89
* 893 412
= 20740 20890
imp 20891 89
all 20892
imp 20893 89
+ 20890 1
= 20895 5
imp 20896 89
all 20897
imp 20898 89
imp 20899 20744
imp 20894 20900
* 322 6
spec 20876 20902 20877
spec 20901 675 20903
= 20747 20902
= 20725 1
imp 20906 20744
spec 125 20747 2941
spec 20907 20902 20908
= 1 20880
mulS 322 5
law 20911
refl 20902
law 20913
subst 20910 20902 20747 20912 20914
mp 20905 20909 20915
mp 20889 20904 20916
= 20895 1265
imp 20918 89
all 20919
imp 20920 89
imp 6014 20921
imp 16946 20922
= 4847 1360
imp 20924 89
all 20925
imp 20926 89
* 1360 17
+ 20928 1
= 20929 1361
imp 20930 89
all 20931
imp 20932 89
imp 123 20933
imp 20927 20934
all 20935
= 18675 127
imp 20937 89
all 20938
imp 20939 89
* 3445 17
+ 20941 1
= 20942 163
imp 20943 89
all 20944
imp 20945 89
imp 123 20946
imp 20940 20947
all 20948
all 20949
spec 172 322 2941
spec 20950 322 20951
spec 20936 6 20952
spec 20923 1 20953
mp 16942 20954 16980
mp 201 20955 2941
mp 20885 20917 20956
mp 20852 20879 20957
= 676 676
spec 20846 17 2941
mp 20959 20960 20610
intro 20961
mp 20848 20958 20962
mp 20730 20843 20963
mp 20685 20724 20964
= 676 673
= 20504 1
imp 20967 20699
spec 125 676 2941
spec 20968 673 20969
= 1 20486
refl 673
law 20972
subst 20971 673 285 2941 20973
subst 20967 285 673 20974 2941
mp 20966 20970 20975
mp 20681 20965 20976
mp 20675 20676 20977
intro 20978
mp 201 20979 6044
intro 20980
dne 20981
intro 20982
intro 20983
intro 20984
gen 20985
gen 20986
gen 20987
gen 20988
gen 20989
gen 20990
mp 686 20669 20991
intro 20992
+ 5 276
= 20994 142
spec 10462 276 2941
* 5 537
+ 17 20997
= 20998 1
spec 5850 276 5851
subst 20999 277 142 20452 21000
mp 20995 20996 21001
intro 21002
mp 10464 2941 21003
intro 21004
gen 21005
mp 280 20447 21006
intro 21007
dne 21008
intro 21009
gen 21010
gen 21011
gen 21012
gen 21013
mp 666 20993 21014
intro 21015
s 11475
* 21017 1
* 19739 17
s 21019
= 21018 21020
imp 21021 89
all 21022
imp 21023 89
imp 1868 21024
all 21025
imp 21026 89
all 21027
imp 219 481
imp 361 21029
all 21030
* 6 621
s 21032
* 21033 1
* 18382 17
s 21035
= 21034 21036
imp 21037 89
all 21038
imp 21039 89
imp 532 21040
all 21041
imp 21042 89
all 21043
imp 21044 89
imp 21031 21045
imp 473 21046
spec 551 17 2941
spec 21047 5 21048
mp 602 21049 2941
mp 609 21050 2941
+ 19744 127
= 5 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 20310 21057
imp 21058 89
imp 803 19402
imp 787 21060
all 21061
all 21062
imp 21063 89
imp 21059 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
s 20449
* 536 285
+ 21071 17
* 21070 21072
+ 285 21073
= 21074 571
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
imp 569 21079
imp 21080 89
* 19766 127
s 21082
* 19765 628
+ 21084 142
* 21083 21085
+ 628 21086
= 21087 630
imp 21088 89
all 21089
imp 21090 89
imp 21091 89
imp 627 21092
imp 21093 89
imp 637 21094
imp 620 21095
all 21096
all 21097
imp 21098 89
imp 21081 21099
imp 21100 89
s 431
* 270 142
+ 21103 5
* 21102 21104
+ 142 21105
spec 21067 21106 2941
= 25 536
imp 21108 89
all 21109
imp 21110 89
imp 136 18037
spec 190 5 2941
spec 21112 270 21113
= 143 536
imp 21115 89
all 21116
imp 21117 89
imp 5628 136
imp 11391 21119
imp 123 739
imp 1393 21121
all 21122
spec 140 5 2941
spec 21123 127 21124
spec 21120 270 21125
mp 10378 21126 2941
+ 18285 1
= 21128 536
imp 21129 89
all 21130
imp 21131 89
= 143 18285
imp 21133 89
all 21134
imp 21135 89
* 51 285
= 1408 21137
imp 21138 89
all 21139
imp 21140 89
+ 21137 1
= 21142 5
imp 21143 89
all 21144
imp 21145 89
imp 21146 5628
imp 21141 21147
imp 123 11395
imp 5460 21149
all 21150
spec 140 127 2941
spec 21151 3317 21152
spec 21148 270 21153
= 127 3317
spec 13176 3317 13177
= 1 18285
spec 56 127 2941
refl 3317
law 21159
subst 21157 3317 127 21158 21160
mp 21155 21156 21161
mp 21136 21154 21162
= 143 142
imp 21164 89
all 21165
imp 21166 89
= 21142 672
imp 21168 89
all 21169
imp 21170 89
imp 5628 21171
imp 11343 21172
= 328 667
imp 21174 89
all 21175
imp 21176 89
+ 3315 1
= 21178 967
imp 21179 89
all 21180
imp 21181 89
imp 123 21182
imp 21177 21183
all 21184
= 21178 163
imp 21186 89
all 21187
imp 21188 89
imp 123 21189
imp 602 21190
all 21191
all 21192
spec 172 51 2941
spec 21193 183 21194
spec 21185 127 21195
spec 21173 127 21196
spec 356 17 2941
mp 11339 21197 21198
spec 107 127 2941
mp 21167 21199 21200
mp 21132 21163 21201
mp 21118 21127 21202
mp 21111 21114 21203
mp 569 2941 21204
* 1 21104
+ 21206 142
* 21207 271
+ 21208 5
= 21106 21209
spec 21076 21207 2941
s 579
* 21212 21072
+ 285 21213
* 1 21072
+ 21215 285
* 21216 537
+ 21217 17
= 21214 21218
s 20311
* 19738 621
+ 21221 5
* 21220 21222
+ 621 21223
* 1 21222
+ 21225 621
* 21226 19739
+ 21227 5
= 21224 21228
all 21229
s 20334
* 19765 17
+ 21232 5
* 21231 21233
+ 17 21234
* 1 21233
+ 21236 17
* 21237 19766
+ 21238 5
= 21235 21239
all 21240
all 21241
spec 564 270 2941
spec 21242 142 21243
spec 21230 5 21244
spec 21219 1 21245
mp 21210 21211 21246
intro 21247
mp 21078 21205 21248
intro 21249
mp 21081 2941 21250
= 20389 21086
imp 21252 89
all 21253
imp 21254 89
* 18937 1
= 21256 5
imp 21257 89
all 21258
imp 21259 89
+ 794 5
= 21261 18974
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 18973 21266
imp 21267 89
imp 21260 21268
imp 18981 21269
+ 21221 127
* 21020 21271
= 184 18983
imp 21273 89
all 21274
imp 21275 89
+ 18988 17
= 827 21277
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 21276 21282
imp 21283 89
* 18983 1
= 21285 5
imp 21286 89
all 21287
imp 21288 89
+ 827 5
= 21290 21277
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
imp 21276 21295
imp 21296 89
imp 21289 21297
imp 21284 21298
all 21299
= 184 19523
imp 21301 89
all 21302
imp 21303 89
+ 19528 17
= 1314 21305
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 21304 21310
imp 21311 89
* 19523 1
= 21313 5
imp 21314 89
all 21315
imp 21316 89
+ 1314 5
= 21318 21305
imp 21319 89
all 21320
imp 21321 89
imp 21322 89
imp 21304 21323
imp 21324 89
imp 21317 21325
imp 21312 21326
all 21327
all 21328
= 1541 571
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 569 21334
imp 21335 89
+ 1541 5
= 21337 571
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
imp 569 21342
imp 21343 89
imp 583 21344
imp 21336 21345
all 21346
all 21347
all 21348
spec 597 621 2941
spec 21349 285 21350
spec 21329 5 21351
spec 21300 1 21352
spec 21270 21272 21353
mp 637 21354 2941
= 20389 21083
imp 21356 89
all 21357
imp 21358 89
* 893 628
s 21360
* 21361 142
s 21362
= 21256 21363
imp 21364 89
all 21365
imp 21366 89
* 21363 5
= 21256 21368
imp 21369 89
all 21370
imp 21371 89
imp 21367 21372
= 21285 17
imp 21374 89
all 21375
imp 21376 89
= 21285 69
imp 21378 89
all 21379
imp 21380 89
imp 21377 21381
all 21382
spec 381 21017 2941
spec 21383 21020 21384
spec 21373 21271 21385
* 6 628
s 21387
* 21388 1
= 21389 21363
imp 21390 89
all 21391
imp 21392 89
imp 10936 21393
spec 21394 5 2941
mp 620 21395 2941
mp 21359 21386 21396
mp 21255 21355 21397
intro 21398
intro 21399
gen 21400
gen 21401
mp 21098 21251 21402
intro 21403
mp 21101 21107 21404
intro 21405
mp 21069 2941 21406
intro 21407
gen 21408
mp 21028 21051 21409
intro 21410
dne 21411
intro 21412
intro 21413
intro 21414
gen 21415
gen 21416
gen 21417
gen 21418
mp 661 21016 21419
intro 21420
mp 569 2941 2941
intro 21422
intro 21423
mp 577 2941 21424
intro 21425
dne 21426
mp 569 2941 21427
mp 575 2941 2941
intro 21429
intro 21430
mp 577 2941 21431
intro 21432
dne 21433
= 8480 21052
imp 21435 89
all 21436
imp 21437 89
= 20311 17
imp 21439 89
all 21440
+ 628 127
+ 19771 142
= 21442 21443
imp 21444 89
all 21445
imp 21446 89
* 8 19739
+ 21448 127
= 8480 21449
spec 21445 8 2941
* 18 19766
+ 21452 142
= 12592 21453
* 5 19739
+ 21455 127
subst 2118 621 21456 2941 4244
* 17 19766
+ 21458 142
+ 21459 1
= 21460 21453
* 19766 5
= 1 21462
refl 20311
law 21464
subst 21463 20311 17 2941 21465
subst 1689 17 20311 21466 4549
+ 21459 21462
= 21468 1
* 1 4246
* 5 4246
+ 286 127
+ 21471 21472
+ 5 21473
+ 4281 21474
+ 21470 21475
+ 1 21476
= 1 21453
= 21453 1
+ 21471 286
+ 5 21480
+ 4281 21481
+ 21470 21482
+ 1 21483
+ 21484 127
* 5 4273
* 17 4273
+ 21487 12177
+ 17 21488
+ 1054 21489
+ 21486 21490
+ 5 21491
+ 21492 142
= 21493 1
+ 21483 127
+ 1 21495
+ 21491 142
+ 5 21497
= 21498 8
= 21497 1
+ 21482 127
+ 21470 21501
+ 21490 142
+ 21486 21503
+ 21486 1
= 21504 21505
= 21503 1
+ 21481 127
+ 4281 21508
+ 21489 142
+ 1054 21510
+ 1054 1
= 21511 21512
= 21510 1
+ 21480 127
+ 5 21515
+ 21488 142
+ 17 21517
= 21518 25
+ 21488 1
+ 12177 1
+ 21487 21521
= 21520 21522
* 621 628
* 127 21524
+ 21525 5
+ 21526 1
+ 21525 8
= 21527 21528
all 21529
spec 23 21471 2941
spec 21530 286 21531
spec 21523 127 21532
refl 21516
law 21534
subst 21519 21515 21473 21533 21535
+ 21489 1
+ 17 21520
= 21537 21538
spec 5904 21480 5905
spec 21539 127 21540
subst 21514 21516 21474 21536 21541
refl 21509
law 21543
subst 21513 21508 21474 21542 21544
+ 21490 1
+ 1054 21537
= 21546 21547
+ 12313 5
+ 21549 1
+ 12313 8
= 21550 21551
all 21552
spec 23 4281 2941
spec 21553 21481 21554
spec 21548 127 21555
subst 21507 21509 21475 21545 21556
refl 21502
law 21558
subst 21506 21501 21475 21557 21559
+ 21491 1
+ 21486 21546
= 21561 21562
* 17 21524
+ 21564 5
+ 21565 1
+ 21564 8
= 21566 21567
all 21568
spec 23 21470 2941
spec 21569 21482 21570
spec 21563 127 21571
subst 21500 21502 21476 21560 21572
refl 21496
law 21574
subst 21499 21495 21476 21573 21575
+ 21492 1
+ 5 21561
= 21577 21578
spec 23 1 2941
spec 22 21483 21580
spec 21579 127 21581
subst 21494 21496 21477 21576 21582
= 21453 11516
= 21452 1
+ 4246 285
+ 51 21586
* 13 21587
+ 4273 621
+ 51 21589
* 13006 21590
= 21591 1
+ 21470 4281
+ 1 21593
+ 21594 21481
+ 21486 1054
+ 5 21596
+ 21597 21489
= 21598 1
+ 21593 21481
+ 1 21600
+ 21596 21489
+ 5 21602
= 21603 8
+ 21596 1
+ 21486 21512
= 21605 21606
spec 21569 4281 21570
spec 21607 21481 21608
refl 21601
law 21610
subst 21604 21600 21483 21609 21611
+ 21597 1
+ 5 21605
= 21613 21614
spec 22 21593 21580
spec 21615 21481 21616
subst 21599 21601 21484 21612 21617
* 1 21587
* 5 21587
+ 21619 21620
* 5 21590
* 17 21590
+ 21622 21623
= 21624 1
+ 21594 21620
+ 21597 21623
= 21627 21613
= 21623 1
* 5 51
* 5 21586
+ 21630 21631
* 17 21589
+ 9850 21633
= 21634 1
+ 5 21631
+ 17 21633
= 21637 25
+ 4273 1
* 17 21639
+ 21487 70
= 21640 21641
* 127 8
+ 163 370
= 21643 21644
all 21645
spec 74 5 2941
spec 21646 4246 21647
spec 21642 285 21648
refl 21636
law 21650
subst 21638 21631 21480 21649 21651
+ 1 21633
= 21634 21653
refl 21632
law 21655
subst 21654 21630 5 15671 21656
subst 21635 21636 21481 21652 21657
* 17 328
+ 9850 70
= 21659 21660
spec 21646 51 21647
spec 21661 21586 21662
subst 21629 21632 21481 21658 21663
refl 21626
law 21665
subst 21628 21620 21481 21664 21666
+ 1 21623
= 21624 21668
= 21622 1
* 1 21586
+ 52 21671
* 5 21589
+ 21630 21673
= 21674 1
+ 1 21671
+ 5 21673
= 21677 8
* 5 21639
+ 21486 59
= 21679 21680
spec 74 1 2941
spec 73 4246 21682
spec 21681 285 21683
refl 21676
law 21685
subst 21678 21671 21593 21684 21686
+ 1 21673
= 21674 21688
spec 53 1 2941
refl 21672
law 21691
subst 21689 52 1 21690 21692
subst 21675 21676 21594 21687 21693
* 5 328
+ 21630 59
= 21695 21696
spec 73 51 21682
spec 21697 21586 21698
subst 21670 21672 21594 21694 21699
refl 21621
law 21701
subst 21669 21619 21594 21700 21702
subst 21625 21626 21595 21667 21703
* 13006 1
+ 59 70
= 21705 21706
spec 80 1 2941
spec 79 5 21708
spec 21707 21587 21709
subst 21592 21621 21595 21704 21710
subst 21592 21595 21484 21618 21711
* 13 19739
* 13006 19766
= 21714 21705
= 19766 1
+ 21586 51
+ 21589 51
= 21718 1
+ 51 285
+ 4246 21720
+ 4273 328
+ 51 21639
= 21722 21723
+ 21524 8
+ 21524 1
+ 5 21726
= 21725 21727
all 21728
spec 34 4246 2941
spec 21729 51 21730
spec 21724 285 21731
+ 4246 15991
+ 621 51
+ 4273 21734
= 21735 21639
spec 12664 51 12665
refl 21733
law 21738
subst 21736 15991 21720 21737 21739
+ 21589 1
+ 4273 1533
= 21741 21742
+ 21524 5
+ 21744 1
= 21745 21725
all 21746
spec 23 4246 2941
spec 21747 285 21748
spec 21743 51 21749
subst 21719 21733 21721 21740 21750
subst 21719 21721 21587 21732 21751
s 21586
= 1 21718
+ 21586 0
s 21755
+ 21589 0
s 21757
= 21758 208
add0 21586
law 21760
refl 21756
law 21762
subst 21759 21755 21586 21761 21763
addS 21586 0
law 21765
subst 21719 21756 21753 21764 21766
refl 21717
law 21768
subst 21754 21717 21753 21767 21769
= 19766 208
= 19765 1
* 15977 285
* 21720 621
= 21774 1
+ 285 4246
spec 12664 4246 12665
+ 21137 4246
* 51 621
+ 21779 4273
+ 1 4273
= 21780 21781
spec 56 285 2941
refl 21778
law 21784
subst 21782 21137 285 21783 21785
* 21720 1
+ 55 1347
= 21787 21788
spec 3340 142 3341
spec 21789 285 21790
subst 21775 21778 21776 21786 21791
subst 21775 21776 21586 21777 21792
= 19765 4265
= 667 1
= 1 15991
= 15991 1
+ 142 0
s 21798
= 15597 208
add0 142
law 21801
refl 21799
law 21803
subst 21800 21798 142 21802 21804
addS 142 0
law 21806
subst 21797 21799 322 21805 21807
refl 15989
law 21809
subst 21796 15989 322 21808 21810
subst 21795 15989 15977 15994 21811
refl 19738
law 21813
subst 21794 322 15977 21812 21814
subst 21772 21773 21586 21793 21815
refl 19739
law 21817
subst 21771 19738 21586 21816 21818
subst 21716 21753 21717 21770 21819
subst 21716 21717 21587 21752 21820
refl 21713
law 21822
subst 21715 19739 21587 21821 21823
= 21452 19771
refl 21448
law 21826
subst 21825 8 13 13032 21827
subst 21585 21713 21588 21824 21828
subst 21585 21588 21484 21712 21829
refl 21449
law 21831
subst 21584 21448 21484 21830 21832
subst 21479 21485 21477 21583 21833
subst 21478 21449 21477 21834 21832
+ 21474 21594
+ 12177 142
+ 21487 21837
+ 17 21838
+ 21839 21597
= 21840 1
+ 4281 21473
+ 21470 21842
+ 1 21843
+ 5 21844
+ 1054 21838
+ 21486 21846
+ 5 21847
+ 17 21848
= 21849 1
+ 5 21843
+ 1 21851
+ 17 21847
+ 5 21853
= 21854 8
= 21853 1
+ 5 21842
+ 21470 21857
+ 17 21846
+ 21486 21859
= 21860 21505
+ 17 21512
+ 1054 25
= 21862 21863
spec 5778 4281 5779
spec 21864 21473 21865
refl 21858
law 21867
subst 21861 21857 21475 21866 21868
+ 17 21505
+ 21486 25
= 21870 21871
spec 5778 21470 5779
spec 21872 21842 21873
subst 21856 21858 21476 21869 21874
refl 21852
law 21876
subst 21855 21851 21476 21875 21877
spec 5778 1 5779
spec 32 21843 21879
subst 21850 21852 21477 21878 21880
+ 21473 21594
+ 5 21882
+ 21838 21597
+ 17 21884
= 21885 25
= 21884 1
+ 4281 21472
+ 21470 21888
+ 1 21889
+ 21471 21890
+ 1054 21837
+ 21486 21892
+ 5 21893
+ 21487 21894
= 21895 1
+ 21471 21889
+ 1 21897
+ 21487 21893
+ 5 21899
= 21900 8
= 21899 1
+ 21471 21888
+ 21470 21903
+ 21487 21892
+ 21486 21905
= 21906 21505
+ 21487 21512
+ 21487 1
+ 1054 21909
= 21908 21910
+ 21525 1
+ 5 21912
= 21528 21913
all 21914
spec 34 21471 2941
spec 21915 4281 21916
spec 21911 21472 21917
refl 21904
law 21919
subst 21907 21903 21842 21918 21920
+ 21487 21505
+ 21486 21909
= 21922 21923
spec 21915 21470 21916
spec 21924 21888 21925
subst 21902 21904 21843 21921 21926
refl 21898
law 21928
subst 21901 21897 21843 21927 21929
+ 21487 8
+ 5 21909
= 21931 21932
spec 21915 1 21916
spec 21933 21889 21934
subst 21896 21898 21844 21930 21935
+ 21472 21594
+ 21471 21937
+ 21837 21597
+ 21487 21939
= 21940 21909
= 21939 1
+ 4281 127
+ 21470 21943
+ 1 21944
+ 286 21945
+ 1054 142
+ 21486 21947
+ 5 21948
+ 12177 21949
= 21950 1
+ 286 21944
+ 1 21952
+ 12177 21948
+ 5 21954
= 21955 8
= 21954 1
+ 286 21943
+ 21470 21958
+ 12177 21947
+ 21486 21960
= 21961 21505
+ 12177 21512
+ 1054 21521
= 21963 21964
+ 12241 8
+ 12241 1
+ 5 21967
= 21966 21968
all 21969
spec 34 286 2941
spec 21970 4281 21971
spec 21965 127 21972
refl 21959
law 21974
subst 21962 21958 21888 21973 21975
+ 12177 21505
+ 21486 21521
= 21977 21978
spec 21970 21470 21971
spec 21979 21943 21980
subst 21957 21959 21889 21976 21981
refl 21953
law 21983
subst 21956 21952 21889 21982 21984
+ 12177 8
+ 5 21521
= 21986 21987
spec 21970 1 21971
spec 21988 21944 21989
subst 21951 21953 21890 21985 21990
+ 127 21594
+ 286 21992
+ 142 21597
+ 12177 21994
= 21995 21521
= 21994 1
+ 127 21593
+ 1 21998
+ 142 21596
+ 5 22000
= 22001 8
= 22000 1
+ 127 4281
+ 21470 22004
+ 142 1054
+ 21486 22006
= 22007 21505
spec 12185 4281 12186
refl 22005
law 22010
subst 22008 22004 21943 22009 22011
+ 142 21505
+ 21486 143
= 22013 22014
+ 285 8
+ 5 1408
= 22016 22017
all 22018
spec 34 127 2941
spec 22019 21470 22020
spec 22015 4281 22021
subst 22003 22005 21944 22012 22022
refl 21999
law 22024
subst 22002 21998 21944 22023 22025
spec 22019 1 22020
spec 15984 21593 22027
subst 21997 21999 21945 22026 22028
refl 21993
law 22030
subst 21996 21992 21945 22029 22031
+ 21837 1
+ 12177 143
= 22033 22034
+ 12241 5
+ 22036 1
= 22037 21966
all 22038
spec 23 286 2941
spec 22039 127 22040
spec 22035 21594 22041
subst 21942 21993 21946 22032 22042
subst 21942 21946 21890 21991 22043
refl 21938
law 22045
subst 21941 21937 21890 22044 22046
+ 21838 1
+ 21487 22033
= 22048 22049
spec 21530 21472 21531
spec 22050 21594 22051
subst 21887 21938 21891 22047 22052
subst 21887 21891 21844 21936 22053
refl 21883
law 22055
subst 21886 21882 21844 22054 22056
+ 21839 1
+ 17 22048
= 22058 22059
spec 5904 21473 5905
spec 22060 21594 22061
subst 21841 21883 21845 22057 22062
subst 21841 21845 21477 21881 22063
+ 21474 20311
+ 21839 21462
= 22066 22058
= 21462 1
* 21587 1
* 21590 5
= 22070 1
* 21586 1
+ 55 22072
* 21589 5
+ 251 22074
= 22075 1
+ 1 22072
+ 5 22074
= 22078 8
= 22074 1
+ 15144 1347
* 4273 5
+ 22082 4251
= 22083 1
+ 21470 1347
+ 21486 4251
= 22086 21505
spec 4266 1 4267
refl 22085
law 22089
subst 22087 1347 4281 22088 22090
= 22083 13325
= 22082 1
* 142 4281
* 285 1054
= 22095 1
* 5164 285
* 286 1
* 5 1347
= 22098 22099
spec 85 142 9314
spec 22100 285 22101
* 1006 285
* 1774 621
= 22104 4265
spec 15114 1 15115
refl 22103
law 22107
subst 22105 1006 5164 22106 22108
= 1 22104
spec 4255 1 4256
spec 9372 285 22111
subst 22110 22103 22094 22112 22108
subst 22096 22103 22097 22109 22113
subst 22096 22097 21470 22102 22114
* 285 4251
= 22116 1347
refl 15145
law 22118
subst 22117 1347 4281 22088 22119
spec 4276 1 4277
subst 22093 15145 22094 22120 22121
subst 22093 22094 21470 22115 22122
refl 22081
law 22124
subst 22092 15144 21470 22123 22125
subst 22084 22085 21593 22091 22126
* 21589 1
+ 4274 1584
= 22128 22129
* 21744 1
* 21524 1
+ 22132 59
= 22131 22133
all 22134
spec 80 4246 2941
spec 22135 285 22136
spec 22130 1 22137
subst 22080 22081 21593 22127 22138
refl 22077
law 22140
subst 22079 22072 21593 22139 22141
+ 1 22074
= 22075 22143
refl 22073
law 22145
subst 22144 55 1 4468 22146
subst 22076 22077 21594 22142 22147
* 21590 1
+ 55 22128
= 22149 22150
spec 3340 21586 3341
spec 22151 1 22152
subst 22071 22073 21594 22148 22153
= 21462 64
subst 22155 19739 21587 21821 21465
subst 22068 22069 21594 22154 22156
refl 22065
law 22158
subst 22067 20311 21594 22157 22159
+ 1 21462
= 21468 22161
= 21459 1
= 21459 11516
= 21458 1
= 21458 70
refl 21455
law 22167
subst 22166 19739 21587 21821 22168
subst 22165 21620 21481 21664 22169
refl 21456
law 22171
subst 22164 21455 21481 22170 22172
subst 22163 21508 21474 21542 22173
+ 21456 20311
refl 22175
law 22176
subst 22162 21456 21474 22174 22177
subst 21469 22065 21836 22160 22178
subst 21469 21836 21477 22064 22179
subst 21469 21477 21449 21835 22180
subst 21461 20311 17 21467 22181
subst 21454 21456 621 21457 22182
mp 21450 21451 22183
intro 22184
mp 21447 2941 22185
intro 22186
gen 22187
mp 21441 2941 22188
intro 22189
dne 22190
mp 21438 2941 22191
intro 22192
gen 22193
mp 574 21434 22194
intro 22195
dne 22196
mp 588 21428 22197
intro 22198
intro 22199
intro 22200
gen 22201
gen 22202
gen 22203
gen 22204
gen 22205
mp 598 21421 22206
intro 22207
* 770 1901
+ 127 22209
= 22210 1
* 17 2858
* 1 22212
+ 17 2028
+ 5 22214
+ 22213 22215
+ 9304 22216
+ 9295 22217
+ 64 22218
* 5 1901
+ 22220 127
* 22221 322
+ 22222 17
= 1 22223
= 22223 1
+ 22213 22214
+ 9304 22226
+ 9295 22227
+ 64 22228
+ 22229 5
* 5 2023
* 127 2395
* 5 22232
+ 127 4983
+ 22233 22234
+ 9306 22235
+ 22231 22236
+ 9310 22237
+ 22238 17
= 22239 1
+ 22228 5
+ 64 22241
+ 22237 17
+ 9310 22243
+ 9310 1
= 22244 22245
= 22243 1
+ 22227 5
+ 9295 22248
+ 22236 17
+ 22231 22250
+ 22231 1
= 22251 22252
= 22250 1
+ 22226 5
+ 9304 22255
+ 22235 17
+ 9306 22257
+ 9306 1
= 22258 22259
= 22257 1
+ 22214 5
+ 22213 22262
+ 22234 17
+ 22233 22264
+ 22233 1
= 22265 22266
= 22264 1
+ 5 2028
+ 17 22269
+ 127 25
+ 17 128
= 22271 22272
spec 15985 5 15986
spec 22273 2028 22274
+ 2028 5
+ 17 22276
+ 4983 17
+ 127 22278
= 22279 128
+ 4983 1
+ 1 4983
= 22281 22282
spec 15 2028 2941
spec 22283 5 22284
refl 22277
law 22286
subst 22280 22276 22269 22285 22287
+ 22234 1
+ 127 22281
= 22289 22290
spec 16002 2028 16003
spec 22291 5 22292
subst 22268 22277 22270 22288 22293
subst 22268 22270 22215 22275 22294
refl 22263
law 22296
subst 22267 22262 22215 22295 22297
+ 22235 1
+ 22233 22289
= 22299 22300
* 142 3288
* 17 22302
+ 22303 5
+ 22304 1
+ 22303 8
= 22305 22306
all 22307
spec 23 22213 2941
spec 22308 22214 22309
spec 22301 5 22310
subst 22261 22263 22216 22298 22311
refl 22256
law 22313
subst 22260 22255 22216 22312 22314
+ 22236 1
+ 9306 22299
= 22316 22317
* 17 4246
+ 22319 5
+ 22320 1
+ 22319 8
= 22321 22322
all 22323
spec 23 9304 2941
spec 22324 22226 22325
spec 22318 5 22326
subst 22254 22256 22217 22315 22327
refl 22249
law 22329
subst 22253 22248 22217 22328 22330
+ 22237 1
+ 22231 22316
= 22332 22333
* 17 901
+ 22335 5
+ 22336 1
+ 22335 8
= 22337 22338
all 22339
spec 23 9295 2941
spec 22340 22227 22341
spec 22334 5 22342
subst 22247 22249 22218 22331 22343
refl 22242
law 22345
subst 22246 22241 22218 22344 22346
+ 22238 1
+ 9310 22332
= 22348 22349
+ 22276 1
+ 2028 8
= 22351 22352
all 22353
spec 23 64 2941
spec 22354 22228 22355
spec 22350 5 22356
subst 22240 22242 22219 22347 22357
= 22223 42
= 22222 1
+ 9304 17
+ 64 22361
* 22362 15934
+ 9306 127
+ 9310 22364
* 22365 15977
= 22366 1
+ 64 9295
+ 22368 22227
+ 9310 22231
+ 22370 1
+ 9310 22252
= 22371 22372
spec 22354 9295 22355
spec 22373 22227 22374
* 64 15934
* 22361 15934
+ 22376 22377
* 9310 15977
* 22364 15977
+ 22379 22380
= 22381 1
+ 22368 22377
+ 22370 22380
= 22384 22371
= 22380 1
+ 9304 22213
+ 22387 22214
+ 9306 22233
+ 22389 1
+ 9306 22266
= 22390 22391
spec 22324 22213 22325
spec 22392 22214 22393
* 9304 15934
* 17 15934
+ 22395 22396
* 9306 15977
* 127 15977
+ 22398 22399
= 22400 1
+ 22387 22396
+ 22389 22399
= 22403 22390
= 22399 1
+ 9850 2028
* 127 51
+ 22407 4983
= 22408 22282
refl 22406
law 22410
subst 22409 9850 17 9851 22411
* 127 328
+ 22407 370
= 22413 22414
* 142 8
+ 1806 1006
= 22416 22417
all 22418
spec 74 17 2941
spec 22419 51 22420
spec 22415 127 22421
subst 22405 22406 22214 22412 22422
refl 22402
law 22424
subst 22404 22396 22214 22423 22425
+ 1 22399
= 22400 22427
= 22398 1
* 9304 51
* 9304 127
+ 22430 22431
* 9306 51
* 9306 142
+ 22433 22434
= 22435 1
+ 9304 22431
+ 9306 22434
= 22438 22259
= 22434 1
* 2028 127
* 1 22441
* 4983 142
* 5 22443
= 22444 59
spec 10329 127 10330
refl 22442
law 22447
subst 22445 22441 22212 22446 22448
* 9306 1
* 5 10327
= 22450 22451
spec 85 2028 9314
spec 22452 127 22453
subst 22440 22442 22213 22449 22454
refl 22437
law 22456
subst 22439 22431 22213 22455 22457
+ 1 22434
= 22435 22459
spec 53 9304 2941
refl 22432
law 22462
subst 22460 22430 9304 22461 22463
subst 22436 22437 22387 22458 22464
* 9306 328
+ 22433 22450
= 22466 22467
* 22319 8
* 22319 5
* 22319 1
+ 22470 22471
= 22469 22472
all 22473
spec 74 9304 2941
spec 22474 51 22475
spec 22468 127 22476
subst 22429 22432 22387 22465 22477
refl 22397
law 22479
subst 22428 22395 22387 22478 22480
subst 22401 22402 22388 22426 22481
* 22364 1
+ 22450 370
= 22483 22484
* 22320 1
+ 22471 59
= 22486 22487
all 22488
spec 80 9304 2941
spec 22489 17 22490
spec 22485 15934 22491
subst 22386 22397 22388 22482 22492
subst 22386 22388 22227 22394 22493
refl 22383
law 22495
subst 22385 22377 22227 22494 22496
+ 1 22380
= 22381 22498
= 22379 1
* 64 51
* 64 127
+ 22501 22502
* 9310 51
* 9310 142
+ 22504 22505
= 22506 1
+ 64 22502
+ 9310 22505
= 22509 22245
spec 9313 127 9315
refl 22508
law 22512
subst 22510 22502 9295 22511 22513
+ 1 22505
= 22506 22515
spec 53 64 2941
refl 22503
law 22518
subst 22516 22501 64 22517 22519
subst 22507 22508 22368 22514 22520
* 9310 328
+ 22504 9311
= 22522 22523
* 2028 8
* 2028 5
+ 22526 10295
= 22525 22527
all 22528
spec 74 64 2941
spec 22529 51 22530
spec 22524 127 22531
subst 22500 22503 22368 22521 22532
refl 22378
law 22534
subst 22499 22376 22368 22533 22535
subst 22382 22383 22369 22497 22536
* 22365 1
+ 9311 22483
= 22538 22539
* 22276 1
+ 10295 59
= 22541 22542
all 22543
spec 80 64 2941
spec 22544 22361 22545
spec 22540 15934 22546
subst 22367 22378 22369 22537 22547
subst 22367 22369 22229 22375 22548
* 22362 412
* 22365 322
= 22551 22538
= 322 1
spec 12185 51 12186
= 1 15989
= 15989 1
= 21799 208
refl 15956
law 22558
subst 22557 10882 127 10884 22559
addS 127 0
law 22561
subst 22556 15956 412 22560 22562
refl 15953
law 22564
subst 22555 15953 412 22563 22565
subst 22553 15953 15934 22554 22566
refl 22550
law 22568
subst 22552 412 15934 22567 22569
* 1 322
= 22222 22571
= 22221 1
+ 64 9304
+ 22574 17
+ 9310 9306
+ 22576 1
+ 9310 22259
= 22577 22578
spec 22354 9304 22355
spec 22579 17 22580
= 22221 12592
= 22220 1
* 1 22269
* 5 25
+ 9310 59
= 22585 22586
spec 73 5 21682
spec 22587 2028 22588
= 22220 59
= 1901 1
= 1901 42
refl 554
law 22593
subst 22592 462 2028 9348 22594
subst 22591 22276 22269 22285 22595
refl 557
law 22597
subst 22590 554 22269 22596 22598
subst 22583 22584 22574 22589 22599
refl 558
law 22601
subst 22582 557 22574 22600 22602
subst 22573 22575 22362 22581 22603
refl 559
law 22605
subst 22572 558 22362 22604 22606
subst 22360 22550 22363 22570 22607
subst 22360 22363 22229 22549 22608
refl 560
law 22610
subst 22359 559 22229 22609 22611
subst 22225 22230 22219 22358 22612
subst 22224 560 22219 22613 22611
+ 22213 22269
+ 9304 22615
+ 9295 22616
+ 64 22617
+ 17 22618
+ 17 4983
+ 22233 22620
+ 9306 22621
+ 22231 22622
+ 9310 22623
+ 127 22624
= 22625 1
+ 17 22617
+ 64 22627
+ 127 22623
+ 9310 22629
= 22630 22245
= 22629 1
+ 17 22616
+ 9295 22633
+ 127 22622
+ 22231 22635
= 22636 22252
= 22635 1
+ 17 22615
+ 9304 22639
+ 127 22621
+ 9306 22641
= 22642 22259
= 22641 1
+ 22213 22270
+ 127 22620
+ 22233 22646
= 22647 22266
refl 22645
law 22649
subst 22648 22270 22215 22275 22650
+ 127 22266
+ 22233 128
= 22652 22653
spec 15985 22213 15986
spec 22654 22269 22655
subst 22644 22645 22216 22651 22656
refl 22640
law 22658
subst 22643 22639 22216 22657 22659
+ 127 22259
+ 9306 128
= 22661 22662
spec 15985 9304 15986
spec 22663 22615 22664
subst 22638 22640 22217 22660 22665
refl 22634
law 22667
subst 22637 22633 22217 22666 22668
+ 127 22252
+ 22231 128
= 22670 22671
spec 15985 9295 15986
spec 22672 22616 22673
subst 22632 22634 22218 22669 22674
refl 22628
law 22676
subst 22631 22627 22218 22675 22677
+ 127 22245
+ 9310 128
= 22679 22680
spec 15985 64 15986
spec 22681 22617 22682
subst 22626 22628 22219 22678 22683
= 22210 128
= 22209 1
+ 1 1155
+ 51 22687
* 22688 22269
+ 5 9353
+ 51 22690
* 22691 22620
= 22692 1
+ 9295 22387
+ 64 22694
+ 22269 22695
+ 22231 22389
+ 9310 22697
+ 22620 22698
= 22699 1
+ 22213 2028
+ 9304 22701
+ 9295 22702
+ 64 22703
+ 5 22704
+ 22233 4983
+ 9306 22706
+ 22231 22707
+ 9310 22708
+ 17 22709
= 22710 1
+ 5 22703
+ 64 22712
+ 17 22708
+ 9310 22714
= 22715 22245
= 22714 1
+ 5 22702
+ 9295 22718
+ 17 22707
+ 22231 22720
= 22721 22252
= 22720 1
+ 5 22701
+ 9304 22724
+ 17 22706
+ 9306 22726
= 22727 22259
+ 17 22266
+ 22233 25
= 22729 22730
spec 5778 22213 5779
spec 22731 2028 22732
refl 22725
law 22734
subst 22728 22724 22615 22733 22735
+ 17 22259
+ 9306 25
= 22737 22738
spec 5778 9304 5779
spec 22739 22701 22740
subst 22723 22725 22616 22736 22741
refl 22719
law 22743
subst 22722 22718 22616 22742 22744
+ 17 22252
+ 22231 25
= 22746 22747
spec 5778 9295 5779
spec 22748 22702 22749
subst 22717 22719 22617 22745 22750
refl 22713
law 22752
subst 22716 22712 22617 22751 22753
+ 17 22245
+ 9310 25
= 22755 22756
spec 5778 64 5779
spec 22757 22703 22758
subst 22711 22713 22618 22754 22759
+ 2028 22695
+ 5 22761
+ 4983 22698
+ 17 22763
= 22764 25
= 22763 1
+ 2028 22694
+ 64 22767
+ 4983 22697
+ 9310 22769
= 22770 22245
= 22769 1
+ 2028 22387
+ 9295 22773
+ 4983 22389
+ 22231 22775
= 22776 22252
= 22775 1
+ 2028 22213
+ 9304 22779
+ 4983 22233
+ 9306 22781
= 22782 22259
spec 22283 22213 22284
refl 22780
law 22785
subst 22783 22779 22701 22784 22786
+ 4983 22259
+ 9306 22281
= 22788 22789
+ 4246 8
+ 4246 1
+ 5 22792
= 22791 22793
all 22794
spec 34 2028 2941
spec 22795 9304 22796
spec 22790 22213 22797
subst 22778 22780 22702 22787 22798
refl 22774
law 22800
subst 22777 22773 22702 22799 22801
+ 4983 22252
+ 22231 22281
= 22803 22804
spec 22795 9295 22796
spec 22805 22387 22806
subst 22772 22774 22703 22802 22807
refl 22768
law 22809
subst 22771 22767 22703 22808 22810
+ 4983 22245
+ 9310 22281
= 22812 22813
spec 22795 64 22796
spec 22814 22694 22815
subst 22766 22768 22704 22811 22816
refl 22762
law 22818
subst 22765 22761 22704 22817 22819
+ 22620 1
+ 17 22281
= 22821 22822
spec 5904 2028 5905
spec 22823 22695 22824
subst 22700 22762 22705 22820 22825
subst 22700 22705 22618 22760 22826
* 51 22269
* 22687 22269
+ 22828 22829
* 51 22620
* 22690 22620
+ 22831 22832
= 22833 1
+ 22269 22829
+ 22620 22832
= 22836 22821
= 22832 1
+ 9295 22213
+ 22574 22839
+ 22231 22233
+ 22576 22841
= 22842 1
+ 9304 22839
+ 64 22844
+ 9306 22841
+ 9310 22846
= 22847 22245
+ 9306 22252
+ 22231 22259
= 22849 22850
+ 22319 1
+ 5 22852
= 22322 22853
all 22854
spec 34 9304 2941
spec 22855 9295 22856
spec 22851 22213 22857
refl 22845
law 22859
subst 22848 22844 22694 22858 22860
spec 22579 22839 22580
subst 22843 22845 22695 22861 22862
* 1155 22269
+ 22584 22864
* 5 22620
* 9353 22620
+ 22866 22867
= 22868 1
+ 22574 22864
+ 22576 22867
= 22871 22577
= 22867 1
* 1155 5
* 1155 2028
+ 22874 22875
* 9353 17
* 9353 4983
+ 22877 22878
= 22879 1
+ 9295 22875
+ 22231 22878
= 22882 22252
= 22878 1
* 127 2028
* 1 22885
* 142 4983
* 5 22887
= 22888 59
= 22887 1
* 462 127
* 1900 142
= 22892 5164
refl 22891
law 22894
subst 22893 462 2028 9348 22895
= 1 22892
* 142 370
= 10276 22898
spec 9373 17 9374
spec 22899 127 22900
subst 22897 22891 22885 22901 22895
subst 22890 22891 22441 22896 22902
subst 22890 22441 22212 22446 22903
refl 22886
law 22905
subst 22889 22885 22212 22904 22906
spec 9356 2028 9357
subst 22884 22886 22213 22907 22908
refl 22881
law 22910
subst 22883 22875 22213 22909 22911
+ 1 22878
= 22879 22913
= 22877 1
* 5 161
= 22916 59
refl 8335
law 22918
subst 22917 163 9285 15126 22919
spec 9356 5 9357
subst 22915 8335 9295 22920 22921
refl 22876
law 22923
subst 22914 22874 9295 22922 22924
subst 22880 22881 22839 22912 22925
* 9353 25
+ 22877 9354
= 22927 22928
* 2018 8
* 2018 5
* 2018 1
+ 22931 22932
= 22930 22933
all 22934
spec 74 1155 2941
spec 22935 5 22936
spec 22929 2028 22937
subst 22873 22876 22839 22926 22938
refl 22870
law 22940
subst 22872 22864 22839 22939 22941
+ 1 22867
= 22868 22943
refl 22865
law 22945
subst 22944 22584 22574 22589 22946
subst 22869 22870 22840 22942 22947
* 22690 1
+ 59 9354
= 22949 22950
spec 79 1155 21708
spec 22951 22269 22952
subst 22838 22865 22840 22948 22953
subst 22838 22840 22695 22863 22954
refl 22835
law 22956
subst 22837 22829 22695 22955 22957
+ 1 22832
= 22833 22959
= 22831 1
* 51 2028
+ 251 22962
* 51 4983
+ 3315 22964
= 22965 1
+ 5 22962
+ 17 22964
= 22968 25
spec 56 2028 2941
refl 22967
law 22971
subst 22969 22962 2028 22970 22972
+ 1 22964
= 22965 22974
refl 22963
law 22976
subst 22975 251 5 5811 22977
subst 22966 22967 22269 22973 22978
* 51 25
+ 3315 55
= 22980 22981
spec 5828 5 5829
spec 22982 2028 22983
subst 22961 22963 22269 22979 22984
refl 22830
law 22986
subst 22960 22828 22269 22985 22987
subst 22834 22835 22696 22958 22988
* 22691 1
+ 55 22949
= 22990 22991
spec 3340 22687 3341
spec 22992 22269 22993
subst 22693 22830 22696 22989 22994
subst 22693 22696 22618 22827 22995
* 22688 554
* 22691 1901
= 22998 22990
refl 22997
law 23000
subst 22999 554 22269 22596 23001
* 1 1901
= 22209 23003
= 770 1
+ 22687 51
+ 22690 51
= 23007 1
+ 51 1155
+ 1 23009
+ 5 328
= 23011 5788
spec 34 1 2941
spec 33 51 23013
spec 23012 1155 23014
+ 1155 51
+ 1 23016
+ 9353 51
+ 5 23018
= 23019 8
+ 9353 1
+ 1 9353
= 23021 23022
spec 15 1155 2941
spec 23023 51 23024
refl 23017
law 23026
subst 23020 23016 23009 23025 23027
+ 22690 1
+ 5 23021
= 23029 23030
spec 22 1155 21580
spec 23031 51 23032
subst 23008 23017 23010 23028 23033
subst 23008 23010 22688 23015 23034
s 22687
= 1 23007
+ 22687 0
s 23038
+ 22690 0
s 23040
= 23041 208
add0 22687
law 23043
refl 23039
law 23045
subst 23042 23038 22687 23044 23046
addS 22687 0
law 23048
subst 23008 23039 23036 23047 23049
refl 23006
law 23051
subst 23037 23006 23036 23050 23052
= 770 208
= 672 1
* 15934 1
* 15977 5
= 23057 1
+ 55 370
+ 251 1806
= 23060 1
+ 1 370
+ 5 1806
= 23063 8
refl 23062
law 23065
subst 23064 370 1155 9362 23066
+ 1 1806
= 23060 23068
refl 23059
law 23070
subst 23069 55 1 4468 23071
subst 23061 23062 22687 23067 23072
* 15977 1
+ 55 1006
= 23074 23075
spec 3340 127 3341
spec 23076 1 23077
subst 23058 23059 22687 23073 23078
= 672 64
refl 417
law 23081
subst 23080 412 15934 22567 23082
subst 23055 23056 22687 23079 23083
refl 553
law 23085
subst 23054 417 22687 23084 23086
subst 23005 23036 23006 23053 23087
subst 23005 23006 22688 23035 23088
refl 555
law 23090
subst 23004 553 22688 23089 23091
subst 22686 22997 22689 23002 23092
subst 22686 22689 22618 22996 23093
refl 556
law 23095
subst 22685 555 22618 23094 23096
subst 22211 22619 22219 22684 23097
subst 22211 22219 560 22614 23098
gen 23099
gen 23100
gen 23101
gen 23102
mp 565 22208 23103
intro 23104
imp 532 21024
all 23106
imp 23107 89
all 23108
imp 23109 89
imp 219 23110
all 23111
spec 23111 1 2941
mp 107 23113 17626
intro 23114
imp 416 21024
all 23116
imp 23117 89
all 23118
imp 23119 89
imp 349 23120
imp 23111 23121
all 23122
imp 17391 543
all 23124
imp 23125 89
all 23126
imp 23127 89
imp 112 23128
ind 23111
s 11408
* 23131 1
* 271 0
s 23133
= 23132 23134
imp 23135 89
all 23136
imp 23137 89
imp 17391 23138
all 23139
spec 23126 0 2941
mp 23140 23141 17406
intro 23142
intro 23143
mp 23129 23130 23144
spec 20270 5 20271
mp 117 23146 20273
mp 349 23147 2941
mp 219 2941 23148
* 19766 17
s 23150
= 21034 23151
imp 23152 89
all 23153
imp 23154 89
imp 10477 23155
all 23156
imp 23157 89
all 23158
imp 23159 89
* 493 5
= 23161 21220
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
* 623 5
= 23168 21231
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 1868 23175
imp 21167 23176
imp 19764 23177
imp 10542 23178
imp 11399 3244
imp 361 23180
all 23181
* 789 5
s 21256
= 23183 23184
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 349 23191
imp 10464 23192
imp 23182 23193
imp 10571 23194
all 23195
imp 477 2117
imp 361 23197
all 23198
* 822 5
* 19057 1
s 23201
= 23200 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 349 23209
imp 488 23210
imp 23199 23211
imp 8989 23212
all 23213
all 23214
spec 509 127 2941
spec 23215 17 23216
spec 23196 17 23217
spec 23179 5 23218
mp 473 23219 2941
mp 484 23220 2941
spec 107 17 2941
mp 10362 23221 23222
mp 844 23223 2941
* 21361 17
s 23225
= 21389 23226
imp 23227 89
all 23228
imp 23229 89
imp 13580 23230
all 23231
imp 23232 89
all 23233
imp 23234 89
= 7 893
imp 23236 89
all 23237
imp 23238 89
* 20023 1
* 20054 17
s 23241
= 23240 23242
imp 23243 89
all 23244
imp 23245 89
imp 23239 23246
all 23247
imp 23248 89
all 23249
imp 23250 89
* 142 23226
+ 23252 17
* 21361 23253
s 23254
= 21389 23255
imp 23256 89
all 23257
imp 23258 89
imp 13580 23259
all 23260
* 17 21220
+ 23262 1
spec 23249 23263 2941
* 822 1
= 23265 5
imp 23266 89
all 23267
imp 23268 89
s 21462
* 21083 23270
* 127 23270
+ 23272 5
* 19766 23273
s 23274
= 1 23255
* 21361 1
s 23277
* 142 23278
+ 23279 1
* 21361 23280
s 23281
* 21363 23278
= 23282 23283
* 20054 1
s 23285
* 5 23286
+ 23287 1
* 20054 23288
s 23289
* 20054 5
s 23291
* 23292 23286
= 23290 23293
all 23294
spec 520 19766 2941
spec 23295 127 23296
spec 23284 5 23297
refl 23275
law 23299
subst 23276 23275 23271 23298 23300
imp 3193 89
* 21363 23226
= 21389 23303
imp 23304 89
all 23305
imp 23306 89
* 20054 285
s 23308
= 23265 23309
imp 23310 89
all 23311
imp 23312 89
* 23309 5
= 23265 23314
imp 23315 89
all 23316
imp 23317 89
imp 23313 23318
= 21313 17
imp 23320 89
all 23321
imp 23322 89
= 21313 69
imp 23324 89
all 23325
imp 23326 89
imp 23323 23327
all 23328
* 208 621
s 23330
spec 381 23331 2941
spec 23329 21083 23332
spec 23319 23270 23333
= 23240 23309
imp 23335 89
all 23336
imp 23337 89
imp 10936 23338
spec 23339 1 2941
spec 225 1 2941
spec 224 142 23341
spec 246 142 4528
mp 13580 23343 2941
mp 13721 23342 23344
mp 23302 23345 2941
mp 1909 23340 23346
mp 21393 23334 23347
mp 23307 2941 23348
intro 23349
* 20054 127
s 23351
* 23309 23352
= 23240 23353
imp 23354 89
all 23355
imp 23356 89
subst 2612 1 142 2941 4773
* 893 794
s 23359
* 23360 1
= 23361 5
imp 23362 89
all 23363
imp 23364 89
* 23270 21083
= 1 23303
* 21363 1
* 1 21363
= 23368 23369
spec 66 21083 2941
spec 23370 23270 23371
refl 23271
law 23373
subst 23367 23271 23366 23372 23374
* 19027 1
= 23376 23226
imp 23377 89
all 23378
imp 23379 89
= 23361 23352
imp 23381 89
all 23382
imp 23383 89
* 23352 5
= 23361 23385
imp 23386 89
all 23387
imp 23388 89
imp 23384 23389
* 1360 827
s 23391
* 23392 1
= 23393 17
imp 23394 89
all 23395
imp 23396 89
= 23393 69
imp 23398 89
all 23399
imp 23400 89
imp 23397 23401
all 23402
spec 381 18998 2941
spec 23403 23270 23404
spec 23390 21083 23405
* 18998 17
= 23407 23270
spec 23378 17 2941
mp 23408 23409 2941
intro 23410
mp 23380 23406 23411
subst 23365 23366 23271 23375 23412
subst 23357 142 1 23358 23413
mp 23307 2941 23414
intro 23415
mp 23302 23350 23416
intro 23417
dne 23418
subst 23269 23271 23275 23301 23419
intro 23420
gen 23421
mp 23261 23264 23422
intro 23423
mp 23251 2941 23424
intro 23425
gen 23426
mp 23164 2941 23427
intro 23428
dne 23429
mp 23235 2941 23430
intro 23431
gen 23432
mp 23167 23224 23433
intro 23434
dne 23435
mp 23160 2941 23436
intro 23437
gen 23438
mp 23109 23149 23439
intro 23440
dne 23441
intro 23442
intro 23443
gen 23444
mp 23123 23145 23445
mp 23112 23115 23446
intro 23447
intro 23448
gen 23449
gen 23450
mp 552 23105 23451
intro 23452
s 163
* 17 23454
+ 23455 5
* 127 23456
s 23457
= 23458 1
* 5 2569
* 1 23460
+ 1443 9310
+ 23461 23462
+ 51 23463
s 462
* 23465 23454
= 1 23466
= 23466 1
+ 51 9310
+ 51 1443
* 23469 23470
+ 51 2028
+ 51 9285
* 23472 23473
= 23474 1
+ 23461 9310
+ 23470 23476
* 5 22212
+ 23478 2028
+ 23473 23479
= 23480 1
+ 1443 23476
+ 51 23482
+ 9285 23479
+ 51 23484
= 23485 328
+ 23478 1
+ 9285 23487
+ 9285 1
+ 23478 23489
= 23488 23490
+ 2023 8
+ 2023 1
+ 5 23493
= 23492 23494
all 23495
spec 34 1443 2941
spec 23496 23461 23497
spec 23491 9310 23498
refl 23483
law 23500
subst 23486 23482 23463 23499 23501
+ 23473 1
+ 51 23489
= 23503 23504
spec 5790 1443 5791
spec 23505 23476 23506
subst 23481 23483 23464 23502 23507
* 51 23470
* 9310 23470
+ 23509 23510
* 51 23473
* 2028 23473
+ 23512 23513
= 23514 1
+ 23470 23510
+ 23473 23513
= 23517 23503
= 23513 1
+ 9310 23461
+ 2028 1
+ 1 2028
= 23521 23522
spec 15 9310 2941
spec 23523 23461 23524
* 9310 1443
+ 22504 23526
* 2028 51
* 2028 9285
+ 23528 23529
= 23530 1
+ 9310 23526
+ 2028 23529
= 23533 23521
= 23529 1
* 1 2569
* 5 23536
* 5 2858
* 17 23538
= 23539 1
* 64 2569
spec 9313 2569 9315
* 59 2569
* 69 2858
* 1 2858
= 23544 23545
refl 23543
law 23547
subst 23546 59 64 9323 23548
= 1 23544
spec 84 2569 9333
subst 23550 23543 23537 23551 23548
subst 23540 23543 23541 23549 23552
subst 23540 23541 23461 23542 23553
* 17 1443
* 5 23555
* 127 9285
* 17 23557
= 23558 70
= 23557 1
* 1443 17
spec 10304 17 10305
* 70 17
* 163 127
= 23564 1155
refl 23563
law 23566
subst 23565 70 1443 9937 23567
= 1 23564
spec 9330 17 10316
subst 23569 23563 23555 23570 23567
subst 23560 23563 23561 23568 23571
subst 23560 23561 23536 23562 23572
refl 23556
law 23574
subst 23559 23555 23536 23573 23575
spec 12317 1443 12318
subst 23535 23556 23537 23576 23577
subst 23535 23537 23461 23554 23578
refl 23532
law 23580
subst 23534 23526 23461 23579 23581
+ 1 23529
= 23530 23583
spec 53 9310 2941
refl 23527
law 23586
subst 23584 22504 9310 23585 23587
subst 23531 23532 23520 23582 23588
* 2028 328
+ 23528 10295
= 23590 23591
* 4983 8
+ 10296 10327
= 23593 23594
all 23595
spec 74 9310 2941
spec 23596 51 23597
spec 23592 1443 23598
subst 23519 23527 23520 23589 23599
subst 23519 23520 23476 23525 23600
refl 23516
law 23602
subst 23518 23510 23476 23601 23603
+ 1 23513
= 23514 23605
= 23512 1
* 51 1443
+ 5804 23608
* 51 9285
+ 5804 23610
= 23611 1
+ 51 23608
+ 51 23610
= 23614 328
spec 56 1443 2941
refl 23613
law 23617
subst 23615 23608 1443 23616 23618
+ 1 23610
= 23611 23620
refl 23609
law 23622
subst 23621 5804 51 5817 23623
subst 23612 23613 23470 23619 23624
spec 5824 1443 5830
subst 23607 23609 23470 23625 23626
refl 23511
law 23628
subst 23606 23509 23470 23627 23629
subst 23515 23516 23477 23604 23630
* 23472 1
+ 55 10295
= 23632 23633
spec 3340 9310 3341
spec 23634 23470 23635
subst 23475 23511 23477 23631 23636
subst 23475 23477 23464 23508 23637
* 23469 511
* 23472 23454
= 23640 23632
= 23454 1
+ 1443 51
+ 1 9285
= 23489 23644
spec 15 1443 2941
spec 23645 51 23646
s 1443
+ 9285 51
= 1 23649
= 23649 1
+ 1443 0
s 23652
+ 9285 0
s 23654
= 23655 208
add0 1443
law 23657
refl 23653
law 23659
subst 23656 23652 1443 23658 23660
addS 1443 0
law 23662
subst 23651 23653 23648 23661 23663
refl 23643
law 23665
subst 23650 23643 23648 23664 23666
= 23454 208
refl 511
law 23669
subst 23668 70 1443 9937 23670
subst 23642 23648 23643 23667 23671
subst 23642 23643 23470 23647 23672
refl 23639
law 23674
subst 23641 511 23470 23673 23675
* 1 23454
= 23466 23677
= 23465 1
+ 9310 51
spec 23523 51 23524
s 9310
+ 2028 51
= 1 23683
= 23683 1
+ 9310 0
s 23686
+ 2028 0
s 23688
= 23689 208
add0 9310
law 23691
refl 23687
law 23693
subst 23690 23686 9310 23692 23694
addS 9310 0
law 23696
subst 23685 23687 23682 23695 23697
refl 23680
law 23699
subst 23684 23680 23682 23698 23700
= 23465 208
refl 516
law 23703
subst 23702 69 9310 9822 23704
subst 23679 23682 23680 23701 23705
subst 23679 23680 23469 23681 23706
refl 517
law 23708
subst 23678 516 23469 23707 23709
subst 23468 23639 23471 23676 23710
subst 23468 23471 23464 23638 23711
subst 23467 517 23464 23712 23709
+ 23463 51
+ 9285 2028
+ 23478 23715
+ 23716 51
= 23717 1
+ 51 23462
+ 23461 23719
+ 23478 328
+ 51 23487
= 23721 23722
* 17 22232
+ 23724 8
+ 23724 1
+ 5 23726
= 23725 23727
all 23728
spec 34 23461 2941
spec 23729 51 23730
spec 23723 23462 23731
+ 23462 51
+ 23461 23733
+ 23715 51
+ 23478 23735
= 23736 23487
= 23735 1
+ 1443 23469
+ 9285 328
= 23740 23504
spec 23496 51 23497
spec 23741 9310 23742
+ 1443 23680
+ 9285 23683
= 23745 23489
refl 23744
law 23747
subst 23746 23680 23469 23681 23748
+ 23715 1
+ 9285 23521
= 23750 23751
+ 2023 5
+ 23753 1
= 23754 23492
all 23755
spec 23 1443 2941
spec 23756 9310 23757
spec 23752 51 23758
subst 23738 23744 23739 23749 23759
subst 23738 23739 23719 23743 23760
refl 23734
law 23762
subst 23737 23733 23719 23761 23763
+ 23716 1
+ 23478 23750
= 23765 23766
+ 23724 5
+ 23768 1
= 23769 23725
all 23770
spec 23 23461 2941
spec 23771 23462 23772
spec 23767 51 23773
subst 23718 23734 23720 23764 23774
subst 23718 23720 23464 23732 23775
s 23463
= 1 23717
+ 23463 0
s 23779
+ 23716 0
s 23781
= 23782 208
add0 23463
law 23784
refl 23780
law 23786
subst 23783 23779 23463 23785 23787
addS 23463 0
law 23789
subst 23718 23780 23777 23788 23790
refl 23714
law 23792
subst 23778 23714 23777 23791 23793
= 23458 208
= 23457 1
* 1 9310
+ 23797 5
+ 1 23798
* 17 23799
+ 9301 17
+ 5 23801
* 127 23802
= 23803 1
* 17 23798
+ 70 23805
* 127 23801
+ 163 23807
= 23808 1
+ 1443 23805
+ 9285 23807
= 23811 23489
= 23807 1
* 17 23797
+ 23814 69
* 127 9301
+ 23816 462
= 23817 1
+ 23461 69
+ 23478 462
= 23820 23487
refl 23819
law 23822
subst 23821 69 9310 9822 23823
+ 1 462
= 23817 23825
= 23816 1
* 17 9310
* 1 23828
* 5 22885
= 23830 59
= 22885 1
* 9310 17
spec 12317 17 12318
* 69 17
= 22891 1155
refl 23835
law 23837
subst 23836 69 9310 9822 23838
= 1 22891
spec 12327 17 12328
subst 23840 23835 23828 23841 23838
subst 23832 23835 23833 23839 23842
subst 23832 23833 23460 23834 23843
refl 23829
law 23845
subst 23831 23828 23460 23844 23846
* 1443 9310
spec 10304 9310 10305
* 70 9310
* 163 2028
= 23851 9304
refl 23850
law 23853
subst 23852 70 1443 9937 23854
= 1 23851
spec 9330 9310 10316
subst 23856 23850 23814 23857 23854
subst 23827 23850 23848 23855 23858
subst 23827 23848 23829 23849 23859
subst 23827 23829 23461 23847 23860
refl 23815
law 23862
subst 23826 23814 23461 23861 23863
subst 23818 23819 23476 23824 23864
+ 9301 1
* 127 23866
+ 23816 370
= 23867 23868
spec 22419 23797 22420
spec 23869 5 23870
subst 23813 23815 23476 23865 23871
refl 23810
law 23873
subst 23812 23805 23476 23872 23874
+ 1 23807
= 23808 23876
refl 23806
law 23878
subst 23877 70 1443 9937 23879
subst 23809 23810 23482 23875 23880
spec 22419 1 22420
spec 21645 23798 23882
subst 23804 23806 23482 23881 23883
subst 23804 23482 23463 23499 23884
= 23457 370
= 23456 1
+ 23798 1
+ 23801 5
= 23889 1
+ 23797 13
+ 9301 8
+ 5 23866
= 23892 23893
* 17 4983
+ 23895 8
+ 23895 1
+ 5 23897
= 23896 23898
all 23899
spec 34 23797 2941
spec 23900 1 23901
spec 23894 5 23902
+ 23797 8
+ 9301 18
= 23905 23866
refl 23904
law 23907
subst 23906 8 13 13032 23908
+ 23801 1
+ 9301 25
= 23910 23911
+ 23895 5
+ 23913 1
= 23914 23896
all 23915
spec 23 23797 2941
spec 23916 5 23917
spec 23912 1 23918
subst 23890 23904 23891 23909 23919
subst 23890 23891 23799 23903 23920
= 23456 13
= 23455 1
* 5 23470
* 17 23473
= 23925 1
+ 5 23797
spec 5850 23797 5851
* 5 1443
+ 21630 23929
* 17 9285
+ 9850 23931
= 23932 1
+ 5 23929
+ 17 23931
= 23935 25
= 23931 1
* 64 17
spec 9313 17 9315
* 59 17
* 69 127
= 23941 1155
refl 23940
law 23943
subst 23942 59 64 9323 23944
= 1 23941
spec 84 17 9333
subst 23946 23940 23929 23947 23944
subst 23937 23940 23938 23945 23948
subst 23937 23938 23797 23939 23949
refl 23934
law 23951
subst 23936 23929 23797 23950 23952
+ 1 23931
= 23932 23954
refl 23930
law 23956
subst 23955 21630 5 15671 23957
subst 23933 23934 23927 23953 23958
spec 21661 1443 21662
subst 23926 23930 23927 23959 23960
subst 23926 23927 23798 23928 23961
= 23455 70
refl 512
law 23964
subst 23963 511 23470 23673 23965
subst 23923 23924 23798 23962 23966
refl 513
law 23968
subst 23922 512 23798 23967 23969
subst 23887 23888 23799 23921 23970
refl 514
law 23972
subst 23886 513 23799 23971 23973
subst 23796 23800 23463 23885 23974
refl 515
law 23976
subst 23795 514 23463 23975 23977
subst 23459 23777 23714 23794 23978
subst 23459 23714 23464 23776 23979
subst 23459 23464 517 23713 23980
gen 23981
gen 23982
gen 23983
mp 521 23453 23984
intro 23985
* 18382 5
* 18998 1
s 23988
= 23987 23989
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
all 23994
imp 23995 89
= 58 285
imp 23997 89
all 23998
spec 19763 208 2941
spec 356 1 2941
mp 356 24000 24001
= 128 142
imp 24003 89
all 24004
imp 24005 89
spec 10484 127 10493
+ 208 5
= 24008 17
spec 530 5 2941
+ 6 17
= 24011 1
+ 51 13
+ 183 5
= 1 24014
= 24014 1
+ 5761 5
= 24017 1
+ 51 18
= 24019 328
refl 5788
law 24021
subst 24020 8 13 13032 24022
spec 5786 1 5792
subst 24018 5788 24013 24023 24024
= 24014 13
refl 7
law 24027
subst 24026 6 3336 5872 24028
subst 24016 5787 24013 24025 24029
subst 24015 7 24013 24030 24028
+ 328 5
spec 5790 1 5791
spec 5789 5 24033
= 24011 42
refl 24008
law 24036
subst 24035 208 328 17543 24037
subst 24012 24032 24013 24034 24038
subst 24012 24013 7 24031 24039
subst 24012 7 17 2941 24040
mp 24009 24010 24041
intro 24042
mp 532 24007 24043
mp 24006 24044 2941
mp 1868 24002 24045
* 19905 5
s 23376
= 24047 24048
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
* 18382 1
* 18381 18381
* 18381 24057
s 24058
= 24056 24059
imp 24060 89
all 24061
= 328 18381
imp 24063 89
all 24064
imp 24065 89
spec 460 489 2941
= 328 672
imp 24068 89
all 24069
imp 24070 89
imp 361 24071
imp 11343 24072
spec 368 183 2941
spec 24073 285 24074
mp 11339 24075 21198
mp 10571 24076 2941
mp 24066 24067 24077
* 667 794
s 24079
* 24080 5
s 23361
= 24081 24082
imp 24083 89
all 24084
imp 24085 89
imp 24086 89
all 24087
imp 24088 89
* 322 17
* 322 19904
* 24090 24091
+ 24092 5
* 19905 24093
= 24094 24048
imp 24095 89
all 24096
imp 24097 89
* 412 18381
* 11435 24099
+ 24100 1
spec 24087 24101 2941
* 18382 24101
* 18998 24100
s 24104
= 24103 24105
spec 24096 24100 2941
= 24094 1
* 18382 24100
+ 24109 24056
* 19905 24092
+ 24111 24047
= 24112 1
+ 24109 24059
* 19904 19904
* 19904 24115
s 24116
+ 24111 24117
= 24118 1
* 622 24100
s 24120
+ 24109 24121
* 18936 24092
s 24123
+ 24111 24124
= 24125 1
+ 18382 622
* 24127 24100
s 24128
+ 19905 18936
* 24130 24092
s 24131
* 1 24092
s 24133
= 24132 24134
= 1 19027
= 19027 1
+ 412 183
* 24138 621
s 24139
+ 322 412
* 24141 628
s 24142
= 24143 1
+ 18381 622
s 24145
= 1 24130
+ 19905 1
+ 19904 1
s 24149
= 24148 24150
spec 11 18381 2941
spec 24151 622 24152
refl 24127
law 24154
subst 24147 24127 24146 24153 24155
= 24143 208
* 24141 1
+ 675 417
= 24158 24159
+ 667 5
* 24161 1
+ 20488 59
= 24162 24163
all 24164
spec 80 412 2941
spec 24165 183 24166
spec 24160 621 24167
refl 24140
law 24169
subst 24157 24139 24145 24168 24170
subst 24144 24146 24127 24156 24171
s 12196
= 19027 24173
+ 412 17
s 24175
= 1 24141
addS 412 17
law 24178
refl 24138
law 24180
subst 24177 24138 24176 24179 24181
= 667 208
+ 322 127
= 1 24184
refl 24175
law 24186
subst 24185 24175 142 2941 24187
refl 322
law 24189
subst 24183 142 24175 24188 24190
subst 21795 24176 24138 24182 24191
refl 18998
law 24193
subst 24174 322 24138 24192 24194
subst 24137 24140 24127 24172 24195
subst 24136 18998 24127 24196 24194
refl 24129
law 24198
subst 24135 24127 18998 24197 24199
+ 24109 24120
s 24201
+ 24111 24123
s 24203
= 24204 208
= 1 24131
* 24130 1
* 19905 1
* 18936 1
+ 24208 24209
= 24207 24210
+ 24080 5
* 24212 1
* 24080 1
+ 24214 59
= 24213 24215
all 24216
spec 80 18382 2941
spec 24217 622 24218
spec 24211 24100 24219
refl 24128
law 24221
subst 24206 24128 24201 24220 24222
refl 24202
law 24224
subst 24205 24201 24128 24223 24225
addS 24109 24120
law 24227
subst 24126 24202 24129 24226 24228
subst 24126 24129 24105 24200 24229
+ 24111 208
= 24118 24231
= 1 24123
= 24123 1
* 183 11435
* 621 24099
* 24235 24236
* 628 24091
* 1 24238
= 24239 24116
* 412 24090
= 1 24241
= 24241 1
* 412 11420
* 412 17
* 322 24245
= 24246 675
refl 24244
law 24248
subst 24247 11420 621 2941 24249
+ 9301 9285
+ 9310 24251
+ 5 24252
= 1 24246
= 24246 1
+ 5 9310
* 15934 24256
* 15977 22214
= 24258 1
+ 24256 24251
+ 22214 1
+ 17 23521
= 24261 24262
spec 5904 9310 5905
spec 24263 24251 24264
* 51 24256
* 127 24256
+ 24266 24267
* 51 22214
* 142 22214
+ 24269 24270
= 24271 1
+ 24256 24267
+ 22214 24270
= 24274 24261
= 24270 1
+ 9285 9301
+ 1 2023
= 23493 24278
spec 15 9285 2941
spec 24279 9301 24280
* 127 9310
+ 163 24282
* 142 2028
+ 161 24284
= 24285 1
+ 9285 24282
+ 2023 24284
= 24288 23493
= 24284 1
* 5 462
* 17 1900
= 24292 70
refl 24291
law 24294
subst 24293 462 2028 9348 24295
* 9285 17
spec 9386 17 9387
* 163 17
* 161 127
= 24300 1155
refl 24299
law 24302
subst 24301 163 9285 15126 24303
= 1 24300
spec 15132 17 15133
subst 24305 24299 24282 24306 24303
subst 24290 24299 24297 24304 24307
subst 24290 24297 24291 24298 24308
subst 24290 24291 9301 24296 24309
refl 24287
law 24311
subst 24289 24282 9301 24310 24312
+ 1 24284
= 24285 24314
refl 24283
law 24316
subst 24315 163 9285 15126 24317
subst 24286 24287 24277 24313 24318
* 142 25
+ 161 1006
= 24320 24321
* 285 8
+ 1774 1347
= 24323 24324
all 24325
spec 74 127 2941
spec 24326 5 24327
spec 24322 9310 24328
subst 24276 24283 24277 24319 24329
subst 24276 24277 24251 24281 24330
refl 24273
law 24332
subst 24275 24267 24251 24331 24333
+ 1 24270
= 24271 24335
= 24269 1
* 51 9310
+ 251 24338
+ 3315 22962
= 24340 1
+ 5 24338
+ 17 22962
= 24343 25
spec 56 9310 2941
refl 24342
law 24346
subst 24344 24338 9310 24345 24347
+ 1 22962
= 24340 24349
refl 24339
law 24351
subst 24350 251 5 5811 24352
subst 24341 24342 24256 24348 24353
spec 22982 9310 22983
subst 24337 24339 24256 24354 24355
refl 24268
law 24357
subst 24336 24266 24256 24356 24358
subst 24272 24273 24260 24334 24359
spec 23076 24256 23077
subst 24259 24268 24260 24360 24361
subst 24259 24260 24253 24265 24362
* 15934 11420
* 15977 24245
= 24365 23074
= 24245 1
* 5761 5
* 15934 17
= 24369 1
+ 251 69
+ 3315 462
= 24372 1
+ 5 69
+ 17 462
= 24375 25
refl 24374
law 24377
subst 24376 69 9310 9822 24378
= 24372 23825
refl 24371
law 24381
subst 24380 251 5 5811 24382
subst 24373 24374 24256 24379 24383
= 23056 23059
spec 3340 17 3341
spec 24385 5 24386
subst 24370 24371 24256 24384 24387
= 24245 1443
refl 11420
law 24390
subst 24389 183 5761 15967 24391
subst 24367 24368 24256 24388 24392
refl 24364
law 24394
subst 24366 11420 24256 24393 24395
* 1 24245
= 24246 24397
subst 24398 412 15934 22567 24249
subst 24255 24364 24257 24396 24399
subst 24255 24257 24253 24363 24400
subst 24254 24244 24253 24401 24249
+ 5 9285
* 5761 24403
+ 17 2023
* 15934 24405
= 24406 1
+ 9310 9301
+ 24403 24408
+ 2028 23895
+ 24405 24410
= 24411 1
+ 9285 24408
+ 5 24413
+ 2023 24410
+ 17 24415
= 24416 25
= 24415 1
+ 9310 24277
+ 2023 23895
+ 2028 24420
= 24421 23521
refl 24419
law 24423
subst 24422 24277 24251 24281 24424
+ 2023 23521
+ 2028 23493
= 24426 24427
+ 901 8
+ 901 1
+ 5 24430
= 24429 24431
all 24432
spec 34 9285 2941
spec 24433 9310 24434
spec 24428 9301 24435
subst 24418 24419 24252 24425 24436
refl 24414
law 24438
subst 24417 24413 24252 24437 24439
+ 24405 1
+ 17 23493
= 24441 24442
spec 5904 9285 5905
spec 24443 24408 24444
subst 24412 24414 24253 24440 24445
* 51 24403
* 17 24403
+ 24447 24448
* 51 24405
* 127 24405
+ 24450 24451
= 24452 1
+ 24403 24448
+ 24405 24451
= 24455 24441
= 24451 1
+ 69 23931
* 127 2023
+ 462 24459
= 24460 1
+ 9310 23931
+ 2028 24459
= 24463 23521
= 24459 1
* 9310 127
spec 12317 127 12318
* 462 142
= 24468 5164
refl 23941
law 24470
subst 24469 69 9310 9822 24471
= 1 24468
spec 12327 127 12328
subst 24473 23941 23931 24474 24471
subst 24465 23941 24466 24472 24475
subst 24465 24466 9301 24467 24476
refl 24462
law 24478
subst 24464 23931 9301 24477 24479
+ 1 24459
= 24460 24481
refl 24458
law 24483
subst 24482 69 9310 9822 24484
subst 24461 24462 24408 24480 24485
* 127 25
+ 462 370
= 24487 24488
spec 22419 5 22420
spec 24489 9285 24490
subst 24457 24458 24408 24486 24491
refl 24454
law 24493
subst 24456 24448 24408 24492 24494
+ 1 24451
= 24452 24496
= 24450 1
+ 251 23610
* 51 2023
+ 3315 24500
= 24501 1
+ 5 23610
+ 17 24500
= 24504 25
spec 56 9285 2941
refl 24503
law 24507
subst 24505 23610 9285 24506 24508
+ 1 24500
= 24501 24510
refl 24499
law 24512
subst 24511 251 5 5811 24513
subst 24502 24503 24403 24509 24514
spec 22982 9285 22983
subst 24498 24499 24403 24515 24516
refl 24449
law 24518
subst 24497 24447 24403 24517 24519
subst 24453 24454 24409 24495 24520
spec 24385 24403 24386
subst 24407 24449 24409 24521 24522
subst 24407 24409 24253 24446 24523
* 5761 11435
* 15934 24090
= 24526 23056
= 24090 1
* 15934 5
* 15977 17
= 24530 1
+ 251 163
+ 3315 161
= 24533 1
+ 5 163
+ 17 161
= 24536 25
refl 24535
law 24538
subst 24537 163 9285 15126 24539
+ 1 161
= 24533 24541
refl 24532
law 24543
subst 24542 251 5 5811 24544
subst 24534 24535 24403 24540 24545
spec 23076 5 23077
subst 24531 24532 24403 24546 24547
= 24090 1443
refl 11435
law 24550
subst 24549 412 15934 22567 24551
subst 24528 24529 24403 24548 24552
refl 24525
law 24554
subst 24527 11435 24403 24553 24555
* 1 24090
= 24241 24557
refl 24235
law 24559
subst 24558 183 5761 15967 24560
subst 24243 24525 24404 24556 24561
subst 24243 24404 24253 24524 24562
subst 24243 24253 24244 24402 24563
subst 24243 24244 18381 24250 24564
subst 24242 24235 18381 24565 24560
* 19904 1
= 24567 24116
= 1 24238
= 24238 1
* 621 412
* 24571 18381
* 628 322
* 24573 19904
* 1 19904
= 24574 24575
spec 12197 412 12198
refl 24572
law 24578
subst 24576 24571 18381 24577 24579
= 1 24574
* 24573 1
* 628 675
= 24582 24583
spec 12220 412 12221
spec 24584 18381 24585
subst 24581 24572 24236 24586 24579
subst 24570 24572 24057 24580 24587
refl 24236
law 24589
subst 24569 24236 24057 24588 24590
refl 24058
law 24592
subst 24568 24057 24236 24591 24593
subst 24240 18381 24235 24566 24594
* 24090 1
* 18936 24596
* 24241 2172
= 24597 24598
* 18982 59
* 672 2449
= 24600 24601
all 24602
* 16592 59
* 967 70
= 24604 24605
all 24606
all 24607
spec 468 183 2941
spec 24608 621 24609
spec 24603 11435 24610
spec 24599 24099 24611
subst 24234 24237 24058 24595 24612
refl 24120
law 24614
subst 24233 24120 24058 24613 24615
refl 24114
law 24617
subst 24232 24058 24120 24616 24618
subst 24119 24122 24105 24230 24619
+ 24111 1
= 24112 24621
refl 24110
law 24623
subst 24622 24056 24059 2941 24624
subst 24113 24114 24105 24620 24625
+ 24092 1
* 19905 24627
+ 24111 24208
= 24628 24629
* 24080 8
+ 24081 24214
= 24631 24632
all 24633
spec 74 18382 2941
spec 24634 24100 24635
spec 24630 1 24636
subst 24108 24110 24105 24626 24637
mp 24106 24107 24638
intro 24639
mp 24098 24102 24640
intro 24641
mp 24089 2941 24642
intro 24643
gen 24644
mp 24062 24078 24645
intro 24646
dne 24647
mp 24055 2941 24648
intro 24649
gen 24650
mp 23999 24046 24651
intro 24652
dne 24653
mp 23996 2941 24654
intro 24655
gen 24656
mp 348 2941 24657
intro 24658
dne 24659
intro 24660
intro 24661
intro 24662
intro 24663
gen 24664
gen 24665
gen 24666
gen 24667
mp 510 23986 24668
intro 24669
* 1900 69
= 24671 1
* 127 83
* 127 69
* 142 24674
= 24675 1
* 127 9312
* 161 163
= 1 24678
spec 15132 70 15133
refl 464
law 24681
subst 24679 464 24677 24680 24682
= 24675 1006
= 24674 1
* 17 163
= 1 24686
= 24686 1
= 24686 70
refl 9312
law 24690
subst 24689 70 1443 9937 24691
subst 24688 23929 23797 23950 24692
subst 24687 9312 23797 24693 24691
* 17 64
= 24282 1
= 24291 59
refl 2269
law 24698
subst 24697 69 9310 9822 24699
* 1443 5
spec 10304 5 10305
* 70 5
= 24299 1443
refl 24703
law 24705
subst 24704 70 1443 9937 24706
= 1 24299
spec 9330 5 10316
subst 24708 24703 24695 24709 24706
subst 24696 24703 24701 24707 24710
subst 24696 24701 2269 24702 24711
subst 24696 2269 23797 24700 24712
= 24674 370
refl 83
law 24715
subst 24714 59 64 9323 24716
subst 24685 24695 23797 24713 24717
subst 24685 23797 9312 24694 24718
refl 24673
law 24720
subst 24684 83 9312 24719 24721
subst 24676 24677 464 24683 24722
spec 22899 59 22900
subst 24672 24673 464 24723 24724
gen 24725
gen 24726
gen 24727
gen 24728
mp 469 24670 24729
intro 24730
* 17 2569
s 24732
= 11423 24733
imp 24734 89
all 24735
imp 24736 89
s 59
* 6 24738
= 24739 455
spec 24735 24738 2941
s 64
* 208 24742
* 1 2637
s 24744
= 24743 24745
* 6 5
s 24747
* 18616 24748
= 24749 1
+ 2637 24744
+ 2637 24751
+ 2637 24752
+ 1 24753
+ 1 24754
+ 1 24755
+ 51 24756
+ 51 24757
* 208 208
* 208 24759
s 24760
* 6 6
* 6 24762
s 24763
= 1 24764
= 24764 1
+ 24757 51
+ 453 454
+ 453 24768
+ 453 24769
+ 5 24770
+ 5 24771
+ 5 24772
+ 51 24773
+ 24774 51
= 24775 1
+ 24756 51
+ 51 24777
+ 24773 51
+ 51 24779
= 24780 328
= 24779 1
+ 51 24755
+ 1 24783
spec 23012 24755 23014
+ 24755 51
+ 1 24786
+ 24772 51
+ 5 24788
= 24789 8
= 24788 1
+ 51 24754
+ 1 24792
spec 23012 24754 23014
+ 24754 51
+ 1 24795
+ 24771 51
+ 5 24797
= 24798 8
= 24797 1
+ 51 24753
+ 1 24801
spec 23012 24753 23014
+ 24753 51
+ 1 24804
+ 24770 51
+ 5 24806
= 24807 8
= 24806 1
+ 51 24752
+ 2637 24810
+ 453 328
+ 453 1
+ 51 24813
= 24812 24814
+ 2569 8
+ 2569 1
+ 5 24817
= 24816 24818
all 24819
spec 34 2637 2941
spec 24820 51 24821
spec 24815 24752 24822
+ 24752 51
+ 2637 24824
+ 24769 51
+ 453 24826
= 24827 24813
= 24826 1
+ 51 24751
+ 2637 24830
spec 24815 24751 24822
+ 24751 51
+ 2637 24833
+ 24768 51
+ 453 24835
= 24836 24813
= 24835 1
+ 51 24744
+ 2637 24839
spec 24815 24744 24822
+ 24744 51
+ 2637 24842
+ 454 51
+ 453 24844
= 24845 24813
+ 454 1
+ 1 454
= 24847 24848
spec 15 24744 2941
spec 24849 51 24850
refl 24843
law 24852
subst 24846 24842 24839 24851 24853
+ 24768 1
+ 453 24847
= 24855 24856
+ 2569 5
+ 24858 1
= 24859 24816
all 24860
spec 23 2637 2941
spec 24861 24744 24862
spec 24857 51 24863
subst 24838 24843 24840 24854 24864
subst 24838 24840 24830 24841 24865
refl 24834
law 24867
subst 24837 24833 24830 24866 24868
+ 24769 1
+ 453 24855
= 24870 24871
spec 24861 24751 24862
spec 24872 51 24873
subst 24829 24834 24831 24869 24874
subst 24829 24831 24810 24832 24875
refl 24825
law 24877
subst 24828 24824 24810 24876 24878
+ 24770 1
+ 453 24870
= 24880 24881
spec 24861 24752 24862
spec 24882 51 24883
subst 24809 24825 24811 24879 24884
subst 24809 24811 24801 24823 24885
refl 24805
law 24887
subst 24808 24804 24801 24886 24888
+ 24771 1
+ 5 24880
= 24890 24891
spec 22 24753 21580
spec 24892 51 24893
subst 24800 24805 24802 24889 24894
subst 24800 24802 24792 24803 24895
refl 24796
law 24897
subst 24799 24795 24792 24896 24898
+ 24772 1
+ 5 24890
= 24900 24901
spec 22 24754 21580
spec 24902 51 24903
subst 24791 24796 24793 24899 24904
subst 24791 24793 24783 24794 24905
refl 24787
law 24907
subst 24790 24786 24783 24906 24908
+ 24773 1
+ 5 24900
= 24910 24911
spec 22 24755 21580
spec 24912 51 24913
subst 24782 24787 24784 24909 24914
subst 24782 24784 24757 24785 24915
refl 24778
law 24917
subst 24781 24777 24757 24916 24918
+ 24774 1
+ 51 24910
= 24920 24921
spec 5790 24756 5791
spec 24922 51 24923
subst 24776 24778 24758 24919 24924
s 24757
= 1 24775
+ 24757 0
s 24928
+ 24774 0
s 24930
= 24931 208
add0 24757
law 24933
refl 24929
law 24935
subst 24932 24928 24757 24934 24936
addS 24757 0
law 24938
subst 24776 24929 24926 24937 24939
refl 24767
law 24941
subst 24927 24767 24926 24940 24942
= 24764 208
= 24763 1
+ 1 2637
+ 1 24946
+ 51 24947
* 328 24948
+ 5 453
+ 5 24950
+ 51 24951
* 3336 24952
= 24953 1
+ 1 24752
+ 24948 24955
+ 5 24769
+ 24952 24957
= 24958 1
+ 24947 24955
+ 51 24960
+ 24951 24957
+ 51 24962
= 24963 328
= 24962 1
+ 24946 24955
+ 1 24966
+ 24950 24957
+ 5 24968
= 24969 8
= 24968 1
+ 2637 24955
+ 1 24972
+ 453 24957
+ 5 24974
= 24975 8
+ 453 8
+ 5 24813
= 24977 24978
spec 24820 1 24821
spec 24979 24752 24980
refl 24973
law 24982
subst 24976 24972 24754 24981 24983
+ 24950 1
= 24985 24978
spec 22 2637 21580
spec 24986 24955 24987
subst 24971 24973 24755 24984 24988
refl 24967
law 24990
subst 24970 24966 24755 24989 24991
+ 24951 1
+ 5 24985
= 24993 24994
spec 22 24946 21580
spec 24995 24955 24996
subst 24965 24967 24756 24992 24997
refl 24961
law 24999
subst 24964 24960 24756 24998 25000
+ 24952 1
+ 51 24993
= 25002 25003
spec 5790 24947 5791
spec 25004 24955 25005
subst 24959 24961 24757 25001 25006
* 51 24948
* 1 24948
+ 25008 25009
* 51 24952
* 5 24952
+ 25011 25012
= 25013 1
+ 24948 25009
+ 24952 25012
= 25016 25002
= 25012 1
* 1 24947
+ 52 25019
* 5 24951
+ 21630 25021
= 25022 1
+ 1 25019
+ 5 25021
= 25025 8
= 25021 1
* 1 24946
+ 2637 25028
* 5 24950
+ 453 25030
= 25031 24813
* 5 8
+ 453 59
= 25033 25034
spec 73 1 21682
spec 25035 2637 25036
refl 25029
law 25038
subst 25032 25028 24751 25037 25039
spec 25035 24946 25036
subst 25027 25029 24752 25040 25041
refl 25024
law 25043
subst 25026 25019 24752 25042 25044
+ 1 25021
= 25022 25046
refl 25020
law 25048
subst 25047 52 1 21690 25049
subst 25023 25024 24955 25045 25050
spec 21697 24947 21698
subst 25018 25020 24955 25051 25052
refl 25015
law 25054
subst 25017 25009 24955 25053 25055
+ 1 25012
= 25013 25057
= 25011 1
* 51 24947
+ 5804 25060
* 51 24951
+ 5804 25062
= 25063 1
+ 51 25060
+ 51 25062
= 25066 328
= 25062 1
* 51 24946
+ 55 25069
* 51 24950
+ 251 25071
= 25072 1
+ 1 25069
+ 5 25071
= 25075 8
= 25071 1
* 51 2637
+ 55 25078
* 51 453
+ 251 25080
= 25081 1
+ 1 25078
+ 5 25080
= 25084 8
spec 56 2637 2941
refl 25083
law 25087
subst 25085 25078 2637 25086 25088
+ 1 25080
= 25081 25090
refl 25079
law 25092
subst 25091 55 1 4468 25093
subst 25082 25083 24946 25089 25094
spec 5828 1 5829
spec 5827 2637 25096
subst 25077 25079 24946 25095 25097
refl 25074
law 25099
subst 25076 25069 24946 25098 25100
+ 1 25071
= 25072 25102
refl 25070
law 25104
subst 25103 55 1 4468 25105
subst 25073 25074 24947 25101 25106
spec 5827 24946 25096
subst 25068 25070 24947 25107 25108
refl 25065
law 25110
subst 25067 25060 24947 25109 25111
+ 1 25062
= 25063 25113
refl 25061
law 25115
subst 25114 5804 51 5817 25116
subst 25064 25065 24948 25112 25117
spec 5824 24947 5830
subst 25059 25061 24948 25118 25119
refl 25010
law 25121
subst 25058 25008 24948 25120 25122
subst 25014 25015 24956 25056 25123
spec 3340 1 3341
spec 3339 24948 25125
subst 24954 25010 24956 25124 25126
subst 24954 24956 24757 25007 25127
* 328 24759
* 3336 24762
= 25130 3337
= 24762 1
* 328 328
* 3336 3336
= 25134 1
+ 328 24946
spec 5789 24946 24033
* 1 328
+ 5822 25138
* 5 3336
+ 5795 25140
= 25141 1
+ 328 25138
+ 3336 25140
= 25144 5787
= 25140 1
+ 52 2637
+ 21630 453
+ 1 453
= 25148 25149
refl 25147
law 25151
subst 25150 52 1 21690 25152
spec 21697 1 21698
subst 25146 25147 24946 25153 25154
refl 25143
law 25156
subst 25145 25138 24946 25155 25157
+ 1 25140
= 25141 25159
= 5795 1
= 5805 1
+ 51 55
= 5808 328
refl 25163
law 25165
subst 25164 55 1 4468 25166
= 5805 4472
refl 5823
law 25169
subst 25168 5804 51 5817 25170
subst 25162 25163 328 25167 25171
spec 5824 1 5830
subst 25161 5823 328 25172 25173
refl 25139
law 25175
subst 25160 5822 328 25174 25176
subst 25142 25143 25136 25158 25177
spec 3339 328 25125
subst 25135 25139 25136 25178 25179
subst 25135 25136 24948 25137 25180
* 328 208
* 3336 6
= 25183 3337
refl 25182
law 25185
subst 25184 208 328 17543 25186
* 1 6
= 24762 25188
refl 24759
law 25190
subst 25189 208 328 17543 25191
subst 25132 25182 25133 25187 25192
subst 25132 25133 24948 25181 25193
refl 25129
law 25195
subst 25131 24759 24948 25194 25196
* 1 24762
= 24763 25198
refl 24760
law 25200
subst 25199 208 328 17543 25201
subst 24945 25129 24949 25197 25202
subst 24945 24949 24757 25128 25203
refl 24761
law 25205
subst 24944 24760 24757 25204 25206
subst 24766 24926 24767 24943 25207
subst 24766 24767 24758 24925 25208
subst 24765 24761 24758 25209 25206
+ 51 328
+ 51 24946
* 25211 25212
+ 51 3336
+ 51 24950
* 25214 25215
= 25216 1
+ 1 24955
+ 51 25218
+ 25212 25219
+ 5 24957
+ 51 25221
+ 25215 25222
= 25223 1
+ 24946 25219
+ 51 25225
+ 24950 25222
+ 51 25227
= 25228 328
= 25227 1
+ 2637 25219
+ 1 25231
+ 453 25222
+ 5 25233
= 25234 8
= 25233 1
+ 2637 25218
+ 51 25237
+ 453 25221
+ 51 25239
= 25240 328
= 25239 1
spec 24979 24955 24980
subst 25242 24973 24755 24984 25243
refl 25238
law 25245
subst 25241 25237 24755 25244 25246
spec 24815 25218 24822
subst 25236 25238 24783 25247 25248
refl 25232
law 25250
subst 25235 25231 24783 25249 25251
spec 24986 25219 24987
subst 25230 25232 24784 25252 25253
subst 25230 24784 24757 24785 25254
refl 25226
law 25256
subst 25229 25225 24757 25255 25257
+ 25215 1
+ 51 24985
= 25259 25260
spec 5790 24946 5791
spec 25261 25219 25262
subst 25224 25226 24758 25258 25263
* 51 25212
* 328 25212
+ 25265 25266
* 51 25215
* 3336 25215
+ 25268 25269
= 25270 1
+ 25212 25266
+ 25215 25269
= 25273 25259
= 25269 1
+ 1 24751
+ 25212 25276
+ 5 24768
+ 25215 25278
= 25279 1
+ 24946 25276
+ 51 25281
+ 24950 25278
+ 51 25283
= 25284 328
= 25283 1
+ 2637 25276
+ 1 25287
+ 453 25278
+ 5 25289
= 25290 8
spec 24979 24751 24980
refl 25288
law 25293
subst 25291 25287 24955 25292 25294
spec 24986 25276 24987
subst 25286 25288 25218 25295 25296
refl 25282
law 25298
subst 25285 25281 25218 25297 25299
spec 25261 25276 25262
subst 25280 25282 25219 25300 25301
* 1 25212
+ 25265 25303
* 5 25215
+ 25268 25305
= 25306 1
+ 25212 25303
+ 25215 25305
= 25309 25259
= 25305 1
+ 52 25028
+ 21630 25030
= 25313 1
+ 1 25028
+ 5 25030
= 25316 8
refl 25315
law 25318
subst 25317 25028 24751 25037 25319
+ 1 25030
= 25313 25321
refl 25312
law 25323
subst 25322 52 1 21690 25324
subst 25314 25315 25276 25320 25325
spec 21697 24946 21698
subst 25311 25312 25276 25326 25327
refl 25308
law 25329
subst 25310 25303 25276 25328 25330
+ 1 25305
= 25306 25332
= 25268 1
+ 5804 25069
+ 5804 25071
= 25336 1
+ 51 25069
+ 51 25071
= 25339 328
refl 25338
law 25341
subst 25340 25069 24946 25098 25342
= 25336 25102
refl 25335
law 25345
subst 25344 5804 51 5817 25346
subst 25337 25338 25212 25343 25347
spec 5824 24946 5830
subst 25334 25335 25212 25348 25349
refl 25304
law 25351
subst 25333 25265 25212 25350 25352
subst 25307 25308 25277 25331 25353
spec 3339 25212 25125
subst 25275 25304 25277 25354 25355
subst 25275 25277 25219 25302 25356
refl 25272
law 25358
subst 25274 25266 25219 25357 25359
+ 1 25269
= 25270 25361
refl 25267
law 25363
subst 25362 25265 25212 25350 25364
subst 25271 25272 25220 25360 25365
* 25214 1
+ 55 3337
= 25367 25368
spec 3340 328 3341
spec 25369 25212 25370
subst 25217 25267 25220 25366 25371
subst 25217 25220 24758 25264 25372
* 208 1
s 25374
* 25211 25375
* 25214 24748
= 25377 25367
= 24748 1
+ 24946 51
+ 24950 51
= 25381 1
+ 51 2637
+ 1 25383
spec 23012 2637 23014
+ 2637 51
+ 1 25386
+ 453 51
+ 5 25388
= 25389 8
= 24813 25149
spec 15 2637 2941
spec 25391 51 25392
refl 25387
law 25394
subst 25390 25386 25383 25393 25395
spec 24986 51 24987
subst 25382 25387 25384 25396 25397
subst 25382 25384 25212 25385 25398
s 24946
= 1 25381
+ 24946 0
s 25402
+ 24950 0
s 25404
= 25405 208
add0 24946
law 25407
refl 25403
law 25409
subst 25406 25402 24946 25408 25410
addS 24946 0
law 25412
subst 25382 25403 25400 25411 25413
refl 25380
law 25415
subst 25401 25380 25400 25414 25416
= 24748 208
= 24747 1
* 328 1
* 3336 5
= 25421 1
+ 55 2637
+ 251 453
= 25424 25149
refl 25423
law 25426
subst 25425 55 1 4468 25427
spec 3339 1 25125
subst 25422 25423 24946 25428 25429
= 24747 64
refl 25374
law 25432
subst 25431 208 328 17543 25433
subst 25419 25420 24946 25430 25434
refl 25375
law 25436
subst 25418 25374 24946 25435 25437
subst 25379 25400 25380 25417 25438
subst 25379 25380 25212 25399 25439
refl 25376
law 25441
subst 25378 25375 25212 25440 25442
* 1 24748
= 24749 25444
s 208
= 18616 1
+ 328 51
+ 3336 51
= 25449 1
+ 51 3306
+ 51 5849
= 25452 328
refl 25451
law 25454
subst 25453 3306 328 17519 25455
spec 5789 51 24033
subst 25450 25451 25211 25456 25457
s 328
= 1 25449
+ 328 0
s 25461
+ 3336 0
s 25463
= 25464 208
add0 328
law 25466
refl 25462
law 25468
subst 25465 25461 328 25467 25469
addS 328 0
law 25471
subst 25450 25462 25459 25470 25472
refl 25448
law 25474
subst 25460 25448 25459 25473 25475
= 18616 208
refl 25446
law 25478
subst 25477 208 328 17543 25479
subst 25447 25459 25448 25476 25480
subst 25447 25448 25211 25458 25481
* 25446 25375
refl 25483
law 25484
subst 25445 25446 25211 25482 25485
subst 24750 25376 25213 25443 25486
subst 24750 25213 24758 25373 25487
subst 24750 24758 24761 25210 25488
subst 24746 208 5 13549 25489
mp 24740 24741 25490
intro 25491
mp 24737 2941 25492
intro 25493
gen 25494
mp 211 13542 25495
intro 25496
dne 25497
intro 25498
gen 25499
mp 461 24731 25500
intro 25501
spec 213 1 2941
mp 207 25503 11681
intro 25504
gen 25505
mp 452 25502 25506
intro 25507
imp 439 89
all 25509
= 20291 17
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
imp 720 25515
imp 25516 89
imp 25517 89
all 25518
imp 25519 89
* 208 5
spec 429 25521 2941
spec 25520 17 25522
imp 728 89
all 25524
imp 25525 89
spec 25524 1 2941
imp 20298 728
* 490 1
+ 25529 5
= 25530 621
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
imp 18111 25535
imp 25536 89
imp 25537 18120
all 25538
= 432 628
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
imp 275 25544
imp 25545 89
= 628 277
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 275 25551
imp 25552 89
imp 25546 25553
all 25554
all 25555
spec 443 127 2941
spec 25556 17 25557
spec 25539 5 25558
spec 25528 1 25559
mp 439 25560 2941
mp 284 25527 25561
intro 25562
mp 25526 2941 25563
intro 25564
gen 25565
mp 25510 25523 25566
intro 25567
dne 25568
gen 25569
gen 25570
gen 25571
mp 450 25508 25572
intro 25573
mp 438 2941 20437
intro 25575
dne 25576
mp 275 2941 25577
mp 436 2941 2941
intro 25579
intro 25580
mp 438 2941 25581
intro 25582
dne 25583
spec 573 1 2941
= 1 20450
subst 25586 432 142 2941 20458
subst 6228 432 277 20459 25587
mp 278 25585 25588
intro 25589
mp 575 2941 25590
intro 25591
gen 25592
mp 435 25584 25593
intro 25594
dne 25595
mp 281 25578 25596
intro 25597
intro 25598
gen 25599
gen 25600
gen 25601
gen 25602
mp 444 25574 25603
intro 25604
= 418 183
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
imp 416 25610
imp 25611 89
imp 25612 89
all 25613
imp 25614 89
imp 428 25615
all 25616
= 13554 0
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
imp 13553 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
ind 428
+ 58 0
= 25629 0
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
imp 356 25634
imp 25635 89
spec 25625 0 2941
mp 356 2941 24001
* 208 0
+ 25639 0
= 25640 0
spec 25631 0 2941
* 6 0
+ 25643 0
= 25644 1
mul0 208
law 25646
add0 25639
law 25648
subst 25645 25639 0 25647 25649
mp 25641 25642 25650
intro 25651
mp 25633 25638 25652
intro 25653
mp 25636 25637 25654
intro 25655
mp 25627 25628 25656
+ 675 5
= 25658 412
imp 25659 89
all 25660
imp 25661 89
imp 25662 89
imp 10477 25663
imp 25664 89
imp 25665 89
all 25666
imp 25667 89
mp 422 2941 2941
intro 25669
intro 25670
mp 424 2941 25671
intro 25672
dne 25673
+ 20488 5
= 25675 322
imp 25676 89
all 25677
imp 25678 89
imp 25679 89
imp 13580 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
= 6 412
imp 25686 89
= 18325 322
imp 25688 89
all 25689
imp 25690 89
+ 675 183
= 25692 412
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
imp 25691 25697
imp 25698 89
spec 25683 6 2941
imp 5848 89
= 18330 5
imp 25702 89
all 25703
imp 25704 89
imp 25701 25705
imp 6014 25706
spec 225 6 2941
spec 25707 412 25708
mp 19644 25709 2941
mp 25687 25710 2941
mp 25691 2941 25711
+ 417 6
= 25713 183
spec 25694 1 2941
+ 672 183
= 25716 1
s 418
s 20480
= 25719 208
refl 25718
law 25721
subst 25720 418 17 2941 25722
addS 417 5
law 25724
subst 25717 25718 183 25723 25725
mp 25714 25715 25726
intro 25727
mp 25696 25712 25728
intro 25729
mp 25699 25700 25730
intro 25731
mp 25685 2941 25732
intro 25733
+ 675 0
= 25735 412
imp 25736 89
all 25737
imp 25738 89
imp 25739 89
imp 11343 25740
imp 25741 89
spec 25683 0 2941
spec 356 127 2941
mp 11343 2941 25744
* 412 208
+ 25746 0
= 25747 183
spec 25737 208 2941
+ 20902 0
= 25750 1
+ 417 412
= 20747 1
+ 64 1
+ 64 183
= 25754 25755
= 1 322
= 1 183
refl 6
law 25759
subst 25758 6 412 2941 25760
refl 412
law 25762
subst 25757 412 6 25761 25763
+ 58 6
refl 25765
law 25766
subst 25756 6 412 25764 25767
subst 25753 25713 183 25726 25768
mulS 412 1
law 25770
add0 25746
law 25772
subst 25751 25746 25752 25771 25773
subst 25751 25752 183 25769 25774
mp 25748 25749 25775
intro 25776
mp 25739 25745 25777
intro 25778
mp 25742 25743 25779
intro 25780
mp 25685 2941 25781
intro 25782
mp 25687 25734 25783
intro 25784
dne 25785
mp 25685 2941 25786
intro 25787
gen 25788
mp 421 25674 25789
intro 25790
dne 25791
intro 25792
mp 424 2941 20638
intro 25794
dne 25795
mp 416 25793 25796
mp 25668 2941 25797
intro 25798
gen 25799
mp 427 2941 25800
intro 25801
dne 25802
intro 25803
gen 25804
mp 25617 25657 25805
gen 25806
mp 430 25605 25807
intro 25808
= 8 412
imp 25810 89
all 25811
imp 25812 89
imp 25813 397
imp 361 25814
all 25815
imp 25816 401
imp 25817 89
imp 25818 89
imp 361 25819
imp 25820 89
imp 25821 89
all 25822
imp 25823 89
imp 409 25824
all 25825
imp 1662 397
imp 361 25827
all 25828
imp 25829 215
imp 25830 89
imp 25831 89
imp 361 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
ind 409
= 59 183
imp 25839 89
all 25840
imp 25841 89
imp 1662 25842
imp 361 25843
all 25844
imp 117 89
imp 25845 25846
imp 25847 89
imp 25848 89
imp 356 25849
imp 25850 89
spec 25835 208 2941
= 328 0
imp 25853 89
all 25854
imp 25855 89
spec 196 0 2941
spec 11352 1 11353
spec 11351 0 25858
mp 361 25859 2941
mp 1662 25860 2941
mp 25856 25857 25861
intro 25862
dne 25863
intro 25864
intro 25865
gen 25866
mp 25845 2941 25867
mp 117 25868 20273
intro 25869
mp 25848 25638 25870
intro 25871
mp 25851 25852 25872
intro 25873
mp 25837 25838 25874
= 8 322
imp 25876 89
all 25877
imp 25878 89
imp 25879 397
imp 361 25880
all 25881
imp 739 89
imp 25882 25883
imp 25884 89
imp 25885 89
imp 361 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
* 5 183
= 328 25892
imp 25893 89
all 25894
imp 25895 89
* 17 412
= 59 25897
imp 25898 89
all 25899
imp 25900 89
imp 25813 25901
imp 361 25902
all 25903
= 128 25892
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
imp 25904 25909
imp 25910 89
imp 25911 89
imp 25896 25912
imp 25913 89
spec 25889 25188 2941
spec 368 1 2941
spec 367 6 25916
mp 361 25917 2941
spec 356 5 2941
mp 11701 25918 25919
mp 25896 2941 25920
imp 25758 89
spec 9835 183 9837
imp 477 525
imp 361 25924
spec 25925 1 2941
mp 361 25926 2941
spec 246 17 4528
spec 224 183 23341
mp 25813 25929 2941
mp 25922 25930 2941
mp 416 25928 25931
mp 393 25927 25932
mp 397 25923 25933
mp 25901 2941 25934
intro 25935
= 64 25892
spec 25899 5 2941
= 1443 25897
subst 2612 1 183 2941 4773
* 1 412
= 417 25941
spec 66 183 2941
spec 25942 5 25943
subst 25939 183 1 25940 25944
mp 25937 25938 25945
intro 25946
mp 25901 2941 25947
intro 25948
mp 25922 25936 25949
intro 25950
dne 25951
intro 25952
intro 25953
gen 25954
mp 25904 2941 25955
= 8 25892
imp 25957 89
all 25958
imp 25959 89
spec 19445 1 19446
spec 21122 25188 25961
mp 136 25962 2941
spec 388 1 2941
spec 387 6 25964
mp 11701 25965 25919
mp 25960 25963 25966
mp 25908 25956 25967
intro 25968
mp 25911 25921 25969
intro 25970
mp 25914 25915 25971
intro 25972
intro 25973
mp 136 2941 2941
intro 25975
intro 25976
mp 402 2941 25977
intro 25978
dne 25979
mp 136 25974 25980
intro 25981
mp 400 2941 2941
intro 25983
intro 25984
mp 402 2941 25985
intro 25986
dne 25987
mp 400 25982 25988
intro 25989
mp 403 2941 2941
intro 25991
intro 25992
mp 405 2941 25993
intro 25994
dne 25995
mp 403 25990 25996
intro 25997
mp 405 2941 4371
intro 25999
dne 26000
mp 361 25998 26001
intro 26002
mp 406 26003 2941
mp 25891 2941 26004
intro 26005
gen 26006
mp 408 2941 26007
intro 26008
dne 26009
intro 26010
gen 26011
mp 25826 25875 26012
gen 26013
mp 411 25809 26014
intro 26015
+ 9850 1
= 26017 69
imp 26018 89
all 26019
imp 26020 89
= 25 9850
imp 26022 89
all 26023
imp 26024 89
= 128 22407
imp 26026 89
all 26027
imp 26028 89
+ 22407 1
= 26030 5
imp 26031 89
all 26032
imp 26033 89
imp 26034 136
imp 26029 26035
spec 21123 21630 21124
spec 26036 59 26037
= 5 21630
imp 1915 136
spec 125 5 2941
spec 26040 21630 26041
= 1 9850
refl 21630
law 26044
subst 26043 21630 5 15671 26045
mp 26039 26042 26046
mp 26025 26038 26047
= 26030 163
imp 26049 89
all 26050
imp 26051 89
imp 361 26052
imp 10362 26053
= 162 1806
imp 26055 89
all 26056
imp 26057 89
imp 123 26058
imp 21167 26059
all 26060
= 10937 163
imp 26062 89
all 26063
imp 26064 89
imp 123 26065
imp 5429 26066
all 26067
all 26068
spec 172 5 2941
spec 26069 5 26070
spec 26061 51 26071
spec 26054 1 26072
mp 10358 26073 10384
mp 361 26074 2941
mp 26021 26048 26075
intro 26076
gen 26077
gen 26078
mp 389 26016 26079
intro 26080
= 1006 462
imp 26082 89
all 26083
imp 26084 89
* 127 64
= 26086 69
spec 26083 64 2941
* 142 9310
= 26089 1
* 370 5
* 1806 17
= 26092 1443
refl 26091
law 26094
subst 26093 370 17 2941 26095
= 1 26092
spec 9369 5 9375
subst 26097 26091 26086 26098 26095
subst 26090 26091 69 26096 26099
mp 26087 26088 26100
intro 26101
mp 26085 2941 26102
intro 26103
gen 26104
mp 373 2941 26105
intro 26106
dne 26107
intro 26108
gen 26109
gen 26110
gen 26111
mp 382 26081 26112
intro 26113
+ 5804 1
= 26115 69
imp 26116 89
all 26117
imp 26118 89
= 328 5804
imp 26120 89
all 26121
imp 26122 89
= 26115 5
imp 26124 89
all 26125
imp 26126 89
imp 26127 361
imp 26123 26128
spec 11352 5804 11353
spec 26129 59 26130
= 51 5804
imp 4536 361
spec 125 51 2941
spec 26133 5804 26134
= 1 5804
refl 5804
law 26137
subst 26136 5804 51 5817 26138
mp 26132 26135 26139
mp 26123 26131 26140
= 26115 163
imp 26142 89
all 26143
imp 26144 89
imp 361 26145
imp 602 26146
= 21178 1806
imp 26148 89
all 26149
imp 26150 89
imp 123 26151
imp 473 26152
all 26153
spec 21193 5 21194
spec 26154 51 26155
spec 26147 1 26156
mp 332 26157 2941
mp 361 26158 2941
mp 26119 26141 26159
intro 26160
intro 26161
gen 26162
gen 26163
mp 369 26114 26164
intro 26165
gen 11707
mp 357 26166 26167
intro 26168
imp 2612 89
spec 224 5 23341
mp 219 26171 13305
spec 26040 1 26041
subst 2612 1 5 2941 4773
mp 119 26173 26174
mp 123 2941 26175
intro 26176
mp 26170 26172 26177
intro 26178
gen 26179
gen 26180
mp 352 26169 26181
intro 26182
+ 24090 1
= 26184 163
imp 26185 89
all 26186
imp 26187 89
= 334 24090
imp 26189 89
all 26190
imp 26191 89
= 1221 19300
imp 26193 89
all 26194
imp 26195 89
+ 19300 1
= 26197 5
imp 26198 89
all 26199
imp 26200 89
= 1221 5
imp 26202 89
all 26203
imp 26204 89
imp 26201 26205
imp 26196 26206
= 15800 17
imp 26208 89
all 26209
imp 26210 89
= 15800 5
imp 26212 89
all 26213
imp 26214 89
imp 123 26215
imp 26211 26216
all 26217
spec 140 23454 2941
spec 26218 11435 26219
spec 26207 70 26220
+ 161 51
+ 26222 1
= 26223 24090
imp 26224 89
all 26225
imp 26226 89
= 334 26222
imp 26228 89
all 26229
imp 26230 89
+ 1219 51
= 1221 26232
imp 26233 89
all 26234
imp 26235 89
+ 26232 1
= 26237 5
imp 26238 89
all 26239
imp 26240 89
imp 26241 26205
imp 26236 26242
+ 163 51
spec 26218 26244 26219
spec 26243 11435 26245
= 23454 26244
= 333 1
imp 26248 26205
spec 125 23454 2941
spec 26249 26244 26250
= 1 26222
= 26222 1
spec 24279 51 24280
= 26222 3306
refl 26244
law 26256
subst 26255 163 9285 15126 26257
subst 26253 23649 23473 26254 26258
subst 26252 26244 23473 26259 26257
s 9285
+ 2023 51
= 1 26262
= 26262 1
+ 2023 0
s 26265
= 26266 208
add0 9285
law 26268
refl 23655
law 26270
subst 26267 23654 9285 26269 26271
addS 9285 0
law 26273
subst 26264 23655 26261 26272 26274
refl 23649
law 26276
subst 26263 23649 26261 26275 26277
= 333 208
refl 23454
law 26280
subst 26279 163 9285 15126 26281
subst 26248 26261 23649 26278 26282
subst 26248 23649 23473 26254 26283
subst 26248 23473 26244 26260 26284
mp 26247 26251 26285
mp 26231 26246 26286
+ 161 17
+ 26288 1
= 26289 24090
imp 26290 89
all 26291
imp 26292 89
= 26223 26288
imp 26294 89
all 26295
imp 26296 89
+ 1219 127
= 26237 26298
imp 26299 89
all 26300
imp 26301 89
+ 26298 1
= 26303 5
imp 26304 89
all 26305
imp 26306 89
imp 26307 26241
imp 26302 26308
+ 15798 51
+ 26310 1
= 26311 17
imp 26312 89
all 26313
imp 26314 89
= 26311 5
imp 26316 89
all 26317
imp 26318 89
imp 123 26319
imp 26315 26320
all 26321
+ 163 5
spec 140 26244 2941
spec 26322 26323 26324
spec 26309 11435 26325
= 162 161
imp 26327 89
all 26328
imp 26329 89
+ 1219 1
= 26331 1219
imp 26332 89
all 26333
imp 26334 89
+ 1219 5
= 26237 26336
imp 26337 89
all 26338
imp 26339 89
imp 361 26340
imp 26335 26341
+ 15798 1
= 26343 15798
imp 26344 89
all 26345
imp 26346 89
+ 15798 17
+ 26348 1
+ 15798 5
= 26349 26350
imp 26351 89
all 26352
imp 26353 89
imp 123 26354
imp 26347 26355
all 26356
* 628 285
+ 26358 1
= 26359 127
imp 26360 89
all 26361
imp 26362 89
+ 26358 17
+ 26364 1
= 26365 150
imp 26366 89
all 26367
imp 26368 89
imp 123 26369
imp 26363 26370
all 26371
all 26372
spec 159 163 2941
spec 26373 163 26374
spec 26357 51 26375
spec 26342 5 26376
spec 107 163 2941
mp 26330 26377 26378
mp 332 26379 2941
mp 26297 26326 26380
= 26323 11435
= 26288 1
imp 26383 26307
spec 125 26323 2941
spec 26384 11435 26385
= 1 24090
subst 26387 11435 24403 24553 24551
+ 9285 5
spec 24279 5 24280
= 26288 42
refl 26323
law 26392
subst 26391 163 9285 15126 26393
subst 26383 26389 24403 26390 26394
subst 26383 24403 11435 26388 26395
mp 26382 26386 26396
mp 26293 26381 26397
mp 26227 26287 26398
mp 26192 26221 26399
= 11430 142
imp 26401 89
all 26402
imp 26403 89
= 26197 1806
imp 26405 89
all 26406
imp 26407 89
imp 136 26408
imp 26404 26409
= 4819 285
imp 26411 89
all 26412
imp 26413 89
= 20857 1774
imp 26415 89
all 26416
imp 26417 89
imp 123 26418
imp 26414 26419
all 26420
= 20929 163
imp 26422 89
all 26423
imp 26424 89
imp 123 26425
imp 14737 26426
all 26427
all 26428
spec 172 412 2941
spec 26429 17 26430
spec 26421 5 26431
spec 26410 1 26432
mp 327 26433 2941
mp 123 26434 2941
mp 26188 26400 26435
intro 26436
intro 26437
intro 26438
gen 26439
gen 26440
gen 26441
gen 26442
mp 345 26183 26443
intro 26444
= 51 258
imp 26446 89
all 26447
imp 26448 89
imp 26449 89
imp 256 26450
imp 26451 89
= 51 277
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
imp 275 26457
imp 26458 89
s 9353
+ 26460 1
= 26461 291
imp 26462 89
all 26463
imp 26464 89
+ 296 9353
= 51 26466
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
imp 26465 26471
imp 26472 89
imp 26459 26473
imp 269 26474
all 26475
all 26476
imp 26452 89
imp 26477 26478
imp 26479 89
imp 26480 89
imp 26452 26481
imp 26482 89
imp 26483 89
all 26484
imp 26485 89
spec 318 51 2941
s 5804
= 250 26488
imp 26489 89
all 26490
imp 26491 89
* 1 26488
+ 26493 51
= 51 26494
imp 26495 89
all 26496
imp 26497 89
imp 26498 89
imp 26492 26499
imp 26500 89
* 183 51
s 26502
= 7 26503
imp 26504 89
all 26505
imp 26506 89
* 1 26503
+ 26508 5
= 51 26509
imp 26510 89
all 26511
imp 26512 89
imp 26513 89
imp 26507 26514
imp 26515 89
+ 26261 1
* 289 51
s 26518
= 26517 26519
imp 26520 89
all 26521
imp 26522 89
* 1 26519
+ 26524 9285
= 51 26525
imp 26526 89
all 26527
imp 26528 89
imp 26529 89
imp 26523 26530
imp 26531 89
imp 26516 26532
imp 269 26533
all 26534
all 26535
imp 26501 89
imp 26536 26537
imp 26538 89
imp 26539 89
imp 26501 26540
imp 26541 89
spec 26484 51 2941
+ 249 0
= 26544 26488
spec 26490 0 2941
= 26544 1
= 1 26488
= 26488 1
= 26488 208
refl 26488
law 26551
subst 26550 5804 51 5817 26552
subst 26549 249 3311 3361 26553
subst 26548 26488 3311 26554 26552
+ 3311 0
add0 3311
law 26557
= 26544 17522
refl 26544
law 26560
subst 26559 249 3311 3361 26561
subst 26547 26556 3311 26558 26562
subst 26547 3311 26488 26555 26563
mp 26545 26546 26564
intro 26565
mp 26492 2941 26566
* 0 26488
+ 26568 51
= 51 26569
spec 26496 0 2941
= 1 26569
= 26569 1
+ 0 51
spec 3 51 2941
= 26569 3306
= 26568 1
* 0 3311
spec 49 3311 2941
= 26568 48
refl 26568
law 26581
subst 26580 26488 3311 26554 26582
subst 26577 26578 0 26579 26583
refl 26569
law 26585
subst 26576 26568 0 26584 26586
subst 26573 26574 51 26575 26587
subst 26572 26569 51 26588 26586
mp 26570 26571 26589
intro 26590
mp 26498 26567 26591
intro 26592
mp 26501 2941 26593
mp 26536 2941 19695
mp 26501 26595 26593
intro 26596
mp 26539 26594 26597
intro 26598
mp 26542 26543 26599
intro 26600
mp 26486 26487 26601
intro 26602
gen 26603
mp 321 26445 26604
intro 26605
+ 5853 1
= 26607 5849
imp 26608 89
all 26609
imp 26610 89
= 13069 18
imp 26612 89
all 26613
imp 26614 89
imp 26615 1393
all 26616
spec 181 5 2941
spec 26617 1 26618
spec 179 51 26619
= 184 5849
imp 26621 89
all 26622
imp 26623 89
= 26607 183
imp 26625 89
all 26626
imp 26627 89
+ 15953 1
= 26629 412
imp 26630 89
all 26631
imp 26632 89
= 26629 5
imp 26634 89
all 26635
imp 26636 89
imp 6014 26637
imp 26633 26638
+ 15989 1
= 26640 17
imp 26641 89
all 26642
imp 26643 89
= 26640 5
imp 26645 89
all 26646
imp 26647 89
imp 123 26648
imp 26644 26649
all 26650
spec 140 5849 2941
spec 26651 6 26652
spec 26639 3306 26653
= 5849 6
imp 5855 26637
spec 125 5849 2941
spec 26656 6 26657
subst 25758 6 3336 5872 25760
subst 5855 3336 6 26659 5852
mp 26655 26658 26660
mp 26628 26654 26661
= 7 5849
imp 26663 89
all 26664
imp 26665 89
imp 201 6014
imp 11407 26667
spec 16789 208 16790
spec 26668 3306 26669
mp 188 26670 2941
= 208 3306
spec 17513 3306 17514
subst 17520 3306 328 17519 17534
subst 17512 328 3306 26674 17543
mp 26672 26673 26675
mp 26666 26671 26676
mp 26624 26662 26677
mp 26611 26620 26678
intro 26679
gen 26680
gen 26681
mp 248 26606 26682
intro 26683
imp 132 89
= 236 235
= 235 15097
imp 26687 10537
imp 24006 26688
= 15097 236
imp 26690 1640
imp 1393 26691
all 26692
spec 241 5 2941
spec 26693 17 26694
spec 26689 1 26695
imp 25883 477
spec 221 17 2941
spec 26697 5 26698
mp 26685 26699 2941
mp 488 26696 26700
* 127 6
= 1 26702
refl 235
law 26704
subst 26703 235 236 2941 26705
mp 26686 26701 26706
subst 1652 5 17 26707 3304
mp 37 2941 26708
intro 26709
= 15097 235
imp 26711 5052
imp 147 26712
* 142 208
= 26714 236
imp 26715 7034
imp 13088 26716
all 26717
spec 241 17 2941
spec 26718 5 26719
spec 26713 1 26720
mp 132 26721 2941
mp 237 26722 2941
mp 37 2941 26723
intro 26724
mp 26685 26710 26725
intro 26726
dne 26727
intro 26728
gen 26729
gen 26730
gen 26731
mp 245 26684 26732
intro 26733
= 25188 0
= 142 143
= 1 21798
refl 10882
law 26738
subst 26737 10882 127 10884 26739
subst 26736 0 1 11679 26740
subst 4883 128 17 2941 26741
intro 26742
= 25754 0
= 22245 0
imp 26745 206
spec 233 64 2941
spec 26746 1 26747
+ 9310 5
= 26749 1
= 1 25892
mulS 1 5
law 26752
refl 25188
law 26754
subst 26751 25188 25754 26753 26755
subst 26750 25188 0 2941 26756
mp 26744 26748 26757
mp 206 26743 26758
intro 26759
+ 26702 25188
+ 26702 0
= 26761 26762
+ 1 25892
= 26764 17522
= 25892 0
imp 26765 26766
+ 1 25897
= 26768 13
= 25897 5
imp 26769 26770
all 26771
spec 46 25188 2941
spec 26772 0 26773
spec 26767 26702 26774
* 142 183
+ 26776 25892
= 26777 1
* 128 6
* 12938 183
= 26780 1
* 17 6
* 127 183
= 26783 1
+ 26776 0
= 1 26785
add0 26702
law 26787
refl 26762
law 26789
subst 26786 26762 26702 26788 26790
= 1 26776
refl 26702
law 26793
subst 26792 26702 26782 2941 26794
subst 26784 26702 26762 26791 26795
= 26780 5876
refl 26779
law 26798
subst 26797 128 17 2941 26799
subst 26781 26782 26762 26796 26800
+ 9285 127
+ 64 26802
+ 1 26803
= 1 26780
* 12592 3336
+ 5 142
* 26807 5761
= 26808 1
+ 1 64
+ 26810 26802
+ 24256 1
+ 5 22245
= 26812 26813
spec 22 64 21580
spec 26814 26802 26815
* 1 3336
* 127 3336
+ 26817 26818
* 5 5761
* 142 5761
+ 26820 26821
= 26822 1
+ 26810 26818
+ 24256 26821
= 26825 26812
= 26821 1
+ 127 9285
spec 12185 9285 12186
+ 22407 163
+ 9882 161
= 26831 1
+ 127 163
+ 142 161
= 26834 143
refl 26833
law 26836
subst 26835 163 9285 15126 26837
= 26831 24541
spec 53 127 2941
refl 26830
law 26841
subst 26839 22407 127 26840 26842
subst 26832 26833 26828 26838 26843
* 142 328
+ 9882 1006
= 26845 26846
spec 24326 51 24327
spec 26847 5 26848
subst 26827 26830 26828 26844 26849
subst 26827 26828 26802 26829 26850
refl 26824
law 26852
subst 26826 26818 26802 26851 26853
+ 1 26821
= 26822 26855
= 26820 1
+ 52 64
+ 21630 9310
+ 1 9310
= 26859 26860
refl 26858
law 26862
subst 26861 52 1 21690 26863
spec 21697 5 21698
subst 26857 26858 26810 26864 26865
refl 26819
law 26867
subst 26856 26817 26810 26866 26868
subst 26823 26824 26811 26854 26869
* 26807 1
+ 59 1006
= 26871 26872
spec 79 127 21708
spec 26873 3336 26874
subst 26809 26819 26811 26870 26875
subst 26809 26811 26804 26816 26876
* 12592 6
* 26807 183
= 26879 26871
refl 26878
law 26881
subst 26880 6 3336 5872 26882
spec 12185 1 12186
subst 26797 128 12592 26884 26799
subst 26781 26878 26806 26883 26885
subst 26781 26806 26804 26877 26886
subst 26805 26779 26804 26887 26799
+ 26802 26810
+ 2023 142
+ 26890 24256
= 26891 1
+ 64 127
+ 1 26893
+ 9285 26894
+ 9310 142
+ 5 26896
+ 2023 26897
= 26898 1
+ 9285 26893
+ 1 26900
+ 2023 26896
+ 5 26902
= 26903 8
+ 2023 22245
+ 9310 23493
= 26905 26906
spec 24433 64 24434
spec 26907 127 26908
refl 26901
law 26910
subst 26904 26900 26803 26909 26911
spec 24433 1 24434
spec 23495 26893 26913
subst 26899 26901 26804 26912 26914
+ 127 26810
+ 9285 26916
+ 142 24256
+ 2023 26918
= 26919 23493
= 26918 1
+ 127 64
+ 1 26922
+ 142 9310
+ 5 26924
= 26925 8
spec 12185 64 12186
refl 26923
law 26928
subst 26926 26922 26893 26927 26929
spec 15984 64 22027
subst 26921 26923 26894 26930 26931
refl 26917
law 26933
subst 26920 26916 26894 26932 26934
+ 26890 1
+ 2023 143
= 26936 26937
+ 901 5
+ 26939 1
= 26940 24429
all 26941
spec 23 9285 2941
spec 26942 127 26943
spec 26938 26810 26944
subst 26892 26917 26895 26935 26945
subst 26892 26895 26804 26915 26946
+ 26802 25188
+ 26890 25892
= 26949 26936
= 25892 1
= 25892 59
subst 26952 6 3336 5872 26755
subst 26951 26817 26810 26866 26953
refl 26948
law 26955
subst 26950 25188 26810 26954 26956
= 26777 26764
= 26776 1
= 26776 1006
subst 26960 6 3336 5872 26794
subst 26959 26818 26802 26851 26961
refl 26761
law 26963
subst 26958 26702 26802 26962 26964
subst 26778 26948 26889 26957 26965
subst 26778 26889 26804 26947 26966
subst 26778 26804 26779 26888 26967
subst 26778 26779 26762 26801 26968
mp 26763 26775 26969
mp 26735 26760 26970
mp 5052 2941 26971
intro 26972
gen 26973
mp 131 2941 26974
intro 26975
dne 26976
intro 26977
intro 26978
gen 26979
gen 26980
gen 26981
mp 242 26734 26982
intro 26983
+ 5 208
= 26985 0
= 208 0
imp 26986 26987
imp 232 26988
all 26989
= 17522 0
imp 26991 1498
ind 232
mp 26992 26993 7096
= 9 0
nz 8
law 26996
s 18
= 26998 1
+ 17 6
= 1 27000
addS 5 1
law 27002
refl 26985
law 27004
subst 27001 26985 9 27003 27005
subst 26999 26985 0 2941 27006
mp 26995 26997 27007
intro 27008
dne 27009
intro 27010
intro 27011
gen 27012
mp 26990 26994 27013
gen 27014
mp 234 26984 27015
intro 27016
spec 16789 1 16790
spec 10490 5 27018
spec 18603 1 18604
mp 123 27020 2941
mp 202 27021 2941
mp 201 27019 27022
mp 219 27023 2941
mp 19677 19678 27024
intro 27025
dne 27026
intro 27027
intro 27028
gen 27029
gen 27030
mp 230 27017 27031
intro 27032
mp 207 25503 2941
spec 325 1 2941
+ 322 5
= 27036 1
= 1 148
refl 150
law 27039
subst 27038 150 17 2941 27040
subst 1689 17 150 27041 4549
= 27036 143
+ 51 12592
+ 127 208
+ 142 6
= 1 27046
= 27046 1
+ 142 3336
= 27049 1
+ 51 12938
= 27051 328
refl 15980
law 27053
subst 27052 128 12592 26884 27054
+ 142 328
+ 51 143
= 27056 27057
spec 22019 51 22020
spec 27058 1 27059
subst 27050 15980 27044 27055 27060
= 27046 143
refl 27045
law 27063
subst 27062 208 328 17543 27064
subst 27048 15979 27044 27061 27065
subst 27047 27045 27044 27066 27064
+ 15934 1
+ 15977 5
= 27069 1
+ 15977 1
= 27071 27057
spec 5790 127 5791
spec 27072 1 27073
subst 27070 15980 27044 27055 27074
= 27036 13
refl 769
law 27077
subst 27076 412 15934 22567 27078
subst 27037 27068 27044 27075 27079
subst 27037 27044 27045 27067 27080
subst 27043 208 5 13549 27081
subst 27037 150 17 27042 27082
mp 10485 27035 27083
intro 27084
mp 327 2941 27085
intro 27086
gen 27087
mp 211 27034 27088
intro 27089
dne 27090
mp 10488 2941 27091
intro 27092
= 127 128
subst 27094 0 1 11679 15708
subst 11132 25 5 2941 27095
mp 37 2941 27096
intro 27097
dne 27098
mp 10488 2941 27099
intro 27100
mp 207 27093 27101
intro 27102
dne 27103
mp 10488 2941 27104
intro 27105
gen 27106
mp 122 2941 27107
intro 27108
dne 27109
intro 27110
intro 27111
gen 27112
gen 27113
mp 226 27033 27114
intro 27115
imp 201 89
= 8 183
imp 27118 89
all 27119
imp 27120 89
imp 27117 27121
all 27122
imp 221 27123
all 27124
imp 112 89
imp 27126 1662
all 27127
ind 221
mp 112 2941 2978
intro 27130
dne 27131
intro 27132
gen 27133
mp 27128 27129 27134
spec 190 1 2941
spec 189 17 27136
spec 26697 1 2941
imp 739 11375
spec 190 17 2941
spec 27139 1 27140
mp 136 27141 2941
subst 11347 208 5 13549 27142
mp 10488 2941 27143
intro 27144
mp 401 27138 27145
mp 393 27137 27146
subst 25879 208 5 13549 27147
mp 10393 2941 27148
intro 27149
gen 27150
mp 211 27034 27151
intro 27152
dne 27153
mp 27121 2941 27154
intro 27155
spec 112 6 2941
subst 25813 0 1 11679 27157
mp 27121 2941 27158
intro 27159
mp 207 27156 27160
intro 27161
dne 27162
intro 27163
gen 27164
intro 27165
gen 27166
mp 27125 27135 27167
mp 222 27116 27168
intro 27169
imp 26987 89
= 6 208
imp 27172 89
all 27173
imp 27174 89
imp 27171 27175
imp 213 27176
all 27177
= 0 208
imp 27179 89
all 27180
imp 27181 89
imp 1511 27182
ind 213
dne 14173
intro 27185
mp 27183 27184 27186
= 208 208
spec 27173 1 2941
refl 208
law 27190
mp 27188 27189 27191
intro 27192
intro 27193
intro 27194
gen 27195
mp 27178 27187 27196
mp 214 27170 27197
intro 27198
mp 201 27019 2941
spec 125 1 2941
spec 124 5 27201
subst 1652 5 1 2941 3304
mp 2612 27202 27203
mp 219 27200 27204
mp 19677 19678 27205
intro 27206
intro 27207
gen 27208
gen 27209
mp 205 27199 27210
intro 27211
nz 1
law 27213
= 26985 5856
+ 1 6
= 27216 17522
= 6 0
imp 27217 27218
+ 1 183
= 27220 13
= 183 5
imp 27221 27222
all 27223
spec 46 208 2941
spec 27224 0 27225
spec 27219 5 27226
= 27000 1
= 1 5858
refl 5856
law 27230
subst 27229 5856 5 5862 27231
subst 24016 5 5856 27232 2941
+ 17 3336
= 27234 1
spec 5774 1 5780
subst 27235 5788 24013 24023 27236
= 27000 25
subst 27238 208 328 17543 27005
subst 27228 23011 24013 27237 27239
subst 27228 24013 7 24031 27240
subst 27228 7 5856 27233 27241
mp 27215 27227 27242
mp 26987 27214 27243
mp 89 2941 27244
intro 27245
gen 27246
mp 194 2941 27247
intro 27248
dne 27249
intro 27250
gen 27251
mp 197 27212 27252
intro 27253
spec 11405 1 2941
+ 412 5
= 27256 208
= 1 150
refl 25
law 27259
subst 27258 25 5 2941 27260
subst 1652 5 25 27261 3304
= 27256 1
+ 51 42
s 25
s 150
= 1 27266
= 27266 1
+ 42 51
+ 12557 51
= 27270 1
+ 1 5761
spec 23012 17 23014
+ 1 5853
+ 5 15953
= 27275 8
refl 27274
law 27277
subst 27276 5853 5761 15952 27278
+ 12557 1
= 27280 5776
spec 22 17 21580
spec 27281 51 27282
subst 27271 27274 27272 27279 27283
subst 27271 27272 27264 27273 27284
s 42
= 1 27270
+ 42 0
s 27288
+ 12557 0
s 27290
= 27291 208
add0 42
law 27293
refl 27289
law 27295
subst 27292 27288 42 27294 27296
addS 42 0
law 27298
subst 27271 27289 27286 27297 27299
refl 27269
law 27301
subst 27287 27269 27286 27300 27302
= 27266 208
refl 27265
law 27305
subst 27304 25 42 12595 27306
subst 27268 27286 27269 27303 27307
subst 27268 27269 27264 27285 27308
subst 27267 27265 27264 27309 27306
+ 15934 5
= 27311 1
+ 51 150
= 27313 328
refl 5773
law 27315
subst 27314 25 42 12595 27316
= 27068 15980
spec 5790 17 5791
spec 27318 1 27319
subst 27312 5773 27264 27317 27320
= 27256 13
refl 184
law 27323
subst 27322 183 5761 15967 27324
subst 27263 5785 27264 27321 27325
subst 27263 27264 27265 27310 27326
subst 27257 25 5 27262 27327
mp 185 27255 27328
intro 27329
mp 11407 2941 27330
intro 27331
gen 27332
mp 122 2941 27333
intro 27334
dne 27335
intro 27336
gen 27337
gen 27338
mp 191 27254 27339
intro 27340
spec 145 1 2941
+ 128 5
= 27343 18
= 13069 128
= 12938 127
imp 27345 27346
= 19152 8
= 19151 5
imp 27348 27349
all 27350
spec 40 128 2941
spec 27351 17 27352
spec 27347 5 27353
+ 12938 17
= 27355 1
+ 1 12557
+ 148 5
= 1 27358
= 27358 1
+ 12857 5
= 27361 1
+ 5 12592
spec 32 127 21879
+ 17 12938
= 27365 25
refl 5776
law 27367
subst 27366 128 12592 26884 27368
+ 12857 1
+ 17 143
= 27370 27371
spec 5904 127 5905
spec 27372 1 27373
subst 27362 5776 27363 27369 27374
subst 27362 27363 27357 27364 27375
= 27358 13
refl 174
law 27378
subst 27377 150 12557 12882 27379
subst 27360 27280 27357 27376 27380
subst 27359 174 27357 27381 27379
+ 12592 5
+ 26807 17
= 27384 1
+ 1 150
+ 5 148
= 27387 8
refl 27386
law 27389
subst 27388 150 12557 12882 27390
+ 26807 1
= 27392 15983
spec 22 127 21580
spec 27393 5 27394
subst 27385 27386 27357 27391 27395
= 27355 42
refl 27343
law 27398
subst 27397 128 12592 26884 27399
subst 27356 27383 27357 27396 27400
subst 27356 27357 174 27382 27401
subst 27356 174 18 2941 27402
mp 27344 27354 27403
mp 129 27342 27404
intro 27405
mp 147 2941 27406
intro 27407
gen 27408
mp 177 2941 27409
intro 27410
dne 27411
intro 27412
gen 27413
gen 27414
gen 27415
mp 182 27341 27416
intro 27417
= 26331 161
imp 27419 89
all 27420
imp 27421 89
= 26343 1219
imp 27423 89
all 27424
imp 27425 89
+ 9285 1006
+ 1219 27427
= 27428 161
spec 27424 27427 2941
+ 2023 64
+ 15798 27431
= 27432 1155
= 1 8480
refl 584
law 27435
subst 27434 584 142 2941 27436
subst 3200 142 584 27437 8018
* 8480 5
+ 2023 27439
+ 15798 27440
* 8480 1
= 27441 27442
= 1 12938
refl 128
law 27445
subst 27444 128 17 2941 27446
subst 1689 17 128 27447 4549
= 27441 1
+ 9285 901
+ 4281 27450
+ 64 27451
* 584 128
* 8480 12938
= 1 27454
= 27454 1
+ 5 285
* 27457 12592
+ 17 621
* 27459 26807
= 27460 1
+ 64 9285
+ 4281 901
+ 27462 27463
+ 9310 2023
+ 1054 10012
+ 27465 27466
= 27467 1
+ 9285 27463
+ 64 27469
+ 2023 27466
+ 9310 27471
= 27472 22245
+ 2023 21512
+ 1054 23493
= 27474 27475
spec 24433 4281 24434
spec 27476 901 27477
refl 27470
law 27479
subst 27473 27469 27451 27478 27480
+ 27465 1
= 27482 26906
spec 22354 9285 22355
spec 27483 27463 27484
subst 27468 27470 27452 27481 27485
* 5 12592
* 285 12592
+ 27487 27488
* 17 26807
* 621 26807
+ 27490 27491
= 27492 1
+ 27462 27488
+ 27465 27491
= 27495 27482
= 27491 1
+ 1347 1219
+ 4251 15798
= 27499 1
+ 4281 1219
+ 1054 15798
= 27502 21512
spec 4266 127 4267
refl 27501
law 27505
subst 27503 1219 901 27504 27506
+ 1 15798
= 27499 27508
refl 27498
law 27510
subst 27509 1347 4281 22088 27511
subst 27500 27501 27463 27507 27512
* 621 8
+ 4251 1584
= 27514 27515
spec 13356 1 13357
spec 27516 127 27517
subst 27497 27498 27463 27513 27518
refl 27494
law 27520
subst 27496 27488 27463 27519 27521
+ 1 27491
= 27492 27523
= 27490 1
+ 59 9285
+ 69 2023
= 27527 24278
refl 27526
law 27529
subst 27528 59 64 9323 27530
spec 21646 1 21647
spec 72 127 27532
subst 27525 27526 27462 27531 27533
refl 27489
law 27535
subst 27524 27487 27462 27534 27536
subst 27493 27494 27464 27522 27537
* 27459 1
+ 70 1584
= 27539 27540
* 150 1
+ 370 59
= 27542 27543
all 27544
spec 80 5 2941
spec 27545 285 27546
spec 27541 12592 27547
subst 27461 27489 27464 27538 27548
subst 27461 27464 27452 27486 27549
* 27457 128
* 27459 12938
= 27552 27539
refl 27551
law 27554
subst 27553 128 12592 26884 27555
* 1 12938
= 27454 27557
spec 12664 5 12665
refl 27453
law 27560
subst 27558 584 27457 27559 27561
subst 27456 27551 27458 27556 27562
subst 27456 27458 27452 27550 27563
subst 27455 27453 27452 27564 27561
+ 4281 9285
+ 64 27566
+ 901 27567
+ 1054 2023
+ 9310 27569
+ 10012 27570
= 27571 1
+ 901 27566
+ 64 27573
+ 10012 27569
+ 9310 27575
= 27576 22245
= 27575 1
+ 901 9285
+ 4281 27579
+ 10012 2023
+ 1054 27581
= 27582 21512
+ 10012 1
+ 1 10012
= 27584 27585
spec 15 901 2941
spec 27586 9285 27587
refl 27580
law 27589
subst 27583 27579 27450 27588 27590
+ 10012 21512
+ 1054 27584
= 27592 27593
+ 10109 8
+ 10109 1
+ 5 27596
= 27595 27597
all 27598
spec 34 901 2941
spec 27599 4281 27600
spec 27594 9285 27601
subst 27578 27580 27451 27591 27602
refl 27574
law 27604
subst 27577 27573 27451 27603 27605
+ 10012 22245
+ 9310 27584
= 27607 27608
spec 27599 64 27600
spec 27609 27566 27610
subst 27572 27574 27452 27606 27611
* 584 1
+ 9285 27613
+ 901 27614
+ 10012 27440
= 27616 27584
= 27440 1
+ 64 4281
+ 9285 27619
+ 9310 1054
+ 2023 27621
= 27622 1
+ 9285 4281
+ 64 27624
+ 2023 1054
+ 9310 27626
= 27627 22245
spec 24279 4281 24280
refl 27625
law 27630
subst 27628 27624 27566 27629 27631
spec 26907 4281 26908
subst 27623 27625 27567 27632 27633
= 27440 23493
= 27439 1
* 27457 1
* 27459 5
= 27638 1
+ 59 1347
+ 69 4251
= 27641 1
+ 64 1347
+ 9310 4251
= 27644 22245
refl 27643
law 27646
subst 27645 1347 4281 22088 27647
= 27641 13325
refl 27640
law 27650
subst 27649 59 64 9323 27651
subst 27642 27643 27619 27648 27652
spec 27541 1 27547
subst 27639 27640 27619 27653 27654
= 27439 64
refl 27613
law 27657
subst 27656 584 27457 27559 27658
subst 27636 27637 27619 27655 27659
refl 27614
law 27661
subst 27635 27613 27619 27660 27662
subst 27618 27620 27567 27634 27663
refl 27615
law 27665
subst 27617 27614 27567 27664 27666
+ 1 27440
= 27441 27668
+ 1219 27614
refl 27670
law 27671
subst 27669 1219 901 27504 27672
subst 27449 27615 27568 27667 27673
subst 27449 27568 27452 27612 27674
subst 27449 27452 27453 27565 27675
subst 27443 128 17 27448 27676
subst 27433 584 142 27438 27677
mp 27429 27430 27678
intro 27679
mp 27426 2941 27680
intro 27681
gen 27682
mp 131 2941 27683
intro 27684
dne 27685
mp 27422 2941 27686
intro 27687
gen 27688
mp 146 2941 27689
intro 27690
dne 27691
intro 27692
intro 27693
gen 27694
gen 27695
gen 27696
gen 27697
mp 173 27418 27698
intro 27699
+ 15926 1
= 27701 148
imp 27702 89
all 27703
imp 27704 89
+ 1222 1
= 27706 15926
imp 27707 89
all 27708
imp 27709 89
+ 15926 8
= 27711 148
spec 27708 8 2941
+ 1222 18
= 27714 12592
+ 8480 1
= 27714 27716
= 27714 1
+ 5 15974
+ 1 27719
+ 584 128
+ 8480 12938
= 1 27722
= 27722 1
+ 27457 12592
+ 27459 26807
= 27726 1
+ 1 15974
+ 5 27728
spec 32 15974 21879
+ 285 12592
+ 5 27731
+ 621 26807
+ 17 27733
= 27734 25
= 27733 1
+ 1 15926
+ 5 1222
= 27738 8
spec 12664 127 12665
refl 27737
law 27741
subst 27739 15926 15974 27740 27742
+ 628 8
+ 5 2127
= 27744 27745
all 27746
spec 34 285 2941
spec 27747 1 27748
spec 12548 127 27749
subst 27736 27737 27728 27743 27750
refl 27732
law 27752
subst 27735 27731 27728 27751 27753
+ 27459 1
+ 17 1533
= 27755 27756
spec 5904 285 5905
spec 27757 12592 27758
subst 27727 27732 27729 27754 27759
subst 27727 27729 27720 27730 27760
+ 27457 128
+ 27459 12938
= 27763 27755
refl 27762
law 27765
subst 27764 128 12592 26884 27766
+ 1 12938
= 27722 27768
refl 27721
law 27770
subst 27769 584 27457 27559 27771
subst 27724 27762 27725 27767 27772
subst 27724 27725 27720 27761 27773
subst 27723 27721 27720 27774 27771
+ 15974 13
+ 142 621
+ 27777 13006
= 27778 1
+ 1 27457
+ 127 27780
+ 5 27459
+ 142 27782
= 27783 1
+ 127 27457
+ 1 27785
+ 142 27459
+ 5 27787
= 27788 8
+ 142 25
= 27790 27371
spec 22019 5 22020
spec 27791 285 27792
refl 27786
law 27794
subst 27789 27785 27719 27793 27795
spec 15984 27457 22027
subst 27784 27786 27720 27796 27797
+ 285 13
+ 127 27799
+ 621 13006
+ 142 27801
= 27802 143
= 27801 1
+ 1 584
+ 5 8480
= 27806 8
refl 27805
law 27808
subst 27807 584 27457 27559 27809
spec 12548 5 27749
subst 27804 27805 27780 27810 27811
refl 27800
law 27813
subst 27803 27799 27780 27812 27814
+ 27777 1
+ 142 1533
= 27816 27817
= 13080 22016
all 27819
spec 23 127 2941
spec 27820 285 27821
spec 27818 13 27822
subst 27779 27800 27781 27815 27823
subst 27779 27781 27720 27798 27824
+ 15974 8
+ 27777 18
= 27827 27816
refl 27826
law 27829
subst 27828 8 13 13032 27830
+ 1 18
= 27714 27832
refl 27711
law 27834
subst 27833 15926 15974 27740 27835
subst 27718 27826 27776 27831 27836
subst 27718 27776 27720 27825 27837
subst 27718 27720 27721 27775 27838
subst 27717 128 17 27448 27839
subst 27715 584 142 27438 27840
mp 27712 27713 27841
intro 27842
mp 27710 2941 27843
intro 27844
gen 27845
mp 131 2941 27846
intro 27847
dne 27848
mp 27705 2941 27849
intro 27850
gen 27851
mp 146 2941 27852
intro 27853
dne 27854
intro 27855
intro 27856
gen 27857
gen 27858
gen 27859
gen 27860
mp 160 27700 27861
intro 27862
= 15982 17
spec 5427 8 2941
+ 285 18
= 27866 1
= 27866 13
= 1 19151
subst 27869 12938 127 2941 19269
subst 3193 127 12938 27870 8007
+ 1 26807
+ 19151 5
= 1 27873
= 27873 1
+ 19449 5
= 27876 1
+ 5 11516
spec 32 142 21879
+ 17 584
= 27880 25
spec 12304 1 12305
refl 15983
law 27883
subst 27881 143 11516 27882 27884
+ 19449 1
+ 17 1408
= 27886 27887
spec 5904 142 5905
spec 27888 1 27889
subst 27877 15983 27878 27885 27890
subst 27877 27878 27872 27879 27891
= 27873 13
spec 12304 5 12305
refl 13069
law 27895
subst 27893 12938 26807 27894 27896
subst 27875 27392 27872 27892 27897
subst 27874 13069 27872 27898 27896
+ 142 13
+ 285 13006
= 27901 1
+ 5 19151
= 27903 8
refl 27768
law 27905
subst 27904 12938 26807 27894 27906
spec 12549 1 12550
spec 22018 5 27908
subst 27902 27768 27872 27907 27909
= 27866 1408
refl 15982
law 27912
subst 27911 8 13 13032 27913
subst 27867 27900 27872 27910 27914
subst 27867 27872 13069 27899 27915
subst 27868 12938 127 27871 27916
subst 27867 128 17 27448 27917
mp 27864 27865 27918
intro 27919
mp 5429 2941 27920
intro 27921
gen 27922
mp 131 2941 27923
intro 27924
dne 27925
mp 1393 2941 27926
intro 27927
gen 27928
mp 131 2941 27929
intro 27930
dne 27931
intro 27932
intro 27933
gen 27934
gen 27935
gen 27936
mp 141 27863 27937
intro 27938
= 5856 1
spec 121 0 2941
= 5858 1
subst 27942 5 1 2941 5862
mp 27940 27941 27943
intro 27944
intro 27945
gen 27946
gen 27947
mp 126 27939 27948
intro 27949
= 3306 208
spec 115 51 2941
= 1 6
subst 27953 208 328 17543 27191
subst 17521 328 208 27954 17519
mp 27951 27952 27955
intro 27956
gen 27957
mp 118 27950 27958
intro 27959
spec 110 1 2941
mp 3 27961 11081
intro 27962
gen 27963
mp 113 27960 27964
intro 27965
= 17522 1
spec 105 0 2941
mp 27967 27968 17526
intro 27969
gen 27970
mp 108 27966 27971
intro 27972
* 1 0
= 27974 0
spec 100 0 2941
mul0 1
law 27977
mp 27975 27976 27978
intro 27979
gen 27980
mp 103 27973 27981
intro 27982
spec 95 1 2941
mp 56 27984 4468
intro 27985
gen 27986
mp 98 27983 27987
intro 27988
spec 90 51 2941
mp 53 27990 21690
intro 27991
gen 27992
mp 93 27989 27993
intro 27994
* 69 208
* 17 236
= 27996 27997
imp 84 27998
all 27999
* 59 0
* 5 27974
= 28001 28002
ind 84
* 69 0
= 28005 1
= 10871 70
= 1 11662
refl 27974
law 28009
subst 28008 27974 0 27978 28010
refl 11662
law 28012
subst 28007 0 27974 28011 28013
= 1 10871
mul0 5
law 28016
subst 28015 11662 0 28017 28013
subst 2972 11662 28002 28014 28018
mul0 59
law 28020
subst 28006 0 28002 28019 28021
mp 28003 28004 28022
* 462 6
= 28024 1
+ 82 69
* 462 5
+ 28027 462
= 28028 1
+ 83 69
+ 24674 462
= 28031 1
+ 59 5
* 17 28033
+ 69 17
* 127 28035
= 28036 370
= 1 26782
mulS 5 1
law 28039
refl 236
law 28041
subst 28038 236 28033 28040 28042
refl 28034
law 28044
subst 28037 28033 236 28043 28045
= 1 28036
* 127 1675
+ 24674 370
= 28048 28049
spec 22419 59 22420
spec 28050 5 28051
subst 28047 28034 28030 28052 28045
subst 28032 28034 27997 28046 28053
= 28028 23825
refl 28026
law 28056
subst 28055 82 83 2941 28057
subst 28029 28030 27997 28054 28058
mulS 69 1
law 28060
subst 28025 28026 27997 28059 28061
intro 28062
gen 28063
mp 28000 28023 28064
gen 28065
gen 28066
mp 87 27995 28067
intro 28068
* 2226 5
= 28070 1
* 1 18
* 5 2226
= 28073 1
+ 1443 64
+ 9285 9310
= 28076 1
+ 70 64
+ 163 9310
= 28079 10831
spec 66 1 2941
spec 65 5 28081
refl 28078
law 28083
subst 28080 64 59 28082 28084
= 28076 26860
spec 65 17 28081
refl 28075
law 28088
subst 28086 1443 70 28087 28089
subst 28077 28078 77 28085 28090
* 5 128
+ 9285 59
= 28092 28093
spec 73 17 21682
spec 28094 5 28095
subst 28074 28075 77 28091 28096
* 2226 1
* 1 2226
= 28098 28099
spec 66 18 2941
spec 28100 1 28101
subst 28071 28072 77 28097 28102
gen 28103
gen 28104
gen 28105
mp 81 28069 28106
intro 28107
* 17 26985
+ 69 235
= 28109 28110
imp 72 28111
all 28112
* 5 17522
+ 59 11662
= 28114 28115
ind 72
* 17 5856
= 28118 1
= 69 1
+ 59 0
+ 69 0
= 28122 1675
refl 28121
law 28124
subst 28123 0 11662 28018 28125
= 1 28122
add0 59
law 28128
subst 28127 28121 59 28129 28125
subst 28120 28121 28115 28126 28130
= 28118 70
refl 28114
law 28133
subst 28132 17522 1 17526 28134
subst 28119 59 28115 28131 28135
mp 28116 28117 28136
* 127 27000
= 28138 1
* 17 9
* 127 26998
= 28141 1
+ 68 17
* 127 18
+ 28144 127
= 28145 1
+ 71 17
+ 462 163
+ 28148 127
= 28149 1
+ 70 17
+ 69 28151
+ 163 127
+ 462 28153
= 28154 1869
mulS 17 1
law 28156
subst 26703 235 28151 28157 26705
refl 28152
law 28159
subst 28155 28151 235 28158 28160
+ 28148 1
+ 462 10831
= 28162 28163
+ 11135 1
+ 1900 8
= 28165 28166
all 28167
spec 23 69 2941
spec 28168 70 28169
spec 28164 17 28170
subst 28150 28152 28110 28161 28171
= 28145 12592
refl 28143
law 28174
subst 28173 68 71 2941 28175
subst 28146 28147 28110 28172 28176
mulS 17 8
law 28178
subst 28142 28143 28110 28177 28179
= 28138 370
refl 28109
law 28182
subst 28181 26985 9 27003 28183
subst 28139 28140 28110 28180 28184
intro 28185
gen 28186
mp 28113 28137 28187
gen 28188
gen 28189
mp 75 28108 28190
intro 28191
= 236 25521
imp 65 28193
all 28194
= 27974 48
ind 65
= 11662 1
= 1 11084
spec 49 1 2941
refl 48
law 28201
subst 28199 48 0 28200 28202
subst 28198 0 48 28203 27978
mp 28196 28197 28204
= 26782 1
= 28035 1
+ 64 5
* 6 17
= 1 28209
spec 62 1 2941
spec 61 5 28211
refl 25521
law 28213
subst 28210 25521 28208 28212 28214
= 28035 42
refl 28033
law 28217
subst 28216 59 64 2941 28218
subst 28207 28208 25521 28215 28219
subst 28206 28033 25521 28220 28040
intro 28221
gen 28222
mp 28195 28205 28223
gen 28224
mp 67 28192 28225
intro 28226
* 6 208
+ 236 208
= 28228 28229
imp 61 28230
all 28231
+ 27974 0
= 25639 28233
ind 61
= 25643 1
+ 11662 0
= 1 28237
add0 27974
law 28239
refl 28233
law 28241
subst 28238 28233 27974 28240 28242
subst 2972 27974 28233 28243 28011
subst 28236 0 28233 28244 25647
mp 28234 28235 28245
* 183 6
= 28247 1
+ 11420 183
= 28249 1
+ 60 6
+ 69 5
+ 28252 183
= 28253 1
+ 60 5
s 28255
+ 28252 17
s 28257
= 28258 1
+ 28033 1
s 28260
+ 28035 5
s 28262
= 28263 1
+ 28033 208
+ 28035 6
= 28266 27216
refl 28265
law 28268
subst 28267 28033 236 28043 28269
= 1 28266
addS 28033 1
law 28272
subst 28271 28265 28261 28273 28269
subst 28264 28265 28229 28270 28274
= 28258 208
+ 28252 1
+ 1675 5
= 28277 28278
+ 554 1
+ 1869 5
= 28280 28281
all 28282
spec 29 59 2941
spec 28283 1 28284
spec 28279 5 28285
refl 28256
law 28287
subst 28276 28255 28260 28286 28288
subst 28259 28261 28229 28275 28289
addS 60 5
law 28291
subst 28254 28256 28229 28290 28292
= 28249 27220
subst 28294 58 60 2941 25767
subst 28250 28251 28229 28293 28295
mulS 6 1
law 28297
subst 28248 25765 28229 28296 28298
intro 28299
gen 28300
mp 28232 28246 28301
gen 28302
mp 63 28227 28303
intro 28304
* 51 208
= 28306 208
imp 56 28307
all 28308
* 51 0
= 28310 0
ind 56
mul0 51
law 28313
mp 28311 28312 28314
* 51 6
= 28316 1
+ 55 51
+ 251 51
= 28319 1
+ 55 0
s 28321
+ 251 0
s 28323
= 28324 1
subst 17536 55 1 2941 17538
= 28324 208
add0 55
law 28328
refl 28322
law 28330
subst 28327 28321 55 28329 28331
subst 28325 17508 208 28326 28332
addS 55 0
law 28334
subst 28320 28322 208 28333 28335
mulS 51 1
law 28337
subst 28317 28318 208 28336 28338
intro 28339
gen 28340
mp 28309 28315 28341
mp 57 28305 28342
intro 28343
= 21630 1
+ 27974 1
+ 11662 5
= 28347 1
= 28347 13
refl 28346
law 28350
subst 28349 27974 0 27978 28351
subst 28348 2 1 11081 28352
mulS 1 0
law 28354
subst 28345 28346 1 28353 28355
gen 28356
mp 54 28344 28357
intro 28358
* 0 208
= 28360 0
imp 49 28361
all 28362
= 4408 0
ind 49
mp 28364 28365 4425
* 0 6
= 28367 1
+ 48 0
+ 11084 0
= 28370 1
add0 48
law 28372
subst 28371 48 0 2941 28373
mulS 0 1
law 28375
subst 28368 28369 0 28374 28376
intro 28377
gen 28378
mp 28363 28366 28379
mp 50 28359 28380
intro 28381
= 128 25
imp 28383 5052
= 143 8
imp 28385 7034
all 28386
spec 40 17 2941
spec 28387 5 28388
spec 28384 1 28389
= 150 1
= 12557 1
spec 14 5 17518
subst 28392 13 8 28393 2941
subst 28391 42 8 28394 12595
mp 36 28390 28395
intro 28396
gen 28397
gen 28398
gen 28399
mp 47 28382 28400
intro 28401
+ 17 208
= 28403 26985
imp 28404 37
imp 38 28405
all 28406
= 5856 17522
imp 28408 119
ind 38
subst 27942 17522 1 17526 2941
subst 1915 5856 1 28411 27232
intro 28412
mp 28409 28410 28413
= 27265 9
inj 25 8
law 28416
+ 127 6
= 28418 1
subst 28419 26985 9 27003 2941
= 1 28418
addS 17 1
law 28422
refl 28403
law 28424
subst 28421 28403 27265 28423 28425
subst 27268 28403 9 28420 28426
mp 28415 28417 28427
mp 36 2941 28428
intro 28429
intro 28430
gen 28431
mp 28407 28414 28432
gen 28433
gen 28434
mp 41 28402 28435
intro 28436
+ 127 18
= 28438 1
+ 2226 5
= 28440 1
+ 13006 1
+ 13133 1
= 28443 22272
spec 5904 17 5905
spec 28444 1 28445
= 28440 13
spec 12593 5 12594
refl 19
law 28449
subst 28447 18 13006 28448 28450
subst 28441 28442 31 28446 28451
= 1 28440
+ 2226 1
= 28454 22271
spec 16002 5 16003
spec 28455 1 28456
subst 28453 19 20 28457 28450
subst 28439 19 31 28452 28458
gen 28459
gen 28460
gen 28461
mp 35 28437 28462
intro 28463
+ 17 13
+ 150 17
= 1 28466
spec 16002 1 16003
spec 5903 5 28468
refl 26
law 28470
subst 28467 26 28465 28469 28471
= 28438 128
refl 20
law 28474
subst 28473 8 13 13032 28475
subst 28439 28465 26 28472 28476
subst 28441 20 26 28477 28457
gen 28478
gen 28479
gen 28480
mp 30 28464 28481
intro 28482
+ 18 208
+ 17 26985
= 28484 28485
imp 21 28486
all 28487
+ 8 0
+ 5 17522
= 28489 28490
ind 21
+ 18 0
= 28493 1
= 18 25
= 1 5856
refl 17522
law 28497
subst 28496 17522 1 17526 28498
refl 8
law 28500
subst 28495 1 17522 28499 28501
add0 8
law 28503
subst 28494 8 28490 28502 28504
mp 28491 28492 28505
+ 2226 6
= 28507 1
s 19
s 28440
= 28510 1
s 20
s 28438
= 28513 1
+ 17 9
+ 127 26998
= 28516 128
refl 28515
law 28518
subst 28517 9 26985 27006 28519
= 1 28516
addS 17 8
law 28522
subst 28521 28515 28512 28523 28519
subst 28514 28515 28485 28520 28524
= 28510 208
refl 28509
law 28527
subst 28526 19 20 2941 28528
subst 28511 28512 28485 28525 28529
addS 18 1
law 28531
subst 28508 28509 28485 28530 28532
intro 28533
gen 28534
mp 28488 28506 28535
gen 28536
gen 28537
mp 24 28483 28538
intro 28539
= 26985 24008
imp 14 28541
all 28542
= 17522 2
ind 14
= 1 13070
refl 2
law 28547
subst 28546 2 1 11081 28548
subst 27940 1 2 28549 17526
mp 28544 28545 28550
s 13
= 1 24011
spec 11 1 2941
spec 10 5 28554
subst 28553 24008 28552 28555 24037
= 26998 208
refl 9
law 28558
subst 28557 8 13 2941 28559
subst 26999 28552 24008 28556 28560
subst 27228 9 24008 28561 27003
intro 28562
gen 28563
mp 28543 28551 28564
gen 28565
mp 16 28540 28566
intro 28567
+ 6 208
s 26985
= 28569 28570
imp 10 28571
all 28572
+ 208 0
= 28574 17523
ind 10
+ 6 0
= 28577 1
subst 27172 1 17522 28499 27191
add0 208
law 28580
subst 28578 208 17523 28579 28581
mp 28575 28576 28582
+ 183 6
= 28584 1
s 7
s 24014
= 28587 1
s 9
s 26998
= 28590 208
refl 28589
law 28592
subst 28591 9 26985 27006 28593
= 28587 208
refl 28586
law 28596
subst 28595 7 9 2941 28597
subst 28588 28589 28570 28594 28598
addS 6 1
law 28600
subst 28585 28586 28570 28599 28601
intro 28602
gen 28603
mp 28573 28583 28604
gen 28605
mp 12 28568 28606
intro 28607
+ 0 208
= 28609 208
imp 3 28610
all 28611
= 4419 0
ind 3
mp 28613 28614 4421
+ 0 6
= 28616 1
s 2
s 13070
= 28619 208
refl 28618
law 28621
subst 28620 2 1 2941 28622
addS 0 1
law 28624
subst 28617 28618 208 28623 28625
intro 28626
gen 28627
mp 28612 28615 28628
mp 4 28608 28629"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)))) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → ((∀ n0 : Nat, (((((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = ((n1 * n1) * n2)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 = ((n1 * n1) * n2)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((((((n2 * n2) * n1) = n0) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n3 * n3) * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (((∀ n0 : Nat, (((((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))))))))) → (((∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)))))))) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = ((n1 * n1) + (n2 * n2))) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n2 * n2) + (Nat.succ 0)) + (n1 * n3)) = (0 + (n1 * n4)))))) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False)))))) ∧ (∀ n0 : Nat, ((∀ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (n1 = (Nat.succ 0)))) → ((∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))) → False)))) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((n1 * n1) + (Nat.succ 0)) + (n0 * n2)) = (0 + (n0 * n3)))))))))) → ((∀ n0 : Nat, (((∃ n1 : Nat, (∃ n2 : Nat, (n0 = ((n1 * n1) + (n2 * n2))))) → (∃ n1 : Nat, (∃ n2 : Nat, ((n0 = ((n1 * n1) * n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5)))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, ((n0 = ((n1 * n1) * n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n3 * n3) + (Nat.succ 0)) + (n2 * n4)) = (0 + (n2 * n5))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (n0 = ((n1 * n1) + (n2 * n2)))))))) → ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((((n2 * n2) * n1) = n0) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((n3 * n3) * n4) = n1)) → (n3 = (Nat.succ 0))))))))))) → ((∀ n0 : Nat, (((∃ n1 : Nat, (∃ n2 : Nat, (n0 = ((n1 * n1) + (n2 * n2))))) → (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → ((∃ n3 : Nat, ((n1 * n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))))) → ((∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False))))))) → (∃ n3 : Nat, (n2 = (n3 + n3))))))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → ((∃ n3 : Nat, ((n1 * n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))))) → ((∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False))))))) → (∃ n3 : Nat, (n2 = (n3 + n3)))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (n0 = ((n1 * n1) + (n2 * n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))))))) :=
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
