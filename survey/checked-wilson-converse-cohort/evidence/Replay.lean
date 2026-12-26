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
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
* 14 2
= 82 31
imp 83 10
all 84
imp 85 10
z
= 6 87
imp 88 10
imp 86 89
all 90
all 91
s 87
= 14 93
imp 94 10
+ 93 2
= 96 0
imp 97 10
all 98
imp 99 10
+ 93 6
= 101 14
imp 100 102
+ 0 2
= 104 93
imp 105 10
all 106
imp 107 10
imp 108 88
imp 109 10
imp 103 110
imp 111 10
s 93
+ 113 2
* 93 6
s 115
= 114 116
imp 117 10
all 118
imp 119 10
* 2 116
+ 121 93
= 14 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 120 127
imp 128 10
* 24 6
s 130
+ 131 2
s 24
* 133 0
s 134
= 132 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 130
= 4 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
imp 64 148
imp 30 149
all 150
all 151
imp 23 10
imp 152 153
imp 154 10
imp 155 10
imp 129 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 161 10
all 162
imp 163 10
* 0 2
= 165 31
imp 166 10
all 167
imp 168 10
= 114 0
imp 170 10
all 171
imp 172 10
* 6 2
= 174 4
imp 175 10
all 176
imp 177 10
= 2 93
imp 179 10
= 2 0
imp 180 181
imp 178 182
all 183
imp 184 10
imp 173 185
imp 186 10
imp 169 187
imp 164 188
imp 112 189
imp 95 190
all 191
all 192
all 193
imp 194 10
imp 92 195
imp 196 10
imp 197 10
imp 81 198
imp 199 10"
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
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 127 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 188 123
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 127
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 136 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 127
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 183 127
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 142 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 212
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 127 17
* 363 59
* 163 70
= 364 365
all 366
all 367
all 368
all 369
= 231 142
imp 371 89
all 372
imp 373 89
= 8 142
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 127
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 183 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 127
imp 428 89
all 429
imp 430 89
imp 219 431
imp 244 432
all 433
= 7 127
imp 435 89
all 436
imp 437 89
* 6 142
s 439
* 440 1
* 298 142
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 184 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 127
imp 505 89
all 506
imp 507 89
= 59 142
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 184 379
imp 523 89
all 524
imp 525 89
v n6
* 183 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 127 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 215 394
all 573
all 574
s 142
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 127
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 219
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 184 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 142
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 142
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 119
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 119
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 143 5
imp 647 89
all 648
imp 649 89
* 183 142
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 127 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 127
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 184 527
imp 695 89
all 696
imp 697 89
* 183 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
= 48 5
imp 732 89
all 733
imp 734 89
imp 735 206
all 736
= 70 6
imp 738 89
all 739
imp 740 89
= 5 0
imp 742 89
imp 741 743
all 744
all 745
= 70 5
imp 747 89
all 748
imp 749 89
imp 207 123
imp 750 751
all 752
all 753
imp 283 119
imp 750 755
all 756
all 757
= 59 51
imp 759 89
all 760
imp 761 89
= 1 51
imp 762 763
all 764
= 8 0
imp 766 89
all 767
imp 768 89
imp 769 206
all 770
= 253 18
imp 772 89
all 773
imp 774 89
= 253 5
imp 776 89
all 777
imp 778 89
imp 775 779
imp 257 780
all 781
all 782
all 783
s 51
+ 785 1
* 51 5
s 787
= 786 788
imp 789 89
all 790
imp 791 89
* 1 788
+ 793 51
= 17 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 792 799
imp 800 89
= 184 0
imp 802 89
all 803
imp 804 89
* 183 5
s 806
+ 807 1
s 183
* 809 127
s 810
= 808 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 806
= 142 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
imp 340 824
imp 805 825
all 826
all 827
imp 801 89
imp 828 829
imp 830 89
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
* 183 705
s 841
= 7 842
imp 843 89
all 844
imp 845 89
v n9
* 1 842
+ 848 5
= 847 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 846 854
imp 855 89
imp 856 543
imp 526 857
all 858
all 859
= 184 127
imp 861 89
all 862
imp 863 89
= 379 658
imp 865 89
all 866
imp 867 89
imp 868 89
imp 656 869
imp 870 89
imp 871 543
imp 864 872
imp 860 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
imp 698 825
all 882
all 883
imp 694 89
imp 884 885
imp 886 89
imp 887 89
imp 801 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
s 527
= 184 897
imp 898 89
all 899
imp 900 89
imp 901 825
all 902
all 903
* 576 127
s 905
+ 906 1
s 576
* 908 5
s 909
= 907 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 905
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 923 89
imp 904 924
imp 925 89
imp 926 89
imp 801 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 896 935
all 936
all 937
imp 896 89
all 939
imp 940 89
all 941
imp 750 779
imp 257 943
all 944
all 945
all 946
= 680 910
imp 948 89
all 949
imp 950 89
+ 915 127
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 951 957
imp 958 89
imp 959 89
imp 904 960
imp 961 89
imp 962 89
imp 801 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
= 184 534
imp 972 89
all 973
imp 974 89
imp 975 825
all 976
all 977
* 578 5
s 979
= 680 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 127
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
imp 978 994
imp 995 89
imp 996 89
imp 801 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
* 183 1
= 5 1006
imp 1007 89
imp 1005 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 971 1013
all 1014
all 1015
imp 896 750
imp 240 1017
all 1018
all 1019
imp 119 750
all 1021
all 1022
= 680 788
imp 1024 89
all 1025
imp 1026 89
+ 793 127
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1027 1033
imp 1034 89
imp 1035 89
imp 828 1036
imp 1037 89
imp 1038 89
imp 801 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 763
all 1048
= 577 980
imp 1050 89
all 1051
imp 1052 89
+ 985 142
= 17 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
imp 1061 89
imp 978 1062
imp 1063 89
imp 1064 89
imp 801 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1005 119
imp 1073 1074
all 1075
all 1076
all 1077
+ 705 527
= 184 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 825
all 1084
all 1085
+ 527 142
s 1087
* 1088 5
s 1089
= 680 1090
imp 1091 89
all 1092
imp 1093 89
* 1 1090
+ 1095 127
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1094 1101
imp 1102 89
imp 1103 89
imp 1086 1104
imp 1105 89
imp 1106 89
imp 801 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 779
all 1116
all 1117
imp 896 1118
all 1119
all 1120
= 184 705
imp 1122 89
all 1123
imp 1124 89
imp 1125 825
all 1126
all 1127
* 897 5
s 1129
= 577 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 142
= 17 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 89
imp 1128 1144
imp 1145 89
imp 1146 89
imp 801 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1005 750
imp 1155 1156
all 1157
all 1158
imp 123 1159
all 1160
all 1161
imp 896 779
all 1163
imp 123 1164
imp 240 1165
all 1166
all 1167
= 17 51
imp 1169 89
+ 51 5
= 1171 17
imp 508 1172
= 128 51
imp 1174 89
all 1175
imp 1176 89
imp 1177 742
imp 1178 89
imp 1173 1179
imp 1180 89
= 253 6
imp 1182 89
all 1183
imp 1184 89
= 786 127
imp 1186 89
all 1187
imp 1188 89
imp 763 89
= 1 127
imp 1190 1191
imp 512 1192
all 1193
imp 1194 89
imp 1189 1195
imp 1196 89
imp 1185 1197
imp 896 1198
imp 1181 1199
imp 1170 1200
all 1201
all 1202
all 1203
imp 1204 89
imp 746 1205
imp 1206 89
hyp
mp 731 1208 1208
mp 746 1208 1208
mp 1204 1210 1208
intro 1211
mp 1207 1209 1212
intro 1213
intro 1214
= 51 17
imp 1216 89
= 51 1
imp 1218 89
= 786 5
imp 1220 89
all 1221
imp 1222 89
imp 1219 1223
imp 244 1224
spec 225 51 1208
spec 1225 17 1226
= 0 17
imp 1228 89
= 2 127
imp 1230 89
all 1231
imp 1232 89
= 0 1
imp 1234 89
imp 1235 244
imp 112 1236
spec 225 0 1208
spec 1237 17 1238
spec 112 17 1208
mp 1233 1239 1240
= 17 0
* 142 1
= 1243 6
imp 1244 89
all 1245
imp 1246 89
= 127 0
imp 1248 89
imp 1247 1249
spec 745 17 1208
spec 1250 1 1251
mp 1185 1252 1208
refl 0
law 1254
subst 206 0 17 1208 1255
mp 1242 1253 1256
intro 1257
mp 1229 1241 1258
mp 508 1227 1259
refl 51
law 1261
subst 763 51 17 1208 1262
mp 1169 1208 1263
intro 1264
mp 1217 1260 1265
mp 1189 1208 1266
imp 1191 89
spec 764 1 1208
+ 17 51
= 59 1270
imp 1271 89
all 1272
imp 1273 89
= 70 127
imp 1275 89
all 1276
imp 1277 89
= 70 150
imp 1279 89
all 1280
imp 1281 89
imp 1282 750
imp 1278 1283
spec 783 1 1208
spec 782 5 1285
spec 1284 51 1286
= 680 1130
imp 1288 89
all 1289
imp 1290 89
+ 1135 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1291 1297
imp 1298 89
imp 1299 89
imp 1128 1300
imp 1301 89
imp 1302 89
imp 801 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 750
spec 1167 1 1208
spec 1166 17 1313
spec 1237 1 1238
spec 112 1 1208
mp 112 1315 1316
= 1243 183
imp 1318 89
all 1319
imp 1320 89
* 379 1
= 1322 6
imp 1323 89
all 1324
imp 1325 89
= 142 0
imp 1327 89
imp 1326 1328
spec 745 127 1208
spec 1329 5 1330
mp 1321 1331 1208
= 48 142
imp 1333 89
all 1334
imp 1335 89
spec 736 127 1208
subst 383 1 0 1208 1208
mp 1336 1337 1338
mp 1248 1332 1339
intro 1340
subst 206 0 1 1208 1255
mp 206 1341 1342
intro 1343
mp 1235 1317 1344
mp 244 1314 1345
spec 267 1 1208
spec 266 17 1347
= 142 1
+ 51 17
= 1 298
= 298 1
+ 1 127
= 128 1353
spec 15 17 1208
spec 1354 51 1355
+ 127 51
= 1 1357
= 1357 1
+ 17 0
s 1360
+ 127 0
s 1362
= 1363 208
add0 17
law 1365
refl 1361
law 1367
subst 1364 1360 17 1366 1368
addS 17 0
law 1370
subst 1359 1361 183 1369 1371
refl 1270
law 1373
subst 1358 1270 183 1372 1374
subst 1352 1270 1350 1356 1375
refl 183
law 1377
subst 1351 183 1350 1376 1378
+ 51 127
= 1 1380
= 1350 127
imp 374 1382
= 143 51
imp 1384 89
all 1385
imp 1386 89
imp 1387 1242
imp 1388 89
imp 1383 1389
mp 1383 1208 1208
intro 1391
intro 1392
mp 1390 1208 1393
intro 1394
dne 1395
= 0 127
imp 1397 89
= 2 142
imp 1399 89
all 1400
imp 1401 89
spec 1237 127 1238
spec 112 127 1208
mp 1402 1403 1404
subst 206 0 127 1208 1255
mp 1248 1332 1406
intro 1407
mp 1398 1405 1408
mp 374 1396 1409
refl 1350
law 1411
subst 1381 1350 127 1410 1412
subst 1349 1350 183 1379 1413
spec 225 1 1208
spec 224 127 1415
spec 753 1 1208
spec 752 127 1417
mp 512 1418 1208
mp 1249 1419 1332
mp 378 1416 1420
mp 1191 1208 1208
intro 1422
mp 1268 1421 1423
subst 201 127 183 1414 1424
mp 302 1348 1425
mp 279 1346 1426
spec 1312 5 1427
mp 1073 1428 1208
mp 283 1287 1429
+ 5 51
= 183 1
= 1 1270
= 25 42
spec 15 5 1208
spec 1434 51 1435
refl 1431
law 1437
subst 1433 1431 1171 1436 1438
= 1270 1
+ 5 0
s 1441
= 1361 208
add0 5
law 1444
refl 1442
law 1446
subst 1443 1441 5 1445 1447
addS 5 0
law 1449
subst 1440 1442 6 1448 1450
subst 1433 1431 6 1451 1438
subst 1432 1431 1171 1436 1452
subst 1432 1171 1431 1439 1453
= 70 379
imp 1455 89
all 1456
imp 1457 89
= 1322 5
imp 1459 89
all 1460
imp 1461 89
imp 1462 750
imp 1458 1463
spec 946 1 1208
spec 945 127 1465
spec 1464 6 1466
mp 512 1467 1208
mp 1321 1468 1208
subst 750 6 1431 1454 1469
mp 1274 1430 1470
mp 762 1269 1471
mp 763 1208 1472
intro 1473
dne 1474
mp 1191 1208 1475
intro 1476
mp 1268 1477 1423
intro 1478
dne 1479
intro 1480
intro 1481
gen 1482
mp 1194 1267 1483
intro 1484
intro 1485
intro 1486
intro 1487
intro 1488
gen 1489
gen 1490
gen 1491
mp 1204 1215 1492
intro 1493
imp 1311 89
all 1495
spec 941 17 1208
= 1243 17
imp 1498 89
all 1499
imp 1500 89
= 1243 5
imp 1502 89
all 1503
imp 1504 89
= 1322 17
imp 1506 89
all 1507
imp 1508 89
imp 750 1462
imp 1509 1510
* 527 1
= 1512 17
imp 1513 89
all 1514
imp 1515 89
= 1512 5
imp 1517 89
all 1518
imp 1519 89
imp 750 1520
imp 1516 1521
all 1522
spec 946 127 1208
spec 1523 1 1524
spec 1511 5 1525
= 231 379
imp 1527 89
all 1528
imp 1529 89
= 184 847
imp 1531 89
all 1532
imp 1533 89
imp 1534 825
all 1535
all 1536
s 534
* 1538 5
s 1539
= 680 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 89
imp 1537 1554
imp 1555 89
imp 1556 89
imp 801 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1462
imp 1530 1566
spec 1019 127 1208
spec 1567 1 1568
mp 374 1569 1208
mp 1311 1570 1208
mp 1505 1526 1571
= 577 1540
imp 1573 89
all 1574
imp 1575 89
+ 1545 142
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1584 89
imp 1537 1585
imp 1586 89
imp 1587 89
imp 801 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 1312
v n10
= 184 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 825
all 1603
all 1604
s 705
* 1606 5
s 1607
= 577 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 142
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1605 1622
imp 1623 89
imp 1624 89
imp 801 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1565 750
imp 1633 1634
all 1635
+ 379 1
= 1637 5
imp 1638 89
all 1639
imp 1640 89
v n11
= 184 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 825
all 1647
all 1648
s 847
* 1650 5
s 1651
= 577 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 142
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1649 1666
imp 1667 89
imp 1668 89
imp 801 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 1156
all 1678
all 1679
imp 1641 1680
spec 1161 127 1208
spec 1681 17 1682
mp 147 1683 1208
spec 1636 1 1684
spec 1597 5 1685
mp 1311 1686 1208
mp 1073 1687 1208
mp 283 1572 1688
mp 1501 1208 1689
intro 1690
gen 1691
mp 1496 1497 1692
intro 1693
dne 1694
intro 1695
gen 1696
intro 1697
intro 1698
gen 1699
gen 1700
mp 1168 1494 1701
intro 1702
+ 847 379
= 184 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 825
all 1709
all 1710
+ 534 127
s 1712
* 1713 5
s 1714
= 577 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 142
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1711 1729
imp 1730 89
imp 1731 89
imp 801 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
+ 1598 527
= 184 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 825
all 1746
all 1747
+ 705 142
s 1749
* 1750 5
s 1751
= 680 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 127
= 17 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 1765 89
imp 1748 1766
imp 1767 89
imp 1768 89
imp 801 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 1505
+ 1642 527
= 184 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 825
all 1784
all 1785
+ 847 142
s 1787
* 1788 5
s 1789
= 680 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 127
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
imp 1803 89
imp 1786 1804
imp 1805 89
imp 1806 89
imp 801 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 1462
all 1816
+ 578 1
= 1818 1540
imp 1819 89
all 1820
imp 1821 89
+ 1545 379
= 17 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1822 1828
imp 1829 89
imp 1830 89
imp 1537 1831
imp 1832 89
imp 1833 89
imp 801 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
= 680 1608
imp 1843 89
all 1844
imp 1845 89
+ 1613 127
= 17 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1846 1852
imp 1853 89
imp 1854 89
imp 1605 1855
imp 1856 89
imp 1857 89
imp 801 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
v n12
+ 1867 527
= 184 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 825
all 1873
all 1874
+ 1598 142
s 1876
* 1877 5
s 1878
= 680 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 127
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
imp 1892 89
imp 1875 1893
imp 1894 89
imp 1895 89
imp 801 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 779
all 1905
all 1906
imp 1866 1907
spec 1120 142 1208
spec 1908 17 1909
mp 1842 1910 1208
spec 1817 1 1911
spec 1778 5 1912
imp 526 825
all 1914
all 1915
* 298 5
s 1917
= 1818 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 379
= 17 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1916 1932
imp 1933 89
imp 1934 89
imp 801 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
= 1 490
refl 143
law 1945
subst 1944 143 127 1208 1946
subst 1943 127 143 1947 1208
mp 1740 1913 1948
mp 257 1208 1949
intro 1950
gen 1951
mp 146 1208 1952
intro 1953
dne 1954
intro 1955
intro 1956
gen 1957
gen 1958
intro 1959
gen 1960
gen 1961
mp 1162 1703 1962
intro 1963
+ 705 897
= 184 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 825
all 1970
all 1971
+ 527 576
s 1973
* 1974 5
s 1975
= 680 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 127
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1972 1990
imp 1991 89
imp 1992 89
imp 801 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 779
all 2002
imp 1117 2003
all 2004
+ 534 0
= 184 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 825
all 2011
all 2012
+ 379 0
s 2014
* 2015 5
s 2016
= 680 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 127
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
imp 2030 89
imp 2013 2031
imp 2032 89
imp 2033 89
imp 801 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 750
all 2043
ind 1117
= 17 1
imp 2046 779
spec 1022 5 1208
spec 2047 1 2048
= 1818 1130
imp 2050 89
all 2051
imp 2052 89
+ 1135 379
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1128 2062
imp 2063 89
imp 2064 89
imp 801 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 1311 2046
imp 2073 2074
imp 1565 119
imp 1596 2076
all 2077
spec 1077 17 1208
spec 2078 5 2079
spec 2075 1 2080
mp 1073 2081 1208
= 577 1918
imp 2083 89
all 2084
imp 2085 89
+ 1923 142
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 2094 89
imp 1916 2095
imp 2096 89
imp 2097 89
imp 801 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
subst 2106 1360 17 1366 1208
mp 1005 2082 2107
mp 119 2049 2108
intro 2109
gen 2110
mp 2044 2045 2111
+ 847 534
= 184 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 825
all 2118
all 2119
+ 534 379
s 2121
* 2122 5
s 2123
= 680 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 127
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
imp 2120 2138
imp 2139 89
imp 2140 89
imp 801 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
s 148
* 2150 1
= 5 2151
imp 2152 89
imp 2149 2153
imp 2154 89
imp 2155 89
all 2156
s 1079
= 184 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 825
all 2163
all 2164
s 1088
* 2166 5
s 2167
= 680 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 127
= 17 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
imp 2181 89
imp 2165 2182
imp 2183 89
imp 2184 89
imp 801 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
s 2113
= 184 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 825
all 2199
all 2200
s 2122
* 2202 5
s 2203
= 680 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 127
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2201 2218
imp 2219 89
imp 2220 89
imp 801 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
+ 1598 705
= 184 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 825
all 2235
all 2236
* 2158 5
s 2238
= 680 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 127
= 17 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
imp 2252 89
imp 2237 2253
imp 2254 89
imp 2255 89
imp 801 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
+ 379 127
s 2265
* 2266 1
= 5 2267
imp 2268 89
imp 2264 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2229 2274
spec 1015 150 1208
spec 2275 1 2276
+ 127 6
s 150
+ 142 183
= 2280 1
+ 5 127
+ 51 2282
= 1 2150
= 2150 1
+ 2282 51
+ 17 142
+ 2287 51
= 2288 1
+ 5 1380
+ 17 231
+ 51 25
= 2291 2292
+ 127 8
+ 5 128
= 2294 2295
all 2296
spec 34 5 1208
spec 2297 51 2298
spec 2293 127 2299
+ 5 1357
+ 142 51
+ 17 2302
= 2303 25
+ 1 142
= 143 2305
spec 15 127 1208
spec 2306 51 2307
refl 2301
law 2309
subst 2304 1357 1380 2308 2310
+ 2287 1
+ 17 143
= 2312 2313
= 174 2294
all 2315
spec 23 5 1208
spec 2316 127 2317
spec 2314 51 2318
subst 2289 2301 2290 2311 2319
subst 2289 2290 2283 2300 2320
s 2282
= 1 2288
+ 2282 0
s 2324
+ 2287 0
s 2326
= 2327 208
add0 2282
law 2329
refl 2325
law 2331
subst 2328 2324 2282 2330 2332
addS 2282 0
law 2334
subst 2289 2325 2322 2333 2335
refl 2286
law 2337
subst 2323 2286 2322 2336 2338
= 2150 208
spec 2306 5 2307
refl 2279
law 2342
subst 2340 150 2282 2341 2343
subst 2285 2322 2286 2339 2344
subst 2285 2286 2283 2321 2345
subst 2284 2279 2283 2346 2343
+ 127 1171
+ 142 1350
= 2349 1
+ 51 150
+ 51 148
= 2352 231
refl 2351
law 2354
subst 2353 150 2282 2341 2355
+ 142 231
+ 51 143
= 2357 2358
+ 379 8
+ 5 1637
= 2360 2361
all 2362
spec 34 127 1208
spec 2363 51 2364
spec 2359 5 2365
subst 2350 2351 2283 2356 2366
= 2280 143
refl 2278
law 2369
subst 2368 6 1171 1453 2370
subst 2281 2348 2283 2367 2371
subst 2281 2283 2279 2347 2372
subst 2106 2278 2279 2373 1208
mp 2193 2277 2374
= 1 17
refl 5
law 2377
subst 2376 5 2151 1208 2378
* 1 2150
* 5 2266
= 2381 1
* 1 17
* 1 142
+ 2383 2384
+ 1 2385
* 2266 5
= 1 2387
= 2387 1
+ 51 2287
* 2390 1
+ 127 379
+ 51 2392
* 2393 5
= 2394 1
* 2287 1
+ 55 2396
* 2392 5
+ 787 2398
= 2399 1
+ 1 2396
+ 5 2398
= 2402 8
= 2398 1
+ 70 1243
* 379 5
+ 163 2406
= 2407 1
+ 2383 1243
* 5 127
+ 2410 2406
+ 2410 1
= 2411 2412
* 1 379
= 1322 2414
spec 66 142 1208
spec 2415 1 2416
refl 2409
law 2418
subst 2413 1243 2384 2417 2419
+ 1 2406
= 2407 2421
* 1 127
= 253 2423
spec 66 17 1208
spec 2424 1 2425
refl 2405
law 2427
subst 2422 70 2383 2426 2428
subst 2408 2409 2385 2420 2429
* 2392 1
+ 253 1322
= 2431 2432
+ 142 5
* 2434 1
+ 1243 59
= 2435 2436
all 2437
spec 80 17 1208
spec 2438 142 2439
spec 2433 1 2440
subst 2404 2405 2385 2430 2441
refl 2401
law 2443
subst 2403 2396 2385 2442 2444
+ 1 2398
= 2399 2446
spec 56 1 1208
refl 2397
law 2449
subst 2447 55 1 2448 2450
subst 2400 2401 2386 2445 2451
* 2393 1
+ 55 2431
= 2453 2454
* 1171 1
+ 55 59
= 2456 2457
all 2458
spec 80 51 1208
spec 2459 2287 2460
spec 2455 1 2461
subst 2395 2397 2386 2452 2462
= 2387 64
= 2266 1
+ 2392 51
= 2466 1
+ 51 142
+ 17 2468
+ 127 231
+ 51 128
= 2470 2471
+ 142 8
+ 5 143
= 2473 2474
all 2475
spec 34 17 1208
spec 2476 51 2477
spec 2472 142 2478
+ 379 51
+ 127 2480
= 2481 128
+ 1 379
= 1637 2483
spec 15 142 1208
spec 2484 51 2485
refl 2303
law 2487
subst 2482 2302 2468 2486 2488
+ 2392 1
+ 127 1637
= 2490 2491
+ 2434 1
= 2493 2473
all 2494
spec 23 17 1208
spec 2495 142 2496
spec 2492 51 2497
subst 2467 2303 2469 2489 2498
subst 2467 2469 2390 2479 2499
s 2287
= 1 2466
+ 2392 0
s 2503
= 2504 208
add0 2287
law 2506
refl 2327
law 2508
subst 2505 2326 2287 2507 2509
addS 2287 0
law 2511
subst 2467 2327 2501 2510 2512
refl 2288
law 2514
subst 2502 2288 2501 2513 2515
= 2266 208
spec 2484 17 2485
refl 2150
law 2519
subst 2517 148 2287 2518 2520
subst 2465 2501 2288 2516 2521
subst 2465 2288 2390 2500 2522
refl 2151
law 2524
subst 2464 2150 2390 2523 2525
subst 2389 2391 2386 2463 2526
subst 2388 2151 2386 2527 2525
* 1 2390
* 5 2393
= 2530 1
* 1 2287
+ 52 2532
* 5 51
* 5 2392
+ 2534 2535
= 2536 1
+ 1 2532
+ 5 2535
= 2539 8
* 5 128
+ 2410 59
= 2541 2542
spec 74 1 1208
spec 73 17 2544
spec 2543 142 2545
refl 2538
law 2547
subst 2540 2532 2385 2546 2548
+ 1 2535
= 2536 2550
spec 53 1 1208
refl 2533
law 2553
subst 2551 52 1 2552 2554
subst 2537 2538 2386 2549 2555
* 5 231
+ 2534 59
= 2557 2558
spec 73 51 2544
spec 2559 2287 2560
subst 2531 2533 2386 2556 2561
= 2381 59
refl 2380
law 2564
subst 2563 2150 2390 2523 2565
subst 2382 2529 2386 2562 2566
subst 2382 2386 2151 2528 2567
= 1322 69
imp 2569 89
all 2570
imp 2571 89
imp 1509 2572
= 1512 69
imp 2574 89
all 2575
imp 2576 89
imp 1516 2577
all 2578
spec 264 127 1208
spec 2579 1 2580
spec 2573 2150 2581
imp 2264 1462
spec 2583 1 1208
mp 2149 2584 1208
mp 1505 2582 2585
subst 1462 2380 2151 2568 2586
subst 1462 2151 5 2379 2587
intro 2588
mp 2152 1208 1208
intro 2590
intro 2591
mp 2154 1208 2592
intro 2593
dne 2594
mp 2152 2589 2595
intro 2596
mp 2149 1208 1208
intro 2598
intro 2599
mp 2154 1208 2600
intro 2601
dne 2602
mp 2149 2597 2603
intro 2604
mp 2155 2605 1208
mp 1501 1208 2606
intro 2607
gen 2608
mp 2157 2375 2609
intro 2610
dne 2611
intro 2612
gen 2613
intro 2614
gen 2615
mp 2005 2112 2616
intro 2617
gen 2618
gen 2619
mp 1121 1964 2620
intro 2621
= 184 1538
imp 2623 89
all 2624
imp 2625 89
imp 2626 825
all 2627
all 2628
s 578
* 2630 5
s 2631
= 577 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 142
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
imp 2645 89
imp 2629 2646
imp 2647 89
imp 2648 89
imp 801 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
= 680 2632
imp 2658 89
all 2659
imp 2660 89
+ 2637 127
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2661 2667
imp 2668 89
imp 2669 89
imp 2629 2670
imp 2671 89
imp 2672 89
imp 801 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 119
imp 2657 2682
all 2683
all 2684
imp 1077 2685
all 2686
= 577 788
imp 2688 89
all 2689
imp 2690 89
+ 793 142
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 89
imp 828 2700
imp 2701 89
imp 2702 89
imp 801 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 1047 119
imp 2711 2712
all 2713
all 2714
ind 1077
= 1 5
spec 1048 1 1208
mp 1047 2718 1208
refl 1
law 2720
subst 2717 1 51 2719 2721
spec 1048 5 1208
mp 2711 2723 1208
subst 2046 51 1 2722 2724
intro 2725
intro 2726
gen 2727
gen 2728
mp 2715 2716 2729
= 17 303
imp 2731 89
imp 1311 2732
imp 2733 89
imp 2734 89
all 2735
= 184 1606
imp 2737 89
all 2738
imp 2739 89
imp 2740 825
all 2741
all 2742
s 897
* 2744 5
s 2745
= 680 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 127
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
imp 2743 2760
imp 2761 89
imp 2762 89
imp 801 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
= 5 586
imp 2772 89
imp 1565 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2771 2778
spec 1015 17 1208
spec 2779 5 2780
mp 2657 2781 1208
= 17 586
imp 2783 89
imp 1565 2784
imp 2785 89
imp 2786 89
all 2787
= 577 2746
imp 2789 89
all 2790
imp 2791 89
+ 2751 142
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 2800 89
imp 2743 2801
imp 2802 89
imp 2803 89
imp 801 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
= 184 1650
imp 2813 89
all 2814
imp 2815 89
imp 2816 825
all 2817
all 2818
s 1538
* 2820 5
s 2821
= 680 2822
imp 2823 89
all 2824
imp 2825 89
* 1 2822
+ 2827 127
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2826 2833
imp 2834 89
imp 2835 89
imp 2819 2836
imp 2837 89
imp 2838 89
imp 801 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
* 578 1
= 5 2848
imp 2849 89
imp 1866 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2847 2855
spec 1015 127 1208
spec 2856 5 2857
mp 2812 2858 1208
= 127 17
* 578 17
= 2861 1
mp 2783 1208 1208
intro 2863
intro 2864
mp 2785 1208 2865
intro 2866
dne 2867
refl 17
law 2869
subst 1191 17 586 2868 2870
= 2861 2848
= 1818 1608
imp 2873 89
all 2874
imp 2875 89
+ 1613 379
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 1605 2885
imp 2886 89
imp 2887 89
imp 801 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 1866 2046
imp 2896 2897
= 680 1652
imp 2899 89
all 2900
imp 2901 89
+ 1657 127
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
imp 1649 2911
imp 2912 89
imp 2913 89
imp 801 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 119
imp 1677 2923
all 2924
spec 2925 5 1208
spec 2898 1 2926
= 127 583
imp 2928 89
imp 1596 2929
mp 1596 1208 1208
intro 2931
intro 2932
mp 2930 1208 2933
intro 2934
dne 2935
mp 1596 2927 2936
mp 1565 1208 1208
intro 2938
intro 2939
mp 2785 1208 2940
intro 2941
dne 2942
mp 1565 2937 2943
refl 583
law 2945
subst 2872 5 1 2944 2946
subst 2862 586 17 2871 2947
mp 2928 1208 1208
intro 2949
intro 2950
mp 2930 1208 2951
intro 2952
dne 2953
subst 1349 583 17 2948 2954
mp 2860 1208 2955
intro 2956
gen 2957
mp 2788 2859 2958
intro 2959
dne 2960
mp 37 1208 2961
intro 2962
gen 2963
mp 2736 2782 2964
intro 2965
dne 2966
intro 2967
intro 2968
gen 2969
gen 2970
intro 2971
gen 2972
mp 2687 2730 2973
mp 1078 2622 2974
intro 2975
= 5 51
* 51 17
s 2978
= 577 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 142
= 127 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
= 7 2979
imp 2993 89
all 2994
imp 2995 89
+ 2984 5
= 127 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
= 127 1
imp 3004 3005
imp 2992 3006
* 51 127
s 3008
= 184 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 17
= 142 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
= 7 3009
imp 3023 89
all 3024
imp 3025 89
+ 3014 5
= 142 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
imp 3034 119
imp 3022 3035
all 3036
= 527 477
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 475 3042
imp 3043 89
= 527 632
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 631 3049
imp 3050 89
imp 3051 119
imp 3044 3052
all 3053
all 3054
all 3055
spec 645 5 1208
spec 3056 1 3057
spec 643 0 3058
spec 3037 17 3059
spec 3007 51 3060
mp 1035 3061 1208
mp 801 3062 1208
intro 3063
mp 1035 1208 1208
intro 3065
intro 3066
mp 1037 1208 3067
intro 3068
dne 3069
mp 1035 3064 3070
intro 3071
mp 828 1208 1208
intro 3073
intro 3074
mp 1037 1208 3075
intro 3076
dne 3077
mp 828 3072 3078
intro 3079
mp 1038 1208 1208
intro 3081
intro 3082
mp 1040 1208 3083
intro 3084
dne 3085
mp 1038 3080 3086
intro 3087
mp 801 1208 1208
intro 3089
intro 3090
mp 1040 1208 3091
intro 3092
dne 3093
mp 801 3088 3094
intro 3095
mp 1041 3096 1208
mp 1169 1208 3097
intro 3098
gen 3099
mp 1043 1208 3100
intro 3101
dne 3102
mp 2977 1208 3103
intro 3104
gen 3105
mp 1046 1208 3106
intro 3107
dne 3108
intro 3109
gen 3110
mp 1049 2976 3111
intro 3112
spec 92 5 1208
subst 779 5 1 1208 3114
intro 3115
gen 3116
gen 3117
mp 1023 3113 3118
intro 3119
= 17 208
imp 3121 89
all 3122
spec 352 5 1208
mp 240 3124 1208
= 17 58
imp 3126 89
imp 896 3127
imp 3128 89
imp 3129 89
all 3130
= 184 578
imp 3132 89
all 3133
imp 3134 89
imp 3135 825
all 3136
all 3137
s 298
* 3139 5
s 3140
= 577 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 142
= 17 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
imp 3154 89
imp 3138 3155
imp 3156 89
imp 3157 89
imp 801 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
spec 1015 1 1208
spec 1014 5 3167
subst 1943 17 208 1208 1208
mp 3166 3168 3169
= 1243 127
imp 3171 89
all 3172
imp 3173 89
spec 3172 1 1208
* 142 5
= 3176 1
subst 1191 17 58 1208 2870
= 3176 64
refl 253
law 3180
subst 3179 127 6 1208 3181
subst 3177 58 17 3178 3182
mp 254 3175 3183
intro 3184
intro 3185
mp 3126 1208 1208
intro 3187
intro 3188
mp 3128 1208 3189
intro 3190
dne 3191
mp 3126 3186 3192
intro 3193
mp 896 1208 1208
intro 3195
intro 3196
mp 3128 1208 3197
intro 3198
dne 3199
mp 896 3194 3200
intro 3201
mp 3129 3202 1208
mp 3174 1208 3203
intro 3204
gen 3205
mp 3131 3170 3206
intro 3207
dne 3208
mp 257 1208 3209
intro 3210
gen 3211
mp 3123 3125 3212
intro 3213
dne 3214
intro 3215
intro 3216
gen 3217
gen 3218
mp 1020 3120 3219
intro 3220
imp 2736 89
= 127 586
imp 3223 89
imp 1565 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
s 2861
= 7 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 5
= 127 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
imp 3243 89
all 3244
= 379 333
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 322 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
all 3255
spec 350 5 1208
spec 3256 1 3257
spec 348 127 3258
= 142 2848
imp 3260 89
imp 1866 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
spec 3264 1 1208
= 142 794
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 792 3272
imp 3273 89
= 527 333
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 322 3279
imp 3280 89
= 527 817
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 815 3286
imp 3287 89
imp 3281 3288
imp 1125 3289
all 3290
all 3291
= 184 1130
imp 3293 89
all 3294
imp 3295 89
+ 1135 17
= 142 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3304 89
imp 3292 3305
imp 3306 89
imp 3307 89
imp 3274 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
spec 1563 17 1208
= 786 2979
imp 3315 89
all 3316
imp 3317 89
+ 2984 51
= 127 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
* 809 142
s 3327
= 808 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 806
= 379 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 871 3341
imp 975 3342
all 3343
all 3344
imp 3345 3244
imp 3346 89
imp 3347 89
imp 3326 3348
imp 3349 89
spec 3311 5 1208
mp 3326 1208 1208
= 680 1606
imp 3353 89
all 3354
imp 3355 89
= 7 399
imp 3357 89
all 3358
imp 3359 89
* 1 399
+ 3361 5
= 527 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
+ 1918 1
* 3139 379
s 3371
= 3370 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 1917
= 527 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 3369 3385
imp 3356 3386
* 809 527
s 3388
= 808 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 806
= 534 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
imp 543 3402
imp 2816 3403
all 3404
spec 3405 5 1208
spec 3387 1 3406
+ 534 1
= 3408 1538
imp 3409 89
all 3410
imp 3411 89
= 680 705
imp 3413 89
all 3414
imp 3415 89
+ 705 1
= 3417 5
imp 3418 89
all 3419
imp 3420 89
= 680 5
imp 3422 89
all 3423
imp 3424 89
imp 3421 3425
imp 3416 3426
= 577 17
imp 3428 89
all 3429
imp 3430 89
= 577 5
imp 3432 89
all 3433
imp 3434 89
imp 123 3435
imp 3431 3436
all 3437
spec 140 6 1208
spec 3438 527 3439
spec 3427 897 3440
mp 975 3441 1208
spec 117 527 1208
mp 3412 3442 3443
mp 2626 3407 3444
mp 871 3445 1208
intro 3446
intro 3447
gen 3448
gen 3449
mp 3345 1208 3450
mp 3243 3451 1208
intro 3452
mp 3347 3352 3453
intro 3454
mp 3350 3351 3455
intro 3456
mp 3313 3314 3457
intro 3458
mp 1565 1208 3459
+ 980 1
* 2630 17
s 3462
= 3461 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 979
= 127 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
= 577 3463
imp 3477 89
all 3478
imp 3479 89
+ 3468 142
= 127 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
* 2744 127
s 3489
= 1818 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 379
= 142 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
= 7 3490
imp 3504 89
all 3505
imp 3506 89
+ 3495 5
= 142 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
imp 3515 1349
imp 3503 3516
* 2820 142
s 3518
= 184 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 17
= 379 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
= 7 3519
imp 3533 89
all 3534
imp 3535 89
+ 3524 5
= 379 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 119
imp 3532 3545
all 3546
= 184 399
imp 3548 89
all 3549
imp 3550 89
+ 3361 17
= 527 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
imp 3369 119
imp 3559 3560
all 3561
all 3562
= 534 477
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 475 3568
imp 3569 89
= 534 632
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 631 3575
imp 3576 89
imp 3577 119
imp 3570 3578
all 3579
all 3580
all 3581
spec 645 17 1208
spec 3582 5 3583
spec 3563 576 3584
spec 3547 127 3585
spec 3517 586 3586
mp 3488 3587 1208
= 1818 578
imp 3589 89
all 3590
imp 3591 89
+ 897 1
= 3593 897
imp 3594 89
all 3595
imp 3596 89
* 897 127
s 3598
= 7 3599
imp 3600 89
all 3601
imp 3602 89
* 1 3599
+ 3604 5
= 142 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3603 3610
imp 3611 89
+ 1130 1
= 3613 3490
imp 3614 89
all 3615
imp 3616 89
+ 3495 1129
= 142 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3617 3623
imp 3624 89
imp 3612 3625
imp 3597 3626
imp 2626 3342
all 3628
spec 3629 142 1208
spec 3627 1 3630
spec 107 576 1208
mp 3592 3631 3632
mp 3243 3633 1208
mp 3476 3588 3634
mp 3223 3460 3635
intro 3636
mp 3226 3267 3637
intro 3638
mp 3266 1208 3639
intro 3640
gen 3641
mp 3245 3259 3642
intro 3643
dne 3644
intro 3645
mp 959 1208 1208
intro 3647
intro 3648
mp 961 1208 3649
intro 3650
dne 3651
mp 959 3646 3652
intro 3653
mp 904 1208 1208
intro 3655
intro 3656
mp 961 1208 3657
intro 3658
dne 3659
mp 904 3654 3660
intro 3661
mp 962 1208 1208
intro 3663
intro 3664
mp 964 1208 3665
intro 3666
dne 3667
mp 962 3662 3668
intro 3669
mp 964 1208 3091
intro 3671
dne 3672
mp 801 3670 3673
intro 3674
mp 965 3675 1208
mp 3229 1208 3676
intro 3677
gen 3678
mp 967 1208 3679
intro 3680
dne 3681
mp 3222 1208 3682
intro 3683
gen 3684
mp 970 1208 3685
intro 3686
dne 3687
intro 3688
gen 3689
gen 3690
mp 1016 3221 3691
intro 3692
= 1322 127
imp 3694 89
all 3695
imp 3696 89
* 142 59
= 3698 17
spec 3695 59 1208
* 379 69
= 3701 1
* 3176 1
* 379 17
* 3704 5
= 3705 1
= 3705 64
refl 3703
law 3708
subst 3707 3176 127 1208 3709
subst 3706 253 17 1208 3710
= 1 3705
* 3704 1
* 379 70
= 3713 3714
* 527 5
* 3716 1
* 527 59
= 3717 3718
all 3719
spec 86 142 1208
spec 3720 5 3721
spec 3715 1 3722
subst 3712 3703 3698 3723 3709
subst 3702 3703 17 3711 3724
mp 3699 3700 3725
intro 3726
mp 3697 1208 3727
intro 3728
gen 3729
mp 256 1208 3730
intro 3731
dne 3732
mp 1501 1208 3733
intro 3734
gen 3735
mp 256 1208 3736
intro 3737
dne 3738
intro 3739
intro 3740
gen 3741
gen 3742
gen 3743
mp 947 3693 3744
intro 3745
imp 971 89
all 3747
imp 3748 89
imp 941 3749
all 3750
imp 1047 89
all 3752
imp 3753 89
ind 941
spec 3752 51 1208
mp 840 3756 1208
intro 3757
mp 3754 3755 3758
imp 2681 89
all 3760
imp 3761 89
spec 3760 58 1208
* 578 127
s 3764
+ 3765 1
= 3766 2632
imp 3767 89
all 3768
imp 3769 89
+ 2637 3764
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3778 89
imp 2629 3779
imp 3780 89
imp 3781 89
imp 801 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 1005 3790
spec 937 5 1208
spec 3791 1 3792
mp 896 3793 1208
mp 935 3763 3794
intro 3795
mp 3762 1208 3796
intro 3797
gen 3798
mp 940 1208 3799
intro 3800
dne 3801
intro 3802
gen 3803
mp 3751 3759 3804
mp 942 3746 3805
intro 3806
* 578 142
s 3808
+ 3809 1
= 3810 2632
imp 3811 89
all 3812
imp 3813 89
+ 2637 3808
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 89
imp 2629 3823
imp 3824 89
imp 3825 89
imp 801 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
* 897 379
s 3835
+ 3836 1
= 3837 2746
imp 3838 89
all 3839
imp 3840 89
+ 2751 3835
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3849 89
imp 2743 3850
imp 3851 89
imp 3852 89
imp 801 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
= 7 396
imp 3862 89
all 3863
imp 3864 89
* 1 396
+ 3866 5
= 527 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3865 3872
imp 3873 89
imp 3874 340
imp 2740 3875
all 3876
all 3877
imp 3878 89
imp 3849 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 543 340
imp 2816 3887
all 3888
all 3889
imp 3890 89
imp 2835 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
* 298 17
= 847 707
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 704 3905
imp 3906 89
imp 3907 340
imp 698 3908
all 3909
all 3910
imp 3911 89
imp 694 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
all 3920
all 3921
spec 730 5 1208
spec 3922 1 3923
spec 728 298 3924
spec 3899 3900 3925
* 1538 527
s 3927
+ 3928 1
= 3929 2822
imp 3930 89
all 3931
imp 3932 89
+ 2827 3927
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 89
imp 2819 3942
imp 3943 89
imp 3944 89
imp 801 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
s 1598
= 184 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 825
all 3959
all 3960
* 1606 534
s 3962
+ 3963 1
s 1606
* 3965 5
s 3966
= 3964 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 3962
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3961 3981
imp 3982 89
imp 3983 89
imp 801 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
= 127 794
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 792 3997
imp 3998 89
= 379 817
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 815 4004
imp 4005 89
imp 3252 4006
imp 2816 4007
all 4008
all 4009
= 127 3934
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 3933 4015
imp 4016 89
imp 4017 89
imp 4010 4018
imp 4019 89
imp 4020 89
imp 3999 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
spec 3990 5 1208
spec 4024 1 1208
= 786 3009
imp 4029 89
all 4030
imp 4031 89
+ 3014 51
= 142 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
= 231 897
imp 4041 89
all 4042
imp 4043 89
= 231 1538
imp 4045 89
all 4046
imp 4047 89
* 51 142
s 4049
= 7 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 5
= 379 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
imp 4063 3004
imp 4048 4064
spec 3877 0 1208
spec 4065 51 4066
spec 235 379 1208
mp 4044 4067 4068
mp 4040 4069 1208
mp 801 1208 4070
= 5 534
imp 4072 89
* 809 379
s 4074
= 808 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 806
= 527 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
+ 809 1
= 4089 1606
imp 4090 89
all 4091
imp 4092 89
+ 3139 1
= 4094 1650
imp 4095 89
all 4096
imp 4097 89
* 3139 527
s 4099
= 7 4100
imp 4101 89
all 4102
imp 4103 89
* 1 4100
+ 4105 5
= 534 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4104 4111
imp 4112 89
* 3139 142
s 4114
= 7 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 5
= 379 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
imp 4113 4128
imp 4098 4129
imp 714 3874
imp 3958 4131
all 4132
spec 4133 6 1208
spec 4130 58 4134
= 4094 6
imp 4136 89
all 4137
imp 4138 89
imp 3425 4139
spec 190 6 1208
spec 4140 534 4141
mp 1125 4142 1208
mp 4093 4135 4143
= 680 847
imp 4145 89
all 4146
imp 4147 89
* 298 527
s 4149
= 7 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 5
= 534 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
= 3370 4100
imp 4164 89
all 4165
imp 4166 89
+ 4105 1917
= 534 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
imp 4163 4175
imp 4148 4176
* 809 534
s 4178
= 808 4179
imp 4180 89
all 4181
imp 4182 89
* 1 4179
+ 4184 806
= 705 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4183 4190
imp 4191 89
imp 714 4192
imp 1602 4193
all 4194
spec 4195 5 1208
spec 4177 1 4196
mp 1125 4197 1208
all 4133
s 1642
= 184 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 857
all 4205
all 4206
= 680 1650
imp 4208 89
all 4209
imp 4210 89
imp 639 4163
imp 4211 4212
imp 4207 4213
s 1867
= 184 4215
imp 4216 89
all 4217
imp 4218 89
* 183 847
s 4220
= 7 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 5
= 1598 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
imp 4234 714
imp 4219 4235
all 4236
all 4237
imp 3874 714
imp 3958 4239
imp 4238 4240
all 4241
* 183 1598
s 4243
= 7 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 5
= 1642 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
imp 4257 856
imp 526 4258
all 4259
all 4260
imp 543 856
imp 864 4262
imp 4261 4263
all 4264
all 4265
* 183 1642
s 4267
= 7 4268
imp 4269 89
all 4270
imp 4271 89
* 1 4268
+ 4273 5
= 1867 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4272 4279
imp 4280 89
= 1598 536
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 533 4286
imp 4287 89
imp 4281 4288
imp 526 4289
all 4290
all 4291
= 705 658
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 656 4297
imp 4298 89
imp 4299 4234
imp 864 4300
imp 4292 4301
all 4302
all 4303
all 4304
* 183 1867
s 4306
= 7 4307
imp 4308 89
all 4309
imp 4310 89
v n13
* 1 4307
+ 4313 5
= 4312 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4311 4319
imp 4320 89
imp 4321 543
imp 526 4322
all 4323
all 4324
imp 871 4257
imp 864 4326
imp 4325 4327
all 4328
all 4329
all 4330
all 4331
v n14
= 4333 849
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 846 4338
imp 4339 89
imp 4340 543
imp 526 4341
all 4342
all 4343
= 1867 536
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 533 4349
imp 4350 89
imp 871 4351
imp 864 4352
imp 4344 4353
all 4354
all 4355
all 4356
all 4357
all 4358
spec 880 379 1208
spec 4359 142 4360
spec 4332 127 4361
spec 4305 17 4362
spec 4266 1538 4363
spec 4242 5 4364
spec 4214 1 4365
mp 4199 4366 1208
mp 2740 4367 1208
mp 340 4368 1208
mp 3874 4198 4369
mp 4088 4144 4370
intro 4371
= 25 705
imp 4373 89
all 4374
imp 4375 89
imp 2046 89
imp 4377 3425
imp 136 4378
spec 225 5 1208
spec 4379 534 4380
= 680 6
imp 4382 89
all 4383
imp 4384 89
imp 4385 136
spec 267 5 1208
spec 4386 534 4387
mp 2740 4388 1208
mp 4376 4381 4389
mp 4073 4390 1208
mp 1125 4372 4391
mp 824 1208 4392
intro 4393
* 6 17
s 4395
+ 4396 1
s 6
* 4398 142
s 4399
= 4397 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 4395
= 379 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
subst 2376 5 534 1208 2378
+ 1652 1
s 1650
* 4416 142
s 4417
= 4415 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 1651
= 379 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
* 1606 127
s 4432
= 7 4433
imp 4434 89
all 4435
imp 4436 89
* 1 4433
+ 4438 5
= 142 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
+ 1538 1
= 4447 4433
imp 4448 89
all 4449
imp 4450 89
+ 4438 534
= 142 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
+ 1606 1
* 1650 142
s 4461
= 4460 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 705
= 379 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
= 7 4462
imp 4476 89
all 4477
imp 4478 89
+ 4467 5
= 379 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4479 4485
imp 4486 89
= 534 1
imp 4487 4488
imp 4475 4489
* 3954 379
s 4491
= 184 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 17
= 527 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
= 7 4492
imp 4506 89
all 4507
imp 4508 89
+ 4497 5
= 527 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
imp 4517 119
imp 4505 4518
all 4519
= 184 4150
imp 4521 89
all 4522
imp 4523 89
+ 4155 17
= 534 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 4163 119
imp 4532 4533
all 4534
all 4535
= 705 477
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 475 4541
imp 4542 89
= 705 632
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 631 4548
imp 4549 89
imp 4550 119
imp 4543 4551
all 4552
all 4553
all 4554
spec 645 127 1208
spec 4555 17 4556
spec 4536 534 4557
spec 4520 527 4558
spec 4490 1 4559
* 1606 379
s 4561
= 4447 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 534
= 527 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
= 4460 1606
imp 4576 89
all 4577
imp 4578 89
+ 1650 1
= 4580 1650
imp 4581 89
all 4582
imp 4583 89
* 1650 527
s 4585
= 7 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 5
= 534 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
imp 4599 4487
imp 4584 4600
spec 4133 534 1208
spec 4601 527 4602
spec 107 1538 1208
mp 4579 4603 4604
mp 4575 4605 1208
mp 4459 4560 4606
= 184 440
imp 4608 89
all 4609
imp 4610 89
* 1 440
+ 4612 17
= 379 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
subst 4620 5 534 1208 1208
mp 4446 4607 4621
subst 4431 527 1 4622 1208
subst 4413 534 5 4414 4623
mp 824 1208 4624
intro 4625
mp 4073 4394 4626
intro 4627
dne 4628
intro 4629
intro 4630
gen 4631
gen 4632
mp 2743 1208 4633
mp 3849 4634 1208
intro 4635
mp 3852 4071 4636
intro 4637
mp 3855 4028 4638
intro 4639
mp 4026 4027 4640
intro 4641
intro 4642
mp 3878 1208 1208
intro 4644
intro 4645
mp 3880 1208 4646
intro 4647
dne 4648
mp 3878 4643 4649
intro 4650
mp 3849 1208 1208
intro 4652
intro 4653
mp 3880 1208 4654
intro 4655
dne 4656
mp 3849 4651 4657
intro 4658
mp 3881 4659 1208
mp 3992 1208 4660
intro 4661
gen 4662
mp 3883 1208 4663
intro 4664
dne 4665
mp 3953 1208 4666
intro 4667
gen 4668
mp 3886 3926 4669
intro 4670
dne 4671
intro 4672
mp 694 1208 1208
intro 4674
intro 4675
mp 886 1208 4676
intro 4677
dne 4678
mp 694 4673 4679
intro 4680
mp 884 1208 1208
intro 4682
intro 4683
mp 886 1208 4684
intro 4685
dne 4686
mp 884 4681 4687
intro 4688
mp 887 1208 1208
intro 4690
intro 4691
mp 889 1208 4692
intro 4693
dne 4694
mp 887 4689 4695
intro 4696
mp 889 1208 3091
intro 4698
dne 4699
mp 801 4697 4700
intro 4701
mp 890 4702 1208
mp 3861 1208 4703
intro 4704
gen 4705
mp 892 1208 4706
intro 4707
dne 4708
mp 3834 1208 4709
intro 4710
gen 4711
mp 895 1208 4712
intro 4713
dne 4714
intro 4715
gen 4716
gen 4717
mp 938 3807 4718
intro 4719
* 298 534
s 4721
= 7 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 5
= 705 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
imp 4735 89
all 4736
imp 856 89
all 4738
imp 4739 89
= 1598 333
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 322 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
all 4750
spec 350 527 1208
spec 4751 379 4752
spec 4740 5 4753
= 184 4722
imp 4755 89
all 4756
imp 4757 89
+ 4727 17
= 705 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
* 576 705
s 4767
= 7 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 5
= 847 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
* 576 527
s 4782
= 184 4783
imp 4784 89
all 4785
imp 4786 89
* 1 4783
+ 4788 17
= 534 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
= 7 4783
imp 4797 89
all 4798
imp 4799 89
+ 4788 5
= 534 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4800 4806
imp 4807 89
imp 4808 119
imp 4796 4809
* 578 534
s 4811
= 184 4812
imp 4813 89
all 4814
imp 4815 89
* 1 4812
+ 4817 17
= 705 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4816 4823
imp 4824 89
= 7 4812
imp 4826 89
all 4827
imp 4828 89
+ 4817 5
= 705 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4829 4835
imp 4836 89
imp 4837 119
imp 4825 4838
all 4839
* 298 705
s 4841
= 184 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 17
= 847 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
= 7 4842
imp 4856 89
all 4857
imp 4858 89
+ 4847 5
= 847 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 119
imp 4855 4868
all 4869
all 4870
= 1598 477
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 475 4876
imp 4877 89
= 1598 632
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 631 4883
imp 4884 89
imp 4885 119
imp 4878 4886
all 4887
all 4888
all 4889
spec 645 379 1208
spec 4890 142 4891
spec 4871 17 4892
spec 4840 1 4893
spec 4810 5 4894
= 680 142
imp 4896 89
all 4897
imp 4898 89
= 577 379
imp 4900 89
all 4901
imp 4902 89
imp 4781 4808
imp 4903 4904
imp 698 4235
all 4906
spec 4907 17 1208
spec 4905 1 4908
mp 4899 4909 1208
mp 4735 4910 1208
mp 3369 4895 4911
mp 3559 4912 1208
subst 4781 1 5 4913 1208
mp 4766 1208 4914
intro 4915
gen 4916
mp 4737 4754 4917
intro 4918
dne 4919
intro 4920
intro 4921
intro 4922
gen 4923
gen 4924
gen 4925
gen 4926
gen 4927
gen 4928
gen 4929
mp 881 4720 4930
intro 4931
= 51 794
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 792 4937
imp 4938 89
= 51 333
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 322 4944
imp 4945 89
= 51 817
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 815 4951
imp 4952 89
imp 4946 4953
imp 805 4954
all 4955
all 4956
imp 4939 89
imp 4957 4958
imp 4959 89
imp 4960 89
imp 4939 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
spec 838 51 1208
* 51 51
s 4968
= 786 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 51
= 51 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
* 183 51
s 4983
= 7 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 5
= 51 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
* 809 51
s 4998
= 808 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 806
= 51 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
imp 4997 5012
imp 805 5013
all 5014
all 5015
imp 4982 89
imp 5016 5017
imp 5018 89
imp 5019 89
imp 4982 5020
imp 5021 89
spec 4964 51 1208
+ 785 0
= 5024 4969
spec 4971 0 1208
= 5024 1
+ 51 51
= 1 4969
= 4969 1
= 1 5028
= 5028 1
+ 51 0
s 5033
= 5034 208
add0 51
law 5036
refl 5034
law 5038
subst 5035 5033 51 5037 5039
addS 51 0
law 5041
subst 5032 5034 785 5040 5042
refl 5028
law 5044
subst 5031 5028 785 5043 5045
= 4969 208
spec 56 51 1208
refl 4969
law 5049
subst 5047 4968 51 5048 5050
subst 5030 785 5028 5046 5051
subst 5029 4969 5028 5052 5050
+ 5028 0
add0 5028
law 5055
+ 1 0
= 5024 5057
refl 5024
law 5059
subst 5058 785 5028 5046 5060
subst 5027 5054 5028 5056 5061
subst 5027 5028 4969 5053 5062
mp 5025 5026 5063
intro 5064
mp 4973 1208 5065
* 0 4969
+ 5067 51
= 51 5068
spec 4977 0 1208
= 1 5068
= 5068 1
+ 0 51
spec 3 51 1208
+ 1 51
= 5068 5075
= 5067 1
* 0 5028
spec 49 5028 1208
= 5067 48
refl 5067
law 5081
subst 5080 4969 5028 5052 5082
subst 5077 5078 0 5079 5083
refl 5068
law 5085
subst 5076 5067 0 5084 5086
subst 5072 5073 51 5074 5087
subst 5071 5068 51 5088 5086
mp 5069 5070 5089
intro 5090
mp 4979 5066 5091
intro 5092
mp 4982 1208 5093
= 184 17
imp 5095 89
all 5096
imp 5097 89
spec 196 5 1208
= 2 17
imp 5100 89
all 5101
imp 5102 89
= 680 0
imp 5104 89
all 5105
imp 5106 89
imp 112 3425
imp 5107 5108
spec 3438 0 3439
spec 5109 5 5110
mp 805 5111 1208
spec 112 5 1208
mp 5103 5112 5113
mp 5098 5099 5114
intro 5115
dne 5116
intro 5117
intro 5118
gen 5119
gen 5120
mp 5016 1208 5121
mp 4982 5122 5093
intro 5123
mp 5019 5094 5124
intro 5125
mp 5022 5023 5126
intro 5127
mp 4966 4967 5128
intro 5129
mp 840 4932 5130
intro 5131
+ 127 17
= 1243 5133
imp 5134 89
all 5135
+ 142 127
+ 5137 1
= 5138 142
imp 5139 89
all 5140
imp 5141 89
subst 1191 17 0 1208 2870
spec 102 142 1208
subst 1520 0 17 5143 5144
intro 5145
= 128 0
imp 5147 89
all 5148
imp 5149 89
spec 770 17 1208
+ 127 142
+ 5152 1
+ 0 142
= 5153 5154
imp 5155 89
all 5156
imp 5157 89
+ 0 5
= 2493 5159
imp 5160 89
all 5161
imp 5162 89
= 143 0
imp 5164 89
all 5165
imp 5166 89
imp 5163 5167
+ 490 1
= 5169 18
imp 5170 89
all 5171
imp 5172 89
= 1637 17
imp 5174 89
all 5175
imp 5176 89
imp 5173 5177
all 5178
spec 181 17 1208
spec 5179 0 5180
spec 5168 127 5181
= 5138 5154
imp 5183 89
all 5184
imp 5185 89
= 5153 5137
imp 5187 89
all 5188
imp 5189 89
+ 142 379
+ 5191 1
+ 379 142
= 5192 5193
imp 5194 89
all 5195
imp 5196 89
+ 5193 1
= 5198 5
imp 5199 89
all 5200
imp 5201 89
= 5192 5
imp 5203 89
all 5204
imp 5205 89
imp 5202 5206
imp 5197 5207
+ 0 127
+ 379 527
+ 5210 1
= 5211 17
imp 5212 89
all 5213
imp 5214 89
= 5211 5
imp 5216 89
all 5217
imp 5218 89
imp 123 5219
imp 5215 5220
all 5221
+ 17 127
spec 140 5223 1208
spec 5222 5133 5224
spec 5208 5209 5225
= 5223 5133
= 5152 1
imp 5228 5206
spec 125 5223 1208
spec 5229 5133 5230
= 1 5137
spec 2306 17 2307
refl 5133
law 5234
subst 5232 5133 5223 5233 5235
mp 5227 5231 5236
mp 5190 5226 5237
= 143 5154
imp 5239 89
all 5240
imp 5241 89
= 5198 379
imp 5243 89
all 5244
imp 5245 89
imp 1641 5202
imp 5246 5247
+ 527 379
+ 5249 1
= 5250 17
imp 5251 89
all 5252
imp 5253 89
= 5250 5
imp 5255 89
all 5256
imp 5257 89
imp 123 5258
imp 5254 5259
all 5260
spec 140 5133 1208
spec 5261 127 5262
spec 5248 5209 5263
mp 5142 5264 1208
= 127 5209
imp 1349 1641
spec 125 127 1208
spec 5267 5209 5268
= 1 5154
spec 3 127 1208
refl 5209
law 5272
subst 5270 5209 127 5271 5273
mp 5266 5269 5274
mp 5242 5265 5275
mp 5186 5238 5276
mp 5158 5182 5277
mp 5150 5151 5278
mp 1242 5146 5279
intro 5280
+ 2406 1
= 5282 142
imp 5283 89
all 5284
imp 5285 89
= 5138 2406
imp 5287 89
all 5288
imp 5289 89
* 527 17
= 5198 5291
imp 5292 89
all 5293
imp 5294 89
+ 5291 1
= 5296 5
imp 5297 89
all 5298
imp 5299 89
imp 5300 5202
imp 5295 5301
spec 5261 1243 5262
spec 5302 127 5303
= 5133 1243
= 5137 1
imp 5306 5202
spec 125 5133 1208
spec 5307 1243 5308
= 1 2406
refl 1243
law 5311
subst 5310 1243 5133 1208 5312
mp 5305 5309 5313
mp 5290 5304 5314
+ 3704 1
= 5316 142
imp 5317 89
all 5318
imp 5319 89
= 5282 3704
imp 5321 89
all 5322
imp 5323 89
* 527 127
= 5296 5325
imp 5326 89
all 5327
imp 5328 89
+ 5325 1
= 5330 5
imp 5331 89
all 5332
imp 5333 89
imp 5334 5300
imp 5329 5335
* 534 127
+ 5337 1
= 5338 17
imp 5339 89
all 5340
imp 5341 89
= 5338 5
imp 5343 89
all 5344
imp 5345 89
imp 123 5346
imp 5342 5347
all 5348
spec 140 1243 1208
spec 5349 3176 5350
spec 5336 127 5351
= 1637 379
imp 5353 89
all 5354
imp 5355 89
+ 527 1
= 5357 527
imp 5358 89
all 5359
imp 5360 89
= 5296 3716
imp 5362 89
all 5363
imp 5364 89
imp 123 5365
imp 5361 5366
= 3408 534
imp 5368 89
all 5369
imp 5370 89
* 534 17
+ 5372 1
* 534 5
= 5373 5374
imp 5375 89
all 5376
imp 5377 89
imp 123 5378
imp 5371 5379
all 5380
= 3417 127
imp 5382 89
all 5383
imp 5384 89
* 705 17
+ 5386 1
= 5387 163
imp 5388 89
all 5389
imp 5390 89
imp 123 5391
imp 5385 5392
all 5393
all 5394
spec 172 142 1208
spec 5395 142 5396
spec 5381 1 5397
spec 5367 5 5398
spec 107 142 1208
mp 5356 5399 5400
imp 287 279
spec 221 5 1208
spec 5402 1 5403
mp 215 5404 1208
mp 219 5401 5405
mp 5324 5352 5406
= 3176 127
= 3704 1
imp 5409 5334
spec 125 3176 1208
spec 5410 127 5411
mp 5408 5412 1208
mp 5320 5407 5413
mp 5286 5315 5414
mp 5142 5281 5415
mp 3697 1208 5416
intro 5417
= 1512 142
imp 5419 89
all 5420
imp 5421 89
spec 5420 1 1208
+ 142 1322
= 5424 5137
+ 1 3716
= 5426 2305
= 3716 142
imp 5427 5428
+ 1 5372
= 5430 13
= 5372 5
imp 5431 5432
all 5433
spec 46 1322 1208
spec 5434 127 5435
spec 5429 142 5436
+ 379 3716
= 5438 1
+ 3704 1322
+ 5325 3716
= 5441 1
* 379 25
* 527 150
= 5444 1
= 5444 1512
refl 5443
law 5447
subst 5446 25 5 1208 5448
subst 5445 2406 5137 1208 5449
= 1 5444
* 527 128
+ 5325 1512
= 5452 5453
* 534 8
* 534 1
+ 5374 5456
= 5455 5457
all 5458
spec 74 379 1208
spec 5459 17 5460
spec 5454 1 5461
subst 5451 5443 5440 5462 5448
subst 5442 5443 5137 5450 5463
= 5438 5426
= 1 5325
refl 3704
law 5467
subst 5466 3704 142 1208 5468
refl 5424
law 5470
subst 5465 142 3704 5469 5471
subst 5439 5440 5137 5464 5472
mp 5425 5437 5473
mp 3694 5423 5474
intro 5475
mp 5422 1208 5476
intro 5477
gen 5478
mp 122 1208 5479
intro 5480
dne 5481
mp 3697 1208 5482
intro 5483
mp 215 5418 5484
intro 5485
dne 5486
mp 3697 1208 5487
intro 5488
gen 5489
mp 5136 1208 5490
intro 5491
dne 5492
mp 1501 1208 5493
intro 5494
gen 5495
mp 256 1208 5496
intro 5497
dne 5498
intro 5499
intro 5500
gen 5501
gen 5502
gen 5503
mp 784 5132 5504
intro 5505
spec 229 1 1208
spec 228 0 5507
mp 769 5508 1208
mp 112 5509 1316
intro 5510
gen 5511
mp 771 5506 5512
intro 5513
spec 757 1 1208
spec 756 51 5515
mp 762 5516 1208
spec 97 1 1208
mp 97 5517 5518
intro 5519
gen 5520
mp 765 5514 5521
intro 5522
imp 279 2046
imp 136 5524
spec 229 5 1208
spec 5525 1 5526
imp 207 136
imp 779 5528
spec 753 5 1208
spec 5529 1 5530
mp 750 5531 1208
mp 207 5532 1208
mp 123 5527 5533
spec 752 5 1417
mp 283 5535 1208
mp 743 5536 1208
mp 219 5534 5537
mp 119 1208 5538
intro 5539
subst 2376 5 0 1208 2378
subst 119 0 5 5541 1208
intro 5542
= 48 17
imp 5544 89
all 5545
imp 5546 89
spec 736 5 1208
subst 431 1 0 1208 1208
mp 5547 5548 5549
mp 742 5543 5550
subst 2717 1 5 5551 2721
mp 119 1208 5552
intro 5553
mp 207 5540 5554
intro 5555
dne 5556
mp 119 1208 5557
intro 5558
subst 2717 1 0 1208 2721
subst 2046 0 1 5560 1208
intro 5561
spec 736 1 1208
subst 283 5 0 1208 1208
mp 735 5563 5564
mp 206 5562 5565
mp 119 1208 5566
intro 5567
mp 743 5559 5568
intro 5569
dne 5570
intro 5571
intro 5572
gen 5573
gen 5574
mp 758 5523 5575
intro 5576
+ 163 1
= 5578 17
imp 5579 89
all 5580
imp 5581 89
= 128 163
imp 5583 89
all 5584
imp 5585 89
= 143 161
imp 5587 89
all 5588
imp 5589 89
= 162 5
imp 5591 89
all 5592
imp 5593 89
imp 5594 650
imp 5590 5595
imp 123 1641
imp 5177 5597
all 5598
spec 140 17 1208
spec 5599 70 5600
spec 5596 5 5601
= 143 3176
imp 5603 89
all 5604
imp 5605 89
imp 244 5606
spec 274 17 1208
spec 5607 1 5608
mp 206 1208 1342
intro 5610
mp 1235 1317 5611
mp 244 5609 5612
mp 5586 5602 5613
= 163 1
imp 5615 5594
spec 125 70 1208
spec 5616 5 5617
mp 747 5618 1208
mp 5582 5614 5619
intro 5620
* 17 0
mul0 17
law 5623
= 163 253
refl 70
law 5626
subst 5625 1 0 1208 5627
subst 5615 5622 0 5624 5628
= 1 163
subst 5630 70 5 1208 5627
subst 2046 70 0 5629 5631
mp 742 1208 5632
intro 5633
mp 207 5621 5634
mp 132 1208 5635
intro 5636
gen 5637
mp 749 1208 5638
intro 5639
dne 5640
intro 5641
intro 5642
gen 5643
gen 5644
mp 754 5577 5645
intro 5646
= 208 0
nz 1
law 5649
= 48 6
imp 5651 89
all 5652
imp 5653 89
spec 736 208 1208
= 59 183
imp 5656 89
all 5657
imp 5658 89
subst 5659 5 0 1208 1208
mp 5654 5655 5660
mp 5648 5650 5661
intro 5662
intro 5663
gen 5664
gen 5665
mp 746 5647 5666
intro 5667
spec 49 1 1208
* 0 5
= 1 5670
refl 48
law 5672
subst 5671 48 5 1208 5673
subst 2046 48 0 5669 5674
mp 742 1208 5675
intro 5676
gen 5677
mp 734 1208 5678
intro 5679
dne 5680
intro 5681
gen 5682
mp 737 5668 5683
intro 5684
imp 378 283
imp 244 5686
all 5687
+ 379 17
+ 5689 1
= 5690 5
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 89
imp 244 5698
imp 5699 89
imp 5700 89
all 5701
+ 527 127
+ 5703 1
= 5704 5
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 286 5709
imp 5710 89
imp 5711 89
imp 244 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
spec 296 128 1208
spec 5717 5 5718
imp 856 340
imp 975 5720
all 5721
all 5722
imp 5723 89
imp 1061 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 714 665
imp 698 5733
all 5734
all 5735
imp 5736 89
all 5737
= 8 379
imp 5739 89
all 5740
imp 5741 89
imp 5742 283
imp 244 5743
all 5744
= 5357 5
imp 5746 89
all 5747
imp 5748 89
imp 856 665
imp 975 5750
all 5751
all 5752
imp 5753 89
all 5754
imp 5755 89
imp 5749 5756
imp 5745 5757
imp 244 5758
= 3408 5
imp 5760 89
all 5761
imp 5762 89
imp 4234 665
imp 526 5764
all 5765
all 5766
imp 5767 89
all 5768
imp 5769 89
imp 5763 5770
imp 286 5771
imp 244 5772
all 5773
= 1642 536
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 533 5779
imp 5780 89
imp 5781 665
imp 526 5782
all 5783
all 5784
imp 5785 89
all 5786
imp 5787 89
imp 3421 5788
imp 286 5789
imp 244 5790
all 5791
all 5792
spec 678 142 1208
spec 5793 127 5794
spec 5774 17 5795
spec 5759 1 5796
mp 244 5797 1208
mp 5688 5798 1208
= 1637 5689
imp 5800 89
all 5801
imp 5802 89
= 5357 5703
imp 5804 89
all 5805
imp 5806 89
imp 5708 5749
imp 5807 5808
= 3408 17
imp 5810 89
all 5811
imp 5812 89
imp 123 5763
imp 5813 5814
all 5815
spec 140 142 1208
spec 5816 2434 5817
spec 5809 1 5818
= 2434 2434
spec 5801 5 1208
refl 2434
law 5822
mp 5820 5821 5823
intro 5824
mp 5803 5819 5825
mp 5694 5826 1208
mp 1641 5799 5827
imp 4234 340
imp 1125 5829
all 5830
all 5831
imp 5832 89
imp 2061 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
= 577 3765
imp 5842 89
all 5843
imp 5844 89
* 1 3765
+ 5846 142
= 5 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5845 5852
imp 5853 89
= 142 3867
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 3865 5859
imp 5860 89
= 127 3867
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 3865 5866
imp 5867 89
imp 5861 5868
imp 975 5869
all 5870
all 5871
imp 5872 89
imp 5854 5873
imp 5874 89
imp 5875 89
all 5876
imp 5742 431
imp 244 5878
all 5879
= 8 527
imp 5881 89
all 5882
imp 5883 89
imp 5884 512
imp 244 5885
all 5886
* 897 142
s 5888
= 184 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 17
= 5 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
= 379 536
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 533 5907
imp 5908 89
imp 5909 550
imp 1125 5910
all 5911
all 5912
imp 5913 89
imp 5902 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 279 5919
imp 5887 5920
imp 508 5921
imp 279 383
imp 244 5923
all 5924
= 5 3552
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 3551 5930
imp 5931 89
= 527 707
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 704 5937
imp 5938 89
= 127 707
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 704 5944
imp 5945 89
imp 5939 5946
imp 526 5947
all 5948
all 5949
imp 5950 89
imp 5932 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 378 5956
imp 5925 5957
imp 374 5958
all 5959
spec 566 1 1208
spec 565 5 5961
spec 5960 127 5962
spec 5922 17 5963
mp 240 5964 1208
mp 5880 5965 1208
= 5704 17
imp 5967 89
all 5968
imp 5969 89
= 128 5703
imp 5971 89
all 5972
imp 5973 89
+ 534 142
= 143 5975
imp 5976 89
all 5977
imp 5978 89
+ 5975 1
= 5980 5
imp 5981 89
all 5982
imp 5983 89
imp 5984 650
imp 5979 5985
spec 5599 5689 5600
spec 5986 5 5987
+ 17 379
= 5989 5689
spec 5972 379 1208
spec 1354 379 1355
mp 5990 5991 5992
intro 5993
mp 5974 5988 5994
mp 5970 5995 1208
mp 132 5966 5996
= 3593 1540
imp 5998 89
all 5999
imp 6000 89
+ 1545 527
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6001 6007
imp 6008 89
imp 4257 340
imp 1534 6010
all 6011
all 6012
imp 6013 89
imp 6009 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
spec 6020 1 1208
imp 856 5868
imp 975 6024
all 6025
all 6026
imp 6027 89
imp 5854 6028
imp 6029 89
spec 5836 17 1208
mp 5854 1208 1208
= 379 4156
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 4154 6037
imp 6038 89
= 142 4156
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 4154 6044
imp 6045 89
imp 6039 6046
imp 3416 6047
= 379 707
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 704 6053
imp 6054 89
imp 5939 6055
imp 1534 6056
all 6057
spec 6058 5 1208
spec 6048 1 6059
mp 975 6060 1208
* 298 847
s 6062
= 7 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 5
= 1598 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6076 6039
imp 3416 6077
imp 4257 5939
imp 1534 6079
all 6080
spec 6081 5 1208
spec 6078 1 6082
mp 975 6083 1208
mp 856 6084 1208
mp 5861 6061 6085
intro 6086
intro 6087
gen 6088
gen 6089
mp 6027 6032 6090
intro 6091
mp 6030 6031 6092
intro 6093
mp 5838 6023 6094
intro 6095
intro 6096
mp 5872 1208 1208
intro 6098
intro 6099
mp 5874 1208 6100
intro 6101
dne 6102
mp 5872 6097 6103
intro 6104
intro 6032
intro 6106
mp 5874 1208 6107
intro 6108
dne 6109
mp 5854 6105 6110
intro 6111
mp 5875 6112 1208
mp 6022 1208 6113
intro 6114
gen 6115
mp 5877 5997 6116
intro 6117
dne 6118
mp 5841 1208 6119
intro 6120
gen 6121
mp 5738 5828 6122
intro 6123
dne 6124
intro 6125
mp 5694 1208 1208
intro 6127
intro 6128
mp 5696 1208 6129
intro 6130
dne 6131
mp 5694 6126 6132
intro 6133
mp 5688 1208 1208
intro 6135
intro 6136
mp 5696 1208 6137
intro 6138
dne 6139
mp 5688 6134 6140
intro 6141
mp 5697 1208 1208
intro 6143
intro 6144
mp 5699 1208 6145
intro 6146
dne 6147
mp 5697 6142 6148
intro 6149
mp 244 1208 1208
intro 6151
intro 6152
mp 5699 1208 6153
intro 6154
dne 6155
mp 244 6150 6156
intro 6157
mp 5700 6158 1208
mp 5732 1208 6159
intro 6160
gen 6161
mp 5702 5719 6162
intro 6163
dne 6164
gen 6165
gen 6166
gen 6167
gen 6168
mp 731 5685 6169
intro 6170
= 184 142
imp 6172 89
all 6173
imp 6174 89
imp 714 5868
imp 6175 6176
all 6177
all 6178
imp 6179 89
all 6180
imp 6181 89
imp 279 6182
all 6183
= 25 17
imp 6185 89
all 6186
imp 6187 89
spec 6183 5 1208
spec 107 5 1208
mp 6188 6189 6190
intro 6191
= 184 576
imp 6193 89
all 6194
imp 6195 89
imp 6196 6176
all 6197
all 6198
imp 6199 89
all 6200
imp 6201 89
imp 438 6202
imp 6183 6203
all 6204
imp 805 666
all 6206
all 6207
imp 6208 89
all 6209
imp 6210 89
imp 5103 6211
ind 6183
= 0 333
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 322 6218
imp 6219 89
imp 3874 6220
imp 805 6221
all 6222
all 6223
spec 6209 0 1208
mp 6224 6225 5121
intro 6226
intro 6227
mp 6212 6213 6228
mp 279 1208 1208
imp 856 550
imp 3135 6231
all 6232
all 6233
imp 6234 89
all 6235
imp 6236 89
imp 4163 89
all 6238
imp 714 89
all 6240
imp 6241 89
= 847 333
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 322 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
all 6252
spec 350 379 1208
spec 6253 142 6254
spec 6242 5 6255
imp 4234 5946
imp 901 6257
all 6258
all 6259
imp 6260 89
all 6261
imp 6262 89
* 576 379
s 6264
= 184 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 17
= 5 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
imp 6055 5946
imp 698 6279
all 6280
all 6281
imp 6282 89
imp 6278 6283
imp 6284 89
imp 6285 89
all 6286
= 59 527
imp 6288 89
all 6289
imp 6290 89
imp 5742 6291
imp 244 6292
all 6293
* 578 527
s 6295
= 184 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 17
= 5 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
= 527 849
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 846 6314
imp 6315 89
= 127 849
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 846 6321
imp 6322 89
imp 6316 6323
imp 975 6324
all 6325
all 6326
imp 6327 89
imp 6309 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 5742 6333
imp 6294 6334
imp 1530 6335
= 231 527
imp 6337 89
all 6338
imp 6339 89
= 59 534
imp 6341 89
all 6342
imp 6343 89
imp 279 6344
imp 244 6345
all 6346
= 5 4759
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 4758 6352
imp 6353 89
= 534 4227
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 4225 6359
imp 6360 89
= 127 4227
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 4225 6366
imp 6367 89
imp 6361 6368
imp 526 6369
all 6370
all 6371
imp 6372 89
imp 6354 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 5884 6378
imp 6347 6379
imp 6340 6380
all 6381
= 705 536
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 533 6387
imp 6388 89
imp 6389 550
imp 526 6390
all 6391
all 6392
imp 6393 89
imp 522 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 279 6399
imp 515 6400
imp 508 6401
all 6402
all 6403
spec 566 5 1208
spec 6404 127 6405
spec 6382 17 6406
spec 6336 1 6407
mp 374 6408 1208
= 8 534
imp 6410 89
all 6411
imp 6412 89
imp 6413 6291
imp 244 6414
spec 6415 1 1208
mp 244 6416 1208
= 143 527
imp 6418 89
all 6419
imp 6420 89
= 25 379
imp 6422 89
all 6423
imp 6424 89
imp 1641 123
imp 6425 6426
spec 140 1 1208
spec 139 127 6428
spec 6427 379 6429
mp 378 6430 1208
mp 6421 6431 1208
mp 5884 6417 6432
intro 6433
intro 6434
gen 6435
mp 386 6409 6436
= 3408 142
imp 6438 89
all 6439
imp 6440 89
imp 3421 123
imp 4376 6442
spec 139 527 6428
spec 6443 127 6444
* 576 534
s 6446
= 7 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 5
= 705 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
= 8 705
imp 6461 89
all 6462
imp 6463 89
imp 6460 6464
= 8 847
imp 6466 89
all 6467
imp 6468 89
imp 856 6469
all 6470
= 8 1598
imp 6472 89
all 6473
imp 6474 89
imp 4747 6475
all 6476
all 6477
spec 571 527 1208
spec 6478 379 6479
spec 6471 17 6480
spec 6465 1 6481
mp 4163 6482 1208
mp 6413 6445 6483
mp 6441 6484 1208
mp 378 6437 6485
imp 4257 6323
imp 2626 6487
all 6488
all 6489
imp 6490 89
all 6491
imp 6492 89
spec 6491 1 1208
= 5 379
imp 6495 89
= 680 534
imp 6497 89
all 6498
imp 6499 89
= 527 4860
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 4859 6505
imp 6506 89
= 142 4860
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 4859 6512
imp 6513 89
imp 6507 6514
imp 6500 6515
= 379 4227
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 4225 6521
imp 6522 89
imp 6361 6523
imp 1125 6524
all 6525
spec 6526 5 1208
spec 6516 1 6527
mp 698 6528 1208
* 298 1598
s 6530
= 7 6531
imp 6532 89
all 6533
imp 6534 89
* 1 6531
+ 6536 5
= 1642 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6535 6542
imp 6543 89
imp 6544 6507
imp 6500 6545
imp 4281 6361
imp 1125 6547
all 6548
spec 6549 5 1208
spec 6546 1 6550
mp 698 6551 1208
mp 4234 6552 1208
mp 6055 6529 6553
intro 6554
= 25 527
imp 6556 89
all 6557
imp 6558 89
spec 4379 379 4380
spec 4386 379 4387
mp 901 6561 1208
mp 6559 6560 6562
mp 6496 6563 1208
mp 698 6555 6564
mp 5946 1208 6565
intro 6566
* 6 705
s 6568
= 184 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 17
= 142 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
subst 2376 5 379 1208 2378
* 897 847
s 6584
= 7 6585
imp 6586 89
all 6587
imp 6588 89
* 1 6585
+ 6590 5
= 1598 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6589 6596
imp 6597 89
* 1538 705
s 6599
= 7 6600
imp 6601 89
all 6602
imp 6603 89
* 1 6600
+ 6605 5
= 142 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6604 6611
imp 6612 89
= 577 6585
imp 6614 89
all 6615
imp 6616 89
+ 6590 142
= 1598 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6617 6623
imp 6624 89
* 1538 1598
s 6626
= 1818 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 379
= 1642 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
= 7 6627
imp 6641 89
all 6642
imp 6643 89
+ 6632 5
= 1642 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 1349
imp 6640 6653
* 1606 1642
s 6655
= 184 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 17
= 1867 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
= 7 6656
imp 6670 89
all 6671
imp 6672 89
+ 6661 5
= 1867 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6673 6679
imp 6680 89
imp 6681 119
imp 6669 6682
all 6683
* 298 1867
s 6685
= 184 6686
imp 6687 89
all 6688
imp 6689 89
* 1 6686
+ 6691 17
= 4312 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6690 6697
imp 6698 89
= 7 6686
imp 6700 89
all 6701
imp 6702 89
+ 6691 5
= 4312 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6703 6709
imp 6710 89
imp 6711 119
imp 6699 6712
all 6713
all 6714
= 4333 477
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 475 6720
imp 6721 89
= 4333 632
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 631 6727
imp 6728 89
imp 6729 119
imp 6722 6730
all 6731
all 6732
all 6733
spec 645 847 1208
spec 6734 705 6735
spec 6715 379 6736
spec 6684 127 6737
spec 6654 1 6738
mp 6625 6739 1208
mp 6598 6740 1208
subst 6613 127 1 6741 1208
intro 6742
* 6 1598
s 6744
= 184 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 17
= 1642 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
= 1 527
refl 379
law 6760
subst 6759 379 5 6583 6761
subst 6758 5 379 6762 1208
mp 6598 6743 6763
subst 6582 379 5 6583 6764
mp 5946 1208 6765
intro 6766
mp 6496 6567 6767
intro 6768
dne 6769
intro 6770
intro 6771
gen 6772
gen 6773
mp 6260 6494 6774
intro 6775
intro 6776
mp 6282 1208 1208
intro 6778
intro 6779
mp 6284 1208 6780
intro 6781
dne 6782
mp 6282 6777 6783
intro 6784
mp 6278 1208 1208
intro 6786
intro 6787
mp 6284 1208 6788
intro 6789
dne 6790
mp 6278 6785 6791
intro 6792
mp 6285 6793 1208
mp 6493 1208 6794
intro 6795
gen 6796
mp 6287 6486 6797
intro 6798
dne 6799
mp 6263 1208 6800
intro 6801
gen 6802
mp 6239 6256 6803
intro 6804
dne 6805
mp 6237 1208 6806
intro 6807
gen 6808
mp 6181 6230 6809
intro 6810
dne 6811
intro 6812
= 25 183
imp 6814 89
all 6815
imp 6816 89
imp 201 123
imp 6817 6818
spec 139 208 6428
spec 6819 17 6820
spec 117 1 1208
mp 117 6821 6822
mp 438 6823 1208
mp 279 6813 6824
intro 6825
intro 6826
gen 6827
mp 6205 6229 6828
mp 6184 6192 6829
intro 6830
intro 6831
intro 6832
gen 6833
gen 6834
gen 6835
gen 6836
mp 679 6171 6837
intro 6838
+ 485 5
= 6840 379
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 631 6845
imp 6846 89
+ 485 17
= 6848 379
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 475 6853
imp 6854 89
= 680 6265
imp 6856 89
all 6857
imp 6858 89
* 6265 1
+ 6860 127
= 6861 527
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
= 7 6265
imp 6869 89
all 6870
imp 6871 89
+ 6860 5
= 6873 527
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6880 2046
imp 6868 6881
* 6296 1
+ 6883 17
= 6884 534
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6300 6889
imp 6890 89
= 7 6296
imp 6892 89
all 6893
imp 6894 89
+ 6883 5
= 6896 534
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6895 6901
imp 6902 89
imp 6903 119
imp 6891 6904
all 6905
= 602 705
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 601 6911
imp 6912 89
= 304 705
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 302 6918
imp 6919 89
imp 6920 119
imp 6913 6921
all 6922
all 6923
spec 621 142 1208
spec 6924 317 6925
spec 6906 5 6926
spec 6882 1 6927
+ 6270 5
= 527 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6872 6934
imp 6935 89
imp 6936 6880
* 529 1
+ 6938 5
= 6939 534
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 533 6944
imp 6945 89
imp 543 6946
all 6947
= 705 333
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 322 6953
imp 6954 89
= 324 705
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 322 6960
imp 6961 89
imp 6955 6962
all 6963
all 6964
spec 626 142 1208
spec 6965 127 6966
spec 6948 17 6967
spec 6937 5 6968
mp 484 6969 1208
mp 6855 6928 6970
spec 6937 1 6968
mp 639 6972 1208
mp 6847 6971 6973
intro 6974
intro 6975
gen 6976
gen 6977
gen 6978
gen 6979
gen 6980
mp 646 6839 6981
intro 6982
mp 322 1208 1208
intro 6984
intro 6985
mp 339 1208 6986
intro 6987
dne 6988
mp 322 1208 6989
mp 337 1208 1208
intro 6991
intro 6992
mp 339 1208 6993
intro 6994
dne 6995
spec 6850 1 1208
* 443 5
+ 6998 17
= 6999 1
= 1 379
refl 142
law 7002
subst 7001 142 333 1208 7003
= 6999 42
= 485 476
spec 66 318 1208
spec 7006 1 7007
refl 324
law 7009
subst 7005 323 332 7008 7010
subst 7000 333 142 7004 7011
mp 325 6997 7012
intro 7013
mp 6852 1208 7014
intro 7015
gen 7016
mp 336 6996 7017
intro 7018
dne 7019
mp 328 6990 7020
intro 7021
intro 7022
gen 7023
gen 7024
gen 7025
gen 7026
mp 627 6983 7027
intro 7028
imp 588 89
all 7030
+ 583 17
= 584 7032
= 2305 1353
= 142 127
imp 7034 7035
= 2483 13
= 379 5
imp 7037 7038
all 7039
spec 46 127 1208
spec 7040 17 7041
spec 7036 583 7042
+ 2861 142
= 7044 1
= 527 1
+ 2848 127
+ 2861 127
= 7047 7048
= 680 578
imp 7050 89
all 7051
imp 7052 89
= 577 897
imp 7054 89
all 7055
imp 7056 89
+ 979 127
= 7058 527
+ 2848 142
= 7060 527
imp 7061 219
imp 7059 7062
imp 7057 7063
= 1818 1538
imp 7065 89
all 7066
imp 7067 89
+ 1129 142
= 7069 534
* 897 1
+ 7071 379
= 7072 534
imp 7073 219
imp 7070 7074
imp 7068 7075
all 7076
= 3593 1606
imp 7078 89
all 7079
imp 7080 89
+ 1539 379
= 7082 705
* 1538 1
+ 7084 17
= 7085 705
imp 7086 219
imp 7083 7087
imp 7081 7088
all 7089
all 7090
= 577 1650
imp 7092 89
all 7093
imp 7094 89
+ 1607 127
= 7096 847
* 1606 1
+ 7098 17
= 7099 847
imp 7100 219
imp 7097 7101
imp 7095 7102
all 7103
all 7104
all 7105
= 584 1598
= 587 1598
imp 7108 219
imp 7107 7109
imp 582 7110
all 7111
all 7112
all 7113
all 7114
spec 596 379 1208
spec 7115 142 7116
spec 7106 17 7117
spec 7091 127 7118
spec 7077 1 7119
spec 7064 5 7120
mp 7053 7121 1208
mp 588 7122 1208
mp 585 7123 1208
mp 123 5527 7124
= 1818 897
imp 7126 89
all 7127
imp 7128 89
= 7044 527
= 7047 527
imp 7131 279
imp 7130 7132
imp 7129 7133
= 3593 1538
imp 7135 89
all 7136
imp 7137 89
+ 1129 379
= 7139 534
+ 7071 142
= 7141 534
imp 7142 219
imp 7140 7143
imp 7138 7144
all 7145
= 4447 1606
imp 7147 89
all 7148
imp 7149 89
+ 1539 527
= 7151 705
imp 7152 7087
imp 7150 7153
all 7154
all 7155
spec 7106 127 7117
spec 7156 17 7157
spec 7146 5 7158
spec 7134 1 7159
mp 582 7160 1208
mp 585 7161 1208
mp 588 7162 1208
mp 219 7125 7163
subst 2376 5 1 7164 2378
subst 2717 1 5 7165 2721
refl 7032
law 7167
subst 7049 5 1 7166 7168
= 1 7058
refl 587
law 7171
subst 7170 587 379 1208 7172
subst 7046 587 7032 7169 7173
subst 7045 379 7032 7174 1208
mp 7033 7043 7175
mp 2860 1208 7176
intro 7177
gen 7178
mp 7031 1208 7179
intro 7180
dne 7181
mp 37 1208 7182
intro 7183
gen 7184
mp 605 1208 7185
intro 7186
dne 7187
intro 7188
mp 613 1208 1208
intro 7190
intro 7191
mp 615 1208 7192
intro 7193
dne 7194
mp 613 7189 7195
intro 7196
mp 302 1208 1208
intro 7198
intro 7199
mp 615 1208 7200
intro 7201
dne 7202
mp 302 7197 7203
intro 7204
mp 616 7205 1208
intro 7206
mp 606 1208 1208
intro 7208
intro 7209
mp 608 1208 7210
intro 7211
dne 7212
mp 606 7207 7213
intro 7214
mp 601 1208 1208
intro 7216
intro 7217
mp 608 1208 7218
intro 7219
dne 7220
mp 601 7215 7221
intro 7222
mp 609 7223 1208
intro 7224
intro 7225
gen 7226
gen 7227
gen 7228
gen 7229
mp 622 7029 7230
intro 7231
s 7044
+ 7233 1
= 7234 7044
imp 7235 89
all 7236
imp 7237 89
spec 196 584 1208
+ 7058 1
= 7240 7044
imp 7241 89
all 7242
imp 7243 89
= 7234 7058
imp 7245 89
all 7246
imp 7247 89
+ 3598 379
s 7249
+ 7250 1
* 897 17
+ 7252 142
= 7251 7253
imp 7254 89
all 7255
imp 7256 89
+ 7253 1
= 7258 5
imp 7259 89
all 7260
imp 7261 89
= 7251 5
imp 7263 89
all 7264
imp 7265 89
imp 7262 7266
imp 7257 7267
* 1538 142
+ 7269 527
s 7270
+ 7271 1
= 7272 17
imp 7273 89
all 7274
imp 7275 89
= 7272 5
imp 7277 89
all 7278
imp 7279 89
imp 123 7280
imp 7276 7281
all 7282
s 584
spec 140 7284 1208
spec 7283 587 7285
spec 7268 584 7286
+ 2861 578
+ 7288 1
= 7289 7058
imp 7290 89
all 7291
imp 7292 89
= 7234 7288
imp 7294 89
all 7295
imp 7296 89
+ 3598 897
= 7251 7298
imp 7299 89
all 7300
imp 7301 89
+ 7298 1
= 7303 5
imp 7304 89
all 7305
imp 7306 89
imp 7307 7266
imp 7302 7308
+ 583 576
spec 7283 7310 7285
spec 7309 587 7311
+ 2861 576
+ 7313 1
= 7314 7288
imp 7315 89
all 7316
imp 7317 89
= 7234 7313
imp 7319 89
all 7320
imp 7321 89
+ 3598 578
= 7251 7323
imp 7324 89
all 7325
imp 7326 89
+ 7323 1
= 7328 5
imp 7329 89
all 7330
imp 7331 89
imp 7332 7266
imp 7327 7333
+ 583 298
spec 7283 7335 7285
spec 7334 7310 7336
= 7284 7335
= 7233 1
imp 7339 7266
spec 125 7284 1208
spec 7340 7335 7341
= 1 7313
addS 583 127
law 7344
refl 7335
law 7346
subst 7343 7335 7284 7345 7347
mp 7338 7342 7348
mp 7322 7337 7349
+ 2861 1
= 7351 2861
imp 7352 89
all 7353
imp 7354 89
+ 3598 1
= 7356 3598
imp 7357 89
all 7358
imp 7359 89
= 1818 5
imp 7361 89
all 7362
imp 7363 89
+ 3598 5
= 7328 7365
imp 7366 89
all 7367
imp 7368 89
imp 7364 7369
imp 7360 7370
+ 7269 1
= 7372 7269
imp 7373 89
all 7374
imp 7375 89
+ 7269 17
+ 7377 1
+ 7269 5
= 7378 7379
imp 7380 89
all 7381
imp 7382 89
imp 123 7383
imp 7376 7384
all 7385
+ 4561 1
= 7387 127
imp 7388 89
all 7389
imp 7390 89
+ 4561 17
+ 7392 1
= 7393 150
imp 7394 89
all 7395
imp 7396 89
imp 123 7397
imp 7391 7398
all 7399
all 7400
spec 159 583 1208
spec 7401 583 7402
spec 7386 298 7403
spec 7371 576 7404
spec 107 583 1208
mp 7355 7405 7406
mp 582 7407 1208
mp 7318 7350 7408
mp 7297 7312 7409
+ 979 1
= 7411 7058
imp 7412 89
all 7413
imp 7414 89
= 7289 979
imp 7416 89
all 7417
imp 7418 89
= 7303 7252
imp 7420 89
all 7421
imp 7422 89
+ 7252 1
= 7424 5
imp 7425 89
all 7426
imp 7427 89
imp 7428 7307
imp 7423 7429
+ 7269 1538
+ 7431 1
= 7432 17
imp 7433 89
all 7434
imp 7435 89
= 7432 5
imp 7437 89
all 7438
imp 7439 89
imp 123 7440
imp 7436 7441
all 7442
spec 140 7310 1208
spec 7443 586 7444
spec 7430 587 7445
* 578 183
+ 7447 1
= 7448 979
imp 7449 89
all 7450
imp 7451 89
= 7289 7447
imp 7453 89
all 7454
imp 7455 89
* 897 298
= 7303 7457
imp 7458 89
all 7459
imp 7460 89
+ 7457 1
= 7462 5
imp 7463 89
all 7464
imp 7465 89
imp 7466 7307
imp 7461 7467
* 576 6
spec 7443 7469 7444
spec 7468 586 7470
= 7310 7469
= 7288 1
imp 7473 7307
spec 125 7310 1208
spec 7474 7469 7475
= 1 7447
mulS 576 5
law 7478
refl 7469
law 7480
subst 7477 7469 7310 7479 7481
mp 7472 7476 7482
mp 7456 7471 7483
= 7462 1129
imp 7485 89
all 7486
imp 7487 89
imp 3425 7488
imp 3597 7489
= 4447 1538
imp 7491 89
all 7492
imp 7493 89
* 1538 17
+ 7495 1
= 7496 1539
imp 7497 89
all 7498
imp 7499 89
imp 123 7500
imp 7494 7501
all 7502
= 4460 127
imp 7504 89
all 7505
imp 7506 89
* 1606 17
+ 7508 1
= 7509 163
imp 7510 89
all 7511
imp 7512 89
imp 123 7513
imp 7507 7514
all 7515
all 7516
spec 172 576 1208
spec 7517 576 7518
spec 7503 6 7519
spec 7490 1 7520
mp 3592 7521 3632
mp 201 7522 1208
mp 7452 7484 7523
mp 7419 7446 7524
= 587 587
spec 7413 17 1208
mp 7526 7527 7172
intro 7528
mp 7415 7525 7529
mp 7293 7410 7530
mp 7248 7287 7531
= 587 584
= 7058 1
imp 7534 7262
spec 125 587 1208
spec 7535 584 7536
= 1 7044
refl 584
law 7539
subst 7538 584 379 1208 7540
subst 7534 379 584 7541 1208
mp 7533 7537 7542
mp 7244 7532 7543
mp 7238 7239 7544
intro 7545
imp 219 89
spec 574 1 1208
spec 573 5 7548
mp 7547 7549 1208
mp 201 7546 7550
intro 7551
dne 7552
intro 7553
intro 7554
intro 7555
gen 7556
gen 7557
gen 7558
gen 7559
gen 7560
gen 7561
mp 597 7232 7562
intro 7563
imp 2717 89
spec 224 5 1415
mp 219 7566 5405
imp 2046 136
spec 125 5 1208
spec 7568 1 7569
subst 2717 1 5 1208 2721
mp 119 7570 7571
mp 123 1208 7572
intro 7573
mp 7565 7567 7574
intro 7575
gen 7576
gen 7577
mp 575 7564 7578
intro 7579
+ 5 332
= 7581 142
spec 6423 332 1208
* 5 443
+ 17 7584
= 7585 1
spec 1434 332 1435
subst 7586 333 142 7004 7587
mp 7582 7583 7588
intro 7589
mp 6425 1208 7590
intro 7591
gen 7592
mp 336 6996 7593
intro 7594
dne 7595
intro 7596
gen 7597
gen 7598
gen 7599
gen 7600
mp 572 7580 7601
intro 7602
= 7 142
imp 7604 89
all 7605
imp 7606 89
* 6 379
s 7608
* 7609 1
* 6265 17
s 7611
= 7610 7612
imp 7613 89
all 7614
imp 7615 89
imp 7607 7616
all 7617
imp 7618 89
all 7619
imp 219 383
imp 244 7621
all 7622
* 6 527
s 7624
* 7625 1
* 4150 17
s 7627
= 7626 7628
imp 7629 89
all 7630
imp 7631 89
imp 438 7632
all 7633
imp 7634 89
all 7635
imp 7636 89
imp 7623 7637
imp 374 7638
spec 457 17 1208
spec 7639 5 7640
mp 508 7641 1208
mp 515 7642 1208
+ 6270 127
= 5 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 6859 7649
imp 7650 89
imp 714 5946
imp 698 7652
all 7653
all 7654
imp 7655 89
imp 7651 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
s 6998
* 442 379
+ 7663 17
* 7662 7664
+ 379 7665
= 7666 477
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 475 7671
imp 7672 89
* 6296 127
s 7674
* 6295 534
+ 7676 142
* 7675 7677
+ 534 7678
= 7679 536
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 533 7684
imp 7685 89
imp 543 7686
imp 526 7687
all 7688
all 7689
imp 7690 89
imp 7673 7691
imp 7692 89
s 323
* 317 142
+ 7695 5
* 7694 7696
+ 142 7697
spec 7659 7698 1208
= 25 442
imp 7700 89
all 7701
imp 7702 89
imp 136 4385
spec 190 5 1208
spec 7704 317 7705
= 143 442
imp 7707 89
all 7708
imp 7709 89
= 25 142
imp 7711 89
all 7712
imp 7713 89
= 128 379
imp 7715 89
all 7716
imp 7717 89
imp 1641 136
imp 7718 7719
= 143 17
imp 7721 89
all 7722
imp 7723 89
imp 123 650
imp 7724 7725
all 7726
spec 140 5 1208
spec 7727 127 7728
spec 7720 317 7729
mp 7714 7730 1208
+ 4049 1
= 7732 442
imp 7733 89
all 7734
imp 7735 89
= 143 4049
imp 7737 89
all 7738
imp 7739 89
* 51 379
= 1637 7741
imp 7742 89
all 7743
imp 7744 89
+ 7741 1
= 7746 5
imp 7747 89
all 7748
imp 7749 89
imp 7750 1641
imp 7745 7751
= 5357 17
imp 7753 89
all 7754
imp 7755 89
imp 123 5749
imp 7756 7757
all 7758
spec 140 127 1208
spec 7759 3008 7760
spec 7752 317 7761
= 127 3008
spec 5267 3008 5268
= 1 4049
spec 56 127 1208
refl 3008
law 7767
subst 7765 3008 127 7766 7768
mp 7763 7764 7769
mp 7740 7762 7770
= 143 142
imp 7772 89
all 7773
imp 7774 89
= 231 298
imp 7776 89
all 7777
imp 7778 89
= 231 576
imp 7780 89
all 7781
imp 7782 89
= 7746 583
imp 7784 89
all 7785
imp 7786 89
imp 1641 7787
imp 7783 7788
= 231 578
imp 7790 89
all 7791
imp 7792 89
+ 2978 1
= 7794 979
imp 7795 89
all 7796
imp 7797 89
imp 123 7798
imp 7793 7799
all 7800
= 7794 163
imp 7802 89
all 7803
imp 7804 89
imp 123 7805
imp 508 7806
all 7807
all 7808
spec 172 51 1208
spec 7809 183 7810
spec 7801 127 7811
spec 7789 127 7812
spec 235 17 1208
mp 7779 7813 7814
spec 107 127 1208
mp 7775 7815 7816
mp 7736 7771 7817
mp 7710 7731 7818
mp 7703 7706 7819
mp 475 1208 7820
* 1 7696
+ 7822 142
* 7823 318
+ 7824 5
= 7698 7825
spec 7668 7823 1208
s 485
* 7828 7664
+ 379 7829
* 1 7664
+ 7831 379
* 7832 443
+ 7833 17
= 7830 7834
s 6860
* 6264 527
+ 7837 5
* 7836 7838
+ 527 7839
* 1 7838
+ 7841 527
* 7842 6265
+ 7843 5
= 7840 7844
all 7845
s 6883
* 6295 17
+ 7848 5
* 7847 7849
+ 17 7850
* 1 7849
+ 7852 17
* 7853 6296
+ 7854 5
= 7851 7855
all 7856
all 7857
spec 470 317 1208
spec 7858 142 7859
spec 7846 5 7860
spec 7835 1 7861
mp 7826 7827 7862
intro 7863
mp 7670 7821 7864
intro 7865
mp 7673 1208 7866
= 6938 7678
imp 7868 89
all 7869
imp 7870 89
* 4722 1
= 7872 5
imp 7873 89
all 7874
imp 7875 89
+ 705 5
= 7877 4759
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 4758 7882
imp 7883 89
imp 7876 7884
imp 4766 7885
+ 7837 127
* 7612 7887
= 184 4768
imp 7889 89
all 7890
imp 7891 89
+ 4773 17
= 847 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7892 7898
imp 7899 89
* 4768 1
= 7901 5
imp 7902 89
all 7903
imp 7904 89
+ 847 5
= 7906 7893
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7892 7911
imp 7912 89
imp 7905 7913
imp 7900 7914
all 7915
= 184 6063
imp 7917 89
all 7918
imp 7919 89
+ 6068 17
= 1598 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7920 7926
imp 7927 89
* 6063 1
= 7929 5
imp 7930 89
all 7931
imp 7932 89
+ 1598 5
= 7934 7921
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7920 7939
imp 7940 89
imp 7933 7941
imp 7928 7942
all 7943
all 7944
= 1642 477
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 475 7950
imp 7951 89
+ 1642 5
= 7953 477
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 475 7958
imp 7959 89
imp 489 7960
imp 7952 7961
all 7962
all 7963
all 7964
spec 503 527 1208
spec 7965 379 7966
spec 7945 5 7967
spec 7916 1 7968
spec 7886 7888 7969
mp 543 7970 1208
= 6938 7675
imp 7972 89
all 7973
imp 7974 89
* 897 534
s 7976
* 7977 142
s 7978
= 7872 7979
imp 7980 89
all 7981
imp 7982 89
* 7979 5
= 7872 7984
imp 7985 89
all 7986
imp 7987 89
imp 7983 7988
= 7901 17
imp 7990 89
all 7991
imp 7992 89
= 7901 69
imp 7994 89
all 7995
imp 7996 89
imp 7993 7997
all 7998
spec 264 7609 1208
spec 7999 7612 8000
spec 7989 7887 8001
= 7 527
imp 8003 89
all 8004
imp 8005 89
* 6 534
s 8007
* 8008 1
= 8009 7979
imp 8010 89
all 8011
imp 8012 89
imp 8006 8013
spec 8014 5 1208
mp 526 8015 1208
mp 7975 8002 8016
mp 7871 7971 8017
intro 8018
intro 8019
gen 8020
gen 8021
mp 7690 7867 8022
intro 8023
mp 7693 7699 8024
intro 8025
mp 7661 1208 8026
intro 8027
gen 8028
mp 7620 7643 8029
intro 8030
dne 8031
intro 8032
intro 8033
intro 8034
gen 8035
gen 8036
gen 8037
gen 8038
mp 567 7603 8039
intro 8040
mp 475 1208 1208
intro 8042
intro 8043
mp 483 1208 8044
intro 8045
dne 8046
mp 475 1208 8047
mp 481 1208 1208
intro 8049
intro 8050
mp 483 1208 8051
intro 8052
dne 8053
+ 527 17
= 8055 7644
imp 8056 89
all 8057
imp 8058 89
= 6860 17
imp 8060 89
all 8061
+ 6301 142
= 1712 8063
imp 8064 89
all 8065
imp 8066 89
* 8 6265
+ 8068 127
= 8055 8069
spec 8065 8 1208
* 18 6296
+ 8072 142
= 1353 8073
* 5 6265
+ 8075 127
= 1 534
refl 527
law 8078
subst 8077 527 8076 1208 8079
* 17 6296
+ 8081 142
+ 8082 1
= 8083 8073
* 6296 5
= 1 8085
refl 6860
law 8087
subst 8086 6860 17 1208 8088
subst 1191 17 6860 8089 2870
+ 8082 8085
= 8091 1
* 142 379
* 1 8093
* 5 8093
* 5 379
+ 8096 127
+ 8095 8097
+ 5 8098
+ 2414 8099
+ 8094 8100
+ 1 8101
= 1 8073
= 8073 1
+ 8095 8096
+ 5 8105
+ 2414 8106
+ 8094 8107
+ 1 8108
+ 8109 127
* 379 527
* 5 8111
* 5 527
* 17 8111
* 17 527
+ 8114 8115
+ 17 8116
+ 8113 8117
+ 8112 8118
+ 5 8119
+ 8120 142
= 8121 1
+ 8108 127
+ 1 8123
+ 8119 142
+ 5 8125
= 8126 8
= 8125 1
+ 8107 127
+ 8094 8129
+ 8118 142
+ 8112 8131
+ 8112 1
= 8132 8133
= 8131 1
+ 8106 127
+ 2414 8136
+ 8117 142
+ 8113 8138
+ 8113 1
= 8139 8140
= 8138 1
+ 8105 127
+ 5 8143
+ 8116 142
+ 17 8145
= 8146 25
+ 8116 1
+ 8115 1
+ 8114 8149
= 8148 8150
* 527 534
* 127 8152
+ 8153 5
+ 8154 1
+ 8153 8
= 8155 8156
all 8157
spec 23 8095 1208
spec 8158 8096 8159
spec 8151 127 8160
refl 8144
law 8162
subst 8147 8143 8098 8161 8163
+ 8117 1
+ 17 8148
= 8165 8166
spec 2316 8105 2317
spec 8167 127 8168
subst 8142 8144 8099 8164 8169
refl 8137
law 8171
subst 8141 8136 8099 8170 8172
+ 8118 1
+ 8113 8165
= 8174 8175
* 17 534
+ 8177 5
+ 8178 1
+ 8177 8
= 8179 8180
all 8181
spec 23 2414 1208
spec 8182 8106 8183
spec 8176 127 8184
subst 8135 8137 8100 8173 8185
refl 8130
law 8187
subst 8134 8129 8100 8186 8188
+ 8119 1
+ 8112 8174
= 8190 8191
* 17 8152
+ 8193 5
+ 8194 1
+ 8193 8
= 8195 8196
all 8197
spec 23 8094 1208
spec 8198 8107 8199
spec 8192 127 8200
subst 8128 8130 8101 8189 8201
refl 8124
law 8203
subst 8127 8123 8101 8202 8204
+ 8120 1
+ 5 8190
= 8206 8207
spec 23 1 1208
spec 22 8108 8209
spec 8208 127 8210
subst 8122 8124 8102 8205 8211
= 8073 2305
= 8072 1
+ 8093 379
+ 51 8215
* 13 8216
+ 5 17
+ 8111 527
+ 51 8219
* 8218 8220
= 8221 1
+ 8094 2414
+ 1 8223
+ 8224 8106
+ 8112 8113
+ 5 8226
+ 8227 8117
= 8228 1
+ 8223 8106
+ 1 8230
+ 8226 8117
+ 5 8232
= 8233 8
+ 8226 1
+ 8112 8140
= 8235 8236
spec 8198 2414 8199
spec 8237 8106 8238
refl 8231
law 8240
subst 8234 8230 8108 8239 8241
+ 8227 1
+ 5 8235
= 8243 8244
spec 22 8223 8209
spec 8245 8106 8246
subst 8229 8231 8109 8242 8247
* 1 8216
* 5 8216
+ 8249 8250
* 5 8220
* 17 8220
+ 8252 8253
= 8254 1
+ 8224 8250
+ 8227 8253
= 8257 8243
= 8253 1
* 5 8215
+ 2534 8260
* 17 51
* 17 8219
+ 8262 8263
= 8264 1
+ 5 8260
+ 17 8263
= 8267 25
+ 8111 1
* 17 8269
+ 8114 70
= 8270 8271
* 127 8
+ 163 253
= 8273 8274
all 8275
spec 74 5 1208
spec 8276 8093 8277
spec 8272 379 8278
refl 8266
law 8280
subst 8268 8260 8105 8279 8281
+ 1 8263
= 8264 8283
spec 53 5 1208
refl 8261
law 8286
subst 8284 2534 5 8285 8287
subst 8265 8266 8106 8282 8288
* 17 231
+ 8262 70
= 8290 8291
spec 8276 51 8277
spec 8292 8215 8293
subst 8259 8261 8106 8289 8294
refl 8256
law 8296
subst 8258 8250 8106 8295 8297
+ 1 8253
= 8254 8299
= 8252 1
* 1 8215
+ 52 8302
* 5 8219
+ 2534 8304
= 8305 1
+ 1 8302
+ 5 8304
= 8308 8
* 5 8269
+ 8112 59
= 8310 8311
spec 73 8093 2544
spec 8312 379 8313
refl 8307
law 8315
subst 8309 8302 8223 8314 8316
+ 1 8304
= 8305 8318
refl 8303
law 8320
subst 8319 52 1 2552 8321
subst 8306 8307 8224 8317 8322
spec 2559 8215 2560
subst 8301 8303 8224 8323 8324
refl 8251
law 8326
subst 8300 8249 8224 8325 8327
subst 8255 8256 8225 8298 8328
* 8218 1
+ 59 70
= 8330 8331
spec 80 1 1208
spec 79 5 8333
spec 8332 8216 8334
subst 8222 8251 8225 8329 8335
subst 8222 8225 8109 8248 8336
* 13 6265
* 8218 6296
= 8339 8330
= 6296 1
+ 8215 51
+ 8219 51
= 8343 1
+ 51 379
+ 8093 8345
+ 8111 231
+ 51 8269
= 8347 8348
+ 8152 8
+ 8152 1
+ 5 8351
= 8350 8352
all 8353
spec 34 8093 1208
spec 8354 51 8355
spec 8349 379 8356
+ 8093 2480
+ 527 51
+ 8111 8359
= 8360 8269
+ 1 527
= 5357 8362
spec 15 379 1208
spec 8363 51 8364
refl 8358
law 8366
subst 8361 2480 8345 8365 8367
+ 8219 1
+ 8111 5357
= 8369 8370
+ 8152 5
+ 8372 1
= 8373 8350
all 8374
spec 23 8093 1208
spec 8375 379 8376
spec 8371 51 8377
subst 8344 8358 8346 8368 8378
subst 8344 8346 8216 8357 8379
s 8215
= 1 8343
+ 8215 0
s 8383
+ 8219 0
s 8385
= 8386 208
add0 8215
law 8388
refl 8384
law 8390
subst 8387 8383 8215 8389 8391
addS 8215 0
law 8393
subst 8344 8384 8381 8392 8394
refl 8342
law 8396
subst 8382 8342 8381 8395 8397
= 6296 208
= 6295 1
* 2468 379
* 8345 527
= 8402 1
+ 379 8093
spec 8363 8093 8364
+ 7741 8093
* 51 527
+ 8407 8111
+ 1 8111
= 8408 8409
spec 56 379 1208
refl 8406
law 8412
subst 8410 7741 379 8411 8413
* 8345 1
+ 55 1322
= 8415 8416
spec 2459 142 2460
spec 8417 379 8418
subst 8403 8406 8404 8414 8419
subst 8403 8404 8215 8405 8420
* 1 527
= 6295 8422
= 578 1
= 1 2480
= 2480 1
+ 142 0
s 8427
= 2015 208
add0 142
law 8430
refl 8428
law 8432
subst 8429 8427 142 8431 8433
addS 142 0
law 8435
subst 8426 8428 576 8434 8436
refl 2302
law 8438
subst 8425 2302 576 8437 8439
subst 8424 2302 2468 2486 8440
refl 6264
law 8442
subst 8423 576 2468 8441 8443
subst 8400 8401 8215 8421 8444
refl 6265
law 8446
subst 8399 6264 8215 8445 8447
subst 8341 8381 8342 8398 8448
subst 8341 8342 8216 8380 8449
refl 8338
law 8451
subst 8340 6265 8216 8450 8452
= 8072 6301
spec 1434 1 1435
refl 8068
law 8456
subst 8454 8 13 8455 8457
subst 8214 8338 8217 8453 8458
subst 8214 8217 8109 8337 8459
refl 8069
law 8461
subst 8213 8068 8109 8460 8462
subst 8104 8110 8102 8212 8463
subst 8103 8069 8102 8464 8462
+ 8099 8224
+ 8115 142
+ 8114 8467
+ 17 8468
+ 8469 8227
= 8470 1
+ 2414 8098
+ 8094 8472
+ 1 8473
+ 5 8474
+ 8113 8468
+ 8112 8476
+ 5 8477
+ 17 8478
= 8479 1
+ 5 8473
+ 1 8481
+ 17 8477
+ 5 8483
= 8484 8
= 8483 1
+ 5 8472
+ 8094 8487
+ 17 8476
+ 8112 8489
= 8490 8133
+ 17 8140
+ 8113 25
= 8492 8493
spec 2297 2414 2298
spec 8494 8098 8495
refl 8488
law 8497
subst 8491 8487 8100 8496 8498
+ 17 8133
+ 8112 25
= 8500 8501
spec 2297 8094 2298
spec 8502 8472 8503
subst 8486 8488 8101 8499 8504
refl 8482
law 8506
subst 8485 8481 8101 8505 8507
spec 2297 1 2298
spec 32 8473 8509
subst 8480 8482 8102 8508 8510
+ 8098 8224
+ 5 8512
+ 8468 8227
+ 17 8514
= 8515 25
= 8514 1
+ 2414 8097
+ 8094 8518
+ 1 8519
+ 8095 8520
+ 8113 8467
+ 8112 8522
+ 5 8523
+ 8114 8524
= 8525 1
+ 8095 8519
+ 1 8527
+ 8114 8523
+ 5 8529
= 8530 8
= 8529 1
+ 8095 8518
+ 8094 8533
+ 8114 8522
+ 8112 8535
= 8536 8133
+ 8114 8140
+ 8114 1
+ 8113 8539
= 8538 8540
+ 8153 1
+ 5 8542
= 8156 8543
all 8544
spec 34 8095 1208
spec 8545 2414 8546
spec 8541 8097 8547
refl 8534
law 8549
subst 8537 8533 8472 8548 8550
+ 8114 8133
+ 8112 8539
= 8552 8553
spec 8545 8094 8546
spec 8554 8518 8555
subst 8532 8534 8473 8551 8556
refl 8528
law 8558
subst 8531 8527 8473 8557 8559
+ 8114 8
+ 5 8539
= 8561 8562
spec 8545 1 8546
spec 8563 8519 8564
subst 8526 8528 8474 8560 8565
+ 8097 8224
+ 8095 8567
+ 8467 8227
+ 8114 8569
= 8570 8539
= 8569 1
+ 2414 127
+ 8094 8573
+ 1 8574
+ 8096 8575
+ 8113 142
+ 8112 8577
+ 5 8578
+ 8115 8579
= 8580 1
+ 8096 8574
+ 1 8582
+ 8115 8578
+ 5 8584
= 8585 8
= 8584 1
+ 8096 8573
+ 8094 8588
+ 8115 8577
+ 8112 8590
= 8591 8133
+ 8115 8140
+ 8113 8149
= 8593 8594
* 127 534
+ 8596 8
+ 8596 1
+ 5 8598
= 8597 8599
all 8600
spec 34 8096 1208
spec 8601 2414 8602
spec 8595 127 8603
refl 8589
law 8605
subst 8592 8588 8518 8604 8606
+ 8115 8133
+ 8112 8149
= 8608 8609
spec 8601 8094 8602
spec 8610 8573 8611
subst 8587 8589 8519 8607 8612
refl 8583
law 8614
subst 8586 8582 8519 8613 8615
+ 8115 8
+ 5 8149
= 8617 8618
spec 8601 1 8602
spec 8619 8574 8620
subst 8581 8583 8520 8616 8621
+ 127 8224
+ 8096 8623
+ 142 8227
+ 8115 8625
= 8626 8149
= 8625 1
+ 127 8223
+ 1 8629
+ 142 8226
+ 5 8631
= 8632 8
= 8631 1
+ 127 2414
+ 8094 8635
+ 142 8113
+ 8112 8637
= 8638 8133
spec 2306 2414 2307
refl 8636
law 8641
subst 8639 8635 8573 8640 8642
+ 142 8133
+ 8112 143
= 8644 8645
spec 2363 8094 2364
spec 8646 2414 8647
subst 8634 8636 8574 8643 8648
refl 8630
law 8650
subst 8633 8629 8574 8649 8651
spec 2363 1 2364
spec 2475 8223 8653
subst 8628 8630 8575 8652 8654
refl 8624
law 8656
subst 8627 8623 8575 8655 8657
+ 8467 1
+ 8115 143
= 8659 8660
+ 8596 5
+ 8662 1
= 8663 8597
all 8664
spec 23 8096 1208
spec 8665 127 8666
spec 8661 8224 8667
subst 8572 8624 8576 8658 8668
subst 8572 8576 8520 8622 8669
refl 8568
law 8671
subst 8571 8567 8520 8670 8672
+ 8468 1
+ 8114 8659
= 8674 8675
spec 8158 8097 8159
spec 8676 8224 8677
subst 8517 8568 8521 8673 8678
subst 8517 8521 8474 8566 8679
refl 8513
law 8681
subst 8516 8512 8474 8680 8682
+ 8469 1
+ 17 8674
= 8684 8685
spec 2316 8098 2317
spec 8686 8224 8687
subst 8471 8513 8475 8683 8688
subst 8471 8475 8102 8511 8689
+ 8099 6860
+ 8469 8085
= 8692 8684
= 8085 1
* 8216 1
* 8220 5
= 8696 1
* 8215 1
+ 55 8698
* 8219 5
+ 787 8700
= 8701 1
+ 1 8698
+ 5 8700
= 8704 8
= 8700 1
* 8093 1
+ 8707 1322
* 8111 5
+ 8709 3716
= 8710 1
+ 8094 1322
+ 8112 3716
= 8713 8133
= 1512 8422
spec 66 379 1208
spec 8715 1 8716
refl 8712
law 8718
subst 8714 1322 2414 8717 8719
= 8710 5426
= 8709 1
* 142 2414
* 379 8113
= 8724 1
* 2384 379
* 8096 1
* 5 1322
= 8727 8728
spec 86 1 1208
spec 85 142 8730
spec 8729 379 8731
* 1243 379
* 2406 527
= 8734 8422
refl 8733
law 8736
subst 8735 1243 2384 2417 8737
= 1 8734
* 2406 1
* 379 59
= 8740 8741
spec 3720 1 3721
spec 8742 379 8743
subst 8739 8733 8723 8744 8737
subst 8725 8733 8726 8738 8745
subst 8725 8726 8094 8732 8746
* 142 1322
* 379 3716
= 8749 1322
refl 8748
law 8751
subst 8750 1322 2414 8717 8752
* 8111 1
* 379 1512
= 8754 8755
spec 3720 379 3721
spec 8756 1 8757
subst 8722 8748 8723 8753 8758
subst 8722 8723 8094 8747 8759
refl 8708
law 8761
subst 8721 8707 8094 8760 8762
subst 8711 8712 8223 8720 8763
* 8219 1
+ 8754 1512
= 8765 8766
* 8372 1
* 8152 1
+ 8769 59
= 8768 8770
all 8771
spec 80 8093 1208
spec 8772 379 8773
spec 8767 1 8774
subst 8706 8708 8223 8764 8775
refl 8703
law 8777
subst 8705 8698 8223 8776 8778
+ 1 8700
= 8701 8780
refl 8699
law 8782
subst 8781 55 1 2448 8783
subst 8702 8703 8224 8779 8784
* 8220 1
+ 55 8765
= 8786 8787
spec 2459 8215 2460
spec 8788 1 8789
subst 8697 8699 8224 8785 8790
= 8085 64
subst 8792 6265 8216 8450 8088
subst 8694 8695 8224 8791 8793
refl 8691
law 8795
subst 8693 6860 8224 8794 8796
+ 1 8085
= 8091 8798
= 8082 1
= 8082 2305
= 8081 1
= 8081 70
refl 8075
law 8804
subst 8803 6265 8216 8450 8805
subst 8802 8250 8106 8295 8806
refl 8076
law 8808
subst 8801 8075 8106 8807 8809
subst 8800 8136 8099 8170 8810
+ 8076 6860
refl 8812
law 8813
subst 8799 8076 8099 8811 8814
subst 8092 8691 8466 8797 8815
subst 8092 8466 8102 8690 8816
subst 8092 8102 8069 8465 8817
subst 8084 6860 17 8090 8818
subst 8074 8076 527 8080 8819
mp 8070 8071 8820
intro 8821
mp 8067 1208 8822
intro 8823
gen 8824
mp 8062 1208 8825
intro 8826
dne 8827
mp 8059 1208 8828
intro 8829
gen 8830
mp 480 8054 8831
intro 8832
dne 8833
mp 494 8048 8834
intro 8835
intro 8836
intro 8837
gen 8838
gen 8839
gen 8840
gen 8841
gen 8842
mp 504 8041 8843
intro 8844
* 142 127
+ 8846 17
* 681 8847
+ 127 8848
= 8849 1
* 1 2410
* 17 127
* 1 8852
* 127 127
* 17 8854
* 1 8855
+ 17 8852
+ 5 8857
+ 8856 8858
+ 8853 8859
+ 8851 8860
+ 64 8861
* 5 8847
+ 8863 127
* 8864 576
+ 8865 17
= 1 8866
= 8866 1
+ 8856 8857
+ 8853 8869
+ 8851 8870
+ 64 8871
+ 8872 5
* 5 17
* 17 142
* 5 8875
* 127 142
* 5 8877
* 142 142
* 127 8879
* 5 8880
+ 127 8877
+ 8881 8882
+ 8878 8883
+ 8876 8884
+ 8874 8885
+ 8886 17
= 8887 1
+ 8871 5
+ 64 8889
+ 8885 17
+ 8874 8891
+ 8874 1
= 8892 8893
= 8891 1
+ 8870 5
+ 8851 8896
+ 8884 17
+ 8876 8898
+ 8876 1
= 8899 8900
= 8898 1
+ 8869 5
+ 8853 8903
+ 8883 17
+ 8878 8905
+ 8878 1
= 8906 8907
= 8905 1
+ 8857 5
+ 8856 8910
+ 8882 17
+ 8881 8912
+ 8881 1
= 8913 8914
= 8912 1
+ 5 8852
+ 17 8917
+ 127 25
+ 17 128
= 8919 8920
spec 2476 5 2477
spec 8921 8852 8922
+ 8852 5
+ 17 8924
+ 8877 17
+ 127 8926
= 8927 128
+ 8877 1
+ 1 8877
= 8929 8930
spec 15 8852 1208
spec 8931 5 8932
refl 8925
law 8934
subst 8928 8924 8917 8933 8935
+ 8882 1
+ 127 8929
= 8937 8938
spec 2495 8852 2496
spec 8939 5 8940
subst 8916 8925 8918 8936 8941
subst 8916 8918 8858 8923 8942
refl 8911
law 8944
subst 8915 8910 8858 8943 8945
+ 8883 1
+ 8881 8937
= 8947 8948
* 379 379
* 142 8950
* 17 8951
+ 8952 5
+ 8953 1
+ 8952 8
= 8954 8955
all 8956
spec 23 8856 1208
spec 8957 8857 8958
spec 8949 5 8959
subst 8909 8911 8859 8946 8960
refl 8904
law 8962
subst 8908 8903 8859 8961 8963
+ 8884 1
+ 8878 8947
= 8965 8966
* 17 8093
+ 8968 5
+ 8969 1
+ 8968 8
= 8970 8971
all 8972
spec 23 8853 1208
spec 8973 8869 8974
spec 8967 5 8975
subst 8902 8904 8860 8964 8976
refl 8897
law 8978
subst 8901 8896 8860 8977 8979
+ 8885 1
+ 8876 8965
= 8981 8982
* 127 379
* 17 8984
+ 8985 5
+ 8986 1
+ 8985 8
= 8987 8988
all 8989
spec 23 8851 1208
spec 8990 8870 8991
spec 8983 5 8992
subst 8895 8897 8861 8980 8993
refl 8890
law 8995
subst 8894 8889 8861 8994 8996
+ 8886 1
+ 8874 8981
= 8998 8999
+ 8924 1
+ 8852 8
= 9001 9002
all 9003
spec 23 64 1208
spec 9004 8871 9005
spec 9000 5 9006
subst 8888 8890 8862 8997 9007
= 8866 42
= 8865 1
+ 8853 17
+ 64 9011
* 9012 1380
+ 8878 127
+ 8874 9014
* 9015 2468
= 9016 1
+ 64 8851
+ 9018 8870
+ 8874 8876
+ 9020 1
+ 8874 8900
= 9021 9022
spec 9004 8851 9005
spec 9023 8870 9024
* 64 1380
* 9011 1380
+ 9026 9027
* 8874 2468
* 9014 2468
+ 9029 9030
= 9031 1
+ 9018 9027
+ 9020 9030
= 9034 9021
= 9030 1
+ 8853 8856
+ 9037 8857
+ 8878 8881
+ 9039 1
+ 8878 8914
= 9040 9041
spec 8973 8856 8974
spec 9042 8857 9043
* 8853 1380
* 17 1380
+ 9045 9046
* 8878 2468
* 127 2468
+ 9048 9049
= 9050 1
+ 9037 9046
+ 9039 9049
= 9053 9040
= 9049 1
+ 8262 8852
* 127 51
+ 9057 8877
= 9058 8930
spec 53 17 1208
refl 9056
law 9061
subst 9059 8262 17 9060 9062
* 127 231
+ 9057 253
= 9064 9065
* 142 8
+ 3176 1243
= 9067 9068
all 9069
spec 74 17 1208
spec 9070 51 9071
spec 9066 127 9072
subst 9055 9056 8857 9063 9073
refl 9052
law 9075
subst 9054 9046 8857 9074 9076
+ 1 9049
= 9050 9078
= 9048 1
* 8853 51
* 8853 127
+ 9081 9082
* 8878 51
* 8878 142
+ 9084 9085
= 9086 1
+ 8853 9082
+ 8878 9085
= 9089 8907
= 9085 1
* 8852 127
* 1 9092
* 8877 142
* 5 9094
= 9095 59
* 8877 1
* 127 1243
= 9097 9098
= 3703 3698
all 9100
spec 86 17 1208
spec 9101 127 9102
spec 9099 127 9103
refl 9093
law 9105
subst 9096 9092 8855 9104 9106
* 8878 1
* 5 9097
= 9108 9109
spec 85 8852 8730
spec 9110 127 9111
subst 9091 9093 8856 9107 9112
refl 9088
law 9114
subst 9090 9082 8856 9113 9115
+ 1 9085
= 9086 9117
spec 53 8853 1208
refl 9083
law 9120
subst 9118 9081 8853 9119 9121
subst 9087 9088 9037 9116 9122
* 8878 231
+ 9084 9108
= 9124 9125
* 8968 8
* 8968 5
* 8968 1
+ 9128 9129
= 9127 9130
all 9131
spec 74 8853 1208
spec 9132 51 9133
spec 9126 127 9134
subst 9080 9083 9037 9123 9135
refl 9047
law 9137
subst 9079 9045 9037 9136 9138
subst 9051 9052 9038 9077 9139
* 9014 1
+ 9108 253
= 9141 9142
* 8969 1
+ 9129 59
= 9144 9145
all 9146
spec 80 8853 1208
spec 9147 17 9148
spec 9143 1380 9149
subst 9036 9047 9038 9140 9150
subst 9036 9038 8870 9044 9151
refl 9033
law 9153
subst 9035 9027 8870 9152 9154
+ 1 9030
= 9031 9156
= 9029 1
* 64 51
* 64 127
+ 9159 9160
* 8874 51
* 8874 142
+ 9162 9163
= 9164 1
+ 64 9160
+ 8874 9163
= 9167 8893
* 8874 1
* 5 70
= 9169 9170
spec 85 5 8730
spec 9171 127 9172
refl 9166
law 9174
subst 9168 9160 8851 9173 9175
+ 1 9163
= 9164 9177
spec 53 64 1208
refl 9161
law 9180
subst 9178 9159 64 9179 9181
subst 9165 9166 9018 9176 9182
* 8874 231
+ 9162 9169
= 9184 9185
* 8852 8
* 8852 5
* 8852 1
+ 9188 9189
= 9187 9190
all 9191
spec 74 64 1208
spec 9192 51 9193
spec 9186 127 9194
subst 9158 9161 9018 9183 9195
refl 9028
law 9197
subst 9157 9026 9018 9196 9198
subst 9032 9033 9019 9155 9199
* 9015 1
+ 9169 9141
= 9201 9202
* 8924 1
+ 9189 59
= 9204 9205
all 9206
spec 80 64 1208
spec 9207 9011 9208
spec 9203 1380 9209
subst 9017 9028 9019 9200 9210
subst 9017 9019 8872 9025 9211
* 9012 298
* 9015 576
= 9214 9201
= 576 1
= 1 2302
= 2302 1
= 8428 208
add0 127
law 9220
refl 1363
law 9222
subst 9219 1362 127 9221 9223
addS 127 0
law 9225
subst 9218 1363 298 9224 9226
refl 1357
law 9228
subst 9217 1357 298 9227 9229
subst 9216 1357 1380 2308 9230
refl 9213
law 9232
subst 9215 298 1380 9231 9233
* 1 576
= 8865 9235
= 8864 1
+ 64 8853
+ 9238 17
+ 8874 8878
+ 9240 1
+ 8874 8907
= 9241 9242
spec 9004 8853 9005
spec 9243 17 9244
= 8864 1353
= 8863 1
* 1 8917
* 5 25
+ 8874 59
= 9249 9250
spec 73 5 2544
spec 9251 8852 9252
= 8863 59
= 8847 1
= 8847 42
= 1243 2384
spec 66 127 1208
spec 9257 17 9258
refl 460
law 9260
subst 9256 363 8852 9259 9261
subst 9255 8924 8917 8933 9262
refl 463
law 9264
subst 9254 460 8917 9263 9265
subst 9247 9248 9238 9253 9266
refl 464
law 9268
subst 9246 463 9238 9267 9269
subst 9237 9239 9012 9245 9270
refl 465
law 9272
subst 9236 464 9012 9271 9273
subst 9010 9213 9013 9234 9274
subst 9010 9013 8872 9212 9275
refl 466
law 9277
subst 9009 465 8872 9276 9278
subst 8868 8873 8862 9008 9279
subst 8867 466 8862 9280 9278
+ 8856 8917
+ 8853 9282
+ 8851 9283
+ 64 9284
+ 17 9285
+ 17 8877
+ 8881 9287
+ 8878 9288
+ 8876 9289
+ 8874 9290
+ 127 9291
= 9292 1
+ 17 9284
+ 64 9294
+ 127 9290
+ 8874 9296
= 9297 8893
= 9296 1
+ 17 9283
+ 8851 9300
+ 127 9289
+ 8876 9302
= 9303 8900
= 9302 1
+ 17 9282
+ 8853 9306
+ 127 9288
+ 8878 9308
= 9309 8907
= 9308 1
+ 8856 8918
+ 127 9287
+ 8881 9313
= 9314 8914
refl 9312
law 9316
subst 9315 8918 8858 8923 9317
+ 127 8914
+ 8881 128
= 9319 9320
spec 2476 8856 2477
spec 9321 8917 9322
subst 9311 9312 8859 9318 9323
refl 9307
law 9325
subst 9310 9306 8859 9324 9326
+ 127 8907
+ 8878 128
= 9328 9329
spec 2476 8853 2477
spec 9330 9282 9331
subst 9305 9307 8860 9327 9332
refl 9301
law 9334
subst 9304 9300 8860 9333 9335
+ 127 8900
+ 8876 128
= 9337 9338
spec 2476 8851 2477
spec 9339 9283 9340
subst 9299 9301 8861 9336 9341
refl 9295
law 9343
subst 9298 9294 8861 9342 9344
+ 127 8893
+ 8874 128
= 9346 9347
spec 2476 64 2477
spec 9348 9284 9349
subst 9293 9295 8862 9345 9350
= 8849 128
= 8848 1
+ 1 2423
+ 51 9354
* 9355 8917
* 5 142
+ 5 9357
+ 51 9358
* 9359 9287
= 9360 1
+ 8851 9037
+ 64 9362
+ 8917 9363
+ 8876 9039
+ 8874 9365
+ 9287 9366
= 9367 1
+ 8856 8852
+ 8853 9369
+ 8851 9370
+ 64 9371
+ 5 9372
+ 8881 8877
+ 8878 9374
+ 8876 9375
+ 8874 9376
+ 17 9377
= 9378 1
+ 5 9371
+ 64 9380
+ 17 9376
+ 8874 9382
= 9383 8893
= 9382 1
+ 5 9370
+ 8851 9386
+ 17 9375
+ 8876 9388
= 9389 8900
= 9388 1
+ 5 9369
+ 8853 9392
+ 17 9374
+ 8878 9394
= 9395 8907
+ 17 8914
+ 8881 25
= 9397 9398
spec 2297 8856 2298
spec 9399 8852 9400
refl 9393
law 9402
subst 9396 9392 9282 9401 9403
+ 17 8907
+ 8878 25
= 9405 9406
spec 2297 8853 2298
spec 9407 9369 9408
subst 9391 9393 9283 9404 9409
refl 9387
law 9411
subst 9390 9386 9283 9410 9412
+ 17 8900
+ 8876 25
= 9414 9415
spec 2297 8851 2298
spec 9416 9370 9417
subst 9385 9387 9284 9413 9418
refl 9381
law 9420
subst 9384 9380 9284 9419 9421
+ 17 8893
+ 8874 25
= 9423 9424
spec 2297 64 2298
spec 9425 9371 9426
subst 9379 9381 9285 9422 9427
+ 8852 9363
+ 5 9429
+ 8877 9366
+ 17 9431
= 9432 25
= 9431 1
+ 8852 9362
+ 64 9435
+ 8877 9365
+ 8874 9437
= 9438 8893
= 9437 1
+ 8852 9037
+ 8851 9441
+ 8877 9039
+ 8876 9443
= 9444 8900
= 9443 1
+ 8852 8856
+ 8853 9447
+ 8877 8881
+ 8878 9449
= 9450 8907
spec 8931 8856 8932
refl 9448
law 9453
subst 9451 9447 9369 9452 9454
+ 8877 8907
+ 8878 8929
= 9456 9457
+ 8093 8
+ 8093 1
+ 5 9460
= 9459 9461
all 9462
spec 34 8852 1208
spec 9463 8853 9464
spec 9458 8856 9465
subst 9446 9448 9370 9455 9466
refl 9442
law 9468
subst 9445 9441 9370 9467 9469
+ 8877 8900
+ 8876 8929
= 9471 9472
spec 9463 8851 9464
spec 9473 9037 9474
subst 9440 9442 9371 9470 9475
refl 9436
law 9477
subst 9439 9435 9371 9476 9478
+ 8877 8893
+ 8874 8929
= 9480 9481
spec 9463 64 9464
spec 9482 9362 9483
subst 9434 9436 9372 9479 9484
refl 9430
law 9486
subst 9433 9429 9372 9485 9487
+ 9287 1
+ 17 8929
= 9489 9490
spec 2316 8852 2317
spec 9491 9363 9492
subst 9368 9430 9373 9488 9493
subst 9368 9373 9285 9428 9494
* 51 8917
* 9354 8917
+ 9496 9497
* 51 9287
* 9358 9287
+ 9499 9500
= 9501 1
+ 8917 9497
+ 9287 9500
= 9504 9489
= 9500 1
+ 8851 8856
+ 9238 9507
+ 8876 8881
+ 9240 9509
= 9510 1
+ 8853 9507
+ 64 9512
+ 8878 9509
+ 8874 9514
= 9515 8893
+ 8878 8900
+ 8876 8907
= 9517 9518
+ 8968 1
+ 5 9520
= 8971 9521
all 9522
spec 34 8853 1208
spec 9523 8851 9524
spec 9519 8856 9525
refl 9513
law 9527
subst 9516 9512 9362 9526 9528
spec 9243 9507 9244
subst 9511 9513 9363 9529 9530
* 2423 8917
+ 9248 9532
* 5 9287
* 9357 9287
+ 9534 9535
= 9536 1
+ 9238 9532
+ 9240 9535
= 9539 9241
= 9535 1
* 2423 5
* 2423 8852
+ 9542 9543
* 9357 17
* 9357 8877
+ 9545 9546
= 9547 1
+ 8851 9543
+ 8876 9546
= 9550 8900
= 9546 1
* 127 8852
* 1 9553
* 142 8877
* 5 9555
= 9556 59
= 9555 1
* 363 127
* 8846 142
= 9560 2384
refl 9559
law 9562
subst 9561 363 8852 9259 9563
= 1 9560
* 8846 1
* 142 253
= 9566 9567
all 8742
spec 86 127 1208
spec 9569 17 9570
spec 9568 127 9571
subst 9565 9559 9553 9572 9563
subst 9558 9559 9092 9564 9573
subst 9558 9092 8855 9104 9574
refl 9554
law 9576
subst 9557 9553 8855 9575 9577
* 9357 1
* 5 1243
= 9579 9580
spec 85 127 8730
spec 9581 8852 9582
subst 9552 9554 8856 9578 9583
refl 9549
law 9585
subst 9551 9543 8856 9584 9586
+ 1 9546
= 9547 9588
= 9545 1
* 1 163
* 5 161
= 9592 59
spec 9257 5 9258
refl 9591
law 9595
subst 9593 163 2410 9594 9596
spec 9581 5 9582
subst 9590 9591 8851 9597 9598
refl 9544
law 9600
subst 9589 9542 8851 9599 9601
subst 9548 9549 9507 9587 9602
* 9357 25
+ 9545 9579
= 9604 9605
* 17 379
* 9607 8
* 9607 5
* 9607 1
+ 9609 9610
= 9608 9611
all 9612
spec 74 2423 1208
spec 9613 5 9614
spec 9606 8852 9615
subst 9541 9544 9507 9603 9616
refl 9538
law 9618
subst 9540 9532 9507 9617 9619
+ 1 9535
= 9536 9621
refl 9533
law 9623
subst 9622 9248 9238 9253 9624
subst 9537 9538 9508 9620 9625
* 9358 1
+ 59 9579
= 9627 9628
spec 79 2423 8333
spec 9629 8917 9630
subst 9506 9533 9508 9626 9631
subst 9506 9508 9363 9531 9632
refl 9503
law 9634
subst 9505 9497 9363 9633 9635
+ 1 9500
= 9501 9637
= 9499 1
* 51 8852
+ 787 9640
* 51 8877
+ 2978 9642
= 9643 1
+ 5 9640
+ 17 9642
= 9646 25
spec 56 8852 1208
refl 9645
law 9649
subst 9647 9640 8852 9648 9650
+ 1 9642
= 9643 9652
spec 56 5 1208
refl 9641
law 9655
subst 9653 787 5 9654 9656
subst 9644 9645 8917 9651 9657
* 51 25
+ 2978 55
= 9659 9660
* 51 8
+ 787 55
= 9662 9663
all 9664
spec 74 51 1208
spec 9665 5 9666
spec 9661 8852 9667
subst 9639 9641 8917 9658 9668
refl 9498
law 9670
subst 9638 9496 8917 9669 9671
subst 9502 9503 9364 9636 9672
* 9359 1
+ 55 9627
= 9674 9675
spec 2459 9354 2460
spec 9676 8917 9677
subst 9361 9498 9364 9673 9678
subst 9361 9364 9285 9495 9679
* 9355 460
* 9359 8847
= 9682 9674
refl 9681
law 9684
subst 9683 460 8917 9263 9685
* 1 8847
= 8848 9687
= 681 1
+ 9354 51
+ 9358 51
= 9691 1
+ 51 2423
+ 1 9693
+ 5 231
+ 51 8
= 9695 9696
spec 34 1 1208
spec 33 51 9698
spec 9697 2423 9699
+ 2423 51
+ 1 9701
+ 9357 51
+ 5 9703
= 9704 8
+ 9357 1
+ 1 9357
= 9706 9707
spec 15 2423 1208
spec 9708 51 9709
refl 9702
law 9711
subst 9705 9701 9693 9710 9712
+ 9358 1
+ 5 9706
= 9714 9715
spec 22 2423 8209
spec 9716 51 9717
subst 9692 9702 9694 9713 9718
subst 9692 9694 9355 9700 9719
s 9354
= 1 9691
+ 9354 0
s 9723
+ 9358 0
s 9725
= 9726 208
add0 9354
law 9728
refl 9724
law 9730
subst 9727 9723 9354 9729 9731
addS 9354 0
law 9733
subst 9692 9724 9721 9732 9734
refl 9690
law 9736
subst 9722 9690 9721 9735 9737
= 681 208
= 583 1
* 1380 1
* 2468 5
= 9742 1
+ 55 253
+ 787 3176
= 9745 1
+ 1 253
+ 5 3176
= 9748 8
spec 9257 1 9258
refl 9747
law 9751
subst 9749 253 2423 9750 9752
+ 1 3176
= 9745 9754
refl 9744
law 9756
subst 9755 55 1 2448 9757
subst 9746 9747 9354 9753 9758
* 2468 1
+ 55 1243
= 9760 9761
spec 2459 127 2460
spec 9762 1 9763
subst 9743 9744 9354 9759 9764
= 583 64
refl 303
law 9767
subst 9766 298 1380 9231 9768
subst 9740 9741 9354 9765 9769
refl 459
law 9771
subst 9739 303 9354 9770 9772
subst 9689 9721 9690 9738 9773
subst 9689 9690 9355 9720 9774
refl 461
law 9776
subst 9688 459 9355 9775 9777
subst 9353 9681 9356 9686 9778
subst 9353 9356 9285 9680 9779
refl 462
law 9781
subst 9352 461 9285 9780 9782
subst 8850 9286 8862 9351 9783
subst 8850 8862 466 9281 9784
gen 9785
gen 9786
gen 9787
gen 9788
mp 471 8845 9789
intro 9790
imp 438 7616
all 9792
imp 9793 89
all 9794
imp 9795 89
imp 219 9796
all 9797
spec 9797 1 1208
spec 107 1 1208
mp 107 9799 9800
intro 9801
imp 302 7616
all 9803
imp 9804 89
all 9805
imp 9806 89
imp 394 9807
imp 9797 9808
all 9809
= 7 0
imp 9811 89
all 9812
imp 9813 89
imp 9814 449
all 9815
imp 9816 89
all 9817
imp 9818 89
imp 112 9819
ind 9797
* 6 127
s 9822
* 9823 1
* 318 0
s 9825
= 9824 9826
imp 9827 89
all 9828
imp 9829 89
imp 9814 9830
all 9831
spec 9817 0 1208
spec 196 1 1208
imp 112 201
imp 805 9835
= 680 17
imp 9837 89
all 9838
imp 9839 89
imp 123 3425
imp 9840 9841
all 9842
spec 140 208 1208
spec 9843 0 9844
spec 9836 1 9845
mp 9814 9846 1208
mp 112 9847 1316
mp 195 9834 9848
intro 9849
dne 9850
intro 9851
gen 9852
mp 9832 9833 9853
intro 9854
intro 9855
mp 9820 9821 9856
spec 6819 5 6820
mp 117 9858 6822
mp 394 9859 1208
mp 219 1208 9860
= 7 576
imp 9862 89
all 9863
imp 9864 89
* 6296 17
s 9866
= 7626 9867
imp 9868 89
all 9869
imp 9870 89
imp 9865 9871
all 9872
imp 9873 89
all 9874
imp 9875 89
* 399 5
= 9877 7836
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
= 128 127
imp 9884 89
all 9885
imp 9886 89
* 529 5
= 9888 7847
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 7607 9895
imp 7775 9896
imp 6294 9897
imp 1530 9898
imp 5884 6344
imp 244 9900
all 9901
* 700 5
s 7872
= 9903 9904
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 394 9911
imp 6425 9912
imp 9902 9913
imp 6340 9914
all 9915
= 231 534
imp 9917 89
all 9918
imp 9919 89
= 59 705
imp 9921 89
all 9922
imp 9923 89
imp 378 9924
imp 244 9925
all 9926
* 842 5
* 4842 1
s 9929
= 9928 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 394 9937
imp 390 9938
imp 9927 9939
imp 9920 9940
all 9941
all 9942
spec 415 127 1208
spec 9943 17 9944
spec 9916 17 9945
spec 9899 5 9946
mp 374 9947 1208
mp 386 9948 1208
spec 107 17 1208
mp 9887 9949 9950
mp 864 9951 1208
= 7 578
imp 9953 89
all 9954
imp 9955 89
* 7977 17
s 9957
= 8009 9958
imp 9959 89
all 9960
imp 9961 89
imp 9956 9962
all 9963
imp 9964 89
all 9965
imp 9966 89
= 7 897
imp 9968 89
all 9969
imp 9970 89
* 6569 1
* 6600 17
s 9973
= 9972 9974
imp 9975 89
all 9976
imp 9977 89
imp 9971 9978
all 9979
imp 9980 89
all 9981
imp 9982 89
* 142 9958
+ 9984 17
* 7977 9985
s 9986
= 8009 9987
imp 9988 89
all 9989
imp 9990 89
imp 9956 9991
all 9992
* 17 7836
+ 9994 1
spec 9981 9995 1208
* 842 1
= 9997 5
imp 9998 89
all 9999
imp 10000 89
s 8085
* 7675 10002
* 127 10002
+ 10004 5
* 6296 10005
s 10006
= 1 9987
* 7977 1
s 10009
* 142 10010
+ 10011 1
* 7977 10012
s 10013
* 7979 10010
= 10014 10015
* 6600 1
s 10017
* 5 10018
+ 10019 1
* 6600 10020
s 10021
* 6600 5
s 10023
* 10024 10018
= 10022 10025
all 10026
spec 426 6296 1208
spec 10027 127 10028
spec 10016 5 10029
refl 10007
law 10031
subst 10008 10007 10003 10030 10032
= 1 142
imp 10034 89
* 7979 9958
= 8009 10036
imp 10037 89
all 10038
imp 10039 89
* 6600 379
s 10041
= 9997 10042
imp 10043 89
all 10044
imp 10045 89
* 10042 5
= 9997 10047
imp 10048 89
all 10049
imp 10050 89
imp 10046 10051
= 7929 17
imp 10053 89
all 10054
imp 10055 89
= 7929 69
imp 10057 89
all 10058
imp 10059 89
imp 10056 10060
all 10061
* 208 527
s 10063
spec 264 10064 1208
spec 10062 7675 10065
spec 10052 10002 10066
= 7 379
imp 10068 89
all 10069
imp 10070 89
= 9972 10042
imp 10072 89
all 10073
imp 10074 89
imp 8006 10075
spec 10076 1 1208
spec 224 142 1415
spec 266 142 1347
mp 9956 10079 1208
mp 5742 10078 10080
mp 10035 10081 1208
mp 10071 10077 10082
mp 8013 10067 10083
mp 10040 1208 10084
intro 10085
* 6600 127
s 10087
* 10042 10088
= 9972 10089
imp 10090 89
all 10091
imp 10092 89
subst 2717 1 142 1208 2721
* 897 705
s 10095
* 10096 1
= 10097 5
imp 10098 89
all 10099
imp 10100 89
* 10002 7675
= 1 10036
* 7979 1
* 1 7979
= 10104 10105
spec 66 7675 1208
spec 10106 10002 10107
refl 10003
law 10109
subst 10103 10003 10102 10108 10110
* 4812 1
= 10112 9958
imp 10113 89
all 10114
imp 10115 89
= 10097 10088
imp 10117 89
all 10118
imp 10119 89
* 10088 5
= 10097 10121
imp 10122 89
all 10123
imp 10124 89
imp 10120 10125
* 1538 847
s 10127
* 10128 1
= 10129 17
imp 10130 89
all 10131
imp 10132 89
= 10129 69
imp 10134 89
all 10135
imp 10136 89
imp 10133 10137
all 10138
spec 264 4783 1208
spec 10139 10002 10140
spec 10126 7675 10141
* 4783 17
= 10143 10002
spec 10114 17 1208
mp 10144 10145 1208
intro 10146
mp 10116 10142 10147
subst 10101 10102 10003 10111 10148
subst 10093 142 1 10094 10149
mp 10040 1208 10150
intro 10151
mp 10035 10086 10152
intro 10153
dne 10154
subst 10001 10003 10007 10033 10155
intro 10156
gen 10157
mp 9993 9996 10158
intro 10159
mp 9983 1208 10160
intro 10161
gen 10162
mp 9880 1208 10163
intro 10164
dne 10165
mp 9967 1208 10166
intro 10167
gen 10168
mp 9883 9952 10169
intro 10170
dne 10171
mp 9876 1208 10172
intro 10173
gen 10174
mp 9795 9861 10175
intro 10176
dne 10177
intro 10178
intro 10179
gen 10180
mp 9810 9857 10181
mp 9798 9802 10182
intro 10183
intro 10184
gen 10185
gen 10186
mp 458 9791 10187
intro 10188
s 163
* 17 10190
+ 10191 5
* 127 10192
s 10193
= 10194 1
* 17 17
* 5 10196
* 1 10197
+ 2383 8874
+ 10198 10199
+ 51 10200
s 363
* 10202 10190
= 1 10203
= 10203 1
+ 51 8874
+ 51 2383
* 10206 10207
+ 51 8852
+ 51 2410
* 10209 10210
= 10211 1
+ 10198 8874
+ 10207 10213
* 5 8855
+ 10215 8852
+ 10210 10216
= 10217 1
+ 2383 10213
+ 51 10219
+ 2410 10216
+ 51 10221
= 10222 231
+ 10215 1
+ 2410 10224
+ 10215 2412
= 10225 10226
+ 8875 8
+ 8875 1
+ 5 10229
= 10228 10230
all 10231
spec 34 2383 1208
spec 10232 10198 10233
spec 10227 8874 10234
refl 10220
law 10236
subst 10223 10219 10200 10235 10237
+ 10210 1
+ 51 2412
= 10239 10240
+ 1171 1
= 10242 9696
all 10243
spec 23 51 1208
spec 10244 2383 10245
spec 10241 10213 10246
subst 10218 10220 10201 10238 10247
* 51 10207
* 8874 10207
+ 10249 10250
* 51 10210
* 8852 10210
+ 10252 10253
= 10254 1
+ 10207 10250
+ 10210 10253
= 10257 10239
= 10253 1
+ 8874 10198
+ 8852 1
+ 1 8852
= 10261 10262
spec 15 8874 1208
spec 10263 10198 10264
* 8874 2383
+ 9162 10266
* 8852 51
* 8852 2410
+ 10268 10269
= 10270 1
+ 8874 10266
+ 8852 10269
= 10273 10261
= 10269 1
* 1 10196
* 5 10276
* 5 8854
* 17 10278
= 10279 1
* 64 10196
spec 9171 10196 9172
* 59 10196
* 69 8854
* 1 8854
= 10284 10285
= 70 2383
spec 66 5 1208
spec 10287 1 10288
refl 10283
law 10290
subst 10286 59 64 10289 10291
= 1 10284
* 163 1
* 127 59
= 10294 10295
all 10296
spec 86 5 1208
spec 10297 1 10298
spec 84 10196 10299
subst 10293 10283 10277 10300 10291
subst 10280 10283 10281 10292 10301
subst 10280 10281 10198 10282 10302
* 17 2383
* 5 10304
* 127 2410
* 17 10306
= 10307 70
= 10306 1
* 2383 17
* 2410 1
* 5 253
= 10311 10312
spec 85 17 8730
spec 10313 17 10314
* 70 17
* 163 127
= 10317 2423
refl 10316
law 10319
subst 10318 70 2383 2426 10320
= 1 10317
spec 9101 1 9102
spec 10296 17 10323
subst 10322 10316 10304 10324 10320
subst 10309 10316 10310 10321 10325
subst 10309 10310 10276 10315 10326
refl 10305
law 10328
subst 10308 10304 10276 10327 10329
* 17 253
= 9189 10331
spec 10297 17 10298
spec 10332 2383 10333
subst 10275 10305 10277 10330 10334
subst 10275 10277 10198 10303 10335
refl 10272
law 10337
subst 10274 10266 10198 10336 10338
+ 1 10269
= 10270 10340
spec 53 8874 1208
refl 10267
law 10343
subst 10341 9162 8874 10342 10344
subst 10271 10272 10260 10339 10345
* 8852 231
+ 10268 9189
= 10347 10348
* 8877 8
* 8877 5
+ 10351 9097
= 10350 10352
all 10353
spec 74 8874 1208
spec 10354 51 10355
spec 10349 2383 10356
subst 10259 10267 10260 10346 10357
subst 10259 10260 10213 10265 10358
refl 10256
law 10360
subst 10258 10250 10213 10359 10361
+ 1 10253
= 10254 10363
= 10252 1
* 51 2383
+ 4968 10366
* 51 2410
+ 4968 10368
= 10369 1
+ 51 10366
+ 51 10368
= 10372 231
spec 56 2383 1208
refl 10371
law 10375
subst 10373 10366 2383 10374 10376
+ 1 10368
= 10369 10378
refl 10367
law 10380
subst 10379 4968 51 5048 10381
subst 10370 10371 10207 10377 10382
* 51 231
+ 4968 55
= 10384 10385
spec 9665 51 9666
spec 10386 2383 10387
subst 10365 10367 10207 10383 10388
refl 10251
law 10390
subst 10364 10249 10207 10389 10391
subst 10255 10256 10214 10362 10392
* 10209 1
+ 55 9189
= 10394 10395
spec 2459 8874 2460
spec 10396 10207 10397
subst 10212 10251 10214 10393 10398
subst 10212 10214 10201 10248 10399
* 10206 417
* 10209 10190
= 10402 10394
= 10190 1
+ 2383 51
+ 1 2410
= 2412 10406
spec 15 2383 1208
spec 10407 51 10408
s 2383
+ 2410 51
= 1 10411
= 10411 1
+ 2383 0
s 10414
+ 2410 0
s 10416
= 10417 208
add0 2383
law 10419
refl 10415
law 10421
subst 10418 10414 2383 10420 10422
addS 2383 0
law 10424
subst 10413 10415 10410 10423 10425
refl 10405
law 10427
subst 10412 10405 10410 10426 10428
= 10190 208
refl 417
law 10431
subst 10430 70 2383 2426 10432
subst 10404 10410 10405 10429 10433
subst 10404 10405 10207 10409 10434
refl 10401
law 10436
subst 10403 417 10207 10435 10437
* 1 10190
= 10203 10439
= 10202 1
+ 8874 51
spec 10263 51 10264
s 8874
+ 8852 51
= 1 10445
= 10445 1
+ 8874 0
s 10448
+ 8852 0
s 10450
= 10451 208
add0 8874
law 10453
refl 10449
law 10455
subst 10452 10448 8874 10454 10456
addS 8874 0
law 10458
subst 10447 10449 10444 10457 10459
refl 10442
law 10461
subst 10446 10442 10444 10460 10462
= 10202 208
spec 2424 5 2425
refl 422
law 10466
subst 10464 69 8874 10465 10467
subst 10441 10444 10442 10463 10468
subst 10441 10442 10206 10443 10469
refl 423
law 10471
subst 10440 422 10206 10470 10472
subst 10205 10401 10208 10438 10473
subst 10205 10208 10201 10400 10474
subst 10204 423 10201 10475 10472
+ 10200 51
+ 2410 8852
+ 10215 10478
+ 10479 51
= 10480 1
+ 51 10199
+ 10198 10482
+ 10215 231
+ 51 10224
= 10484 10485
* 17 8880
+ 10487 8
+ 10487 1
+ 5 10489
= 10488 10490
all 10491
spec 34 10198 1208
spec 10492 51 10493
spec 10486 10199 10494
+ 10199 51
+ 10198 10496
+ 10478 51
+ 10215 10498
= 10499 10224
= 10498 1
+ 2383 10206
+ 2410 231
= 10503 10240
spec 10232 51 10233
spec 10504 8874 10505
+ 2383 10442
+ 2410 10445
= 10508 2412
refl 10507
law 10510
subst 10509 10442 10206 10443 10511
+ 10478 1
+ 2410 10261
= 10513 10514
+ 8875 5
+ 10516 1
= 10517 10228
all 10518
spec 23 2383 1208
spec 10519 8874 10520
spec 10515 51 10521
subst 10501 10507 10502 10512 10522
subst 10501 10502 10482 10506 10523
refl 10497
law 10525
subst 10500 10496 10482 10524 10526
+ 10479 1
+ 10215 10513
= 10528 10529
+ 10487 5
+ 10531 1
= 10532 10488
all 10533
spec 23 10198 1208
spec 10534 10199 10535
spec 10530 51 10536
subst 10481 10497 10483 10527 10537
subst 10481 10483 10201 10495 10538
s 10200
= 1 10480
+ 10200 0
s 10542
+ 10479 0
s 10544
= 10545 208
add0 10200
law 10547
refl 10543
law 10549
subst 10546 10542 10200 10548 10550
addS 10200 0
law 10552
subst 10481 10543 10540 10551 10553
refl 10477
law 10555
subst 10541 10477 10540 10554 10556
= 10194 208
= 10193 1
* 1 8874
+ 10560 5
+ 1 10561
* 17 10562
* 5 8852
+ 10564 17
+ 5 10565
* 127 10566
= 10567 1
* 17 10561
+ 70 10569
* 127 10565
+ 163 10571
= 10572 1
+ 2383 10569
+ 2410 10571
= 10575 2412
= 10571 1
* 17 10560
+ 10578 69
* 127 10564
+ 10580 363
= 10581 1
+ 10198 69
+ 10215 363
= 10584 10224
refl 10583
law 10586
subst 10585 69 8874 10465 10587
+ 1 363
= 10581 10589
= 10580 1
* 17 8874
* 1 10592
* 5 9553
= 10594 59
= 9553 1
* 8874 17
spec 10332 17 10333
* 69 17
= 9559 2423
refl 10599
law 10601
subst 10600 69 8874 10465 10602
= 1 9559
* 363 1
* 127 70
= 10605 10606
spec 9101 5 9102
spec 10607 17 10608
subst 10604 10599 10592 10609 10602
subst 10596 10599 10597 10603 10610
subst 10596 10597 10197 10598 10611
refl 10593
law 10613
subst 10595 10592 10197 10612 10614
* 2383 8874
spec 10313 8874 10314
* 70 8874
* 163 8852
= 10619 8853
refl 10618
law 10621
subst 10620 70 2383 2426 10622
= 1 10619
spec 10296 8874 10323
subst 10624 10618 10578 10625 10622
subst 10591 10618 10616 10623 10626
subst 10591 10616 10593 10617 10627
subst 10591 10593 10198 10615 10628
refl 10579
law 10630
subst 10590 10578 10198 10629 10631
subst 10582 10583 10213 10588 10632
+ 10564 1
* 127 10634
+ 10580 253
= 10635 10636
spec 9070 10560 9071
spec 10637 5 10638
subst 10577 10579 10213 10633 10639
refl 10574
law 10641
subst 10576 10569 10213 10640 10642
+ 1 10571
= 10572 10644
refl 10570
law 10646
subst 10645 70 2383 2426 10647
subst 10573 10574 10219 10643 10648
spec 9070 1 9071
spec 8275 10561 10650
subst 10568 10570 10219 10649 10651
subst 10568 10219 10200 10235 10652
= 10193 253
= 10192 1
+ 10561 1
+ 10565 5
= 10657 1
+ 10560 13
+ 10564 8
+ 5 10634
= 10660 10661
* 17 8877
+ 10663 8
+ 10663 1
+ 5 10665
= 10664 10666
all 10667
spec 34 10560 1208
spec 10668 1 10669
spec 10662 5 10670
+ 10560 8
+ 10564 18
= 10673 10634
refl 10672
law 10675
subst 10674 8 13 8455 10676
+ 10565 1
+ 10564 25
= 10678 10679
+ 10663 5
+ 10681 1
= 10682 10664
all 10683
spec 23 10560 1208
spec 10684 5 10685
spec 10680 1 10686
subst 10658 10672 10659 10677 10687
subst 10658 10659 10562 10671 10688
= 10192 13
= 10191 1
* 5 10207
* 17 10210
= 10693 1
+ 5 10560
spec 1434 10560 1435
* 5 2383
+ 2534 10697
* 17 2410
+ 8262 10699
= 10700 1
+ 5 10697
+ 17 10699
= 10703 25
= 10699 1
* 64 17
spec 9171 17 9172
* 59 17
* 69 127
= 10709 2423
refl 10708
law 10711
subst 10710 59 64 10289 10712
= 1 10709
spec 84 17 10299
subst 10714 10708 10697 10715 10712
subst 10705 10708 10706 10713 10716
subst 10705 10706 10560 10707 10717
refl 10702
law 10719
subst 10704 10697 10560 10718 10720
+ 1 10699
= 10700 10722
refl 10698
law 10724
subst 10723 2534 5 8285 10725
subst 10701 10702 10695 10721 10726
spec 8292 2383 8293
subst 10694 10698 10695 10727 10728
subst 10694 10695 10561 10696 10729
= 10191 70
refl 418
law 10732
subst 10731 417 10207 10435 10733
subst 10691 10692 10561 10730 10734
refl 419
law 10736
subst 10690 418 10561 10735 10737
subst 10655 10656 10562 10689 10738
refl 420
law 10740
subst 10654 419 10562 10739 10741
subst 10559 10563 10200 10653 10742
refl 421
law 10744
subst 10558 420 10200 10743 10745
subst 10195 10540 10477 10557 10746
subst 10195 10477 10201 10539 10747
subst 10195 10201 423 10476 10748
gen 10749
gen 10750
gen 10751
mp 427 10189 10752
intro 10753
* 4150 5
* 4783 1
s 10756
= 10755 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
= 58 379
imp 10765 89
all 10766
spec 6293 208 1208
spec 235 1 1208
mp 235 10768 10769
= 128 142
imp 10771 89
all 10772
imp 10773 89
imp 650 201
imp 6175 10775
spec 9843 17 9844
spec 10776 127 10777
+ 208 5
= 10779 17
spec 436 5 1208
+ 6 17
= 10782 1
+ 51 13
+ 183 5
= 1 10785
= 10785 1
+ 1350 5
= 10788 1
+ 51 18
= 10790 231
refl 9696
law 10792
subst 10791 8 13 8455 10793
+ 1350 1
= 10795 2292
spec 10244 5 10245
spec 10796 1 10797
subst 10789 9696 10784 10794 10798
= 10785 13
refl 7
law 10801
subst 10800 6 1171 1453 10802
subst 10787 10242 10784 10799 10803
subst 10786 7 10784 10804 10802
+ 231 5
spec 10244 1 10245
spec 10243 5 10807
= 10782 42
= 6 1
spec 15 1 1208
spec 14 51 10811
= 1 1431
= 1431 1
s 5057
= 1442 208
add0 1
law 10817
refl 10815
law 10819
subst 10816 5057 1 10818 10820
addS 1 0
law 10822
subst 10814 10815 208 10821 10823
refl 5075
law 10825
subst 10813 5075 208 10824 10826
subst 10810 5075 231 10812 10827
refl 10779
law 10829
subst 10809 208 231 10828 10830
subst 10783 10806 10784 10808 10831
subst 10783 10784 7 10805 10832
subst 10783 7 17 1208 10833
mp 10780 10781 10834
intro 10835
mp 438 10778 10836
mp 10774 10837 1208
mp 7607 10770 10838
* 6447 5
s 10112
= 10840 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
* 4150 1
* 4149 4149
* 4149 10850
s 10851
= 10849 10852
imp 10853 89
all 10854
= 231 4149
imp 10856 89
all 10857
imp 10858 89
spec 361 395 1208
= 231 583
imp 10861 89
all 10862
imp 10863 89
imp 244 10864
imp 7783 10865
spec 251 183 1208
spec 10866 379 10867
mp 7779 10868 7814
mp 6340 10869 1208
mp 10859 10860 10870
* 578 705
s 10872
* 10873 5
s 10097
= 10874 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
* 576 17
* 576 6446
* 10883 10884
+ 10885 5
* 6447 10886
= 10887 10841
imp 10888 89
all 10889
imp 10890 89
* 298 4149
* 1917 10892
+ 10893 1
spec 10880 10894 1208
* 4150 10894
* 4783 10893
s 10897
= 10896 10898
spec 10889 10893 1208
= 10887 1
* 4150 10893
+ 10902 10849
* 6447 10885
+ 10904 10840
= 10905 1
+ 10902 10852
* 6446 6446
* 6446 10908
s 10909
+ 10904 10910
= 10911 1
* 528 10893
s 10913
+ 10902 10914
* 4721 10885
s 10916
+ 10904 10917
= 10918 1
+ 4150 528
* 10920 10893
s 10921
+ 6447 4721
* 10923 10885
s 10924
* 1 10885
s 10926
= 10925 10927
= 1 4812
= 4812 1
+ 298 183
* 10931 527
s 10932
+ 576 298
* 10934 534
s 10935
= 10936 1
+ 4149 528
s 10938
= 1 10923
+ 6447 1
+ 6446 1
s 10942
= 10941 10943
spec 11 4149 1208
spec 10944 528 10945
refl 10920
law 10947
subst 10940 10920 10939 10946 10948
= 10936 208
* 10934 1
+ 586 303
= 10951 10952
+ 578 5
* 10954 1
+ 2848 59
= 10955 10956
all 10957
spec 80 298 1208
spec 10958 183 10959
spec 10953 527 10960
refl 10933
law 10962
subst 10950 10932 10938 10961 10963
subst 10937 10939 10920 10949 10964
* 1 534
s 10966
= 4812 10967
+ 298 17
s 10969
= 1 10934
addS 298 17
law 10972
refl 10931
law 10974
subst 10971 10931 10970 10973 10975
= 578 208
+ 576 127
= 1 10978
refl 10969
law 10980
subst 10979 10969 142 1208 10981
refl 576
law 10983
subst 10977 142 10969 10982 10984
subst 8424 10970 10931 10976 10985
refl 4783
law 10987
subst 10968 576 10931 10986 10988
subst 10930 10933 10920 10965 10989
subst 10929 4783 10920 10990 10988
refl 10922
law 10992
subst 10928 10920 4783 10991 10993
+ 10902 10913
s 10995
+ 10904 10916
s 10997
= 10998 208
= 1 10924
* 10923 1
* 6447 1
* 4721 1
+ 11002 11003
= 11001 11004
+ 10873 5
* 11006 1
* 10873 1
+ 11008 59
= 11007 11009
all 11010
spec 80 4150 1208
spec 11011 528 11012
spec 11005 10893 11013
refl 10921
law 11015
subst 11000 10921 10995 11014 11016
refl 10996
law 11018
subst 10999 10995 10921 11017 11019
addS 10902 10913
law 11021
subst 10919 10996 10922 11020 11022
subst 10919 10922 10898 10994 11023
+ 10904 208
= 10911 11025
= 1 10916
= 10916 1
* 183 1917
* 527 10892
* 11029 11030
* 534 10884
* 1 11032
= 11033 10909
* 298 10883
= 1 11035
= 11035 1
* 298 806
* 576 3900
= 11039 586
refl 11038
law 11041
subst 11040 806 527 1208 11042
+ 10564 2410
+ 8874 11044
+ 5 11045
= 1 11039
= 11039 1
+ 5 8874
* 1380 11049
* 2468 8857
= 11051 1
+ 11049 11044
+ 8857 1
+ 17 10261
= 11054 11055
spec 2316 8874 2317
spec 11056 11044 11057
* 51 11049
* 127 11049
+ 11059 11060
* 51 8857
* 142 8857
+ 11062 11063
= 11064 1
+ 11049 11060
+ 8857 11063
= 11067 11054
= 11063 1
+ 2410 10564
+ 1 8875
= 10229 11071
spec 15 2410 1208
spec 11072 10564 11073
* 127 8874
+ 163 11075
* 142 8852
+ 161 11077
= 11078 1
+ 2410 11075
+ 8875 11077
= 11081 10229
= 11077 1
* 5 363
* 17 8846
= 11085 70
refl 11084
law 11087
subst 11086 363 8852 9259 11088
* 2410 17
* 8875 1
* 17 1243
= 11091 11092
spec 10297 127 10298
spec 11093 17 11094
* 163 17
* 161 127
= 11097 2423
refl 11096
law 11099
subst 11098 163 2410 9594 11100
= 1 11097
* 161 1
* 142 70
= 11103 11104
spec 9569 5 9570
spec 11105 17 11106
subst 11102 11096 11075 11107 11100
subst 11083 11096 11090 11101 11108
subst 11083 11090 11084 11095 11109
subst 11083 11084 10564 11089 11110
refl 11080
law 11112
subst 11082 11075 10564 11111 11113
+ 1 11077
= 11078 11115
refl 11076
law 11117
subst 11116 163 2410 9594 11118
subst 11079 11080 11070 11114 11119
* 142 25
+ 161 1243
= 11121 11122
* 379 8
+ 2406 1322
= 11124 11125
all 11126
spec 74 127 1208
spec 11127 5 11128
spec 11123 8874 11129
subst 11069 11076 11070 11120 11130
subst 11069 11070 11044 11074 11131
refl 11066
law 11133
subst 11068 11060 11044 11132 11134
+ 1 11063
= 11064 11136
= 11062 1
* 51 8874
+ 787 11139
+ 2978 9640
= 11141 1
+ 5 11139
+ 17 9640
= 11144 25
spec 56 8874 1208
refl 11143
law 11147
subst 11145 11139 8874 11146 11148
+ 1 9640
= 11141 11150
refl 11140
law 11152
subst 11151 787 5 9654 11153
subst 11142 11143 11049 11149 11154
spec 9661 8874 9667
subst 11138 11140 11049 11155 11156
refl 11061
law 11158
subst 11137 11059 11049 11157 11159
subst 11065 11066 11053 11135 11160
spec 9762 11049 9763
subst 11052 11061 11053 11161 11162
subst 11052 11053 11046 11058 11163
* 1380 806
* 2468 3900
= 11166 9760
= 3900 1
* 1350 5
* 1380 17
= 11170 1
+ 787 69
+ 2978 363
= 11173 1
+ 5 69
+ 17 363
= 11176 25
refl 11175
law 11178
subst 11177 69 8874 10465 11179
= 11173 10589
refl 11172
law 11182
subst 11181 787 5 9654 11183
subst 11174 11175 11049 11180 11184
= 9741 9744
spec 2459 17 2460
spec 11186 5 11187
subst 11171 11172 11049 11185 11188
= 3900 2383
refl 806
law 11191
subst 11190 183 1350 1376 11192
subst 11168 11169 11049 11189 11193
refl 11165
law 11195
subst 11167 806 11049 11194 11196
* 1 3900
= 11039 11198
subst 11199 298 1380 9231 11042
subst 11048 11165 11050 11197 11200
subst 11048 11050 11046 11164 11201
subst 11047 11038 11046 11202 11042
+ 5 2410
* 1350 11204
+ 17 8875
* 1380 11206
= 11207 1
+ 8874 10564
+ 11204 11209
+ 8852 10663
+ 11206 11211
= 11212 1
+ 2410 11209
+ 5 11214
+ 8875 11211
+ 17 11216
= 11217 25
= 11216 1
+ 8874 11070
+ 8875 10663
+ 8852 11221
= 11222 10261
refl 11220
law 11224
subst 11223 11070 11044 11074 11225
+ 8875 10261
+ 8852 10229
= 11227 11228
+ 8984 8
+ 8984 1
+ 5 11231
= 11230 11232
all 11233
spec 34 2410 1208
spec 11234 8874 11235
spec 11229 10564 11236
subst 11219 11220 11045 11226 11237
refl 11215
law 11239
subst 11218 11214 11045 11238 11240
+ 11206 1
+ 17 10229
= 11242 11243
spec 2316 2410 2317
spec 11244 11209 11245
subst 11213 11215 11046 11241 11246
* 51 11204
* 17 11204
+ 11248 11249
* 51 11206
* 127 11206
+ 11251 11252
= 11253 1
+ 11204 11249
+ 11206 11252
= 11256 11242
= 11252 1
+ 69 10699
* 127 8875
+ 363 11260
= 11261 1
+ 8874 10699
+ 8852 11260
= 11264 10261
= 11260 1
* 8874 127
spec 10332 127 10333
* 363 142
= 11269 2384
refl 10709
law 11271
subst 11270 69 8874 10465 11272
= 1 11269
spec 10607 127 10608
subst 11274 10709 10699 11275 11272
subst 11266 10709 11267 11273 11276
subst 11266 11267 10564 11268 11277
refl 11263
law 11279
subst 11265 10699 10564 11278 11280
+ 1 11260
= 11261 11282
refl 11259
law 11284
subst 11283 69 8874 10465 11285
subst 11262 11263 11209 11281 11286
* 127 25
+ 363 253
= 11288 11289
spec 9070 5 9071
spec 11290 2410 11291
subst 11258 11259 11209 11287 11292
refl 11255
law 11294
subst 11257 11249 11209 11293 11295
+ 1 11252
= 11253 11297
= 11251 1
+ 787 10368
* 51 8875
+ 2978 11301
= 11302 1
+ 5 10368
+ 17 11301
= 11305 25
spec 56 2410 1208
refl 11304
law 11308
subst 11306 10368 2410 11307 11309
+ 1 11301
= 11302 11311
refl 11300
law 11313
subst 11312 787 5 9654 11314
subst 11303 11304 11204 11310 11315
spec 9661 2410 9667
subst 11299 11300 11204 11316 11317
refl 11250
law 11319
subst 11298 11248 11204 11318 11320
subst 11254 11255 11210 11296 11321
spec 11186 11204 11187
subst 11208 11250 11210 11322 11323
subst 11208 11210 11046 11247 11324
* 1350 1917
* 1380 10883
= 11327 9741
= 10883 1
* 1380 5
* 2468 17
= 11331 1
+ 787 163
+ 2978 161
= 11334 1
+ 5 163
+ 17 161
= 11337 25
refl 11336
law 11339
subst 11338 163 2410 9594 11340
+ 1 161
= 11334 11342
refl 11333
law 11344
subst 11343 787 5 9654 11345
subst 11335 11336 11204 11341 11346
spec 9762 5 9763
subst 11332 11333 11204 11347 11348
= 10883 2383
refl 1917
law 11351
subst 11350 298 1380 9231 11352
subst 11329 11330 11204 11349 11353
refl 11326
law 11355
subst 11328 1917 11204 11354 11356
* 1 10883
= 11035 11358
refl 11029
law 11360
subst 11359 183 1350 1376 11361
subst 11037 11326 11205 11357 11362
subst 11037 11205 11046 11325 11363
subst 11037 11046 11038 11203 11364
subst 11037 11038 4149 11043 11365
subst 11036 11029 4149 11366 11361
* 6446 1
= 11368 10909
= 1 11032
= 11032 1
* 527 298
* 11372 4149
* 534 576
* 11374 6446
* 1 6446
= 11375 11376
= 5456 10966
spec 66 527 1208
spec 11378 298 11379
refl 11373
law 11381
subst 11377 11372 4149 11380 11382
= 1 11375
* 11374 1
* 534 586
= 11385 11386
* 705 5
* 11388 1
* 705 59
= 11389 11390
all 11391
spec 86 527 1208
spec 11392 298 11393
spec 11387 4149 11394
subst 11384 11373 11030 11395 11382
subst 11371 11373 10850 11383 11396
refl 11030
law 11398
subst 11370 11030 10850 11397 11399
refl 10851
law 11401
subst 11369 10850 11030 11400 11402
subst 11034 4149 11029 11367 11403
* 10883 1
* 4721 11405
* 11035 5456
= 11406 11407
* 4767 59
* 705 1
* 583 11410
= 11409 11411
all 11412
* 2861 59
* 979 70
= 11414 11415
all 11416
all 11417
spec 369 183 1208
spec 11418 527 11419
spec 11413 1917 11420
spec 11408 10892 11421
subst 11028 11031 10851 11404 11422
refl 10913
law 11424
subst 11027 10913 10851 11423 11425
refl 10907
law 11427
subst 11026 10851 10913 11426 11428
subst 10912 10915 10898 11024 11429
+ 10904 1
= 10905 11431
refl 10903
law 11433
subst 11432 10849 10852 1208 11434
subst 10906 10907 10898 11430 11435
+ 10885 1
* 6447 11437
+ 10904 11002
= 11438 11439
* 10873 8
+ 10874 11008
= 11441 11442
all 11443
spec 74 4150 1208
spec 11444 10893 11445
spec 11440 1 11446
subst 10901 10903 10898 11436 11447
mp 10899 10900 11448
intro 11449
mp 10891 10895 11450
intro 11451
mp 10882 1208 11452
intro 11453
gen 11454
mp 10855 10871 11455
intro 11456
dne 11457
mp 10848 1208 11458
intro 11459
gen 11460
mp 10767 10839 11461
intro 11462
dne 11463
mp 10764 1208 11464
intro 11465
gen 11466
mp 393 1208 11467
intro 11468
dne 11469
intro 11470
intro 11471
intro 11472
intro 11473
gen 11474
gen 11475
gen 11476
gen 11477
mp 416 10754 11478
intro 11479
* 8846 69
= 11481 1
* 127 83
* 127 69
* 142 11484
= 11485 1
* 127 9170
* 161 163
= 1 11488
spec 11105 70 11106
refl 365
law 11491
subst 11489 365 11487 11490 11492
= 11485 1243
= 11484 1
* 17 163
= 1 11496
= 11496 1
= 11496 70
refl 9170
law 11500
subst 11499 70 2383 2426 11501
subst 11498 10697 10560 10718 11502
subst 11497 9170 10560 11503 11501
* 17 64
= 11075 1
* 1 69
= 11084 59
refl 11507
law 11509
subst 11508 69 8874 10465 11510
* 2383 5
spec 10313 5 10314
* 70 5
= 11096 2383
refl 11514
law 11516
subst 11515 70 2383 2426 11517
= 1 11096
spec 10296 5 10323
subst 11519 11514 11505 11520 11517
subst 11506 11514 11512 11518 11521
subst 11506 11512 11507 11513 11522
subst 11506 11507 10560 11511 11523
= 11484 253
refl 83
law 11526
subst 11525 59 64 10289 11527
subst 11495 11505 10560 11524 11528
subst 11495 10560 9170 11504 11529
refl 11483
law 11531
subst 11494 83 9170 11530 11532
subst 11486 11487 365 11493 11533
spec 9568 59 9571
subst 11482 11483 365 11534 11535
gen 11536
gen 11537
gen 11538
gen 11539
mp 370 11480 11540
intro 11541
spec 352 1 1208
mp 244 11543 1208
* 17 10196
s 11545
= 1006 11546
imp 11547 89
all 11548
imp 11549 89
s 59
* 6 11551
= 11552 356
spec 11548 11551 1208
s 64
* 208 11555
* 1 1
* 1 11557
s 11558
= 11556 11559
subst 2376 5 208 1208 2378
* 6 5
s 11562
* 4398 11563
= 11564 1
+ 11557 11558
+ 11557 11566
+ 11557 11567
+ 1 11568
+ 1 11569
+ 1 11570
+ 51 11571
+ 51 11572
* 208 208
* 208 11574
s 11575
* 6 6
* 6 11577
s 11578
= 1 11579
= 11579 1
+ 11572 51
+ 354 355
+ 354 11583
+ 354 11584
+ 5 11585
+ 5 11586
+ 5 11587
+ 51 11588
+ 11589 51
= 11590 1
+ 11571 51
+ 51 11592
+ 11588 51
+ 51 11594
= 11595 231
= 11594 1
+ 51 11570
+ 1 11598
spec 9697 11570 9699
+ 11570 51
+ 1 11601
+ 11587 51
+ 5 11603
= 11604 8
= 11603 1
+ 51 11569
+ 1 11607
spec 9697 11569 9699
+ 11569 51
+ 1 11610
+ 11586 51
+ 5 11612
= 11613 8
= 11612 1
+ 51 11568
+ 1 11616
spec 9697 11568 9699
+ 11568 51
+ 1 11619
+ 11585 51
+ 5 11621
= 11622 8
= 11621 1
+ 51 11567
+ 11557 11625
+ 354 231
+ 354 1
+ 51 11628
= 11627 11629
+ 10196 8
+ 10196 1
+ 5 11632
= 11631 11633
all 11634
spec 34 11557 1208
spec 11635 51 11636
spec 11630 11567 11637
+ 11567 51
+ 11557 11639
+ 11584 51
+ 354 11641
= 11642 11628
= 11641 1
+ 51 11566
+ 11557 11645
spec 11630 11566 11637
+ 11566 51
+ 11557 11648
+ 11583 51
+ 354 11650
= 11651 11628
= 11650 1
+ 51 11558
+ 11557 11654
spec 11630 11558 11637
+ 11558 51
+ 11557 11657
+ 355 51
+ 354 11659
= 11660 11628
+ 355 1
+ 1 355
= 11662 11663
spec 15 11558 1208
spec 11664 51 11665
refl 11658
law 11667
subst 11661 11657 11654 11666 11668
+ 11583 1
+ 354 11662
= 11670 11671
+ 10196 5
+ 11673 1
= 11674 11631
all 11675
spec 23 11557 1208
spec 11676 11558 11677
spec 11672 51 11678
subst 11653 11658 11655 11669 11679
subst 11653 11655 11645 11656 11680
refl 11649
law 11682
subst 11652 11648 11645 11681 11683
+ 11584 1
+ 354 11670
= 11685 11686
spec 11676 11566 11677
spec 11687 51 11688
subst 11644 11649 11646 11684 11689
subst 11644 11646 11625 11647 11690
refl 11640
law 11692
subst 11643 11639 11625 11691 11693
+ 11585 1
+ 354 11685
= 11695 11696
spec 11676 11567 11677
spec 11697 51 11698
subst 11624 11640 11626 11694 11699
subst 11624 11626 11616 11638 11700
refl 11620
law 11702
subst 11623 11619 11616 11701 11703
+ 11586 1
+ 5 11695
= 11705 11706
spec 22 11568 8209
spec 11707 51 11708
subst 11615 11620 11617 11704 11709
subst 11615 11617 11607 11618 11710
refl 11611
law 11712
subst 11614 11610 11607 11711 11713
+ 11587 1
+ 5 11705
= 11715 11716
spec 22 11569 8209
spec 11717 51 11718
subst 11606 11611 11608 11714 11719
subst 11606 11608 11598 11609 11720
refl 11602
law 11722
subst 11605 11601 11598 11721 11723
+ 11588 1
+ 5 11715
= 11725 11726
spec 22 11570 8209
spec 11727 51 11728
subst 11597 11602 11599 11724 11729
subst 11597 11599 11572 11600 11730
refl 11593
law 11732
subst 11596 11592 11572 11731 11733
+ 11589 1
+ 51 11725
= 11735 11736
spec 10244 11571 10245
spec 11737 51 11738
subst 11591 11593 11573 11734 11739
s 11572
= 1 11590
+ 11572 0
s 11743
+ 11589 0
s 11745
= 11746 208
add0 11572
law 11748
refl 11744
law 11750
subst 11747 11743 11572 11749 11751
addS 11572 0
law 11753
subst 11591 11744 11741 11752 11754
refl 11582
law 11756
subst 11742 11582 11741 11755 11757
= 11579 208
= 11578 1
+ 1 11557
+ 1 11761
+ 51 11762
* 231 11763
+ 5 354
+ 5 11765
+ 51 11766
* 1171 11767
= 11768 1
+ 1 11567
+ 11763 11770
+ 5 11584
+ 11767 11772
= 11773 1
+ 11762 11770
+ 51 11775
+ 11766 11772
+ 51 11777
= 11778 231
= 11777 1
+ 11761 11770
+ 1 11781
+ 11765 11772
+ 5 11783
= 11784 8
= 11783 1
+ 11557 11770
+ 1 11787
+ 354 11772
+ 5 11789
= 11790 8
+ 354 8
+ 5 11628
= 11792 11793
spec 11635 1 11636
spec 11794 11567 11795
refl 11788
law 11797
subst 11791 11787 11569 11796 11798
+ 11765 1
= 11800 11793
spec 22 11557 8209
spec 11801 11770 11802
subst 11786 11788 11570 11799 11803
refl 11782
law 11805
subst 11785 11781 11570 11804 11806
+ 11766 1
+ 5 11800
= 11808 11809
spec 22 11761 8209
spec 11810 11770 11811
subst 11780 11782 11571 11807 11812
refl 11776
law 11814
subst 11779 11775 11571 11813 11815
+ 11767 1
+ 51 11808
= 11817 11818
spec 10244 11762 10245
spec 11819 11770 11820
subst 11774 11776 11572 11816 11821
* 51 11763
* 1 11763
+ 11823 11824
* 51 11767
* 5 11767
+ 11826 11827
= 11828 1
+ 11763 11824
+ 11767 11827
= 11831 11817
= 11827 1
* 1 11762
+ 52 11834
* 5 11766
+ 2534 11836
= 11837 1
+ 1 11834
+ 5 11836
= 11840 8
= 11836 1
* 1 11761
+ 11557 11843
* 5 11765
+ 354 11845
= 11846 11628
* 5 8
+ 354 59
= 11848 11849
spec 73 1 2544
spec 11850 11557 11851
refl 11844
law 11853
subst 11847 11843 11566 11852 11854
spec 11850 11761 11851
subst 11842 11844 11567 11855 11856
refl 11839
law 11858
subst 11841 11834 11567 11857 11859
+ 1 11836
= 11837 11861
refl 11835
law 11863
subst 11862 52 1 2552 11864
subst 11838 11839 11770 11860 11865
spec 2559 11762 2560
subst 11833 11835 11770 11866 11867
refl 11830
law 11869
subst 11832 11824 11770 11868 11870
+ 1 11827
= 11828 11872
= 11826 1
* 51 11762
+ 4968 11875
* 51 11766
+ 4968 11877
= 11878 1
+ 51 11875
+ 51 11877
= 11881 231
= 11877 1
* 51 11761
+ 55 11884
* 51 11765
+ 787 11886
= 11887 1
+ 1 11884
+ 5 11886
= 11890 8
= 11886 1
* 51 11557
+ 55 11893
* 51 354
+ 787 11895
= 11896 1
+ 1 11893
+ 5 11895
= 11899 8
spec 56 11557 1208
refl 11898
law 11902
subst 11900 11893 11557 11901 11903
+ 1 11895
= 11896 11905
refl 11894
law 11907
subst 11906 55 1 2448 11908
subst 11897 11898 11761 11904 11909
spec 9665 1 9666
spec 9664 11557 11911
subst 11892 11894 11761 11910 11912
refl 11889
law 11914
subst 11891 11884 11761 11913 11915
+ 1 11886
= 11887 11917
refl 11885
law 11919
subst 11918 55 1 2448 11920
subst 11888 11889 11762 11916 11921
spec 9664 11761 11911
subst 11883 11885 11762 11922 11923
refl 11880
law 11925
subst 11882 11875 11762 11924 11926
+ 1 11877
= 11878 11928
refl 11876
law 11930
subst 11929 4968 51 5048 11931
subst 11879 11880 11763 11927 11932
spec 10386 11762 10387
subst 11874 11876 11763 11933 11934
refl 11825
law 11936
subst 11873 11823 11763 11935 11937
subst 11829 11830 11771 11871 11938
spec 2459 1 2460
spec 2458 11763 11940
subst 11769 11825 11771 11939 11941
subst 11769 11771 11572 11822 11942
* 231 11574
* 1171 11577
= 11945 2456
= 11577 1
* 231 231
* 1171 1171
= 11949 1
+ 231 11761
spec 10243 11761 10807
* 1 231
+ 10384 11953
* 51 1171
* 5 1171
+ 11955 11956
= 11957 1
+ 231 11953
+ 1171 11956
= 11960 10242
= 11956 1
+ 52 11557
+ 2534 354
+ 1 354
= 11964 11965
refl 11963
law 11967
subst 11966 52 1 2552 11968
spec 2559 1 2560
subst 11962 11963 11761 11969 11970
refl 11959
law 11972
subst 11961 11953 11761 11971 11973
+ 1 11956
= 11957 11975
= 11955 1
+ 4968 787
= 11978 1
+ 51 55
+ 51 787
= 11981 231
refl 11980
law 11983
subst 11982 55 1 2448 11984
+ 1 787
= 11978 11986
refl 10385
law 11988
subst 11987 4968 51 5048 11989
subst 11979 11980 231 11985 11990
spec 10386 1 10387
subst 11977 10385 231 11991 11992
refl 11954
law 11994
subst 11976 10384 231 11993 11995
subst 11958 11959 11951 11974 11996
spec 2458 231 11940
subst 11950 11954 11951 11997 11998
subst 11950 11951 11763 11952 11999
* 231 208
* 1171 6
= 12002 2456
refl 12001
law 12004
subst 12003 208 231 10828 12005
* 1 6
= 11577 12007
refl 11574
law 12009
subst 12008 208 231 10828 12010
subst 11947 12001 11948 12006 12011
subst 11947 11948 11763 12000 12012
refl 11944
law 12014
subst 11946 11574 11763 12013 12015
* 1 11577
= 11578 12017
refl 11575
law 12019
subst 12018 208 231 10828 12020
subst 11760 11944 11764 12016 12021
subst 11760 11764 11572 11943 12022
refl 11576
law 12024
subst 11759 11575 11572 12023 12025
subst 11581 11741 11582 11758 12026
subst 11581 11582 11573 11740 12027
subst 11580 11576 11573 12028 12025
+ 51 231
+ 51 11761
* 12030 12031
+ 51 1171
+ 51 11765
* 12033 12034
= 12035 1
+ 1 11770
+ 51 12037
+ 12031 12038
+ 5 11772
+ 51 12040
+ 12034 12041
= 12042 1
+ 11761 12038
+ 51 12044
+ 11765 12041
+ 51 12046
= 12047 231
= 12046 1
+ 11557 12038
+ 1 12050
+ 354 12041
+ 5 12052
= 12053 8
= 12052 1
+ 11557 12037
+ 51 12056
+ 354 12040
+ 51 12058
= 12059 231
= 12058 1
spec 11794 11770 11795
subst 12061 11788 11570 11799 12062
refl 12057
law 12064
subst 12060 12056 11570 12063 12065
spec 11630 12037 11637
subst 12055 12057 11598 12066 12067
refl 12051
law 12069
subst 12054 12050 11598 12068 12070
spec 11801 12038 11802
subst 12049 12051 11599 12071 12072
subst 12049 11599 11572 11600 12073
refl 12045
law 12075
subst 12048 12044 11572 12074 12076
+ 12034 1
+ 51 11800
= 12078 12079
spec 10244 11761 10245
spec 12080 12038 12081
subst 12043 12045 11573 12077 12082
* 51 12031
* 231 12031
+ 12084 12085
* 51 12034
* 1171 12034
+ 12087 12088
= 12089 1
+ 12031 12085
+ 12034 12088
= 12092 12078
= 12088 1
+ 1 11566
+ 12031 12095
+ 5 11583
+ 12034 12097
= 12098 1
+ 11761 12095
+ 51 12100
+ 11765 12097
+ 51 12102
= 12103 231
= 12102 1
+ 11557 12095
+ 1 12106
+ 354 12097
+ 5 12108
= 12109 8
spec 11794 11566 11795
refl 12107
law 12112
subst 12110 12106 11770 12111 12113
spec 11801 12095 11802
subst 12105 12107 12037 12114 12115
refl 12101
law 12117
subst 12104 12100 12037 12116 12118
spec 12080 12095 12081
subst 12099 12101 12038 12119 12120
* 1 12031
+ 12084 12122
* 5 12034
+ 12087 12124
= 12125 1
+ 12031 12122
+ 12034 12124
= 12128 12078
= 12124 1
+ 52 11843
+ 2534 11845
= 12132 1
+ 1 11843
+ 5 11845
= 12135 8
refl 12134
law 12137
subst 12136 11843 11566 11852 12138
+ 1 11845
= 12132 12140
refl 12131
law 12142
subst 12141 52 1 2552 12143
subst 12133 12134 12095 12139 12144
spec 2559 11761 2560
subst 12130 12131 12095 12145 12146
refl 12127
law 12148
subst 12129 12122 12095 12147 12149
+ 1 12124
= 12125 12151
= 12087 1
+ 4968 11884
+ 4968 11886
= 12155 1
+ 51 11884
+ 51 11886
= 12158 231
refl 12157
law 12160
subst 12159 11884 11761 11913 12161
= 12155 11917
refl 12154
law 12164
subst 12163 4968 51 5048 12165
subst 12156 12157 12031 12162 12166
spec 10386 11761 10387
subst 12153 12154 12031 12167 12168
refl 12123
law 12170
subst 12152 12084 12031 12169 12171
subst 12126 12127 12096 12150 12172
spec 2458 12031 11940
subst 12094 12123 12096 12173 12174
subst 12094 12096 12038 12121 12175
refl 12091
law 12177
subst 12093 12085 12038 12176 12178
+ 1 12088
= 12089 12180
refl 12086
law 12182
subst 12181 12084 12031 12169 12183
subst 12090 12091 12039 12179 12184
* 12033 1
+ 55 2456
= 12186 12187
spec 2459 231 2460
spec 12188 12031 12189
subst 12036 12086 12039 12185 12190
subst 12036 12039 11573 12083 12191
* 208 1
s 12193
* 12030 12194
* 12033 11563
= 12196 12186
= 11563 1
+ 11761 51
+ 11765 51
= 12200 1
+ 51 11557
+ 1 12202
spec 9697 11557 9699
+ 11557 51
+ 1 12205
+ 354 51
+ 5 12207
= 12208 8
= 11628 11965
spec 15 11557 1208
spec 12210 51 12211
refl 12206
law 12213
subst 12209 12205 12202 12212 12214
spec 11801 51 11802
subst 12201 12206 12203 12215 12216
subst 12201 12203 12031 12204 12217
s 11761
= 1 12200
+ 11761 0
s 12221
+ 11765 0
s 12223
= 12224 208
add0 11761
law 12226
refl 12222
law 12228
subst 12225 12221 11761 12227 12229
addS 11761 0
law 12231
subst 12201 12222 12219 12230 12232
refl 12199
law 12234
subst 12220 12199 12219 12233 12235
= 11563 208
= 11562 1
* 231 1
* 1171 5
= 12240 1
+ 55 11557
+ 787 354
= 12243 11965
refl 12242
law 12245
subst 12244 55 1 2448 12246
spec 2458 1 11940
subst 12241 12242 11761 12247 12248
= 11562 64
refl 12193
law 12251
subst 12250 208 231 10828 12252
subst 12238 12239 11761 12249 12253
refl 12194
law 12255
subst 12237 12193 11761 12254 12256
subst 12198 12219 12199 12236 12257
subst 12198 12199 12031 12218 12258
refl 12195
law 12260
subst 12197 12194 12031 12259 12261
* 1 11563
= 11564 12263
s 208
= 4398 1
+ 231 51
+ 1171 51
= 12268 1
+ 51 5075
+ 51 1431
= 12271 231
refl 12270
law 12273
subst 12272 5075 231 10812 12274
spec 10243 51 10807
subst 12269 12270 12030 12275 12276
s 231
= 1 12268
+ 231 0
s 12280
+ 1171 0
s 12282
= 12283 208
add0 231
law 12285
refl 12281
law 12287
subst 12284 12280 231 12286 12288
addS 231 0
law 12290
subst 12269 12281 12278 12289 12291
refl 12267
law 12293
subst 12279 12267 12278 12292 12294
= 4398 208
refl 12265
law 12297
subst 12296 208 231 10828 12298
subst 12266 12278 12267 12295 12299
subst 12266 12267 12030 12277 12300
* 12265 12194
refl 12302
law 12303
subst 12264 12265 12030 12301 12304
subst 11565 12195 12032 12262 12305
subst 11565 12032 11573 12192 12306
subst 11565 11573 11576 12029 12307
subst 11560 208 5 11561 12308
mp 11553 11554 12309
intro 12310
mp 11550 1208 12311
intro 12312
gen 12313
mp 211 11544 12314
intro 12315
dne 12316
intro 12317
gen 12318
mp 362 11542 12319
intro 12320
spec 213 1 1208
imp 244 1235
spec 204 0 1208
spec 12323 1 12324
mp 244 12325 1208
mp 1234 12326 5560
intro 12327
mp 207 12322 12328
intro 12329
gen 12330
mp 353 12321 12331
intro 12332
imp 331 89
all 12334
= 6840 17
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 631 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
* 208 5
spec 315 12346 1208
spec 12345 17 12347
imp 639 89
all 12349
imp 12350 89
spec 12349 1 1208
imp 6847 639
* 396 1
+ 12354 5
= 12355 527
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 3865 12360
imp 12361 89
imp 12362 3874
all 12363
= 324 534
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 322 12369
imp 12370 89
= 534 333
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 322 12376
imp 12377 89
imp 12371 12378
all 12379
all 12380
spec 344 127 1208
spec 12381 17 12382
spec 12364 5 12383
spec 12353 1 12384
mp 331 12385 1208
mp 340 12352 12386
intro 12387
mp 12351 1208 12388
intro 12389
gen 12390
mp 12335 12348 12391
intro 12392
dne 12393
gen 12394
gen 12395
gen 12396
mp 351 12333 12397
intro 12398
mp 330 1208 6986
intro 12400
dne 12401
mp 322 1208 12402
mp 328 1208 1208
intro 12404
intro 12405
mp 330 1208 12406
intro 12407
dne 12408
spec 479 1 1208
= 379 1
= 1 6999
subst 12412 324 142 1208 7010
subst 12411 324 333 7011 12413
mp 334 12410 12414
intro 12415
mp 481 1208 12416
intro 12417
gen 12418
mp 327 12409 12419
intro 12420
dne 12421
mp 337 12403 12422
intro 12423
intro 12424
gen 12425
gen 12426
gen 12427
gen 12428
mp 345 12399 12429
intro 12430
= 304 183
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 302 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 314 12441
all 12442
= 7 183
imp 12444 89
all 12445
imp 12446 89
+ 1006 5
= 12448 0
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12447 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
ind 314
+ 58 0
= 12460 0
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 235 12465
imp 12466 89
spec 12456 0 1208
mp 235 1208 10769
* 208 0
+ 12470 0
= 12471 0
spec 12462 0 1208
* 6 0
+ 12474 0
= 12475 1
mul0 208
law 12477
add0 12470
law 12479
subst 12476 12470 0 12478 12480
mp 12472 12473 12481
intro 12482
mp 12464 12469 12483
intro 12484
mp 12467 12468 12485
intro 12486
mp 12458 12459 12487
+ 586 5
= 12489 298
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 9865 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
mp 308 1208 1208
intro 12500
intro 12501
mp 310 1208 12502
intro 12503
dne 12504
+ 2848 5
= 12506 576
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
imp 9956 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
= 6 298
imp 12517 89
= 4089 576
imp 12519 89
all 12520
imp 12521 89
+ 586 183
= 12523 298
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 12522 12528
imp 12529 89
spec 12514 6 1208
imp 1432 89
= 4094 5
imp 12533 89
all 12534
imp 12535 89
imp 12532 12536
imp 3425 12537
spec 225 6 1208
spec 12538 298 12539
mp 6196 12540 1208
mp 12518 12541 1208
mp 12522 1208 12542
+ 303 6
= 12544 183
spec 12525 1 1208
+ 583 183
= 12547 1
s 304
s 7032
= 12550 208
refl 12549
law 12552
subst 12551 304 17 1208 12553
addS 303 5
law 12555
subst 12548 12549 183 12554 12556
mp 12545 12546 12557
intro 12558
mp 12527 12543 12559
intro 12560
mp 12530 12531 12561
intro 12562
mp 12516 1208 12563
intro 12564
+ 586 0
= 12566 298
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 7783 12571
imp 12572 89
spec 12514 0 1208
spec 235 127 1208
mp 7783 1208 12575
* 298 208
+ 12577 0
= 12578 183
spec 12568 208 1208
+ 7469 0
= 12581 1
+ 303 298
= 7310 1
+ 64 1
+ 64 183
= 12585 12586
= 1 576
= 1 183
refl 6
law 12590
subst 12589 6 298 1208 12591
refl 298
law 12593
subst 12588 298 6 12592 12594
+ 58 6
refl 12596
law 12597
subst 12587 6 298 12595 12598
subst 12584 12544 183 12557 12599
mulS 298 1
law 12601
add0 12577
law 12603
subst 12582 12577 12583 12602 12604
subst 12582 12583 183 12600 12605
mp 12579 12580 12606
intro 12607
mp 12570 12576 12608
intro 12609
mp 12573 12574 12610
intro 12611
mp 12516 1208 12612
intro 12613
mp 12518 12565 12614
intro 12615
dne 12616
mp 12516 1208 12617
intro 12618
gen 12619
mp 307 12505 12620
intro 12621
dne 12622
intro 12623
mp 310 1208 7200
intro 12625
dne 12626
mp 302 12624 12627
mp 12499 1208 12628
intro 12629
gen 12630
mp 313 1208 12631
intro 12632
dne 12633
intro 12634
gen 12635
mp 12443 12488 12636
gen 12637
mp 316 12431 12638
intro 12639
= 8 298
imp 12641 89
all 12642
imp 12643 89
imp 12644 283
imp 244 12645
all 12646
imp 12647 287
imp 12648 89
imp 12649 89
imp 244 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 295 12655
all 12656
imp 769 283
imp 244 12658
all 12659
imp 12660 215
imp 12661 89
imp 12662 89
imp 244 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
ind 295
imp 769 5659
imp 244 12670
all 12671
imp 117 89
imp 12672 12673
imp 12674 89
imp 12675 89
imp 235 12676
imp 12677 89
spec 12666 208 1208
= 231 0
imp 12680 89
all 12681
imp 12682 89
spec 196 0 1208
imp 123 244
imp 240 12685
all 12686
spec 140 51 1208
spec 12687 1 12688
spec 12686 0 12689
mp 244 12690 1208
mp 769 12691 1208
mp 12683 12684 12692
intro 12693
dne 12694
intro 12695
intro 12696
gen 12697
mp 12672 1208 12698
mp 117 12699 6822
intro 12700
mp 12675 12469 12701
intro 12702
mp 12678 12679 12703
intro 12704
mp 12668 12669 12705
= 8 576
imp 12707 89
all 12708
imp 12709 89
imp 12710 283
imp 244 12711
all 12712
imp 650 89
imp 12713 12714
imp 12715 89
imp 12716 89
imp 244 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
* 5 183
= 231 12723
imp 12724 89
all 12725
imp 12726 89
* 17 298
= 59 12728
imp 12729 89
all 12730
imp 12731 89
imp 12644 12732
imp 244 12733
all 12734
= 128 12723
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 12735 12740
imp 12741 89
imp 12742 89
imp 12727 12743
imp 12744 89
spec 12720 12007 1208
= 231 183
imp 12747 89
all 12748
imp 12749 89
spec 251 1 1208
spec 250 6 12751
mp 244 12752 1208
spec 235 5 1208
mp 12750 12753 12754
mp 12727 1208 12755
imp 12589 89
= 70 163
imp 12758 89
all 12759
imp 12760 89
imp 1278 12761
spec 264 1 1208
spec 263 5 12763
spec 12762 183 12764
imp 378 431
imp 244 12766
spec 12767 1 1208
mp 244 12768 1208
spec 224 183 1415
mp 12644 12770 1208
mp 12757 12771 1208
mp 302 1348 12772
mp 279 12769 12773
mp 283 12765 12774
mp 12732 1208 12775
intro 12776
= 64 12723
spec 12730 5 1208
= 2383 12728
subst 2717 1 183 1208 2721
* 1 298
= 303 12782
spec 66 183 1208
spec 12783 5 12784
subst 12780 183 1 12781 12785
mp 12778 12779 12786
intro 12787
mp 12732 1208 12788
intro 12789
mp 12757 12777 12790
intro 12791
dne 12792
intro 12793
intro 12794
gen 12795
mp 12735 1208 12796
= 8 12723
imp 12798 89
all 12799
imp 12800 89
spec 5599 1 5600
spec 7726 12007 12802
mp 136 12803 1208
spec 274 1 1208
spec 273 6 12805
mp 12750 12806 12754
mp 12801 12804 12807
mp 12739 12797 12808
intro 12809
mp 12742 12756 12810
intro 12811
mp 12745 12746 12812
intro 12813
intro 12814
mp 136 1208 1208
intro 12816
intro 12817
mp 288 1208 12818
intro 12819
dne 12820
mp 136 12815 12821
intro 12822
mp 286 1208 1208
intro 12824
intro 12825
mp 288 1208 12826
intro 12827
dne 12828
mp 286 12823 12829
intro 12830
mp 289 1208 1208
intro 12832
intro 12833
mp 291 1208 12834
intro 12835
dne 12836
mp 289 12831 12837
intro 12838
mp 291 1208 6153
intro 12840
dne 12841
mp 244 12839 12842
intro 12843
mp 292 12844 1208
mp 12722 1208 12845
intro 12846
gen 12847
mp 294 1208 12848
intro 12849
dne 12850
intro 12851
gen 12852
mp 12657 12706 12853
gen 12854
mp 297 12640 12855
intro 12856
+ 8262 1
= 12858 69
imp 12859 89
all 12860
imp 12861 89
= 25 8262
imp 12863 89
all 12864
imp 12865 89
= 128 9057
imp 12867 89
all 12868
imp 12869 89
+ 9057 1
= 12871 5
imp 12872 89
all 12873
imp 12874 89
imp 12875 136
imp 12870 12876
spec 7727 2534 7728
spec 12877 59 12878
= 5 2534
spec 7568 2534 7569
= 1 8262
refl 2534
law 12883
subst 12882 2534 5 8285 12884
mp 12880 12881 12885
mp 12866 12879 12886
= 12871 163
imp 12888 89
all 12889
imp 12890 89
imp 244 12891
imp 9887 12892
= 162 3176
imp 12894 89
all 12895
imp 12896 89
imp 123 12897
imp 7775 12898
all 12899
= 1637 127
imp 12901 89
all 12902
imp 12903 89
= 5316 163
imp 12905 89
all 12906
imp 12907 89
imp 123 12908
imp 12904 12909
all 12910
all 12911
spec 172 5 1208
spec 12912 5 12913
spec 12900 51 12914
spec 12893 1 12915
mp 6188 12916 6190
mp 244 12917 1208
mp 12862 12887 12918
intro 12919
gen 12920
gen 12921
mp 275 12857 12922
intro 12923
+ 1270 1
= 12925 1431
imp 12926 89
all 12927
imp 12928 89
= 2493 18
imp 12930 89
all 12931
imp 12932 89
imp 12933 7724
all 12934
spec 181 5 1208
spec 12935 1 12936
spec 179 51 12937
= 184 1431
imp 12939 89
all 12940
imp 12941 89
= 12925 183
imp 12943 89
all 12944
imp 12945 89
+ 1357 1
= 12947 298
imp 12948 89
all 12949
imp 12950 89
= 12947 5
imp 12952 89
all 12953
imp 12954 89
imp 3425 12955
imp 12951 12956
+ 2302 1
= 12958 17
imp 12959 89
all 12960
imp 12961 89
= 12958 5
imp 12963 89
all 12964
imp 12965 89
imp 123 12966
imp 12962 12967
all 12968
spec 140 1431 1208
spec 12969 6 12970
spec 12957 5075 12971
= 1431 6
imp 1440 12955
spec 125 1431 1208
spec 12974 6 12975
subst 12589 6 1171 1453 12591
subst 1440 1171 6 12977 1436
mp 12973 12976 12978
mp 12946 12972 12979
= 7 1431
imp 12981 89
all 12982
imp 12983 89
= 680 183
imp 12985 89
all 12986
imp 12987 89
imp 201 3425
imp 12988 12989
spec 3438 208 3439
spec 12990 5075 12991
mp 188 12992 1208
= 208 5075
imp 10810 201
spec 125 208 1208
spec 12995 5075 12996
subst 10813 5075 231 10812 10826
subst 10810 231 5075 12998 10828
mp 12994 12997 12999
mp 12984 12993 13000
mp 12942 12980 13001
mp 12929 12938 13002
intro 13003
gen 13004
gen 13005
mp 268 12924 13006
intro 13007
= 1243 363
imp 13009 89
all 13010
imp 13011 89
* 127 64
= 13013 69
spec 13010 64 1208
* 142 8874
= 13016 1
* 253 5
* 3176 17
= 13019 2383
refl 13018
law 13021
subst 13020 253 17 1208 13022
= 1 13019
spec 9569 1 9570
spec 9100 5 13025
subst 13024 13018 13013 13026 13022
subst 13017 13018 69 13023 13027
mp 13014 13015 13028
intro 13029
mp 13012 1208 13030
intro 13031
gen 13032
mp 256 1208 13033
intro 13034
dne 13035
intro 13036
gen 13037
gen 13038
gen 13039
mp 265 13008 13040
intro 13041
+ 4968 1
= 13043 69
imp 13044 89
all 13045
imp 13046 89
= 231 4968
imp 13048 89
all 13049
imp 13050 89
= 13043 5
imp 13052 89
all 13053
imp 13054 89
imp 13055 244
imp 13051 13056
spec 12687 4968 12688
spec 13057 59 13058
= 51 4968
imp 1218 244
spec 125 51 1208
spec 13061 4968 13062
= 1 4968
refl 4968
law 13065
subst 13064 4968 51 5048 13066
mp 13060 13063 13067
mp 13051 13059 13068
= 13043 163
imp 13070 89
all 13071
imp 13072 89
imp 244 13073
imp 508 13074
= 7794 3176
imp 13076 89
all 13077
imp 13078 89
imp 123 13079
imp 374 13080
all 13081
spec 7809 5 7810
spec 13082 51 13083
spec 13075 1 13084
mp 240 13085 1208
mp 244 13086 1208
mp 13047 13069 13087
intro 13088
intro 13089
gen 13090
gen 13091
mp 252 13042 13092
intro 13093
imp 112 235
spec 190 0 1208
spec 13095 1 13096
mp 112 13097 1316
gen 13098
mp 236 13094 13099
intro 13100
spec 3438 1 3439
spec 9842 5 13102
spec 4379 1 4380
mp 123 13104 1208
mp 202 13105 1208
mp 201 13103 13106
mp 219 13107 1208
mp 5098 5099 13108
intro 13109
dne 13110
intro 13111
intro 13112
gen 13113
gen 13114
mp 230 13101 13115
intro 13116
mp 207 12322 1208
= 577 127
imp 13119 89
all 13120
imp 13121 89
spec 13120 1 1208
+ 576 5
= 13124 1
= 1 148
refl 150
law 13127
subst 13126 150 17 1208 13128
subst 1191 17 150 13129 2870
= 13124 143
+ 51 1353
+ 127 208
+ 142 6
= 1 13134
= 13134 1
+ 142 1171
= 13137 1
+ 51 2434
= 13139 231
spec 2306 1 2307
refl 2471
law 13142
subst 13140 128 1353 13141 13143
spec 2359 1 2365
subst 13138 2471 13132 13144 13145
= 13134 143
refl 13133
law 13148
subst 13147 208 231 10828 13149
subst 13136 2470 13132 13146 13150
subst 13135 13133 13132 13151 13149
+ 1380 1
+ 2468 5
= 13154 1
+ 2468 1
= 13156 2358
spec 10244 127 10245
spec 13157 1 13158
subst 13155 2471 13132 13144 13159
= 13124 13
refl 680
law 13162
subst 13161 298 1380 9231 13163
subst 13125 13153 13132 13160 13164
subst 13125 13132 13133 13152 13165
subst 13131 208 5 11561 13166
subst 13125 150 17 13130 13167
mp 9837 13123 13168
intro 13169
mp 13122 1208 13170
intro 13171
gen 13172
mp 211 13118 13173
intro 13174
dne 13175
mp 9840 1208 13176
intro 13177
= 127 128
= 1 1362
refl 1360
law 13181
subst 13180 1360 17 1366 13182
subst 13179 0 1 5560 13183
subst 3005 25 5 1208 13184
mp 37 1208 13185
intro 13186
dne 13187
mp 9840 1208 13188
intro 13189
mp 207 13178 13190
intro 13191
dne 13192
mp 9840 1208 13193
intro 13194
gen 13195
mp 122 1208 13196
intro 13197
dne 13198
intro 13199
intro 13200
gen 13201
gen 13202
mp 226 13117 13203
intro 13204
imp 201 89
= 8 183
imp 13207 89
all 13208
imp 13209 89
imp 13206 13210
all 13211
imp 221 13212
all 13213
imp 112 89
imp 13215 769
all 13216
ind 221
mp 112 1208 1316
intro 13219
dne 13220
intro 13221
gen 13222
mp 13217 13218 13223
= 25 298
imp 13225 89
all 13226
imp 13227 89
spec 190 1 1208
spec 189 17 13229
imp 12714 378
spec 13231 1 1208
= 577 6
imp 13233 89
all 13234
imp 13235 89
imp 650 13236
spec 190 17 1208
spec 13237 1 13238
mp 136 13239 1208
subst 3435 208 5 11561 13240
mp 9840 1208 13241
intro 13242
mp 287 13232 13243
mp 279 13230 13244
subst 12710 208 5 11561 13245
mp 13228 1208 13246
intro 13247
gen 13248
mp 211 13118 13249
intro 13250
dne 13251
mp 13210 1208 13252
intro 13253
spec 112 6 1208
subst 12644 0 1 5560 13255
mp 13210 1208 13256
intro 13257
mp 207 13254 13258
intro 13259
dne 13260
intro 13261
gen 13262
intro 13263
gen 13264
mp 13214 13224 13265
mp 222 13205 13266
intro 13267
imp 5648 89
= 6 208
imp 13270 89
all 13271
imp 13272 89
imp 13269 13273
imp 213 13274
all 13275
= 0 0
imp 13277 89
= 0 208
imp 13279 89
all 13280
imp 13281 89
imp 13278 13282
ind 213
mp 13277 1208 1255
intro 13285
dne 13286
intro 13287
mp 13283 13284 13288
= 208 208
spec 13271 1 1208
refl 208
law 13292
mp 13290 13291 13293
intro 13294
intro 13295
intro 13296
gen 13297
mp 13276 13289 13298
mp 214 13268 13299
intro 13300
mp 201 13103 1208
spec 125 1 1208
spec 124 5 13303
subst 2376 5 1 1208 2378
mp 2717 13304 13305
mp 219 13302 13306
mp 5098 5099 13307
intro 13308
intro 13309
gen 13310
gen 13311
mp 205 13301 13312
intro 13313
+ 5 208
= 13315 1441
+ 1 6
= 13317 5057
= 6 0
imp 13318 13319
+ 1 183
= 13321 13
= 183 5
imp 13322 13323
all 13324
spec 46 208 1208
spec 13325 0 13326
spec 13320 5 13327
+ 17 6
= 13329 1
= 1 1360
refl 1441
law 13332
subst 13331 1441 5 1445 13333
subst 10787 5 1441 13334 1208
+ 17 1171
= 13336 1
spec 2293 1 2299
subst 13337 9696 10784 10794 13338
= 13329 25
refl 13315
law 13341
subst 13340 208 231 10828 13342
subst 13330 9695 10784 13339 13343
subst 13330 10784 7 10805 13344
subst 13330 7 1441 13335 13345
mp 13316 13328 13346
mp 5648 5650 13347
mp 89 1208 13348
intro 13349
gen 13350
mp 194 1208 13351
intro 13352
dne 13353
intro 13354
gen 13355
mp 197 13314 13356
intro 13357
spec 12986 1 1208
+ 298 5
= 13360 208
= 1 150
refl 25
law 13363
subst 13362 25 5 1208 13364
subst 2376 5 25 13365 2378
= 13360 1
+ 51 42
s 25
= 1 2279
= 2279 1
+ 42 51
= 2286 1
+ 1 1350
spec 9697 17 9699
+ 1 1270
= 2301 8
refl 13376
law 13378
subst 13377 1270 1350 1356 13379
+ 2282 1
= 13381 2295
spec 22 17 8209
spec 13382 51 13383
subst 13373 13376 13374 13380 13384
subst 13373 13374 13368 13375 13385
s 42
= 1 2286
+ 42 0
s 13389
= 2325 208
add0 42
law 13392
refl 13390
law 13394
subst 13391 13389 42 13393 13395
addS 42 0
law 13397
subst 13373 13390 13387 13396 13398
refl 13372
law 13400
subst 13388 13372 13387 13399 13401
= 2279 208
spec 1354 1 1355
refl 13369
law 13405
subst 13403 25 42 13404 13406
subst 13371 13387 13372 13402 13407
subst 13371 13372 13368 13386 13408
subst 13370 13369 13368 13409 13406
+ 1380 5
= 13411 1
= 2351 231
refl 2292
law 13414
subst 13413 25 42 13404 13415
= 13153 2471
spec 10244 17 10245
spec 13417 1 13418
subst 13412 2292 13368 13416 13419
= 13360 13
refl 184
law 13422
subst 13421 183 1350 1376 13423
subst 13367 10795 13368 13420 13424
subst 13367 13368 13369 13410 13425
subst 13361 25 5 13366 13426
mp 185 13359 13427
intro 13428
mp 12988 1208 13429
intro 13430
gen 13431
mp 122 1208 13432
intro 13433
dne 13434
intro 13435
gen 13436
gen 13437
mp 191 13358 13438
intro 13439
spec 145 1 1208
+ 128 5
= 13442 18
= 2493 128
= 2434 127
imp 13444 13445
= 5690 8
= 5689 5
imp 13447 13448
all 13449
spec 40 128 1208
spec 13450 17 13451
spec 13446 5 13452
+ 2434 17
= 13454 1
+ 1 2282
+ 148 5
= 1 13457
= 13457 1
+ 2287 5
= 13460 1
+ 5 1353
spec 32 127 8509
+ 17 2434
= 13464 25
refl 2295
law 13466
subst 13465 128 1353 13141 13467
spec 2314 1 2318
subst 13461 2295 13462 13468 13469
subst 13461 13462 13456 13463 13470
= 13457 13
refl 174
law 13473
subst 13472 150 2282 2341 13474
subst 13459 13381 13456 13471 13475
subst 13458 174 13456 13476 13474
+ 1353 5
+ 5 142
+ 13479 17
= 13480 1
+ 1 150
+ 5 148
= 13483 8
refl 13482
law 13485
subst 13484 150 2282 2341 13486
+ 13479 1
= 13488 2474
spec 22 127 8209
spec 13489 5 13490
subst 13481 13482 13456 13487 13491
= 13454 42
refl 13442
law 13494
subst 13493 128 1353 13141 13495
subst 13455 13478 13456 13492 13496
subst 13455 13456 174 13477 13497
subst 13455 174 18 1208 13498
mp 13443 13453 13499
mp 129 13441 13500
intro 13501
mp 147 1208 13502
intro 13503
gen 13504
mp 177 1208 13505
intro 13506
dne 13507
intro 13508
gen 13509
gen 13510
gen 13511
mp 182 13440 13512
intro 13513
* 379 127
+ 13515 1
= 13516 161
imp 13517 89
all 13518
imp 13519 89
* 527 142
+ 13521 1
= 13522 13515
imp 13523 89
all 13524
imp 13525 89
+ 2410 1243
+ 13515 13527
= 13528 161
spec 13524 13527 1208
+ 8875 64
+ 13521 13531
= 13532 2423
= 1 8055
refl 490
law 13535
subst 13534 490 142 1208 13536
subst 7001 142 490 13537 7003
* 8055 5
+ 8875 13539
+ 13521 13540
* 8055 1
= 13541 13542
= 1 2434
refl 128
law 13545
subst 13544 128 17 1208 13546
subst 1191 17 128 13547 2870
= 13541 1
+ 2410 8984
+ 2414 13550
+ 64 13551
* 490 128
* 8055 2434
= 1 13554
= 13554 1
+ 5 379
* 13557 1353
+ 17 527
* 13559 13479
= 13560 1
+ 64 2410
+ 2414 8984
+ 13562 13563
+ 8874 8875
* 142 527
+ 8113 13566
+ 13565 13567
= 13568 1
+ 2410 13563
+ 64 13570
+ 8875 13567
+ 8874 13572
= 13573 8893
+ 8875 8140
+ 8113 10229
= 13575 13576
spec 11234 2414 11235
spec 13577 8984 13578
refl 13571
law 13580
subst 13574 13570 13551 13579 13581
+ 13565 1
+ 8874 10229
= 13583 13584
spec 9004 2410 9005
spec 13585 13563 13586
subst 13569 13571 13552 13582 13587
* 5 1353
* 379 1353
+ 13589 13590
* 17 13479
* 527 13479
+ 13592 13593
= 13594 1
+ 13562 13590
+ 13565 13593
= 13597 13583
= 13593 1
+ 1322 13515
+ 3716 13521
= 13601 1
+ 2414 13515
+ 8113 13521
= 13604 8140
spec 8715 127 8716
refl 13603
law 13607
subst 13605 13515 8984 13606 13608
+ 1 13521
= 13601 13610
refl 13600
law 13612
subst 13611 1322 2414 8717 13613
subst 13602 13603 13563 13609 13614
* 527 8
+ 3716 1512
= 13616 13617
spec 5459 1 5460
spec 13618 127 13619
subst 13599 13600 13563 13615 13620
refl 13596
law 13622
subst 13598 13590 13563 13621 13623
+ 1 13593
= 13594 13625
= 13592 1
+ 59 2410
+ 69 8875
= 13629 11071
refl 13628
law 13631
subst 13630 59 64 10289 13632
spec 8276 1 8277
spec 72 127 13634
subst 13627 13628 13562 13633 13635
refl 13591
law 13637
subst 13626 13589 13562 13636 13638
subst 13595 13596 13564 13624 13639
* 13559 1
+ 70 1512
= 13641 13642
* 150 1
+ 253 59
= 13644 13645
all 13646
spec 80 5 1208
spec 13647 379 13648
spec 13643 1353 13649
subst 13561 13591 13564 13640 13650
subst 13561 13564 13552 13588 13651
* 13557 128
* 13559 2434
= 13654 13641
refl 13653
law 13656
subst 13655 128 1353 13141 13657
* 1 2434
= 13554 13659
spec 8363 5 8364
refl 13553
law 13662
subst 13660 490 13557 13661 13663
subst 13556 13653 13558 13658 13664
subst 13556 13558 13552 13652 13665
subst 13555 13553 13552 13666 13663
+ 2414 2410
+ 64 13668
+ 8984 13669
+ 8113 8875
+ 8874 13671
+ 13566 13672
= 13673 1
+ 8984 13668
+ 64 13675
+ 13566 13671
+ 8874 13677
= 13678 8893
= 13677 1
+ 8984 2410
+ 2414 13681
+ 13566 8875
+ 8113 13683
= 13684 8140
+ 13566 1
+ 1 13566
= 13686 13687
spec 15 8984 1208
spec 13688 2410 13689
refl 13682
law 13691
subst 13685 13681 13550 13690 13692
+ 13566 8140
+ 8113 13686
= 13694 13695
* 379 534
+ 13697 8
+ 13697 1
+ 5 13699
= 13698 13700
all 13701
spec 34 8984 1208
spec 13702 2414 13703
spec 13696 2410 13704
subst 13680 13682 13551 13693 13705
refl 13676
law 13707
subst 13679 13675 13551 13706 13708
+ 13566 8893
+ 8874 13686
= 13710 13711
spec 13702 64 13703
spec 13712 13668 13713
subst 13674 13676 13552 13709 13714
* 490 1
+ 2410 13716
+ 8984 13717
+ 13566 13540
= 13719 13686
= 13540 1
+ 64 2414
+ 2410 13722
+ 8874 8113
+ 8875 13724
= 13725 1
+ 2410 2414
+ 64 13727
+ 8875 8113
+ 8874 13729
= 13730 8893
spec 11072 2414 11073
refl 13728
law 13733
subst 13731 13727 13668 13732 13734
+ 8875 8893
= 13736 13584
spec 11234 64 11235
spec 13737 2414 13738
subst 13726 13728 13669 13735 13739
= 13540 10229
= 13539 1
* 13557 1
* 13559 5
= 13744 1
+ 59 1322
+ 69 3716
= 13747 1
+ 64 1322
+ 8874 3716
= 13750 8893
refl 13749
law 13752
subst 13751 1322 2414 8717 13753
= 13747 5426
refl 13746
law 13756
subst 13755 59 64 10289 13757
subst 13748 13749 13722 13754 13758
spec 13643 1 13649
subst 13745 13746 13722 13759 13760
= 13539 64
refl 13716
law 13763
subst 13762 490 13557 13661 13764
subst 13742 13743 13722 13761 13765
refl 13717
law 13767
subst 13741 13716 13722 13766 13768
subst 13721 13723 13669 13740 13769
refl 13718
law 13771
subst 13720 13717 13669 13770 13772
+ 1 13540
= 13541 13774
+ 13515 13717
refl 13776
law 13777
subst 13775 13515 8984 13606 13778
subst 13549 13718 13670 13773 13779
subst 13549 13670 13552 13715 13780
subst 13549 13552 13553 13667 13781
subst 13543 128 17 13548 13782
subst 13533 490 142 13538 13783
mp 13529 13530 13784
intro 13785
mp 13526 1208 13786
intro 13787
gen 13788
mp 131 1208 13789
intro 13790
dne 13791
mp 13520 1208 13792
intro 13793
gen 13794
mp 146 1208 13795
intro 13796
dne 13797
intro 13798
intro 13799
gen 13800
gen 13801
gen 13802
gen 13803
mp 173 13514 13804
intro 13805
+ 2265 1
= 13807 148
imp 13808 89
all 13809
imp 13810 89
+ 1087 1
= 13812 2265
imp 13813 89
all 13814
imp 13815 89
+ 2265 8
= 13817 148
spec 13814 8 1208
+ 1087 18
= 13820 1353
+ 8055 1
= 13820 13822
= 13820 1
+ 5 2392
+ 1 13825
+ 490 128
+ 8055 2434
= 1 13828
= 13828 1
+ 13557 1353
+ 13559 13479
= 13832 1
+ 1 2392
+ 5 13834
spec 32 2392 8509
+ 379 1353
+ 5 13837
+ 527 13479
+ 17 13839
= 13840 25
= 13839 1
+ 1 2265
+ 5 1087
= 13844 8
spec 8363 127 8364
refl 13843
law 13847
subst 13845 2265 2392 13846 13848
+ 527 8
+ 5 5357
= 13850 13851
+ 534 8
+ 5 3408
= 13853 13854
all 13855
spec 34 379 1208
spec 13856 1 13857
spec 13852 127 13858
subst 13842 13843 13834 13849 13859
refl 13838
law 13861
subst 13841 13837 13834 13860 13862
+ 13559 1
+ 17 5357
= 13864 13865
spec 2316 379 2317
spec 13866 1353 13867
subst 13833 13838 13835 13863 13868
subst 13833 13835 13826 13836 13869
+ 13557 128
+ 13559 2434
= 13872 13864
refl 13871
law 13874
subst 13873 128 1353 13141 13875
+ 1 2434
= 13828 13877
refl 13827
law 13879
subst 13878 490 13557 13661 13880
subst 13830 13871 13831 13876 13881
subst 13830 13831 13826 13870 13882
subst 13829 13827 13826 13883 13880
+ 2392 13
+ 142 527
+ 13886 8218
= 13887 1
+ 1 13557
+ 127 13889
+ 5 13559
+ 142 13891
= 13892 1
+ 127 13557
+ 1 13894
+ 142 13559
+ 5 13896
= 13897 8
+ 142 25
= 13899 2313
spec 2363 5 2364
spec 13900 379 13901
refl 13895
law 13903
subst 13898 13894 13825 13902 13904
spec 2475 13557 8653
subst 13893 13895 13826 13905 13906
+ 379 13
+ 127 13908
+ 527 8218
+ 142 13910
= 13911 143
= 13910 1
+ 1 490
+ 5 8055
= 13915 8
refl 13914
law 13917
subst 13916 490 13557 13661 13918
spec 13852 5 13858
subst 13913 13914 13889 13919 13920
refl 13909
law 13922
subst 13912 13908 13889 13921 13923
+ 13886 1
+ 142 5357
= 13925 13926
= 5169 2360
all 13928
spec 23 127 1208
spec 13929 379 13930
spec 13927 13 13931
subst 13888 13909 13890 13924 13932
subst 13888 13890 13826 13907 13933
+ 2392 8
+ 13886 18
= 13936 13925
refl 13935
law 13938
subst 13937 8 13 8455 13939
+ 1 18
= 13820 13941
refl 13817
law 13943
subst 13942 2265 2392 13846 13944
subst 13824 13935 13885 13940 13945
subst 13824 13885 13826 13934 13946
subst 13824 13826 13827 13884 13947
subst 13823 128 17 13548 13948
subst 13821 490 142 13538 13949
mp 13818 13819 13950
intro 13951
mp 13816 1208 13952
intro 13953
gen 13954
mp 131 1208 13955
intro 13956
dne 13957
mp 13811 1208 13958
intro 13959
gen 13960
mp 146 1208 13961
intro 13962
dne 13963
intro 13964
intro 13965
gen 13966
gen 13967
gen 13968
gen 13969
mp 160 13806 13970
intro 13971
= 2473 17
spec 12902 8 1208
+ 379 18
= 13975 1
= 13975 13
= 1 5689
subst 13978 2434 127 1208 5823
refl 127
law 13980
subst 10034 127 2434 13979 13981
+ 1 13479
+ 5689 5
= 1 13984
= 13984 1
+ 5989 5
= 13987 1
+ 5 2305
spec 32 142 8509
+ 17 490
= 13991 25
spec 2484 1 2485
refl 2474
law 13994
subst 13992 143 2305 13993 13995
+ 5989 1
+ 17 1637
= 13997 13998
spec 2316 142 2317
spec 13999 1 14000
subst 13988 2474 13989 13996 14001
subst 13988 13989 13983 13990 14002
= 13984 13
spec 2484 5 2485
refl 2493
law 14006
subst 14004 2434 13479 14005 14007
subst 13986 13488 13983 14003 14008
subst 13985 2493 13983 14009 14007
+ 142 13
+ 379 8218
= 14012 1
+ 5 5689
= 14014 8
refl 13877
law 14016
subst 14015 2434 13479 14005 14017
all 13852
spec 34 142 1208
spec 14019 1 14020
spec 2362 5 14021
subst 14013 13877 13983 14018 14022
= 13975 1637
refl 2473
law 14025
subst 14024 8 13 8455 14026
subst 13976 14011 13983 14023 14027
subst 13976 13983 2493 14010 14028
subst 13977 2434 127 13982 14029
subst 13976 128 17 13548 14030
mp 13973 13974 14031
intro 14032
mp 12904 1208 14033
intro 14034
gen 14035
mp 131 1208 14036
intro 14037
dne 14038
mp 7724 1208 14039
intro 14040
gen 14041
mp 131 1208 14042
intro 14043
dne 14044
intro 14045
intro 14046
gen 14047
gen 14048
gen 14049
mp 141 13972 14050
intro 14051
= 1441 1
spec 121 0 1208
= 1360 1
subst 14055 5 1 1208 1445
mp 14053 14054 14056
intro 14057
intro 14058
gen 14059
gen 14060
mp 126 14052 14061
intro 14062
= 5075 208
spec 115 51 1208
= 1 6
subst 14066 208 231 10828 13293
subst 10814 231 208 14067 10812
mp 14064 14065 14068
intro 14069
gen 14070
mp 118 14063 14071
intro 14072
spec 110 1 1208
spec 3 1 1208
mp 3 14074 14075
intro 14076
gen 14077
mp 113 14073 14078
intro 14079
= 5057 1
spec 105 0 1208
mp 14081 14082 10818
intro 14083
gen 14084
mp 108 14080 14085
intro 14086
* 1 0
= 14088 0
spec 100 0 1208
mul0 1
law 14091
mp 14089 14090 14092
intro 14093
gen 14094
mp 103 14087 14095
intro 14096
spec 95 1 1208
mp 56 14098 2448
intro 14099
gen 14100
mp 98 14097 14101
intro 14102
spec 90 51 1208
mp 53 14104 2552
intro 14105
gen 14106
mp 93 14103 14107
intro 14108
* 69 208
* 5 208
* 17 14111
= 14110 14112
imp 84 14113
all 14114
* 59 0
* 5 14088
= 14116 14117
ind 84
* 69 0
= 14120 1
* 5 0
= 5622 70
= 1 14122
refl 14088
law 14125
subst 14124 14088 0 14092 14126
refl 14122
law 14128
subst 14123 0 14088 14127 14129
= 1 5622
mul0 5
law 14132
subst 14131 14122 0 14133 14129
subst 1234 14122 14117 14130 14134
mul0 59
law 14136
subst 14121 0 14117 14135 14137
mp 14118 14119 14138
* 363 6
= 14140 1
+ 82 69
* 363 5
+ 14143 363
= 14144 1
+ 83 69
+ 11484 363
= 14147 1
+ 59 5
* 17 14149
+ 69 17
* 127 14151
= 14152 253
* 17 6
= 1 14154
mulS 5 1
law 14156
refl 14111
law 14158
subst 14155 14111 14149 14157 14159
refl 14150
law 14161
subst 14153 14149 14111 14160 14162
= 1 14152
+ 69 1
* 127 14165
+ 11484 253
= 14166 14167
spec 9070 59 9071
spec 14168 5 14169
subst 14164 14150 14146 14170 14162
subst 14148 14150 14112 14163 14171
= 14144 10589
refl 14142
law 14174
subst 14173 82 83 1208 14175
subst 14145 14146 14112 14172 14176
mulS 69 1
law 14178
subst 14141 14142 14112 14177 14179
intro 14180
gen 14181
mp 14115 14139 14182
gen 14183
gen 14184
mp 87 14109 14185
intro 14186
* 5133 5
= 14188 1
* 1 18
* 5 5133
= 14191 1
+ 2383 64
+ 2410 8874
= 14194 1
+ 70 64
+ 163 8874
= 14197 5578
spec 66 1 1208
spec 65 5 14199
refl 14196
law 14201
subst 14198 64 59 14200 14202
+ 1 8874
= 14194 14204
spec 65 17 14199
refl 14193
law 14207
subst 14205 2383 70 14206 14208
subst 14195 14196 77 14203 14209
spec 2543 5 2545
subst 14192 14193 77 14210 14211
* 5133 1
* 1 5133
= 14213 14214
spec 66 18 1208
spec 14215 1 14216
subst 14189 14190 77 14212 14217
gen 14218
gen 14219
gen 14220
mp 81 14187 14221
intro 14222
* 17 13315
* 17 208
+ 69 14225
= 14224 14226
imp 72 14227
all 14228
* 5 5057
+ 59 14122
= 14230 14231
ind 72
* 17 1441
= 14234 1
= 69 1
+ 59 0
+ 69 0
= 14238 14165
refl 14237
law 14240
subst 14239 0 14122 14134 14241
= 1 14238
add0 59
law 14244
subst 14243 14237 59 14245 14241
subst 14236 14237 14231 14242 14246
= 14234 70
refl 14230
law 14249
subst 14248 5057 1 10818 14250
subst 14235 59 14231 14247 14251
mp 14232 14233 14252
* 127 13329
= 14254 1
* 17 9
s 18
* 127 14257
= 14258 1
+ 68 17
* 127 18
+ 14261 127
= 14262 1
+ 71 17
+ 363 163
+ 14265 127
= 14266 1
+ 70 17
+ 69 14268
+ 163 127
+ 363 14270
+ 363 1
= 14271 14272
* 127 6
= 1 14274
mulS 17 1
law 14276
refl 14225
law 14278
subst 14275 14225 14268 14277 14279
refl 14269
law 14281
subst 14273 14268 14225 14280 14282
+ 14265 1
+ 363 5578
= 14284 14285
+ 8846 5
+ 14287 1
+ 8846 8
= 14288 14289
all 14290
spec 23 69 1208
spec 14291 70 14292
spec 14286 17 14293
subst 14267 14269 14226 14283 14294
= 14262 1353
refl 14260
law 14297
subst 14296 68 71 1208 14298
subst 14263 14264 14226 14295 14299
mulS 17 8
law 14301
subst 14259 14260 14226 14300 14302
= 14254 253
addS 5 1
law 14305
refl 14224
law 14307
subst 14304 13315 9 14306 14308
subst 14255 14256 14226 14303 14309
intro 14310
gen 14311
mp 14229 14253 14312
gen 14313
gen 14314
mp 75 14223 14315
intro 14316
= 14111 12346
imp 65 14318
all 14319
= 14088 48
ind 65
= 14122 1
subst 5671 48 0 5669 5673
subst 14323 0 48 14324 14092
mp 14321 14322 14325
= 14154 1
= 14151 1
+ 64 5
= 1 4395
spec 62 1 1208
spec 61 5 14331
refl 12346
law 14333
subst 14330 12346 14329 14332 14334
= 14151 42
refl 14149
law 14337
subst 14336 59 64 1208 14338
subst 14328 14329 12346 14335 14339
subst 14327 14149 12346 14340 14157
intro 14341
gen 14342
mp 14320 14326 14343
gen 14344
mp 67 14317 14345
intro 14346
* 6 208
+ 14111 208
= 14348 14349
imp 61 14350
all 14351
+ 14088 0
= 12470 14353
ind 61
= 12474 1
+ 14122 0
= 1 14357
add0 14088
law 14359
refl 14353
law 14361
subst 14358 14353 14088 14360 14362
subst 1234 14088 14353 14363 14127
subst 14356 0 14353 14364 12478
mp 14354 14355 14365
* 183 6
= 14367 1
+ 806 183
= 14369 1
+ 60 6
+ 69 5
+ 14372 183
= 14373 1
+ 60 5
s 14375
+ 14372 17
s 14377
= 14378 1
+ 14149 1
s 14380
+ 14151 5
s 14382
= 14383 1
+ 14149 208
+ 14151 6
= 14386 13317
refl 14385
law 14388
subst 14387 14149 14111 14160 14389
= 1 14386
addS 14149 1
law 14392
subst 14391 14385 14381 14393 14389
subst 14384 14385 14349 14390 14394
= 14378 208
+ 14372 1
+ 14165 5
= 14397 14398
+ 460 1
+ 14272 5
= 14400 14401
all 14402
spec 29 59 1208
spec 14403 1 14404
spec 14399 5 14405
refl 14376
law 14407
subst 14396 14375 14380 14406 14408
subst 14379 14381 14349 14395 14409
addS 60 5
law 14411
subst 14374 14376 14349 14410 14412
= 14369 13321
subst 14414 58 60 1208 12598
subst 14370 14371 14349 14413 14415
mulS 6 1
law 14417
subst 14368 12596 14349 14416 14418
intro 14419
gen 14420
mp 14352 14366 14421
gen 14422
mp 63 14347 14423
intro 14424
* 51 208
= 14426 208
imp 56 14427
all 14428
* 51 0
= 14430 0
ind 56
mul0 51
law 14433
mp 14431 14432 14434
* 51 6
= 14436 1
+ 55 51
+ 787 51
= 14439 1
+ 55 0
s 14441
+ 787 0
s 14443
= 14444 1
s 55
= 788 208
refl 14446
law 14448
subst 14447 55 1 1208 14449
= 14444 208
add0 55
law 14452
refl 14442
law 14454
subst 14451 14441 55 14453 14455
subst 14445 14446 208 14450 14456
addS 55 0
law 14458
subst 14440 14442 208 14457 14459
mulS 51 1
law 14461
subst 14437 14438 208 14460 14462
intro 14463
gen 14464
mp 14429 14435 14465
mp 57 14425 14466
intro 14467
= 2534 1
+ 14088 1
+ 14122 5
= 14471 1
= 14471 13
refl 14470
law 14474
subst 14473 14088 0 14092 14475
subst 14472 2 1 14075 14476
mulS 1 0
law 14478
subst 14469 14470 1 14477 14479
gen 14480
mp 54 14468 14481
intro 14482
* 0 208
= 14484 0
imp 49 14485
all 14486
* 0 0
= 14488 0
ind 49
mul0 0
law 14491
mp 14489 14490 14492
* 0 6
= 14494 1
+ 48 0
+ 5670 0
= 14497 1
add0 48
law 14499
subst 14498 48 0 1208 14500
mulS 0 1
law 14502
subst 14495 14496 0 14501 14503
intro 14504
gen 14505
mp 14487 14493 14506
mp 50 14483 14507
intro 14508
= 128 25
imp 14510 2860
= 143 8
= 142 5
imp 14512 14513
all 14514
spec 40 17 1208
spec 14515 5 14516
spec 14511 1 14517
= 150 1
= 2282 1
spec 14 5 10811
subst 14520 13 8 14521 1208
subst 14519 42 8 14522 13404
mp 36 14518 14523
intro 14524
gen 14525
gen 14526
gen 14527
mp 47 14509 14528
intro 14529
+ 17 208
= 14531 13315
imp 14532 37
imp 38 14533
all 14534
= 1441 5057
imp 14536 119
ind 38
subst 14055 5057 1 10818 1208
subst 2046 1441 1 14539 13334
intro 14540
mp 14537 14538 14541
= 13369 9
inj 25 8
law 14544
= 2278 1
subst 14546 13315 9 14306 1208
= 1 2278
addS 17 1
law 14549
refl 14531
law 14551
subst 14548 14531 13369 14550 14552
subst 13371 14531 9 14547 14553
mp 14543 14545 14554
mp 36 1208 14555
intro 14556
intro 14557
gen 14558
mp 14535 14542 14559
gen 14560
gen 14561
mp 41 14530 14562
intro 14563
+ 127 18
= 14565 1
+ 5133 5
= 14567 1
+ 8218 1
+ 5223 1
= 14570 8920
spec 2316 17 2317
spec 14571 1 14572
= 14567 13
spec 1354 5 1355
refl 19
law 14576
subst 14574 18 8218 14575 14577
subst 14568 14569 31 14573 14578
= 1 14567
+ 5133 1
= 14581 8919
spec 2495 5 2496
spec 14582 1 14583
subst 14580 19 20 14584 14577
subst 14566 19 31 14579 14585
gen 14586
gen 14587
gen 14588
mp 35 14564 14589
intro 14590
+ 17 13
+ 150 17
= 1 14593
spec 2495 1 2496
spec 2315 5 14595
refl 26
law 14597
subst 14594 26 14592 14596 14598
= 14565 128
refl 20
law 14601
subst 14600 8 13 8455 14602
subst 14566 14592 26 14599 14603
subst 14568 20 26 14604 14584
gen 14605
gen 14606
gen 14607
mp 30 14591 14608
intro 14609
+ 18 208
+ 17 13315
= 14611 14612
imp 21 14613
all 14614
+ 8 0
+ 5 5057
= 14616 14617
ind 21
+ 18 0
= 14620 1
= 18 25
= 1 1441
refl 5057
law 14624
subst 14623 5057 1 10818 14625
refl 8
law 14627
subst 14622 1 5057 14626 14628
add0 8
law 14630
subst 14621 8 14617 14629 14631
mp 14618 14619 14632
+ 5133 6
= 14634 1
s 19
s 14567
= 14637 1
s 20
s 14565
= 14640 1
+ 17 9
+ 127 14257
= 14643 128
= 1 13329
subst 14645 13315 9 14306 13342
refl 14642
law 14647
subst 14644 9 13315 14646 14648
= 1 14643
addS 17 8
law 14651
subst 14650 14642 14639 14652 14648
subst 14641 14642 14612 14649 14653
= 14637 208
refl 14636
law 14656
subst 14655 19 20 1208 14657
subst 14638 14639 14612 14654 14658
addS 18 1
law 14660
subst 14635 14636 14612 14659 14661
intro 14662
gen 14663
mp 14615 14633 14664
gen 14665
gen 14666
mp 24 14610 14667
intro 14668
= 13315 10779
imp 14 14670
all 14671
= 5057 2
ind 14
= 1 5159
refl 2
law 14676
subst 14675 2 1 14075 14677
subst 14053 1 2 14678 10818
mp 14673 14674 14679
= 14257 1
s 13
= 1 10782
spec 11 1 1208
spec 10 5 14684
subst 14683 10779 14682 14685 10830
= 14257 208
refl 9
law 14688
subst 14687 8 13 1208 14689
subst 14681 14682 10779 14686 14690
subst 13330 9 10779 14691 14306
intro 14692
gen 14693
mp 14672 14680 14694
gen 14695
mp 16 14669 14696
intro 14697
+ 6 208
s 13315
= 14699 14700
imp 10 14701
all 14702
+ 208 0
= 14704 10815
ind 10
+ 6 0
= 14707 1
subst 13270 1 5057 14626 13293
add0 208
law 14710
subst 14708 208 10815 14709 14711
mp 14705 14706 14712
+ 183 6
= 14714 1
s 7
s 10785
= 14717 1
s 9
s 14257
= 14720 208
refl 14719
law 14722
subst 14721 9 13315 14646 14723
= 14717 208
refl 14716
law 14726
subst 14725 7 9 1208 14727
subst 14718 14719 14700 14724 14728
addS 6 1
law 14730
subst 14715 14716 14700 14729 14731
intro 14732
gen 14733
mp 14703 14713 14734
gen 14735
mp 12 14698 14736
intro 14737
+ 0 208
= 14739 208
imp 3 14740
all 14741
+ 0 0
= 14743 0
ind 3
add0 0
law 14746
mp 14744 14745 14747
+ 0 6
= 14749 1
s 2
s 5159
= 14752 208
refl 14751
law 14754
subst 14753 2 1 1208 14755
addS 0 1
law 14757
subst 14750 14751 208 14756 14758
intro 14759
gen 14760
mp 14742 14748 14761
mp 4 14738 14762"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = (Nat.succ n1)) → False)) → False) → ((n0 = 0) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = (Nat.succ n2)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = (Nat.succ n1))) → ((n0 = 0) → False)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → ((∃ n3 : Nat, ((n0 * n3) = (Nat.succ n2))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))))))))))))) :=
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
