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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 5 3
v n2
= 33 34
imp 35 7
all 36
imp 37 7
* 1 11
s 39
= 4 40
imp 41 7
all 42
imp 43 7
* 3 40
+ 45 1
= 34 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 44 51
imp 52 7
s 34
+ 54 3
v n7
= 55 56
imp 57 7
all 58
imp 59 7
s 11
+ 61 3
* 54 5
s 63
= 62 64
imp 65 7
all 66
imp 67 7
* 3 64
+ 69 11
= 13 70
imp 71 7
all 72
imp 73 7
imp 74 7
imp 68 75
imp 76 7
v n6
s 78
* 11 79
s 80
+ 81 3
s 54
* 83 5
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 80
= 13 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 77 98
imp 60 99
all 100
all 101
s 5
+ 103 3
v n5
s 105
* 106 11
s 107
= 104 108
imp 109 7
all 110
imp 111 7
* 3 108
+ 113 5
= 34 114
imp 115 7
all 116
imp 117 7
imp 118 7
imp 112 119
imp 120 7
imp 121 7
imp 102 122
imp 123 7
imp 124 7
imp 53 125
imp 126 7
imp 127 7
all 128
imp 129 7
imp 130 7
all 131
imp 132 7
* 5 34
+ 1 134
* 5 5
* 136 34
* 137 3
+ 135 138
= 11 139
imp 140 7
all 141
imp 142 7
imp 133 143
imp 38 144
imp 32 145
imp 26 146
all 147
all 148
all 149
+ 1 3
= 151 11
imp 152 7
all 153
imp 154 7
= 55 78
imp 156 7
all 157
imp 158 7
* 11 56
s 160
+ 161 3
= 162 85
imp 163 7
all 164
imp 165 7
+ 90 160
= 13 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 166 172
imp 173 7
imp 77 174
imp 159 175
all 176
all 177
s 13
* 179 11
s 180
= 104 181
imp 182 7
all 183
imp 184 7
* 3 181
+ 186 5
= 34 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 185 192
imp 193 7
imp 194 7
imp 178 195
imp 196 7
imp 197 7
imp 53 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 203 7
all 204
imp 205 7
* 105 11
+ 34 207
* 105 3
+ 1 209
= 208 210
imp 211 7
all 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
imp 206 218
imp 219 7
imp 220 7
all 221
imp 222 7
v n9
* 11 224
s 225
+ 226 3
= 227 85
imp 228 7
all 229
imp 230 7
+ 90 225
= 13 232
imp 233 7
all 234
imp 235 7
imp 236 7
imp 231 237
imp 238 7
imp 77 239
imp 159 240
all 241
all 242
imp 243 195
imp 244 7
imp 245 7
imp 53 246
imp 247 7
imp 248 7
all 249
imp 250 7
imp 251 7
all 252
imp 253 7
* 56 11
+ 34 255
* 56 3
+ 1 257
= 256 258
imp 259 7
all 260
imp 261 7
imp 262 7
all 263
imp 264 7
imp 265 7
imp 254 266
imp 267 7
imp 268 7
all 269
imp 270 7
* 34 3
= 272 11
imp 273 7
all 274
imp 275 7
imp 271 276
imp 276 271
imp 278 7
imp 277 279
imp 280 7
all 281
imp 282 7
imp 155 283
imp 284 7
imp 285 7
all 286
imp 287 7
imp 223 288
imp 155 289
all 290
all 291
all 292
= 151 34
imp 294 7
all 295
imp 296 7
v n10
* 11 298
s 299
+ 300 3
= 301 85
imp 302 7
all 303
imp 304 7
+ 90 299
= 13 306
imp 307 7
all 308
imp 309 7
imp 310 7
imp 305 311
imp 312 7
imp 77 313
imp 159 314
all 315
all 316
imp 317 195
imp 318 7
imp 319 7
imp 53 320
imp 321 7
imp 322 7
all 323
imp 324 7
imp 325 7
all 326
imp 327 7
v n8
* 329 11
+ 34 330
* 329 3
+ 1 332
= 331 333
imp 334 7
all 335
imp 336 7
imp 337 7
all 338
imp 339 7
imp 340 7
imp 328 341
imp 342 7
imp 343 7
all 344
imp 345 7
= 33 11
imp 347 7
all 348
imp 349 7
imp 346 350
imp 350 346
imp 352 7
imp 351 353
imp 354 7
all 355
imp 356 7
imp 297 357
imp 358 7
imp 254 341
imp 360 7
imp 361 7
all 362
imp 363 7
imp 364 276
imp 276 364
imp 366 7
imp 365 367
imp 368 7
all 369
imp 370 7
imp 155 371
imp 372 7
= 12 5
imp 374 7
all 375
imp 376 7
= 12 34
imp 378 7
all 379
imp 380 7
imp 381 18
imp 377 382
all 383
* 34 11
= 151 385
imp 386 7
all 387
imp 388 7
* 298 224
* 11 390
s 391
+ 392 3
= 393 85
imp 394 7
all 395
imp 396 7
+ 90 391
= 13 398
imp 399 7
all 400
imp 401 7
imp 402 7
imp 397 403
imp 404 7
imp 77 405
imp 159 406
all 407
all 408
imp 409 195
imp 410 7
imp 411 7
imp 53 412
imp 413 7
imp 414 7
all 415
imp 416 7
imp 417 7
all 418
imp 419 7
imp 420 341
imp 421 7
imp 422 7
all 423
imp 424 7
* 134 3
= 426 11
imp 427 7
all 428
imp 429 7
imp 425 430
imp 430 425
imp 432 7
imp 431 433
imp 434 7
all 435
imp 436 7
imp 389 437
imp 438 7
imp 384 439
imp 373 440
imp 359 441
all 442
all 443
all 444
all 445
all 446
* 11 329
s 448
+ 449 3
= 450 85
imp 451 7
all 452
imp 453 7
+ 90 448
= 13 455
imp 456 7
all 457
imp 458 7
imp 459 7
imp 454 460
imp 461 7
imp 77 462
imp 60 463
all 464
all 465
+ 179 3
= 467 108
imp 468 7
all 469
imp 470 7
+ 113 13
= 34 472
imp 473 7
all 474
imp 475 7
imp 476 7
imp 471 477
imp 478 7
imp 479 7
imp 466 480
imp 481 7
imp 482 7
imp 53 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 206 266
imp 492 7
imp 493 7
all 494
imp 495 7
* 329 78
= 55 497
imp 498 7
all 499
imp 500 7
imp 501 240
all 502
all 503
* 78 13
s 505
* 506 11
s 507
= 104 508
imp 509 7
all 510
imp 511 7
* 3 508
+ 513 5
= 34 514
imp 515 7
all 516
imp 517 7
imp 518 7
imp 512 519
imp 520 7
imp 521 7
imp 504 522
imp 523 7
imp 524 7
imp 53 525
imp 526 7
imp 527 7
all 528
imp 529 7
imp 530 7
all 531
imp 532 7
imp 533 266
imp 534 7
imp 535 7
all 536
imp 537 7
imp 496 538
imp 538 496
imp 540 7
imp 539 541
imp 542 7
imp 491 543
all 544
all 545
all 546
all 547
all 548
= 4 11
imp 550 7
all 551
imp 552 7
= 3 11
imp 19 554
imp 381 555
all 556
imp 557 7
imp 553 558
imp 559 7
imp 466 122
imp 561 7
imp 562 7
imp 53 563
imp 564 7
imp 565 7
all 566
imp 567 7
imp 568 7
all 569
imp 570 7
+ 11 3
= 572 13
imp 573 7
all 574
imp 575 7
= 5 3
imp 328 577
all 578
imp 579 7
imp 576 580
imp 581 7
imp 582 7
all 583
imp 584 7
imp 276 585
imp 571 586
all 587
all 588
all 589
imp 560 590
all 591
= 4 105
imp 593 7
all 594
imp 595 7
= 12 78
imp 597 7
all 598
imp 599 7
= 3 105
imp 19 601
imp 600 602
all 603
imp 604 7
imp 596 605
imp 606 7
s 329
= 55 608
imp 609 7
all 610
imp 611 7
imp 612 240
all 613
all 614
+ 106 3
s 79
* 617 11
s 618
= 616 619
imp 620 7
all 621
imp 622 7
* 3 619
+ 624 105
= 34 625
imp 626 7
all 627
imp 628 7
imp 629 7
imp 623 630
imp 631 7
imp 632 7
imp 615 633
imp 634 7
imp 635 7
imp 53 636
imp 637 7
imp 638 7
all 639
imp 640 7
imp 641 7
all 642
imp 643 7
= 55 329
imp 645 7
all 646
imp 647 7
imp 648 240
all 649
all 650
* 79 11
s 652
= 467 653
imp 654 7
all 655
imp 656 7
* 3 653
+ 658 13
= 34 659
imp 660 7
all 661
imp 662 7
imp 663 7
imp 657 664
imp 665 7
imp 666 7
imp 651 667
imp 668 7
imp 669 7
imp 53 670
imp 671 7
imp 672 7
all 673
imp 674 7
imp 675 7
all 676
imp 677 7
= 3 34
imp 679 7
imp 680 381
imp 377 681
imp 678 682
imp 644 683
imp 607 684
all 685
all 686
all 687
all 688
all 689
imp 60 240
all 691
all 692
imp 693 480
imp 694 7
imp 695 7
imp 53 696
imp 697 7
imp 698 7
all 699
imp 700 7
imp 701 7
all 702
imp 703 7
= 5 12
= 209 11
imp 706 7
all 707
imp 708 7
imp 709 7
imp 710 7
imp 705 711
imp 712 7
imp 713 7
imp 704 714
imp 715 7
imp 716 7
all 717
imp 718 7
imp 719 7
all 720
imp 721 7
imp 722 7
all 723
imp 724 7
imp 155 725
all 726
imp 560 727
all 728
imp 729 7
imp 690 730
imp 731 7
imp 732 7
imp 592 733
imp 734 7
imp 735 7
imp 549 736
imp 737 7
imp 738 7
imp 447 739
imp 740 7
imp 741 7
imp 293 742
imp 743 7
= 4 13
imp 745 7
all 746
imp 747 7
= 12 105
imp 749 7
all 750
imp 751 7
= 3 13
imp 19 753
imp 752 754
all 755
imp 756 7
imp 748 757
imp 758 7
= 28 13
imp 760 7
all 761
imp 762 7
s 56
= 55 764
imp 765 7
all 766
imp 767 7
imp 768 463
all 769
all 770
s 106
* 772 11
s 773
= 104 774
imp 775 7
all 776
imp 777 7
* 3 774
+ 779 5
= 34 780
imp 781 7
all 782
imp 783 7
imp 784 7
imp 778 785
imp 786 7
imp 787 7
imp 771 788
imp 789 7
imp 790 7
imp 53 791
imp 792 7
imp 793 7
all 794
imp 795 7
imp 796 7
all 797
imp 798 7
s 298
* 11 800
s 801
+ 802 3
= 803 85
imp 804 7
all 805
imp 806 7
+ 90 801
= 13 808
imp 809 7
all 810
imp 811 7
imp 812 7
imp 807 813
imp 814 7
imp 77 815
imp 159 816
all 817
all 818
imp 819 195
imp 820 7
imp 821 7
imp 53 822
imp 823 7
imp 824 7
all 825
imp 826 7
imp 827 7
all 828
imp 829 7
* 13 11
+ 34 831
* 13 3
+ 1 833
= 832 834
imp 835 7
all 836
imp 837 7
imp 838 7
all 839
imp 840 7
imp 841 7
imp 830 842
imp 843 7
imp 844 7
all 845
imp 846 7
imp 847 350
imp 350 847
imp 849 7
imp 848 850
imp 851 7
all 852
imp 853 7
imp 297 854
imp 855 7
imp 799 856
imp 491 857
imp 763 858
imp 759 859
all 860
all 861
all 862
all 863
imp 744 864
imp 150 865"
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
s 51
+ 246 1
= 247 127
imp 248 89
all 249
imp 250 89
= 59 142
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 127
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
s 246
+ 265 1
= 266 127
imp 267 89
all 268
imp 269 89
* 127 1
= 271 17
imp 272 89
all 273
imp 274 89
* 51 5
s 276
= 247 277
imp 278 89
all 279
imp 280 89
* 1 277
+ 282 51
= 17 283
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
v n7
= 184 291
imp 292 89
all 293
imp 294 89
* 183 127
s 296
= 7 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 5
= 142 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
v n6
s 311
* 5 312
s 313
+ 314 1
s 183
* 316 127
s 317
= 315 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 313
= 142 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
imp 310 331
imp 295 332
all 333
all 334
s 127
+ 336 1
v n5
s 338
* 339 5
s 340
= 337 341
imp 342 89
all 343
imp 344 89
* 1 341
+ 346 127
= 17 347
imp 348 89
all 349
imp 350 89
imp 351 89
imp 345 352
imp 353 89
imp 354 89
imp 335 355
imp 356 89
imp 357 89
imp 290 358
imp 359 89
imp 360 89
all 361
imp 362 89
imp 363 89
all 364
imp 365 89
* 127 17
+ 51 367
* 127 127
* 369 17
* 370 1
+ 368 371
= 5 372
imp 373 89
all 374
imp 375 89
imp 366 376
imp 275 377
imp 270 378
imp 264 379
all 380
all 381
all 382
+ 51 1
= 384 5
imp 385 89
all 386
imp 387 89
= 184 311
imp 389 89
all 390
imp 391 89
* 5 291
s 393
+ 394 1
= 395 318
imp 396 89
all 397
imp 398 89
+ 323 393
= 142 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 399 405
imp 406 89
imp 310 407
imp 392 408
all 409
all 410
s 142
* 412 5
s 413
= 337 414
imp 415 89
all 416
imp 417 89
* 1 414
+ 419 127
= 17 420
imp 421 89
all 422
imp 423 89
imp 424 89
imp 418 425
imp 426 89
imp 427 89
imp 411 428
imp 429 89
imp 430 89
imp 290 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
* 338 5
+ 17 440
* 338 1
+ 51 442
= 441 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
imp 439 451
imp 452 89
imp 453 89
all 454
imp 455 89
v n9
* 5 457
s 458
+ 459 1
= 460 318
imp 461 89
all 462
imp 463 89
+ 323 458
= 142 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 464 470
imp 471 89
imp 310 472
imp 392 473
all 474
all 475
imp 476 428
imp 477 89
imp 478 89
imp 290 479
imp 480 89
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
* 291 5
+ 17 488
* 291 1
+ 51 490
= 489 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
imp 487 499
imp 500 89
imp 501 89
all 502
imp 503 89
= 70 5
imp 505 89
all 506
imp 507 89
imp 504 508
imp 508 504
imp 510 89
imp 509 511
imp 512 89
all 513
imp 514 89
imp 388 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 456 520
imp 388 521
all 522
all 523
all 524
= 384 17
imp 526 89
all 527
imp 528 89
v n10
* 5 530
s 531
+ 532 1
= 533 318
imp 534 89
all 535
imp 536 89
+ 323 531
= 142 538
imp 539 89
all 540
imp 541 89
imp 542 89
imp 537 543
imp 544 89
imp 310 545
imp 392 546
all 547
all 548
imp 549 428
imp 550 89
imp 551 89
imp 290 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
v n8
* 561 5
+ 17 562
* 561 1
+ 51 564
= 563 565
imp 566 89
all 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 572 89
imp 560 573
imp 574 89
imp 575 89
all 576
imp 577 89
= 271 5
imp 579 89
all 580
imp 581 89
imp 578 582
imp 582 578
imp 584 89
imp 583 585
imp 586 89
all 587
imp 588 89
imp 529 589
imp 590 89
imp 487 573
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 508
imp 508 596
imp 598 89
imp 597 599
imp 600 89
all 601
imp 602 89
imp 388 603
imp 604 89
= 59 127
imp 606 89
all 607
imp 608 89
= 59 17
imp 610 89
all 611
imp 612 89
imp 613 256
imp 609 614
all 615
= 384 69
imp 617 89
all 618
imp 619 89
* 530 457
* 5 621
s 622
+ 623 1
= 624 318
imp 625 89
all 626
imp 627 89
+ 323 622
= 142 629
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 310 636
imp 392 637
all 638
all 639
imp 640 428
imp 641 89
imp 642 89
imp 290 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 651 573
imp 652 89
imp 653 89
all 654
imp 655 89
* 367 1
= 657 5
imp 658 89
all 659
imp 660 89
imp 656 661
imp 661 656
imp 663 89
imp 662 664
imp 665 89
all 666
imp 667 89
imp 620 668
imp 669 89
imp 616 670
imp 605 671
imp 591 672
all 673
all 674
all 675
all 676
all 677
* 5 561
s 679
+ 680 1
= 681 318
imp 682 89
all 683
imp 684 89
+ 323 679
= 142 686
imp 687 89
all 688
imp 689 89
imp 690 89
imp 685 691
imp 692 89
imp 310 693
imp 295 694
all 695
all 696
+ 412 1
= 698 341
imp 699 89
all 700
imp 701 89
+ 346 142
= 17 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 89
imp 697 711
imp 712 89
imp 713 89
imp 290 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 439 499
imp 723 89
imp 724 89
all 725
imp 726 89
* 561 311
= 184 728
imp 729 89
all 730
imp 731 89
imp 732 473
all 733
all 734
* 311 142
s 736
* 737 5
s 738
= 337 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 127
= 17 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
imp 752 89
imp 735 753
imp 754 89
imp 755 89
imp 290 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 499
imp 765 89
imp 766 89
all 767
imp 768 89
imp 727 769
imp 769 727
imp 771 89
imp 770 772
imp 773 89
imp 722 774
all 775
all 776
all 777
all 778
all 779
= 247 5
imp 781 89
all 782
imp 783 89
= 1 5
imp 257 785
imp 613 786
all 787
imp 788 89
imp 784 789
imp 790 89
imp 697 355
imp 792 89
imp 793 89
imp 290 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
= 8 142
imp 803 89
all 804
imp 805 89
= 127 1
imp 560 807
all 808
imp 809 89
imp 806 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 508 815
imp 802 816
all 817
all 818
all 819
imp 791 820
all 821
= 247 338
imp 823 89
all 824
imp 825 89
= 59 311
imp 827 89
all 828
imp 829 89
= 1 338
imp 257 831
imp 830 832
all 833
imp 834 89
imp 826 835
imp 836 89
s 561
= 184 838
imp 839 89
all 840
imp 841 89
imp 842 473
all 843
all 844
+ 339 1
s 312
* 847 5
s 848
= 846 849
imp 850 89
all 851
imp 852 89
* 1 849
+ 854 338
= 17 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 853 860
imp 861 89
imp 862 89
imp 845 863
imp 864 89
imp 865 89
imp 290 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
imp 873 89
= 184 561
imp 875 89
all 876
imp 877 89
imp 878 473
all 879
all 880
* 312 5
s 882
= 698 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 142
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
imp 896 89
imp 881 897
imp 898 89
imp 899 89
imp 290 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
= 1 17
imp 909 89
imp 910 613
imp 609 911
imp 908 912
imp 874 913
imp 837 914
all 915
all 916
all 917
all 918
all 919
imp 295 473
all 921
all 922
imp 923 711
imp 924 89
imp 925 89
imp 290 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
= 127 59
= 442 5
imp 936 89
all 937
imp 938 89
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 943 89
imp 934 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 388 955
all 956
imp 791 957
all 958
imp 959 89
imp 920 960
imp 961 89
imp 962 89
imp 822 963
imp 964 89
imp 965 89
imp 780 966
imp 967 89
imp 968 89
imp 678 969
imp 970 89
imp 971 89
imp 525 972
imp 973 89
imp 974 522
imp 383 975
all 976
all 977
all 978
= 7 17
imp 980 89
all 981
imp 982 89
imp 215 983
all 984
all 985
= 698 339
imp 987 89
all 988
imp 989 89
+ 413 127
= 991 338
* 412 1
+ 993 17
= 994 338
imp 995 219
imp 992 996
imp 990 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
= 184 336
imp 1005 89
all 1006
imp 1007 89
* 336 1
+ 1009 17
= 1010 142
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
= 7 336
imp 1018 89
all 1019
imp 1020 89
+ 1009 5
= 1022 142
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 119
imp 1017 1030
all 1031
all 1032
all 1033
all 1034
* 297 1
+ 1036 5
= 1037 142
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 301 1042
imp 1043 89
imp 310 1044
all 1045
all 1046
all 1047
all 1048
* 336 142
s 1050
= 184 1051
imp 1052 89
all 1053
imp 1054 89
* 1 1051
+ 1056 17
= 338 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1055 1062
imp 1063 89
= 7 1051
imp 1065 89
all 1066
imp 1067 89
+ 1056 5
= 338 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 119
imp 1064 1077
all 1078
all 1079
all 1080
all 1081
all 1082
= 184 0
imp 1084 89
all 1085
imp 1086 89
* 5 311
s 1088
+ 1089 1
= 1090 318
imp 1091 89
all 1092
imp 1093 89
+ 323 1088
= 142 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 310 1102
imp 1087 1103
all 1104
all 1105
= 337 277
imp 1107 89
all 1108
imp 1109 89
+ 282 127
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1110 1116
imp 1117 89
imp 1118 89
imp 1106 1119
imp 1120 89
imp 1121 89
imp 290 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 256
all 1131
all 1132
= 384 6
imp 1134 89
all 1135
imp 1136 89
all 1137
= 1022 17
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1021 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
all 1148
all 1149
imp 1044 310
all 1151
all 1152
all 1153
all 1154
imp 310 89
all 1156
imp 1157 89
all 1158
all 1159
all 1160
= 184 312
imp 1162 89
all 1163
imp 1164 89
imp 1165 408
all 1166
all 1167
s 412
* 1169 5
s 1170
= 337 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 127
= 17 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 89
imp 1168 1185
imp 1186 89
imp 1187 89
imp 290 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
* 1 127
= 5 1197
imp 1198 89
imp 802 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1196 1204
all 1205
all 1206
all 1207
imp 388 620
imp 529 1209
all 1210
all 1211
imp 439 388
all 1213
all 1214
imp 388 1215
all 1216
imp 802 119
imp 722 1218
all 1219
all 1220
all 1221
all 1222
= 271 69
imp 1224 89
all 1225
imp 1226 89
imp 275 1227
all 1228
all 1229
all 1230
imp 188 123
all 1232
all 1233
= 25 69
imp 1235 89
all 1236
imp 1237 89
imp 388 1238
all 1239
all 1240
= 8 127
imp 1242 89
all 1243
imp 1244 89
imp 1245 613
imp 388 1246
all 1247
imp 136 89
imp 1248 1249
imp 1250 89
imp 1251 89
imp 388 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
all 1257
all 1258
imp 388 212
all 1260
* 5 5
* 5 1262
s 1263
= 58 1264
imp 1265 89
all 1266
imp 1267 89
imp 388 1268
all 1269
* 367 59
* 163 70
= 1271 1272
all 1273
all 1274
all 1275
all 1276
= 384 142
imp 1278 89
all 1279
imp 1280 89
= 59 338
imp 1282 89
all 1283
imp 1284 89
imp 806 1285
imp 388 1286
all 1287
= 25 127
imp 1289 89
all 1290
imp 1291 89
* 183 338
s 1293
* 1294 5
* 336 338
s 1296
* 1297 1
s 1298
= 1295 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 983 1306
imp 1292 1307
imp 1288 1308
imp 1281 1309
all 1310
all 1311
all 1312
all 1313
s 70
* 5 1315
+ 1316 1
* 17 1317
s 1318
s 69
* 1320 1315
= 1319 1321
all 1322
all 1323
all 1324
imp 219 609
imp 388 1326
all 1327
= 7 127
imp 1329 89
all 1330
imp 1331 89
* 6 142
s 1333
* 1334 1
* 1051 17
s 1336
= 1335 1337
imp 1338 89
all 1339
imp 1340 89
imp 1332 1341
all 1342
imp 1343 89
all 1344
imp 1345 89
imp 1328 1346
imp 529 1347
all 1348
all 1349
s 1009
+ 367 5
* 1351 1352
+ 17 1353
* 1 1352
+ 1355 17
* 1356 336
+ 1357 5
= 1354 1358
all 1359
all 1360
all 1361
all 1362
* 1051 1
= 1364 5
imp 1365 89
all 1366
imp 1367 89
+ 338 5
= 1369 1057
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1055 1374
imp 1375 89
imp 1368 1376
imp 1064 1377
all 1378
all 1379
all 1380
all 1381
all 1382
= 384 127
imp 1384 89
all 1385
imp 1386 89
imp 1245 255
imp 388 1388
all 1389
= 5 1057
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1055 1395
imp 1396 89
= 184 338
imp 1398 89
all 1399
imp 1400 89
* 183 311
s 1402
= 7 1403
imp 1404 89
all 1405
imp 1406 89
* 1 1403
+ 1408 5
= 291 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1407 1414
imp 1415 89
= 127 1409
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1407 1421
imp 1422 89
imp 1416 1423
imp 1401 1424
all 1425
all 1426
imp 1427 89
imp 1397 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1245 1433
imp 1390 1434
imp 1387 1435
all 1436
all 1437
all 1438
all 1439
imp 310 806
all 1441
all 1442
all 1443
all 1444
= 143 5
imp 1446 89
all 1447
imp 1448 89
* 183 142
s 1450
= 7 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 5
= 127 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
imp 1416 1464
imp 1401 1465
all 1466
all 1467
imp 1468 89
all 1469
imp 1470 89
imp 1449 1471
imp 1248 1472
imp 388 1473
all 1474
all 1475
all 1476
all 1477
* 183 291
s 1479
= 7 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 5
= 561 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 310
imp 392 1494
all 1495
all 1496
imp 1497 89
imp 427 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
all 1506
all 1507
all 1508
all 1509
* 183 561
s 1511
= 7 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 5
= 457 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
imp 1525 1416
imp 1401 1526
all 1527
all 1528
= 184 127
imp 1530 89
all 1531
imp 1532 89
= 338 1457
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1455 1538
imp 1539 89
imp 1540 1416
imp 1533 1541
imp 1529 1542
all 1543
all 1544
all 1545
all 1546
all 1547
all 1548
all 1549
* 127 338
s 1551
+ 1552 1
= 1553 1171
imp 1554 89
all 1555
imp 1556 89
+ 1176 1551
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1557 1563
imp 1564 89
imp 1565 89
imp 1168 1566
imp 1567 89
imp 1568 89
imp 290 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 439 1577
all 1578
all 1579
all 1580
* 5 338
s 1582
+ 1583 1
= 1584 318
imp 1585 89
all 1586
imp 1587 89
+ 323 1582
= 142 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 310 1596
imp 1087 1597
all 1598
all 1599
imp 290 89
imp 1600 1601
imp 1602 89
imp 1603 89
imp 290 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
all 1612
imp 439 89
all 1614
imp 1615 89
all 1616
all 1617
= 184 51
imp 1619 89
all 1620
imp 1621 89
imp 1622 1597
all 1623
all 1624
* 246 5
s 1626
= 337 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 127
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1625 1641
imp 1642 89
imp 1643 89
imp 290 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
all 1652
imp 207 123
imp 508 1654
all 1655
all 1656
= 48 5
imp 1658 89
all 1659
imp 1660 89
imp 1661 206
all 1662
imp 613 119
imp 508 1664
all 1665
all 1666
= 59 51
imp 1668 89
all 1669
imp 1670 89
imp 1671 256
all 1672
imp 1671 89
imp 791 1674
all 1675
+ 561 311
= 184 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 473
all 1682
all 1683
* 338 127
s 1685
+ 1686 1
+ 311 142
s 1688
* 1689 5
s 1690
= 1687 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 1685
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 89
imp 1684 1705
imp 1706 89
imp 1707 89
imp 290 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 487 1716
all 1717
all 1718
imp 439 1719
all 1720
all 1721
all 1722
imp 439 764
all 1724
all 1725
imp 439 1726
all 1727
all 1728
all 1729
imp 974 380
imp 383 1731
all 1732
all 1733
all 1734
imp 231 89
all 1736
imp 1737 89
imp 1738 206
all 1739
imp 613 613
imp 102 1741
all 1742
imp 1743 89
imp 92 1744
imp 1745 89
imp 1746 89
imp 102 1747
imp 1748 89
all 1749
+ 69 1
= 1751 127
imp 1752 89
imp 1332 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 388 1761
all 1762
all 1763
= 17 0
imp 1765 258
+ 271 5
= 1767 142
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1332 1772
imp 1773 89
imp 1387 1774
imp 1775 89
imp 1766 1776
imp 1777 89
imp 1755 1778
all 1779
all 1780
all 1781
all 1782
= 5 0
imp 1784 909
+ 70 5
= 1786 127
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 983 1791
imp 1792 89
imp 529 1793
imp 1794 89
imp 1785 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
all 1800
all 1801
imp 609 613
imp 255 1803
all 1804
imp 1805 89
imp 613 1806
imp 1807 89
imp 1808 89
imp 609 1809
imp 1810 89
imp 255 613
imp 609 1812
all 1813
imp 1814 89
imp 609 1815
imp 1816 89
imp 1817 89
imp 613 1818
imp 1819 89
imp 1811 1820
all 1821
all 1822
all 1823
= 271 18
imp 1825 89
all 1826
imp 1827 89
imp 1828 582
imp 275 1829
all 1830
all 1831
all 1832
imp 1828 275
imp 582 1834
all 1835
all 1836
all 1837
+ 17 163
+ 0 271
= 1839 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 508
all 1848
all 1849
+ 142 440
+ 127 442
= 1851 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
+ 127 440
+ 17 442
= 1860 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
= 1851 1861
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1868 1875
imp 1859 1876
all 1877
all 1878
all 1879
all 1880
* 142 5
+ 127 1882
* 142 1
+ 17 1884
= 1883 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
+ 17 1882
+ 127 1884
= 1893 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1892 1901
all 1902
all 1903
all 1904
= 1884 127
imp 1906 89
all 1907
imp 1908 89
imp 1892 1868
imp 1909 1910
all 1911
all 1912
all 1913
all 1914
imp 508 1847
all 1916
all 1917
imp 1285 613
imp 255 1919
all 1920
imp 1921 89
imp 255 1922
imp 1923 89
imp 1924 89
imp 609 1925
imp 1926 89
imp 609 1919
all 1928
imp 1929 89
imp 255 1930
imp 1931 89
imp 1932 89
imp 613 1933
imp 1934 89
imp 1927 1935
imp 1859 1936
all 1937
all 1938
all 1939
all 1940
imp 1765 1784
= 7 142
imp 1943 89
all 1944
imp 1945 89
+ 367 1
= 1947 142
imp 1948 89
imp 1946 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1387 1954
imp 1955 89
imp 1942 1956
imp 1957 89
imp 1755 1958
all 1959
all 1960
all 1961
all 1962
imp 1784 206
imp 529 1758
imp 1965 89
imp 1964 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
all 1971
all 1972
= 337 338
imp 1974 89
all 1975
imp 1976 89
* 142 127
+ 1978 17
= 1979 338
imp 1980 89
imp 1977 1981
imp 1982 89
= 7 338
imp 1984 89
all 1985
imp 1986 89
+ 1882 1
= 1988 338
imp 1989 89
imp 1987 1990
imp 1991 89
= 127 5
= 17 1
imp 1994 89
imp 1993 1995
imp 1996 89
imp 1992 1997
imp 1983 1998
all 1999
all 2000
all 2001
all 2002
all 2003
all 2004
imp 1778 1755
imp 1958 2006
imp 1387 2007
all 2008
all 2009
all 2010
all 2011
imp 1778 1752
imp 1958 2013
all 2014
all 2015
all 2016
all 2017
+ 142 271
= 1839 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1797 2026
all 2027
all 2028
all 2029
= 127 0
= 5 17
imp 2031 2032
= 184 142
imp 2034 89
all 2035
imp 2036 89
+ 1884 17
= 2038 127
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 1281 2045
imp 2046 89
imp 2033 2047
imp 2048 89
imp 1285 1812
all 2050
imp 2051 89
imp 609 2052
imp 2053 89
imp 2054 89
imp 255 2055
imp 2056 89
imp 1935 2057
imp 2049 2058
all 2059
all 2060
all 2061
all 2062
imp 1811 89
all 2064
imp 2065 89
imp 1292 2066
all 2067
all 2068
all 2069
all 2066
all 2071
imp 508 582
imp 275 2073
all 2074
all 2075
all 2076
= 657 163
imp 2078 89
all 2079
imp 2080 89
imp 508 2081
all 2082
all 2083
all 2084
imp 1765 89
imp 2081 508
imp 2086 2087
all 2088
all 2089
all 2090
= 271 338
imp 2092 89
all 2093
imp 2094 89
= 271 142
imp 2096 89
all 2097
imp 2098 89
imp 1285 255
imp 830 2100
all 2101
imp 2102 89
imp 2099 2103
imp 2104 89
imp 2105 89
imp 2095 2106
imp 2107 89
* 17 338
= 59 2109
imp 2110 89
all 2111
imp 2112 89
* 17 142
= 59 2114
imp 2115 89
all 2116
imp 2117 89
* 17 127
= 59 2119
imp 2120 89
all 2121
imp 2122 89
imp 2118 2123
imp 2113 2124
imp 2108 2125
all 2126
all 2127
all 2128
all 2129
all 2130
imp 119 508
all 2132
all 2133
= 55 17
imp 2135 89
all 2136
imp 2137 89
imp 613 1671
imp 609 2139
all 2140
imp 2141 89
imp 97 2142
imp 2143 89
imp 2144 89
imp 2138 2145
imp 2146 89
imp 616 2147
all 2148
all 2149
imp 609 256
imp 613 2151
all 2152
= 59 367
imp 2154 89
all 2155
imp 2156 89
imp 2157 609
imp 609 2157
imp 2159 89
imp 2158 2160
imp 2161 89
imp 2153 2162
all 2163
all 2164
all 2165
imp 255 256
imp 613 2167
all 2168
imp 2157 613
imp 613 2157
imp 2171 89
imp 2170 2172
imp 2173 89
imp 2169 2174
all 2175
all 2176
all 2177
imp 275 89
imp 582 89
imp 1227 89
imp 2180 2181
imp 2179 2182
imp 264 2183
all 2184
all 2185
all 2186
= 266 5
imp 2188 89
all 2189
imp 2190 89
* 5 838
s 2192
+ 2193 1
= 2194 318
imp 2195 89
all 2196
imp 2197 89
+ 323 2192
= 142 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 310 2206
imp 392 2207
all 2208
all 2209
imp 2210 428
imp 2211 89
imp 2212 89
imp 290 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
* 161 1
+ 51 2222
= 5 2223
imp 2224 941
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2221 2229
imp 722 2230
all 2231
all 2232
all 2233
imp 2191 2234
imp 791 2235
imp 974 2236
imp 383 2237
all 2238
= 247 142
imp 2240 89
all 2241
imp 2242 89
= 1 142
imp 257 2244
imp 1285 2245
all 2246
imp 2247 89
imp 2243 2248
imp 2249 89
= 266 142
imp 2251 89
all 2252
imp 2253 89
s 291
= 184 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 694
all 2260
all 2261
s 339
* 2263 5
s 2264
= 337 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 127
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2262 2279
imp 2280 89
imp 2281 89
imp 290 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
s 457
* 5 2291
s 2292
+ 2293 1
= 2294 318
imp 2295 89
all 2296
imp 2297 89
+ 323 2292
= 142 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 310 2306
imp 295 2307
all 2308
all 2309
imp 2310 355
imp 2311 89
imp 2312 89
imp 290 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
+ 51 271
= 1839 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2321 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2290 2335
imp 722 2336
imp 2254 2337
imp 2250 2338
imp 974 2339
imp 383 2340
all 2341
all 2342
all 2343
all 2344
+ 17 142
+ 2346 440
+ 17 127
+ 2348 442
= 2347 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 1859
all 2357
all 2358
all 2359
all 2360
= 266 338
imp 2362 89
all 2363
imp 2364 89
= 846 883
imp 2366 89
all 2367
imp 2368 89
+ 888 338
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2369 2375
imp 2376 89
imp 2377 89
imp 881 2378
imp 2379 89
imp 2380 89
imp 290 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
= 698 849
imp 2390 89
all 2391
imp 2392 89
+ 854 142
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 2401 89
imp 845 2402
imp 2403 89
imp 2404 89
imp 290 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
s 838
= 184 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 473
all 2419
all 2420
s 847
* 2422 5
s 2423
= 337 2424
imp 2425 89
all 2426
imp 2427 89
* 1 2424
+ 2429 127
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2428 2435
imp 2436 89
imp 2437 89
imp 2421 2438
imp 2439 89
imp 2440 89
imp 290 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
s 530
* 5 2450
s 2451
+ 2452 1
= 2453 318
imp 2454 89
all 2455
imp 2456 89
+ 323 2451
= 142 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 310 2465
imp 878 2466
all 2467
all 2468
= 337 883
imp 2470 89
all 2471
imp 2472 89
+ 888 127
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 2481 89
imp 2469 2482
imp 2483 89
imp 2484 89
imp 290 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 2330
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2449 2499
imp 2413 2500
imp 2389 2501
imp 2365 2502
imp 837 2503
imp 974 2504
imp 383 2505
all 2506
all 2507
all 2508
all 2509
all 2510
imp 974 915
imp 383 2512
all 2513
all 2514
all 2515
all 2516
all 2517
imp 392 2466
all 2519
all 2520
imp 2521 428
imp 2522 89
imp 2523 89
imp 290 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
+ 51 1884
= 1893 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2532 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 582
imp 582 2546
imp 2548 89
imp 2547 2549
imp 2550 89
all 2551
imp 2552 89
imp 529 2553
imp 2554 89
imp 2290 2555
imp 722 2556
imp 2254 2557
imp 2250 2558
imp 974 2559
imp 383 2560
all 2561
all 2562
all 2563
all 2564
= 337 849
imp 2566 89
all 2567
imp 2568 89
+ 854 127
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 845 2578
imp 2579 89
imp 2580 89
imp 290 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
v n11
s 2590
* 5 2591
s 2592
+ 2593 1
= 2594 318
imp 2595 89
all 2596
imp 2597 89
+ 323 2592
= 142 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
imp 310 2606
imp 392 2607
all 2608
all 2609
imp 2610 428
imp 2611 89
imp 2612 89
imp 290 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 2541
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
= 1884 5
imp 2627 89
all 2628
imp 2629 89
imp 2626 2630
imp 2630 2626
imp 2632 89
imp 2631 2633
imp 2634 89
all 2635
imp 2636 89
imp 1387 2637
imp 2638 89
imp 2589 2639
imp 2389 2640
imp 2365 2641
imp 837 2642
imp 974 2643
imp 383 2644
= 247 311
imp 2646 89
all 2647
imp 2648 89
= 59 291
imp 2650 89
all 2651
imp 2652 89
= 1 311
imp 257 2654
imp 2653 2655
all 2656
imp 2657 89
imp 2649 2658
imp 2659 89
= 266 311
imp 2661 89
all 2662
imp 2663 89
= 184 457
imp 2665 89
all 2666
imp 2667 89
imp 2668 546
all 2669
all 2670
* 2255 5
s 2672
= 698 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 142
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 89
imp 2671 2687
imp 2688 89
imp 2689 89
imp 290 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
= 184 2291
imp 2699 89
all 2700
imp 2701 89
imp 2702 546
all 2703
all 2704
s 2255
* 2706 5
s 2707
= 337 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 127
= 17 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
imp 2721 89
imp 2705 2722
imp 2723 89
imp 2724 89
imp 290 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
v n12
s 2734
* 5 2735
s 2736
+ 2737 1
= 2738 318
imp 2739 89
all 2740
imp 2741 89
+ 323 2736
= 142 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 310 2750
imp 392 2751
all 2752
all 2753
imp 2754 428
imp 2755 89
imp 2756 89
imp 290 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 2541
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 582
imp 582 2770
imp 2772 89
imp 2771 2773
imp 2774 89
all 2775
imp 2776 89
imp 529 2777
imp 2778 89
imp 2733 2779
imp 2698 2780
imp 2664 2781
imp 2660 2782
imp 974 2783
imp 383 2784
all 2785
= 247 291
imp 2787 89
all 2788
imp 2789 89
= 59 561
imp 2791 89
all 2792
imp 2793 89
= 1 291
imp 257 2795
imp 2794 2796
all 2797
imp 2798 89
imp 2790 2799
imp 2800 89
= 266 291
imp 2802 89
all 2803
imp 2804 89
* 5 2590
s 2806
+ 2807 1
= 2808 318
imp 2809 89
all 2810
imp 2811 89
+ 323 2806
= 142 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
imp 310 2820
imp 295 2821
all 2822
all 2823
imp 2824 711
imp 2825 89
imp 2826 89
imp 290 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2259 2821
all 2836
all 2837
imp 2838 2279
imp 2839 89
imp 2840 89
imp 290 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
v n13
s 2850
* 5 2851
s 2852
+ 2853 1
= 2854 318
imp 2855 89
all 2856
imp 2857 89
+ 323 2852
= 142 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 310 2866
imp 392 2867
all 2868
all 2869
imp 2870 428
imp 2871 89
imp 2872 89
imp 290 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 2541
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 582
imp 582 2886
imp 2888 89
imp 2887 2889
imp 2890 89
all 2891
imp 2892 89
imp 529 2893
imp 2894 89
imp 2849 2895
imp 2835 2896
imp 2805 2897
imp 2801 2898
imp 974 2899
imp 383 2900
all 2901
all 2902
hyp
spec 2564 127 2904
spec 2903 17 2905
spec 2786 5 2906
spec 2645 1 2907
mp 383 2908 2904
mp 974 2909 2904
gen 2910
gen 2911
gen 2912
gen 2913
intro 2914
intro 2915
intro 2916
= 127 208
imp 2918 89
all 2919
spec 213 17 2904
mp 2086 2921 2904
imp 2621 451
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 2630
imp 2630 2927
imp 2929 89
imp 2928 2930
imp 2931 89
all 2932
imp 2933 89
imp 1387 2934
imp 2935 89
* 311 5
+ 17 2937
* 311 1
+ 51 2939
= 2938 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2765 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 508
imp 508 2953
imp 2955 89
imp 2954 2956
imp 2957 89
all 2958
imp 2959 89
imp 388 2960
imp 2961 89
imp 2962 89
all 2963
imp 2493 2541
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2881 499
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 508
imp 508 2974
imp 2976 89
imp 2975 2977
imp 2978 89
all 2979
imp 2980 89
imp 388 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2927 2986
imp 388 2987
imp 974 2988
imp 383 2989
imp 439 2948
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 605 89
all 2996
imp 2997 89
imp 2995 2998
imp 388 2999
imp 974 3000
imp 383 3001
all 3002
spec 978 5 2904
spec 3003 412 3004
spec 2990 17 3005
mp 383 3006 2904
mp 974 3007 2904
= 337 2673
imp 3009 89
all 3010
imp 3011 89
+ 2678 127
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3012 3018
imp 3019 89
imp 3020 89
imp 2671 3021
imp 3022 89
imp 3023 89
imp 290 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 388
imp 392 2821
all 3034
all 3035
imp 3036 428
imp 3037 89
imp 3038 89
imp 290 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 388
all 3048
= 384 338
imp 3050 89
all 3051
imp 3052 89
spec 1216 142 2904
= 384 246
imp 3055 89
all 3056
imp 3057 89
imp 784 388
imp 3058 3059
imp 123 388
imp 529 3061
all 3062
spec 140 51 2904
spec 3063 246 3064
spec 3060 142 3065
spec 117 51 2904
mp 3058 3066 3067
mp 826 2904 2904
intro 3069
intro 3070
mp 836 2904 3071
intro 3072
dne 3073
mp 826 3068 3074
mp 3053 3054 3075
spec 3049 127 3076
spec 3033 17 3077
mp 2389 3078 2904
mp 1387 3008 3079
+ 312 1
= 3081 2673
imp 3082 89
all 3083
imp 3084 89
+ 2678 311
= 17 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 89
imp 2671 3094
imp 3095 89
imp 3096 89
imp 290 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 2668 2607
all 3106
all 3107
imp 3108 3021
imp 3109 89
imp 3110 89
imp 290 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 2330
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 2733 3124
imp 3105 3125
imp 2664 3126
imp 2660 3127
imp 974 3128
imp 383 3129
= 184 530
imp 3131 89
all 3132
imp 3133 89
imp 3134 2821
all 3135
all 3136
* 838 5
s 3138
= 698 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 142
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 3152 89
imp 3137 3153
imp 3154 89
imp 3155 89
imp 290 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
= 184 2450
imp 3165 89
all 3166
imp 3167 89
imp 3168 2821
all 3169
all 3170
* 2414 5
s 3172
= 337 3173
imp 3174 89
all 3175
imp 3176 89
* 1 3173
+ 3178 127
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3177 3184
imp 3185 89
imp 3186 89
imp 3171 3187
imp 3188 89
imp 3189 89
imp 290 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 295 2751
all 3199
all 3200
imp 3201 355
imp 3202 89
imp 3203 89
imp 290 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 2330
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3198 3217
imp 3164 3218
imp 2805 3219
imp 2801 3220
imp 974 3221
imp 383 3222
all 3223
= 247 561
imp 3225 89
all 3226
imp 3227 89
= 59 457
imp 3229 89
all 3230
imp 3231 89
= 1 561
imp 257 3233
imp 3232 3234
all 3235
imp 3236 89
imp 3228 3237
imp 3238 89
= 266 561
imp 3240 89
all 3241
imp 3242 89
* 5 2734
s 3244
+ 3245 1
= 3246 318
imp 3247 89
all 3248
imp 3249 89
+ 323 3244
= 142 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
imp 310 3258
imp 295 3259
all 3260
all 3261
imp 3262 711
imp 3263 89
imp 3264 89
imp 290 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 2259 3259
all 3274
all 3275
imp 3276 2279
imp 3277 89
imp 3278 89
imp 290 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 295 2867
all 3288
all 3289
imp 3290 355
imp 3291 89
imp 3292 89
imp 290 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 2330
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3287 3306
imp 3273 3307
imp 3243 3308
imp 3239 3309
imp 974 3310
imp 383 3311
all 3312
all 3313
spec 2344 142 2904
spec 3314 127 3315
spec 3224 17 3316
spec 3130 5 3317
mp 383 3318 2904
mp 974 3319 2904
mp 837 3320 2904
mp 2365 3321 2904
mp 2389 3322 2904
mp 2413 3323 2904
mp 2969 3080 3324
imp 2953 939
imp 939 2953
imp 3327 89
imp 3326 3328
imp 3329 89
all 3330
imp 3331 89
imp 1281 3332
imp 3333 89
imp 258 89
imp 2824 355
imp 3336 89
imp 3337 89
imp 290 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 392 3259
all 3349
all 3350
imp 3351 428
imp 3352 89
imp 3353 89
imp 290 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
spec 1617 338 2904
spec 3365 5 3366
= 184 2706
imp 3368 89
all 3369
imp 3370 89
imp 3371 2821
all 3372
all 3373
s 2263
* 3375 5
s 3376
= 3081 3377
imp 3378 89
all 3379
imp 3380 89
* 1 3377
+ 3382 311
= 17 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3381 3388
imp 3389 89
imp 3390 89
imp 3374 3391
imp 3392 89
imp 3393 89
imp 290 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
+ 2255 1
= 3403 2265
imp 3404 89
all 3405
imp 3406 89
+ 2270 291
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3407 3413
imp 3414 89
imp 3415 89
imp 2838 3416
imp 3417 89
imp 3418 89
imp 290 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 878 3259
all 3428
all 3429
imp 3430 897
imp 3431 89
imp 3432 89
imp 290 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 842 3259
all 3442
all 3443
+ 838 1
= 3445 849
imp 3446 89
all 3447
imp 3448 89
+ 854 561
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 3444 3458
imp 3459 89
imp 3460 89
imp 290 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 2418 3259
all 3470
all 3471
imp 3472 2438
imp 3473 89
imp 3474 89
imp 290 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3306 89
imp 3483 3484
imp 3469 3485
imp 3441 3486
imp 3243 3487
imp 3239 3488
imp 974 3489
imp 383 3490
= 247 457
imp 3492 89
all 3493
imp 3494 89
= 59 530
imp 3496 89
all 3497
imp 3498 89
= 1 457
imp 257 3500
imp 3499 3501
all 3502
imp 3503 89
imp 3495 3504
imp 3505 89
= 266 457
imp 3507 89
all 3508
imp 3509 89
* 5 2850
s 3511
+ 3512 1
= 3513 318
imp 3514 89
all 3515
imp 3516 89
+ 323 3511
= 142 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 310 3525
imp 2668 3526
all 3527
all 3528
= 846 2673
imp 3530 89
all 3531
imp 3532 89
+ 2678 338
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3533 3539
imp 3540 89
imp 3541 89
imp 3529 3542
imp 3543 89
imp 3544 89
imp 290 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 2702 3526
all 3554
all 3555
= 698 2708
imp 3557 89
all 3558
imp 3559 89
+ 2713 142
= 17 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 3568 89
imp 3556 3569
imp 3570 89
imp 3571 89
imp 290 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
s 2291
= 184 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 3526
all 3586
all 3587
s 2706
* 3589 5
s 3590
= 337 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 127
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 89
imp 3588 3605
imp 3606 89
imp 3607 89
imp 290 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
v n14
s 3617
* 5 3618
s 3619
+ 3620 1
= 3621 318
imp 3622 89
all 3623
imp 3624 89
+ 323 3619
= 142 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 310 3633
imp 878 3634
all 3635
all 3636
imp 3637 2482
imp 3638 89
imp 3639 89
imp 290 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 2330
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3616 3654
imp 3580 3655
imp 3553 3656
imp 3510 3657
imp 3506 3658
imp 974 3659
imp 383 3660
all 3661
= 247 530
imp 3663 89
all 3664
imp 3665 89
= 59 2590
imp 3667 89
all 3668
imp 3669 89
= 1 530
imp 257 3671
imp 3670 3672
all 3673
imp 3674 89
imp 3666 3675
imp 3676 89
= 266 530
imp 3678 89
all 3679
imp 3680 89
* 5 3617
s 3682
+ 3683 1
= 3684 318
imp 3685 89
all 3686
imp 3687 89
+ 323 3682
= 142 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 310 3696
imp 3134 3697
all 3698
all 3699
= 846 3139
imp 3701 89
all 3702
imp 3703 89
+ 3144 338
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3704 3710
imp 3711 89
imp 3712 89
imp 3700 3713
imp 3714 89
imp 3715 89
imp 290 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3168 3697
all 3725
all 3726
= 698 3173
imp 3728 89
all 3729
imp 3730 89
+ 3178 142
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3739 89
imp 3727 3740
imp 3741 89
imp 3742 89
imp 290 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
s 2450
= 184 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 3697
all 3757
all 3758
s 2414
* 3760 5
s 3761
= 337 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 127
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
imp 3775 89
imp 3759 3776
imp 3777 89
imp 3778 89
imp 290 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
v n15
s 3788
* 5 3789
s 3790
+ 3791 1
= 3792 318
imp 3793 89
all 3794
imp 3795 89
+ 323 3790
= 142 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
imp 310 3804
imp 878 3805
all 3806
all 3807
imp 3808 2482
imp 3809 89
imp 3810 89
imp 290 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 2330
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3787 3825
imp 3751 3826
imp 3724 3827
imp 3681 3828
imp 3677 3829
imp 974 3830
imp 383 3831
all 3832
all 3833
= 247 2590
imp 3835 89
all 3836
imp 3837 89
= 59 2734
imp 3839 89
all 3840
imp 3841 89
= 1 2590
imp 257 3843
imp 3842 3844
all 3845
imp 3846 89
imp 3838 3847
imp 3848 89
= 266 2590
imp 3850 89
all 3851
imp 3852 89
* 5 3788
s 3854
+ 3855 1
= 3856 318
imp 3857 89
all 3858
imp 3859 89
+ 323 3854
= 142 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 310 3868
imp 878 3869
all 3870
all 3871
imp 3872 2378
imp 3873 89
imp 3874 89
imp 290 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 842 3869
all 3884
all 3885
imp 3886 2402
imp 3887 89
imp 3888 89
imp 290 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 2418 3869
all 3898
all 3899
imp 3900 2438
imp 3901 89
imp 3902 89
imp 290 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
v n16
s 3912
* 5 3913
s 3914
+ 3915 1
= 3916 318
imp 3917 89
all 3918
imp 3919 89
+ 323 3914
= 142 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 310 3928
imp 878 3929
all 3930
all 3931
imp 3932 2482
imp 3933 89
imp 3934 89
imp 290 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 2330
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3911 3949
imp 3897 3950
imp 3883 3951
imp 3853 3952
imp 3849 3953
imp 974 3954
imp 383 3955
all 3956
all 3957
all 3958
spec 2510 311 2904
spec 3959 17 3960
spec 3834 1 3961
spec 3662 142 3962
spec 3491 127 3963
mp 383 3964 2904
mp 974 3965 2904
mp 2801 3966 2904
mp 2805 3967 2904
mp 3346 3968 2904
imp 1401 3259
all 3970
all 3971
* 336 5
s 3973
= 3445 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 561
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
imp 3987 89
imp 3972 3988
imp 3989 89
imp 3990 89
imp 290 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
subst 3999 338 183 2904 2904
mp 3427 3969 4000
= 3403 3974
imp 4002 89
all 4003
imp 4004 89
+ 3979 291
= 17 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 89
imp 3972 4014
imp 4015 89
imp 4016 89
imp 290 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
= 312 208
refl 339
law 4027
subst 4026 338 183 2904 4028
subst 4025 339 316 4029 2904
mp 3402 4001 4030
imp 2974 582
imp 582 2974
imp 4033 89
imp 4032 4034
imp 4035 89
all 4036
imp 4037 89
imp 529 4038
mp 4037 2904 2904
intro 4040
intro 4041
mp 4039 2904 4042
intro 4043
dne 4044
spec 4036 1 4045
mp 2955 2904 2904
intro 4047
intro 4048
mp 2957 4046 4049
intro 4050
dne 4051
= 5 142
imp 4053 89
= 70 338
imp 4055 89
all 4056
imp 4057 89
imp 831 89
imp 4059 613
imp 830 4060
imp 3441 4061
imp 3469 4062
imp 3239 4063
imp 974 4064
imp 383 4065
+ 2291 1
= 4067 2708
imp 4068 89
all 4069
imp 4070 89
+ 2713 457
= 17 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 3556 4080
imp 4081 89
imp 4082 89
imp 290 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 3529 2687
imp 4092 89
imp 4093 89
imp 290 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 2654 89
imp 4103 613
imp 2653 4104
imp 4102 4105
imp 4091 4106
imp 3506 4107
imp 974 4108
imp 383 4109
all 4110
= 846 3173
imp 4112 89
all 4113
imp 4114 89
+ 3178 338
= 17 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4115 4121
imp 4122 89
imp 4123 89
imp 3727 4124
imp 4125 89
imp 4126 89
imp 290 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 3700 3153
imp 4136 89
imp 4137 89
imp 290 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 912
imp 4135 4147
imp 3677 4148
imp 974 4149
imp 383 4150
all 4151
all 4152
imp 3886 863
imp 4154 89
imp 4155 89
imp 290 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 3872 897
imp 4165 89
imp 4166 89
imp 290 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 912
imp 4164 4176
imp 3849 4177
imp 974 4178
imp 383 4179
all 4180
all 4181
all 4182
spec 2517 311 2904
spec 4183 17 4184
spec 4153 142 4185
spec 4111 1 4186
spec 4066 5 4187
mp 383 4188 2904
mp 974 4189 2904
mp 2801 4190 2904
mp 3427 4191 4000
mp 3346 4192 2904
mp 4058 4193 2904
mp 4054 4194 2904
mp 508 4052 4195
mp 2953 4031 4196
mp 89 2904 4197
intro 4198
gen 4199
mp 3348 3367 4200
intro 4201
dne 4202
intro 4203
dne 4204
mp 3334 2904 4205
intro 4206
subst 2983 1 127 2904 2904
mp 3334 2904 4208
intro 4209
mp 3335 4207 4210
intro 4211
dne 4212
intro 4213
imp 3119 451
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 255
imp 255 4219
imp 4221 89
imp 4220 4222
mp 2959 2904 2904
intro 4224
intro 4225
mp 2961 2904 4226
intro 4227
dne 4228
spec 2958 127 4229
mp 4220 2904 2904
intro 4231
intro 4232
mp 4223 4230 4233
intro 4234
dne 4235
= 846 2708
imp 4237 89
all 4238
imp 4239 89
+ 2713 338
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
imp 4248 89
imp 2705 4249
imp 4250 89
imp 4251 89
imp 290 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 3403 3139
imp 4261 89
all 4262
imp 4263 89
+ 3144 291
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 4272 89
imp 3137 4273
imp 4274 89
imp 4275 89
imp 290 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 3134 2751
all 4285
all 4286
= 337 3139
imp 4288 89
all 4289
imp 4290 89
+ 3144 127
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4291 4297
imp 4298 89
imp 4299 89
imp 4287 4300
imp 4301 89
imp 4302 89
imp 290 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 2330
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 3198 4316
imp 4284 4317
imp 2805 4318
imp 2801 4319
imp 974 4320
imp 383 4321
= 184 2590
imp 4323 89
all 4324
imp 4325 89
imp 4326 3259
all 4327
all 4328
* 2291 5
s 4330
= 698 4331
imp 4332 89
all 4333
imp 4334 89
* 1 4331
+ 4336 142
= 17 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
imp 4344 89
imp 4329 4345
imp 4346 89
imp 4347 89
imp 290 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
= 184 2591
imp 4357 89
all 4358
imp 4359 89
imp 4360 3259
all 4361
all 4362
* 3581 5
s 4364
= 337 4365
imp 4366 89
all 4367
imp 4368 89
* 1 4365
+ 4370 127
= 17 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4369 4376
imp 4377 89
imp 4378 89
imp 4363 4379
imp 4380 89
imp 4381 89
imp 290 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 3306
imp 4356 4391
imp 3243 4392
imp 3239 4393
imp 974 4394
imp 383 4395
all 4396
imp 295 3526
all 4398
all 4399
imp 4400 711
imp 4401 89
imp 4402 89
imp 290 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 2259 3526
all 4412
all 4413
imp 4414 2279
imp 4415 89
imp 4416 89
imp 290 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 295 3634
all 4426
all 4427
imp 4428 355
imp 4429 89
imp 4430 89
imp 290 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 2330
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4425 4444
imp 4411 4445
imp 3510 4446
imp 3506 4447
imp 974 4448
imp 383 4449
all 4450
all 4451
spec 2344 338 2904
spec 4452 142 4453
spec 4397 127 4454
spec 4322 17 4455
mp 383 4456 2904
mp 974 4457 2904
mp 2660 4458 2904
mp 2664 4459 2904
mp 3105 4460 2904
mp 4260 4461 2904
mp 4219 4236 4462
mp 255 4214 4463
mp 3334 2904 4464
intro 4465
gen 4466
mp 2964 3325 4467
intro 4468
dne 4469
mp 2936 2904 4470
intro 4471
gen 4472
mp 2920 2922 4473
intro 4474
dne 4475
mp 2555 2904 4476
intro 4477
imp 2927 508
imp 508 2927
imp 4480 89
imp 4479 4481
imp 4482 89
all 4483
imp 4484 89
imp 388 4485
imp 4486 89
imp 4487 89
all 4488
imp 2964 89
imp 2546 4490
imp 388 4491
imp 974 4492
imp 383 4493
spec 978 1 2904
spec 977 336 4495
spec 4494 5 4496
mp 383 4497 2904
mp 974 4498 2904
imp 881 2482
imp 4500 89
imp 4501 89
imp 290 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 388
imp 560 388
all 4512
spec 1216 127 2904
spec 3060 127 3065
mp 3058 4515 3067
mp 2243 2904 2904
intro 4517
intro 4518
mp 2249 2904 4519
intro 4520
dne 4521
mp 2243 4516 4522
mp 1281 4514 4523
spec 4513 17 4524
spec 4511 5 4525
mp 722 4526 2904
mp 529 4499 4527
imp 2589 2498
imp 2389 4529
imp 2365 4530
imp 837 4531
imp 974 4532
imp 383 4533
imp 295 2607
all 4535
all 4536
imp 4537 355
imp 4538 89
imp 4539 89
imp 290 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 2330
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 2733 4553
imp 2698 4554
imp 2664 4555
imp 2660 4556
imp 974 4557
imp 383 4558
all 4559
imp 2849 3217
imp 2835 4561
imp 2805 4562
imp 2801 4563
imp 974 4564
imp 383 4565
all 4566
all 4567
spec 2344 127 2904
spec 4568 17 4569
spec 4560 5 4570
spec 4534 1 4571
mp 383 4572 2904
mp 974 4573 2904
mp 2250 4574 2904
mp 2254 4575 2904
mp 722 4576 2904
mp 2290 4577 2904
mp 2335 4528 4578
subst 2962 1 17 2904 2904
intro 4580
imp 1087 473
all 4582
all 4583
= 846 277
imp 4585 89
all 4586
imp 4587 89
+ 282 338
= 17 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4588 4594
imp 4595 89
imp 4596 89
imp 4584 4597
imp 4598 89
imp 4599 89
imp 290 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 1087 546
all 4609
all 4610
imp 4611 1119
imp 4612 89
imp 4613 89
imp 290 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 256
spec 1132 142 2904
spec 4623 17 4624
imp 1401 546
all 4626
all 4627
= 3081 3974
imp 4629 89
all 4630
imp 4631 89
+ 3979 311
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 4628 4641
imp 4642 89
imp 4643 89
imp 290 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
subst 4652 127 0 2904 2904
mp 4608 4625 4653
refl 17
law 4655
subst 258 17 51 4654 4656
spec 1672 1 2904
subst 508 17 51 4654 2904
mp 1671 4658 4659
subst 119 51 17 4657 4660
mp 909 4581 4661
intro 4662
imp 2969 609
imp 609 2969
imp 4665 89
imp 4664 4666
mp 4484 2904 2904
intro 4668
intro 4669
mp 4486 2904 4670
intro 4671
dne 4672
spec 4483 17 4673
mp 4664 2904 2904
intro 4675
intro 4676
mp 4667 4674 4677
intro 4678
dne 4679
mp 2969 4680 3324
mp 609 4663 4681
mp 2936 2904 4682
intro 4683
gen 4684
mp 4489 4579 4685
intro 4686
dne 4687
mp 2555 2904 4688
intro 4689
mp 2086 4478 4690
intro 4691
dne 4692
intro 4693
intro 4694
intro 4695
intro 4696
intro 4697
intro 4698
gen 4699
gen 4700
gen 4701
gen 4702
mp 2565 2917 4703
intro 4704
= 3081 2708
imp 4706 89
all 4707
imp 4708 89
+ 2713 311
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4709 4715
imp 4716 89
imp 4717 89
imp 2705 4718
imp 4719 89
imp 4720 89
imp 290 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 2671 3542
imp 4730 89
imp 4731 89
imp 290 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 3335 609
imp 255 4741
imp 4740 4742
imp 4729 4743
imp 2660 4744
= 3403 3173
imp 4746 89
all 4747
imp 4748 89
+ 3178 291
= 17 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 89
imp 3171 4758
imp 4759 89
imp 4760 89
imp 290 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 2244 89
imp 4770 613
imp 1285 4771
imp 3164 4772
imp 4769 4773
imp 2801 4774
all 4775
= 846 4365
imp 4777 89
all 4778
imp 4779 89
+ 4370 338
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 4788 89
imp 4363 4789
imp 4790 89
imp 4791 89
imp 290 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4356 912
imp 4800 4801
imp 3239 4802
all 4803
all 4804
imp 842 3526
all 4806
all 4807
imp 4808 863
imp 4809 89
imp 4810 89
imp 290 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 878 3526
all 4820
all 4821
imp 4822 897
imp 4823 89
imp 4824 89
imp 290 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 912
imp 4819 4834
imp 3506 4835
all 4836
all 4837
all 4838
mp 971 2904 2904
intro 4840
intro 4841
mp 973 2904 4842
intro 4843
dne 4844
mp 968 2904 2904
intro 4846
intro 4847
mp 970 4845 4848
intro 4849
dne 4850
mp 965 2904 2904
intro 4852
intro 4853
mp 967 4851 4854
intro 4855
dne 4856
mp 962 2904 2904
intro 4858
intro 4859
mp 964 4857 4860
intro 4861
dne 4862
mp 920 2904 2904
intro 4864
intro 4865
mp 961 4863 4866
intro 4867
dne 4868
spec 919 142 4869
spec 4839 127 4870
spec 4805 17 4871
spec 4776 5 4872
spec 4745 1 4873
intro 4874
intro 4875
gen 4876
gen 4877
gen 4878
gen 4879
gen 4880
mp 2518 4705 4881
intro 4882
= 5 2114
* 5 142
= 1 4885
* 736 1
+ 51 4887
= 5 4888
= 490 5
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 4897 89
all 4898
* 291 338
* 4900 1
+ 51 4901
= 5 4902
= 564 5
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4908 89
imp 4903 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 3119 4914
imp 4284 4915
* 561 17
* 4917 1
+ 51 4918
= 5 4919
* 457 1
= 4921 5
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 2765 4932
imp 4356 4933
all 4934
* 457 17
* 4936 1
+ 51 4937
= 5 4938
* 530 1
= 4940 5
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4945 89
imp 4939 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 2881 4951
imp 4411 4952
all 4953
all 4954
spec 2238 338 2904
mp 383 4956 2904
mp 974 4957 2904
mp 2660 4958 2904
mp 2664 4959 2904
spec 4955 142 4960
spec 4935 127 4961
spec 4916 1 4962
mp 3105 4963 2904
mp 2493 4964 2904
* 4900 5
= 271 4966
imp 4967 89
all 4968
* 728 17
+ 4970 1882
+ 0 1884
= 4971 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
+ 0 442
= 441 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 2630
spec 1849 17 2904
spec 4988 4887 4989
+ 51 4970
+ 4991 1882
+ 51 0
+ 4993 1884
= 4992 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
* 457 291
* 5002 127
+ 17 5003
+ 5004 440
+ 17 0
+ 5006 442
= 5005 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
+ 5003 440
= 5015 4980
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5014 5022
* 530 561
* 5024 142
+ 17 5025
+ 5026 2937
+ 2348 2939
= 5027 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
+ 5025 2937
+ 127 2939
= 5036 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5035 5044
all 5045
+ 2346 488
+ 2348 490
= 5047 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
+ 142 488
+ 127 490
= 5056 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5055 5064
all 5065
all 5066
spec 2360 17 2904
spec 5067 4887 5068
spec 5046 0 5069
spec 5023 51 5070
+ 51 5003
+ 5072 440
= 5073 1861
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
= 1 4993
add0 51
law 5082
refl 4993
law 5084
subst 5081 4993 51 5083 5085
subst 450 5 4888 2904 2904
subst 5080 51 4993 5086 5087
mp 5001 5071 5088
mp 4979 4990 5089
= 564 17
imp 5091 89
all 5092
imp 5093 89
spec 5092 1 2904
= 728 208
imp 5096 89
all 5097
= 4900 0
imp 5099 89
spec 213 4900 2904
= 0 4900
= 384 728
imp 5103 89
all 5104
imp 5105 89
= 0 1
imp 5107 89
imp 388 5108
spec 204 0 2904
spec 5109 4900 5110
= 384 311
imp 5112 89
all 5113
imp 5114 89
= 384 561
imp 5116 89
all 5117
imp 5118 89
= 384 457
imp 5120 89
all 5121
imp 5122 89
* 457 5
= 384 5124
imp 5125 89
all 5126
imp 5127 89
imp 388 5128
imp 5123 5129
spec 1211 291 2904
spec 5130 338 5131
spec 3060 291 3065
mp 3058 5133 3067
mp 3228 2904 2904
intro 5135
intro 5136
mp 3238 2904 5137
intro 5138
dne 5139
mp 3228 5134 5140
mp 5119 5132 5141
= 3445 4331
imp 5143 89
all 5144
imp 5145 89
+ 4336 561
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 4329 5155
imp 5156 89
imp 5157 89
imp 290 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
= 184 2734
imp 5167 89
all 5168
imp 5169 89
imp 5170 3526
all 5171
all 5172
* 2450 5
s 5174
= 337 5175
imp 5176 89
all 5177
imp 5178 89
* 1 5175
+ 5180 127
= 17 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5179 5186
imp 5187 89
imp 5188 89
imp 5173 5189
imp 5190 89
imp 5191 89
imp 290 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 388
imp 392 3697
all 5202
all 5203
imp 5204 428
imp 5205 89
imp 5206 89
imp 290 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 388
all 5216
spec 1216 291 2904
mp 5119 5218 5141
spec 5217 311 5219
spec 5201 338 5220
mp 5166 5221 2904
mp 5115 5142 5222
mp 5106 5111 5223
= 1 728
refl 4900
law 5226
subst 5225 4900 0 2904 5227
mp 5102 5224 5228
intro 5229
mp 5100 5101 5230
= 562 17
* 562 208
= 5233 235
* 4936 208
* 127 208
= 5235 5236
= 4936 127
imp 5237 5238
* 530 127
* 5240 208
= 5241 236
= 5240 5
imp 5242 5243
all 5244
spec 244 562 2904
spec 5245 17 5246
spec 5239 1 5247
= 4937 271
* 4936 5002
= 5250 1
* 311 561
* 5252 561
* 5253 5
* 17 728
* 291 457
* 5256 457
* 5257 17
= 5258 1
* 338 561
* 5260 5
* 311 457
* 5262 17
= 5263 1
* 338 17
= 5265 1
= 5003 1
* 17 5252
* 127 5002
= 1 5269
= 5269 271
* 1 457
= 4921 5272
spec 66 561 2904
spec 5273 311 5274
refl 5255
law 5276
subst 5271 728 5252 5275 5277
subst 5270 5255 5268 5278 5277
* 5252 17
* 5256 127
= 5281 1
* 17 561
* 311 5283
* 127 457
* 291 5285
= 5286 1
* 17 311
* 5288 561
* 127 291
* 5290 1
* 127 490
= 5291 5292
* 1882 1
* 142 59
= 5294 5295
all 5296
spec 86 17 2904
spec 5297 311 5298
spec 5293 561 5299
* 311 17
* 5301 561
* 291 127
* 5303 457
= 5304 5272
* 1 291
= 490 5306
spec 66 311 2904
spec 5307 17 5308
refl 5302
law 5310
subst 5305 5301 5288 5309 5311
= 1 5304
* 5303 1
* 291 271
= 5314 5315
* 562 1
* 561 59
= 5317 5318
all 5319
spec 86 311 2904
spec 5320 17 5321
spec 5316 561 5322
subst 5313 5302 5284 5323 5311
subst 5287 5302 5289 5312 5324
subst 5287 5289 5268 5300 5325
* 311 4917
* 457 127
* 291 5328
= 5329 490
spec 5273 17 5274
refl 5327
law 5332
subst 5330 4917 5283 5331 5333
* 5256 1
* 291 4921
= 5335 5336
spec 5320 561 5321
spec 5337 17 5338
subst 5282 5327 5284 5334 5339
subst 5282 5284 5268 5326 5340
= 5003 1197
refl 4970
law 5343
subst 5342 728 5252 5275 5344
subst 5267 5280 5268 5341 5345
subst 5267 5268 5255 5279 5346
subst 5266 4970 5255 5347 2904
* 1 17
= 5263 5349
refl 142
law 5351
subst 831 142 5260 2904 5352
refl 5261
law 5354
subst 5350 5260 142 5353 5355
subst 5264 1882 5255 5348 5356
* 5272 17
= 5258 5358
refl 338
law 5360
subst 2654 338 5252 2904 5361
refl 5254
law 5363
subst 5359 5252 338 5362 5364
subst 5259 5261 5255 5357 5365
* 561 561
* 311 5367
* 5 5368
= 1 5258
* 5368 5
* 457 457
* 291 5372
* 5373 17
= 5374 1
* 5 5367
* 311 5376
* 17 5372
* 291 5378
= 5379 1
* 1088 5367
* 17 291
* 5382 1
* 17 490
= 5383 5384
* 163 1
* 127 59
= 5386 5387
all 5388
spec 86 5 2904
spec 5389 311 5390
spec 5385 5367 5391
* 2937 5367
* 291 17
* 5394 5372
* 1 5372
= 5395 5396
spec 5307 5 5308
refl 5393
law 5399
subst 5397 2937 1088 5398 5400
= 1 5395
* 5394 1
* 291 70
= 5403 5404
spec 5320 5 5321
spec 5405 5367 5406
subst 5402 5393 5377 5407 5400
subst 5380 5393 5381 5401 5408
subst 5380 5381 5369 5392 5409
* 5367 5
* 311 5411
* 5372 17
* 291 5413
= 5414 490
= 5413 1
* 561 679
* 17 457
* 457 5418
= 5419 1
* 679 561
* 5418 1
* 17 4921
= 5422 5423
spec 5389 561 5390
spec 5424 561 5425
* 562 561
* 4936 457
= 5428 5272
spec 5273 5 5274
refl 5427
law 5431
subst 5429 562 679 5430 5432
= 1 5428
* 457 70
= 4937 5435
* 530 5
* 5437 1
* 530 59
= 5438 5439
all 5440
spec 86 561 2904
spec 5441 5 5442
spec 5436 561 5443
subst 5434 5427 5417 5444 5432
subst 5420 5427 5421 5433 5445
subst 5420 5421 5376 5426 5446
* 561 562
* 457 4936
= 5449 4921
refl 5448
law 5451
subst 5450 562 679 5430 5452
* 5372 1
* 457 4921
= 5454 5455
spec 5441 561 5442
spec 5456 5 5457
subst 5416 5448 5417 5453 5458
subst 5416 5417 5376 5447 5459
refl 5412
law 5461
subst 5415 5411 5376 5460 5462
* 5373 1
* 291 5454
= 5464 5465
spec 5320 5367 5321
spec 5466 5 5467
subst 5375 5412 5377 5463 5468
subst 5375 5377 5369 5410 5469
= 5258 5349
spec 5337 561 5338
subst 5471 5253 5368 5472 5364
subst 5259 5371 5369 5470 5473
subst 5370 5254 5369 5474 5364
* 679 5252
* 5418 5256
= 5477 1
* 561 5252
* 5 5479
* 457 5256
* 17 5481
= 5482 70
= 5481 1
* 728 561
* 5002 457
= 5486 5272
refl 5485
law 5488
subst 5487 728 5252 5275 5489
= 1 5486
* 5002 1
* 457 490
= 5492 5493
spec 5441 311 5442
spec 5494 561 5495
subst 5491 5485 5479 5496 5489
subst 5484 5485 5253 5490 5497
subst 5484 5253 5368 5472 5498
refl 5480
law 5500
subst 5483 5479 5368 5499 5501
spec 5424 5252 5425
subst 5478 5480 5369 5502 5503
* 679 728
* 5418 5002
= 5506 5422
refl 5505
law 5508
subst 5507 728 5252 5275 5509
* 1 5002
= 5250 5511
* 562 728
refl 5513
law 5514
subst 5512 562 679 5430 5515
subst 5251 5505 5476 5510 5516
subst 5251 5476 5369 5504 5517
subst 5251 5369 5254 5475 5518
subst 5251 5254 5255 5366 5519
subst 5249 728 208 2904 5520
mp 5234 5248 5521
mp 5232 2904 5522
intro 5523
gen 5524
mp 5098 5231 5525
intro 5526
dne 5527
mp 4890 5095 5528
intro 5529
mp 5094 2904 5530
mp 89 2904 5531
intro 5532
gen 5533
mp 4969 5090 5534
intro 5535
dne 5536
intro 5537
mp 4894 2904 2904
intro 5539
intro 5540
mp 4896 2904 5541
intro 5542
dne 5543
mp 4894 5538 5544
intro 5545
mp 4889 2904 2904
intro 5547
intro 5548
mp 4896 2904 5549
intro 5550
dne 5551
mp 4889 5546 5552
intro 5553
mp 4897 5554 2904
mp 89 2904 5555
intro 5556
gen 5557
mp 4899 4965 5558
intro 5559
dne 5560
intro 5561
mp 2329 2904 2904
intro 5563
intro 5564
mp 2494 2904 5565
intro 5566
dne 5567
mp 2329 5562 5568
intro 5569
mp 2493 2904 2904
intro 5571
intro 5572
mp 2494 2904 5573
intro 5574
dne 5575
mp 2493 5570 5576
intro 5577
mp 2495 5578 2904
mp 89 2904 5579
intro 5580
gen 5581
mp 2497 2904 5582
intro 5583
dne 5584
intro 5585
intro 5586
* 142 291
s 5588
+ 5589 1
= 5590 2424
imp 5591 89
all 5592
imp 5593 89
+ 2429 5588
= 17 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
imp 5602 89
imp 2421 5603
imp 5604 89
imp 5605 89
imp 290 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 3585 546
all 5615
all 5616
= 698 3591
imp 5618 89
all 5619
imp 5620 89
+ 3596 142
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
imp 5629 89
imp 5617 5630
imp 5631 89
imp 5632 89
imp 290 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5617 3605
imp 5642 89
imp 5643 89
imp 290 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 119
imp 5641 5653
imp 3756 2821
all 5655
all 5656
= 698 3762
imp 5658 89
all 5659
imp 5660 89
+ 3767 142
= 17 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5661 5667
imp 5668 89
imp 5669 89
imp 5657 5670
imp 5671 89
imp 5672 89
imp 290 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5657 3776
imp 5682 89
imp 5683 89
imp 290 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 119
imp 5681 5693
all 5694
imp 3262 355
imp 5696 89
imp 5697 89
imp 290 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 119
imp 3273 5707
all 5708
all 5709
s 336
spec 1222 142 2904
spec 5710 5711 5712
spec 5695 1 5713
spec 5654 4885 5714
mp 2449 5715 2904
* 127 561
s 5717
+ 5718 1
= 5719 3591
imp 5720 89
all 5721
imp 5722 89
+ 3596 5717
= 17 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5731 89
imp 5617 5732
imp 5733 89
imp 5734 89
imp 290 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 2733 5743
imp 1165 2821
all 5745
all 5746
s 5285
+ 5748 1
= 5749 1171
imp 5750 89
all 5751
imp 5752 89
+ 1176 5285
= 17 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5753 5759
imp 5760 89
imp 5761 89
imp 5747 5762
imp 5763 89
imp 5764 89
imp 290 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 3047 5773
all 5774
spec 1580 142 2904
spec 5775 336 5776
spec 5744 5 5777
mp 2413 5778 2904
mp 5614 5716 5779
mp 4886 5587 5780
intro 5781
* 338 291
s 5783
+ 5784 1
= 5785 849
imp 5786 89
all 5787
imp 5788 89
+ 854 5783
= 17 5790
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 5789 5795
imp 5796 89
imp 5797 89
imp 845 5798
imp 5799 89
imp 5800 89
imp 290 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 2733 1994
imp 4260 5810
imp 3171 3740
imp 5812 89
imp 5813 89
imp 290 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 3198 119
imp 5822 5823
all 5824
spec 5710 336 5712
spec 5825 5 5826
spec 5811 2114 5827
mp 2413 5828 2904
= 5719 2708
imp 5830 89
all 5831
imp 5832 89
+ 2713 5717
= 17 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
imp 5841 89
imp 2705 5842
imp 5843 89
imp 5844 89
imp 290 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 3032 5853
spec 5775 127 5776
spec 5854 17 5855
mp 2389 5856 2904
mp 5809 5829 5857
mp 4884 5782 5858
intro 5859
intro 5860
intro 5861
intro 5862
intro 5863
intro 5864
intro 5865
gen 5866
gen 5867
gen 5868
gen 5869
gen 5870
mp 2511 4883 5871
intro 5872
+ 338 2937
+ 142 2939
= 5874 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
+ 311 488
+ 338 490
= 5883 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
+ 338 5301
= 5892 5875
imp 5893 89
all 5894
imp 5895 89
spec 5889 5 2904
spec 5894 1 2904
+ 17 1851
+ 17 1852
= 5899 5900
+ 1 5892
+ 142 2937
+ 1 5903
= 5902 5904
= 5892 5903
imp 5905 5906
+ 311 5303
+ 1 5908
= 5909 13
= 5908 5
imp 5910 5911
all 5912
spec 46 1851 2904
spec 5913 1852 5914
spec 5907 17 5915
+ 127 5892
= 5917 1
+ 127 338
+ 5919 5301
= 5920 1
+ 127 142
+ 5922 2937
= 5923 1
* 1 338
+ 5925 2348
+ 127 5903
= 1 5927
= 5927 1
+ 5925 127
+ 17 5930
+ 1088 1
+ 127 5932
+ 1088 128
= 5933 5934
+ 142 8
+ 5 143
= 5936 5937
all 5938
spec 34 17 2904
spec 5939 5925 5940
spec 5935 127 5941
= 5927 128
= 5903 1
+ 127 5925
+ 1 142
= 143 5946
spec 15 127 2904
spec 5947 5925 5948
= 5903 143
* 1 311
= 2939 5951
spec 66 338 2904
spec 5952 1 5953
refl 1852
law 5955
subst 5950 442 5925 5954 5956
subst 5944 5945 5930 5949 5957
refl 5900
law 5959
subst 5943 1852 5930 5958 5960
subst 5929 5931 5926 5942 5961
subst 5928 5900 5926 5962 5960
+ 2348 5925
+ 5922 1088
= 5965 1
+ 17 5945
+ 142 1088
+ 127 5968
= 5969 128
refl 5967
law 5971
subst 5970 5945 5930 5949 5972
+ 5922 1
+ 127 143
= 5974 5975
+ 142 5
+ 5977 1
= 5978 5936
all 5979
spec 23 17 2904
spec 5980 127 5981
spec 5976 5925 5982
subst 5966 5967 5931 5973 5983
subst 5966 5931 5926 5942 5984
= 5923 5974
refl 2349
law 5987
subst 5986 442 5925 5954 5988
subst 5924 5964 5926 5985 5989
subst 5924 5926 5900 5963 5990
subst 5921 2349 5900 5991 2904
+ 1582 2346
= 1 5920
+ 2346 1582
+ 5919 5288
= 5996 1
+ 1582 142
+ 17 5998
+ 5288 1
+ 127 6000
+ 5288 128
= 6001 6002
spec 5939 1582 5940
spec 6003 142 6004
+ 142 1582
+ 17 6006
+ 338 5288
+ 127 6008
= 6009 128
+ 338 1
+ 1 338
= 6011 6012
spec 15 142 2904
spec 6013 1582 6014
refl 6007
law 6016
subst 6010 6006 5998 6015 6017
+ 5919 1
+ 127 6011
= 6019 6020
spec 5980 142 5981
spec 6021 1582 6022
subst 5997 6007 5999 6018 6023
subst 5997 5999 5993 6005 6024
= 5920 6019
spec 5952 5 5953
refl 2347
law 6028
subst 6026 440 1582 6027 6029
subst 5921 5995 5993 6025 6030
subst 5994 2347 5993 6031 6029
= 5917 128
= 5892 1
= 5892 6011
refl 1851
law 6036
subst 6035 440 1582 6027 6037
subst 6034 6006 5998 6015 6038
refl 5899
law 6040
subst 6033 1851 5998 6039 6041
subst 5918 5999 5993 6005 6042
subst 5918 5993 2347 6032 6043
subst 5918 2347 5900 5992 6044
mp 5901 5916 6045
mp 1853 5898 6046
intro 6047
mp 5896 5897 6048
intro 6049
mp 5891 2904 6050
intro 6051
gen 6052
mp 2352 2904 6053
intro 6054
dne 6055
mp 5882 2904 6056
intro 6057
gen 6058
mp 2355 2904 6059
intro 6060
dne 6061
intro 6062
gen 6063
gen 6064
gen 6065
gen 6066
mp 2361 5873 6067
intro 6068
* 5 127
= 1 6070
imp 2321 89
all 6072
imp 2532 89
all 6074
imp 6075 89
spec 1617 336 2904
spec 6076 5 6077
* 1685 1
+ 51 6079
= 5 6080
= 2939 5
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 6089 89
all 6090
imp 4899 89
imp 2493 6092
imp 3105 6093
+ 51 5403
= 5 6095
imp 6096 4909
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 2621 6101
imp 3164 6102
all 6103
imp 3273 4933
all 6105
all 6106
spec 2238 142 2904
mp 383 6108 2904
mp 974 6109 2904
mp 837 6110 2904
mp 2365 6111 2904
spec 6107 127 6112
spec 6104 17 6113
spec 6094 1 6114
mp 2389 6115 2904
mp 2321 6116 2904
imp 2469 897
imp 6118 89
imp 6119 89
imp 290 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
= 1883 2533
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6128 6136
imp 6137 89
spec 4217 5 2904
mp 6128 2904 2904
* 127 0
+ 17 6141
= 6142 2322
imp 6143 89
all 6144
imp 6145 89
spec 6133 0 2904
* 17 0
+ 5 6148
+ 51 70
= 6149 6150
spec 6144 1 2904
= 6142 1
* 736 5
+ 51 6154
= 6155 1
* 1551 1
+ 51 6157
* 142 311
* 6159 5
+ 51 6160
+ 51 64
= 6161 6162
subst 258 17 1551 2904 4656
refl 6158
law 6165
subst 6163 1551 17 6164 6166
* 1 1551
+ 51 6168
= 1 6161
= 6161 384
= 6160 1
* 127 5925
* 142 1088
= 6174 1
* 1197 338
* 4885 1
* 5 1884
= 6177 6178
spec 86 1 2904
spec 85 127 6180
spec 6179 338 6181
* 271 338
* 1882 311
= 6184 5951
* 1 142
= 1884 6186
spec 66 127 2904
spec 6187 1 6188
refl 6183
law 6190
subst 6185 271 1197 6189 6191
= 1 6184
* 440 1
* 338 59
= 6194 6195
all 6196
spec 86 127 2904
spec 6197 1 6198
spec 5296 338 6199
subst 6193 6183 6173 6200 6191
subst 6175 6183 6176 6192 6201
subst 6175 6176 6168 6182 6202
* 127 442
* 142 2937
= 6205 1884
refl 6204
law 6207
subst 6206 442 5925 5954 6208
* 6159 1
* 142 2939
= 6210 6211
spec 6197 338 6198
spec 6212 1 6213
subst 6172 6204 6173 6209 6214
subst 6172 6173 6168 6203 6215
subst 6171 6157 6168 6216 6166
subst 6170 6158 6169 6217 6166
= 6155 384
= 6154 1
= 6154 64
spec 5952 127 5953
refl 6079
law 6223
subst 6221 1685 1551 6222 6224
subst 6220 6157 6168 6216 6225
refl 6080
law 6227
subst 6219 6079 6168 6226 6228
subst 6156 6169 6158 6218 6229
subst 6156 6158 6150 6167 6230
+ 5 0
add0 5
law 6233
= 6142 25
mul0 17
law 6236
refl 6149
law 6238
subst 6235 6148 0 6237 6239
subst 6153 6232 5 6234 6240
subst 6153 5 6080 2904 6241
subst 6153 6080 6150 6231 6242
mp 6151 6152 6243
intro 6244
mp 6146 6147 6245
intro 6246
mp 6135 6140 6247
intro 6248
mp 6138 6139 6249
intro 6250
intro 6251
mp 6086 2904 2904
intro 6253
intro 6254
mp 6088 2904 6255
intro 6256
dne 6257
mp 6086 6252 6258
intro 6259
mp 6081 2904 2904
intro 6261
intro 6262
mp 6088 2904 6263
intro 6264
dne 6265
mp 6081 6260 6266
intro 6267
mp 6089 6268 2904
mp 4219 2904 6269
intro 6270
gen 6271
mp 6091 6117 6272
intro 6273
dne 6274
mp 2969 2904 6275
intro 6276
gen 6277
mp 6073 6078 6278
intro 6279
dne 6280
intro 6281
s 6159
+ 6283 1
= 6284 2265
imp 6285 89
all 6286
imp 6287 89
+ 2270 6159
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
imp 2262 6297
imp 6298 89
imp 6299 89
imp 290 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 2589 119
imp 2413 6309
imp 2705 3569
imp 6311 89
imp 6312 89
imp 290 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 2733 119
imp 6321 6322
all 6323
imp 3346 119
imp 2835 6325
all 6326
all 6327
spec 1222 127 2904
spec 6328 183 6329
spec 6324 1 6330
spec 6310 6070 6331
mp 2290 6332 2904
s 5290
+ 6334 1
= 6335 849
imp 6336 89
all 6337
imp 6338 89
+ 854 5290
= 17 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6339 6345
imp 6346 89
imp 6347 89
imp 845 6348
imp 6349 89
imp 6350 89
imp 290 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 4510 6359
imp 1165 546
all 6361
all 6362
= 5719 1171
imp 6364 89
all 6365
imp 6366 89
+ 1176 5717
= 17 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6367 6373
imp 6374 89
imp 6375 89
imp 6363 6376
imp 6377 89
imp 6378 89
imp 290 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 560 6387
all 6388
spec 1580 127 2904
spec 6389 17 6390
spec 6360 5 6391
mp 722 6392 2904
mp 6308 6333 6393
mp 6071 6282 6394
intro 6395
intro 6396
intro 6397
intro 6398
intro 6399
intro 6400
gen 6401
gen 6402
gen 6403
gen 6404
mp 2345 6069 6405
intro 6406
= 698 2265
imp 6408 89
all 6409
imp 6410 89
+ 2270 142
= 17 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6411 6417
imp 6418 89
imp 6419 89
imp 2262 6420
imp 6421 89
imp 6422 89
imp 290 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 2230
all 6432
all 6433
imp 2233 6434
all 6435
imp 1087 408
all 6437
all 6438
= 698 277
imp 6440 89
all 6441
imp 6442 89
+ 282 142
= 17 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6443 6449
imp 6450 89
imp 6451 89
imp 6439 6452
imp 6453 89
imp 6454 89
imp 290 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
* 5 2255
s 6464
+ 6465 1
= 6466 318
imp 6467 89
all 6468
imp 6469 89
+ 323 6464
= 142 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
imp 310 6478
imp 392 6479
all 6480
all 6481
imp 6482 428
imp 6483 89
imp 6484 89
imp 290 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
+ 51 657
= 5 6494
imp 2630 89
imp 6496 89
imp 6495 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6493 6502
imp 6463 6503
all 6504
all 6505
ind 2233
* 69 51
+ 51 6508
= 1 6509
= 271 51
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6515 89
imp 6510 6516
imp 6517 89
spec 6500 51 2904
= 336 1
* 17 51
* 6521 51
+ 51 6522
* 127 51
* 6524 51
+ 51 6525
* 271 51
+ 51 6527
= 6526 6528
imp 1087 694
all 6530
all 6531
imp 6532 1119
imp 6533 89
imp 6534 89
imp 290 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 256
spec 1132 17 2904
spec 6544 5 6545
mp 6463 6546 2904
refl 5
law 6548
subst 909 5 51 6547 6549
refl 6523
law 6551
subst 6529 51 5 6550 6552
+ 51 17
= 1 6526
= 6526 384
= 6525 1
spec 53 17 2904
= 6525 52
refl 6522
law 6560
subst 6559 6521 17 6558 6561
subst 6557 6521 17 6558 6562
subst 6556 6522 17 6563 6552
subst 6555 6523 6554 6564 6552
+ 17 51
+ 1 127
= 128 6567
spec 15 17 2904
spec 6568 51 6569
+ 127 51
= 1 6571
= 6571 1
s 5006
+ 127 0
s 6575
= 6576 208
add0 17
law 6578
refl 6574
law 6580
subst 6577 5006 17 6579 6581
addS 17 0
law 6583
subst 6573 6574 183 6582 6584
refl 6566
law 6586
subst 6572 6566 183 6585 6587
subst 6520 6566 6554 6570 6588
subst 6520 6554 6523 6565 6589
subst 6520 6523 6509 6553 6590
imp 1622 6479
all 6592
all 6593
+ 2263 1
= 6595 1627
imp 6596 89
all 6597
imp 6598 89
+ 1632 339
= 17 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6599 6605
imp 6606 89
imp 6607 89
imp 6594 6608
imp 6609 89
imp 6610 89
imp 290 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6594 1641
imp 6620 89
imp 6621 89
imp 290 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 1622 2207
all 6631
all 6632
= 698 1627
imp 6634 89
all 6635
imp 6636 89
+ 1632 142
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 6645 89
imp 6633 6646
imp 6647 89
imp 6648 89
imp 290 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6633 1641
imp 6658 89
imp 6659 89
imp 290 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 119
imp 6657 6669
imp 1622 2307
all 6671
all 6672
imp 6673 6646
imp 6674 89
imp 6675 89
imp 290 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6673 1641
imp 6685 89
imp 6686 89
imp 290 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 119
imp 6684 6696
all 6697
imp 295 2466
all 6699
all 6700
imp 6701 711
imp 6702 89
imp 6703 89
imp 290 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6701 355
imp 6713 89
imp 6714 89
imp 290 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 119
imp 6712 6724
all 6725
all 6726
spec 1222 183 2904
spec 6727 51 6728
spec 6698 1 6729
spec 6670 183 6730
imp 1401 2207
all 6732
all 6733
= 698 3974
imp 6735 89
all 6736
imp 6737 89
+ 3979 142
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 89
imp 6734 6747
imp 6748 89
imp 6749 89
imp 290 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
subst 6758 5 51 6547 2904
mp 6630 6731 6759
spec 1652 183 2904
mp 6619 6760 6761
subst 119 183 6509 6591 6762
mp 6510 2904 6763
spec 1675 17 2904
mp 264 6765 2904
mp 6515 6764 6766
intro 6767
mp 6518 6519 6768
intro 6769
intro 6770
intro 6771
gen 6772
gen 6773
mp 6506 6507 6774
= 17 6186
imp 6776 89
imp 4510 6777
imp 6778 89
imp 6779 89
all 6780
= 5 5925
imp 6782 89
imp 3032 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 2589 6788
imp 6363 1185
imp 6790 89
imp 6791 89
imp 290 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
= 5 5951
imp 6801 89
imp 3346 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6800 6807
all 6808
spec 1207 127 2904
spec 6809 17 6810
spec 6789 5 6811
mp 6431 6812 2904
= 17 6080
imp 6814 6087
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 2621 89
all 6820
imp 6821 89
spec 1617 412 2904
spec 6822 1 6823
= 127 4888
imp 6825 4895
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
* 5301 1
+ 51 6831
= 5 6832
imp 6833 4895
imp 6834 89
imp 6835 89
all 6836
imp 3137 3713
imp 6838 89
imp 6839 89
imp 290 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
+ 51 5314
= 5 6849
imp 6850 4909
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 4548 6855
imp 6848 6856
spec 4935 5 2904
spec 6857 1 6858
mp 2698 6859 2904
mp 2532 6860 2904
= 142 4902
imp 6862 4909
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 5170 408
all 6868
all 6869
imp 6870 5189
imp 6871 89
imp 6872 89
imp 290 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 392 694
all 6884
all 6885
imp 6886 428
imp 6887 89
imp 6888 89
imp 290 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
spec 1617 5 2904
spec 6900 311 6901
* 728 1
+ 51 6903
= 338 6904
imp 6905 4927
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
= 142 1
* 561 142
* 6912 17
* 561 6913
+ 51 6914
* 5367 6913
* 6916 1
+ 6915 6917
= 5 6918
imp 6919 89
all 6920
* 2734 561
* 6922 311
s 6923
* 5 6924
s 6925
+ 6926 1
= 6927 318
imp 6928 89
all 6929
imp 6930 89
+ 323 6925
= 142 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6931 6937
imp 6938 89
imp 310 6939
imp 5170 6940
all 6941
all 6942
imp 6943 5189
imp 6944 89
imp 6945 89
imp 290 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
= 564 6913
imp 6955 89
all 6956
imp 6957 89
* 457 338
* 6959 127
= 4921 6960
imp 6961 89
all 6962
imp 6963 89
= 184 2850
imp 6965 89
all 6966
imp 6967 89
* 2850 457
* 6969 291
s 6970
* 5 6971
s 6972
+ 6973 1
= 6974 318
imp 6975 89
all 6976
imp 6977 89
+ 323 6972
= 142 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6978 6984
imp 6985 89
imp 310 6986
imp 6968 6987
all 6988
all 6989
* 2591 5
s 6991
= 337 6992
imp 6993 89
all 6994
imp 6995 89
* 1 6992
+ 6997 127
= 17 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6996 7003
imp 7004 89
imp 7005 89
imp 6990 7006
imp 7007 89
imp 7008 89
imp 290 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
* 457 6960
+ 51 7018
* 5372 6960
* 7020 1
+ 7019 7021
= 5 7022
imp 7023 89
all 7024
imp 7025 89
imp 7017 7026
imp 6964 7027
imp 3510 7028
imp 3506 7029
imp 974 7030
imp 383 7031
= 4940 17
imp 7033 89
all 7034
imp 7035 89
= 184 3617
imp 7037 89
all 7038
imp 7039 89
imp 7040 332
all 7041
all 7042
* 2735 5
s 7044
= 337 7045
imp 7046 89
all 7047
imp 7048 89
* 1 7045
+ 7050 127
= 17 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7049 7056
imp 7057 89
imp 7058 89
imp 7043 7059
imp 7060 89
imp 7061 89
imp 290 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
* 530 17
+ 51 7071
* 530 530
* 7073 17
* 7074 1
+ 7072 7075
= 5 7076
imp 7077 89
all 7078
imp 7079 89
imp 7070 7080
imp 7036 7081
imp 3681 7082
imp 3677 7083
imp 974 7084
imp 383 7085
all 7086
* 5303 5
spec 1734 291 2904
spec 7087 7088 7089
spec 7032 1 7090
mp 383 7091 2904
mp 974 7092 2904
mp 3239 7093 2904
mp 3243 7094 2904
* 291 163
= 7096 7088
spec 6956 163 2904
* 561 161
= 7099 1
* 5 5290
= 1 6913
= 6913 1
* 5290 5
* 142 561
* 7105 17
= 7106 1
* 127 393
* 142 5283
= 7109 1
* 6070 291
* 2114 1
* 17 1884
= 7112 7113
spec 5389 127 5390
spec 7114 291 7115
* 163 291
* 161 561
* 1 561
= 7118 7119
spec 6187 5 6188
refl 7117
law 7122
subst 7120 163 6070 7121 7123
= 1 7118
* 142 70
= 2222 7126
spec 6197 5 6198
spec 7127 291 7128
subst 7125 7117 7108 7129 7123
subst 7110 7117 7111 7124 7130
subst 7110 7111 7101 7116 7131
* 127 488
* 142 4917
= 7134 1884
= 564 7119
spec 66 291 2904
spec 7136 5 7137
refl 7133
law 7139
subst 7135 488 393 7138 7140
* 7105 1
* 142 564
= 7142 7143
spec 6197 291 6198
spec 7144 5 7145
subst 7107 7133 7108 7141 7146
subst 7107 7108 7101 7132 7147
= 6913 5349
spec 7136 127 7137
refl 7088
law 7151
subst 7149 5303 5290 7150 7152
subst 7103 7104 7101 7148 7153
subst 7102 7088 7101 7154 7152
* 291 6070
* 561 2114
= 7157 1
* 5 5303
* 17 6912
= 7160 70
refl 7159
law 7162
subst 7161 5303 5290 7150 7163
* 393 127
* 5283 1
* 17 564
= 7166 7167
spec 5389 291 5390
spec 7168 127 7169
* 488 127
* 4917 142
= 7172 6186
refl 7171
law 7174
subst 7173 488 393 7138 7175
= 1 7172
* 561 70
= 4918 7178
* 5124 1
* 457 59
= 7180 7181
all 7182
spec 86 291 2904
spec 7183 5 7184
spec 7179 127 7185
subst 7177 7171 7156 7186 7175
subst 7158 7171 7165 7176 7187
subst 7158 7165 7159 7170 7188
subst 7158 7159 7101 7164 7189
= 7099 564
refl 7096
law 7192
subst 7191 163 6070 7121 7193
subst 7100 7156 7101 7190 7194
subst 7100 7101 7088 7155 7195
mp 7097 7098 7196
intro 7197
mp 6958 7095 7198
imp 6968 1597
all 7200
all 7201
= 698 6992
imp 7203 89
all 7204
imp 7205 89
+ 6997 142
= 17 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 89
imp 7202 7215
imp 7216 89
imp 7217 89
imp 290 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
s 7088
+ 51 7088
+ 51 6913
= 7229 1
+ 51 7101
s 6913
= 1 7232
= 7232 1
+ 7101 51
* 17 7105
+ 7236 1
+ 1 7236
= 7237 7238
spec 15 7101 2904
spec 7239 51 7240
s 7101
+ 7236 51
= 1 7243
= 7243 1
+ 7101 0
s 7246
+ 7236 0
s 7248
= 7249 208
add0 7101
law 7251
refl 7247
law 7253
subst 7250 7246 7101 7252 7254
addS 7101 0
law 7256
subst 7245 7247 7242 7255 7257
refl 7235
law 7259
subst 7244 7235 7242 7258 7260
= 7232 208
refl 7227
law 7263
subst 7262 7088 7101 7154 7264
subst 7234 7242 7235 7261 7265
subst 7234 7235 7231 7241 7266
subst 7233 7227 7231 7267 7264
= 7229 384
refl 7228
law 7270
subst 7269 7088 7101 7154 7271
subst 7230 7231 7227 7268 7272
subst 807 7228 7227 7273 2904
subst 7226 17 7227 7274 2904
mp 6954 7199 7275
+ 51 5492
= 311 7277
imp 7278 4946
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
* 17 565
* 728 7284
+ 51 7285
= 338 7286
+ 51 5124
* 127 7288
= 4921 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7294 89
imp 7287 7295
imp 7296 89
spec 7281 7284 2904
= 311 1
* 7020 5
+ 7019 7300
= 7301 1
* 561 7105
* 7303 7284
+ 51 7304
* 338 457
* 457 7306
* 7307 7289
+ 51 7308
* 4921 7289
+ 51 7310
= 7309 7311
refl 311
law 7313
subst 2795 311 7105 2904 7314
refl 7305
law 7316
subst 7312 7105 311 7315 7317
* 561 5367
* 142 7319
* 17 7320
* 1 7321
* 142 5367
* 17 7323
+ 7322 7324
+ 51 7325
= 1 7309
= 7309 384
= 7308 1
* 1 5283
+ 7330 17
* 7323 7331
* 338 5372
* 5 5285
+ 7334 127
* 7333 7335
= 7336 1
* 7323 7330
* 7323 17
+ 7338 7339
* 7333 7334
* 7333 127
+ 7341 7342
= 7343 1
+ 7322 7339
* 457 5372
* 338 7346
* 127 7347
* 5 7348
+ 7349 7342
+ 7349 1
= 7350 7351
= 7342 1
* 17 5367
* 142 7354
* 127 5372
* 338 7356
= 7357 1
* 2114 5367
= 6157 6204
spec 5297 142 5298
spec 7360 5367 7361
* 161 5367
* 1685 5372
= 7364 5396
= 442 5925
spec 66 142 2904
spec 7366 17 7367
refl 7363
law 7369
subst 7365 161 2114 7368 7370
= 1 7364
* 338 271
= 6079 7373
* 2937 1
* 311 59
= 7375 7376
all 7377
spec 86 142 2904
spec 7378 17 7379
spec 7374 5367 7380
subst 7372 7363 7355 7381 7370
subst 7358 7363 7359 7371 7382
subst 7358 7359 7324 7362 7383
* 5367 17
* 142 7385
* 5372 127
* 338 7387
= 7388 442
= 7387 1
* 561 5283
* 457 5285
= 7392 1
* 5283 561
* 5285 1
* 127 4921
= 7395 7396
spec 5297 561 5298
spec 7397 561 7398
* 4917 561
* 5328 457
= 7401 5272
refl 7400
law 7403
subst 7402 4917 5283 5331 7404
= 1 7401
* 5328 1
* 457 271
= 7407 7408
spec 5441 17 5442
spec 7409 561 7410
subst 7406 7400 7391 7411 7404
subst 7393 7400 7394 7405 7412
subst 7393 7394 7354 7399 7413
* 561 4917
* 457 5328
= 7416 4921
refl 7415
law 7418
subst 7417 4917 5283 5331 7419
spec 5456 17 5457
subst 7390 7415 7391 7420 7421
subst 7390 7391 7354 7414 7422
refl 7386
law 7424
subst 7389 7385 7354 7423 7425
* 7333 1
* 338 5454
= 7427 7428
spec 7378 5367 7379
spec 7429 17 7430
subst 7353 7386 7355 7426 7431
subst 7353 7355 7324 7384 7432
refl 7345
law 7434
subst 7352 7339 7324 7433 7435
+ 1 7342
= 7343 7437
= 7341 1
* 17 7319
* 1 7440
* 142 7441
* 127 7346
* 5 7443
* 338 7444
= 7445 1
* 142 7440
* 1 7447
* 338 7443
* 5 7449
= 7450 59
= 7449 1
* 2114 7319
spec 7360 7319 7361
* 161 7319
* 1685 7346
* 1 7346
= 7456 7457
refl 7455
law 7459
subst 7458 161 2114 7368 7460
= 1 7456
spec 7374 7319 7380
subst 7462 7455 7447 7463 7460
subst 7452 7455 7453 7461 7464
subst 7452 7453 7321 7454 7465
refl 7448
law 7467
subst 7451 7447 7321 7466 7468
* 6186 7440
* 1582 1
* 5 442
= 7471 7472
spec 85 142 6180
spec 7473 7440 7474
* 1884 7440
* 440 7443
* 1 7443
= 7477 7478
spec 7366 1 7367
refl 7476
law 7481
subst 7479 1884 6186 7480 7482
= 1 7477
spec 7378 1 7379
spec 6196 7440 7485
subst 7484 7476 7442 7486 7482
subst 7446 7476 7470 7483 7487
subst 7446 7470 7448 7475 7488
subst 7446 7448 7322 7469 7489
* 5367 7330
* 142 7491
* 5372 7334
* 338 7493
= 7494 442
= 7493 1
* 1 7354
* 561 7497
* 5 7356
* 457 7499
= 7500 1
* 561 7354
* 1 7502
* 457 7356
* 5 7504
= 7505 59
= 7504 1
* 5283 5367
spec 7397 5367 7398
* 4917 5367
* 5328 5372
= 7511 5396
refl 7510
law 7513
subst 7512 4917 5283 5331 7514
= 1 7511
spec 7409 5367 7410
subst 7516 7510 7502 7517 7514
subst 7507 7510 7508 7515 7518
subst 7507 7508 7440 7509 7519
refl 7503
law 7521
subst 7506 7502 7440 7520 7522
* 7119 7354
* 458 1
* 5 4921
= 7525 7526
spec 85 561 6180
spec 7527 7354 7528
* 564 7354
* 5124 7356
* 1 7356
= 7531 7532
spec 5273 1 5274
refl 7530
law 7535
subst 7533 564 7119 7534 7536
= 1 7531
spec 5441 1 5442
spec 7182 7354 7539
subst 7538 7530 7498 7540 7536
subst 7501 7530 7524 7537 7541
subst 7501 7524 7503 7529 7542
subst 7501 7503 7441 7523 7543
* 561 7330
* 561 7545
* 457 7334
* 457 7547
= 7548 4921
= 7547 1
* 1 7391
* 5 7392
= 7552 59
refl 7551
law 7554
subst 7553 7391 7354 7414 7555
* 7119 5283
spec 7527 5283 7528
* 564 5283
* 5124 5285
* 1 5285
= 7560 7561
refl 7559
law 7563
subst 7562 564 7119 7534 7564
= 1 7560
spec 7182 5283 7539
subst 7566 7559 7545 7567 7564
subst 7550 7559 7557 7565 7568
subst 7550 7557 7551 7558 7569
subst 7550 7551 7497 7556 7570
refl 7546
law 7572
subst 7549 7545 7497 7571 7573
spec 5456 7330 5457
subst 7496 7546 7498 7574 7575
subst 7496 7498 7441 7544 7576
refl 7492
law 7578
subst 7495 7491 7441 7577 7579
spec 7429 7330 7430
subst 7439 7492 7442 7580 7581
subst 7439 7442 7322 7490 7582
refl 7340
law 7584
subst 7438 7338 7322 7583 7585
subst 7344 7345 7325 7436 7586
+ 7334 1
* 7333 7588
+ 7341 7427
= 7589 7590
* 311 7073
* 7592 8
* 7592 5
* 7592 1
+ 7594 7595
= 7593 7596
all 7597
spec 74 7323 2904
spec 7598 7330 7599
spec 7591 17 7600
subst 7337 7340 7325 7587 7601
* 7323 7284
* 7333 7289
= 7604 7427
= 7289 1
+ 51 7119
* 17 7607
+ 51 458
* 127 7609
= 7610 1
+ 17 7330
spec 6568 7330 6569
* 17 7119
+ 6521 7614
* 127 458
+ 6524 7616
= 7617 1
+ 17 7614
+ 127 7616
= 7620 128
= 7616 1
* 5349 561
* 6070 1
* 5 271
= 7624 7625
spec 85 17 6180
spec 7626 561 7627
* 70 561
* 163 457
= 7630 5272
= 271 1197
spec 66 17 2904
spec 7632 1 7633
refl 7629
law 7635
subst 7631 70 5349 7634 7636
= 1 7630
spec 5297 1 5298
spec 5388 561 7639
subst 7638 7629 7614 7640 7636
subst 7622 7629 7623 7637 7641
subst 7622 7623 7330 7628 7642
refl 7619
law 7644
subst 7621 7614 7330 7643 7645
+ 1 7616
= 7617 7647
refl 7615
law 7649
subst 7648 6521 17 6558 7650
subst 7618 7619 7612 7646 7651
* 127 384
+ 6524 271
= 7653 7654
* 142 8
+ 1882 1884
= 7656 7657
all 7658
spec 74 17 2904
spec 7659 51 7660
spec 7655 7119 7661
subst 7611 7615 7612 7652 7662
subst 7611 7612 7331 7613 7663
= 7289 271
= 7288 384
refl 565
law 7667
subst 7666 564 7119 7534 7668
refl 7284
law 7670
subst 7665 565 7607 7669 7671
subst 7606 7608 7331 7664 7672
refl 7603
law 7674
subst 7605 7284 7331 7673 7675
* 1 7289
= 7308 7677
= 7307 1
* 7105 561
* 7306 1
* 338 4921
= 7681 7682
spec 7378 561 7379
spec 7683 561 7684
* 6912 561
* 6959 457
= 7687 5272
spec 5273 142 5274
refl 7686
law 7690
subst 7688 6912 7105 7689 7691
= 1 7687
* 6959 1
* 457 442
= 7694 7695
spec 5441 142 5442
spec 7696 561 7697
subst 7693 7686 7303 7698 7691
subst 7679 7686 7680 7692 7699
subst 7679 7680 7323 7685 7700
refl 7304
law 7702
subst 7678 7303 7323 7701 7703
subst 7329 7603 7332 7676 7704
subst 7329 7332 7325 7602 7705
subst 7328 7304 7325 7706 7317
subst 7327 7305 7326 7707 7317
+ 51 7324
+ 7709 7322
* 127 7333
+ 51 7711
+ 7712 7349
= 7713 1
+ 7324 7322
+ 51 7715
+ 7711 7349
+ 51 7717
= 7718 384
+ 7711 1
+ 1 7711
= 7720 7721
spec 15 7324 2904
spec 7722 7322 7723
refl 7716
law 7725
subst 7719 7715 7325 7724 7726
+ 7712 1
+ 51 7720
= 7728 7729
+ 51 5
+ 7731 1
+ 51 8
= 7732 7733
all 7734
spec 23 51 2904
spec 7735 7324 7736
spec 7730 7322 7737
subst 7714 7716 7326 7727 7738
+ 7709 6917
+ 7712 7300
= 7741 7728
= 7300 1
* 7321 1
* 7348 5
= 7745 1
* 1 7320
* 17 7747
* 5 7347
* 127 7749
= 7750 1
* 5349 7320
spec 7626 7320 7627
* 70 7320
* 163 7347
* 1 7347
= 7755 7756
refl 7754
law 7758
subst 7757 70 5349 7634 7759
= 1 7755
spec 5388 7320 7639
subst 7761 7754 7748 7762 7759
subst 7751 7754 7752 7760 7763
subst 7751 7752 7322 7753 7764
* 7320 1
* 17 7766
* 7347 5
* 127 7768
= 7769 271
= 7768 1
* 1 7319
* 142 7772
* 5 7346
* 338 7774
= 7775 1
* 6186 7319
spec 7473 7319 7474
* 1884 7319
* 440 7346
= 7780 7457
refl 7779
law 7782
subst 7781 1884 6186 7480 7783
= 1 7780
spec 6196 7319 7485
subst 7785 7779 7773 7786 7783
subst 7776 7779 7777 7784 7787
subst 7776 7777 7747 7778 7788
* 7319 1
* 142 7790
* 7346 5
* 338 7792
= 7793 442
= 7792 1
* 1 5367
* 561 7796
* 5 5372
* 457 7798
= 7799 1
* 7119 5367
spec 7527 5367 7528
* 564 5367
* 5124 5372
= 7804 5396
refl 7803
law 7806
subst 7805 564 7119 7534 7807
= 1 7804
spec 7182 5367 7539
subst 7809 7803 7797 7810 7807
subst 7800 7803 7801 7808 7811
subst 7800 7801 7772 7802 7812
* 5367 1
* 561 7814
* 5372 5
* 457 7816
= 7817 4921
= 7816 1
* 561 7119
* 457 458
= 7821 1
* 7119 561
spec 7527 561 7528
* 564 561
* 5124 457
= 7826 5272
refl 7825
law 7828
subst 7827 564 7119 7534 7829
= 1 7826
spec 7182 561 7539
subst 7831 7825 7820 7832 7829
subst 7822 7825 7823 7830 7833
subst 7822 7823 7796 7824 7834
* 561 564
* 457 5124
= 7837 4921
refl 7836
law 7839
subst 7838 564 7119 7534 7840
spec 5456 1 5457
subst 7819 7836 7820 7841 7842
subst 7819 7820 7796 7835 7843
refl 7815
law 7845
subst 7818 7814 7796 7844 7846
* 7346 1
* 457 5454
= 7848 7849
spec 5441 5367 5442
spec 7850 1 7851
subst 7795 7815 7797 7847 7852
subst 7795 7797 7772 7813 7853
refl 7791
law 7855
subst 7794 7790 7772 7854 7856
* 7347 1
* 338 7848
= 7858 7859
spec 7378 7319 7379
spec 7860 1 7861
subst 7771 7791 7773 7857 7862
subst 7771 7773 7747 7789 7863
refl 7767
law 7865
subst 7770 7766 7747 7864 7866
* 7348 1
* 127 7858
= 7868 7869
spec 5297 7320 5298
spec 7870 1 7871
subst 7746 7767 7748 7867 7872
subst 7746 7748 7322 7765 7873
= 7300 64
= 7020 1
* 5367 7236
* 127 7306
* 5372 7878
= 7879 1
* 561 7324
* 457 7711
= 7882 1
* 561 7323
* 17 7884
* 457 7333
* 127 7886
= 7887 271
= 7886 1
* 7105 5367
spec 7683 5367 7684
* 6912 5367
* 6959 5372
= 7893 5396
refl 7892
law 7895
subst 7894 6912 7105 7689 7896
= 1 7893
spec 7696 5367 7697
subst 7898 7892 7884 7899 7896
subst 7889 7892 7890 7897 7900
subst 7889 7890 7320 7891 7901
refl 7885
law 7903
subst 7888 7884 7320 7902 7904
* 5283 7323
spec 7397 7323 7398
* 4917 7323
* 5328 7333
* 1 7333
= 7909 7910
refl 7908
law 7912
subst 7911 4917 5283 5331 7913
= 1 7909
spec 7409 7323 7410
subst 7915 7908 7881 7916 7913
subst 7883 7908 7906 7914 7917
subst 7883 7906 7885 7907 7918
subst 7883 7885 7321 7905 7919
* 561 7236
* 561 7921
* 457 7878
* 457 7923
= 7924 4921
= 7923 1
* 17 7303
* 127 7307
= 7928 271
refl 7927
law 7930
subst 7929 7303 7323 7701 7931
* 5283 7105
spec 7397 7105 7398
* 4917 7105
* 5328 7306
* 1 7306
= 7936 7937
refl 7935
law 7939
subst 7938 4917 5283 5331 7940
= 1 7936
spec 7409 7105 7410
subst 7942 7935 7921 7943 7940
subst 7926 7935 7933 7941 7944
subst 7926 7933 7927 7934 7945
subst 7926 7927 7324 7932 7946
refl 7922
law 7948
subst 7925 7921 7324 7947 7949
spec 5456 7236 5457
subst 7880 7922 7881 7950 7951
subst 7880 7881 7321 7920 7952
= 7020 5454
= 6960 1
* 7306 127
= 7956 1
* 338 5285
= 7958 1
* 2114 561
spec 7360 561 7361
* 1685 457
= 7962 5272
refl 7118
law 7964
subst 7963 161 2114 7368 7965
= 1 7962
spec 7374 561 7380
subst 7967 7118 7109 7968 7965
subst 7959 7118 7960 7966 7969
subst 7959 7960 7236 7961 7970
* 338 5328
= 7972 442
refl 7134
law 7974
subst 7973 4917 5283 5331 7975
spec 7683 17 7684
subst 7957 7134 7109 7976 7977
subst 7957 7109 7236 7971 7978
= 6960 1197
refl 6913
law 7981
subst 7980 6912 7105 7689 7982
subst 7955 7106 7236 7979 7983
refl 6916
law 7985
subst 7954 6913 7236 7984 7986
subst 7876 7877 7321 7953 7987
refl 6917
law 7989
subst 7875 6916 7321 7988 7990
subst 7743 7744 7322 7874 7991
refl 7740
law 7993
subst 7742 6917 7322 7992 7994
+ 1 7300
= 7301 7996
= 7019 384
= 7018 1
= 7018 4921
refl 6914
law 8001
subst 8000 6913 7236 7984 8002
subst 7999 7921 7324 7947 8003
refl 6915
law 8005
subst 7998 6914 7324 8004 8006
refl 6918
law 8008
subst 7997 6915 7709 8007 8009
subst 7302 7740 7710 7995 8010
subst 7302 7710 7326 7739 8011
subst 7302 7326 7305 7708 8012
subst 7302 7305 7286 7318 8013
subst 1994 6918 7286 8014 2904
subst 7299 5 7286 8015 2904
mp 7287 2904 8016
= 4921 7288
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
= 4921 127
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
= 4940 142
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
= 4940 1882
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 4945 8037
imp 8032 8038
imp 3677 8039
* 2590 1
= 8041 17
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
= 8041 5
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
= 8041 69
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8051 8056
imp 8046 8057
imp 3849 8058
all 8059
spec 2186 561 2904
spec 8060 17 8061
spec 8040 565 8062
mp 3506 8063 2904
mp 8027 8064 2904
= 4921 51
imp 8066 89
all 8067
imp 8068 89
spec 1675 561 2904
mp 3506 8070 2904
+ 5124 51
= 4921 8072
imp 8073 89
all 8074
imp 8075 89
= 4921 5124
imp 8077 89
all 8078
imp 8079 89
= 4940 7071
imp 8081 89
all 8082
imp 8083 89
+ 7071 5
= 4940 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 4944
imp 8084 8090
= 8041 18
imp 8092 89
all 8093
imp 8094 89
imp 8095 8050
imp 8045 8096
all 8097
spec 1832 561 2904
spec 8098 564 8099
spec 8091 51 8100
= 564 564
spec 8078 1 2904
refl 564
law 8104
mp 8102 8103 8105
intro 8106
mp 8080 8101 8107
+ 564 51
= 7288 1
= 1 8072
= 8072 1
+ 7119 51
+ 458 1
+ 1 458
= 8114 8115
spec 15 7119 2904
spec 8116 51 8117
+ 1 51
= 8072 8119
refl 8109
law 8121
subst 8120 564 7119 7534 8122
subst 8112 8113 7607 8118 8123
subst 8111 8109 7607 8124 8122
subst 8110 7607 8109 8125 7669
subst 4944 565 8109 8126 2904
mp 8076 8108 8127
mp 8069 8071 8128
intro 8129
mp 8022 8065 8130
mp 7294 8017 8131
intro 8132
mp 7297 7298 8133
intro 8134
mp 7283 2904 8135
intro 8136
gen 8137
mp 6921 7276 8138
intro 8139
dne 8140
intro 8141
imp 4287 4273
imp 8143 89
imp 8144 89
imp 290 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 4326 2867
all 8154
all 8155
imp 8156 5155
imp 8157 89
imp 8158 89
imp 290 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
= 337 4331
imp 8168 89
all 8169
imp 8170 89
+ 4336 127
= 17 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8171 8177
imp 8178 89
imp 8179 89
imp 8156 8180
imp 8181 89
imp 8182 89
imp 290 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
= 338 1
imp 8191 8192
imp 8167 8193
imp 5170 3634
all 8195
all 8196
= 698 5175
imp 8198 89
all 8199
imp 8200 89
+ 5180 142
= 17 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8201 8207
imp 8208 89
imp 8209 89
imp 8197 8210
imp 8211 89
imp 8212 89
imp 290 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8197 5189
imp 8222 89
imp 8223 89
imp 290 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 119
imp 8221 8233
all 8234
imp 295 3805
all 8236
all 8237
imp 8238 711
imp 8239 89
imp 8240 89
imp 290 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8238 355
imp 8250 89
imp 8251 89
imp 290 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 119
imp 8249 8261
all 8262
all 8263
spec 1222 2255 2904
spec 8264 338 8265
spec 8235 142 8266
spec 8194 1 8267
mp 8153 8268 2904
imp 1401 2867
all 8270
all 8271
imp 8272 6747
imp 8273 89
imp 8274 89
imp 290 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
subst 2654 338 5290 2904 5361
imp 6968 694
all 8285
all 8286
imp 8287 7006
imp 8288 89
imp 8289 89
imp 290 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
* 457 2850
= 184 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 2867
all 8304
all 8305
* 291 2590
s 8307
* 8308 5
s 8309
= 337 8310
imp 8311 89
all 8312
imp 8313 89
* 1 8310
+ 8315 127
= 17 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8314 8321
imp 8322 89
imp 8323 89
imp 8306 8324
imp 8325 89
imp 8326 89
imp 290 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8298 8335
* 530 311
= 184 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 3634
all 8342
all 8343
s 6912
* 8345 5
s 8346
= 337 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 127
= 17 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
imp 8360 89
imp 8344 8361
imp 8362 89
imp 8363 89
imp 290 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 487 8372
all 8373
imp 878 2751
all 8375
all 8376
imp 8377 2378
imp 8378 89
imp 8379 89
imp 290 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 2668 2867
all 8389
all 8390
imp 8391 3021
imp 8392 89
imp 8393 89
imp 290 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
* 2590 311
= 184 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 3805
all 8408
all 8409
* 457 142
s 8411
* 8412 5
s 8413
= 337 8414
imp 8415 89
all 8416
imp 8417 89
* 1 8414
+ 8419 127
= 17 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8418 8425
imp 8426 89
imp 8427 89
imp 8410 8428
imp 8429 89
imp 8430 89
imp 290 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 439 8439
all 8440
all 8441
imp 8402 8442
imp 392 3634
all 8444
all 8445
imp 8446 428
imp 8447 89
imp 8448 89
imp 290 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 732 3929
all 8458
all 8459
imp 8460 753
imp 8461 89
imp 8462 89
imp 290 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 439 8471
all 8472
all 8473
imp 8457 8474
all 8475
spec 1729 2255 2904
spec 8476 127 8477
spec 8443 17 8478
mp 8388 8479 2904
spec 8374 291 8480
spec 8336 1 8481
mp 6881 8482 2904
subst 8283 5290 338 8284 8483
mp 4311 8269 8484
mp 6911 8142 8485
mp 6910 2904 8486
intro 8487
gen 8488
mp 6883 6902 8489
intro 8490
dne 8491
intro 8492
mp 6834 2904 5541
intro 8494
dne 8495
mp 4894 8493 8496
intro 8497
mp 6833 2904 2904
intro 8499
intro 8500
mp 6834 2904 8501
intro 8502
dne 8503
mp 6833 8498 8504
intro 8505
mp 6835 8506 2904
mp 6867 2904 8507
intro 8508
gen 8509
mp 6837 6861 8510
intro 8511
dne 8512
mp 6830 2904 8513
intro 8514
gen 8515
mp 6075 6824 8516
intro 8517
dne 8518
intro 8519
mp 6776 2904 2904
intro 8521
intro 8522
mp 6778 2904 8523
intro 8524
dne 8525
mp 6776 8520 8526
intro 8527
mp 4510 2904 2904
intro 8529
intro 8530
mp 6778 2904 8531
intro 8532
dne 8533
mp 4510 8528 8534
intro 8535
mp 6779 8536 2904
mp 6819 2904 8537
intro 8538
gen 8539
mp 6781 6813 8540
intro 8541
dne 8542
intro 8543
intro 8544
gen 8545
gen 8546
intro 8547
gen 8548
mp 6436 6775 8549
intro 8550
intro 8551
intro 8552
intro 8553
gen 8554
mp 2239 6407 8555
intro 8556
imp 1227 582
imp 582 1227
imp 8559 89
imp 8558 8560
imp 255 2151
all 8562
imp 1285 256
imp 613 8564
all 8565
= 59 161
imp 8567 89
all 8568
imp 8569 89
imp 8570 613
imp 613 8570
imp 8572 89
imp 8571 8573
imp 8574 89
imp 8566 8575
all 8576
spec 2177 5 2904
spec 8577 1 8578
spec 2175 17 8579
mp 2247 2904 2904
intro 8581
intro 8582
mp 2249 2904 8583
intro 8584
dne 8585
spec 2246 1 8586
mp 255 8587 2904
mp 257 8588 2904
subst 255 1 127 8589 2904
mp 1909 2904 8590
intro 8591
dne 8592
intro 8593
intro 8594
gen 8595
mp 8563 8580 8596
mp 8558 2904 2904
intro 8598
intro 8599
mp 8561 8597 8600
intro 8601
dne 8602
mp 1227 8603 2904
mp 582 2904 8604
intro 8605
intro 8606
intro 8607
intro 8608
gen 8609
gen 8610
gen 8611
mp 2187 8557 8612
intro 8613
imp 2123 613
imp 613 2123
imp 8616 89
imp 8615 8617
* 127 142
= 59 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 609
imp 609 8623
imp 8625 89
imp 8624 8626
imp 8627 89
imp 8566 8628
imp 8570 255
imp 255 8570
imp 8631 89
imp 8630 8632
imp 8633 89
imp 2153 8634
all 8635
spec 2165 5 2904
spec 8636 17 8637
spec 8629 1 8638
mp 2169 8639 2904
mp 8615 2904 2904
intro 8641
intro 8642
mp 8618 8640 8643
intro 8644
dne 8645
* 5 17
spec 7632 5 7633
subst 508 69 8647 8648 2904
mp 2123 8646 8649
intro 8650
mp 2170 2904 8651
= 1 367
refl 69
law 8654
subst 8653 69 8647 8648 8655
= 70 127
imp 8657 89
all 8658
imp 8659 89
= 70 163
imp 8661 89
all 8662
imp 8663 89
imp 8660 8664
spec 1230 1 2904
spec 1229 5 8666
spec 8665 17 8667
mp 613 8668 2904
subst 508 8647 69 8656 8669
intro 8670
mp 2171 8652 8671
intro 8672
intro 8673
gen 8674
gen 8675
gen 8676
mp 2178 8614 8677
intro 8678
= 59 163
imp 8680 89
all 8681
imp 8682 89
imp 609 1671
imp 613 8684
all 8685
imp 8686 89
imp 2138 8687
imp 8688 89
imp 8689 89
imp 97 8690
imp 8691 89
= 55 127
imp 8693 89
all 8694
imp 8695 89
imp 255 1671
imp 609 8697
all 8698
imp 8699 89
imp 8696 8700
imp 8701 89
imp 8702 89
imp 2138 8703
imp 8704 89
= 59 1978
imp 8706 89
all 8707
imp 8708 89
* 142 51
= 59 8710
imp 8711 89
all 8712
imp 8713 89
imp 8709 8714
imp 8570 8715
imp 8705 8716
= 55 142
imp 8718 89
all 8719
imp 8720 89
imp 1285 1671
imp 255 8722
all 8723
imp 8724 89
imp 8721 8725
imp 8726 89
imp 8727 89
imp 8696 8728
imp 8729 89
= 59 6521
imp 8731 89
all 8732
imp 8733 89
imp 2118 8734
imp 2123 8735
imp 8730 8736
all 8737
imp 830 255
imp 1285 8739
all 8740
imp 8741 89
imp 2095 8742
imp 8743 89
imp 8744 89
imp 2099 8745
imp 8746 89
imp 2113 2123
imp 2118 8748
imp 8747 8749
all 8750
all 8751
spec 2130 1 2904
spec 2129 5 8753
spec 8752 51 8754
spec 8738 17 8755
spec 8717 1 8756
spec 2149 1 2904
spec 2148 5 8758
mp 2153 8759 2904
mp 8692 8757 8760
= 5349 70
spec 8681 17 2904
= 1 163
refl 70
law 8765
subst 8764 70 5349 7634 8766
mp 8762 8763 8767
intro 8768
mp 8683 8761 8769
mp 2157 8770 2904
subst 508 6521 17 6558 8771
intro 8772
mp 2158 2904 8773
= 70 142
imp 8775 89
all 8776
imp 8777 89
= 70 1882
imp 8779 89
all 8780
imp 8781 89
imp 8778 8782
spec 1229 17 8666
spec 8783 5 8784
mp 609 8785 2904
intro 8786
mp 2159 8774 8787
intro 8788
intro 8789
gen 8790
gen 8791
gen 8792
mp 2166 8679 8793
intro 8794
spec 97 5 2904
mp 2138 2904 8796
spec 97 1 2904
mp 97 2904 8798
spec 2133 1 2904
spec 2132 51 8800
spec 8562 1 2904
mp 609 8802 2904
mp 613 8803 2904
mp 256 8801 8804
intro 8805
intro 8806
gen 8807
mp 2141 8799 8808
intro 8809
mp 2144 8797 8810
intro 8811
intro 8812
gen 8813
gen 8814
mp 2150 8795 8815
intro 8816
spec 92 5 2904
subst 582 5 1 2904 8818
intro 8819
gen 8820
gen 8821
mp 2134 8817 8822
intro 8823
imp 1784 89
* 127 311
= 59 8826
imp 8827 89
all 8828
imp 8829 89
= 59 1551
imp 8831 89
all 8832
imp 8833 89
= 59 5588
imp 8835 89
all 8836
imp 8837 89
= 59 6159
imp 8839 89
all 8840
imp 8841 89
imp 8842 613
imp 8838 8843
all 8844
imp 8845 89
imp 8834 8846
imp 8847 89
imp 8848 89
imp 8830 8849
imp 8850 89
imp 8851 89
all 8852
= 59 5260
imp 8854 89
all 8855
imp 8856 89
imp 8857 1803
all 8858
imp 8859 89
imp 613 8860
imp 8861 89
imp 8862 89
imp 8838 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
spec 2071 4885 2904
spec 8868 6070 8869
= 70 8619
imp 8871 89
all 8872
imp 8873 89
= 271 1551
imp 8875 89
all 8876
imp 8877 89
= 271 8826
imp 8879 89
all 8880
imp 8881 89
mp 8848 2904 2904
intro 8883
intro 8884
mp 8850 2904 8885
intro 8886
dne 8887
mp 8845 2904 2904
intro 8889
intro 8890
mp 8847 8888 8891
intro 8892
dne 8893
spec 8844 17 8894
= 2109 2109
spec 8880 338 2904
refl 2109
law 8898
mp 8896 8897 8899
intro 8900
mp 8882 8895 8901
= 2114 2114
spec 8876 142 2904
refl 2114
law 8905
mp 8903 8904 8906
intro 8907
mp 8878 8902 8908
* 142 338
= 271 8910
imp 8911 89
all 8912
imp 8913 89
= 70 8910
imp 8915 89
all 8916
imp 8917 89
imp 582 2630
imp 1909 8919
= 442 17
imp 8921 89
all 8922
imp 8923 89
imp 508 939
imp 8924 8925
all 8926
spec 2076 17 2904
spec 8927 5 8928
spec 8920 8619 8929
= 271 6159
imp 8931 89
all 8932
imp 8933 89
= 271 5588
imp 8935 89
all 8936
imp 8937 89
= 59 5783
imp 8939 89
all 8940
imp 8941 89
imp 8942 609
imp 8857 8943
= 70 6159
imp 8945 89
all 8946
imp 8947 89
all 8944
imp 8949 89
imp 8948 8950
= 70 5588
imp 8952 89
all 8953
imp 8954 89
imp 8951 89
imp 8956 89
imp 8955 8957
mp 8956 2904 2904
intro 8959
intro 8960
mp 8958 2904 8961
intro 8962
dne 8963
mp 8949 2904 2904
intro 8965
intro 8966
mp 8951 8964 8967
intro 8968
dne 8969
spec 8944 17 8970
mp 8938 8971 2904
mp 8934 8972 2904
mp 275 8930 8973
* 338 311
= 59 8975
imp 8976 89
all 8977
imp 8978 89
* 5265 1
= 8980 440
imp 8981 89
all 8982
imp 8983 89
imp 508 8984
= 6831 2937
imp 8986 89
all 8987
imp 8988 89
imp 508 8989
all 8990
spec 2084 127 2904
spec 8991 1 8992
spec 8985 142 8993
imp 2653 830
imp 2794 8995
= 442 311
imp 8997 89
all 8998
imp 8999 89
all 8996
imp 9001 89
imp 9000 9002
= 442 291
imp 9004 89
all 9005
imp 9006 89
imp 9003 89
imp 9008 89
imp 9007 9009
mp 9008 2904 2904
intro 9011
intro 9012
mp 9010 2904 9013
intro 9014
dne 9015
mp 9001 2904 2904
intro 9017
intro 9018
mp 9003 9016 9019
intro 9020
dne 9021
spec 8996 1 9022
= 5294 5588
imp 9024 89
all 9025
imp 9026 89
imp 2031 89
= 142 0
imp 9029 89
imp 8984 508
imp 9030 9031
= 338 0
imp 9033 89
imp 8989 508
imp 9034 9035
all 9036
spec 2090 127 2904
spec 9037 1 9038
spec 9032 311 9039
mp 9028 9040 2904
= 1 1882
refl 271
law 9043
subst 9042 271 5 2904 9044
mp 8955 2904 2904
intro 9046
intro 9047
mp 8958 2904 9048
intro 9049
dne 9050
subst 8857 5 271 9045 9051
mp 9027 9041 9052
mp 2653 9023 9053
= 5294 6159
imp 9055 89
all 9056
imp 9057 89
spec 9032 338 9039
mp 9028 9059 2904
mp 8948 2904 2904
intro 9061
intro 9062
mp 8951 8964 9063
intro 9064
dne 9065
subst 8942 5 271 9045 9066
mp 9058 9060 9067
mp 830 9054 9068
mp 1285 8994 9069
subst 8979 271 5 2904 9070
mp 8918 8974 9071
mp 8914 2904 9072
intro 9073
gen 9074
mp 581 8909 9075
intro 9076
dne 9077
mp 8874 2904 9078
intro 9079
gen 9080
mp 8853 8870 9081
intro 9082
dne 9083
mp 2123 2904 9084
intro 9085
= 1 2119
= 1197 0
subst 909 5 0 2904 6549
spec 49 17 2904
subst 9088 0 5 9089 9090
refl 8647
law 9092
subst 9087 8647 0 9091 9093
spec 102 1 2904
subst 508 0 8647 9094 9095
mp 2123 2904 9096
intro 9097
mp 8825 9086 9098
intro 9099
dne 9100
intro 9101
intro 9102
intro 9103
gen 9104
gen 9105
gen 9106
gen 9107
gen 9108
mp 2131 8824 9109
intro 9110
spec 273 1 2904
= 142 208
imp 9113 89
all 9114
spec 213 127 2904
mp 9028 9116 2904
= 163 17
* 163 208
= 9119 235
* 161 208
= 9121 5236
= 161 127
imp 9122 9123
* 1685 208
= 9125 236
= 1685 5
imp 9126 9127
all 9128
spec 244 163 2904
spec 9129 17 9130
spec 9124 1 9131
= 2222 271
* 161 338
= 9134 1
* 1978 5
* 338 142
* 9137 17
= 9138 1
subst 9139 161 2114 7368 2904
* 5 8619
= 1 9138
* 8619 5
* 8910 17
= 9144 1
* 127 4885
* 142 2109
= 9147 1
* 6070 142
spec 7114 142 7115
* 163 142
= 9134 5925
refl 9151
law 9153
subst 9152 163 6070 7121 9154
= 1 9134
spec 7127 142 7128
subst 9156 9151 9146 9157 9154
subst 9148 9151 9149 9155 9158
subst 9148 9149 9141 9150 9159
* 127 1882
* 142 5265
= 9162 1884
spec 7366 5 7367
refl 9161
law 9165
subst 9163 1882 4885 9164 9166
* 8910 1
* 142 442
= 9168 9169
spec 6197 142 6198
spec 9170 5 9171
subst 9145 9161 9146 9167 9172
subst 9145 9146 9141 9160 9173
= 9138 5349
spec 7366 127 7367
refl 9136
law 9177
subst 9175 1978 8619 9176 9178
subst 9139 9143 9141 9174 9179
subst 9142 9136 9141 9180 9178
subst 9135 9149 9141 9150 9155
subst 9135 9141 9136 9181 9182
subst 9135 9136 2114 9140 9183
subst 9133 142 208 2904 9184
mp 9120 9132 9185
mp 9118 2904 9186
intro 9187
gen 9188
mp 9115 9117 9189
intro 9190
dne 9191
mp 505 9112 9192
intro 9193
mp 275 2904 9194
intro 9195
gen 9196
mp 2080 2904 9197
intro 9198
dne 9199
intro 9200
intro 9201
gen 9202
gen 9203
gen 9204
mp 2091 9111 9205
intro 9206
* 1978 1
= 9208 161
imp 9209 89
all 9210
imp 9211 89
spec 9210 1 2904
= 9136 1
* 127 70
* 142 163
= 9216 1884
refl 9215
law 9218
subst 9217 70 5 2904 9219
* 1 2119
= 1 9216
= 9216 1
* 127 5349
* 142 6070
= 9225 1
* 1 367
* 5 1978
= 9228 59
spec 6187 17 6188
refl 9227
law 9231
subst 9229 367 2119 9230 9232
* 1197 17
spec 6179 17 6181
* 271 17
* 1882 127
= 9237 1197
refl 9236
law 9239
subst 9238 271 1197 6189 9240
= 1 9237
spec 5296 17 6199
subst 9242 9236 9224 9243 9240
subst 9226 9236 9234 9241 9244
subst 9226 9234 9227 9235 9245
subst 9226 9227 9221 9233 9246
subst 9217 70 5349 7634 9219
subst 9223 9224 9221 9247 9248
subst 9222 9215 9221 9249 9219
* 2119 1
= 9143 1
* 17 1197
= 9146 1
* 5349 127
spec 7626 127 7627
* 70 127
= 9151 6186
refl 9257
law 9259
subst 9258 70 5349 7634 9260
= 1 9151
spec 5388 127 7639
subst 9262 9257 9253 9263 9260
subst 9254 9257 9255 9261 9264
subst 9254 9255 9221 9256 9265
* 17 271
= 9161 271
refl 9267
law 9269
subst 9268 271 1197 6189 9270
* 8619 1
* 127 1884
= 9272 9273
spec 5297 127 5298
spec 9274 1 9275
subst 9252 9267 9253 9271 9276
subst 9252 9253 9221 9266 9277
= 9136 64
refl 657
law 9280
subst 9279 367 2119 9230 9281
subst 9214 9251 9221 9278 9282
subst 9214 9221 9215 9250 9283
subst 9214 9215 163 9220 9284
mp 2078 9213 9285
intro 9286
mp 9212 2904 9287
intro 9288
gen 9289
mp 507 2904 9290
intro 9291
dne 9292
intro 9293
gen 9294
gen 9295
gen 9296
mp 2085 9207 9297
intro 9298
= 1884 17
imp 9300 89
all 9301
imp 9302 89
= 442 127
imp 9304 89
all 9305
imp 9306 89
= 5295 17
spec 9305 59 2904
* 338 69
= 9310 1
* 5265 5
= 9312 1
= 9312 64
refl 5294
law 9315
subst 9314 1882 127 2904 9316
subst 9313 271 17 2904 9317
= 1 9312
* 338 70
= 8980 9320
spec 7378 5 7379
spec 9321 1 9322
subst 9319 5294 5295 9323 9316
subst 9311 5294 17 9318 9324
mp 9308 9309 9325
intro 9326
mp 9307 2904 9327
intro 9328
gen 9329
mp 274 2904 9330
intro 9331
dne 9332
mp 9303 2904 9333
intro 9334
gen 9335
mp 274 2904 9336
intro 9337
dne 9338
intro 9339
intro 9340
gen 9341
gen 9342
gen 9343
mp 2077 9299 9344
intro 9345
= 25 17
imp 9347 89
all 9348
imp 9349 89
= 128 127
imp 9351 89
all 9352
imp 9353 89
imp 1285 1803
all 9355
imp 9356 89
imp 613 9357
imp 9358 89
imp 9359 89
imp 255 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9354 9365
= 25 142
imp 9367 89
all 9368
imp 9369 89
imp 9370 2066
all 9371
spec 2069 5 2904
spec 9372 5 9373
spec 9366 1 9374
spec 107 5 2904
mp 9350 9375 9376
gen 9377
gen 9378
mp 2072 9346 9379
intro 9380
= 25 336
imp 9382 89
all 9383
imp 9384 89
imp 9385 2066
all 9386
all 9387
imp 2069 9388
all 9389
= 25 0
imp 9391 89
all 9392
imp 9393 89
imp 9394 2066
all 9395
all 9396
ind 2069
imp 609 1741
all 9399
imp 9400 89
imp 92 9401
imp 9402 89
imp 9403 89
imp 613 9404
imp 9405 89
spec 2064 1 2904
= 70 17
imp 9408 89
all 9409
imp 9410 89
imp 609 609
imp 613 9412
all 9413
imp 9414 89
imp 9411 9415
imp 9416 89
imp 9417 89
imp 508 9418
imp 9419 89
spec 1739 5 2904
mp 9394 9421 2904
subst 909 5 0 9422 6549
spec 1749 1 2904
subst 9420 0 5 9423 9424
mp 9406 9407 9425
intro 9426
intro 9427
gen 9428
gen 9429
mp 9397 9398 9430
imp 1765 785
= 1767 17
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 1332 9437
imp 9438 89
imp 1387 9439
imp 9440 89
imp 9432 9441
imp 9442 89
imp 9443 89
all 9444
spec 1801 1 2904
spec 1800 5 9446
imp 2057 89
all 9448
imp 9449 89
imp 1935 89
all 9451
= 25 338
imp 9453 89
all 9454
imp 9455 89
imp 9456 2066
= 25 311
imp 9458 89
all 9459
imp 9460 89
imp 9461 2066
all 9462
spec 9463 1 2904
spec 9457 17 9464
= 7 412
imp 9466 89
all 9467
imp 9468 89
spec 1233 1 2904
spec 1232 127 9470
= 128 412
imp 9472 89
all 9473
imp 9474 89
imp 1449 201
imp 2037 9476
= 337 17
imp 9478 89
all 9479
imp 9480 89
= 337 5
imp 9482 89
all 9483
imp 9484 89
imp 123 9485
imp 9481 9486
all 9487
spec 140 208 2904
spec 9488 17 9489
spec 9477 336 9490
mp 9440 2904 2904
intro 9492
intro 9493
mp 9442 2904 9494
intro 9495
dne 9496
= 0 17
imp 9498 89
= 2 127
imp 9500 89
all 9501
imp 9502 89
imp 5108 388
imp 112 9504
spec 225 0 2904
spec 9505 17 9506
spec 112 17 2904
mp 9503 9507 9508
refl 0
law 9510
subst 206 0 17 2904 9511
mp 1765 2904 9512
intro 9513
mp 9499 9509 9514
mp 1387 9497 9515
mp 1332 2904 2904
intro 9517
intro 9518
mp 9438 9516 9519
intro 9520
dne 9521
mp 1332 9491 9522
mp 9475 9523 2904
mp 9469 9471 9524
mp 806 9465 9525
imp 830 1919
all 9527
imp 9528 89
imp 255 9529
imp 9530 89
imp 9531 89
imp 1285 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
spec 9535 1 2904
= 17 127
imp 9029 9539
+ 442 127
= 9541 142
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 1977 9546
imp 9547 89
imp 3053 9548
imp 9549 89
imp 9540 9550
imp 9551 89
imp 830 613
imp 255 9553
all 9554
imp 9555 89
imp 1285 9556
imp 9557 89
imp 9558 89
imp 609 9559
imp 9560 89
imp 9561 9534
imp 9552 9562
imp 9033 4053
+ 2939 17
= 9565 338
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 392 9570
imp 9571 89
imp 5115 9572
imp 9573 89
imp 9564 9574
imp 9575 89
imp 2653 613
imp 609 9577
all 9578
imp 9579 89
imp 830 9580
imp 9581 89
imp 9582 89
imp 613 9583
imp 9584 89
imp 2653 9553
all 9586
imp 9587 89
imp 1285 9588
imp 9589 89
imp 9590 89
imp 830 9591
imp 9592 89
imp 9585 9593
imp 9576 9594
all 9595
= 311 0
imp 9597 2032
= 384 291
imp 9599 89
all 9600
imp 9601 89
+ 490 17
= 9603 127
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 295 9608
imp 9609 89
imp 9602 9610
imp 9611 89
imp 9598 9612
imp 9613 89
imp 2794 613
imp 609 9615
all 9616
imp 9617 89
imp 2653 9618
imp 9619 89
imp 9620 89
imp 613 9621
imp 9622 89
imp 2794 1812
all 9624
imp 9625 89
imp 609 9626
imp 9627 89
imp 9628 89
imp 2653 9629
imp 9630 89
imp 9623 9631
imp 9614 9632
all 9633
all 9634
spec 2062 127 2904
spec 9635 17 9636
spec 9596 5 9637
spec 9563 1 9638
mp 2049 9639 2904
mp 1935 9640 2904
mp 2057 9538 9641
intro 9642
mp 9537 2904 9643
intro 9644
gen 9645
mp 9452 9526 9646
intro 9647
dne 9648
mp 9450 2904 9649
intro 9650
gen 9651
mp 9445 9447 9652
intro 9653
dne 9654
mp 2066 2904 9655
intro 9656
subst 9420 0 5 9089 9424
mp 9406 9407 9658
intro 9659
mp 2066 2904 9660
intro 9661
mp 8825 9657 9662
intro 9663
dne 9664
intro 9665
gen 9666
gen 9667
intro 9668
gen 9669
mp 9390 9431 9670
mp 2070 9381 9671
intro 9672
imp 1285 9553
all 9674
imp 9675 89
imp 1285 9676
imp 9677 89
imp 9678 89
imp 255 9679
imp 9680 89
imp 9681 9534
imp 830 1803
all 9683
imp 9684 89
imp 613 9685
imp 9686 89
imp 9687 89
imp 1285 9688
imp 9689 89
imp 609 9553
all 9691
imp 9692 89
imp 1285 9693
imp 9694 89
imp 9695 89
imp 613 9696
imp 9697 89
imp 9690 9698
all 9699
spec 1823 17 2904
spec 9700 127 9701
spec 9682 1 9702
+ 142 442
= 1860 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
+ 338 2939
= 5903 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9561 9681
imp 9719 9720
+ 338 488
= 9722 5057
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 1285 9577
all 9730
imp 9731 89
imp 830 9732
imp 9733 89
imp 9734 89
imp 255 9735
imp 9736 89
imp 9737 9585
imp 9729 9738
all 9739
+ 142 562
+ 127 564
= 9741 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 255 9615
all 9750
imp 9751 89
imp 2653 9752
imp 9753 89
imp 9754 89
imp 609 9755
imp 9756 89
imp 9757 9623
imp 9749 9758
all 9759
all 9760
spec 1940 127 2904
spec 9761 5 9762
spec 9740 17 9763
spec 9721 1 9764
imp 9029 258
+ 442 5
= 9767 142
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 1987 9772
imp 9773 89
imp 3053 9774
imp 9775 89
imp 9766 9776
imp 9777 89
= 2938 9712
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9778 9785
imp 1784 2244
= 1786 338
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 983 9792
imp 9793 89
imp 529 9794
imp 9795 89
imp 9787 9796
imp 9797 89
+ 311 271
= 1839 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9798 9806
all 9807
spec 2029 17 2904
spec 9808 127 9809
spec 9786 5 9810
mp 2049 9811 2904
mp 9711 9765 9812
mp 1935 9813 2904
mp 1927 9703 9814
intro 9815
intro 9816
gen 9817
gen 9818
gen 9819
gen 9820
mp 2063 9673 9821
intro 9822
imp 1765 206
+ 163 1
= 9825 142
imp 9826 89
imp 1946 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 1387 9832
imp 9833 89
imp 9824 9834
imp 9835 89
imp 9836 89
all 9837
= 1751 338
imp 9839 89
imp 1332 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 529 9845
imp 9846 89
imp 1964 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
spec 1972 17 2904
spec 9852 5 9853
+ 338 1884
= 1883 9855
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
spec 9860 1 2904
+ 5 70
+ 127 6148
= 9864 9865
spec 2021 0 2904
= 1839 1
+ 163 17
= 9869 1
+ 142 6141
= 1 9871
= 9871 1
add0 127
law 9874
= 9871 143
refl 9865
law 9877
subst 9876 6148 0 6237 9878
subst 9873 6575 127 9875 9879
subst 9872 9865 127 9880 9878
= 5 127
imp 1765 9882
+ 271 17
= 9884 142
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 1533 9889
imp 9890 89
imp 1387 9891
imp 9892 89
imp 9883 9893
imp 9894 89
imp 2031 1784
= 162 338
imp 9897 89
imp 1987 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 1281 9903
imp 9904 89
imp 9896 9905
imp 9906 89
imp 2031 2244
+ 1884 5
= 9909 338
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 1946 9914
imp 9915 89
imp 1281 9916
imp 9917 89
imp 9908 9918
imp 9919 89
imp 9920 9826
imp 9907 9921
imp 9029 1784
= 7 311
imp 9924 89
all 9925
imp 9926 89
+ 5265 1
= 9928 311
imp 9929 89
imp 9927 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 3053 9935
imp 9936 89
imp 9923 9937
imp 9938 89
imp 9029 831
= 9767 311
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 1987 9945
imp 9946 89
imp 3053 9947
imp 9948 89
imp 9940 9949
imp 9950 89
imp 9951 1989
imp 9939 9952
all 9953
= 1947 291
imp 9955 89
imp 1946 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 1387 9961
imp 9962 89
imp 1942 9963
imp 9964 89
imp 1765 2654
= 1767 291
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 1332 9971
imp 9972 89
imp 1387 9973
imp 9974 89
imp 9966 9975
imp 9976 89
= 1751 311
imp 9977 9978
imp 9965 9979
all 9980
all 9981
spec 2017 127 2904
spec 9982 17 9983
spec 9954 1 9984
spec 9922 5 9985
mp 9836 9986 2904
mp 9895 9987 2904
subst 9870 127 9865 9881 9988
+ 5349 5
= 1 9869
= 9869 42
refl 1786
law 9993
subst 9992 70 5349 7634 9994
subst 9991 1786 9990 9995 9994
+ 5 5349
= 25 42
spec 15 5 2904
spec 9998 5349 9999
= 1839 25
refl 9864
law 10002
subst 10001 70 5349 7634 10003
subst 9868 9997 9990 10000 10004
subst 9868 9990 1786 9996 10005
subst 9868 1786 9865 9989 10006
mp 9866 9867 10007
intro 10008
mp 2023 9863 10009
intro 10010
mp 9862 2904 10011
intro 10012
gen 10013
mp 9838 9854 10014
intro 10015
dne 10016
intro 10017
gen 10018
gen 10019
gen 10020
mp 2030 9823 10021
intro 10022
imp 2031 1765
+ 1978 1
= 10025 338
imp 10026 89
imp 1987 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 1281 10032
imp 10033 89
imp 10024 10034
imp 10035 89
imp 9920 1951
imp 10036 10037
imp 1281 10038
imp 9951 1992
imp 9939 10040
imp 3053 10041
all 10042
imp 9978 89
imp 1332 10044
imp 10045 89
imp 9977 10046
imp 9965 10047
imp 1387 10048
all 10049
all 10050
spec 2011 127 2904
spec 10051 17 10052
spec 10043 5 10053
spec 10039 1 10054
mp 1387 10055 9515
mp 1958 10056 2904
mp 1778 10057 2904
mp 1752 2904 2904
intro 10059
intro 10060
mp 1754 10058 10061
intro 10062
dne 10063
mp 1752 2904 10064
intro 10065
= 1352 1
mp 1766 2904 2904
intro 10068
intro 10069
mp 1777 2904 10070
intro 10071
dne 10072
mp 1765 10073 2904
spec 3 1 2904
= 1352 13
= 367 1
* 0 5
spec 49 5 2904
= 367 5349
subst 10080 17 0 2904 8655
subst 10077 10078 0 10079 10081
refl 1751
law 10083
subst 10076 69 0 10082 10084
subst 10067 2 1 10075 10085
subst 10067 1 127 10074 10086
mp 1752 2904 10087
intro 10088
mp 2086 10066 10089
intro 10090
dne 10091
intro 10092
intro 10093
gen 10094
gen 10095
gen 10096
gen 10097
mp 2018 10023 10098
intro 10099
mp 1955 2904 2904
intro 10101
intro 10102
mp 1957 2904 10103
intro 10104
dne 10105
mp 1387 10106 2904
= 1352 142
imp 10108 89
imp 2037 10109
imp 10110 89
= 2038 338
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 2037 10116
imp 10117 89
imp 1977 10113
imp 10119 89
+ 9137 1
= 10121 311
imp 10122 89
imp 9927 10123
imp 10124 89
imp 2032 89
imp 807 10126
+ 1978 5
= 10128 338
imp 10129 89
imp 1401 10130
imp 10131 89
= 337 311
imp 10133 89
all 10134
imp 10135 89
+ 9137 17
= 10137 311
imp 10138 89
imp 10136 10139
imp 10140 89
+ 440 1
= 10142 311
imp 10143 89
imp 9927 10144
imp 10145 89
= 142 5
imp 10147 1995
imp 10148 89
imp 10146 10149
imp 10141 10150
= 698 291
imp 10152 89
all 10153
imp 10154 89
* 311 338
+ 10156 127
= 10157 291
imp 10158 89
imp 10155 10159
imp 10160 89
= 7 291
imp 10162 89
all 10163
imp 10164 89
+ 2937 1
= 10166 291
imp 10167 89
imp 10165 10168
imp 10169 89
= 338 5
imp 807 89
imp 10171 10172
imp 10173 89
imp 10170 10174
imp 10161 10175
all 10176
= 337 561
imp 10178 89
all 10179
imp 10180 89
* 291 311
+ 10182 17
= 10183 561
imp 10184 89
imp 10181 10185
imp 10186 89
= 7 561
imp 10188 89
all 10189
imp 10190 89
+ 488 1
= 10192 561
imp 10193 89
imp 10191 10194
imp 10195 89
= 311 5
imp 10197 1995
imp 10198 89
imp 10196 10199
imp 10187 10200
all 10201
all 10202
= 337 457
imp 10204 89
all 10205
imp 10206 89
* 561 127
+ 10208 17
= 10209 457
imp 10210 89
imp 10207 10211
imp 10212 89
= 7 457
imp 10214 89
all 10215
imp 10216 89
+ 562 1
= 10218 457
imp 10219 89
imp 10217 10220
imp 10221 89
imp 10222 1997
imp 10213 10223
all 10224
all 10225
all 10226
= 1979 530
imp 10228 89
imp 1977 10229
imp 10230 89
= 1988 530
imp 10232 89
imp 1987 10233
imp 10234 89
imp 10235 1997
imp 10231 10236
all 10237
all 10238
all 10239
all 10240
spec 2004 338 2904
spec 10241 142 10242
spec 10227 127 10243
spec 10203 5 10244
spec 10177 1 10245
spec 10151 17 10246
mp 10132 10247 2904
mp 10120 10248 2904
mp 2032 2904 2904
intro 10250
intro 10251
mp 10127 10249 10252
intro 10253
dne 10254
subst 10125 5 17 10255 2904
intro 10256
mp 1977 2904 2904
mp 10112 10258 2904
intro 10259
mp 10120 10257 10260
mp 1983 2904 10261
intro 10262
gen 10263
mp 10114 2904 10264
intro 10265
dne 10266
intro 10267
mp 10115 2904 2904
intro 10269
intro 10270
mp 10117 2904 10271
intro 10272
dne 10273
mp 10115 10268 10274
intro 10275
mp 2037 2904 2904
intro 10277
intro 10278
mp 10117 2904 10279
intro 10280
dne 10281
mp 2037 10276 10282
intro 10283
imp 2031 4053
imp 1281 10118
imp 10286 89
imp 10285 10287
mp 10286 2904 2904
intro 10289
intro 10290
mp 10288 2904 10291
intro 10292
dne 10293
mp 1281 10294 2904
mp 10118 10284 10295
intro 10296
mp 1948 2904 2904
intro 10298
intro 10299
mp 1950 2904 10300
intro 10301
dne 10302
mp 1948 10297 10303
intro 10304
mp 1946 2904 2904
intro 10306
intro 10307
mp 1950 2904 10308
intro 10309
dne 10310
mp 1946 10305 10311
intro 10312
mp 1951 10313 2904
mp 10111 2904 10314
intro 10315
gen 10316
mp 1953 10107 10317
intro 10318
dne 10319
intro 10320
intro 10321
intro 10322
gen 10323
gen 10324
gen 10325
gen 10326
mp 2012 10100 10327
intro 10328
= 338 208
imp 10330 89
all 10331
spec 1260 142 2904
= 384 336
imp 10334 89
all 10335
imp 10336 89
= 384 412
imp 10338 89
all 10339
imp 10340 89
= 698 5
imp 10342 89
all 10343
imp 10344 89
imp 10345 388
imp 10341 10346
spec 3063 183 3064
spec 10347 142 10348
imp 112 1137
spec 190 0 2904
spec 10350 17 10351
mp 9503 10352 9508
mp 10337 10349 10353
intro 10258
intro 10355
mp 1982 2904 10356
intro 10357
dne 10358
mp 1977 10354 10359
mp 3053 10333 10360
= 142 17
imp 1993 89
imp 10362 10363
imp 10364 89
= 698 6
imp 10366 89
all 10367
imp 10368 89
* 208 142
+ 10370 127
= 10371 311
imp 10372 89
imp 10369 10373
imp 10374 89
* 208 17
+ 10376 5
= 10377 311
imp 10378 89
imp 188 10379
imp 10380 89
= 128 338
imp 10382 89
all 10383
imp 10384 89
= 6011 127
imp 10386 89
all 10387
imp 10388 89
+ 311 1
= 10390 5
imp 10391 89
all 10392
imp 10393 89
= 8 311
imp 10395 89
all 10396
imp 10397 89
imp 10398 8192
imp 10394 10399
spec 229 142 2904
spec 10400 17 10401
= 337 183
imp 10403 89
all 10404
imp 10405 89
* 6 127
+ 10407 17
= 10408 291
+ 58 142
= 10410 291
imp 10411 806
imp 10409 10412
imp 10406 10413
= 698 336
imp 10415 89
all 10416
imp 10417 89
* 183 5
+ 10419 127
= 10420 561
* 183 1
+ 10422 338
= 10423 561
imp 10424 219
imp 10421 10425
imp 10418 10426
all 10427
= 846 412
imp 10429 89
all 10430
imp 10431 89
+ 3973 142
= 10433 457
= 1010 457
imp 10435 219
imp 10434 10436
imp 10432 10437
all 10438
all 10439
= 991 530
= 994 530
imp 10442 219
imp 10441 10443
imp 990 10444
all 10445
all 10446
all 10447
= 991 2590
= 994 2590
imp 10450 219
imp 10449 10451
imp 990 10452
all 10453
all 10454
all 10455
all 10456
spec 1003 311 2904
spec 10457 1 10458
spec 10448 5 10459
spec 10440 127 10460
spec 10428 17 10461
spec 10414 142 10462
mp 188 10463 2904
mp 10378 10464 2904
mp 10372 10465 2904
mp 10389 10402 10466
= 846 183
imp 10468 89
all 10469
imp 10470 89
* 6 338
+ 10472 142
= 10473 291
+ 58 17
= 10475 291
imp 10476 10398
imp 10474 10477
imp 10471 10478
= 3081 336
imp 10480 89
all 10481
imp 10482 89
+ 10419 338
= 10484 561
+ 10422 127
= 10486 561
imp 10487 219
imp 10485 10488
imp 10483 10489
all 10490
= 3403 412
imp 10492 89
all 10493
imp 10494 89
+ 3973 311
= 10496 457
imp 10497 10436
imp 10495 10498
all 10499
all 10500
spec 10448 127 10459
spec 10501 5 10502
spec 10491 142 10503
spec 10479 17 10504
mp 10369 10505 2904
mp 10372 10506 2904
mp 10378 10507 2904
mp 10385 10467 10508
mp 10362 2904 10509
+ 10370 5
= 10371 10511
= 5946 42
imp 10513 10362
= 6012 13
imp 10515 10171
all 10516
spec 46 127 2904
spec 10517 5 10518
spec 10514 10370 10519
= 10473 1
= 291 1
= 10408 10475
subst 831 142 17 10509 5352
refl 10377
law 10525
subst 10523 17 142 10524 10526
= 1 10408
subst 10528 10377 311 2904 10526
subst 10522 10377 10511 10527 10529
subst 10521 311 10511 10530 2904
mp 10512 10520 10531
mp 1993 10510 10532
intro 10533
intro 10534
mp 10378 2904 2904
intro 10536
intro 10537
mp 10380 2904 10538
intro 10539
dne 10540
mp 10378 10535 10541
intro 10542
mp 188 2904 2904
intro 10544
intro 10545
mp 10380 2904 10546
intro 10547
dne 10548
mp 188 10543 10549
intro 10550
+ 1197 17
= 10552 291
imp 10553 89
imp 9485 10554
imp 10555 89
subst 10556 338 208 2904 2904
mp 10381 10551 10557
intro 10558
mp 10372 2904 2904
intro 10560
intro 10561
mp 10374 2904 10562
intro 10563
dne 10564
mp 10372 10559 10565
intro 10566
mp 10369 2904 2904
intro 10568
intro 10569
mp 10374 2904 10570
intro 10571
dne 10572
mp 10369 10567 10573
intro 10574
= 846 5
imp 10576 89
all 10577
imp 10578 89
+ 5925 142
= 10580 291
imp 10581 89
imp 10579 10582
imp 10583 89
subst 10584 338 208 2904 2904
mp 10375 10575 10585
mp 10365 2904 10586
intro 10587
gen 10588
mp 10332 10361 10589
intro 10590
dne 10591
intro 10592
intro 10593
gen 10594
gen 10595
gen 10596
gen 10597
gen 10598
gen 10599
mp 2005 10329 10600
intro 10601
= 1751 142
imp 10603 89
imp 1332 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 388 10612
spec 1763 5 2904
spec 10613 1 10614
spec 9505 1 9506
spec 112 1 2904
mp 112 10616 10617
subst 206 0 1 2904 9511
mp 206 2904 10619
intro 10620
mp 5108 10618 10621
mp 388 10615 10622
imp 9838 89
imp 2031 206
imp 1992 89
all 10626
imp 10627 89
imp 1281 10628
imp 10629 89
imp 10625 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
spec 10633 5 2904
imp 1951 10036
imp 1992 9939
all 10638
imp 10046 9965
all 10640
all 10641
spec 1962 127 2904
spec 10642 17 10643
spec 10639 5 10644
spec 10637 1 10645
mp 1755 10646 2904
mp 1958 10636 10647
intro 10648
mp 10635 2904 10649
intro 10650
gen 10651
mp 1757 2904 10652
intro 10653
dne 10654
mp 10624 2904 10655
intro 10656
gen 10657
mp 1760 10623 10658
intro 10659
dne 10660
mp 1971 2904 10661
intro 10662
= 0 0
imp 206 10664
* 5 0
+ 10666 1
= 10667 17
imp 10668 89
imp 983 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 388 10674
imp 10675 89
imp 10665 10676
imp 10677 89
spec 1969 0 2904
intro 9511
mp 10665 2904 10680
spec 5109 1 5110
mp 388 10682 2904
refl 1
law 10684
subst 785 1 0 2904 10685
mp 5107 10683 10686
intro 10687
dne 10688
intro 10689
mp 10675 10681 10690
intro 10691
mp 10678 10679 10692
intro 10693
mp 1971 2904 10694
intro 10695
mp 207 10663 10696
intro 10697
dne 10698
gen 10699
gen 10700
mp 1973 10602 10701
intro 10702
spec 5109 17 5110
= 384 183
imp 10705 89
all 10706
imp 10707 89
imp 201 388
imp 10708 10709
spec 3063 208 3064
spec 10710 17 10711
spec 10350 1 10351
mp 112 10713 10617
mp 1137 10712 10714
mp 1754 2904 9519
intro 10716
dne 10717
mp 1332 10715 10718
mp 1387 10704 10719
subst 258 17 0 2904 4656
mp 9498 10720 10721
intro 10722
dne 10723
intro 10724
mp 1942 2904 10725
spec 1952 1 2904
mp 1755 10727 2904
intro 10728
intro 10729
mp 1955 10726 10730
intro 10731
intro 10732
gen 10733
gen 10734
gen 10735
gen 10736
mp 1963 10703 10737
intro 10738
+ 127 69
+ 0 70
= 10740 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
spec 1849 1 2904
spec 1848 5 10749
+ 142 69
= 10751 10741
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
+ 142 70
= 10740 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
+ 142 163
+ 338 271
= 10767 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
+ 338 163
+ 17 271
= 10776 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
= 10767 10777
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10784 10791
imp 10775 10792
+ 338 1882
= 10794 1894
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
= 10794 1885
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 1892 10808
imp 10801 10809
all 10810
spec 1880 1 2904
spec 1879 5 10812
spec 10811 17 10813
spec 10793 0 10814
+ 127 70
= 10751 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
= 1839 10768
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10784 10830
spec 1904 1 2904
spec 1903 17 10832
spec 10831 5 10833
+ 17 2939
= 5874 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 10784
imp 4058 10843
= 271 311
imp 10845 89
all 10846
imp 10847 89
+ 127 488
+ 17 490
= 10849 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 1892
imp 10848 10858
all 10859
spec 1914 1 2904
spec 1913 127 10861
spec 10860 17 10862
spec 10844 5 10863
mp 1924 2904 2904
intro 10865
intro 10866
mp 1926 2904 10867
intro 10868
dne 10869
mp 255 2904 2904
intro 10871
intro 10872
mp 1923 10870 10873
intro 10874
dne 10875
mp 255 10864 10876
mp 1859 10877 2904
mp 10823 10834 10878
mp 10766 10815 10879
spec 1917 1 2904
spec 1916 17 10881
mp 609 2904 2904
intro 10883
intro 10884
mp 1926 2904 10885
intro 10886
dne 10887
mp 609 10882 10888
mp 10758 10880 10889
mp 10748 10750 10890
mp 613 2904 10891
mp 255 2904 10876
imp 830 609
imp 1285 10894
all 10895
imp 10896 89
imp 4058 10897
imp 10898 89
imp 10899 89
imp 8778 10900
mp 10899 2904 2904
intro 10902
intro 10903
mp 10901 2904 10904
intro 10905
dne 10906
mp 10896 2904 2904
intro 10908
intro 10909
mp 10898 10907 10910
intro 10911
dne 10912
spec 10895 1 10913
+ 338 69
= 10915 10741
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
spec 1848 127 10749
= 10915 10759
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
+ 311 163
= 10931 10768
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
= 10931 10777
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10784 10945
imp 10938 10946
+ 291 1882
= 10948 1894
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
= 10948 1885
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 1892 10962
imp 10955 10963
all 10964
spec 1879 127 10812
spec 10965 17 10966
spec 10947 0 10967
+ 338 70
= 10751 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
spec 10831 127 10833
= 70 311
imp 10978 89
all 10979
imp 10980 89
= 9722 10850
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 10784
imp 10981 10989
= 271 291
imp 10991 89
all 10992
imp 10993 89
+ 127 562
+ 17 564
= 10995 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 1892
imp 10994 11004
all 11005
spec 1913 142 10861
spec 11006 17 11007
spec 10990 127 11008
mp 1285 11009 2904
= 5883 10850
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
+ 311 490
= 489 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11017 11025
= 563 9742
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11003 11033
all 11034
spec 1904 142 2904
spec 11035 127 11036
spec 11026 17 11037
mp 5882 11038 2904
mp 9719 11010 11039
mp 10976 10977 11040
mp 10930 10968 11041
mp 609 10882 2904
mp 10758 11042 11043
mp 10922 10923 11044
mp 255 10914 11045
mp 1285 11046 2904
intro 11047
intro 11048
gen 11049
mp 1929 10893 11050
intro 11051
mp 1932 10892 11052
intro 11053
intro 11054
intro 11055
gen 11056
gen 11057
gen 11058
gen 11059
mp 1941 10739 11060
intro 11061
= 1883 4972
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
= 6142 1840
imp 11070 89
all 11071
imp 11072 89
spec 11067 0 2904
= 6149 10741
spec 11071 1 2904
= 163 1
+ 0 163
= 1 11078
= 11078 1
+ 0 5349
spec 3 5349 2904
= 11078 2
refl 10741
law 11084
subst 11083 70 5349 7634 11085
subst 11080 11081 5349 11082 11086
subst 11079 10741 5349 11087 11085
subst 11077 5349 10741 11088 7634
subst 8764 70 5 2904 8766
subst 1994 70 10741 11089 11090
subst 6153 5 10741 11091 6241
mp 11075 11076 11092
intro 11093
mp 11073 11074 11094
intro 11095
mp 11069 2904 11096
intro 11097
gen 11098
mp 507 2904 11099
intro 11100
dne 11101
intro 11102
gen 11103
gen 11104
mp 1918 11062 11105
intro 11106
= 5903 5037
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
+ 142 490
= 9722 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
+ 311 562
+ 338 564
= 11123 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
* 291 367
+ 338 11132
= 11133 11115
imp 11134 89
all 11135
imp 11136 89
spec 11129 69 2904
* 311 69
+ 142 11139
* 311 70
+ 127 11141
= 11140 11142
spec 11135 70 2904
= 11133 1
* 5301 5
+ 142 11146
* 5303 17
+ 338 11148
= 11149 1
+ 127 6831
+ 142 7088
= 11152 1
* 1 5288
+ 11154 127
+ 142 7096
= 1 11156
= 11156 1
+ 127 11154
spec 5947 11154 5948
= 11156 143
= 7096 1
* 311 5349
= 7156 1
* 1 5301
= 7159 59
refl 11165
law 11167
subst 11166 5301 5288 5309 11168
* 5951 17
* 393 1
* 5 490
= 11171 11172
spec 85 311 6180
spec 11173 17 11174
* 2939 17
= 7171 1197
spec 5307 1 5308
refl 11176
law 11179
subst 11177 2939 5951 11178 11180
= 1 7171
* 488 1
* 291 59
= 11183 11184
spec 5320 1 5321
spec 11185 17 11186
subst 11182 11176 11163 11187 11180
subst 11164 11176 11170 11181 11188
subst 11164 11170 11165 11175 11189
subst 11164 11165 11154 11169 11190
= 7096 490
refl 11141
law 11193
subst 11192 70 5349 7634 11194
subst 11162 11163 11154 11191 11195
refl 11142
law 11197
subst 11161 11141 11154 11196 11198
subst 11158 11159 11155 11160 11199
subst 11157 11142 11155 11200 11198
= 11152 143
= 7088 1
* 5288 1
= 7104 1
* 17 5951
= 7108 1
* 5349 311
spec 7626 311 7627
* 70 311
= 7117 5306
refl 11210
law 11212
subst 11211 70 5349 7634 11213
= 1 7117
spec 5388 311 7639
subst 11215 11210 11206 11216 11213
subst 11207 11210 11208 11214 11217
subst 11207 11208 11154 11209 11218
* 17 2939
= 7133 271
refl 11220
law 11222
subst 11221 2939 5951 11178 11223
spec 5293 1 5299
subst 11205 11220 11206 11224 11225
subst 11205 11206 11154 11219 11226
= 7088 64
refl 6831
law 11229
subst 11228 5301 5288 5309 11230
subst 11203 11204 11154 11227 11231
refl 11151
law 11233
subst 11202 6831 11154 11232 11234
subst 11153 11159 11155 11160 11235
subst 11153 11155 11142 11201 11236
+ 142 64
= 5903 11238
= 1 5303
refl 5301
law 11241
subst 11240 5301 338 2904 11242
subst 11239 338 5301 11243 5956
subst 5944 11151 11142 11237 11244
subst 6034 1852 11142 11245 2904
+ 338 5349
= 11149 11247
refl 11147
law 11249
subst 11248 5301 338 2904 11250
subst 11150 1851 11142 11246 11251
* 5 5288
+ 11253 142
= 1 11149
+ 142 11253
spec 6013 11253 6014
= 11149 6011
= 11148 1
* 5288 5
* 5290 17
= 11261 1
* 17 1088
* 127 5382
= 11264 1
* 8647 311
= 9251 9267
spec 5389 17 5390
spec 11267 311 11268
* 69 311
* 367 291
= 11271 5306
refl 11270
law 11273
subst 11272 69 8647 8648 11274
= 1 11271
= 657 9215
spec 5297 5 5298
spec 11277 311 11278
subst 11276 11270 11263 11279 11274
subst 11265 11270 11266 11275 11280
subst 11265 11266 11253 11269 11281
* 17 2937
* 127 5394
= 11284 271
refl 11283
law 11286
subst 11285 2937 1088 5398 11287
spec 5293 5 5299
subst 11262 11283 11263 11288 11289
subst 11262 11263 11253 11282 11290
= 11148 5349
refl 11146
law 11293
subst 11292 5301 5288 5309 11294
subst 11259 11260 11253 11291 11295
subst 11258 11146 11253 11296 11250
subst 11150 11256 11254 11257 11297
subst 11255 11147 11254 11298 11250
= 11133 6011
= 11132 1
* 311 8647
* 291 2119
= 11303 1
* 5 5301
* 17 5303
= 11306 70
refl 11305
law 11308
subst 11307 5301 5288 5309 11309
* 1088 17
spec 5385 17 5391
* 2937 17
* 5394 127
= 11314 1197
refl 11313
law 11316
subst 11315 2937 1088 5398 11317
= 1 11314
spec 5405 17 5406
subst 11319 11313 11302 11320 11317
subst 11304 11313 11311 11318 11321
subst 11304 11311 11305 11312 11322
subst 11304 11305 11253 11310 11323
= 11132 490
refl 11139
law 11326
subst 11325 69 8647 8648 11327
subst 11301 11302 11253 11324 11328
refl 11140
law 11330
subst 11300 11139 11253 11329 11331
subst 11145 11256 11254 11257 11332
subst 11145 11254 11147 11299 11333
subst 11145 11147 11142 11252 11334
mp 11143 11144 11335
intro 11336
mp 11137 11138 11337
intro 11338
mp 11131 2904 11339
intro 11340
gen 11341
mp 1855 2904 11342
intro 11343
dne 11344
mp 11122 2904 11345
intro 11346
gen 11347
mp 1858 2904 11348
intro 11349
dne 11350
mp 11114 2904 11351
intro 11352
gen 11353
mp 1908 2904 11354
intro 11355
dne 11356
intro 11357
intro 11358
gen 11359
gen 11360
gen 11361
gen 11362
mp 1915 11107 11363
intro 11364
spec 9717 1 2904
= 1885 1883
spec 9706 5 2904
+ 142 5265
= 1 11369
refl 1883
law 11371
subst 11370 1883 1885 2904 11372
mp 11367 11368 11373
intro 11374
mp 9708 11366 11375
intro 11376
mp 9719 2904 11377
intro 11378
gen 11379
mp 1888 2904 11380
intro 11381
dne 11382
mp 9711 2904 11383
intro 11384
gen 11385
mp 1891 2904 11386
intro 11387
dne 11388
intro 11389
gen 11390
gen 11391
gen 11392
mp 1905 11365 11393
intro 11394
= 5874 5037
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
= 5883 11115
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
+ 291 562
= 11410 11124
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
+ 561 5124
+ 311 4921
= 11418 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
* 561 148
+ 291 11427
= 11428 11124
imp 11429 89
all 11430
imp 11431 89
spec 11424 150 2904
* 291 150
+ 311 11434
* 291 25
+ 142 11436
= 11435 11437
spec 11430 25 2904
= 11428 1
+ 5908 488
+ 291 6912
+ 11442 4917
= 11443 1
+ 338 5394
+ 11445 488
+ 311 10208
+ 11447 4917
= 11448 1
+ 9722 5394
+ 311 4917
+ 11451 10208
= 11452 1
+ 11115 5394
+ 338 562
+ 11455 10208
= 11456 1
+ 5382 142
+ 5306 11458
* 561 150
+ 338 11460
= 1 11461
= 11461 1
+ 5306 5382
+ 142 11464
+ 679 5717
+ 338 11466
= 11467 1
+ 142 5382
+ 5306 11469
+ 338 5717
+ 679 11471
+ 679 1
= 11472 11473
spec 6013 5382 6014
refl 11470
law 11476
subst 11474 11469 11458 11475 11477
+ 338 11473
+ 679 6011
= 11479 11480
+ 311 8
+ 5 10390
= 11482 11483
all 11484
spec 34 142 2904
spec 11485 5306 11486
spec 11481 5382 11487
subst 11468 11470 11459 11478 11488
= 11461 6011
= 11460 1
* 291 42
+ 5 127
* 561 11493
= 11494 1
+ 490 5394
+ 562 10208
= 11497 1
+ 5306 5394
+ 679 10208
= 11500 11473
spec 7136 17 7137
refl 11499
law 11503
subst 11501 5394 5382 11502 11504
+ 1 10208
= 11497 11506
spec 7136 1 7137
refl 11496
law 11509
subst 11507 490 5306 11508 11510
subst 11498 11499 11464 11505 11511
* 561 8
+ 562 564
= 11513 11514
* 457 8
+ 5124 4921
= 11516 11517
all 11518
spec 74 291 2904
spec 11519 1 11520
spec 11515 17 11521
subst 11495 11496 11464 11512 11522
= 11460 564
spec 6568 1 6569
refl 11436
law 11526
subst 11524 25 42 11525 11527
subst 11491 11492 11464 11523 11528
refl 11437
law 11530
subst 11490 11436 11464 11529 11531
subst 11463 11465 11459 11489 11532
subst 11462 11437 11459 11533 11531
+ 5306 142
+ 11535 5382
+ 679 338
+ 11537 5717
= 11538 1
+ 11537 1
= 11540 11480
+ 5418 5
+ 11542 1
+ 5418 8
= 11543 11544
all 11545
spec 23 5306 2904
spec 11546 142 11547
spec 11541 5382 11548
subst 11539 11470 11459 11478 11549
+ 11535 5394
+ 11537 10208
= 11552 11540
refl 11551
law 11554
subst 11553 5394 5382 11502 11555
= 11456 11506
= 11455 1
+ 142 5306
spec 6013 5306 6014
= 11455 6011
refl 11115
law 11562
subst 11561 490 5306 11508 11563
subst 11558 11559 11535 11560 11564
refl 11454
law 11566
subst 11557 11115 11535 11565 11567
subst 11457 11551 11536 11556 11568
subst 11457 11536 11459 11550 11569
subst 11457 11459 11437 11534 11570
= 11452 11506
refl 11450
law 11573
subst 11572 9722 11115 2904 11574
subst 11453 11454 11437 11571 11575
+ 5382 338
+ 393 11577
= 1 11452
+ 393 338
+ 11580 5382
+ 5283 311
+ 11582 5717
= 11583 1
+ 338 5382
+ 393 11585
+ 311 5717
+ 5283 11587
+ 5283 1
= 11588 11589
+ 1 311
= 10390 11591
spec 15 338 2904
spec 11592 5382 11593
refl 11586
law 11595
subst 11590 11585 11577 11594 11596
+ 11582 1
+ 5283 10390
= 11598 11599
+ 5285 5
+ 11601 1
+ 5285 8
= 11602 11603
all 11604
spec 23 393 2904
spec 11605 338 11606
spec 11600 5382 11607
subst 11584 11586 11578 11597 11608
+ 11580 5394
+ 11582 10208
= 11611 11598
refl 11610
law 11613
subst 11612 5394 5382 11502 11614
= 11451 1
+ 338 393
spec 11592 393 11593
= 11451 10390
refl 9722
law 11620
subst 11619 488 393 7138 11621
subst 11616 11617 11580 11618 11622
subst 11572 9722 11580 11623 11574
subst 11453 11610 11581 11615 11624
subst 11453 11581 11578 11609 11625
subst 11579 11450 11578 11626 11574
+ 11577 393
+ 5717 311
+ 11629 5283
= 11630 1
+ 5382 11580
+ 5717 11589
+ 5717 1
+ 5283 11634
= 11633 11635
* 142 457
+ 11637 8
+ 11637 1
+ 5 11639
= 11638 11640
all 11641
spec 34 5382 2904
spec 11642 393 11643
spec 11636 338 11644
+ 5382 11617
+ 311 5283
+ 5717 11647
= 11648 11634
refl 11646
law 11650
subst 11649 11617 11580 11618 11651
+ 11629 1
+ 5717 10390
= 11653 11654
+ 11637 5
+ 11656 1
= 11657 11638
all 11658
spec 23 5382 2904
spec 11659 338 11660
spec 11655 393 11661
subst 11631 11646 11632 11652 11662
subst 11631 11632 11578 11645 11663
+ 11577 488
+ 11629 4917
= 11666 11653
refl 11665
law 11668
subst 11667 488 393 7138 11669
+ 1 4917
= 11448 11671
= 11447 1
= 11447 10390
refl 11445
law 11675
subst 11674 5394 5382 11502 11676
subst 11673 11585 11577 11594 11677
refl 11446
law 11679
subst 11672 11445 11577 11678 11680
subst 11449 11665 11628 11670 11681
subst 11449 11628 11578 11664 11682
subst 11449 11578 11450 11627 11683
subst 11449 11450 11437 11576 11684
= 11443 11671
refl 11441
law 11687
subst 11686 5908 11445 2904 11688
subst 11444 11446 11437 11685 11689
+ 5290 311
+ 393 11691
= 1 11443
+ 11691 393
+ 7105 291
+ 11695 5283
= 11696 1
+ 393 311
+ 5290 11698
+ 7105 11589
+ 7105 1
+ 5283 11701
= 11700 11702
+ 7306 8
+ 7306 1
+ 5 11705
= 11704 11706
all 11707
spec 34 5290 2904
spec 11708 393 11709
spec 11703 311 11710
+ 311 393
+ 5290 11712
+ 291 5283
+ 7105 11714
= 11715 11701
+ 291 1
+ 1 291
= 11717 11718
spec 15 311 2904
spec 11719 393 11720
refl 11713
law 11722
subst 11716 11712 11698 11721 11723
+ 11695 1
+ 7105 11717
= 11725 11726
+ 7306 5
+ 11728 1
= 11729 11704
all 11730
spec 23 5290 2904
spec 11731 311 11732
spec 11727 393 11733
subst 11697 11713 11699 11724 11734
subst 11697 11699 11692 11711 11735
+ 11691 488
+ 11695 4917
= 11738 11725
refl 11737
law 11740
subst 11739 488 393 7138 11741
= 11442 1
+ 311 5290
spec 11719 5290 11720
= 11442 11717
refl 5908
law 11747
subst 11746 5303 5290 7150 11748
subst 11743 11744 11691 11745 11749
subst 11686 5908 11691 11750 11688
subst 11444 11737 11694 11742 11751
subst 11444 11694 11692 11736 11752
subst 11693 11441 11692 11753 11688
+ 393 5290
+ 311 11755
+ 5283 7105
+ 291 11757
= 11758 1
+ 393 11744
+ 291 7105
+ 5283 11761
= 11762 11589
refl 11760
law 11764
subst 11763 11744 11691 11745 11765
+ 291 11589
+ 5283 11717
= 11767 11768
+ 561 8
+ 561 1
+ 5 11771
= 11770 11772
all 11773
spec 34 311 2904
spec 11774 393 11775
spec 11769 5290 11776
subst 11759 11760 11692 11766 11777
= 11428 11717
= 11427 1
* 291 11493
* 561 2346
= 11782 1
+ 488 5303
+ 4917 6912
= 11785 1
+ 393 5303
+ 5283 6912
= 11788 11589
refl 11787
law 11790
subst 11789 5303 5290 7150 11791
+ 1 6912
= 11785 11793
refl 11784
law 11795
subst 11794 488 393 7138 11796
subst 11786 11787 11755 11792 11797
* 561 25
+ 4917 564
= 11799 11800
spec 11519 5 11520
spec 11801 127 11802
subst 11783 11784 11755 11798 11803
= 11427 564
spec 5947 5 5948
refl 11434
law 11807
subst 11805 150 11493 11806 11808
subst 11780 11781 11755 11804 11809
refl 11435
law 11811
subst 11779 11434 11755 11810 11812
subst 11440 11756 11692 11778 11813
subst 11440 11692 11441 11754 11814
subst 11440 11441 11437 11690 11815
mp 11438 11439 11816
intro 11817
mp 11432 11433 11818
intro 11819
mp 11426 2904 11820
intro 11821
gen 11822
mp 11118 2904 11823
intro 11824
dne 11825
mp 11417 2904 11826
intro 11827
gen 11828
mp 11121 2904 11829
intro 11830
dne 11831
mp 11409 2904 11832
intro 11833
gen 11834
mp 1855 2904 11835
intro 11836
dne 11837
mp 11402 2904 11838
intro 11839
gen 11840
mp 1858 2904 11841
intro 11842
dne 11843
intro 11844
intro 11845
gen 11846
gen 11847
gen 11848
gen 11849
mp 1881 11395 11850
intro 11851
+ 127 161
= 1884 11853
imp 11854 89
all 11855
imp 11856 89
= 1884 161
imp 11858 89
all 11859
imp 11860 89
= 442 5977
imp 11862 89
all 11863
imp 11864 89
= 442 142
imp 11866 89
all 11867
imp 11868 89
imp 11865 11869
imp 939 11870
= 2939 18
imp 11872 89
all 11873
imp 11874 89
= 2939 17
imp 11876 89
all 11877
imp 11878 89
imp 11875 11879
imp 6085 11880
all 11881
spec 1837 127 2904
spec 11882 17 11883
spec 11871 163 11884
= 163 163
spec 11859 5 2904
refl 163
law 11888
mp 11886 11887 11889
intro 11890
mp 11861 11885 11891
= 271 1839
spec 11855 1 2904
= 1882 1
= 1 11853
refl 1839
law 11897
subst 11896 1839 1840 2904 11898
+ 0 1882
= 1 11900
= 11900 1
+ 0 1197
spec 3 1197 2904
= 11900 2
refl 1840
law 11906
subst 11905 271 1197 6189 11907
subst 11902 11903 1197 11904 11908
subst 11901 1840 1197 11909 11907
subst 11895 1197 1840 11910 6189
subst 11895 1840 1839 11899 11911
mp 11893 11894 11912
intro 11913
mp 11857 11892 11914
mp 1909 2904 11915
intro 11916
gen 11917
mp 1843 2904 11918
intro 11919
dne 11920
mp 275 2904 11921
intro 11922
gen 11923
mp 1846 2904 11924
intro 11925
dne 11926
intro 11927
gen 11928
gen 11929
mp 1850 11852 11930
intro 11931
+ 5 17
= 271 11933
imp 11934 89
all 11935
imp 11936 89
= 1884 18
imp 11938 89
all 11939
imp 11940 89
imp 11941 2630
imp 9303 11942
= 442 18
imp 11944 89
all 11945
imp 11946 89
imp 11947 939
imp 8924 11948
all 11949
spec 1832 17 2904
spec 11950 1 11951
spec 11943 5 11952
mp 582 11953 2904
spec 9998 1 9999
subst 2630 8 13 11955 2904
mp 11937 11954 11956
intro 11957
intro 11958
gen 11959
gen 11960
gen 11961
mp 1838 11932 11962
intro 11963
+ 127 17
= 1884 11965
imp 11966 89
all 11967
+ 142 127
+ 11969 1
= 11970 142
imp 11971 89
all 11972
imp 11973 89
spec 102 142 2904
subst 6085 0 17 10721 11975
intro 11976
= 128 0
imp 11978 89
all 11979
imp 11980 89
spec 1739 17 2904
+ 0 142
= 5974 11983
imp 11984 89
all 11985
imp 11986 89
+ 0 5
= 5978 11988
imp 11989 89
all 11990
imp 11991 89
= 143 0
imp 11993 89
all 11994
imp 11995 89
imp 11992 11996
+ 1369 1
= 11998 18
imp 11999 89
all 12000
imp 12001 89
= 6011 17
imp 12003 89
all 12004
imp 12005 89
imp 12002 12006
all 12007
spec 181 17 2904
spec 12008 0 12009
spec 11997 127 12010
= 11970 11983
imp 12012 89
all 12013
imp 12014 89
= 5974 11969
imp 12016 89
all 12017
imp 12018 89
+ 142 338
+ 12020 1
+ 338 142
= 12021 12022
imp 12023 89
all 12024
imp 12025 89
+ 12022 1
= 12027 5
imp 12028 89
all 12029
imp 12030 89
= 12021 5
imp 12032 89
all 12033
imp 12034 89
imp 12031 12035
imp 12026 12036
+ 0 127
+ 338 311
+ 12039 1
= 12040 17
imp 12041 89
all 12042
imp 12043 89
= 12040 5
imp 12045 89
all 12046
imp 12047 89
imp 123 12048
imp 12044 12049
all 12050
spec 140 2348 2904
spec 12051 11965 12052
spec 12037 12038 12053
= 2348 11965
= 5922 1
imp 12056 12035
spec 125 2348 2904
spec 12057 11965 12058
= 1 11969
spec 5947 17 5948
refl 11965
law 12062
subst 12060 11965 2348 12061 12063
mp 12055 12059 12064
mp 12019 12054 12065
= 143 11983
imp 12067 89
all 12068
imp 12069 89
= 12027 338
imp 12071 89
all 12072
imp 12073 89
= 6011 5
imp 12075 89
all 12076
imp 12077 89
imp 12078 12031
imp 12074 12079
+ 311 338
+ 12081 1
= 12082 17
imp 12083 89
all 12084
imp 12085 89
= 12082 5
imp 12087 89
all 12088
imp 12089 89
imp 123 12090
imp 12086 12091
all 12092
spec 140 11965 2904
spec 12093 127 12094
spec 12080 12038 12095
mp 11974 12096 2904
= 127 12038
imp 6911 12078
spec 125 127 2904
spec 12099 12038 12100
= 1 11983
spec 3 127 2904
refl 12038
law 12104
subst 12102 12038 127 12103 12105
mp 12098 12101 12106
mp 12070 12097 12107
mp 12015 12066 12108
mp 11987 12011 12109
mp 11981 11982 12110
mp 1765 11977 12111
intro 12112
= 10142 142
imp 12114 89
all 12115
imp 12116 89
= 11970 440
imp 12118 89
all 12119
imp 12120 89
= 12027 5301
imp 12122 89
all 12123
imp 12124 89
+ 5301 1
= 12126 5
imp 12127 89
all 12128
imp 12129 89
imp 12130 12031
imp 12125 12131
spec 12093 1884 12094
spec 12132 127 12133
= 11965 1884
= 11969 1
imp 12136 12031
spec 125 11965 2904
spec 12137 1884 12138
= 1 440
refl 1884
law 12141
subst 12140 1884 11965 2904 12142
mp 12135 12139 12143
mp 12121 12134 12144
= 9928 142
imp 12146 89
all 12147
imp 12148 89
= 10142 5265
imp 12150 89
all 12151
imp 12152 89
* 311 127
= 12126 12154
imp 12155 89
all 12156
imp 12157 89
+ 12154 1
= 12159 5
imp 12160 89
all 12161
imp 12162 89
imp 12163 12130
imp 12158 12164
+ 5303 1
= 12166 17
imp 12167 89
all 12168
imp 12169 89
= 12166 5
imp 12171 89
all 12172
imp 12173 89
imp 123 12174
imp 12170 12175
all 12176
spec 140 1884 2904
spec 12177 1882 12178
spec 12165 127 12179
= 6011 338
imp 12181 89
all 12182
imp 12183 89
= 10390 311
imp 12185 89
all 12186
imp 12187 89
= 12126 2937
imp 12189 89
all 12190
imp 12191 89
imp 123 12192
imp 12188 12193
= 11717 291
imp 12195 89
all 12196
imp 12197 89
+ 5394 1
= 12199 488
imp 12200 89
all 12201
imp 12202 89
imp 123 12203
imp 12198 12204
all 12205
= 11771 127
imp 12207 89
all 12208
imp 12209 89
+ 4917 1
= 12211 163
imp 12212 89
all 12213
imp 12214 89
imp 123 12215
imp 12210 12216
all 12217
all 12218
spec 172 142 2904
spec 12219 142 12220
spec 12206 1 12221
spec 12194 5 12222
spec 107 142 2904
mp 12184 12223 12224
imp 1249 1245
spec 221 5 2904
spec 12226 1 12227
mp 215 12228 2904
mp 219 12225 12229
mp 12153 12180 12230
= 1882 127
imp 5266 12163
spec 125 1882 2904
spec 12233 127 12234
mp 12232 12235 2904
mp 12149 12231 12236
mp 12117 12145 12237
mp 11974 12113 12238
mp 9307 2904 12239
intro 12240
= 2939 142
imp 12242 89
all 12243
imp 12244 89
spec 12243 1 2904
= 9704 11969
+ 1 2937
= 12248 5946
= 2937 142
imp 12249 12250
+ 1 5394
= 12252 13
= 5394 5
imp 12253 12254
all 12255
spec 46 442 2904
spec 12256 127 12257
spec 12251 142 12258
= 5874 1
+ 5265 442
+ 12154 2937
= 12262 1
* 338 25
* 311 150
= 12265 1
= 12265 2939
refl 12264
law 12268
subst 12267 25 5 2904 12269
subst 12266 440 11969 2904 12270
= 1 12265
* 311 128
+ 12154 2939
= 12273 12274
* 291 8
+ 488 490
= 12276 12277
all 12278
spec 74 338 2904
spec 12279 17 12280
spec 12275 1 12281
subst 12272 12264 12261 12282 12269
subst 12263 12264 11969 12271 12283
= 5874 12248
= 1 12154
refl 5265
law 12287
subst 12286 5265 142 2904 12288
refl 9704
law 12290
subst 12285 142 5265 12289 12291
subst 12260 12261 11969 12284 12292
mp 12247 12259 12293
mp 9304 12246 12294
intro 12295
mp 12245 2904 12296
intro 12297
gen 12298
mp 122 2904 12299
intro 12300
dne 12301
mp 9307 2904 12302
intro 12303
mp 215 12241 12304
intro 12305
dne 12306
mp 9307 2904 12307
intro 12308
gen 12309
mp 11968 2904 12310
intro 12311
dne 12312
mp 9303 2904 12313
intro 12314
gen 12315
mp 274 2904 12316
intro 12317
dne 12318
intro 12319
intro 12320
gen 12321
gen 12322
gen 12323
mp 1833 11964 12324
intro 12325
mp 1808 2904 2904
intro 12327
intro 12328
mp 1810 2904 12329
intro 12330
dne 12331
mp 613 2904 2904
intro 12333
intro 12334
mp 1807 12332 12335
intro 12336
dne 12337
mp 613 2904 12338
mp 1810 2904 10885
intro 12340
dne 12341
mp 609 2904 12342
imp 255 609
imp 1285 12344
all 12345
imp 12346 89
imp 8660 12347
imp 12348 89
imp 12349 89
imp 8778 12350
mp 12349 2904 2904
intro 12352
intro 12353
mp 12351 2904 12354
intro 12355
dne 12356
mp 12346 2904 2904
intro 12358
intro 12359
mp 12348 12357 12360
intro 12361
dne 12362
spec 12345 1 12363
mp 255 12364 2904
mp 609 12365 2904
intro 12366
intro 12367
gen 12368
mp 1814 12343 12369
intro 12370
mp 1817 12339 12371
intro 12372
intro 12373
gen 12374
gen 12375
gen 12376
mp 1824 12326 12377
intro 12378
imp 1778 89
all 12380
imp 12381 89
imp 9920 89
all 12383
imp 12384 89
spec 12383 1 2904
imp 1951 9920
imp 1992 9951
all 12388
imp 10046 9977
all 12390
all 12391
spec 1782 127 2904
spec 12392 17 12393
spec 12389 5 12394
spec 12387 1 12395
mp 1755 12396 2904
mp 1778 12386 12397
intro 12398
mp 12385 2904 12399
intro 12400
gen 12401
mp 1757 2904 12402
intro 12403
dne 12404
mp 12382 2904 12405
intro 12406
gen 12407
mp 1760 10623 12408
intro 12409
dne 12410
mp 1800 2904 12411
intro 12412
= 5 5
imp 206 12414
+ 59 17
= 12416 17
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 201 12421
imp 12422 89
imp 388 12423
imp 12424 89
imp 12415 12425
imp 12426 89
spec 1798 5 2904
intro 6549
mp 12415 2904 12429
mp 12424 12430 10690
intro 12431
mp 12427 12428 12432
intro 12433
mp 1800 2904 12434
intro 12435
mp 207 12413 12436
intro 12437
dne 12438
gen 12439
gen 12440
mp 1802 12379 12441
intro 12442
mp 1766 2904 10725
mp 1332 2904 10718
spec 1769 5 2904
mp 1754 2904 10061
intro 12447
dne 12448
mp 1752 12446 12449
intro 12450
mp 1771 12445 12451
intro 12452
intro 12453
mp 1775 12444 12454
intro 12455
intro 12456
gen 12457
gen 12458
gen 12459
gen 12460
mp 1783 12443 12461
intro 12462
spec 1260 1 2904
mp 388 12464 2904
imp 9832 89
all 12466
imp 12467 89
imp 9845 89
all 12469
imp 12470 89
subst 909 5 208 2904 6549
= 7 183
imp 12473 89
all 12474
imp 12475 89
+ 10422 5
= 12477 142
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12476 12482
imp 12483 89
imp 12484 89
all 12485
spec 1149 1 2904
spec 1148 17 12487
+ 3973 1
= 12489 338
imp 12490 89
imp 9469 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
= 7 339
imp 12500 89
all 12501
imp 12502 89
+ 413 1
= 12504 311
imp 12505 89
imp 12503 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
spec 12512 1 2904
imp 1008 12479
imp 12516 89
spec 12494 5 2904
mp 1008 2904 2904
mp 12478 12519 2904
intro 12520
mp 12517 12518 12521
intro 12522
mp 12496 12515 12523
intro 12524
mp 12514 2904 12525
intro 12526
gen 12527
mp 12480 2904 12528
intro 12529
dne 12530
intro 12531
mp 12481 2904 2904
intro 12533
intro 12534
mp 12483 2904 12535
intro 12536
dne 12537
mp 12481 12532 12538
intro 12539
mp 12476 2904 2904
intro 12541
intro 12542
mp 12483 2904 12543
intro 12544
dne 12545
mp 12476 12540 12546
intro 12547
mp 12484 12548 2904
mp 12499 2904 12549
intro 12550
gen 12551
mp 12486 12488 12552
intro 12553
dne 12554
subst 12471 208 5 12472 12555
mp 12468 2904 12556
intro 12557
gen 12558
mp 211 12465 12559
intro 12560
dne 12561
intro 12562
gen 12563
gen 12564
mp 1764 12463 12565
intro 12566
mp 102 2904 9095
spec 92 1 2904
mp 92 2904 12569
intro 2904
intro 12571
gen 12572
mp 1743 12570 12573
intro 12574
mp 1746 12568 12575
intro 12576
gen 12577
mp 1750 12567 12578
intro 12579
spec 229 1 2904
spec 228 0 12581
mp 1738 12582 2904
mp 112 12583 10617
intro 12584
gen 12585
mp 1740 12580 12586
intro 12587
imp 878 6479
all 12589
all 12590
imp 12591 2482
imp 12592 89
imp 12593 89
imp 290 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
+ 51 1978
* 142 142
* 12604 127
* 12605 1
+ 12603 12606
= 5 12607
imp 12608 89
all 12609
imp 12610 89
imp 12602 12611
imp 1909 12612
imp 2254 12613
imp 2250 12614
imp 2668 332
all 12616
all 12617
imp 12618 3021
imp 12619 89
imp 12620 89
imp 290 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
+ 51 5265
* 338 338
* 12631 17
* 12632 1
+ 12630 12633
= 5 12634
imp 12635 89
all 12636
imp 12637 89
imp 12629 12638
imp 8924 12639
imp 2365 12640
imp 837 12641
all 12642
spec 382 17 2904
spec 12643 5 12644
spec 12615 1 12645
intro 12646
intro 12647
gen 12648
gen 12649
gen 12650
mp 1735 12588 12651
intro 12652
* 561 312
= 184 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 473
all 12659
all 12660
* 311 412
s 12662
* 12663 5
s 12664
= 337 12665
imp 12666 89
all 12667
imp 12668 89
* 1 12665
+ 12670 127
= 17 12671
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12669 12676
imp 12677 89
imp 12678 89
imp 12661 12679
imp 12680 89
imp 12681 89
imp 290 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 1196 12690
all 12691
imp 1725 12692
all 12693
* 291 0
= 184 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 694
all 12700
all 12701
* 338 0
s 12703
* 12704 5
s 12705
= 337 12706
imp 12707 89
all 12708
imp 12709 89
* 1 12706
+ 12711 127
= 17 12712
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 12710 12717
imp 12718 89
imp 12719 89
imp 12702 12720
imp 12721 89
imp 12722 89
imp 290 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 1130 12731
all 12732
ind 1725
* 561 0
= 184 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 473
all 12740
all 12741
* 311 0
s 12743
* 12744 5
s 12745
= 337 12746
imp 12747 89
all 12748
imp 12749 89
* 1 12746
+ 12751 127
= 17 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12750 12757
imp 12758 89
imp 12759 89
imp 12742 12760
imp 12761 89
imp 12762 89
imp 290 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 6439 1119
imp 12772 89
imp 12773 89
imp 290 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 256
spec 1132 5 2904
spec 12783 1 12784
mp 1130 12785 2904
subst 785 1 51 12786 10685
imp 1401 473
all 12788
all 12789
= 247 3974
imp 12791 89
all 12792
imp 12793 89
+ 3979 51
= 17 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12794 12800
imp 12801 89
imp 12802 89
imp 12790 12803
imp 12804 89
imp 12805 89
imp 290 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
= 1 6141
refl 6148
law 12816
subst 12815 6148 0 6237 12817
spec 1612 127 2904
subst 12814 0 6148 12818 12819
subst 12771 51 1 12787 12820
intro 12821
gen 12822
mp 12733 12734 12823
= 5 6186
imp 12825 89
imp 4510 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 2290 12831
imp 1165 473
all 12833
all 12834
imp 12835 1185
imp 12836 89
imp 12837 89
imp 290 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 295 546
all 12847
all 12848
imp 12849 355
imp 12850 89
imp 12851 89
imp 290 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 12860 6783
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 12846 12865
all 12866
spec 1207 17 2904
spec 12867 5 12868
spec 12832 1 12869
mp 1196 12870 2904
* 457 2255
= 184 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 546
all 12877
all 12878
* 291 339
s 12880
* 12881 5
s 12882
= 698 12883
imp 12884 89
all 12885
imp 12886 89
* 1 12883
+ 12888 142
= 17 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 12887 12894
imp 12895 89
imp 12896 89
imp 12879 12897
imp 12898 89
imp 12899 89
imp 290 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
* 530 838
= 184 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 2821
all 12914
all 12915
s 12654
* 12917 5
s 12918
= 337 12919
imp 12920 89
all 12921
imp 12922 89
* 1 12919
+ 12924 127
= 17 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12923 12930
imp 12931 89
imp 12932 89
imp 12916 12933
imp 12934 89
imp 12935 89
imp 290 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
subst 909 5 1197 2904 6549
imp 1401 2821
all 12946
all 12947
= 5590 3974
imp 12949 89
all 12950
imp 12951 89
+ 3979 5588
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12952 12958
imp 12959 89
imp 12960 89
imp 12948 12961
imp 12962 89
imp 12963 89
imp 290 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
+ 161 142
* 142 183
+ 1685 338
= 12975 1
+ 2114 142
* 338 336
= 1 12978
= 12978 1
* 142 6554
+ 51 127
* 338 12982
= 12983 1
+ 142 2114
spec 6013 2114 6014
+ 8710 161
* 338 51
+ 12988 1685
= 12989 1
+ 142 161
+ 338 1685
= 12992 6011
refl 12991
law 12994
subst 12993 161 2114 7368 12995
+ 1 1685
= 12989 12997
spec 53 142 2904
refl 12987
law 13000
subst 12998 8710 142 12999 13001
subst 12990 12991 12985 12996 13002
* 338 384
+ 12988 442
= 13004 13005
* 311 8
+ 2937 2939
= 13007 13008
all 13009
spec 74 142 2904
spec 13010 51 13011
spec 13006 17 13012
subst 12984 12987 12985 13003 13013
subst 12984 12985 12977 12986 13014
= 12978 442
refl 12974
law 13017
subst 13016 183 6554 6589 13018
subst 12980 12981 12977 13015 13019
subst 12979 12974 12977 13020 13018
= 12975 6012
refl 12973
law 13023
subst 13022 161 2114 7368 13024
subst 12976 12977 12974 13021 13025
imp 3137 4300
imp 13027 89
imp 13028 89
imp 290 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
+ 5024 530
= 184 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 2821
all 13043
all 13044
s 1978
+ 13046 1
+ 728 561
s 13048
* 13049 5
s 13050
= 13047 13051
imp 13052 89
all 13053
imp 13054 89
* 1 13051
+ 13056 1978
= 17 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13055 13062
imp 13063 89
imp 13064 89
imp 13045 13065
imp 13066 89
imp 13067 89
imp 290 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13037 13076
* 2590 457
+ 13078 311
= 184 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 3259
all 13084
all 13085
+ 5002 142
s 13087
* 13088 5
s 13089
= 1687 13090
imp 13091 89
all 13092
imp 13093 89
* 1 13090
+ 13095 1685
= 17 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13094 13101
imp 13102 89
imp 13103 89
imp 13086 13104
imp 13105 89
imp 13106 89
imp 290 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 3362 13115
all 13116
= 184 5002
imp 13118 89
all 13119
imp 13120 89
imp 13121 546
all 13122
all 13123
s 4900
* 13125 5
s 13126
= 337 13127
imp 13128 89
all 13129
imp 13130 89
* 1 13127
+ 13132 127
= 17 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13131 13138
imp 13139 89
imp 13140 89
imp 13124 13141
imp 13142 89
imp 13143 89
imp 290 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
= 184 5024
imp 13153 89
all 13154
imp 13155 89
imp 13156 2821
all 13157
all 13158
s 728
* 13160 5
s 13161
= 337 13162
imp 13163 89
all 13164
imp 13165 89
* 1 13162
+ 13167 127
= 17 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13166 13173
imp 13174 89
imp 13175 89
imp 13159 13176
imp 13177 89
imp 13178 89
imp 290 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 392 3526
all 13188
all 13189
imp 13190 428
imp 13191 89
imp 13192 89
imp 290 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
* 2734 530
+ 13202 311
= 184 13203
imp 13204 89
all 13205
imp 13206 89
imp 13207 3526
all 13208
all 13209
+ 5024 142
s 13211
* 13212 5
s 13213
= 1687 13214
imp 13215 89
all 13216
imp 13217 89
* 1 13214
+ 13219 1685
= 17 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13218 13225
imp 13226 89
imp 13227 89
imp 13210 13228
imp 13229 89
imp 13230 89
imp 290 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13201 13239
all 13240
all 13241
imp 13187 13242
imp 1681 3697
all 13244
all 13245
imp 13246 1705
imp 13247 89
imp 13248 89
imp 290 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 5215 13257
all 13258
all 13259
imp 3362 13260
all 13261
spec 1722 338 2904
spec 13262 161 13263
spec 13243 1 13264
imp 4510 13187
spec 13266 1 2904
mp 802 13267 2904
mp 13152 13265 13268
spec 13117 142 13269
spec 13077 127 13270
mp 3105 13271 2904
subst 12972 12973 12974 13026 13272
subst 12944 1197 5 12945 13273
intro 13274
mp 1198 2904 2904
intro 13276
intro 13277
mp 1200 2904 13278
intro 13279
dne 13280
mp 1198 13275 13281
intro 13282
mp 802 2904 2904
intro 13284
intro 13285
mp 1200 2904 13286
intro 13287
dne 13288
mp 802 13283 13289
intro 13290
mp 1201 13291 2904
mp 12908 2904 13292
intro 13293
gen 13294
mp 1203 12871 13295
intro 13296
dne 13297
intro 13298
gen 13299
intro 13300
gen 13301
mp 12694 12824 13302
intro 13303
gen 13304
gen 13305
gen 13306
mp 1730 12653 13307
intro 13308
+ 561 312
= 184 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 473
all 13315
all 13316
+ 311 412
s 13318
* 13319 5
s 13320
= 1687 13321
imp 13322 89
all 13323
imp 13324 89
* 1 13321
+ 13326 1685
= 17 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13325 13332
imp 13333 89
imp 13334 89
imp 13317 13335
imp 13336 89
imp 13337 89
imp 290 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 12846 13346
all 13347
imp 1718 13348
all 13349
+ 291 0
= 184 13351
imp 13352 89
all 13353
imp 13354 89
imp 13355 694
all 13356
all 13357
+ 338 0
s 13359
* 13360 5
s 13361
= 13047 13362
imp 13363 89
all 13364
imp 13365 89
* 1 13362
+ 13367 1978
= 17 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13366 13373
imp 13374 89
imp 13375 89
imp 13358 13376
imp 13377 89
imp 13378 89
imp 290 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 6543 13387
all 13388
ind 1718
+ 561 0
= 184 13391
imp 13392 89
all 13393
imp 13394 89
imp 13395 473
all 13396
all 13397
+ 311 0
s 13399
* 13400 5
s 13401
= 337 13402
imp 13403 89
all 13404
imp 13405 89
* 1 13402
+ 13407 127
= 17 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 13406 13413
imp 13414 89
imp 13415 89
imp 13398 13416
imp 13417 89
imp 13418 89
imp 290 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
= 1 69
imp 4584 1119
imp 13429 89
imp 13430 89
imp 290 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 256
spec 1132 127 2904
spec 13440 1 13441
mp 6543 13442 2904
subst 785 1 51 13443 10685
spec 53 5 2904
subst 9408 51 1 13444 13445
refl 59
law 13447
subst 13428 59 5 13446 13448
= 846 3974
imp 13450 89
all 13451
imp 13452 89
+ 3979 338
= 17 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13453 13459
imp 13460 89
imp 13461 89
imp 12790 13462
imp 13463 89
imp 13464 89
imp 290 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
= 1 6575
refl 5006
law 13475
subst 13474 5006 17 6579 13476
subst 13473 17 5006 13477 2904
subst 13427 5 59 13449 13478
intro 13479
gen 13480
mp 13389 13390 13481
imp 2259 546
all 13483
all 13484
imp 13485 2279
imp 13486 89
imp 13487 89
imp 290 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 878 2821
all 13497
all 13498
imp 13499 2482
imp 13500 89
imp 13501 89
imp 290 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 6802
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13496 13515
imp 5747 1185
imp 13517 89
imp 13518 89
imp 290 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
= 5 5306
imp 13528 89
imp 5706 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13527 13534
all 13535
spec 1207 142 2904
spec 13536 5 13537
spec 13516 1 13538
mp 12846 13539 2904
+ 457 2255
= 184 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 546
all 13546
all 13547
+ 737 1
+ 291 339
s 13550
* 13551 5
s 13552
= 13549 13553
imp 13554 89
all 13555
imp 13556 89
* 1 13553
+ 13558 736
= 17 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13557 13564
imp 13565 89
imp 13566 89
imp 13548 13567
imp 13568 89
imp 13569 89
imp 290 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
+ 530 838
= 184 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 2821
all 13584
all 13585
s 13310
* 13587 5
s 13588
= 337 13589
imp 13590 89
all 13591
imp 13592 89
* 1 13589
+ 13594 127
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13593 13600
imp 13601 89
imp 13602 89
imp 13586 13603
imp 13604 89
imp 13605 89
imp 290 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
= 6184 1
= 6174 1884
subst 909 5 5925 2904 6549
refl 6173
law 13618
subst 13616 5925 5 13617 13619
= 1 6174
subst 13621 6173 6168 6203 13619
subst 13615 6176 6168 6182 6192
subst 13615 6168 6173 13622 13623
subst 13615 6173 163 13620 13624
* 291 142
* 13626 457
s 13627
+ 13628 1
= 13629 3974
imp 13630 89
all 13631
imp 13632 89
+ 3979 13627
= 17 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13633 13639
imp 13640 89
imp 13641 89
imp 12948 13642
imp 13643 89
imp 13644 89
imp 290 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
s 148
+ 142 183
+ 338 127
s 13656
= 13657 1
+ 51 2346
+ 338 336
= 1 13660
= 13660 1
+ 142 6554
+ 338 12982
= 13664 1
+ 51 148
+ 51 13656
= 13667 384
spec 6013 17 6014
refl 13666
law 13670
subst 13668 148 2346 13669 13671
+ 338 384
+ 51 6011
= 13673 13674
spec 11485 51 11486
spec 13675 17 13676
subst 13665 13666 13659 13672 13677
= 13660 6011
refl 13655
law 13680
subst 13679 183 6554 6589 13681
subst 13662 13663 13659 13678 13682
subst 13661 13655 13659 13683 13681
+ 2346 51
+ 5919 51
= 13686 1
+ 51 142
+ 17 13688
+ 127 384
+ 51 128
= 13690 13691
spec 5939 51 5940
spec 13692 142 13693
+ 142 51
+ 17 13695
+ 338 51
+ 127 13697
= 13698 128
spec 6013 51 6014
refl 13696
law 13701
subst 13699 13695 13688 13700 13702
spec 6021 51 6022
subst 13687 13696 13689 13703 13704
subst 13687 13689 13659 13694 13705
s 2346
= 1 13686
+ 2346 0
s 13709
+ 5919 0
s 13711
= 13712 208
add0 2346
law 13714
refl 13710
law 13716
subst 13713 13709 2346 13715 13717
addS 2346 0
law 13719
subst 13687 13710 13707 13718 13720
refl 13685
law 13722
subst 13708 13685 13707 13721 13723
= 13657 208
refl 13654
law 13726
subst 13725 148 2346 13669 13727
subst 13658 13707 13685 13724 13728
subst 13658 13685 13659 13706 13729
subst 13658 13659 13655 13684 13730
+ 457 291
= 184 13732
imp 13733 89
all 13734
imp 13735 89
imp 13736 546
all 13737
all 13738
s 12154
+ 13740 1
+ 291 338
s 13742
* 13743 5
s 13744
= 13741 13745
imp 13746 89
all 13747
imp 13748 89
* 1 13745
+ 13750 12154
= 17 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 13749 13756
imp 13757 89
imp 13758 89
imp 13739 13759
imp 13760 89
imp 13761 89
imp 290 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
+ 530 561
= 184 13771
imp 13772 89
all 13773
imp 13774 89
imp 13775 2821
all 13776
all 13777
s 1677
* 13779 5
s 13780
= 337 13781
imp 13782 89
all 13783
imp 13784 89
* 1 13781
+ 13786 127
= 17 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13785 13792
imp 13793 89
imp 13794 89
imp 13778 13795
imp 13796 89
imp 13797 89
imp 290 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
s 13771
= 184 13807
imp 13808 89
all 13809
imp 13810 89
imp 13811 2821
all 13812
all 13813
s 13779
* 13815 5
s 13816
= 5749 13817
imp 13818 89
all 13819
imp 13820 89
* 1 13817
+ 13822 5285
= 17 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13821 13828
imp 13829 89
imp 13830 89
imp 13814 13831
imp 13832 89
imp 13833 89
imp 290 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13806 13842
imp 1165 3259
all 13844
all 13845
* 127 530
s 13847
+ 13848 1
= 13849 1171
imp 13850 89
all 13851
imp 13852 89
+ 1176 13847
= 17 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13853 13859
imp 13860 89
imp 13861 89
imp 13846 13862
imp 13863 89
imp 13864 89
imp 290 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 3362 13873
all 13874
spec 1580 338 2904
spec 13875 148 13876
spec 13843 271 13877
s 5303
+ 13879 1
= 13880 13781
imp 13881 89
all 13882
imp 13883 89
+ 13786 5303
= 17 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13884 13890
imp 13891 89
imp 13892 89
imp 13778 13893
imp 13894 89
imp 13895 89
imp 290 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 13510 13904
spec 13905 1 2904
mp 12860 13906 2904
mp 13770 13878 13907
subst 13653 13654 13655 13731 13908
subst 13614 6183 163 13625 13909
intro 13910
mp 6782 2904 2904
intro 13912
intro 13913
mp 12861 2904 13914
intro 13915
dne 13916
mp 6782 13911 13917
intro 13918
mp 12860 2904 2904
intro 13920
intro 13921
mp 12861 2904 13922
intro 13923
dne 13924
mp 12860 13919 13925
intro 13926
mp 12862 13927 2904
mp 13578 2904 13928
intro 13929
gen 13930
mp 12864 13540 13931
intro 13932
dne 13933
intro 13934
gen 13935
intro 13936
gen 13937
mp 13350 13482 13938
intro 13939
gen 13940
gen 13941
gen 13942
mp 1723 13309 13943
intro 13944
= 51 1
imp 13946 89
imp 784 13947
spec 204 51 2904
spec 13948 1 13949
mp 784 2904 2904
intro 13951
intro 13952
mp 790 2904 13953
intro 13954
dne 13955
mp 784 13950 13956
subst 785 1 51 2904 10685
mp 13946 13957 13958
intro 13959
mp 1671 4658 2904
mp 256 13960 13961
intro 13962
intro 13963
gen 13964
mp 1676 13945 13965
intro 13966
spec 1666 1 2904
spec 1665 51 13968
mp 1671 13969 2904
mp 97 13970 8798
intro 13971
gen 13972
mp 1673 13967 13973
intro 13974
imp 1245 1994
imp 136 13976
spec 229 5 2904
spec 13977 1 13978
imp 207 136
imp 582 13980
spec 1656 5 2904
spec 13981 1 13982
mp 508 13983 2904
mp 207 13984 2904
mp 123 13979 13985
spec 1656 1 2904
spec 1655 5 13987
mp 613 13988 2904
mp 8825 13989 2904
mp 219 13986 13990
mp 119 2904 13991
intro 13992
subst 119 0 5 9089 2904
intro 13994
= 48 17
imp 13996 89
all 13997
imp 13998 89
spec 1662 5 2904
subst 609 1 0 2904 2904
mp 13999 14000 14001
mp 1784 13995 14002
subst 785 1 5 14003 10685
mp 119 2904 14004
intro 14005
mp 207 13993 14006
intro 14007
dne 14008
mp 119 2904 14009
intro 14010
subst 1994 0 1 10686 2904
intro 14012
spec 1662 1 2904
subst 613 5 0 2904 2904
mp 1661 14014 14015
mp 206 14013 14016
mp 119 2904 14017
intro 14018
mp 8825 14011 14019
intro 14020
dne 14021
intro 14022
intro 14023
gen 14024
gen 14025
mp 1667 13975 14026
intro 14027
spec 49 1 2904
= 1 10078
refl 48
law 14031
subst 14030 48 5 2904 14032
subst 1994 48 0 14029 14033
mp 1784 2904 14034
intro 14035
gen 14036
mp 1660 2904 14037
intro 14038
dne 14039
intro 14040
gen 14041
mp 1663 14028 14042
intro 14043
= 9825 17
imp 14045 89
all 14046
imp 14047 89
= 128 163
imp 14049 89
all 14050
imp 14051 89
= 143 161
imp 14053 89
all 14054
imp 14055 89
= 162 5
imp 14057 89
all 14058
imp 14059 89
imp 14060 1449
imp 14056 14061
imp 123 12078
imp 12006 14063
all 14064
spec 140 17 2904
spec 14065 70 14066
spec 14062 5 14067
= 143 1882
imp 14069 89
all 14070
imp 14071 89
imp 388 14072
spec 1240 17 2904
spec 14073 1 14074
mp 388 14075 10622
mp 14052 14068 14076
imp 11077 14060
spec 125 70 2904
spec 14078 5 14079
mp 505 14080 2904
mp 14048 14077 14081
intro 14082
= 163 271
subst 14084 1 0 2904 8766
subst 11077 6148 0 6237 14085
subst 1994 70 0 14086 11090
mp 1784 2904 14087
intro 14088
mp 207 14083 14089
mp 132 2904 14090
intro 14091
gen 14092
mp 507 2904 14093
intro 14094
dne 14095
intro 14096
intro 14097
gen 14098
gen 14099
mp 1657 14044 14100
intro 14101
imp 1622 1103
all 14103
all 14104
imp 14105 1641
imp 14106 89
imp 14107 89
imp 290 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
spec 56 1 2904
s 8619
+ 14118 1
= 14119 1627
imp 14120 89
all 14121
imp 14122 89
+ 1632 8619
= 17 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 14123 14129
imp 14130 89
imp 14131 89
imp 14105 14132
imp 14133 89
imp 14134 89
imp 290 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 1130 14143
spec 1580 1 2904
spec 1579 0 14145
spec 14144 51 14146
spec 1612 1 2904
mp 1612 14147 14148
subst 14116 55 1 14117 14149
gen 14150
mp 1653 14102 14151
intro 14152
imp 1196 89
all 14154
imp 14155 89
imp 1616 14156
all 14157
imp 1130 89
all 14159
imp 14160 89
ind 1616
spec 14159 51 2904
mp 1612 14163 14148
intro 14164
mp 14161 14162 14165
imp 2290 89
all 14167
imp 14168 89
spec 14167 5349 2904
s 8826
+ 14171 1
= 14172 2265
imp 14173 89
all 14174
imp 14175 89
+ 2270 8826
= 17 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14176 14182
imp 14183 89
imp 14184 89
imp 2262 14185
imp 14186 89
imp 14187 89
imp 290 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 802 14196
= 6335 1171
imp 14198 89
all 14199
imp 14200 89
+ 1176 5290
= 17 14202
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14201 14207
imp 14208 89
imp 14209 89
imp 12835 14210
imp 14211 89
imp 14212 89
imp 290 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 487 14221
all 14222
spec 1580 17 2904
spec 14223 5 14224
spec 14197 1 14225
mp 439 14226 2904
mp 1577 14170 14227
intro 14228
mp 14169 2904 14229
intro 14230
gen 14231
mp 1615 2904 14232
intro 14233
dne 14234
intro 14235
gen 14236
mp 14158 14166 14237
gen 14238
mp 1618 14153 14239
intro 14240
= 51 283
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 281 14246
imp 14247 89
= 51 303
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 301 14253
imp 14254 89
s 4885
+ 14256 1
= 14257 318
imp 14258 89
all 14259
imp 14260 89
+ 323 4885
= 51 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14261 14267
imp 14268 89
imp 14255 14269
imp 1087 14270
all 14271
all 14272
imp 14248 89
imp 14273 14274
imp 14275 89
imp 14276 89
imp 14248 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
spec 1610 51 2904
* 51 51
s 14284
= 247 14285
imp 14286 89
all 14287
imp 14288 89
* 1 14285
+ 14290 51
= 51 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14289 14296
imp 14297 89
* 183 51
s 14299
= 7 14300
imp 14301 89
all 14302
imp 14303 89
* 1 14300
+ 14305 5
= 51 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14304 14311
imp 14312 89
s 6070
+ 14314 1
* 316 51
s 14316
= 14315 14317
imp 14318 89
all 14319
imp 14320 89
* 1 14317
+ 14322 6070
= 51 14323
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 14321 14328
imp 14329 89
imp 14313 14330
imp 1087 14331
all 14332
all 14333
imp 14298 89
imp 14334 14335
imp 14336 89
imp 14337 89
imp 14298 14338
imp 14339 89
spec 14280 51 2904
+ 246 0
= 14342 14285
spec 14287 0 2904
= 14342 1
+ 51 51
= 1 14285
= 14285 1
= 1 14346
= 14346 1
s 4993
= 14351 208
refl 14351
law 14353
subst 14352 4993 51 5083 14354
addS 51 0
law 14356
subst 14350 14351 246 14355 14357
refl 14346
law 14359
subst 14349 14346 246 14358 14360
= 14285 208
spec 56 51 2904
refl 14285
law 14364
subst 14362 14284 51 14363 14365
subst 14348 246 14346 14361 14366
subst 14347 14285 14346 14367 14365
+ 14346 0
add0 14346
law 14370
+ 1 0
= 14342 14372
refl 14342
law 14374
subst 14373 246 14346 14361 14375
subst 14345 14369 14346 14371 14376
subst 14345 14346 14285 14368 14377
mp 14343 14344 14378
intro 14379
mp 14289 2904 14380
* 0 14285
+ 14382 51
= 51 14383
spec 14293 0 2904
= 1 14383
= 14383 1
+ 0 51
spec 3 51 2904
= 14383 8119
= 14382 1
* 0 14346
spec 49 14346 2904
= 14382 48
refl 14382
law 14395
subst 14394 14285 14346 14367 14396
subst 14391 14392 0 14393 14397
refl 14383
law 14399
subst 14390 14382 0 14398 14400
subst 14387 14388 51 14389 14401
subst 14386 14383 51 14402 14400
mp 14384 14385 14403
intro 14404
mp 14295 14381 14405
intro 14406
mp 14298 2904 14407
= 184 17
imp 14409 89
all 14410
imp 14411 89
spec 196 5 2904
= 2 17
imp 14414 89
all 14415
imp 14416 89
= 337 0
imp 14418 89
all 14419
imp 14420 89
imp 112 9485
imp 14421 14422
= 698 17
imp 14424 89
all 14425
imp 14426 89
imp 123 10345
imp 14427 14428
all 14429
spec 140 6 2904
spec 14430 0 14431
spec 14423 5 14432
mp 1087 14433 2904
spec 112 5 2904
mp 14417 14434 14435
mp 14412 14413 14436
intro 14437
dne 14438
intro 14439
intro 14440
gen 14441
gen 14442
mp 14334 2904 14443
mp 14298 14444 14407
intro 14445
mp 14337 14408 14446
intro 14447
mp 14340 14341 14448
intro 14449
mp 14282 14283 14450
intro 14451
gen 14452
mp 1613 14241 14453
intro 14454
= 7 1294
imp 14456 89
all 14457
imp 14458 89
* 1 1294
+ 14460 5
= 311 14461
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 14459 14466
imp 14467 89
imp 14468 310
imp 842 14469
all 14470
all 14471
imp 14472 89
imp 5797 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
all 14479
imp 1416 310
imp 2702 14481
all 14482
all 14483
imp 14484 89
imp 2721 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
= 457 1486
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 1484 14498
imp 14499 89
imp 14500 310
imp 392 14501
all 14502
all 14503
imp 14504 89
imp 427 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
all 14513
all 14514
spec 1509 5 2904
spec 14515 1 14516
spec 1507 336 14517
spec 14493 2114 14518
s 5252
+ 14520 1
= 14521 2708
imp 14522 89
all 14523
imp 14524 89
+ 2713 5252
= 17 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14525 14531
imp 14532 89
imp 14533 89
imp 2705 14534
imp 14535 89
imp 14536 89
imp 290 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
s 5256
+ 14546 1
= 14547 3173
imp 14548 89
all 14549
imp 14550 89
+ 3178 5256
= 17 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14551 14557
imp 14558 89
imp 14559 89
imp 3171 14560
imp 14561 89
imp 14562 89
imp 290 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
= 127 283
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 281 14576
imp 14577 89
= 338 303
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 301 14583
imp 14584 89
= 338 538
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 537 14590
imp 14591 89
imp 14585 14592
imp 2702 14593
all 14594
all 14595
= 127 14526
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14525 14601
imp 14602 89
imp 14603 89
imp 14596 14604
imp 14605 89
imp 14606 89
imp 14578 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
spec 14569 5 2904
spec 14610 1 2904
* 51 127
s 14615
= 247 14616
imp 14617 89
all 14618
imp 14619 89
* 1 14616
+ 14621 51
= 142 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14620 14627
imp 14628 89
= 384 312
imp 14630 89
all 14631
imp 14632 89
= 384 2255
imp 14634 89
all 14635
imp 14636 89
* 51 142
s 14638
= 7 14639
imp 14640 89
all 14641
imp 14642 89
* 1 14639
+ 14644 5
= 338 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14643 14650
imp 14651 89
* 51 17
s 14653
= 7 14654
imp 14655 89
all 14656
imp 14657 89
* 1 14654
+ 14659 5
= 127 14660
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 14658 14665
imp 14666 89
imp 14652 14667
imp 14637 14668
spec 14471 0 2904
spec 14669 51 14670
spec 1137 338 2904
mp 14633 14671 14672
mp 14629 14673 2904
mp 290 2904 14674
= 5 291
imp 14676 89
* 316 338
s 14678
= 460 14679
imp 14680 89
all 14681
imp 14682 89
* 1 14679
+ 14684 458
= 311 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14683 14690
imp 14691 89
+ 316 1
= 14693 838
imp 14694 89
all 14695
imp 14696 89
+ 5711 1
= 14698 2291
imp 14699 89
all 14700
imp 14701 89
* 5711 311
s 14703
= 7 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 5
= 291 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
* 5711 142
s 14718
= 7 14719
imp 14720 89
all 14721
imp 14722 89
* 1 14719
+ 14724 5
= 338 14725
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14723 14730
imp 14731 89
imp 14717 14732
imp 14702 14733
imp 1493 14468
imp 3168 14735
all 14736
spec 14737 6 2904
spec 14734 7119 14738
= 14698 6
imp 14740 89
all 14741
imp 14742 89
imp 9485 14743
spec 190 6 2904
spec 14744 291 14745
mp 878 14746 2904
mp 14697 14739 14747
* 336 311
s 14749
= 7 14750
imp 14751 89
all 14752
imp 14753 89
* 1 14750
+ 14755 5
= 291 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14754 14761
imp 14762 89
= 533 14704
imp 14764 89
all 14765
imp 14766 89
+ 14709 531
= 291 14768
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
imp 14767 14773
imp 14774 89
imp 14763 14775
imp 10207 14776
* 316 291
s 14778
= 2808 14779
imp 14780 89
all 14781
imp 14782 89
* 1 14779
+ 14784 2806
= 561 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14783 14790
imp 14791 89
imp 1493 14792
imp 3134 14793
all 14794
spec 14795 5 2904
spec 14777 1 14796
mp 878 14797 2904
all 14737
imp 4360 1526
all 14800
all 14801
= 337 2291
imp 14803 89
all 14804
imp 14805 89
imp 1076 14763
imp 14806 14807
imp 14802 14808
= 184 2735
imp 14810 89
all 14811
imp 14812 89
* 183 457
s 14814
= 7 14815
imp 14816 89
all 14817
imp 14818 89
* 1 14815
+ 14820 5
= 530 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 14819 14826
imp 14827 89
imp 14828 1493
imp 14813 14829
all 14830
all 14831
imp 14468 1493
imp 3168 14833
imp 14832 14834
all 14835
* 183 530
s 14837
= 7 14838
imp 14839 89
all 14840
imp 14841 89
* 1 14838
+ 14843 5
= 2590 14844
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
imp 14842 14849
imp 14850 89
imp 14851 1525
imp 1401 14852
all 14853
all 14854
imp 1416 1525
imp 1533 14856
imp 14855 14857
all 14858
all 14859
* 183 2590
s 14861
= 7 14862
imp 14863 89
all 14864
imp 14865 89
* 1 14862
+ 14867 5
= 2734 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14866 14873
imp 14874 89
= 530 1409
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 1407 14880
imp 14881 89
imp 14875 14882
imp 1401 14883
all 14884
all 14885
= 561 1457
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 1455 14891
imp 14892 89
imp 14893 14828
imp 1533 14894
imp 14886 14895
all 14896
all 14897
all 14898
* 183 2734
s 14900
= 7 14901
imp 14902 89
all 14903
imp 14904 89
* 1 14901
+ 14906 5
= 2850 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14905 14912
imp 14913 89
imp 14914 1416
imp 1401 14915
all 14916
all 14917
imp 1540 14851
imp 1533 14919
imp 14918 14920
all 14921
all 14922
all 14923
all 14924
= 3617 1518
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
imp 1516 14930
imp 14931 89
imp 14932 1416
imp 1401 14933
all 14934
all 14935
= 2734 1409
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
imp 1407 14941
imp 14942 89
imp 1540 14943
imp 1533 14944
imp 14936 14945
all 14946
all 14947
all 14948
all 14949
all 14950
spec 1549 338 2904
spec 14951 142 14952
spec 14925 127 14953
spec 14899 17 14954
spec 14860 2255 14955
spec 14836 5 14956
spec 14809 1 14957
mp 14799 14958 2904
mp 842 14959 2904
mp 310 14960 2904
mp 14468 14798 14961
mp 14692 14748 14962
intro 14963
= 25 561
imp 14965 89
all 14966
imp 14967 89
imp 1995 9485
imp 136 14969
spec 225 5 2904
spec 14970 291 14971
= 337 6
imp 14973 89
all 14974
imp 14975 89
imp 14976 136
spec 1233 5 2904
spec 14977 291 14978
mp 842 14979 2904
mp 14968 14972 14980
mp 14677 14981 2904
mp 878 14964 14982
mp 472 2904 14983
intro 14984
* 17 530
s 14986
+ 14987 1
s 6
* 14989 142
s 14990
= 14988 14991
imp 14992 89
all 14993
imp 14994 89
* 1 14991
+ 14996 14986
= 338 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14995 15002
imp 15003 89
subst 909 5 291 2904 6549
* 3581 142
s 15006
= 533 15007
imp 15008 89
all 15009
imp 15010 89
* 1 15007
+ 15012 531
= 338 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15011 15018
imp 15019 89
* 838 127
s 15021
= 7 15022
imp 15023 89
all 15024
imp 15025 89
* 1 15022
+ 15027 5
= 142 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 15026 15033
imp 15034 89
= 3403 15022
imp 15036 89
all 15037
imp 15038 89
+ 15027 291
= 142 15040
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 15039 15045
imp 15046 89
* 2291 142
s 15048
= 3445 15049
imp 15050 89
all 15051
imp 15052 89
* 1 15049
+ 15054 561
= 338 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15053 15060
imp 15061 89
= 7 15049
imp 15063 89
all 15064
imp 15065 89
+ 15054 5
= 338 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15066 15072
imp 15073 89
imp 15074 10522
imp 15062 15075
* 2450 338
s 15077
= 184 15078
imp 15079 89
all 15080
imp 15081 89
* 1 15078
+ 15083 17
= 311 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 15082 15089
imp 15090 89
= 7 15078
imp 15092 89
all 15093
imp 15094 89
+ 15083 5
= 311 15096
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 15095 15101
imp 15102 89
imp 15103 119
imp 15091 15104
all 15105
= 184 14750
imp 15107 89
all 15108
imp 15109 89
+ 14755 17
= 291 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15110 15116
imp 15117 89
imp 14763 119
imp 15118 15119
all 15120
all 15121
= 561 1057
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
imp 1055 15127
imp 15128 89
= 561 1069
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
imp 1068 15134
imp 15135 89
imp 15136 119
imp 15129 15137
all 15138
all 15139
all 15140
spec 1082 127 2904
spec 15141 17 15142
spec 15122 291 15143
spec 15106 311 15144
spec 15076 1 15145
* 838 338
s 15147
= 3403 15148
imp 15149 89
all 15150
imp 15151 89
* 1 15148
+ 15153 291
= 311 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15152 15159
imp 15160 89
= 3445 838
imp 15162 89
all 15163
imp 15164 89
= 4067 2291
imp 15166 89
all 15167
imp 15168 89
* 2291 311
s 15170
= 7 15171
imp 15172 89
all 15173
imp 15174 89
* 1 15171
+ 15176 5
= 291 15177
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 15175 15182
imp 15183 89
imp 15184 15074
imp 15169 15185
spec 14737 291 2904
spec 15186 311 15187
spec 107 2255 2904
mp 15165 15188 15189
mp 15161 15190 2904
mp 15047 15146 15191
= 184 1334
imp 15193 89
all 15194
imp 15195 89
* 1 1334
+ 15197 17
= 338 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15196 15203
imp 15204 89
subst 15205 5 291 2904 2904
mp 15035 15192 15206
subst 15020 311 1 15207 2904
subst 15004 291 5 15005 15208
mp 472 2904 15209
intro 15210
mp 14677 14985 15211
intro 15212
dne 15213
intro 15214
intro 15215
gen 15216
gen 15217
mp 845 2904 15218
mp 5797 15219 2904
intro 15220
mp 5800 14675 15221
intro 15222
mp 5803 14614 15223
intro 15224
mp 14612 14613 15225
intro 15226
intro 15227
mp 14472 2904 2904
intro 15229
intro 15230
mp 14474 2904 15231
intro 15232
dne 15233
mp 14472 15228 15234
intro 15235
mp 5797 2904 2904
intro 15237
intro 15238
mp 14474 2904 15239
intro 15240
dne 15241
mp 5797 15236 15242
intro 15243
mp 14475 15244 2904
mp 14571 2904 15245
intro 15246
gen 15247
mp 14477 2904 15248
intro 15249
dne 15250
mp 14545 2904 15251
intro 15252
gen 15253
mp 14480 14519 15254
intro 15255
dne 15256
intro 15257
mp 427 2904 2904
intro 15259
intro 15260
mp 429 2904 15261
intro 15262
dne 15263
mp 427 15258 15264
intro 15265
mp 411 2904 2904
intro 15267
intro 15268
mp 429 2904 15269
intro 15270
dne 15271
mp 411 15266 15272
intro 15273
mp 430 2904 2904
intro 15275
intro 15276
mp 432 2904 15277
intro 15278
dne 15279
mp 430 15274 15280
intro 15281
mp 290 2904 2904
intro 15283
intro 15284
mp 432 2904 15285
intro 15286
dne 15287
mp 290 15282 15288
intro 15289
mp 433 15290 2904
mp 5809 2904 15291
intro 15292
gen 15293
mp 435 2904 15294
intro 15295
dne 15296
mp 6308 2904 15297
intro 15298
gen 15299
mp 438 2904 15300
intro 15301
dne 15302
intro 15303
gen 15304
gen 15305
gen 15306
mp 1581 14455 15307
intro 15308
* 336 291
s 15310
= 7 15311
imp 15312 89
all 15313
imp 15314 89
* 1 15311
+ 15316 5
= 561 15317
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 15315 15322
imp 15323 89
imp 15324 89
all 15325
imp 1525 89
all 15327
imp 15328 89
= 530 303
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 301 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
all 15339
spec 1160 311 2904
spec 15340 338 15341
spec 15329 5 15342
= 184 15311
imp 15344 89
all 15345
imp 15346 89
+ 15316 17
= 561 15348
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
imp 15347 15353
imp 15354 89
* 412 561
s 15356
= 7 15357
imp 15358 89
all 15359
imp 15360 89
* 1 15357
+ 15362 5
= 457 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15361 15368
imp 15369 89
= 184 1297
imp 15371 89
all 15372
imp 15373 89
* 1 1297
+ 15375 17
= 311 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15374 15381
imp 15382 89
= 7 1297
imp 15384 89
all 15385
imp 15386 89
+ 15375 5
= 311 15388
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 15387 15393
imp 15394 89
* 412 311
s 15396
= 184 15397
imp 15398 89
all 15399
imp 15400 89
* 1 15397
+ 15402 17
= 291 15403
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 15401 15408
imp 15409 89
= 7 15397
imp 15411 89
all 15412
imp 15413 89
+ 15402 5
= 291 15415
imp 15416 89
all 15417
imp 15418 89
imp 15419 89
imp 15414 15420
imp 15421 89
imp 15422 119
imp 15410 15423
* 339 291
s 15425
= 184 15426
imp 15427 89
all 15428
imp 15429 89
* 1 15426
+ 15431 17
= 561 15432
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 15430 15437
imp 15438 89
= 7 15426
imp 15440 89
all 15441
imp 15442 89
+ 15431 5
= 561 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15443 15449
imp 15450 89
imp 15451 119
imp 15439 15452
all 15453
* 336 561
s 15455
= 184 15456
imp 15457 89
all 15458
imp 15459 89
* 1 15456
+ 15461 17
= 457 15462
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 15460 15467
imp 15468 89
= 7 15456
imp 15470 89
all 15471
imp 15472 89
+ 15461 5
= 457 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
imp 15481 119
imp 15469 15482
all 15483
all 15484
= 530 1057
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 1055 15490
imp 15491 89
= 530 1069
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 1068 15497
imp 15498 89
imp 15499 119
imp 15492 15500
all 15501
all 15502
all 15503
spec 1082 338 2904
spec 15504 142 15505
spec 15485 17 15506
spec 15454 1 15507
spec 15424 5 15508
= 337 142
imp 15510 89
all 15511
imp 15512 89
= 698 338
imp 15514 89
all 15515
imp 15516 89
imp 15370 15422
imp 15517 15518
imp 392 14829
all 15520
spec 15521 17 2904
spec 15519 1 15522
mp 15513 15523 2904
mp 15324 15524 2904
mp 15395 15509 15525
mp 15383 15526 2904
subst 15370 1 5 15527 2904
mp 15355 2904 15528
intro 15529
gen 15530
mp 15326 15343 15531
intro 15532
dne 15533
intro 15534
intro 15535
intro 15536
gen 15537
gen 15538
gen 15539
gen 15540
gen 15541
gen 15542
gen 15543
mp 1550 15309 15544
intro 15545
imp 806 613
imp 388 15547
all 15548
+ 338 17
+ 15550 1
= 15551 5
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
imp 15549 15556
imp 15557 89
imp 15558 89
imp 388 15559
imp 15560 89
imp 15561 89
all 15562
+ 311 127
+ 15564 1
= 15565 5
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
imp 1248 15570
imp 15571 89
imp 15572 89
imp 388 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
spec 1258 128 2904
spec 15578 5 15579
imp 1525 310
imp 295 15581
all 15582
all 15583
imp 15584 89
imp 710 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 1493 1464
imp 392 15594
all 15595
all 15596
imp 15597 89
all 15598
= 8 338
imp 15600 89
all 15601
imp 15602 89
imp 15603 613
imp 388 15604
all 15605
imp 1525 1464
imp 295 15607
all 15608
all 15609
imp 15610 89
all 15611
imp 15612 89
imp 10394 15613
imp 15606 15614
imp 388 15615
= 11717 5
imp 15617 89
all 15618
imp 15619 89
imp 14828 1464
imp 1401 15621
all 15622
all 15623
imp 15624 89
all 15625
imp 15626 89
imp 15620 15627
imp 1248 15628
imp 388 15629
all 15630
= 11771 5
imp 15632 89
all 15633
imp 15634 89
= 2590 1409
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
imp 1407 15640
imp 15641 89
imp 15642 1464
imp 1401 15643
all 15644
all 15645
imp 15646 89
all 15647
imp 15648 89
imp 15635 15649
imp 1248 15650
imp 388 15651
all 15652
all 15653
spec 1477 142 2904
spec 15654 127 15655
spec 15631 17 15656
spec 15616 1 15657
mp 388 15658 2904
mp 15549 15659 2904
= 6011 15550
imp 15661 89
all 15662
imp 15663 89
= 10390 15564
imp 15665 89
all 15666
imp 15667 89
imp 15569 10394
imp 15668 15669
= 11717 17
imp 15671 89
all 15672
imp 15673 89
imp 123 15620
imp 15674 15675
all 15676
spec 140 142 2904
spec 15677 5977 15678
spec 15670 1 15679
= 5977 5977
spec 15662 5 2904
refl 5977
law 15683
mp 15681 15682 15684
intro 15685
mp 15664 15680 15686
mp 15555 15687 2904
mp 12078 15660 15688
imp 14828 310
imp 878 15690
all 15691
all 15692
imp 15693 89
imp 2377 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
* 339 127
s 15703
= 698 15704
imp 15705 89
all 15706
imp 15707 89
* 1 15704
+ 15709 142
= 5 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 15708 15715
imp 15716 89
= 142 14461
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 14459 15722
imp 15723 89
= 127 14461
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 14459 15729
imp 15730 89
imp 15724 15731
imp 295 15732
all 15733
all 15734
imp 15735 89
imp 15717 15736
imp 15737 89
imp 15738 89
all 15739
imp 15603 609
imp 388 15741
all 15742
imp 10398 255
imp 388 15744
all 15745
* 312 142
s 15747
= 184 15748
imp 15749 89
all 15750
imp 15751 89
* 1 15748
+ 15753 17
= 5 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15752 15759
imp 15760 89
= 338 1409
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 1407 15766
imp 15767 89
imp 15768 1423
imp 878 15769
all 15770
all 15771
imp 15772 89
imp 15761 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 1245 15778
imp 15746 15779
imp 1387 15780
imp 1245 1285
imp 388 15782
all 15783
= 5 15376
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 15374 15789
imp 15790 89
= 311 1486
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 1484 15796
imp 15797 89
= 127 1486
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 1484 15803
imp 15804 89
imp 15798 15805
imp 1401 15806
all 15807
all 15808
imp 15809 89
imp 15791 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 806 15815
imp 15784 15816
imp 1281 15817
all 15818
spec 1439 1 2904
spec 1438 5 15820
spec 15819 127 15821
spec 15781 17 15822
mp 529 15823 2904
mp 15743 15824 2904
= 15565 17
imp 15826 89
all 15827
imp 15828 89
= 128 15564
imp 15830 89
all 15831
imp 15832 89
+ 291 142
= 143 15834
imp 15835 89
all 15836
imp 15837 89
+ 15834 1
= 15839 5
imp 15840 89
all 15841
imp 15842 89
imp 15843 1449
imp 15838 15844
spec 14065 15550 14066
spec 15845 5 15846
+ 17 338
= 15848 15550
spec 15831 338 2904
spec 6568 338 6569
mp 15849 15850 15851
intro 15852
mp 15833 15847 15853
mp 15829 15854 2904
mp 132 15825 15855
imp 14851 310
imp 2668 15857
all 15858
all 15859
imp 15860 89
imp 3093 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
spec 15867 1 2904
imp 1525 15731
imp 295 15871
all 15872
all 15873
imp 15874 89
imp 15717 15875
imp 15876 89
spec 15697 17 2904
mp 15717 2904 2904
= 338 14756
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 14754 15884
imp 15885 89
= 142 14756
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 14754 15891
imp 15892 89
imp 15886 15893
imp 10181 15894
= 338 1486
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 1484 15900
imp 15901 89
imp 15798 15902
imp 2668 15903
all 15904
spec 15905 5 2904
spec 15895 1 15906
mp 295 15907 2904
* 336 457
s 15909
= 7 15910
imp 15911 89
all 15912
imp 15913 89
* 1 15910
+ 15915 5
= 530 15916
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
imp 15914 15921
imp 15922 89
imp 15923 15886
imp 10181 15924
imp 14851 15798
imp 2668 15926
all 15927
spec 15928 5 2904
spec 15925 1 15929
mp 295 15930 2904
mp 1525 15931 2904
mp 15724 15908 15932
intro 15933
intro 15934
gen 15935
gen 15936
mp 15874 15879 15937
intro 15938
mp 15877 15878 15939
intro 15940
mp 15699 15870 15941
intro 15942
intro 15943
mp 15735 2904 2904
intro 15945
intro 15946
mp 15737 2904 15947
intro 15948
dne 15949
mp 15735 15944 15950
intro 15951
intro 15879
intro 15953
mp 15737 2904 15954
intro 15955
dne 15956
mp 15717 15952 15957
intro 15958
mp 15738 15959 2904
mp 15869 2904 15960
intro 15961
gen 15962
mp 15740 15856 15963
intro 15964
dne 15965
mp 15702 2904 15966
intro 15967
gen 15968
mp 15599 15689 15969
intro 15970
dne 15971
intro 15972
mp 15555 2904 2904
intro 15974
intro 15975
mp 15557 2904 15976
intro 15977
dne 15978
mp 15555 15973 15979
intro 15980
mp 15549 2904 2904
intro 15982
intro 15983
mp 15557 2904 15984
intro 15985
dne 15986
mp 15549 15981 15987
intro 15988
mp 15558 2904 2904
intro 15990
intro 15991
mp 15560 2904 15992
intro 15993
dne 15994
mp 15558 15989 15995
intro 15996
mp 388 2904 2904
intro 15998
intro 15999
mp 15560 2904 16000
intro 16001
dne 16002
mp 388 15997 16003
intro 16004
mp 15561 16005 2904
mp 15593 2904 16006
intro 16007
gen 16008
mp 15563 15580 16009
intro 16010
dne 16011
gen 16012
gen 16013
gen 16014
gen 16015
mp 1510 15546 16016
intro 16017
imp 1493 15731
imp 2037 16019
all 16020
all 16021
imp 16022 89
all 16023
imp 16024 89
imp 1245 16025
all 16026
spec 16026 5 2904
mp 9350 16028 9376
intro 16029
= 184 412
imp 16031 89
all 16032
imp 16033 89
imp 16034 16019
all 16035
all 16036
imp 16037 89
all 16038
imp 16039 89
imp 1332 16040
imp 16026 16041
all 16042
imp 1087 1465
all 16044
all 16045
imp 16046 89
all 16047
imp 16048 89
imp 14417 16049
ind 16026
= 0 303
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 301 16056
imp 16057 89
imp 14468 16058
imp 1087 16059
all 16060
all 16061
spec 16047 0 2904
mp 16062 16063 14443
intro 16064
intro 16065
mp 16050 16051 16066
mp 1245 2904 2904
= 184 339
imp 16069 89
all 16070
imp 16071 89
imp 1525 1423
imp 16072 16073
all 16074
all 16075
imp 16076 89
all 16077
imp 16078 89
imp 14763 89
all 16080
imp 1493 89
all 16082
imp 16083 89
= 457 303
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 301 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
all 16094
spec 1160 338 2904
spec 16095 142 16096
spec 16084 5 16097
imp 14828 15805
imp 1165 16099
all 16100
all 16101
imp 16102 89
all 16103
imp 16104 89
* 412 338
s 16106
= 184 16107
imp 16108 89
all 16109
imp 16110 89
* 1 16107
+ 16112 17
= 5 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 16111 16118
imp 16119 89
imp 15902 15805
imp 392 16121
all 16122
all 16123
imp 16124 89
imp 16120 16125
imp 16126 89
imp 16127 89
all 16128
imp 15603 830
imp 388 16130
all 16131
* 339 311
s 16133
= 184 16134
imp 16135 89
all 16136
imp 16137 89
* 1 16134
+ 16139 17
= 5 16140
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 16138 16145
imp 16146 89
= 311 1518
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 1516 16152
imp 16153 89
= 127 1518
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 1516 16159
imp 16160 89
imp 16154 16161
imp 295 16162
all 16163
all 16164
imp 16165 89
imp 16147 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 15603 16171
imp 16132 16172
imp 3053 16173
imp 1245 2653
imp 388 16175
all 16176
= 5 15348
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 15347 16182
imp 16183 89
= 291 14821
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 14819 16189
imp 16190 89
= 127 14821
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 14819 16196
imp 16197 89
imp 16191 16198
imp 1401 16199
all 16200
all 16201
imp 16202 89
imp 16184 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 10398 16208
imp 16177 16209
imp 5115 16210
all 16211
= 561 1409
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 1407 16217
imp 16218 89
imp 16219 1423
imp 1401 16220
all 16221
all 16222
imp 16223 89
imp 1397 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 1245 16229
imp 1390 16230
imp 1387 16231
all 16232
all 16233
spec 1439 5 2904
spec 16234 127 16235
spec 16212 17 16236
spec 16174 1 16237
mp 1281 16238 2904
= 8 291
imp 16240 89
all 16241
imp 16242 89
imp 16243 830
imp 388 16244
spec 16245 1 2904
mp 388 16246 2904
= 143 311
imp 16248 89
all 16249
imp 16250 89
imp 12078 123
imp 9456 16252
spec 140 1 2904
spec 139 127 16254
spec 16253 338 16255
mp 806 16256 2904
mp 16251 16257 2904
mp 10398 16247 16258
intro 16259
intro 16260
gen 16261
mp 1288 16239 16262
= 11717 142
imp 16264 89
all 16265
imp 16266 89
imp 15635 123
imp 14968 16268
spec 139 311 16254
spec 16269 127 16270
* 412 291
s 16272
= 7 16273
imp 16274 89
all 16275
imp 16276 89
* 1 16273
+ 16278 5
= 561 16279
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
imp 16277 16284
imp 16285 89
= 8 561
imp 16287 89
all 16288
imp 16289 89
imp 16286 16290
= 8 457
imp 16292 89
all 16293
imp 16294 89
imp 1525 16295
all 16296
= 8 530
imp 16298 89
all 16299
imp 16300 89
imp 15336 16301
all 16302
all 16303
spec 1444 311 2904
spec 16304 338 16305
spec 16297 17 16306
spec 16291 1 16307
mp 14763 16308 2904
mp 16243 16271 16309
mp 16267 16310 2904
mp 806 16263 16311
imp 14851 16161
imp 2259 16313
all 16314
all 16315
imp 16316 89
all 16317
imp 16318 89
spec 16317 1 2904
= 5 338
imp 16321 89
= 337 291
imp 16323 89
all 16324
imp 16325 89
= 311 15474
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 15473 16331
imp 16332 89
= 142 15474
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 15473 16338
imp 16339 89
imp 16333 16340
imp 16326 16341
= 338 14821
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
imp 14819 16347
imp 16348 89
imp 16191 16349
imp 878 16350
all 16351
spec 16352 5 2904
spec 16342 1 16353
mp 392 16354 2904
* 336 530
s 16356
= 7 16357
imp 16358 89
all 16359
imp 16360 89
* 1 16357
+ 16362 5
= 2590 16363
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 16361 16368
imp 16369 89
imp 16370 16333
imp 16326 16371
imp 14875 16191
imp 878 16373
all 16374
spec 16375 5 2904
spec 16372 1 16376
mp 392 16377 2904
mp 14828 16378 2904
mp 15902 16355 16379
intro 16380
spec 14970 338 14971
spec 14977 338 14978
mp 1165 16383 2904
mp 9461 16382 16384
mp 16322 16385 2904
mp 392 16381 16386
mp 15805 2904 16387
intro 16388
* 6 561
s 16390
= 184 16391
imp 16392 89
all 16393
imp 16394 89
* 1 16391
+ 16396 17
= 142 16397
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
imp 16395 16402
imp 16403 89
subst 909 5 338 2904 6549
* 312 457
s 16406
= 7 16407
imp 16408 89
all 16409
imp 16410 89
* 1 16407
+ 16412 5
= 530 16413
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 16411 16418
imp 16419 89
* 2255 561
s 16421
= 7 16422
imp 16423 89
all 16424
imp 16425 89
* 1 16422
+ 16427 5
= 142 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 16426 16433
imp 16434 89
= 698 16407
imp 16436 89
all 16437
imp 16438 89
+ 16412 142
= 530 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16439 16445
imp 16446 89
* 2255 530
s 16448
= 846 16449
imp 16450 89
all 16451
imp 16452 89
* 1 16449
+ 16454 338
= 2590 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16453 16460
imp 16461 89
= 7 16449
imp 16463 89
all 16464
imp 16465 89
+ 16454 5
= 2590 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16466 16472
imp 16473 89
imp 16474 6911
imp 16462 16475
* 838 2590
s 16477
= 184 16478
imp 16479 89
all 16480
imp 16481 89
* 1 16478
+ 16483 17
= 2734 16484
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 16482 16489
imp 16490 89
= 7 16478
imp 16492 89
all 16493
imp 16494 89
+ 16483 5
= 2734 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16495 16501
imp 16502 89
imp 16503 119
imp 16491 16504
all 16505
* 336 2734
s 16507
= 184 16508
imp 16509 89
all 16510
imp 16511 89
* 1 16508
+ 16513 17
= 2850 16514
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
imp 16512 16519
imp 16520 89
= 7 16508
imp 16522 89
all 16523
imp 16524 89
+ 16513 5
= 2850 16526
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 16525 16531
imp 16532 89
imp 16533 119
imp 16521 16534
all 16535
all 16536
= 3617 1057
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 1055 16542
imp 16543 89
= 3617 1069
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 1068 16549
imp 16550 89
imp 16551 119
imp 16544 16552
all 16553
all 16554
all 16555
spec 1082 457 2904
spec 16556 561 16557
spec 16537 338 16558
spec 16506 127 16559
spec 16476 1 16560
mp 16447 16561 2904
mp 16420 16562 2904
subst 16435 127 1 16563 2904
intro 16564
* 6 530
s 16566
= 184 16567
imp 16568 89
all 16569
imp 16570 89
* 1 16567
+ 16572 17
= 2590 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 16571 16578
imp 16579 89
subst 2654 338 5 16405 5361
subst 16580 5 338 16581 2904
mp 16420 16565 16582
subst 16404 338 5 16405 16583
mp 15805 2904 16584
intro 16585
mp 16322 16389 16586
intro 16587
dne 16588
intro 16589
intro 16590
gen 16591
gen 16592
mp 16102 16320 16593
intro 16594
intro 16595
mp 16124 2904 2904
intro 16597
intro 16598
mp 16126 2904 16599
intro 16600
dne 16601
mp 16124 16596 16602
intro 16603
mp 16120 2904 2904
intro 16605
intro 16606
mp 16126 2904 16607
intro 16608
dne 16609
mp 16120 16604 16610
intro 16611
mp 16127 16612 2904
mp 16319 2904 16613
intro 16614
gen 16615
mp 16129 16312 16616
intro 16617
dne 16618
mp 16105 2904 16619
intro 16620
gen 16621
mp 16081 16098 16622
intro 16623
dne 16624
mp 16079 2904 16625
intro 16626
gen 16627
mp 16024 16068 16628
intro 16629
dne 16630
intro 16631
= 25 183
imp 16633 89
all 16634
imp 16635 89
imp 201 123
imp 16636 16637
spec 139 208 16254
spec 16638 17 16639
spec 117 1 2904
mp 117 16640 16641
mp 1332 16642 2904
mp 1245 16632 16643
intro 16644
intro 16645
gen 16646
mp 16043 16067 16647
mp 16027 16030 16648
intro 16649
intro 16650
intro 16651
gen 16652
gen 16653
gen 16654
gen 16655
mp 1478 16018 16656
intro 16657
mp 307 2904 2904
intro 16659
intro 16660
mp 309 2904 16661
intro 16662
dne 16663
+ 5 302
= 16665 142
spec 9454 302 2904
* 5 1051
+ 17 16668
= 16669 1
subst 831 142 303 2904 5352
spec 9998 302 9999
subst 16670 303 142 16671 16672
mp 16666 16667 16673
intro 16674
mp 9456 2904 16675
intro 16676
gen 16677
mp 306 16664 16678
intro 16679
dne 16680
intro 16681
gen 16682
gen 16683
gen 16684
gen 16685
mp 1445 16658 16686
intro 16687
s 10472
* 16689 1
* 16107 17
s 16691
= 16690 16692
imp 16693 89
all 16694
imp 16695 89
imp 1946 16696
all 16697
imp 16698 89
all 16699
imp 219 1285
imp 388 16701
all 16702
* 6 311
s 16704
* 16705 1
* 14750 17
s 16707
= 16706 16708
imp 16709 89
all 16710
imp 16711 89
imp 1332 16712
all 16713
imp 16714 89
all 16715
imp 16716 89
imp 16703 16717
imp 1281 16718
spec 1349 17 2904
spec 16719 5 16720
mp 1387 16721 2904
mp 1390 16722 2904
= 337 16107
imp 16724 89
all 16725
imp 16726 89
+ 16112 127
= 5 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16727 16733
imp 16734 89
imp 1493 15805
imp 392 16736
all 16737
all 16738
imp 16739 89
imp 16735 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
* 1051 5
s 16746
* 1050 338
+ 16748 17
* 16747 16749
+ 338 16750
= 16751 1057
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 1055 16756
imp 16757 89
* 16134 127
s 16759
* 16133 291
+ 16761 142
* 16760 16762
+ 291 16763
= 16764 1409
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 1407 16769
imp 16770 89
imp 1416 16771
imp 1401 16772
all 16773
all 16774
imp 16775 89
imp 16758 16776
imp 16777 89
s 1036
* 296 142
+ 16780 5
* 16779 16781
+ 142 16782
spec 16743 16783 2904
= 25 1050
imp 16785 89
all 16786
imp 16787 89
imp 136 14976
spec 190 5 2904
spec 16789 296 16790
= 143 1050
imp 16792 89
all 16793
imp 16794 89
imp 12078 136
imp 10385 16796
= 143 17
imp 16798 89
all 16799
imp 16800 89
imp 123 1449
imp 16801 16802
all 16803
spec 140 5 2904
spec 16804 127 16805
spec 16797 296 16806
mp 9370 16807 2904
+ 14638 1
= 16809 1050
imp 16810 89
all 16811
imp 16812 89
= 143 14638
imp 16814 89
all 16815
imp 16816 89
* 51 338
= 6011 16818
imp 16819 89
all 16820
imp 16821 89
+ 16818 1
= 16823 5
imp 16824 89
all 16825
imp 16826 89
imp 16827 12078
imp 16822 16828
= 10390 17
imp 16830 89
all 16831
imp 16832 89
imp 123 10394
imp 16833 16834
all 16835
spec 140 127 2904
spec 16836 14615 16837
spec 16829 296 16838
= 127 14615
spec 12099 14615 12100
= 1 14638
spec 56 127 2904
refl 14615
law 16844
subst 16842 14615 127 16843 16845
mp 16840 16841 16846
mp 16817 16839 16847
= 143 142
imp 16849 89
all 16850
imp 16851 89
= 16823 413
imp 16853 89
all 16854
imp 16855 89
imp 12078 16856
imp 10341 16857
= 384 339
imp 16859 89
all 16860
imp 16861 89
+ 14653 1
= 16863 340
imp 16864 89
all 16865
imp 16866 89
imp 123 16867
imp 16862 16868
all 16869
= 16863 163
imp 16871 89
all 16872
imp 16873 89
imp 123 16874
imp 1387 16875
all 16876
all 16877
spec 172 51 2904
spec 16878 183 16879
spec 16870 127 16880
spec 16858 127 16881
spec 1137 17 2904
mp 10337 16882 16883
spec 107 127 2904
mp 16852 16884 16885
mp 16813 16848 16886
mp 16795 16808 16887
mp 16788 16791 16888
mp 1055 2904 16889
* 1 16781
+ 16891 142
* 16892 297
+ 16893 5
= 16783 16894
spec 16753 16892 2904
s 1364
* 16897 16749
+ 338 16898
* 1 16749
+ 16900 338
* 16901 1051
+ 16902 17
= 16899 16903
* 16107 1
s 16905
* 16106 311
+ 16907 5
* 16906 16908
+ 311 16909
* 1 16908
+ 16911 311
* 16912 16107
+ 16913 5
= 16910 16914
all 16915
* 16134 1
s 16917
* 16133 17
+ 16919 5
* 16918 16920
+ 17 16921
* 1 16920
+ 16923 17
* 16924 16134
+ 16925 5
= 16922 16926
all 16927
all 16928
spec 1362 296 2904
spec 16929 142 16930
spec 16916 5 16931
spec 16904 1 16932
mp 16895 16896 16933
intro 16934
mp 16755 16890 16935
intro 16936
mp 16758 2904 16937
* 1403 1
= 16939 16763
imp 16940 89
all 16941
imp 16942 89
* 15311 1
= 16944 5
imp 16945 89
all 16946
imp 16947 89
+ 561 5
= 16949 15348
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 15347 16954
imp 16955 89
imp 16948 16956
imp 15355 16957
+ 16907 127
* 16692 16959
= 184 15357
imp 16961 89
all 16962
imp 16963 89
+ 15362 17
= 457 16965
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
imp 16964 16970
imp 16971 89
* 15357 1
= 16973 5
imp 16974 89
all 16975
imp 16976 89
+ 457 5
= 16978 16965
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16964 16983
imp 16984 89
imp 16977 16985
imp 16972 16986
all 16987
= 184 15910
imp 16989 89
all 16990
imp 16991 89
+ 15915 17
= 530 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
* 15910 1
= 17001 5
imp 17002 89
all 17003
imp 17004 89
+ 530 5
= 17006 16993
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 16992 17011
imp 17012 89
imp 17005 17013
imp 17000 17014
all 17015
all 17016
= 2590 1057
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 1055 17022
imp 17023 89
+ 2590 5
= 17025 1057
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 1055 17030
imp 17031 89
imp 1368 17032
imp 17024 17033
all 17034
all 17035
all 17036
spec 1382 311 2904
spec 17037 338 17038
spec 17017 5 17039
spec 16988 1 17040
spec 16958 16960 17041
mp 1416 17042 2904
= 16939 16760
imp 17044 89
all 17045
imp 17046 89
* 312 291
s 17048
* 17049 142
s 17050
= 16944 17051
imp 17052 89
all 17053
imp 17054 89
* 17051 5
= 16944 17056
imp 17057 89
all 17058
imp 17059 89
imp 17055 17060
= 16973 17
imp 17062 89
all 17063
imp 17064 89
= 16973 69
imp 17066 89
all 17067
imp 17068 89
imp 17065 17069
all 17070
spec 1230 16689 2904
spec 17071 16692 17072
spec 17061 16959 17073
* 6 291
s 17075
* 17076 1
= 17077 17051
imp 17078 89
all 17079
imp 17080 89
imp 9927 17081
spec 17082 5 2904
mp 1401 17083 2904
mp 17047 17074 17084
mp 16943 17043 17085
intro 17086
intro 17087
gen 17088
gen 17089
mp 16775 16938 17090
intro 17091
mp 16778 16784 17092
intro 17093
mp 16745 2904 17094
intro 17095
gen 17096
mp 16700 16723 17097
intro 17098
dne 17099
intro 17100
intro 17101
intro 17102
gen 17103
gen 17104
gen 17105
gen 17106
mp 1440 16688 17107
intro 17108
mp 1055 2904 2904
intro 17110
intro 17111
mp 1063 2904 17112
intro 17113
dne 17114
mp 1055 2904 17115
mp 1061 2904 2904
intro 17117
intro 17118
mp 1063 2904 17119
intro 17120
dne 17121
+ 311 17
= 17123 16728
imp 17124 89
all 17125
imp 17126 89
= 16905 17
imp 17128 89
all 17129
+ 291 127
+ 16139 142
= 17131 17132
imp 17133 89
all 17134
imp 17135 89
* 8 16107
+ 17137 127
= 17123 17138
spec 17134 8 2904
* 18 16134
+ 17141 142
= 6567 17142
* 5 16107
+ 17144 127
subst 2795 311 17145 2904 7314
* 17 16134
+ 17147 142
+ 17148 1
= 17149 17142
* 16134 5
= 1 17151
refl 16905
law 17153
subst 17152 16905 17 2904 17154
subst 258 17 16905 17155 4656
+ 17148 17151
= 17157 1
* 1 8910
* 5 8910
+ 1582 127
+ 17160 17161
+ 5 17162
+ 5925 17163
+ 17159 17164
+ 1 17165
= 1 17142
= 17142 1
+ 17160 1582
+ 5 17169
+ 5925 17170
+ 17159 17171
+ 1 17172
+ 17173 127
* 5 8975
* 17 8975
+ 17176 5288
+ 17 17177
+ 1088 17178
+ 17175 17179
+ 5 17180
+ 17181 142
= 17182 1
+ 17172 127
+ 1 17184
+ 17180 142
+ 5 17186
= 17187 8
= 17186 1
+ 17171 127
+ 17159 17190
+ 17179 142
+ 17175 17192
+ 17175 1
= 17193 17194
= 17192 1
+ 17170 127
+ 5925 17197
+ 17178 142
+ 1088 17199
= 17200 5932
= 17199 1
+ 17169 127
+ 5 17203
+ 17177 142
+ 17 17205
= 17206 25
+ 17177 1
+ 17176 6000
= 17208 17209
* 311 291
* 127 17211
+ 17212 5
+ 17213 1
+ 17212 8
= 17214 17215
all 17216
spec 23 17160 2904
spec 17217 1582 17218
spec 17210 127 17219
refl 17204
law 17221
subst 17207 17203 17162 17220 17222
+ 17178 1
+ 17 17208
= 17224 17225
+ 127 8
= 174 17227
all 17228
spec 23 5 2904
spec 17229 17169 17230
spec 17226 127 17231
subst 17202 17204 17163 17223 17232
refl 17198
law 17234
subst 17201 17197 17163 17233 17235
+ 17179 1
+ 1088 17224
= 17237 17238
+ 5382 5
+ 17240 1
+ 5382 8
= 17241 17242
all 17243
spec 23 5925 2904
spec 17244 17170 17245
spec 17239 127 17246
subst 17196 17198 17164 17236 17247
refl 17191
law 17249
subst 17195 17190 17164 17248 17250
+ 17180 1
+ 17175 17237
= 17252 17253
* 17 17211
+ 17255 5
+ 17256 1
+ 17255 8
= 17257 17258
all 17259
spec 23 17159 2904
spec 17260 17171 17261
spec 17254 127 17262
subst 17189 17191 17165 17251 17263
refl 17185
law 17265
subst 17188 17184 17165 17264 17266
+ 17181 1
+ 5 17252
= 17268 17269
spec 23 1 2904
spec 22 17172 17271
spec 17270 127 17272
subst 17183 17185 17166 17267 17273
= 17142 5946
= 17141 1
+ 8910 338
+ 51 17277
* 13 17278
+ 8975 311
+ 51 17280
* 11933 17281
= 17282 1
+ 17159 5925
+ 1 17284
+ 17285 17170
+ 17175 1088
+ 5 17287
+ 17288 17178
= 17289 1
+ 17284 17170
+ 1 17291
+ 17287 17178
+ 5 17293
= 17294 8
+ 17287 1
+ 17175 5932
= 17296 17297
spec 17260 5925 17261
spec 17298 17170 17299
refl 17292
law 17301
subst 17295 17291 17172 17300 17302
+ 17288 1
+ 5 17296
= 17304 17305
spec 22 17284 17271
spec 17306 17170 17307
subst 17290 17292 17173 17303 17308
* 1 17278
* 5 17278
+ 17310 17311
* 5 17281
* 17 17281
+ 17313 17314
= 17315 1
+ 17285 17311
+ 17288 17314
= 17318 17304
= 17314 1
* 5 51
* 5 17277
+ 17321 17322
* 17 17280
+ 6521 17324
= 17325 1
+ 5 17322
+ 17 17324
= 17328 25
+ 8975 1
* 17 17330
+ 17176 70
= 17331 17332
* 127 8
+ 163 271
= 17334 17335
all 17336
spec 74 5 2904
spec 17337 8910 17338
spec 17333 338 17339
refl 17327
law 17341
subst 17329 17322 17169 17340 17342
+ 1 17324
= 17325 17344
refl 17323
law 17346
subst 17345 17321 5 13445 17347
subst 17326 17327 17170 17343 17348
* 17 384
+ 6521 70
= 17350 17351
spec 17337 51 17338
spec 17352 17277 17353
subst 17320 17323 17170 17349 17354
refl 17317
law 17356
subst 17319 17311 17170 17355 17357
+ 1 17314
= 17315 17359
= 17313 1
* 1 17277
+ 52 17362
* 5 17280
+ 17321 17364
= 17365 1
+ 1 17362
+ 5 17364
= 17368 8
* 5 17330
+ 17175 59
= 17370 17371
spec 74 1 2904
spec 73 8910 17373
spec 17372 338 17374
refl 17367
law 17376
subst 17369 17362 17284 17375 17377
+ 1 17364
= 17365 17379
spec 53 1 2904
refl 17363
law 17382
subst 17380 52 1 17381 17383
subst 17366 17367 17285 17378 17384
* 5 384
+ 17321 59
= 17386 17387
spec 73 51 17373
spec 17388 17277 17389
subst 17361 17363 17285 17385 17390
refl 17312
law 17392
subst 17360 17310 17285 17391 17393
subst 17316 17317 17286 17358 17394
* 11933 1
+ 59 70
= 17396 17397
spec 80 1 2904
spec 79 5 17399
spec 17398 17278 17400
subst 17283 17312 17286 17395 17401
subst 17283 17286 17173 17309 17402
* 13 16107
* 11933 16134
= 17405 17396
= 16134 1
+ 17277 51
+ 17280 51
= 17409 1
+ 51 338
+ 8910 17411
+ 8975 384
+ 51 17330
= 17413 17414
+ 17211 8
+ 17211 1
+ 5 17417
= 17416 17418
all 17419
spec 34 8910 2904
spec 17420 51 17421
spec 17415 338 17422
+ 8910 13697
+ 311 51
+ 8975 17425
= 17426 17330
spec 11592 51 11593
refl 17424
law 17429
subst 17427 13697 17411 17428 17430
+ 17280 1
+ 8975 10390
= 17432 17433
+ 17211 5
+ 17435 1
= 17436 17416
all 17437
spec 23 8910 2904
spec 17438 338 17439
spec 17434 51 17440
subst 17410 17424 17412 17431 17441
subst 17410 17412 17278 17423 17442
s 17277
= 1 17409
+ 17277 0
s 17446
+ 17280 0
s 17448
= 17449 208
add0 17277
law 17451
refl 17447
law 17453
subst 17450 17446 17277 17452 17454
addS 17277 0
law 17456
subst 17410 17447 17444 17455 17457
refl 17408
law 17459
subst 17445 17408 17444 17458 17460
= 16134 208
= 16133 1
* 13688 338
* 17411 311
= 17465 1
+ 338 8910
spec 11592 8910 11593
+ 16818 8910
* 51 311
+ 17470 8975
+ 1 8975
= 17471 17472
spec 56 338 2904
refl 17469
law 17475
subst 17473 16818 338 17474 17476
* 17411 1
+ 55 442
= 17478 17479
* 7731 1
+ 55 59
= 17481 17482
all 17483
spec 80 51 2904
spec 17484 142 17485
spec 17480 338 17486
subst 17466 17469 17467 17477 17487
subst 17466 17467 17277 17468 17488
= 16133 5951
= 339 1
= 1 13697
= 13697 1
+ 142 0
s 17494
= 13360 208
add0 142
law 17497
refl 17495
law 17499
subst 17496 17494 142 17498 17500
addS 142 0
law 17502
subst 17493 17495 412 17501 17503
refl 13695
law 17505
subst 17492 13695 412 17504 17506
subst 17491 13695 13688 13700 17507
refl 16106
law 17509
subst 17490 412 13688 17508 17510
subst 17463 17464 17277 17489 17511
refl 16107
law 17513
subst 17462 16106 17277 17512 17514
subst 17407 17444 17408 17461 17515
subst 17407 17408 17278 17443 17516
refl 17404
law 17518
subst 17406 16107 17278 17517 17519
= 17141 16139
refl 17137
law 17522
subst 17521 8 13 11955 17523
subst 17276 17404 17279 17520 17524
subst 17276 17279 17173 17403 17525
refl 17138
law 17527
subst 17275 17137 17173 17526 17528
subst 17168 17174 17166 17274 17529
subst 17167 17138 17166 17530 17528
+ 17163 17285
+ 5288 142
+ 17176 17533
+ 17 17534
+ 17535 17288
= 17536 1
+ 5925 17162
+ 17159 17538
+ 1 17539
+ 5 17540
+ 1088 17534
+ 17175 17542
+ 5 17543
+ 17 17544
= 17545 1
+ 5 17539
+ 1 17547
+ 17 17543
+ 5 17549
= 17550 8
= 17549 1
+ 5 17538
+ 17159 17553
+ 17 17542
+ 17175 17555
= 17556 17194
+ 17 5932
+ 1088 25
= 17558 17559
+ 5 128
= 17227 17561
all 17562
spec 34 5 2904
spec 17563 5925 17564
spec 17560 17162 17565
refl 17554
law 17567
subst 17557 17553 17164 17566 17568
+ 17 17194
+ 17175 25
= 17570 17571
spec 17563 17159 17564
spec 17572 17538 17573
subst 17552 17554 17165 17569 17574
refl 17548
law 17576
subst 17551 17547 17165 17575 17577
spec 17563 1 17564
spec 32 17539 17579
subst 17546 17548 17166 17578 17580
+ 17162 17285
+ 5 17582
+ 17534 17288
+ 17 17584
= 17585 25
= 17584 1
+ 5925 17161
+ 17159 17588
+ 1 17589
+ 17160 17590
+ 1088 17533
+ 17175 17592
+ 5 17593
+ 17176 17594
= 17595 1
+ 17160 17589
+ 1 17597
+ 17176 17593
+ 5 17599
= 17600 8
= 17599 1
+ 17160 17588
+ 17159 17603
+ 17176 17592
+ 17175 17605
= 17606 17194
+ 17176 5932
+ 17176 1
+ 1088 17609
= 17608 17610
+ 17212 1
+ 5 17612
= 17215 17613
all 17614
spec 34 17160 2904
spec 17615 5925 17616
spec 17611 17161 17617
refl 17604
law 17619
subst 17607 17603 17538 17618 17620
+ 17176 17194
+ 17175 17609
= 17622 17623
spec 17615 17159 17616
spec 17624 17588 17625
subst 17602 17604 17539 17621 17626
refl 17598
law 17628
subst 17601 17597 17539 17627 17629
+ 17176 8
+ 5 17609
= 17631 17632
spec 17615 1 17616
spec 17633 17589 17634
subst 17596 17598 17540 17630 17635
+ 17161 17285
+ 17160 17637
+ 17533 17288
+ 17176 17639
= 17640 17609
= 17639 1
+ 17159 5930
+ 1 17643
+ 1582 17644
+ 1088 142
+ 17175 17646
+ 5 17647
+ 5288 17648
= 17649 1
+ 1582 17643
+ 1 17651
+ 5288 17647
+ 5 17653
= 17654 8
= 17653 1
+ 1582 5930
+ 17159 17657
+ 5288 17646
+ 17175 17659
= 17660 17194
+ 5288 5932
+ 1088 6000
= 17662 17663
+ 5290 8
+ 5290 1
+ 5 17666
= 17665 17667
all 17668
spec 34 1582 2904
spec 17669 5925 17670
spec 17664 127 17671
refl 17658
law 17673
subst 17661 17657 17588 17672 17674
+ 5288 17194
+ 17175 6000
= 17676 17677
spec 17669 17159 17670
spec 17678 5930 17679
subst 17656 17658 17589 17675 17680
refl 17652
law 17682
subst 17655 17651 17589 17681 17683
+ 5288 8
+ 5 6000
= 17685 17686
spec 17669 1 17670
spec 17687 17643 17688
subst 17650 17652 17590 17684 17689
+ 127 17285
+ 1582 17691
+ 142 17288
+ 5288 17693
= 17694 6000
= 17693 1
+ 127 17284
+ 1 17697
+ 142 17287
+ 5 17699
= 17700 8
= 17699 1
+ 17159 5945
+ 17175 5968
= 17704 17194
refl 17703
law 17706
subst 17705 5945 5930 5949 17707
+ 142 17194
+ 17175 143
= 17709 17710
+ 338 8
+ 5 6011
= 17712 17713
all 17714
spec 34 127 2904
spec 17715 17159 17716
spec 17711 5925 17717
subst 17702 17703 17643 17708 17718
refl 17698
law 17720
subst 17701 17697 17643 17719 17721
spec 17715 1 17716
spec 5938 17284 17723
subst 17696 17698 17644 17722 17724
refl 17692
law 17726
subst 17695 17691 17644 17725 17727
+ 17533 1
+ 5288 143
= 17729 17730
+ 5290 5
+ 17732 1
= 17733 17665
all 17734
spec 23 1582 2904
spec 17735 127 17736
spec 17731 17285 17737
subst 17642 17692 17645 17728 17738
subst 17642 17645 17590 17690 17739
refl 17638
law 17741
subst 17641 17637 17590 17740 17742
+ 17534 1
+ 17176 17729
= 17744 17745
spec 17217 17161 17218
spec 17746 17285 17747
subst 17587 17638 17591 17743 17748
subst 17587 17591 17540 17636 17749
refl 17583
law 17751
subst 17586 17582 17540 17750 17752
+ 17535 1
+ 17 17744
= 17754 17755
spec 17229 17162 17230
spec 17756 17285 17757
subst 17537 17583 17541 17753 17758
subst 17537 17541 17166 17581 17759
+ 17163 16905
+ 17535 17151
= 17762 17754
= 17151 1
* 17278 1
* 17281 5
= 17766 1
* 17277 1
+ 55 17768
* 17280 5
+ 276 17770
= 17771 1
+ 1 17768
+ 5 17770
= 17774 8
= 17770 1
+ 9168 442
* 8975 5
+ 17778 2937
= 17779 1
+ 17159 442
+ 17175 2937
= 17782 17194
refl 17781
law 17784
subst 17783 442 5925 5954 17785
= 17779 12248
= 17778 1
* 142 5925
* 338 1088
= 17790 1
* 6186 338
spec 7473 338 7474
* 1884 338
* 440 311
= 17795 5951
refl 17794
law 17797
subst 17796 1884 6186 7480 17798
= 1 17795
spec 6196 338 7485
subst 17800 17794 17789 17801 17798
subst 17791 17794 17792 17799 17802
subst 17791 17792 17159 17793 17803
* 338 2937
= 17805 442
refl 9169
law 17807
subst 17806 442 5925 5954 17808
* 8975 1
* 338 2939
= 17810 17811
spec 7378 338 7379
spec 17812 1 17813
subst 17788 9169 17789 17809 17814
subst 17788 17789 17159 17804 17815
refl 17777
law 17817
subst 17787 9168 17159 17816 17818
subst 17780 17781 17284 17786 17819
* 17280 1
+ 17810 2939
= 17821 17822
* 17435 1
* 17211 1
+ 17825 59
= 17824 17826
all 17827
spec 80 8910 2904
spec 17828 338 17829
spec 17823 1 17830
subst 17776 17777 17284 17820 17831
refl 17773
law 17833
subst 17775 17768 17284 17832 17834
+ 1 17770
= 17771 17836
refl 17769
law 17838
subst 17837 55 1 14117 17839
subst 17772 17773 17285 17835 17840
* 17281 1
+ 55 17821
= 17842 17843
spec 17484 17277 17485
spec 17844 1 17845
subst 17767 17769 17285 17841 17846
= 17151 64
subst 17848 16107 17278 17517 17154
subst 17764 17765 17285 17847 17849
refl 17761
law 17851
subst 17763 16905 17285 17850 17852
+ 1 17151
= 17157 17854
= 17148 1
= 17148 5946
= 17147 1
= 17147 70
refl 17144
law 17860
subst 17859 16107 17278 17517 17861
subst 17858 17311 17170 17355 17862
refl 17145
law 17864
subst 17857 17144 17170 17863 17865
subst 17856 17197 17163 17233 17866
+ 17145 16905
refl 17868
law 17869
subst 17855 17145 17163 17867 17870
subst 17158 17761 17532 17853 17871
subst 17158 17532 17166 17760 17872
subst 17158 17166 17138 17531 17873
subst 17150 16905 17 17156 17874
subst 17143 17145 311 17146 17875
mp 17139 17140 17876
intro 17877
mp 17136 2904 17878
intro 17879
gen 17880
mp 17130 2904 17881
intro 17882
dne 17883
mp 17127 2904 17884
intro 17885
gen 17886
mp 1060 17122 17887
intro 17888
dne 17889
mp 1373 17116 17890
intro 17891
intro 17892
intro 17893
gen 17894
gen 17895
gen 17896
gen 17897
gen 17898
mp 1383 17109 17899
intro 17900
* 414 1979
+ 127 17902
= 17903 1
* 1 6070
* 17 369
* 1 17906
+ 17 2119
+ 5 17908
+ 17907 17909
+ 9221 17910
+ 17905 17911
+ 64 17912
* 5 1979
+ 17914 127
* 17915 412
+ 17916 17
= 1 17917
= 17917 1
+ 17907 17908
+ 9221 17920
+ 17905 17921
+ 64 17922
+ 17923 5
* 5 2114
* 127 12604
* 5 17926
+ 127 8619
+ 17927 17928
+ 9141 17929
+ 17925 17930
+ 8647 17931
+ 17932 17
= 17933 1
+ 17922 5
+ 64 17935
+ 17931 17
+ 8647 17937
+ 8647 1
= 17938 17939
= 17937 1
+ 17921 5
+ 17905 17942
+ 17930 17
+ 17925 17944
+ 17925 1
= 17945 17946
= 17944 1
+ 17920 5
+ 9221 17949
+ 17929 17
+ 9141 17951
+ 9141 1
= 17952 17953
= 17951 1
+ 17908 5
+ 17907 17956
+ 17928 17
+ 17927 17958
+ 17927 1
= 17959 17960
= 17958 1
+ 5 2119
+ 17 17963
+ 127 25
+ 17 128
= 17965 17966
spec 5939 5 5940
spec 17967 2119 17968
+ 2119 5
+ 17 17970
+ 8619 17
+ 127 17972
= 17973 128
+ 8619 1
+ 1 8619
= 17975 17976
spec 15 2119 2904
spec 17977 5 17978
refl 17971
law 17980
subst 17974 17970 17963 17979 17981
+ 17928 1
+ 127 17975
= 17983 17984
spec 5980 2119 5981
spec 17985 5 17986
subst 17962 17971 17964 17982 17987
subst 17962 17964 17909 17969 17988
refl 17957
law 17990
subst 17961 17956 17909 17989 17991
+ 17929 1
+ 17927 17983
= 17993 17994
* 142 12631
* 17 17996
+ 17997 5
+ 17998 1
+ 17997 8
= 17999 18000
all 18001
spec 23 17907 2904
spec 18002 17908 18003
spec 17995 5 18004
subst 17955 17957 17910 17992 18005
refl 17950
law 18007
subst 17954 17949 17910 18006 18008
+ 17930 1
+ 9141 17993
= 18010 18011
* 17 8910
+ 18013 5
+ 18014 1
+ 18013 8
= 18015 18016
all 18017
spec 23 9221 2904
spec 18018 17920 18019
spec 18012 5 18020
subst 17948 17950 17911 18009 18021
refl 17943
law 18023
subst 17947 17942 17911 18022 18024
+ 17931 1
+ 17925 18010
= 18026 18027
* 17 1551
+ 18029 5
+ 18030 1
+ 18029 8
= 18031 18032
all 18033
spec 23 17905 2904
spec 18034 17921 18035
spec 18028 5 18036
subst 17941 17943 17912 18025 18037
refl 17936
law 18039
subst 17940 17935 17912 18038 18040
+ 17932 1
+ 8647 18026
= 18042 18043
+ 17970 1
+ 2119 8
= 18045 18046
all 18047
spec 23 64 2904
spec 18048 17922 18049
spec 18044 5 18050
subst 17934 17936 17913 18041 18051
= 17917 42
= 17916 1
+ 9221 17
+ 64 18055
* 18056 12982
+ 9141 127
+ 8647 18058
* 18059 13688
= 18060 1
+ 64 17905
+ 18062 17921
+ 8647 17925
+ 18064 1
+ 8647 17946
= 18065 18066
spec 18048 17905 18049
spec 18067 17921 18068
* 64 12982
* 18055 12982
+ 18070 18071
* 8647 13688
* 18058 13688
+ 18073 18074
= 18075 1
+ 18062 18071
+ 18064 18074
= 18078 18065
= 18074 1
+ 9221 17907
+ 18081 17908
+ 9141 17927
+ 18083 1
+ 9141 17960
= 18084 18085
spec 18018 17907 18019
spec 18086 17908 18087
* 9221 12982
* 17 12982
+ 18089 18090
* 9141 13688
* 127 13688
+ 18092 18093
= 18094 1
+ 18081 18090
+ 18083 18093
= 18097 18084
= 18093 1
+ 6521 2119
+ 6524 8619
= 18101 17976
refl 18100
law 18103
subst 18102 6521 17 6558 18104
spec 7655 127 7661
subst 18099 18100 17908 18105 18106
refl 18096
law 18108
subst 18098 18090 17908 18107 18109
+ 1 18093
= 18094 18111
= 18092 1
* 9221 51
* 9221 127
+ 18114 18115
* 9141 51
* 9141 142
+ 18117 18118
= 18119 1
+ 9221 18115
+ 9141 18118
= 18122 17953
= 18118 1
* 2119 127
* 1 18125
* 8619 142
* 5 18127
= 18128 59
spec 9274 127 9275
refl 18126
law 18131
subst 18129 18125 17906 18130 18132
* 9141 1
* 5 9272
= 18134 18135
spec 85 2119 6180
spec 18136 127 18137
subst 18124 18126 17907 18133 18138
refl 18121
law 18140
subst 18123 18115 17907 18139 18141
+ 1 18118
= 18119 18143
spec 53 9221 2904
refl 18116
law 18146
subst 18144 18114 9221 18145 18147
subst 18120 18121 18081 18142 18148
* 9141 384
+ 18117 18134
= 18150 18151
* 18013 8
* 18013 5
* 18013 1
+ 18154 18155
= 18153 18156
all 18157
spec 74 9221 2904
spec 18158 51 18159
spec 18152 127 18160
subst 18113 18116 18081 18149 18161
refl 18091
law 18163
subst 18112 18089 18081 18162 18164
subst 18095 18096 18082 18110 18165
* 18058 1
+ 18134 271
= 18167 18168
* 18014 1
+ 18155 59
= 18170 18171
all 18172
spec 80 9221 2904
spec 18173 17 18174
spec 18169 12982 18175
subst 18080 18091 18082 18166 18176
subst 18080 18082 17921 18088 18177
refl 18077
law 18179
subst 18079 18071 17921 18178 18180
+ 1 18074
= 18075 18182
= 18073 1
* 64 51
* 64 127
+ 18185 18186
* 8647 51
* 8647 142
+ 18188 18189
= 18190 1
+ 64 18186
+ 8647 18189
= 18193 17939
* 8647 1
* 5 70
= 18195 18196
spec 85 5 6180
spec 18197 127 18198
refl 18192
law 18200
subst 18194 18186 17905 18199 18201
+ 1 18189
= 18190 18203
spec 53 64 2904
refl 18187
law 18206
subst 18204 18185 64 18205 18207
subst 18191 18192 18062 18202 18208
* 8647 384
+ 18188 18195
= 18210 18211
* 2119 8
* 2119 5
+ 18214 9251
= 18213 18215
all 18216
spec 74 64 2904
spec 18217 51 18218
spec 18212 127 18219
subst 18184 18187 18062 18209 18220
refl 18072
law 18222
subst 18183 18070 18062 18221 18223
subst 18076 18077 18063 18181 18224
* 18059 1
+ 18195 18167
= 18226 18227
* 17970 1
+ 9251 59
= 18229 18230
all 18231
spec 80 64 2904
spec 18232 18055 18233
spec 18228 12982 18234
subst 18061 18072 18063 18225 18235
subst 18061 18063 17923 18069 18236
* 18056 336
* 18059 412
= 18239 18226
= 412 1
spec 5947 51 5948
= 1 13695
= 13695 1
= 17495 208
refl 6576
law 18246
subst 18245 6575 127 9875 18247
addS 127 0
law 18249
subst 18244 6576 336 18248 18250
refl 6571
law 18252
subst 18243 6571 336 18251 18253
subst 18241 6571 12982 18242 18254
refl 18238
law 18256
subst 18240 336 12982 18255 18257
* 1 412
= 17916 18259
= 17915 1
+ 64 9221
+ 18262 17
+ 8647 9141
+ 18264 1
+ 8647 17953
= 18265 18266
spec 18048 9221 18049
spec 18267 17 18268
= 17915 6567
= 17914 1
* 1 17963
* 5 25
+ 8647 59
= 18273 18274
spec 73 5 17373
spec 18275 2119 18276
= 17914 59
= 1979 1
= 1979 42
refl 1352
law 18281
subst 18280 367 2119 9230 18282
subst 18279 17970 17963 17979 18283
refl 1355
law 18285
subst 18278 1352 17963 18284 18286
subst 18271 18272 18262 18277 18287
refl 1356
law 18289
subst 18270 1355 18262 18288 18290
subst 18261 18263 18056 18269 18291
refl 1357
law 18293
subst 18260 1356 18056 18292 18294
subst 18054 18238 18057 18258 18295
subst 18054 18057 17923 18237 18296
refl 1358
law 18298
subst 18053 1357 17923 18297 18299
subst 17919 17924 17913 18052 18300
subst 17918 1358 17913 18301 18299
+ 17907 17963
+ 9221 18303
+ 17905 18304
+ 64 18305
+ 17 18306
+ 17 8619
+ 17927 18308
+ 9141 18309
+ 17925 18310
+ 8647 18311
+ 127 18312
= 18313 1
+ 17 18305
+ 64 18315
+ 127 18311
+ 8647 18317
= 18318 17939
= 18317 1
+ 17 18304
+ 17905 18321
+ 127 18310
+ 17925 18323
= 18324 17946
= 18323 1
+ 17 18303
+ 9221 18327
+ 127 18309
+ 9141 18329
= 18330 17953
= 18329 1
+ 17907 17964
+ 127 18308
+ 17927 18334
= 18335 17960
refl 18333
law 18337
subst 18336 17964 17909 17969 18338
+ 127 17960
+ 17927 128
= 18340 18341
spec 5939 17907 5940
spec 18342 17963 18343
subst 18332 18333 17910 18339 18344
refl 18328
law 18346
subst 18331 18327 17910 18345 18347
+ 127 17953
+ 9141 128
= 18349 18350
spec 5939 9221 5940
spec 18351 18303 18352
subst 18326 18328 17911 18348 18353
refl 18322
law 18355
subst 18325 18321 17911 18354 18356
+ 127 17946
+ 17925 128
= 18358 18359
spec 5939 17905 5940
spec 18360 18304 18361
subst 18320 18322 17912 18357 18362
refl 18316
law 18364
subst 18319 18315 17912 18363 18365
+ 127 17939
+ 8647 128
= 18367 18368
spec 5939 64 5940
spec 18369 18305 18370
subst 18314 18316 17913 18366 18371
= 17903 128
= 17902 1
+ 1 1197
+ 51 18375
* 18376 17963
+ 5 4885
+ 51 18378
* 18379 18308
= 18380 1
+ 17905 18081
+ 64 18382
+ 17963 18383
+ 17925 18083
+ 8647 18385
+ 18308 18386
= 18387 1
+ 17907 2119
+ 9221 18389
+ 17905 18390
+ 64 18391
+ 5 18392
+ 17927 8619
+ 9141 18394
+ 17925 18395
+ 8647 18396
+ 17 18397
= 18398 1
+ 5 18391
+ 64 18400
+ 17 18396
+ 8647 18402
= 18403 17939
= 18402 1
+ 5 18390
+ 17905 18406
+ 17 18395
+ 17925 18408
= 18409 17946
= 18408 1
+ 5 18389
+ 9221 18412
+ 17 18394
+ 9141 18414
= 18415 17953
+ 17 17960
+ 17927 25
= 18417 18418
spec 17563 17907 17564
spec 18419 2119 18420
refl 18413
law 18422
subst 18416 18412 18303 18421 18423
+ 17 17953
+ 9141 25
= 18425 18426
spec 17563 9221 17564
spec 18427 18389 18428
subst 18411 18413 18304 18424 18429
refl 18407
law 18431
subst 18410 18406 18304 18430 18432
+ 17 17946
+ 17925 25
= 18434 18435
spec 17563 17905 17564
spec 18436 18390 18437
subst 18405 18407 18305 18433 18438
refl 18401
law 18440
subst 18404 18400 18305 18439 18441
+ 17 17939
+ 8647 25
= 18443 18444
spec 17563 64 17564
spec 18445 18391 18446
subst 18399 18401 18306 18442 18447
+ 2119 18383
+ 5 18449
+ 8619 18386
+ 17 18451
= 18452 25
= 18451 1
+ 2119 18382
+ 64 18455
+ 8619 18385
+ 8647 18457
= 18458 17939
= 18457 1
+ 2119 18081
+ 17905 18461
+ 8619 18083
+ 17925 18463
= 18464 17946
= 18463 1
+ 2119 17907
+ 9221 18467
+ 8619 17927
+ 9141 18469
= 18470 17953
spec 17977 17907 17978
refl 18468
law 18473
subst 18471 18467 18389 18472 18474
+ 8619 17953
+ 9141 17975
= 18476 18477
+ 8910 8
+ 8910 1
+ 5 18480
= 18479 18481
all 18482
spec 34 2119 2904
spec 18483 9221 18484
spec 18478 17907 18485
subst 18466 18468 18390 18475 18486
refl 18462
law 18488
subst 18465 18461 18390 18487 18489
+ 8619 17946
+ 17925 17975
= 18491 18492
spec 18483 17905 18484
spec 18493 18081 18494
subst 18460 18462 18391 18490 18495
refl 18456
law 18497
subst 18459 18455 18391 18496 18498
+ 8619 17939
+ 8647 17975
= 18500 18501
spec 18483 64 18484
spec 18502 18382 18503
subst 18454 18456 18392 18499 18504
refl 18450
law 18506
subst 18453 18449 18392 18505 18507
+ 18308 1
+ 17 17975
= 18509 18510
spec 17229 2119 17230
spec 18511 18383 18512
subst 18388 18450 18393 18508 18513
subst 18388 18393 18306 18448 18514
* 51 17963
* 18375 17963
+ 18516 18517
* 51 18308
* 18378 18308
+ 18519 18520
= 18521 1
+ 17963 18517
+ 18308 18520
= 18524 18509
= 18520 1
+ 17905 17907
+ 18262 18527
+ 17925 17927
+ 18264 18529
= 18530 1
+ 9221 18527
+ 64 18532
+ 9141 18529
+ 8647 18534
= 18535 17939
+ 9141 17946
+ 17925 17953
= 18537 18538
+ 18013 1
+ 5 18540
= 18016 18541
all 18542
spec 34 9221 2904
spec 18543 17905 18544
spec 18539 17907 18545
refl 18533
law 18547
subst 18536 18532 18382 18546 18548
spec 18267 18527 18268
subst 18531 18533 18383 18549 18550
* 1197 17963
+ 18272 18552
* 5 18308
* 4885 18308
+ 18554 18555
= 18556 1
+ 18262 18552
+ 18264 18555
= 18559 18265
= 18555 1
* 1197 5
* 1197 2119
+ 18562 18563
* 4885 17
* 4885 8619
+ 18565 18566
= 18567 1
+ 17905 18563
+ 17925 18566
= 18570 17946
= 18566 1
* 127 2119
* 1 18573
* 142 8619
* 5 18575
= 18576 59
= 18575 1
* 367 127
* 1978 142
= 18580 6186
refl 18579
law 18582
subst 18581 367 2119 9230 18583
= 1 18580
* 142 271
= 9208 18586
spec 6197 17 6198
spec 18587 127 18588
subst 18585 18579 18573 18589 18583
subst 18578 18579 18125 18584 18590
subst 18578 18125 17906 18130 18591
refl 18574
law 18593
subst 18577 18573 17906 18592 18594
spec 6179 2119 6181
subst 18572 18574 17907 18595 18596
refl 18569
law 18598
subst 18571 18563 17907 18597 18599
+ 1 18566
= 18567 18601
= 18565 1
* 1 163
* 5 161
= 18605 59
refl 18604
law 18607
subst 18606 163 6070 7121 18608
spec 6179 5 6181
subst 18603 18604 17905 18609 18610
refl 18564
law 18612
subst 18602 18562 17905 18611 18613
subst 18568 18569 18527 18600 18614
* 4885 25
+ 18565 6177
= 18616 18617
* 2109 8
* 2109 5
* 2109 1
+ 18620 18621
= 18619 18622
all 18623
spec 74 1197 2904
spec 18624 5 18625
spec 18618 2119 18626
subst 18561 18564 18527 18615 18627
refl 18558
law 18629
subst 18560 18552 18527 18628 18630
+ 1 18555
= 18556 18632
refl 18553
law 18634
subst 18633 18272 18262 18277 18635
subst 18557 18558 18528 18631 18636
* 18378 1
+ 59 6177
= 18638 18639
spec 79 1197 17399
spec 18640 17963 18641
subst 18526 18553 18528 18637 18642
subst 18526 18528 18383 18551 18643
refl 18523
law 18645
subst 18525 18517 18383 18644 18646
+ 1 18520
= 18521 18648
= 18519 1
* 51 2119
+ 276 18651
* 51 8619
+ 14653 18653
= 18654 1
+ 5 18651
+ 17 18653
= 18657 25
spec 56 2119 2904
refl 18656
law 18660
subst 18658 18651 2119 18659 18661
+ 1 18653
= 18654 18663
spec 56 5 2904
refl 18652
law 18666
subst 18664 276 5 18665 18667
subst 18655 18656 17963 18662 18668
* 51 25
+ 14653 55
= 18670 18671
* 51 8
+ 276 55
= 18673 18674
all 18675
spec 74 51 2904
spec 18676 5 18677
spec 18672 2119 18678
subst 18650 18652 17963 18669 18679
refl 18518
law 18681
subst 18649 18516 17963 18680 18682
subst 18522 18523 18384 18647 18683
* 18379 1
+ 55 18638
= 18685 18686
spec 17484 18375 17485
spec 18687 17963 18688
subst 18381 18518 18384 18684 18689
subst 18381 18384 18306 18515 18690
* 18376 1352
* 18379 1979
= 18693 18685
refl 18692
law 18695
subst 18694 1352 17963 18284 18696
* 1 1979
= 17902 18698
= 414 1
+ 18375 51
+ 18378 51
= 18702 1
+ 51 1197
+ 1 18704
+ 5 384
= 18706 7733
spec 34 1 2904
spec 33 51 18708
spec 18707 1197 18709
+ 1197 51
+ 1 18711
+ 4885 51
+ 5 18713
= 18714 8
+ 4885 1
+ 1 4885
= 18716 18717
spec 15 1197 2904
spec 18718 51 18719
refl 18712
law 18721
subst 18715 18711 18704 18720 18722
+ 18378 1
+ 5 18716
= 18724 18725
spec 22 1197 17271
spec 18726 51 18727
subst 18703 18712 18705 18723 18728
subst 18703 18705 18376 18710 18729
s 18375
= 1 18702
+ 18375 0
s 18733
+ 18378 0
s 18735
= 18736 208
add0 18375
law 18738
refl 18734
law 18740
subst 18737 18733 18375 18739 18741
addS 18375 0
law 18743
subst 18703 18734 18731 18742 18744
refl 18701
law 18746
subst 18732 18701 18731 18745 18747
= 414 208
= 413 1
* 12982 1
* 13688 5
= 18752 1
+ 55 271
+ 276 1882
= 18755 1
+ 1 271
+ 5 1882
= 18758 8
refl 18757
law 18760
subst 18759 271 1197 6189 18761
+ 1 1882
= 18755 18763
refl 18754
law 18765
subst 18764 55 1 14117 18766
subst 18756 18757 18375 18762 18767
* 13688 1
+ 55 1884
= 18769 18770
spec 17484 127 17485
spec 18771 1 18772
subst 18753 18754 18375 18768 18773
= 413 64
refl 1009
law 18776
subst 18775 336 12982 18255 18777
subst 18750 18751 18375 18774 18778
refl 1351
law 18780
subst 18749 1009 18375 18779 18781
subst 18700 18731 18701 18748 18782
subst 18700 18701 18376 18730 18783
refl 1353
law 18785
subst 18699 1351 18376 18784 18786
subst 18374 18692 18377 18697 18787
subst 18374 18377 18306 18691 18788
refl 1354
law 18790
subst 18373 1353 18306 18789 18791
subst 17904 18307 17913 18372 18792
subst 17904 17913 1358 18302 18793
gen 18794
gen 18795
gen 18796
gen 18797
mp 1363 17901 18798
intro 18799
imp 1332 16696
all 18801
imp 18802 89
all 18803
imp 18804 89
imp 219 18805
all 18806
spec 18806 1 2904
spec 107 1 2904
mp 107 18808 18809
intro 18810
imp 1021 16696
all 18812
imp 18813 89
all 18814
imp 18815 89
imp 983 18816
imp 18806 18817
all 18818
= 7 0
imp 18820 89
all 18821
imp 18822 89
imp 18823 1341
all 18824
imp 18825 89
all 18826
imp 18827 89
imp 112 18828
ind 18806
s 10407
* 18831 1
* 297 0
s 18833
= 18832 18834
imp 18835 89
all 18836
imp 18837 89
imp 18823 18838
all 18839
spec 18826 0 2904
spec 196 1 2904
imp 112 201
imp 1087 18843
spec 9488 0 9489
spec 18844 1 18845
mp 18823 18846 2904
mp 112 18847 10617
mp 195 18842 18848
intro 18849
dne 18850
intro 18851
gen 18852
mp 18840 18841 18853
intro 18854
intro 18855
mp 18829 18830 18856
spec 16638 5 16639
mp 117 18858 16641
mp 983 18859 2904
mp 219 2904 18860
* 16134 17
s 18862
= 16706 18863
imp 18864 89
all 18865
imp 18866 89
imp 9469 18867
all 18868
imp 18869 89
all 18870
imp 18871 89
* 1297 5
= 18873 16906
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
* 1403 5
= 18880 16918
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 1946 18887
imp 16852 18888
imp 16132 18889
imp 3053 18890
imp 10398 2653
imp 388 18892
all 18893
* 1480 5
s 16944
= 18895 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 983 18903
imp 9456 18904
imp 18894 18905
imp 5115 18906
all 18907
imp 806 2794
imp 388 18909
all 18910
* 1512 5
* 15456 1
s 18913
= 18912 18914
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 983 18921
imp 1292 18922
imp 18911 18923
imp 9602 18924
all 18925
all 18926
spec 1313 127 2904
spec 18927 17 18928
spec 18908 17 18929
spec 18891 5 18930
mp 1281 18931 2904
mp 1288 18932 2904
spec 107 17 2904
mp 9354 18933 18934
mp 1533 18935 2904
* 17049 17
s 18937
= 17077 18938
imp 18939 89
all 18940
imp 18941 89
imp 12503 18942
all 18943
imp 18944 89
all 18945
imp 18946 89
= 7 312
imp 18948 89
all 18949
imp 18950 89
* 16391 1
* 16422 17
s 18953
= 18952 18954
imp 18955 89
all 18956
imp 18957 89
imp 18951 18958
all 18959
imp 18960 89
all 18961
imp 18962 89
* 142 18938
+ 18964 17
* 17049 18965
s 18966
= 17077 18967
imp 18968 89
all 18969
imp 18970 89
imp 12503 18971
all 18972
* 17 16906
+ 18974 1
spec 18961 18975 2904
* 1512 1
= 18977 5
imp 18978 89
all 18979
imp 18980 89
s 17151
* 16760 18982
* 127 18982
+ 18984 5
* 16134 18985
s 18986
= 1 18967
* 17049 1
s 18989
* 142 18990
+ 18991 1
* 17049 18992
s 18993
* 17051 18990
= 18994 18995
* 16422 1
s 18997
* 5 18998
+ 18999 1
* 16422 19000
s 19001
* 16422 5
s 19003
* 19004 18998
= 19002 19005
all 19006
spec 1324 16134 2904
spec 19007 127 19008
spec 18996 5 19009
refl 18987
law 19011
subst 18988 18987 18983 19010 19012
* 17051 18938
= 17077 19014
imp 19015 89
all 19016
imp 19017 89
* 16422 338
s 19019
= 18977 19020
imp 19021 89
all 19022
imp 19023 89
* 19020 5
= 18977 19025
imp 19026 89
all 19027
imp 19028 89
imp 19024 19029
= 17001 17
imp 19031 89
all 19032
imp 19033 89
= 17001 69
imp 19035 89
all 19036
imp 19037 89
imp 19034 19038
all 19039
* 208 311
s 19041
spec 1230 19042 2904
spec 19040 16760 19043
spec 19030 18982 19044
= 18952 19020
imp 19046 89
all 19047
imp 19048 89
imp 9927 19049
spec 19050 1 2904
spec 225 1 2904
spec 224 142 19052
spec 1232 142 9470
mp 12503 19054 2904
mp 15603 19053 19055
mp 4770 19056 2904
mp 1987 19051 19057
mp 17081 19045 19058
mp 19018 2904 19059
intro 19060
* 16422 127
s 19062
* 19020 19063
= 18952 19064
imp 19065 89
all 19066
imp 19067 89
subst 785 1 142 2904 10685
* 312 561
s 19070
* 19071 1
= 19072 5
imp 19073 89
all 19074
imp 19075 89
* 18982 16760
= 1 19014
* 17051 1
* 1 17051
= 19079 19080
spec 66 16760 2904
spec 19081 18982 19082
refl 18983
law 19084
subst 19078 18983 19077 19083 19085
* 15426 1
= 19087 18938
imp 19088 89
all 19089
imp 19090 89
= 19072 19063
imp 19092 89
all 19093
imp 19094 89
* 19063 5
= 19072 19096
imp 19097 89
all 19098
imp 19099 89
imp 19095 19100
* 2255 457
s 19102
* 19103 1
= 19104 17
imp 19105 89
all 19106
imp 19107 89
= 19104 69
imp 19109 89
all 19110
imp 19111 89
imp 19108 19112
all 19113
spec 1230 15397 2904
spec 19114 18982 19115
spec 19101 16760 19116
* 15397 17
= 19118 18982
spec 19089 17 2904
mp 19119 19120 2904
intro 19121
mp 19091 19117 19122
subst 19076 19077 18983 19086 19123
subst 19068 142 1 19069 19124
mp 19018 2904 19125
intro 19126
mp 4770 19061 19127
intro 19128
dne 19129
subst 18981 18983 18987 19013 19130
intro 19131
gen 19132
mp 18973 18976 19133
intro 19134
mp 18963 2904 19135
intro 19136
gen 19137
mp 18876 2904 19138
intro 19139
dne 19140
mp 18947 2904 19141
intro 19142
gen 19143
mp 18879 18936 19144
intro 19145
dne 19146
mp 18872 2904 19147
intro 19148
gen 19149
mp 18804 18861 19150
intro 19151
dne 19152
intro 19153
intro 19154
gen 19155
mp 18819 18857 19156
mp 18807 18811 19157
intro 19158
intro 19159
gen 19160
gen 19161
mp 1350 18800 19162
intro 19163
s 163
* 17 19165
+ 19166 5
* 127 19167
s 19168
= 19169 1
* 17 17
* 5 19171
* 1 19172
+ 5349 8647
+ 19173 19174
+ 51 19175
s 367
* 19177 19165
= 1 19178
= 19178 1
+ 51 8647
+ 51 5349
* 19181 19182
+ 51 2119
+ 51 6070
* 19184 19185
= 19186 1
+ 19173 8647
+ 19182 19188
* 5 17906
+ 19190 2119
+ 19185 19191
= 19192 1
+ 5349 19188
+ 51 19194
+ 6070 19191
+ 51 19196
= 19197 384
+ 19190 1
+ 6070 19199
+ 6070 1
+ 19190 19201
= 19200 19202
+ 2114 8
+ 2114 1
+ 5 19205
= 19204 19206
all 19207
spec 34 5349 2904
spec 19208 19173 19209
spec 19203 8647 19210
refl 19195
law 19212
subst 19198 19194 19175 19211 19213
+ 19185 1
+ 51 19201
= 19215 19216
spec 7735 5349 7736
spec 19217 19188 19218
subst 19193 19195 19176 19214 19219
* 51 19182
* 8647 19182
+ 19221 19222
* 51 19185
* 2119 19185
+ 19224 19225
= 19226 1
+ 19182 19222
+ 19185 19225
= 19229 19215
= 19225 1
+ 8647 19173
+ 2119 1
+ 1 2119
= 19233 19234
spec 15 8647 2904
spec 19235 19173 19236
* 8647 5349
+ 18188 19238
* 2119 51
* 2119 6070
+ 19240 19241
= 19242 1
+ 8647 19238
+ 2119 19241
= 19245 19233
= 19241 1
* 1 19171
* 5 19248
* 5 369
* 17 19250
= 19251 1
* 64 19171
spec 18197 19171 18198
* 59 19171
* 69 369
* 1 369
= 19256 19257
= 70 5349
spec 66 5 2904
spec 19259 1 19260
refl 19255
law 19262
subst 19258 59 64 19261 19263
= 1 19256
spec 5389 1 5390
spec 84 19171 19266
subst 19265 19255 19249 19267 19263
subst 19252 19255 19253 19264 19268
subst 19252 19253 19173 19254 19269
* 17 5349
* 5 19271
* 127 6070
* 17 19273
= 19274 70
= 19273 1
* 5349 17
spec 7626 17 7627
* 70 17
* 163 127
= 19280 1197
refl 19279
law 19282
subst 19281 70 5349 7634 19283
= 1 19280
spec 5388 17 7639
subst 19285 19279 19271 19286 19283
subst 19276 19279 19277 19284 19287
subst 19276 19277 19248 19278 19288
refl 19272
law 19290
subst 19275 19271 19248 19289 19291
spec 11267 5349 11268
subst 19247 19272 19249 19292 19293
subst 19247 19249 19173 19270 19294
refl 19244
law 19296
subst 19246 19238 19173 19295 19297
+ 1 19241
= 19242 19299
spec 53 8647 2904
refl 19239
law 19302
subst 19300 18188 8647 19301 19303
subst 19243 19244 19232 19298 19304
* 2119 384
+ 19240 9251
= 19306 19307
* 8619 8
+ 9143 9272
= 19309 19310
all 19311
spec 74 8647 2904
spec 19312 51 19313
spec 19308 5349 19314
subst 19231 19239 19232 19305 19315
subst 19231 19232 19188 19237 19316
refl 19228
law 19318
subst 19230 19222 19188 19317 19319
+ 1 19225
= 19226 19321
= 19224 1
* 51 5349
+ 14284 19324
* 51 6070
+ 14284 19326
= 19327 1
+ 51 19324
+ 51 19326
= 19330 384
spec 56 5349 2904
refl 19329
law 19333
subst 19331 19324 5349 19332 19334
+ 1 19326
= 19327 19336
refl 19325
law 19338
subst 19337 14284 51 14363 19339
subst 19328 19329 19182 19335 19340
* 51 384
+ 14284 55
= 19342 19343
spec 18676 51 18677
spec 19344 5349 19345
subst 19323 19325 19182 19341 19346
refl 19223
law 19348
subst 19322 19221 19182 19347 19349
subst 19227 19228 19189 19320 19350
* 19184 1
+ 55 9251
= 19352 19353
spec 17484 8647 17485
spec 19354 19182 19355
subst 19187 19223 19189 19351 19356
subst 19187 19189 19176 19220 19357
* 19181 1315
* 19184 19165
= 19360 19352
= 19165 1
+ 5349 51
+ 1 6070
= 19201 19364
spec 15 5349 2904
spec 19365 51 19366
s 5349
+ 6070 51
= 1 19369
= 19369 1
+ 5349 0
s 19372
+ 6070 0
s 19374
= 19375 208
add0 5349
law 19377
refl 19373
law 19379
subst 19376 19372 5349 19378 19380
addS 5349 0
law 19382
subst 19371 19373 19368 19381 19383
refl 19363
law 19385
subst 19370 19363 19368 19384 19386
= 19165 208
refl 1315
law 19389
subst 19388 70 5349 7634 19390
subst 19362 19368 19363 19387 19391
subst 19362 19363 19182 19367 19392
refl 19359
law 19394
subst 19361 1315 19182 19393 19395
* 1 19165
= 19178 19397
= 19177 1
+ 8647 51
spec 19235 51 19236
s 8647
+ 2119 51
= 1 19403
= 19403 1
+ 8647 0
s 19406
+ 2119 0
s 19408
= 19409 208
add0 8647
law 19411
refl 19407
law 19413
subst 19410 19406 8647 19412 19414
addS 8647 0
law 19416
subst 19405 19407 19402 19415 19417
refl 19400
law 19419
subst 19404 19400 19402 19418 19420
= 19177 208
refl 1320
law 19423
subst 19422 69 8647 8648 19424
subst 19399 19402 19400 19421 19425
subst 19399 19400 19181 19401 19426
refl 1321
law 19428
subst 19398 1320 19181 19427 19429
subst 19180 19359 19183 19396 19430
subst 19180 19183 19176 19358 19431
subst 19179 1321 19176 19432 19429
+ 19175 51
+ 6070 2119
+ 19190 19435
+ 19436 51
= 19437 1
+ 51 19174
+ 19173 19439
+ 19190 384
+ 51 19199
= 19441 19442
* 17 17926
+ 19444 8
+ 19444 1
+ 5 19446
= 19445 19447
all 19448
spec 34 19173 2904
spec 19449 51 19450
spec 19443 19174 19451
+ 19174 51
+ 19173 19453
+ 19435 51
+ 19190 19455
= 19456 19199
= 19455 1
+ 5349 19181
+ 6070 384
= 19460 19216
spec 19208 51 19209
spec 19461 8647 19462
+ 5349 19400
+ 6070 19403
= 19465 19201
refl 19464
law 19467
subst 19466 19400 19181 19401 19468
+ 19435 1
+ 6070 19233
= 19470 19471
+ 2114 5
+ 19473 1
= 19474 19204
all 19475
spec 23 5349 2904
spec 19476 8647 19477
spec 19472 51 19478
subst 19458 19464 19459 19469 19479
subst 19458 19459 19439 19463 19480
refl 19454
law 19482
subst 19457 19453 19439 19481 19483
+ 19436 1
+ 19190 19470
= 19485 19486
+ 19444 5
+ 19488 1
= 19489 19445
all 19490
spec 23 19173 2904
spec 19491 19174 19492
spec 19487 51 19493
subst 19438 19454 19440 19484 19494
subst 19438 19440 19176 19452 19495
s 19175
= 1 19437
+ 19175 0
s 19499
+ 19436 0
s 19501
= 19502 208
add0 19175
law 19504
refl 19500
law 19506
subst 19503 19499 19175 19505 19507
addS 19175 0
law 19509
subst 19438 19500 19497 19508 19510
refl 19434
law 19512
subst 19498 19434 19497 19511 19513
= 19169 208
= 19168 1
* 1 8647
+ 19517 5
+ 1 19518
* 17 19519
* 5 2119
+ 19521 17
+ 5 19522
* 127 19523
= 19524 1
* 17 19518
+ 70 19526
* 127 19522
+ 163 19528
= 19529 1
+ 5349 19526
+ 6070 19528
= 19532 19201
= 19528 1
* 17 19517
+ 19535 69
* 127 19521
+ 19537 367
= 19538 1
+ 19173 69
+ 19190 367
= 19541 19199
refl 19540
law 19543
subst 19542 69 8647 8648 19544
+ 1 367
= 19538 19546
= 19537 1
* 17 8647
* 1 19549
* 5 18573
= 19551 59
= 18573 1
* 8647 17
spec 11267 17 11268
* 69 17
= 18579 1197
refl 19556
law 19558
subst 19557 69 8647 8648 19559
= 1 18579
spec 11277 17 11278
subst 19561 19556 19549 19562 19559
subst 19553 19556 19554 19560 19563
subst 19553 19554 19172 19555 19564
refl 19550
law 19566
subst 19552 19549 19172 19565 19567
* 5349 8647
spec 7626 8647 7627
* 70 8647
* 163 2119
= 19572 9221
refl 19571
law 19574
subst 19573 70 5349 7634 19575
= 1 19572
spec 5388 8647 7639
subst 19577 19571 19535 19578 19575
subst 19548 19571 19569 19576 19579
subst 19548 19569 19550 19570 19580
subst 19548 19550 19173 19568 19581
refl 19536
law 19583
subst 19547 19535 19173 19582 19584
subst 19539 19540 19188 19545 19585
+ 19521 1
* 127 19587
+ 19537 271
= 19588 19589
spec 7659 19517 7660
spec 19590 5 19591
subst 19534 19536 19188 19586 19592
refl 19531
law 19594
subst 19533 19526 19188 19593 19595
+ 1 19528
= 19529 19597
refl 19527
law 19599
subst 19598 70 5349 7634 19600
subst 19530 19531 19194 19596 19601
spec 7659 1 7660
spec 17336 19518 19603
subst 19525 19527 19194 19602 19604
subst 19525 19194 19175 19211 19605
= 19168 271
= 19167 1
+ 19518 1
+ 19522 5
= 19610 1
+ 19517 13
+ 19521 8
+ 5 19587
= 19613 19614
* 17 8619
+ 19616 8
+ 19616 1
+ 5 19618
= 19617 19619
all 19620
spec 34 19517 2904
spec 19621 1 19622
spec 19615 5 19623
+ 19517 8
+ 19521 18
= 19626 19587
refl 19625
law 19628
subst 19627 8 13 11955 19629
+ 19522 1
+ 19521 25
= 19631 19632
+ 19616 5
+ 19634 1
= 19635 19617
all 19636
spec 23 19517 2904
spec 19637 5 19638
spec 19633 1 19639
subst 19611 19625 19612 19630 19640
subst 19611 19612 19519 19624 19641
= 19167 13
= 19166 1
* 5 19182
* 17 19185
= 19646 1
+ 5 19517
spec 9998 19517 9999
* 5 5349
+ 17321 19650
* 17 6070
+ 6521 19652
= 19653 1
+ 5 19650
+ 17 19652
= 19656 25
= 19652 1
* 64 17
spec 18197 17 18198
* 59 17
* 69 127
= 19662 1197
refl 19661
law 19664
subst 19663 59 64 19261 19665
= 1 19662
spec 84 17 19266
subst 19667 19661 19650 19668 19665
subst 19658 19661 19659 19666 19669
subst 19658 19659 19517 19660 19670
refl 19655
law 19672
subst 19657 19650 19517 19671 19673
+ 1 19652
= 19653 19675
refl 19651
law 19677
subst 19676 17321 5 13445 19678
subst 19654 19655 19648 19674 19679
spec 17352 5349 17353
subst 19647 19651 19648 19680 19681
subst 19647 19648 19518 19649 19682
= 19166 70
refl 1316
law 19685
subst 19684 1315 19182 19393 19686
subst 19644 19645 19518 19683 19687
refl 1317
law 19689
subst 19643 1316 19518 19688 19690
subst 19608 19609 19519 19642 19691
refl 1318
law 19693
subst 19607 1317 19519 19692 19694
subst 19516 19520 19175 19606 19695
refl 1319
law 19697
subst 19515 1318 19175 19696 19698
subst 19170 19497 19434 19514 19699
subst 19170 19434 19176 19496 19700
subst 19170 19176 1321 19433 19701
gen 19702
gen 19703
gen 19704
mp 1325 19164 19705
intro 19706
* 14750 5
* 15397 1
s 19709
= 19708 19710
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
= 58 338
imp 19718 89
all 19719
spec 16131 208 2904
spec 1137 1 2904
mp 1137 19721 19722
= 128 142
imp 19724 89
all 19725
imp 19726 89
spec 9477 127 9490
+ 208 5
= 19729 17
spec 1330 5 2904
+ 6 17
= 19732 1
+ 51 13
+ 183 5
= 1 19735
= 19735 1
+ 6554 5
= 19738 1
+ 51 18
= 19740 384
refl 7733
law 19742
subst 19741 8 13 11955 19743
+ 6554 1
+ 51 25
= 19745 19746
spec 7735 5 7736
spec 19747 1 19748
subst 19739 7733 19734 19744 19749
= 19735 13
= 183 1
+ 5 51
spec 9998 51 9999
= 1 6566
= 6566 1
s 6232
= 6574 208
refl 19757
law 19759
subst 19758 6232 5 6234 19760
addS 5 0
law 19762
subst 19756 19757 6 19761 19763
refl 19753
law 19765
subst 19755 19753 6 19764 19766
subst 19752 19753 7731 19754 19767
refl 7
law 19769
subst 19751 6 7731 19768 19770
subst 19737 7732 19734 19750 19771
subst 19736 7 19734 19772 19770
+ 384 5
spec 7735 1 7736
spec 7734 5 19775
= 19732 42
= 6 1
spec 15 1 2904
spec 14 51 19779
= 1 19753
= 19753 1
s 14372
= 19757 208
add0 1
law 19785
refl 19783
law 19787
subst 19784 14372 1 19786 19788
addS 1 0
law 19790
subst 19782 19783 208 19789 19791
refl 8119
law 19793
subst 19781 8119 208 19792 19794
subst 19778 8119 384 19780 19795
refl 19729
law 19797
subst 19777 208 384 19796 19798
subst 19733 19774 19734 19776 19799
subst 19733 19734 7 19773 19800
subst 19733 7 17 2904 19801
mp 19730 19731 19802
intro 19803
mp 1332 19728 19804
mp 19727 19805 2904
mp 1946 19723 19806
* 16273 5
s 19087
= 19808 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
* 14750 1
* 14749 14749
* 14749 19818
s 19819
= 19817 19820
imp 19821 89
all 19822
= 384 14749
imp 19824 89
all 19825
imp 19826 89
spec 1269 1293 2904
= 384 413
imp 19829 89
all 19830
imp 19831 89
imp 388 19832
imp 10341 19833
spec 1211 183 2904
spec 19834 338 19835
mp 10337 19836 16883
mp 5115 19837 2904
mp 19827 19828 19838
* 339 561
s 19840
* 19841 5
s 19072
= 19842 19843
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
* 412 17
* 412 16272
* 19851 19852
+ 19853 5
* 16273 19854
= 19855 19809
imp 19856 89
all 19857
imp 19858 89
* 336 14749
* 3973 19860
+ 19861 1
spec 19848 19862 2904
* 14750 19862
* 15397 19861
s 19865
= 19864 19866
spec 19857 19861 2904
= 19855 1
* 14750 19861
+ 19870 19817
* 16273 19853
+ 19872 19808
= 19873 1
+ 19870 19820
* 16272 16272
* 16272 19876
s 19877
+ 19872 19878
= 19879 1
* 1402 19861
s 19881
+ 19870 19882
* 15310 19853
s 19884
+ 19872 19885
= 19886 1
+ 14750 1402
* 19888 19861
s 19889
+ 16273 15310
* 19891 19853
s 19892
* 1 19853
s 19894
= 19893 19895
= 1 15426
= 15426 1
+ 336 183
* 19899 311
s 19900
+ 412 336
* 19902 291
s 19903
= 19904 1
+ 14749 1402
s 19906
= 1 19891
+ 16273 1
+ 16272 1
s 19910
= 19909 19911
spec 11 14749 2904
spec 19912 1402 19913
refl 19888
law 19915
subst 19908 19888 19907 19914 19916
= 19904 208
* 19902 1
+ 993 1009
= 19919 19920
+ 339 5
* 19922 1
* 339 1
+ 19924 59
= 19923 19925
all 19926
spec 80 336 2904
spec 19927 183 19928
spec 19921 311 19929
refl 19901
law 19931
subst 19918 19900 19906 19930 19932
subst 19905 19907 19888 19917 19933
s 5306
= 15426 19935
+ 336 17
s 19937
= 1 19902
addS 336 17
law 19940
refl 19899
law 19942
subst 19939 19899 19938 19941 19943
= 339 208
+ 412 127
= 1 19946
refl 19937
law 19948
subst 19947 19937 142 2904 19949
refl 412
law 19951
subst 19945 142 19937 19950 19952
subst 17491 19938 19899 19944 19953
refl 15397
law 19955
subst 19936 412 19899 19954 19956
subst 19898 19901 19888 19934 19957
subst 19897 15397 19888 19958 19956
refl 19890
law 19960
subst 19896 19888 15397 19959 19961
+ 19870 19881
s 19963
+ 19872 19884
s 19965
= 19966 208
= 1 19892
* 19891 1
* 16273 1
* 15310 1
+ 19970 19971
= 19969 19972
+ 19841 5
* 19974 1
* 19841 1
+ 19976 59
= 19975 19977
all 19978
spec 80 14750 2904
spec 19979 1402 19980
spec 19973 19861 19981
refl 19889
law 19983
subst 19968 19889 19963 19982 19984
refl 19964
law 19986
subst 19967 19963 19889 19985 19987
addS 19870 19881
law 19989
subst 19887 19964 19890 19988 19990
subst 19887 19890 19866 19962 19991
+ 19872 208
= 19879 19993
= 1 19884
= 19884 1
* 183 3973
* 311 19860
* 19997 19998
* 291 19852
* 1 20000
= 20001 19877
* 336 19851
= 1 20003
= 20003 1
* 336 10419
* 336 17
* 412 20007
= 20008 993
refl 20006
law 20010
subst 20009 10419 311 2904 20011
+ 19521 6070
+ 8647 20013
+ 5 20014
= 1 20008
= 20008 1
+ 5 8647
* 12982 20018
* 13688 17908
= 20020 1
+ 20018 20013
+ 17908 1
+ 17 19233
= 20023 20024
spec 17229 8647 17230
spec 20025 20013 20026
* 51 20018
* 127 20018
+ 20028 20029
* 51 17908
* 142 17908
+ 20031 20032
= 20033 1
+ 20018 20029
+ 17908 20032
= 20036 20023
= 20032 1
+ 6070 19521
+ 1 2114
= 19205 20040
spec 15 6070 2904
spec 20041 19521 20042
* 127 8647
+ 163 20044
* 142 2119
+ 161 20046
= 20047 1
+ 6070 20044
+ 2114 20046
= 20050 19205
= 20046 1
* 5 367
* 17 1978
= 20054 70
refl 20053
law 20056
subst 20055 367 2119 9230 20057
* 6070 17
spec 7114 17 7115
* 163 17
* 161 127
= 20062 1197
refl 20061
law 20064
subst 20063 163 6070 7121 20065
= 1 20062
spec 7127 17 7128
subst 20067 20061 20044 20068 20065
subst 20052 20061 20059 20066 20069
subst 20052 20059 20053 20060 20070
subst 20052 20053 19521 20058 20071
refl 20049
law 20073
subst 20051 20044 19521 20072 20074
+ 1 20046
= 20047 20076
refl 20045
law 20078
subst 20077 163 6070 7121 20079
subst 20048 20049 20039 20075 20080
* 142 25
+ 161 1884
= 20082 20083
* 338 8
+ 440 442
= 20085 20086
all 20087
spec 74 127 2904
spec 20088 5 20089
spec 20084 8647 20090
subst 20038 20045 20039 20081 20091
subst 20038 20039 20013 20043 20092
refl 20035
law 20094
subst 20037 20029 20013 20093 20095
+ 1 20032
= 20033 20097
= 20031 1
* 51 8647
+ 276 20100
+ 14653 18651
= 20102 1
+ 5 20100
+ 17 18651
= 20105 25
spec 56 8647 2904
refl 20104
law 20108
subst 20106 20100 8647 20107 20109
+ 1 18651
= 20102 20111
refl 20101
law 20113
subst 20112 276 5 18665 20114
subst 20103 20104 20018 20110 20115
spec 18672 8647 18678
subst 20099 20101 20018 20116 20117
refl 20030
law 20119
subst 20098 20028 20018 20118 20120
subst 20034 20035 20022 20096 20121
spec 18771 20018 18772
subst 20021 20030 20022 20122 20123
subst 20021 20022 20015 20027 20124
* 12982 10419
* 13688 20007
= 20127 18769
= 20007 1
* 6554 5
* 12982 17
= 20131 1
+ 276 69
+ 14653 367
= 20134 1
+ 5 69
+ 17 367
= 20137 25
refl 20136
law 20139
subst 20138 69 8647 8648 20140
= 20134 19546
refl 20133
law 20143
subst 20142 276 5 18665 20144
subst 20135 20136 20018 20141 20145
= 18751 18754
spec 17484 17 17485
spec 20147 5 20148
subst 20132 20133 20018 20146 20149
= 20007 5349
refl 10419
law 20152
subst 20151 183 6554 6589 20153
subst 20129 20130 20018 20150 20154
refl 20126
law 20156
subst 20128 10419 20018 20155 20157
* 1 20007
= 20008 20159
subst 20160 336 12982 18255 20011
subst 20017 20126 20019 20158 20161
subst 20017 20019 20015 20125 20162
subst 20016 20006 20015 20163 20011
+ 5 6070
* 6554 20165
+ 17 2114
* 12982 20167
= 20168 1
+ 8647 19521
+ 20165 20170
+ 2119 19616
+ 20167 20172
= 20173 1
+ 6070 20170
+ 5 20175
+ 2114 20172
+ 17 20177
= 20178 25
= 20177 1
+ 8647 20039
+ 2114 19616
+ 2119 20182
= 20183 19233
refl 20181
law 20185
subst 20184 20039 20013 20043 20186
+ 2114 19233
+ 2119 19205
= 20188 20189
+ 1551 8
+ 1551 1
+ 5 20192
= 20191 20193
all 20194
spec 34 6070 2904
spec 20195 8647 20196
spec 20190 19521 20197
subst 20180 20181 20014 20187 20198
refl 20176
law 20200
subst 20179 20175 20014 20199 20201
+ 20167 1
+ 17 19205
= 20203 20204
spec 17229 6070 17230
spec 20205 20170 20206
subst 20174 20176 20015 20202 20207
* 51 20165
* 17 20165
+ 20209 20210
* 51 20167
* 127 20167
+ 20212 20213
= 20214 1
+ 20165 20210
+ 20167 20213
= 20217 20203
= 20213 1
+ 69 19652
* 127 2114
+ 367 20221
= 20222 1
+ 8647 19652
+ 2119 20221
= 20225 19233
= 20221 1
* 8647 127
spec 11267 127 11268
* 367 142
= 20230 6186
refl 19662
law 20232
subst 20231 69 8647 8648 20233
= 1 20230
spec 11277 127 11278
subst 20235 19662 19652 20236 20233
subst 20227 19662 20228 20234 20237
subst 20227 20228 19521 20229 20238
refl 20224
law 20240
subst 20226 19652 19521 20239 20241
+ 1 20221
= 20222 20243
refl 20220
law 20245
subst 20244 69 8647 8648 20246
subst 20223 20224 20170 20242 20247
* 127 25
+ 367 271
= 20249 20250
spec 7659 5 7660
spec 20251 6070 20252
subst 20219 20220 20170 20248 20253
refl 20216
law 20255
subst 20218 20210 20170 20254 20256
+ 1 20213
= 20214 20258
= 20212 1
+ 276 19326
* 51 2114
+ 14653 20262
= 20263 1
+ 5 19326
+ 17 20262
= 20266 25
spec 56 6070 2904
refl 20265
law 20269
subst 20267 19326 6070 20268 20270
+ 1 20262
= 20263 20272
refl 20261
law 20274
subst 20273 276 5 18665 20275
subst 20264 20265 20165 20271 20276
spec 18672 6070 18678
subst 20260 20261 20165 20277 20278
refl 20211
law 20280
subst 20259 20209 20165 20279 20281
subst 20215 20216 20171 20257 20282
spec 20147 20165 20148
subst 20169 20211 20171 20283 20284
subst 20169 20171 20015 20208 20285
* 6554 3973
* 12982 19851
= 20288 18751
= 19851 1
* 12982 5
* 13688 17
= 20292 1
+ 276 163
+ 14653 161
= 20295 1
+ 5 163
+ 17 161
= 20298 25
refl 20297
law 20300
subst 20299 163 6070 7121 20301
+ 1 161
= 20295 20303
refl 20294
law 20305
subst 20304 276 5 18665 20306
subst 20296 20297 20165 20302 20307
spec 18771 5 18772
subst 20293 20294 20165 20308 20309
= 19851 5349
refl 3973
law 20312
subst 20311 336 12982 18255 20313
subst 20290 20291 20165 20310 20314
refl 20287
law 20316
subst 20289 3973 20165 20315 20317
* 1 19851
= 20003 20319
refl 19997
law 20321
subst 20320 183 6554 6589 20322
subst 20005 20287 20166 20318 20323
subst 20005 20166 20015 20286 20324
subst 20005 20015 20006 20164 20325
subst 20005 20006 14749 20012 20326
subst 20004 19997 14749 20327 20322
* 16272 1
= 20329 19877
= 1 20000
= 20000 1
* 311 336
* 20333 14749
* 291 412
* 20335 16272
* 1 16272
= 20336 20337
spec 5307 336 5308
refl 20334
law 20340
subst 20338 20333 14749 20339 20341
= 1 20336
* 20335 1
* 291 993
= 20344 20345
spec 5320 336 5321
spec 20346 14749 20347
subst 20343 20334 19998 20348 20341
subst 20332 20334 19818 20342 20349
refl 19998
law 20351
subst 20331 19998 19818 20350 20352
refl 19819
law 20354
subst 20330 19818 19998 20353 20355
subst 20002 14749 19997 20328 20356
* 19851 1
* 15310 20358
* 20003 490
= 20359 20360
* 15356 59
* 413 564
= 20362 20363
all 20364
* 339 17
* 20366 59
* 340 70
= 20367 20368
all 20369
all 20370
spec 1276 183 2904
spec 20371 311 20372
spec 20365 3973 20373
spec 20361 19860 20374
subst 19996 19999 19819 20357 20375
refl 19881
law 20377
subst 19995 19881 19819 20376 20378
refl 19875
law 20380
subst 19994 19819 19881 20379 20381
subst 19880 19883 19866 19992 20382
+ 19872 1
= 19873 20384
refl 19871
law 20386
subst 20385 19817 19820 2904 20387
subst 19874 19875 19866 20383 20388
+ 19853 1
* 16273 20390
+ 19872 19970
= 20391 20392
* 19841 8
+ 19842 19976
= 20394 20395
all 20396
spec 74 14750 2904
spec 20397 19861 20398
spec 20393 1 20399
subst 19869 19871 19866 20389 20400
mp 19867 19868 20401
intro 20402
mp 19859 19863 20403
intro 20404
mp 19850 2904 20405
intro 20406
gen 20407
mp 19823 19839 20408
intro 20409
dne 20410
mp 19816 2904 20411
intro 20412
gen 20413
mp 19720 19807 20414
intro 20415
dne 20416
mp 19717 2904 20417
intro 20418
gen 20419
mp 982 2904 20420
intro 20421
dne 20422
intro 20423
intro 20424
intro 20425
intro 20426
gen 20427
gen 20428
gen 20429
gen 20430
mp 1314 19707 20431
intro 20432
* 1978 69
= 20434 1
* 127 83
* 127 69
* 142 20437
= 20438 1
* 127 18196
* 161 163
= 1 20441
spec 7127 70 7128
refl 1272
law 20444
subst 20442 1272 20440 20443 20445
= 20438 1884
= 20437 1
* 17 163
= 1 20449
= 20449 1
= 20449 70
refl 18196
law 20453
subst 20452 70 5349 7634 20454
subst 20451 19650 19517 19671 20455
subst 20450 18196 19517 20456 20454
* 17 64
= 20044 1
* 1 69
= 20053 59
refl 20460
law 20462
subst 20461 69 8647 8648 20463
* 5349 5
spec 7626 5 7627
* 70 5
= 20061 5349
refl 20467
law 20469
subst 20468 70 5349 7634 20470
= 1 20061
spec 5388 5 7639
subst 20472 20467 20458 20473 20470
subst 20459 20467 20465 20471 20474
subst 20459 20465 20460 20466 20475
subst 20459 20460 19517 20464 20476
= 20437 271
refl 83
law 20479
subst 20478 59 64 19261 20480
subst 20448 20458 19517 20477 20481
subst 20448 19517 18196 20457 20482
refl 20436
law 20484
subst 20447 83 18196 20483 20485
subst 20439 20440 1272 20446 20486
spec 18587 59 18588
subst 20435 20436 1272 20487 20488
gen 20489
gen 20490
gen 20491
gen 20492
mp 1277 20433 20493
intro 20494
* 17 19171
s 20496
= 10422 20497
imp 20498 89
all 20499
imp 20500 89
s 59
* 6 20502
= 20503 1264
spec 20499 20502 2904
s 64
* 208 20506
* 1 1
* 1 20508
s 20509
= 20507 20510
* 6 5
s 20512
* 14989 20513
= 20514 1
+ 20508 20509
+ 20508 20516
+ 20508 20517
+ 1 20518
+ 1 20519
+ 1 20520
+ 51 20521
+ 51 20522
* 208 208
* 208 20524
s 20525
* 6 6
* 6 20527
s 20528
= 1 20529
= 20529 1
+ 20522 51
+ 1262 1263
+ 1262 20533
+ 1262 20534
+ 5 20535
+ 5 20536
+ 5 20537
+ 51 20538
+ 20539 51
= 20540 1
+ 20521 51
+ 51 20542
+ 20538 51
+ 51 20544
= 20545 384
= 20544 1
+ 51 20520
+ 1 20548
spec 18707 20520 18709
+ 20520 51
+ 1 20551
+ 20537 51
+ 5 20553
= 20554 8
= 20553 1
+ 51 20519
+ 1 20557
spec 18707 20519 18709
+ 20519 51
+ 1 20560
+ 20536 51
+ 5 20562
= 20563 8
= 20562 1
+ 51 20518
+ 1 20566
spec 18707 20518 18709
+ 20518 51
+ 1 20569
+ 20535 51
+ 5 20571
= 20572 8
= 20571 1
+ 51 20517
+ 20508 20575
+ 1262 384
+ 1262 1
+ 51 20578
= 20577 20579
+ 19171 8
+ 19171 1
+ 5 20582
= 20581 20583
all 20584
spec 34 20508 2904
spec 20585 51 20586
spec 20580 20517 20587
+ 20517 51
+ 20508 20589
+ 20534 51
+ 1262 20591
= 20592 20578
= 20591 1
+ 51 20516
+ 20508 20595
spec 20580 20516 20587
+ 20516 51
+ 20508 20598
+ 20533 51
+ 1262 20600
= 20601 20578
= 20600 1
+ 51 20509
+ 20508 20604
spec 20580 20509 20587
+ 20509 51
+ 20508 20607
+ 1263 51
+ 1262 20609
= 20610 20578
+ 1263 1
+ 1 1263
= 20612 20613
spec 15 20509 2904
spec 20614 51 20615
refl 20608
law 20617
subst 20611 20607 20604 20616 20618
+ 20533 1
+ 1262 20612
= 20620 20621
+ 19171 5
+ 20623 1
= 20624 20581
all 20625
spec 23 20508 2904
spec 20626 20509 20627
spec 20622 51 20628
subst 20603 20608 20605 20619 20629
subst 20603 20605 20595 20606 20630
refl 20599
law 20632
subst 20602 20598 20595 20631 20633
+ 20534 1
+ 1262 20620
= 20635 20636
spec 20626 20516 20627
spec 20637 51 20638
subst 20594 20599 20596 20634 20639
subst 20594 20596 20575 20597 20640
refl 20590
law 20642
subst 20593 20589 20575 20641 20643
+ 20535 1
+ 1262 20635
= 20645 20646
spec 20626 20517 20627
spec 20647 51 20648
subst 20574 20590 20576 20644 20649
subst 20574 20576 20566 20588 20650
refl 20570
law 20652
subst 20573 20569 20566 20651 20653
+ 20536 1
+ 5 20645
= 20655 20656
spec 22 20518 17271
spec 20657 51 20658
subst 20565 20570 20567 20654 20659
subst 20565 20567 20557 20568 20660
refl 20561
law 20662
subst 20564 20560 20557 20661 20663
+ 20537 1
+ 5 20655
= 20665 20666
spec 22 20519 17271
spec 20667 51 20668
subst 20556 20561 20558 20664 20669
subst 20556 20558 20548 20559 20670
refl 20552
law 20672
subst 20555 20551 20548 20671 20673
+ 20538 1
+ 5 20665
= 20675 20676
spec 22 20520 17271
spec 20677 51 20678
subst 20547 20552 20549 20674 20679
subst 20547 20549 20522 20550 20680
refl 20543
law 20682
subst 20546 20542 20522 20681 20683
+ 20539 1
+ 51 20675
= 20685 20686
spec 7735 20521 7736
spec 20687 51 20688
subst 20541 20543 20523 20684 20689
s 20522
= 1 20540
+ 20522 0
s 20693
+ 20539 0
s 20695
= 20696 208
add0 20522
law 20698
refl 20694
law 20700
subst 20697 20693 20522 20699 20701
addS 20522 0
law 20703
subst 20541 20694 20691 20702 20704
refl 20532
law 20706
subst 20692 20532 20691 20705 20707
= 20529 208
= 20528 1
+ 1 20508
+ 1 20711
+ 51 20712
* 384 20713
+ 5 1262
+ 5 20715
+ 51 20716
* 7731 20717
= 20718 1
+ 1 20517
+ 20713 20720
+ 5 20534
+ 20717 20722
= 20723 1
+ 20712 20720
+ 51 20725
+ 20716 20722
+ 51 20727
= 20728 384
= 20727 1
+ 20711 20720
+ 1 20731
+ 20715 20722
+ 5 20733
= 20734 8
= 20733 1
+ 20508 20720
+ 1 20737
+ 1262 20722
+ 5 20739
= 20740 8
+ 1262 8
+ 5 20578
= 20742 20743
spec 20585 1 20586
spec 20744 20517 20745
refl 20738
law 20747
subst 20741 20737 20519 20746 20748
+ 20715 1
= 20750 20743
spec 22 20508 17271
spec 20751 20720 20752
subst 20736 20738 20520 20749 20753
refl 20732
law 20755
subst 20735 20731 20520 20754 20756
+ 20716 1
+ 5 20750
= 20758 20759
spec 22 20711 17271
spec 20760 20720 20761
subst 20730 20732 20521 20757 20762
refl 20726
law 20764
subst 20729 20725 20521 20763 20765
+ 20717 1
+ 51 20758
= 20767 20768
spec 7735 20712 7736
spec 20769 20720 20770
subst 20724 20726 20522 20766 20771
* 51 20713
* 1 20713
+ 20773 20774
* 51 20717
* 5 20717
+ 20776 20777
= 20778 1
+ 20713 20774
+ 20717 20777
= 20781 20767
= 20777 1
* 1 20712
+ 52 20784
* 5 20716
+ 17321 20786
= 20787 1
+ 1 20784
+ 5 20786
= 20790 8
= 20786 1
* 1 20711
+ 20508 20793
* 5 20715
+ 1262 20795
= 20796 20578
* 5 8
+ 1262 59
= 20798 20799
spec 73 1 17373
spec 20800 20508 20801
refl 20794
law 20803
subst 20797 20793 20516 20802 20804
spec 20800 20711 20801
subst 20792 20794 20517 20805 20806
refl 20789
law 20808
subst 20791 20784 20517 20807 20809
+ 1 20786
= 20787 20811
refl 20785
law 20813
subst 20812 52 1 17381 20814
subst 20788 20789 20720 20810 20815
spec 17388 20712 17389
subst 20783 20785 20720 20816 20817
refl 20780
law 20819
subst 20782 20774 20720 20818 20820
+ 1 20777
= 20778 20822
= 20776 1
* 51 20712
+ 14284 20825
* 51 20716
+ 14284 20827
= 20828 1
+ 51 20825
+ 51 20827
= 20831 384
= 20827 1
* 51 20711
+ 55 20834
* 51 20715
+ 276 20836
= 20837 1
+ 1 20834
+ 5 20836
= 20840 8
= 20836 1
* 51 20508
+ 55 20843
* 51 1262
+ 276 20845
= 20846 1
+ 1 20843
+ 5 20845
= 20849 8
spec 56 20508 2904
refl 20848
law 20852
subst 20850 20843 20508 20851 20853
+ 1 20845
= 20846 20855
refl 20844
law 20857
subst 20856 55 1 14117 20858
subst 20847 20848 20711 20854 20859
spec 18676 1 18677
spec 18675 20508 20861
subst 20842 20844 20711 20860 20862
refl 20839
law 20864
subst 20841 20834 20711 20863 20865
+ 1 20836
= 20837 20867
refl 20835
law 20869
subst 20868 55 1 14117 20870
subst 20838 20839 20712 20866 20871
spec 18675 20711 20861
subst 20833 20835 20712 20872 20873
refl 20830
law 20875
subst 20832 20825 20712 20874 20876
+ 1 20827
= 20828 20878
refl 20826
law 20880
subst 20879 14284 51 14363 20881
subst 20829 20830 20713 20877 20882
spec 19344 20712 19345
subst 20824 20826 20713 20883 20884
refl 20775
law 20886
subst 20823 20773 20713 20885 20887
subst 20779 20780 20721 20821 20888
spec 17484 1 17485
spec 17483 20713 20890
subst 20719 20775 20721 20889 20891
subst 20719 20721 20522 20772 20892
* 384 20524
* 7731 20527
= 20895 17481
= 20527 1
* 384 384
* 7731 7731
= 20899 1
+ 384 20711
spec 7734 20711 19775
* 1 384
+ 19342 20903
* 51 7731
* 5 7731
+ 20905 20906
= 20907 1
+ 384 20903
+ 7731 20906
= 20910 7732
= 20906 1
+ 52 20508
+ 17321 1262
+ 1 1262
= 20914 20915
refl 20913
law 20917
subst 20916 52 1 17381 20918
spec 17388 1 17389
subst 20912 20913 20711 20919 20920
refl 20909
law 20922
subst 20911 20903 20711 20921 20923
+ 1 20906
= 20907 20925
= 20905 1
+ 14284 276
= 20928 1
+ 51 55
+ 51 276
= 20931 384
refl 20930
law 20933
subst 20932 55 1 14117 20934
+ 1 276
= 20928 20936
refl 19343
law 20938
subst 20937 14284 51 14363 20939
subst 20929 20930 384 20935 20940
spec 19344 1 19345
subst 20927 19343 384 20941 20942
refl 20904
law 20944
subst 20926 19342 384 20943 20945
subst 20908 20909 20901 20924 20946
spec 17483 384 20890
subst 20900 20904 20901 20947 20948
subst 20900 20901 20713 20902 20949
* 384 208
* 7731 6
= 20952 17481
refl 20951
law 20954
subst 20953 208 384 19796 20955
* 1 6
= 20527 20957
refl 20524
law 20959
subst 20958 208 384 19796 20960
subst 20897 20951 20898 20956 20961
subst 20897 20898 20713 20950 20962
refl 20894
law 20964
subst 20896 20524 20713 20963 20965
* 1 20527
= 20528 20967
refl 20525
law 20969
subst 20968 208 384 19796 20970
subst 20710 20894 20714 20966 20971
subst 20710 20714 20522 20893 20972
refl 20526
law 20974
subst 20709 20525 20522 20973 20975
subst 20531 20691 20532 20708 20976
subst 20531 20532 20523 20690 20977
subst 20530 20526 20523 20978 20975
+ 51 384
+ 51 20711
* 20980 20981
+ 51 7731
+ 51 20715
* 20983 20984
= 20985 1
+ 1 20720
+ 51 20987
+ 20981 20988
+ 5 20722
+ 51 20990
+ 20984 20991
= 20992 1
+ 20711 20988
+ 51 20994
+ 20715 20991
+ 51 20996
= 20997 384
= 20996 1
+ 20508 20988
+ 1 21000
+ 1262 20991
+ 5 21002
= 21003 8
= 21002 1
+ 20508 20987
+ 51 21006
+ 1262 20990
+ 51 21008
= 21009 384
= 21008 1
spec 20744 20720 20745
subst 21011 20738 20520 20749 21012
refl 21007
law 21014
subst 21010 21006 20520 21013 21015
spec 20580 20987 20587
subst 21005 21007 20548 21016 21017
refl 21001
law 21019
subst 21004 21000 20548 21018 21020
spec 20751 20988 20752
subst 20999 21001 20549 21021 21022
subst 20999 20549 20522 20550 21023
refl 20995
law 21025
subst 20998 20994 20522 21024 21026
+ 20984 1
+ 51 20750
= 21028 21029
spec 7735 20711 7736
spec 21030 20988 21031
subst 20993 20995 20523 21027 21032
* 51 20981
* 384 20981
+ 21034 21035
* 51 20984
* 7731 20984
+ 21037 21038
= 21039 1
+ 20981 21035
+ 20984 21038
= 21042 21028
= 21038 1
+ 1 20516
+ 20981 21045
+ 5 20533
+ 20984 21047
= 21048 1
+ 20711 21045
+ 51 21050
+ 20715 21047
+ 51 21052
= 21053 384
= 21052 1
+ 20508 21045
+ 1 21056
+ 1262 21047
+ 5 21058
= 21059 8
spec 20744 20516 20745
refl 21057
law 21062
subst 21060 21056 20720 21061 21063
spec 20751 21045 20752
subst 21055 21057 20987 21064 21065
refl 21051
law 21067
subst 21054 21050 20987 21066 21068
spec 21030 21045 21031
subst 21049 21051 20988 21069 21070
* 1 20981
+ 21034 21072
* 5 20984
+ 21037 21074
= 21075 1
+ 20981 21072
+ 20984 21074
= 21078 21028
= 21074 1
+ 52 20793
+ 17321 20795
= 21082 1
+ 1 20793
+ 5 20795
= 21085 8
refl 21084
law 21087
subst 21086 20793 20516 20802 21088
+ 1 20795
= 21082 21090
refl 21081
law 21092
subst 21091 52 1 17381 21093
subst 21083 21084 21045 21089 21094
spec 17388 20711 17389
subst 21080 21081 21045 21095 21096
refl 21077
law 21098
subst 21079 21072 21045 21097 21099
+ 1 21074
= 21075 21101
= 21037 1
+ 14284 20834
+ 14284 20836
= 21105 1
+ 51 20834
+ 51 20836
= 21108 384
refl 21107
law 21110
subst 21109 20834 20711 20863 21111
= 21105 20867
refl 21104
law 21114
subst 21113 14284 51 14363 21115
subst 21106 21107 20981 21112 21116
spec 19344 20711 19345
subst 21103 21104 20981 21117 21118
refl 21073
law 21120
subst 21102 21034 20981 21119 21121
subst 21076 21077 21046 21100 21122
spec 17483 20981 20890
subst 21044 21073 21046 21123 21124
subst 21044 21046 20988 21071 21125
refl 21041
law 21127
subst 21043 21035 20988 21126 21128
+ 1 21038
= 21039 21130
refl 21036
law 21132
subst 21131 21034 20981 21119 21133
subst 21040 21041 20989 21129 21134
* 20983 1
+ 55 17481
= 21136 21137
spec 17484 384 17485
spec 21138 20981 21139
subst 20986 21036 20989 21135 21140
subst 20986 20989 20523 21033 21141
* 208 1
s 21143
* 20980 21144
* 20983 20513
= 21146 21136
= 20513 1
+ 20711 51
+ 20715 51
= 21150 1
+ 51 20508
+ 1 21152
spec 18707 20508 18709
+ 20508 51
+ 1 21155
+ 1262 51
+ 5 21157
= 21158 8
= 20578 20915
spec 15 20508 2904
spec 21160 51 21161
refl 21156
law 21163
subst 21159 21155 21152 21162 21164
spec 20751 51 20752
subst 21151 21156 21153 21165 21166
subst 21151 21153 20981 21154 21167
s 20711
= 1 21150
+ 20711 0
s 21171
+ 20715 0
s 21173
= 21174 208
add0 20711
law 21176
refl 21172
law 21178
subst 21175 21171 20711 21177 21179
addS 20711 0
law 21181
subst 21151 21172 21169 21180 21182
refl 21149
law 21184
subst 21170 21149 21169 21183 21185
= 20513 208
= 20512 1
* 384 1
* 7731 5
= 21190 1
+ 55 20508
+ 276 1262
= 21193 20915
refl 21192
law 21195
subst 21194 55 1 14117 21196
spec 17483 1 20890
subst 21191 21192 20711 21197 21198
= 20512 64
refl 21143
law 21201
subst 21200 208 384 19796 21202
subst 21188 21189 20711 21199 21203
refl 21144
law 21205
subst 21187 21143 20711 21204 21206
subst 21148 21169 21149 21186 21207
subst 21148 21149 20981 21168 21208
refl 21145
law 21210
subst 21147 21144 20981 21209 21211
* 1 20513
= 20514 21213
s 208
= 14989 1
+ 384 51
+ 7731 51
= 21218 1
+ 51 8119
+ 51 19753
= 21221 384
refl 21220
law 21223
subst 21222 8119 384 19780 21224
spec 7734 51 19775
subst 21219 21220 20980 21225 21226
s 384
= 1 21218
+ 384 0
s 21230
+ 7731 0
s 21232
= 21233 208
add0 384
law 21235
refl 21231
law 21237
subst 21234 21230 384 21236 21238
addS 384 0
law 21240
subst 21219 21231 21228 21239 21241
refl 21217
law 21243
subst 21229 21217 21228 21242 21244
= 14989 208
refl 21215
law 21247
subst 21246 208 384 19796 21248
subst 21216 21228 21217 21245 21249
subst 21216 21217 20980 21227 21250
* 21215 21144
refl 21252
law 21253
subst 21214 21215 20980 21251 21254
subst 20515 21145 20982 21212 21255
subst 20515 20982 20523 21142 21256
subst 20515 20523 20526 20979 21257
subst 20511 208 5 12472 21258
mp 20504 20505 21259
intro 21260
mp 20501 2904 21261
intro 21262
gen 21263
mp 211 12465 21264
intro 21265
dne 21266
intro 21267
gen 21268
mp 1270 20495 21269
intro 21270
spec 213 1 2904
mp 207 21272 10688
intro 21273
gen 21274
mp 1261 21271 21275
intro 21276
= 8 336
imp 21278 89
all 21279
imp 21280 89
imp 21281 613
imp 388 21282
all 21283
imp 21284 1249
imp 21285 89
imp 21286 89
imp 388 21287
imp 21288 89
imp 21289 89
all 21290
imp 21291 89
imp 1257 21292
all 21293
imp 1738 613
imp 388 21295
all 21296
imp 21297 215
imp 21298 89
imp 21299 89
imp 388 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
ind 1257
= 59 183
imp 21307 89
all 21308
imp 21309 89
imp 1738 21310
imp 388 21311
all 21312
imp 117 89
imp 21313 21314
imp 21315 89
imp 21316 89
imp 1137 21317
imp 21318 89
spec 21303 208 2904
mp 1137 2904 19722
= 384 0
imp 21322 89
all 21323
imp 21324 89
spec 196 0 2904
spec 3063 1 3064
spec 3062 0 21327
mp 388 21328 2904
mp 1738 21329 2904
mp 21325 21326 21330
intro 21331
dne 21332
intro 21333
intro 21334
gen 21335
mp 21313 2904 21336
mp 117 21337 16641
intro 21338
mp 21316 21321 21339
intro 21340
mp 21319 21320 21341
intro 21342
mp 21305 21306 21343
= 8 412
imp 21345 89
all 21346
imp 21347 89
imp 21348 613
imp 388 21349
all 21350
imp 1449 89
imp 21351 21352
imp 21353 89
imp 21354 89
imp 388 21355
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
* 5 183
= 384 21361
imp 21362 89
all 21363
imp 21364 89
* 17 336
= 59 21366
imp 21367 89
all 21368
imp 21369 89
imp 21281 21370
imp 388 21371
all 21372
= 128 21361
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 21373 21378
imp 21379 89
imp 21380 89
imp 21365 21381
imp 21382 89
spec 21358 20957 2904
spec 1211 1 2904
spec 1210 6 21385
mp 388 21386 2904
spec 1137 5 2904
mp 10708 21387 21388
mp 21365 2904 21389
= 1 183
imp 21391 89
spec 8665 183 8667
imp 806 609
imp 388 21394
spec 21395 1 2904
mp 388 21396 2904
spec 1232 17 9470
spec 224 183 19052
mp 21281 21399 2904
mp 21392 21400 2904
mp 1021 21398 21401
mp 1245 21397 21402
mp 613 21393 21403
mp 21370 2904 21404
intro 21405
= 64 21361
spec 21368 5 2904
= 5349 21366
subst 785 1 183 2904 10685
* 1 336
= 1009 21411
spec 66 183 2904
spec 21412 5 21413
subst 21409 183 1 21410 21414
mp 21407 21408 21415
intro 21416
mp 21370 2904 21417
intro 21418
mp 21392 21406 21419
intro 21420
dne 21421
intro 21422
intro 21423
gen 21424
mp 21373 2904 21425
= 8 21361
imp 21427 89
all 21428
imp 21429 89
spec 14065 1 14066
spec 16803 20957 21431
mp 136 21432 2904
spec 1240 1 2904
spec 1239 6 21434
mp 10708 21435 21388
mp 21430 21433 21436
mp 21377 21426 21437
intro 21438
mp 21380 21390 21439
intro 21440
mp 21383 21384 21441
intro 21442
intro 21443
mp 136 2904 2904
intro 21445
intro 21446
mp 1250 2904 21447
intro 21448
dne 21449
mp 136 21444 21450
intro 21451
mp 1248 2904 2904
intro 21453
intro 21454
mp 1250 2904 21455
intro 21456
dne 21457
mp 1248 21452 21458
intro 21459
mp 1251 2904 2904
intro 21461
intro 21462
mp 1253 2904 21463
intro 21464
dne 21465
mp 1251 21460 21466
intro 21467
mp 1253 2904 16000
intro 21469
dne 21470
mp 388 21468 21471
intro 21472
mp 1254 21473 2904
mp 21360 2904 21474
intro 21475
gen 21476
mp 1256 2904 21477
intro 21478
dne 21479
intro 21480
gen 21481
mp 21294 21344 21482
gen 21483
mp 1259 21277 21484
intro 21485
+ 6521 1
= 21487 69
imp 21488 89
all 21489
imp 21490 89
= 25 6521
imp 21492 89
all 21493
imp 21494 89
= 128 6524
imp 21496 89
all 21497
imp 21498 89
+ 6524 1
= 21500 5
imp 21501 89
all 21502
imp 21503 89
imp 21504 136
imp 21499 21505
spec 16804 17321 16805
spec 21506 59 21507
= 5 17321
imp 1994 136
spec 125 5 2904
spec 21510 17321 21511
= 1 6521
refl 17321
law 21514
subst 21513 17321 5 13445 21515
mp 21509 21512 21516
mp 21495 21508 21517
= 21500 163
imp 21519 89
all 21520
imp 21521 89
imp 388 21522
imp 9354 21523
= 162 1882
imp 21525 89
all 21526
imp 21527 89
imp 123 21528
imp 16852 21529
all 21530
= 9928 163
imp 21532 89
all 21533
imp 21534 89
imp 123 21535
imp 10389 21536
all 21537
all 21538
spec 172 5 2904
spec 21539 5 21540
spec 21531 51 21541
spec 21524 1 21542
mp 9350 21543 9376
mp 388 21544 2904
mp 21491 21518 21545
intro 21546
gen 21547
gen 21548
mp 1241 21486 21549
intro 21550
+ 6566 1
= 21552 19753
imp 21553 89
all 21554
imp 21555 89
= 5978 18
imp 21557 89
all 21558
imp 21559 89
imp 21560 16801
all 21561
spec 181 5 2904
spec 21562 1 21563
spec 179 51 21564
= 184 19753
imp 21566 89
all 21567
imp 21568 89
= 21552 183
imp 21570 89
all 21571
imp 21572 89
+ 6571 1
= 21574 336
imp 21575 89
all 21576
imp 21577 89
= 21574 5
imp 21579 89
all 21580
imp 21581 89
imp 9485 21582
imp 21578 21583
+ 13695 1
= 21585 17
imp 21586 89
all 21587
imp 21588 89
= 21585 5
imp 21590 89
all 21591
imp 21592 89
imp 123 21593
imp 21589 21594
all 21595
spec 140 19753 2904
spec 21596 6 21597
spec 21584 8119 21598
= 19753 6
imp 19756 21582
spec 125 19753 2904
spec 21601 6 21602
refl 6
law 21604
subst 21391 6 7731 19768 21605
subst 19756 7731 6 21606 19754
mp 21600 21603 21607
mp 21573 21599 21608
= 7 19753
imp 21610 89
all 21611
imp 21612 89
imp 201 9485
imp 10406 21614
spec 14430 208 14431
spec 21615 8119 21616
mp 188 21617 2904
= 208 8119
imp 19778 201
spec 125 208 2904
spec 21620 8119 21621
subst 19781 8119 384 19780 19794
subst 19778 384 8119 21623 19796
mp 21619 21622 21624
mp 21613 21618 21625
mp 21569 21609 21626
mp 21556 21565 21627
intro 21628
gen 21629
gen 21630
mp 1234 21551 21631
intro 21632
= 1884 367
imp 21634 89
all 21635
imp 21636 89
* 127 64
= 21638 69
spec 21635 64 2904
* 142 8647
= 21641 1
* 271 5
* 1882 17
= 21644 5349
refl 21643
law 21646
subst 21645 271 17 2904 21647
= 1 21644
spec 5296 5 6199
subst 21649 21643 21638 21650 21647
subst 21642 21643 69 21648 21651
mp 21639 21640 21652
intro 21653
mp 21637 2904 21654
intro 21655
gen 21656
mp 274 2904 21657
intro 21658
dne 21659
intro 21660
gen 21661
gen 21662
gen 21663
mp 1231 21633 21664
intro 21665
imp 2290 119
imp 6431 21667
all 21668
all 21669
imp 1221 21670
all 21671
imp 12782 119
imp 6463 21673
all 21674
all 21675
ind 1221
spec 6544 1 6545
mp 12782 21678 2904
subst 785 1 51 21679 10685
subst 1994 51 1 21680 6547
intro 21681
intro 21682
gen 21683
gen 21684
mp 21676 21677 21685
= 17 5925
imp 21687 89
imp 3032 21688
imp 21689 89
imp 21690 89
all 21691
imp 13037 6802
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 2733 21697
spec 13536 127 13537
spec 21698 5 21699
mp 2413 21700 2904
= 127 17
= 5288 1
mp 21687 2904 2904
intro 21704
intro 21705
mp 21689 2904 21706
intro 21707
dne 21708
subst 258 17 5925 21709 4656
= 5288 5951
imp 13037 1994
imp 6848 21712
imp 4329 8180
imp 21714 89
imp 21715 89
imp 290 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 119
imp 4356 21725
all 21726
spec 21727 5 2904
spec 21713 1 21728
= 127 1582
imp 21730 89
imp 2698 21731
mp 2698 2904 2904
intro 21733
intro 21734
mp 21732 2904 21735
intro 21736
dne 21737
mp 2698 21729 21738
mp 3032 2904 2904
intro 21740
intro 21741
mp 21689 2904 21742
intro 21743
dne 21744
mp 3032 21739 21745
refl 1582
law 21747
subst 21711 5 1 21746 21748
subst 21703 5925 17 21710 21749
mp 21730 2904 2904
intro 21751
intro 21752
mp 21732 2904 21753
intro 21754
dne 21755
subst 6911 1582 17 21750 21756
mp 21702 2904 21757
intro 21758
gen 21759
mp 21692 21701 21760
intro 21761
dne 21762
mp 37 2904 21763
intro 21764
gen 21765
mp 6781 6813 21766
intro 21767
dne 21768
intro 21769
intro 21770
gen 21771
gen 21772
intro 21773
gen 21774
mp 21672 21686 21775
gen 21776
mp 1223 21666 21777
intro 21778
imp 1196 388
all 21780
imp 1214 21781
all 21782
imp 1130 388
all 21784
ind 1214
spec 107 51 2904
subst 388 51 1 12787 21787
intro 21788
gen 21789
mp 21785 21786 21790
subst 909 5 1197 13281 6549
spec 1210 127 21385
spec 4511 1 2904
mp 802 21794 13289
mp 388 21793 21795
mp 1281 21796 2904
subst 388 1197 5 21792 21797
mp 529 2904 21798
intro 21799
gen 21800
mp 1203 12871 21801
intro 21802
dne 21803
intro 21804
gen 21805
intro 21806
gen 21807
mp 21783 21791 21808
intro 21809
gen 21810
mp 1217 21779 21811
intro 21812
+ 14284 1
= 21814 69
imp 21815 89
all 21816
imp 21817 89
= 384 14284
imp 21819 89
all 21820
imp 21821 89
= 21814 5
imp 21823 89
all 21824
imp 21825 89
imp 21826 388
imp 21822 21827
spec 3063 14284 3064
spec 21828 59 21829
= 51 14284
imp 13946 388
spec 125 51 2904
spec 21832 14284 21833
= 1 14284
refl 14284
law 21836
subst 21835 14284 51 14363 21837
mp 21831 21834 21838
mp 21822 21830 21839
= 21814 163
imp 21841 89
all 21842
imp 21843 89
imp 388 21844
imp 1387 21845
= 16863 1882
imp 21847 89
all 21848
imp 21849 89
imp 123 21850
imp 1281 21851
all 21852
spec 16878 5 16879
spec 21853 51 21854
spec 21846 1 21855
mp 529 21856 2904
mp 388 21857 2904
mp 21818 21840 21858
intro 21859
intro 21860
gen 21861
gen 21862
mp 1212 21813 21863
intro 21864
imp 6781 89
= 127 5925
imp 21867 89
imp 3032 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
s 20366
= 7 21874
imp 21875 89
all 21876
imp 21877 89
* 1 21874
+ 21879 5
= 127 21880
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 21878 21885
imp 21886 89
imp 21887 89
all 21888
imp 14585 89
all 21890
imp 21891 89
all 21892
spec 1160 5 2904
spec 21893 1 21894
spec 1158 127 21895
= 142 5951
imp 21897 89
imp 13037 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
spec 21901 1 2904
= 142 283
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
imp 281 21909
imp 21910 89
= 311 303
imp 21912 89
all 21913
imp 21914 89
imp 21915 89
imp 301 21916
imp 21917 89
= 311 465
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 464 21923
imp 21924 89
imp 21918 21925
imp 878 21926
all 21927
all 21928
= 184 883
imp 21930 89
all 21931
imp 21932 89
+ 888 17
= 142 21934
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21933 21939
imp 21940 89
imp 21941 89
imp 21929 21942
imp 21943 89
imp 21944 89
imp 21911 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
spec 3030 17 2904
= 247 14654
imp 21952 89
all 21953
imp 21954 89
+ 14659 51
= 127 21956
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
imp 21955 21961
imp 21962 89
* 316 142
s 21964
= 681 21965
imp 21966 89
all 21967
imp 21968 89
* 1 21965
+ 21970 679
= 338 21971
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
imp 21969 21976
imp 21977 89
imp 1540 21978
imp 295 21979
all 21980
all 21981
imp 21982 21888
imp 21983 89
imp 21984 89
imp 21963 21985
imp 21986 89
spec 21948 5 2904
mp 21963 2904 2904
= 337 838
imp 21990 89
all 21991
imp 21992 89
* 5711 338
s 21994
= 460 21995
imp 21996 89
all 21997
imp 21998 89
* 1 21995
+ 22000 458
= 311 22001
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
imp 21999 22006
imp 22007 89
imp 15395 22008
imp 21993 22009
* 316 311
s 22011
= 533 22012
imp 22013 89
all 22014
imp 22015 89
* 1 22012
+ 22017 531
= 291 22018
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
imp 22016 22023
imp 22024 89
imp 1416 22025
imp 2702 22026
all 22027
spec 22028 5 2904
spec 22010 1 22029
= 11717 2255
imp 22031 89
all 22032
imp 22033 89
imp 15635 9485
imp 10181 22035
spec 14430 311 14431
spec 22036 312 22037
mp 295 22038 2904
spec 117 311 2904
mp 22034 22039 22040
mp 2259 22030 22041
mp 1540 22042 2904
intro 22043
intro 22044
gen 22045
gen 22046
mp 21982 2904 22047
mp 21887 22048 2904
intro 22049
mp 21984 21989 22050
intro 22051
mp 21987 21988 22052
intro 22053
mp 21950 21951 22054
intro 22055
mp 3032 2904 22056
* 2263 17
s 22058
= 1090 22059
imp 22060 89
all 22061
imp 22062 89
* 1 22059
+ 22064 1088
= 127 22065
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
imp 22063 22070
imp 22071 89
= 698 22059
imp 22073 89
all 22074
imp 22075 89
+ 22064 142
= 127 22077
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 22076 22082
imp 22083 89
* 847 127
s 22085
= 846 22086
imp 22087 89
all 22088
imp 22089 89
* 1 22086
+ 22091 338
= 142 22092
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
imp 22090 22097
imp 22098 89
= 7 22086
imp 22100 89
all 22101
imp 22102 89
+ 22091 5
= 142 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 22103 22109
imp 22110 89
imp 22111 6911
imp 22099 22112
* 2706 142
s 22114
= 184 22115
imp 22116 89
all 22117
imp 22118 89
* 1 22115
+ 22120 17
= 338 22121
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
imp 22119 22126
imp 22127 89
= 7 22115
imp 22129 89
all 22130
imp 22131 89
+ 22120 5
= 338 22133
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 22132 22138
imp 22139 89
imp 22140 119
imp 22128 22141
all 22142
imp 15395 119
imp 15383 22144
all 22145
all 22146
= 291 1057
imp 22148 89
all 22149
imp 22150 89
imp 22151 89
imp 1055 22152
imp 22153 89
= 291 1069
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
imp 1068 22159
imp 22160 89
imp 22161 119
imp 22154 22162
all 22163
all 22164
all 22165
spec 1082 17 2904
spec 22166 5 22167
spec 22147 412 22168
spec 22143 127 22169
spec 22113 5925 22170
mp 22084 22171 2904
= 846 339
imp 22173 89
all 22174
imp 22175 89
= 3081 312
imp 22177 89
all 22178
imp 22179 89
* 312 127
s 22181
= 7 22182
imp 22183 89
all 22184
imp 22185 89
* 1 22182
+ 22187 5
= 142 22188
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 22186 22193
imp 22194 89
= 395 22086
imp 22196 89
all 22197
imp 22198 89
+ 22091 393
= 142 22200
imp 22201 89
all 22202
imp 22203 89
imp 22204 89
imp 22199 22205
imp 22206 89
imp 22195 22207
imp 22180 22208
imp 2259 21979
all 22210
spec 22211 142 2904
spec 22209 1 22212
spec 107 412 2904
mp 22176 22213 22214
mp 21887 22215 2904
mp 22072 22172 22216
mp 21867 22057 22217
intro 22218
mp 21870 21904 22219
intro 22220
mp 21903 2904 22221
intro 22222
gen 22223
mp 21889 21896 22224
intro 22225
dne 22226
intro 22227
mp 1184 2904 2904
intro 22229
intro 22230
mp 1186 2904 22231
intro 22232
dne 22233
mp 1184 22228 22234
intro 22235
mp 1168 2904 2904
intro 22237
intro 22238
mp 1186 2904 22239
intro 22240
dne 22241
mp 1168 22236 22242
intro 22243
mp 1187 2904 2904
intro 22245
intro 22246
mp 1189 2904 22247
intro 22248
dne 22249
mp 1187 22244 22250
intro 22251
mp 1189 2904 15285
intro 22253
dne 22254
mp 290 22252 22255
intro 22256
mp 1190 22257 2904
mp 21873 2904 22258
intro 22259
gen 22260
mp 1192 2904 22261
intro 22262
dne 22263
mp 21866 2904 22264
intro 22265
gen 22266
mp 1195 2904 22267
intro 22268
dne 22269
intro 22270
gen 22271
gen 22272
gen 22273
mp 1208 21865 22274
intro 22275
imp 1044 89
all 22277
+ 1364 5
= 22279 17
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 1068 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
* 208 5
spec 1149 22290 2904
spec 22289 17 22291
imp 1076 89
all 22293
imp 22294 89
spec 22293 1 2904
= 22279 338
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
imp 1068 22301
imp 22302 89
imp 22303 1076
* 1294 1
+ 22305 5
= 22306 311
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
imp 14459 22311
imp 22312 89
imp 22313 14468
all 22314
= 1037 291
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 301 22320
imp 22321 89
= 291 303
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
imp 301 22327
imp 22328 89
imp 22322 22329
all 22330
all 22331
spec 1154 127 2904
spec 22332 17 22333
spec 22315 5 22334
spec 22304 1 22335
mp 1044 22336 2904
mp 310 22296 22337
intro 22338
mp 22295 2904 22339
intro 22340
gen 22341
mp 22278 22292 22342
intro 22343
dne 22344
gen 22345
gen 22346
gen 22347
mp 1161 22276 22348
intro 22349
mp 301 2904 2904
intro 22351
intro 22352
mp 1043 2904 22353
intro 22354
dne 22355
mp 301 2904 22356
mp 1041 2904 2904
intro 22358
intro 22359
mp 1043 2904 22360
intro 22361
dne 22362
spec 1059 1 2904
+ 16746 17
= 22365 42
= 1364 1056
spec 66 297 2904
spec 22367 1 22368
refl 1037
law 22370
subst 22366 1036 302 22369 22371
= 1 22365
subst 22373 1037 142 2904 22371
subst 8192 1037 303 22372 22374
mp 304 22364 22375
intro 22376
mp 1061 2904 22377
intro 22378
gen 22379
mp 1040 22363 22380
intro 22381
dne 22382
mp 307 22357 22383
intro 22384
intro 22385
gen 22386
gen 22387
gen 22388
gen 22389
mp 1155 22350 22390
intro 22391
= 1022 183
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
imp 1021 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 1148 22402
all 22403
= 12477 0
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
imp 12476 22409
imp 22410 89
imp 22411 89
all 22412
imp 22413 89
ind 1148
+ 58 0
= 22416 0
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
imp 1137 22421
imp 22422 89
spec 22412 0 2904
* 208 0
+ 22425 0
= 22426 0
spec 22418 0 2904
* 6 0
+ 22429 0
= 22430 1
mul0 208
law 22432
add0 22425
law 22434
subst 22431 22425 0 22433 22435
mp 22427 22428 22436
intro 22437
mp 22420 21321 22438
intro 22439
mp 22423 22424 22440
intro 22441
mp 22414 22415 22442
+ 993 5
= 22444 336
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
imp 9469 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
mp 1142 2904 2904
intro 22455
intro 22456
mp 1144 2904 22457
intro 22458
dne 22459
+ 19924 5
= 22461 412
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
imp 12503 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
= 6 336
imp 22472 89
= 14693 412
imp 22474 89
all 22475
imp 22476 89
+ 993 183
= 22478 336
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
imp 22477 22483
imp 22484 89
spec 22469 6 2904
imp 19752 89
= 14698 5
imp 22488 89
all 22489
imp 22490 89
imp 22487 22491
imp 9485 22492
spec 225 6 2904
spec 22493 336 22494
mp 16034 22495 2904
mp 22473 22496 2904
mp 22477 2904 22497
+ 1009 6
= 22499 183
spec 22480 1 2904
+ 413 183
= 22502 1
s 1022
+ 413 17
s 22505
= 22506 208
refl 22504
law 22508
subst 22507 1022 17 2904 22509
addS 1009 5
law 22511
subst 22503 22504 183 22510 22512
mp 22500 22501 22513
intro 22514
mp 22482 22498 22515
intro 22516
mp 22485 22486 22517
intro 22518
mp 22471 2904 22519
intro 22520
+ 993 0
= 22522 336
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 10341 22527
imp 22528 89
spec 22469 0 2904
spec 1137 127 2904
mp 10341 2904 22531
* 336 208
+ 22533 0
= 22534 183
spec 22524 208 2904
* 412 6
+ 22537 0
= 22538 1
+ 1009 336
+ 413 412
= 22541 1
+ 64 1
+ 64 183
= 22543 22544
= 1 412
subst 21391 6 336 2904 21605
refl 336
law 22548
subst 22546 336 6 22547 22549
+ 58 6
refl 22551
law 22552
subst 22545 6 336 22550 22553
subst 22542 22499 183 22513 22554
mulS 336 1
law 22556
add0 22533
law 22558
subst 22539 22533 22540 22557 22559
subst 22539 22540 183 22555 22560
mp 22535 22536 22561
intro 22562
mp 22526 22532 22563
intro 22564
mp 22529 22530 22565
intro 22566
mp 22471 2904 22567
intro 22568
mp 22473 22521 22569
intro 22570
dne 22571
mp 22471 2904 22572
intro 22573
gen 22574
mp 1141 22460 22575
intro 22576
dne 22577
intro 22578
mp 1021 2904 2904
intro 22580
intro 22581
mp 1144 2904 22582
intro 22583
dne 22584
mp 1021 22579 22585
mp 22454 2904 22586
intro 22587
gen 22588
mp 1147 2904 22589
intro 22590
dne 22591
intro 22592
gen 22593
mp 22404 22443 22594
gen 22595
mp 1150 22392 22596
intro 22597
gen 10714
mp 1138 22598 22599
intro 22600
= 5 51
= 17 51
= 698 14654
imp 22604 89
all 22605
imp 22606 89
+ 14659 142
= 127 22608
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
imp 22607 22613
imp 22614 89
imp 14667 807
imp 22615 22616
= 184 14616
imp 22618 89
all 22619
imp 22620 89
+ 14621 17
= 142 22622
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
imp 22621 22627
imp 22628 89
= 7 14616
imp 22630 89
all 22631
imp 22632 89
+ 14621 5
= 142 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 22633 22639
imp 22640 89
imp 22641 119
imp 22629 22642
all 22643
= 311 1057
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
imp 1055 22649
imp 22650 89
= 311 1069
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
imp 1068 22656
imp 22657 89
imp 22658 119
imp 22651 22659
all 22660
all 22661
all 22662
spec 1082 5 2904
spec 22663 1 22664
spec 1080 0 22665
spec 22644 17 22666
spec 22617 51 22667
mp 1118 22668 2904
mp 290 22669 2904
intro 22670
mp 1118 2904 2904
intro 22672
intro 22673
mp 1120 2904 22674
intro 22675
dne 22676
mp 1118 22671 22677
intro 22678
mp 1106 2904 2904
intro 22680
intro 22681
mp 1120 2904 22682
intro 22683
dne 22684
mp 1106 22679 22685
intro 22686
mp 1121 2904 2904
intro 22688
intro 22689
mp 1123 2904 22690
intro 22691
dne 22692
mp 1121 22687 22693
intro 22694
mp 1123 2904 15285
intro 22696
dne 22697
mp 290 22695 22698
intro 22699
mp 1124 22700 2904
mp 22603 2904 22701
intro 22702
gen 22703
mp 1126 2904 22704
intro 22705
dne 22706
mp 22602 2904 22707
intro 22708
gen 22709
mp 1129 2904 22710
intro 22711
dne 22712
intro 22713
gen 22714
gen 22715
mp 1133 22601 22716
intro 22717
+ 1364 17
= 22719 338
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
imp 1055 22724
imp 22725 89
+ 16905 127
= 22727 311
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
imp 16727 22732
imp 22733 89
= 7 16107
imp 22735 89
all 22736
imp 22737 89
+ 16905 5
= 22739 311
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
imp 22738 22744
imp 22745 89
imp 22746 1994
imp 22734 22747
+ 16917 17
= 22749 291
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
imp 16138 22754
imp 22755 89
= 7 16134
imp 22757 89
all 22758
imp 22759 89
+ 16917 5
= 22761 291
imp 22762 89
all 22763
imp 22764 89
imp 22765 89
imp 22760 22766
imp 22767 89
imp 22768 119
imp 22756 22769
all 22770
= 1010 561
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
imp 1008 22776
imp 22777 89
= 1022 561
imp 22779 89
all 22780
imp 22781 89
imp 22782 89
imp 1021 22783
imp 22784 89
imp 22785 119
imp 22778 22786
all 22787
all 22788
spec 1034 142 2904
spec 22789 296 22790
spec 22771 5 22791
spec 22748 1 22792
+ 16112 5
= 311 22794
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 22738 22799
imp 22800 89
imp 22801 22746
+ 16939 5
= 22803 291
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
imp 1407 22808
imp 22809 89
imp 1416 22810
all 22811
= 561 303
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
imp 301 22817
imp 22818 89
= 1037 561
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
imp 301 22824
imp 22825 89
imp 22819 22826
all 22827
all 22828
spec 1048 142 2904
spec 22829 127 22830
spec 22812 17 22831
spec 22802 5 22832
mp 1064 22833 2904
mp 22726 22793 22834
spec 22802 1 22832
mp 1076 22836 2904
mp 22303 22835 22837
intro 22838
intro 22839
gen 22840
gen 22841
gen 22842
gen 22843
gen 22844
mp 1083 22718 22845
intro 22846
mp 309 2904 22353
intro 22848
dne 22849
mp 301 2904 22850
spec 22721 1 2904
= 22365 1
subst 22853 303 142 16671 22372
mp 1038 22852 22854
intro 22855
mp 22723 2904 22856
intro 22857
gen 22858
mp 306 16664 22859
intro 22860
dne 22861
mp 1041 22851 22862
intro 22863
intro 22864
gen 22865
gen 22866
gen 22867
gen 22868
mp 1049 22847 22869
intro 22870
imp 995 89
all 22872
= 991 22505
= 5946 6567
= 142 127
imp 22875 22876
spec 10517 17 10518
spec 22877 413 22878
+ 20366 142
= 22880 1
+ 19924 127
+ 20366 127
= 22882 22883
= 337 339
imp 22885 89
all 22886
imp 22887 89
= 698 312
imp 22889 89
all 22890
imp 22891 89
+ 340 127
= 22893 311
+ 19924 142
= 22895 311
imp 22896 219
imp 22894 22897
imp 22892 22898
= 846 2255
imp 22900 89
all 22901
imp 22902 89
+ 882 142
= 22904 291
* 312 1
+ 22906 338
= 22907 291
imp 22908 219
imp 22905 22909
imp 22903 22910
all 22911
= 3081 838
imp 22913 89
all 22914
imp 22915 89
+ 2672 338
= 22917 561
* 2255 1
+ 22919 17
= 22920 561
imp 22921 219
imp 22918 22922
imp 22916 22923
all 22924
all 22925
= 698 2291
imp 22927 89
all 22928
imp 22929 89
+ 3138 127
= 22931 457
* 838 1
+ 22933 17
= 22934 457
imp 22935 219
imp 22932 22936
imp 22930 22937
all 22938
all 22939
all 22940
all 10448
spec 1003 338 2904
spec 22942 142 22943
spec 22941 17 22944
spec 22926 127 22945
spec 22912 1 22946
spec 22899 5 22947
mp 22888 22948 2904
mp 995 22949 2904
mp 992 22950 2904
mp 123 13979 22951
= 846 312
imp 22953 89
all 22954
imp 22955 89
= 22880 311
= 22882 311
imp 22958 1245
imp 22957 22959
imp 22956 22960
= 3081 2255
imp 22962 89
all 22963
imp 22964 89
+ 882 338
= 22966 291
+ 22906 142
= 22968 291
imp 22969 219
imp 22967 22970
imp 22965 22971
all 22972
= 3403 838
imp 22974 89
all 22975
imp 22976 89
+ 2672 311
= 22978 561
imp 22979 22922
imp 22977 22980
all 22981
all 22982
spec 22941 127 22944
spec 22983 17 22984
spec 22973 5 22985
spec 22961 1 22986
mp 990 22987 2904
mp 992 22988 2904
mp 995 22989 2904
mp 219 22952 22990
subst 909 5 1 22991 6549
subst 785 1 5 22992 10685
refl 22505
law 22994
subst 22884 5 1 22993 22995
= 1 22893
refl 994
law 22998
subst 22997 994 338 2904 22999
subst 7299 994 22505 22996 23000
subst 22881 338 22505 23001 2904
mp 22874 22879 23002
mp 21702 2904 23003
intro 23004
gen 23005
mp 22873 2904 23006
intro 23007
dne 23008
mp 37 2904 23009
intro 23010
gen 23011
mp 1013 2904 23012
intro 23013
dne 23014
intro 23015
mp 1026 2904 2904
intro 23017
intro 23018
mp 1028 2904 23019
intro 23020
dne 23021
mp 1026 23016 23022
intro 23023
mp 1028 2904 22582
intro 23025
dne 23026
mp 1021 23024 23027
intro 23028
mp 1029 23029 2904
intro 23030
mp 1014 2904 2904
intro 23032
intro 23033
mp 1016 2904 23034
intro 23035
dne 23036
mp 1014 23031 23037
intro 23038
intro 12519
intro 23040
mp 1016 2904 23041
intro 23042
dne 23043
mp 1008 23039 23044
intro 23045
mp 1017 23046 2904
intro 23047
intro 23048
gen 23049
gen 23050
gen 23051
gen 23052
mp 1035 22871 23053
intro 23054
s 22880
+ 23056 1
= 23057 22880
imp 23058 89
all 23059
imp 23060 89
spec 196 991 2904
+ 22893 1
= 23063 22880
imp 23064 89
all 23065
imp 23066 89
= 23057 22893
imp 23068 89
all 23069
imp 23070 89
+ 22181 338
s 23072
+ 23073 1
* 312 17
+ 23075 142
= 23074 23076
imp 23077 89
all 23078
imp 23079 89
+ 23076 1
= 23081 5
imp 23082 89
all 23083
imp 23084 89
= 23074 5
imp 23086 89
all 23087
imp 23088 89
imp 23085 23089
imp 23080 23090
* 2255 142
+ 23092 311
s 23093
+ 23094 1
= 23095 17
imp 23096 89
all 23097
imp 23098 89
= 23095 5
imp 23100 89
all 23101
imp 23102 89
imp 123 23103
imp 23099 23104
all 23105
s 991
spec 140 23107 2904
spec 23106 994 23108
spec 23091 991 23109
+ 20366 339
+ 23111 1
= 23112 22893
imp 23113 89
all 23114
imp 23115 89
= 23057 23111
imp 23117 89
all 23118
imp 23119 89
+ 22181 312
= 23074 23121
imp 23122 89
all 23123
imp 23124 89
+ 23121 1
= 23126 5
imp 23127 89
all 23128
imp 23129 89
imp 23130 23089
imp 23125 23131
spec 23106 22541 23108
spec 23132 994 23133
+ 20366 412
+ 23135 1
= 23136 23111
imp 23137 89
all 23138
imp 23139 89
= 23057 23135
imp 23141 89
all 23142
imp 23143 89
+ 22181 339
= 23074 23145
imp 23146 89
all 23147
imp 23148 89
+ 23145 1
= 23150 5
imp 23151 89
all 23152
imp 23153 89
imp 23154 23089
imp 23149 23155
+ 413 336
spec 23106 23157 23108
spec 23156 22541 23158
= 23107 23157
= 23056 1
imp 23161 23089
spec 125 23107 2904
spec 23162 23157 23163
= 1 23135
addS 413 127
law 23166
refl 23157
law 23168
subst 23165 23157 23107 23167 23169
mp 23160 23164 23170
mp 23144 23159 23171
+ 20366 1
= 23173 20366
imp 23174 89
all 23175
imp 23176 89
+ 22181 1
= 23178 22181
imp 23179 89
all 23180
imp 23181 89
+ 22181 5
= 23150 23183
imp 23184 89
all 23185
imp 23186 89
imp 10579 23187
imp 23182 23188
+ 23092 1
= 23190 23092
imp 23191 89
all 23192
imp 23193 89
+ 23092 17
+ 23195 1
+ 23092 5
= 23196 23197
imp 23198 89
all 23199
imp 23200 89
imp 123 23201
imp 23194 23202
all 23203
+ 15147 1
= 23205 127
imp 23206 89
all 23207
imp 23208 89
+ 15147 17
+ 23210 1
= 23211 150
imp 23212 89
all 23213
imp 23214 89
imp 123 23215
imp 23209 23216
all 23217
all 23218
spec 159 413 2904
spec 23219 413 23220
spec 23204 336 23221
spec 23189 412 23222
spec 107 413 2904
mp 23177 23223 23224
mp 990 23225 2904
mp 23140 23172 23226
mp 23120 23134 23227
+ 340 1
= 23229 22893
imp 23230 89
all 23231
imp 23232 89
= 23112 340
imp 23234 89
all 23235
imp 23236 89
= 23126 23075
imp 23238 89
all 23239
imp 23240 89
+ 23075 1
= 23242 5
imp 23243 89
all 23244
imp 23245 89
imp 23246 23130
imp 23241 23247
+ 23092 2255
+ 23249 1
= 23250 17
imp 23251 89
all 23252
imp 23253 89
= 23250 5
imp 23255 89
all 23256
imp 23257 89
imp 123 23258
imp 23254 23259
all 23260
spec 140 22541 2904
spec 23261 993 23262
spec 23248 994 23263
* 339 183
+ 23265 1
= 23266 340
imp 23267 89
all 23268
imp 23269 89
= 23112 23265
imp 23271 89
all 23272
imp 23273 89
* 312 336
= 23126 23275
imp 23276 89
all 23277
imp 23278 89
+ 23275 1
= 23280 5
imp 23281 89
all 23282
imp 23283 89
imp 23284 23130
imp 23279 23285
spec 23261 22537 23262
spec 23286 993 23287
= 22541 22537
= 23111 1
imp 23290 23130
spec 125 22541 2904
spec 23291 22537 23292
= 1 23265
mulS 412 5
law 23295
refl 22537
law 23297
subst 23294 22537 22541 23296 23298
mp 23289 23293 23299
mp 23274 23288 23300
= 23280 882
imp 23302 89
all 23303
imp 23304 89
imp 9485 23305
imp 22180 23306
= 3403 2255
imp 23308 89
all 23309
imp 23310 89
* 2255 17
+ 23312 1
= 23313 2672
imp 23314 89
all 23315
imp 23316 89
imp 123 23317
imp 23311 23318
all 23319
= 3445 127
imp 23321 89
all 23322
imp 23323 89
* 838 17
+ 23325 1
= 23326 163
imp 23327 89
all 23328
imp 23329 89
imp 123 23330
imp 23324 23331
all 23332
all 23333
spec 172 412 2904
spec 23334 412 23335
spec 23320 6 23336
spec 23307 1 23337
mp 22176 23338 22214
mp 201 23339 2904
mp 23270 23301 23340
mp 23237 23264 23341
= 994 994
spec 23231 17 2904
mp 23343 23344 22999
intro 23345
mp 23233 23342 23346
mp 23116 23228 23347
mp 23071 23110 23348
= 994 991
= 22893 1
imp 23351 23085
spec 125 994 2904
spec 23352 991 23353
= 1 22880
refl 991
law 23356
subst 23355 991 338 2904 23357
subst 23351 338 991 23358 2904
mp 23350 23354 23359
mp 23067 23349 23360
mp 23061 23062 23361
intro 23362
imp 219 89
spec 985 1 2904
spec 984 5 23365
mp 23364 23366 2904
mp 201 23363 23367
intro 23368
dne 23369
intro 23370
intro 23371
intro 23372
gen 23373
gen 23374
gen 23375
gen 23376
gen 23377
gen 23378
mp 1004 23055 23379
intro 23380
imp 785 89
spec 224 5 19052
mp 219 23383 12229
spec 21510 1 21511
subst 785 1 5 2904 10685
mp 119 23385 23386
mp 123 2904 23387
intro 23388
mp 23382 23384 23389
intro 23390
gen 23391
gen 23392
mp 986 23381 23393
intro 23394
imp 6897 2948
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 578 508
imp 508 578
imp 23402 89
imp 23401 23403
imp 23404 89
all 23405
imp 23406 89
imp 388 23407
imp 23408 89
imp 23409 89
all 23410
imp 23411 89
imp 23400 23412
imp 388 23413
+ 17 5124
+ 51 4921
= 23415 23416
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
imp 487 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
imp 23429 508
imp 508 23429
imp 23431 89
imp 23430 23432
imp 23433 89
all 23434
imp 23435 89
imp 388 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 727 23441
imp 388 23442
all 23443
mp 525 2904 2904
intro 23445
intro 23446
mp 973 2904 23447
intro 23448
dne 23449
spec 524 17 23450
spec 23444 5 23451
spec 23414 1 23452
intro 23453
intro 23454
gen 23455
gen 23456
gen 23457
mp 979 23395 23458
intro 23459
imp 132 89
= 236 235
= 235 5236
imp 23463 9539
imp 19727 23464
= 5236 236
imp 23466 1993
imp 16801 23467
all 23468
spec 241 5 2904
spec 23469 17 23470
spec 23465 1 23471
imp 21352 806
spec 221 17 2904
spec 23473 5 23474
mp 23461 23475 2904
mp 1292 23472 23476
* 127 6
= 1 23478
refl 235
law 23480
subst 23479 235 236 2904 23481
mp 23462 23477 23482
subst 909 5 17 23483 6549
mp 37 2904 23484
intro 23485
= 5236 235
imp 23487 21702
imp 147 23488
* 142 208
= 23490 236
imp 23491 10147
imp 12006 23492
all 23493
spec 241 17 2904
spec 23494 5 23495
spec 23489 1 23496
mp 132 23497 2904
mp 237 23498 2904
mp 37 2904 23499
intro 23500
mp 23461 23486 23501
intro 23502
dne 23503
intro 23504
gen 23505
gen 23506
gen 23507
mp 245 23460 23508
intro 23509
= 20957 0
= 142 143
= 1 17494
refl 6575
law 23514
subst 23513 6575 127 9875 23515
subst 23512 0 1 10686 23516
subst 6911 128 17 2904 23517
intro 23518
= 22543 0
= 17939 0
imp 23521 206
spec 233 64 2904
spec 23522 1 23523
+ 8647 5
= 23525 1
= 1 21361
mulS 1 5
law 23528
refl 20957
law 23530
subst 23527 20957 22543 23529 23531
subst 23526 20957 0 2904 23532
mp 23520 23524 23533
mp 206 23519 23534
intro 23535
+ 23478 20957
+ 23478 0
= 23537 23538
+ 1 21361
= 23540 14372
= 21361 0
imp 23541 23542
+ 1 21366
= 23544 13
= 21366 5
imp 23545 23546
all 23547
spec 46 20957 2904
spec 23548 0 23549
spec 23543 23478 23550
+ 12974 21361
= 23552 1
* 128 6
* 5977 183
= 23555 1
* 17 6
* 127 183
= 23558 1
+ 12974 0
= 1 23560
add0 23478
law 23562
refl 23538
law 23564
subst 23561 23538 23478 23563 23565
= 1 12974
refl 23478
law 23568
subst 23567 23478 23557 2904 23569
subst 23559 23478 23538 23566 23570
* 1 183
= 23555 23572
refl 23554
law 23574
subst 23573 128 17 2904 23575
subst 23556 23557 23538 23571 23576
+ 6070 127
+ 64 23578
+ 1 23579
= 1 23555
* 6567 7731
+ 5 142
* 23583 6554
= 23584 1
+ 1 64
+ 23586 23578
+ 20018 1
+ 5 17939
= 23588 23589
spec 22 64 17271
spec 23590 23578 23591
* 1 7731
* 127 7731
+ 23593 23594
* 5 6554
+ 23596 12981
= 23597 1
+ 23586 23594
+ 20018 12981
= 23600 23588
= 12981 1
+ 127 6070
spec 5947 6070 5948
+ 6524 163
= 12987 1
+ 127 163
= 12991 143
refl 23607
law 23609
subst 23608 163 6070 7121 23610
= 12987 20303
spec 53 127 2904
refl 23605
law 23614
subst 23612 6524 127 23613 23615
subst 23606 23607 23603 23611 23616
* 142 384
+ 8710 1884
= 23618 23619
spec 20088 51 20089
spec 23620 5 23621
subst 23602 23605 23603 23617 23622
subst 23602 23603 23578 23604 23623
refl 23599
law 23625
subst 23601 23594 23578 23624 23626
+ 1 12981
= 23597 23628
= 23596 1
+ 52 64
+ 17321 8647
+ 1 8647
= 23632 23633
refl 23631
law 23635
subst 23634 52 1 17381 23636
spec 17388 5 17389
subst 23630 23631 23586 23637 23638
refl 23595
law 23640
subst 23629 23593 23586 23639 23641
subst 23598 23599 23587 23627 23642
* 23583 1
+ 59 1884
= 23644 23645
spec 79 127 17399
spec 23646 7731 23647
subst 23585 23595 23587 23643 23648
subst 23585 23587 23580 23592 23649
* 6567 6
* 23583 183
= 23652 23644
refl 23651
law 23654
subst 23653 6 7731 19768 23655
spec 5947 1 5948
subst 23573 128 6567 23657 23575
subst 23556 23651 23582 23656 23658
subst 23556 23582 23580 23650 23659
subst 23581 23554 23580 23660 23575
+ 23578 23586
+ 12977 20018
= 23663 1
+ 64 127
+ 1 23665
+ 6070 23666
+ 8647 142
+ 5 23668
+ 2114 23669
= 23670 1
+ 6070 23665
+ 1 23672
+ 2114 23668
+ 5 23674
= 23675 8
+ 2114 17939
+ 8647 19205
= 23677 23678
spec 20195 64 20196
spec 23679 127 23680
refl 23673
law 23682
subst 23676 23672 23579 23681 23683
spec 20195 1 20196
spec 19207 23665 23685
subst 23671 23673 23580 23684 23686
+ 127 23586
+ 6070 23688
+ 142 20018
+ 2114 23690
= 23691 19205
= 23690 1
+ 127 64
+ 1 23694
+ 142 8647
+ 5 23696
= 23697 8
spec 5947 64 5948
refl 23695
law 23700
subst 23698 23694 23665 23699 23701
spec 5938 64 17723
subst 23693 23695 23666 23702 23703
refl 23689
law 23705
subst 23692 23688 23666 23704 23706
+ 12977 1
+ 2114 143
= 23708 23709
+ 1551 5
+ 23711 1
= 23712 20191
all 23713
spec 23 6070 2904
spec 23714 127 23715
spec 23710 23586 23716
subst 23664 23689 23667 23707 23717
subst 23664 23667 23580 23687 23718
+ 23578 20957
+ 12977 21361
= 23721 23708
= 21361 1
= 21361 59
subst 23724 6 7731 19768 23531
subst 23723 23593 23586 23639 23725
refl 23720
law 23727
subst 23722 20957 23586 23726 23728
= 23552 23540
= 12974 1
= 12974 1884
subst 23732 6 7731 19768 23569
subst 23731 23594 23578 23624 23733
refl 23537
law 23735
subst 23730 23478 23578 23734 23736
subst 23553 23720 23662 23729 23737
subst 23553 23662 23580 23719 23738
subst 23553 23580 23554 23661 23739
subst 23553 23554 23538 23577 23740
mp 23539 23551 23741
mp 23511 23536 23742
mp 21702 2904 23743
intro 23744
gen 23745
mp 131 2904 23746
intro 23747
dne 23748
intro 23749
intro 23750
gen 23751
gen 23752
gen 23753
mp 242 23510 23754
intro 23755
+ 5 208
= 23757 0
= 208 0
imp 23758 23759
imp 232 23760
all 23761
= 14372 0
imp 23763 10664
ind 232
mp 23764 23765 10680
= 9 0
nz 8
law 23768
s 18
= 23770 1
+ 17 6
= 1 23772
addS 5 1
law 23774
refl 23757
law 23776
subst 23773 23757 9 23775 23777
subst 23771 23757 0 2904 23778
mp 23767 23769 23779
intro 23780
dne 23781
intro 23782
intro 23783
gen 23784
mp 23762 23766 23785
gen 23786
mp 234 23756 23787
intro 23788
spec 14430 1 14431
spec 9487 5 23790
spec 14970 1 14971
mp 123 23792 2904
mp 202 23793 2904
mp 201 23791 23794
mp 219 23795 2904
mp 14412 14413 23796
intro 23797
dne 23798
intro 23799
intro 23800
gen 23801
gen 23802
mp 230 23789 23803
intro 23804
mp 207 21272 2904
= 698 127
imp 23807 89
all 23808
imp 23809 89
spec 23808 1 2904
+ 412 5
= 23812 1
= 1 148
refl 150
law 23815
subst 23814 150 17 2904 23816
subst 258 17 150 23817 4656
= 23812 143
+ 51 6567
+ 127 208
+ 142 6
= 1 23822
= 23822 1
+ 142 7731
= 23825 1
+ 51 5977
= 23827 384
refl 13691
law 23829
subst 23828 128 6567 23657 23830
+ 142 384
+ 51 143
= 23832 23833
spec 17715 51 17716
spec 23834 1 23835
subst 23826 13691 23820 23831 23836
= 23822 143
refl 23821
law 23839
subst 23838 208 384 19796 23840
subst 23824 13690 23820 23837 23841
subst 23823 23821 23820 23842 23840
+ 12982 1
+ 13688 5
= 23845 1
+ 13688 1
= 23847 23833
spec 7735 127 7736
spec 23848 1 23849
subst 23846 13691 23820 23831 23850
= 23812 13
refl 337
law 23853
subst 23852 336 12982 18255 23854
subst 23813 23844 23820 23851 23855
subst 23813 23820 23821 23843 23856
subst 23819 208 5 12472 23857
subst 23813 150 17 23818 23858
mp 9478 23811 23859
intro 23860
mp 23810 2904 23861
intro 23862
gen 23863
mp 211 23806 23864
intro 23865
dne 23866
mp 9481 2904 23867
intro 23868
= 127 128
subst 23870 0 1 10686 13477
subst 807 25 5 2904 23871
mp 37 2904 23872
intro 23873
dne 23874
mp 9481 2904 23875
intro 23876
mp 207 23869 23877
intro 23878
dne 23879
mp 9481 2904 23880
intro 23881
gen 23882
mp 122 2904 23883
intro 23884
dne 23885
intro 23886
intro 23887
gen 23888
gen 23889
mp 226 23805 23890
intro 23891
imp 201 89
= 8 183
imp 23894 89
all 23895
imp 23896 89
imp 23893 23897
all 23898
imp 221 23899
all 23900
imp 112 89
imp 23902 1738
all 23903
ind 221
mp 112 2904 10617
intro 23906
dne 23907
intro 23908
gen 23909
mp 23904 23905 23910
spec 190 1 2904
spec 189 17 23912
spec 23473 1 2904
imp 1449 10369
spec 190 17 2904
spec 23915 1 23916
mp 136 23917 2904
subst 10345 208 5 12472 23918
mp 9481 2904 23919
intro 23920
mp 1249 23914 23921
mp 1245 23913 23922
subst 21348 208 5 12472 23923
mp 9385 2904 23924
intro 23925
gen 23926
mp 211 23806 23927
intro 23928
dne 23929
mp 23897 2904 23930
intro 23931
spec 112 6 2904
subst 21281 0 1 10686 23933
mp 23897 2904 23934
intro 23935
mp 207 23932 23936
intro 23937
dne 23938
intro 23939
gen 23940
intro 23941
gen 23942
mp 23901 23911 23943
mp 222 23892 23944
intro 23945
imp 23759 89
= 6 208
imp 23948 89
all 23949
imp 23950 89
imp 23947 23951
imp 213 23952
all 23953
imp 10664 89
= 0 208
imp 23956 89
all 23957
imp 23958 89
imp 23955 23959
ind 213
mp 10664 2904 9511
intro 23962
dne 23963
intro 23964
mp 23960 23961 23965
= 208 208
spec 23949 1 2904
refl 208
law 23969
mp 23967 23968 23970
intro 23971
intro 23972
intro 23973
gen 23974
mp 23954 23966 23975
mp 214 23946 23976
intro 23977
mp 201 23791 2904
spec 125 1 2904
spec 124 5 23980
subst 909 5 1 2904 6549
mp 785 23981 23982
mp 219 23979 23983
mp 14412 14413 23984
intro 23985
intro 23986
gen 23987
gen 23988
mp 205 23978 23989
intro 23990
nz 1
law 23992
= 23757 6232
+ 1 6
= 23995 14372
= 6 0
imp 23996 23997
+ 1 183
= 23999 13
= 183 5
imp 24000 24001
all 24002
spec 46 208 2904
spec 24003 0 24004
spec 23998 5 24005
= 23772 1
= 1 5006
refl 6232
law 24009
subst 24008 6232 5 6234 24010
subst 19737 5 6232 24011 2904
+ 17 7731
= 24013 1
+ 17 384
= 24015 19746
spec 17563 51 17564
spec 24016 1 24017
subst 24014 7733 19734 19744 24018
= 23772 25
subst 24020 208 384 19796 23777
subst 24007 18706 19734 24019 24021
subst 24007 19734 7 19773 24022
subst 24007 7 6232 24012 24023
mp 23994 24006 24024
mp 23759 23993 24025
mp 89 2904 24026
intro 24027
gen 24028
mp 194 2904 24029
intro 24030
dne 24031
intro 24032
gen 24033
mp 197 23991 24034
intro 24035
spec 10404 1 2904
+ 336 5
= 24038 208
= 1 150
refl 25
law 24041
subst 24040 25 5 2904 24042
subst 909 5 25 24043 6549
= 24038 1
+ 51 42
s 25
s 150
= 1 24048
= 24048 1
+ 42 51
+ 11493 51
= 24052 1
+ 1 6554
spec 18707 17 18709
+ 1 6566
+ 5 6571
= 24057 8
refl 24056
law 24059
subst 24058 6566 6554 6570 24060
+ 11493 1
= 24062 17561
spec 22 17 17271
spec 24063 51 24064
subst 24053 24056 24054 24061 24065
subst 24053 24054 24046 24055 24066
s 42
= 1 24052
+ 42 0
s 24070
+ 11493 0
s 24072
= 24073 208
add0 42
law 24075
refl 24071
law 24077
subst 24074 24070 42 24076 24078
addS 42 0
law 24080
subst 24053 24071 24068 24079 24081
refl 24051
law 24083
subst 24069 24051 24068 24082 24084
= 24048 208
refl 24047
law 24087
subst 24086 25 42 11525 24088
subst 24050 24068 24051 24085 24089
subst 24050 24051 24046 24067 24090
subst 24049 24047 24046 24091 24088
+ 12982 5
= 24093 1
+ 51 150
= 24095 384
refl 19746
law 24097
subst 24096 25 42 11525 24098
= 23844 13691
spec 7735 17 7736
spec 24100 1 24101
subst 24094 19746 24046 24099 24102
= 24038 13
refl 184
law 24105
subst 24104 183 6554 6589 24106
subst 24045 19745 24046 24103 24107
subst 24045 24046 24047 24092 24108
subst 24039 25 5 24044 24109
mp 185 24037 24110
intro 24111
mp 10406 2904 24112
intro 24113
gen 24114
mp 122 2904 24115
intro 24116
dne 24117
intro 24118
gen 24119
gen 24120
mp 191 24036 24121
intro 24122
spec 145 1 2904
+ 128 5
= 24125 18
= 5978 128
= 5977 127
imp 24127 24128
= 15551 8
= 15550 5
imp 24130 24131
all 24132
spec 40 128 2904
spec 24133 17 24134
spec 24129 5 24135
+ 5977 17
= 24137 1
+ 1 11493
+ 148 5
= 1 24140
= 24140 1
+ 2346 5
= 24143 1
+ 5 6567
spec 32 127 17579
+ 17 5977
= 24147 25
refl 17561
law 24149
subst 24148 128 6567 23657 24150
+ 2346 1
+ 17 143
= 24152 24153
spec 17229 127 17230
spec 24154 1 24155
subst 24144 17561 24145 24151 24156
subst 24144 24145 24139 24146 24157
= 24140 13
refl 174
law 24160
subst 24159 150 11493 11806 24161
subst 24142 24062 24139 24158 24162
subst 24141 174 24139 24163 24161
+ 6567 5
+ 23583 17
= 24166 1
+ 1 150
+ 5 148
= 24169 8
refl 24168
law 24171
subst 24170 150 11493 11806 24172
+ 23583 1
= 24174 5937
spec 22 127 17271
spec 24175 5 24176
subst 24167 24168 24139 24173 24177
= 24137 42
refl 24125
law 24180
subst 24179 128 6567 23657 24181
subst 24138 24165 24139 24178 24182
subst 24138 24139 174 24164 24183
subst 24138 174 18 2904 24184
mp 24126 24136 24185
mp 129 24124 24186
intro 24187
mp 147 2904 24188
intro 24189
gen 24190
mp 177 2904 24191
intro 24192
dne 24193
intro 24194
gen 24195
gen 24196
gen 24197
mp 182 24123 24198
intro 24199
+ 1685 1
= 24201 161
imp 24202 89
all 24203
imp 24204 89
+ 736 1
= 24206 1685
imp 24207 89
all 24208
imp 24209 89
+ 6070 1884
+ 1685 24211
= 24212 161
spec 24208 24211 2904
+ 2114 64
+ 736 24215
= 24216 1197
= 1 17123
refl 1369
law 24219
subst 24218 1369 142 2904 24220
subst 831 142 1369 24221 5352
* 17123 5
+ 2114 24223
+ 736 24224
* 17123 1
= 24225 24226
= 1 5977
refl 128
law 24229
subst 24228 128 17 2904 24230
subst 258 17 128 24231 4656
= 24225 1
+ 6070 1551
+ 5925 24234
+ 64 24235
* 1369 128
* 17123 5977
= 1 24238
= 24238 1
+ 5 338
* 24241 6567
+ 17 311
* 24243 23583
= 24244 1
+ 64 6070
+ 5925 1551
+ 24246 24247
+ 8647 2114
+ 1088 6159
+ 24249 24250
= 24251 1
+ 6070 24247
+ 64 24253
+ 2114 24250
+ 8647 24255
= 24256 17939
+ 2114 5932
+ 1088 19205
= 24258 24259
spec 20195 5925 20196
spec 24260 1551 24261
refl 24254
law 24263
subst 24257 24253 24235 24262 24264
+ 24249 1
= 24266 23678
spec 18048 6070 18049
spec 24267 24247 24268
subst 24252 24254 24236 24265 24269
* 5 6567
* 338 6567
+ 24271 24272
* 17 23583
* 311 23583
+ 24274 24275
= 24276 1
+ 24246 24272
+ 24249 24275
= 24279 24266
= 24275 1
+ 442 1685
+ 2937 736
= 24283 1
+ 5925 1685
+ 1088 736
= 24286 5932
refl 24285
law 24288
subst 24287 1685 1551 6222 24289
+ 1 736
= 24283 24291
refl 24282
law 24293
subst 24292 442 5925 5954 24294
subst 24284 24285 24247 24290 24295
spec 12279 1 12280
spec 13009 127 24297
subst 24281 24282 24247 24296 24298
refl 24278
law 24300
subst 24280 24272 24247 24299 24301
+ 1 24275
= 24276 24303
= 24274 1
+ 59 6070
+ 69 2114
= 24307 20040
refl 24306
law 24309
subst 24308 59 64 19261 24310
spec 17337 1 17338
spec 72 127 24312
subst 24305 24306 24246 24311 24313
refl 24273
law 24315
subst 24304 24271 24246 24314 24316
subst 24277 24278 24248 24302 24317
* 24243 1
+ 70 2939
= 24319 24320
* 150 1
+ 271 59
= 24322 24323
all 24324
spec 80 5 2904
spec 24325 338 24326
spec 24321 6567 24327
subst 24245 24273 24248 24318 24328
subst 24245 24248 24236 24270 24329
* 24241 128
* 24243 5977
= 24332 24319
refl 24331
law 24334
subst 24333 128 6567 23657 24335
* 1 5977
= 24238 24337
spec 11592 5 11593
refl 24237
law 24340
subst 24338 1369 24241 24339 24341
subst 24240 24331 24242 24336 24342
subst 24240 24242 24236 24330 24343
subst 24239 24237 24236 24344 24341
+ 5925 6070
+ 64 24346
+ 1551 24347
+ 1088 2114
+ 8647 24349
+ 6159 24350
= 24351 1
+ 1551 24346
+ 64 24353
+ 6159 24349
+ 8647 24355
= 24356 17939
= 24355 1
+ 1551 6070
+ 5925 24359
+ 6159 2114
+ 1088 24361
= 24362 5932
+ 6159 1
+ 1 6159
= 24364 24365
spec 15 1551 2904
spec 24366 6070 24367
refl 24360
law 24369
subst 24363 24359 24234 24368 24370
+ 6159 5932
+ 1088 24364
= 24372 24373
+ 5783 8
+ 5783 1
+ 5 24376
= 24375 24377
all 24378
spec 34 1551 2904
spec 24379 5925 24380
spec 24374 6070 24381
subst 24358 24360 24235 24371 24382
refl 24354
law 24384
subst 24357 24353 24235 24383 24385
+ 6159 17939
+ 8647 24364
= 24387 24388
spec 24379 64 24380
spec 24389 24346 24390
subst 24352 24354 24236 24386 24391
* 1369 1
+ 6070 24393
+ 1551 24394
+ 6159 24224
= 24396 24364
= 24224 1
+ 64 5925
+ 6070 24399
+ 8647 1088
+ 2114 24401
= 24402 1
+ 6070 5925
+ 64 24404
+ 2114 1088
+ 8647 24406
= 24407 17939
spec 20041 5925 20042
refl 24405
law 24410
subst 24408 24404 24346 24409 24411
spec 23679 5925 23680
subst 24403 24405 24347 24412 24413
= 24224 19205
= 24223 1
* 24241 1
* 24243 5
= 24418 1
+ 59 442
+ 69 2937
= 24421 1
+ 64 442
+ 8647 2937
= 24424 17939
refl 24423
law 24426
subst 24425 442 5925 5954 24427
= 24421 12248
refl 24420
law 24430
subst 24429 59 64 19261 24431
subst 24422 24423 24399 24428 24432
spec 24321 1 24327
subst 24419 24420 24399 24433 24434
= 24223 64
refl 24393
law 24437
subst 24436 1369 24241 24339 24438
subst 24416 24417 24399 24435 24439
refl 24394
law 24441
subst 24415 24393 24399 24440 24442
subst 24398 24400 24347 24414 24443
refl 24395
law 24445
subst 24397 24394 24347 24444 24446
+ 1 24224
= 24225 24448
+ 1685 24394
refl 24450
law 24451
subst 24449 1685 1551 6222 24452
subst 24233 24395 24348 24447 24453
subst 24233 24348 24236 24392 24454
subst 24233 24236 24237 24345 24455
subst 24227 128 17 24232 24456
subst 24217 1369 142 24222 24457
mp 24213 24214 24458
intro 24459
mp 24210 2904 24460
intro 24461
gen 24462
mp 131 2904 24463
intro 24464
dne 24465
mp 24205 2904 24466
intro 24467
gen 24468
mp 146 2904 24469
intro 24470
dne 24471
intro 24472
intro 24473
gen 24474
gen 24475
gen 24476
gen 24477
mp 173 24200 24478
intro 24479
+ 13656 1
= 24481 148
imp 24482 89
all 24483
imp 24484 89
+ 1688 1
= 24486 13656
imp 24487 89
all 24488
imp 24489 89
+ 13656 8
= 24491 148
spec 24488 8 2904
+ 1688 18
= 24494 6567
+ 17123 1
= 24494 24496
= 24494 1
+ 5 5919
+ 1 24499
+ 1369 128
+ 17123 5977
= 1 24502
= 24502 1
+ 24241 6567
+ 24243 23583
= 24506 1
+ 1 5919
+ 5 24508
spec 32 5919 17579
+ 338 6567
+ 5 24511
+ 311 23583
+ 17 24513
= 24514 25
= 24513 1
+ 1 13656
+ 5 1688
= 24518 8
spec 11592 127 11593
refl 24517
law 24521
subst 24519 13656 5919 24520 24522
+ 291 8
+ 5 11717
= 24524 24525
all 24526
spec 34 338 2904
spec 24527 1 24528
spec 11484 127 24529
subst 24516 24517 24508 24523 24530
refl 24512
law 24532
subst 24515 24511 24508 24531 24533
+ 24243 1
+ 17 10390
= 24535 24536
spec 17229 338 17230
spec 24537 6567 24538
subst 24507 24512 24509 24534 24539
subst 24507 24509 24500 24510 24540
+ 24241 128
+ 24243 5977
= 24543 24535
refl 24542
law 24545
subst 24544 128 6567 23657 24546
+ 1 5977
= 24502 24548
refl 24501
law 24550
subst 24549 1369 24241 24339 24551
subst 24504 24542 24505 24547 24552
subst 24504 24505 24500 24541 24553
subst 24503 24501 24500 24554 24551
+ 5919 13
+ 142 311
+ 24557 11933
= 24558 1
+ 1 24241
+ 127 24560
+ 5 24243
+ 142 24562
= 24563 1
+ 127 24241
+ 1 24565
+ 142 24243
+ 5 24567
= 24568 8
+ 142 25
= 24570 24153
spec 17715 5 17716
spec 24571 338 24572
refl 24566
law 24574
subst 24569 24565 24499 24573 24575
spec 5938 24241 17723
subst 24564 24566 24500 24576 24577
+ 338 13
+ 127 24579
+ 311 11933
+ 142 24581
= 24582 143
= 24581 1
+ 1 1369
+ 5 17123
= 24586 8
refl 24585
law 24588
subst 24587 1369 24241 24339 24589
spec 11484 5 24529
subst 24584 24585 24560 24590 24591
refl 24580
law 24593
subst 24583 24579 24560 24592 24594
+ 24557 1
+ 142 10390
= 24596 24597
= 11998 17712
all 24599
spec 23 127 2904
spec 24600 338 24601
spec 24598 13 24602
subst 24559 24580 24561 24595 24603
subst 24559 24561 24500 24578 24604
+ 5919 8
+ 24557 18
= 24607 24596
refl 24606
law 24609
subst 24608 8 13 11955 24610
+ 1 18
= 24494 24612
refl 24491
law 24614
subst 24613 13656 5919 24520 24615
subst 24498 24606 24556 24611 24616
subst 24498 24556 24500 24605 24617
subst 24498 24500 24501 24555 24618
subst 24497 128 17 24232 24619
subst 24495 1369 142 24222 24620
mp 24492 24493 24621
intro 24622
mp 24490 2904 24623
intro 24624
gen 24625
mp 131 2904 24626
intro 24627
dne 24628
mp 24485 2904 24629
intro 24630
gen 24631
mp 146 2904 24632
intro 24633
dne 24634
intro 24635
intro 24636
gen 24637
gen 24638
gen 24639
gen 24640
mp 160 24480 24641
intro 24642
= 5936 17
spec 10387 8 2904
+ 338 18
= 24646 1
= 24646 13
= 1 15550
subst 24649 5977 127 2904 15684
refl 127
law 24651
subst 2244 127 5977 24650 24652
+ 1 23583
+ 15550 5
= 1 24655
= 24655 1
+ 15848 5
= 24658 1
+ 5 5946
spec 32 142 17579
+ 17 1369
= 24662 25
spec 6013 1 6014
refl 5937
law 24665
subst 24663 143 5946 24664 24666
+ 15848 1
+ 17 6011
= 24668 24669
spec 17229 142 17230
spec 24670 1 24671
subst 24659 5937 24660 24667 24672
subst 24659 24660 24654 24661 24673
= 24655 13
spec 6013 5 6014
refl 5978
law 24677
subst 24675 5977 23583 24676 24678
subst 24657 24174 24654 24674 24679
subst 24656 5978 24654 24680 24678
+ 142 13
+ 338 11933
= 24683 1
+ 5 15550
= 24685 8
refl 24548
law 24687
subst 24686 5977 23583 24676 24688
spec 11485 1 11486
spec 17714 5 24690
subst 24684 24548 24654 24689 24691
= 24646 6011
refl 5936
law 24694
subst 24693 8 13 11955 24695
subst 24647 24682 24654 24692 24696
subst 24647 24654 5978 24681 24697
subst 24648 5977 127 24653 24698
subst 24647 128 17 24232 24699
mp 24644 24645 24700
intro 24701
mp 10389 2904 24702
intro 24703
gen 24704
mp 131 2904 24705
intro 24706
dne 24707
mp 16801 2904 24708
intro 24709
gen 24710
mp 131 2904 24711
intro 24712
dne 24713
intro 24714
intro 24715
gen 24716
gen 24717
gen 24718
mp 141 24643 24719
intro 24720
= 6232 1
spec 121 0 2904
= 5006 1
subst 24724 5 1 2904 6234
mp 24722 24723 24725
intro 24726
intro 24727
gen 24728
gen 24729
mp 126 24721 24730
intro 24731
= 8119 208
spec 115 51 2904
= 1 6
subst 24735 208 384 19796 23970
subst 19782 384 208 24736 19780
mp 24733 24734 24737
intro 24738
gen 24739
mp 118 24732 24740
intro 24741
spec 110 1 2904
mp 3 24743 10075
intro 24744
gen 24745
mp 113 24742 24746
intro 24747
= 14372 1
spec 105 0 2904
mp 24749 24750 19786
intro 24751
gen 24752
mp 108 24748 24753
intro 24754
* 1 0
= 24756 0
spec 100 0 2904
mul0 1
law 24759
mp 24757 24758 24760
intro 24761
gen 24762
mp 103 24755 24763
intro 24764
spec 95 1 2904
mp 56 24766 14117
intro 24767
gen 24768
mp 98 24765 24769
intro 24770
spec 90 51 2904
mp 53 24772 17381
intro 24773
gen 24774
mp 93 24771 24775
intro 24776
* 69 208
* 17 236
= 24778 24779
imp 84 24780
all 24781
* 59 0
* 5 24756
= 24783 24784
ind 84
* 69 0
= 24787 1
= 6148 70
= 1 10666
refl 24756
law 24791
subst 24790 24756 0 24760 24792
refl 10666
law 24794
subst 24789 0 24756 24793 24795
= 1 6148
mul0 5
law 24798
subst 24797 10666 0 24799 24795
subst 5107 10666 24784 24796 24800
mul0 59
law 24802
subst 24788 0 24784 24801 24803
mp 24785 24786 24804
* 367 6
= 24806 1
+ 82 69
* 367 5
+ 24809 367
= 24810 1
+ 83 69
+ 20437 367
= 24813 1
+ 59 5
* 17 24815
+ 69 17
* 127 24817
= 24818 271
= 1 23557
mulS 5 1
law 24821
refl 236
law 24823
subst 24820 236 24815 24822 24824
refl 24816
law 24826
subst 24819 24815 236 24825 24827
= 1 24818
* 127 1751
+ 20437 271
= 24830 24831
spec 7659 59 7660
spec 24832 5 24833
subst 24829 24816 24812 24834 24827
subst 24814 24816 24779 24828 24835
= 24810 19546
refl 24808
law 24838
subst 24837 82 83 2904 24839
subst 24811 24812 24779 24836 24840
mulS 69 1
law 24842
subst 24807 24808 24779 24841 24843
intro 24844
gen 24845
mp 24782 24805 24846
gen 24847
gen 24848
mp 87 24777 24849
intro 24850
* 11965 5
= 24852 1
* 1 18
* 5 11965
= 24855 1
+ 5349 64
+ 6070 8647
= 24858 1
+ 70 64
+ 163 8647
= 24861 9825
spec 66 1 2904
spec 65 5 24863
refl 24860
law 24865
subst 24862 64 59 24864 24866
= 24858 23633
spec 65 17 24863
refl 24857
law 24870
subst 24868 5349 70 24869 24871
subst 24859 24860 77 24867 24872
* 5 128
+ 6070 59
= 24874 24875
spec 73 17 17373
spec 24876 5 24877
subst 24856 24857 77 24873 24878
* 11965 1
* 1 11965
= 24880 24881
spec 66 18 2904
spec 24882 1 24883
subst 24853 24854 77 24879 24884
gen 24885
gen 24886
gen 24887
mp 81 24851 24888
intro 24889
* 17 23757
+ 69 235
= 24891 24892
imp 72 24893
all 24894
* 5 14372
+ 59 10666
= 24896 24897
ind 72
* 17 6232
= 24900 1
= 69 1
+ 59 0
+ 69 0
= 24904 1751
refl 24903
law 24906
subst 24905 0 10666 24800 24907
= 1 24904
add0 59
law 24910
subst 24909 24903 59 24911 24907
subst 24902 24903 24897 24908 24912
= 24900 70
refl 24896
law 24915
subst 24914 14372 1 19786 24916
subst 24901 59 24897 24913 24917
mp 24898 24899 24918
* 127 23772
= 24920 1
* 17 9
* 127 23770
= 24923 1
+ 68 17
* 127 18
+ 24926 127
= 24927 1
+ 71 17
+ 367 163
+ 24930 127
= 24931 1
+ 70 17
+ 69 24933
+ 163 127
+ 367 24935
= 24936 1947
mulS 17 1
law 24938
subst 23479 235 24933 24939 23481
refl 24934
law 24941
subst 24937 24933 235 24940 24942
+ 24930 1
+ 367 9825
= 24944 24945
+ 10128 1
+ 1978 8
= 24947 24948
all 24949
spec 23 69 2904
spec 24950 70 24951
spec 24946 17 24952
subst 24932 24934 24892 24943 24953
= 24927 6567
refl 24925
law 24956
subst 24955 68 71 2904 24957
subst 24928 24929 24892 24954 24958
mulS 17 8
law 24960
subst 24924 24925 24892 24959 24961
= 24920 271
refl 24891
law 24964
subst 24963 23757 9 23775 24965
subst 24921 24922 24892 24962 24966
intro 24967
gen 24968
mp 24895 24919 24969
gen 24970
gen 24971
mp 75 24890 24972
intro 24973
= 236 22290
imp 65 24975
all 24976
= 24756 48
ind 65
= 10666 1
subst 14030 48 0 14029 14032
subst 24980 0 48 24981 24760
mp 24978 24979 24982
= 23557 1
= 24817 1
+ 64 5
* 6 17
= 1 24987
spec 62 1 2904
spec 61 5 24989
refl 22290
law 24991
subst 24988 22290 24986 24990 24992
= 24817 42
refl 24815
law 24995
subst 24994 59 64 2904 24996
subst 24985 24986 22290 24993 24997
subst 24984 24815 22290 24998 24822
intro 24999
gen 25000
mp 24977 24983 25001
gen 25002
mp 67 24974 25003
intro 25004
* 6 208
+ 236 208
= 25006 25007
imp 61 25008
all 25009
+ 24756 0
= 22425 25011
ind 61
= 22429 1
+ 10666 0
= 1 25015
add0 24756
law 25017
refl 25011
law 25019
subst 25016 25011 24756 25018 25020
subst 5107 24756 25011 25021 24793
subst 25014 0 25011 25022 22433
mp 25012 25013 25023
* 183 6
= 25025 1
+ 10419 183
= 25027 1
+ 60 6
+ 69 5
+ 25030 183
= 25031 1
+ 60 5
s 25033
+ 25030 17
s 25035
= 25036 1
+ 24815 1
s 25038
+ 24817 5
s 25040
= 25041 1
+ 24815 208
+ 24817 6
= 25044 23995
refl 25043
law 25046
subst 25045 24815 236 24825 25047
= 1 25044
addS 24815 1
law 25050
subst 25049 25043 25039 25051 25047
subst 25042 25043 25007 25048 25052
= 25036 208
+ 25030 1
+ 1751 5
= 25055 25056
+ 1352 1
+ 1947 5
= 25058 25059
all 25060
spec 29 59 2904
spec 25061 1 25062
spec 25057 5 25063
refl 25034
law 25065
subst 25054 25033 25038 25064 25066
subst 25037 25039 25007 25053 25067
addS 60 5
law 25069
subst 25032 25034 25007 25068 25070
= 25027 23999
subst 25072 58 60 2904 22553
subst 25028 25029 25007 25071 25073
mulS 6 1
law 25075
subst 25026 22551 25007 25074 25076
intro 25077
gen 25078
mp 25010 25024 25079
gen 25080
mp 63 25005 25081
intro 25082
* 51 208
= 25084 208
imp 56 25085
all 25086
* 51 0
= 25088 0
ind 56
mul0 51
law 25091
mp 25089 25090 25092
* 51 6
= 25094 1
+ 55 51
+ 276 51
= 25097 1
+ 55 0
s 25099
+ 276 0
s 25101
= 25102 1
s 55
= 277 208
refl 25104
law 25106
subst 25105 55 1 2904 25107
= 25102 208
add0 55
law 25110
refl 25100
law 25112
subst 25109 25099 55 25111 25113
subst 25103 25104 208 25108 25114
addS 55 0
law 25116
subst 25098 25100 208 25115 25117
mulS 51 1
law 25119
subst 25095 25096 208 25118 25120
intro 25121
gen 25122
mp 25087 25093 25123
mp 57 25083 25124
intro 25125
= 17321 1
+ 24756 1
+ 10666 5
= 25129 1
= 25129 13
refl 25128
law 25132
subst 25131 24756 0 24760 25133
subst 25130 2 1 10075 25134
mulS 1 0
law 25136
subst 25127 25128 1 25135 25137
gen 25138
mp 54 25126 25139
intro 25140
* 0 208
= 25142 0
imp 49 25143
all 25144
* 0 0
= 25146 0
ind 49
mul0 0
law 25149
mp 25147 25148 25150
* 0 6
= 25152 1
+ 48 0
+ 10078 0
= 25155 1
add0 48
law 25157
subst 25156 48 0 2904 25158
mulS 0 1
law 25160
subst 25153 25154 0 25159 25161
intro 25162
gen 25163
mp 25145 25151 25164
mp 50 25141 25165
intro 25166
= 128 25
imp 25168 21702
= 143 8
imp 25170 10147
all 25171
spec 40 17 2904
spec 25172 5 25173
spec 25169 1 25174
= 150 1
= 11493 1
spec 14 5 19779
subst 25177 13 8 25178 2904
subst 25176 42 8 25179 11525
mp 36 25175 25180
intro 25181
gen 25182
gen 25183
gen 25184
mp 47 25167 25185
intro 25186
+ 17 208
= 25188 23757
imp 25189 37
imp 38 25190
all 25191
= 6232 14372
imp 25193 119
ind 38
subst 24724 14372 1 19786 2904
subst 1994 6232 1 25196 24011
intro 25197
mp 25194 25195 25198
= 24047 9
inj 25 8
law 25201
+ 127 6
= 25203 1
subst 25204 23757 9 23775 2904
= 1 25203
addS 17 1
law 25207
refl 25188
law 25209
subst 25206 25188 24047 25208 25210
subst 24050 25188 9 25205 25211
mp 25200 25202 25212
mp 36 2904 25213
intro 25214
intro 25215
gen 25216
mp 25192 25199 25217
gen 25218
gen 25219
mp 41 25187 25220
intro 25221
+ 127 18
= 25223 1
+ 11965 5
= 25225 1
+ 11933 1
+ 2348 1
= 25228 17966
spec 17229 17 17230
spec 25229 1 25230
= 25225 13
spec 6568 5 6569
refl 19
law 25234
subst 25232 18 11933 25233 25235
subst 25226 25227 31 25231 25236
= 1 25225
+ 11965 1
= 25239 17965
spec 5980 5 5981
spec 25240 1 25241
subst 25238 19 20 25242 25235
subst 25224 19 31 25237 25243
gen 25244
gen 25245
gen 25246
mp 35 25222 25247
intro 25248
+ 17 13
+ 150 17
= 1 25251
spec 5980 1 5981
spec 17228 5 25253
refl 26
law 25255
subst 25252 26 25250 25254 25256
= 25223 128
refl 20
law 25259
subst 25258 8 13 11955 25260
subst 25224 25250 26 25257 25261
subst 25226 20 26 25262 25242
gen 25263
gen 25264
gen 25265
mp 30 25249 25266
intro 25267
+ 18 208
+ 17 23757
= 25269 25270
imp 21 25271
all 25272
+ 8 0
+ 5 14372
= 25274 25275
ind 21
+ 18 0
= 25278 1
= 18 25
= 1 6232
refl 14372
law 25282
subst 25281 14372 1 19786 25283
refl 8
law 25285
subst 25280 1 14372 25284 25286
add0 8
law 25288
subst 25279 8 25275 25287 25289
mp 25276 25277 25290
+ 11965 6
= 25292 1
s 19
s 25225
= 25295 1
s 20
s 25223
= 25298 1
+ 17 9
+ 127 23770
= 25301 128
refl 25300
law 25303
subst 25302 9 23757 23778 25304
= 1 25301
addS 17 8
law 25307
subst 25306 25300 25297 25308 25304
subst 25299 25300 25270 25305 25309
= 25295 208
refl 25294
law 25312
subst 25311 19 20 2904 25313
subst 25296 25297 25270 25310 25314
addS 18 1
law 25316
subst 25293 25294 25270 25315 25317
intro 25318
gen 25319
mp 25273 25291 25320
gen 25321
gen 25322
mp 24 25268 25323
intro 25324
= 23757 19729
imp 14 25326
all 25327
= 14372 2
ind 14
= 1 11988
refl 2
law 25332
subst 25331 2 1 10075 25333
subst 24722 1 2 25334 19786
mp 25329 25330 25335
s 13
= 1 19732
spec 11 1 2904
spec 10 5 25339
subst 25338 19729 25337 25340 19798
= 23770 208
refl 9
law 25343
subst 25342 8 13 2904 25344
subst 23771 25337 19729 25341 25345
subst 24007 9 19729 25346 23775
intro 25347
gen 25348
mp 25328 25336 25349
gen 25350
mp 16 25325 25351
intro 25352
+ 6 208
s 23757
= 25354 25355
imp 10 25356
all 25357
+ 208 0
= 25359 19783
ind 10
+ 6 0
= 25362 1
subst 23948 1 14372 25284 23970
add0 208
law 25365
subst 25363 208 19783 25364 25366
mp 25360 25361 25367
+ 183 6
= 25369 1
s 7
s 19735
= 25372 1
s 9
s 23770
= 25375 208
refl 25374
law 25377
subst 25376 9 23757 23778 25378
= 25372 208
refl 25371
law 25381
subst 25380 7 9 2904 25382
subst 25373 25374 25355 25379 25383
addS 6 1
law 25385
subst 25370 25371 25355 25384 25386
intro 25387
gen 25388
mp 25358 25368 25389
gen 25390
mp 12 25353 25391
intro 25392
+ 0 208
= 25394 208
imp 3 25395
all 25396
+ 0 0
= 25398 0
ind 3
add0 0
law 25401
mp 25399 25400 25402
+ 0 6
= 25404 1
s 2
s 11988
= 25407 208
refl 25406
law 25409
subst 25408 2 1 2904 25410
addS 0 1
law 25412
subst 25405 25406 208 25411 25413
intro 25414
gen 25415
mp 25397 25403 25416
mp 4 25393 25417"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ 0) + (n0 * n1)) + (((n0 * n0) * n1) * n3))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 * n4)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = n2) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n1 = (n3 * n4)) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n3 * n6)) = ((Nat.succ 0) + (n3 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n3 * n6)) = ((Nat.succ 0) + (n3 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0)) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (n2 = (((Nat.succ 0) + (n0 * n1)) + (((n0 * n0) * n1) * n3))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n4 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n4 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 * n4))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, (((n3 * n4) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n3 * n4) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n2 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (n2 = n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = n2) → False) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) ∧ ((n1 = (n3 * n4)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n3 * n6)) = ((Nat.succ 0) + (n3 * n7))))))) → (∃ n5 : Nat, ((n2 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n3 * n6)) = ((Nat.succ 0) + (n3 * n7))))))))))))))))))))) :=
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
