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
  peanis_table% "v n5
s 0
s 1
v n0
+ 2 3
v n4
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n2
z
= 12 13
imp 11 14
+ 6 3
= 16 1
imp 17 8
all 18
imp 19 8
v n7
s 21
v n3
+ 22 23
v n8
s 25
= 24 26
s 13
s 28
+ 29 3
v n1
* 28 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
* 3 33
+ 38 28
= 12 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 37 44
imp 45 8
s 12
+ 47 3
v n13
s 49
= 48 50
imp 51 8
all 52
imp 53 8
s 31
+ 55 3
* 47 23
s 57
= 56 58
imp 59 8
all 60
imp 61 8
* 3 58
+ 63 31
= 5 64
imp 65 8
all 66
imp 67 8
imp 68 8
imp 62 69
imp 70 8
* 47 31
s 72
+ 73 3
s 47
* 75 23
s 76
= 74 77
imp 78 8
all 79
imp 80 8
* 3 77
+ 82 72
= 5 83
imp 84 8
all 85
imp 86 8
imp 87 8
imp 81 88
imp 89 8
imp 71 90
imp 54 91
all 92
all 93
+ 1 3
v n11
s 96
s 97
* 98 31
s 99
= 95 100
imp 101 8
all 102
imp 103 8
* 3 100
+ 105 0
= 12 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 104 111
imp 112 8
imp 113 8
imp 94 114
imp 115 8
imp 116 8
imp 46 117
imp 118 8
imp 119 8
all 120
imp 121 8
imp 122 8
all 123
imp 124 8
v n12
s 126
= 48 127
imp 128 8
all 129
imp 130 8
imp 131 91
all 132
all 133
v n10
s 135
s 136
* 137 31
s 138
= 16 139
imp 140 8
all 141
imp 142 8
* 3 139
+ 144 5
= 12 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 143 150
imp 151 8
imp 152 8
imp 134 153
imp 154 8
imp 155 8
imp 46 156
imp 157 8
imp 158 8
all 159
imp 160 8
imp 161 8
all 162
imp 163 8
= 48 25
imp 165 8
all 166
imp 167 8
imp 168 91
all 169
all 170
s 23
+ 172 3
v n6
s 174
* 175 31
s 176
= 173 177
imp 178 8
all 179
imp 180 8
* 3 177
+ 182 23
= 12 183
imp 184 8
all 185
imp 186 8
imp 187 8
imp 181 188
imp 189 8
imp 190 8
imp 171 191
imp 192 8
imp 193 8
imp 46 194
imp 195 8
imp 196 8
all 197
imp 198 8
imp 199 8
all 200
imp 201 8
* 31 3
* 203 174
= 204 12
imp 205 8
imp 202 206
imp 207 8
imp 208 8
imp 164 209
imp 210 8
imp 211 8
imp 125 212
imp 213 8
imp 214 8
imp 27 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 20 229
imp 230 8
imp 15 231
imp 232 8
= 95 5
imp 234 8
all 235
imp 236 8
= 31 13
imp 237 238
+ 5 3
= 240 0
imp 241 8
all 242
imp 243 8
+ 21 23
= 245 25
= 48 49
imp 247 8
all 248
imp 249 8
imp 250 91
all 251
all 252
* 97 31
s 254
= 95 255
imp 256 8
all 257
imp 258 8
* 3 255
+ 260 0
= 12 261
imp 262 8
all 263
imp 264 8
imp 265 8
imp 259 266
imp 267 8
imp 268 8
imp 253 269
imp 270 8
imp 271 8
imp 46 272
imp 273 8
imp 274 8
all 275
imp 276 8
imp 277 8
all 278
imp 279 8
= 48 126
imp 281 8
all 282
imp 283 8
imp 284 91
all 285
all 286
* 136 31
s 288
= 16 289
imp 290 8
all 291
imp 292 8
* 3 289
+ 294 5
= 12 295
imp 296 8
all 297
imp 298 8
imp 299 8
imp 293 300
imp 301 8
imp 302 8
imp 287 303
imp 304 8
imp 305 8
imp 46 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
* 203 0
= 315 12
imp 316 8
imp 202 317
imp 318 8
imp 319 8
imp 314 320
imp 321 8
imp 322 8
imp 280 323
imp 324 8
imp 325 8
imp 246 326
imp 327 8
imp 328 8
all 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 244 340
imp 341 8
imp 239 342
imp 343 8
= 95 6
imp 345 8
all 346
imp 347 8
= 3 13
imp 348 349
= 16 0
imp 351 8
all 352
imp 353 8
= 24 25
* 203 5
= 356 12
imp 357 8
imp 202 358
imp 359 8
imp 360 8
imp 164 361
imp 362 8
imp 363 8
imp 280 364
imp 365 8
imp 366 8
imp 355 367
imp 368 8
imp 369 8
all 370
imp 371 8
imp 372 8
all 373
imp 374 8
imp 375 8
all 376
imp 377 8
imp 378 8
all 379
imp 380 8
imp 354 381
imp 382 8
imp 350 383
imp 384 8
+ 31 3
= 12 386
imp 385 387
imp 344 388
imp 233 389
all 390
all 391
all 392
all 393
all 394
s 26
+ 396 3
= 397 175
imp 398 8
all 399
imp 400 8
imp 401 238
+ 175 3
= 403 26
imp 404 8
all 405
imp 406 8
v n9
s 408
+ 409 23
= 410 97
v n16
s 412
= 48 413
imp 414 8
all 415
imp 416 8
imp 417 91
all 418
all 419
v n14
s 421
s 422
* 423 31
s 424
= 95 425
imp 426 8
all 427
imp 428 8
* 3 425
+ 430 0
= 12 431
imp 432 8
all 433
imp 434 8
imp 435 8
imp 429 436
imp 437 8
imp 438 8
imp 420 439
imp 440 8
imp 441 8
imp 46 442
imp 443 8
imp 444 8
all 445
imp 446 8
imp 447 8
all 448
imp 449 8
= 48 422
imp 451 8
all 452
imp 453 8
imp 454 91
all 455
all 456
s 127
* 458 31
s 459
= 16 460
imp 461 8
all 462
imp 463 8
* 3 460
+ 465 5
= 12 466
imp 467 8
all 468
imp 469 8
imp 470 8
imp 464 471
imp 472 8
imp 473 8
imp 457 474
imp 475 8
imp 476 8
imp 46 477
imp 478 8
imp 479 8
all 480
imp 481 8
imp 482 8
all 483
imp 484 8
imp 485 320
imp 486 8
imp 487 8
imp 450 488
imp 489 8
imp 490 8
imp 411 491
imp 492 8
imp 493 8
all 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 499 8
all 500
imp 501 8
imp 502 8
all 503
imp 504 8
imp 407 505
imp 506 8
imp 402 507
imp 508 8
= 48 136
imp 510 8
all 511
imp 512 8
* 31 96
s 514
+ 515 3
= 516 77
imp 517 8
all 518
imp 519 8
+ 82 514
= 5 521
imp 522 8
all 523
imp 524 8
imp 525 8
imp 520 526
imp 527 8
imp 71 528
imp 513 529
all 530
all 531
* 396 31
s 533
= 173 534
imp 535 8
all 536
imp 537 8
* 3 534
+ 539 23
= 12 540
imp 541 8
all 542
imp 543 8
imp 544 8
imp 538 545
imp 546 8
imp 547 8
imp 532 548
imp 549 8
imp 550 8
imp 46 551
imp 552 8
imp 553 8
all 554
imp 555 8
imp 556 8
all 557
imp 558 8
= 5 203
imp 560 8
imp 559 561
imp 562 8
imp 563 8
imp 509 564
imp 565 8
imp 566 8
all 567
imp 568 8
imp 569 8
all 570
imp 571 8
+ 26 3
= 573 175
imp 574 8
all 575
imp 576 8
imp 577 238
= 403 25
imp 579 8
all 580
imp 581 8
= 410 96
= 48 412
imp 584 8
all 585
imp 586 8
imp 587 91
all 588
all 589
* 422 31
s 591
= 95 592
imp 593 8
all 594
imp 595 8
* 3 592
+ 597 0
= 12 598
imp 599 8
all 600
imp 601 8
imp 602 8
imp 596 603
imp 604 8
imp 605 8
imp 590 606
imp 607 8
imp 608 8
imp 46 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 614 8
all 615
imp 616 8
imp 617 488
imp 618 8
imp 619 8
imp 583 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 8
all 626
imp 627 8
imp 628 8
all 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 582 634
imp 635 8
imp 578 636
imp 637 8
= 23 203
imp 639 8
imp 559 640
imp 641 8
imp 642 8
imp 638 643
imp 644 8
imp 645 8
all 646
imp 647 8
imp 648 8
all 649
imp 650 8
= 573 174
imp 652 8
all 653
imp 654 8
imp 655 238
+ 174 3
= 657 25
imp 658 8
all 659
imp 660 8
+ 408 23
= 662 96
= 48 421
imp 664 8
all 665
imp 666 8
imp 667 91
all 668
all 669
* 127 31
s 671
= 16 672
imp 673 8
all 674
imp 675 8
* 3 672
+ 677 5
= 12 678
imp 679 8
all 680
imp 681 8
imp 682 8
imp 676 683
imp 684 8
imp 685 8
imp 670 686
imp 687 8
imp 688 8
imp 46 689
imp 690 8
imp 691 8
all 692
imp 693 8
imp 694 8
all 695
imp 696 8
imp 697 320
imp 698 8
imp 699 8
imp 617 700
imp 701 8
imp 702 8
imp 663 703
imp 704 8
imp 705 8
all 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 661 717
imp 718 8
imp 656 719
imp 720 8
= 48 135
imp 722 8
all 723
imp 724 8
imp 725 529
all 726
all 727
* 26 31
s 729
= 173 730
imp 731 8
all 732
imp 733 8
* 3 730
+ 735 23
= 12 736
imp 737 8
all 738
imp 739 8
imp 740 8
imp 734 741
imp 742 8
imp 743 8
imp 728 744
imp 745 8
imp 746 8
imp 46 747
imp 748 8
imp 749 8
all 750
imp 751 8
imp 752 8
all 753
imp 754 8
= 12 203
imp 756 8
imp 755 757
imp 758 8
imp 759 8
imp 721 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 765 8
all 766
imp 767 8
* 5 3
+ 31 769
= 12 770
imp 768 771
imp 651 772
imp 572 773
all 774
all 775
all 776
all 777
all 778
all 779
imp 395 780"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
v n5
s 216
s 217
+ 218 1
s 127
= 219 220
imp 221 89
all 222
imp 223 89
= 17 0
imp 224 225
+ 220 1
= 227 217
imp 228 89
all 229
imp 230 89
v n7
s 232
+ 233 112
v n8
s 235
= 234 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
v n13
s 255
= 169 256
imp 257 89
all 258
imp 259 89
* 168 112
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 127 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 168 5
s 276
+ 277 1
s 168
* 279 112
s 280
= 278 281
imp 282 89
all 283
imp 284 89
* 1 281
+ 286 276
= 127 287
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
imp 275 294
imp 260 295
all 296
all 297
+ 217 1
v n11
s 300
s 301
* 302 5
s 303
= 299 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 216
= 17 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
imp 317 89
imp 298 318
imp 319 89
imp 320 89
imp 254 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
v n12
s 330
= 169 331
imp 332 89
all 333
imp 334 89
imp 335 295
all 336
all 337
v n10
s 339
s 340
* 341 5
s 342
= 227 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 127
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
imp 356 89
imp 338 357
imp 358 89
imp 359 89
imp 254 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
= 169 235
imp 369 89
all 370
imp 371 89
imp 372 295
all 373
all 374
s 112
+ 376 1
v n6
s 378
* 379 5
s 380
= 377 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 112
= 17 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
imp 394 89
imp 375 395
imp 396 89
imp 397 89
imp 254 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 403 89
all 404
imp 405 89
* 59 378
= 407 17
imp 408 89
imp 406 409
imp 410 89
imp 411 89
imp 368 412
imp 413 89
imp 414 89
imp 329 415
imp 416 89
imp 417 89
imp 237 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 231 432
imp 433 89
imp 226 434
imp 435 89
= 299 127
imp 437 89
all 438
imp 439 89
= 5 0
imp 440 441
= 128 216
imp 443 89
all 444
imp 445 89
+ 232 112
= 447 235
= 169 255
imp 449 89
all 450
imp 451 89
imp 452 295
all 453
all 454
* 301 5
s 456
= 299 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 216
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
imp 455 471
imp 472 89
imp 473 89
imp 254 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
= 169 330
imp 483 89
all 484
imp 485 89
imp 486 295
all 487
all 488
* 340 5
s 490
= 227 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 127
= 17 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 504 89
imp 489 505
imp 506 89
imp 507 89
imp 254 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
* 59 216
= 517 17
imp 518 89
imp 406 519
imp 520 89
imp 521 89
imp 516 522
imp 523 89
imp 524 89
imp 482 525
imp 526 89
imp 527 89
imp 448 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 446 542
imp 543 89
imp 442 544
imp 545 89
= 299 220
imp 547 89
all 548
imp 549 89
imp 550 191
= 227 216
imp 552 89
all 553
imp 554 89
= 234 235
* 59 127
= 557 17
imp 558 89
imp 406 559
imp 560 89
imp 561 89
imp 368 562
imp 563 89
imp 564 89
imp 482 565
imp 566 89
imp 567 89
imp 556 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
imp 555 582
imp 583 89
imp 551 584
imp 585 89
= 17 8
imp 586 587
imp 546 588
imp 436 589
all 590
all 591
all 592
all 593
all 594
imp 595 590
all 596
all 597
all 598
all 599
all 600
= 7 17
imp 602 89
all 603
imp 604 89
imp 200 605
all 606
all 607
* 220 5
+ 609 112
= 610 216
* 220 1
+ 612 17
= 613 216
imp 614 204
imp 611 615
imp 231 616
all 617
all 618
all 619
all 620
all 621
all 622
= 169 376
imp 624 89
all 625
imp 626 89
* 376 1
+ 628 17
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 627 634
imp 635 89
= 7 376
imp 637 89
all 638
imp 639 89
+ 628 5
= 641 127
imp 642 89
all 643
imp 644 89
imp 645 89
imp 640 646
imp 647 89
imp 648 104
imp 636 649
all 650
all 651
all 652
all 653
* 262 1
+ 655 5
= 656 127
imp 657 89
all 658
imp 659 89
imp 660 89
imp 266 661
imp 662 89
imp 275 663
all 664
all 665
all 666
all 667
* 376 127
s 669
= 169 670
imp 671 89
all 672
imp 673 89
* 1 670
+ 675 17
= 216 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 674 681
imp 682 89
= 7 670
imp 684 89
all 685
imp 686 89
+ 675 5
= 216 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 683 696
all 697
all 698
all 699
all 700
all 701
= 169 0
imp 703 89
all 704
imp 705 89
* 5 378
s 707
+ 708 1
= 709 281
imp 710 89
all 711
imp 712 89
+ 286 707
= 127 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 713 719
imp 720 89
imp 275 721
imp 706 722
all 723
all 724
= 377 241
imp 726 89
all 727
imp 728 89
+ 246 112
= 17 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 729 735
imp 736 89
imp 737 89
imp 725 738
imp 739 89
imp 740 89
imp 254 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
= 1 51
imp 749 750
all 751
all 752
+ 51 1
= 754 6
imp 755 89
all 756
imp 757 89
all 758
= 641 17
imp 760 89
all 761
imp 762 89
imp 763 89
imp 640 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
imp 663 275
all 772
all 773
all 774
all 775
imp 275 89
all 777
imp 778 89
all 779
all 780
all 781
= 169 379
imp 783 89
all 784
imp 785 89
* 5 232
s 787
+ 788 1
= 789 281
imp 790 89
all 791
imp 792 89
+ 286 787
= 127 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 793 799
imp 800 89
imp 275 801
imp 786 802
all 803
all 804
s 220
* 806 5
s 807
= 377 808
imp 809 89
all 810
imp 811 89
* 1 808
+ 813 112
= 17 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 812 819
imp 820 89
imp 821 89
imp 805 822
imp 823 89
imp 824 89
imp 254 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
= 169 232
imp 834 89
all 835
imp 836 89
* 5 235
s 838
+ 839 1
= 840 281
imp 841 89
all 842
imp 843 89
+ 286 838
= 127 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 275 852
imp 837 853
all 854
all 855
* 217 5
s 857
= 377 858
imp 859 89
all 860
imp 861 89
* 1 858
+ 863 112
= 17 864
imp 865 89
all 866
imp 867 89
imp 868 89
imp 862 869
imp 870 89
imp 871 89
imp 856 872
imp 873 89
imp 874 89
imp 254 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
* 1 112
= 5 884
imp 885 89
imp 883 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 833 891
all 892
all 893
all 894
= 227 858
imp 896 89
all 897
imp 898 89
+ 863 127
= 17 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 907 89
imp 856 908
imp 909 89
imp 910 89
imp 254 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 883 104
imp 919 920
all 921
all 922
all 923
all 924
= 754 17
imp 926 89
all 927
imp 928 89
= 754 5
imp 930 89
all 931
imp 932 89
= 754 69
imp 934 89
all 935
imp 936 89
imp 933 937
imp 929 938
all 939
all 940
* 112 1
= 942 17
imp 943 89
all 944
imp 945 89
= 942 69
imp 947 89
all 948
imp 949 89
imp 946 950
all 951
all 952
all 953
imp 173 108
all 955
all 956
= 25 69
imp 958 89
all 959
imp 960 89
imp 933 961
all 962
all 963
= 8 112
imp 965 89
all 966
imp 967 89
= 59 17
imp 969 89
all 970
imp 971 89
imp 968 972
imp 933 973
all 974
imp 121 89
imp 975 976
imp 977 89
imp 978 89
imp 933 979
imp 980 89
imp 981 89
all 982
imp 983 89
all 984
all 985
imp 933 197
all 987
* 5 5
* 5 989
s 990
= 58 991
imp 992 89
all 993
imp 994 89
imp 933 995
all 996
* 112 17
* 998 59
* 148 70
= 999 1000
all 1001
all 1002
all 1003
all 1004
= 754 127
imp 1006 89
all 1007
imp 1008 89
= 8 127
imp 1010 89
all 1011
imp 1012 89
= 59 216
imp 1014 89
all 1015
imp 1016 89
imp 1013 1017
imp 933 1018
all 1019
= 25 112
imp 1021 89
all 1022
imp 1023 89
* 168 216
s 1025
* 1026 5
* 376 216
s 1028
* 1029 1
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 605 1038
imp 1024 1039
imp 1020 1040
imp 1009 1041
all 1042
all 1043
all 1044
all 1045
s 70
* 5 1047
+ 1048 1
* 17 1049
s 1050
s 69
* 1052 1047
= 1051 1053
all 1054
all 1055
all 1056
= 59 112
imp 1058 89
all 1059
imp 1060 89
imp 204 1061
imp 933 1062
all 1063
= 7 112
imp 1065 89
all 1066
imp 1067 89
* 6 127
s 1069
* 1070 1
* 670 17
s 1072
= 1071 1073
imp 1074 89
all 1075
imp 1076 89
imp 1068 1077
all 1078
imp 1079 89
all 1080
imp 1081 89
imp 1064 1082
imp 929 1083
all 1084
all 1085
s 628
+ 998 5
* 1087 1088
+ 17 1089
* 1 1088
+ 1091 17
* 1092 376
+ 1093 5
= 1090 1094
all 1095
all 1096
all 1097
all 1098
* 670 1
= 1100 5
imp 1101 89
all 1102
imp 1103 89
+ 216 5
= 1105 676
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 674 1110
imp 1111 89
imp 1104 1112
imp 683 1113
all 1114
all 1115
all 1116
all 1117
all 1118
= 754 112
imp 1120 89
all 1121
imp 1122 89
= 59 127
imp 1124 89
all 1125
imp 1126 89
imp 968 1127
imp 933 1128
all 1129
= 5 676
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 674 1135
imp 1136 89
= 169 216
imp 1138 89
all 1139
imp 1140 89
* 168 378
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 5
= 232 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
= 112 1149
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1147 1161
imp 1162 89
imp 1156 1163
imp 1141 1164
all 1165
all 1166
imp 1167 89
imp 1137 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 968 1173
imp 1130 1174
imp 1123 1175
all 1176
all 1177
all 1178
all 1179
imp 275 1013
all 1181
all 1182
all 1183
all 1184
= 128 5
imp 1186 89
all 1187
imp 1188 89
* 168 127
s 1190
= 7 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 5
= 112 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1156 1204
imp 1141 1205
all 1206
all 1207
imp 1208 89
all 1209
imp 1210 89
imp 1189 1211
imp 975 1212
imp 933 1213
all 1214
all 1215
all 1216
all 1217
s 609
= 377 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 112
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
= 169 378
imp 1233 89
all 1234
imp 1235 89
* 168 232
s 1237
= 7 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 5
= 235 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
imp 1251 275
imp 1236 1252
all 1253
all 1254
imp 1255 89
imp 1232 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
all 1264
all 1265
all 1266
all 1267
* 168 235
s 1269
= 7 1270
imp 1271 89
all 1272
imp 1273 89
v n9
* 1 1270
+ 1276 5
= 1275 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1274 1282
imp 1283 89
imp 1284 1156
imp 1141 1285
all 1286
all 1287
= 169 112
imp 1289 89
all 1290
imp 1291 89
= 216 1197
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1195 1297
imp 1298 89
imp 1299 1156
imp 1292 1300
imp 1288 1301
all 1302
all 1303
all 1304
all 1305
all 1306
all 1307
all 1308
imp 1236 802
all 1310
all 1311
imp 1232 89
imp 1312 1313
imp 1314 89
imp 1315 89
imp 254 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
* 112 216
s 1325
+ 1326 1
= 1327 808
imp 1328 89
all 1329
imp 1330 89
+ 813 1325
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 805 1340
imp 1341 89
imp 1342 89
imp 254 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1324 1351
all 1352
all 1353
all 1354
= 169 233
imp 1356 89
all 1357
imp 1358 89
imp 1359 853
all 1360
all 1361
* 218 5
s 1363
= 377 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 112
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
imp 1377 89
imp 1362 1378
imp 1379 89
imp 1380 89
imp 254 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
* 5 112
= 1 1390
imp 1389 1391
imp 919 1392
all 1393
all 1394
all 1395
all 1396
s 236
+ 1398 1
= 1399 379
imp 1400 89
all 1401
imp 1402 89
imp 1403 441
+ 379 1
= 1405 236
imp 1406 89
all 1407
imp 1408 89
s 1275
+ 1410 112
= 1411 301
v n16
s 1413
= 169 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 295
all 1419
all 1420
v n14
s 1422
s 1423
* 1424 5
s 1425
= 299 1426
imp 1427 89
all 1428
imp 1429 89
* 1 1426
+ 1431 216
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
imp 1439 89
imp 1421 1440
imp 1441 89
imp 1442 89
imp 254 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 169 1423
imp 1452 89
all 1453
imp 1454 89
imp 1455 295
all 1456
all 1457
s 331
* 1459 5
s 1460
= 227 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 127
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
imp 1474 89
imp 1458 1475
imp 1476 89
imp 1477 89
imp 254 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 522
imp 1487 89
imp 1488 89
imp 1451 1489
imp 1490 89
imp 1491 89
imp 1412 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1409 1506
imp 1507 89
imp 1404 1508
imp 1509 89
= 169 340
imp 1511 89
all 1512
imp 1513 89
* 5 300
s 1515
+ 1516 1
= 1517 281
imp 1518 89
all 1519
imp 1520 89
+ 286 1515
= 127 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 275 1529
imp 1514 1530
all 1531
all 1532
* 1398 5
s 1534
= 377 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 112
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1533 1549
imp 1550 89
imp 1551 89
imp 254 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 127 59
imp 1561 89
imp 1560 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
+ 236 1
= 1574 379
imp 1575 89
all 1576
imp 1577 89
imp 1578 441
= 1405 235
imp 1580 89
all 1581
imp 1582 89
= 1411 300
= 169 1413
imp 1585 89
all 1586
imp 1587 89
imp 1588 295
all 1589
all 1590
* 1423 5
s 1592
= 299 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 216
= 17 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
imp 1606 89
imp 1591 1607
imp 1608 89
imp 1609 89
imp 254 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 1489
imp 1619 89
imp 1620 89
imp 1584 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1583 1635
imp 1636 89
imp 1579 1637
imp 1638 89
= 112 59
imp 1640 89
imp 1560 1641
imp 1642 89
imp 1643 89
imp 1639 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 1574 378
imp 1653 89
all 1654
imp 1655 89
imp 1656 441
+ 378 1
= 1658 235
imp 1659 89
all 1660
imp 1661 89
+ 1275 112
= 1663 300
= 169 1422
imp 1665 89
all 1666
imp 1667 89
imp 1668 295
all 1669
all 1670
* 331 5
s 1672
= 227 1673
imp 1674 89
all 1675
imp 1676 89
* 1 1673
+ 1678 127
= 17 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1677 1684
imp 1685 89
imp 1686 89
imp 1671 1687
imp 1688 89
imp 1689 89
imp 254 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 522
imp 1699 89
imp 1700 89
imp 1618 1701
imp 1702 89
imp 1703 89
imp 1664 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1662 1718
imp 1719 89
imp 1657 1720
imp 1721 89
= 169 339
imp 1723 89
all 1724
imp 1725 89
imp 1726 1530
all 1727
all 1728
* 236 5
s 1730
= 377 1731
imp 1732 89
all 1733
imp 1734 89
* 1 1731
+ 1736 112
= 17 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1735 1742
imp 1743 89
imp 1744 89
imp 1729 1745
imp 1746 89
imp 1747 89
imp 254 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
= 17 59
imp 1757 89
imp 1756 1758
imp 1759 89
imp 1760 89
imp 1722 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
* 127 1
+ 5 1770
= 17 1771
imp 1769 1772
imp 1652 1773
imp 1573 1774
imp 595 1775
all 1776
all 1777
all 1778
all 1779
all 1780
all 1781
s 1410
+ 1783 1
= 1784 233
imp 1785 89
all 1786
imp 1787 89
imp 1788 441
+ 233 1
= 1790 1410
imp 1791 89
all 1792
imp 1793 89
+ 340 112
= 1795 331
v n17
s 1797
= 169 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 295
all 1803
all 1804
v n15
s 1806
s 1807
* 1808 5
s 1809
= 299 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 216
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1823 89
imp 1805 1824
imp 1825 89
imp 1826 89
imp 254 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 169 1807
imp 1836 89
all 1837
imp 1838 89
imp 1839 295
all 1840
all 1841
s 256
* 1843 5
s 1844
= 227 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 127
= 17 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1858 89
imp 1842 1859
imp 1860 89
imp 1861 89
imp 254 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 522
imp 1871 89
imp 1872 89
imp 1835 1873
imp 1874 89
imp 1875 89
imp 1796 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1794 1890
imp 1891 89
imp 1789 1892
imp 1893 89
= 169 301
imp 1895 89
all 1896
imp 1897 89
* 5 330
s 1899
+ 1900 1
= 1901 281
imp 1902 89
all 1903
imp 1904 89
+ 286 1899
= 127 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 275 1913
imp 1898 1914
all 1915
all 1916
* 1783 5
s 1918
= 377 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 112
= 17 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
imp 1932 89
imp 1917 1933
imp 1934 89
imp 1935 89
imp 254 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
= 216 59
imp 1945 89
imp 1944 1946
imp 1947 89
imp 1948 89
imp 1894 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
+ 1410 1
= 1958 233
imp 1959 89
all 1960
imp 1961 89
imp 1962 441
= 1790 1275
imp 1964 89
all 1965
imp 1966 89
= 1795 330
= 169 1797
imp 1969 89
all 1970
imp 1971 89
imp 1972 295
all 1973
all 1974
* 1807 5
s 1976
= 299 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 216
= 17 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 1990 89
imp 1975 1991
imp 1992 89
imp 1993 89
imp 254 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 1873
imp 2003 89
imp 2004 89
imp 1968 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 1967 2019
imp 2020 89
imp 1963 2021
imp 2022 89
imp 1944 1562
imp 2024 89
imp 2025 89
imp 2023 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
= 1958 232
imp 2035 89
all 2036
imp 2037 89
imp 2038 441
+ 232 1
= 2040 1275
imp 2041 89
all 2042
imp 2043 89
+ 339 112
= 2045 330
= 169 1806
imp 2047 89
all 2048
imp 2049 89
imp 2050 295
all 2051
all 2052
* 256 5
s 2054
= 227 2055
imp 2056 89
all 2057
imp 2058 89
* 1 2055
+ 2060 127
= 17 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2059 2066
imp 2067 89
imp 2068 89
imp 2053 2069
imp 2070 89
imp 2071 89
imp 254 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 522
imp 2081 89
imp 2082 89
imp 2002 2083
imp 2084 89
imp 2085 89
imp 2046 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2044 2100
imp 2101 89
imp 2039 2102
imp 2103 89
= 169 300
imp 2105 89
all 2106
imp 2107 89
imp 2108 1914
all 2109
all 2110
* 1410 5
s 2112
= 377 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 112
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
imp 2126 89
imp 2111 2127
imp 2128 89
imp 2129 89
imp 254 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 1758
imp 2139 89
imp 2140 89
imp 2104 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
* 216 1
+ 17 2150
= 112 2151
imp 2149 2152
imp 2034 2153
imp 1957 2154
imp 595 2155
+ 341 1
= 2157 236
imp 2158 89
all 2159
imp 2160 89
imp 2161 441
= 1574 340
imp 2163 89
all 2164
imp 2165 89
+ 301 112
= 2167 256
v n18
s 2169
= 169 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 295
all 2175
all 2176
s 1414
* 2178 5
s 2179
= 299 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 216
= 17 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
imp 2193 89
imp 2177 2194
imp 2195 89
imp 2196 89
imp 254 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
= 227 1426
imp 2206 89
all 2207
imp 2208 89
+ 1431 127
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 2217 89
imp 1421 2218
imp 2219 89
imp 2220 89
imp 254 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 522
imp 2230 89
imp 2231 89
imp 2205 2232
imp 2233 89
imp 2234 89
imp 2168 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2166 2249
imp 2250 89
imp 2162 2251
imp 2252 89
* 5 255
s 2254
+ 2255 1
= 2256 281
imp 2257 89
all 2258
imp 2259 89
+ 286 2254
= 127 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 275 2268
imp 335 2269
all 2270
all 2271
= 377 343
imp 2273 89
all 2274
imp 2275 89
+ 348 112
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 89
imp 2272 2285
imp 2286 89
imp 2287 89
imp 254 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
= 378 59
imp 2297 89
imp 2296 2298
imp 2299 89
imp 2300 89
imp 2253 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
+ 340 1
= 2310 236
imp 2311 89
all 2312
imp 2313 89
imp 2314 441
= 1574 339
imp 2316 89
all 2317
imp 2318 89
= 2167 255
= 169 2169
imp 2321 89
all 2322
imp 2323 89
imp 2324 295
all 2325
all 2326
* 1414 5
s 2328
= 299 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 216
= 17 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
imp 2342 89
imp 2327 2343
imp 2344 89
imp 2345 89
imp 254 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 2232
imp 2355 89
imp 2356 89
imp 2320 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2319 2371
imp 2372 89
imp 2315 2373
imp 2374 89
imp 2296 1641
imp 2376 89
imp 2377 89
imp 2375 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 2310 235
imp 2387 89
all 2388
imp 2389 89
imp 2390 441
+ 235 1
= 2392 339
imp 2393 89
all 2394
imp 2395 89
+ 300 112
= 2397 255
= 227 1593
imp 2399 89
all 2400
imp 2401 89
+ 1598 127
= 17 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2402 2408
imp 2409 89
imp 2410 89
imp 1591 2411
imp 2412 89
imp 2413 89
imp 254 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 522
imp 2423 89
imp 2424 89
imp 2354 2425
imp 2426 89
imp 2427 89
imp 2398 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2396 2442
imp 2443 89
imp 2391 2444
imp 2445 89
imp 486 2269
all 2447
all 2448
= 377 491
imp 2450 89
all 2451
imp 2452 89
+ 496 112
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 2461 89
imp 2449 2462
imp 2463 89
imp 2464 89
imp 254 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 1758
imp 2474 89
imp 2475 89
imp 2446 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
* 378 1
+ 5 2485
= 127 2486
imp 2484 2487
imp 2386 2488
imp 2309 2489
imp 595 2490
all 2491
+ 302 1
= 2493 1410
imp 2494 89
all 2495
imp 2496 89
imp 2497 441
= 1958 301
imp 2499 89
all 2500
imp 2501 89
+ 331 112
= 2503 1423
v n19
s 2505
= 169 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 295
all 2511
all 2512
s 1798
* 2514 5
s 2515
= 299 2516
imp 2517 89
all 2518
imp 2519 89
* 1 2516
+ 2521 216
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2520 2527
imp 2528 89
imp 2529 89
imp 2513 2530
imp 2531 89
imp 2532 89
imp 254 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
= 227 1810
imp 2542 89
all 2543
imp 2544 89
+ 1815 127
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 1805 2554
imp 2555 89
imp 2556 89
imp 254 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 522
imp 2566 89
imp 2567 89
imp 2541 2568
imp 2569 89
imp 2570 89
imp 2504 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2502 2585
imp 2586 89
imp 2498 2587
imp 2588 89
* 5 1422
s 2590
+ 2591 1
= 2592 281
imp 2593 89
all 2594
imp 2595 89
+ 286 2590
= 127 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 275 2604
imp 260 2605
all 2606
all 2607
= 377 304
imp 2609 89
all 2610
imp 2611 89
+ 309 112
= 17 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2612 2618
imp 2619 89
imp 2620 89
imp 2608 2621
imp 2622 89
imp 2623 89
imp 254 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1562
imp 2633 89
imp 2634 89
imp 2589 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
+ 301 1
= 2644 1410
imp 2645 89
all 2646
imp 2647 89
imp 2648 441
= 1958 300
imp 2650 89
all 2651
imp 2652 89
= 2503 1422
= 169 2505
imp 2655 89
all 2656
imp 2657 89
imp 2658 295
all 2659
all 2660
* 1798 5
s 2662
= 299 2663
imp 2664 89
all 2665
imp 2666 89
* 1 2663
+ 2668 216
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2667 2674
imp 2675 89
imp 2676 89
imp 2661 2677
imp 2678 89
imp 2679 89
imp 254 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 2568
imp 2689 89
imp 2690 89
imp 2654 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2653 2705
imp 2706 89
imp 2649 2707
imp 2708 89
imp 2632 1641
imp 2710 89
imp 2711 89
imp 2709 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 2644 1275
imp 2721 89
all 2722
imp 2723 89
imp 2724 441
+ 1275 1
= 2726 300
imp 2727 89
all 2728
imp 2729 89
+ 330 112
= 2731 1422
= 227 1977
imp 2733 89
all 2734
imp 2735 89
+ 1982 127
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2736 2742
imp 2743 89
imp 2744 89
imp 1975 2745
imp 2746 89
imp 2747 89
imp 254 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 522
imp 2757 89
imp 2758 89
imp 2688 2759
imp 2760 89
imp 2761 89
imp 2732 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2730 2776
imp 2777 89
imp 2725 2778
imp 2779 89
imp 452 2605
all 2781
all 2782
= 377 457
imp 2784 89
all 2785
imp 2786 89
+ 462 112
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
imp 2795 89
imp 2783 2796
imp 2797 89
imp 2798 89
imp 254 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 1758
imp 2808 89
imp 2809 89
imp 2780 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
* 232 1
+ 5 2819
= 17 2820
imp 2818 2821
imp 2720 2822
imp 2643 2823
imp 595 2824
all 2825
all 2826
+ 1459 1
= 2828 379
imp 2829 89
all 2830
imp 2831 89
imp 2832 441
= 1405 331
imp 2834 89
all 2835
imp 2836 89
= 1411 1807
v n20
s 2839
= 169 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 295
all 2845
all 2846
s 2170
* 2848 5
s 2849
= 299 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 216
= 17 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
imp 2863 89
imp 2847 2864
imp 2865 89
imp 2866 89
imp 254 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 1489
imp 2876 89
imp 2877 89
imp 2838 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2837 2892
imp 2893 89
imp 2833 2894
imp 2895 89
* 5 1806
s 2897
+ 2898 1
= 2899 281
imp 2900 89
all 2901
imp 2902 89
+ 286 2897
= 127 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 275 2911
imp 1514 2912
all 2913
all 2914
imp 2915 1549
imp 2916 89
imp 2917 89
imp 254 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 1562
imp 2927 89
imp 2928 89
imp 2896 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
+ 331 1
= 2938 379
imp 2939 89
all 2940
imp 2941 89
imp 2942 441
= 1405 330
imp 2944 89
all 2945
imp 2946 89
= 1411 1806
= 169 2839
imp 2949 89
all 2950
imp 2951 89
imp 2952 295
all 2953
all 2954
* 2170 5
s 2956
= 299 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 216
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 89
imp 2955 2971
imp 2972 89
imp 2973 89
imp 254 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 1489
imp 2983 89
imp 2984 89
imp 2948 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2947 2999
imp 3000 89
imp 2943 3001
imp 3002 89
imp 2926 1641
imp 3004 89
imp 3005 89
imp 3003 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
= 2938 378
imp 3015 89
all 3016
imp 3017 89
imp 3018 441
= 1658 330
imp 3020 89
all 3021
imp 3022 89
= 1663 1806
imp 2982 1701
imp 3025 89
imp 3026 89
imp 3024 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3023 3041
imp 3042 89
imp 3019 3043
imp 3044 89
imp 1726 2912
all 3046
all 3047
imp 3048 1745
imp 3049 89
imp 3050 89
imp 254 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 1758
imp 3060 89
imp 3061 89
imp 3045 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
* 235 1
+ 5 3071
= 17 3072
imp 3070 3073
imp 3014 3074
imp 2937 3075
imp 595 3076
all 3077
all 3078
all 3079
+ 1843 1
= 3081 379
imp 3082 89
all 3083
imp 3084 89
imp 3085 441
= 1405 256
imp 3087 89
all 3088
imp 3089 89
= 1411 1414
v n21
s 3092
= 169 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 295
all 3098
all 3099
s 2506
* 3101 5
s 3102
= 299 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 216
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
imp 3116 89
imp 3100 3117
imp 3118 89
imp 3119 89
imp 254 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 1489
imp 3129 89
imp 3130 89
imp 3091 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3090 3145
imp 3146 89
imp 3086 3147
imp 3148 89
imp 3149 1565
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
+ 256 1
= 3158 379
imp 3159 89
all 3160
imp 3161 89
imp 3162 441
= 1405 255
imp 3164 89
all 3165
imp 3166 89
= 1411 1413
= 169 3092
imp 3169 89
all 3170
imp 3171 89
imp 3172 295
all 3173
all 3174
* 2506 5
s 3176
= 299 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 216
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3190 89
imp 3175 3191
imp 3192 89
imp 3193 89
imp 254 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 1489
imp 3203 89
imp 3204 89
imp 3168 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3167 3219
imp 3220 89
imp 3163 3221
imp 3222 89
imp 3223 1644
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
= 3158 378
imp 3232 89
all 3233
imp 3234 89
imp 3235 441
= 1658 255
imp 3237 89
all 3238
imp 3239 89
= 1663 1413
imp 3202 1701
imp 3242 89
imp 3243 89
imp 3241 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3240 3258
imp 3259 89
imp 3236 3260
imp 3261 89
imp 3262 1761
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 1772
imp 3231 3271
imp 3157 3272
imp 595 3273
all 3274
all 3275
all 3276
all 3277
hyp
spec 1781 216 3279
spec 3278 127 3280
spec 3080 112 3281
spec 2827 17 3282
spec 2492 5 3283
spec 2156 1 3284
mp 595 3285 3279
gen 3286
gen 3287
gen 3288
gen 3289
gen 3290
gen 3291
intro 3292
intro 3293
* 216 5
+ 17 3295
= 112 3296
* 378 17
+ 112 3298
= 127 3299
imp 2296 1946
imp 3301 89
imp 3302 89
imp 2375 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
* 232 112
+ 127 3311
= 216 3312
* 235 127
+ 216 3314
= 378 3315
= 2938 339
imp 3317 89
all 3318
imp 3319 89
imp 3320 441
+ 339 1
= 3322 330
imp 3323 89
all 3324
imp 3325 89
+ 255 112
= 3327 1806
= 227 2329
imp 3329 89
all 3330
imp 3331 89
+ 2334 127
= 17 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3332 3338
imp 3339 89
imp 3340 89
imp 2327 3341
imp 3342 89
imp 3343 89
imp 254 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 522
imp 3353 89
imp 3354 89
imp 2982 3355
imp 3356 89
imp 3357 89
imp 3328 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3326 3372
imp 3373 89
imp 3321 3374
imp 3375 89
imp 1668 2912
all 3377
all 3378
= 377 1673
imp 3380 89
all 3381
imp 3382 89
+ 1678 112
= 17 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
imp 3391 89
imp 3379 3392
imp 3393 89
imp 3394 89
imp 254 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 2298
imp 3404 89
imp 3405 89
imp 3376 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
* 1275 216
+ 378 3414
= 232 3415
* 339 378
+ 232 3417
= 235 3418
= 1275 1
* 216 127
* 378 216
= 3422 1
+ 5 112
* 3424 127
+ 17 127
* 3426 216
= 3427 1
* 112 127
* 5 127
+ 3429 3430
* 127 216
* 17 216
+ 3432 3433
= 3434 1
+ 998 3430
* 127 112
+ 3437 3433
= 3438 1
* 1 339
* 5 3440
+ 998 3441
* 17 1515
+ 3437 3443
= 3444 1
* 339 59
+ 998 3446
* 300 69
+ 3437 3448
= 3449 1
+ 232 3446
+ 235 3448
* 300 1
+ 235 3453
= 3452 3454
= 1 232
refl 378
law 3457
subst 3456 378 59 3279 3458
refl 3451
law 3460
subst 3455 59 378 3459 3461
+ 1 3448
= 3449 3463
= 1 235
refl 232
law 3466
subst 3465 232 998 3279 3467
refl 3447
law 3469
subst 3464 998 232 3468 3470
subst 3450 3451 3418 3462 3471
* 5 339
* 1 3473
* 17 112
+ 3474 3475
= 1 3449
+ 3475 3474
+ 3429 1
+ 1 3429
= 3479 3480
spec 15 3475 3279
spec 3481 3474 3482
+ 3475 3446
+ 3429 3448
= 3485 3479
= 3448 1
* 339 64
* 5 17
* 300 3489
= 3490 1
* 339 5
* 1 3492
* 300 17
* 5 3494
= 3495 59
* 1 300
= 3453 3497
spec 66 339 3279
spec 3498 5 3499
refl 3493
law 3501
subst 3496 3492 3473 3500 3502
* 3440 5
* 1515 1
* 5 3453
= 3505 3506
spec 86 1 3279
spec 85 339 3508
spec 3507 5 3509
* 339 1
* 3511 5
* 300 5
* 3513 17
* 1 17
= 3514 3515
spec 3498 1 3499
refl 3512
law 3518
subst 3516 3511 3440 3517 3519
= 1 3514
* 3513 1
* 300 59
= 3522 3523
* 330 5
* 3525 1
* 330 59
= 3526 3527
all 3528
spec 86 339 3279
spec 3529 1 3530
spec 3524 5 3531
subst 3521 3512 3488 3532 3519
subst 3491 3512 3504 3520 3533
subst 3491 3504 3493 3510 3534
subst 3491 3493 3474 3503 3535
= 3448 3453
= 70 3515
spec 66 5 3279
spec 3538 1 3539
refl 3446
law 3541
subst 3537 59 64 3540 3542
subst 3487 3488 3474 3536 3543
refl 3484
law 3545
subst 3486 3446 3474 3544 3546
* 1 127
= 1770 3548
spec 66 112 3279
spec 3549 17 3550
subst 3464 998 3475 3551 3470
subst 3450 3484 3478 3547 3552
subst 3450 3478 3476 3483 3553
subst 3477 3447 3476 3554 3470
+ 3475 3441
+ 3429 3443
= 3557 3479
= 3443 1
* 64 339
* 3489 1
* 5 70
= 3561 3562
spec 85 5 3508
spec 3563 339 3564
* 59 339
* 69 300
= 3567 3497
refl 3566
law 3569
subst 3568 59 64 3540 3570
= 1 3567
* 148 1
* 112 59
= 3573 3574
all 3575
spec 86 5 3279
spec 3576 1 3577
spec 84 339 3578
subst 3572 3566 3441 3579 3570
subst 3559 3566 3560 3571 3580
subst 3559 3560 3474 3565 3581
refl 3556
law 3583
subst 3558 3441 3474 3582 3584
+ 1 3443
= 3444 3586
refl 3442
law 3588
subst 3587 998 3475 3551 3589
subst 3445 3556 3478 3585 3590
subst 3445 3478 3476 3483 3591
subst 3445 3476 3447 3555 3592
subst 3445 3447 3418 3472 3593
+ 3437 70
= 3438 3595
imp 1455 2912
all 3597
all 3598
= 1790 1461
imp 3600 89
all 3601
imp 3602 89
+ 1466 232
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 3611 89
imp 3599 3612
imp 3613 89
imp 3614 89
imp 254 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
* 5 1413
s 3624
+ 3625 1
= 3626 281
imp 3627 89
all 3628
imp 3629 89
+ 286 3624
= 127 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 275 3638
imp 2050 3639
all 3640
all 3641
imp 3642 2069
imp 3643 89
imp 3644 89
imp 254 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 1839 3639
all 3654
all 3655
= 377 1845
imp 3657 89
all 3658
imp 3659 89
+ 1850 112
= 17 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 89
imp 3656 3669
imp 3670 89
imp 3671 89
imp 254 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
= 1 1515
imp 3680 3681
imp 3653 3682
* 5 1797
s 3684
+ 3685 1
= 3686 281
imp 3687 89
all 3688
imp 3689 89
+ 286 3684
= 127 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 275 3698
imp 1588 3699
all 3700
all 3701
imp 3702 2411
imp 3703 89
imp 3704 89
imp 254 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 1418 3699
all 3714
all 3715
= 377 1426
imp 3717 89
all 3718
imp 3719 89
+ 1431 112
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 3728 89
imp 3716 3729
imp 3730 89
imp 3731 89
imp 254 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
= 1 1899
imp 3740 3741
imp 3713 3742
all 3743
* 5 2169
s 3745
+ 3746 1
= 3747 281
imp 3748 89
all 3749
imp 3750 89
+ 286 3745
= 127 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 275 3759
imp 837 3760
all 3761
all 3762
imp 3763 908
imp 3764 89
imp 3765 89
imp 254 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 1359 3760
all 3775
all 3776
imp 3777 1378
imp 3778 89
imp 3779 89
imp 254 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
= 1 2254
imp 3788 3789
imp 3774 3790
all 3791
all 3792
spec 1396 339 3279
spec 3793 1275 3794
spec 3744 1 3795
spec 3683 127 3796
mp 3403 3797 3279
mp 3623 3798 3279
refl 3436
law 3800
subst 3596 127 3440 3799 3801
subst 3439 3442 3418 3594 3802
+ 1770 3433
= 3434 3804
= 299 1461
imp 3806 89
all 3807
imp 3808 89
+ 1466 216
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 89
imp 3599 3818
imp 3819 89
imp 3820 89
imp 254 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
= 1574 1845
imp 3830 89
all 3831
imp 3832 89
+ 1850 235
= 17 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3833 3839
imp 3840 89
imp 3841 89
imp 3656 3842
imp 3843 89
imp 3844 89
imp 254 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
= 216 1
imp 3680 3854
imp 3853 3855
imp 3716 2218
imp 3857 89
imp 3858 89
imp 254 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3740 104
imp 3867 3868
all 3869
imp 3763 872
imp 3871 89
imp 3872 89
imp 254 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 104
imp 3774 3882
all 3883
all 3884
spec 924 339 3279
spec 3885 1410 3886
spec 3870 127 3887
spec 3856 17 3888
mp 3623 3889 3279
mp 3829 3890 3279
refl 3431
law 3892
subst 3805 127 17 3891 3893
subst 3435 3436 3418 3803 3894
+ 3430 3429
= 1 3434
+ 3432 1
+ 1 3432
= 3898 3899
spec 15 3429 3279
spec 3900 3430 3901
subst 3897 3431 3896 3902 3893
* 3426 1
+ 70 1770
= 3904 3905
* 135 1
+ 942 59
= 3907 3908
all 3909
spec 80 5 3279
spec 3910 112 3911
spec 3906 127 3912
subst 3428 3896 3431 3903 3913
subst 3428 3431 3418 3895 3914
* 1 216
= 3422 3916
= 2938 340
imp 3918 89
all 3919
imp 3920 89
= 112 0
imp 3921 3922
= 2310 330
imp 3924 89
all 3925
imp 3926 89
+ 256 112
= 3928 1806
= 227 2180
imp 3930 89
all 3931
imp 3932 89
+ 2185 127
= 17 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 89
imp 2177 3942
imp 3943 89
imp 3944 89
imp 254 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
* 59 232
= 3954 17
imp 3955 89
imp 406 3956
imp 3957 89
imp 3958 89
imp 3953 3959
imp 3960 89
imp 3961 89
imp 2982 3962
imp 3963 89
imp 3964 89
imp 3929 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3927 3979
imp 3980 89
imp 3923 3981
imp 3982 89
= 2828 340
imp 3984 89
all 3985
imp 3986 89
= 216 0
imp 3987 3988
= 2310 331
imp 3990 89
all 3991
imp 3992 89
= 3928 1807
* 59 1275
= 3995 17
imp 3996 89
imp 406 3997
imp 3998 89
imp 3999 89
imp 3953 4000
imp 4001 89
imp 4002 89
imp 2875 4003
imp 4004 89
imp 4005 89
imp 3994 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 3993 4020
imp 4021 89
imp 3989 4022
imp 4023 89
= 3081 301
imp 4025 89
all 4026
imp 4027 89
= 378 0
imp 4028 4029
= 2644 256
imp 4031 89
all 4032
imp 4033 89
+ 1423 112
= 4035 1414
= 227 2516
imp 4037 89
all 4038
imp 4039 89
+ 2521 127
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 4048 89
imp 2513 4049
imp 4050 89
imp 4051 89
imp 254 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
= 3566 17
imp 4061 89
imp 406 4062
imp 4063 89
imp 4064 89
imp 4060 4065
imp 4066 89
imp 4067 89
imp 3128 4068
imp 4069 89
imp 4070 89
imp 4036 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4034 4085
imp 4086 89
imp 4030 4087
imp 4088 89
= 3158 300
imp 4090 89
all 4091
imp 4092 89
imp 4093 225
+ 300 1
= 4095 255
imp 4096 89
all 4097
imp 4098 89
+ 1422 112
= 4100 1413
= 227 2663
imp 4102 89
all 4103
imp 4104 89
+ 2668 127
= 17 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4113 89
imp 2661 4114
imp 4115 89
imp 4116 89
imp 254 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 412
imp 4126 89
imp 4127 89
imp 3202 4128
imp 4129 89
imp 4130 89
imp 4101 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4099 4145
imp 4146 89
imp 4094 4147
imp 4148 89
= 3158 301
imp 4150 89
all 4151
imp 4152 89
imp 4153 191
= 2644 255
imp 4155 89
all 4156
imp 4157 89
= 4035 1413
imp 4060 562
imp 4160 89
imp 4161 89
imp 3202 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4158 4179
imp 4180 89
imp 4154 4181
imp 4182 89
= 378 25
imp 4183 4184
imp 4149 4185
imp 4089 4186
imp 595 4187
+ 1424 1
= 4189 331
imp 4190 89
all 4191
imp 4192 89
= 232 0
imp 4193 4194
= 2938 1423
imp 4196 89
all 4197
imp 4198 89
+ 1807 112
= 4200 1798
v n22
s 4202
= 169 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 295
all 4208
all 4209
s 2840
* 4211 5
s 4212
= 299 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 216
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
imp 4226 89
imp 4210 4227
imp 4228 89
imp 4229 89
imp 254 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
= 227 2850
imp 4239 89
all 4240
imp 4241 89
+ 2855 127
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4242 4248
imp 4249 89
imp 4250 89
imp 2847 4251
imp 4252 89
imp 4253 89
imp 254 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
* 59 300
= 4263 17
imp 4264 89
imp 406 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
imp 4238 4271
imp 4272 89
imp 4273 89
imp 4201 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4199 4288
imp 4289 89
imp 4195 4290
imp 4291 89
+ 1423 1
= 4293 330
imp 4294 89
all 4295
imp 4296 89
imp 4297 441
+ 330 1
= 4299 1422
imp 4300 89
all 4301
imp 4302 89
+ 1806 112
= 4304 1797
= 169 4202
imp 4306 89
all 4307
imp 4308 89
imp 4309 295
all 4310
all 4311
* 2840 5
s 4313
= 299 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 216
= 17 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
imp 4327 89
imp 4312 4328
imp 4329 89
imp 4330 89
imp 254 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
= 227 2957
imp 4340 89
all 4341
imp 4342 89
+ 2962 127
= 17 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4343 4349
imp 4350 89
imp 4351 89
imp 2955 4352
imp 4353 89
imp 4354 89
imp 254 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 522
imp 4364 89
imp 4365 89
imp 4339 4366
imp 4367 89
imp 4368 89
imp 4305 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4303 4383
imp 4384 89
imp 4298 4385
imp 4386 89
= 4293 331
imp 4388 89
all 4389
imp 4390 89
imp 4391 191
= 2938 1422
imp 4393 89
all 4394
imp 4395 89
= 4200 1797
imp 4262 562
imp 4398 89
imp 4399 89
imp 4339 4400
imp 4401 89
imp 4402 89
imp 4397 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4396 4417
imp 4418 89
imp 4392 4419
imp 4420 89
= 232 8
imp 4421 4422
imp 4387 4423
imp 4292 4424
imp 595 4425
all 4426
+ 1808 1
= 4428 256
imp 4429 89
all 4430
imp 4431 89
imp 4432 225
= 3158 1807
imp 4434 89
all 4435
imp 4436 89
+ 1414 112
= 4438 2170
v n23
s 4440
= 169 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 295
all 4446
all 4447
s 3093
* 4449 5
s 4450
= 299 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 216
= 17 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
imp 4464 89
imp 4448 4465
imp 4466 89
imp 4467 89
imp 254 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
= 227 3103
imp 4477 89
all 4478
imp 4479 89
+ 3108 127
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4488 89
imp 3100 4489
imp 4490 89
imp 4491 89
imp 254 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 412
imp 4501 89
imp 4502 89
imp 4476 4503
imp 4504 89
imp 4505 89
imp 4439 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4437 4520
imp 4521 89
imp 4433 4522
imp 4523 89
+ 1807 1
= 4525 255
imp 4526 89
all 4527
imp 4528 89
imp 4529 441
+ 255 1
= 4531 1806
imp 4532 89
all 4533
imp 4534 89
+ 1413 112
= 4536 2169
= 169 4440
imp 4538 89
all 4539
imp 4540 89
imp 4541 295
all 4542
all 4543
* 3093 5
s 4545
= 299 4546
imp 4547 89
all 4548
imp 4549 89
* 1 4546
+ 4551 216
= 17 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4550 4557
imp 4558 89
imp 4559 89
imp 4544 4560
imp 4561 89
imp 4562 89
imp 254 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
= 227 3177
imp 4572 89
all 4573
imp 4574 89
+ 3182 127
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 3175 4584
imp 4585 89
imp 4586 89
imp 254 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 522
imp 4596 89
imp 4597 89
imp 4571 4598
imp 4599 89
imp 4600 89
imp 4537 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4535 4615
imp 4616 89
imp 4530 4617
imp 4618 89
= 4525 256
imp 4620 89
all 4621
imp 4622 89
imp 4623 191
= 3158 1806
imp 4625 89
all 4626
imp 4627 89
= 4438 2169
imp 4500 562
imp 4630 89
imp 4631 89
imp 4571 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4628 4649
imp 4650 89
imp 4624 4651
imp 4652 89
imp 4653 587
imp 4619 4654
imp 4524 4655
imp 595 4656
all 4657
all 4658
+ 2178 1
= 4660 220
imp 4661 89
all 4662
imp 4663 89
imp 4664 225
= 227 1414
imp 4666 89
all 4667
imp 4668 89
= 234 2506
v n24
s 4671
= 169 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 295
all 4677
all 4678
s 4203
* 4680 5
s 4681
= 299 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 216
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4695 89
imp 4679 4696
imp 4697 89
imp 4698 89
imp 254 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 415
imp 4708 89
imp 4709 89
imp 4670 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4669 4724
imp 4725 89
imp 4665 4726
imp 4727 89
+ 1414 1
= 4729 127
imp 4730 89
all 4731
imp 4732 89
imp 4733 441
= 128 1413
imp 4735 89
all 4736
imp 4737 89
= 447 2505
= 169 4671
imp 4740 89
all 4741
imp 4742 89
imp 4743 295
all 4744
all 4745
* 4203 5
s 4747
= 299 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 216
= 17 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
imp 4761 89
imp 4746 4762
imp 4763 89
imp 4764 89
imp 254 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 525
imp 4774 89
imp 4775 89
imp 4739 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4738 4790
imp 4791 89
imp 4734 4792
imp 4793 89
= 4729 220
imp 4795 89
all 4796
imp 4797 89
imp 4798 191
= 227 1413
imp 4800 89
all 4801
imp 4802 89
= 234 2505
imp 4773 565
imp 4805 89
imp 4806 89
imp 4804 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4803 4821
imp 4822 89
imp 4799 4823
imp 4824 89
imp 4825 587
imp 4794 4826
imp 4728 4827
imp 595 4828
all 4829
all 4830
all 4831
spec 600 300 3279
spec 4832 1275 4833
spec 4659 216 4834
spec 4427 5 4835
spec 4188 112 4836
mp 595 4837 3279
mp 4024 4838 3279
mp 3376 4839 3279
mp 3983 4840 3279
refl 3421
law 4842
subst 3917 216 3424 4841 4843
subst 3423 3425 3418 3915 4844
subst 3420 3421 3418 4845 3279
intro 4846
mp 2297 3279 3279
intro 4848
intro 4849
mp 3404 3279 4850
intro 4851
dne 4852
mp 2297 4847 4853
intro 4854
mp 3403 3279 3279
intro 4856
intro 4857
mp 3404 3279 4858
intro 4859
dne 4860
mp 3403 4855 4861
intro 4862
mp 3405 3279 3279
intro 4864
intro 4865
mp 3407 3279 4866
intro 4867
dne 4868
mp 3405 4863 4869
intro 4870
mp 3376 3279 3279
intro 4872
intro 4873
mp 3407 3279 4874
intro 4875
dne 4876
mp 3376 4871 4877
intro 4878
mp 3408 4879 3279
mp 3419 3279 4880
intro 4881
gen 4882
mp 3410 3279 4883
intro 4884
dne 4885
mp 3416 3279 4886
intro 4887
gen 4888
mp 3413 3279 4889
intro 4890
dne 4891
intro 4892
mp 1945 3279 3279
intro 4894
intro 4895
mp 3301 3279 4896
intro 4897
dne 4898
mp 1945 4893 4899
intro 4900
mp 2296 3279 3279
intro 4902
intro 4903
mp 3301 3279 4904
intro 4905
dne 4906
mp 2296 4901 4907
intro 4908
mp 3302 3279 3279
intro 4910
intro 4911
mp 3304 3279 4912
intro 4913
dne 4914
mp 3302 4909 4915
intro 4916
mp 2375 3279 3279
intro 4918
intro 4919
mp 3304 3279 4920
intro 4921
dne 4922
mp 2375 4917 4923
intro 4924
mp 3305 4925 3279
mp 3316 3279 4926
intro 4927
gen 4928
mp 3307 3279 4929
intro 4930
dne 4931
mp 3313 3279 4932
intro 4933
gen 4934
mp 3310 3279 4935
intro 4936
dne 4937
intro 4938
mp 1561 3279 3279
intro 4940
intro 4941
mp 1563 3279 4942
intro 4943
dne 4944
mp 1561 4939 4945
intro 4946
mp 1560 3279 3279
intro 4948
intro 4949
mp 1563 3279 4950
intro 4951
dne 4952
mp 1560 4947 4953
intro 4954
mp 1564 3279 3279
intro 4956
intro 4957
mp 1566 3279 4958
intro 4959
dne 4960
mp 1564 4955 4961
intro 4962
mp 1510 3279 3279
intro 4964
intro 4965
mp 1566 3279 4966
intro 4967
dne 4968
mp 1510 4963 4969
intro 4970
mp 1567 4971 3279
mp 3300 3279 4972
intro 4973
gen 4974
mp 1569 3279 4975
intro 4976
dne 4977
mp 3297 3279 4978
intro 4979
gen 4980
mp 1572 3279 4981
intro 4982
dne 4983
intro 4984
intro 4985
intro 4986
intro 4987
gen 4988
gen 4989
gen 4990
gen 4991
gen 4992
gen 4993
mp 1782 3294 4994
intro 4995
* 127 378
s 4997
+ 4998 1
= 4999 1364
imp 5000 89
all 5001
imp 5002 89
+ 1369 4997
= 17 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
imp 5011 89
imp 1362 5012
imp 5013 89
imp 5014 89
imp 254 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
= 169 236
imp 5024 89
all 5025
imp 5026 89
* 5 1275
s 5028
+ 5029 1
= 5030 281
imp 5031 89
all 5032
imp 5033 89
+ 286 5028
= 127 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
imp 275 5042
imp 5027 5043
all 5044
all 5045
s 379
* 5047 5
s 5048
= 227 5049
imp 5050 89
all 5051
imp 5052 89
* 1 5049
+ 5054 127
= 17 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5053 5060
imp 5061 89
imp 5062 89
imp 5046 5063
imp 5064 89
imp 5065 89
imp 254 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
= 377 5049
imp 5075 89
all 5076
imp 5077 89
+ 5054 112
= 17 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
imp 5086 89
imp 5046 5087
imp 5088 89
imp 5089 89
imp 254 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 104
imp 5074 5099
= 169 1410
imp 5101 89
all 5102
imp 5103 89
s 3473
+ 5105 1
= 5106 281
imp 5107 89
all 5108
imp 5109 89
+ 286 3473
= 127 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 275 5118
imp 5104 5119
all 5120
all 5121
s 233
* 5123 5
s 5124
= 227 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 127
= 17 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
imp 5138 89
imp 5122 5139
imp 5140 89
imp 5141 89
imp 254 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
= 377 5125
imp 5151 89
all 5152
imp 5153 89
+ 5130 112
= 17 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5154 5160
imp 5161 89
imp 5162 89
imp 5122 5163
imp 5164 89
imp 5165 89
imp 254 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 104
imp 5150 5175
all 5176
imp 837 1530
all 5178
all 5179
imp 5180 908
imp 5181 89
imp 5182 89
imp 254 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5180 872
imp 5192 89
imp 5193 89
imp 254 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 104
imp 5191 5203
all 5204
all 5205
spec 924 112 3279
spec 5206 168 5207
spec 5177 1 5208
spec 5100 1390 5209
mp 1389 5210 3279
imp 372 5043
all 5212
all 5213
imp 5214 395
imp 5215 89
imp 5216 89
imp 254 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
* 112 232
s 5226
+ 5227 1
= 5228 5049
imp 5229 89
all 5230
imp 5231 89
+ 5054 5226
= 17 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 5240 89
imp 5046 5241
imp 5242 89
imp 5243 89
imp 254 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5225 5252
imp 1236 5119
all 5254
all 5255
imp 5256 1313
imp 5257 89
imp 5258 89
imp 254 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 786 5119
all 5268
all 5269
* 112 235
s 5271
+ 5272 1
= 5273 808
imp 5274 89
all 5275
imp 5276 89
+ 813 5271
= 17 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
imp 5270 5286
imp 5287 89
imp 5288 89
imp 254 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5267 5297
all 5298
spec 1354 112 3279
spec 5299 17 5300
spec 5253 5 5301
mp 919 5302 3279
mp 5023 5211 5303
intro 5304
intro 5305
gen 5306
gen 5307
gen 5308
gen 5309
mp 1397 4996 5310
intro 5311
* 216 232
s 5313
+ 5314 1
= 5315 5049
imp 5316 89
all 5317
imp 5318 89
+ 5054 5313
= 17 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 5327 89
imp 5046 5328
imp 5329 89
imp 5330 89
imp 254 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
= 7 1026
imp 5340 89
all 5341
imp 5342 89
* 1 1026
+ 5344 5
= 378 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 275
imp 5027 5353
all 5354
all 5355
imp 5356 89
imp 5327 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 1156 275
imp 5104 5365
all 5366
all 5367
imp 5368 89
imp 5162 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
* 17 127
= 1275 1244
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 1242 5383
imp 5384 89
imp 5385 275
imp 1236 5386
all 5387
all 5388
imp 5389 89
imp 1232 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
all 5398
all 5399
spec 1267 5 3279
spec 5400 1 5401
spec 1265 376 5402
spec 5377 5378 5403
* 378 235
s 5405
+ 5406 1
= 5407 5125
imp 5408 89
all 5409
imp 5410 89
+ 5130 5405
= 17 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5411 5417
imp 5418 89
imp 5419 89
imp 5122 5420
imp 5421 89
imp 5422 89
imp 254 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
* 232 1275
s 5432
+ 5433 1
= 5434 1535
imp 5435 89
all 5436
imp 5437 89
+ 1540 5432
= 17 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5438 5444
imp 5445 89
imp 5446 89
imp 1533 5447
imp 5448 89
imp 5449 89
imp 254 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
= 112 247
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 245 5463
imp 5464 89
= 216 268
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 266 5470
imp 5471 89
= 216 5111
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5110 5477
imp 5478 89
imp 5472 5479
imp 5104 5480
all 5481
all 5482
= 112 5412
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5411 5488
imp 5489 89
imp 5490 89
imp 5483 5491
imp 5492 89
imp 5493 89
imp 5465 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
spec 5456 5 3279
spec 5497 1 3279
* 51 112
s 5502
= 239 5503
imp 5504 89
all 5505
imp 5506 89
* 1 5503
+ 5508 51
= 127 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
= 754 379
imp 5517 89
all 5518
imp 5519 89
= 754 233
imp 5521 89
all 5522
imp 5523 89
* 51 127
s 5525
= 7 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 5
= 216 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
* 51 17
s 5540
= 7 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 5
= 112 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5539 5554
imp 5524 5555
spec 5355 0 3279
spec 5556 51 5557
spec 758 216 3279
mp 5520 5558 5559
mp 5516 5560 3279
mp 254 3279 5561
= 5 232
imp 5563 89
* 279 216
s 5565
= 5030 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 5028
= 378 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
+ 279 1
= 5580 236
imp 5581 89
all 5582
imp 5583 89
s 376
+ 5585 1
= 5586 1410
imp 5587 89
all 5588
imp 5589 89
* 5585 378
s 5591
= 7 5592
imp 5593 89
all 5594
imp 5595 89
* 1 5592
+ 5597 5
= 232 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5596 5603
imp 5604 89
* 5585 127
s 5606
= 7 5607
imp 5608 89
all 5609
imp 5610 89
* 1 5607
+ 5612 5
= 216 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5611 5618
imp 5619 89
imp 5605 5620
imp 5590 5621
* 1 235
imp 1251 5352
imp 1514 5624
all 5625
spec 5626 6 3279
spec 5622 5623 5627
= 377 5
imp 5629 89
all 5630
imp 5631 89
= 5586 6
imp 5633 89
all 5634
imp 5635 89
imp 5632 5636
spec 175 6 3279
spec 5637 232 5638
mp 372 5639 3279
mp 5584 5628 5640
= 377 1275
imp 5642 89
all 5643
imp 5644 89
* 376 378
s 5646
= 7 5647
imp 5648 89
all 5649
imp 5650 89
* 1 5647
+ 5652 5
= 232 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5651 5658
imp 5659 89
= 5106 5592
imp 5661 89
all 5662
imp 5663 89
+ 5597 3473
= 232 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5664 5670
imp 5671 89
imp 5660 5672
imp 5645 5673
* 279 232
s 5675
= 1517 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 1515
= 235 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
imp 1251 5689
imp 1726 5690
all 5691
spec 5692 5 3279
spec 5674 1 5693
mp 372 5694 3279
all 5626
imp 1898 1285
all 5697
all 5698
= 377 1410
imp 5700 89
all 5701
imp 5702 89
imp 695 5660
imp 5703 5704
imp 5699 5705
* 168 1275
s 5707
= 7 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 5
= 339 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 1251
imp 335 5722
all 5723
all 5724
imp 5352 1251
imp 1514 5726
imp 5725 5727
all 5728
* 168 339
s 5730
= 7 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 5
= 300 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
imp 5744 1284
imp 1141 5745
all 5746
all 5747
imp 1156 1284
imp 1292 5749
imp 5748 5750
all 5751
all 5752
* 168 300
s 5754
= 7 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 5
= 330 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
= 339 1149
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 1147 5773
imp 5774 89
imp 5768 5775
imp 1141 5776
all 5777
all 5778
= 235 1197
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 1195 5784
imp 5785 89
imp 5786 5721
imp 1292 5787
imp 5779 5788
all 5789
all 5790
all 5791
* 168 330
s 5793
= 7 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 5
= 255 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
imp 5807 1156
imp 1141 5808
all 5809
all 5810
imp 1299 5744
imp 1292 5812
imp 5811 5813
all 5814
all 5815
all 5816
all 5817
= 1422 1277
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 1274 5823
imp 5824 89
imp 5825 1156
imp 1141 5826
all 5827
all 5828
= 330 1149
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 1147 5834
imp 5835 89
imp 1299 5836
imp 1292 5837
imp 5829 5838
all 5839
all 5840
all 5841
all 5842
all 5843
spec 1308 216 3279
spec 5844 127 5845
spec 5818 112 5846
spec 5792 17 5847
spec 5753 233 5848
spec 5729 5 5849
spec 5706 1 5850
mp 5696 5851 3279
mp 5027 5852 3279
mp 275 5853 3279
mp 5352 5695 5854
mp 5579 5641 5855
intro 5856
= 25 235
imp 5858 89
all 5859
imp 5860 89
= 17 1
imp 5862 89
imp 5863 5632
imp 121 5864
spec 210 5 3279
spec 5865 232 5866
= 377 6
imp 5868 89
all 5869
imp 5870 89
imp 5871 121
spec 956 5 3279
spec 5872 232 5873
mp 5027 5874 3279
mp 5861 5867 5875
mp 5564 5876 3279
mp 372 5857 5877
mp 5042 3279 5878
intro 5879
* 17 339
s 5881
+ 5882 1
s 6
* 5884 127
s 5885
= 5883 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 5881
= 216 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
= 1 17
refl 5
law 5901
subst 5900 5 232 3279 5902
* 1783 127
s 5904
= 5106 5905
imp 5906 89
all 5907
imp 5908 89
* 1 5905
+ 5910 3473
= 216 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
* 236 112
s 5919
= 7 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 5
= 127 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
= 1790 5920
imp 5934 89
all 5935
imp 5936 89
+ 5925 232
= 127 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
* 1410 127
s 5946
= 1574 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 235
= 216 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
= 7 5947
imp 5961 89
all 5962
imp 5963 89
+ 5952 5
= 216 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5964 5970
imp 5971 89
= 232 1
imp 5972 5973
imp 5960 5974
* 340 216
s 5976
= 169 5977
imp 5978 89
all 5979
imp 5980 89
* 1 5977
+ 5982 17
= 378 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5981 5988
imp 5989 89
= 7 5977
imp 5991 89
all 5992
imp 5993 89
+ 5982 5
= 378 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5994 6000
imp 6001 89
imp 6002 104
imp 5990 6003
all 6004
= 169 5647
imp 6006 89
all 6007
imp 6008 89
+ 5652 17
= 232 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 5660 104
imp 6017 6018
all 6019
all 6020
= 235 676
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 674 6026
imp 6027 89
= 235 688
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 687 6033
imp 6034 89
imp 6035 104
imp 6028 6036
all 6037
all 6038
all 6039
spec 701 112 3279
spec 6040 17 6041
spec 6021 232 6042
spec 6005 378 6043
spec 5975 1 6044
* 236 216
s 6046
= 1790 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 232
= 378 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
= 1574 236
imp 6061 89
all 6062
imp 6063 89
= 1958 1410
imp 6065 89
all 6066
imp 6067 89
* 1410 378
s 6069
= 7 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 5
= 232 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 5972
imp 6068 6084
spec 5626 232 3279
spec 6085 378 6086
spec 92 233 3279
mp 6064 6087 6088
mp 6060 6089 3279
mp 5945 6045 6090
= 169 1070
imp 6092 89
all 6093
imp 6094 89
* 1 1070
+ 6096 17
= 216 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
subst 6104 5 232 3279 3279
mp 5933 6091 6105
subst 5918 378 1 6106 3279
subst 5899 232 5 5903 6107
mp 5042 3279 6108
intro 6109
mp 5564 5880 6110
intro 6111
dne 6112
intro 6113
intro 6114
gen 6115
gen 6116
mp 5046 3279 6117
mp 5327 6118 3279
intro 6119
mp 5330 5562 6120
intro 6121
mp 5333 5501 6122
intro 6123
mp 5499 5500 6124
intro 6125
intro 6126
mp 5356 3279 3279
intro 6128
intro 6129
mp 5358 3279 6130
intro 6131
dne 6132
mp 5356 6127 6133
intro 6134
mp 5327 3279 3279
intro 6136
intro 6137
mp 5358 3279 6138
intro 6139
dne 6140
mp 5327 6135 6141
intro 6142
mp 5359 6143 3279
mp 5458 3279 6144
intro 6145
gen 6146
mp 5361 3279 6147
intro 6148
dne 6149
mp 5431 3279 6150
intro 6151
gen 6152
mp 5364 5404 6153
intro 6154
dne 6155
intro 6156
mp 1232 3279 3279
intro 6158
intro 6159
mp 1314 3279 6160
intro 6161
dne 6162
mp 1232 6157 6163
intro 6164
mp 1312 3279 3279
intro 6166
intro 6167
mp 1314 3279 6168
intro 6169
dne 6170
mp 1312 6165 6171
intro 6172
mp 1315 3279 3279
intro 6174
intro 6175
mp 1317 3279 6176
intro 6177
dne 6178
mp 1315 6173 6179
intro 6180
mp 254 3279 3279
intro 6182
intro 6183
mp 1317 3279 6184
intro 6185
dne 6186
mp 254 6181 6187
intro 6188
mp 1318 6189 3279
mp 5339 3279 6190
intro 6191
gen 6192
mp 1320 3279 6193
intro 6194
dne 6195
mp 5023 3279 6196
intro 6197
gen 6198
mp 1323 3279 6199
intro 6200
dne 6201
intro 6202
gen 6203
gen 6204
gen 6205
mp 1355 5312 6206
intro 6207
* 376 232
s 6209
= 7 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 5
= 235 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6223 89
all 6224
imp 1284 89
all 6226
imp 6227 89
= 339 268
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 266 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
all 6238
spec 781 378 3279
spec 6239 216 6240
spec 6228 5 6241
= 169 6210
imp 6243 89
all 6244
imp 6245 89
+ 6215 17
= 235 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6246 6252
imp 6253 89
* 220 235
s 6255
= 7 6256
imp 6257 89
all 6258
imp 6259 89
* 1 6256
+ 6261 5
= 1275 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6260 6267
imp 6268 89
= 169 1029
imp 6270 89
all 6271
imp 6272 89
* 1 1029
+ 6274 17
= 378 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6273 6280
imp 6281 89
= 7 1029
imp 6283 89
all 6284
imp 6285 89
+ 6274 5
= 378 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6286 6292
imp 6293 89
* 220 378
s 6295
= 169 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 17
= 232 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
= 7 6296
imp 6310 89
all 6311
imp 6312 89
+ 6301 5
= 232 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6321 104
imp 6309 6322
* 217 232
s 6324
= 169 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 17
= 235 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
= 7 6325
imp 6339 89
all 6340
imp 6341 89
+ 6330 5
= 235 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6342 6348
imp 6349 89
imp 6350 104
imp 6338 6351
all 6352
* 376 235
s 6354
= 169 6355
imp 6356 89
all 6357
imp 6358 89
* 1 6355
+ 6360 17
= 1275 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6359 6366
imp 6367 89
= 7 6355
imp 6369 89
all 6370
imp 6371 89
+ 6360 5
= 1275 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
imp 6380 104
imp 6368 6381
all 6382
all 6383
= 339 676
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 674 6389
imp 6390 89
= 339 688
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 687 6396
imp 6397 89
imp 6398 104
imp 6391 6399
all 6400
all 6401
all 6402
spec 701 216 3279
spec 6403 127 6404
spec 6384 17 6405
spec 6353 1 6406
spec 6323 5 6407
= 377 127
imp 6409 89
all 6410
imp 6411 89
imp 6269 6321
imp 555 6413
imp 1236 5722
all 6415
spec 6416 17 3279
spec 6414 1 6417
mp 6412 6418 3279
mp 6223 6419 3279
mp 6294 6408 6420
mp 6282 6421 3279
subst 6269 1 5 6422 3279
mp 6254 3279 6423
intro 6424
gen 6425
mp 6225 6242 6426
intro 6427
dne 6428
intro 6429
intro 6430
intro 6431
gen 6432
gen 6433
gen 6434
gen 6435
gen 6436
gen 6437
gen 6438
mp 1309 6208 6439
intro 6440
imp 1013 972
imp 933 6442
all 6443
+ 216 17
+ 6445 1
= 6446 5
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6444 6451
imp 6452 89
imp 6453 89
imp 933 6454
imp 6455 89
imp 6456 89
all 6457
+ 378 112
+ 6459 1
= 6460 5
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 975 6465
imp 6466 89
imp 6467 89
imp 933 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
spec 985 113 3279
spec 6473 5 6474
imp 1284 275
imp 837 6476
all 6477
all 6478
imp 6479 89
imp 907 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 1251 1204
imp 1236 6489
all 6490
all 6491
imp 6492 89
all 6493
+ 216 1
= 6495 5
imp 6496 89
all 6497
imp 6498 89
= 8 216
imp 6500 89
all 6501
imp 6502 89
imp 6503 972
imp 933 6504
all 6505
= 1658 5
imp 6507 89
all 6508
imp 6509 89
imp 1284 1204
imp 837 6511
all 6512
all 6513
imp 6514 89
all 6515
imp 6516 89
imp 6510 6517
imp 6506 6518
imp 933 6519
= 2040 5
imp 6521 89
all 6522
imp 6523 89
imp 5721 1204
imp 1141 6525
all 6526
all 6527
imp 6528 89
all 6529
imp 6530 89
imp 6524 6531
imp 975 6532
imp 933 6533
all 6534
= 2392 5
imp 6536 89
all 6537
imp 6538 89
= 300 1149
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 1147 6544
imp 6545 89
imp 6546 1204
imp 1141 6547
all 6548
all 6549
imp 6550 89
all 6551
imp 6552 89
imp 6539 6553
imp 975 6554
imp 933 6555
all 6556
all 6557
spec 1217 127 3279
spec 6558 112 6559
spec 6535 17 6560
spec 6520 1 6561
mp 933 6562 3279
mp 6444 6563 3279
= 6495 6445
imp 6565 89
all 6566
imp 6567 89
= 1658 6459
imp 6569 89
all 6570
imp 6571 89
imp 6464 6510
imp 6572 6573
= 2040 17
imp 6575 89
all 6576
imp 6577 89
imp 108 6524
imp 6578 6579
all 6580
+ 127 5
spec 125 127 3279
spec 6581 6582 6583
spec 6574 1 6584
= 6582 6582
spec 6566 5 3279
refl 6582
law 6588
mp 6586 6587 6589
intro 6590
mp 6568 6585 6591
mp 6450 6592 3279
mp 6499 6564 6593
= 299 381
imp 6595 89
all 6596
imp 6597 89
+ 386 216
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
imp 5721 275
imp 372 6607
all 6608
all 6609
imp 6610 89
imp 6606 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
* 217 112
s 6620
= 227 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 127
= 5 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
= 127 5345
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 5343 6639
imp 6640 89
= 112 5345
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 5343 6646
imp 6647 89
imp 6641 6648
imp 837 6649
all 6650
all 6651
imp 6652 89
imp 6634 6653
imp 6654 89
imp 6655 89
all 6656
imp 6503 1061
imp 933 6658
all 6659
= 8 378
imp 6661 89
all 6662
imp 6663 89
imp 6664 1127
imp 933 6665
all 6666
* 379 127
s 6668
= 169 6669
imp 6670 89
all 6671
imp 6672 89
* 1 6669
+ 6674 17
= 5 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6673 6680
imp 6681 89
= 216 1149
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 1147 6687
imp 6688 89
imp 6689 1163
imp 372 6690
all 6691
all 6692
imp 6693 89
imp 6682 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 968 6699
imp 6667 6700
imp 1123 6701
imp 968 1017
imp 933 6703
all 6704
= 5 6275
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6273 6710
imp 6711 89
= 378 1244
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 1242 6717
imp 6718 89
= 112 1244
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 1242 6724
imp 6725 89
imp 6719 6726
imp 1141 6727
all 6728
all 6729
imp 6730 89
imp 6712 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 1013 6736
imp 6705 6737
imp 1009 6738
all 6739
spec 1179 1 3279
spec 1178 5 6741
spec 6740 112 6742
spec 6702 17 6743
mp 929 6744 3279
mp 6660 6745 3279
= 6460 17
imp 6747 89
all 6748
imp 6749 89
= 113 6459
imp 6751 89
all 6752
imp 6753 89
+ 232 127
= 128 6755
imp 6756 89
all 6757
imp 6758 89
+ 6755 1
= 6760 5
imp 6761 89
all 6762
imp 6763 89
imp 6764 1189
imp 6759 6765
= 6495 17
imp 6767 89
all 6768
imp 6769 89
imp 108 6499
imp 6770 6771
all 6772
spec 125 17 3279
spec 6773 6445 6774
spec 6766 5 6775
+ 17 216
= 6777 6445
spec 6752 216 3279
+ 1 112
= 113 6780
spec 15 17 3279
spec 6781 216 6782
mp 6778 6779 6783
intro 6784
mp 6754 6776 6785
mp 6750 6786 3279
mp 117 6746 6787
* 233 5
s 6789
= 1405 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 378
= 17 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
= 169 1275
imp 6804 89
all 6805
imp 6806 89
imp 5744 275
imp 6807 6808
all 6809
all 6810
imp 6811 89
imp 6803 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
spec 6818 1 3279
imp 1284 6648
imp 837 6822
all 6823
all 6824
imp 6825 89
imp 6634 6826
imp 6827 89
spec 6614 17 3279
mp 6634 3279 3279
= 377 235
imp 6831 89
all 6832
imp 6833 89
= 216 5653
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 5651 6839
imp 6840 89
= 127 5653
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 5651 6846
imp 6847 89
imp 6841 6848
imp 6834 6849
= 216 1244
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 1242 6855
imp 6856 89
imp 6719 6857
imp 6807 6858
all 6859
spec 6860 5 3279
spec 6850 1 6861
mp 837 6862 3279
* 376 1275
s 6864
= 7 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 5
= 339 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
imp 6878 6841
imp 6834 6879
imp 5744 6719
imp 6807 6881
all 6882
spec 6883 5 3279
spec 6880 1 6884
mp 837 6885 3279
mp 1284 6886 3279
mp 6641 6863 6887
intro 6888
intro 6889
gen 6890
gen 6891
mp 6825 6830 6892
intro 6893
mp 6828 6829 6894
intro 6895
mp 6616 6821 6896
intro 6897
intro 6898
mp 6652 3279 3279
intro 6900
intro 6901
mp 6654 3279 6902
intro 6903
dne 6904
mp 6652 6899 6905
intro 6906
intro 6830
intro 6908
mp 6654 3279 6909
intro 6910
dne 6911
mp 6634 6907 6912
intro 6913
mp 6655 6914 3279
mp 6820 3279 6915
intro 6916
gen 6917
mp 6657 6788 6918
intro 6919
dne 6920
mp 6619 3279 6921
intro 6922
gen 6923
mp 6494 6594 6924
intro 6925
dne 6926
intro 6927
mp 6450 3279 3279
intro 6929
intro 6930
mp 6452 3279 6931
intro 6932
dne 6933
mp 6450 6928 6934
intro 6935
mp 6444 3279 3279
intro 6937
intro 6938
mp 6452 3279 6939
intro 6940
dne 6941
mp 6444 6936 6942
intro 6943
mp 6453 3279 3279
intro 6945
intro 6946
mp 6455 3279 6947
intro 6948
dne 6949
mp 6453 6944 6950
intro 6951
mp 933 3279 3279
intro 6953
intro 6954
mp 6455 3279 6955
intro 6956
dne 6957
mp 933 6952 6958
intro 6959
mp 6456 6960 3279
mp 6488 3279 6961
intro 6962
gen 6963
mp 6458 6475 6964
intro 6965
dne 6966
gen 6967
gen 6968
gen 6969
gen 6970
mp 1268 6441 6971
intro 6972
= 169 127
imp 6974 89
all 6975
imp 6976 89
imp 1251 6648
imp 6977 6978
all 6979
all 6980
imp 6981 89
all 6982
imp 6983 89
imp 968 6984
all 6985
= 25 17
imp 6987 89
all 6988
imp 6989 89
spec 6985 5 3279
spec 92 5 3279
mp 6990 6991 6992
intro 6993
= 169 220
imp 6995 89
all 6996
imp 6997 89
imp 6998 6978
all 6999
all 7000
imp 7001 89
all 7002
imp 7003 89
imp 1068 7004
imp 6985 7005
all 7006
= 2 17
imp 7008 89
all 7009
imp 7010 89
imp 706 1205
all 7012
all 7013
imp 7014 89
all 7015
imp 7016 89
imp 7011 7017
ind 6985
= 0 268
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 266 7024
imp 7025 89
imp 5352 7026
imp 706 7027
all 7028
all 7029
spec 7015 0 3279
= 169 17
imp 7032 89
all 7033
imp 7034 89
spec 181 5 3279
= 377 0
imp 7037 89
all 7038
imp 7039 89
imp 97 5632
imp 7040 7041
= 227 17
imp 7043 89
all 7044
imp 7045 89
= 227 5
imp 7047 89
all 7048
imp 7049 89
imp 108 7050
imp 7046 7051
all 7052
spec 125 6 3279
spec 7053 0 7054
spec 7042 5 7055
mp 706 7056 3279
spec 97 5 3279
mp 7011 7057 7058
mp 7035 7036 7059
intro 7060
dne 7061
intro 7062
intro 7063
gen 7064
gen 7065
mp 7030 7031 7066
intro 7067
intro 7068
mp 7018 7019 7069
mp 968 3279 3279
= 169 217
imp 7072 89
all 7073
imp 7074 89
imp 1284 1163
imp 7075 7076
all 7077
all 7078
imp 7079 89
all 7080
imp 7081 89
imp 5660 89
all 7083
imp 1251 89
all 7085
imp 7086 89
= 1275 268
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 266 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
all 7097
spec 781 216 3279
spec 7098 127 7099
spec 7087 5 7100
imp 5721 6726
imp 786 7102
all 7103
all 7104
imp 7105 89
all 7106
imp 7107 89
* 220 216
s 7109
= 169 7110
imp 7111 89
all 7112
imp 7113 89
* 1 7110
+ 7115 17
= 5 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7114 7121
imp 7122 89
imp 6857 6726
imp 1236 7124
all 7125
all 7126
imp 7127 89
imp 7123 7128
imp 7129 89
imp 7130 89
all 7131
= 754 216
imp 7133 89
all 7134
imp 7135 89
= 59 378
imp 7137 89
all 7138
imp 7139 89
imp 6503 7140
imp 933 7141
all 7142
* 217 378
s 7144
= 169 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 17
= 5 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
= 378 1277
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 1274 7163
imp 7164 89
= 112 1277
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 1274 7170
imp 7171 89
imp 7165 7172
imp 837 7173
all 7174
all 7175
imp 7176 89
imp 7158 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 6503 7182
imp 7143 7183
imp 7136 7184
= 754 378
imp 7186 89
all 7187
imp 7188 89
= 59 232
imp 7190 89
all 7191
imp 7192 89
imp 968 7193
imp 933 7194
all 7195
= 5 6247
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 6246 7201
imp 7202 89
= 232 5714
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 5712 7208
imp 7209 89
= 112 5714
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 5712 7215
imp 7216 89
imp 7210 7217
imp 1141 7218
all 7219
all 7220
imp 7221 89
imp 7203 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 6664 7227
imp 7196 7228
imp 7189 7229
all 7230
= 235 1149
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 1147 7236
imp 7237 89
imp 7238 1163
imp 1141 7239
all 7240
all 7241
imp 7242 89
imp 1137 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 968 7248
imp 1130 7249
imp 1123 7250
all 7251
all 7252
spec 1179 5 3279
spec 7253 112 7254
spec 7231 17 7255
spec 7185 1 7256
mp 1009 7257 3279
= 8 232
imp 7259 89
all 7260
imp 7261 89
imp 7262 7140
imp 933 7263
spec 7264 1 3279
mp 933 7265 3279
= 128 378
imp 7267 89
all 7268
imp 7269 89
= 25 216
imp 7271 89
all 7272
imp 7273 89
imp 6499 108
imp 7274 7275
spec 125 1 3279
spec 124 112 7277
spec 7276 216 7278
mp 1013 7279 3279
mp 7270 7280 3279
mp 6664 7266 7281
intro 7282
intro 7283
gen 7284
mp 1020 7258 7285
= 2040 127
imp 7287 89
all 7288
imp 7289 89
imp 6539 108
imp 5861 7291
spec 124 378 7277
spec 7292 112 7293
* 220 232
s 7295
= 7 7296
imp 7297 89
all 7298
imp 7299 89
* 1 7296
+ 7301 5
= 235 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
= 8 235
imp 7310 89
all 7311
imp 7312 89
imp 7309 7313
= 8 1275
imp 7315 89
all 7316
imp 7317 89
imp 1284 7318
all 7319
= 8 339
imp 7321 89
all 7322
imp 7323 89
imp 6235 7324
all 7325
all 7326
spec 1184 378 3279
spec 7327 216 7328
spec 7320 17 7329
spec 7314 1 7330
mp 5660 7331 3279
mp 7262 7294 7332
mp 7290 7333 3279
mp 1013 7286 7334
imp 5744 7172
imp 1359 7336
all 7337
all 7338
imp 7339 89
all 7340
imp 7341 89
spec 7340 1 3279
= 5 216
imp 7344 89
= 377 232
imp 7346 89
all 7347
imp 7348 89
= 378 6373
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 6372 7354
imp 7355 89
= 127 6373
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 6372 7361
imp 7362 89
imp 7356 7363
imp 7349 7364
= 216 5714
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 5712 7370
imp 7371 89
imp 7210 7372
imp 372 7373
all 7374
spec 7375 5 3279
spec 7365 1 7376
mp 1236 7377 3279
* 376 339
s 7379
= 7 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 5
= 300 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
imp 7393 7356
imp 7349 7394
imp 5768 7210
imp 372 7396
all 7397
spec 7398 5 3279
spec 7395 1 7399
mp 1236 7400 3279
mp 5721 7401 3279
mp 6857 7378 7402
intro 7403
= 25 378
imp 7405 89
all 7406
imp 7407 89
spec 5865 216 5866
spec 5872 216 5873
mp 786 7410 3279
mp 7408 7409 7411
mp 7345 7412 3279
mp 1236 7404 7413
mp 6726 3279 7414
intro 7415
* 6 235
s 7417
= 169 7418
imp 7419 89
all 7420
imp 7421 89
* 1 7418
+ 7423 17
= 127 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
subst 5900 5 216 3279 5902
* 379 1275
s 7433
= 7 7434
imp 7435 89
all 7436
imp 7437 89
* 1 7434
+ 7439 5
= 339 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7438 7445
imp 7446 89
* 233 235
s 7448
= 7 7449
imp 7450 89
all 7451
imp 7452 89
* 1 7449
+ 7454 5
= 127 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 7453 7460
imp 7461 89
= 227 7434
imp 7463 89
all 7464
imp 7465 89
+ 7439 127
= 339 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7466 7472
imp 7473 89
* 233 339
s 7475
= 299 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 216
= 300 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
= 7 7476
imp 7490 89
all 7491
imp 7492 89
+ 7481 5
= 300 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7493 7499
imp 7500 89
= 127 1
imp 7501 7502
imp 7489 7503
* 236 300
s 7505
= 169 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 17
= 330 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
= 7 7506
imp 7520 89
all 7521
imp 7522 89
+ 7511 5
= 330 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 104
imp 7519 7532
all 7533
* 376 330
s 7535
= 169 7536
imp 7537 89
all 7538
imp 7539 89
* 1 7536
+ 7541 17
= 255 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
= 7 7536
imp 7550 89
all 7551
imp 7552 89
+ 7541 5
= 255 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7553 7559
imp 7560 89
imp 7561 104
imp 7549 7562
all 7563
all 7564
= 1422 676
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 674 7570
imp 7571 89
= 1422 688
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 687 7577
imp 7578 89
imp 7579 104
imp 7572 7580
all 7581
all 7582
all 7583
spec 701 1275 3279
spec 7584 235 7585
spec 7565 216 7586
spec 7534 112 7587
spec 7504 1 7588
mp 7474 7589 3279
mp 7447 7590 3279
subst 7462 112 1 7591 3279
intro 7592
* 6 339
s 7594
= 169 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 17
= 300 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
= 1 378
refl 216
law 7610
subst 7609 216 5 7432 7611
subst 7608 5 216 7612 3279
mp 7447 7593 7613
subst 7431 216 5 7432 7614
mp 6726 3279 7615
intro 7616
mp 7345 7416 7617
intro 7618
dne 7619
intro 7620
intro 7621
gen 7622
gen 7623
mp 7105 7343 7624
intro 7625
intro 7626
mp 7127 3279 3279
intro 7628
intro 7629
mp 7129 3279 7630
intro 7631
dne 7632
mp 7127 7627 7633
intro 7634
mp 7123 3279 3279
intro 7636
intro 7637
mp 7129 3279 7638
intro 7639
dne 7640
mp 7123 7635 7641
intro 7642
mp 7130 7643 3279
mp 7342 3279 7644
intro 7645
gen 7646
mp 7132 7335 7647
intro 7648
dne 7649
mp 7108 3279 7650
intro 7651
gen 7652
mp 7084 7101 7653
intro 7654
dne 7655
mp 7082 3279 7656
intro 7657
gen 7658
mp 6983 7071 7659
intro 7660
dne 7661
intro 7662
= 25 168
imp 7664 89
all 7665
imp 7666 89
imp 186 108
imp 7667 7668
spec 124 193 7277
spec 7669 17 7670
spec 102 1 3279
mp 102 7671 7672
mp 1068 7673 3279
mp 968 7663 7674
intro 7675
intro 7676
gen 7677
mp 7007 7070 7678
mp 6986 6994 7679
intro 7680
intro 7681
intro 7682
gen 7683
gen 7684
gen 7685
gen 7686
mp 1218 6973 7687
intro 7688
mp 272 3279 3279
intro 7690
intro 7691
mp 274 3279 7692
intro 7693
dne 7694
+ 5 267
= 7696 127
spec 7272 267 3279
* 5 670
+ 17 7699
= 7700 1
= 1 216
refl 127
law 7703
subst 7702 127 268 3279 7704
= 25 42
spec 15 5 3279
spec 7706 267 7707
subst 7701 268 127 7705 7708
mp 7697 7698 7709
intro 7710
mp 7274 3279 7711
intro 7712
gen 7713
mp 271 7695 7714
intro 7715
dne 7716
intro 7717
gen 7718
gen 7719
gen 7720
gen 7721
mp 1185 7689 7722
intro 7723
= 7 127
imp 7725 89
all 7726
imp 7727 89
* 6 216
s 7729
* 7730 1
* 7110 17
s 7732
= 7731 7733
imp 7734 89
all 7735
imp 7736 89
imp 7728 7737
all 7738
imp 7739 89
all 7740
imp 204 1017
imp 933 7742
all 7743
* 6 378
s 7745
* 7746 1
* 5647 17
s 7748
= 7747 7749
imp 7750 89
all 7751
imp 7752 89
imp 1068 7753
all 7754
imp 7755 89
all 7756
imp 7757 89
imp 7744 7758
imp 1009 7759
spec 1085 17 3279
spec 7760 5 7761
mp 1123 7762 3279
mp 1130 7763 3279
= 377 7110
imp 7765 89
all 7766
imp 7767 89
+ 7115 112
= 5 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
imp 1251 6726
imp 1236 7777
all 7778
all 7779
imp 7780 89
imp 7776 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
* 670 5
s 7787
* 669 216
+ 7789 17
* 7788 7790
+ 216 7791
= 7792 676
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 674 7797
imp 7798 89
* 7145 112
s 7800
* 7144 232
+ 7802 127
* 7801 7803
+ 232 7804
= 7805 1149
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 1147 7810
imp 7811 89
imp 1156 7812
imp 1141 7813
all 7814
all 7815
imp 7816 89
imp 7799 7817
imp 7818 89
s 655
* 261 127
+ 7821 5
* 7820 7822
+ 127 7823
spec 7784 7824 3279
= 25 669
imp 7826 89
all 7827
imp 7828 89
imp 121 5871
spec 175 5 3279
spec 7830 261 7831
= 128 669
imp 7833 89
all 7834
imp 7835 89
= 25 127
imp 7837 89
all 7838
imp 7839 89
= 113 216
imp 7841 89
all 7842
imp 7843 89
imp 6499 121
imp 7844 7845
= 128 17
imp 7847 89
all 7848
imp 7849 89
imp 108 1189
imp 7850 7851
all 7852
spec 125 5 3279
spec 7853 112 7854
spec 7846 261 7855
mp 7840 7856 3279
+ 5525 1
= 7858 669
imp 7859 89
all 7860
imp 7861 89
= 128 5525
imp 7863 89
all 7864
imp 7865 89
* 51 216
= 6495 7867
imp 7868 89
all 7869
imp 7870 89
+ 7867 1
= 7872 5
imp 7873 89
all 7874
imp 7875 89
imp 7876 6499
imp 7871 7877
= 1658 17
imp 7879 89
all 7880
imp 7881 89
imp 108 6510
imp 7882 7883
all 7884
spec 125 112 3279
spec 7885 5502 7886
spec 7878 261 7887
= 112 5502
imp 7502 6499
spec 110 112 3279
spec 7890 5502 7891
= 1 5525
spec 56 112 3279
refl 5502
law 7895
subst 7893 5502 112 7894 7896
mp 7889 7892 7897
mp 7866 7888 7898
= 128 127
imp 7900 89
all 7901
imp 7902 89
= 754 376
imp 7904 89
all 7905
imp 7906 89
= 754 220
imp 7908 89
all 7909
imp 7910 89
= 7872 609
imp 7912 89
all 7913
imp 7914 89
imp 6499 7915
imp 7911 7916
= 754 217
imp 7918 89
all 7919
imp 7920 89
+ 5540 1
= 7922 857
imp 7923 89
all 7924
imp 7925 89
imp 108 7926
imp 7921 7927
all 7928
= 7922 148
imp 7930 89
all 7931
imp 7932 89
imp 108 7933
imp 1123 7934
all 7935
all 7936
spec 157 51 3279
spec 7937 168 7938
spec 7929 112 7939
spec 7917 112 7940
spec 758 17 3279
mp 7907 7941 7942
spec 92 112 3279
mp 7903 7943 7944
mp 7862 7899 7945
mp 7836 7857 7946
mp 7829 7832 7947
mp 674 3279 7948
* 1 7822
+ 7950 127
* 7951 262
+ 7952 5
= 7824 7953
spec 7794 7951 3279
s 1100
* 7956 7790
+ 216 7957
* 1 7790
+ 7959 216
* 7960 670
+ 7961 17
= 7958 7962
* 7110 1
s 7964
* 7109 378
+ 7966 5
* 7965 7967
+ 378 7968
* 1 7967
+ 7970 378
* 7971 7110
+ 7972 5
= 7969 7973
all 7974
* 7145 1
s 7976
* 7144 17
+ 7978 5
* 7977 7979
+ 17 7980
* 1 7979
+ 7982 17
* 7983 7145
+ 7984 5
= 7981 7985
all 7986
all 7987
spec 1098 261 3279
spec 7988 127 7989
spec 7975 5 7990
spec 7963 1 7991
mp 7954 7955 7992
intro 7993
mp 7796 7949 7994
intro 7995
mp 7799 3279 7996
* 1143 1
= 7998 7804
imp 7999 89
all 8000
imp 8001 89
* 6210 1
= 8003 5
imp 8004 89
all 8005
imp 8006 89
+ 235 5
= 8008 6247
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 6246 8013
imp 8014 89
imp 8007 8015
imp 6254 8016
+ 7966 112
* 7733 8018
= 169 6256
imp 8020 89
all 8021
imp 8022 89
+ 6261 17
= 1275 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8023 8029
imp 8030 89
* 6256 1
= 8032 5
imp 8033 89
all 8034
imp 8035 89
+ 1275 5
= 8037 8024
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 8023 8042
imp 8043 89
imp 8036 8044
imp 8031 8045
all 8046
= 169 6865
imp 8048 89
all 8049
imp 8050 89
+ 6870 17
= 339 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
* 6865 1
= 8060 5
imp 8061 89
all 8062
imp 8063 89
+ 339 5
= 8065 8052
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 8051 8070
imp 8071 89
imp 8064 8072
imp 8059 8073
all 8074
all 8075
= 300 676
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 674 8081
imp 8082 89
+ 300 5
= 8084 676
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 674 8089
imp 8090 89
imp 1104 8091
imp 8083 8092
all 8093
all 8094
all 8095
spec 1118 378 3279
spec 8096 216 8097
spec 8076 5 8098
spec 8047 1 8099
spec 8017 8019 8100
mp 1156 8101 3279
= 7998 7801
imp 8103 89
all 8104
imp 8105 89
* 379 232
s 8107
* 8108 127
s 8109
= 8003 8110
imp 8111 89
all 8112
imp 8113 89
* 8110 5
= 8003 8115
imp 8116 89
all 8117
imp 8118 89
imp 8114 8119
= 8032 17
imp 8121 89
all 8122
imp 8123 89
= 8032 69
imp 8125 89
all 8126
imp 8127 89
imp 8124 8128
all 8129
spec 953 7730 3279
spec 8130 7733 8131
spec 8120 8018 8132
= 7 378
imp 8134 89
all 8135
imp 8136 89
* 6 232
s 8138
* 8139 1
= 8140 8110
imp 8141 89
all 8142
imp 8143 89
imp 8137 8144
spec 8145 5 3279
mp 1141 8146 3279
mp 8106 8133 8147
mp 8002 8102 8148
intro 8149
intro 8150
gen 8151
gen 8152
mp 7816 7997 8153
intro 8154
mp 7819 7825 8155
intro 8156
mp 7786 3279 8157
intro 8158
gen 8159
mp 7741 7764 8160
intro 8161
dne 8162
intro 8163
intro 8164
intro 8165
gen 8166
gen 8167
gen 8168
gen 8169
mp 1180 7724 8170
intro 8171
mp 674 3279 3279
intro 8173
intro 8174
mp 682 3279 8175
intro 8176
dne 8177
mp 674 3279 8178
mp 680 3279 3279
intro 8180
intro 8181
mp 682 3279 8182
intro 8183
dne 8184
+ 378 17
= 8186 7769
imp 8187 89
all 8188
imp 8189 89
= 7964 17
imp 8191 89
all 8192
+ 7150 127
= 447 8194
imp 8195 89
all 8196
imp 8197 89
* 8 7110
+ 8199 112
= 8186 8200
spec 8196 8 3279
* 18 7145
+ 8203 127
= 6780 8204
* 5 7110
+ 8206 112
subst 3456 378 8207 3279 3458
* 17 7145
+ 8209 127
+ 8210 1
= 8211 8204
= 1 112
* 7145 5
= 1 8214
refl 7964
law 8216
subst 8215 7964 17 3279 8217
refl 17
law 8219
subst 8213 17 7964 8218 8220
+ 8210 8214
= 8222 1
* 1 3432
* 5 3432
* 5 216
+ 8226 112
+ 8225 8227
+ 5 8228
+ 3916 8229
+ 8224 8230
+ 1 8231
= 1 8204
= 8204 1
+ 8225 8226
+ 5 8235
+ 3916 8236
+ 8224 8237
+ 1 8238
+ 8239 112
* 216 378
* 5 8241
* 17 8241
* 17 378
+ 8243 8244
+ 17 8245
+ 707 8246
+ 8242 8247
+ 5 8248
+ 8249 127
= 8250 1
+ 8238 112
+ 1 8252
+ 8248 127
+ 5 8254
= 8255 8
= 8254 1
+ 8237 112
+ 8224 8258
+ 8247 127
+ 8242 8260
+ 8242 1
= 8261 8262
= 8260 1
+ 8236 112
+ 3916 8265
+ 8246 127
+ 707 8267
+ 707 1
= 8268 8269
= 8267 1
+ 8235 112
+ 5 8272
+ 8245 127
+ 17 8274
= 8275 25
+ 8245 1
+ 8244 1
+ 8243 8278
= 8277 8279
* 378 232
* 112 8281
+ 8282 5
+ 8283 1
+ 8282 8
= 8284 8285
all 8286
spec 23 8225 3279
spec 8287 8226 8288
spec 8280 112 8289
refl 8273
law 8291
subst 8276 8272 8228 8290 8292
+ 8246 1
+ 17 8277
= 8294 8295
+ 112 8
= 159 8297
all 8298
spec 23 5 3279
spec 8299 8235 8300
spec 8296 112 8301
subst 8271 8273 8229 8293 8302
refl 8266
law 8304
subst 8270 8265 8229 8303 8305
+ 8247 1
+ 707 8294
= 8307 8308
* 17 232
+ 8310 5
+ 8311 1
+ 8310 8
= 8312 8313
all 8314
spec 23 3916 3279
spec 8315 8236 8316
spec 8309 112 8317
subst 8264 8266 8230 8306 8318
refl 8259
law 8320
subst 8263 8258 8230 8319 8321
+ 8248 1
+ 8242 8307
= 8323 8324
* 17 8281
+ 8326 5
+ 8327 1
+ 8326 8
= 8328 8329
all 8330
spec 23 8224 3279
spec 8331 8237 8332
spec 8325 112 8333
subst 8257 8259 8231 8322 8334
refl 8253
law 8336
subst 8256 8252 8231 8335 8337
+ 8249 1
+ 5 8323
= 8339 8340
spec 23 1 3279
spec 22 8238 8342
spec 8341 112 8343
subst 8251 8253 8232 8338 8344
+ 1 127
= 8204 8346
= 8203 1
+ 3432 216
+ 51 8349
* 13 8350
+ 5 17
+ 8241 378
+ 51 8353
* 8352 8354
= 8355 1
+ 8224 3916
+ 1 8357
+ 8358 8236
+ 8242 707
+ 5 8360
+ 8361 8246
= 8362 1
+ 8357 8236
+ 1 8364
+ 8360 8246
+ 5 8366
= 8367 8
+ 8360 1
+ 8242 8269
= 8369 8370
spec 8331 3916 8332
spec 8371 8236 8372
refl 8365
law 8374
subst 8368 8364 8238 8373 8375
+ 8361 1
+ 5 8369
= 8377 8378
spec 22 8357 8342
spec 8379 8236 8380
subst 8363 8365 8239 8376 8381
* 1 8350
* 5 8350
+ 8383 8384
* 5 8354
* 17 8354
+ 8386 8387
= 8388 1
+ 8358 8384
+ 8361 8387
= 8391 8377
= 8387 1
* 5 51
* 5 8349
+ 8394 8395
* 17 51
* 17 8353
+ 8397 8398
= 8399 1
+ 5 8395
+ 17 8398
= 8402 25
+ 8241 1
* 17 8404
+ 8243 70
= 8405 8406
* 112 8
+ 148 942
= 8408 8409
all 8410
spec 74 5 3279
spec 8411 3432 8412
spec 8407 216 8413
refl 8401
law 8415
subst 8403 8395 8235 8414 8416
+ 1 8398
= 8399 8418
spec 53 5 3279
refl 8396
law 8421
subst 8419 8394 5 8420 8422
subst 8400 8401 8236 8417 8423
* 17 754
+ 8397 70
= 8425 8426
spec 8411 51 8412
spec 8427 8349 8428
subst 8393 8396 8236 8424 8429
refl 8390
law 8431
subst 8392 8384 8236 8430 8432
+ 1 8387
= 8388 8434
= 8386 1
* 1 8349
+ 52 8437
* 5 8353
+ 8394 8439
= 8440 1
+ 1 8437
+ 5 8439
= 8443 8
* 5 8404
+ 8242 59
= 8445 8446
spec 74 1 3279
spec 73 3432 8448
spec 8447 216 8449
refl 8442
law 8451
subst 8444 8437 8357 8450 8452
+ 1 8439
= 8440 8454
spec 53 1 3279
refl 8438
law 8457
subst 8455 52 1 8456 8458
subst 8441 8442 8358 8453 8459
* 5 754
+ 8394 59
= 8461 8462
spec 73 51 8448
spec 8463 8349 8464
subst 8436 8438 8358 8460 8465
refl 8385
law 8467
subst 8435 8383 8358 8466 8468
subst 8389 8390 8359 8433 8469
* 8352 1
+ 59 70
= 8471 8472
spec 80 1 3279
spec 79 5 8474
spec 8473 8350 8475
subst 8356 8385 8359 8470 8476
subst 8356 8359 8239 8382 8477
* 13 7110
* 8352 7145
= 8480 8471
= 7145 1
+ 8349 51
+ 8353 51
= 8484 1
+ 51 216
+ 3432 8486
+ 8241 754
+ 51 8404
= 8488 8489
+ 8281 8
+ 8281 1
+ 5 8492
= 8491 8493
all 8494
spec 34 3432 3279
spec 8495 51 8496
spec 8490 216 8497
+ 216 51
+ 3432 8499
+ 378 51
+ 8241 8501
= 8502 8404
+ 1 378
= 1658 8504
spec 15 216 3279
spec 8505 51 8506
refl 8500
law 8508
subst 8503 8499 8486 8507 8509
+ 8353 1
+ 8241 1658
= 8511 8512
+ 8281 5
+ 8514 1
= 8515 8491
all 8516
spec 23 3432 3279
spec 8517 216 8518
spec 8513 51 8519
subst 8485 8500 8487 8510 8520
subst 8485 8487 8350 8498 8521
s 8349
= 1 8484
+ 8349 0
s 8525
+ 8353 0
s 8527
= 8528 193
add0 8349
law 8530
refl 8526
law 8532
subst 8529 8525 8349 8531 8533
addS 8349 0
law 8535
subst 8485 8526 8523 8534 8536
refl 8483
law 8538
subst 8524 8483 8523 8537 8539
= 7145 193
= 7144 1
+ 51 127
* 8543 216
* 8486 378
= 8545 1
+ 216 3432
spec 8505 3432 8506
+ 7867 3432
* 51 378
+ 8550 8241
+ 1 8241
= 8551 8552
spec 56 216 3279
refl 8549
law 8555
subst 8553 7867 216 8554 8556
* 8486 1
+ 55 2150
= 8558 8559
+ 51 5
* 8561 1
+ 55 59
= 8562 8563
all 8564
spec 80 51 3279
spec 8565 127 8566
spec 8560 216 8567
subst 8546 8549 8547 8557 8568
subst 8546 8547 8349 8548 8569
* 1 378
= 7144 8571
= 217 1
+ 127 51
+ 1 216
= 6495 8575
spec 15 127 3279
spec 8576 51 8577
= 1 8499
= 8499 1
+ 127 0
s 8581
+ 216 0
s 8583
= 8584 193
add0 127
law 8586
refl 8582
law 8588
subst 8585 8581 127 8587 8589
addS 127 0
law 8591
subst 8580 8582 220 8590 8592
refl 8574
law 8594
subst 8579 8574 220 8593 8595
subst 8573 8574 8543 8578 8596
refl 7109
law 8598
subst 8572 220 8543 8597 8599
subst 8542 8544 8349 8570 8600
refl 7110
law 8602
subst 8541 7109 8349 8601 8603
subst 8482 8523 8483 8540 8604
subst 8482 8483 8350 8522 8605
refl 8479
law 8607
subst 8481 7110 8350 8606 8608
= 8203 7150
spec 7706 1 7707
refl 8199
law 8612
subst 8610 8 13 8611 8613
subst 8348 8479 8351 8609 8614
subst 8348 8351 8239 8478 8615
refl 8200
law 8617
subst 8347 8199 8239 8616 8618
subst 8234 8240 8232 8345 8619
subst 8233 8200 8232 8620 8618
+ 8229 8358
+ 8244 127
+ 8243 8623
+ 17 8624
+ 8625 8361
= 8626 1
+ 3916 8228
+ 8224 8628
+ 1 8629
+ 5 8630
+ 707 8624
+ 8242 8632
+ 5 8633
+ 17 8634
= 8635 1
+ 5 8629
+ 1 8637
+ 17 8633
+ 5 8639
= 8640 8
= 8639 1
+ 5 8628
+ 8224 8643
+ 17 8632
+ 8242 8645
= 8646 8262
+ 17 8269
+ 707 25
= 8648 8649
+ 5 113
= 8297 8651
all 8652
spec 34 5 3279
spec 8653 3916 8654
spec 8650 8228 8655
refl 8644
law 8657
subst 8647 8643 8230 8656 8658
+ 17 8262
+ 8242 25
= 8660 8661
spec 8653 8224 8654
spec 8662 8628 8663
subst 8642 8644 8231 8659 8664
refl 8638
law 8666
subst 8641 8637 8231 8665 8667
spec 8653 1 8654
spec 32 8629 8669
subst 8636 8638 8232 8668 8670
+ 8228 8358
+ 5 8672
+ 8624 8361
+ 17 8674
= 8675 25
= 8674 1
+ 3916 8227
+ 8224 8678
+ 1 8679
+ 8225 8680
+ 707 8623
+ 8242 8682
+ 5 8683
+ 8243 8684
= 8685 1
+ 8225 8679
+ 1 8687
+ 8243 8683
+ 5 8689
= 8690 8
= 8689 1
+ 8225 8678
+ 8224 8693
+ 8243 8682
+ 8242 8695
= 8696 8262
+ 8243 8269
+ 8243 1
+ 707 8699
= 8698 8700
+ 8282 1
+ 5 8702
= 8285 8703
all 8704
spec 34 8225 3279
spec 8705 3916 8706
spec 8701 8227 8707
refl 8694
law 8709
subst 8697 8693 8628 8708 8710
+ 8243 8262
+ 8242 8699
= 8712 8713
spec 8705 8224 8706
spec 8714 8678 8715
subst 8692 8694 8629 8711 8716
refl 8688
law 8718
subst 8691 8687 8629 8717 8719
+ 8243 8
+ 5 8699
= 8721 8722
spec 8705 1 8706
spec 8723 8679 8724
subst 8686 8688 8630 8720 8725
+ 8227 8358
+ 8225 8727
+ 8623 8361
+ 8243 8729
= 8730 8699
= 8729 1
+ 3916 112
+ 8224 8733
+ 1 8734
+ 8226 8735
+ 707 127
+ 8242 8737
+ 5 8738
+ 8244 8739
= 8740 1
+ 8226 8734
+ 1 8742
+ 8244 8738
+ 5 8744
= 8745 8
= 8744 1
+ 8226 8733
+ 8224 8748
+ 8244 8737
+ 8242 8750
= 8751 8262
+ 8244 8269
+ 707 8278
= 8753 8754
+ 5226 8
+ 5226 1
+ 5 8757
= 8756 8758
all 8759
spec 34 8226 3279
spec 8760 3916 8761
spec 8755 112 8762
refl 8749
law 8764
subst 8752 8748 8678 8763 8765
+ 8244 8262
+ 8242 8278
= 8767 8768
spec 8760 8224 8761
spec 8769 8733 8770
subst 8747 8749 8679 8766 8771
refl 8743
law 8773
subst 8746 8742 8679 8772 8774
+ 8244 8
+ 5 8278
= 8776 8777
spec 8760 1 8761
spec 8778 8734 8779
subst 8741 8743 8680 8775 8780
+ 112 8358
+ 8226 8782
+ 127 8361
+ 8244 8784
= 8785 8278
= 8784 1
+ 112 8357
+ 1 8788
+ 127 8360
+ 5 8790
= 8791 8
= 8790 1
+ 112 3916
+ 8224 8794
+ 127 707
+ 8242 8796
= 8797 8262
= 128 8346
spec 15 112 3279
spec 8799 3916 8800
refl 8795
law 8802
subst 8798 8794 8733 8801 8803
+ 127 8262
+ 8242 128
= 8805 8806
+ 216 8
+ 5 6495
= 8808 8809
all 8810
spec 34 112 3279
spec 8811 8224 8812
spec 8807 3916 8813
subst 8793 8795 8734 8804 8814
refl 8789
law 8816
subst 8792 8788 8734 8815 8817
+ 127 8
+ 5 128
= 8819 8820
spec 8811 1 8812
spec 8821 8357 8822
subst 8787 8789 8735 8818 8823
refl 8783
law 8825
subst 8786 8782 8735 8824 8826
+ 8623 1
+ 8244 128
= 8828 8829
+ 5226 5
+ 8831 1
= 8832 8756
all 8833
spec 23 8226 3279
spec 8834 112 8835
spec 8830 8358 8836
subst 8732 8783 8736 8827 8837
subst 8732 8736 8680 8781 8838
refl 8728
law 8840
subst 8731 8727 8680 8839 8841
+ 8624 1
+ 8243 8828
= 8843 8844
spec 8287 8227 8288
spec 8845 8358 8846
subst 8677 8728 8681 8842 8847
subst 8677 8681 8630 8726 8848
refl 8673
law 8850
subst 8676 8672 8630 8849 8851
+ 8625 1
+ 17 8843
= 8853 8854
spec 8299 8228 8300
spec 8855 8358 8856
subst 8627 8673 8631 8852 8857
subst 8627 8631 8232 8671 8858
+ 8229 7964
+ 8625 8214
= 8861 8853
= 8214 1
* 8350 1
* 8354 5
= 8865 1
* 8349 1
+ 55 8867
* 8353 5
+ 240 8869
= 8870 1
+ 1 8867
+ 5 8869
= 8873 8
= 8869 1
* 3432 1
+ 8876 2150
* 8241 5
* 378 5
+ 8878 8879
= 8880 1
+ 8224 2150
+ 8242 8879
= 8883 8262
= 2485 8571
spec 66 216 3279
spec 8885 1 8886
refl 8882
law 8888
subst 8884 2150 3916 8887 8889
+ 1 8879
= 8880 8891
= 8878 1
* 127 3916
* 216 707
= 8895 1
* 3548 216
* 8226 1
* 5 2150
= 8898 8899
spec 85 127 3508
spec 8900 216 8901
* 1770 216
* 3295 378
= 8904 8571
= 2150 3916
spec 66 127 3279
spec 8906 1 8907
refl 8903
law 8909
subst 8905 1770 3548 8908 8910
= 1 8904
* 3295 1
* 216 59
= 8913 8914
* 8879 1
* 378 59
= 8916 8917
all 8918
spec 86 127 3279
spec 8919 1 8920
spec 8915 216 8921
subst 8912 8903 8894 8922 8910
subst 8896 8903 8897 8911 8923
subst 8896 8897 8224 8902 8924
* 127 2150
* 216 8879
= 8927 2150
refl 8926
law 8929
subst 8928 2150 3916 8887 8930
* 8241 1
* 216 2485
= 8932 8933
spec 8919 216 8920
spec 8934 1 8935
subst 8893 8926 8894 8931 8936
subst 8893 8894 8224 8925 8937
refl 8877
law 8939
subst 8892 8876 8224 8938 8940
subst 8881 8882 8357 8890 8941
* 8353 1
+ 8932 2485
= 8943 8944
* 8514 1
* 8281 1
+ 8947 59
= 8946 8948
all 8949
spec 80 3432 3279
spec 8950 216 8951
spec 8945 1 8952
subst 8875 8877 8357 8942 8953
refl 8872
law 8955
subst 8874 8867 8357 8954 8956
+ 1 8869
= 8870 8958
spec 56 1 3279
refl 8868
law 8961
subst 8959 55 1 8960 8962
subst 8871 8872 8358 8957 8963
* 8354 1
+ 55 8943
= 8965 8966
spec 8565 8349 8566
spec 8967 1 8968
subst 8866 8868 8358 8964 8969
= 8214 64
subst 8971 7110 8350 8606 8217
subst 8863 8864 8358 8970 8972
refl 8860
law 8974
subst 8862 7964 8358 8973 8975
+ 1 8214
= 8222 8977
= 8210 1
= 8210 8346
= 8209 1
= 8209 70
refl 8206
law 8983
subst 8982 7110 8350 8606 8984
subst 8981 8384 8236 8430 8985
refl 8207
law 8987
subst 8980 8206 8236 8986 8988
subst 8979 8265 8229 8303 8989
+ 8207 7964
refl 8991
law 8992
subst 8978 8207 8229 8990 8993
subst 8223 8860 8622 8976 8994
subst 8223 8622 8232 8859 8995
subst 8223 8232 8200 8621 8996
subst 8212 7964 17 8221 8997
subst 8205 8207 378 8208 8998
mp 8201 8202 8999
intro 9000
mp 8198 3279 9001
intro 9002
gen 9003
mp 8193 3279 9004
intro 9005
dne 9006
mp 8190 3279 9007
intro 9008
gen 9009
mp 679 8185 9010
intro 9011
dne 9012
mp 1109 8179 9013
intro 9014
intro 9015
intro 9016
gen 9017
gen 9018
gen 9019
gen 9020
gen 9021
mp 1119 8172 9022
intro 9023
+ 3437 17
* 1219 9025
+ 112 9026
= 9027 1
* 1 1390
* 1 3475
* 112 112
* 17 9031
* 1 9032
+ 17 3475
+ 5 9034
+ 9033 9035
+ 9030 9036
+ 9029 9037
+ 64 9038
* 5 9025
+ 9040 112
* 9041 220
+ 9042 17
= 1 9043
= 9043 1
+ 9033 9034
+ 9030 9046
+ 9029 9047
+ 64 9048
+ 9049 5
* 5 5378
* 5 3429
* 127 127
* 112 9053
* 5 9054
+ 112 3429
+ 9055 9056
+ 9052 9057
+ 9051 9058
+ 3489 9059
+ 9060 17
= 9061 1
+ 9048 5
+ 64 9063
+ 9059 17
+ 3489 9065
+ 3489 1
= 9066 9067
= 9065 1
+ 9047 5
+ 9029 9070
+ 9058 17
+ 9051 9072
+ 9051 1
= 9073 9074
= 9072 1
+ 9046 5
+ 9030 9077
+ 9057 17
+ 9052 9079
+ 9052 1
= 9080 9081
= 9079 1
+ 9034 5
+ 9033 9084
+ 9056 17
+ 9055 9086
+ 9055 1
= 9087 9088
= 9086 1
+ 5 3475
+ 17 9091
+ 112 25
+ 17 113
= 9093 9094
all 8821
spec 34 17 3279
spec 9096 5 9097
spec 9095 3475 9098
+ 3475 5
+ 17 9100
+ 3429 17
+ 112 9102
= 9103 113
spec 3481 5 3482
refl 9101
law 9106
subst 9104 9100 9091 9105 9107
+ 9056 1
+ 112 3479
= 9109 9110
+ 6582 1
= 9112 8819
all 9113
spec 23 17 3279
spec 9114 3475 9115
spec 9111 5 9116
subst 9090 9101 9092 9108 9117
subst 9090 9092 9035 9099 9118
refl 9085
law 9120
subst 9089 9084 9035 9119 9121
+ 9057 1
+ 9055 9109
= 9123 9124
* 216 216
* 127 9126
* 17 9127
+ 9128 5
+ 9129 1
+ 9128 8
= 9130 9131
all 9132
spec 23 9033 3279
spec 9133 9034 9134
spec 9125 5 9135
subst 9083 9085 9036 9122 9136
refl 9078
law 9138
subst 9082 9077 9036 9137 9139
+ 9058 1
+ 9052 9123
= 9141 9142
* 17 3432
+ 9144 5
+ 9145 1
+ 9144 8
= 9146 9147
all 9148
spec 23 9030 3279
spec 9149 9046 9150
spec 9143 5 9151
subst 9076 9078 9037 9140 9152
refl 9071
law 9154
subst 9075 9070 9037 9153 9155
+ 9059 1
+ 9051 9141
= 9157 9158
* 17 1325
+ 9160 5
+ 9161 1
+ 9160 8
= 9162 9163
all 9164
spec 23 9029 3279
spec 9165 9047 9166
spec 9159 5 9167
subst 9069 9071 9038 9156 9168
refl 9064
law 9170
subst 9068 9063 9038 9169 9171
+ 9060 1
+ 3489 9157
= 9173 9174
+ 9100 1
+ 3475 8
= 9176 9177
all 9178
spec 23 64 3279
spec 9179 9048 9180
spec 9175 5 9181
subst 9062 9064 9039 9172 9182
= 9043 42
= 9042 1
+ 9030 17
+ 64 9186
+ 51 112
* 9187 9188
+ 9052 112
+ 3489 9190
* 9191 8543
= 9192 1
+ 64 9029
+ 9194 9047
+ 3489 9051
+ 9196 1
+ 3489 9074
= 9197 9198
spec 9179 9029 9180
spec 9199 9047 9200
* 64 9188
* 9186 9188
+ 9202 9203
* 3489 8543
* 9190 8543
+ 9205 9206
= 9207 1
+ 9194 9203
+ 9196 9206
= 9210 9197
= 9206 1
+ 9030 9033
+ 9213 9034
+ 9052 9055
+ 9215 1
+ 9052 9088
= 9216 9217
spec 9149 9033 9150
spec 9218 9034 9219
* 9030 9188
* 17 9188
+ 9221 9222
* 9052 8543
* 112 8543
+ 9224 9225
= 9226 1
+ 9213 9222
+ 9215 9225
= 9229 9216
= 9225 1
+ 8397 3475
* 112 51
+ 9233 3429
= 9234 3480
spec 53 17 3279
refl 9232
law 9237
subst 9235 8397 17 9236 9238
* 112 754
+ 9233 942
= 9240 9241
* 127 8
* 127 5
+ 9244 1770
= 9243 9245
all 9246
spec 74 17 3279
spec 9247 51 9248
spec 9242 112 9249
subst 9231 9232 9034 9239 9250
refl 9228
law 9252
subst 9230 9222 9034 9251 9253
+ 1 9225
= 9226 9255
= 9224 1
* 9030 51
* 9030 112
+ 9258 9259
* 9052 51
* 9052 127
+ 9261 9262
= 9263 1
+ 9030 9259
+ 9052 9262
= 9266 9081
= 9262 1
* 3475 112
* 1 9269
* 3429 127
* 5 9271
= 9272 59
* 3429 1
* 112 1770
= 9274 9275
* 9244 1
* 127 59
= 9277 9278
all 9279
spec 86 17 3279
spec 9280 112 9281
spec 9276 112 9282
refl 9270
law 9284
subst 9273 9269 9032 9283 9285
* 9052 1
* 5 9274
= 9287 9288
spec 85 3475 3508
spec 9289 112 9290
subst 9268 9270 9033 9286 9291
refl 9265
law 9293
subst 9267 9259 9033 9292 9294
+ 1 9262
= 9263 9296
spec 53 9030 3279
refl 9260
law 9299
subst 9297 9258 9030 9298 9300
subst 9264 9265 9213 9295 9301
* 9052 754
+ 9261 9287
= 9303 9304
* 9144 8
* 9144 5
* 9144 1
+ 9307 9308
= 9306 9309
all 9310
spec 74 9030 3279
spec 9311 51 9312
spec 9305 112 9313
subst 9257 9260 9213 9302 9314
refl 9223
law 9316
subst 9256 9221 9213 9315 9317
subst 9227 9228 9214 9254 9318
* 9190 1
+ 9287 942
= 9320 9321
* 9145 1
+ 9308 59
= 9323 9324
all 9325
spec 80 9030 3279
spec 9326 17 9327
spec 9322 9188 9328
subst 9212 9223 9214 9319 9329
subst 9212 9214 9047 9220 9330
refl 9209
law 9332
subst 9211 9203 9047 9331 9333
+ 1 9206
= 9207 9335
= 9205 1
* 64 51
* 64 112
+ 9338 9339
* 3489 51
* 3489 127
+ 9341 9342
= 9343 1
+ 64 9339
+ 3489 9342
= 9346 9067
spec 3563 112 3564
refl 9345
law 9349
subst 9347 9339 9029 9348 9350
+ 1 9342
= 9343 9352
spec 53 64 3279
refl 9340
law 9355
subst 9353 9338 64 9354 9356
subst 9344 9345 9194 9351 9357
* 3489 754
+ 9341 3561
= 9359 9360
* 3475 8
* 3475 5
* 3475 1
+ 9363 9364
= 9362 9365
all 9366
spec 74 64 3279
spec 9367 51 9368
spec 9361 112 9369
subst 9337 9340 9194 9358 9370
refl 9204
law 9372
subst 9336 9202 9194 9371 9373
subst 9208 9209 9195 9334 9374
* 9191 1
+ 3561 9320
= 9376 9377
* 9100 1
+ 9364 59
= 9379 9380
all 9381
spec 80 64 3279
spec 9382 9186 9383
spec 9378 9188 9384
subst 9193 9204 9195 9375 9385
subst 9193 9195 9049 9201 9386
* 9187 376
* 9191 220
= 9389 9376
= 220 1
+ 112 51
spec 8799 51 8800
= 1 8574
= 8574 1
+ 112 0
s 9396
= 8582 193
add0 112
law 9399
refl 9397
law 9401
subst 9398 9396 112 9400 9402
addS 112 0
law 9404
subst 9395 9397 376 9403 9405
refl 9392
law 9407
subst 9394 9392 376 9406 9408
subst 9391 9392 9188 9393 9409
refl 9388
law 9411
subst 9390 376 9188 9410 9412
* 1 220
= 9042 9414
= 9041 1
+ 64 9030
+ 9417 17
+ 3489 9052
+ 9419 1
+ 3489 9081
= 9420 9421
spec 9179 9030 9180
spec 9422 17 9423
= 9041 6780
= 9040 1
* 1 9091
* 5 25
+ 3489 59
= 9428 9429
spec 73 5 8448
spec 9430 3475 9431
= 9040 59
= 9025 1
= 9025 42
refl 1088
law 9436
subst 9435 998 3475 3551 9437
subst 9434 9100 9091 9105 9438
refl 1091
law 9440
subst 9433 1088 9091 9439 9441
subst 9426 9427 9417 9432 9442
refl 1092
law 9444
subst 9425 1091 9417 9443 9445
subst 9416 9418 9187 9424 9446
refl 1093
law 9448
subst 9415 1092 9187 9447 9449
subst 9185 9388 9189 9413 9450
subst 9185 9189 9049 9387 9451
refl 1094
law 9453
subst 9184 1093 9049 9452 9454
subst 9045 9050 9039 9183 9455
subst 9044 1094 9039 9456 9454
+ 9033 9091
+ 9030 9458
+ 9029 9459
+ 64 9460
+ 17 9461
+ 17 3429
+ 9055 9463
+ 9052 9464
+ 9051 9465
+ 3489 9466
+ 112 9467
= 9468 1
+ 17 9460
+ 64 9470
+ 112 9466
+ 3489 9472
= 9473 9067
= 9472 1
+ 17 9459
+ 9029 9476
+ 112 9465
+ 9051 9478
= 9479 9074
= 9478 1
+ 17 9458
+ 9030 9482
+ 112 9464
+ 9052 9484
= 9485 9081
= 9484 1
+ 9033 9092
+ 112 9463
+ 9055 9489
= 9490 9088
refl 9488
law 9492
subst 9491 9092 9035 9099 9493
+ 112 9088
+ 9055 113
= 9495 9496
spec 9096 9033 9097
spec 9497 9091 9498
subst 9487 9488 9036 9494 9499
refl 9483
law 9501
subst 9486 9482 9036 9500 9502
+ 112 9081
+ 9052 113
= 9504 9505
spec 9096 9030 9097
spec 9506 9458 9507
subst 9481 9483 9037 9503 9508
refl 9477
law 9510
subst 9480 9476 9037 9509 9511
+ 112 9074
+ 9051 113
= 9513 9514
spec 9096 9029 9097
spec 9515 9459 9516
subst 9475 9477 9038 9512 9517
refl 9471
law 9519
subst 9474 9470 9038 9518 9520
+ 112 9067
+ 3489 113
= 9522 9523
spec 9096 64 9097
spec 9524 9460 9525
subst 9469 9471 9039 9521 9526
= 9027 113
= 9026 1
+ 1 884
+ 51 9530
* 9531 9091
+ 5 3430
+ 51 9533
* 9534 9463
= 9535 1
+ 9029 9213
+ 64 9537
+ 9091 9538
+ 9051 9215
+ 3489 9540
+ 9463 9541
= 9542 1
+ 9033 3475
+ 9030 9544
+ 9029 9545
+ 64 9546
+ 5 9547
+ 9055 3429
+ 9052 9549
+ 9051 9550
+ 3489 9551
+ 17 9552
= 9553 1
+ 5 9546
+ 64 9555
+ 17 9551
+ 3489 9557
= 9558 9067
= 9557 1
+ 5 9545
+ 9029 9561
+ 17 9550
+ 9051 9563
= 9564 9074
= 9563 1
+ 5 9544
+ 9030 9567
+ 17 9549
+ 9052 9569
= 9570 9081
+ 17 9088
+ 9055 25
= 9572 9573
spec 8653 9033 8654
spec 9574 3475 9575
refl 9568
law 9577
subst 9571 9567 9458 9576 9578
+ 17 9081
+ 9052 25
= 9580 9581
spec 8653 9030 8654
spec 9582 9544 9583
subst 9566 9568 9459 9579 9584
refl 9562
law 9586
subst 9565 9561 9459 9585 9587
+ 17 9074
+ 9051 25
= 9589 9590
spec 8653 9029 8654
spec 9591 9545 9592
subst 9560 9562 9460 9588 9593
refl 9556
law 9595
subst 9559 9555 9460 9594 9596
+ 17 9067
+ 3489 25
= 9598 9599
spec 8653 64 8654
spec 9600 9546 9601
subst 9554 9556 9461 9597 9602
+ 3475 9538
+ 5 9604
+ 3429 9541
+ 17 9606
= 9607 25
= 9606 1
+ 3475 9537
+ 64 9610
+ 3429 9540
+ 3489 9612
= 9613 9067
= 9612 1
+ 3475 9213
+ 9029 9616
+ 3429 9215
+ 9051 9618
= 9619 9074
= 9618 1
+ 3475 9033
+ 9030 9622
+ 3429 9055
+ 9052 9624
= 9625 9081
spec 3481 9033 3482
refl 9623
law 9628
subst 9626 9622 9544 9627 9629
+ 3429 9081
+ 9052 3479
= 9631 9632
+ 3432 8
+ 5 3898
= 9634 9635
all 9636
spec 34 3475 3279
spec 9637 9030 9638
spec 9633 9033 9639
subst 9621 9623 9545 9630 9640
refl 9617
law 9642
subst 9620 9616 9545 9641 9643
+ 3429 9074
+ 9051 3479
= 9645 9646
spec 9637 9029 9638
spec 9647 9213 9648
subst 9615 9617 9546 9644 9649
refl 9611
law 9651
subst 9614 9610 9546 9650 9652
+ 3429 9067
+ 3489 3479
= 9654 9655
spec 9637 64 9638
spec 9656 9537 9657
subst 9609 9611 9547 9653 9658
refl 9605
law 9660
subst 9608 9604 9547 9659 9661
+ 9463 1
+ 17 3479
= 9663 9664
spec 8299 3475 8300
spec 9665 9538 9666
subst 9543 9605 9548 9662 9667
subst 9543 9548 9461 9603 9668
* 51 9091
* 9530 9091
+ 9670 9671
* 51 9463
* 9533 9463
+ 9673 9674
= 9675 1
+ 9091 9671
+ 9463 9674
= 9678 9663
= 9674 1
+ 9029 9033
+ 9417 9681
+ 9051 9055
+ 9419 9683
= 9684 1
+ 9030 9681
+ 64 9686
+ 9052 9683
+ 3489 9688
= 9689 9067
+ 9052 9074
+ 9051 9081
= 9691 9692
+ 9144 1
+ 5 9694
= 9147 9695
all 9696
spec 34 9030 3279
spec 9697 9029 9698
spec 9693 9033 9699
refl 9687
law 9701
subst 9690 9686 9537 9700 9702
spec 9422 9681 9423
subst 9685 9687 9538 9703 9704
* 884 9091
+ 9427 9706
* 5 9463
* 3430 9463
+ 9708 9709
= 9710 1
+ 9417 9706
+ 9419 9709
= 9713 9420
= 9709 1
* 884 5
* 884 3475
+ 9716 9717
* 3430 17
* 3430 3429
+ 9719 9720
= 9721 1
+ 9029 9717
+ 9051 9720
= 9724 9074
= 9720 1
* 112 3475
* 1 9727
* 127 3429
* 5 9729
= 9730 59
= 9729 1
* 998 112
* 3437 127
= 9734 3548
refl 9733
law 9736
subst 9735 998 3475 3551 9737
= 1 9734
* 3437 1
* 127 942
= 9740 9741
all 8915
spec 86 112 3279
spec 9743 17 9744
spec 9742 112 9745
subst 9739 9733 9727 9746 9737
subst 9732 9733 9269 9738 9747
subst 9732 9269 9032 9283 9748
refl 9728
law 9750
subst 9731 9727 9032 9749 9751
* 3430 1
* 5 1770
= 9753 9754
spec 85 112 3508
spec 9755 3475 9756
subst 9726 9728 9033 9752 9757
refl 9723
law 9759
subst 9725 9717 9033 9758 9760
+ 1 9720
= 9721 9762
= 9719 1
* 1 148
* 5 146
= 9766 59
spec 3549 5 3550
refl 9765
law 9769
subst 9767 148 1390 9768 9770
spec 9755 5 9756
subst 9764 9765 9029 9771 9772
refl 9718
law 9774
subst 9763 9716 9029 9773 9775
subst 9722 9723 9681 9761 9776
* 3430 25
+ 9719 9753
= 9778 9779
* 3433 8
* 3433 5
* 3433 1
+ 9782 9783
= 9781 9784
all 9785
spec 74 884 3279
spec 9786 5 9787
spec 9780 3475 9788
subst 9715 9718 9681 9777 9789
refl 9712
law 9791
subst 9714 9706 9681 9790 9792
+ 1 9709
= 9710 9794
refl 9707
law 9796
subst 9795 9427 9417 9432 9797
subst 9711 9712 9682 9793 9798
* 9533 1
+ 59 9753
= 9800 9801
spec 79 884 8474
spec 9802 9091 9803
subst 9680 9707 9682 9799 9804
subst 9680 9682 9538 9705 9805
refl 9677
law 9807
subst 9679 9671 9538 9806 9808
+ 1 9674
= 9675 9810
= 9673 1
* 51 3475
+ 240 9813
* 51 3429
+ 5540 9815
= 9816 1
+ 5 9813
+ 17 9815
= 9819 25
spec 56 3475 3279
refl 9818
law 9822
subst 9820 9813 3475 9821 9823
+ 1 9815
= 9816 9825
spec 56 5 3279
refl 9814
law 9828
subst 9826 240 5 9827 9829
subst 9817 9818 9091 9824 9830
* 51 25
+ 5540 55
= 9832 9833
* 51 8
+ 240 55
= 9835 9836
all 9837
spec 74 51 3279
spec 9838 5 9839
spec 9834 3475 9840
subst 9812 9814 9091 9831 9841
refl 9672
law 9843
subst 9811 9670 9091 9842 9844
subst 9676 9677 9539 9809 9845
* 9534 1
+ 55 9800
= 9847 9848
spec 8565 9530 8566
spec 9849 9091 9850
subst 9536 9672 9539 9846 9851
subst 9536 9539 9461 9669 9852
* 9531 1088
* 9534 9025
= 9855 9847
refl 9854
law 9857
subst 9856 1088 9091 9439 9858
* 1 9025
= 9026 9860
= 1219 1
+ 9530 51
+ 9533 51
= 9864 1
+ 51 884
+ 1 9866
+ 5 754
+ 51 8
= 9868 9869
spec 34 1 3279
spec 33 51 9871
spec 9870 884 9872
+ 884 51
+ 1 9874
+ 3430 51
+ 5 9876
= 9877 8
+ 3430 1
+ 1 3430
= 9879 9880
spec 15 884 3279
spec 9881 51 9882
refl 9875
law 9884
subst 9878 9874 9866 9883 9885
+ 9533 1
+ 5 9879
= 9887 9888
spec 22 884 8342
spec 9889 51 9890
subst 9865 9875 9867 9886 9891
subst 9865 9867 9531 9873 9892
s 9530
= 1 9864
+ 9530 0
s 9896
+ 9533 0
s 9898
= 9899 193
add0 9530
law 9901
refl 9897
law 9903
subst 9900 9896 9530 9902 9904
addS 9530 0
law 9906
subst 9865 9897 9894 9905 9907
refl 9863
law 9909
subst 9895 9863 9894 9908 9910
= 1219 193
= 609 1
* 9188 1
* 8543 5
= 9915 1
+ 55 942
+ 240 9244
= 9918 1
+ 1 942
+ 5 9244
= 9921 8
spec 3549 1 3550
refl 9920
law 9924
subst 9922 942 884 9923 9925
+ 1 9244
= 9918 9927
refl 9917
law 9929
subst 9928 55 1 8960 9930
subst 9919 9920 9530 9926 9931
* 8543 1
+ 55 1770
= 9933 9934
spec 8565 112 8566
spec 9935 1 9936
subst 9916 9917 9530 9932 9937
= 609 64
refl 628
law 9940
subst 9939 376 9188 9410 9941
subst 9913 9914 9530 9938 9942
refl 1087
law 9944
subst 9912 628 9530 9943 9945
subst 9862 9894 9863 9911 9946
subst 9862 9863 9531 9893 9947
refl 1089
law 9949
subst 9861 1087 9531 9948 9950
subst 9529 9854 9532 9859 9951
subst 9529 9532 9461 9853 9952
refl 1090
law 9954
subst 9528 1089 9461 9953 9955
subst 9028 9462 9039 9527 9956
subst 9028 9039 1094 9457 9957
gen 9958
gen 9959
gen 9960
gen 9961
mp 1099 9024 9962
intro 9963
imp 1068 7737
all 9965
imp 9966 89
all 9967
imp 9968 89
imp 204 9969
all 9970
spec 9970 1 3279
spec 92 1 3279
mp 92 9972 9973
intro 9974
imp 640 7737
all 9976
imp 9977 89
all 9978
imp 9979 89
imp 605 9980
imp 9970 9981
all 9982
= 7 0
imp 9984 89
all 9985
imp 9986 89
imp 9987 1077
all 9988
imp 9989 89
all 9990
imp 9991 89
imp 97 9992
ind 9970
* 6 112
s 9995
* 9996 1
* 262 0
s 9998
= 9997 9999
imp 10000 89
all 10001
imp 10002 89
imp 9987 10003
all 10004
spec 9990 0 3279
spec 181 1 3279
imp 97 186
imp 706 10008
= 377 17
imp 10010 89
all 10011
imp 10012 89
imp 108 5632
imp 10013 10014
all 10015
spec 125 193 3279
spec 10016 0 10017
spec 10009 1 10018
mp 9987 10019 3279
spec 97 1 3279
mp 97 10020 10021
mp 180 10007 10022
intro 10023
dne 10024
intro 10025
gen 10026
mp 10005 10006 10027
intro 10028
intro 10029
mp 9993 9994 10030
spec 7669 5 7670
mp 102 10032 7672
mp 605 10033 3279
mp 204 3279 10034
= 7 220
imp 10036 89
all 10037
imp 10038 89
* 7145 17
s 10040
= 7747 10041
imp 10042 89
all 10043
imp 10044 89
imp 10039 10045
all 10046
imp 10047 89
all 10048
imp 10049 89
* 1029 5
= 10051 7965
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
= 113 112
imp 10058 89
all 10059
imp 10060 89
* 1143 5
= 10062 7977
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 7728 10069
imp 7903 10070
imp 7143 10071
imp 7136 10072
imp 6664 7193
imp 933 10074
all 10075
* 1238 5
s 8003
= 10077 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 605 10085
imp 7274 10086
imp 10076 10087
imp 7189 10088
all 10089
= 754 232
imp 10091 89
all 10092
imp 10093 89
= 59 235
imp 10095 89
all 10096
imp 10097 89
imp 1013 10098
imp 933 10099
all 10100
* 1270 5
* 6355 1
s 10103
= 10102 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 605 10111
imp 1024 10112
imp 10101 10113
imp 10094 10114
all 10115
all 10116
spec 1045 112 3279
spec 10117 17 10118
spec 10090 17 10119
spec 10073 5 10120
mp 1009 10121 3279
mp 1020 10122 3279
spec 92 17 3279
mp 10061 10123 10124
mp 1292 10125 3279
= 7 217
imp 10127 89
all 10128
imp 10129 89
* 8108 17
s 10131
= 8140 10132
imp 10133 89
all 10134
imp 10135 89
imp 10130 10136
all 10137
imp 10138 89
all 10139
imp 10140 89
= 7 379
imp 10142 89
all 10143
imp 10144 89
* 7418 1
* 7449 17
s 10147
= 10146 10148
imp 10149 89
all 10150
imp 10151 89
imp 10145 10152
all 10153
imp 10154 89
all 10155
imp 10156 89
* 127 10132
+ 10158 17
* 8108 10159
s 10160
= 8140 10161
imp 10162 89
all 10163
imp 10164 89
imp 10130 10165
all 10166
* 17 7965
+ 10168 1
spec 10155 10169 3279
* 1270 1
= 10171 5
imp 10172 89
all 10173
imp 10174 89
s 8214
* 7801 10176
* 112 10176
+ 10178 5
* 7145 10179
s 10180
= 1 10161
* 8108 1
s 10183
* 127 10184
+ 10185 1
* 8108 10186
s 10187
* 8110 10184
= 10188 10189
* 7449 1
s 10191
* 5 10192
+ 10193 1
* 7449 10194
s 10195
* 7449 5
s 10197
* 10198 10192
= 10196 10199
all 10200
spec 1056 7145 3279
spec 10201 112 10202
spec 10190 5 10203
refl 10181
law 10205
subst 10182 10181 10177 10204 10206
= 1 127
imp 10208 89
* 8110 10132
= 8140 10210
imp 10211 89
all 10212
imp 10213 89
* 7449 216
s 10215
= 10171 10216
imp 10217 89
all 10218
imp 10219 89
* 10216 5
= 10171 10221
imp 10222 89
all 10223
imp 10224 89
imp 10220 10225
= 8060 17
imp 10227 89
all 10228
imp 10229 89
= 8060 69
imp 10231 89
all 10232
imp 10233 89
imp 10230 10234
all 10235
* 193 378
s 10237
spec 953 10238 3279
spec 10236 7801 10239
spec 10226 10176 10240
= 7 216
imp 10242 89
all 10243
imp 10244 89
= 10146 10216
imp 10246 89
all 10247
imp 10248 89
imp 8137 10249
spec 10250 1 3279
spec 210 1 3279
spec 209 127 10252
spec 956 1 3279
spec 955 127 10254
mp 10130 10255 3279
mp 6503 10253 10256
mp 10209 10257 3279
mp 10245 10251 10258
mp 8144 10241 10259
mp 10214 3279 10260
intro 10261
* 7449 112
s 10263
* 10216 10264
= 10146 10265
imp 10266 89
all 10267
imp 10268 89
= 1 5
refl 1
law 10271
subst 10270 1 127 3279 10272
* 379 235
s 10274
* 10275 1
= 10276 5
imp 10277 89
all 10278
imp 10279 89
* 10176 7801
= 1 10210
* 8110 1
* 1 8110
= 10283 10284
spec 66 7801 3279
spec 10285 10176 10286
refl 10177
law 10288
subst 10282 10177 10281 10287 10289
* 6325 1
= 10291 10132
imp 10292 89
all 10293
imp 10294 89
= 10276 10264
imp 10296 89
all 10297
imp 10298 89
* 10264 5
= 10276 10300
imp 10301 89
all 10302
imp 10303 89
imp 10299 10304
* 233 1275
s 10306
* 10307 1
= 10308 17
imp 10309 89
all 10310
imp 10311 89
= 10308 69
imp 10313 89
all 10314
imp 10315 89
imp 10312 10316
all 10317
spec 953 6296 3279
spec 10318 10176 10319
spec 10305 7801 10320
* 6296 17
= 10322 10176
spec 10293 17 3279
mp 10323 10324 3279
intro 10325
mp 10295 10321 10326
subst 10280 10281 10177 10290 10327
subst 10269 127 1 10273 10328
mp 10214 3279 10329
intro 10330
mp 10209 10262 10331
intro 10332
dne 10333
subst 10175 10177 10181 10207 10334
intro 10335
gen 10336
mp 10167 10170 10337
intro 10338
mp 10157 3279 10339
intro 10340
gen 10341
mp 10054 3279 10342
intro 10343
dne 10344
mp 10141 3279 10345
intro 10346
gen 10347
mp 10057 10126 10348
intro 10349
dne 10350
mp 10050 3279 10351
intro 10352
gen 10353
mp 9968 10035 10354
intro 10355
dne 10356
intro 10357
intro 10358
gen 10359
mp 9983 10031 10360
mp 9971 9975 10361
intro 10362
intro 10363
gen 10364
gen 10365
mp 1086 9964 10366
intro 10367
s 148
* 17 10369
+ 10370 5
* 112 10371
s 10372
= 10373 1
* 17 17
* 5 10375
* 1 10376
+ 3515 3489
+ 10377 10378
+ 51 10379
s 998
* 10381 10369
= 1 10382
= 10382 1
+ 51 3489
+ 51 3515
* 10385 10386
+ 51 3475
+ 51 1390
* 10388 10389
= 10390 1
+ 10377 3489
+ 10386 10392
* 5 9032
+ 10394 3475
+ 10389 10395
= 10396 1
+ 3515 10392
+ 51 10398
+ 1390 10395
+ 51 10400
= 10401 754
+ 10394 1
+ 1390 10403
+ 1390 1
+ 10394 10405
= 10404 10406
+ 5378 8
+ 5378 1
+ 5 10409
= 10408 10410
all 10411
spec 34 3515 3279
spec 10412 10377 10413
spec 10407 3489 10414
refl 10399
law 10416
subst 10402 10398 10379 10415 10417
+ 10389 1
+ 51 10405
= 10419 10420
+ 8561 1
= 10422 9869
all 10423
spec 23 51 3279
spec 10424 3515 10425
spec 10421 10392 10426
subst 10397 10399 10380 10418 10427
* 51 10386
* 3489 10386
+ 10429 10430
* 51 10389
* 3475 10389
+ 10432 10433
= 10434 1
+ 10386 10430
+ 10389 10433
= 10437 10419
= 10433 1
+ 3489 10377
+ 3475 1
+ 1 3475
= 10441 10442
spec 15 3489 3279
spec 10443 10377 10444
* 3489 3515
+ 9341 10446
* 3475 51
* 3475 1390
+ 10448 10449
= 10450 1
+ 3489 10446
+ 3475 10449
= 10453 10441
= 10449 1
* 1 10375
* 5 10456
* 5 9031
* 17 10458
= 10459 1
* 64 10375
spec 3563 10375 3564
* 59 10375
* 69 9031
* 1 9031
= 10464 10465
refl 10463
law 10467
subst 10466 59 64 3540 10468
= 1 10464
spec 84 10375 3578
subst 10470 10463 10457 10471 10468
subst 10460 10463 10461 10469 10472
subst 10460 10461 10377 10462 10473
* 17 3515
* 5 10475
* 112 1390
* 17 10477
= 10478 70
= 10477 1
* 3515 17
* 1390 1
* 5 942
= 10482 10483
spec 85 17 3508
spec 10484 17 10485
* 70 17
* 148 112
= 10488 884
= 942 884
spec 66 17 3279
spec 10490 1 10491
refl 10487
law 10493
subst 10489 70 3515 10492 10494
= 1 10488
spec 9280 1 9281
spec 3575 17 10497
subst 10496 10487 10475 10498 10494
subst 10480 10487 10481 10495 10499
subst 10480 10481 10456 10486 10500
refl 10476
law 10502
subst 10479 10475 10456 10501 10503
* 17 942
= 9364 10505
spec 3576 17 3577
spec 10506 3515 10507
subst 10455 10476 10457 10504 10508
subst 10455 10457 10377 10474 10509
refl 10452
law 10511
subst 10454 10446 10377 10510 10512
+ 1 10449
= 10450 10514
spec 53 3489 3279
refl 10447
law 10517
subst 10515 9341 3489 10516 10518
subst 10451 10452 10440 10513 10519
* 3475 754
+ 10448 9364
= 10521 10522
* 3429 8
* 3429 5
+ 10525 9274
= 10524 10526
all 10527
spec 74 3489 3279
spec 10528 51 10529
spec 10523 3515 10530
subst 10439 10447 10440 10520 10531
subst 10439 10440 10392 10445 10532
refl 10436
law 10534
subst 10438 10430 10392 10533 10535
+ 1 10433
= 10434 10537
= 10432 1
* 51 51
* 51 3515
+ 10540 10541
* 51 1390
+ 10540 10543
= 10544 1
+ 51 10541
+ 51 10543
= 10547 754
spec 56 3515 3279
refl 10546
law 10550
subst 10548 10541 3515 10549 10551
+ 1 10543
= 10544 10553
spec 56 51 3279
refl 10542
law 10556
subst 10554 10540 51 10555 10557
subst 10545 10546 10386 10552 10558
* 51 754
+ 10540 55
= 10560 10561
spec 9838 51 9839
spec 10562 3515 10563
subst 10539 10542 10386 10559 10564
refl 10431
law 10566
subst 10538 10429 10386 10565 10567
subst 10435 10436 10393 10536 10568
* 10388 1
+ 55 9364
= 10570 10571
spec 8565 3489 8566
spec 10572 10386 10573
subst 10391 10431 10393 10569 10574
subst 10391 10393 10380 10428 10575
* 10385 1047
* 10388 10369
= 10578 10570
= 10369 1
+ 3515 51
+ 1 1390
= 10405 10582
spec 15 3515 3279
spec 10583 51 10584
s 3515
+ 1390 51
= 1 10587
= 10587 1
+ 3515 0
s 10590
+ 1390 0
s 10592
= 10593 193
add0 3515
law 10595
refl 10591
law 10597
subst 10594 10590 3515 10596 10598
addS 3515 0
law 10600
subst 10589 10591 10586 10599 10601
refl 10581
law 10603
subst 10588 10581 10586 10602 10604
= 10369 193
refl 1047
law 10607
subst 10606 70 3515 10492 10608
subst 10580 10586 10581 10605 10609
subst 10580 10581 10386 10585 10610
refl 10577
law 10612
subst 10579 1047 10386 10611 10613
* 1 10369
= 10382 10615
= 10381 1
+ 3489 51
spec 10443 51 10444
s 3489
+ 3475 51
= 1 10621
= 10621 1
+ 3489 0
s 10624
+ 3475 0
s 10626
= 10627 193
add0 3489
law 10629
refl 10625
law 10631
subst 10628 10624 3489 10630 10632
addS 3489 0
law 10634
subst 10623 10625 10620 10633 10635
refl 10618
law 10637
subst 10622 10618 10620 10636 10638
= 10381 193
spec 10490 5 10491
refl 1052
law 10642
subst 10640 69 3489 10641 10643
subst 10617 10620 10618 10639 10644
subst 10617 10618 10385 10619 10645
refl 1053
law 10647
subst 10616 1052 10385 10646 10648
subst 10384 10577 10387 10614 10649
subst 10384 10387 10380 10576 10650
subst 10383 1053 10380 10651 10648
+ 10379 51
+ 1390 3475
+ 10394 10654
+ 10655 51
= 10656 1
+ 51 10378
+ 10377 10658
+ 10394 754
+ 51 10403
= 10660 10661
* 17 9054
+ 10663 8
+ 10663 1
+ 5 10665
= 10664 10666
all 10667
spec 34 10377 3279
spec 10668 51 10669
spec 10662 10378 10670
+ 10378 51
+ 10377 10672
+ 10654 51
+ 10394 10674
= 10675 10403
= 10674 1
+ 3515 10385
+ 1390 754
= 10679 10420
spec 10412 51 10413
spec 10680 3489 10681
+ 3515 10618
+ 1390 10621
= 10684 10405
refl 10683
law 10686
subst 10685 10618 10385 10619 10687
+ 10654 1
+ 1390 10441
= 10689 10690
+ 5378 5
+ 10692 1
= 10693 10408
all 10694
spec 23 3515 3279
spec 10695 3489 10696
spec 10691 51 10697
subst 10677 10683 10678 10688 10698
subst 10677 10678 10658 10682 10699
refl 10673
law 10701
subst 10676 10672 10658 10700 10702
+ 10655 1
+ 10394 10689
= 10704 10705
+ 10663 5
+ 10707 1
= 10708 10664
all 10709
spec 23 10377 3279
spec 10710 10378 10711
spec 10706 51 10712
subst 10657 10673 10659 10703 10713
subst 10657 10659 10380 10671 10714
s 10379
= 1 10656
+ 10379 0
s 10718
+ 10655 0
s 10720
= 10721 193
add0 10379
law 10723
refl 10719
law 10725
subst 10722 10718 10379 10724 10726
addS 10379 0
law 10728
subst 10657 10719 10716 10727 10729
refl 10653
law 10731
subst 10717 10653 10716 10730 10732
= 10373 193
= 10372 1
* 1 3489
+ 10736 5
+ 1 10737
* 17 10738
* 5 3475
+ 10740 17
+ 5 10741
* 112 10742
= 10743 1
* 17 10737
+ 70 10745
* 112 10741
+ 148 10747
= 10748 1
+ 3515 10745
+ 1390 10747
= 10751 10405
= 10747 1
* 17 10736
+ 10754 69
* 112 10740
+ 10756 998
= 10757 1
+ 10377 69
+ 10394 998
= 10760 10403
refl 10759
law 10762
subst 10761 69 3489 10641 10763
+ 1 998
= 10757 10765
= 10756 1
* 17 3489
* 1 10768
* 5 9727
= 10770 59
= 9727 1
* 3489 17
spec 10506 17 10507
* 69 17
= 9733 884
refl 10775
law 10777
subst 10776 69 3489 10641 10778
= 1 9733
* 998 1
* 112 70
= 10781 10782
spec 9280 5 9281
spec 10783 17 10784
subst 10780 10775 10768 10785 10778
subst 10772 10775 10773 10779 10786
subst 10772 10773 10376 10774 10787
refl 10769
law 10789
subst 10771 10768 10376 10788 10790
* 3515 3489
spec 10484 3489 10485
* 70 3489
* 148 3475
= 10795 9030
refl 10794
law 10797
subst 10796 70 3515 10492 10798
= 1 10795
spec 3575 3489 10497
subst 10800 10794 10754 10801 10798
subst 10767 10794 10792 10799 10802
subst 10767 10792 10769 10793 10803
subst 10767 10769 10377 10791 10804
refl 10755
law 10806
subst 10766 10754 10377 10805 10807
subst 10758 10759 10392 10764 10808
+ 10740 1
* 112 10810
+ 10756 942
= 10811 10812
spec 9247 10736 9248
spec 10813 5 10814
subst 10753 10755 10392 10809 10815
refl 10750
law 10817
subst 10752 10745 10392 10816 10818
+ 1 10747
= 10748 10820
refl 10746
law 10822
subst 10821 70 3515 10492 10823
subst 10749 10750 10398 10819 10824
spec 9247 1 9248
spec 8410 10737 10826
subst 10744 10746 10398 10825 10827
subst 10744 10398 10379 10415 10828
= 10372 942
= 10371 1
+ 10737 1
+ 10741 5
= 10833 1
+ 10736 13
+ 10740 8
+ 5 10810
= 10836 10837
* 17 3429
+ 10839 8
+ 10839 1
+ 5 10841
= 10840 10842
all 10843
spec 34 10736 3279
spec 10844 1 10845
spec 10838 5 10846
+ 10736 8
+ 10740 18
= 10849 10810
refl 10848
law 10851
subst 10850 8 13 8611 10852
+ 10741 1
+ 10740 25
= 10854 10855
+ 10839 5
+ 10857 1
= 10858 10840
all 10859
spec 23 10736 3279
spec 10860 5 10861
spec 10856 1 10862
subst 10834 10848 10835 10853 10863
subst 10834 10835 10738 10847 10864
= 10371 13
= 10370 1
* 5 10386
* 17 10389
= 10869 1
+ 5 10736
spec 7706 10736 7707
* 5 3515
+ 8394 10873
* 17 1390
+ 8397 10875
= 10876 1
+ 5 10873
+ 17 10875
= 10879 25
= 10875 1
* 64 17
spec 3563 17 3564
* 59 17
* 69 112
= 10885 884
refl 10884
law 10887
subst 10886 59 64 3540 10888
= 1 10885
spec 84 17 3578
subst 10890 10884 10873 10891 10888
subst 10881 10884 10882 10889 10892
subst 10881 10882 10736 10883 10893
refl 10878
law 10895
subst 10880 10873 10736 10894 10896
+ 1 10875
= 10876 10898
refl 10874
law 10900
subst 10899 8394 5 8420 10901
subst 10877 10878 10871 10897 10902
spec 8427 3515 8428
subst 10870 10874 10871 10903 10904
subst 10870 10871 10737 10872 10905
= 10370 70
refl 1048
law 10908
subst 10907 1047 10386 10611 10909
subst 10867 10868 10737 10906 10910
refl 1049
law 10912
subst 10866 1048 10737 10911 10913
subst 10831 10832 10738 10865 10914
refl 1050
law 10916
subst 10830 1049 10738 10915 10917
subst 10735 10739 10379 10829 10918
refl 1051
law 10920
subst 10734 1050 10379 10919 10921
subst 10374 10716 10653 10733 10922
subst 10374 10653 10380 10715 10923
subst 10374 10380 1053 10652 10924
gen 10925
gen 10926
gen 10927
mp 1057 10368 10928
intro 10929
* 5647 5
* 6296 1
s 10932
= 10931 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
= 58 216
imp 10941 89
all 10942
spec 7142 193 3279
spec 758 1 3279
mp 758 10944 10945
= 113 127
imp 10947 89
all 10948
imp 10949 89
imp 1189 186
imp 6977 10951
spec 10016 17 10017
spec 10952 112 10953
+ 193 5
= 10955 17
spec 1066 5 3279
+ 6 17
= 10958 1
+ 51 13
+ 168 5
= 1 10961
= 10961 1
+ 51 17
+ 10964 5
= 10965 1
+ 51 18
= 10967 754
refl 9869
law 10969
subst 10968 8 13 8611 10970
+ 10964 1
+ 51 25
= 10972 10973
spec 10424 5 10425
spec 10974 1 10975
subst 10966 9869 10960 10971 10976
= 10961 13
= 168 1
+ 5 51
spec 7706 51 7707
+ 17 51
= 1 10982
= 10982 1
+ 5 0
s 10985
+ 17 0
s 10987
= 10988 193
add0 5
law 10990
refl 10986
law 10992
subst 10989 10985 5 10991 10993
addS 5 0
law 10995
subst 10984 10986 6 10994 10996
refl 10980
law 10998
subst 10983 10980 6 10997 10999
subst 10979 10980 8561 10981 11000
refl 7
law 11002
subst 10978 6 8561 11001 11003
subst 10963 10422 10960 10977 11004
subst 10962 7 10960 11005 11003
+ 754 5
spec 10424 1 10425
spec 10423 5 11008
= 10958 42
= 6 1
+ 1 51
spec 15 1 3279
spec 14 51 11013
= 1 10980
= 10980 1
+ 1 0
s 11017
= 10986 193
add0 1
law 11020
refl 11018
law 11022
subst 11019 11017 1 11021 11023
addS 1 0
law 11025
subst 11016 11018 193 11024 11026
refl 11012
law 11028
subst 11015 11012 193 11027 11029
subst 11011 11012 754 11014 11030
refl 10955
law 11032
subst 11010 193 754 11031 11033
subst 10959 11007 10960 11009 11034
subst 10959 10960 7 11006 11035
subst 10959 7 17 3279 11036
mp 10956 10957 11037
intro 11038
mp 1068 10954 11039
mp 10950 11040 3279
mp 7728 10946 11041
* 7296 5
s 10291
= 11043 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
* 5647 1
* 5646 5646
* 5646 11053
s 11054
= 11052 11055
imp 11056 89
all 11057
= 754 5646
imp 11059 89
all 11060
imp 11061 89
spec 996 1025 3279
= 754 609
imp 11064 89
all 11065
imp 11066 89
imp 933 11067
imp 7911 11068
spec 940 168 3279
spec 11069 216 11070
mp 7907 11071 7942
mp 7189 11072 3279
mp 11062 11063 11073
* 217 235
s 11075
* 11076 5
s 10276
= 11077 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
* 220 17
* 220 7295
* 11086 11087
+ 11088 5
* 7296 11089
= 11090 11044
imp 11091 89
all 11092
imp 11093 89
* 376 5
* 376 5646
* 11095 11096
+ 11097 1
spec 11083 11098 3279
* 5647 11098
* 6296 11097
s 11101
= 11100 11102
spec 11092 11097 3279
= 11090 1
* 5647 11097
+ 11106 11052
* 7296 11088
+ 11108 11043
= 11109 1
+ 11106 11055
* 7295 7295
* 7295 11112
s 11113
+ 11108 11114
= 11115 1
* 1142 11097
s 11117
+ 11106 11118
* 6209 11088
s 11120
+ 11108 11121
= 11122 1
+ 5647 1142
* 11124 11097
s 11125
+ 7296 6209
* 11127 11088
s 11128
* 1 11088
s 11130
= 11129 11131
= 1 6325
= 6325 1
+ 376 168
* 11135 378
s 11136
+ 220 376
* 11138 232
s 11139
= 11140 1
+ 5646 1142
s 11142
= 1 11127
+ 7296 1
+ 7295 1
s 11146
= 11145 11147
spec 11 5646 3279
spec 11148 1142 11149
refl 11124
law 11151
subst 11144 11124 11143 11150 11152
= 11140 193
* 11138 1
+ 612 628
= 11155 11156
+ 217 5
* 11158 1
* 217 1
+ 11160 59
= 11159 11161
all 11162
spec 80 376 3279
spec 11163 168 11164
spec 11157 378 11165
refl 11137
law 11167
subst 11154 11136 11142 11166 11168
subst 11141 11143 11124 11153 11169
* 1 232
s 11171
= 6325 11172
+ 376 17
s 11174
= 1 11138
addS 376 17
law 11177
refl 11135
law 11179
subst 11176 11135 11175 11178 11180
= 217 193
+ 220 112
= 1 11183
refl 11174
law 11185
subst 11184 11174 127 3279 11186
refl 220
law 11188
subst 11182 127 11174 11187 11189
subst 8573 11175 11135 11181 11190
refl 6296
law 11192
subst 11173 220 11135 11191 11193
subst 11134 11137 11124 11170 11194
subst 11133 6296 11124 11195 11193
refl 11126
law 11197
subst 11132 11124 6296 11196 11198
+ 11106 11117
s 11200
+ 11108 11120
s 11202
= 11203 193
= 1 11128
* 11127 1
* 7296 1
* 6209 1
+ 11207 11208
= 11206 11209
+ 11076 5
* 11211 1
* 11076 1
+ 11213 59
= 11212 11214
all 11215
spec 80 5647 3279
spec 11216 1142 11217
spec 11210 11097 11218
refl 11125
law 11220
subst 11205 11125 11200 11219 11221
refl 11201
law 11223
subst 11204 11200 11125 11222 11224
addS 11106 11117
law 11226
subst 11123 11201 11126 11225 11227
subst 11123 11126 11102 11199 11228
+ 11108 193
= 11115 11230
= 1 11120
= 11120 1
* 168 11095
* 378 11096
* 11234 11235
* 232 11087
* 1 11237
= 11238 11113
* 376 11086
= 1 11240
= 11240 1
* 376 276
* 376 17
* 220 11244
= 11245 612
refl 11243
law 11247
subst 11246 276 378 3279 11248
+ 10740 1390
+ 3489 11250
+ 5 11251
= 1 11245
= 11245 1
+ 5 3489
* 9188 11255
* 8543 9034
= 11257 1
+ 11255 11250
+ 9034 1
+ 17 10441
= 11260 11261
spec 8299 3489 8300
spec 11262 11250 11263
* 51 11255
* 112 11255
+ 11265 11266
* 51 9034
* 127 9034
+ 11268 11269
= 11270 1
+ 11255 11266
+ 9034 11269
= 11273 11260
= 11269 1
+ 1390 10740
+ 1 5378
= 10409 11277
spec 15 1390 3279
spec 11278 10740 11279
* 112 3489
+ 148 11281
* 127 3475
+ 146 11283
= 11284 1
+ 1390 11281
+ 5378 11283
= 11287 10409
= 11283 1
* 5 998
* 17 3437
= 11291 70
refl 11290
law 11293
subst 11292 998 3475 3551 11294
* 1390 17
* 5378 1
* 17 1770
= 11297 11298
spec 3576 112 3577
spec 11299 17 11300
* 148 17
* 146 112
= 11303 884
refl 11302
law 11305
subst 11304 148 1390 9768 11306
= 1 11303
* 146 1
* 127 70
= 11309 11310
spec 9743 5 9744
spec 11311 17 11312
subst 11308 11302 11281 11313 11306
subst 11289 11302 11296 11307 11314
subst 11289 11296 11290 11301 11315
subst 11289 11290 10740 11295 11316
refl 11286
law 11318
subst 11288 11281 10740 11317 11319
+ 1 11283
= 11284 11321
refl 11282
law 11323
subst 11322 148 1390 9768 11324
subst 11285 11286 11276 11320 11325
* 127 25
+ 146 1770
= 11327 11328
* 216 8
+ 3295 2150
= 11330 11331
all 11332
spec 74 112 3279
spec 11333 5 11334
spec 11329 3489 11335
subst 11275 11282 11276 11326 11336
subst 11275 11276 11250 11280 11337
refl 11272
law 11339
subst 11274 11266 11250 11338 11340
+ 1 11269
= 11270 11342
= 11268 1
* 51 3489
+ 240 11345
+ 5540 9813
= 11347 1
+ 5 11345
+ 17 9813
= 11350 25
spec 56 3489 3279
refl 11349
law 11353
subst 11351 11345 3489 11352 11354
+ 1 9813
= 11347 11356
refl 11346
law 11358
subst 11357 240 5 9827 11359
subst 11348 11349 11255 11355 11360
spec 9834 3489 9840
subst 11344 11346 11255 11361 11362
refl 11267
law 11364
subst 11343 11265 11255 11363 11365
subst 11271 11272 11259 11341 11366
spec 9935 11255 9936
subst 11258 11267 11259 11367 11368
subst 11258 11259 11252 11264 11369
* 9188 276
* 8543 11244
= 11372 9933
= 11244 1
* 10964 5
* 9188 17
= 11376 1
+ 240 69
+ 5540 998
= 11379 1
+ 5 69
+ 17 998
= 11382 25
refl 11381
law 11384
subst 11383 69 3489 10641 11385
= 11379 10765
refl 11378
law 11388
subst 11387 240 5 9827 11389
subst 11380 11381 11255 11386 11390
= 9914 9917
spec 8565 17 8566
spec 11392 5 11393
subst 11377 11378 11255 11391 11394
= 11244 3515
= 376 1
spec 6781 51 6782
= 1 9392
= 9392 1
= 9397 193
add0 17
law 11402
refl 10988
law 11404
subst 11401 10987 17 11403 11405
addS 17 0
law 11407
subst 11400 10988 168 11406 11408
refl 10982
law 11410
subst 11399 10982 168 11409 11411
subst 11397 10982 10964 11398 11412
refl 276
law 11414
subst 11396 168 10964 11413 11415
subst 11374 11375 11255 11395 11416
refl 11371
law 11418
subst 11373 276 11255 11417 11419
* 1 11244
= 11245 11421
subst 11422 376 9188 9410 11248
subst 11254 11371 11256 11420 11423
subst 11254 11256 11252 11370 11424
subst 11253 11243 11252 11425 11248
+ 5 1390
* 10964 11427
+ 17 5378
* 9188 11429
= 11430 1
+ 3489 10740
+ 11427 11432
+ 3475 10839
+ 11429 11434
= 11435 1
+ 1390 11432
+ 5 11437
+ 5378 11434
+ 17 11439
= 11440 25
= 11439 1
+ 3489 11276
+ 5378 10839
+ 3475 11444
= 11445 10441
refl 11443
law 11447
subst 11446 11276 11250 11280 11448
+ 5378 10441
+ 3475 10409
= 11450 11451
+ 1325 8
+ 1325 1
+ 5 11454
= 11453 11455
all 11456
spec 34 1390 3279
spec 11457 3489 11458
spec 11452 10740 11459
subst 11442 11443 11251 11449 11460
refl 11438
law 11462
subst 11441 11437 11251 11461 11463
+ 11429 1
+ 17 10409
= 11465 11466
spec 8299 1390 8300
spec 11467 11432 11468
subst 11436 11438 11252 11464 11469
* 51 11427
* 17 11427
+ 11471 11472
* 51 11429
* 112 11429
+ 11474 11475
= 11476 1
+ 11427 11472
+ 11429 11475
= 11479 11465
= 11475 1
+ 69 10875
* 112 5378
+ 998 11483
= 11484 1
+ 3489 10875
+ 3475 11483
= 11487 10441
= 11483 1
* 3489 112
spec 10506 112 10507
* 998 127
= 11492 3548
refl 10885
law 11494
subst 11493 69 3489 10641 11495
= 1 11492
spec 10783 112 10784
subst 11497 10885 10875 11498 11495
subst 11489 10885 11490 11496 11499
subst 11489 11490 10740 11491 11500
refl 11486
law 11502
subst 11488 10875 10740 11501 11503
+ 1 11483
= 11484 11505
refl 11482
law 11507
subst 11506 69 3489 10641 11508
subst 11485 11486 11432 11504 11509
* 112 25
+ 998 942
= 11511 11512
spec 9247 5 9248
spec 11513 1390 11514
subst 11481 11482 11432 11510 11515
refl 11478
law 11517
subst 11480 11472 11432 11516 11518
+ 1 11475
= 11476 11520
= 11474 1
+ 240 10543
* 51 5378
+ 5540 11524
= 11525 1
+ 5 10543
+ 17 11524
= 11528 25
spec 56 1390 3279
refl 11527
law 11531
subst 11529 10543 1390 11530 11532
+ 1 11524
= 11525 11534
refl 11523
law 11536
subst 11535 240 5 9827 11537
subst 11526 11527 11427 11533 11538
spec 9834 1390 9840
subst 11522 11523 11427 11539 11540
refl 11473
law 11542
subst 11521 11471 11427 11541 11543
subst 11477 11478 11433 11519 11544
spec 11392 11427 11393
subst 11431 11473 11433 11545 11546
subst 11431 11433 11252 11470 11547
* 10964 11095
* 9188 11086
= 11550 9914
= 11086 1
* 9188 5
* 8543 17
= 11554 1
+ 240 148
+ 5540 146
= 11557 1
+ 5 148
+ 17 146
= 11560 25
refl 11559
law 11562
subst 11561 148 1390 9768 11563
+ 1 146
= 11557 11565
refl 11556
law 11567
subst 11566 240 5 9827 11568
subst 11558 11559 11427 11564 11569
spec 9935 5 9936
subst 11555 11556 11427 11570 11571
= 11086 3515
refl 11095
law 11574
subst 11573 376 9188 9410 11575
subst 11552 11553 11427 11572 11576
refl 11549
law 11578
subst 11551 11095 11427 11577 11579
* 1 11086
= 11240 11581
refl 11234
law 11583
subst 11582 168 10964 11413 11584
subst 11242 11549 11428 11580 11585
subst 11242 11428 11252 11548 11586
subst 11242 11252 11243 11426 11587
subst 11242 11243 5646 11249 11588
subst 11241 11234 5646 11589 11584
* 7295 1
= 11591 11113
= 1 11237
= 11237 1
* 378 376
* 11595 5646
* 232 220
* 11597 7295
* 1 7295
= 11598 11599
= 2819 11171
spec 66 378 3279
spec 11601 376 11602
refl 11596
law 11604
subst 11600 11595 5646 11603 11605
= 1 11598
* 11597 1
* 232 612
= 11608 11609
* 235 5
* 11611 1
* 235 59
= 11612 11613
all 11614
spec 86 378 3279
spec 11615 376 11616
spec 11610 5646 11617
subst 11607 11596 11235 11618 11605
subst 11594 11596 11053 11606 11619
refl 11235
law 11621
subst 11593 11235 11053 11620 11622
refl 11054
law 11624
subst 11592 11053 11235 11623 11625
subst 11239 5646 11234 11590 11626
* 11086 1
* 6209 11628
* 11240 2819
= 11629 11630
* 6255 59
* 609 3071
= 11632 11633
all 11634
* 217 17
* 11636 59
* 857 70
= 11637 11638
all 11639
all 11640
spec 1004 168 3279
spec 11641 378 11642
spec 11635 11095 11643
spec 11631 11096 11644
subst 11233 11236 11054 11627 11645
refl 11117
law 11647
subst 11232 11117 11054 11646 11648
refl 11111
law 11650
subst 11231 11054 11117 11649 11651
subst 11116 11119 11102 11229 11652
+ 11108 1
= 11109 11654
refl 11107
law 11656
subst 11655 11052 11055 3279 11657
subst 11110 11111 11102 11653 11658
+ 11088 1
* 7296 11660
+ 11108 11207
= 11661 11662
* 11076 8
+ 11077 11213
= 11664 11665
all 11666
spec 74 5647 3279
spec 11667 11097 11668
spec 11663 1 11669
subst 11105 11107 11102 11659 11670
mp 11103 11104 11671
intro 11672
mp 11094 11099 11673
intro 11674
mp 11085 3279 11675
intro 11676
gen 11677
mp 11058 11074 11678
intro 11679
dne 11680
mp 11051 3279 11681
intro 11682
gen 11683
mp 10943 11042 11684
intro 11685
dne 11686
mp 10940 3279 11687
intro 11688
gen 11689
mp 604 3279 11690
intro 11691
dne 11692
intro 11693
intro 11694
intro 11695
intro 11696
gen 11697
gen 11698
gen 11699
gen 11700
mp 1046 10930 11701
intro 11702
* 3437 69
= 11704 1
* 112 83
* 112 69
* 127 11707
= 11708 1
* 112 3562
* 146 148
= 1 11711
spec 11311 70 11312
refl 1000
law 11714
subst 11712 1000 11710 11713 11715
= 11708 1770
= 11707 1
* 17 148
= 1 11719
= 11719 1
= 11719 70
refl 3562
law 11723
subst 11722 70 3515 10492 11724
subst 11721 10873 10736 10894 11725
subst 11720 3562 10736 11726 11724
* 17 64
= 11281 1
* 1 69
= 11290 59
refl 11730
law 11732
subst 11731 69 3489 10641 11733
* 3515 5
spec 10484 5 10485
* 70 5
= 11302 3515
refl 11737
law 11739
subst 11738 70 3515 10492 11740
= 1 11302
spec 3575 5 10497
subst 11742 11737 11728 11743 11740
subst 11729 11737 11735 11741 11744
subst 11729 11735 11730 11736 11745
subst 11729 11730 10736 11734 11746
= 11707 942
refl 83
law 11749
subst 11748 59 64 3540 11750
subst 11718 11728 10736 11747 11751
subst 11718 10736 3562 11727 11752
refl 11706
law 11754
subst 11717 83 3562 11753 11755
subst 11709 11710 1000 11716 11756
spec 9742 59 9745
subst 11705 11706 1000 11757 11758
gen 11759
gen 11760
gen 11761
gen 11762
mp 1005 11703 11763
intro 11764
spec 987 1 3279
mp 933 11766 3279
* 168 1
* 17 10375
s 11769
= 11768 11770
imp 11771 89
all 11772
imp 11773 89
s 59
* 6 11775
= 11776 991
spec 11772 11775 3279
s 64
* 193 11779
* 1 1
* 1 11781
s 11782
= 11780 11783
subst 5900 5 193 3279 5902
* 6 5
s 11786
* 5884 11787
= 11788 1
+ 11781 11782
+ 11781 11790
+ 11781 11791
+ 1 11792
+ 1 11793
+ 1 11794
+ 51 11795
+ 51 11796
* 193 193
* 193 11798
s 11799
* 6 6
* 6 11801
s 11802
= 1 11803
= 11803 1
+ 11796 51
+ 989 990
+ 989 11807
+ 989 11808
+ 5 11809
+ 5 11810
+ 5 11811
+ 51 11812
+ 11813 51
= 11814 1
+ 11795 51
+ 51 11816
+ 11812 51
+ 51 11818
= 11819 754
= 11818 1
+ 51 11794
+ 1 11822
spec 9870 11794 9872
+ 11794 51
+ 1 11825
+ 11811 51
+ 5 11827
= 11828 8
= 11827 1
+ 51 11793
+ 1 11831
spec 9870 11793 9872
+ 11793 51
+ 1 11834
+ 11810 51
+ 5 11836
= 11837 8
= 11836 1
+ 51 11792
+ 1 11840
spec 9870 11792 9872
+ 11792 51
+ 1 11843
+ 11809 51
+ 5 11845
= 11846 8
= 11845 1
+ 51 11791
+ 11781 11849
+ 989 754
+ 989 1
+ 51 11852
= 11851 11853
+ 10375 8
+ 10375 1
+ 5 11856
= 11855 11857
all 11858
spec 34 11781 3279
spec 11859 51 11860
spec 11854 11791 11861
+ 11791 51
+ 11781 11863
+ 11808 51
+ 989 11865
= 11866 11852
= 11865 1
+ 51 11790
+ 11781 11869
spec 11854 11790 11861
+ 11790 51
+ 11781 11872
+ 11807 51
+ 989 11874
= 11875 11852
= 11874 1
+ 51 11782
+ 11781 11878
spec 11854 11782 11861
+ 11782 51
+ 11781 11881
+ 990 51
+ 989 11883
= 11884 11852
+ 990 1
+ 1 990
= 11886 11887
spec 15 11782 3279
spec 11888 51 11889
refl 11882
law 11891
subst 11885 11881 11878 11890 11892
+ 11807 1
+ 989 11886
= 11894 11895
+ 10375 5
+ 11897 1
= 11898 11855
all 11899
spec 23 11781 3279
spec 11900 11782 11901
spec 11896 51 11902
subst 11877 11882 11879 11893 11903
subst 11877 11879 11869 11880 11904
refl 11873
law 11906
subst 11876 11872 11869 11905 11907
+ 11808 1
+ 989 11894
= 11909 11910
spec 11900 11790 11901
spec 11911 51 11912
subst 11868 11873 11870 11908 11913
subst 11868 11870 11849 11871 11914
refl 11864
law 11916
subst 11867 11863 11849 11915 11917
+ 11809 1
+ 989 11909
= 11919 11920
spec 11900 11791 11901
spec 11921 51 11922
subst 11848 11864 11850 11918 11923
subst 11848 11850 11840 11862 11924
refl 11844
law 11926
subst 11847 11843 11840 11925 11927
+ 11810 1
+ 5 11919
= 11929 11930
spec 22 11792 8342
spec 11931 51 11932
subst 11839 11844 11841 11928 11933
subst 11839 11841 11831 11842 11934
refl 11835
law 11936
subst 11838 11834 11831 11935 11937
+ 11811 1
+ 5 11929
= 11939 11940
spec 22 11793 8342
spec 11941 51 11942
subst 11830 11835 11832 11938 11943
subst 11830 11832 11822 11833 11944
refl 11826
law 11946
subst 11829 11825 11822 11945 11947
+ 11812 1
+ 5 11939
= 11949 11950
spec 22 11794 8342
spec 11951 51 11952
subst 11821 11826 11823 11948 11953
subst 11821 11823 11796 11824 11954
refl 11817
law 11956
subst 11820 11816 11796 11955 11957
+ 11813 1
+ 51 11949
= 11959 11960
spec 10424 11795 10425
spec 11961 51 11962
subst 11815 11817 11797 11958 11963
s 11796
= 1 11814
+ 11796 0
s 11967
+ 11813 0
s 11969
= 11970 193
add0 11796
law 11972
refl 11968
law 11974
subst 11971 11967 11796 11973 11975
addS 11796 0
law 11977
subst 11815 11968 11965 11976 11978
refl 11806
law 11980
subst 11966 11806 11965 11979 11981
= 11803 193
= 11802 1
+ 1 11781
+ 1 11985
+ 51 11986
* 754 11987
+ 5 989
+ 5 11989
+ 51 11990
* 8561 11991
= 11992 1
+ 1 11791
+ 11987 11994
+ 5 11808
+ 11991 11996
= 11997 1
+ 11986 11994
+ 51 11999
+ 11990 11996
+ 51 12001
= 12002 754
= 12001 1
+ 11985 11994
+ 1 12005
+ 11989 11996
+ 5 12007
= 12008 8
= 12007 1
+ 11781 11994
+ 1 12011
+ 989 11996
+ 5 12013
= 12014 8
+ 989 8
+ 5 11852
= 12016 12017
spec 11859 1 11860
spec 12018 11791 12019
refl 12012
law 12021
subst 12015 12011 11793 12020 12022
+ 11989 1
= 12024 12017
spec 22 11781 8342
spec 12025 11994 12026
subst 12010 12012 11794 12023 12027
refl 12006
law 12029
subst 12009 12005 11794 12028 12030
+ 11990 1
+ 5 12024
= 12032 12033
spec 22 11985 8342
spec 12034 11994 12035
subst 12004 12006 11795 12031 12036
refl 12000
law 12038
subst 12003 11999 11795 12037 12039
+ 11991 1
+ 51 12032
= 12041 12042
spec 10424 11986 10425
spec 12043 11994 12044
subst 11998 12000 11796 12040 12045
* 51 11987
* 1 11987
+ 12047 12048
* 51 11991
* 5 11991
+ 12050 12051
= 12052 1
+ 11987 12048
+ 11991 12051
= 12055 12041
= 12051 1
* 1 11986
+ 52 12058
* 5 11990
+ 8394 12060
= 12061 1
+ 1 12058
+ 5 12060
= 12064 8
= 12060 1
* 1 11985
+ 11781 12067
* 5 11989
+ 989 12069
= 12070 11852
* 5 8
+ 989 59
= 12072 12073
spec 73 1 8448
spec 12074 11781 12075
refl 12068
law 12077
subst 12071 12067 11790 12076 12078
spec 12074 11985 12075
subst 12066 12068 11791 12079 12080
refl 12063
law 12082
subst 12065 12058 11791 12081 12083
+ 1 12060
= 12061 12085
refl 12059
law 12087
subst 12086 52 1 8456 12088
subst 12062 12063 11994 12084 12089
spec 8463 11986 8464
subst 12057 12059 11994 12090 12091
refl 12054
law 12093
subst 12056 12048 11994 12092 12094
+ 1 12051
= 12052 12096
= 12050 1
* 51 11986
+ 10540 12099
* 51 11990
+ 10540 12101
= 12102 1
+ 51 12099
+ 51 12101
= 12105 754
= 12101 1
* 51 11985
+ 55 12108
* 51 11989
+ 240 12110
= 12111 1
+ 1 12108
+ 5 12110
= 12114 8
= 12110 1
* 51 11781
+ 55 12117
* 51 989
+ 240 12119
= 12120 1
+ 1 12117
+ 5 12119
= 12123 8
spec 56 11781 3279
refl 12122
law 12126
subst 12124 12117 11781 12125 12127
+ 1 12119
= 12120 12129
refl 12118
law 12131
subst 12130 55 1 8960 12132
subst 12121 12122 11985 12128 12133
spec 9838 1 9839
spec 9837 11781 12135
subst 12116 12118 11985 12134 12136
refl 12113
law 12138
subst 12115 12108 11985 12137 12139
+ 1 12110
= 12111 12141
refl 12109
law 12143
subst 12142 55 1 8960 12144
subst 12112 12113 11986 12140 12145
spec 9837 11985 12135
subst 12107 12109 11986 12146 12147
refl 12104
law 12149
subst 12106 12099 11986 12148 12150
+ 1 12101
= 12102 12152
refl 12100
law 12154
subst 12153 10540 51 10555 12155
subst 12103 12104 11987 12151 12156
spec 10562 11986 10563
subst 12098 12100 11987 12157 12158
refl 12049
law 12160
subst 12097 12047 11987 12159 12161
subst 12053 12054 11995 12095 12162
spec 8565 1 8566
spec 8564 11987 12164
subst 11993 12049 11995 12163 12165
subst 11993 11995 11796 12046 12166
* 754 11798
* 8561 11801
= 12169 8562
= 11801 1
* 754 754
* 8561 8561
= 12173 1
+ 754 11985
spec 10423 11985 11008
* 1 754
+ 10560 12177
* 51 8561
* 5 8561
+ 12179 12180
= 12181 1
+ 754 12177
+ 8561 12180
= 12184 10422
= 12180 1
+ 52 11781
+ 8394 989
+ 1 989
= 12188 12189
refl 12187
law 12191
subst 12190 52 1 8456 12192
spec 8463 1 8464
subst 12186 12187 11985 12193 12194
refl 12183
law 12196
subst 12185 12177 11985 12195 12197
+ 1 12180
= 12181 12199
= 12179 1
+ 10540 240
= 12202 1
+ 51 55
+ 51 240
= 12205 754
refl 12204
law 12207
subst 12206 55 1 8960 12208
+ 1 240
= 12202 12210
refl 10561
law 12212
subst 12211 10540 51 10555 12213
subst 12203 12204 754 12209 12214
spec 10562 1 10563
subst 12201 10561 754 12215 12216
refl 12178
law 12218
subst 12200 10560 754 12217 12219
subst 12182 12183 12175 12198 12220
spec 8564 754 12164
subst 12174 12178 12175 12221 12222
subst 12174 12175 11987 12176 12223
* 754 193
* 8561 6
= 12226 8562
refl 12225
law 12228
subst 12227 193 754 11031 12229
* 1 6
= 11801 12231
refl 11798
law 12233
subst 12232 193 754 11031 12234
subst 12171 12225 12172 12230 12235
subst 12171 12172 11987 12224 12236
refl 12168
law 12238
subst 12170 11798 11987 12237 12239
* 1 11801
= 11802 12241
refl 11799
law 12243
subst 12242 193 754 11031 12244
subst 11984 12168 11988 12240 12245
subst 11984 11988 11796 12167 12246
refl 11800
law 12248
subst 11983 11799 11796 12247 12249
subst 11805 11965 11806 11982 12250
subst 11805 11806 11797 11964 12251
subst 11804 11800 11797 12252 12249
+ 51 754
+ 51 11985
* 12254 12255
+ 51 8561
+ 51 11989
* 12257 12258
= 12259 1
+ 1 11994
+ 51 12261
+ 12255 12262
+ 5 11996
+ 51 12264
+ 12258 12265
= 12266 1
+ 11985 12262
+ 51 12268
+ 11989 12265
+ 51 12270
= 12271 754
= 12270 1
+ 11781 12262
+ 1 12274
+ 989 12265
+ 5 12276
= 12277 8
= 12276 1
+ 11781 12261
+ 51 12280
+ 989 12264
+ 51 12282
= 12283 754
= 12282 1
spec 12018 11994 12019
subst 12285 12012 11794 12023 12286
refl 12281
law 12288
subst 12284 12280 11794 12287 12289
spec 11854 12261 11861
subst 12279 12281 11822 12290 12291
refl 12275
law 12293
subst 12278 12274 11822 12292 12294
spec 12025 12262 12026
subst 12273 12275 11823 12295 12296
subst 12273 11823 11796 11824 12297
refl 12269
law 12299
subst 12272 12268 11796 12298 12300
+ 12258 1
+ 51 12024
= 12302 12303
spec 10424 11985 10425
spec 12304 12262 12305
subst 12267 12269 11797 12301 12306
* 51 12255
* 754 12255
+ 12308 12309
* 51 12258
* 8561 12258
+ 12311 12312
= 12313 1
+ 12255 12309
+ 12258 12312
= 12316 12302
= 12312 1
+ 1 11790
+ 12255 12319
+ 5 11807
+ 12258 12321
= 12322 1
+ 11985 12319
+ 51 12324
+ 11989 12321
+ 51 12326
= 12327 754
= 12326 1
+ 11781 12319
+ 1 12330
+ 989 12321
+ 5 12332
= 12333 8
spec 12018 11790 12019
refl 12331
law 12336
subst 12334 12330 11994 12335 12337
spec 12025 12319 12026
subst 12329 12331 12261 12338 12339
refl 12325
law 12341
subst 12328 12324 12261 12340 12342
spec 12304 12319 12305
subst 12323 12325 12262 12343 12344
* 1 12255
+ 12308 12346
* 5 12258
+ 12311 12348
= 12349 1
+ 12255 12346
+ 12258 12348
= 12352 12302
= 12348 1
+ 52 12067
+ 8394 12069
= 12356 1
+ 1 12067
+ 5 12069
= 12359 8
refl 12358
law 12361
subst 12360 12067 11790 12076 12362
+ 1 12069
= 12356 12364
refl 12355
law 12366
subst 12365 52 1 8456 12367
subst 12357 12358 12319 12363 12368
spec 8463 11985 8464
subst 12354 12355 12319 12369 12370
refl 12351
law 12372
subst 12353 12346 12319 12371 12373
+ 1 12348
= 12349 12375
= 12311 1
+ 10540 12108
+ 10540 12110
= 12379 1
+ 51 12108
+ 51 12110
= 12382 754
refl 12381
law 12384
subst 12383 12108 11985 12137 12385
= 12379 12141
refl 12378
law 12388
subst 12387 10540 51 10555 12389
subst 12380 12381 12255 12386 12390
spec 10562 11985 10563
subst 12377 12378 12255 12391 12392
refl 12347
law 12394
subst 12376 12308 12255 12393 12395
subst 12350 12351 12320 12374 12396
spec 8564 12255 12164
subst 12318 12347 12320 12397 12398
subst 12318 12320 12262 12345 12399
refl 12315
law 12401
subst 12317 12309 12262 12400 12402
+ 1 12312
= 12313 12404
refl 12310
law 12406
subst 12405 12308 12255 12393 12407
subst 12314 12315 12263 12403 12408
* 12257 1
+ 55 8562
= 12410 12411
spec 8565 754 8566
spec 12412 12255 12413
subst 12260 12310 12263 12409 12414
subst 12260 12263 11797 12307 12415
* 193 1
s 12417
* 12254 12418
* 12257 11787
= 12420 12410
= 11787 1
+ 11985 51
+ 11989 51
= 12424 1
+ 51 11781
+ 1 12426
spec 9870 11781 9872
+ 11781 51
+ 1 12429
+ 989 51
+ 5 12431
= 12432 8
= 11852 12189
spec 15 11781 3279
spec 12434 51 12435
refl 12430
law 12437
subst 12433 12429 12426 12436 12438
spec 12025 51 12026
subst 12425 12430 12427 12439 12440
subst 12425 12427 12255 12428 12441
s 11985
= 1 12424
+ 11985 0
s 12445
+ 11989 0
s 12447
= 12448 193
add0 11985
law 12450
refl 12446
law 12452
subst 12449 12445 11985 12451 12453
addS 11985 0
law 12455
subst 12425 12446 12443 12454 12456
refl 12423
law 12458
subst 12444 12423 12443 12457 12459
= 11787 193
= 11786 1
* 754 1
* 8561 5
= 12464 1
+ 55 11781
+ 240 989
= 12467 12189
refl 12466
law 12469
subst 12468 55 1 8960 12470
spec 8564 1 12164
subst 12465 12466 11985 12471 12472
= 11786 64
refl 12417
law 12475
subst 12474 193 754 11031 12476
subst 12462 12463 11985 12473 12477
refl 12418
law 12479
subst 12461 12417 11985 12478 12480
subst 12422 12443 12423 12460 12481
subst 12422 12423 12255 12442 12482
refl 12419
law 12484
subst 12421 12418 12255 12483 12485
* 1 11787
= 11788 12487
s 193
= 5884 1
+ 754 51
+ 8561 51
= 12492 1
+ 51 11012
+ 51 10980
= 12495 754
refl 12494
law 12497
subst 12496 11012 754 11014 12498
spec 10423 51 11008
subst 12493 12494 12254 12499 12500
s 754
= 1 12492
+ 754 0
s 12504
+ 8561 0
s 12506
= 12507 193
add0 754
law 12509
refl 12505
law 12511
subst 12508 12504 754 12510 12512
addS 754 0
law 12514
subst 12493 12505 12502 12513 12515
refl 12491
law 12517
subst 12503 12491 12502 12516 12518
= 5884 193
refl 12489
law 12521
subst 12520 193 754 11031 12522
subst 12490 12502 12491 12519 12523
subst 12490 12491 12254 12501 12524
* 12489 12418
refl 12526
law 12527
subst 12488 12489 12254 12525 12528
subst 11789 12419 12256 12486 12529
subst 11789 12256 11797 12416 12530
subst 11789 11797 11800 12253 12531
subst 11784 193 5 11785 12532
mp 11777 11778 12533
intro 12534
mp 11774 3279 12535
intro 12536
gen 12537
mp 196 11767 12538
intro 12539
dne 12540
intro 12541
gen 12542
mp 997 11765 12543
intro 12544
spec 198 1 3279
= 0 1
imp 12547 89
imp 933 12548
spec 189 0 3279
spec 12549 1 12550
mp 933 12551 3279
subst 10270 1 0 3279 10272
mp 12547 12552 12553
intro 12554
mp 192 12546 12555
intro 12556
gen 12557
mp 988 12545 12558
intro 12559
= 8 376
imp 12561 89
all 12562
imp 12563 89
imp 12564 972
imp 933 12565
all 12566
imp 12567 976
imp 12568 89
imp 12569 89
imp 933 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 984 12575
all 12576
= 8 0
imp 12578 89
all 12579
imp 12580 89
imp 12581 972
imp 933 12582
all 12583
imp 12584 200
imp 12585 89
imp 12586 89
imp 933 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
ind 984
= 59 168
imp 12594 89
all 12595
imp 12596 89
imp 12581 12597
imp 933 12598
all 12599
imp 102 89
imp 12600 12601
imp 12602 89
imp 12603 89
imp 758 12604
imp 12605 89
spec 12590 193 3279
mp 758 3279 10945
= 754 0
imp 12609 89
all 12610
imp 12611 89
spec 181 0 3279
imp 108 933
imp 929 12614
all 12615
spec 125 51 3279
spec 12616 1 12617
spec 12615 0 12618
mp 933 12619 3279
mp 12581 12620 3279
mp 12612 12613 12621
intro 12622
dne 12623
intro 12624
intro 12625
gen 12626
mp 12600 3279 12627
mp 102 12628 7672
intro 12629
mp 12603 12608 12630
intro 12631
mp 12606 12607 12632
intro 12633
mp 12592 12593 12634
= 8 220
imp 12636 89
all 12637
imp 12638 89
imp 12639 972
imp 933 12640
all 12641
imp 1189 89
imp 12642 12643
imp 12644 89
imp 12645 89
imp 933 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
* 5 168
= 754 12652
imp 12653 89
all 12654
imp 12655 89
* 17 376
= 59 12657
imp 12658 89
all 12659
imp 12660 89
imp 12564 12661
imp 933 12662
all 12663
= 113 12652
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
imp 12664 12669
imp 12670 89
imp 12671 89
imp 12656 12672
imp 12673 89
spec 12649 12231 3279
= 754 168
imp 12676 89
all 12677
imp 12678 89
spec 940 1 3279
spec 939 6 12680
mp 933 12681 3279
spec 758 5 3279
mp 12679 12682 12683
mp 12656 3279 12684
= 1 168
imp 12686 89
= 70 112
imp 12688 89
all 12689
imp 12690 89
= 70 148
imp 12692 89
all 12693
imp 12694 89
imp 12691 12695
spec 953 1 3279
spec 952 5 12697
spec 12696 168 12698
imp 1013 1061
imp 933 12700
spec 12701 1 3279
mp 933 12702 3279
spec 955 17 10254
spec 209 168 10252
mp 12564 12705 3279
mp 12687 12706 3279
mp 640 12704 12707
mp 968 12703 12708
mp 972 12699 12709
mp 12661 3279 12710
intro 12711
= 64 12652
spec 12659 5 3279
= 3515 12657
subst 10270 1 168 3279 10272
* 1 376
= 628 12717
spec 66 168 3279
spec 12718 5 12719
subst 12715 168 1 12716 12720
mp 12713 12714 12721
intro 12722
mp 12661 3279 12723
intro 12724
mp 12687 12712 12725
intro 12726
dne 12727
intro 12728
intro 12729
gen 12730
mp 12664 3279 12731
= 8 12652
imp 12733 89
all 12734
imp 12735 89
spec 6773 1 6774
spec 7852 12231 12737
mp 121 12738 3279
spec 963 1 3279
spec 962 6 12740
mp 12679 12741 12683
mp 12736 12739 12742
mp 12668 12732 12743
intro 12744
mp 12671 12685 12745
intro 12746
mp 12674 12675 12747
intro 12748
intro 12749
mp 121 3279 3279
intro 12751
intro 12752
mp 977 3279 12753
intro 12754
dne 12755
mp 121 12750 12756
intro 12757
mp 975 3279 3279
intro 12759
intro 12760
mp 977 3279 12761
intro 12762
dne 12763
mp 975 12758 12764
intro 12765
mp 978 3279 3279
intro 12767
intro 12768
mp 980 3279 12769
intro 12770
dne 12771
mp 978 12766 12772
intro 12773
mp 980 3279 6955
intro 12775
dne 12776
mp 933 12774 12777
intro 12778
mp 981 12779 3279
mp 12651 3279 12780
intro 12781
gen 12782
mp 983 3279 12783
intro 12784
dne 12785
intro 12786
gen 12787
mp 12577 12635 12788
gen 12789
mp 986 12560 12790
intro 12791
+ 8397 1
= 12793 69
imp 12794 89
all 12795
imp 12796 89
= 25 8397
imp 12798 89
all 12799
imp 12800 89
= 113 9233
imp 12802 89
all 12803
imp 12804 89
+ 9233 1
= 12806 5
imp 12807 89
all 12808
imp 12809 89
imp 12810 121
imp 12805 12811
spec 7853 8394 7854
spec 12812 59 12813
= 5 8394
imp 5862 121
spec 110 5 3279
spec 12816 8394 12817
= 1 8397
refl 8394
law 12820
subst 12819 8394 5 8420 12821
mp 12815 12818 12822
mp 12801 12814 12823
= 12806 148
imp 12825 89
all 12826
imp 12827 89
imp 933 12828
imp 10061 12829
= 147 9244
imp 12831 89
all 12832
imp 12833 89
imp 108 12834
imp 7903 12835
all 12836
= 6495 112
imp 12838 89
all 12839
imp 12840 89
* 216 17
+ 12842 1
= 12843 148
imp 12844 89
all 12845
imp 12846 89
imp 108 12847
imp 12841 12848
all 12849
all 12850
spec 157 5 3279
spec 12851 5 12852
spec 12837 51 12853
spec 12830 1 12854
mp 6990 12855 6992
mp 933 12856 3279
mp 12797 12824 12857
intro 12858
gen 12859
gen 12860
mp 964 12792 12861
intro 12862
+ 10982 1
= 12864 10980
imp 12865 89
all 12866
imp 12867 89
= 9112 18
imp 12869 89
all 12870
imp 12871 89
imp 12872 7850
all 12873
spec 166 5 3279
spec 12874 1 12875
spec 164 51 12876
= 169 10980
imp 12878 89
all 12879
imp 12880 89
= 12864 168
imp 12882 89
all 12883
imp 12884 89
+ 9392 1
= 12886 376
imp 12887 89
all 12888
imp 12889 89
= 12886 5
imp 12891 89
all 12892
imp 12893 89
imp 5632 12894
imp 12890 12895
+ 8574 1
= 12897 17
imp 12898 89
all 12899
imp 12900 89
= 12897 5
imp 12902 89
all 12903
imp 12904 89
imp 108 12905
imp 12901 12906
all 12907
spec 125 10980 3279
spec 12908 6 12909
spec 12896 11012 12910
= 10980 6
imp 10984 12894
spec 110 10980 3279
spec 12913 6 12914
refl 6
law 12916
subst 12686 6 8561 11001 12917
subst 10984 8561 6 12918 10981
mp 12912 12915 12919
mp 12885 12911 12920
= 7 10980
imp 12922 89
all 12923
imp 12924 89
= 377 168
imp 12926 89
all 12927
imp 12928 89
imp 186 5632
imp 12929 12930
spec 7053 193 7054
spec 12931 11012 12932
mp 173 12933 3279
= 193 11012
imp 11011 186
spec 110 193 3279
spec 12936 11012 12937
subst 11015 11012 754 11014 11029
subst 11011 754 11012 12939 11031
mp 12935 12938 12940
mp 12925 12934 12941
mp 12881 12921 12942
mp 12868 12877 12943
intro 12944
gen 12945
gen 12946
mp 957 12863 12947
intro 12948
= 1770 998
imp 12950 89
all 12951
imp 12952 89
* 112 64
= 12954 69
spec 12951 64 3279
* 127 3489
= 12957 1
* 942 5
* 9244 17
= 12960 3515
refl 12959
law 12962
subst 12961 942 17 3279 12963
= 1 12960
spec 9743 1 9744
spec 9279 5 12966
subst 12965 12959 12954 12967 12963
subst 12958 12959 69 12964 12968
mp 12955 12956 12969
intro 12970
mp 12953 3279 12971
intro 12972
gen 12973
mp 945 3279 12974
intro 12975
dne 12976
intro 12977
gen 12978
gen 12979
gen 12980
mp 954 12949 12981
intro 12982
+ 10540 1
= 12984 69
imp 12985 89
all 12986
imp 12987 89
= 754 10540
imp 12989 89
all 12990
imp 12991 89
= 12984 5
imp 12993 89
all 12994
imp 12995 89
imp 12996 933
imp 12992 12997
spec 12616 10540 12617
spec 12998 59 12999
= 51 10540
= 51 1
imp 13002 933
spec 110 51 3279
spec 13003 10540 13004
= 1 10540
refl 10540
law 13007
subst 13006 10540 51 10555 13008
mp 13001 13005 13009
mp 12992 13000 13010
= 12984 148
imp 13012 89
all 13013
imp 13014 89
imp 933 13015
imp 1123 13016
= 7922 9244
imp 13018 89
all 13019
imp 13020 89
imp 108 13021
imp 1009 13022
all 13023
spec 7937 5 7938
spec 13024 51 13025
spec 13017 1 13026
mp 929 13027 3279
mp 933 13028 3279
mp 12988 13011 13029
intro 13030
intro 13031
gen 13032
gen 13033
mp 941 12983 13034
intro 13035
= 227 1364
imp 13037 89
all 13038
imp 13039 89
+ 1369 127
= 17 13041
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 13040 13046
imp 13047 89
imp 13048 89
imp 1362 13049
imp 13050 89
imp 13051 89
imp 254 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 1389 104
imp 13060 13061
all 13062
all 13063
imp 923 13064
all 13065
imp 706 802
all 13067
all 13068
= 227 241
imp 13070 89
all 13071
imp 13072 89
+ 246 127
= 17 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 13073 13079
imp 13080 89
imp 13081 89
imp 13069 13082
imp 13083 89
imp 13084 89
imp 254 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13069 738
imp 13094 89
imp 13095 89
imp 254 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13104 104
imp 13093 13105
all 13106
all 13107
ind 923
imp 706 853
all 13110
all 13111
imp 13112 738
imp 13113 89
imp 13114 89
imp 254 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 750
spec 752 17 3279
spec 13124 1 13125
mp 13104 13126 3279
subst 10270 1 51 13127 10272
spec 13124 5 13125
mp 13093 13129 3279
subst 5862 51 1 13128 13130
intro 13131
intro 13132
gen 13133
gen 13134
mp 13108 13109 13135
= 17 3548
imp 13137 89
imp 5225 13138
imp 13139 89
imp 13140 89
all 13141
imp 6807 5119
all 13143
all 13144
= 377 6790
imp 13146 89
all 13147
imp 13148 89
+ 6795 112
= 17 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13149 13155
imp 13156 89
imp 13157 89
imp 13145 13158
imp 13159 89
imp 13160 89
imp 254 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
= 5 3916
imp 13170 89
imp 13169 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 5098 13176
imp 5270 822
imp 13178 89
imp 13179 89
imp 254 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
= 5 8571
imp 13189 89
imp 5202 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13188 13195
all 13196
spec 894 112 3279
spec 13197 17 13198
spec 13177 5 13199
mp 13060 13200 3279
= 17 3916
imp 13202 89
imp 13169 13203
imp 13204 89
imp 13205 89
all 13206
imp 1756 13190
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 5174 13212
imp 786 1530
all 13214
all 13215
imp 13216 822
imp 13217 89
imp 13218 89
imp 254 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 837 1914
all 13228
all 13229
imp 13230 872
imp 13231 89
imp 13232 89
imp 254 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
= 5 11171
imp 13242 89
imp 13241 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13227 13248
all 13249
spec 894 127 3279
spec 13250 112 13251
spec 13213 5 13252
mp 5074 13253 3279
= 112 17
= 8244 1
mp 13202 3279 3279
intro 13257
intro 13258
mp 13204 3279 13259
intro 13260
dne 13261
subst 8213 17 3916 13262 8220
= 8244 8571
= 227 6790
imp 13265 89
all 13266
imp 13267 89
+ 6795 127
= 17 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13268 13274
imp 13275 89
imp 13276 89
imp 13145 13277
imp 13278 89
imp 13279 89
imp 254 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
= 299 1731
imp 13289 89
all 13290
imp 13291 89
+ 1736 216
= 17 13293
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13292 13298
imp 13299 89
imp 13300 89
imp 1729 13301
imp 13302 89
imp 13303 89
imp 254 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 1756 5862
imp 13312 13313
= 227 2113
imp 13315 89
all 13316
imp 13317 89
+ 2118 127
= 17 13319
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 13318 13324
imp 13325 89
imp 13326 89
imp 2111 13327
imp 13328 89
imp 13329 89
imp 254 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 2138 104
imp 13338 13339
all 13340
spec 13341 5 3279
spec 13314 1 13342
= 112 8226
imp 13344 89
imp 13288 13345
mp 13288 3279 3279
intro 13347
intro 13348
mp 13346 3279 13349
intro 13350
dne 13351
mp 13288 13343 13352
mp 13169 3279 3279
intro 13354
intro 13355
mp 13204 3279 13356
intro 13357
dne 13358
mp 13169 13353 13359
refl 8226
law 13361
subst 13264 5 1 13360 13362
subst 13256 3916 17 13263 13363
mp 13344 3279 3279
intro 13365
intro 13366
mp 13346 3279 13367
intro 13368
dne 13369
subst 7502 8226 17 13364 13370
mp 13255 3279 13371
intro 13372
gen 13373
mp 13207 13254 13374
intro 13375
dne 13376
mp 37 3279 13377
intro 13378
gen 13379
mp 13142 13201 13380
intro 13381
dne 13382
intro 13383
intro 13384
gen 13385
gen 13386
intro 13387
gen 13388
mp 13066 13136 13389
gen 13390
mp 925 13036 13391
intro 13392
imp 13142 89
= 112 3916
imp 13395 89
imp 13169 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
s 11636
= 7 13402
imp 13403 89
all 13404
imp 13405 89
* 1 13402
+ 13407 5
= 112 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 13406 13413
imp 13414 89
imp 13415 89
all 13416
imp 5472 89
all 13418
imp 13419 89
all 13420
spec 781 5 3279
spec 13421 1 13422
spec 779 112 13423
= 127 8571
imp 13425 89
imp 1756 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
spec 13429 1 3279
= 127 247
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 245 13437
imp 13438 89
= 378 268
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 266 13444
imp 13445 89
= 378 5035
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 5034 13451
imp 13452 89
imp 13446 13453
imp 372 13454
all 13455
all 13456
= 169 381
imp 13458 89
all 13459
imp 13460 89
+ 386 17
= 127 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 13461 13467
imp 13468 89
imp 13469 89
imp 13457 13470
imp 13471 89
imp 13472 89
imp 13439 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
spec 13167 17 3279
= 239 5541
imp 13480 89
all 13481
imp 13482 89
+ 5546 51
= 112 13484
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 13483 13489
imp 13490 89
* 279 127
s 13492
= 840 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 838
= 216 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
imp 1299 13506
imp 837 13507
all 13508
all 13509
imp 13510 13416
imp 13511 89
imp 13512 89
imp 13491 13513
imp 13514 89
spec 13476 5 3279
mp 13491 3279 3279
= 377 236
imp 13518 89
all 13519
imp 13520 89
* 5585 216
s 13522
= 5030 13523
imp 13524 89
all 13525
imp 13526 89
* 1 13523
+ 13528 5028
= 378 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13527 13534
imp 13535 89
imp 6294 13536
imp 13521 13537
* 279 378
s 13539
= 5106 13540
imp 13541 89
all 13542
imp 13543 89
* 1 13540
+ 13545 3473
= 232 13546
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
imp 13544 13551
imp 13552 89
imp 1156 13553
imp 5104 13554
all 13555
spec 13556 5 3279
spec 13538 1 13557
= 2040 233
imp 13559 89
all 13560
imp 13561 89
imp 6539 5632
imp 6834 13563
spec 7053 378 7054
spec 13564 379 13565
mp 837 13566 3279
spec 102 378 3279
mp 13562 13567 13568
mp 1359 13558 13569
mp 1299 13570 3279
intro 13571
intro 13572
gen 13573
gen 13574
mp 13510 3279 13575
mp 13415 13576 3279
intro 13577
mp 13512 13517 13578
intro 13579
mp 13515 13516 13580
intro 13581
mp 13478 13479 13582
intro 13583
mp 13169 3279 13584
* 218 17
s 13586
= 709 13587
imp 13588 89
all 13589
imp 13590 89
* 1 13587
+ 13592 707
= 112 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
= 227 13587
imp 13601 89
all 13602
imp 13603 89
+ 13592 127
= 112 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13604 13610
imp 13611 89
* 5047 112
s 13613
= 299 13614
imp 13615 89
all 13616
imp 13617 89
* 1 13614
+ 13619 216
= 127 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13618 13625
imp 13626 89
= 7 13614
imp 13628 89
all 13629
imp 13630 89
+ 13619 5
= 127 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13631 13637
imp 13638 89
imp 13639 7502
imp 13627 13640
* 5123 127
s 13642
= 169 13643
imp 13644 89
all 13645
imp 13646 89
* 1 13643
+ 13648 17
= 216 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13647 13654
imp 13655 89
= 7 13643
imp 13657 89
all 13658
imp 13659 89
+ 13648 5
= 216 13661
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 13660 13666
imp 13667 89
imp 13668 104
imp 13656 13669
all 13670
imp 6294 104
imp 6282 13672
all 13673
all 13674
= 232 676
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 674 13680
imp 13681 89
= 232 688
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 687 13687
imp 13688 89
imp 13689 104
imp 13682 13690
all 13691
all 13692
all 13693
spec 701 17 3279
spec 13694 5 13695
spec 13675 220 13696
spec 13671 112 13697
spec 13641 3916 13698
mp 13612 13699 3279
= 299 217
imp 13701 89
all 13702
imp 13703 89
= 1405 379
imp 13705 89
all 13706
imp 13707 89
* 379 112
s 13709
= 7 13710
imp 13711 89
all 13712
imp 13713 89
* 1 13710
+ 13715 5
= 127 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13714 13721
imp 13722 89
= 789 13614
imp 13724 89
all 13725
imp 13726 89
+ 13619 787
= 127 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 13727 13733
imp 13734 89
imp 13723 13735
imp 13708 13736
imp 1359 13507
all 13738
spec 13739 127 3279
spec 13737 1 13740
spec 92 220 3279
mp 13704 13741 13742
mp 13415 13743 3279
mp 13600 13700 13744
mp 13395 13585 13745
intro 13746
mp 13398 13432 13747
intro 13748
mp 13431 3279 13749
intro 13750
gen 13751
mp 13417 13424 13752
intro 13753
dne 13754
intro 13755
mp 821 3279 3279
intro 13757
intro 13758
mp 823 3279 13759
intro 13760
dne 13761
mp 821 13756 13762
intro 13763
mp 805 3279 3279
intro 13765
intro 13766
mp 823 3279 13767
intro 13768
dne 13769
mp 805 13764 13770
intro 13771
mp 824 3279 3279
intro 13773
intro 13774
mp 826 3279 13775
intro 13776
dne 13777
mp 824 13772 13778
intro 13779
mp 826 3279 6184
intro 13781
dne 13782
mp 254 13780 13783
intro 13784
mp 827 13785 3279
mp 13401 3279 13786
intro 13787
gen 13788
mp 829 3279 13789
intro 13790
dne 13791
mp 13394 3279 13792
intro 13793
gen 13794
mp 832 3279 13795
intro 13796
dne 13797
intro 13798
gen 13799
gen 13800
gen 13801
mp 895 13393 13802
intro 13803
imp 663 89
all 13805
+ 1100 5
= 13807 17
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 687 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
* 193 5
spec 770 13818 3279
spec 13817 17 13819
imp 695 89
all 13821
imp 13822 89
spec 13821 1 3279
= 13807 216
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 687 13829
imp 13830 89
imp 13831 695
* 1026 1
+ 13833 5
= 13834 378
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 5343 13839
imp 13840 89
imp 13841 5352
all 13842
= 656 232
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 266 13848
imp 13849 89
= 232 268
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 266 13855
imp 13856 89
imp 13850 13857
all 13858
all 13859
spec 775 112 3279
spec 13860 17 13861
spec 13843 5 13862
spec 13832 1 13863
mp 663 13864 3279
mp 275 13824 13865
intro 13866
mp 13823 3279 13867
intro 13868
gen 13869
mp 13806 13820 13870
intro 13871
dne 13872
gen 13873
gen 13874
gen 13875
mp 782 13804 13876
intro 13877
mp 266 3279 3279
intro 13879
intro 13880
mp 662 3279 13881
intro 13882
dne 13883
mp 266 3279 13884
mp 660 3279 3279
intro 13886
intro 13887
mp 662 3279 13888
intro 13889
dne 13890
spec 678 1 3279
+ 7787 17
= 13893 42
= 1100 675
spec 66 262 3279
spec 13895 1 13896
refl 656
law 13898
subst 13894 655 267 13897 13899
= 1 13893
subst 13901 656 127 3279 13899
subst 3854 656 268 13900 13902
mp 269 13892 13903
intro 13904
mp 680 3279 13905
intro 13906
gen 13907
mp 659 13891 13908
intro 13909
dne 13910
mp 272 13885 13911
intro 13912
intro 13913
gen 13914
gen 13915
gen 13916
gen 13917
mp 776 13878 13918
intro 13919
= 641 168
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 640 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 769 13930
all 13931
= 7 168
imp 13933 89
all 13934
imp 13935 89
+ 11768 5
= 13937 0
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13936 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
ind 769
+ 58 0
= 13949 0
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 758 13954
imp 13955 89
spec 13945 0 3279
* 193 0
+ 13958 0
= 13959 0
spec 13951 0 3279
* 6 0
+ 13962 0
= 13963 1
mul0 193
law 13965
add0 13958
law 13967
subst 13964 13958 0 13966 13968
mp 13960 13961 13969
intro 13970
mp 13953 12608 13971
intro 13972
mp 13956 13957 13973
intro 13974
mp 13947 13948 13975
+ 612 5
= 13977 376
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 10039 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
mp 763 3279 3279
intro 13988
intro 13989
mp 765 3279 13990
intro 13991
dne 13992
+ 11160 5
= 13994 220
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 10130 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
= 6 376
imp 14005 89
= 5580 220
imp 14007 89
all 14008
imp 14009 89
+ 612 168
= 14011 376
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
imp 14010 14016
imp 14017 89
spec 14002 6 3279
imp 10979 89
= 5586 5
imp 14021 89
all 14022
imp 14023 89
imp 14020 14024
imp 5632 14025
spec 210 6 3279
spec 14026 376 14027
mp 6998 14028 3279
mp 14006 14029 3279
mp 14010 3279 14030
+ 628 6
= 14032 168
spec 14013 1 3279
+ 609 168
= 14035 1
s 641
+ 609 17
s 14038
= 14039 193
refl 14037
law 14041
subst 14040 641 17 3279 14042
addS 628 5
law 14044
subst 14036 14037 168 14043 14045
mp 14033 14034 14046
intro 14047
mp 14015 14031 14048
intro 14049
mp 14018 14019 14050
intro 14051
mp 14004 3279 14052
intro 14053
+ 612 0
= 14055 376
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 7911 14060
imp 14061 89
spec 14002 0 3279
spec 758 112 3279
mp 7911 3279 14064
* 376 193
+ 14066 0
= 14067 168
spec 14057 193 3279
* 220 6
+ 14070 0
= 14071 1
+ 628 376
+ 609 220
= 14074 1
+ 64 1
+ 64 168
= 14076 14077
= 1 220
subst 12686 6 376 3279 12917
refl 376
law 14081
subst 14079 376 6 14080 14082
+ 58 6
refl 14084
law 14085
subst 14078 6 376 14083 14086
subst 14075 14032 168 14046 14087
mulS 376 1
law 14089
add0 14066
law 14091
subst 14072 14066 14073 14090 14092
subst 14072 14073 168 14088 14093
mp 14068 14069 14094
intro 14095
mp 14059 14065 14096
intro 14097
mp 14062 14063 14098
intro 14099
mp 14004 3279 14100
intro 14101
mp 14006 14054 14102
intro 14103
dne 14104
mp 14004 3279 14105
intro 14106
gen 14107
mp 762 13993 14108
intro 14109
dne 14110
intro 14111
mp 640 3279 3279
intro 14113
intro 14114
mp 765 3279 14115
intro 14116
dne 14117
mp 640 14112 14118
mp 13987 3279 14119
intro 14120
gen 14121
mp 768 3279 14122
intro 14123
dne 14124
intro 14125
gen 14126
mp 13932 13976 14127
gen 14128
mp 771 13920 14129
intro 14130
imp 97 758
spec 175 0 3279
spec 14132 1 14133
mp 97 14134 10021
gen 14135
mp 759 14131 14136
intro 14137
= 5 51
= 17 51
= 227 5541
imp 14141 89
all 14142
imp 14143 89
+ 5546 127
= 112 14145
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 14144 14150
imp 14151 89
= 112 1
imp 5554 14153
imp 14152 14154
= 169 5503
imp 14156 89
all 14157
imp 14158 89
+ 5508 17
= 127 14160
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 14159 14165
imp 14166 89
= 7 5503
imp 14168 89
all 14169
imp 14170 89
+ 5508 5
= 127 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14171 14177
imp 14178 89
imp 14179 104
imp 14167 14180
all 14181
= 378 676
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 674 14187
imp 14188 89
= 378 688
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 687 14194
imp 14195 89
imp 14196 104
imp 14189 14197
all 14198
all 14199
all 14200
spec 701 5 3279
spec 14201 1 14202
spec 699 0 14203
spec 14182 17 14204
spec 14155 51 14205
mp 737 14206 3279
mp 254 14207 3279
intro 14208
mp 737 3279 3279
intro 14210
intro 14211
mp 739 3279 14212
intro 14213
dne 14214
mp 737 14209 14215
intro 14216
mp 725 3279 3279
intro 14218
intro 14219
mp 739 3279 14220
intro 14221
dne 14222
mp 725 14217 14223
intro 14224
mp 740 3279 3279
intro 14226
intro 14227
mp 742 3279 14228
intro 14229
dne 14230
mp 740 14225 14231
intro 14232
mp 742 3279 6184
intro 14234
dne 14235
mp 254 14233 14236
intro 14237
mp 743 14238 3279
mp 14140 3279 14239
intro 14240
gen 14241
mp 745 3279 14242
intro 14243
dne 14244
mp 14139 3279 14245
intro 14246
gen 14247
mp 748 3279 14248
intro 14249
dne 14250
intro 14251
gen 14252
gen 14253
mp 753 14138 14254
intro 14255
+ 1100 17
= 14257 216
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 674 14262
imp 14263 89
+ 7964 112
= 14265 378
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 7768 14270
imp 14271 89
= 7 7110
imp 14273 89
all 14274
imp 14275 89
+ 7964 5
= 14277 378
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 14276 14282
imp 14283 89
imp 14284 5862
imp 14272 14285
+ 7976 17
= 14287 232
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 7149 14292
imp 14293 89
= 7 7145
imp 14295 89
all 14296
imp 14297 89
+ 7976 5
= 14299 232
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 14298 14304
imp 14305 89
imp 14306 104
imp 14294 14307
all 14308
= 629 235
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 627 14314
imp 14315 89
= 641 235
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 640 14321
imp 14322 89
imp 14323 104
imp 14316 14324
all 14325
all 14326
spec 653 127 3279
spec 14327 261 14328
spec 14309 5 14329
spec 14286 1 14330
+ 7115 5
= 378 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14276 14337
imp 14338 89
imp 14339 14284
+ 7998 5
= 14341 232
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 1147 14346
imp 14347 89
imp 1156 14348
all 14349
= 235 268
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 266 14355
imp 14356 89
= 656 235
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 266 14362
imp 14363 89
imp 14357 14364
all 14365
all 14366
spec 667 127 3279
spec 14367 112 14368
spec 14350 17 14369
spec 14340 5 14370
mp 683 14371 3279
mp 14264 14331 14372
spec 14340 1 14370
mp 695 14374 3279
mp 13831 14373 14375
intro 14376
intro 14377
gen 14378
gen 14379
gen 14380
gen 14381
gen 14382
mp 702 14256 14383
intro 14384
mp 274 3279 13881
intro 14386
dne 14387
mp 266 3279 14388
spec 14259 1 3279
= 13893 1
subst 14391 268 127 7705 13900
mp 657 14390 14392
intro 14393
mp 14261 3279 14394
intro 14395
gen 14396
mp 271 7695 14397
intro 14398
dne 14399
mp 660 14389 14400
intro 14401
intro 14402
gen 14403
gen 14404
gen 14405
gen 14406
mp 668 14385 14407
intro 14408
imp 614 89
all 14410
= 610 14038
= 8346 6780
= 127 112
imp 14413 14414
= 8575 13
= 216 5
imp 14416 14417
all 14418
spec 46 112 3279
spec 14419 17 14420
spec 14415 609 14421
+ 11636 127
= 14423 1
= 378 1
+ 11160 112
+ 11636 112
= 14426 14427
imp 968 5862
imp 121 14429
spec 214 5 3279
spec 14430 1 14431
= 377 217
imp 14433 89
all 14434
imp 14435 89
= 227 379
imp 14437 89
all 14438
imp 14439 89
+ 857 112
= 14441 378
+ 11160 127
= 14443 378
imp 14444 204
imp 14442 14445
imp 14440 14446
= 299 233
imp 14448 89
all 14449
imp 14450 89
+ 380 127
= 14452 232
* 379 1
+ 14454 216
= 14455 232
imp 14456 204
imp 14453 14457
imp 14451 14458
all 14459
+ 6789 216
= 14461 235
* 233 1
+ 14463 17
= 14464 235
imp 14465 204
imp 14462 14466
imp 1409 14467
all 14468
all 14469
= 227 1410
imp 14471 89
all 14472
imp 14473 89
+ 1730 112
= 14475 1275
* 236 1
+ 14477 17
= 14478 1275
imp 14479 204
imp 14476 14480
imp 14474 14481
all 14482
all 14483
all 14484
= 610 339
= 613 339
imp 14487 204
imp 14486 14488
imp 231 14489
all 14490
all 14491
all 14492
all 14493
spec 622 216 3279
spec 14494 127 14495
spec 14485 17 14496
spec 14470 112 14497
spec 14460 1 14498
spec 14447 5 14499
mp 14436 14500 3279
mp 614 14501 3279
mp 611 14502 3279
mp 108 14432 14503
= 299 379
imp 14505 89
all 14506
imp 14507 89
= 14423 378
= 14426 378
imp 14510 968
imp 14509 14511
imp 14508 14512
= 1405 233
imp 14514 89
all 14515
imp 14516 89
+ 380 216
= 14518 232
+ 14454 127
= 14520 232
imp 14521 204
imp 14519 14522
imp 14517 14523
all 14524
= 1790 236
imp 14526 89
all 14527
imp 14528 89
+ 6789 378
= 14530 235
imp 14531 14466
imp 14529 14532
all 14533
all 14534
spec 14485 112 14496
spec 14535 17 14536
spec 14525 5 14537
spec 14513 1 14538
mp 231 14539 3279
mp 611 14540 3279
mp 614 14541 3279
mp 204 14504 14542
subst 5900 5 1 14543 5902
subst 10270 1 5 14544 10272
refl 14038
law 14546
subst 14428 5 1 14545 14547
= 1 14441
refl 613
law 14550
subst 14549 613 216 3279 14551
subst 14425 613 14038 14548 14552
subst 14424 216 14038 14553 3279
mp 14412 14422 14554
mp 13255 3279 14555
intro 14556
gen 14557
mp 14411 3279 14558
intro 14559
dne 14560
mp 37 3279 14561
intro 14562
gen 14563
mp 632 3279 14564
intro 14565
dne 14566
intro 14567
mp 645 3279 3279
intro 14569
intro 14570
mp 647 3279 14571
intro 14572
dne 14573
mp 645 14568 14574
intro 14575
mp 647 3279 14115
intro 14577
dne 14578
mp 640 14576 14579
intro 14580
mp 648 14581 3279
intro 14582
mp 633 3279 3279
intro 14584
intro 14585
mp 635 3279 14586
intro 14587
dne 14588
mp 633 14583 14589
intro 14590
mp 627 3279 3279
intro 14592
intro 14593
mp 635 3279 14594
intro 14595
dne 14596
mp 627 14591 14597
intro 14598
mp 636 14599 3279
intro 14600
intro 14601
gen 14602
gen 14603
gen 14604
gen 14605
mp 654 14409 14606
intro 14607
s 14423
+ 14609 1
= 14610 14423
imp 14611 89
all 14612
imp 14613 89
spec 181 610 3279
+ 14441 1
= 14616 14423
imp 14617 89
all 14618
imp 14619 89
= 14610 14441
imp 14621 89
all 14622
imp 14623 89
+ 13709 216
s 14625
+ 14626 1
* 379 17
+ 14628 127
= 14627 14629
imp 14630 89
all 14631
imp 14632 89
+ 14629 1
= 14634 5
imp 14635 89
all 14636
imp 14637 89
= 14627 5
imp 14639 89
all 14640
imp 14641 89
imp 14638 14642
imp 14633 14643
* 233 127
+ 14645 378
s 14646
+ 14647 1
= 14648 17
imp 14649 89
all 14650
imp 14651 89
= 14648 5
imp 14653 89
all 14654
imp 14655 89
imp 108 14656
imp 14652 14657
all 14658
s 610
spec 125 14660 3279
spec 14659 613 14661
spec 14644 610 14662
+ 11636 217
+ 14664 1
= 14665 14441
imp 14666 89
all 14667
imp 14668 89
= 14610 14664
imp 14670 89
all 14671
imp 14672 89
+ 13709 379
= 14627 14674
imp 14675 89
all 14676
imp 14677 89
+ 14674 1
= 14679 5
imp 14680 89
all 14681
imp 14682 89
imp 14683 14642
imp 14678 14684
spec 14659 14074 14661
spec 14685 613 14686
+ 11636 220
+ 14688 1
= 14689 14664
imp 14690 89
all 14691
imp 14692 89
= 14610 14688
imp 14694 89
all 14695
imp 14696 89
+ 13709 217
= 14627 14698
imp 14699 89
all 14700
imp 14701 89
+ 14698 1
= 14703 5
imp 14704 89
all 14705
imp 14706 89
imp 14707 14642
imp 14702 14708
+ 609 376
spec 14659 14710 14661
spec 14709 14074 14711
= 14660 14710
= 14609 1
imp 14714 14642
spec 110 14660 3279
spec 14715 14710 14716
= 1 14688
addS 609 112
law 14719
refl 14710
law 14721
subst 14718 14710 14660 14720 14722
mp 14713 14717 14723
mp 14697 14712 14724
+ 11636 1
= 14726 11636
imp 14727 89
all 14728
imp 14729 89
+ 13709 1
= 14731 13709
imp 14732 89
all 14733
imp 14734 89
= 299 5
imp 14736 89
all 14737
imp 14738 89
+ 13709 5
= 14703 14740
imp 14741 89
all 14742
imp 14743 89
imp 14739 14744
imp 14735 14745
+ 14645 1
= 14747 14645
imp 14748 89
all 14749
imp 14750 89
+ 14645 17
+ 14752 1
+ 14645 5
= 14753 14754
imp 14755 89
all 14756
imp 14757 89
imp 108 14758
imp 14751 14759
all 14760
+ 6046 1
= 14762 112
imp 14763 89
all 14764
imp 14765 89
+ 6046 17
+ 14767 1
= 14768 135
imp 14769 89
all 14770
imp 14771 89
imp 108 14772
imp 14766 14773
all 14774
all 14775
spec 144 609 3279
spec 14776 609 14777
spec 14761 376 14778
spec 14746 220 14779
spec 92 609 3279
mp 14730 14780 14781
mp 231 14782 3279
mp 14693 14725 14783
mp 14673 14687 14784
+ 857 1
= 14786 14441
imp 14787 89
all 14788
imp 14789 89
= 14665 857
imp 14791 89
all 14792
imp 14793 89
= 14679 14628
imp 14795 89
all 14796
imp 14797 89
+ 14628 1
= 14799 5
imp 14800 89
all 14801
imp 14802 89
imp 14803 14683
imp 14798 14804
+ 14645 233
+ 14806 1
= 14807 17
imp 14808 89
all 14809
imp 14810 89
= 14807 5
imp 14812 89
all 14813
imp 14814 89
imp 108 14815
imp 14811 14816
all 14817
spec 125 14074 3279
spec 14818 612 14819
spec 14805 613 14820
* 217 168
+ 14822 1
= 14823 857
imp 14824 89
all 14825
imp 14826 89
= 14665 14822
imp 14828 89
all 14829
imp 14830 89
* 379 376
= 14679 14832
imp 14833 89
all 14834
imp 14835 89
+ 14832 1
= 14837 5
imp 14838 89
all 14839
imp 14840 89
imp 14841 14683
imp 14836 14842
spec 14818 14070 14819
spec 14843 612 14844
= 14074 14070
= 14664 1
imp 14847 14683
spec 110 14074 3279
spec 14848 14070 14849
= 1 14822
mulS 220 5
law 14852
refl 14070
law 14854
subst 14851 14070 14074 14853 14855
mp 14846 14850 14856
mp 14831 14845 14857
= 14837 380
imp 14859 89
all 14860
imp 14861 89
imp 5632 14862
imp 13708 14863
= 1790 233
imp 14865 89
all 14866
imp 14867 89
* 233 17
+ 14869 1
= 14870 6789
imp 14871 89
all 14872
imp 14873 89
imp 108 14874
imp 14868 14875
all 14876
= 1574 112
imp 14878 89
all 14879
imp 14880 89
* 236 17
+ 14882 1
= 14883 148
imp 14884 89
all 14885
imp 14886 89
imp 108 14887
imp 14881 14888
all 14889
all 14890
spec 157 220 3279
spec 14891 220 14892
spec 14877 6 14893
spec 14864 1 14894
mp 13704 14895 13742
mp 186 14896 3279
mp 14827 14858 14897
mp 14794 14821 14898
= 613 613
spec 14788 17 3279
mp 14900 14901 14551
intro 14902
mp 14790 14899 14903
mp 14669 14785 14904
mp 14624 14663 14905
= 613 610
= 14441 1
imp 14908 14638
spec 110 613 3279
spec 14909 610 14910
= 1 14423
refl 610
law 14913
subst 14912 610 216 3279 14914
subst 14908 216 610 14915 3279
mp 14907 14911 14916
mp 14620 14906 14917
mp 14614 14615 14918
intro 14919
imp 204 89
spec 607 1 3279
spec 606 5 14922
mp 14921 14923 3279
mp 186 14920 14924
intro 14925
dne 14926
intro 14927
intro 14928
intro 14929
gen 14930
gen 14931
gen 14932
gen 14933
gen 14934
gen 14935
mp 623 14608 14936
intro 14937
imp 10270 89
spec 209 5 10252
imp 976 968
spec 206 5 3279
spec 14941 1 14942
mp 200 14943 3279
mp 204 14940 14944
spec 12816 1 12817
subst 10270 1 5 3279 10272
mp 104 14946 14947
mp 108 3279 14948
intro 14949
mp 14939 14945 14950
intro 14951
gen 14952
gen 14953
mp 608 14938 14954
intro 14955
+ 5047 1
= 14957 217
imp 14958 89
all 14959
imp 14960 89
imp 14961 3922
+ 236 112
= 14963 1410
imp 1458 3818
imp 14965 89
imp 14966 89
imp 254 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
= 227 304
imp 14976 89
all 14977
imp 14978 89
+ 309 127
= 17 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14979 14985
imp 14986 89
imp 14987 89
imp 298 14988
imp 14989 89
imp 14990 89
imp 254 14991
imp 14992 89
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 3959
imp 15000 89
imp 15001 89
imp 14975 15002
imp 15003 89
imp 15004 89
imp 14964 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 14508 15019
imp 15020 89
imp 14962 15021
imp 15022 89
= 1405 216
imp 15024 89
all 15025
imp 15026 89
imp 15027 225
= 6495 378
imp 15029 89
all 15030
imp 15031 89
+ 235 112
= 15033 1275
= 299 1673
imp 15035 89
all 15036
imp 15037 89
+ 1678 216
= 17 15039
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 15038 15044
imp 15045 89
imp 15046 89
imp 1671 15047
imp 15048 89
imp 15049 89
imp 254 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
= 227 457
imp 15059 89
all 15060
imp 15061 89
+ 462 127
= 17 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15062 15068
imp 15069 89
imp 15070 89
imp 455 15071
imp 15072 89
imp 15073 89
imp 254 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 412
imp 15083 89
imp 15084 89
imp 15058 15085
imp 15086 89
imp 15087 89
imp 15034 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15032 15102
imp 15103 89
imp 15028 15104
imp 15105 89
= 1405 217
imp 15107 89
all 15108
imp 15109 89
imp 15110 191
= 299 378
imp 15112 89
all 15113
imp 15114 89
= 14963 1275
imp 14999 562
imp 15117 89
imp 15118 89
imp 15058 15119
imp 15120 89
imp 15121 89
imp 15116 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15115 15136
imp 15137 89
imp 15111 15138
imp 15139 89
= 112 25
imp 15140 15141
imp 15106 15142
imp 15023 15143
+ 5123 1
= 15145 379
imp 15146 89
all 15147
imp 15148 89
= 127 0
imp 15149 15150
= 1411 340
= 299 1845
imp 15153 89
all 15154
imp 15155 89
+ 1850 216
= 17 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15156 15162
imp 15163 89
imp 15164 89
imp 1842 15165
imp 15166 89
imp 15167 89
imp 254 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
* 59 235
= 15177 17
imp 15178 89
imp 406 15179
imp 15180 89
imp 15181 89
imp 1486 15182
imp 15183 89
imp 15184 89
imp 15176 15185
imp 15186 89
imp 15187 89
imp 15152 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 14517 15202
imp 15203 89
imp 15151 15204
imp 15205 89
= 1790 378
imp 15207 89
all 15208
imp 15209 89
imp 15210 441
= 1658 232
imp 15212 89
all 15213
imp 15214 89
= 1663 339
= 299 2055
imp 15217 89
all 15218
imp 15219 89
+ 2060 216
= 17 15221
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 15220 15226
imp 15227 89
imp 15228 89
imp 2053 15229
imp 15230 89
imp 15231 89
imp 254 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 1701
imp 15241 89
imp 15242 89
imp 15216 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15215 15257
imp 15258 89
imp 15211 15259
imp 15260 89
= 1790 379
imp 15262 89
all 15263
imp 15264 89
imp 15265 191
= 1405 232
imp 15267 89
all 15268
imp 15269 89
= 1411 339
imp 1486 562
imp 15272 89
imp 15273 89
imp 15240 15274
imp 15275 89
imp 15276 89
imp 15271 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15270 15291
imp 15292 89
imp 15266 15293
imp 15294 89
= 127 8
imp 15295 15296
imp 15261 15297
imp 15206 15298
all 15299
= 1399 233
imp 15301 89
all 15302
imp 15303 89
imp 15304 225
= 1795 301
imp 1870 412
imp 15307 89
imp 15308 89
imp 1451 15309
imp 15310 89
imp 15311 89
imp 15306 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 14529 15326
imp 15327 89
imp 15305 15328
imp 15329 89
= 1574 232
imp 15331 89
all 15332
imp 15333 89
imp 15334 441
= 2040 235
imp 15336 89
all 15337
imp 15338 89
= 2045 300
imp 1618 2083
imp 15341 89
imp 15342 89
imp 15340 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 15339 15357
imp 15358 89
imp 15335 15359
imp 15360 89
= 1574 233
imp 15362 89
all 15363
imp 15364 89
imp 15365 191
= 1790 235
imp 15367 89
all 15368
imp 15369 89
= 1795 300
imp 1870 562
imp 15372 89
imp 15373 89
imp 1618 15374
imp 15375 89
imp 15376 89
imp 15371 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15370 15391
imp 15392 89
imp 15366 15393
imp 15394 89
imp 15395 587
imp 15361 15396
imp 15330 15397
all 15398
all 15399
= 1784 220
imp 15401 89
all 15402
imp 15403 89
imp 15404 225
= 234 331
imp 1835 415
imp 15407 89
imp 15408 89
imp 15406 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 14474 15423
imp 15424 89
imp 15405 15425
imp 15426 89
= 1958 127
imp 15428 89
all 15429
imp 15430 89
imp 15431 441
= 128 1275
imp 15433 89
all 15434
imp 15435 89
= 447 330
imp 2002 525
imp 15438 89
imp 15439 89
imp 15437 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15436 15454
imp 15455 89
imp 15432 15456
imp 15457 89
= 1958 220
imp 15459 89
all 15460
imp 15461 89
imp 15462 191
= 227 1275
imp 15464 89
all 15465
imp 15466 89
= 234 330
imp 2002 565
imp 15469 89
imp 15470 89
imp 15468 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15467 15485
imp 15486 89
imp 15463 15487
imp 15488 89
imp 15489 587
imp 15458 15490
imp 15427 15491
all 15492
all 15493
all 15494
spec 594 127 3279
spec 15495 112 15496
spec 15400 17 15497
spec 15300 5 15498
spec 15144 1 15499
intro 15500
gen 15501
gen 15502
gen 15503
gen 15504
gen 15505
mp 601 14956 15506
intro 15507
spec 7053 1 7054
spec 10015 5 15509
spec 5865 1 5866
mp 108 15511 3279
mp 187 15512 3279
mp 186 15510 15513
mp 204 15514 3279
mp 7035 7036 15515
intro 15516
dne 15517
intro 15518
intro 15519
gen 15520
gen 15521
mp 215 15508 15522
intro 15523
mp 192 12546 3279
= 227 112
imp 15526 89
all 15527
imp 15528 89
spec 15527 1 3279
+ 220 5
= 15531 1
= 1 133
refl 135
law 15534
subst 15533 135 17 3279 15535
subst 8213 17 135 15536 8220
= 15531 128
+ 51 6780
+ 112 193
+ 127 6
= 1 15541
= 15541 1
+ 112 754
+ 127 8561
= 15545 1
+ 51 113
+ 51 6582
= 15548 754
spec 8799 1 8800
refl 15547
law 15551
subst 15549 113 6780 15550 15552
+ 127 754
+ 51 128
= 15554 15555
spec 8811 51 8812
spec 15556 1 15557
subst 15546 15547 15539 15553 15558
= 15541 128
refl 15540
law 15561
subst 15560 193 754 11031 15562
subst 15543 15544 15539 15559 15563
subst 15542 15540 15539 15564 15562
+ 9188 1
+ 8543 5
= 15567 1
+ 8543 1
= 15569 15555
spec 10424 112 10425
spec 15570 1 15571
subst 15568 15547 15539 15553 15572
= 15531 13
refl 377
law 15575
subst 15574 376 9188 9410 15576
subst 15532 15566 15539 15573 15577
subst 15532 15539 15540 15565 15578
subst 15538 193 5 11785 15579
subst 15532 135 17 15537 15580
mp 10010 15530 15581
intro 15582
mp 15529 3279 15583
intro 15584
gen 15585
mp 196 15525 15586
intro 15587
dne 15588
mp 10013 3279 15589
intro 15590
= 112 113
= 1 9396
refl 10987
law 15594
subst 15593 10987 17 11403 15595
subst 15592 0 1 12553 15596
subst 14153 25 5 3279 15597
mp 37 3279 15598
intro 15599
dne 15600
mp 10013 3279 15601
intro 15602
mp 192 15591 15603
intro 15604
dne 15605
mp 10013 3279 15606
intro 15607
gen 15608
mp 107 3279 15609
intro 15610
dne 15611
intro 15612
intro 15613
gen 15614
gen 15615
mp 211 15524 15616
intro 15617
imp 186 89
= 8 168
imp 15620 89
all 15621
imp 15622 89
imp 15619 15623
all 15624
imp 206 15625
all 15626
imp 97 89
imp 15628 12581
all 15629
ind 206
mp 97 3279 10021
intro 15632
dne 15633
intro 15634
gen 15635
mp 15630 15631 15636
= 25 376
imp 15638 89
all 15639
imp 15640 89
spec 175 1 3279
spec 174 17 15642
imp 12643 1013
spec 15644 1 3279
= 227 6
imp 15646 89
all 15647
imp 15648 89
imp 1189 15649
spec 175 17 3279
spec 15650 1 15651
mp 121 15652 3279
subst 7050 193 5 11785 15653
mp 10013 3279 15654
intro 15655
mp 976 15645 15656
mp 968 15643 15657
subst 12639 193 5 11785 15658
mp 15641 3279 15659
intro 15660
gen 15661
mp 196 15525 15662
intro 15663
dne 15664
mp 15623 3279 15665
intro 15666
spec 97 6 3279
subst 12564 0 1 12553 15668
mp 15623 3279 15669
intro 15670
mp 192 15667 15671
intro 15672
dne 15673
intro 15674
gen 15675
intro 15676
gen 15677
mp 15627 15637 15678
mp 207 15618 15679
intro 15680
= 193 0
imp 15682 89
= 6 193
imp 15684 89
all 15685
imp 15686 89
imp 15683 15687
imp 198 15688
all 15689
= 0 0
imp 15691 89
= 0 193
imp 15693 89
all 15694
imp 15695 89
imp 15692 15696
ind 198
refl 0
law 15699
mp 15691 3279 15700
intro 15701
dne 15702
intro 15703
mp 15697 15698 15704
= 193 193
spec 15685 1 3279
refl 193
law 15708
mp 15706 15707 15709
intro 15710
intro 15711
intro 15712
gen 15713
mp 15690 15705 15714
mp 199 15681 15715
intro 15716
mp 186 15510 3279
spec 110 1 3279
spec 109 5 15719
subst 5900 5 1 3279 5902
mp 10270 15720 15721
mp 204 15718 15722
mp 7035 7036 15723
intro 15724
intro 15725
gen 15726
gen 15727
mp 190 15717 15728
intro 15729
nz 1
law 15731
+ 5 193
= 15733 10985
+ 1 6
= 15735 11017
= 6 0
imp 15736 15737
+ 1 168
= 15739 13
= 168 5
imp 15740 15741
all 15742
spec 46 193 3279
spec 15743 0 15744
spec 15738 5 15745
+ 17 6
= 15747 1
= 1 10987
refl 10985
law 15750
subst 15749 10985 5 10991 15751
subst 10963 5 10985 15752 3279
+ 17 8561
= 15754 1
+ 17 754
= 15756 10973
spec 8653 51 8654
spec 15757 1 15758
subst 15755 9869 10960 10971 15759
= 15747 25
refl 15733
law 15762
subst 15761 193 754 11031 15763
subst 15748 9868 10960 15760 15764
subst 15748 10960 7 11006 15765
subst 15748 7 10985 15753 15766
mp 15734 15746 15767
mp 15682 15732 15768
mp 89 3279 15769
intro 15770
gen 15771
mp 179 3279 15772
intro 15773
dne 15774
intro 15775
gen 15776
mp 182 15730 15777
intro 15778
spec 12927 1 3279
+ 376 5
= 15781 193
= 1 135
refl 25
law 15784
subst 15783 25 5 3279 15785
subst 5900 5 25 15786 5902
= 15781 1
+ 51 42
s 25
s 135
= 1 15791
= 15791 1
+ 42 51
+ 3424 51
= 15795 1
+ 1 10964
spec 9870 17 9872
+ 1 10982
+ 5 9392
= 15800 8
refl 15799
law 15802
subst 15801 10982 10964 11398 15803
+ 3424 1
= 15805 8651
spec 22 17 8342
spec 15806 51 15807
subst 15796 15799 15797 15804 15808
subst 15796 15797 15789 15798 15809
s 42
= 1 15795
+ 42 0
s 15813
+ 3424 0
s 15815
= 15816 193
add0 42
law 15818
refl 15814
law 15820
subst 15817 15813 42 15819 15821
addS 42 0
law 15823
subst 15796 15814 15811 15822 15824
refl 15794
law 15826
subst 15812 15794 15811 15825 15827
= 15791 193
spec 6781 1 6782
refl 15790
law 15831
subst 15829 25 42 15830 15832
subst 15793 15811 15794 15828 15833
subst 15793 15794 15789 15810 15834
subst 15792 15790 15789 15835 15832
+ 9188 5
= 15837 1
+ 51 135
= 15839 754
refl 10973
law 15841
subst 15840 25 42 15830 15842
= 15566 15547
spec 10424 17 10425
spec 15844 1 15845
subst 15838 10973 15789 15843 15846
= 15781 13
refl 169
law 15849
subst 15848 168 10964 11413 15850
subst 15788 10972 15789 15847 15851
subst 15788 15789 15790 15836 15852
subst 15782 25 5 15787 15853
mp 170 15780 15854
intro 15855
mp 12929 3279 15856
intro 15857
gen 15858
mp 107 3279 15859
intro 15860
dne 15861
intro 15862
gen 15863
gen 15864
mp 176 15779 15865
intro 15866
spec 130 1 3279
+ 113 5
= 15869 18
= 9112 113
= 6582 112
imp 15871 15872
= 6446 8
= 6445 5
imp 15874 15875
all 15876
spec 40 113 3279
spec 15877 17 15878
spec 15873 5 15879
+ 6582 17
= 15881 1
+ 1 3424
+ 133 5
= 1 15884
= 15884 1
+ 3426 5
= 15887 1
+ 5 6780
spec 32 112 8669
+ 17 6582
= 15891 25
refl 8651
law 15893
subst 15892 113 6780 15550 15894
+ 3426 1
+ 17 128
= 15896 15897
spec 8299 112 8300
spec 15898 1 15899
subst 15888 8651 15889 15895 15900
subst 15888 15889 15883 15890 15901
= 15884 13
spec 8799 5 8800
refl 159
law 15905
subst 15903 135 3424 15904 15906
subst 15886 15805 15883 15902 15907
subst 15885 159 15883 15908 15906
+ 6780 5
+ 5 127
+ 15911 17
= 15912 1
+ 1 135
+ 5 133
= 15915 8
refl 15914
law 15917
subst 15916 135 3424 15904 15918
+ 15911 1
= 15920 8820
spec 22 112 8342
spec 15921 5 15922
subst 15913 15914 15883 15919 15923
= 15881 42
refl 15869
law 15926
subst 15925 113 6780 15550 15927
subst 15882 15910 15883 15924 15928
subst 15882 15883 159 15909 15929
subst 15882 159 18 3279 15930
mp 15870 15880 15931
mp 114 15868 15932
intro 15933
mp 132 3279 15934
intro 15935
gen 15936
mp 162 3279 15937
intro 15938
dne 15939
intro 15940
gen 15941
gen 15942
gen 15943
mp 167 15867 15944
intro 15945
* 216 112
+ 15947 1
= 15948 146
imp 15949 89
all 15950
imp 15951 89
* 378 127
+ 15953 1
= 15954 15947
imp 15955 89
all 15956
imp 15957 89
+ 1390 1770
+ 15947 15959
= 15960 146
spec 15956 15959 3279
+ 5378 64
+ 15953 15963
= 15964 884
= 1 8186
refl 1105
law 15967
subst 15966 1105 127 3279 15968
subst 7702 127 1105 15969 7704
* 8186 5
+ 5378 15971
+ 15953 15972
* 8186 1
= 15973 15974
= 1 6582
refl 113
law 15977
subst 15976 113 17 3279 15978
subst 8213 17 113 15979 8220
= 15973 1
+ 1390 1325
+ 3916 15982
+ 64 15983
* 1105 113
* 8186 6582
= 1 15986
= 15986 1
+ 5 216
* 15989 6780
+ 17 378
* 15991 15911
= 15992 1
+ 64 1390
+ 3916 1325
+ 15994 15995
+ 3489 5378
+ 707 4997
+ 15997 15998
= 15999 1
+ 1390 15995
+ 64 16001
+ 5378 15998
+ 3489 16003
= 16004 9067
+ 5378 8269
+ 707 10409
= 16006 16007
spec 11457 3916 11458
spec 16008 1325 16009
refl 16002
law 16011
subst 16005 16001 15983 16010 16012
+ 15997 1
+ 3489 10409
= 16014 16015
spec 9179 1390 9180
spec 16016 15995 16017
subst 16000 16002 15984 16013 16018
* 5 6780
* 216 6780
+ 16020 16021
* 17 15911
* 378 15911
+ 16023 16024
= 16025 1
+ 15994 16021
+ 15997 16024
= 16028 16014
= 16024 1
+ 2150 15947
+ 8879 15953
= 16032 1
+ 3916 15947
+ 707 15953
= 16035 8269
spec 8885 112 8886
refl 16034
law 16038
subst 16036 15947 1325 16037 16039
+ 1 15953
= 16032 16041
refl 16031
law 16043
subst 16042 2150 3916 8887 16044
subst 16033 16034 15995 16040 16045
* 378 8
+ 8879 2485
= 16047 16048
* 232 8
* 232 5
+ 16051 2819
= 16050 16052
all 16053
spec 74 216 3279
spec 16054 1 16055
spec 16049 112 16056
subst 16030 16031 15995 16046 16057
refl 16027
law 16059
subst 16029 16021 15995 16058 16060
+ 1 16024
= 16025 16062
= 16023 1
+ 59 1390
+ 69 5378
= 16066 11277
refl 16065
law 16068
subst 16067 59 64 3540 16069
spec 8411 1 8412
spec 72 112 16071
subst 16064 16065 15994 16070 16072
refl 16022
law 16074
subst 16063 16020 15994 16073 16075
subst 16026 16027 15996 16061 16076
* 15991 1
+ 70 2485
= 16078 16079
spec 3910 216 3911
spec 16080 6780 16081
subst 15993 16022 15996 16077 16082
subst 15993 15996 15984 16019 16083
* 15989 113
* 15991 6582
= 16086 16078
refl 16085
law 16088
subst 16087 113 6780 15550 16089
* 1 6582
= 15986 16091
spec 8505 5 8506
refl 15985
law 16094
subst 16092 1105 15989 16093 16095
subst 15988 16085 15990 16090 16096
subst 15988 15990 15984 16084 16097
subst 15987 15985 15984 16098 16095
+ 3916 1390
+ 64 16100
+ 1325 16101
+ 707 5378
+ 3489 16103
+ 4997 16104
= 16105 1
+ 1325 16100
+ 64 16107
+ 4997 16103
+ 3489 16109
= 16110 9067
= 16109 1
+ 1325 1390
+ 3916 16113
+ 4997 5378
+ 707 16115
= 16116 8269
+ 4997 1
+ 1 4997
= 16118 16119
spec 15 1325 3279
spec 16120 1390 16121
refl 16114
law 16123
subst 16117 16113 15982 16122 16124
+ 4997 8269
+ 707 16118
= 16126 16127
+ 5313 8
+ 5313 1
+ 5 16130
= 16129 16131
all 16132
spec 34 1325 3279
spec 16133 3916 16134
spec 16128 1390 16135
subst 16112 16114 15983 16125 16136
refl 16108
law 16138
subst 16111 16107 15983 16137 16139
+ 4997 9067
+ 3489 16118
= 16141 16142
spec 16133 64 16134
spec 16143 16100 16144
subst 16106 16108 15984 16140 16145
* 1105 1
+ 1390 16147
+ 1325 16148
+ 4997 15972
= 16150 16118
= 15972 1
+ 64 3916
+ 1390 16153
+ 3489 707
+ 5378 16155
= 16156 1
+ 1390 3916
+ 64 16158
+ 5378 707
+ 3489 16160
= 16161 9067
spec 11278 3916 11279
refl 16159
law 16164
subst 16162 16158 16100 16163 16165
+ 5378 9067
= 16167 16015
spec 11457 64 11458
spec 16168 3916 16169
subst 16157 16159 16101 16166 16170
= 15972 10409
= 15971 1
* 15989 1
* 15991 5
= 16175 1
+ 59 2150
+ 69 8879
= 16178 1
+ 64 2150
+ 3489 8879
= 16181 9067
refl 16180
law 16183
subst 16182 2150 3916 8887 16184
= 16178 8891
refl 16177
law 16187
subst 16186 59 64 3540 16188
subst 16179 16180 16153 16185 16189
spec 16080 1 16081
subst 16176 16177 16153 16190 16191
= 15971 64
refl 16147
law 16194
subst 16193 1105 15989 16093 16195
subst 16173 16174 16153 16192 16196
refl 16148
law 16198
subst 16172 16147 16153 16197 16199
subst 16152 16154 16101 16171 16200
refl 16149
law 16202
subst 16151 16148 16101 16201 16203
+ 1 15972
= 15973 16205
+ 15947 16148
refl 16207
law 16208
subst 16206 15947 1325 16037 16209
subst 15981 16149 16102 16204 16210
subst 15981 16102 15984 16146 16211
subst 15981 15984 15985 16099 16212
subst 15975 113 17 15980 16213
subst 15965 1105 127 15970 16214
mp 15961 15962 16215
intro 16216
mp 15958 3279 16217
intro 16218
gen 16219
mp 116 3279 16220
intro 16221
dne 16222
mp 15952 3279 16223
intro 16224
gen 16225
mp 131 3279 16226
intro 16227
dne 16228
intro 16229
intro 16230
gen 16231
gen 16232
gen 16233
gen 16234
mp 158 15946 16235
intro 16236
+ 216 112
+ 16238 1
= 16239 133
imp 16240 89
all 16241
imp 16242 89
+ 378 127
+ 16244 1
= 16245 16238
imp 16246 89
all 16247
imp 16248 89
+ 16238 8
= 16250 133
spec 16247 8 3279
+ 16244 18
= 16253 6780
+ 8186 1
= 16253 16255
= 16253 1
+ 112 216
+ 5 16258
+ 1 16259
+ 1105 113
+ 8186 6582
= 1 16262
= 16262 1
+ 15989 6780
+ 15991 15911
= 16266 1
+ 1 16258
+ 5 16268
spec 32 16258 8669
+ 216 6780
+ 5 16271
+ 378 15911
+ 17 16273
= 16274 25
= 16273 1
+ 1 16238
+ 5 16244
= 16278 8
spec 8505 112 8506
refl 16277
law 16281
subst 16279 16238 16258 16280 16282
+ 378 8
+ 5 1658
= 16284 16285
+ 232 8
+ 5 2040
= 16287 16288
all 16289
spec 34 216 3279
spec 16290 1 16291
spec 16286 112 16292
subst 16276 16277 16268 16283 16293
refl 16272
law 16295
subst 16275 16271 16268 16294 16296
+ 15991 1
+ 17 1658
= 16298 16299
spec 8299 216 8300
spec 16300 6780 16301
subst 16267 16272 16269 16297 16302
subst 16267 16269 16260 16270 16303
+ 15989 113
+ 15991 6582
= 16306 16298
refl 16305
law 16308
subst 16307 113 6780 15550 16309
+ 1 6582
= 16262 16311
refl 16261
law 16313
subst 16312 1105 15989 16093 16314
subst 16264 16305 16265 16310 16315
subst 16264 16265 16260 16304 16316
subst 16263 16261 16260 16317 16314
+ 16258 13
+ 127 378
+ 16320 8352
= 16321 1
+ 1 15989
+ 112 16323
+ 5 15991
+ 127 16325
= 16326 1
+ 112 15989
+ 1 16328
+ 127 15991
+ 5 16330
= 16331 8
+ 127 25
= 16333 15897
spec 8811 5 8812
spec 16334 216 16335
refl 16329
law 16337
subst 16332 16328 16259 16336 16338
spec 8821 15989 8822
subst 16327 16329 16260 16339 16340
+ 216 13
+ 112 16342
+ 378 8352
+ 127 16344
= 16345 128
= 16344 1
+ 1 1105
+ 5 8186
= 16349 8
refl 16348
law 16351
subst 16350 1105 15989 16093 16352
spec 16286 5 16292
subst 16347 16348 16323 16353 16354
refl 16343
law 16356
subst 16346 16342 16323 16355 16357
+ 16320 1
+ 127 1658
= 16359 16360
+ 1105 1
= 16362 8808
all 16363
spec 23 112 3279
spec 16364 216 16365
spec 16361 13 16366
subst 16322 16343 16324 16358 16367
subst 16322 16324 16260 16341 16368
+ 16258 8
+ 16320 18
= 16371 16359
refl 16370
law 16373
subst 16372 8 13 8611 16374
+ 1 18
= 16253 16376
refl 16250
law 16378
subst 16377 16238 16258 16280 16379
subst 16257 16370 16319 16375 16380
subst 16257 16319 16260 16369 16381
subst 16257 16260 16261 16318 16382
subst 16256 113 17 15980 16383
subst 16254 1105 127 15970 16384
mp 16251 16252 16385
intro 16386
mp 16249 3279 16387
intro 16388
gen 16389
mp 116 3279 16390
intro 16391
dne 16392
mp 16243 3279 16393
intro 16394
gen 16395
mp 131 3279 16396
intro 16397
dne 16398
intro 16399
intro 16400
gen 16401
gen 16402
gen 16403
gen 16404
mp 145 16237 16405
intro 16406
= 8819 17
spec 12839 8 3279
+ 216 18
= 16410 1
= 16410 13
= 1 6445
subst 16413 6582 112 3279 6589
refl 112
law 16415
subst 10208 112 6582 16414 16416
+ 1 15911
+ 6445 5
= 1 16419
= 16419 1
+ 6777 5
= 16422 1
+ 5 8346
spec 32 127 8669
+ 17 1105
= 16426 25
spec 8576 1 8577
refl 8820
law 16429
subst 16427 128 8346 16428 16430
+ 6777 1
+ 17 6495
= 16432 16433
spec 8299 127 8300
spec 16434 1 16435
subst 16423 8820 16424 16431 16436
subst 16423 16424 16418 16425 16437
= 16419 13
spec 8576 5 8577
refl 9112
law 16441
subst 16439 6582 15911 16440 16442
subst 16421 15920 16418 16438 16443
subst 16420 9112 16418 16444 16442
+ 127 13
+ 216 8352
= 16447 1
+ 5 6445
= 16449 8
refl 16311
law 16451
subst 16450 6582 15911 16440 16452
all 16286
spec 34 127 3279
spec 16454 1 16455
spec 8810 5 16456
subst 16448 16311 16418 16453 16457
= 16410 6495
refl 8819
law 16460
subst 16459 8 13 8611 16461
subst 16411 16446 16418 16458 16462
subst 16411 16418 9112 16445 16463
subst 16412 6582 112 16417 16464
subst 16411 113 17 15980 16465
mp 16408 16409 16466
intro 16467
mp 12841 3279 16468
intro 16469
gen 16470
mp 116 3279 16471
intro 16472
dne 16473
mp 7850 3279 16474
intro 16475
gen 16476
mp 116 3279 16477
intro 16478
dne 16479
intro 16480
intro 16481
gen 16482
gen 16483
gen 16484
mp 126 16407 16485
intro 16486
= 10985 1
spec 106 0 3279
= 10987 1
subst 16490 5 1 3279 10991
mp 16488 16489 16491
intro 16492
intro 16493
gen 16494
gen 16495
mp 111 16487 16496
intro 16497
= 11012 193
spec 100 51 3279
= 1 6
subst 16501 193 754 11031 15709
subst 11016 754 193 16502 11014
mp 16499 16500 16503
intro 16504
gen 16505
mp 103 16498 16506
intro 16507
spec 95 1 3279
spec 3 1 3279
mp 3 16509 16510
intro 16511
gen 16512
mp 98 16508 16513
intro 16514
= 11017 1
spec 90 0 3279
mp 16516 16517 11021
intro 16518
gen 16519
mp 93 16515 16520
intro 16521
* 69 193
* 5 193
* 17 16524
= 16523 16525
imp 84 16526
all 16527
* 59 0
* 1 0
* 5 16530
= 16529 16531
ind 84
* 69 0
= 16534 1
* 5 0
* 17 0
= 16537 70
= 1 16536
mul0 1
law 16540
refl 16530
law 16542
subst 16539 16530 0 16541 16543
refl 16536
law 16545
subst 16538 0 16530 16544 16546
= 1 16537
mul0 5
law 16549
subst 16548 16536 0 16550 16546
subst 12547 16536 16531 16547 16551
mul0 59
law 16553
subst 16535 0 16531 16552 16554
mp 16532 16533 16555
* 998 6
= 16557 1
+ 82 69
* 998 5
+ 16560 998
= 16561 1
+ 83 69
+ 11707 998
= 16564 1
+ 59 5
* 17 16566
+ 69 17
* 112 16568
= 16569 942
* 17 6
= 1 16571
mulS 5 1
law 16573
refl 16524
law 16575
subst 16572 16524 16566 16574 16576
refl 16567
law 16578
subst 16570 16566 16524 16577 16579
= 1 16569
+ 69 1
* 112 16582
+ 11707 942
= 16583 16584
spec 9247 59 9248
spec 16585 5 16586
subst 16581 16567 16563 16587 16579
subst 16565 16567 16525 16580 16588
= 16561 10765
refl 16559
law 16591
subst 16590 82 83 3279 16592
subst 16562 16563 16525 16589 16593
mulS 69 1
law 16595
subst 16558 16559 16525 16594 16596
intro 16597
gen 16598
mp 16528 16556 16599
gen 16600
gen 16601
mp 87 16522 16602
intro 16603
+ 112 17
* 16605 5
= 16606 1
* 1 18
* 5 16605
= 16609 1
+ 3515 64
+ 1390 3489
= 16612 1
+ 70 64
+ 148 3489
+ 148 1
= 16615 16616
spec 66 1 3279
spec 65 5 16618
refl 16614
law 16620
subst 16617 64 59 16619 16621
+ 1 3489
= 16612 16623
spec 65 17 16618
refl 16611
law 16626
subst 16624 3515 70 16625 16627
subst 16613 16614 77 16622 16628
* 5 113
+ 1390 59
= 16630 16631
spec 73 17 8448
spec 16632 5 16633
subst 16610 16611 77 16629 16634
* 16605 1
* 1 16605
= 16636 16637
spec 66 18 3279
spec 16638 1 16639
subst 16607 16608 77 16635 16640
gen 16641
gen 16642
gen 16643
mp 81 16604 16644
intro 16645
* 17 15733
* 17 193
+ 69 16648
= 16647 16649
imp 72 16650
all 16651
* 5 11017
+ 59 16536
= 16653 16654
ind 72
* 17 10985
= 16657 1
= 69 1
+ 59 0
+ 69 0
= 16661 16582
refl 16660
law 16663
subst 16662 0 16536 16551 16664
= 1 16661
add0 59
law 16667
subst 16666 16660 59 16668 16664
subst 16659 16660 16654 16665 16669
= 16657 70
refl 16653
law 16672
subst 16671 11017 1 11021 16673
subst 16658 59 16654 16670 16674
mp 16655 16656 16675
* 112 15747
= 16677 1
* 17 9
s 18
* 112 16680
= 16681 1
+ 68 17
* 112 18
+ 16684 112
= 16685 1
+ 71 17
+ 998 148
+ 16688 112
= 16689 1
+ 70 17
+ 69 16691
+ 148 112
+ 998 16693
+ 998 1
= 16694 16695
* 112 6
= 1 16697
mulS 17 1
law 16699
refl 16648
law 16701
subst 16698 16648 16691 16700 16702
refl 16692
law 16704
subst 16696 16691 16648 16703 16705
+ 16688 1
+ 998 16616
= 16707 16708
+ 3437 5
+ 16710 1
+ 3437 8
= 16711 16712
all 16713
spec 23 69 3279
spec 16714 70 16715
spec 16709 17 16716
subst 16690 16692 16649 16706 16717
= 16685 6780
refl 16683
law 16720
subst 16719 68 71 3279 16721
subst 16686 16687 16649 16718 16722
mulS 17 8
law 16724
subst 16682 16683 16649 16723 16725
= 16677 942
addS 5 1
law 16728
refl 16647
law 16730
subst 16727 15733 9 16729 16731
subst 16678 16679 16649 16726 16732
intro 16733
gen 16734
mp 16652 16676 16735
gen 16736
gen 16737
mp 75 16646 16738
intro 16739
= 16524 13818
imp 65 16741
all 16742
= 16530 48
ind 65
= 16536 1
* 0 5
= 1 16747
spec 49 1 3279
refl 48
law 16750
subst 16748 48 0 16749 16751
subst 16746 0 48 16752 16541
mp 16744 16745 16753
= 16571 1
= 16568 1
+ 64 5
* 6 17
= 1 16758
spec 62 1 3279
spec 61 5 16760
refl 13818
law 16762
subst 16759 13818 16757 16761 16763
= 16568 42
refl 16566
law 16766
subst 16765 59 64 3279 16767
subst 16756 16757 13818 16764 16768
subst 16755 16566 13818 16769 16574
intro 16770
gen 16771
mp 16743 16754 16772
gen 16773
mp 67 16740 16774
intro 16775
* 6 193
+ 16524 193
= 16777 16778
imp 61 16779
all 16780
+ 16530 0
= 13958 16782
ind 61
= 13962 1
+ 16536 0
= 1 16786
add0 16530
law 16788
refl 16782
law 16790
subst 16787 16782 16530 16789 16791
subst 12547 16530 16782 16792 16544
subst 16785 0 16782 16793 13966
mp 16783 16784 16794
* 168 6
= 16796 1
+ 276 168
= 16798 1
+ 60 6
+ 69 5
+ 16801 168
= 16802 1
+ 60 5
s 16804
+ 16801 17
s 16806
= 16807 1
+ 16566 1
s 16809
+ 16568 5
s 16811
= 16812 1
+ 16566 193
+ 16568 6
= 16815 15735
refl 16814
law 16817
subst 16816 16566 16524 16577 16818
= 1 16815
addS 16566 1
law 16821
subst 16820 16814 16810 16822 16818
subst 16813 16814 16778 16819 16823
= 16807 193
+ 16801 1
+ 16582 5
= 16826 16827
+ 1088 1
+ 16695 5
= 16829 16830
all 16831
spec 29 59 3279
spec 16832 1 16833
spec 16828 5 16834
refl 16805
law 16836
subst 16825 16804 16809 16835 16837
subst 16808 16810 16778 16824 16838
addS 60 5
law 16840
subst 16803 16805 16778 16839 16841
= 16798 15739
subst 16843 58 60 3279 14086
subst 16799 16800 16778 16842 16844
mulS 6 1
law 16846
subst 16797 14084 16778 16845 16847
intro 16848
gen 16849
mp 16781 16795 16850
gen 16851
mp 63 16776 16852
intro 16853
* 51 193
= 16855 193
imp 56 16856
all 16857
* 51 0
= 16859 0
ind 56
mul0 51
law 16862
mp 16860 16861 16863
* 51 6
= 16865 1
+ 55 51
+ 240 51
= 16868 1
+ 55 0
s 16870
+ 240 0
s 16872
= 16873 1
s 55
= 241 193
refl 16875
law 16877
subst 16876 55 1 3279 16878
= 16873 193
add0 55
law 16881
refl 16871
law 16883
subst 16880 16870 55 16882 16884
subst 16874 16875 193 16879 16885
addS 55 0
law 16887
subst 16869 16871 193 16886 16888
mulS 51 1
law 16890
subst 16866 16867 193 16889 16891
intro 16892
gen 16893
mp 16858 16864 16894
mp 57 16854 16895
intro 16896
= 8394 1
+ 16530 1
+ 16536 5
= 16900 1
= 16900 13
refl 16899
law 16903
subst 16902 16530 0 16541 16904
subst 16901 2 1 16510 16905
mulS 1 0
law 16907
subst 16898 16899 1 16906 16908
gen 16909
mp 54 16897 16910
intro 16911
* 0 193
= 16913 0
imp 49 16914
all 16915
* 0 0
= 16917 0
ind 49
mul0 0
law 16920
mp 16918 16919 16921
* 0 6
= 16923 1
+ 48 0
+ 16747 0
= 16926 1
add0 48
law 16928
subst 16927 48 0 3279 16929
mulS 0 1
law 16931
subst 16924 16925 0 16930 16932
intro 16933
gen 16934
mp 16916 16922 16935
mp 50 16912 16936
intro 16937
= 113 25
imp 16939 13255
= 128 8
= 127 5
imp 16941 16942
all 16943
spec 40 17 3279
spec 16944 5 16945
spec 16940 1 16946
= 135 1
= 3424 1
spec 14 5 11013
subst 16949 13 8 16950 3279
subst 16948 42 8 16951 15830
mp 36 16947 16952
intro 16953
gen 16954
gen 16955
gen 16956
mp 47 16938 16957
intro 16958
+ 17 193
= 16960 15733
imp 16961 37
imp 38 16962
all 16963
= 10985 11017
imp 16965 104
ind 38
subst 16490 11017 1 11021 3279
subst 5862 10985 1 16968 15752
intro 16969
mp 16966 16967 16970
= 15790 9
inj 25 8
law 16973
+ 112 6
= 16975 1
subst 16976 15733 9 16729 3279
= 1 16975
addS 17 1
law 16979
refl 16960
law 16981
subst 16978 16960 15790 16980 16982
subst 15793 16960 9 16977 16983
mp 16972 16974 16984
mp 36 3279 16985
intro 16986
intro 16987
gen 16988
mp 16964 16971 16989
gen 16990
gen 16991
mp 41 16959 16992
intro 16993
+ 112 18
= 16995 1
+ 16605 5
= 16997 1
+ 8352 1
+ 17 112
+ 17000 1
= 17001 9094
spec 8299 17 8300
spec 17002 1 17003
= 16997 13
spec 6781 5 6782
refl 19
law 17007
subst 17005 18 8352 17006 17008
subst 16998 16999 31 17004 17009
= 1 16997
+ 16605 1
= 17012 9093
spec 9114 5 9115
spec 17013 1 17014
subst 17011 19 20 17015 17008
subst 16996 19 31 17010 17016
gen 17017
gen 17018
gen 17019
mp 35 16994 17020
intro 17021
+ 17 13
+ 135 17
= 1 17024
spec 9114 1 9115
spec 8298 5 17026
refl 26
law 17028
subst 17025 26 17023 17027 17029
= 16995 113
refl 20
law 17032
subst 17031 8 13 8611 17033
subst 16996 17023 26 17030 17034
subst 16998 20 26 17035 17015
gen 17036
gen 17037
gen 17038
mp 30 17022 17039
intro 17040
+ 18 193
+ 17 15733
= 17042 17043
imp 21 17044
all 17045
+ 8 0
+ 5 11017
= 17047 17048
ind 21
+ 18 0
= 17051 1
= 18 25
= 1 10985
refl 11017
law 17055
subst 17054 11017 1 11021 17056
refl 8
law 17058
subst 17053 1 11017 17057 17059
add0 8
law 17061
subst 17052 8 17048 17060 17062
mp 17049 17050 17063
+ 16605 6
= 17065 1
s 19
s 16997
= 17068 1
s 20
s 16995
= 17071 1
+ 17 9
+ 112 16680
= 17074 113
= 1 15747
subst 17076 15733 9 16729 15763
refl 17073
law 17078
subst 17075 9 15733 17077 17079
= 1 17074
addS 17 8
law 17082
subst 17081 17073 17070 17083 17079
subst 17072 17073 17043 17080 17084
= 17068 193
refl 17067
law 17087
subst 17086 19 20 3279 17088
subst 17069 17070 17043 17085 17089
addS 18 1
law 17091
subst 17066 17067 17043 17090 17092
intro 17093
gen 17094
mp 17046 17064 17095
gen 17096
gen 17097
mp 24 17041 17098
intro 17099
= 15733 10955
imp 14 17101
all 17102
= 11017 2
ind 14
+ 0 5
= 1 17106
refl 2
law 17108
subst 17107 2 1 16510 17109
subst 16488 1 2 17110 11021
mp 17104 17105 17111
= 16680 1
s 13
= 1 10958
spec 11 1 3279
spec 10 5 17116
subst 17115 10955 17114 17117 11033
= 16680 193
refl 9
law 17120
subst 17119 8 13 3279 17121
subst 17113 17114 10955 17118 17122
subst 15748 9 10955 17123 16729
intro 17124
gen 17125
mp 17103 17112 17126
gen 17127
mp 16 17100 17128
intro 17129
+ 6 193
s 15733
= 17131 17132
imp 10 17133
all 17134
+ 193 0
= 17136 11018
ind 10
+ 6 0
= 17139 1
subst 15684 1 11017 17057 15709
add0 193
law 17142
subst 17140 193 11018 17141 17143
mp 17137 17138 17144
+ 168 6
= 17146 1
s 7
s 10961
= 17149 1
s 9
s 16680
= 17152 193
refl 17151
law 17154
subst 17153 9 15733 17077 17155
= 17149 193
refl 17148
law 17158
subst 17157 7 9 3279 17159
subst 17150 17151 17132 17156 17160
addS 6 1
law 17162
subst 17147 17148 17132 17161 17163
intro 17164
gen 17165
mp 17135 17145 17166
gen 17167
mp 12 17130 17168
intro 17169
+ 0 193
= 17171 193
imp 3 17172
all 17173
+ 0 0
= 17175 0
ind 3
add0 0
law 17178
mp 17176 17177 17179
+ 0 6
= 17181 1
s 2
s 17106
= 17184 193
refl 17183
law 17186
subst 17185 2 1 3279 17187
addS 0 1
law 17189
subst 17182 17183 193 17188 17190
intro 17191
gen 17192
mp 17174 17180 17193
mp 4 17170 17194"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1)) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = (Nat.succ n0)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n1)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n0)) + n8) = (Nat.succ n2)) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((Nat.succ n2) + n8) = (Nat.succ n0)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = (Nat.succ n2)) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((((Nat.succ n2) + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n2) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n4 + (n1 * n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ n0))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n1))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ (Nat.succ n0)) + n8) = (Nat.succ n2))) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ n0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ n0)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n2))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)))))))) ∧ (n3 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = (Nat.succ n2))) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((((Nat.succ n2) + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n2))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n2))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n9))) + n7)))))))) ∧ (n4 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n2)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)))))))) ∧ (n5 = (n6 * n7)))))) → (n3 = (n4 + (n1 * n5))))))))))))) :=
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
