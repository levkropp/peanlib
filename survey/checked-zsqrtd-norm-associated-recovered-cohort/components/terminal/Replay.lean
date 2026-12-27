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
  peanis_table% "v n9
z
= 0 1
v n7
v n6
* 3 4
= 5 1
v n3
v n2
* 7 8
= 9 1
v n8
* 0 11
= 12 1
v n5
v n4
* 14 15
= 16 1
v n1
v n0
* 18 19
= 20 1
* 3 7
* 4 8
+ 22 23
* 0 14
* 11 15
+ 25 26
* 27 18
* 11 14
* 0 15
+ 29 30
* 31 19
+ 28 32
+ 24 33
* 34 34
* 4 7
* 3 8
+ 36 37
* 31 18
* 27 19
+ 39 40
+ 38 41
* 42 42
+ 35 43
* 3 18
* 4 19
+ 45 46
* 14 7
* 15 8
+ 48 49
+ 47 50
* 11 51
* 4 18
* 3 19
+ 53 54
* 15 7
* 14 8
+ 56 57
+ 55 58
* 0 59
+ 52 60
* 61 51
* 0 51
* 11 59
+ 63 64
* 65 59
+ 62 66
+ 44 67
* 4 3
+ 69 5
* 27 14
* 31 15
+ 71 72
+ 70 73
* 7 7
* 8 8
+ 75 76
* 11 18
* 0 19
+ 78 79
* 80 18
* 0 18
* 11 19
+ 82 83
* 84 19
+ 81 85
+ 77 86
* 74 87
* 3 3
* 4 4
+ 89 90
* 31 14
* 27 15
+ 92 93
+ 91 94
* 8 7
+ 96 9
* 84 18
* 80 19
+ 98 99
+ 97 100
* 95 101
+ 88 102
+ 68 103
* 42 34
* 34 42
+ 105 106
* 65 51
* 61 59
+ 108 109
+ 107 110
* 95 87
* 74 101
+ 112 113
+ 111 114
= 104 115
imp 21 116
imp 17 117
imp 13 118
imp 10 119
imp 6 120
imp 2 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128
all 129
all 130
all 131
v n11
= 133 1
v n10
* 133 135
= 136 1
* 0 0
* 11 11
+ 138 139
* 135 3
* 133 4
+ 141 142
* 143 3
* 133 3
* 135 4
+ 145 146
* 147 4
+ 144 148
+ 140 149
+ 150 15
* 11 0
+ 152 12
* 147 3
* 143 4
+ 154 155
+ 153 156
+ 157 14
= 151 158
* 0 7
* 11 8
+ 160 161
* 147 18
* 143 19
+ 163 164
+ 162 165
+ 166 1
* 11 7
* 0 8
+ 168 169
* 143 18
* 147 19
+ 171 172
+ 170 173
s 1
+ 174 175
= 167 176
+ 84 24
+ 178 1
+ 80 38
+ 180 1
= 179 181
+ 14 1
+ 15 175
= 183 184
imp 182 185
imp 177 186
imp 21 187
imp 10 188
imp 159 189
imp 17 190
imp 6 191
imp 13 192
imp 137 193
imp 134 194
all 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204
all 205
all 206
* 14 14
* 15 15
+ 208 209
* 38 7
* 24 8
+ 211 212
+ 210 213
+ 214 19
* 15 14
+ 216 16
* 24 7
* 38 8
+ 218 219
+ 217 220
+ 221 18
= 215 222
+ 18 1
+ 19 175
= 224 225
+ 212 211
+ 210 227
+ 228 1
+ 219 218
+ 217 230
+ 231 175
= 229 232
+ 57 56
* 7 14
* 8 15
+ 235 236
+ 234 237
+ 238 1
+ 49 48
* 8 14
* 7 15
+ 241 242
+ 240 243
+ 244 1
= 239 245
bot
imp 246 247
imp 233 248
imp 249 247
imp 226 250
imp 223 251
imp 21 252
imp 10 253
imp 17 254
imp 6 255
all 256
all 257
all 258
all 259
all 260
all 261
all 262
all 263
imp 264 247
imp 207 265
imp 266 247
v n15
= 268 1
v n13
v n12
* 270 271
= 272 1
v n14
* 268 274
= 275 1
* 274 3
* 268 4
+ 277 278
* 279 3
* 268 3
* 274 4
+ 281 282
* 283 4
+ 280 284
+ 140 285
+ 286 15
* 283 3
* 279 4
+ 288 289
+ 153 290
+ 291 14
= 287 292
* 283 18
* 279 19
+ 294 295
+ 162 296
+ 297 1
* 279 18
* 283 19
+ 299 300
+ 170 301
+ 302 175
= 298 303
* 270 0
* 271 11
+ 305 306
* 268 133
* 274 135
+ 308 309
* 310 3
* 274 133
* 268 135
+ 312 313
* 314 4
+ 311 315
+ 307 316
* 317 317
* 271 0
* 270 11
+ 319 320
* 314 3
* 310 4
+ 322 323
+ 321 324
* 325 325
+ 318 326
* 270 3
* 271 4
+ 328 329
* 133 0
* 135 11
+ 331 332
+ 330 333
* 274 334
* 271 3
* 270 4
+ 336 337
* 135 0
* 133 11
+ 339 340
+ 338 341
* 268 342
+ 335 343
* 344 334
* 268 334
* 274 342
+ 346 347
* 348 342
+ 345 349
+ 327 350
* 271 270
+ 352 272
* 310 133
* 314 135
+ 354 355
+ 353 356
+ 351 357
* 325 317
* 317 325
+ 359 360
* 348 334
* 344 342
+ 362 363
+ 361 364
* 270 270
* 271 271
+ 366 367
* 314 133
* 310 135
+ 369 370
+ 368 371
+ 365 372
= 358 373
imp 182 374
imp 304 375
imp 21 376
imp 10 377
imp 293 378
imp 17 379
imp 6 380
imp 13 381
imp 276 382
imp 137 383
imp 273 384
imp 269 385
all 386
all 387
all 388
all 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
imp 267 402
imp 132 403"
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
v n5
+ 79 17
v n4
v n3
+ 81 82
= 80 83
+ 82 1
= 85 18
+ 79 1
+ 81 5
= 87 88
imp 86 89
imp 84 90
all 91
all 92
all 93
all 94
all 95
all 96
v n9
= 98 0
v n7
v n6
* 100 101
= 102 0
* 82 17
= 104 0
v n8
* 98 106
= 107 0
* 79 81
= 109 0
= 50 0
* 100 82
* 101 17
+ 112 113
* 98 79
* 106 81
+ 115 116
* 117 5
* 106 79
* 98 81
+ 119 120
* 121 1
+ 118 122
+ 114 123
* 124 124
* 101 82
* 100 17
+ 126 127
* 121 5
* 117 1
+ 129 130
+ 128 131
* 132 132
+ 125 133
* 100 5
* 101 1
+ 135 136
* 79 82
* 81 17
+ 138 139
+ 137 140
* 106 141
* 101 5
* 100 1
+ 143 144
* 81 82
* 79 17
+ 146 147
+ 145 148
* 98 149
+ 142 150
* 151 141
* 98 141
* 106 149
+ 153 154
* 155 149
+ 152 156
+ 134 157
* 101 100
+ 159 102
* 117 79
* 121 81
+ 161 162
+ 160 163
* 82 82
* 17 17
+ 165 166
* 106 5
* 98 1
+ 168 169
* 170 5
* 98 5
* 106 1
+ 172 173
* 174 1
+ 171 175
+ 167 176
* 164 177
* 100 100
* 101 101
+ 179 180
* 121 79
* 117 81
+ 182 183
+ 181 184
* 17 82
+ 186 104
* 174 5
* 170 1
+ 188 189
+ 187 190
* 185 191
+ 178 192
+ 158 193
* 132 124
* 124 132
+ 195 196
* 155 141
* 151 149
+ 198 199
+ 197 200
* 185 177
* 164 191
+ 202 203
+ 201 204
= 194 205
imp 111 206
imp 110 207
imp 108 208
imp 105 209
imp 103 210
imp 99 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
all 219
all 220
all 221
imp 222 222
* 79 5
* 81 1
+ 224 225
* 82 1
+ 60 227
+ 226 228
* 81 5
* 79 1
+ 230 231
* 82 5
+ 233 61
+ 232 234
= 229 235
imp 84 236
all 237
all 238
all 239
all 240
all 241
all 242
* 1 82
* 5 17
+ 244 245
+ 234 246
* 5 82
* 1 17
+ 248 249
+ 228 250
= 247 251
all 252
all 253
all 254
all 255
v n11
= 257 0
v n10
* 257 259
= 260 0
* 98 98
* 106 106
+ 262 263
* 259 100
* 257 101
+ 265 266
* 267 100
* 257 100
* 259 101
+ 269 270
* 271 101
+ 268 272
+ 264 273
+ 274 81
* 106 98
+ 276 107
* 271 100
* 267 101
+ 278 279
+ 277 280
+ 281 79
= 275 282
* 98 82
* 106 17
+ 284 285
* 271 5
* 267 1
+ 287 288
+ 286 289
+ 290 0
* 106 82
* 98 17
+ 292 293
* 267 5
* 271 1
+ 295 296
+ 294 297
+ 298 45
= 291 299
+ 174 114
+ 301 0
+ 170 128
+ 303 0
= 302 304
+ 79 0
+ 81 45
= 306 307
imp 305 308
imp 300 309
imp 111 310
imp 105 311
imp 283 312
imp 110 313
imp 103 314
imp 108 315
imp 261 316
imp 258 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
* 79 79
* 81 81
+ 331 332
* 128 82
* 114 17
+ 334 335
+ 333 336
+ 337 1
* 81 79
+ 339 109
* 114 82
* 128 17
+ 341 342
+ 340 343
+ 344 5
= 338 345
+ 5 0
+ 1 45
= 347 348
+ 335 334
+ 333 350
+ 351 0
+ 342 341
+ 340 353
+ 354 45
= 352 355
+ 147 146
* 82 79
* 17 81
+ 358 359
+ 357 360
+ 361 0
+ 139 138
* 17 79
* 82 81
+ 364 365
+ 363 366
+ 367 0
= 362 368
bot
imp 369 370
imp 356 371
imp 372 370
imp 349 373
imp 346 374
imp 111 375
imp 105 376
imp 110 377
imp 103 378
all 379
all 380
all 381
all 382
all 383
all 384
all 385
all 386
imp 387 370
imp 330 388
imp 389 370
imp 390 330
v n15
= 392 0
v n13
v n12
* 394 395
= 396 0
v n14
* 392 398
= 399 0
* 398 100
* 392 101
+ 401 402
* 403 100
* 392 100
* 398 101
+ 405 406
* 407 101
+ 404 408
+ 264 409
+ 410 81
* 407 100
* 403 101
+ 412 413
+ 277 414
+ 415 79
= 411 416
* 407 5
* 403 1
+ 418 419
+ 286 420
+ 421 0
* 403 5
* 407 1
+ 423 424
+ 294 425
+ 426 45
= 422 427
* 394 98
* 395 106
+ 429 430
* 392 257
* 398 259
+ 432 433
* 434 100
* 398 257
* 392 259
+ 436 437
* 438 101
+ 435 439
+ 431 440
* 441 441
* 395 98
* 394 106
+ 443 444
* 438 100
* 434 101
+ 446 447
+ 445 448
* 449 449
+ 442 450
* 394 100
* 395 101
+ 452 453
* 257 98
* 259 106
+ 455 456
+ 454 457
* 398 458
* 395 100
* 394 101
+ 460 461
* 259 98
* 257 106
+ 463 464
+ 462 465
* 392 466
+ 459 467
* 468 458
* 392 458
* 398 466
+ 470 471
* 472 466
+ 469 473
+ 451 474
* 395 394
+ 476 396
* 434 257
* 438 259
+ 478 479
+ 477 480
+ 475 481
* 449 441
* 441 449
+ 483 484
* 472 458
* 468 466
+ 486 487
+ 485 488
* 394 394
* 395 395
+ 490 491
* 438 257
* 434 259
+ 493 494
+ 492 495
+ 489 496
= 482 497
imp 305 498
imp 428 499
imp 111 500
imp 105 501
imp 417 502
imp 110 503
imp 103 504
imp 108 505
imp 400 506
imp 261 507
imp 397 508
imp 393 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
all 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
imp 390 526
imp 222 527
hyp
mp 222 529 529
mp 390 530 529
intro 531
intro 532
intro 533
* 496 410
* 481 415
+ 535 536
+ 537 481
* 481 410
* 496 415
+ 539 540
+ 541 496
= 538 542
+ 475 541
+ 489 537
= 544 545
+ 433 429
v n16
* 548 395
+ 549 432
* 550 106
* 392 395
* 548 257
+ 552 553
* 554 100
+ 551 555
+ 547 556
* 557 557
* 394 259
* 398 98
+ 559 560
* 554 106
* 550 100
+ 562 563
+ 561 564
* 565 565
+ 558 566
* 398 106
+ 568 452
* 395 259
+ 570 455
+ 569 571
* 392 572
+ 444 401
+ 260 443
+ 574 575
* 548 576
+ 573 577
* 578 572
* 548 572
* 392 576
+ 580 581
* 582 576
+ 579 583
+ 567 584
* 394 398
* 398 394
+ 586 587
* 550 395
* 554 257
+ 589 590
+ 588 591
* 259 259
+ 593 262
* 392 106
* 548 100
+ 595 596
* 597 106
* 548 106
+ 599 405
* 600 100
+ 598 601
+ 594 602
* 592 603
* 398 398
+ 605 490
* 554 395
* 550 257
+ 607 608
+ 606 609
* 98 259
+ 611 463
* 600 106
* 597 100
+ 613 614
+ 612 615
* 610 616
+ 604 617
+ 585 618
* 565 557
* 557 565
+ 620 621
* 582 572
* 578 576
+ 623 624
+ 622 625
* 610 603
* 592 616
+ 627 628
+ 626 629
= 619 630
+ 629 1
+ 618 610
= 632 633
+ 585 1
+ 626 610
= 635 636
imp 634 637
imp 631 638
v n17
* 640 394
+ 641 549
* 642 98
* 548 394
* 640 395
+ 644 645
* 646 106
+ 643 647
+ 434 648
* 649 649
* 646 98
* 642 106
+ 651 652
+ 438 653
* 654 654
+ 650 655
* 392 98
+ 657 568
* 394 257
+ 659 570
+ 658 660
* 548 661
+ 560 595
* 395 257
+ 664 559
+ 663 665
* 640 666
+ 662 667
* 668 661
* 640 661
* 548 666
+ 670 671
* 672 666
+ 669 673
+ 656 674
* 398 392
+ 676 399
* 642 394
* 646 395
+ 678 679
+ 677 680
* 257 257
+ 682 593
* 548 98
* 640 106
+ 684 685
* 686 98
* 640 98
+ 688 599
* 689 106
+ 687 690
+ 683 691
* 681 692
* 392 392
+ 694 605
* 646 394
* 642 395
+ 696 697
+ 695 698
* 259 257
+ 700 260
* 689 98
* 686 106
+ 702 703
+ 701 704
* 699 705
+ 693 706
+ 675 707
* 654 649
* 649 654
+ 709 710
* 672 661
* 668 666
+ 712 713
+ 711 714
* 699 692
* 681 705
+ 716 717
+ 715 718
= 708 719
+ 718 1
+ 707 5
= 721 722
+ 675 1
+ 715 5
= 724 725
imp 723 726
imp 720 727
all 728
v n18
* 730 398
+ 731 641
* 732 259
* 640 398
* 730 394
+ 734 735
* 736 98
+ 733 737
+ 550 738
* 739 739
* 736 259
* 732 98
+ 741 742
+ 554 743
* 744 744
+ 740 745
* 548 259
+ 747 657
* 398 395
+ 749 659
+ 748 750
* 640 751
+ 437 684
+ 396 436
+ 753 754
* 730 755
+ 752 756
* 757 751
* 730 751
* 640 755
+ 759 760
* 761 755
+ 758 762
+ 746 763
+ 764 17
* 744 739
* 739 744
+ 766 767
* 761 751
* 757 755
+ 769 770
+ 768 771
* 548 548
+ 773 694
* 736 398
* 732 394
+ 775 776
+ 774 777
+ 491 682
* 640 259
* 730 98
+ 780 781
* 782 259
* 730 259
+ 784 688
* 785 98
+ 783 786
+ 779 787
* 778 788
* 392 548
* 548 392
+ 790 791
* 732 398
* 736 394
+ 793 794
+ 792 795
* 257 395
+ 797 664
* 785 259
* 782 98
+ 799 800
+ 798 801
* 796 802
+ 789 803
+ 772 804
= 765 805
+ 804 1
= 807 18
+ 764 1
+ 772 5
= 809 810
imp 808 811
imp 806 812
all 813
all 814
v n19
* 816 392
+ 817 731
* 818 257
* 730 392
* 816 398
+ 820 821
* 822 259
+ 819 823
+ 642 824
* 825 825
* 822 257
* 818 259
+ 827 828
+ 646 829
* 830 830
+ 826 831
* 640 257
+ 833 747
* 392 394
+ 835 749
+ 834 836
* 730 837
+ 553 780
+ 587 552
+ 839 840
* 816 841
+ 838 842
* 843 837
* 816 837
* 730 841
+ 845 846
* 847 841
+ 844 848
+ 832 849
+ 850 17
* 830 825
* 825 830
+ 852 853
* 847 837
* 843 841
+ 855 856
+ 854 857
+ 858 82
= 851 859
+ 850 1
+ 858 5
= 861 862
imp 86 863
imp 860 864
all 865
all 866
all 867
v n20
* 869 548
+ 870 817
* 871 395
* 816 548
* 869 392
+ 873 874
* 875 257
+ 872 876
+ 732 877
* 878 878
* 875 395
* 871 257
+ 880 881
+ 736 882
* 883 883
+ 879 884
* 730 395
+ 886 833
* 548 398
+ 888 835
+ 887 889
* 816 890
* 730 257
+ 645 892
+ 399 644
+ 893 894
* 869 895
+ 891 896
* 897 890
* 869 890
* 816 895
+ 899 900
* 901 895
+ 898 902
+ 885 903
+ 904 17
= 905 83
+ 904 1
= 907 88
imp 86 908
imp 906 909
all 910
all 911
all 912
all 913
spec 96 475 529
spec 914 489 915
spec 868 537 916
spec 815 541 917
spec 729 496 918
spec 639 481 919
= 548 0
= 587 0
= 463 0
= 791 0
= 664 0
= 173 0
* 554 1
+ 551 927
+ 547 928
* 929 929
* 550 1
+ 562 931
+ 561 932
* 933 933
+ 930 934
* 394 1
+ 568 936
+ 937 571
* 392 938
* 398 1
+ 444 940
+ 941 575
* 548 942
+ 939 943
* 944 938
* 548 938
* 392 942
+ 946 947
* 948 942
+ 945 949
+ 935 950
* 548 1
+ 595 952
* 953 106
* 392 1
+ 599 955
* 956 1
+ 954 957
+ 594 958
* 592 959
* 956 106
* 953 1
+ 961 962
+ 612 963
* 610 964
+ 960 965
+ 951 966
* 933 929
* 929 933
+ 968 969
* 948 938
* 944 942
+ 971 972
+ 970 973
* 610 959
* 592 964
+ 975 976
+ 974 977
= 967 978
imp 926 979
imp 925 980
imp 924 981
imp 923 982
imp 922 983
imp 921 984
= 640 0
* 640 548
= 987 0
* 642 5
* 646 1
+ 989 990
+ 434 991
* 992 992
* 646 5
* 642 1
+ 994 995
+ 438 996
* 997 997
+ 993 998
* 392 5
+ 1000 940
+ 1001 660
* 548 1002
* 398 5
+ 1004 955
+ 1005 665
* 640 1006
+ 1003 1007
* 1008 1002
* 640 1002
* 548 1006
+ 1010 1011
* 1012 1006
+ 1009 1013
+ 999 1014
* 548 5
* 640 1
+ 1016 1017
* 1018 5
* 640 5
+ 1020 952
* 1021 1
+ 1019 1022
+ 683 1023
* 681 1024
* 1021 5
* 1018 1
+ 1026 1027
+ 701 1028
* 699 1029
+ 1025 1030
+ 1015 1031
* 997 992
* 992 997
+ 1033 1034
* 1012 1002
* 1008 1006
+ 1036 1037
+ 1035 1038
* 699 1024
* 681 1029
+ 1040 1041
+ 1039 1042
= 1032 1043
imp 111 1044
imp 397 1045
imp 988 1046
imp 261 1047
imp 400 1048
imp 986 1049
all 1050
= 730 0
* 395 17
= 1053 0
* 730 640
= 1055 0
* 392 17
+ 549 1057
* 732 5
* 736 1
+ 1059 1060
+ 1058 1061
* 1062 1062
* 548 17
+ 552 1064
* 736 5
* 732 1
+ 1066 1067
+ 1065 1068
* 1069 1069
+ 1063 1070
+ 1016 955
* 394 17
+ 749 1073
+ 1072 1074
* 640 1075
+ 1000 952
* 398 17
+ 396 1078
+ 1077 1079
* 730 1080
+ 1076 1081
* 1082 1075
* 730 1075
* 640 1080
+ 1084 1085
* 1086 1080
+ 1083 1087
+ 1071 1088
+ 491 166
* 730 1
+ 1020 1091
* 1092 5
* 730 5
+ 1094 1017
* 1095 1
+ 1093 1096
+ 1090 1097
* 796 1098
* 17 395
+ 1100 1053
* 1095 5
* 1092 1
+ 1102 1103
+ 1101 1104
* 778 1105
+ 1099 1106
+ 1089 1107
* 1069 1062
* 1062 1069
+ 1109 1110
* 1086 1075
* 1082 1080
+ 1112 1113
+ 1111 1114
* 778 1098
* 796 1105
+ 1116 1117
+ 1115 1118
= 1108 1119
imp 111 1120
imp 922 1121
imp 1056 1122
imp 1054 1123
imp 924 1124
imp 1052 1125
all 1126
all 1127
= 816 0
* 816 730
= 1130 0
* 640 82
+ 1132 1064
* 818 5
* 822 1
+ 1134 1135
+ 1133 1136
* 1137 1137
* 548 82
* 640 17
+ 1139 1140
* 822 5
* 818 1
+ 1142 1143
+ 1141 1144
* 1145 1145
+ 1138 1146
* 392 82
+ 1148 1078
+ 1021 1149
* 730 1150
* 398 82
+ 1152 1057
+ 1018 1153
* 816 1154
+ 1151 1155
* 1156 1150
* 816 1150
* 730 1154
+ 1158 1159
* 1160 1154
+ 1157 1161
+ 1147 1162
* 548 640
+ 1164 987
* 818 392
* 822 398
+ 1166 1167
+ 1165 1168
* 816 1
+ 1094 1170
* 1171 5
* 816 5
+ 1173 1091
* 1174 1
+ 1172 1175
+ 167 1176
* 1169 1177
* 640 640
+ 1179 773
* 822 392
* 818 398
+ 1181 1182
+ 1180 1183
* 1174 5
* 1171 1
+ 1185 1186
+ 187 1187
* 1184 1188
+ 1178 1189
+ 1163 1190
* 1145 1137
* 1137 1145
+ 1192 1193
* 1160 1150
* 1156 1154
+ 1195 1196
+ 1194 1197
* 1184 1177
* 1169 1188
+ 1199 1200
+ 1198 1201
= 1191 1202
imp 111 1203
imp 400 1204
imp 1131 1205
imp 105 1206
imp 988 1207
imp 1129 1208
all 1209
all 1210
all 1211
= 869 0
* 869 816
= 1214 0
* 548 81
= 1216 0
* 730 82
+ 1218 1140
* 816 81
+ 870 1220
* 1221 5
* 869 81
+ 873 1223
* 1224 1
+ 1222 1225
+ 1219 1226
* 1227 1227
* 730 17
+ 1132 1229
* 1224 5
* 1221 1
+ 1231 1232
+ 1230 1233
* 1234 1234
+ 1228 1235
+ 1139 139
+ 1095 1237
* 816 1238
+ 146 1064
+ 1092 1240
* 869 1241
+ 1239 1242
* 1243 1238
* 869 1238
* 816 1241
+ 1245 1246
* 1247 1241
+ 1244 1248
+ 1236 1249
* 640 730
+ 1251 1055
* 1221 548
* 1224 81
+ 1253 1254
+ 1252 1255
* 869 1
+ 1173 1257
* 1258 5
* 869 5
+ 1260 1170
* 1261 1
+ 1259 1262
+ 167 1263
* 1256 1264
* 730 730
+ 1266 1179
* 1224 548
* 1221 81
+ 1268 1269
+ 1267 1270
* 1261 5
* 1258 1
+ 1272 1273
+ 187 1274
* 1271 1275
+ 1265 1276
+ 1250 1277
* 1234 1227
* 1227 1234
+ 1279 1280
* 1247 1238
* 1243 1241
+ 1282 1283
+ 1281 1284
* 1271 1264
* 1256 1275
+ 1286 1287
+ 1285 1288
= 1278 1289
imp 111 1290
imp 1217 1291
imp 1215 1292
imp 105 1293
imp 1056 1294
imp 1213 1295
all 1296
all 1297
all 1298
all 1299
v n21
= 1301 0
* 1301 869
= 1303 0
* 816 82
+ 1305 1229
* 1301 79
+ 1307 1223
* 1308 5
* 869 79
* 1301 81
+ 1310 1311
* 1312 1
+ 1309 1313
+ 1306 1314
* 1315 1315
* 816 17
+ 1218 1317
* 1312 5
* 1308 1
+ 1319 1320
+ 1318 1321
* 1322 1322
+ 1316 1323
+ 1174 140
* 869 1325
+ 1171 148
* 1301 1327
+ 1326 1328
* 1329 1325
* 1301 1325
* 869 1327
+ 1331 1332
* 1333 1327
+ 1330 1334
+ 1324 1335
* 730 816
+ 1337 1130
* 1308 79
* 1312 81
+ 1339 1340
+ 1338 1341
* 1301 1
+ 1260 1343
* 1344 5
* 1301 5
+ 1346 1257
* 1347 1
+ 1345 1348
+ 167 1349
* 1342 1350
* 816 816
+ 1352 1266
* 1312 79
* 1308 81
+ 1354 1355
+ 1353 1356
* 1347 5
* 1344 1
+ 1358 1359
+ 187 1360
* 1357 1361
+ 1351 1362
+ 1336 1363
* 1322 1315
* 1315 1322
+ 1365 1366
* 1333 1325
* 1329 1327
+ 1368 1369
+ 1367 1370
* 1357 1350
* 1342 1361
+ 1372 1373
+ 1371 1374
= 1364 1375
imp 111 1376
imp 110 1377
imp 1304 1378
imp 105 1379
imp 1131 1380
imp 1302 1381
all 1382
all 1383
all 1384
all 1385
all 1386
v n22
= 1388 0
* 869 101
= 1390 0
* 1388 1301
= 1392 0
* 869 82
+ 1394 113
* 1388 79
+ 1396 1311
* 1397 5
* 1388 81
+ 1307 1399
* 1400 1
+ 1398 1401
+ 1395 1402
* 1403 1403
* 869 17
+ 126 1405
* 1400 5
* 1397 1
+ 1407 1408
+ 1406 1409
* 1410 1410
+ 1404 1411
+ 1260 136
+ 1413 140
* 1301 1414
+ 143 1257
+ 1416 148
* 1388 1417
+ 1415 1418
* 1419 1414
* 1388 1414
* 1301 1417
+ 1421 1422
* 1423 1417
+ 1420 1424
+ 1412 1425
* 101 869
+ 1427 1390
* 1397 79
* 1400 81
+ 1429 1430
+ 1428 1431
* 1388 1
+ 1346 1433
* 1434 5
* 1388 5
+ 1436 1343
* 1437 1
+ 1435 1438
+ 167 1439
* 1432 1440
* 869 869
+ 1442 180
* 1400 79
* 1397 81
+ 1444 1445
+ 1443 1446
* 1437 5
* 1434 1
+ 1448 1449
+ 187 1450
* 1447 1451
+ 1441 1452
+ 1426 1453
* 1410 1403
* 1403 1410
+ 1455 1456
* 1423 1414
* 1419 1417
+ 1458 1459
+ 1457 1460
* 1447 1440
* 1432 1451
+ 1462 1463
+ 1461 1464
= 1454 1465
imp 111 1466
imp 110 1467
imp 1393 1468
imp 105 1469
imp 1391 1470
imp 1389 1471
all 1472
all 1473
all 1474
all 1475
all 1476
all 1477
v n23
= 1479 0
* 1479 1388
= 1481 0
* 1479 79
+ 1483 1399
* 1484 5
* 1479 81
+ 1396 1486
* 1487 1
+ 1485 1488
+ 114 1489
* 1490 1490
* 1487 5
* 1484 1
+ 1492 1493
+ 128 1494
* 1495 1495
+ 1491 1496
* 1388 141
* 1479 149
+ 1498 1499
* 1500 141
* 1479 141
* 1388 149
+ 1502 1503
* 1504 149
+ 1501 1505
+ 1497 1506
* 1484 79
* 1487 81
+ 1508 1509
+ 160 1510
* 1479 1
+ 1436 1512
* 1513 5
* 1479 5
+ 1515 1433
* 1516 1
+ 1514 1517
+ 167 1518
* 1511 1519
* 1487 79
* 1484 81
+ 1521 1522
+ 181 1523
* 1516 5
* 1513 1
+ 1525 1526
+ 187 1527
* 1524 1528
+ 1520 1529
+ 1507 1530
* 1495 1490
* 1490 1495
+ 1532 1533
* 1504 141
* 1500 149
+ 1535 1536
+ 1534 1537
* 1524 1519
* 1511 1528
+ 1539 1540
+ 1538 1541
= 1531 1542
imp 111 1543
imp 110 1544
imp 1482 1545
imp 105 1546
imp 103 1547
imp 1480 1548
all 1549
all 1550
all 1551
all 1552
all 1553
all 1554
all 1555
v n24
= 1557 0
* 1557 106
= 1559 0
* 1557 79
+ 1561 116
* 1562 5
* 1557 81
+ 119 1564
* 1565 1
+ 1563 1566
+ 114 1567
* 1568 1568
* 1565 5
* 1562 1
+ 1570 1571
+ 128 1572
* 1573 1573
+ 1569 1574
* 1557 149
+ 142 1576
* 1577 141
* 1557 141
+ 1579 154
* 1580 149
+ 1578 1581
+ 1575 1582
* 1562 79
* 1565 81
+ 1584 1585
+ 160 1586
* 1557 1
+ 168 1588
* 1589 5
* 1557 5
+ 1591 173
* 1592 1
+ 1590 1593
+ 167 1594
* 1587 1595
* 1565 79
* 1562 81
+ 1597 1598
+ 181 1599
* 1592 5
* 1589 1
+ 1601 1602
+ 187 1603
* 1600 1604
+ 1596 1605
+ 1583 1606
* 1573 1568
* 1568 1573
+ 1608 1609
* 1580 141
* 1577 149
+ 1611 1612
+ 1610 1613
* 1600 1595
* 1587 1604
+ 1615 1616
+ 1614 1617
= 1607 1618
imp 111 1619
imp 110 1620
imp 1560 1621
imp 105 1622
imp 103 1623
imp 1558 1624
all 1625
all 1626
all 1627
all 1628
all 1629
all 1630
all 1631
all 1632
spec 221 392 530
spec 1633 398 1634
spec 1556 394 1635
spec 1478 395 1636
spec 1387 257 1637
spec 1300 259 1638
spec 1212 98 1639
spec 1128 106 1640
spec 1051 100 1641
spec 985 101 1642
mp 393 1643 529
mp 397 1644 529
mp 108 1645 529
mp 400 1646 529
mp 261 1647 529
mp 103 1648 529
mp 546 920 1649
* 496 79
* 481 81
+ 1651 1652
+ 1653 481
* 481 79
* 496 81
+ 1655 1656
+ 1657 496
= 1654 1658
+ 537 1657
+ 541 1653
= 1660 1661
* 592 101
* 610 79
+ 1663 1664
+ 629 1665
* 610 101
* 592 79
+ 1667 1668
+ 618 1669
= 1666 1670
+ 1669 1
+ 1665 610
= 1672 1673
imp 1674 634
imp 1671 1675
* 681 100
* 699 101
+ 1677 1678
+ 718 1679
* 699 100
* 681 101
+ 1681 1682
+ 707 1683
= 1680 1684
+ 1683 1
+ 1679 5
= 1686 1687
imp 1688 723
imp 1685 1689
all 1690
+ 804 17
* 796 788
* 778 802
+ 1693 1694
* 778 106
* 796 100
+ 1696 1697
+ 1695 1698
= 1692 1699
+ 1698 1
= 1701 18
+ 1695 5
= 807 1703
imp 1702 1704
imp 1700 1705
all 1706
all 1707
* 816 259
+ 892 1709
* 1710 257
* 816 257
+ 1712 784
* 1713 259
+ 1711 1714
+ 492 1715
* 1184 1716
* 1713 257
* 1710 259
+ 1718 1719
+ 477 1720
* 1169 1721
+ 1717 1722
+ 1723 17
* 1169 1716
* 1184 1721
+ 1725 1726
+ 1727 82
= 1724 1728
+ 1723 1
+ 1727 5
= 1730 1731
imp 86 1732
imp 1729 1733
all 1734
all 1735
all 1736
* 875 548
* 871 392
+ 1738 1739
+ 1267 1740
* 816 395
* 869 257
+ 1742 1743
* 1744 395
* 869 395
+ 1746 1712
* 1747 257
+ 1745 1748
+ 606 1749
* 1741 1750
* 871 548
* 875 392
+ 1752 1753
+ 1252 1754
* 1747 395
* 1744 257
+ 1756 1757
+ 588 1758
* 1755 1759
+ 1751 1760
+ 1761 17
= 1762 83
+ 1761 1
= 1764 88
imp 86 1765
imp 1763 1766
all 1767
all 1768
all 1769
all 1770
spec 96 537 529
spec 1771 541 1772
spec 1737 1653 1773
spec 1708 1657 1774
spec 1691 496 1775
spec 1676 481 1776
+ 537 541
+ 541 537
= 1778 1779
+ 629 618
+ 618 629
= 1781 1782
= 632 1670
imp 1784 1784
imp 1783 1785
+ 718 707
+ 707 718
= 1787 1788
imp 723 723
imp 1789 1790
all 1791
+ 1695 804
= 1692 1793
imp 808 1704
imp 1794 1795
all 1796
all 1797
spec 1737 537 1773
spec 1798 541 1799
spec 1792 1653 1800
spec 1786 1657 1801
+ 496 481
+ 481 496
= 1803 1804
+ 610 592
+ 592 610
= 1806 1807
* 592 1
+ 627 1809
* 610 1
+ 604 1811
+ 1810 1812
+ 1812 1810
= 1813 1814
imp 1808 1815
+ 699 681
+ 681 699
= 1817 1818
* 699 5
* 681 1
+ 1820 1821
* 681 5
* 699 1
+ 1823 1824
+ 1822 1825
+ 1825 1822
= 1826 1827
imp 1819 1828
all 1829
+ 778 17
+ 796 778
= 1831 1832
* 778 5
* 796 1
+ 1834 1835
* 778 1
+ 60 1837
+ 1836 1838
* 796 5
+ 1840 1837
+ 1834 61
+ 1841 1842
= 1839 1843
imp 1833 1844
all 1845
all 1846
+ 1184 17
+ 1169 82
= 1848 1849
* 1184 5
* 1169 1
+ 1851 1852
+ 1853 228
* 1169 5
* 1184 1
+ 1855 1856
+ 1857 234
= 1854 1858
imp 1850 1859
all 1860
all 1861
all 1862
+ 1741 17
= 1864 83
* 1741 5
+ 1866 225
+ 1867 228
* 1741 1
+ 230 1869
+ 1870 234
= 1868 1871
imp 1865 1872
all 1873
all 1874
all 1875
all 1876
spec 242 496 529
spec 1877 481 1878
spec 1863 496 1879
spec 1847 481 1880
spec 1830 410 1881
spec 1816 415 1882
+ 610 1
+ 1 610
= 1884 1885
spec 15 496 529
spec 1886 481 1887
mp 1805 1883 1888
mp 1780 1802 1889
* 410 496
* 415 481
+ 1891 1892
+ 1893 1657
* 415 496
* 410 481
+ 1895 1896
+ 1897 1653
= 1894 1898
+ 537 1897
+ 541 1893
= 1900 1901
* 616 610
* 603 592
+ 1903 1904
+ 629 1905
* 603 610
* 616 592
+ 1907 1908
+ 618 1909
= 1906 1910
+ 1909 1
+ 1905 1669
= 1912 1913
imp 1914 1784
imp 1911 1915
* 705 699
* 692 681
+ 1917 1918
+ 718 1919
* 692 699
* 705 681
+ 1921 1922
+ 707 1923
= 1920 1924
+ 1923 1
+ 1919 5
= 1926 1927
imp 1928 723
imp 1925 1929
all 1930
* 788 778
* 802 796
+ 1932 1933
+ 1695 1934
= 1692 1935
+ 1934 1
= 1937 18
imp 1938 1704
imp 1936 1939
all 1940
all 1941
spec 1737 1893 1773
spec 1942 1897 1943
spec 1931 1653 1944
spec 1916 1657 1945
* 1 610
+ 1947 1904
+ 1810 1948
* 1 592
+ 1907 1950
+ 1812 1951
= 1949 1952
* 1 699
* 5 681
+ 1954 1955
+ 1822 1956
* 5 699
* 1 681
+ 1958 1959
+ 1825 1960
= 1957 1961
all 1962
* 1 778
+ 1964 245
+ 1842 1965
* 5 778
+ 1967 249
+ 1838 1968
= 1966 1969
all 1970
all 1971
spec 255 496 529
spec 1972 481 1973
spec 1963 410 1974
spec 1953 415 1975
mp 1902 1946 1976
* 79 496
* 81 481
+ 1978 1979
+ 1980 1657
* 81 496
* 79 481
+ 1982 1983
+ 1984 1653
= 1981 1985
+ 1893 1984
+ 1897 1980
= 1987 1988
* 79 610
* 101 592
+ 1990 1991
+ 1909 1992
* 101 610
* 79 592
+ 1994 1995
+ 1905 1996
= 1993 1997
+ 1996 1
+ 1992 1669
= 1999 2000
imp 2001 1914
imp 1998 2002
* 101 699
* 100 681
+ 2004 2005
+ 1923 2006
* 100 699
* 101 681
+ 2008 2009
+ 1919 2010
= 2007 2011
+ 2010 1
+ 2006 5
= 2013 2014
imp 2015 1928
imp 2012 2016
all 2017
+ 1934 17
* 802 778
* 788 796
+ 2020 2021
* 106 778
* 100 796
+ 2023 2024
+ 2022 2025
= 2019 2026
+ 2025 1
= 2028 18
+ 2022 5
= 1937 2030
imp 2029 2031
imp 2027 2032
all 2033
all 2034
* 1716 1184
* 1721 1169
+ 2036 2037
+ 2038 17
* 1721 1184
* 1716 1169
+ 2040 2041
+ 2042 82
= 2039 2043
+ 2038 1
+ 2042 5
= 2045 2046
imp 86 2047
imp 2044 2048
all 2049
all 2050
all 2051
* 1750 1741
* 1759 1755
+ 2053 2054
+ 2055 17
= 2056 83
+ 2055 1
= 2058 88
imp 86 2059
imp 2057 2060
all 2061
all 2062
all 2063
all 2064
spec 96 1893 529
spec 2065 1897 2066
spec 2052 1980 2067
spec 2035 1984 2068
spec 2018 1653 2069
spec 2003 1657 2070
+ 603 79
+ 616 101
= 2072 2073
* 616 1
+ 1907 2075
+ 1990 136
+ 2076 2077
* 603 1
+ 1903 2079
+ 1994 231
+ 2080 2081
= 2078 2082
imp 2074 2083
+ 692 101
+ 705 100
= 2085 2086
* 692 5
* 705 1
+ 2088 2089
+ 2090 145
* 705 5
* 692 1
+ 2092 2093
+ 2094 137
= 2091 2095
imp 2087 2096
all 2097
+ 788 17
+ 802 106
= 2099 2100
* 788 5
* 802 1
+ 2102 2103
+ 60 173
+ 2104 2105
* 802 5
* 788 1
+ 2107 2108
+ 168 61
+ 2109 2110
= 2106 2111
imp 2101 2112
all 2113
all 2114
+ 1716 17
+ 1721 82
= 2116 2117
* 1716 5
* 1721 1
+ 2119 2120
+ 2121 228
* 1721 5
* 1716 1
+ 2123 2124
+ 2125 234
= 2122 2126
imp 2118 2127
all 2128
all 2129
all 2130
+ 1750 17
= 2132 83
* 1750 5
+ 2134 225
+ 2135 228
* 1750 1
+ 230 2137
+ 2138 234
= 2136 2139
imp 2133 2140
all 2141
all 2142
all 2143
all 2144
spec 242 410 529
spec 2145 415 2146
spec 2131 79 2147
spec 2115 81 2148
spec 2098 496 2149
spec 2084 481 2150
mp 417 2151 529
mp 1989 2071 2152
* 1 101
+ 2154 1664
+ 2081 2155
* 1 79
+ 1667 2157
+ 2077 2158
= 2156 2159
* 1 100
* 5 101
+ 2161 2162
+ 137 2163
* 5 100
+ 2165 2154
+ 145 2166
= 2164 2167
all 2168
* 1 106
+ 2170 245
+ 2110 2171
* 5 106
+ 2173 249
+ 2105 2174
= 2172 2175
all 2176
all 2177
spec 255 79 529
spec 2178 81 2179
spec 2169 496 2180
spec 2160 481 2181
mp 1986 2153 2182
mp 1899 1977 2183
mp 1662 1890 2184
mp 1662 1777 2185
* 496 45
* 481 0
+ 2187 2188
+ 2189 481
* 481 45
* 496 0
+ 2191 2192
+ 2193 496
= 2190 2194
+ 1653 2193
+ 1657 2189
= 2196 2197
* 592 45
* 610 0
+ 2199 2200
+ 1669 2201
* 610 45
* 592 0
+ 2203 2204
+ 1665 2205
= 2202 2206
+ 2205 1
+ 2201 610
= 2208 2209
imp 2210 1674
imp 2207 2211
* 681 45
* 699 0
+ 2213 2214
+ 1683 2215
* 699 45
* 681 0
+ 2217 2218
+ 1679 2219
= 2216 2220
+ 2219 1
+ 2215 5
= 2222 2223
imp 2224 1688
imp 2221 2225
all 2226
+ 1698 17
* 796 106
* 778 100
+ 2229 2230
* 778 45
* 796 0
+ 2232 2233
+ 2231 2234
= 2228 2235
+ 2234 1
= 2237 18
+ 2231 5
= 1701 2239
imp 2238 2240
imp 2236 2241
all 2242
all 2243
* 1184 98
* 1169 106
+ 2245 2246
+ 2247 17
* 1169 98
* 1184 106
+ 2249 2250
+ 2251 82
= 2248 2252
+ 2247 1
+ 2251 5
= 2254 2255
imp 86 2256
imp 2253 2257
all 2258
all 2259
all 2260
* 1741 259
* 1755 98
+ 2262 2263
+ 2264 17
= 2265 83
+ 2264 1
= 2267 88
imp 86 2268
imp 2266 2269
all 2270
all 2271
all 2272
all 2273
spec 96 1653 529
spec 2274 1657 2275
spec 2261 2189 2276
spec 2244 2193 2277
spec 2227 496 2278
spec 2212 481 2279
+ 1653 1657
+ 1657 1653
= 2281 2282
+ 1669 1665
+ 1665 1669
= 2284 2285
= 1672 2206
imp 2287 2287
imp 2286 2288
+ 1683 1679
+ 1679 1683
= 2290 2291
imp 1688 1688
imp 2292 2293
all 2294
+ 2231 1698
= 2228 2296
imp 1702 2240
imp 2297 2298
all 2299
all 2300
spec 2261 1653 2276
spec 2301 1657 2302
spec 2295 2189 2303
spec 2289 2193 2304
+ 1667 1809
+ 1663 1811
+ 2306 2307
+ 2307 2306
= 2308 2309
imp 1808 2310
spec 1830 79 1881
spec 2311 81 2312
mp 1805 2313 1888
mp 2283 2305 2314
+ 1980 2193
+ 1984 2189
= 2316 2317
+ 1653 1984
+ 1657 1980
= 2319 2320
+ 1669 1992
+ 1665 1996
= 2322 2323
+ 1992 2205
= 1999 2325
imp 2326 2287
imp 2324 2327
+ 1683 2006
+ 1679 2010
= 2329 2330
imp 2015 1688
imp 2331 2332
all 2333
+ 2231 2025
= 2228 2335
imp 2029 2240
imp 2336 2337
all 2338
all 2339
spec 2261 1980 2276
spec 2340 1984 2341
spec 2334 2189 2342
spec 2328 2193 2343
+ 1947 1991
+ 2306 2345
+ 1994 1950
+ 2307 2347
= 2346 2348
spec 1963 79 1974
spec 2349 81 2350
mp 2321 2344 2351
* 45 496
* 0 481
+ 2353 2354
+ 2355 2193
* 0 496
* 45 481
+ 2357 2358
+ 2359 2189
= 2356 2360
+ 1980 2359
+ 1984 2355
= 2362 2363
* 0 610
* 45 592
+ 2365 2366
+ 1996 2367
* 45 610
* 0 592
+ 2369 2370
+ 1992 2371
= 2368 2372
+ 2371 1
+ 2367 2205
= 2374 2375
imp 2376 2326
imp 2373 2377
* 0 699
* 45 681
+ 2379 2380
+ 2010 2381
* 45 699
* 0 681
+ 2383 2384
+ 2006 2385
= 2382 2386
+ 2385 1
+ 2381 5
= 2388 2389
imp 2390 2015
imp 2387 2391
all 2392
+ 2025 17
* 100 778
* 106 796
+ 2395 2396
* 45 778
* 0 796
+ 2398 2399
+ 2397 2400
= 2394 2401
+ 2400 1
= 2403 18
+ 2397 5
= 2028 2405
imp 2404 2406
imp 2402 2407
all 2408
all 2409
* 98 1184
* 106 1169
+ 2411 2412
+ 2413 17
* 106 1184
* 98 1169
+ 2415 2416
+ 2417 82
= 2414 2418
+ 2413 1
+ 2417 5
= 2420 2421
imp 86 2422
imp 2419 2423
all 2424
all 2425
all 2426
* 259 1741
* 98 1755
+ 2428 2429
+ 2430 17
= 2431 83
+ 2430 1
= 2433 88
imp 86 2434
imp 2432 2435
all 2436
all 2437
all 2438
all 2439
spec 96 1980 529
spec 2440 1984 2441
spec 2427 2355 2442
spec 2410 2359 2443
spec 2393 2189 2444
spec 2378 2193 2445
+ 101 0
+ 79 45
= 2447 2448
* 45 1
+ 2365 2450
+ 2081 2451
+ 2369 42
+ 2077 2453
= 2452 2454
imp 2449 2455
+ 100 0
+ 101 45
= 2457 2458
* 0 5
+ 2460 2450
+ 137 2461
* 45 5
+ 2463 42
+ 145 2464
= 2462 2465
imp 2459 2466
all 2467
+ 106 17
+ 100 45
= 2469 2470
+ 168 144
+ 60 2450
+ 2472 2473
+ 135 173
+ 2463 61
+ 2475 2476
= 2474 2477
imp 2471 2478
all 2479
all 2480
+ 98 17
+ 106 82
= 2482 2483
+ 174 228
+ 170 234
= 2485 2486
imp 2484 2487
all 2488
all 2489
all 2490
+ 259 17
= 2492 83
* 259 5
+ 2494 225
+ 2495 228
* 259 1
+ 230 2497
+ 2498 234
= 2496 2499
imp 2493 2500
all 2501
all 2502
all 2503
all 2504
spec 242 79 529
spec 2505 81 2506
spec 2491 45 2507
spec 2481 0 2508
spec 2468 496 2509
spec 2456 481 2510
* 106 100
= 2512 0
* 101 79
= 2514 0
= 146 0
= 61 0
* 259 81
+ 2518 284
* 600 17
* 597 1
+ 2520 2521
+ 2519 2522
+ 2523 0
* 259 82
+ 120 2525
* 597 17
* 600 1
+ 2527 2528
+ 2526 2529
+ 2530 45
= 2524 2531
* 259 17
+ 2533 169
+ 116 112
+ 2534 2535
+ 2536 0
+ 293 2497
* 100 81
+ 2539 292
+ 2538 2540
+ 2541 0
= 2537 2542
imp 2543 2449
imp 2532 2544
imp 2517 2545
imp 2516 2546
imp 2074 2547
imp 2515 2548
imp 2513 2549
imp 923 2550
imp 924 2551
imp 921 2552
* 257 79
+ 2554 2518
* 689 5
* 686 1
+ 2556 2557
+ 2555 2558
+ 2559 0
* 259 79
* 257 81
+ 2561 2562
* 686 5
* 689 1
+ 2564 2565
+ 2563 2566
+ 2567 45
= 2560 2568
* 257 5
+ 2570 2497
+ 2571 117
+ 2572 0
* 257 1
+ 2494 2574
+ 2575 121
+ 2576 0
= 2573 2577
imp 2578 2459
imp 2569 2579
imp 111 2580
imp 110 2581
imp 2087 2582
imp 103 2583
imp 108 2584
imp 261 2585
imp 988 2586
imp 986 2587
all 2588
+ 788 100
= 2590 2100
= 113 0
* 257 17
+ 453 2593
* 785 5
* 782 1
+ 2595 2596
+ 2594 2597
+ 2598 0
+ 266 1053
* 782 5
* 785 1
+ 2601 2602
+ 2600 2603
+ 2604 45
= 2599 2605
* 395 5
+ 2607 2574
+ 270 293
+ 2608 2609
+ 2610 0
* 395 1
+ 2570 2612
* 98 101
+ 2614 2533
+ 2613 2615
+ 2616 0
= 2611 2617
+ 106 0
= 2619 2470
imp 2618 2620
imp 2606 2621
imp 111 2622
imp 2592 2623
imp 2591 2624
imp 2513 2625
imp 923 2626
imp 925 2627
imp 1056 2628
imp 1052 2629
all 2630
all 2631
+ 1716 106
+ 1721 98
= 2633 2634
* 394 82
+ 2636 1053
* 1713 5
* 1710 1
+ 2638 2639
+ 2637 2640
+ 2641 0
* 395 82
+ 2643 1073
* 1710 5
* 1713 1
+ 2645 2646
+ 2644 2647
+ 2648 45
= 2642 2649
* 394 5
+ 2651 2612
* 257 82
+ 2653 2533
+ 2652 2654
+ 2655 0
+ 2607 936
+ 2525 2593
+ 2657 2658
+ 2659 0
= 2656 2660
+ 98 0
+ 106 45
= 2662 2663
imp 2661 2664
imp 2650 2665
imp 111 2666
imp 105 2667
imp 2635 2668
imp 108 2669
imp 261 2670
imp 397 2671
imp 1131 2672
imp 1129 2673
all 2674
all 2675
all 2676
= 2518 0
+ 1750 81
+ 1759 259
= 2679 2680
+ 1152 1073
* 1747 5
* 1744 1
+ 2683 2684
+ 2682 2685
+ 2686 0
+ 2636 1078
* 1744 5
* 1747 1
+ 2689 2690
+ 2688 2691
+ 2692 45
= 2687 2693
+ 1004 936
+ 2643 2593
+ 2695 2696
+ 2697 0
+ 2651 940
+ 2653 1053
+ 2699 2700
+ 2701 0
= 2698 2702
+ 259 0
= 2704 307
imp 2703 2705
imp 2694 2706
imp 111 2707
imp 105 2708
imp 2681 2709
imp 2678 2710
imp 925 2711
imp 922 2712
imp 1215 2713
imp 1213 2714
all 2715
all 2716
all 2717
all 2718
* 869 394
* 1301 395
+ 2720 2721
* 2722 394
* 1301 394
+ 2724 1746
* 2725 395
+ 2723 2726
+ 695 2727
+ 2728 81
* 2725 394
* 2722 395
+ 2730 2731
+ 677 2732
+ 2733 79
= 2729 2734
* 2725 5
* 2722 1
+ 2736 2737
+ 1149 2738
+ 2739 0
* 2722 5
* 2725 1
+ 2741 2742
+ 1153 2743
+ 2744 45
= 2740 2745
+ 1001 2637
+ 2747 0
+ 1005 2644
+ 2749 0
= 2748 2750
imp 2751 308
imp 2746 2752
imp 111 2753
imp 105 2754
imp 2735 2755
imp 110 2756
imp 397 2757
imp 400 2758
imp 1304 2759
imp 1302 2760
all 2761
all 2762
all 2763
all 2764
all 2765
= 406 0
* 1301 398
* 1388 101
+ 2768 2769
* 2770 398
* 1388 398
* 1301 101
+ 2772 2773
* 2774 101
+ 2771 2775
+ 774 2776
+ 2777 81
* 2774 398
* 2770 101
+ 2779 2780
+ 792 2781
+ 2782 79
= 2778 2783
+ 1139 1057
* 2774 5
* 2770 1
+ 2786 2787
+ 2785 2788
+ 2789 0
+ 1148 1064
* 2770 5
* 2774 1
+ 2792 2793
+ 2791 2794
+ 2795 45
= 2790 2796
+ 1152 113
+ 1072 2798
+ 2799 0
+ 126 1078
+ 1077 2801
+ 2802 0
= 2800 2803
imp 2804 308
imp 2797 2805
imp 111 2806
imp 105 2807
imp 2784 2808
imp 110 2809
imp 2767 2810
imp 924 2811
imp 1393 2812
imp 1389 2813
all 2814
all 2815
all 2816
all 2817
all 2818
all 2819
* 1388 100
* 1479 101
+ 2821 2822
* 2823 100
* 1479 100
+ 2825 2769
* 2826 101
+ 2824 2827
+ 1180 2828
+ 2829 81
* 2826 100
* 2823 101
+ 2831 2832
+ 1165 2833
+ 2834 79
= 2830 2835
* 2826 5
* 2823 1
+ 2837 2838
+ 1133 2839
+ 2840 0
* 2823 5
* 2826 1
+ 2842 2843
+ 1141 2844
+ 2845 45
= 2841 2846
+ 1021 114
+ 2848 0
+ 1018 128
+ 2850 0
= 2849 2851
imp 2852 308
imp 2847 2853
imp 111 2854
imp 105 2855
imp 2836 2856
imp 110 2857
imp 103 2858
imp 988 2859
imp 1482 2860
imp 1480 2861
all 2862
all 2863
all 2864
all 2865
all 2866
all 2867
all 2868
* 1557 1479
= 2870 0
* 730 106
= 2872 0
+ 1266 263
* 1557 101
+ 2825 2875
* 2876 100
* 1557 100
+ 2878 2822
* 2879 101
+ 2877 2880
+ 2874 2881
+ 2882 81
* 106 730
+ 2884 2872
* 2879 100
* 2876 101
+ 2886 2887
+ 2885 2888
+ 2889 79
= 2883 2890
+ 1218 285
* 2879 5
* 2876 1
+ 2893 2894
+ 2892 2895
+ 2896 0
+ 292 1229
* 2876 5
* 2879 1
+ 2899 2900
+ 2898 2901
+ 2902 45
= 2897 2903
+ 1094 173
+ 2905 114
+ 2906 0
+ 168 1091
+ 2908 128
+ 2909 0
= 2907 2910
imp 2911 308
imp 2904 2912
imp 111 2913
imp 105 2914
imp 2891 2915
imp 110 2916
imp 103 2917
imp 2873 2918
imp 2871 2919
imp 1558 2920
all 2921
all 2922
all 2923
all 2924
all 2925
all 2926
all 2927
all 2928
v n25
= 2930 0
* 2930 1557
= 2932 0
* 2930 101
+ 2878 2934
* 2935 100
* 2930 100
+ 2937 2875
* 2938 101
+ 2936 2939
+ 264 2940
+ 2941 81
* 2938 100
* 2935 101
+ 2943 2944
+ 277 2945
+ 2946 79
= 2942 2947
* 2938 5
* 2935 1
+ 2949 2950
+ 286 2951
+ 2952 0
* 2935 5
* 2938 1
+ 2954 2955
+ 294 2956
+ 2957 45
= 2953 2958
imp 2959 309
imp 111 2960
imp 105 2961
imp 2948 2962
imp 110 2963
imp 103 2964
imp 108 2965
imp 2933 2966
imp 2931 2967
all 2968
all 2969
all 2970
all 2971
all 2972
all 2973
all 2974
all 2975
all 2976
v n26
= 2978 0
* 2978 259
= 2980 0
* 2978 101
+ 265 2982
* 2983 100
* 2978 100
+ 2985 270
* 2986 101
+ 2984 2987
+ 264 2988
+ 2989 81
* 2986 100
* 2983 101
+ 2991 2992
+ 277 2993
+ 2994 79
= 2990 2995
* 2986 5
* 2983 1
+ 2997 2998
+ 286 2999
+ 3000 0
* 2983 5
* 2986 1
+ 3002 3003
+ 294 3004
+ 3005 45
= 3001 3006
imp 3007 309
imp 111 3008
imp 105 3009
imp 2996 3010
imp 110 3011
imp 103 3012
imp 108 3013
imp 2981 3014
imp 2979 3015
all 3016
all 3017
all 3018
all 3019
all 3020
all 3021
all 3022
all 3023
all 3024
all 3025
mp 390 529 529
spec 329 392 3027
spec 3026 398 3028
spec 2977 98 3029
spec 2929 106 3030
spec 2869 100 3031
spec 2820 101 3032
spec 2766 79 3033
spec 2719 81 3034
spec 2677 82 3035
spec 2632 17 3036
spec 2589 5 3037
spec 2553 1 3038
mp 393 3039 529
mp 400 3040 529
mp 108 3041 529
mp 103 3042 529
mp 110 3043 529
mp 417 3044 529
mp 105 3045 529
mp 111 3046 529
mp 428 3047 529
mp 305 3048 529
mp 308 2511 3049
mp 2364 2446 3050
+ 46 2200
+ 2453 3052
* 1 0
+ 2203 3054
+ 2451 3055
= 3053 3056
* 5 0
+ 46 3058
+ 2464 3059
* 5 45
+ 3061 3054
+ 2461 3062
= 3060 3063
all 3064
+ 46 245
+ 2476 3066
+ 3061 249
+ 2473 3068
= 3067 3069
all 3070
all 3071
spec 255 45 529
spec 3072 0 3073
spec 3065 496 3074
spec 3057 481 3075
mp 2361 3051 3076
mp 2318 2352 3077
mp 2198 2315 3078
mp 2198 2280 3079
+ 2205 592
= 3081 1
* 259 398
* 259 3083
* 259 392
* 259 3085
* 257 398
* 259 3087
* 257 392
* 259 3089
* 257 3087
* 257 3089
+ 476 490
+ 476 3093
+ 491 3094
+ 3092 3095
+ 3091 3096
+ 3090 3097
+ 3090 3098
+ 3088 3099
+ 3088 3100
+ 3086 3101
+ 3084 3102
= 1 2209
= 2209 1
+ 476 476
+ 3092 3106
+ 3088 3107
+ 3088 3108
+ 3086 3109
+ 491 490
+ 3091 3111
+ 3090 3112
+ 3090 3113
+ 3084 3114
+ 3110 3115
* 257 548
* 257 3117
* 395 392
* 257 3119
* 395 548
* 395 3121
+ 586 586
+ 3122 3123
+ 3120 3124
+ 3120 3125
+ 3118 3126
* 257 3121
* 395 3119
+ 490 605
+ 3129 3130
+ 3128 3131
+ 3128 3132
+ 3092 3133
+ 3127 3134
= 3135 1
+ 3084 3101
+ 3086 3137
+ 3092 1
+ 3118 3139
+ 3118 1
+ 3092 3141
= 3140 3142
* 395 640
* 395 3144
+ 3145 8
+ 3145 1
+ 5 3147
= 3146 3148
all 3149
spec 34 3086 529
spec 3150 3084 3151
spec 3143 3101 3152
+ 3109 3115
+ 3086 3154
+ 3126 3134
+ 3118 3156
= 3157 3141
= 3156 1
+ 3084 3100
+ 3088 3160
+ 3120 3139
+ 3120 1
+ 3092 3163
= 3162 3164
* 394 548
* 395 3166
+ 3167 8
+ 3167 1
+ 5 3169
= 3168 3170
all 3171
spec 34 3088 529
spec 3172 3084 3173
spec 3165 3100 3174
+ 3108 3115
+ 3088 3176
+ 3125 3134
+ 3120 3178
= 3179 3163
= 3178 1
+ 3084 3099
+ 3088 3182
spec 3165 3099 3174
+ 3107 3115
+ 3088 3185
+ 3124 3134
+ 3120 3187
= 3188 3163
= 3187 1
+ 3091 3095
+ 3090 3191
+ 3090 3192
+ 3084 3193
+ 3092 3194
+ 586 605
+ 586 3196
+ 490 3197
+ 3129 3198
+ 3128 3199
+ 3128 3200
+ 3092 3201
+ 3122 3202
= 3203 1
+ 3092 3193
+ 3084 3205
+ 3122 3201
+ 3092 3207
= 3208 3139
= 3207 1
+ 3092 3192
+ 3090 3211
+ 3122 3200
+ 3128 3213
+ 3128 1
= 3214 3215
= 3213 1
+ 3092 3191
+ 3090 3218
+ 3122 3199
+ 3128 3220
= 3221 3215
+ 3129 1
+ 3122 3223
+ 3122 1
+ 3129 3225
= 3224 3226
* 394 640
* 394 3228
+ 3229 8
+ 3229 1
+ 5 3231
= 3230 3232
all 3233
spec 34 3092 529
spec 3234 3091 3235
spec 3227 3095 3236
refl 3219
law 3238
subst 3222 3218 3097 3237 3239
+ 3122 3215
+ 3128 3225
= 3241 3242
spec 3234 3090 3235
spec 3243 3191 3244
subst 3217 3219 3098 3240 3245
refl 3212
law 3247
subst 3216 3211 3098 3246 3248
spec 3243 3192 3244
subst 3210 3212 3099 3249 3250
refl 3206
law 3252
subst 3209 3205 3099 3251 3253
+ 3122 3139
+ 3092 3225
= 3255 3256
spec 3234 3084 3235
spec 3257 3193 3258
subst 3204 3206 3182 3254 3259
+ 3106 3115
+ 3092 3261
+ 3123 3134
+ 3122 3263
= 3264 3225
= 3263 1
+ 491 3093
+ 3091 3267
+ 3090 3268
+ 3090 3269
+ 3084 3270
+ 476 3271
+ 490 3196
+ 3129 3273
+ 3128 3274
+ 3128 3275
+ 3092 3276
+ 586 3277
= 3278 1
+ 476 3270
+ 3084 3280
+ 586 3276
+ 3092 3282
= 3283 3139
= 3282 1
+ 476 3269
+ 3090 3286
+ 586 3275
+ 3128 3288
= 3289 3215
= 3288 1
+ 476 3268
+ 3090 3292
+ 586 3274
+ 3128 3294
= 3295 3215
= 3294 1
+ 476 3267
+ 3091 3298
+ 586 3273
+ 3129 3300
= 3301 3223
+ 490 1
+ 586 3303
+ 586 1
+ 490 3305
= 3304 3306
+ 676 8
+ 676 1
+ 5 3309
= 3308 3310
all 3311
spec 34 476 529
spec 3312 491 3313
spec 3307 3093 3314
refl 3299
law 3316
subst 3302 3298 3095 3315 3317
+ 586 3223
+ 3129 3305
= 3319 3320
spec 3312 3091 3313
spec 3321 3267 3322
subst 3297 3299 3191 3318 3323
refl 3293
law 3325
subst 3296 3292 3191 3324 3326
+ 586 3215
+ 3128 3305
= 3328 3329
spec 3312 3090 3313
spec 3330 3268 3331
subst 3291 3293 3192 3327 3332
refl 3287
law 3334
subst 3290 3286 3192 3333 3335
spec 3330 3269 3331
subst 3285 3287 3193 3336 3337
refl 3281
law 3339
subst 3284 3280 3193 3338 3340
+ 586 3139
+ 3092 3305
= 3342 3343
spec 3312 3084 3313
spec 3344 3270 3345
subst 3279 3281 3194 3341 3346
+ 476 3115
+ 476 3348
+ 586 3134
+ 586 3350
= 3351 3305
= 3350 1
+ 476 3114
+ 3084 3354
+ 586 3133
+ 3092 3356
= 3357 3139
= 3356 1
+ 476 3113
+ 3090 3360
+ 586 3132
+ 3128 3362
= 3363 3215
= 3362 1
+ 476 3112
+ 3090 3366
+ 586 3131
+ 3128 3368
= 3369 3215
= 3368 1
+ 476 3111
+ 3091 3372
+ 586 3130
+ 3129 3374
= 3375 3223
spec 3307 490 3314
refl 3373
law 3378
subst 3376 3372 3267 3377 3379
spec 3321 3111 3322
subst 3371 3373 3268 3380 3381
refl 3367
law 3383
subst 3370 3366 3268 3382 3384
spec 3330 3112 3331
subst 3365 3367 3269 3385 3386
refl 3361
law 3388
subst 3364 3360 3269 3387 3389
spec 3330 3113 3331
subst 3359 3361 3270 3390 3391
refl 3355
law 3393
subst 3358 3354 3270 3392 3394
spec 3344 3114 3345
subst 3353 3355 3271 3395 3396
refl 3349
law 3398
subst 3352 3348 3271 3397 3399
+ 3123 1
+ 586 3305
= 3401 3402
+ 676 5
+ 3404 1
= 3405 3308
all 3406
spec 23 476 529
spec 3407 476 3408
spec 3403 3115 3409
subst 3266 3349 3272 3400 3410
subst 3266 3272 3194 3347 3411
refl 3262
law 3413
subst 3265 3261 3194 3412 3414
+ 3124 1
+ 3122 3401
= 3416 3417
+ 3229 5
+ 3419 1
= 3420 3230
all 3421
spec 23 3092 529
spec 3422 3106 3423
spec 3418 3115 3424
subst 3190 3262 3195 3415 3425
subst 3190 3195 3182 3260 3426
refl 3186
law 3428
subst 3189 3185 3182 3427 3429
+ 3125 1
+ 3120 3416
= 3431 3432
+ 3167 5
+ 3434 1
= 3435 3168
all 3436
spec 23 3088 529
spec 3437 3107 3438
spec 3433 3115 3439
subst 3181 3186 3183 3430 3440
subst 3181 3183 3160 3184 3441
refl 3177
law 3443
subst 3180 3176 3160 3442 3444
+ 3126 1
+ 3120 3431
= 3446 3447
spec 3437 3108 3438
spec 3448 3115 3449
subst 3159 3177 3161 3445 3450
subst 3159 3161 3137 3175 3451
refl 3155
law 3453
subst 3158 3154 3137 3452 3454
+ 3127 1
+ 3118 3446
= 3456 3457
+ 3145 5
+ 3459 1
= 3460 3146
all 3461
spec 23 3086 529
spec 3462 3109 3463
spec 3458 3115 3464
subst 3136 3155 3138 3455 3465
subst 3136 3138 3103 3153 3466
+ 3110 496
+ 3127 610
= 3469 3456
= 610 1
+ 3090 3091
+ 3090 3472
+ 3084 3473
+ 3111 3474
+ 3128 3129
+ 3128 3476
+ 3092 3477
+ 3130 3478
= 3479 1
+ 3091 490
+ 3090 3481
+ 3090 3482
+ 3084 3483
+ 491 3484
+ 3129 605
+ 3128 3486
+ 3128 3487
+ 3092 3488
+ 490 3489
= 3490 1
+ 491 3483
+ 3084 3492
+ 490 3488
+ 3092 3494
= 3495 3139
= 3494 1
+ 491 3482
+ 3090 3498
+ 490 3487
+ 3128 3500
= 3501 3215
= 3500 1
+ 491 3481
+ 3090 3504
+ 490 3486
+ 3128 3506
= 3507 3215
+ 490 3223
+ 3129 3303
= 3509 3510
+ 605 8
+ 605 1
+ 5 3513
= 3512 3514
all 3515
spec 34 491 529
spec 3516 3091 3517
spec 3511 490 3518
refl 3505
law 3520
subst 3508 3504 3112 3519 3521
+ 490 3215
+ 3128 3303
= 3523 3524
spec 3516 3090 3517
spec 3525 3481 3526
subst 3503 3505 3113 3522 3527
refl 3499
law 3529
subst 3502 3498 3113 3528 3530
spec 3525 3482 3526
subst 3497 3499 3114 3531 3532
refl 3493
law 3534
subst 3496 3492 3114 3533 3535
+ 490 3139
+ 3092 3303
= 3537 3538
spec 3516 3084 3517
spec 3539 3483 3540
subst 3491 3493 3115 3536 3541
+ 490 3474
+ 491 3543
+ 605 3478
+ 490 3545
= 3546 3303
= 3545 1
+ 490 3473
+ 3084 3549
+ 605 3477
+ 3092 3551
= 3552 3139
= 3551 1
+ 490 3472
+ 3090 3555
+ 605 3476
+ 3128 3557
= 3558 3215
= 3557 1
+ 490 3091
+ 3090 3561
+ 605 3129
+ 3128 3563
= 3564 3215
+ 1 605
= 3513 3566
spec 15 490 529
spec 3567 3091 3568
refl 3562
law 3570
subst 3565 3561 3481 3569 3571
+ 605 3215
+ 3128 3513
= 3573 3574
+ 694 8
+ 694 1
+ 5 3577
= 3576 3578
all 3579
spec 34 490 529
spec 3580 3090 3581
spec 3575 3091 3582
subst 3560 3562 3482 3572 3583
refl 3556
law 3585
subst 3559 3555 3482 3584 3586
spec 3575 3472 3582
subst 3554 3556 3483 3587 3588
refl 3550
law 3590
subst 3553 3549 3483 3589 3591
+ 605 3139
+ 3092 3513
= 3593 3594
spec 3580 3084 3581
spec 3595 3473 3596
subst 3548 3550 3484 3592 3597
refl 3544
law 3599
subst 3547 3543 3484 3598 3600
+ 3130 1
+ 490 3513
= 3602 3603
+ 605 5
+ 3605 1
= 3606 3512
all 3607
spec 23 491 529
spec 3608 490 3609
spec 3604 3474 3610
subst 3480 3544 3485 3601 3611
subst 3480 3485 3115 3542 3612
+ 3111 495
+ 3130 609
= 3615 3602
= 609 1
+ 3084 3090
+ 3472 3618
+ 3092 3128
+ 3476 3620
= 3621 1
+ 3084 3472
+ 3090 3623
+ 3128 3139
+ 3092 3215
= 3625 3626
* 395 3228
+ 3628 8
+ 3628 1
+ 5 3630
= 3629 3631
all 3632
spec 34 3090 529
spec 3633 3084 3634
spec 3627 3472 3635
+ 3091 3618
+ 3090 3637
+ 3129 3620
+ 3128 3639
= 3640 3215
= 3639 1
+ 3091 3090
+ 3084 3643
+ 3129 3128
+ 3092 3645
= 3646 3139
+ 1 3129
= 3223 3648
spec 15 3091 529
spec 3649 3090 3650
refl 3644
law 3652
subst 3647 3643 3472 3651 3653
+ 3129 3139
+ 3092 3223
= 3655 3656
* 394 3166
+ 3658 8
+ 3658 1
+ 5 3660
= 3659 3661
all 3662
spec 34 3091 529
spec 3663 3084 3664
spec 3657 3090 3665
subst 3642 3644 3623 3654 3666
refl 3638
law 3668
subst 3641 3637 3623 3667 3669
+ 3476 1
+ 3128 3223
= 3671 3672
+ 3628 5
+ 3674 1
= 3675 3629
all 3676
spec 23 3090 529
spec 3677 3091 3678
spec 3673 3618 3679
subst 3622 3638 3624 3670 3680
subst 3622 3624 3474 3636 3681
+ 3472 494
+ 3476 608
= 3684 3671
= 608 1
+ 3083 3089
* 3687 259
+ 3089 3121
* 3689 257
= 3690 1
* 3083 259
* 3089 259
+ 3692 3693
* 3089 257
* 3121 257
+ 3695 3696
= 3697 1
+ 3084 3693
+ 3092 3696
= 3700 3139
= 3696 1
* 257 3085
* 395 3117
= 3704 1
* 700 392
* 797 1
* 257 2612
= 3707 3708
* 2607 1
* 395 50
= 3710 3711
all 3712
spec 77 259 529
spec 3713 257 3714
spec 3709 392 3715
* 260 392
* 664 548
* 1 548
= 3718 3719
* 1 395
= 2612 3721
spec 57 257 529
spec 3722 259 3723
refl 3717
law 3725
subst 3720 260 700 3724 3726
= 1 3718
* 664 1
* 395 2574
= 3729 3730
* 2651 1
* 394 50
= 3732 3733
all 3734
spec 77 257 529
spec 3735 259 3736
spec 3731 392 3737
subst 3728 3717 3703 3738 3726
subst 3705 3717 3706 3727 3739
subst 3705 3706 3090 3716 3740
* 257 437
* 395 553
= 3743 2612
= 952 3719
spec 57 392 529
spec 3745 259 3746
refl 3742
law 3748
subst 3744 437 3085 3747 3749
* 3121 1
* 395 952
= 3751 3752
spec 3735 392 3736
spec 3753 259 3754
subst 3702 3742 3703 3750 3755
subst 3702 3703 3090 3741 3756
refl 3699
law 3758
subst 3701 3693 3090 3757 3759
+ 1 3696
= 3697 3761
= 3695 1
* 259 433
* 257 432
= 3765 2574
* 1 392
= 955 3767
spec 57 398 529
spec 3768 259 3769
refl 3764
law 3771
subst 3766 433 3083 3770 3772
* 3089 1
* 257 955
= 3774 3775
spec 3713 398 3714
spec 3776 259 3777
subst 3763 3764 3084 3773 3778
refl 3694
law 3780
subst 3762 3692 3084 3779 3781
subst 3698 3699 3618 3760 3782
* 3689 1
+ 3774 3751
= 3784 3785
+ 3121 5
* 3787 1
+ 3751 50
= 3788 3789
all 3790
spec 71 3083 529
spec 3791 3089 3792
spec 3786 259 3793
subst 3691 3694 3618 3783 3794
* 1 257
= 608 3796
= 550 1
+ 3089 3083
+ 3121 1
+ 1 3121
= 3800 3801
spec 15 3089 529
spec 3802 3083 3803
+ 3089 433
+ 3121 432
= 3806 3800
refl 3805
law 3808
subst 3807 433 3083 3770 3809
+ 1 432
= 550 3811
spec 3745 257 3746
refl 434
law 3814
subst 3812 432 3089 3813 3815
subst 3798 3805 3799 3810 3816
subst 3798 3799 3687 3804 3817
refl 494
law 3819
subst 3797 434 3687 3818 3820
subst 3686 3688 3618 3795 3821
refl 3683
law 3823
subst 3685 494 3618 3822 3824
+ 1 608
= 609 3826
= 607 1
+ 3085 3087
* 3829 257
+ 3117 3119
* 3831 395
= 3832 1
* 3085 257
* 3087 257
+ 3834 3835
* 3117 395
* 3119 395
+ 3837 3838
= 3839 1
+ 3090 3835
+ 3128 3838
= 3842 3215
= 3838 1
* 257 436
* 395 552
= 3846 2612
spec 3768 257 3769
refl 3845
law 3849
subst 3847 436 3087 3848 3850
* 3119 1
* 395 955
= 3852 3853
spec 3735 398 3736
spec 3854 257 3855
subst 3844 3845 3091 3851 3856
refl 3841
law 3858
subst 3843 3835 3091 3857 3859
+ 1 3838
= 3839 3861
= 3837 1
* 259 432
* 257 549
= 3865 2574
refl 3864
law 3867
subst 3866 432 3089 3813 3868
* 3117 1
* 257 952
= 3870 3871
spec 3713 392 3714
spec 3872 257 3873
subst 3863 3864 3090 3869 3874
refl 3836
law 3876
subst 3862 3834 3090 3875 3877
subst 3840 3841 3472 3860 3878
* 3831 1
+ 3870 3852
= 3880 3881
+ 3144 5
* 3883 1
* 3144 1
+ 3885 50
= 3884 3886
all 3887
spec 71 3085 529
spec 3888 3087 3889
spec 3882 257 3890
subst 3833 3836 3472 3879 3891
= 607 3721
= 554 1
+ 3087 3085
+ 3119 1
+ 1 3119
= 3896 3897
spec 15 3087 529
spec 3898 3085 3899
+ 3087 437
+ 3119 553
= 3902 3896
refl 3901
law 3904
subst 3903 437 3085 3747 3905
+ 1 553
= 554 3907
refl 438
law 3909
subst 3908 436 3087 3848 3910
subst 3894 3901 3895 3906 3911
subst 3894 3895 3829 3900 3912
refl 493
law 3914
subst 3893 438 3829 3913 3915
subst 3828 3830 3472 3892 3916
refl 495
law 3918
subst 3827 493 3472 3917 3919
subst 3617 3683 3619 3825 3920
subst 3617 3619 3474 3682 3921
refl 3614
law 3923
subst 3616 495 3474 3922 3924
+ 1 609
= 610 3926
spec 3567 491 3568
refl 496
law 3929
subst 3927 492 3111 3928 3930
subst 3471 3614 3475 3925 3931
subst 3471 3475 3115 3613 3932
refl 3468
law 3934
subst 3470 496 3115 3933 3935
= 2209 1885
= 2201 1
+ 3110 0
add0 3110
law 3940
+ 3110 2192
+ 3127 2200
= 3943 3456
= 2200 1
* 3115 0
mul0 3115
law 3947
= 2200 3054
refl 2192
law 3950
subst 3949 496 3115 3933 3951
subst 3945 3946 0 3948 3952
refl 3942
law 3954
subst 3944 2192 0 3953 3955
+ 1 2200
= 2201 3957
= 2199 1
* 3110 45
* 3127 45
= 3961 1
* 3086 45
* 3109 45
+ 3963 3964
* 3118 45
* 3126 45
+ 3966 3967
= 3968 1
+ 3086 3964
+ 3118 3967
= 3971 3141
= 3967 1
* 3088 45
* 3108 45
+ 3974 3975
* 3120 45
* 3125 45
+ 3977 3978
= 3979 1
+ 3088 3975
+ 3120 3978
= 3982 3163
= 3978 1
* 3107 45
+ 3974 3985
* 3124 45
+ 3977 3987
= 3988 1
+ 3088 3985
+ 3120 3987
= 3991 3163
= 3987 1
* 3092 45
* 3106 45
+ 3994 3995
* 3122 45
* 3123 45
+ 3997 3998
= 3999 1
+ 3092 3995
+ 3122 3998
= 4002 3225
= 3998 1
* 476 45
+ 4005 4005
* 586 45
+ 4007 4007
= 4008 1
+ 476 4005
+ 586 4007
= 4011 3305
spec 47 476 529
refl 4010
law 4014
subst 4012 4005 476 4013 4015
+ 1 4007
= 4008 4017
refl 4006
law 4019
subst 4018 4005 476 4013 4020
subst 4009 4010 3106 4016 4021
* 3123 1
* 586 1
+ 4024 4024
= 4023 4025
* 3404 1
* 676 1
+ 4028 50
= 4027 4029
all 4030
spec 71 476 529
spec 4031 476 4032
spec 4026 45 4033
subst 4004 4006 3106 4022 4034
refl 4001
law 4036
subst 4003 3995 3106 4035 4037
+ 1 3998
= 3999 4039
spec 47 3092 529
refl 3996
law 4042
subst 4040 3994 3092 4041 4043
subst 4000 4001 3107 4038 4044
* 3124 1
* 3122 1
+ 4047 4023
= 4046 4048
* 3419 1
* 3229 1
+ 4051 50
= 4050 4052
all 4053
spec 71 3092 529
spec 4054 3106 4055
spec 4049 45 4056
subst 3993 3996 3107 4045 4057
refl 3990
law 4059
subst 3992 3985 3107 4058 4060
+ 1 3987
= 3988 4062
spec 47 3088 529
refl 3986
law 4065
subst 4063 3974 3088 4064 4066
subst 3989 3990 3108 4061 4067
* 3125 1
* 3120 1
+ 4070 4046
= 4069 4071
* 3434 1
* 3167 1
+ 4074 50
= 4073 4075
all 4076
spec 71 3088 529
spec 4077 3107 4078
spec 4072 45 4079
subst 3984 3986 3108 4068 4080
refl 3981
law 4082
subst 3983 3975 3108 4081 4083
+ 1 3978
= 3979 4085
refl 3976
law 4087
subst 4086 3974 3088 4064 4088
subst 3980 3981 3109 4084 4089
* 3126 1
+ 4070 4069
= 4091 4092
spec 4077 3108 4078
spec 4093 45 4094
subst 3973 3976 3109 4090 4095
refl 3970
law 4097
subst 3972 3964 3109 4096 4098
+ 1 3967
= 3968 4100
spec 47 3086 529
refl 3965
law 4103
subst 4101 3963 3086 4102 4104
subst 3969 3970 3110 4099 4105
* 3127 1
* 3118 1
+ 4108 4091
= 4107 4109
* 3459 1
* 3145 1
+ 4112 50
= 4111 4113
all 4114
spec 71 3086 529
spec 4115 3109 4116
spec 4110 45 4117
subst 3962 3965 3110 4106 4118
= 2199 46
= 592 1
+ 3088 3092
+ 3088 4122
+ 3086 4123
+ 3106 4124
+ 3120 3122
+ 3120 4126
+ 3118 4127
+ 3123 4128
= 4129 1
+ 3092 476
+ 3088 4131
+ 3088 4132
+ 3086 4133
+ 476 4134
+ 3122 586
+ 3120 4136
+ 3120 4137
+ 3118 4138
+ 586 4139
= 4140 1
+ 476 4133
+ 3086 4142
+ 586 4138
+ 3118 4144
= 4145 3141
= 4144 1
+ 476 4132
+ 3088 4148
+ 586 4137
+ 3120 4150
= 4151 3163
= 4150 1
+ 476 4131
+ 3088 4154
+ 586 4136
+ 3120 4156
= 4157 3163
+ 586 3225
+ 3122 3305
= 4159 4160
spec 3312 3092 3313
spec 4161 476 4162
refl 4155
law 4164
subst 4158 4154 3107 4163 4165
+ 586 3163
+ 3120 3305
= 4167 4168
spec 3312 3088 3313
spec 4169 4131 4170
subst 4153 4155 3108 4166 4171
refl 4149
law 4173
subst 4152 4148 3108 4172 4174
spec 4169 4132 4170
subst 4147 4149 3109 4175 4176
refl 4143
law 4178
subst 4146 4142 3109 4177 4179
+ 586 3141
+ 3118 3305
= 4181 4182
spec 3312 3086 3313
spec 4183 4133 4184
subst 4141 4143 3110 4180 4185
+ 476 4124
+ 476 4187
+ 586 4128
+ 586 4189
= 4190 3305
= 4189 1
+ 476 4123
+ 3086 4193
+ 586 4127
+ 3118 4195
= 4196 3141
= 4195 1
+ 476 4122
+ 3088 4199
+ 586 4126
+ 3120 4201
= 4202 3163
= 4201 1
+ 476 3092
+ 3088 4205
+ 586 3122
+ 3120 4207
= 4208 3163
+ 1 586
= 3305 4210
spec 15 476 529
spec 4211 3092 4212
refl 4206
law 4214
subst 4209 4205 4131 4213 4215
spec 4169 3092 4170
subst 4204 4206 4132 4216 4217
refl 4200
law 4219
subst 4203 4199 4132 4218 4220
spec 4169 4122 4170
subst 4198 4200 4133 4221 4222
refl 4194
law 4224
subst 4197 4193 4133 4223 4225
spec 4183 4123 4184
subst 4192 4194 4134 4226 4227
refl 4188
law 4229
subst 4191 4187 4134 4228 4230
spec 3403 4124 3409
subst 4130 4188 4135 4231 4232
subst 4130 4135 3110 4186 4233
+ 3106 480
+ 3123 591
= 4236 3401
= 591 1
+ 3086 3088
+ 4122 4239
+ 3118 3120
+ 4126 4241
= 4242 1
+ 3086 4122
+ 3088 4244
+ 3120 3141
+ 3118 3163
= 4246 4247
spec 3172 3086 3173
spec 4248 4122 4249
+ 3092 4239
+ 3088 4251
+ 3122 4241
+ 3120 4253
= 4254 3163
= 4253 1
+ 3092 3088
+ 3086 4257
+ 3122 3120
+ 3118 4259
= 4260 3141
+ 1 3122
= 3225 4262
spec 15 3092 529
spec 4263 3088 4264
refl 4258
law 4266
subst 4261 4257 4122 4265 4267
+ 3122 3141
+ 3118 3225
= 4269 4270
spec 3234 3086 3235
spec 4271 3088 4272
subst 4256 4258 4244 4268 4273
refl 4252
law 4275
subst 4255 4251 4244 4274 4276
+ 4126 1
+ 3120 3225
= 4278 4279
spec 3437 3092 3438
spec 4280 4239 4281
subst 4243 4252 4245 4277 4282
subst 4243 4245 4124 4250 4283
+ 4122 479
+ 4126 590
= 4286 4278
= 590 1
* 3829 259
* 3831 257
= 4290 1
* 3085 259
* 3087 259
+ 4292 4293
* 3117 257
* 3119 257
+ 4295 4296
= 4297 1
+ 3086 4293
+ 3118 4296
= 4300 3141
= 4296 1
* 257 3083
* 395 3089
= 4304 1
* 700 398
spec 3709 398 3715
* 260 398
* 664 392
= 4309 3767
refl 4308
law 4311
subst 4310 260 700 3724 4312
= 1 4309
spec 3731 398 3737
subst 4314 4308 4303 4315 4312
subst 4305 4308 4306 4313 4316
subst 4305 4306 3088 4307 4317
* 257 433
* 395 432
= 4320 2612
refl 4319
law 4322
subst 4321 433 3083 3770 4323
spec 3854 259 3855
subst 4302 4319 4303 4324 4325
subst 4302 4303 3088 4318 4326
refl 4299
law 4328
subst 4301 4293 3088 4327 4329
+ 1 4296
= 4297 4331
= 4295 1
* 259 437
* 257 553
= 4335 2574
refl 4334
law 4337
subst 4336 437 3085 3747 4338
spec 3872 259 3873
subst 4333 4334 3086 4339 4340
refl 4294
law 4342
subst 4332 4292 3086 4341 4343
subst 4298 4299 4239 4330 4344
spec 3882 259 3890
subst 4291 4294 4239 4345 4346
= 590 3796
refl 479
law 4349
subst 4348 438 3829 3913 4350
subst 4288 4289 4239 4347 4351
refl 4285
law 4353
subst 4287 479 4239 4352 4354
+ 1 590
= 591 4356
= 589 1
* 3687 257
* 3689 395
= 4360 1
* 3083 257
+ 4362 3695
* 3089 395
* 3121 395
+ 4364 4365
= 4366 1
+ 3088 3695
+ 3120 4365
= 4369 3163
= 4365 1
* 395 549
= 4372 2612
refl 3765
law 4374
subst 4373 432 3089 3813 4375
spec 3753 257 3754
subst 4371 3765 3092 4376 4377
refl 4368
law 4379
subst 4370 3695 3092 4378 4380
+ 1 4365
= 4366 4382
= 4364 1
* 259 436
* 257 552
= 4386 2574
refl 4385
law 4388
subst 4387 436 3087 3848 4389
spec 3776 257 3777
subst 4384 4385 3088 4390 4391
refl 4363
law 4393
subst 4383 4362 3088 4392 4394
subst 4367 4368 4122 4381 4395
spec 3786 257 3793
subst 4361 4363 4122 4396 4397
= 589 3721
refl 478
law 4400
subst 4399 434 3687 3818 4401
subst 4358 4359 4122 4398 4402
refl 480
law 4404
subst 4357 478 4122 4403 4405
subst 4238 4285 4240 4355 4406
subst 4238 4240 4124 4284 4407
refl 4235
law 4409
subst 4237 480 4124 4408 4410
+ 1 591
= 592 4412
= 588 3305
* 1 398
= 940 4415
spec 57 394 529
spec 4416 395 4417
refl 477
law 4419
subst 4414 396 476 4418 4420
refl 481
law 4422
subst 4413 477 3106 4421 4423
subst 4121 4235 4125 4411 4424
subst 4121 4125 3110 4234 4425
refl 2191
law 4427
subst 4120 481 3110 4426 4428
subst 3959 3960 3110 4119 4429
refl 2193
law 4431
subst 3958 2191 3110 4430 4432
subst 3938 3942 3939 3956 4433
subst 3938 3939 3110 3941 4434
refl 2194
law 4436
subst 3937 2193 3110 4435 4437
subst 3105 3468 3116 3936 4438
subst 3105 3116 3103 3467 4439
subst 3104 2194 3103 4440 4437
+ 3115 3110
+ 3134 3127
= 4443 1
+ 3114 3110
+ 3084 4445
+ 3133 3127
+ 3092 4447
= 4448 3139
= 4447 1
+ 3088 3098
+ 3088 4451
+ 3086 4452
+ 3090 4453
+ 3122 3198
+ 3129 4455
+ 3128 4456
+ 3120 4457
+ 3120 4458
+ 3118 4459
+ 3128 4460
= 4461 1
+ 3090 4452
+ 3086 4463
+ 3128 4459
+ 3118 4465
= 4466 3141
= 4465 1
+ 3090 4451
+ 3088 4469
+ 3128 4458
+ 3120 4471
= 4472 3163
+ 3128 3163
+ 3120 3215
= 4474 4475
spec 3633 3088 3634
spec 4476 3098 4477
refl 4470
law 4479
subst 4473 4469 3100 4478 4480
spec 4476 4451 4477
subst 4468 4470 3101 4481 4482
refl 4464
law 4484
subst 4467 4463 3101 4483 4485
+ 3128 3141
+ 3118 3215
= 4487 4488
spec 3633 3086 3634
spec 4489 4452 4490
subst 4462 4464 3102 4486 4491
+ 3113 3110
+ 3090 4493
+ 3132 3127
+ 3128 4495
= 4496 3215
= 4495 1
+ 3088 3097
+ 3088 4499
+ 3086 4500
+ 3090 4501
+ 3120 4456
+ 3120 4503
+ 3118 4504
+ 3128 4505
= 4506 1
+ 3090 4500
+ 3086 4508
+ 3128 4504
+ 3118 4510
= 4511 3141
= 4510 1
+ 3090 4499
+ 3088 4514
+ 3128 4503
+ 3120 4516
= 4517 3163
spec 4476 3097 4477
refl 4515
law 4520
subst 4518 4514 4451 4519 4521
spec 4476 4499 4477
subst 4513 4515 4452 4522 4523
refl 4509
law 4525
subst 4512 4508 4452 4524 4526
spec 4489 4500 4490
subst 4507 4509 4453 4527 4528
+ 3112 3110
+ 3090 4530
+ 3131 3127
+ 3128 4532
= 4533 3215
= 4532 1
+ 3088 3096
+ 3088 4536
+ 3086 4537
+ 3091 4538
+ 3120 4455
+ 3120 4540
+ 3118 4541
+ 3129 4542
= 4543 1
+ 3091 4537
+ 3086 4545
+ 3129 4541
+ 3118 4547
= 4548 3141
= 4547 1
+ 3091 4536
+ 3088 4551
+ 3129 4540
+ 3120 4553
= 4554 3163
+ 3129 3163
+ 3120 3223
= 4556 4557
spec 3663 3088 3664
spec 4558 3096 4559
refl 4552
law 4561
subst 4555 4551 4499 4560 4562
spec 4558 4536 4559
subst 4550 4552 4500 4563 4564
refl 4546
law 4566
subst 4549 4545 4500 4565 4567
+ 3129 3141
+ 3118 3223
= 4569 4570
spec 3663 3086 3664
spec 4571 4537 4572
subst 4544 4546 4501 4568 4573
+ 3111 3110
+ 3091 4575
+ 3130 3127
+ 3129 4577
= 4578 3223
= 4577 1
+ 3092 3094
+ 3088 4581
+ 3088 4582
+ 3086 4583
+ 491 4584
+ 3122 3197
+ 3120 4586
+ 3120 4587
+ 3118 4588
+ 490 4589
= 4590 1
+ 491 4583
+ 3086 4592
+ 490 4588
+ 3118 4594
= 4595 3141
= 4594 1
+ 491 4582
+ 3088 4598
+ 490 4587
+ 3120 4600
= 4601 3163
= 4600 1
+ 491 4581
+ 3088 4604
+ 490 4586
+ 3120 4606
= 4607 3163
+ 490 3225
+ 3122 3303
= 4609 4610
spec 3516 3092 3517
spec 4611 3094 4612
refl 4605
law 4614
subst 4608 4604 3096 4613 4615
+ 490 3163
+ 3120 3303
= 4617 4618
spec 3516 3088 3517
spec 4619 4581 4620
subst 4603 4605 4536 4616 4621
refl 4599
law 4623
subst 4602 4598 4536 4622 4624
spec 4619 4582 4620
subst 4597 4599 4537 4625 4626
refl 4593
law 4628
subst 4596 4592 4537 4627 4629
+ 490 3141
+ 3118 3303
= 4631 4632
spec 3516 3086 3517
spec 4633 4583 4634
subst 4591 4593 4538 4630 4635
+ 490 3110
+ 491 4637
+ 605 3127
+ 490 4639
= 4640 3303
= 4639 1
+ 490 3109
+ 3086 4643
+ 605 3126
+ 3118 4645
= 4646 3141
= 4645 1
+ 490 3108
+ 3088 4649
+ 605 3125
+ 3120 4651
= 4652 3163
= 4651 1
+ 490 3107
+ 3088 4655
+ 605 3124
+ 3120 4657
= 4658 3163
= 4657 1
+ 490 3106
+ 3092 4661
+ 605 3123
+ 3122 4663
= 4664 3225
= 4663 1
+ 490 476
+ 476 4667
+ 605 586
+ 586 4669
= 4670 3305
spec 3567 476 3568
refl 4668
law 4673
subst 4671 4667 3093 4672 4674
+ 605 3305
+ 586 3513
= 4676 4677
spec 3580 476 3581
spec 4678 476 4679
subst 4666 4668 3094 4675 4680
refl 4662
law 4682
subst 4665 4661 3094 4681 4683
+ 605 3225
+ 3122 3513
= 4685 4686
spec 3580 3092 3581
spec 4687 3106 4688
subst 4660 4662 4581 4684 4689
refl 4656
law 4691
subst 4659 4655 4581 4690 4692
+ 605 3163
+ 3120 3513
= 4694 4695
spec 3580 3088 3581
spec 4696 3107 4697
subst 4654 4656 4582 4693 4698
refl 4650
law 4700
subst 4653 4649 4582 4699 4701
spec 4696 3108 4697
subst 4648 4650 4583 4702 4703
refl 4644
law 4705
subst 4647 4643 4583 4704 4706
+ 605 3141
+ 3118 3513
= 4708 4709
spec 3580 3086 3581
spec 4710 3109 4711
subst 4642 4644 4584 4707 4712
refl 4638
law 4714
subst 4641 4637 4584 4713 4715
spec 3604 3110 3610
subst 4580 4638 4585 4716 4717
subst 4580 4585 4538 4636 4718
refl 4576
law 4720
subst 4579 4575 4538 4719 4721
+ 3131 1
+ 3129 3602
= 4723 4724
+ 3658 5
+ 4726 1
= 4727 3659
all 4728
spec 23 3091 529
spec 4729 3111 4730
spec 4725 3110 4731
subst 4535 4576 4539 4722 4732
subst 4535 4539 4501 4574 4733
refl 4531
law 4735
subst 4534 4530 4501 4734 4736
+ 3132 1
+ 3128 4723
= 4738 4739
spec 3677 3112 3678
spec 4740 3110 4741
subst 4498 4531 4502 4737 4742
subst 4498 4502 4453 4529 4743
refl 4494
law 4745
subst 4497 4493 4453 4744 4746
+ 3133 1
+ 3128 4738
= 4748 4749
spec 3677 3113 3678
spec 4750 3110 4751
subst 4450 4494 4454 4747 4752
subst 4450 4454 3102 4492 4753
refl 4446
law 4755
subst 4449 4445 3102 4754 4756
+ 3134 1
+ 3092 4748
= 4758 4759
+ 3122 5
+ 4761 1
+ 3122 8
= 4762 4763
all 4764
spec 23 3084 529
spec 4765 3114 4766
spec 4760 3110 4767
subst 4444 4446 3103 4757 4768
+ 3115 481
+ 3134 592
= 4771 4758
refl 4770
law 4773
subst 4772 481 3110 4426 4774
+ 1 592
= 3081 4776
= 2205 1
+ 3115 0
add0 3115
law 4780
+ 3115 2188
+ 3134 2204
= 4783 4758
= 2204 1
* 3110 0
mul0 3110
law 4787
= 2204 3054
refl 2188
law 4790
subst 4789 481 3110 4426 4791
subst 4785 4786 0 4788 4792
refl 4782
law 4794
subst 4784 2188 0 4793 4795
+ 1 2204
= 2205 4797
= 2203 1
* 3115 45
* 3134 45
= 4801 1
* 3084 45
* 3114 45
+ 4803 4804
* 3133 45
+ 3994 4806
= 4807 1
+ 3084 4804
+ 3092 4806
= 4810 3139
= 4806 1
* 3090 45
* 3113 45
+ 4813 4814
* 3128 45
* 3132 45
+ 4816 4817
= 4818 1
+ 3090 4814
+ 3128 4817
= 4821 3215
= 4817 1
* 3112 45
+ 4813 4824
* 3131 45
+ 4816 4826
= 4827 1
+ 3090 4824
+ 3128 4826
= 4830 3215
= 4826 1
* 3091 45
* 3111 45
+ 4833 4834
* 3129 45
* 3130 45
+ 4836 4837
= 4838 1
+ 3091 4834
+ 3129 4837
= 4841 3223
= 4837 1
* 491 45
* 490 45
+ 4844 4845
* 605 45
+ 4845 4847
= 4848 1
+ 491 4845
+ 490 4847
= 4851 3303
spec 47 490 529
refl 4850
law 4854
subst 4852 4845 490 4853 4855
+ 1 4847
= 4848 4857
spec 47 491 529
refl 4846
law 4860
subst 4858 4844 491 4859 4861
subst 4849 4850 3111 4856 4862
* 3130 1
* 490 1
* 605 1
+ 4865 4866
= 4864 4867
* 3605 1
+ 4866 50
= 4869 4870
all 4871
spec 71 491 529
spec 4872 490 4873
spec 4868 45 4874
subst 4843 4846 3111 4863 4875
refl 4840
law 4877
subst 4842 4834 3111 4876 4878
+ 1 4837
= 4838 4880
spec 47 3091 529
refl 4835
law 4883
subst 4881 4833 3091 4882 4884
subst 4839 4840 3112 4879 4885
* 3131 1
* 3129 1
+ 4888 4864
= 4887 4889
* 4726 1
* 3658 1
+ 4892 50
= 4891 4893
all 4894
spec 71 3091 529
spec 4895 3111 4896
spec 4890 45 4897
subst 4832 4835 3112 4886 4898
refl 4829
law 4900
subst 4831 4824 3112 4899 4901
+ 1 4826
= 4827 4903
spec 47 3090 529
refl 4825
law 4906
subst 4904 4813 3090 4905 4907
subst 4828 4829 3113 4902 4908
* 3132 1
* 3128 1
+ 4911 4887
= 4910 4912
* 3674 1
* 3628 1
+ 4915 50
= 4914 4916
all 4917
spec 71 3090 529
spec 4918 3112 4919
spec 4913 45 4920
subst 4823 4825 3113 4909 4921
refl 4820
law 4923
subst 4822 4814 3113 4922 4924
+ 1 4817
= 4818 4926
refl 4815
law 4928
subst 4927 4813 3090 4905 4929
subst 4819 4820 3114 4925 4930
* 3133 1
+ 4911 4910
= 4932 4933
spec 4918 3113 4919
spec 4934 45 4935
subst 4812 4815 3114 4931 4936
refl 4809
law 4938
subst 4811 4804 3114 4937 4939
+ 1 4806
= 4807 4941
spec 47 3084 529
refl 4805
law 4944
subst 4942 4803 3084 4943 4945
subst 4808 4809 3115 4940 4946
* 3134 1
* 3092 1
+ 4949 4932
= 4948 4950
* 4761 1
+ 4047 50
= 4952 4953
all 4954
spec 71 3084 529
spec 4955 3114 4956
spec 4951 45 4957
subst 4802 4805 3115 4947 4958
= 2203 46
refl 2187
law 4961
subst 4960 496 3115 3933 4962
subst 4799 4800 3115 4959 4963
refl 2189
law 4965
subst 4798 2187 3115 4964 4966
subst 4778 4782 4779 4796 4967
subst 4778 4779 3115 4781 4968
refl 2190
law 4970
subst 4777 2189 3115 4969 4971
subst 3082 4770 4442 4775 4972
subst 3082 4442 3103 4769 4973
subst 3082 3103 2194 4441 4974
mp 2195 3080 4975
mp 1659 2186 4976
mp 543 1650 4977
intro 4978
intro 4979
intro 4980
intro 4981
intro 4982
intro 4983
intro 4984
intro 4985
intro 4986
intro 4987
intro 4988
intro 4989
gen 4990
gen 4991
gen 4992
gen 4993
gen 4994
gen 4995
gen 4996
gen 4997
gen 4998
gen 4999
gen 5000
gen 5001
gen 5002
gen 5003
gen 5004
gen 5005
intro 5006
intro 5007
mp 528 534 5008
intro 5009
mp 330 529 529
intro 5011
intro 5012
mp 389 529 5013
intro 5014
dne 5015
intro 5016
mp 391 5010 5017
intro 5018
+ 139 233
* 5 81
+ 5021 186
+ 5020 5022
= 5023 1
+ 245 248
+ 244 5025
+ 249 5026
+ 104 230
+ 359 248
+ 5028 5029
= 1 5030
= 5030 1
+ 249 248
+ 246 5033
+ 248 359
+ 5022 5035
= 5036 1
+ 249 5025
+ 244 5038
+ 248 1
+ 5021 5040
+ 5021 1
+ 248 5042
= 5041 5043
+ 364 8
+ 364 1
+ 5 5046
= 5045 5047
all 5048
spec 34 244 529
spec 5049 249 5050
spec 5044 5025 5051
+ 245 5033
+ 244 5053
+ 186 5035
+ 5021 5055
= 5056 5042
+ 186 5040
+ 186 1
+ 248 5059
= 5058 5060
+ 365 8
+ 365 1
+ 5 5063
= 5062 5064
all 5065
spec 34 245 529
spec 5066 249 5067
spec 5061 248 5068
refl 5054
law 5070
subst 5057 5053 5038 5069 5071
+ 5022 1
+ 5021 5059
= 5073 5074
+ 364 5
+ 5076 1
= 5077 5045
all 5078
spec 23 244 529
spec 5079 245 5080
spec 5075 5033 5081
subst 5037 5054 5039 5072 5082
subst 5037 5039 5027 5052 5083
+ 246 250
+ 5022 5029
= 5086 5073
+ 359 1
+ 1 359
= 5088 5089
spec 15 248 529
spec 5090 249 5091
refl 5085
law 5093
subst 5087 250 5033 5092 5094
+ 1 5029
= 5030 5096
= 5028 1
+ 245 244
+ 1 186
= 5059 5100
spec 15 245 529
spec 5101 244 5102
+ 245 227
+ 186 230
= 5105 5059
* 1 81
= 225 5107
spec 57 82 529
spec 5108 1 5109
refl 5104
law 5111
subst 5106 227 244 5110 5112
+ 1 230
= 5028 5114
= 227 244
spec 57 17 529
spec 5116 5 5117
refl 228
law 5119
subst 5115 60 245 5118 5120
subst 5098 5104 5099 5113 5121
subst 5098 5099 246 5103 5122
refl 251
law 5124
subst 5097 228 246 5123 5125
subst 5032 5085 5034 5095 5126
subst 5032 5034 5027 5084 5127
subst 5031 251 5027 5128 5125
+ 5033 246
+ 5035 5022
= 5131 1
+ 248 246
+ 249 5133
+ 359 5022
+ 248 5135
= 5136 5040
= 5135 1
+ 248 245
+ 244 5139
+ 359 186
+ 5021 5141
= 5142 5042
spec 5090 245 5091
refl 5140
law 5145
subst 5143 5139 5025 5144 5146
+ 359 5042
+ 5021 5088
= 5148 5149
+ 358 8
+ 358 1
+ 5 5152
= 5151 5153
all 5154
spec 34 248 529
spec 5155 244 5156
spec 5150 245 5157
subst 5138 5140 5026 5147 5158
refl 5134
law 5160
subst 5137 5133 5026 5159 5161
+ 5035 1
+ 248 5088
= 5163 5164
+ 359 5
+ 5166 1
+ 359 8
= 5167 5168
all 5169
spec 23 249 529
spec 5170 248 5171
spec 5165 246 5172
subst 5132 5134 5027 5162 5173
+ 1 5022
= 5023 5175
= 5020 1
+ 248 61
+ 359 233
= 5179 5088
spec 5116 1 5117
refl 5178
law 5182
subst 5180 61 249 5181 5183
+ 1 233
= 5020 5185
spec 5108 5 5109
refl 234
law 5188
subst 5186 233 248 5187 5189
subst 5177 5178 250 5184 5190
subst 5177 250 5033 5092 5191
refl 247
law 5193
subst 5176 234 5033 5192 5194
subst 5024 5130 5027 5174 5195
subst 5024 5027 251 5129 5196
gen 5197
gen 5198
gen 5199
gen 5200
mp 256 5019 5201
intro 5202
+ 1 17
= 25 5204
spec 15 5 529
spec 5205 1 5206
gen 5207
gen 5208
mp 16 5203 5209
intro 5210
+ 113 224
+ 5212 5028
= 5213 1
* 80 5
* 83 1
+ 5215 5216
+ 101 82
* 5218 17
+ 79 81
* 5220 5
+ 5219 5221
= 5222 1
* 83 5
+ 5224 5216
* 5220 17
+ 5226 5221
= 5227 1
* 80 1
+ 5224 5229
* 5218 5
+ 5226 5231
= 5232 1
+ 248 5021
+ 2157 5234
+ 249 5235
+ 147 143
+ 5237 5020
= 1 5238
= 5238 1
+ 2157 5021
+ 5241 5033
+ 2162 364
+ 5243 5035
= 5244 1
+ 249 5234
+ 2157 5246
+ 2162 5040
+ 2162 1
+ 248 5249
= 5248 5250
* 17 100
+ 5252 8
+ 5252 1
+ 5 5254
= 5253 5255
all 5256
spec 34 2157 529
spec 5257 249 5258
spec 5251 5234 5259
+ 5021 5033
+ 2157 5261
+ 364 5035
+ 2162 5263
= 5264 5249
= 5263 1
+ 5021 248
+ 249 5267
+ 364 359
+ 248 5269
= 5270 5040
+ 1 364
= 5046 5272
spec 15 5021 529
spec 5273 248 5274
refl 5268
law 5276
subst 5271 5267 5234 5275 5277
+ 364 5040
+ 248 5046
= 5279 5280
* 82 101
+ 5282 8
+ 5282 1
+ 5 5284
= 5283 5285
all 5286
spec 34 5021 529
spec 5287 249 5288
spec 5281 248 5289
subst 5266 5268 5246 5278 5290
refl 5262
law 5292
subst 5265 5261 5246 5291 5293
+ 5243 1
+ 2162 5046
= 5295 5296
+ 5252 5
+ 5298 1
= 5299 5253
all 5300
spec 23 2157 529
spec 5301 5021 5302
spec 5297 5033 5303
subst 5245 5262 5247 5294 5304
subst 5245 5247 5236 5260 5305
+ 5241 234
+ 5243 5020
= 5308 5295
refl 5307
law 5310
subst 5309 234 5033 5192 5311
+ 1 5020
= 5238 5313
= 5237 1
+ 5021 2157
spec 5273 2157 5274
+ 5021 231
+ 364 143
= 5319 5046
= 136 2154
spec 57 79 529
spec 5321 1 5322
refl 5318
law 5324
subst 5320 231 2157 5323 5325
+ 1 143
= 5237 5327
= 231 2157
spec 57 81 529
spec 5329 5 5330
refl 232
law 5332
subst 5328 230 5021 5331 5333
subst 5315 5318 5316 5326 5334
subst 5315 5316 5241 5317 5335
refl 235
law 5337
subst 5314 232 5241 5336 5338
subst 5240 5307 5242 5312 5339
subst 5240 5242 5236 5306 5340
subst 5239 235 5236 5341 5338
+ 249 2157
+ 5234 5343
+ 359 364
+ 248 2162
+ 5345 5346
= 5347 1
+ 249 5241
+ 248 5349
+ 248 5243
+ 359 5351
= 5352 1
+ 248 5241
+ 249 5354
+ 359 5243
+ 248 5356
= 5357 5040
+ 359 5249
+ 2162 5088
= 5359 5360
spec 5155 2157 5156
spec 5361 5021 5362
refl 5355
law 5364
subst 5358 5354 5235 5363 5365
+ 359 5040
= 5367 5164
spec 5155 249 5156
spec 5368 5241 5369
subst 5353 5355 5236 5366 5370
+ 5021 5343
+ 248 5372
+ 364 5346
+ 359 5374
= 5375 5088
= 5374 1
+ 249 5316
+ 364 2162
+ 248 5379
= 5380 5040
refl 5378
law 5382
subst 5381 5316 5241 5317 5383
spec 5281 2157 5289
subst 5377 5378 5349 5384 5385
refl 5373
law 5387
subst 5376 5372 5349 5386 5388
+ 5345 1
+ 359 5046
= 5390 5391
+ 358 5
+ 5393 1
= 5394 5151
all 5395
spec 23 248 529
spec 5396 5021 5397
spec 5392 5343 5398
subst 5348 5373 5350 5389 5399
subst 5348 5350 5236 5371 5400
+ 5234 5229
+ 5345 5231
= 5403 5390
= 5231 1
+ 17 79
* 5406 1
+ 82 101
* 5408 5
= 5409 1
+ 61 231
+ 233 143
= 5412 1
+ 249 231
+ 248 143
= 5415 5040
refl 5414
law 5417
subst 5416 231 2157 5323 5418
= 5412 5327
refl 5411
law 5421
subst 5420 61 249 5181 5422
subst 5413 5414 5343 5419 5423
* 5408 1
+ 227 136
= 5425 5426
* 88 1
+ 225 50
= 5428 5429
all 5430
spec 71 17 529
spec 5431 79 5432
spec 5427 1 5433
subst 5410 5411 5343 5424 5434
= 5231 55
+ 101 1
+ 1 101
= 5437 5438
spec 15 79 529
spec 5439 17 5440
refl 5229
law 5442
subst 5436 80 5406 5441 5443
subst 5405 5407 5343 5435 5444
refl 5402
law 5446
subst 5404 5229 5343 5445 5447
+ 1 5231
= 5232 5449
= 5226 1
+ 82 81
* 5452 5
+ 81 79
* 5454 17
= 5455 1
+ 233 230
+ 139 147
= 5458 1
+ 248 230
+ 359 147
= 5461 5088
refl 5460
law 5463
subst 5462 230 5021 5331 5464
+ 1 147
= 5458 5466
refl 5457
law 5468
subst 5467 233 248 5187 5469
subst 5459 5460 5234 5465 5470
* 5454 1
+ 225 231
= 5472 5473
+ 79 5
* 5475 1
+ 231 50
= 5476 5477
all 5478
spec 71 82 529
spec 5479 81 5480
spec 5474 5 5481
subst 5456 5457 5234 5471 5482
= 5226 249
+ 1 79
= 87 5485
spec 15 81 529
spec 5486 82 5487
refl 5224
law 5489
subst 5484 83 5452 5488 5490
subst 5451 5453 5234 5483 5491
refl 5230
law 5493
subst 5450 5224 5234 5492 5494
subst 5233 5402 5344 5448 5495
subst 5233 5344 5236 5401 5496
subst 5233 5236 235 5342 5497
+ 5226 55
= 5227 5499
= 1 5218
refl 80
law 5502
subst 5501 80 83 529 5503
refl 5225
law 5505
subst 5500 83 80 5504 5506
subst 5228 5230 235 5498 5507
+ 249 5221
= 5222 5509
refl 5217
law 5511
subst 5510 80 83 529 5512
subst 5223 5225 235 5508 5513
* 5 79
+ 245 5515
+ 5107 5516
+ 244 5517
= 1 5222
+ 244 5107
+ 5516 5520
* 17 101
+ 186 5522
+ 5021 5515
+ 5523 5524
= 5525 1
+ 5107 5515
+ 244 5527
+ 245 5528
+ 5515 5522
+ 5021 5530
+ 186 5531
= 5532 1
+ 245 5527
+ 244 5534
+ 186 5530
+ 5021 5536
= 5537 5042
+ 5515 1
+ 186 5539
+ 5515 5059
= 5540 5541
spec 5066 5107 5067
spec 5542 5515 5543
refl 5535
law 5545
subst 5538 5534 5517 5544 5546
+ 186 5042
= 5548 5074
spec 5066 244 5067
spec 5549 5527 5550
subst 5533 5535 5518 5547 5551
+ 5515 5520
+ 245 5553
+ 5522 5524
+ 186 5555
= 5556 5059
= 5555 1
+ 5515 5107
+ 244 5559
+ 5522 5515
+ 5021 5561
= 5562 5042
+ 5522 1
+ 1 5522
= 5564 5565
spec 15 5515 529
spec 5566 5107 5567
refl 5560
law 5569
subst 5563 5559 5527 5568 5570
+ 5522 5042
+ 5021 5564
= 5572 5573
* 82 100
+ 5575 8
+ 5575 1
+ 5 5577
= 5576 5578
all 5579
spec 34 5515 529
spec 5580 244 5581
spec 5574 5107 5582
subst 5558 5560 5528 5571 5583
refl 5554
law 5585
subst 5557 5553 5528 5584 5586
+ 5523 1
+ 186 5564
= 5588 5589
+ 365 5
+ 5591 1
= 5592 5062
all 5593
spec 23 245 529
spec 5594 5515 5595
spec 5590 5520 5596
subst 5526 5554 5529 5587 5597
subst 5526 5529 5518 5552 5598
+ 5516 5216
+ 5523 5221
= 5601 5588
= 5221 1
* 5452 1
* 5454 5
= 5605 1
+ 227 225
+ 230 224
= 5608 1
+ 244 225
+ 5021 224
= 5611 5042
spec 5329 1 5330
refl 5610
law 5614
subst 5612 225 5107 5613 5615
+ 1 224
= 5608 5617
refl 5607
law 5619
subst 5618 227 244 5110 5620
subst 5609 5610 5520 5616 5621
spec 5474 1 5481
subst 5606 5607 5520 5622 5623
= 5221 55
refl 5216
law 5626
subst 5625 83 5452 5488 5627
subst 5603 5604 5520 5624 5628
refl 5600
law 5630
subst 5602 5216 5520 5629 5631
+ 1 5221
= 5222 5633
= 5219 1
* 5406 5
* 5408 17
= 5637 1
+ 60 224
+ 104 113
= 5640 1
+ 245 224
+ 186 113
= 5643 5059
spec 5321 5 5322
refl 5642
law 5646
subst 5644 224 5515 5645 5647
+ 1 113
= 5640 5649
refl 5639
law 5651
subst 5650 60 245 5118 5652
subst 5641 5642 5516 5648 5653
spec 5427 5 5433
subst 5638 5639 5516 5654 5655
= 5219 249
refl 5215
law 5658
subst 5657 80 5406 5441 5659
subst 5635 5636 5516 5656 5660
subst 5634 5215 5516 5661 5512
subst 5223 5600 5521 5632 5662
subst 5223 5521 5518 5599 5663
subst 5519 5217 5518 5664 5512
+ 5527 246
+ 5530 5022
= 5667 1
+ 244 5516
+ 5107 5669
+ 5515 5042
+ 5021 5539
= 5671 5672
+ 5522 8
+ 5 5564
= 5674 5675
all 5676
spec 34 5107 529
spec 5677 244 5678
spec 5673 5516 5679
+ 5515 246
+ 5107 5681
+ 5522 5022
+ 5515 5683
= 5684 5539
= 5683 1
+ 5515 245
+ 244 5687
+ 5522 186
+ 5021 5689
= 5690 5042
spec 5566 245 5567
refl 5688
law 5693
subst 5691 5687 5516 5692 5694
spec 5574 245 5582
subst 5686 5688 5669 5695 5696
refl 5682
law 5698
subst 5685 5681 5669 5697 5699
+ 5530 1
+ 5515 5564
= 5701 5702
+ 5522 5
+ 5704 1
= 5705 5674
all 5706
spec 23 5107 529
spec 5707 5515 5708
spec 5703 246 5709
subst 5668 5682 5670 5700 5710
subst 5668 5670 5518 5680 5711
+ 5527 228
+ 5530 5028
= 5714 5701
refl 5713
law 5716
subst 5715 228 246 5123 5717
+ 1 5028
= 5213 5719
= 5212 1
+ 5515 225
+ 5522 224
= 5723 5564
refl 5722
law 5725
subst 5724 225 5107 5613 5726
= 5212 5617
refl 226
law 5729
subst 5728 224 5515 5645 5730
subst 5721 5722 5559 5727 5731
subst 5721 5559 5527 5568 5732
refl 229
law 5734
subst 5720 226 5527 5733 5735
subst 5214 5713 5666 5718 5736
subst 5214 5666 5518 5712 5737
subst 5214 5518 5217 5665 5738
subst 5214 5217 235 5514 5739
intro 5740
gen 5741
gen 5742
gen 5743
gen 5744
gen 5745
gen 5746
mp 243 5211 5747
intro 5748
intro 529
mp 223 5749 5750
intro 5751
+ 82 17
+ 87 5753
+ 88 5753
= 5754 5755
+ 101 5
+ 5757 1
+ 80 1
= 5758 5759
= 5757 80
imp 5760 5761
+ 100 17
+ 5763 1
= 5764 8
= 5763 5
imp 5765 5766
all 5767
spec 40 87 529
spec 5768 88 5769
spec 5762 5753 5770
+ 5757 83
= 5772 1
+ 80 85
+ 5218 88
= 5775 1
+ 83 85
+ 5220 88
= 5778 1
+ 83 18
+ 5220 5753
= 5781 1
+ 17 5452
+ 5 5783
+ 80 83
= 1 5785
= 5785 1
+ 5 81
+ 17 82
+ 5788 5789
+ 5406 5452
= 5791 1
+ 81 5789
+ 5 5793
+ 79 5452
+ 17 5795
= 5796 25
= 5795 1
+ 17 83
+ 82 5220
= 5800 85
refl 5799
law 5802
subst 5801 83 5452 5488 5803
+ 79 85
+ 82 87
= 5805 5806
+ 101 8
+ 5 5437
= 5808 5809
all 5810
spec 34 81 529
spec 5811 17 5812
spec 5807 82 5813
subst 5798 5799 5783 5804 5814
refl 5794
law 5816
subst 5797 5793 5783 5815 5817
+ 5406 1
+ 17 87
= 5819 5820
+ 82 5
+ 5822 1
+ 82 8
= 5823 5824
all 5825
spec 23 5 529
spec 5826 81 5827
spec 5821 5789 5828
subst 5792 5794 5784 5818 5829
+ 5788 5753
+ 5406 83
= 5832 5819
+ 81 1
+ 1 81
= 5834 5835
spec 15 82 529
spec 5836 17 5837
refl 5831
law 5839
subst 5833 5753 5789 5838 5840
+ 1 83
= 5785 5842
spec 5486 5 5487
refl 5755
law 5845
subst 5843 88 5788 5844 5846
subst 5787 5831 5790 5841 5847
subst 5787 5790 5784 5830 5848
subst 5786 5755 5784 5849 5846
+ 5 17
+ 5452 5851
+ 5454 5789
= 5853 1
+ 17 81
+ 5 5855
+ 82 5856
+ 82 79
+ 17 5858
+ 81 5859
= 5860 1
+ 82 5855
+ 5 5862
+ 81 5858
+ 17 5864
= 5865 25
+ 81 85
+ 82 5834
= 5867 5868
+ 79 8
+ 5 87
= 5870 5871
all 5872
spec 34 82 529
spec 5873 17 5874
spec 5869 81 5875
refl 5863
law 5877
subst 5866 5862 5783 5876 5878
+ 81 25
+ 17 5834
= 5880 5881
spec 5873 5 5874
spec 5882 5855 5883
subst 5861 5863 5784 5879 5884
+ 81 5851
+ 82 5886
+ 79 5789
+ 81 5888
= 5889 5834
= 5888 1
+ 81 17
+ 5 5892
+ 79 82
+ 17 5894
= 5895 25
spec 5486 17 5487
refl 5893
law 5898
subst 5896 5892 5855 5897 5899
+ 79 25
= 5901 5820
spec 5811 5 5812
spec 5902 17 5903
subst 5891 5893 5856 5900 5904
refl 5887
law 5906
subst 5890 5886 5856 5905 5907
+ 5454 1
+ 81 87
= 5909 5910
+ 5475 1
= 5912 5870
all 5913
spec 23 82 529
spec 5914 81 5915
spec 5911 5851 5916
subst 5854 5887 5857 5908 5917
subst 5854 5857 5784 5885 5918
+ 5452 18
+ 5454 5753
= 5921 5909
+ 1 82
= 85 5923
spec 15 17 529
spec 5924 5 5925
refl 5920
law 5927
subst 5922 18 5851 5926 5928
+ 1 5753
= 5781 5930
refl 5780
law 5932
subst 5931 83 5452 5488 5933
subst 5782 5920 5852 5929 5934
subst 5782 5852 5784 5919 5935
subst 5782 5784 5755 5850 5936
+ 5220 1
= 5938 5781
= 1 88
refl 85
law 5941
subst 5940 85 18 529 5942
subst 5939 18 85 5943 5933
subst 5779 5780 5755 5937 5944
+ 1 88
= 5946 5778
refl 5777
law 5948
subst 5947 83 80 5504 5949
subst 5776 5777 5755 5945 5950
+ 1 5859
= 1 5775
+ 5406 5923
+ 5408 5788
= 5955 1
+ 1 5858
+ 17 5957
+ 5 85
= 5824 5959
+ 81 8
+ 5 5834
= 5961 5962
all 5963
spec 34 17 529
spec 5964 1 5965
spec 5960 5858 5966
+ 79 5923
+ 17 5968
+ 101 5788
+ 82 5970
= 5971 85
= 5970 1
+ 1 5894
+ 101 81
+ 5 5975
= 5976 8
spec 5439 82 5440
refl 5974
law 5979
subst 5977 5894 5858 5978 5980
+ 100 8
+ 100 1
+ 5 5983
= 5982 5984
all 5985
spec 34 79 529
spec 5986 1 5987
spec 5810 82 5988
subst 5973 5974 5957 5981 5989
refl 5969
law 5991
subst 5972 5968 5957 5990 5992
+ 5408 1
+ 82 5437
= 5994 5995
+ 88 1
= 5997 5961
all 5998
spec 23 17 529
spec 5999 79 6000
spec 5996 5923 6001
subst 5956 5969 5958 5993 6002
subst 5956 5958 5952 5967 6003
+ 5406 85
+ 5408 88
= 6006 5994
spec 5836 1 5837
refl 6005
law 6009
subst 6007 85 5923 6008 6010
= 5775 5946
refl 5774
law 6013
subst 6012 80 5406 5441 6014
subst 5776 6005 5954 6011 6015
subst 5776 5954 5952 6004 6016
subst 5953 5774 5952 6017 6014
+ 5485 5789
+ 5 101
+ 6020 5452
= 6021 1
+ 1 5888
+ 101 5452
+ 5 6024
= 6025 8
= 6024 1
+ 82 5975
= 6028 85
refl 5895
law 6030
subst 6029 5894 5858 5978 6031
+ 101 85
= 6033 5995
spec 5986 17 5987
spec 6034 82 6035
subst 6027 5895 5859 6032 6036
refl 6023
law 6038
subst 6026 5888 5859 6037 6039
+ 6020 1
= 6041 5809
spec 23 1 529
spec 22 79 6043
spec 6042 5789 6044
subst 6022 6023 5952 6040 6045
+ 5485 5753
+ 6020 83
= 6048 6041
refl 6047
law 6050
subst 6049 5753 5789 5838 6051
= 5772 5842
spec 5439 1 5440
refl 5754
law 6055
subst 6053 87 5485 6054 6056
subst 5773 6047 6019 6052 6057
subst 5773 6019 5952 6046 6058
subst 5773 5952 5774 6018 6059
subst 5773 5774 5755 5951 6060
mp 5756 5771 6061
intro 6062
intro 6063
gen 6064
gen 6065
gen 6066
gen 6067
gen 6068
gen 6069
mp 97 5752 6070
intro 6071
s 1
* 60 6073
* 5 6073
* 17 6075
= 6074 6076
imp 75 6077
all 6078
* 50 0
* 5 3054
= 6080 6081
ind 75
* 60 0
= 6084 1
= 0 1
* 17 0
= 6087 61
= 1 3058
mul0 1
law 6090
refl 3054
law 6092
subst 6089 3054 0 6091 6093
refl 3058
law 6095
subst 6088 0 3054 6094 6096
= 1 6087
mul0 5
law 6099
subst 6098 3058 0 6100 6096
subst 6086 3058 6081 6097 6101
mul0 50
law 6103
subst 6085 0 6081 6102 6104
mp 6082 6083 6105
* 104 6
= 6107 1
+ 73 60
* 104 5
+ 6110 104
= 6111 1
+ 74 60
* 82 60
+ 6114 104
= 6115 1
+ 50 5
* 17 6117
+ 60 17
* 82 6119
= 6120 227
* 17 6
= 1 6122
mulS 5 1
law 6124
refl 6075
law 6126
subst 6123 6075 6117 6125 6127
refl 6118
law 6129
subst 6121 6117 6075 6128 6130
= 1 6120
+ 60 1
* 82 6133
+ 6114 227
= 6134 6135
* 81 8
+ 230 225
= 6137 6138
all 6139
spec 65 17 529
spec 6140 50 6141
spec 6136 5 6142
subst 6132 6118 6113 6143 6130
subst 6116 6118 6076 6131 6144
+ 1 104
= 6111 6146
refl 6109
law 6148
subst 6147 73 74 529 6149
subst 6112 6113 6076 6145 6150
mulS 60 1
law 6152
subst 6108 6109 6076 6151 6153
intro 6154
gen 6155
mp 6079 6106 6156
gen 6157
gen 6158
mp 78 6072 6159
intro 6160
* 5753 5
= 6162 1
* 1 18
* 5 5753
= 6165 1
+ 249 55
= 5139 1
+ 61 55
+ 233 245
+ 233 1
= 6170 6171
spec 57 1 529
spec 56 5 6173
refl 6169
law 6175
subst 6172 55 50 6174 6176
+ 1 245
= 5139 6178
spec 56 17 6173
refl 6167
law 6181
subst 6179 249 61 6180 6182
subst 6168 6169 68 6177 6183
* 5 85
+ 248 50
= 6185 6186
spec 65 1 529
spec 64 17 6188
spec 6187 5 6189
subst 6166 6167 68 6184 6190
* 5753 1
* 1 5753
= 6192 6193
spec 57 18 529
spec 6194 1 6195
subst 6163 6164 68 6191 6196
gen 6197
gen 6198
gen 6199
mp 72 6161 6200
intro 6201
+ 5 6073
* 17 6203
* 17 6073
+ 60 6205
= 6204 6206
imp 63 6207
all 6208
+ 1 0
* 5 6210
+ 50 3058
= 6211 6212
ind 63
* 17 347
= 6215 1
= 60 1
+ 50 0
+ 60 0
= 6219 6133
refl 6218
law 6221
subst 6220 0 3058 6101 6222
= 1 6219
add0 50
law 6225
subst 6224 6218 50 6226 6222
subst 6217 6218 6212 6223 6227
= 6215 61
add0 1
law 6230
refl 6211
law 6232
subst 6229 6210 1 6231 6233
subst 6216 50 6212 6228 6234
mp 6213 6214 6235
+ 17 6
* 82 6237
= 6238 1
* 17 9
s 18
* 82 6241
= 6242 1
+ 59 17
* 82 18
+ 6245 82
= 6246 1
+ 62 17
+ 104 233
+ 6249 82
= 6250 1
+ 61 17
+ 60 6252
+ 233 82
+ 104 6254
+ 104 1
= 6255 6256
* 82 6
= 1 6258
mulS 17 1
law 6260
refl 6205
law 6262
subst 6259 6205 6252 6261 6263
refl 6253
law 6265
subst 6257 6252 6205 6264 6266
+ 6249 1
+ 104 6171
= 6268 6269
+ 146 5
+ 6271 1
+ 146 8
= 6272 6273
all 6274
spec 23 60 529
spec 6275 61 6276
spec 6270 17 6277
subst 6251 6253 6206 6267 6278
= 6246 5923
refl 6244
law 6281
subst 6280 59 62 529 6282
subst 6247 6248 6206 6279 6283
mulS 17 8
law 6285
subst 6243 6244 6206 6284 6286
= 6238 227
addS 5 1
law 6289
refl 6204
law 6291
subst 6288 6203 9 6290 6292
subst 6239 6240 6206 6287 6293
intro 6294
gen 6295
mp 6209 6236 6296
gen 6297
gen 6298
mp 66 6202 6299
intro 6300
* 6073 5
= 6075 6302
imp 56 6303
all 6304
= 3054 42
ind 56
= 3058 1
= 1 2460
spec 43 1 529
refl 42
law 6311
subst 6309 42 0 6310 6312
subst 6308 0 42 6313 6091
mp 6306 6307 6314
= 6122 1
= 6119 1
+ 55 5
* 6 17
= 1 6319
spec 53 1 529
spec 52 5 6321
refl 6302
law 6323
subst 6320 6302 6318 6322 6324
= 6119 5204
refl 6117
law 6327
subst 6326 50 55 529 6328
subst 6317 6318 6302 6325 6329
subst 6316 6117 6302 6330 6125
intro 6331
gen 6332
mp 6305 6315 6333
gen 6334
mp 58 6301 6335
intro 6336
* 6 6073
+ 6075 6073
= 6338 6339
imp 52 6340
all 6341
* 6073 0
+ 3054 0
= 6343 6344
ind 52
* 6 0
= 6347 1
+ 3058 0
= 1 6349
add0 3054
law 6351
refl 6344
law 6353
subst 6350 6344 3054 6352 6354
subst 6086 3054 6344 6355 6094
mul0 6073
law 6357
subst 6348 0 6344 6356 6358
mp 6345 6346 6359
s 17
* 6361 6
= 6362 1
+ 49 6
* 6361 5
+ 6365 6361
= 6366 1
+ 51 6
+ 60 5
+ 6369 6361
= 6370 1
+ 51 5
s 6372
+ 6369 17
s 6374
= 6375 1
+ 6117 1
s 6377
+ 6119 5
s 6379
= 6380 1
+ 6117 6073
+ 6119 6
+ 1 6
= 6383 6384
refl 6382
law 6386
subst 6385 6117 6075 6128 6387
= 1 6383
addS 6117 1
law 6390
subst 6389 6382 6378 6391 6387
subst 6381 6382 6339 6388 6392
= 6375 6073
+ 6369 1
+ 6133 5
= 6395 6396
+ 104 5
+ 6398 1
+ 6256 5
= 6399 6400
all 6401
spec 29 50 529
spec 6402 1 6403
spec 6397 5 6404
refl 6373
law 6406
subst 6394 6372 6377 6405 6407
subst 6376 6378 6339 6393 6408
addS 51 5
law 6410
subst 6371 6373 6339 6409 6411
+ 1 6361
= 6366 6413
refl 6364
law 6415
subst 6414 49 51 529 6416
subst 6367 6368 6339 6412 6417
mulS 6 1
law 6419
subst 6363 6364 6339 6418 6420
intro 6421
gen 6422
mp 6342 6360 6423
gen 6424
mp 54 6337 6425
intro 6426
= 3061 1
+ 3054 1
+ 3058 5
= 6430 1
spec 3 1 529
= 6430 13
refl 6429
law 6434
subst 6433 3054 0 6091 6435
subst 6431 2 1 6432 6436
mulS 1 0
law 6438
subst 6428 6429 1 6437 6439
gen 6440
mp 48 6427 6441
intro 6442
* 0 6073
= 6444 0
imp 43 6445
all 6446
* 0 0
= 6448 0
ind 43
mul0 0
law 6451
mp 6449 6450 6452
* 0 6
= 6454 1
+ 42 0
+ 2460 0
= 6457 1
add0 42
law 6459
subst 6458 42 0 529 6460
mulS 0 1
law 6462
subst 6455 6456 0 6461 6463
intro 6464
gen 6465
mp 6447 6453 6466
mp 44 6443 6467
intro 6468
+ 17 6073
= 6470 6203
imp 6471 37
imp 38 6472
all 6473
= 347 6210
= 5 1
imp 6475 6476
ind 38
= 17 1
+ 17 0
= 6480 1
subst 6481 6210 1 6231 529
= 1 6480
add0 5
law 6484
refl 347
law 6486
subst 6483 347 5 6485 6487
subst 6479 347 1 6482 6488
intro 6489
mp 6477 6478 6490
s 25
= 6492 9
inj 25 8
law 6494
s 5822
= 6496 1
+ 82 6
= 6498 1
subst 6499 6203 9 6290 529
= 1 6498
addS 17 1
law 6502
refl 6470
law 6504
subst 6501 6470 6492 6503 6505
subst 6497 6470 9 6500 6506
mp 6493 6495 6507
mp 36 529 6508
intro 6509
intro 6510
gen 6511
mp 6474 6491 6512
gen 6513
gen 6514
mp 41 6469 6515
intro 6516
+ 82 18
= 6518 1
+ 5753 5
= 6520 1
+ 5851 1
+ 5789 1
+ 17 85
= 6523 6524
spec 5826 17 5827
spec 6525 1 6526
= 6520 13
refl 19
law 6529
subst 6528 18 5851 5926 6530
subst 6521 6522 31 6527 6531
= 1 6520
+ 5753 1
+ 82 25
= 6534 6535
spec 5999 5 6000
spec 6536 1 6537
subst 6533 19 20 6538 6530
subst 6519 19 31 6532 6539
gen 6540
gen 6541
gen 6542
mp 35 6517 6543
intro 6544
+ 17 13
+ 5822 17
= 1 6547
spec 5999 1 6000
spec 5825 5 6549
refl 26
law 6551
subst 6548 26 6546 6550 6552
= 6518 85
refl 20
law 6555
subst 6554 8 13 5207 6556
subst 6519 6546 26 6553 6557
subst 6521 20 26 6558 6538
gen 6559
gen 6560
gen 6561
mp 30 6545 6562
intro 6563
+ 18 6073
+ 17 6203
= 6565 6566
imp 21 6567
all 6568
+ 8 0
+ 5 6210
= 6570 6571
ind 21
+ 18 0
= 6574 1
= 18 25
= 1 347
refl 6210
law 6578
subst 6577 6210 1 6231 6579
refl 8
law 6581
subst 6576 1 6210 6580 6582
add0 8
law 6584
subst 6575 8 6571 6583 6585
mp 6572 6573 6586
+ 5753 6
= 6588 1
s 19
s 6520
= 6591 1
s 20
s 6518
= 6594 1
+ 17 9
+ 82 6241
= 6597 85
= 1 6237
refl 6203
law 6600
subst 6599 6203 9 6290 6601
refl 6596
law 6603
subst 6598 9 6203 6602 6604
= 1 6597
addS 17 8
law 6607
subst 6606 6596 6593 6608 6604
subst 6595 6596 6566 6605 6609
= 6591 6073
refl 6590
law 6612
subst 6611 19 20 529 6613
subst 6592 6593 6566 6610 6614
addS 18 1
law 6616
subst 6589 6590 6566 6615 6617
intro 6618
gen 6619
mp 6569 6587 6620
gen 6621
gen 6622
mp 24 6564 6623
intro 6624
+ 6073 5
= 6203 6626
imp 14 6627
all 6628
= 6210 2
ind 14
= 347 1
+ 0 5
= 1 6633
refl 2
law 6635
subst 6634 2 1 6432 6636
subst 6632 1 2 6637 6231
mp 6630 6631 6638
= 6237 1
= 6241 1
s 13
+ 6 17
= 1 6643
spec 11 1 529
spec 10 5 6645
refl 6626
law 6647
subst 6644 6626 6642 6646 6648
= 6241 6073
refl 9
law 6651
subst 6650 8 13 529 6652
subst 6641 6642 6626 6649 6653
subst 6640 9 6626 6654 6290
intro 6655
gen 6656
mp 6629 6639 6657
gen 6658
mp 16 6625 6659
intro 6660
+ 6 6073
s 6203
= 6662 6663
imp 10 6664
all 6665
+ 6073 0
s 6210
= 6667 6668
ind 10
+ 6 0
= 6671 1
= 6 6073
refl 6073
law 6674
subst 6673 1 6210 6580 6675
add0 6073
law 6677
subst 6672 6073 6668 6676 6678
mp 6669 6670 6679
+ 6361 6
= 6681 1
s 7
+ 6361 5
s 6684
= 6685 1
s 9
s 6241
= 6688 6073
refl 6687
law 6690
subst 6689 9 6203 6602 6691
= 6685 6073
refl 6683
law 6694
subst 6693 7 9 529 6695
subst 6686 6687 6663 6692 6696
addS 6 1
law 6698
subst 6682 6683 6663 6697 6699
intro 6700
gen 6701
mp 6666 6680 6702
gen 6703
mp 12 6661 6704
intro 6705
+ 0 6073
= 6707 6073
imp 3 6708
all 6709
+ 0 0
= 6711 0
ind 3
add0 0
law 6714
mp 6712 6713 6715
+ 0 6
= 6717 1
s 2
s 6633
= 6720 6073
refl 6719
law 6722
subst 6721 2 1 529 6723
addS 0 1
law 6725
subst 6718 6719 6073 6724 6726
intro 6727
gen 6728
mp 6710 6716 6729
mp 4 6706 6730"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((n0 = 0) → (((n2 * n3) = 0) → (((n6 * n7) = 0) → (((n0 * n1) = 0) → (((n4 * n5) = 0) → (((n8 * n9) = 0) → ((((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9)))))) = (((((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((n0 = 0) → (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n2 * n8) + (n3 * n9)) + ((((n0 * n4) + (n1 * n5)) * n10) + (((n1 * n4) + (n0 * n5)) * n11))) + 0) = ((((n3 * n8) + (n2 * n9)) + ((((n1 * n4) + (n0 * n5)) * n10) + (((n0 * n4) + (n1 * n5)) * n11))) + (Nat.succ 0))) → ((((((n2 * n10) + (n3 * n11)) + ((n4 * n8) + (n5 * n9))) + 0) = ((((n3 * n10) + (n2 * n11)) + ((n5 * n8) + (n4 * n9))) + 0)) → ((n6 + 0) = (n7 + (Nat.succ 0))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n6 + 0) = (n7 + (Nat.succ 0))) → (((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) → ((((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0)) → False)) → False))))))))))))))) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((n0 = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n0 * n1) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9))) + n11) = ((((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9))) + n10)) → (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n6 * n12) + (n7 * n13)) + ((((n0 * n8) + (n1 * n9)) * n14) + (((n1 * n8) + (n0 * n9)) * n15))) + 0) = ((((n7 * n12) + (n6 * n13)) + ((((n1 * n8) + (n0 * n9)) * n14) + (((n0 * n8) + (n1 * n9)) * n15))) + (Nat.succ 0))) → ((((((n6 * n14) + (n7 * n15)) + ((n8 * n12) + (n9 * n13))) + 0) = ((((n7 * n14) + (n6 * n15)) + ((n9 * n12) + (n8 * n13))) + 0)) → ((((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5)))) = (((((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((n0 = 0) → (((n2 * n3) = 0) → (((n6 * n7) = 0) → (((n0 * n1) = 0) → (((n4 * n5) = 0) → (((n8 * n9) = 0) → ((((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9)))))) = (((((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) * (((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9)))) + ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) * (((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((n0 = 0) → (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n2 * n8) + (n3 * n9)) + ((((n0 * n4) + (n1 * n5)) * n10) + (((n1 * n4) + (n0 * n5)) * n11))) + 0) = ((((n3 * n8) + (n2 * n9)) + ((((n1 * n4) + (n0 * n5)) * n10) + (((n0 * n4) + (n1 * n5)) * n11))) + (Nat.succ 0))) → ((((((n2 * n10) + (n3 * n11)) + ((n4 * n8) + (n5 * n9))) + 0) = ((((n3 * n10) + (n2 * n11)) + ((n5 * n8) + (n4 * n9))) + 0)) → ((n6 + 0) = (n7 + (Nat.succ 0))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((n6 + 0) = (n7 + (Nat.succ 0))) → ((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) ∧ (((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((n0 = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n0 * n1) = 0) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((((n1 * n8) + (n0 * n9)) * n8) + (((n0 * n8) + (n1 * n9)) * n9))) + n11) = ((((n7 * n6) + (n6 * n7)) + ((((n0 * n8) + (n1 * n9)) * n8) + (((n1 * n8) + (n0 * n9)) * n9))) + n10)) → (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n6 * n12) + (n7 * n13)) + ((((n0 * n8) + (n1 * n9)) * n14) + (((n1 * n8) + (n0 * n9)) * n15))) + 0) = ((((n7 * n12) + (n6 * n13)) + ((((n1 * n8) + (n0 * n9)) * n14) + (((n0 * n8) + (n1 * n9)) * n15))) + (Nat.succ 0))) → ((((((n6 * n14) + (n7 * n15)) + ((n8 * n12) + (n9 * n13))) + 0) = ((((n7 * n14) + (n6 * n15)) + ((n9 * n12) + (n8 * n13))) + 0)) → ((((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5)))) = (((((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) * (((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9)))) + ((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) * (((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))))) + ((((n0 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n1 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (((n1 * (((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7)))) + (n0 * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))))) * (((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7)))))) + (((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))))))))))))))))))))))))))))))))))) :=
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
