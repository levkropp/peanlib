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
  peanis_table% "v n7
v n6
* 0 1
z
= 2 3
v n5
v n4
* 5 6
= 7 3
v n3
v n2
* 9 10
= 11 3
v n1
v n0
* 13 14
= 15 3
* 5 5
* 6 6
+ 17 18
* 1 9
* 0 10
+ 20 21
* 22 9
* 0 9
* 1 10
+ 24 25
* 26 10
+ 23 27
+ 19 28
+ 29 14
* 6 5
+ 31 7
* 26 9
* 22 10
+ 33 34
+ 32 35
+ 36 13
= 30 37
+ 13 3
s 3
+ 14 40
= 39 41
+ 27 23
+ 19 43
+ 44 3
+ 34 33
+ 32 46
+ 47 40
= 45 48
* 5 10
* 6 9
+ 50 51
* 9 5
* 10 6
+ 53 54
+ 52 55
+ 56 3
* 6 10
* 5 9
+ 58 59
* 10 5
* 9 6
+ 61 62
+ 60 63
+ 64 3
= 57 65
bot
imp 66 67
imp 49 68
imp 69 67
+ 21 20
* 71 9
+ 25 24
* 73 10
+ 72 74
+ 19 75
+ 76 3
* 73 9
* 71 10
+ 78 79
+ 32 80
+ 81 40
= 77 82
+ 59 58
+ 84 63
+ 85 3
+ 51 50
+ 87 55
+ 88 3
= 86 89
imp 90 67
imp 83 91
imp 92 67
imp 93 67
imp 70 94
imp 95 67
imp 42 96
imp 96 42
imp 98 67
imp 97 99
imp 100 67
imp 38 101
imp 16 102
imp 12 103
imp 8 104
imp 4 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
all 113"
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
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n5
+ 75 17
v n4
v n3
+ 77 78
= 76 79
+ 78 1
= 81 18
+ 75 1
+ 77 5
= 83 84
imp 82 85
imp 80 86
all 87
all 88
all 89
all 90
all 91
all 92
+ 5 17
+ 1 78
= 94 95
imp 82 96
all 97
all 98
all 99
all 100
v n7
v n6
* 102 103
= 104 0
* 75 77
= 106 0
* 78 17
= 108 0
= 46 0
* 75 75
* 77 77
+ 111 112
* 103 78
* 102 17
+ 114 115
* 116 78
* 102 78
* 103 17
+ 118 119
* 120 17
+ 117 121
+ 113 122
+ 123 1
* 77 75
+ 125 106
* 120 78
* 116 17
+ 127 128
+ 126 129
+ 130 5
= 124 131
+ 5 0
s 0
+ 1 134
= 133 135
+ 121 117
+ 113 137
+ 138 0
+ 128 127
+ 126 140
+ 141 134
= 139 142
* 75 17
* 77 78
+ 144 145
* 78 75
* 17 77
+ 147 148
+ 146 149
+ 150 0
* 77 17
* 75 78
+ 152 153
* 17 75
* 78 77
+ 155 156
+ 154 157
+ 158 0
= 151 159
bot
imp 160 161
imp 143 162
imp 163 161
+ 115 114
* 165 78
+ 119 118
* 167 17
+ 166 168
+ 113 169
+ 170 0
* 167 78
* 165 17
+ 172 173
+ 126 174
+ 175 134
= 171 176
+ 153 152
+ 178 157
+ 179 0
+ 145 144
+ 181 149
+ 182 0
= 180 183
imp 184 161
imp 177 185
imp 186 161
imp 187 161
imp 164 188
imp 189 161
imp 136 190
imp 190 136
imp 192 161
imp 191 193
imp 194 161
imp 132 195
imp 110 196
imp 109 197
imp 107 198
imp 105 199
all 200
all 201
all 202
all 203
all 204
all 205
all 206
all 207
hyp
intro 209
+ 123 0
+ 130 134
= 211 212
+ 138 130
+ 141 123
= 214 215
* 103 103
+ 217 111
v n8
* 219 77
+ 220 118
* 221 78
* 102 77
* 219 78
+ 223 224
* 225 77
+ 222 226
+ 218 227
* 75 103
* 103 75
+ 229 230
* 221 77
* 225 78
+ 232 233
+ 231 234
+ 228 235
+ 233 232
+ 231 237
+ 226 222
+ 218 239
+ 238 240
= 236 241
+ 240 1
+ 235 134
= 243 244
+ 228 1
+ 238 134
= 246 247
imp 245 248
imp 242 249
* 102 102
+ 251 217
v n9
* 253 75
+ 254 220
* 255 77
* 219 75
* 253 77
+ 257 258
* 259 75
+ 256 260
+ 252 261
* 103 102
+ 263 104
* 255 75
* 259 77
+ 265 266
+ 264 267
+ 262 268
+ 266 265
+ 264 270
+ 260 256
+ 252 272
+ 271 273
= 269 274
+ 273 1
+ 268 5
= 276 277
+ 262 1
+ 271 5
= 279 280
imp 278 281
imp 275 282
all 283
* 219 219
+ 285 251
v n10
* 287 103
+ 288 254
* 289 75
* 253 103
* 287 75
+ 291 292
* 293 103
+ 290 294
+ 286 295
+ 296 17
* 102 219
* 219 102
+ 298 299
* 293 75
* 289 103
+ 301 302
+ 300 303
+ 294 290
+ 286 305
+ 304 306
= 297 307
+ 306 1
= 309 18
+ 296 1
+ 304 5
= 311 312
imp 310 313
imp 308 314
all 315
all 316
* 253 253
+ 318 285
v n11
* 320 102
+ 321 288
* 322 103
* 287 102
* 320 103
+ 324 325
* 326 102
+ 323 327
+ 319 328
+ 329 17
* 219 253
* 253 219
+ 331 332
* 326 103
* 322 102
+ 334 335
+ 333 336
+ 337 78
= 330 338
+ 329 1
+ 337 5
= 340 341
imp 82 342
imp 339 343
all 344
all 345
all 346
* 287 287
+ 348 318
v n12
* 350 219
+ 351 321
* 352 102
* 320 219
* 350 102
+ 354 355
* 356 219
+ 353 357
+ 349 358
+ 359 17
= 360 79
+ 359 1
= 362 84
imp 82 363
imp 361 364
all 365
all 366
all 367
all 368
spec 92 138 209
spec 369 141 370
spec 347 123 371
spec 317 130 372
spec 284 134 373
spec 250 0 374
= 236 1
* 17 103
* 17 377
* 17 102
* 17 379
* 78 103
* 17 381
* 78 102
* 17 383
* 78 381
* 78 383
+ 125 111
+ 125 387
+ 112 388
+ 386 389
+ 385 390
+ 384 391
+ 384 392
+ 382 393
+ 382 394
+ 380 395
+ 378 396
= 1 241
= 241 1
+ 125 125
+ 386 400
+ 382 401
+ 382 402
+ 380 403
+ 112 111
+ 385 405
+ 384 406
+ 384 407
+ 378 408
+ 404 409
* 78 219
* 78 411
* 77 102
* 78 413
* 77 219
* 77 415
+ 229 229
+ 416 417
+ 414 418
+ 414 419
+ 412 420
* 78 415
* 77 413
+ 111 217
+ 423 424
+ 422 425
+ 422 426
+ 386 427
+ 421 428
= 429 1
+ 378 395
+ 380 431
+ 386 1
+ 412 433
+ 412 1
+ 386 435
= 434 436
* 77 253
* 77 438
+ 439 8
+ 439 1
+ 5 441
= 440 442
all 443
spec 34 380 209
spec 444 378 445
spec 437 395 446
+ 403 409
+ 380 448
+ 420 428
+ 412 450
= 451 435
= 450 1
+ 378 394
+ 382 454
+ 414 433
+ 414 1
+ 386 457
= 456 458
* 75 219
* 77 460
+ 461 8
+ 461 1
+ 5 463
= 462 464
all 465
spec 34 382 209
spec 466 378 467
spec 459 394 468
+ 402 409
+ 382 470
+ 419 428
+ 414 472
= 473 457
= 472 1
+ 378 393
+ 382 476
spec 459 393 468
+ 401 409
+ 382 479
+ 418 428
+ 414 481
= 482 457
= 481 1
+ 385 389
+ 384 485
+ 384 486
+ 378 487
+ 386 488
+ 229 217
+ 229 490
+ 111 491
+ 423 492
+ 422 493
+ 422 494
+ 386 495
+ 416 496
= 497 1
+ 386 487
+ 378 499
+ 416 495
+ 386 501
= 502 433
= 501 1
+ 386 486
+ 384 505
+ 416 494
+ 422 507
+ 422 1
= 508 509
= 507 1
+ 386 485
+ 384 512
+ 416 493
+ 422 514
= 515 509
+ 423 1
+ 416 517
+ 416 1
+ 423 519
= 518 520
* 75 253
* 75 522
+ 523 8
+ 523 1
+ 5 525
= 524 526
all 527
spec 34 386 209
spec 528 385 529
spec 521 389 530
refl 513
law 532
subst 516 512 391 531 533
+ 416 509
+ 422 519
= 535 536
spec 528 384 529
spec 537 485 538
subst 511 513 392 534 539
refl 506
law 541
subst 510 505 392 540 542
spec 537 486 538
subst 504 506 393 543 544
refl 500
law 546
subst 503 499 393 545 547
+ 416 433
+ 386 519
= 549 550
spec 528 378 529
spec 551 487 552
subst 498 500 476 548 553
+ 400 409
+ 386 555
+ 417 428
+ 416 557
= 558 519
= 557 1
+ 112 387
+ 385 561
+ 384 562
+ 384 563
+ 378 564
+ 125 565
+ 111 490
+ 423 567
+ 422 568
+ 422 569
+ 386 570
+ 229 571
= 572 1
+ 125 564
+ 378 574
+ 229 570
+ 386 576
= 577 433
= 576 1
+ 125 563
+ 384 580
+ 229 569
+ 422 582
= 583 509
= 582 1
+ 125 562
+ 384 586
+ 229 568
+ 422 588
= 589 509
= 588 1
+ 125 561
+ 385 592
+ 229 567
+ 423 594
= 595 517
+ 111 1
+ 229 597
+ 229 1
+ 111 599
= 598 600
+ 263 8
+ 263 1
+ 5 603
= 602 604
all 605
spec 34 125 209
spec 606 112 607
spec 601 387 608
refl 593
law 610
subst 596 592 389 609 611
+ 229 517
+ 423 599
= 613 614
spec 606 385 607
spec 615 561 616
subst 591 593 485 612 617
refl 587
law 619
subst 590 586 485 618 620
+ 229 509
+ 422 599
= 622 623
spec 606 384 607
spec 624 562 625
subst 585 587 486 621 626
refl 581
law 628
subst 584 580 486 627 629
spec 624 563 625
subst 579 581 487 630 631
refl 575
law 633
subst 578 574 487 632 634
+ 229 433
+ 386 599
= 636 637
spec 606 378 607
spec 638 564 639
subst 573 575 488 635 640
+ 125 409
+ 125 642
+ 229 428
+ 229 644
= 645 599
= 644 1
+ 125 408
+ 378 648
+ 229 427
+ 386 650
= 651 433
= 650 1
+ 125 407
+ 384 654
+ 229 426
+ 422 656
= 657 509
= 656 1
+ 125 406
+ 384 660
+ 229 425
+ 422 662
= 663 509
= 662 1
+ 125 405
+ 385 666
+ 229 424
+ 423 668
= 669 517
spec 601 111 608
refl 667
law 672
subst 670 666 561 671 673
spec 615 405 616
subst 665 667 562 674 675
refl 661
law 677
subst 664 660 562 676 678
spec 624 406 625
subst 659 661 563 679 680
refl 655
law 682
subst 658 654 563 681 683
spec 624 407 625
subst 653 655 564 684 685
refl 649
law 687
subst 652 648 564 686 688
spec 638 408 639
subst 647 649 565 689 690
refl 643
law 692
subst 646 642 565 691 693
+ 417 1
+ 229 599
= 695 696
+ 263 5
+ 698 1
= 699 602
all 700
spec 23 125 209
spec 701 125 702
spec 697 409 703
subst 560 643 566 694 704
subst 560 566 488 641 705
refl 556
law 707
subst 559 555 488 706 708
+ 418 1
+ 416 695
= 710 711
+ 523 5
+ 713 1
= 714 524
all 715
spec 23 386 209
spec 716 400 717
spec 712 409 718
subst 484 556 489 709 719
subst 484 489 476 554 720
refl 480
law 722
subst 483 479 476 721 723
+ 419 1
+ 414 710
= 725 726
+ 461 5
+ 728 1
= 729 462
all 730
spec 23 382 209
spec 731 401 732
spec 727 409 733
subst 475 480 477 724 734
subst 475 477 454 478 735
refl 471
law 737
subst 474 470 454 736 738
+ 420 1
+ 414 725
= 740 741
spec 731 402 732
spec 742 409 743
subst 453 471 455 739 744
subst 453 455 431 469 745
refl 449
law 747
subst 452 448 431 746 748
+ 421 1
+ 412 740
= 750 751
+ 439 5
+ 753 1
= 754 440
all 755
spec 23 380 209
spec 756 403 757
spec 752 409 758
subst 430 449 432 749 759
subst 430 432 397 447 760
+ 404 123
+ 421 240
= 763 750
= 240 1
+ 384 385
+ 384 766
+ 378 767
+ 405 768
+ 422 423
+ 422 770
+ 386 771
+ 424 772
= 773 1
+ 385 111
+ 384 775
+ 384 776
+ 378 777
+ 112 778
+ 423 217
+ 422 780
+ 422 781
+ 386 782
+ 111 783
= 784 1
+ 112 777
+ 378 786
+ 111 782
+ 386 788
= 789 433
= 788 1
+ 112 776
+ 384 792
+ 111 781
+ 422 794
= 795 509
= 794 1
+ 112 775
+ 384 798
+ 111 780
+ 422 800
= 801 509
+ 111 517
+ 423 597
= 803 804
+ 217 8
+ 217 1
+ 5 807
= 806 808
all 809
spec 34 112 209
spec 810 385 811
spec 805 111 812
refl 799
law 814
subst 802 798 406 813 815
+ 111 509
+ 422 597
= 817 818
spec 810 384 811
spec 819 775 820
subst 797 799 407 816 821
refl 793
law 823
subst 796 792 407 822 824
spec 819 776 820
subst 791 793 408 825 826
refl 787
law 828
subst 790 786 408 827 829
+ 111 433
+ 386 597
= 831 832
spec 810 378 811
spec 833 777 834
subst 785 787 409 830 835
+ 111 768
+ 112 837
+ 217 772
+ 111 839
= 840 597
= 839 1
+ 111 767
+ 378 843
+ 217 771
+ 386 845
= 846 433
= 845 1
+ 111 766
+ 384 849
+ 217 770
+ 422 851
= 852 509
= 851 1
+ 111 385
+ 384 855
+ 217 423
+ 422 857
= 858 509
+ 1 217
= 807 860
spec 15 111 209
spec 861 385 862
refl 856
law 864
subst 859 855 775 863 865
+ 217 509
+ 422 807
= 867 868
+ 251 8
+ 251 1
+ 5 871
= 870 872
all 873
spec 34 111 209
spec 874 384 875
spec 869 385 876
subst 854 856 776 866 877
refl 850
law 879
subst 853 849 776 878 880
spec 869 766 876
subst 848 850 777 881 882
refl 844
law 884
subst 847 843 777 883 885
+ 217 433
+ 386 807
= 887 888
spec 874 378 875
spec 889 767 890
subst 842 844 778 886 891
refl 838
law 893
subst 841 837 778 892 894
+ 424 1
+ 111 807
= 896 897
+ 217 5
+ 899 1
= 900 806
all 901
spec 23 112 209
spec 902 111 903
spec 898 768 904
subst 774 838 779 895 905
subst 774 779 409 836 906
+ 405 122
+ 424 239
= 909 896
= 239 1
+ 378 384
+ 766 912
+ 386 422
+ 770 914
= 915 1
+ 378 766
+ 384 917
+ 422 433
+ 386 509
= 919 920
* 77 522
+ 922 8
+ 922 1
+ 5 924
= 923 925
all 926
spec 34 384 209
spec 927 378 928
spec 921 766 929
+ 385 912
+ 384 931
+ 423 914
+ 422 933
= 934 509
= 933 1
+ 385 384
+ 378 937
+ 423 422
+ 386 939
= 940 433
+ 1 423
= 517 942
spec 15 385 209
spec 943 384 944
refl 938
law 946
subst 941 937 766 945 947
+ 423 433
+ 386 517
= 949 950
* 75 460
+ 952 8
+ 952 1
+ 5 954
= 953 955
all 956
spec 34 385 209
spec 957 378 958
spec 951 384 959
subst 936 938 917 948 960
refl 932
law 962
subst 935 931 917 961 963
+ 770 1
+ 422 517
= 965 966
+ 922 5
+ 968 1
= 969 923
all 970
spec 23 384 209
spec 971 385 972
spec 967 912 973
subst 916 932 918 964 974
subst 916 918 768 930 975
+ 766 121
+ 770 222
= 978 965
= 222 1
+ 377 383
* 981 17
+ 383 415
* 983 78
= 984 1
* 377 17
* 383 17
+ 986 987
* 383 78
* 415 78
+ 989 990
= 991 1
+ 378 987
+ 386 990
= 994 433
= 990 1
* 78 379
* 77 411
= 998 1
* 17 78
* 1000 102
* 156 1
* 77 1
* 78 1003
= 1002 1004
* 77 5
* 1006 1
* 77 46
= 1007 1008
all 1009
spec 73 17 209
spec 1010 78 1011
spec 1005 102 1012
* 108 102
* 145 219
* 1 219
= 1015 1016
* 1 77
= 1003 1018
spec 53 78 209
spec 1019 17 1020
refl 1014
law 1022
subst 1017 108 1000 1021 1023
= 1 1015
* 145 1
* 78 1
* 77 1027
= 1026 1028
* 75 5
* 1030 1
* 75 46
= 1031 1032
all 1033
spec 73 78 209
spec 1034 17 1035
spec 1029 102 1036
subst 1025 1014 997 1037 1023
subst 999 1014 1001 1024 1038
subst 999 1001 384 1013 1039
* 78 115
* 77 224
= 1042 1003
* 219 1
= 1044 1016
spec 53 102 209
spec 1045 17 1046
refl 1041
law 1048
subst 1043 115 379 1047 1049
* 415 1
* 77 1044
= 1051 1052
spec 1034 102 1035
spec 1053 17 1054
subst 996 1041 997 1050 1055
subst 996 997 384 1040 1056
refl 993
law 1058
subst 995 987 384 1057 1059
+ 1 990
= 991 1061
= 989 1
* 17 119
* 78 118
= 1065 1027
* 102 1
* 1 102
= 1067 1068
spec 53 103 209
spec 1069 17 1070
refl 1064
law 1072
subst 1066 119 377 1071 1073
* 383 1
* 78 1067
= 1075 1076
spec 1010 103 1011
spec 1077 17 1078
subst 1063 1064 378 1074 1079
refl 988
law 1081
subst 1062 986 378 1080 1082
subst 992 993 912 1060 1083
* 983 1
+ 1075 1051
= 1085 1086
+ 415 5
* 1088 1
+ 1051 46
= 1089 1090
all 1091
spec 67 377 209
spec 1092 383 1093
spec 1087 17 1094
subst 985 988 912 1084 1095
* 1 78
= 222 1097
= 221 1
+ 383 377
+ 415 1
+ 1 415
= 1101 1102
spec 15 383 209
spec 1103 377 1104
+ 383 119
+ 415 118
= 1107 1101
refl 1106
law 1109
subst 1108 119 377 1071 1110
+ 1 118
= 221 1112
spec 1045 78 1046
refl 120
law 1115
subst 1113 118 383 1114 1116
subst 1099 1106 1100 1111 1117
subst 1099 1100 981 1105 1118
refl 121
law 1120
subst 1098 120 981 1119 1121
subst 980 982 912 1096 1122
refl 977
law 1124
subst 979 121 912 1123 1125
+ 1 222
= 239 1127
= 226 1
+ 379 381
* 1130 78
+ 411 413
* 1132 77
= 1133 1
* 379 78
* 381 78
+ 1135 1136
* 411 77
* 413 77
+ 1138 1139
= 1140 1
+ 384 1136
+ 422 1139
= 1143 509
= 1139 1
* 78 114
* 77 223
= 1147 1003
spec 1069 78 1070
refl 1146
law 1150
subst 1148 114 381 1149 1151
* 413 1
* 77 1067
= 1153 1154
spec 1034 103 1035
spec 1155 78 1156
subst 1145 1146 385 1152 1157
refl 1142
law 1159
subst 1144 1136 385 1158 1160
+ 1 1139
= 1140 1162
= 1138 1
* 17 118
* 78 220
= 1166 1027
refl 1165
law 1168
subst 1167 118 383 1114 1169
* 411 1
* 78 1044
= 1171 1172
spec 1010 102 1011
spec 1173 78 1174
subst 1164 1165 384 1170 1175
refl 1137
law 1177
subst 1163 1135 384 1176 1178
subst 1141 1142 766 1161 1179
* 1132 1
+ 1171 1153
= 1181 1182
+ 438 5
* 1184 1
* 438 1
+ 1186 46
= 1185 1187
all 1188
spec 67 379 209
spec 1189 381 1190
spec 1183 78 1191
subst 1134 1137 766 1180 1192
= 226 1018
= 225 1
+ 381 379
+ 413 1
+ 1 413
= 1197 1198
spec 15 381 209
spec 1199 379 1200
+ 381 115
+ 413 224
= 1203 1197
refl 1202
law 1205
subst 1204 115 379 1047 1206
+ 1 224
= 225 1208
refl 116
law 1210
subst 1209 114 381 1149 1211
subst 1195 1202 1196 1207 1212
subst 1195 1196 1130 1201 1213
refl 117
law 1215
subst 1194 116 1130 1214 1216
subst 1129 1131 766 1193 1217
refl 122
law 1219
subst 1128 117 766 1218 1220
subst 911 977 913 1126 1221
subst 911 913 768 976 1222
refl 908
law 1224
subst 910 122 768 1223 1225
+ 1 239
= 240 1227
spec 861 112 862
refl 123
law 1230
subst 1228 113 405 1229 1231
subst 765 908 769 1226 1232
subst 765 769 409 907 1233
refl 762
law 1235
subst 764 123 409 1234 1236
+ 1 240
= 241 1238
= 238 1
+ 382 386
+ 382 1241
+ 380 1242
+ 400 1243
+ 414 416
+ 414 1245
+ 412 1246
+ 417 1247
= 1248 1
+ 386 125
+ 382 1250
+ 382 1251
+ 380 1252
+ 125 1253
+ 416 229
+ 414 1255
+ 414 1256
+ 412 1257
+ 229 1258
= 1259 1
+ 125 1252
+ 380 1261
+ 229 1257
+ 412 1263
= 1264 435
= 1263 1
+ 125 1251
+ 382 1267
+ 229 1256
+ 414 1269
= 1270 457
= 1269 1
+ 125 1250
+ 382 1273
+ 229 1255
+ 414 1275
= 1276 457
+ 229 519
+ 416 599
= 1278 1279
spec 606 386 607
spec 1280 125 1281
refl 1274
law 1283
subst 1277 1273 401 1282 1284
+ 229 457
+ 414 599
= 1286 1287
spec 606 382 607
spec 1288 1250 1289
subst 1272 1274 402 1285 1290
refl 1268
law 1292
subst 1271 1267 402 1291 1293
spec 1288 1251 1289
subst 1266 1268 403 1294 1295
refl 1262
law 1297
subst 1265 1261 403 1296 1298
+ 229 435
+ 412 599
= 1300 1301
spec 606 380 607
spec 1302 1252 1303
subst 1260 1262 404 1299 1304
+ 125 1243
+ 125 1306
+ 229 1247
+ 229 1308
= 1309 599
= 1308 1
+ 125 1242
+ 380 1312
+ 229 1246
+ 412 1314
= 1315 435
= 1314 1
+ 125 1241
+ 382 1318
+ 229 1245
+ 414 1320
= 1321 457
= 1320 1
+ 125 386
+ 382 1324
+ 229 416
+ 414 1326
= 1327 457
+ 1 229
= 599 1329
spec 15 125 209
spec 1330 386 1331
refl 1325
law 1333
subst 1328 1324 1250 1332 1334
spec 1288 386 1289
subst 1323 1325 1251 1335 1336
refl 1319
law 1338
subst 1322 1318 1251 1337 1339
spec 1288 1241 1289
subst 1317 1319 1252 1340 1341
refl 1313
law 1343
subst 1316 1312 1252 1342 1344
spec 1302 1242 1303
subst 1311 1313 1253 1345 1346
refl 1307
law 1348
subst 1310 1306 1253 1347 1349
spec 697 1243 703
subst 1249 1307 1254 1350 1351
subst 1249 1254 404 1305 1352
+ 400 140
+ 417 237
= 1355 695
= 237 1
+ 380 382
+ 1358 1241
+ 412 414
+ 1360 1
+ 412 457
= 1361 1362
spec 756 382 757
spec 1363 1241 1364
+ 1358 127
+ 1360 232
= 1367 1361
= 232 1
* 981 78
* 983 77
= 1371 1
* 377 78
+ 1373 989
* 383 77
* 415 77
+ 1375 1376
= 1377 1
+ 382 989
+ 414 1376
= 1380 457
= 1376 1
* 77 220
= 1383 1003
refl 1065
law 1385
subst 1384 118 383 1114 1386
spec 1053 78 1054
subst 1382 1065 386 1387 1388
refl 1379
law 1390
subst 1381 989 386 1389 1391
+ 1 1376
= 1377 1393
= 1375 1
* 17 114
* 78 223
= 1397 1027
refl 1396
law 1399
subst 1398 114 381 1149 1400
spec 1077 78 1078
subst 1395 1396 382 1401 1402
refl 1374
law 1404
subst 1394 1373 382 1403 1405
subst 1378 1379 1241 1392 1406
spec 1087 78 1094
subst 1372 1374 1241 1407 1408
= 232 1018
refl 127
law 1411
subst 1410 120 981 1119 1412
subst 1369 1370 1241 1409 1413
refl 1366
law 1415
subst 1368 127 1241 1414 1416
+ 1 232
= 237 1418
= 233 1
* 1130 17
* 1132 78
= 1422 1
* 379 17
* 381 17
+ 1424 1425
* 411 78
* 413 78
+ 1427 1428
= 1429 1
+ 380 1425
+ 412 1428
= 1432 435
= 1428 1
* 78 377
* 77 383
= 1436 1
* 1000 103
spec 1005 103 1012
* 108 103
* 145 102
= 1441 1068
refl 1440
law 1443
subst 1442 108 1000 1021 1444
= 1 1441
spec 1029 103 1036
subst 1446 1440 1435 1447 1444
subst 1437 1440 1438 1445 1448
subst 1437 1438 382 1439 1449
* 78 119
* 77 118
= 1452 1003
refl 1451
law 1454
subst 1453 119 377 1071 1455
spec 1155 17 1156
subst 1434 1451 1435 1456 1457
subst 1434 1435 382 1450 1458
refl 1431
law 1460
subst 1433 1425 382 1459 1461
+ 1 1428
= 1429 1463
= 1427 1
* 17 115
* 78 224
= 1467 1027
refl 1466
law 1469
subst 1468 115 379 1047 1470
spec 1173 17 1174
subst 1465 1466 380 1471 1472
refl 1426
law 1474
subst 1464 1424 380 1473 1475
subst 1430 1431 1358 1462 1476
spec 1183 17 1191
subst 1423 1426 1358 1477 1478
= 233 1097
refl 128
law 1481
subst 1480 116 1130 1214 1482
subst 1420 1421 1358 1479 1483
refl 140
law 1485
subst 1419 128 1358 1484 1486
subst 1357 1366 1359 1417 1487
subst 1357 1359 1243 1365 1488
refl 1354
law 1490
subst 1356 140 1243 1489 1491
+ 1 237
= 238 1493
= 231 599
* 103 1
* 1 103
= 1496 1497
spec 53 75 209
spec 1498 77 1499
refl 126
law 1501
subst 1495 106 125 1500 1502
refl 141
law 1504
subst 1494 126 400 1503 1505
subst 1240 1354 1244 1492 1506
subst 1240 1244 404 1353 1507
refl 215
law 1509
subst 1239 141 404 1508 1510
subst 399 762 410 1237 1511
subst 399 410 397 761 1512
subst 398 215 397 1513 1510
+ 409 404
+ 428 421
= 1516 1
+ 408 404
+ 378 1518
+ 427 421
+ 386 1520
= 1521 433
= 1520 1
+ 382 392
+ 382 1524
+ 380 1525
+ 384 1526
+ 416 492
+ 423 1528
+ 422 1529
+ 414 1530
+ 414 1531
+ 412 1532
+ 422 1533
= 1534 1
+ 384 1525
+ 380 1536
+ 422 1532
+ 412 1538
= 1539 435
= 1538 1
+ 384 1524
+ 382 1542
+ 422 1531
+ 414 1544
= 1545 457
+ 422 457
+ 414 509
= 1547 1548
spec 927 382 928
spec 1549 392 1550
refl 1543
law 1552
subst 1546 1542 394 1551 1553
spec 1549 1524 1550
subst 1541 1543 395 1554 1555
refl 1537
law 1557
subst 1540 1536 395 1556 1558
+ 422 435
+ 412 509
= 1560 1561
spec 927 380 928
spec 1562 1525 1563
subst 1535 1537 396 1559 1564
+ 407 404
+ 384 1566
+ 426 421
+ 422 1568
= 1569 509
= 1568 1
+ 382 391
+ 382 1572
+ 380 1573
+ 384 1574
+ 414 1529
+ 414 1576
+ 412 1577
+ 422 1578
= 1579 1
+ 384 1573
+ 380 1581
+ 422 1577
+ 412 1583
= 1584 435
= 1583 1
+ 384 1572
+ 382 1587
+ 422 1576
+ 414 1589
= 1590 457
spec 1549 391 1550
refl 1588
law 1593
subst 1591 1587 1524 1592 1594
spec 1549 1572 1550
subst 1586 1588 1525 1595 1596
refl 1582
law 1598
subst 1585 1581 1525 1597 1599
spec 1562 1573 1563
subst 1580 1582 1526 1600 1601
+ 406 404
+ 384 1603
+ 425 421
+ 422 1605
= 1606 509
= 1605 1
+ 382 390
+ 382 1609
+ 380 1610
+ 385 1611
+ 414 1528
+ 414 1613
+ 412 1614
+ 423 1615
= 1616 1
+ 385 1610
+ 380 1618
+ 423 1614
+ 412 1620
= 1621 435
= 1620 1
+ 385 1609
+ 382 1624
+ 423 1613
+ 414 1626
= 1627 457
+ 423 457
+ 414 517
= 1629 1630
spec 957 382 958
spec 1631 390 1632
refl 1625
law 1634
subst 1628 1624 1572 1633 1635
spec 1631 1609 1632
subst 1623 1625 1573 1636 1637
refl 1619
law 1639
subst 1622 1618 1573 1638 1640
+ 423 435
+ 412 517
= 1642 1643
spec 957 380 958
spec 1644 1610 1645
subst 1617 1619 1574 1641 1646
+ 405 404
+ 385 1648
+ 424 421
+ 423 1650
= 1651 517
= 1650 1
+ 386 388
+ 382 1654
+ 382 1655
+ 380 1656
+ 112 1657
+ 416 491
+ 414 1659
+ 414 1660
+ 412 1661
+ 111 1662
= 1663 1
+ 112 1656
+ 380 1665
+ 111 1661
+ 412 1667
= 1668 435
= 1667 1
+ 112 1655
+ 382 1671
+ 111 1660
+ 414 1673
= 1674 457
= 1673 1
+ 112 1654
+ 382 1677
+ 111 1659
+ 414 1679
= 1680 457
+ 111 519
+ 416 597
= 1682 1683
spec 810 386 811
spec 1684 388 1685
refl 1678
law 1687
subst 1681 1677 390 1686 1688
+ 111 457
+ 414 597
= 1690 1691
spec 810 382 811
spec 1692 1654 1693
subst 1676 1678 1609 1689 1694
refl 1672
law 1696
subst 1675 1671 1609 1695 1697
spec 1692 1655 1693
subst 1670 1672 1610 1698 1699
refl 1666
law 1701
subst 1669 1665 1610 1700 1702
+ 111 435
+ 412 597
= 1704 1705
spec 810 380 811
spec 1706 1656 1707
subst 1664 1666 1611 1703 1708
+ 111 404
+ 112 1710
+ 217 421
+ 111 1712
= 1713 597
= 1712 1
+ 111 403
+ 380 1716
+ 217 420
+ 412 1718
= 1719 435
= 1718 1
+ 111 402
+ 382 1722
+ 217 419
+ 414 1724
= 1725 457
= 1724 1
+ 111 401
+ 382 1728
+ 217 418
+ 414 1730
= 1731 457
= 1730 1
+ 111 400
+ 386 1734
+ 217 417
+ 416 1736
= 1737 519
= 1736 1
+ 111 125
+ 125 1740
+ 217 229
+ 229 1742
= 1743 599
spec 861 125 862
refl 1741
law 1746
subst 1744 1740 387 1745 1747
+ 217 599
+ 229 807
= 1749 1750
spec 874 125 875
spec 1751 125 1752
subst 1739 1741 388 1748 1753
refl 1735
law 1755
subst 1738 1734 388 1754 1756
+ 217 519
+ 416 807
= 1758 1759
spec 874 386 875
spec 1760 400 1761
subst 1733 1735 1654 1757 1762
refl 1729
law 1764
subst 1732 1728 1654 1763 1765
+ 217 457
+ 414 807
= 1767 1768
spec 874 382 875
spec 1769 401 1770
subst 1727 1729 1655 1766 1771
refl 1723
law 1773
subst 1726 1722 1655 1772 1774
spec 1769 402 1770
subst 1721 1723 1656 1775 1776
refl 1717
law 1778
subst 1720 1716 1656 1777 1779
+ 217 435
+ 412 807
= 1781 1782
spec 874 380 875
spec 1783 403 1784
subst 1715 1717 1657 1780 1785
refl 1711
law 1787
subst 1714 1710 1657 1786 1788
spec 898 404 904
subst 1653 1711 1658 1789 1790
subst 1653 1658 1611 1709 1791
refl 1649
law 1793
subst 1652 1648 1611 1792 1794
+ 425 1
+ 423 896
= 1796 1797
+ 952 5
+ 1799 1
= 1800 953
all 1801
spec 23 385 209
spec 1802 405 1803
spec 1798 404 1804
subst 1608 1649 1612 1795 1805
subst 1608 1612 1574 1647 1806
refl 1604
law 1808
subst 1607 1603 1574 1807 1809
+ 426 1
+ 422 1796
= 1811 1812
spec 971 406 972
spec 1813 404 1814
subst 1571 1604 1575 1810 1815
subst 1571 1575 1526 1602 1816
refl 1567
law 1818
subst 1570 1566 1526 1817 1819
+ 427 1
+ 422 1811
= 1821 1822
spec 971 407 972
spec 1823 404 1824
subst 1523 1567 1527 1820 1825
subst 1523 1527 396 1565 1826
refl 1519
law 1828
subst 1522 1518 396 1827 1829
+ 428 1
+ 386 1821
= 1831 1832
+ 416 5
+ 1834 1
+ 416 8
= 1835 1836
all 1837
spec 23 378 209
spec 1838 408 1839
spec 1833 404 1840
subst 1517 1519 397 1830 1841
+ 409 130
+ 428 235
= 1844 1831
= 235 1
+ 400 129
+ 417 234
= 1848 695
= 234 1
+ 1241 1358
+ 1245 1360
= 1852 1
+ 380 1241
+ 382 1854
+ 414 435
= 1856 1362
spec 466 380 467
spec 1857 1241 1858
+ 386 1358
+ 382 1860
+ 416 1360
+ 414 1862
= 1863 457
= 1862 1
+ 386 382
+ 380 1866
+ 416 414
+ 412 1868
= 1869 435
+ 1 416
= 519 1871
spec 15 386 209
spec 1872 382 1873
refl 1867
law 1875
subst 1870 1866 1241 1874 1876
+ 416 435
+ 412 519
= 1878 1879
spec 528 380 529
spec 1880 382 1881
subst 1865 1867 1854 1877 1882
refl 1861
law 1884
subst 1864 1860 1854 1883 1885
+ 1245 1
+ 414 519
= 1887 1888
spec 731 386 732
spec 1889 1358 1890
subst 1853 1861 1855 1886 1891
subst 1853 1855 1243 1859 1892
+ 1241 128
+ 1245 233
= 1895 1887
refl 1894
law 1897
subst 1896 128 1358 1484 1898
+ 1 233
= 234 1900
refl 129
law 1902
subst 1901 127 1241 1414 1903
subst 1850 1894 1851 1899 1904
subst 1850 1851 1243 1893 1905
refl 1847
law 1907
subst 1849 129 1243 1906 1908
+ 1 234
= 235 1910
refl 130
law 1912
subst 1911 126 400 1503 1913
subst 1846 1847 1244 1909 1914
subst 1846 1244 404 1353 1915
refl 1843
law 1917
subst 1845 130 404 1916 1918
+ 1 235
= 236 1920
= 228 1
+ 405 137
+ 424 227
= 1924 896
= 227 1
+ 912 766
+ 914 1
= 1928 920
spec 1838 384 1839
spec 1929 766 1930
+ 912 117
+ 914 226
= 1933 1928
refl 1932
law 1935
subst 1934 117 766 1218 1936
+ 1 226
= 227 1938
refl 137
law 1940
subst 1939 121 912 1123 1941
subst 1926 1932 1927 1937 1942
subst 1926 1927 768 1931 1943
refl 1923
law 1945
subst 1925 137 768 1944 1946
+ 1 227
= 228 1948
refl 138
law 1950
subst 1949 113 405 1229 1951
subst 1922 1923 769 1947 1952
subst 1922 769 409 907 1953
refl 214
law 1955
subst 1921 138 409 1954 1956
subst 376 1843 1515 1919 1957
subst 376 1515 397 1842 1958
subst 376 397 215 1514 1959
mp 216 375 1960
+ 240 5
+ 235 17
= 1962 1963
+ 5 134
= 25 1965
imp 1966 245
imp 1964 1967
+ 273 17
+ 268 78
= 1969 1970
imp 82 278
imp 1971 1972
all 1973
+ 306 17
+ 302 301
+ 300 1976
+ 1977 77
= 1975 1978
+ 77 1
= 1980 18
+ 1977 5
= 309 1982
imp 1981 1983
imp 1979 1984
all 1985
all 1986
+ 327 323
+ 319 1988
+ 1989 17
+ 335 334
+ 333 1991
+ 1992 78
= 1990 1993
+ 1989 1
+ 1992 5
= 1995 1996
imp 82 1997
imp 1994 1998
all 1999
all 2000
all 2001
+ 357 353
+ 349 2003
+ 2004 17
= 2005 79
+ 2004 1
= 2007 84
imp 82 2008
imp 2006 2009
all 2010
all 2011
all 2012
all 2013
spec 92 123 209
spec 2014 130 2015
spec 2002 5 2016
spec 1987 1 2017
spec 1974 134 2018
spec 1968 0 2019
mp 132 2020 209
mp 136 2021 209
mp 213 1961 2022
mp 143 209 2023
+ 114 106
* 77 103
+ 2026 147
+ 2025 2027
+ 2028 0
= 2029 1
+ 156 147
+ 155 2031
+ 148 2032
* 103 77
+ 153 2034
+ 381 125
+ 2035 2036
+ 2037 0
= 1 2038
= 2038 1
+ 2033 0
add0 2033
law 2042
+ 1 0
= 2038 2044
= 2037 1
+ 148 147
+ 2047 157
+ 147 2026
+ 2049 2036
= 2050 1
+ 147 157
+ 148 2052
+ 2026 2036
+ 147 2054
+ 147 1
= 2055 2056
= 2054 1
+ 147 156
+ 155 2059
+ 2026 125
+ 381 2061
+ 381 1
= 2062 2063
+ 2026 1
+ 1 2026
= 2065 2066
spec 15 147 209
spec 2067 156 2068
refl 2060
law 2070
subst 2064 2059 2031 2069 2071
+ 2026 2063
+ 381 2065
= 2073 2074
* 75 102
+ 2076 8
+ 2076 1
+ 5 2078
= 2077 2079
all 2080
spec 34 147 209
spec 2081 155 2082
spec 2075 156 2083
subst 2058 2060 2032 2072 2084
refl 2053
law 2086
subst 2057 2052 2032 2085 2087
+ 2049 1
+ 147 2065
= 2089 2090
+ 2026 5
+ 2092 1
+ 2026 8
= 2093 2094
all 2095
spec 23 148 209
spec 2096 147 2097
spec 2091 157 2098
subst 2051 2053 2033 2088 2099
+ 1 2036
= 2037 2101
= 2035 1
+ 148 153
+ 147 2034
= 2105 2056
spec 1498 78 1499
refl 2104
law 2108
subst 2106 153 147 2107 2109
+ 1 2034
= 2035 2111
* 75 1
* 1 75
= 2113 2114
spec 53 77 209
spec 2115 17 2116
refl 154
law 2118
subst 2112 152 148 2117 2119
subst 2103 2104 2047 2110 2120
refl 158
law 2122
subst 2102 154 2047 2121 2123
subst 2046 2048 2033 2100 2124
refl 159
law 2126
subst 2045 158 2033 2125 2127
subst 2040 2041 2033 2043 2128
subst 2039 159 2033 2129 2127
= 2029 2044
= 2028 1
+ 157 2047
+ 2036 2049
= 2134 1
+ 148 2031
+ 155 2136
+ 381 2056
+ 147 2063
= 2138 2139
+ 413 8
+ 5 1197
= 2141 2142
all 2143
spec 34 155 209
spec 2144 148 2145
spec 2140 2031 2146
+ 156 2047
+ 155 2148
+ 125 2049
+ 381 2150
= 2151 2063
+ 125 2056
+ 125 1
+ 147 2154
= 2153 2155
+ 229 8
+ 5 599
= 2157 2158
all 2159
spec 34 156 209
spec 2160 148 2161
spec 2156 147 2162
refl 2149
law 2164
subst 2152 2148 2136 2163 2165
+ 2036 1
+ 381 2154
= 2167 2168
+ 413 5
+ 2170 1
= 2171 2141
all 2172
spec 23 155 209
spec 2173 156 2174
spec 2169 2047 2175
subst 2135 2149 2137 2166 2176
subst 2135 2137 2033 2147 2177
+ 157 149
+ 2036 2027
= 2180 2167
spec 2067 148 2068
refl 2179
law 2183
subst 2181 149 2047 2182 2184
+ 1 2027
= 2028 2186
= 2025 1
+ 155 145
+ 381 106
= 2190 2063
spec 2115 78 2116
refl 2189
law 2193
subst 2191 145 156 2192 2194
+ 1 106
= 2025 2196
spec 1498 17 1499
refl 146
law 2199
subst 2197 144 155 2198 2200
subst 2188 2189 157 2195 2201
refl 150
law 2203
subst 2187 146 157 2202 2204
subst 2132 2179 2133 2185 2205
subst 2132 2133 2033 2178 2206
refl 151
law 2208
subst 2131 150 2033 2207 2209
subst 2030 2041 2033 2043 2210
subst 2030 2033 159 2130 2211
mp 160 2024 2212
intro 2213
mp 164 209 2214
+ 170 130
+ 175 123
= 2216 2217
+ 224 223
* 2219 77
+ 118 220
* 2221 78
+ 2220 2222
+ 218 2223
+ 2224 235
* 2221 77
* 2219 78
+ 2226 2227
+ 231 2228
+ 2229 240
= 2225 2230
+ 2224 1
+ 2229 134
= 2232 2233
imp 245 2234
imp 2231 2235
+ 258 257
* 2237 75
+ 220 254
* 2239 77
+ 2238 2240
+ 252 2241
+ 2242 268
* 2239 75
* 2237 77
+ 2244 2245
+ 264 2246
+ 2247 273
= 2243 2248
+ 2242 1
+ 2247 5
= 2250 2251
imp 278 2252
imp 2249 2253
all 2254
+ 292 291
* 2256 103
+ 254 288
* 2258 75
+ 2257 2259
+ 286 2260
+ 2261 17
* 2258 103
* 2256 75
+ 2263 2264
+ 300 2265
+ 2266 306
= 2262 2267
+ 2261 1
+ 2266 5
= 2269 2270
imp 310 2271
imp 2268 2272
all 2273
all 2274
+ 325 324
* 2276 102
+ 288 321
* 2278 103
+ 2277 2279
+ 319 2280
+ 2281 17
* 2278 102
* 2276 103
+ 2283 2284
+ 333 2285
+ 2286 78
= 2282 2287
+ 2281 1
+ 2286 5
= 2289 2290
imp 82 2291
imp 2288 2292
all 2293
all 2294
all 2295
+ 355 354
* 2297 219
+ 321 351
* 2299 102
+ 2298 2300
+ 349 2301
+ 2302 17
= 2303 79
+ 2302 1
= 2305 84
imp 82 2306
imp 2304 2307
all 2308
all 2309
all 2310
all 2311
spec 92 170 209
spec 2312 175 2313
spec 2296 123 2314
spec 2275 130 2315
spec 2255 134 2316
spec 2236 0 2317
= 2225 1
= 1 2230
= 2230 1
= 2230 1238
= 2229 1
+ 400 174
+ 417 2228
= 2325 695
= 2228 1
+ 1241 173
+ 1245 2227
= 2329 1887
= 2227 1
= 2227 1097
= 2219 1
+ 379 114
+ 411 223
+ 411 1
= 2335 2336
refl 2334
law 2338
subst 2337 114 381 1149 2339
+ 1 223
= 2219 2341
refl 165
law 2343
subst 2342 115 379 1047 2344
subst 2333 2334 1130 2340 2345
refl 173
law 2347
subst 2332 165 1130 2346 2348
subst 2331 1421 1358 1479 2349
refl 2328
law 2351
subst 2330 173 1358 2350 2352
+ 1 2227
= 2228 2354
= 2226 1
= 2226 1018
= 2221 1
+ 377 118
+ 383 220
+ 383 1
= 2360 2361
refl 2359
law 2363
subst 2362 118 383 1114 2364
+ 1 220
= 2221 2366
refl 167
law 2368
subst 2367 119 377 1071 2369
subst 2358 2359 981 2365 2370
refl 172
law 2372
subst 2357 167 981 2371 2373
subst 2356 1370 1241 1409 2374
refl 174
law 2376
subst 2355 172 1241 2375 2377
subst 2327 2328 1851 2353 2378
subst 2327 1851 1243 1893 2379
refl 2324
law 2381
subst 2326 174 1243 2380 2382
+ 1 2228
= 2229 2384
refl 175
law 2386
subst 2385 126 400 1503 2387
subst 2323 2324 1244 2383 2388
subst 2323 1244 404 1353 2389
refl 2217
law 2391
subst 2322 175 404 2390 2392
subst 2321 762 410 1237 2393
subst 2321 410 397 761 2394
subst 2320 2217 397 2395 2392
= 2225 1920
= 2224 1
+ 405 169
+ 424 2223
= 2400 896
= 2223 1
+ 766 168
+ 770 2222
= 2404 965
= 2222 1
= 2222 1097
refl 168
law 2408
subst 2407 167 981 2371 2409
subst 2406 982 912 1096 2410
refl 2403
law 2412
subst 2405 168 912 2411 2413
+ 1 2222
= 2223 2415
= 2220 1
= 2220 1018
refl 166
law 2419
subst 2418 165 1130 2346 2420
subst 2417 1131 766 1193 2421
refl 169
law 2423
subst 2416 166 766 2422 2424
subst 2402 2403 913 2414 2425
subst 2402 913 768 976 2426
refl 2399
law 2428
subst 2401 169 768 2427 2429
+ 1 2223
= 2224 2431
refl 170
law 2433
subst 2432 113 405 1229 2434
subst 2398 2399 769 2430 2435
subst 2398 769 409 907 2436
refl 2216
law 2438
subst 2397 170 409 2437 2439
subst 2319 1843 1515 1919 2440
subst 2319 1515 397 1842 2441
subst 2319 397 2217 2396 2442
mp 2218 2318 2443
mp 213 2444 2022
mp 177 209 2445
+ 2034 153
+ 2447 2036
+ 2448 0
= 2449 1
+ 106 114
+ 2451 2027
+ 2452 0
= 1 2453
= 2453 1
= 2453 2044
= 2452 1
= 2452 2186
= 2451 1
+ 156 155
+ 1 125
= 2154 2461
spec 15 156 209
spec 2462 155 2463
+ 156 144
+ 125 114
= 2466 2154
refl 2465
law 2468
subst 2467 144 155 2198 2469
+ 1 114
= 2451 2471
refl 181
law 2473
subst 2472 145 156 2192 2474
subst 2459 2465 2460 2470 2475
subst 2459 2460 157 2464 2476
refl 182
law 2478
subst 2458 181 157 2477 2479
subst 2457 2179 2133 2185 2480
subst 2457 2133 2033 2178 2481
refl 183
law 2483
subst 2456 182 2033 2482 2484
subst 2455 2041 2033 2043 2485
subst 2454 183 2033 2486 2484
= 2449 2044
= 2448 1
= 2448 2101
= 2447 1
+ 147 152
+ 2026 153
= 2493 2065
refl 2492
law 2495
subst 2494 152 148 2117 2496
+ 1 153
= 2447 2498
refl 178
law 2500
subst 2499 153 147 2107 2501
subst 2491 2492 149 2497 2502
subst 2491 149 2047 2182 2503
refl 179
law 2505
subst 2490 178 2047 2504 2506
subst 2489 2048 2033 2100 2507
refl 180
law 2509
subst 2488 179 2033 2508 2510
subst 2450 2041 2033 2043 2511
subst 2450 2033 183 2487 2512
mp 184 2446 2513
intro 2514
mp 187 2215 2515
intro 2516
intro 2517
mp 191 209 2518
+ 5 130
+ 1 123
= 2520 2521
+ 17 235
+ 5 240
= 2523 2524
imp 245 1966
imp 2525 2526
+ 78 268
+ 17 273
= 2528 2529
imp 278 82
imp 2530 2531
all 2532
+ 77 17
+ 78 306
= 2534 2535
+ 78 5
= 1980 2537
imp 310 2538
imp 2536 2539
all 2540
all 2541
+ 103 17
= 2543 79
+ 103 1
= 2545 84
imp 82 2546
imp 2544 2547
all 2548
all 2549
all 2550
all 2551
spec 92 5 209
spec 2552 1 2553
spec 90 123 2554
spec 2542 130 2555
spec 2533 134 2556
spec 2527 0 2557
= 243 1963
= 2523 1238
imp 2559 2560
+ 5 268
+ 1 273
= 2562 2563
imp 278 2564
all 2565
+ 1 306
= 94 2567
imp 310 2568
all 2569
all 2570
spec 100 123 209
spec 2571 130 2572
spec 2566 5 2573
spec 2561 1 2574
mp 132 2575 209
mp 2522 2558 2576
+ 123 141
+ 130 138
= 2578 2579
+ 240 238
+ 235 228
= 2581 2582
imp 248 245
imp 2583 2584
+ 273 271
+ 268 262
= 2586 2587
imp 281 278
imp 2588 2589
all 2590
+ 1977 296
= 1975 2592
= 311 18
imp 2594 1983
imp 2593 2595
all 2596
all 2597
spec 2002 138 2016
spec 2598 141 2599
spec 2591 134 2600
spec 2585 0 2601
= 2581 1
= 1 2582
= 2582 1
+ 404 138
+ 421 228
= 2607 750
refl 2606
law 2609
subst 2608 138 409 1954 2610
+ 1 228
= 2582 2612
refl 2579
law 2614
subst 2613 130 404 1916 2615
subst 2605 2606 410 2611 2616
subst 2605 410 397 761 2617
subst 2604 2579 397 2618 2615
+ 409 141
+ 428 238
= 2621 1831
refl 2620
law 2623
subst 2622 141 404 1508 2624
+ 1 238
= 2581 2626
refl 2578
law 2628
subst 2627 123 409 1234 2629
subst 2603 2620 1515 2625 2630
subst 2603 1515 397 1842 2631
subst 2603 397 2579 2619 2632
mp 2580 2602 2633
mp 143 2634 209
mp 213 2577 2635
intro 2636
mp 160 209 209
intro 2638
intro 2639
mp 163 209 2640
intro 2641
dne 2642
mp 160 2637 2643
intro 2644
mp 143 209 209
intro 2646
intro 2647
mp 163 209 2648
intro 2649
dne 2650
mp 143 2645 2651
intro 2652
mp 164 2653 209
intro 2654
mp 187 209 209
intro 2656
intro 2657
mp 189 209 2658
intro 2659
dne 2660
mp 187 2655 2661
intro 2662
mp 164 209 209
intro 2664
intro 2665
mp 189 209 2666
intro 2667
dne 2668
mp 164 2663 2669
intro 2670
mp 190 2671 209
intro 2672
mp 192 2519 2673
intro 2674
intro 2675
intro 2676
intro 2677
intro 2678
intro 2679
gen 2680
gen 2681
gen 2682
gen 2683
gen 2684
gen 2685
gen 2686
gen 2687
mp 208 210 2688
intro 2689
+ 17 78
= 2691 1
+ 78 17
= 2693 1
+ 1 77
= 1980 2695
spec 15 78 209
spec 2696 1 2697
= 1 84
refl 81
law 2700
subst 2699 81 18 209 2701
subst 2694 81 95 2698 2702
= 1 2693
= 81 95
spec 15 17 209
spec 2705 5 2706
refl 18
law 2708
subst 2704 18 94 2707 2709
subst 2692 18 95 2703 2710
intro 2711
gen 2712
gen 2713
gen 2714
gen 2715
mp 101 2690 2716
intro 2717
+ 83 2693
+ 84 2693
= 2719 2720
+ 103 5
+ 2722 1
+ 76 1
= 2723 2724
= 2722 76
imp 2725 2726
+ 102 17
+ 2728 1
= 2729 8
= 2728 5
imp 2730 2731
all 2732
spec 40 83 209
spec 2733 84 2734
spec 2727 2693 2735
+ 2722 79
= 2737 1
+ 76 81
+ 103 78
+ 2740 84
= 2741 1
+ 79 81
+ 75 77
+ 2744 84
= 2745 1
+ 79 18
+ 2744 2693
= 2748 1
+ 78 77
+ 17 2750
+ 5 2751
+ 76 79
= 1 2753
= 2753 1
+ 5 77
+ 2756 2691
+ 17 75
+ 2758 2750
= 2759 1
+ 77 2691
+ 5 2761
+ 75 2750
+ 17 2763
= 2764 25
= 2763 1
+ 17 79
+ 78 2744
= 2768 81
+ 1 75
= 83 2770
spec 15 77 209
spec 2771 78 2772
refl 2767
law 2774
subst 2769 79 2750 2773 2775
+ 75 81
+ 78 83
= 2777 2778
+ 103 8
+ 5 2545
= 2780 2781
all 2782
spec 34 77 209
spec 2783 17 2784
spec 2779 78 2785
subst 2766 2767 2751 2776 2786
refl 2762
law 2788
subst 2765 2761 2751 2787 2789
+ 2758 1
+ 17 83
= 2791 2792
+ 2537 1
+ 78 8
= 2794 2795
all 2796
spec 23 5 209
spec 2797 77 2798
spec 2793 2691 2799
subst 2760 2762 2752 2790 2800
+ 2756 2693
+ 2758 79
= 2803 2791
spec 2696 17 2697
refl 2802
law 2806
subst 2804 2693 2691 2805 2807
+ 1 79
= 2753 2809
spec 2771 5 2772
refl 2720
law 2812
subst 2810 84 2756 2811 2813
subst 2755 2802 2757 2808 2814
subst 2755 2757 2752 2801 2815
subst 2754 2720 2752 2816 2813
+ 2750 94
+ 77 75
+ 2819 2691
= 2820 1
+ 17 77
+ 5 2822
+ 78 2823
+ 78 75
+ 17 2825
+ 77 2826
= 2827 1
+ 78 2822
+ 5 2829
+ 77 2825
+ 17 2831
= 2832 25
+ 77 81
+ 78 1980
= 2834 2835
+ 75 8
+ 5 83
= 2837 2838
all 2839
spec 34 78 209
spec 2840 17 2841
spec 2836 77 2842
refl 2830
law 2844
subst 2833 2829 2751 2843 2845
+ 77 25
+ 17 1980
= 2847 2848
spec 2840 5 2841
spec 2849 2822 2850
subst 2828 2830 2752 2846 2851
+ 77 94
+ 78 2853
+ 75 2691
+ 77 2855
= 2856 1980
= 2855 1
+ 5 2534
+ 75 78
+ 17 2860
= 2861 25
spec 2771 17 2772
refl 2859
law 2864
subst 2862 2534 2822 2863 2865
+ 75 25
= 2867 2792
spec 2783 5 2784
spec 2868 17 2869
subst 2858 2859 2823 2866 2870
refl 2854
law 2872
subst 2857 2853 2823 2871 2873
+ 2819 1
+ 77 83
= 2875 2876
+ 75 5
+ 2878 1
= 2879 2837
all 2880
spec 23 78 209
spec 2881 77 2882
spec 2877 94 2883
subst 2821 2854 2824 2874 2884
subst 2821 2824 2752 2852 2885
+ 2750 18
+ 2819 2693
= 2888 2875
refl 2887
law 2890
subst 2889 18 94 2707 2891
+ 1 2693
= 2748 2893
refl 2747
law 2895
subst 2894 79 2750 2773 2896
subst 2749 2887 2818 2892 2897
subst 2749 2818 2752 2886 2898
subst 2749 2752 2720 2817 2899
+ 2744 1
= 2901 2748
subst 2902 18 81 2702 2896
subst 2746 2747 2720 2900 2903
+ 1 84
= 2905 2745
= 1 2740
refl 76
law 2908
subst 2907 76 79 209 2909
refl 2743
law 2911
subst 2906 79 76 2910 2912
subst 2742 2743 2720 2904 2913
+ 1 2826
= 1 2741
+ 2758 95
+ 78 103
+ 2918 2756
= 2919 1
+ 1 2825
+ 17 2921
+ 5 81
= 2795 2923
+ 77 8
+ 5 1980
= 2925 2926
all 2927
spec 34 17 209
spec 2928 1 2929
spec 2924 2825 2930
+ 75 95
+ 17 2932
+ 103 2756
+ 78 2934
= 2935 81
= 2934 1
+ 1 2860
+ 103 77
+ 5 2939
= 2940 8
+ 1 103
= 2545 2942
spec 15 75 209
spec 2943 78 2944
refl 2938
law 2946
subst 2941 2860 2825 2945 2947
+ 102 8
+ 102 1
+ 5 2950
= 2949 2951
all 2952
spec 34 75 209
spec 2953 1 2954
spec 2782 78 2955
subst 2937 2938 2921 2948 2956
refl 2933
law 2958
subst 2936 2932 2921 2957 2959
+ 2918 1
+ 78 2545
= 2961 2962
+ 84 1
= 2964 2925
all 2965
spec 23 17 209
spec 2966 75 2967
spec 2963 95 2968
subst 2920 2933 2922 2960 2969
subst 2920 2922 2915 2931 2970
+ 2758 81
+ 2918 84
= 2973 2961
refl 2972
law 2975
subst 2974 81 95 2698 2976
= 2741 2905
spec 2943 17 2944
refl 2739
law 2980
subst 2978 76 2758 2979 2981
subst 2742 2972 2917 2977 2982
subst 2742 2917 2915 2971 2983
subst 2916 2739 2915 2984 2981
+ 2770 2691
+ 5 103
+ 2987 2750
= 2988 1
+ 1 2855
+ 103 2750
+ 5 2991
= 2992 8
= 2991 1
+ 78 2939
= 2995 81
refl 2861
law 2997
subst 2996 2860 2825 2945 2998
+ 103 81
= 3000 2962
spec 2953 17 2954
spec 3001 78 3002
subst 2994 2861 2826 2999 3003
refl 2990
law 3005
subst 2993 2855 2826 3004 3006
+ 2987 1
= 3008 2781
spec 23 1 209
spec 22 75 3010
spec 3009 2691 3011
subst 2989 2990 2915 3007 3012
+ 2770 2693
+ 2987 79
= 3015 3008
refl 3014
law 3017
subst 3016 2693 2691 2805 3018
= 2737 2809
spec 2943 1 2944
refl 2719
law 3022
subst 3020 83 2770 3021 3023
subst 2738 3014 2986 3019 3024
subst 2738 2986 2915 3013 3025
subst 2738 2915 2739 2985 3026
subst 2738 2739 2720 2914 3027
mp 2721 2736 3028
intro 3029
intro 3030
gen 3031
gen 3032
gen 3033
gen 3034
gen 3035
gen 3036
mp 93 2718 3037
intro 3038
s 1
* 56 3040
* 5 3040
* 17 3042
= 3041 3043
imp 71 3044
all 3045
* 46 0
* 1 0
* 5 3048
= 3047 3049
ind 71
* 56 0
= 3052 1
= 0 1
* 5 0
* 17 0
= 3056 57
= 1 3055
mul0 1
law 3059
refl 3048
law 3061
subst 3058 3048 0 3060 3062
refl 3055
law 3064
subst 3057 0 3048 3063 3065
= 1 3056
mul0 5
law 3068
subst 3067 3055 0 3069 3065
subst 3054 3055 3049 3066 3070
mul0 46
law 3072
subst 3053 0 3049 3071 3073
mp 3050 3051 3074
* 108 6
= 3076 1
+ 69 56
* 108 5
+ 3079 108
= 3080 1
+ 70 56
* 78 56
+ 3083 108
= 3084 1
+ 46 5
* 17 3086
+ 56 17
* 78 3088
= 3089 1027
* 17 6
= 1 3091
mulS 5 1
law 3093
refl 3042
law 3095
subst 3092 3042 3086 3094 3096
refl 3087
law 3098
subst 3090 3086 3042 3097 3099
= 1 3089
+ 56 1
* 78 3102
+ 3083 1027
= 3103 3104
* 77 8
+ 1006 1003
= 3106 3107
all 3108
spec 61 17 209
spec 3109 46 3110
spec 3105 5 3111
subst 3101 3087 3082 3112 3099
subst 3085 3087 3043 3100 3113
+ 1 108
= 3080 3115
refl 3078
law 3117
subst 3116 69 70 209 3118
subst 3081 3082 3043 3114 3119
mulS 56 1
law 3121
subst 3077 3078 3043 3120 3122
intro 3123
gen 3124
mp 3046 3075 3125
gen 3126
gen 3127
mp 74 3039 3128
intro 3129
* 2693 5
= 3131 1
* 1 18
* 5 2693
= 3134 1
* 1 17
+ 3136 51
* 5 78
* 5 17
+ 3138 3139
= 3140 1
+ 57 51
* 78 5
+ 3143 3139
+ 3143 1
= 3144 3145
spec 53 1 209
spec 52 5 3147
refl 3142
law 3149
subst 3146 51 46 3148 3150
+ 1 3139
= 3140 3152
spec 52 17 3147
refl 3137
law 3155
subst 3153 3136 57 3154 3156
subst 3141 3142 64 3151 3157
* 5 81
+ 3138 46
= 3159 3160
spec 61 1 209
spec 60 17 3162
spec 3161 5 3163
subst 3135 3137 64 3158 3164
* 2693 1
* 1 2693
= 3166 3167
spec 53 18 209
spec 3168 1 3169
subst 3132 3133 64 3165 3170
gen 3171
gen 3172
gen 3173
mp 68 3130 3174
intro 3175
+ 5 3040
* 17 3177
* 17 3040
+ 56 3179
= 3178 3180
imp 59 3181
all 3182
* 5 2044
+ 46 3055
= 3184 3185
ind 59
* 17 133
= 3188 1
= 56 1
+ 46 0
+ 56 0
= 3192 3102
refl 3191
law 3194
subst 3193 0 3055 3070 3195
= 1 3192
add0 46
law 3198
subst 3197 3191 46 3199 3195
subst 3190 3191 3185 3196 3200
= 3188 57
add0 1
law 3203
refl 3184
law 3205
subst 3202 2044 1 3204 3206
subst 3189 46 3185 3201 3207
mp 3186 3187 3208
+ 17 6
* 78 3210
= 3211 1
* 17 9
s 18
* 78 3214
= 3215 1
+ 55 17
* 78 18
+ 3218 78
= 3219 1
+ 58 17
+ 108 3143
+ 3222 78
= 3223 1
+ 57 17
+ 56 3225
+ 3143 78
+ 108 3227
+ 108 1
= 3228 3229
* 78 6
= 1 3231
mulS 17 1
law 3233
refl 3179
law 3235
subst 3232 3179 3225 3234 3236
refl 3226
law 3238
subst 3230 3225 3179 3237 3239
+ 3222 1
+ 108 3145
= 3241 3242
+ 145 5
+ 3244 1
+ 145 8
= 3245 3246
all 3247
spec 23 56 209
spec 3248 57 3249
spec 3243 17 3250
subst 3224 3226 3180 3240 3251
= 3219 95
refl 3217
law 3254
subst 3253 55 58 209 3255
subst 3220 3221 3180 3252 3256
mulS 17 8
law 3258
subst 3216 3217 3180 3257 3259
= 3211 1027
addS 5 1
law 3262
refl 3178
law 3264
subst 3261 3177 9 3263 3265
subst 3212 3213 3180 3260 3266
intro 3267
gen 3268
mp 3183 3209 3269
gen 3270
gen 3271
mp 62 3176 3272
intro 3273
* 3040 5
= 3042 3275
imp 52 3276
all 3277
= 3048 42
ind 52
= 3055 1
* 0 5
= 1 3282
spec 43 1 209
refl 42
law 3285
subst 3283 42 0 3284 3286
subst 3281 0 42 3287 3060
mp 3279 3280 3288
= 3091 1
= 3088 1
+ 51 5
* 6 17
= 1 3293
spec 49 1 209
spec 48 5 3295
refl 3275
law 3297
subst 3294 3275 3292 3296 3298
+ 1 17
= 3088 3300
refl 3086
law 3302
subst 3301 46 51 209 3303
subst 3291 3292 3275 3299 3304
subst 3290 3086 3275 3305 3094
intro 3306
gen 3307
mp 3278 3289 3308
gen 3309
mp 54 3274 3310
intro 3311
* 6 3040
+ 3042 3040
= 3313 3314
imp 48 3315
all 3316
* 3040 0
+ 3048 0
= 3318 3319
ind 48
* 6 0
= 3322 1
+ 3055 0
= 1 3324
add0 3048
law 3326
refl 3319
law 3328
subst 3325 3319 3048 3327 3329
subst 3054 3048 3319 3330 3063
mul0 3040
law 3332
subst 3323 0 3319 3331 3333
mp 3320 3321 3334
s 17
* 3336 6
= 3337 1
+ 45 6
* 3336 5
+ 3340 3336
= 3341 1
+ 47 6
+ 56 5
+ 3344 3336
= 3345 1
+ 47 5
s 3347
+ 3344 17
s 3349
= 3350 1
+ 3086 1
s 3352
+ 3088 5
s 3354
= 3355 1
+ 3086 3040
+ 3088 6
+ 1 6
= 3358 3359
refl 3357
law 3361
subst 3360 3086 3042 3097 3362
= 1 3358
addS 3086 1
law 3365
subst 3364 3357 3353 3366 3362
subst 3356 3357 3314 3363 3367
= 3350 3040
+ 3344 1
+ 3102 5
= 3370 3371
+ 108 5
+ 3373 1
+ 3229 5
= 3374 3375
all 3376
spec 29 46 209
spec 3377 1 3378
spec 3372 5 3379
refl 3348
law 3381
subst 3369 3347 3352 3380 3382
subst 3351 3353 3314 3368 3383
addS 47 5
law 3385
subst 3346 3348 3314 3384 3386
+ 1 3336
= 3341 3388
refl 3339
law 3390
subst 3389 45 47 209 3391
subst 3342 3343 3314 3387 3392
mulS 6 1
law 3394
subst 3338 3339 3314 3393 3395
intro 3396
gen 3397
mp 3317 3335 3398
gen 3399
mp 50 3312 3400
intro 3401
* 0 3040
= 3403 0
imp 43 3404
all 3405
* 0 0
= 3407 0
ind 43
mul0 0
law 3410
mp 3408 3409 3411
* 0 6
= 3413 1
+ 42 0
+ 3282 0
= 3416 1
add0 42
law 3418
subst 3417 42 0 209 3419
mulS 0 1
law 3421
subst 3414 3415 0 3420 3422
intro 3423
gen 3424
mp 3406 3412 3425
mp 44 3402 3426
intro 3427
+ 17 3040
= 3429 3177
imp 3430 37
imp 38 3431
all 3432
= 133 2044
= 5 1
imp 3434 3435
ind 38
= 17 1
+ 17 0
= 3439 1
subst 3440 2044 1 3204 209
= 1 3439
add0 5
law 3443
refl 133
law 3445
subst 3442 133 5 3444 3446
subst 3438 133 1 3441 3447
intro 3448
mp 3436 3437 3449
s 25
= 3451 9
inj 25 8
law 3453
s 2537
= 3455 1
+ 78 6
= 3457 1
subst 3458 3177 9 3263 209
= 1 3457
addS 17 1
law 3461
refl 3429
law 3463
subst 3460 3429 3451 3462 3464
subst 3456 3429 9 3459 3465
mp 3452 3454 3466
mp 36 209 3467
intro 3468
intro 3469
gen 3470
mp 3433 3450 3471
gen 3472
gen 3473
mp 41 3428 3474
intro 3475
+ 78 18
= 3477 1
+ 2693 5
= 3479 1
+ 94 1
+ 2691 1
+ 17 81
= 3482 3483
spec 2797 17 2798
spec 3484 1 3485
= 3479 13
refl 19
law 3488
subst 3487 18 94 2707 3489
subst 3480 3481 31 3486 3490
= 1 3479
+ 2693 1
+ 78 25
= 3493 3494
spec 2966 5 2967
spec 3495 1 3496
subst 3492 19 20 3497 3489
subst 3478 19 31 3491 3498
gen 3499
gen 3500
gen 3501
mp 35 3476 3502
intro 3503
+ 17 13
+ 2537 17
= 1 3506
spec 2966 1 2967
spec 2796 5 3508
refl 26
law 3510
subst 3507 26 3505 3509 3511
= 3477 81
= 25 3300
spec 15 5 209
spec 3514 1 3515
refl 20
law 3517
subst 3513 8 13 3516 3518
subst 3478 3505 26 3512 3519
subst 3480 20 26 3520 3497
gen 3521
gen 3522
gen 3523
mp 30 3504 3524
intro 3525
+ 18 3040
+ 17 3177
= 3527 3528
imp 21 3529
all 3530
+ 8 0
+ 5 2044
= 3532 3533
ind 21
+ 18 0
= 3536 1
= 18 25
= 1 133
refl 2044
law 3540
subst 3539 2044 1 3204 3541
refl 8
law 3543
subst 3538 1 2044 3542 3544
add0 8
law 3546
subst 3537 8 3533 3545 3547
mp 3534 3535 3548
+ 2693 6
= 3550 1
s 19
s 3479
= 3553 1
s 20
s 3477
= 3556 1
+ 17 9
+ 78 3214
= 3559 81
= 1 3210
refl 3177
law 3562
subst 3561 3177 9 3263 3563
refl 3558
law 3565
subst 3560 9 3177 3564 3566
= 1 3559
addS 17 8
law 3569
subst 3568 3558 3555 3570 3566
subst 3557 3558 3528 3567 3571
= 3553 3040
refl 3552
law 3574
subst 3573 19 20 209 3575
subst 3554 3555 3528 3572 3576
addS 18 1
law 3578
subst 3551 3552 3528 3577 3579
intro 3580
gen 3581
mp 3531 3549 3582
gen 3583
gen 3584
mp 24 3526 3585
intro 3586
+ 3040 5
= 3177 3588
imp 14 3589
all 3590
= 2044 2
ind 14
= 133 1
+ 0 5
= 1 3595
spec 3 1 209
refl 2
law 3598
subst 3596 2 1 3597 3599
subst 3594 1 2 3600 3204
mp 3592 3593 3601
= 3210 1
= 3214 1
s 13
+ 6 17
= 1 3606
spec 11 1 209
spec 10 5 3608
refl 3588
law 3610
subst 3607 3588 3605 3609 3611
= 3214 3040
refl 9
law 3614
subst 3613 8 13 209 3615
subst 3604 3605 3588 3612 3616
subst 3603 9 3588 3617 3263
intro 3618
gen 3619
mp 3591 3602 3620
gen 3621
mp 16 3587 3622
intro 3623
+ 6 3040
s 3177
= 3625 3626
imp 10 3627
all 3628
+ 3040 0
s 2044
= 3630 3631
ind 10
+ 6 0
= 3634 1
= 6 3040
refl 3040
law 3637
subst 3636 1 2044 3542 3638
add0 3040
law 3640
subst 3635 3040 3631 3639 3641
mp 3632 3633 3642
+ 3336 6
= 3644 1
s 7
+ 3336 5
s 3647
= 3648 1
s 9
s 3214
= 3651 3040
refl 3650
law 3653
subst 3652 9 3177 3564 3654
= 3648 3040
refl 3646
law 3657
subst 3656 7 9 209 3658
subst 3649 3650 3626 3655 3659
addS 6 1
law 3661
subst 3645 3646 3626 3660 3662
intro 3663
gen 3664
mp 3629 3643 3665
gen 3666
mp 12 3624 3667
intro 3668
+ 0 3040
= 3670 3040
imp 3 3671
all 3672
+ 0 0
= 3674 0
ind 3
add0 0
law 3677
mp 3675 3676 3678
+ 0 6
= 3680 1
s 2
s 3595
= 3683 3040
refl 3682
law 3685
subst 3684 2 1 209 3686
addS 0 1
law 3688
subst 3681 3682 3040 3687 3689
intro 3690
gen 3691
mp 3673 3679 3692
mp 4 3669 3693"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → (((((n6 + 0) = (n7 + (Nat.succ 0))) → (((((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) → ((((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0)) → False)) → False) → ((((((((n2 * n2) + (n3 * n3)) + ((((n0 * n5) + (n1 * n4)) * n4) + (((n1 * n5) + (n0 * n4)) * n5))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n5) + (n0 * n4)) * n4) + (((n0 * n5) + (n1 * n4)) * n5))) + (Nat.succ 0))) → ((((((n2 * n4) + (n3 * n5)) + ((n5 * n2) + (n4 * n3))) + 0) = ((((n3 * n4) + (n2 * n5)) + ((n4 * n2) + (n5 * n3))) + 0)) → False)) → False) → False)) → False)) → (((((((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) → ((((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0)) → False)) → False) → ((((((((n2 * n2) + (n3 * n3)) + ((((n0 * n5) + (n1 * n4)) * n4) + (((n1 * n5) + (n0 * n4)) * n5))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n5) + (n0 * n4)) * n4) + (((n0 * n5) + (n1 * n4)) * n5))) + (Nat.succ 0))) → ((((((n2 * n4) + (n3 * n5)) + ((n5 * n2) + (n4 * n3))) + 0) = ((((n3 * n4) + (n2 * n5)) + ((n4 * n2) + (n5 * n3))) + 0)) → False)) → False) → False)) → False) → ((n6 + 0) = (n7 + (Nat.succ 0)))) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n6 * n7) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((((n1 * n4) + (n0 * n5)) * n4) + (((n0 * n4) + (n1 * n5)) * n5))) + n7) = ((((n3 * n2) + (n2 * n3)) + ((((n0 * n4) + (n1 * n5)) * n4) + (((n1 * n4) + (n0 * n5)) * n5))) + n6)) → ((((n6 + 0) = (n7 + (Nat.succ 0))) → (((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) ∧ (((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0))) ∧ ((((((n2 * n2) + (n3 * n3)) + ((((n0 * n5) + (n1 * n4)) * n4) + (((n1 * n5) + (n0 * n4)) * n5))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n5) + (n0 * n4)) * n4) + (((n0 * n5) + (n1 * n4)) * n5))) + (Nat.succ 0))) ∧ (((((n2 * n4) + (n3 * n5)) + ((n5 * n2) + (n4 * n3))) + 0) = ((((n3 * n4) + (n2 * n5)) + ((n4 * n2) + (n5 * n3))) + 0))))) ∧ ((((((((n2 * n2) + (n3 * n3)) + ((((n0 * n4) + (n1 * n5)) * n5) + (((n1 * n4) + (n0 * n5)) * n4))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n4) + (n0 * n5)) * n5) + (((n0 * n4) + (n1 * n5)) * n4))) + (Nat.succ 0))) ∧ (((((n2 * n5) + (n3 * n4)) + ((n4 * n2) + (n5 * n3))) + 0) = ((((n3 * n5) + (n2 * n4)) + ((n5 * n2) + (n4 * n3))) + 0))) ∧ ((((((n2 * n2) + (n3 * n3)) + ((((n0 * n5) + (n1 * n4)) * n4) + (((n1 * n5) + (n0 * n4)) * n5))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((((n1 * n5) + (n0 * n4)) * n4) + (((n0 * n5) + (n1 * n4)) * n5))) + (Nat.succ 0))) ∧ (((((n2 * n4) + (n3 * n5)) + ((n5 * n2) + (n4 * n3))) + 0) = ((((n3 * n4) + (n2 * n5)) + ((n4 * n2) + (n5 * n3))) + 0)))) → ((n6 + 0) = (n7 + (Nat.succ 0)))))))))))))))))) :=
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
