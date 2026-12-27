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
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 0 9
+ 10 1
+ 3 9
= 11 12
imp 13 5
all 14
imp 15 5
imp 8 16
all 17
all 18
all 19
imp 16 8
all 21
all 22
all 23
s 0
+ 25 1
= 26 3
imp 27 5
all 28
imp 29 5
z
s 31
+ 32 1
= 33 9
imp 34 5
all 35
imp 36 5
* 0 9
s 38
+ 39 1
* 3 9
= 40 41
imp 42 5
all 43
imp 44 5
imp 37 45
imp 30 46
all 47
all 48
all 49
v n6
+ 51 0
+ 52 1
v n5
v n4
+ 54 55
= 53 56
imp 57 5
all 58
imp 59 5
+ 51 3
+ 61 10
+ 62 1
+ 54 9
+ 55 3
+ 64 65
= 63 66
imp 67 5
all 68
imp 69 5
imp 60 70
all 71
all 72
all 73
all 74
all 75
all 76
imp 70 60
all 78
all 79
all 80
all 81
all 82
all 83
+ 54 3
s 85
+ 86 1
+ 55 0
= 87 88
imp 89 5
all 90
imp 91 5
* 54 9
+ 93 41
s 94
+ 95 1
* 55 9
+ 97 38
= 96 98
imp 99 5
all 100
imp 101 5
imp 37 102
imp 92 103
all 104
all 105
all 106
all 107
all 108
= 33 32
imp 110 5
all 111
imp 112 5
imp 113 5
imp 109 114
imp 115 5
imp 116 5
imp 84 117
imp 118 5
imp 119 5
imp 77 120
imp 121 5
imp 122 5
imp 50 123
imp 124 5
imp 125 5
imp 24 126
imp 127 5
imp 128 5
imp 20 129
imp 130 5"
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
* 45 1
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
= 8 5
bot
imp 73 74
all 75
imp 76 74
all 77
= 2 5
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
v n4
+ 107 1
= 108 92
imp 109 74
all 110
imp 111 74
+ 107 17
+ 113 1
+ 92 5
= 114 115
imp 116 74
all 117
imp 118 74
imp 88 119
imp 112 120
all 121
all 122
all 123
all 124
* 107 17
+ 126 1
* 92 5
= 127 128
imp 129 74
all 130
imp 131 74
imp 88 132
imp 112 133
all 134
all 135
all 136
all 137
+ 115 1
= 139 18
imp 140 74
all 141
imp 142 74
imp 143 97
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 74
all 151
imp 152 74
imp 88 153
all 154
all 155
imp 97 143
all 157
all 158
all 159
s 107
+ 161 1
= 162 92
imp 163 74
all 164
imp 165 74
+ 45 1
= 167 17
imp 168 74
all 169
imp 170 74
s 126
+ 172 1
= 173 128
imp 174 74
all 175
imp 176 74
imp 88 177
imp 171 178
imp 166 179
all 180
all 181
all 182
all 183
s 92
+ 185 1
= 186 17
imp 187 74
all 188
imp 189 74
= 167 5
imp 191 74
all 192
imp 193 74
s 128
+ 195 1
= 196 60
imp 197 74
all 198
imp 199 74
imp 194 200
imp 190 201
all 202
all 203
all 204
v n6
+ 206 92
+ 207 1
v n5
+ 209 107
= 208 210
imp 211 74
all 212
imp 213 74
+ 206 17
+ 215 115
+ 216 1
+ 209 5
+ 218 113
= 217 219
imp 220 74
all 221
imp 222 74
imp 214 223
all 224
all 225
all 226
all 227
all 228
all 229
imp 223 214
all 231
all 232
all 233
all 234
all 235
all 236
+ 209 17
s 238
+ 239 1
+ 107 92
= 240 241
imp 242 74
all 243
imp 244 74
* 209 5
+ 246 60
s 247
+ 248 1
* 107 5
+ 250 128
= 249 251
imp 252 74
all 253
imp 254 74
imp 194 255
imp 245 256
all 257
all 258
all 259
all 260
all 261
= 167 6
imp 263 74
all 264
imp 265 74
all 266
= 167 45
imp 268 74
all 269
imp 270 74
imp 271 74
imp 262 272
imp 273 74
imp 274 74
imp 237 275
imp 276 74
imp 277 74
imp 230 278
imp 279 74
imp 280 74
imp 205 281
imp 282 74
imp 283 74
imp 147 284
imp 285 74
hyp
+ 107 5
+ 288 1
= 289 115
imp 290 74
all 291
imp 292 74
imp 112 293
+ 209 1
= 295 17
imp 296 74
all 297
imp 298 74
+ 218 1
= 300 18
imp 301 74
all 302
imp 303 74
imp 299 304
all 305
spec 159 17 287
spec 306 5 307
spec 294 1 308
mp 97 309 287
intro 310
gen 311
gen 312
gen 313
mp 160 287 314
imp 293 112
imp 304 299
all 317
spec 146 17 287
spec 318 5 319
spec 316 1 320
mp 143 321 287
intro 322
gen 323
gen 324
gen 325
mp 147 287 326
s 250
+ 328 1
= 329 128
imp 330 74
all 331
imp 332 74
imp 194 333
imp 166 334
s 209
+ 336 1
= 337 17
imp 338 74
all 339
imp 340 74
s 246
+ 342 1
= 343 60
imp 344 74
all 345
imp 346 74
imp 194 347
imp 341 348
all 349
spec 204 17 287
spec 350 5 351
spec 335 1 352
mp 190 353 287
mp 194 354 287
intro 355
intro 356
gen 357
gen 358
gen 359
mp 205 287 360
v n7
+ 362 107
+ 363 1
+ 206 209
= 364 365
imp 366 74
all 367
imp 368 74
+ 362 92
+ 370 288
+ 371 1
+ 206 5
+ 209 92
+ 373 374
= 372 375
imp 376 74
all 377
imp 378 74
imp 369 379
v n8
+ 381 209
+ 382 1
+ 362 206
= 383 384
imp 385 74
all 386
imp 387 74
+ 381 17
+ 389 218
+ 390 1
+ 362 5
+ 392 215
= 391 393
imp 394 74
all 395
imp 396 74
imp 388 397
all 398
v n9
+ 400 92
+ 401 1
+ 381 362
= 402 403
imp 404 74
all 405
imp 406 74
+ 400 17
+ 408 115
+ 409 1
+ 381 5
+ 362 17
+ 411 412
= 410 413
imp 414 74
all 415
imp 416 74
imp 407 417
all 418
all 419
v n10
+ 421 92
+ 422 1
+ 400 107
= 423 424
imp 425 74
all 426
imp 427 74
+ 421 17
+ 429 115
+ 430 1
+ 400 5
+ 432 113
= 431 433
imp 434 74
all 435
imp 436 74
imp 428 437
all 438
all 439
all 440
v n11
+ 442 92
+ 443 1
= 444 210
imp 445 74
all 446
imp 447 74
+ 442 17
+ 449 115
+ 450 1
= 451 219
imp 452 74
all 453
imp 454 74
imp 448 455
all 456
all 457
all 458
all 459
spec 229 209 287
spec 460 107 461
spec 441 92 462
spec 420 17 463
spec 399 5 464
spec 380 1 465
mp 214 466 287
intro 467
gen 468
gen 469
gen 470
gen 471
gen 472
gen 473
mp 230 287 474
imp 379 369
imp 397 388
all 477
imp 417 407
all 479
all 480
imp 437 428
all 482
all 483
all 484
imp 455 448
all 486
all 487
all 488
all 489
spec 236 209 287
spec 490 107 491
spec 485 92 492
spec 481 17 493
spec 478 5 494
spec 476 1 495
mp 223 496 287
intro 497
gen 498
gen 499
gen 500
gen 501
gen 502
gen 503
mp 237 287 504
s 207
+ 506 1
= 507 210
imp 508 74
all 509
imp 510 74
* 206 5
+ 512 128
s 513
+ 514 1
+ 246 250
= 515 516
imp 517 74
all 518
imp 519 74
imp 194 520
imp 511 521
s 412
+ 523 1
= 524 365
imp 525 74
all 526
imp 527 74
* 362 5
+ 529 60
s 530
+ 531 1
+ 512 246
= 532 533
imp 534 74
all 535
imp 536 74
imp 194 537
imp 528 538
all 539
s 389
+ 541 1
= 542 370
imp 543 74
all 544
imp 545 74
* 381 5
+ 547 60
s 548
+ 549 1
+ 529 128
= 550 551
imp 552 74
all 553
imp 554 74
imp 194 555
imp 546 556
all 557
all 558
s 408
+ 560 1
= 561 241
imp 562 74
all 563
imp 564 74
* 400 5
+ 566 60
s 567
+ 568 1
= 569 251
imp 570 74
all 571
imp 572 74
imp 194 573
imp 565 574
all 575
all 576
all 577
spec 261 107 287
spec 578 92 579
spec 559 17 580
spec 540 5 581
spec 522 1 582
mp 245 583 287
mp 194 584 287
intro 585
intro 586
gen 587
gen 588
gen 589
gen 590
gen 591
mp 262 287 592
mp 271 593 287
intro 594
mp 274 505 595
intro 596
mp 277 475 597
intro 598
mp 280 361 599
intro 600
mp 283 327 601
intro 602
mp 286 315 603
intro 604
intro 605
spec 266 0 287
mp 271 606 607
intro 608
imp 82 266
spec 155 0 287
spec 610 1 611
spec 82 1 287
mp 82 612 613
gen 614
mp 267 609 615
intro 616
* 238 5
s 618
+ 619 1
= 620 251
imp 621 74
all 622
imp 623 74
= 249 619
imp 625 74
all 626
imp 627 74
* 206 17
* 92 17
+ 629 630
s 631
+ 632 1
* 207 17
s 634
= 633 635
imp 636 74
all 637
imp 638 74
+ 635 1
= 640 5
imp 641 74
all 642
imp 643 74
= 633 5
imp 645 74
all 646
imp 647 74
imp 644 648
imp 639 649
* 92 1
+ 651 61
* 362 92
* 107 92
+ 653 654
s 655
+ 656 1
= 657 17
imp 658 74
all 659
imp 660 74
= 657 5
imp 662 74
all 663
imp 664 74
imp 88 665
imp 661 666
all 667
* 288 1
s 669
* 107 1
+ 671 50
s 672
spec 105 673 287
spec 668 670 674
spec 650 652 675
= 673 670
= 248 1
imp 678 648
spec 90 673 287
spec 679 670 680
* 1 107
+ 55 682
+ 45 683
= 1 619
= 619 1
+ 683 45
* 5 17
* 5 209
+ 688 689
+ 690 45
= 691 1
+ 45 682
+ 55 693
+ 688 167
+ 688 1
+ 45 696
= 695 697
* 17 92
+ 699 8
+ 699 1
+ 5 701
= 700 702
all 703
spec 34 55 287
spec 704 45 705
spec 698 682 706
+ 682 45
+ 55 708
+ 689 45
+ 688 710
= 711 696
+ 689 1
+ 1 689
= 713 714
spec 15 682 287
spec 715 45 716
refl 709
law 718
subst 712 708 693 717 719
+ 690 1
+ 688 713
= 721 722
+ 699 5
+ 724 1
= 725 700
all 726
spec 23 55 287
spec 727 682 728
spec 723 45 729
subst 692 709 694 720 730
subst 692 694 684 707 731
s 683
= 1 691
+ 683 0
s 735
+ 690 0
s 737
s 1
= 738 739
add0 683
law 741
refl 736
law 743
subst 740 735 683 742 744
addS 683 0
law 746
subst 692 736 733 745 747
refl 687
law 749
subst 734 687 733 748 750
= 619 739
= 618 1
+ 5 107
* 754 1
+ 17 209
* 756 5
= 757 1
+ 50 671
+ 60 246
= 760 1
+ 55 671
+ 688 246
= 763 696
* 209 1
* 1 209
= 765 766
spec 57 107 287
spec 767 1 768
refl 762
law 770
subst 764 671 682 769 771
+ 1 246
= 760 773
* 1 17
= 61 775
spec 57 5 287
spec 776 1 777
refl 759
law 779
subst 774 50 55 778 780
subst 761 762 683 772 781
* 756 1
+ 61 765
= 783 784
* 115 1
+ 651 50
= 786 787
all 788
spec 71 5 287
spec 789 107 790
spec 785 1 791
subst 758 759 683 782 792
= 618 55
+ 1 209
= 295 795
spec 15 107 287
spec 796 5 797
refl 669
law 799
subst 794 288 754 798 800
subst 753 755 683 793 801
refl 670
law 803
subst 752 669 683 802 804
subst 686 733 687 751 805
subst 686 687 684 732 806
subst 685 670 684 807 804
= 248 739
= 247 1
+ 682 55
spec 715 55 716
+ 682 50
+ 689 60
= 814 713
refl 813
law 816
subst 815 50 55 778 817
+ 1 60
= 247 819
refl 672
law 821
subst 820 671 682 769 822
subst 810 813 811 818 823
subst 810 811 683 812 824
refl 673
law 826
subst 809 672 683 825 827
subst 678 733 687 751 828
subst 678 687 684 732 829
subst 678 684 670 808 830
mp 677 681 831
mp 628 676 832
* 241 5
+ 834 1
= 835 251
imp 836 74
all 837
imp 838 74
= 620 834
imp 840 74
all 841
imp 842 74
* 210 17
= 640 844
imp 845 74
all 846
imp 847 74
+ 844 1
= 849 5
imp 850 74
all 851
imp 852 74
imp 853 644
imp 848 854
* 363 92
s 856
+ 857 1
= 858 17
imp 859 74
all 860
imp 861 74
= 858 5
imp 863 74
all 864
imp 865 74
imp 88 866
imp 862 867
all 868
+ 92 17
* 870 1
spec 105 670 287
spec 869 871 872
spec 855 652 873
* 210 5
= 640 875
imp 876 74
all 877
imp 878 74
imp 88 879
imp 171 880
imp 511 881
s 363
+ 883 1
= 884 365
imp 885 74
all 886
imp 887 74
* 363 17
s 889
+ 890 1
* 365 5
= 891 892
imp 893 74
all 894
imp 895 74
imp 88 896
imp 171 897
imp 888 898
all 899
s 382
+ 901 1
= 902 92
imp 903 74
all 904
imp 905 74
* 382 17
s 907
+ 908 1
= 909 128
imp 910 74
all 911
imp 912 74
imp 88 913
imp 171 914
imp 906 915
all 916
all 917
spec 183 288 287
spec 918 870 919
spec 900 1 920
spec 882 1 921
mp 245 922 287
mp 194 923 287
spec 77 1 287
mp 77 924 925
mp 843 874 926
= 871 652
= 834 1
imp 929 853
spec 90 871 287
spec 930 652 931
* 1 92
+ 775 933
= 1 251
= 251 1
+ 933 775
* 5 107
+ 938 1
+ 1 938
= 939 940
spec 15 933 287
spec 941 775 942
+ 933 61
+ 938 128
= 945 939
= 651 933
spec 57 17 287
spec 947 1 948
refl 944
law 950
subst 946 61 775 949 951
+ 1 128
= 251 953
= 671 682
spec 57 92 287
spec 955 1 956
refl 652
law 958
subst 954 651 933 957 959
subst 936 944 937 952 960
subst 936 937 934 943 961
subst 935 652 934 962 959
+ 17 92
* 964 1
+ 92 107
* 966 5
= 967 1
+ 61 651
+ 128 250
= 970 1
+ 775 651
* 5 92
+ 973 250
+ 973 1
= 974 975
refl 972
law 977
subst 976 651 933 957 978
+ 1 250
= 970 980
refl 969
law 982
subst 981 61 775 949 983
subst 971 972 934 979 984
* 966 1
+ 651 671
= 986 987
= 669 672
all 989
spec 71 17 287
spec 990 92 991
spec 988 1 992
subst 968 969 934 985 993
= 834 55
+ 1 107
= 108 996
spec 15 92 287
spec 997 17 998
refl 871
law 1000
subst 995 870 964 999 1001
subst 929 965 934 994 1002
subst 929 934 652 963 1003
mp 928 932 1004
mp 839 927 1005
mp 624 833 1006
intro 1007
intro 1008
gen 1009
gen 1010
gen 1011
gen 1012
gen 1013
mp 262 617 1014
intro 1015
+ 207 18
+ 1017 1
+ 210 18
= 1018 1019
imp 1020 74
all 1021
imp 1022 74
+ 363 5
+ 1024 1
+ 365 5
= 1025 1026
imp 1027 74
all 1028
imp 1029 74
imp 1030 369
+ 382 5
+ 1032 1
= 1033 18
imp 1034 74
all 1035
imp 1036 74
= 383 17
imp 1038 74
all 1039
imp 1040 74
imp 1037 1041
all 1042
spec 146 238 287
spec 1043 241 1044
spec 1031 8 1045
= 217 1019
imp 1047 74
all 1048
imp 1049 74
= 1018 216
imp 1051 74
all 1052
imp 1053 74
+ 363 870
+ 1055 1
+ 370 113
= 1056 1057
imp 1058 74
all 1059
imp 1060 74
+ 1057 1
= 1062 5
imp 1063 74
all 1064
imp 1065 74
= 1056 5
imp 1067 74
all 1068
imp 1069 74
imp 1066 1070
imp 1061 1071
+ 241 8
+ 382 241
+ 1074 1
= 1075 17
imp 1076 74
all 1077
imp 1078 74
= 1075 5
imp 1080 74
all 1081
imp 1082 74
imp 88 1083
imp 1079 1084
all 1085
+ 218 25
+ 238 8
spec 105 1088 287
spec 1086 1087 1089
spec 1072 1073 1090
= 1088 1087
= 1017 1
imp 1093 1070
spec 90 1088 287
spec 1094 1087 1095
+ 5 756
+ 1 1097
= 1 216
= 216 1
+ 5 209
+ 1 17
+ 1101 1102
+ 17 206
+ 5 92
+ 1104 1105
= 1106 1
+ 1 756
+ 5 1108
+ 92 8
+ 5 93
= 1110 1111
all 1112
spec 34 5 287
spec 1113 1 1114
spec 32 756 1115
+ 209 1102
+ 5 1117
+ 206 1105
+ 17 1119
= 1120 25
= 1119 1
+ 1 238
+ 5 207
= 1124 8
+ 206 1
+ 1 206
= 1126 1127
spec 15 209 287
spec 1128 17 1129
refl 1123
law 1131
subst 1125 238 756 1130 1132
+ 206 8
+ 5 1126
= 1134 1135
+ 362 8
+ 362 1
+ 5 1138
= 1137 1139
all 1140
spec 34 209 287
spec 1141 1 1142
spec 1136 17 1143
subst 1122 1123 1108 1133 1144
refl 1118
law 1146
subst 1121 1117 1108 1145 1147
+ 1104 1
+ 17 1126
= 1149 1150
= 139 1110
all 1152
spec 23 5 287
spec 1153 209 1154
spec 1151 1102 1155
subst 1107 1118 1109 1148 1156
subst 1107 1109 1098 1116 1157
+ 1101 25
+ 1104 115
= 1160 1149
+ 1 92
= 93 1162
spec 15 17 287
spec 1163 1 1164
refl 1159
law 1166
subst 1161 25 1102 1165 1167
+ 1 115
= 216 1169
spec 1128 5 1129
refl 1087
law 1172
subst 1170 218 1101 1171 1173
subst 1100 1159 1103 1168 1174
subst 1100 1103 1098 1158 1175
subst 1099 1087 1098 1176 1173
+ 756 13
+ 92 206
+ 5 17
+ 1179 1180
= 1181 1
+ 1 1101
+ 17 1183
+ 5 1104
+ 92 1185
= 1186 1
+ 17 1101
+ 1 1188
+ 92 1104
+ 5 1190
= 1191 8
+ 92 25
+ 17 93
= 1193 1194
+ 107 8
+ 5 108
= 1196 1197
all 1198
spec 34 17 287
spec 1199 5 1200
spec 1195 209 1201
refl 1189
law 1203
subst 1192 1188 1097 1202 1204
spec 1199 1 1200
spec 1112 1101 1206
subst 1187 1189 1098 1205 1207
+ 209 13
+ 17 1209
+ 206 1180
+ 92 1211
= 1212 93
= 1211 1
+ 1 218
+ 5 215
= 1216 8
refl 1215
law 1218
subst 1217 218 1101 1171 1219
spec 1136 5 1143
subst 1214 1215 1183 1220 1221
refl 1210
law 1223
subst 1213 1209 1183 1222 1224
+ 1179 1
+ 92 1126
= 1226 1227
= 289 1196
all 1229
spec 23 17 287
spec 1230 209 1231
spec 1228 13 1232
subst 1182 1210 1184 1225 1233
subst 1182 1184 1098 1208 1234
+ 756 8
+ 1179 18
= 1237 1226
= 25 1102
spec 15 5 287
spec 1239 1 1240
refl 1236
law 1242
subst 1238 8 13 1241 1243
+ 1 18
= 1017 1245
refl 1088
law 1247
subst 1246 238 756 1130 1248
subst 1093 1236 1178 1244 1249
subst 1093 1178 1098 1235 1250
subst 1093 1098 1087 1177 1251
mp 1092 1096 1252
mp 1054 1091 1253
+ 219 1
= 1255 1019
imp 1256 74
all 1257
imp 1258 74
+ 215 374
= 1062 1260
imp 1261 74
all 1262
imp 1263 74
+ 1260 1
= 1265 5
imp 1266 74
all 1267
imp 1268 74
imp 1269 1066
imp 1264 1270
+ 381 107
+ 1272 374
+ 1273 1
= 1274 17
imp 1275 74
all 1276
imp 1277 74
= 1274 5
imp 1279 74
all 1280
imp 1281 74
imp 88 1282
imp 1278 1283
all 1284
+ 108 115
spec 105 1087 287
spec 1285 1286 1287
spec 1271 1073 1288
mp 223 1289 287
= 1286 1073
= 219 1
imp 1292 1269
spec 90 1286 287
spec 1293 1073 1294
+ 5 966
+ 1 1296
= 1 1019
= 1019 1
+ 966 13
+ 107 209
+ 1301 1180
= 1302 1
+ 1 754
+ 92 1304
+ 107 1097
= 1306 1
+ 92 754
+ 1 1308
+ 107 756
+ 5 1310
= 1311 8
+ 107 25
+ 17 108
= 1313 1314
+ 209 8
+ 5 295
= 1316 1317
all 1318
spec 34 92 287
spec 1319 5 1320
spec 1315 107 1321
refl 1309
law 1323
subst 1312 1308 1296 1322 1324
spec 1319 1 1320
spec 1198 754 1326
subst 1307 1309 1297 1325 1327
+ 107 13
+ 92 1329
+ 209 1180
+ 107 1331
= 1332 108
= 1331 1
+ 1 288
+ 5 238
= 1336 8
refl 1335
law 1338
subst 1337 288 754 798 1339
all 1136
spec 34 107 287
spec 1341 1 1342
spec 1318 5 1343
subst 1334 1335 1304 1340 1344
refl 1330
law 1346
subst 1333 1329 1304 1345 1347
+ 1301 1
+ 107 295
= 1349 1350
= 300 1316
all 1352
spec 23 92 287
spec 1353 107 1354
spec 1351 13 1355
subst 1303 1330 1305 1348 1356
subst 1303 1305 1297 1328 1357
+ 966 8
+ 1301 18
= 1360 1349
refl 1359
law 1362
subst 1361 8 13 1241 1363
= 1019 1245
spec 796 92 797
refl 1073
law 1367
subst 1365 241 966 1366 1368
subst 1299 1359 1300 1364 1369
subst 1299 1300 1297 1358 1370
subst 1298 1073 1297 1371 1368
+ 996 1105
+ 17 107
+ 1101 1374
= 1375 1
+ 107 1105
+ 1 1377
+ 209 1374
+ 5 1379
= 1380 8
= 1379 1
+ 5 241
+ 17 210
= 1384 25
refl 1383
law 1386
subst 1385 241 966 1366 1387
+ 209 25
+ 17 295
= 1389 1390
spec 1341 5 1342
spec 1391 92 1392
subst 1382 1383 1296 1388 1393
refl 1378
law 1395
subst 1381 1377 1296 1394 1396
+ 1101 1
= 1398 1317
spec 23 1 287
spec 22 107 1400
spec 1399 1105 1401
subst 1376 1378 1297 1397 1402
+ 996 115
+ 1101 113
= 1405 1398
spec 997 5 998
refl 1404
law 1408
subst 1406 115 1105 1407 1409
+ 1 113
= 219 1411
spec 796 1 797
refl 1286
law 1414
subst 1412 108 996 1413 1415
subst 1292 1404 1373 1410 1416
subst 1292 1373 1297 1403 1417
subst 1292 1297 1073 1372 1418
mp 1291 1295 1419
mp 1259 1290 1420
mp 1050 1254 1421
mp 1023 1046 1422
intro 1423
gen 1424
gen 1425
gen 1426
gen 1427
gen 1428
gen 1429
mp 237 1016 1430
intro 1431
= 1018 219
imp 1433 74
all 1434
imp 1435 74
= 217 1017
imp 1437 74
all 1438
imp 1439 74
= 1062 1055
imp 1441 74
all 1442
imp 1443 74
imp 1070 1066
imp 1444 1445
spec 1285 1088 1287
spec 1446 1286 1447
= 1087 1088
imp 1100 1066
spec 90 1087 287
spec 1450 1088 1451
= 1 1017
subst 1453 1088 1098 1251 1248
subst 1100 1098 1088 1454 1176
mp 1449 1452 1455
mp 1440 1448 1456
+ 1019 1
= 1458 219
imp 1459 74
all 1460
imp 1461 74
+ 365 870
= 1056 1463
imp 1464 74
all 1465
imp 1466 74
+ 1463 1
= 1468 5
imp 1469 74
all 1470
imp 1471 74
imp 1472 1070
imp 1467 1473
spec 1086 1073 1089
spec 1474 1286 1475
= 19 18
imp 1477 74
all 1478
imp 1479 74
+ 870 1
= 1481 5
imp 1482 74
all 1483
imp 1484 74
= 1056 1026
imp 1486 74
all 1487
imp 1488 74
imp 1485 1489
imp 369 1490
+ 382 17
+ 1492 1
+ 384 5
= 1493 1494
imp 1495 74
all 1496
imp 1497 74
imp 88 1498
imp 388 1499
all 1500
+ 400 206
+ 1502 1
= 1503 92
imp 1504 74
all 1505
imp 1506 74
+ 1502 17
+ 1508 1
= 1509 115
imp 1510 74
all 1511
imp 1512 74
imp 88 1513
imp 1507 1514
all 1515
all 1516
spec 124 238 287
spec 1517 241 1518
spec 1501 8 1519
spec 1491 8 1520
mp 214 1521 287
spec 77 8 287
mp 1480 1522 1523
mp 1023 1476 1524
= 1073 1286
imp 1299 1472
spec 90 1073 287
spec 1527 1286 1528
= 1 219
subst 1530 1286 1297 1418 1415
subst 1299 1297 1286 1531 1371
mp 1526 1529 1532
mp 1462 1525 1533
mp 1436 1457 1534
intro 1535
gen 1536
gen 1537
gen 1538
gen 1539
gen 1540
gen 1541
mp 230 1432 1542
intro 1543
= 337 107
imp 1545 74
all 1546
imp 1547 74
* 209 17
s 1549
+ 1550 1
= 1551 250
imp 1552 74
all 1553
imp 1554 74
imp 88 1555
imp 171 1556
imp 1548 1557
all 1558
s 206
+ 1560 1
= 1561 92
imp 1562 74
all 1563
imp 1564 74
s 629
+ 1566 1
= 1567 128
imp 1568 74
all 1569
imp 1570 74
imp 88 1571
imp 171 1572
imp 1565 1573
all 1574
all 1575
spec 183 17 287
spec 1576 5 1577
spec 1559 1 1578
spec 180 1 1579
mp 190 1580 287
mp 194 1581 287
mp 77 1582 925
intro 1583
intro 1584
gen 1585
gen 1586
gen 1587
mp 205 1544 1588
intro 1589
* 161 17
+ 1591 1
= 1592 128
imp 1593 74
all 1594
imp 1595 74
= 173 1591
imp 1597 74
all 1598
imp 1599 74
* 209 92
s 1601
+ 1602 1
* 336 92
= 1603 1604
imp 1605 74
all 1606
imp 1607 74
+ 1604 1
= 1609 5
imp 1610 74
all 1611
imp 1612 74
= 1603 5
imp 1614 74
all 1615
imp 1616 74
imp 1613 1617
imp 1608 1618
* 206 107
s 1620
+ 1621 1
= 1622 17
imp 1623 74
all 1624
imp 1625 74
= 1622 5
imp 1627 74
all 1628
imp 1629 74
imp 88 1630
imp 1626 1631
all 1632
* 185 5
spec 105 195 287
spec 1633 1634 1635
spec 1619 61 1636
+ 126 45
+ 1638 1
= 1639 1591
imp 1640 74
all 1641
imp 1642 74
= 173 1638
imp 1644 74
all 1645
imp 1646 74
+ 1601 45
= 1603 1648
imp 1649 74
all 1650
imp 1651 74
+ 1648 1
= 1653 5
imp 1654 74
all 1655
imp 1656 74
imp 1657 1617
imp 1652 1658
+ 128 45
spec 1633 1660 1635
spec 1659 1634 1661
= 195 1660
= 172 1
imp 1664 1617
spec 90 195 287
spec 1665 1660 1666
+ 45 973
= 1 1638
= 1638 1
+ 973 45
* 17 107
+ 1672 1
+ 1 1672
= 1673 1674
spec 15 973 287
spec 1675 45 1676
+ 1 45
= 1638 1678
spec 955 5 956
refl 1660
law 1681
subst 1679 128 973 1680 1682
subst 1670 1671 1668 1677 1683
subst 1669 1660 1668 1684 1682
s 973
+ 1672 45
= 1 1687
= 1687 1
+ 973 0
s 1690
+ 1672 0
s 1692
= 1693 739
add0 973
law 1695
refl 1691
law 1697
subst 1694 1690 973 1696 1698
addS 973 0
law 1700
subst 1689 1691 1686 1699 1701
refl 1671
law 1703
subst 1688 1671 1686 1702 1704
= 172 739
refl 195
law 1707
subst 1706 128 973 1680 1708
subst 1664 1686 1671 1705 1709
subst 1664 1671 1668 1677 1710
subst 1664 1668 1660 1685 1711
mp 1663 1667 1712
mp 1647 1662 1713
+ 126 17
+ 1715 1
= 1716 1591
imp 1717 74
all 1718
imp 1719 74
= 1639 1715
imp 1721 74
all 1722
imp 1723 74
+ 1601 92
= 1653 1725
imp 1726 74
all 1727
imp 1728 74
+ 1725 1
= 1730 5
imp 1731 74
all 1732
imp 1733 74
imp 1734 1657
imp 1729 1735
+ 1620 45
+ 1737 1
= 1738 17
imp 1739 74
all 1740
imp 1741 74
= 1738 5
imp 1743 74
all 1744
imp 1745 74
imp 88 1746
imp 1742 1747
all 1748
+ 128 5
spec 105 1660 287
spec 1749 1750 1751
spec 1736 1634 1752
= 127 126
imp 1754 74
all 1755
imp 1756 74
+ 1601 1
= 1758 1601
imp 1759 74
all 1760
imp 1761 74
+ 1601 5
= 1653 1763
imp 1764 74
all 1765
imp 1766 74
imp 194 1767
imp 1762 1768
+ 1620 1
= 1770 1620
imp 1771 74
all 1772
imp 1773 74
+ 1620 17
+ 1775 1
+ 1620 5
= 1776 1777
imp 1778 74
all 1779
imp 1780 74
imp 88 1781
imp 1774 1782
all 1783
* 362 209
+ 1785 1
= 1786 92
imp 1787 74
all 1788
imp 1789 74
+ 1785 17
+ 1791 1
= 1792 115
imp 1793 74
all 1794
imp 1795 74
imp 88 1796
imp 1790 1797
all 1798
all 1799
spec 124 128 287
spec 1800 128 1801
spec 1784 45 1802
spec 1769 5 1803
spec 77 128 287
mp 1757 1804 1805
mp 171 1806 287
mp 1724 1753 1807
= 1750 1634
= 1715 1
imp 1810 1734
spec 90 1750 287
spec 1811 1634 1812
+ 5 973
= 1 1591
= 1591 1
+ 45 92
* 1817 5
+ 45 107
* 1819 17
= 1820 1
* 45 5
+ 1822 128
* 45 17
+ 1824 126
= 1825 1
+ 5 128
+ 17 126
= 1828 25
refl 1827
law 1830
subst 1829 128 973 1680 1831
+ 1 126
= 1825 1833
spec 47 5 287
refl 1823
law 1836
subst 1834 1822 5 1835 1837
subst 1826 1827 1814 1832 1838
* 1819 1
+ 46 671
= 1840 1841
+ 45 5
* 1843 1
+ 46 50
= 1844 1845
all 1846
spec 71 45 287
spec 1847 92 1848
spec 1842 5 1849
subst 1821 1823 1814 1839 1850
= 1591 775
= 161 1
+ 92 45
spec 997 45 998
+ 107 45
= 1 1856
= 1856 1
+ 92 0
s 1859
+ 107 0
s 1861
= 1862 739
add0 92
law 1864
refl 1860
law 1866
subst 1863 1859 92 1865 1867
addS 92 0
law 1869
subst 1858 1860 185 1868 1870
refl 1854
law 1872
subst 1857 1854 185 1871 1873
subst 1853 1854 1817 1855 1874
refl 1634
law 1876
subst 1852 185 1817 1875 1877
subst 1816 1818 1814 1851 1878
subst 1815 1634 1814 1879 1877
+ 973 5
spec 1675 5 1676
= 1715 1102
refl 1750
law 1884
subst 1883 128 973 1680 1885
subst 1810 1881 1814 1882 1886
subst 1810 1814 1634 1880 1887
mp 1809 1813 1888
mp 1720 1808 1889
mp 1643 1714 1890
mp 1600 1637 1891
= 1609 250
imp 1893 74
all 1894
imp 1895 74
imp 101 1896
imp 1548 1897
= 1561 209
imp 1899 74
all 1900
imp 1901 74
* 1560 17
+ 1903 1
= 1904 246
imp 1905 74
all 1906
imp 1907 74
imp 88 1908
imp 1902 1909
all 1910
s 362
+ 1912 1
= 1913 92
imp 1914 74
all 1915
imp 1916 74
* 1912 17
+ 1918 1
= 1919 128
imp 1920 74
all 1921
imp 1922 74
imp 88 1923
imp 1917 1924
all 1925
all 1926
spec 137 185 287
spec 1927 17 1928
spec 1911 5 1929
spec 1898 1 1930
mp 166 1931 287
mp 88 1932 287
mp 1596 1892 1933
intro 1934
intro 1935
intro 1936
gen 1937
gen 1938
gen 1939
gen 1940
mp 184 1590 1941
intro 1942
mp 147 1943 326
intro 1944
= 295 107
imp 1946 74
all 1947
imp 1948 74
+ 238 1
= 1950 288
imp 1951 74
all 1952
imp 1953 74
imp 88 1954
imp 1949 1955
all 1956
= 1126 92
imp 1958 74
all 1959
imp 1960 74
+ 215 1
= 1962 115
imp 1963 74
all 1964
imp 1965 74
imp 88 1966
imp 1961 1967
all 1968
all 1969
spec 124 17 287
spec 1970 5 1971
spec 1957 1 1972
spec 121 1 1973
mp 97 1974 287
mp 77 1975 925
intro 1976
gen 1977
gen 1978
gen 1979
mp 160 1945 1980
intro 1981
= 186 148
imp 1983 74
all 1984
imp 1985 74
spec 1984 1 287
+ 185 5
= 1988 739
= 1 17
= 1 115
refl 25
law 1992
subst 1991 25 5 287 1993
refl 5
law 1995
subst 1990 5 25 1994 1996
= 1988 1
+ 45 1102
s 25
s 115
= 1 2001
= 2001 1
+ 1102 45
+ 1105 45
= 2005 1
+ 45 17
+ 1 2007
+ 5 167
+ 45 8
= 2009 2010
spec 34 1 287
spec 33 45 2012
spec 2011 17 2013
+ 17 45
+ 1 2015
+ 5 1854
= 2017 8
spec 1163 45 1164
refl 2016
law 2020
subst 2018 2015 2007 2019 2021
+ 1105 1
= 2023 1111
spec 22 17 1400
spec 2024 45 2025
subst 2006 2016 2008 2022 2026
subst 2006 2008 1999 2014 2027
s 1102
= 1 2005
+ 1102 0
s 2031
+ 1105 0
s 2033
= 2034 739
add0 1102
law 2036
refl 2032
law 2038
subst 2035 2031 1102 2037 2039
addS 1102 0
law 2041
subst 2006 2032 2029 2040 2042
refl 2004
law 2044
subst 2030 2004 2029 2043 2045
= 2001 739
refl 2000
law 2048
subst 2047 25 1102 1165 2049
subst 2003 2029 2004 2046 2050
subst 2003 2004 1999 2028 2051
subst 2002 2000 1999 2052 2049
+ 2007 1
+ 1817 5
= 2055 1
+ 45 25
+ 45 115
= 2058 167
refl 2057
law 2060
subst 2059 25 1102 1165 2061
+ 1817 1
+ 45 93
= 2063 2064
+ 1843 1
= 2066 2010
all 2067
spec 23 45 287
spec 2068 17 2069
spec 2065 1 2070
subst 2056 2057 1999 2062 2071
= 1988 13
= 185 1
= 1 1854
= 1854 1
+ 17 0
s 2077
= 1860 739
add0 17
law 2080
refl 2078
law 2082
subst 2079 2077 17 2081 2083
addS 17 0
law 2085
subst 2076 2078 148 2084 2086
refl 2015
law 2088
subst 2075 2015 148 2087 2089
subst 2074 2015 2007 2019 2090
refl 149
law 2092
subst 2073 148 2007 2091 2093
subst 1998 2054 1999 2072 2094
subst 1998 1999 2000 2053 2095
subst 1989 25 5 1997 2096
mp 150 1987 2097
intro 2098
mp 1986 287 2099
intro 2100
gen 2101
mp 87 287 2102
intro 2103
dne 2104
intro 2105
gen 2106
gen 2107
mp 156 1982 2108
intro 2109
spec 110 1 287
+ 93 5
= 2112 18
= 289 93
= 288 92
imp 2114 2115
= 1950 8
= 238 5
imp 2117 2118
all 2119
spec 40 93 287
spec 2120 17 2121
spec 2116 5 2122
+ 288 17
= 2124 1
+ 1 1105
+ 113 5
= 1 2127
= 2127 1
+ 1374 5
= 2130 1
+ 5 1162
spec 32 92 1115
+ 17 288
= 2134 25
spec 997 1 998
refl 1111
law 2137
subst 2135 93 1162 2136 2138
+ 1374 1
= 2140 1314
spec 1153 92 1154
spec 2141 1 2142
subst 2131 1111 2132 2139 2143
subst 2131 2132 2126 2133 2144
= 2127 13
refl 139
law 2147
subst 2146 115 1105 1407 2148
subst 2129 2023 2126 2145 2149
subst 2128 139 2126 2150 2148
+ 1162 5
+ 754 17
= 2153 1
+ 5 113
= 2155 8
refl 1169
law 2157
subst 2156 115 1105 1407 2158
+ 754 1
= 2160 1197
spec 22 92 1400
spec 2161 5 2162
subst 2154 1169 2126 2159 2163
= 2124 1102
refl 2112
law 2166
subst 2165 93 1162 2136 2167
subst 2125 2152 2126 2164 2168
subst 2125 2126 139 2151 2169
subst 2125 139 18 287 2170
mp 2113 2123 2171
mp 94 2111 2172
intro 2173
mp 112 287 2174
intro 2175
gen 2176
mp 142 287 2177
intro 2178
dne 2179
intro 2180
gen 2181
gen 2182
gen 2183
mp 147 2110 2184
intro 2185
= 1758 126
imp 2187 74
all 2188
imp 2189 74
= 1770 1601
imp 2191 74
all 2192
imp 2193 74
+ 973 671
+ 1601 2195
= 2196 126
spec 2192 2195 287
+ 1672 55
+ 1620 2199
= 2200 933
= 1 209
= 1 215
refl 218
law 2204
subst 2203 218 107 287 2205
refl 107
law 2207
subst 2202 107 218 2206 2208
* 215 5
+ 1672 2210
+ 1620 2211
* 215 1
= 2212 2213
= 1 92
= 1 288
refl 93
law 2217
subst 2216 93 17 287 2218
refl 17
law 2220
subst 2215 17 93 2219 2221
= 2212 1
* 92 209
+ 973 2224
+ 766 2225
+ 55 2226
* 218 93
* 215 288
= 1 2229
= 2229 1
* 1101 1162
* 1104 754
= 2233 1
+ 55 973
+ 766 2224
+ 2235 2236
+ 688 1672
* 5 206
* 107 206
+ 2239 2240
+ 2238 2241
= 2242 1
+ 973 2236
+ 55 2244
+ 1672 2241
+ 688 2246
= 2247 696
+ 2239 1
+ 1672 2249
+ 2239 1673
= 2250 2251
+ 2224 8
+ 2224 1
+ 5 2254
= 2253 2255
all 2256
spec 34 973 287
spec 2257 766 2258
spec 2252 2224 2259
refl 2245
law 2261
subst 2248 2244 2226 2260 2262
+ 2238 1
+ 688 1673
= 2264 2265
spec 727 973 728
spec 2266 2236 2267
subst 2243 2245 2227 2263 2268
* 5 1162
* 209 1162
+ 2270 2271
* 17 754
* 206 754
+ 2273 2274
= 2275 1
+ 2235 2271
+ 2238 2274
= 2278 2264
= 2274 1
+ 765 1601
+ 512 1620
= 2282 1
+ 766 1601
+ 2239 1620
= 2285 2249
* 206 1
* 1 206
= 2287 2288
spec 57 209 287
spec 2289 92 2290
refl 2284
law 2292
subst 2286 1601 2224 2291 2293
+ 1 1620
= 2282 2295
spec 2289 1 2290
refl 2281
law 2298
subst 2296 765 766 2297 2299
subst 2283 2284 2236 2294 2300
* 206 8
+ 512 2287
= 2302 2303
* 362 8
* 362 1
+ 529 2306
= 2305 2307
all 2308
spec 65 209 287
spec 2309 1 2310
spec 2304 92 2311
subst 2280 2281 2236 2301 2312
refl 2277
law 2314
subst 2279 2271 2236 2313 2315
+ 1 2274
= 2275 2317
= 2273 1
+ 50 973
+ 60 1672
= 2321 1674
refl 2320
law 2323
subst 2322 50 55 778 2324
* 92 8
+ 128 651
= 2326 2327
all 2328
spec 65 5 287
spec 2329 1 2330
spec 63 92 2331
subst 2319 2320 2235 2325 2332
refl 2272
law 2334
subst 2318 2270 2235 2333 2335
subst 2276 2277 2237 2316 2336
* 1104 1
+ 61 2287
= 2338 2339
spec 789 209 790
spec 2340 1162 2341
subst 2234 2272 2237 2337 2342
subst 2234 2237 2227 2269 2343
* 1101 93
* 1104 288
= 2346 2338
refl 2345
law 2348
subst 2347 93 1162 2136 2349
* 1 288
= 2229 2351
refl 2228
law 2353
subst 2352 218 1101 1171 2354
subst 2231 2345 2232 2350 2355
subst 2231 2232 2227 2344 2356
subst 2230 2228 2227 2357 2354
+ 766 973
+ 55 2359
+ 2224 2360
+ 2239 1672
+ 688 2362
+ 2240 2363
= 2364 1
+ 2224 2359
+ 55 2366
+ 2240 2362
+ 688 2368
= 2369 696
= 2368 1
+ 2224 973
+ 766 2372
+ 2240 1672
+ 2239 2374
= 2375 2249
+ 2240 1
+ 1 2240
= 2377 2378
spec 15 2224 287
spec 2379 973 2380
refl 2373
law 2382
subst 2376 2372 2225 2381 2383
+ 2240 2249
+ 2239 2377
= 2385 2386
* 209 362
+ 2388 8
+ 2388 1
+ 5 2390
= 2389 2391
all 2392
spec 34 2224 287
spec 2393 766 2394
spec 2387 973 2395
subst 2371 2373 2226 2384 2396
refl 2367
law 2398
subst 2370 2366 2226 2397 2399
+ 2240 696
+ 688 2377
= 2401 2402
spec 2393 55 2394
spec 2403 2359 2404
subst 2365 2367 2227 2400 2405
* 218 1
+ 973 2407
+ 2224 2408
+ 2240 2211
= 2410 2377
= 2211 1
+ 55 766
+ 973 2413
+ 688 2239
+ 1672 2415
= 2416 1
+ 973 766
+ 55 2418
+ 1672 2239
+ 688 2420
= 2421 696
spec 1675 766 1676
refl 2419
law 2424
subst 2422 2418 2359 2423 2425
+ 1672 696
= 2427 2265
spec 2257 55 2258
spec 2428 766 2429
subst 2417 2419 2360 2426 2430
= 2211 1673
= 2210 1
* 1101 1
* 1104 5
= 2435 1
+ 50 765
+ 60 512
= 2438 1
+ 55 765
+ 688 512
= 2441 696
refl 2440
law 2443
subst 2442 765 766 2297 2444
+ 1 512
= 2438 2446
refl 2437
law 2448
subst 2447 50 55 778 2449
subst 2439 2440 2413 2445 2450
spec 2340 1 2341
subst 2436 2437 2413 2451 2452
= 2210 55
refl 2407
law 2455
subst 2454 218 1101 1171 2456
subst 2433 2434 2413 2453 2457
refl 2408
law 2459
subst 2432 2407 2413 2458 2460
subst 2412 2414 2360 2431 2461
refl 2409
law 2463
subst 2411 2408 2360 2462 2464
+ 1 2211
= 2212 2466
+ 1601 2408
refl 2468
law 2469
subst 2467 1601 2224 2291 2470
subst 2223 2409 2361 2465 2471
subst 2223 2361 2227 2406 2472
subst 2223 2227 2228 2358 2473
subst 2214 93 17 2222 2474
subst 2201 218 107 2209 2475
mp 2197 2198 2476
intro 2477
mp 2194 287 2478
intro 2479
gen 2480
mp 96 287 2481
intro 2482
dne 2483
mp 2190 287 2484
intro 2485
gen 2486
mp 111 287 2487
intro 2488
dne 2489
intro 2490
intro 2491
gen 2492
gen 2493
gen 2494
gen 2495
mp 138 2186 2496
intro 2497
+ 374 1
= 2499 113
imp 2500 74
all 2501
imp 2502 74
+ 206 107
+ 2504 1
= 2505 374
imp 2506 74
all 2507
imp 2508 74
+ 374 8
= 2510 113
spec 2507 8 287
+ 2504 18
= 2513 1162
= 2513 1962
= 2513 1
+ 92 209
+ 5 2517
+ 1 2518
+ 218 93
+ 215 288
= 1 2521
= 2521 1
+ 1101 1162
+ 1104 754
= 2525 1
+ 1 2517
+ 5 2527
spec 32 2517 1115
+ 209 1162
+ 5 2530
+ 206 754
+ 17 2532
= 2533 25
= 2532 1
+ 1 374
+ 5 2504
= 2537 8
spec 1128 92 1129
refl 2536
law 2540
subst 2538 374 2517 2539 2541
spec 1136 92 1143
subst 2535 2536 2527 2542 2543
refl 2531
law 2545
subst 2534 2530 2527 2544 2546
spec 1151 1162 1155
subst 2526 2531 2528 2547 2548
subst 2526 2528 2519 2529 2549
+ 1101 93
+ 1104 288
= 2552 1149
refl 2551
law 2554
subst 2553 93 1162 2136 2555
= 2521 1335
refl 2520
law 2558
subst 2557 218 1101 1171 2559
subst 2523 2551 2524 2556 2560
subst 2523 2524 2519 2550 2561
subst 2522 2520 2519 2562 2559
+ 2517 13
+ 107 206
+ 2565 1180
= 2566 1
+ 92 1183
+ 107 1185
= 2569 1
+ 92 1101
+ 1 2571
+ 107 1104
+ 5 2573
= 2574 8
spec 1315 209 1321
refl 2572
law 2577
subst 2575 2571 2518 2576 2578
spec 1198 1101 1326
subst 2570 2572 2519 2579 2580
+ 92 1209
+ 107 1211
= 2583 108
refl 2582
law 2585
subst 2584 1209 1183 1222 2586
+ 2565 1
+ 107 1126
= 2588 2589
spec 1353 209 1354
spec 2590 13 2591
subst 2567 2582 2568 2587 2592
subst 2567 2568 2519 2581 2593
+ 2517 8
+ 2565 18
= 2596 2588
refl 2595
law 2598
subst 2597 8 13 1241 2599
= 2513 1245
refl 2510
law 2602
subst 2601 374 2517 2539 2603
subst 2516 2595 2564 2600 2604
subst 2516 2564 2519 2594 2605
subst 2516 2519 2520 2563 2606
subst 2515 93 17 2222 2607
subst 2514 218 107 2209 2608
mp 2511 2512 2609
intro 2610
mp 2509 287 2611
intro 2612
gen 2613
mp 96 287 2614
intro 2615
dne 2616
mp 2503 287 2617
intro 2618
gen 2619
mp 111 287 2620
intro 2621
dne 2622
intro 2623
intro 2624
gen 2625
gen 2626
gen 2627
gen 2628
mp 125 2498 2629
intro 2630
= 108 17
imp 2632 74
all 2633
imp 2634 74
= 295 92
imp 2636 74
all 2637
imp 2638 74
= 1196 17
spec 2637 8 287
+ 209 18
= 2642 1
= 2642 13
= 1 107
= 1 238
refl 288
law 2647
subst 2646 288 92 287 2648
refl 92
law 2650
subst 2645 92 288 2649 2651
+ 238 5
= 1 2653
= 2653 1
+ 756 5
= 2656 1
+ 5 996
spec 32 107 1115
+ 17 218
= 2660 25
refl 1197
law 2662
subst 2661 108 996 1413 2663
+ 756 1
= 2665 1390
spec 1153 107 1154
spec 2666 1 2667
subst 2657 1197 2658 2664 2668
subst 2657 2658 1304 2659 2669
= 2653 13
refl 289
law 2672
subst 2671 288 754 798 2673
subst 2655 2160 1304 2670 2674
subst 2654 289 1304 2675 2673
= 2642 295
refl 1196
law 2678
subst 2677 8 13 1241 2679
subst 2643 1329 1304 1345 2680
subst 2643 1304 289 2676 2681
subst 2644 288 92 2652 2682
subst 2643 93 17 2222 2683
mp 2640 2641 2684
intro 2685
mp 2639 287 2686
intro 2687
gen 2688
mp 96 287 2689
intro 2690
dne 2691
mp 2635 287 2692
intro 2693
gen 2694
mp 96 287 2695
intro 2696
dne 2697
intro 2698
intro 2699
gen 2700
gen 2701
gen 2702
mp 106 2631 2703
intro 2704
+ 5 0
= 2706 1
spec 86 0 287
= 2077 1
add0 5
law 2710
subst 2709 5 1 287 2711
mp 2707 2708 2712
intro 2713
intro 2714
gen 2715
gen 2716
mp 91 2705 2717
intro 2718
spec 80 1 287
spec 3 1 287
mp 3 2720 2721
intro 2722
gen 2723
mp 83 2719 2724
intro 2725
+ 1 0
= 2727 1
spec 75 0 287
add0 1
law 2730
mp 2728 2729 2731
intro 2732
gen 2733
mp 78 2726 2734
intro 2735
* 870 5
= 2737 1
* 1 18
* 5 870
= 2740 1
+ 775 55
+ 973 688
= 2743 1
+ 61 55
+ 128 688
+ 128 1
= 2746 2747
spec 57 1 287
spec 56 5 2749
refl 2745
law 2751
subst 2748 55 50 2750 2752
+ 1 688
= 2743 2754
spec 56 17 2749
refl 2742
law 2757
subst 2755 775 61 2756 2758
subst 2744 2745 68 2753 2759
* 5 93
+ 973 50
= 2761 2762
spec 65 1 287
spec 64 17 2764
spec 2763 5 2765
subst 2741 2742 68 2760 2766
* 1 870
= 871 2768
spec 57 18 287
spec 2769 1 2770
subst 2738 2739 68 2767 2771
gen 2772
gen 2773
gen 2774
mp 72 2736 2775
intro 2776
+ 5 739
* 17 2778
* 17 739
+ 60 2780
= 2779 2781
imp 63 2782
all 2783
* 5 2727
* 5 0
+ 50 2786
= 2785 2787
ind 63
* 17 2706
= 2790 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2794 2795
* 17 0
= 1 2797
mul0 5
law 2799
refl 2786
law 2801
subst 2798 2786 0 2800 2802
refl 2793
law 2804
subst 2796 0 2786 2803 2805
= 1 2794
add0 50
law 2808
subst 2807 2793 50 2809 2805
subst 2792 2793 2787 2806 2810
= 2790 61
refl 2785
law 2813
subst 2812 2727 1 2731 2814
subst 2791 50 2787 2811 2815
mp 2788 2789 2816
+ 17 6
* 92 2818
= 2819 1
* 17 9
s 18
* 92 2822
= 2823 1
+ 59 17
* 92 18
+ 2826 92
= 2827 1
+ 62 17
+ 630 128
+ 2830 92
= 2831 1
+ 61 17
+ 60 2833
+ 128 92
+ 630 2835
+ 630 1
= 2836 2837
* 92 6
= 1 2839
mulS 17 1
law 2841
refl 2780
law 2843
subst 2840 2780 2833 2842 2844
refl 2834
law 2846
subst 2838 2833 2780 2845 2847
+ 2830 1
+ 630 2747
= 2849 2850
+ 654 5
+ 2852 1
+ 654 8
= 2853 2854
all 2855
spec 23 60 287
spec 2856 61 2857
spec 2851 17 2858
subst 2832 2834 2781 2848 2859
= 2827 1162
refl 2825
law 2862
subst 2861 59 62 287 2863
subst 2828 2829 2781 2860 2864
mulS 17 8
law 2866
subst 2824 2825 2781 2865 2867
= 2819 651
addS 5 1
law 2870
refl 2779
law 2872
subst 2869 2778 9 2871 2873
subst 2820 2821 2781 2868 2874
intro 2875
gen 2876
mp 2784 2817 2877
gen 2878
gen 2879
mp 66 2777 2880
intro 2881
* 5 739
* 739 5
= 2883 2884
imp 56 2885
all 2886
* 1 0
= 2888 42
ind 56
= 2786 1
* 0 5
= 1 2892
spec 43 1 287
refl 42
law 2895
subst 2893 42 0 2894 2896
mul0 1
law 2898
subst 2891 0 42 2897 2899
mp 2889 2890 2900
* 17 6
= 2902 1
+ 50 5
+ 60 17
= 2905 1
+ 55 5
* 6 17
= 1 2908
spec 53 1 287
spec 52 5 2910
refl 2884
law 2912
subst 2909 2884 2907 2911 2913
= 2905 1102
refl 2904
law 2916
subst 2915 50 55 287 2917
subst 2906 2907 2884 2914 2918
mulS 5 1
law 2920
subst 2903 2904 2884 2919 2921
intro 2922
gen 2923
mp 2887 2901 2924
gen 2925
mp 58 2882 2926
intro 2927
* 6 739
+ 2883 739
= 2929 2930
imp 52 2931
all 2932
* 739 0
+ 2888 0
= 2934 2935
ind 52
* 6 0
= 2938 1
= 0 1
+ 2786 0
= 1 2941
add0 2888
law 2943
refl 2935
law 2945
subst 2942 2935 2888 2944 2946
= 1 2786
refl 2888
law 2949
subst 2948 2888 0 2899 2950
subst 2940 2888 2935 2947 2951
mul0 739
law 2953
subst 2939 0 2935 2952 2954
mp 2936 2937 2955
* 148 6
= 2957 1
+ 49 6
* 148 5
+ 2960 148
= 2961 1
+ 51 6
+ 60 5
+ 2964 148
= 2965 1
+ 51 5
s 2967
+ 2964 17
s 2969
= 2970 1
+ 2904 1
s 2972
+ 2905 5
s 2974
= 2975 1
+ 2904 739
+ 2905 6
+ 1 6
= 2978 2979
= 1 2902
refl 2883
law 2982
subst 2981 2883 2904 2921 2983
refl 2977
law 2985
subst 2980 2904 2883 2984 2986
= 1 2978
addS 2904 1
law 2989
subst 2988 2977 2973 2990 2986
subst 2976 2977 2930 2987 2991
= 2970 739
+ 2964 1
+ 2795 5
= 2994 2995
+ 630 5
+ 2997 1
+ 2837 5
= 2998 2999
all 3000
spec 29 50 287
spec 3001 1 3002
spec 2996 5 3003
refl 2968
law 3005
subst 2993 2967 2972 3004 3006
subst 2971 2973 2930 2992 3007
addS 51 5
law 3009
subst 2966 2968 2930 3008 3010
+ 1 148
= 2961 3012
refl 2959
law 3014
subst 3013 49 51 287 3015
subst 2962 2963 2930 3011 3016
mulS 6 1
law 3018
subst 2958 2959 2930 3017 3019
intro 3020
gen 3021
mp 2933 2956 3022
gen 3023
mp 54 2928 3024
intro 3025
* 45 739
= 3027 739
imp 47 3028
all 3029
* 45 0
= 3031 0
ind 47
mul0 45
law 3034
mp 3032 3033 3035
* 45 6
= 3037 1
+ 46 45
+ 1822 45
= 3040 1
+ 46 0
s 3042
+ 1822 0
s 3044
= 3045 1
s 46
s 1822
= 3048 739
refl 3047
law 3050
subst 3049 46 1 287 3051
= 3045 739
add0 46
law 3054
refl 3043
law 3056
subst 3053 3042 46 3055 3057
subst 3046 3047 739 3052 3058
addS 46 0
law 3060
subst 3041 3043 739 3059 3061
mulS 45 1
law 3063
subst 3038 3039 739 3062 3064
intro 3065
gen 3066
mp 3030 3036 3067
mp 48 3026 3068
intro 3069
* 0 739
= 3071 0
imp 43 3072
all 3073
* 0 0
= 3075 0
ind 43
mul0 0
law 3078
mp 3076 3077 3079
* 0 6
= 3081 1
+ 42 0
+ 2892 0
= 3084 1
add0 42
law 3086
subst 3085 42 0 287 3087
mulS 0 1
law 3089
subst 3082 3083 0 3088 3090
intro 3091
gen 3092
mp 3074 3080 3093
mp 44 3070 3094
intro 3095
+ 17 739
= 3097 2778
imp 3098 37
imp 38 3099
all 3100
= 2706 2727
imp 3102 84
ind 38
= 17 1
subst 2709 2727 1 2731 287
= 1 2077
refl 2706
law 3108
subst 3107 2706 5 2711 3109
subst 3105 2706 1 3106 3110
intro 3111
mp 3103 3104 3112
= 2000 9
inj 25 8
law 3115
+ 92 6
= 3117 1
subst 3118 2778 9 2871 287
= 1 3117
addS 17 1
law 3121
refl 3097
law 3123
subst 3120 3097 2000 3122 3124
subst 2003 3097 9 3119 3125
mp 3114 3116 3126
mp 36 287 3127
intro 3128
intro 3129
gen 3130
mp 3101 3113 3131
gen 3132
gen 3133
mp 41 3096 3134
intro 3135
+ 92 18
= 3137 1
+ 870 5
= 3139 1
+ 1180 1
+ 964 1
= 3142 1194
spec 1153 17 1154
spec 3143 1 3144
= 3139 13
spec 1163 5 1164
refl 19
law 3148
subst 3146 18 1180 3147 3149
subst 3140 3141 31 3145 3150
= 1 3139
= 1481 1193
spec 1230 5 1231
spec 3153 1 3154
subst 3152 19 20 3155 3149
subst 3138 19 31 3151 3156
gen 3157
gen 3158
gen 3159
mp 35 3136 3160
intro 3161
+ 17 13
+ 115 17
= 1 3164
spec 1230 1 1231
spec 1152 5 3166
refl 26
law 3168
subst 3165 26 3163 3167 3169
= 3137 93
refl 20
law 3172
subst 3171 8 13 1241 3173
subst 3138 3163 26 3170 3174
subst 3140 20 26 3175 3155
gen 3176
gen 3177
gen 3178
mp 30 3162 3179
intro 3180
+ 18 739
+ 17 2778
= 3182 3183
imp 21 3184
all 3185
+ 8 0
+ 5 2727
= 3187 3188
ind 21
+ 18 0
= 3191 1
= 18 25
= 1 2706
refl 2727
law 3195
subst 3194 2727 1 2731 3196
refl 8
law 3198
subst 3193 1 2727 3197 3199
add0 8
law 3201
subst 3192 8 3188 3200 3202
mp 3189 3190 3203
+ 870 6
= 3205 1
s 19
s 3139
= 3208 1
s 20
s 3137
= 3211 1
+ 17 9
+ 92 2822
= 3214 93
= 1 2818
refl 2778
law 3217
subst 3216 2778 9 2871 3218
refl 3213
law 3220
subst 3215 9 2778 3219 3221
= 1 3214
addS 17 8
law 3224
subst 3223 3213 3210 3225 3221
subst 3212 3213 3183 3222 3226
= 3208 739
refl 3207
law 3229
subst 3228 19 20 287 3230
subst 3209 3210 3183 3227 3231
addS 18 1
law 3233
subst 3206 3207 3183 3232 3234
intro 3235
gen 3236
mp 3186 3204 3237
gen 3238
gen 3239
mp 24 3181 3240
intro 3241
+ 739 5
= 2778 3243
imp 14 3244
all 3245
= 2727 2
ind 14
+ 0 5
= 1 3249
refl 2
law 3251
subst 3250 2 1 2721 3252
subst 2707 1 2 3253 2731
mp 3247 3248 3254
= 2818 1
= 2822 1
s 13
+ 6 17
= 1 3259
spec 11 1 287
spec 10 5 3261
refl 3243
law 3263
subst 3260 3243 3258 3262 3264
= 2822 739
refl 9
law 3267
subst 3266 8 13 287 3268
subst 3257 3258 3243 3265 3269
subst 3256 9 3243 3270 2871
intro 3271
gen 3272
mp 3246 3255 3273
gen 3274
mp 16 3242 3275
intro 3276
+ 6 739
s 2778
= 3278 3279
imp 10 3280
all 3281
+ 739 0
s 2727
= 3283 3284
ind 10
+ 6 0
= 3287 1
= 6 739
refl 739
law 3290
subst 3289 1 2727 3197 3291
add0 739
law 3293
subst 3288 739 3284 3292 3294
mp 3285 3286 3295
+ 148 6
= 3297 1
s 7
+ 148 5
s 3300
= 3301 1
s 9
s 2822
= 3304 739
refl 3303
law 3306
subst 3305 9 2778 3219 3307
= 3301 739
refl 3299
law 3310
subst 3309 7 9 287 3311
subst 3302 3303 3279 3308 3312
addS 6 1
law 3314
subst 3298 3299 3279 3313 3315
intro 3316
gen 3317
mp 3282 3296 3318
gen 3319
mp 12 3277 3320
intro 3321
+ 0 739
= 3323 739
imp 3 3324
all 3325
+ 0 0
= 3327 0
ind 3
add0 0
law 3330
mp 3328 3329 3331
+ 0 6
= 3333 1
s 2
s 3249
= 3336 739
refl 3335
law 3338
subst 3337 2 1 287 3339
addS 0 1
law 3341
subst 3334 3335 739 3340 3342
intro 3343
gen 3344
mp 3326 3332 3345
mp 4 3322 3346"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n1 * n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False) → ((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False) → ((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (n0 + n3)) + n5) = (n1 + n2)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ ((n0 * n4) + (n3 * n4))) + n5) = ((n1 * n4) + (n2 * n4))) → False)) → False)))))))) → (((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2))) → (∃ n3 : Nat, ((n0 + n3) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n1 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2))) → (∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4)))) → (∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (n0 + n3)) + n5) = (n1 + n2))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ ((n0 * n4) + (n3 * n4))) + n5) = ((n1 * n4) + (n2 * n4))))))))))) ∧ (∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))))))))) :=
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
