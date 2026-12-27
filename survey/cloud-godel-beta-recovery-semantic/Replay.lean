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
+ 4 2
= 82 0
imp 83 10
all 84
imp 85 10
v n9
* 24 87
s 88
= 32 89
imp 90 10
all 91
imp 92 10
v n10
* 2 89
+ 95 6
= 94 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 93 101
imp 102 10
+ 6 2
v n5
= 104 105
imp 106 10
all 107
imp 108 10
imp 103 109
imp 30 110
all 111
all 112
= 14 0
imp 114 10
= 32 105
imp 116 10
all 117
imp 118 10
+ 5 2
* 31 40
s 121
= 120 122
imp 123 10
all 124
imp 125 10
* 2 122
+ 127 4
= 87 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
imp 135 10
imp 119 136
imp 137 10
imp 138 10
all 139
imp 140 10
imp 115 141
imp 142 10
imp 113 143
imp 144 10
imp 145 10
imp 86 146
imp 147 10
z
s 149
s 150
+ 151 2
* 150 6
s 153
= 152 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 150
= 14 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
s 33
= 25 168
imp 169 10
all 170
imp 171 10
* 24 6
s 173
+ 174 2
s 24
* 176 0
s 177
= 175 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 173
= 4 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 64 191
imp 172 192
all 193
all 194
s 105
s 196
* 197 6
s 198
= 120 199
imp 200 10
all 201
imp 202 10
* 2 199
+ 204 4
= 14 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 203 210
imp 211 10
imp 212 10
imp 195 213
imp 214 10
imp 215 10
imp 167 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
* 150 105
s 225
= 152 226
imp 227 10
all 228
imp 229 10
* 2 226
+ 231 150
= 26 232
imp 233 10
all 234
imp 235 10
imp 236 10
imp 230 237
imp 238 10
* 24 4
s 240
* 6 241
s 242
+ 243 2
* 176 33
s 245
= 244 246
imp 247 10
all 248
imp 249 10
* 2 246
+ 251 242
= 40 252
imp 253 10
all 254
imp 255 10
imp 256 10
imp 250 257
imp 258 10
imp 49 259
imp 30 260
all 261
all 262
* 5 105
s 264
= 32 265
imp 266 10
all 267
imp 268 10
* 2 265
+ 270 6
= 26 271
imp 272 10
all 273
imp 274 10
imp 275 10
imp 269 276
imp 277 10
= 32 14
imp 279 10
all 280
imp 281 10
= 25 33
imp 283 10
all 284
imp 285 10
* 24 94
s 287
= 32 288
imp 289 10
all 290
imp 291 10
v n11
* 2 288
+ 294 6
= 293 295
imp 296 10
all 297
imp 298 10
imp 299 10
imp 292 300
imp 301 10
* 1 26
s 303
* 304 6
+ 4 305
* 304 2
+ 14 307
= 306 308
imp 309 10
all 310
imp 311 10
imp 312 10
all 313
imp 314 10
imp 302 315
imp 286 316
all 317
all 318
imp 319 10
imp 282 320
imp 321 10
imp 322 10
all 323
imp 324 10
imp 278 325
imp 263 326
imp 239 327
imp 224 328
imp 148 329
all 330
all 331
all 332
all 333
all 334
all 335
all 336
all 337
+ 26 2
= 339 105
imp 340 10
all 341
imp 342 10
= 25 40
imp 344 10
all 345
imp 346 10
* 24 293
s 348
= 32 349
imp 350 10
all 351
imp 352 10
v n12
* 2 349
+ 355 6
= 354 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 353 361
imp 362 10
= 104 33
imp 364 10
all 365
imp 366 10
imp 363 367
imp 347 368
all 369
all 370
= 4 105
imp 372 10
= 32 33
imp 374 10
all 375
imp 376 10
s 26
+ 378 2
* 31 94
s 380
= 379 381
imp 382 10
all 383
imp 384 10
* 2 381
+ 386 26
= 293 387
imp 388 10
all 389
imp 390 10
imp 391 10
imp 385 392
imp 393 10
imp 394 10
imp 377 395
imp 396 10
imp 397 10
all 398
imp 399 10
imp 373 400
imp 401 10
imp 371 402
imp 403 10
imp 404 10
imp 343 405
imp 406 10
s 87
= 25 408
imp 409 10
all 410
imp 411 10
imp 412 192
all 413
all 414
s 168
* 416 6
s 417
= 379 418
imp 419 10
all 420
imp 421 10
* 2 418
+ 423 26
= 14 424
imp 425 10
all 426
imp 427 10
imp 428 10
imp 422 429
imp 430 10
imp 431 10
imp 415 432
imp 433 10
imp 434 10
imp 167 435
imp 436 10
imp 437 10
all 438
imp 439 10
imp 440 10
all 441
imp 442 10
* 150 33
s 444
= 152 445
imp 446 10
all 447
imp 448 10
* 2 445
+ 450 150
= 40 451
imp 452 10
all 453
imp 454 10
imp 455 10
imp 449 456
imp 457 10
* 24 26
s 459
* 6 460
s 461
+ 462 2
* 176 87
s 464
= 463 465
imp 466 10
all 467
imp 468 10
* 2 465
+ 470 461
= 94 471
imp 472 10
all 473
imp 474 10
imp 475 10
imp 469 476
imp 477 10
imp 103 478
imp 347 479
all 480
all 481
* 378 33
s 483
= 3 484
imp 485 10
all 486
imp 487 10
* 2 484
+ 489 0
= 40 490
imp 491 10
all 492
imp 493 10
imp 494 10
imp 488 495
imp 496 10
= 25 0
imp 498 10
all 499
imp 500 10
* 1 33
s 502
* 503 6
+ 105 504
* 503 2
+ 14 506
= 505 507
imp 508 10
all 509
imp 510 10
imp 511 10
all 512
imp 513 10
imp 363 514
imp 347 515
all 516
all 517
= 32 0
imp 519 10
all 520
imp 521 10
+ 4 504
= 523 507
imp 524 10
all 525
imp 526 10
imp 527 10
all 528
imp 529 10
imp 363 530
imp 347 531
all 532
all 533
= 6 2
imp 534 535
imp 522 536
imp 518 537
imp 501 538
imp 497 539
imp 482 540
imp 458 541
imp 443 542
imp 407 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
imp 554 10
imp 338 555
imp 556 10
+ 33 2
= 558 26
imp 559 10
all 560
imp 561 10
= 25 87
imp 563 10
all 564
imp 565 10
* 24 354
s 567
= 32 568
imp 569 10
all 570
imp 571 10
v n13
* 2 568
+ 574 6
= 573 575
imp 576 10
all 577
imp 578 10
imp 579 10
imp 572 580
imp 581 10
= 104 40
imp 583 10
all 584
imp 585 10
imp 582 586
imp 566 587
all 588
all 589
= 105 26
imp 591 10
= 32 40
imp 593 10
all 594
imp 595 10
+ 168 2
* 31 293
s 598
= 597 599
imp 600 10
all 601
imp 602 10
* 2 599
+ 604 33
= 354 605
imp 606 10
all 607
imp 608 10
imp 609 10
imp 603 610
imp 611 10
imp 612 10
imp 596 613
imp 614 10
imp 615 10
all 616
imp 617 10
imp 592 618
imp 619 10
imp 590 620
imp 621 10
imp 622 10
imp 562 623
imp 624 10
s 94
= 25 626
imp 627 10
all 628
imp 629 10
imp 630 192
all 631
all 632
s 40
s 634
* 635 6
s 636
= 597 637
imp 638 10
all 639
imp 640 10
* 2 637
+ 642 33
= 14 643
imp 644 10
all 645
imp 646 10
imp 647 10
imp 641 648
imp 649 10
imp 650 10
imp 633 651
imp 652 10
imp 653 10
imp 167 654
imp 655 10
imp 656 10
all 657
imp 658 10
imp 659 10
all 660
imp 661 10
* 150 40
s 663
= 152 664
imp 665 10
all 666
imp 667 10
* 2 664
+ 669 150
= 87 670
imp 671 10
all 672
imp 673 10
imp 674 10
imp 668 675
imp 676 10
* 6 35
s 678
+ 679 2
* 176 94
s 681
= 680 682
imp 683 10
all 684
imp 685 10
* 2 682
+ 687 678
= 293 688
imp 689 10
all 690
imp 691 10
imp 692 10
imp 686 693
imp 694 10
imp 302 695
imp 566 696
all 697
all 698
* 168 40
s 700
= 120 701
imp 702 10
all 703
imp 704 10
* 2 701
+ 706 4
= 87 707
imp 708 10
all 709
imp 710 10
imp 711 10
imp 705 712
imp 713 10
= 3 4
imp 715 10
all 716
imp 717 10
* 1 40
s 719
* 720 6
+ 26 721
* 720 2
+ 14 723
= 722 724
imp 725 10
all 726
imp 727 10
imp 728 10
all 729
imp 730 10
imp 582 731
imp 566 732
all 733
all 734
* 24 105
s 736
= 32 737
imp 738 10
all 739
imp 740 10
* 2 737
+ 742 6
= 0 743
imp 744 10
all 745
imp 746 10
imp 747 10
imp 741 748
imp 749 10
imp 302 750
imp 286 751
imp 735 752
imp 718 753
imp 714 754
imp 699 755
imp 677 756
imp 662 757
imp 625 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
all 768
all 769
imp 770 10
imp 557 771
imp 772 10
imp 773 10
imp 81 774
imp 775 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 142 127
+ 747 17
* 142 5
+ 748 749
* 142 1
+ 17 751
= 750 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
all 759
all 760
all 761
= 70 5
imp 763 89
all 764
imp 765 89
imp 207 123
imp 766 767
all 768
all 769
= 48 5
imp 771 89
all 772
imp 773 89
imp 774 206
all 775
imp 298 119
imp 766 777
all 778
all 779
= 70 142
imp 781 89
all 782
imp 783 89
= 70 127
imp 785 89
all 786
imp 787 89
imp 527 446
imp 398 789
all 790
imp 791 89
imp 788 792
imp 793 89
imp 794 89
imp 784 795
imp 796 89
imp 527 298
imp 398 798
all 799
imp 800 89
imp 446 801
imp 802 89
imp 803 89
imp 527 804
imp 805 89
imp 806 119
imp 797 807
all 808
all 809
all 810
all 811
imp 231 89
all 813
imp 814 89
imp 815 206
all 816
imp 298 298
imp 102 818
all 819
imp 820 89
imp 92 821
imp 822 89
imp 823 89
imp 102 824
imp 825 89
all 826
+ 69 1
= 828 127
imp 829 89
imp 453 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 259 838
all 839
all 840
= 17 0
= 1 127
imp 842 843
+ 268 5
= 845 142
imp 846 89
all 847
imp 848 89
imp 849 89
imp 453 850
imp 851 89
imp 523 852
imp 853 89
imp 844 854
imp 855 89
imp 832 856
all 857
all 858
all 859
all 860
= 5 0
= 1 17
imp 862 863
+ 70 5
= 865 127
imp 866 89
all 867
imp 868 89
imp 869 89
imp 409 870
imp 871 89
imp 255 872
imp 873 89
imp 864 874
imp 875 89
imp 876 89
all 877
imp 878 89
all 879
all 880
= 268 18
imp 882 89
all 883
imp 884 89
= 268 5
imp 886 89
all 887
imp 888 89
imp 885 889
imp 272 890
all 891
all 892
all 893
imp 885 272
imp 889 895
all 896
all 897
all 898
+ 17 163
+ 0 268
= 900 901
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 766
all 909
all 910
* 394 5
+ 142 912
* 394 1
+ 127 914
= 913 915
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
+ 127 912
+ 17 914
= 923 924
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
= 913 924
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 931 938
imp 922 939
all 940
all 941
all 942
all 943
+ 127 749
= 945 752
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
+ 17 749
+ 127 751
= 953 954
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 952 961
all 962
all 963
all 964
= 751 127
imp 966 89
all 967
imp 968 89
imp 952 931
imp 969 970
all 971
all 972
all 973
all 974
imp 766 908
all 976
all 977
imp 398 298
imp 527 979
all 980
imp 981 89
imp 527 982
imp 983 89
imp 984 89
imp 446 985
imp 986 89
imp 446 979
all 988
imp 989 89
imp 527 990
imp 991 89
imp 992 89
imp 298 993
imp 994 89
imp 987 995
imp 922 996
all 997
all 998
all 999
all 1000
imp 842 862
= 7 142
imp 1003 89
all 1004
imp 1005 89
+ 378 1
= 1007 142
imp 1008 89
imp 1006 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 523 1014
imp 1015 89
imp 1002 1016
imp 1017 89
imp 832 1018
all 1019
all 1020
all 1021
all 1022
imp 862 206
imp 255 835
imp 1025 89
imp 1024 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
all 1031
all 1032
= 695 394
imp 1034 89
all 1035
imp 1036 89
= 748 394
imp 1038 89
imp 1037 1039
imp 1040 89
= 7 394
imp 1042 89
all 1043
imp 1044 89
+ 749 1
= 1046 394
imp 1047 89
imp 1045 1048
imp 1049 89
= 127 5
= 17 1
imp 1052 89
imp 1051 1053
imp 1054 89
imp 1050 1055
imp 1041 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
imp 856 832
imp 1018 1064
imp 523 1065
all 1066
all 1067
all 1068
all 1069
imp 856 829
imp 1018 1071
all 1072
all 1073
all 1074
all 1075
+ 142 268
= 900 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 876 1084
all 1085
all 1086
all 1087
imp 446 298
imp 527 1089
all 1090
imp 1091 89
imp 298 1092
imp 1093 89
imp 1094 89
imp 446 1095
imp 1096 89
imp 446 798
all 1098
imp 1099 89
imp 446 1100
imp 1101 89
imp 1102 89
imp 298 1103
imp 1104 89
imp 1097 1105
all 1106
all 1107
all 1108
* 720 394
+ 1110 142
= 1111 549
* 720 17
+ 747 1113
* 720 1
+ 749 1115
+ 1116 542
= 1114 1117
+ 17 912
* 720 1119
* 549 127
+ 1120 1121
* 394 127
+ 1 1123
* 720 1124
* 549 5
+ 1125 1126
+ 1127 542
= 1122 1128
imp 1118 1129
imp 1112 1130
all 1131
all 1132
all 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
= 128 142
imp 1141 89
all 1142
imp 1143 89
* 542 127
* 394 17
+ 1145 1146
* 542 5
+ 1148 914
+ 1149 142
= 1147 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1097 1163
imp 1144 1164
all 1165
all 1166
all 1167
all 1168
all 1164
all 1170
all 1171
+ 1146 749
= 1173 954
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 255 1183
imp 1097 1184
all 1185
all 1186
all 1187
* 17 142
+ 1189 912
* 17 127
+ 1191 914
= 1190 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 922 1199
all 1200
all 1201
all 1202
all 1203
+ 161 912
+ 378 914
= 1205 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 922 1213
all 1214
all 1215
all 1216
all 1217
* 542 17
+ 1219 912
= 1220 915
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1006 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 523 1233
imp 766 1234
imp 797 1235
all 1236
all 1237
all 1238
all 1239
imp 119 766
all 1241
all 1242
= 59 51
imp 1244 89
all 1245
imp 1246 89
= 1 51
imp 1247 1248
all 1249
imp 298 1248
imp 1247 1251
all 1252
imp 89 89
imp 1253 1254
imp 1254 1253
imp 1256 89
imp 1255 1257
imp 1258 89
all 1259
= 127 0
= 5 17
imp 1261 1262
= 184 142
imp 1264 89
all 1265
imp 1266 89
+ 751 17
= 1268 127
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 389 1275
imp 1276 89
imp 1263 1277
imp 1278 89
imp 995 806
imp 1279 1280
all 1281
all 1282
all 1283
all 1284
imp 1097 89
all 1286
imp 1287 89
imp 405 1288
all 1289
all 1290
all 1291
all 1288
all 1293
imp 766 889
imp 272 1295
all 1296
all 1297
all 1298
* 378 1
= 1300 163
imp 1301 89
all 1302
imp 1303 89
imp 766 1304
all 1305
all 1306
all 1307
imp 842 89
imp 1304 766
imp 1309 1310
all 1311
all 1312
all 1313
= 268 394
imp 1315 89
all 1316
imp 1317 89
= 268 142
imp 1319 89
all 1320
imp 1321 89
= 59 542
imp 1323 89
all 1324
imp 1325 89
imp 398 527
imp 1326 1327
all 1328
imp 1329 89
imp 1322 1330
imp 1331 89
imp 1332 89
imp 1318 1333
imp 1334 89
* 17 394
= 59 1336
imp 1337 89
all 1338
imp 1339 89
= 59 1189
imp 1341 89
all 1342
imp 1343 89
= 59 1191
imp 1345 89
all 1346
imp 1347 89
imp 1344 1348
imp 1340 1349
imp 1335 1350
all 1351
all 1352
all 1353
all 1354
all 1355
imp 446 1251
all 1357
= 55 17
imp 1359 89
all 1360
imp 1361 89
imp 298 1247
imp 446 1363
all 1364
imp 1365 89
imp 97 1366
imp 1367 89
imp 1368 89
imp 1362 1369
imp 1370 89
imp 1358 1371
all 1372
all 1373
imp 446 1248
imp 298 1375
all 1376
= 59 378
imp 1378 89
all 1379
imp 1380 89
imp 1381 446
imp 446 1381
imp 1383 89
imp 1382 1384
imp 1385 89
imp 1377 1386
all 1387
all 1388
all 1389
imp 527 1248
imp 298 1391
all 1392
imp 1381 298
imp 298 1381
imp 1395 89
imp 1394 1396
imp 1397 89
imp 1393 1398
all 1399
all 1400
all 1401
imp 527 1251
all 1403
imp 1358 1404
imp 272 1405
all 1406
all 1407
all 1408
imp 1358 1377
all 1410
all 1411
= 59 747
imp 1413 89
all 1414
imp 1415 89
imp 1416 1251
all 1417
imp 1358 1418
imp 1404 1419
all 1420
all 1421
all 1422
+ 378 51
= 59 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 1251
all 1429
all 1430
all 1431
imp 405 216
imp 132 206
imp 1434 89
imp 1433 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
all 1440
all 1441
imp 147 129
imp 1144 206
imp 1444 89
imp 1443 1445
imp 1446 89
imp 1447 298
all 1448
+ 161 51
= 59 1450
imp 1451 89
all 1452
imp 1453 89
imp 1428 1248
imp 1454 1455
all 1456
imp 1449 1457
all 1458
all 1459
all 1460
s 51
+ 1462 1
* 51 5
s 1464
= 1463 1465
imp 1466 89
all 1467
imp 1468 89
* 1 1465
+ 1470 51
= 17 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1469 1476
imp 1477 89
= 184 0
imp 1479 89
all 1480
imp 1481 89
* 183 5
s 1483
+ 1484 1
s 183
* 1486 127
s 1487
= 1485 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 1483
= 142 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 355 1501
imp 1482 1502
all 1503
all 1504
imp 1478 89
imp 1505 1506
imp 1507 89
imp 1508 89
imp 1478 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
* 183 720
s 1518
= 7 1519
imp 1520 89
all 1521
imp 1522 89
v n9
* 1 1519
+ 1525 5
= 1524 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1523 1531
imp 1532 89
imp 1533 558
imp 541 1534
all 1535
all 1536
= 184 127
imp 1538 89
all 1539
imp 1540 89
= 394 673
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 671 1546
imp 1547 89
imp 1548 558
imp 1541 1549
imp 1537 1550
all 1551
all 1552
all 1553
all 1554
all 1555
all 1556
all 1557
imp 713 1502
all 1559
all 1560
imp 709 89
imp 1561 1562
imp 1563 89
imp 1564 89
imp 1478 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
s 542
= 184 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 1502
all 1579
all 1580
* 591 127
s 1582
+ 1583 1
s 591
* 1585 5
s 1586
= 1584 1587
imp 1588 89
all 1589
imp 1590 89
* 1 1587
+ 1592 1582
= 17 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1591 1598
imp 1599 89
imp 1600 89
imp 1581 1601
imp 1602 89
imp 1603 89
imp 1478 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1573 1612
all 1613
all 1614
imp 1573 89
all 1616
imp 1617 89
all 1618
= 695 1587
imp 1620 89
all 1621
imp 1622 89
+ 1592 127
= 17 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
imp 1631 89
imp 1581 1632
imp 1633 89
imp 1634 89
imp 1478 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
= 184 549
imp 1644 89
all 1645
imp 1646 89
imp 1647 1502
all 1648
all 1649
* 593 5
s 1651
= 695 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 127
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1650 1666
imp 1667 89
imp 1668 89
imp 1478 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
* 183 1
= 5 1678
imp 1679 89
imp 1677 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1643 1685
all 1686
all 1687
imp 1573 766
imp 255 1689
all 1690
all 1691
= 695 1465
imp 1693 89
all 1694
imp 1695 89
+ 1470 127
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 1505 1705
imp 1706 89
imp 1707 89
imp 1478 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 1248
all 1717
= 592 1652
imp 1719 89
all 1720
imp 1721 89
+ 1657 142
= 17 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
imp 1730 89
imp 1650 1731
imp 1732 89
imp 1733 89
imp 1478 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1677 119
imp 1742 1743
all 1744
all 1745
all 1746
+ 720 542
= 184 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 1502
all 1753
all 1754
+ 542 142
s 1756
* 1757 5
s 1758
= 695 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 127
= 17 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
imp 1772 89
imp 1755 1773
imp 1774 89
imp 1775 89
imp 1478 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 889
all 1785
all 1786
imp 1573 1787
all 1788
all 1789
= 184 720
imp 1791 89
all 1792
imp 1793 89
imp 1794 1502
all 1795
all 1796
* 1574 5
s 1798
= 592 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 142
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1797 1813
imp 1814 89
imp 1815 89
imp 1478 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1677 766
imp 1824 1825
all 1826
all 1827
imp 123 1828
all 1829
all 1830
imp 1573 889
all 1832
imp 123 1833
imp 255 1834
all 1835
all 1836
+ 394 1
= 1838 142
imp 1839 89
all 1840
imp 1841 89
s 720
= 184 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 1502
all 1848
all 1849
+ 593 1
s 1574
* 1852 5
s 1853
= 1851 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 394
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
imp 1867 89
imp 1850 1868
imp 1869 89
imp 1870 89
imp 1478 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
= 59 458
imp 1880 89
all 1881
imp 1882 89
= 59 667
imp 1884 89
all 1885
imp 1886 89
imp 1887 1248
imp 1883 1888
all 1889
imp 1045 1890
imp 201 1891
imp 1879 1892
imp 1842 1893
all 1894
all 1895
all 1896
all 1897
all 1898
imp 1533 393
imp 541 1900
all 1901
all 1902
imp 1262 89
* 6 549
s 1905
= 695 1906
imp 1907 89
all 1908
imp 1909 89
* 1 1906
+ 1911 127
= 720 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
imp 1919 89
imp 1006 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1904 1925
imp 1926 89
imp 1903 1927
imp 1928 89
imp 1929 89
imp 132 1930
imp 1931 89
* 51 142
s 1933
= 1463 1934
imp 1935 89
all 1936
imp 1937 89
* 1 1934
+ 1939 51
= 394 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
* 5 333
s 1948
+ 1949 1
* 1486 542
s 1951
= 1950 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 1948
= 549 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 558 1965
imp 541 1966
all 1967
all 1968
= 128 542
imp 1970 89
all 1971
imp 1972 89
* 313 549
s 1974
= 184 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 17
= 720 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
= 7 542
imp 1989 89
all 1990
imp 1991 89
= 59 411
imp 1993 89
all 1994
imp 1995 89
imp 1996 1248
imp 446 1997
all 1998
imp 1992 1999
imp 136 2000
imp 1988 2001
imp 1973 2002
all 2003
all 2004
all 2005
imp 1969 2006
imp 1947 2007
imp 1643 2008
imp 1932 2009
all 2010
all 2011
all 2012
all 2013
all 2014
all 2015
all 2016
+ 17 142
+ 2018 912
+ 17 127
+ 2020 914
= 2019 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 922
all 2029
all 2030
all 2031
all 2032
imp 922 2028
all 2034
all 2035
all 2036
all 2037
+ 127 17
+ 2039 751
= 945 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 889
imp 889 2047
imp 2049 89
imp 2048 2050
imp 2051 89
all 2052
all 2053
all 2054
= 751 5
imp 2056 89
all 2057
imp 2058 89
imp 922 2059
imp 2059 922
imp 2061 89
imp 2060 2062
imp 2063 89
imp 120 2064
all 2065
all 2066
all 2067
all 2068
+ 142 1148
* 542 1
+ 127 2071
= 2070 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
= 914 5
imp 2080 89
all 2081
imp 2082 89
= 2071 5
imp 2084 89
all 2085
imp 2086 89
imp 2083 766
imp 2087 2088
all 2089
imp 2090 89
imp 2059 2091
imp 2092 89
imp 2093 89
imp 2083 2094
imp 2095 89
+ 142 69
+ 127 70
= 2097 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2096 2105
imp 922 2106
imp 2079 2107
all 2108
all 2109
all 2110
all 2111
all 2112
imp 842 206
+ 163 1
= 2115 142
imp 2116 89
imp 1006 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 523 2122
imp 2123 89
imp 2114 2124
imp 2125 89
imp 2126 119
imp 1018 2127
all 2128
all 2129
all 2130
all 2131
= 2115 17
imp 2133 89
imp 1006 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 523 2139
imp 2140 89
imp 2114 2141
imp 2142 89
imp 2143 763
imp 272 2144
all 2145
all 2146
all 2147
= 0 0
imp 2149 206
= 246 0
imp 2151 89
all 2152
imp 2153 89
= 7 0
imp 2155 89
all 2156
imp 2157 89
* 0 5
+ 2159 1
= 2160 17
imp 2161 89
imp 2158 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2154 2167
imp 2168 89
imp 2150 2169
imp 2170 89
imp 2171 206
all 2172
all 2173
= 828 747
imp 2175 89
imp 453 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 255 2181
imp 2182 89
imp 1024 2183
imp 2184 89
imp 2059 766
imp 2083 2186
all 2187
imp 2188 89
imp 889 2189
imp 2190 89
imp 2191 89
imp 2059 2192
imp 2193 89
imp 2185 2194
imp 797 2195
all 2196
all 2197
all 2198
all 2199
= 70 69
imp 2201 89
all 2202
imp 2203 89
= 59 69
imp 2205 89
all 2206
imp 2207 89
= 1300 5
imp 2209 89
all 2210
imp 2211 89
imp 766 2212
imp 889 2213
all 2214
imp 2215 89
imp 2208 2216
imp 2217 89
imp 2218 89
imp 2204 2219
imp 2220 89
imp 1358 2221
all 2222
all 2223
+ 394 163
= 2225 1077
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
+ 394 69
+ 142 70
= 2233 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2232 2242
imp 2243 89
* 378 5
+ 394 2245
+ 142 1300
= 2246 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2244 2254
imp 2254 2244
imp 2256 89
imp 2255 2257
imp 2258 89
imp 1358 2259
all 2260
all 2261
all 2262
all 2263
v n10
* 183 2265
s 2266
= 7 2267
imp 2268 89
all 2269
imp 2270 89
v n11
* 1 2267
+ 2273 5
= 2272 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2271 2279
imp 2280 89
= 8 542
imp 2282 89
all 2283
imp 2284 89
imp 2281 2285
imp 1647 2286
all 2287
all 2288
= 127 142
imp 2290 89
* 6 1524
s 2292
= 1851 2293
imp 2294 89
all 2295
imp 2296 89
* 1 2293
+ 2298 394
= 2265 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2297 2304
imp 2305 89
imp 2306 89
imp 1992 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2291 2312
imp 2313 89
imp 2289 2314
imp 2315 89
imp 2316 89
imp 1842 2317
imp 2318 89
* 51 542
s 2320
= 1463 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 51
= 549 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
* 5 411
s 2335
+ 2336 1
* 1486 720
s 2338
= 2337 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 2335
= 1524 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
imp 1533 2352
imp 1647 2353
all 2354
all 2355
= 25 549
imp 2357 89
all 2358
imp 2359 89
* 715 5
+ 542 2361
* 715 1
+ 394 2363
= 2362 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 453 2371
all 2372
imp 2373 2241
imp 2241 2373
imp 2375 89
imp 2374 2376
imp 2377 89
imp 1533 2378
imp 2360 2379
all 2380
all 2381
imp 2356 2382
imp 2334 2383
imp 1879 2384
imp 2319 2385
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
all 2393
all 2394
+ 148 912
+ 2039 914
= 2396 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 922 2404
all 2405
all 2406
all 2407
all 2408
= 25 394
imp 2410 89
all 2411
imp 2412 89
* 183 2272
s 2414
= 7 2415
imp 2416 89
all 2417
imp 2418 89
v n12
* 1 2415
+ 2421 5
= 2420 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2419 2427
imp 2428 89
* 1975 5
+ 142 2430
* 1975 1
+ 17 2432
= 2431 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2429 2440
imp 541 2441
all 2442
all 2443
imp 2444 89
imp 409 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 558 2450
imp 2413 2451
all 2452
all 2453
imp 1969 2454
imp 1947 2455
imp 1643 2456
imp 1932 2457
all 2458
all 2459
all 2460
all 2461
all 2462
all 2463
all 2464
* 183 1524
s 2466
= 7 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 5
= 2265 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
= 8 394
imp 2481 89
all 2482
imp 2483 89
imp 2480 2484
imp 713 2485
all 2486
all 2487
= 17 127
imp 2489 89
* 6 720
s 2491
= 592 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 142
= 1524 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 89
imp 1045 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2490 2511
imp 2512 89
imp 2488 2513
imp 2514 89
imp 2515 89
imp 147 2516
imp 2517 89
s 549
= 184 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 1502
all 2524
all 2525
s 593
* 2527 5
s 2528
= 592 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 142
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
imp 2542 89
imp 2526 2543
imp 2544 89
imp 2545 89
imp 1478 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
* 51 394
s 2555
= 1463 2556
imp 2557 89
all 2558
imp 2559 89
* 1 2556
+ 2561 51
= 542 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
* 5 667
s 2570
+ 2571 1
* 1486 549
s 2573
= 2572 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 2570
= 720 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
imp 729 2587
imp 713 2588
all 2589
all 2590
* 591 394
s 2592
= 7 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 5
= 542 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
* 313 542
s 2607
* 2608 5
+ 142 2609
* 2608 1
+ 17 2611
= 2610 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2281 2619
imp 1647 2620
all 2621
all 2622
imp 2623 89
imp 409 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2606 2629
imp 2591 2630
imp 2569 2631
imp 2554 2632
imp 2518 2633
all 2634
all 2635
all 2636
all 2637
all 2638
all 2639
all 2640
all 2641
+ 2020 1
= 2643 5
imp 2644 89
all 2645
imp 2646 89
imp 201 2647
imp 952 2648
all 2649
all 2650
all 2651
+ 5 127
= 184 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 123
imp 952 2658
all 2659
all 2660
all 2661
imp 453 119
imp 1541 2663
imp 952 2664
all 2665
all 2666
all 2667
+ 542 1
= 2669 394
imp 2670 89
all 2671
imp 2672 89
= 8 549
imp 2674 89
all 2675
imp 2676 89
imp 2429 2677
imp 1794 2678
all 2679
all 2680
= 142 394
imp 2682 89
= 7 549
imp 2684 89
all 2685
imp 2686 89
+ 1574 1
* 6 2265
s 2689
= 2688 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 542
= 2272 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 89
imp 2687 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2683 2709
imp 2710 89
imp 2681 2711
imp 2712 89
imp 2713 89
imp 2673 2714
imp 2715 89
s 1524
= 184 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 1502
all 2722
all 2723
s 2519
* 2725 5
s 2726
= 2688 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 542
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 89
imp 2724 2741
imp 2742 89
imp 2743 89
imp 1478 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
* 51 549
s 2753
= 1463 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 51
= 720 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
* 5 544
s 2768
+ 2769 1
* 1486 1524
s 2771
= 2770 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 2768
= 2265 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2480 2785
imp 1794 2786
all 2787
all 2788
* 1574 549
s 2790
= 695 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 127
= 720 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
+ 394 2430
= 2805 2433
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2429 2812
imp 1794 2813
all 2814
all 2815
imp 1794 2441
all 2817
all 2818
imp 2819 119
imp 453 2820
imp 2816 2821
imp 1541 2822
imp 2804 2823
imp 2789 2824
imp 2767 2825
imp 2752 2826
imp 2716 2827
all 2828
all 2829
all 2830
all 2831
all 2832
all 2833
all 2834
all 2835
all 2836
all 2837
imp 1573 259
all 2839
all 2840
imp 1573 123
all 2842
all 2843
imp 1879 337
imp 393 2845
all 2846
all 2847
all 2848
all 2849
+ 549 1
= 2851 542
imp 2852 89
all 2853
imp 2854 89
= 184 1524
imp 2856 89
all 2857
imp 2858 89
* 183 2420
s 2860
= 7 2861
imp 2862 89
all 2863
imp 2864 89
v n13
* 1 2861
+ 2867 5
= 2866 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2865 2873
imp 2874 89
= 8 720
imp 2876 89
all 2877
imp 2878 89
imp 2875 2879
imp 2859 2880
all 2881
all 2882
= 394 542
imp 2884 89
= 7 720
imp 2886 89
all 2887
imp 2888 89
+ 2519 1
* 6 2272
s 2891
= 2890 2892
imp 2893 89
all 2894
imp 2895 89
* 1 2892
+ 2897 549
= 2420 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2896 2903
imp 2904 89
imp 2905 89
imp 2889 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2885 2911
imp 2912 89
imp 2883 2913
imp 2914 89
imp 2915 89
imp 2855 2916
imp 2917 89
s 2265
= 184 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 1502
all 2924
all 2925
s 1843
* 2927 5
s 2928
= 2890 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 549
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 89
imp 2926 2943
imp 2944 89
imp 2945 89
imp 1478 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
* 51 720
s 2955
= 1463 2956
imp 2957 89
all 2958
imp 2959 89
* 1 2956
+ 2961 51
= 1524 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2960 2967
imp 2968 89
* 5 715
s 2970
+ 2971 1
* 1486 2265
s 2973
= 2972 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 2970
= 2272 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2281 2987
imp 2859 2988
all 2989
all 2990
* 2519 720
s 2992
= 592 2993
imp 2994 89
all 2995
imp 2996 89
* 1 2993
+ 2998 142
= 1524 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2997 3004
imp 3005 89
= 695 142
imp 3007 89
all 3008
imp 3009 89
* 313 720
s 3011
* 3012 5
+ 542 3013
* 3012 1
+ 17 3015
= 3014 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 2875 3023
imp 2859 3024
all 3025
all 3026
= 7 411
imp 3028 89
all 3029
imp 3030 89
* 1 411
+ 3032 5
= 127 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
imp 2281 3040
imp 1647 3041
imp 3027 3042
imp 3010 3043
imp 3006 3044
imp 2991 3045
imp 2969 3046
imp 2954 3047
imp 2918 3048
all 3049
all 3050
all 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
all 3059
imp 2838 89
imp 2642 3061
imp 3062 89
imp 3060 89
imp 3063 3064
imp 3065 89
hyp
mp 746 3067 3067
mp 2642 3067 3067
mp 2838 3069 3067
intro 3070
mp 3063 3067 3071
mp 3060 3072 3067
intro 3073
mp 3066 3068 3074
intro 3075
intro 3076
= 7 2608
imp 3078 89
all 3079
imp 3080 89
* 1 2608
+ 3082 5
= 142 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
imp 3090 89
all 3091
= 394 722
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 719 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
= 542 348
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 337 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
all 3112
spec 365 17 3067
spec 3113 142 3114
spec 3102 5 3115
= 184 2608
imp 3117 89
all 3118
imp 3119 89
+ 3082 17
= 142 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3120 3126
imp 3127 89
* 591 549
s 3129
= 7 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 5
= 394 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
mp 3087 3067 3067
intro 3144
intro 3145
mp 3089 3067 3146
intro 3147
dne 3148
= 695 3130
imp 3150 89
all 3151
imp 3152 89
= 184 3130
imp 3154 89
all 3155
imp 3156 89
* 593 720
s 3158
* 3159 5
+ 127 3160
* 3159 1
+ 142 3162
= 3161 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
* 1574 1524
s 3171
* 3172 5
+ 142 3173
* 3172 1
+ 17 3175
= 3174 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
= 695 3159
imp 3184 89
all 3185
imp 3186 89
= 7 3159
imp 3188 89
all 3189
imp 3190 89
imp 3191 1052
imp 3187 3192
imp 3183 3193
* 2519 2265
s 3195
* 3196 5
+ 127 3197
* 3196 1
+ 17 3199
= 3198 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
= 184 3172
imp 3208 89
all 3209
imp 3210 89
= 7 3172
imp 3212 89
all 3213
imp 3214 89
imp 3215 119
imp 3211 3216
imp 3207 3217
all 3218
spec 2667 2608 3067
spec 3219 5 3220
spec 3194 17 3221
+ 542 3160
= 3223 3163
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
+ 542 3162
= 3161 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
+ 549 3175
= 3174 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
+ 549 3173
= 3247 3176
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 3183
imp 3246 3255
+ 394 3197
+ 127 3199
= 3257 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 3257 3200
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3207 3272
imp 3265 3273
all 3274
* 1843 2272
s 3276
* 3277 5
+ 142 3278
* 3277 1
+ 127 3280
= 3279 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
+ 127 3278
+ 17 3280
= 3289 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
= 3279 3290
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3297 3304
imp 3288 3305
all 3306
all 3307
spec 943 2608 3067
spec 3308 5 3309
spec 3275 142 3310
spec 3256 17 3311
+ 127 3162
= 3223 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
+ 17 3173
= 3321 3239
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3254 3328
+ 17 3197
= 3330 3258
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3207 3337
all 3338
spec 964 2608 3067
spec 3339 142 3340
spec 3329 5 3341
refl 5
law 3343
+ 142 3175
= 3321 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
+ 2611 5
* 3130 5
+ 3354 17
= 3355 1
= 1 394
refl 142
law 3358
subst 3357 142 3083 3067 3359
* 127 542
* 1 3361
* 1 542
+ 3363 5
+ 3362 3364
+ 1 3365
* 5 3130
+ 3367 17
= 1 3368
= 3368 1
+ 3362 3363
+ 1 3371
+ 3372 5
* 142 549
* 5 3374
* 5 549
+ 3375 3376
+ 5 3377
+ 3378 17
= 3379 1
+ 3371 5
+ 1 3381
+ 3377 17
+ 5 3383
= 3384 8
+ 3377 1
+ 3376 1
+ 3375 3387
= 3386 3388
* 394 720
* 17 3390
+ 3391 5
+ 3392 1
+ 3391 8
= 3393 3394
all 3395
spec 23 3362 3067
spec 3396 3363 3397
spec 3389 5 3398
refl 3382
law 3400
subst 3385 3381 3365 3399 3401
+ 3378 1
+ 5 3386
= 3403 3404
spec 23 1 3067
spec 22 3371 3406
spec 3405 5 3407
subst 3380 3382 3366 3402 3408
= 3368 42
= 3367 1
+ 3361 542
+ 51 3412
* 1 3413
+ 3374 549
+ 51 3415
* 5 3416
= 3417 1
* 1 3412
+ 52 3419
* 5 51
* 5 3415
+ 3421 3422
= 3423 1
+ 1 3419
+ 5 3422
= 3426 8
+ 3374 1
* 5 3428
+ 3375 59
= 3429 3430
spec 74 1 3067
spec 73 3361 3432
spec 3431 542 3433
refl 3425
law 3435
subst 3427 3419 3371 3434 3436
+ 1 3422
= 3423 3438
spec 53 1 3067
refl 3420
law 3441
subst 3439 52 1 3440 3442
subst 3424 3425 3372 3437 3443
* 5 246
+ 3421 59
= 3445 3446
spec 73 51 3432
spec 3447 3412 3448
subst 3418 3420 3372 3444 3449
= 3367 59
= 3130 1
+ 3412 51
+ 3415 51
= 3454 1
+ 51 542
+ 3361 3456
+ 3374 246
+ 51 3428
= 3458 3459
+ 3390 8
+ 3390 1
+ 5 3462
= 3461 3463
all 3464
spec 34 3361 3067
spec 3465 51 3466
spec 3460 542 3467
+ 542 51
+ 3361 3469
+ 549 51
+ 3374 3471
= 3472 3428
+ 1 549
= 2851 3474
spec 15 542 3067
spec 3475 51 3476
refl 3470
law 3478
subst 3473 3469 3456 3477 3479
+ 3415 1
+ 3374 2851
= 3481 3482
+ 3390 5
+ 3484 1
= 3485 3461
all 3486
spec 23 3361 3067
spec 3487 542 3488
spec 3483 51 3489
subst 3455 3470 3457 3480 3490
subst 3455 3457 3413 3468 3491
s 3412
= 1 3454
+ 3412 0
s 3495
+ 3415 0
s 3497
= 3498 208
add0 3412
law 3500
refl 3496
law 3502
subst 3499 3495 3412 3501 3503
addS 3412 0
law 3505
subst 3455 3496 3493 3504 3506
refl 3453
law 3508
subst 3494 3453 3493 3507 3509
= 3130 208
= 3129 1
+ 51 127
* 3513 542
+ 51 142
* 3515 549
= 3516 1
+ 542 3361
spec 3475 3361 3476
+ 2320 3361
+ 2753 3374
+ 1 3374
= 3521 3522
spec 56 542 3067
refl 3520
law 3525
subst 3523 2320 542 3524 3526
* 3515 1
+ 55 751
= 3528 3529
+ 51 5
* 3531 1
+ 55 59
= 3532 3533
all 3534
spec 80 51 3067
spec 3535 127 3536
spec 3530 542 3537
subst 3517 3520 3518 3527 3538
subst 3517 3518 3412 3519 3539
* 1 549
= 3129 3541
= 591 1
+ 127 51
+ 1 142
= 143 3545
spec 15 127 3067
spec 3546 51 3547
+ 142 51
= 1 3549
= 3549 1
+ 127 0
s 3552
+ 142 0
s 3554
= 3555 208
add0 127
law 3557
refl 3553
law 3559
subst 3556 3552 127 3558 3560
addS 127 0
law 3562
subst 3551 3553 313 3561 3563
refl 3544
law 3565
subst 3550 3544 313 3564 3566
subst 3543 3544 3513 3548 3567
refl 2607
law 3569
subst 3542 313 3513 3568 3570
subst 3512 3514 3412 3540 3571
refl 2608
law 3573
subst 3511 2607 3412 3572 3574
subst 3452 3493 3453 3510 3575
subst 3452 3453 3413 3492 3576
refl 3082
law 3578
subst 3451 2608 3413 3577 3579
subst 3411 3414 3372 3450 3580
refl 3083
law 3582
subst 3410 3082 3372 3581 3583
subst 3370 3373 3366 3409 3584
subst 3369 3083 3366 3585 3583
= 3355 42
= 3354 1
* 3413 1
* 3416 5
= 3590 1
* 3412 1
+ 55 3592
* 3415 5
+ 1464 3594
= 3595 1
+ 1 3592
+ 5 3594
= 3598 8
= 3594 1
* 3361 1
+ 3601 2071
* 3374 5
+ 3603 1126
= 3604 1
+ 3362 2071
+ 3375 1126
+ 3375 1
= 3607 3608
* 549 1
= 3610 3541
spec 66 542 3067
spec 3611 1 3612
refl 3606
law 3614
subst 3609 2071 3363 3613 3615
+ 1 1126
= 3604 3617
= 3603 1
* 127 3363
* 142 3376
= 3621 1
* 1 127
* 3623 542
* 5 142
* 3625 1
* 5 751
= 3626 3627
spec 86 1 3067
spec 85 127 3629
spec 3628 542 3630
* 268 542
* 749 549
= 3633 3541
* 1 142
= 751 3635
spec 66 127 3067
spec 3636 1 3637
refl 3632
law 3639
subst 3634 268 3623 3638 3640
= 1 3633
* 749 1
* 142 59
= 3643 3644
* 912 1
* 394 59
= 3646 3647
all 3648
spec 86 127 3067
spec 3649 1 3650
spec 3645 542 3651
subst 3642 3632 3620 3652 3640
subst 3622 3632 3624 3641 3653
subst 3622 3624 3362 3631 3654
* 127 2071
* 142 1126
= 3657 751
refl 3656
law 3659
subst 3658 2071 3363 3613 3660
* 3374 1
* 142 3610
= 3662 3663
spec 3649 542 3650
spec 3664 1 3665
subst 3619 3656 3620 3661 3666
subst 3619 3620 3362 3655 3667
refl 3602
law 3669
subst 3618 3601 3362 3668 3670
subst 3605 3606 3371 3616 3671
* 3415 1
+ 3662 3610
= 3673 3674
* 3484 1
* 3390 1
+ 3677 59
= 3676 3678
all 3679
spec 80 3361 3067
spec 3680 542 3681
spec 3675 1 3682
subst 3600 3602 3371 3672 3683
refl 3597
law 3685
subst 3599 3592 3371 3684 3686
+ 1 3594
= 3595 3688
spec 56 1 3067
refl 3593
law 3691
subst 3689 55 1 3690 3692
subst 3596 3597 3372 3687 3693
* 3416 1
+ 55 3673
= 3695 3696
spec 3535 3412 3536
spec 3697 1 3698
subst 3591 3593 3372 3694 3699
= 3354 64
refl 2611
law 3702
subst 3701 2608 3413 3577 3703
subst 3588 3589 3372 3700 3704
refl 3353
law 3706
subst 3587 2611 3372 3705 3707
subst 3356 3373 3366 3409 3708
subst 3356 3366 3083 3586 3709
subst 3356 3083 142 3360 3710
* 3172 127
+ 3712 17
+ 3713 3173
= 3714 3176
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
* 3196 127
+ 3722 17
+ 3723 3197
= 3724 3200
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
all 3731
spec 761 2608 3067
spec 3732 1 3733
spec 3721 5 3734
subst 3352 3353 142 3711 3735
subst 3254 5 5 3344 3736
mp 3320 3342 3737
mp 3238 3312 3738
* 591 2420
s 3740
= 695 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 127
= 2866 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
= 592 1524
imp 3755 89
all 3756
imp 3757 89
= 1851 2265
imp 3759 89
all 3760
imp 3761 89
* 593 2866
s 3763
= 7 3764
imp 3765 89
all 3766
imp 3767 89
v n14
* 1 3764
+ 3770 5
= 3769 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3768 3776
imp 3777 89
imp 3778 3254
imp 3762 3779
= 184 2272
imp 3781 89
all 3782
imp 3783 89
* 183 3769
s 3785
= 7 3786
imp 3787 89
all 3788
imp 3789 89
v n15
* 1 3786
+ 3792 5
= 3791 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3790 3798
imp 3799 89
* 313 2265
s 3801
* 3802 5
+ 720 3803
* 3802 1
+ 17 3805
= 3804 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3800 3813
imp 3784 3814
all 3815
spec 3816 127 3067
spec 3780 17 3817
mp 3758 3818 3067
mp 3754 3819 3067
mp 3230 3739 3820
mp 3170 3222 3821
mp 3157 3822 3067
s 2420
= 184 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 1502
all 3829
all 3830
+ 2717 1
s 2919
* 3833 5
s 3834
= 3832 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 1524
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3848 89
imp 3831 3849
imp 3850 89
imp 3851 89
imp 1478 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 128 720
imp 3861 89
all 3862
imp 3863 89
= 8 1524
imp 3865 89
all 3866
imp 3867 89
s 2866
= 184 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 1502
all 3874
all 3875
+ 2919 1
s 2272
s 3878
* 3879 5
s 3880
= 3877 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 2265
= 17 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
imp 3894 89
imp 3876 3895
imp 3896 89
imp 3897 89
imp 1478 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 3191
imp 3868 3907
= 8 2265
imp 3909 89
all 3910
imp 3911 89
s 3769
= 184 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 1502
all 3918
all 3919
+ 3878 1
s 3824
* 3922 5
s 3923
= 3921 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 2272
= 17 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
imp 3937 89
imp 3920 3938
imp 3939 89
imp 3940 89
imp 1478 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 2471
imp 3912 3950
all 3951
= 8 2272
imp 3953 89
all 3954
imp 3955 89
s 3791
= 184 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 1502
all 3962
all 3963
s 3869
* 3965 5
s 3966
= 1851 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 394
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3964 3981
imp 3982 89
imp 3983 89
imp 1478 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 337
imp 3956 3993
all 3994
all 3995
spec 2849 549 3067
spec 3996 542 3997
spec 3952 127 3998
spec 3908 17 3999
imp 3778 3868
imp 3762 4001
imp 3800 3912
imp 3784 4003
all 4004
all 4005
= 549 720
imp 4007 89
= 7 2265
imp 4009 89
all 4010
imp 4011 89
* 6 2866
s 4013
= 3832 4014
imp 4015 89
all 4016
imp 4017 89
* 1 4014
+ 4019 1524
= 3769 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4018 4025
imp 4026 89
imp 4027 89
imp 4012 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4008 4033
imp 4034 89
imp 4006 4035
+ 1524 1
= 4037 720
imp 4038 89
all 4039
imp 4040 89
imp 4036 89
imp 4042 89
imp 4041 4043
mp 4042 3067 3067
intro 4045
intro 4046
mp 4044 3067 4047
intro 4048
dne 4049
mp 4006 3067 3067
intro 4051
intro 4052
mp 4036 4050 4053
intro 4054
dne 4055
spec 4005 127 4056
spec 4002 17 4057
mp 3758 4058 3067
mp 3754 4059 3067
mp 3864 4000 4060
mp 3860 4061 3067
mp 3153 3823 4062
mp 1262 3067 4063
intro 4064
gen 4065
mp 3086 3149 4066
intro 4067
dne 4068
intro 4069
mp 3081 3067 3067
intro 4071
intro 4072
mp 3089 3067 4073
intro 4074
dne 4075
mp 3081 4070 4076
subst 3143 1 5 4077 3067
mp 3128 3067 4078
intro 4079
gen 4080
mp 3092 3116 4081
intro 4082
dne 4083
intro 4084
intro 4085
intro 4086
intro 4087
intro 4088
intro 4089
intro 4090
intro 4091
intro 4092
gen 4093
gen 4094
gen 4095
gen 4096
gen 4097
gen 4098
gen 4099
gen 4100
gen 4101
gen 4102
gen 4103
mp 3060 3077 4104
intro 4105
= 592 333
imp 4107 89
all 4108
imp 4109 89
= 7 591
imp 4111 89
all 4112
imp 4113 89
= 184 593
imp 4115 89
all 4116
imp 4117 89
= 1851 5
imp 4119 89
all 4120
imp 4121 89
imp 4122 201
imp 4118 4123
* 6 17
s 4125
= 695 17
imp 4127 89
all 4128
imp 4129 89
= 695 5
imp 4131 89
all 4132
imp 4133 89
imp 123 4134
imp 4130 4135
all 4136
spec 140 208 3067
spec 4137 313 4138
spec 4124 4126 4139
spec 190 1 3067
spec 189 127 4141
mp 393 4142 3067
mp 4114 4140 4143
= 128 333
imp 4145 89
all 4146
imp 4147 89
= 592 127
imp 4149 89
all 4150
imp 4151 89
= 1851 142
imp 4153 89
all 4154
imp 4155 89
imp 665 4122
imp 4156 4157
= 2688 17
imp 4159 89
all 4160
imp 4161 89
= 2688 5
imp 4163 89
all 4164
imp 4165 89
imp 123 4166
imp 4162 4167
all 4168
spec 140 313 3067
spec 4169 17 4170
spec 4158 4126 4171
= 695 2727
imp 4173 89
all 4174
imp 4175 89
+ 2732 127
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 2724 4185
imp 4186 89
imp 4187 89
imp 1478 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 4122
spec 2843 313 3067
spec 4197 17 4198
mp 1879 4199 3067
mp 4152 4172 4200
+ 332 1
= 4202 333
imp 4203 89
all 4204
imp 4205 89
= 128 332
imp 4207 89
all 4208
imp 4209 89
= 143 457
imp 4211 89
all 4212
imp 4213 89
+ 457 1
= 4215 5
imp 4216 89
all 4217
imp 4218 89
imp 4219 665
imp 4214 4220
= 1838 17
imp 4222 89
all 4223
imp 4224 89
= 1838 5
imp 4226 89
all 4227
imp 4228 89
imp 123 4229
imp 4225 4230
all 4231
spec 140 17 3067
spec 4232 4125 4233
spec 4221 4126 4234
* 51 127
+ 4236 1
= 4237 332
imp 4238 89
all 4239
imp 4240 89
= 128 4236
imp 4242 89
all 4243
imp 4244 89
= 143 1933
imp 4246 89
all 4247
imp 4248 89
+ 1933 1
= 4250 5
imp 4251 89
all 4252
imp 4253 89
imp 4254 665
imp 4249 4255
* 51 17
spec 4232 4257 4233
spec 4256 4125 4258
= 17 4257
= 127 1
imp 4261 665
spec 125 17 3067
spec 4262 4257 4263
= 1 4236
spec 56 17 3067
refl 4257
law 4267
subst 4265 4257 17 4266 4268
mp 4260 4264 4269
mp 4245 4259 4270
= 4202 332
imp 4272 89
all 4273
imp 4274 89
= 4250 457
imp 4276 89
all 4277
imp 4278 89
imp 4219 4254
imp 4279 4280
+ 2555 1
= 4282 17
imp 4283 89
all 4284
imp 4285 89
= 4282 5
imp 4287 89
all 4288
imp 4289 89
imp 123 4290
imp 4286 4291
all 4292
spec 140 4257 3067
spec 4293 4125 4294
spec 4281 4125 4295
= 128 127
imp 4297 89
all 4298
imp 4299 89
= 246 183
imp 4301 89
all 4302
imp 4303 89
= 246 313
imp 4305 89
all 4306
imp 4307 89
* 313 5
= 4250 4309
imp 4310 89
all 4311
imp 4312 89
imp 665 4313
imp 4308 4314
= 246 591
imp 4316 89
all 4317
imp 4318 89
+ 4257 1
= 4320 598
imp 4321 89
all 4322
imp 4323 89
imp 123 4324
imp 4319 4325
all 4326
= 4320 163
imp 4328 89
all 4329
imp 4330 89
imp 123 4331
imp 523 4332
all 4333
all 4334
spec 172 51 3067
spec 4335 6 4336
spec 4327 17 4337
spec 4315 17 4338
spec 250 5 3067
mp 4304 4339 4340
spec 107 17 3067
mp 4300 4341 4342
mp 4241 4296 4343
= 4125 4125
= 332 1
imp 4346 4219
spec 125 4125 3067
spec 4347 4125 4348
refl 4125
law 4350
mp 4345 4349 4351
mp 4275 4344 4352
mp 4241 4271 4353
mp 4210 4235 4354
+ 4125 51
= 4356 4126
spec 4204 51 3067
+ 332 51
= 4359 1
* 5 17
+ 4361 17
+ 51 4362
= 1 333
= 333 1
+ 4362 51
+ 1191 127
+ 4367 51
= 4368 1
+ 51 17
+ 4361 4370
+ 1191 246
+ 1191 1
+ 51 4373
= 4372 4374
* 127 142
+ 4376 8
+ 4376 1
+ 5 4378
= 4377 4379
all 4380
spec 34 4361 3067
spec 4381 51 4382
spec 4375 17 4383
+ 17 51
+ 4361 4385
+ 1191 3544
= 4387 4373
+ 1 127
= 128 4389
spec 15 17 3067
spec 4390 51 4391
refl 4386
law 4393
subst 4388 4385 4370 4392 4394
+ 4367 1
+ 1191 128
= 4396 4397
+ 4376 5
+ 4399 1
= 4400 4377
all 4401
spec 23 4361 3067
spec 4402 17 4403
spec 4398 51 4404
subst 4369 4386 4371 4395 4405
subst 4369 4371 4363 4384 4406
s 4362
= 1 4368
+ 4362 0
s 4410
+ 4367 0
s 4412
= 4413 208
add0 4362
law 4415
refl 4411
law 4417
subst 4414 4410 4362 4416 4418
addS 4362 0
law 4420
subst 4369 4411 4408 4419 4421
refl 4366
law 4423
subst 4409 4366 4408 4422 4424
= 333 208
* 3531 17
* 4370 127
= 4428 1
+ 17 4361
spec 4390 4361 4391
+ 4257 4361
+ 4236 1191
+ 1 1191
= 4433 4434
refl 4432
law 4436
subst 4435 4257 17 4266 4437
* 4370 1
+ 55 70
= 4439 4440
spec 3535 5 3536
spec 4441 17 4442
subst 4429 4432 4430 4438 4443
subst 4429 4430 4362 4431 4444
= 332 3623
= 183 1
+ 5 51
= 25 42
spec 15 5 3067
spec 4449 51 4450
= 1 4385
= 4385 1
+ 5 0
s 4454
+ 17 0
s 4456
= 4457 208
add0 5
law 4459
refl 4455
law 4461
subst 4458 4454 5 4460 4462
addS 5 0
law 4464
subst 4453 4455 6 4463 4465
refl 4448
law 4467
subst 4452 4448 6 4466 4468
subst 4447 4448 3531 4451 4469
subst 4446 6 3531 4470 4351
subst 4346 4427 4362 4445 4471
refl 4126
law 4473
subst 4426 4125 4362 4472 4474
subst 4365 4408 4366 4425 4475
subst 4365 4366 4363 4407 4476
subst 4364 4126 4363 4477 4474
+ 1 51
= 4359 4479
refl 4356
law 4481
subst 4480 4125 4362 4472 4482
subst 4360 4366 4363 4407 4483
subst 4360 4363 4126 4478 4484
mp 4357 4358 4485
intro 4486
mp 4206 4355 4487
mp 4148 4201 4488
mp 4110 4144 4489
intro 4490
intro 4491
gen 4492
gen 4493
gen 4494
gen 4495
mp 2850 4106 4496
intro 4497
imp 862 89
imp 207 136
imp 889 4500
spec 769 5 3067
spec 4501 1 4502
imp 1677 889
imp 523 4504
spec 1691 5 3067
spec 4505 1 4506
= 0 5
imp 4508 89
= 2 17
imp 4510 89
all 4511
imp 4512 89
= 0 1
imp 4514 89
imp 4515 259
imp 112 4516
spec 225 0 3067
spec 4517 5 4518
spec 112 5 3067
mp 4513 4519 4520
refl 0
law 4522
subst 206 0 5 3067 4523
mp 862 3067 4524
intro 4525
mp 4509 4521 4526
mp 255 4507 4527
mp 1573 4528 3067
mp 766 4503 4529
imp 259 4515
spec 204 0 3067
spec 4531 1 4532
imp 1677 259
spec 2840 5 3067
spec 4534 1 4535
mp 1573 4536 3067
mp 259 4533 4537
= 1 5
refl 1
law 4540
subst 4539 1 0 3067 4541
mp 4514 4538 4542
intro 4543
mp 207 4530 4544
mp 123 3067 4545
intro 4546
subst 863 5 0 3067 3344
spec 112 1 3067
subst 219 0 5 4548 4549
mp 123 3067 4550
intro 4551
mp 4499 4547 4552
intro 4553
dne 4554
intro 4555
gen 4556
gen 4557
mp 2844 4498 4558
intro 4559
imp 1643 259
all 4561
imp 2840 4562
all 4563
imp 1716 259
all 4565
ind 2840
spec 1717 1 3067
mp 1716 4568 3067
subst 4539 1 51 4569 4541
spec 250 0 3067
subst 259 51 1 4570 4571
intro 4572
gen 4573
mp 4566 4567 4574
= 695 2529
imp 4576 89
all 4577
imp 4578 89
+ 2534 127
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4579 4585
imp 4586 89
imp 4587 89
imp 2526 4588
imp 4589 89
imp 4590 89
imp 1478 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
= 695 1799
imp 4600 89
all 4601
imp 4602 89
+ 1804 127
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 89
imp 1797 4612
imp 4613 89
imp 4614 89
imp 1478 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 5 318
imp 4624 89
imp 4623 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4599 4630
spec 1687 5 3067
spec 4631 1 4632
mp 1643 4633 3067
subst 863 5 1678 3067 3344
= 246 598
imp 4636 89
all 4637
imp 4638 89
imp 259 4639
imp 4319 4640
spec 266 183 3067
spec 4641 1 4642
spec 250 17 3067
mp 4308 4643 4644
imp 4623 259
spec 4646 1 3067
mp 1677 4647 3067
mp 259 4645 4648
subst 259 1678 5 4635 4649
intro 4650
mp 1679 3067 3067
intro 4652
intro 4653
mp 1681 3067 4654
intro 4655
dne 4656
mp 1679 4651 4657
intro 4658
mp 1677 3067 3067
intro 4660
intro 4661
mp 1681 3067 4662
intro 4663
dne 4664
mp 1677 4659 4665
intro 4666
mp 1682 4667 3067
mp 255 3067 4668
intro 4669
gen 4670
mp 1684 4634 4671
intro 4672
dne 4673
intro 4674
gen 4675
intro 4676
gen 4677
mp 4564 4575 4678
mp 2841 4560 4679
intro 4680
imp 1006 1052
imp 3010 4682
imp 938 4683
+ 127 1148
+ 17 2071
= 4685 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 1045 119
imp 541 4694
imp 4693 4695
all 4696
spec 2667 17 3067
spec 4697 5 4698
spec 4684 1 4699
* 544 5
+ 142 4701
* 544 1
+ 127 4703
= 4702 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 2687 4711
all 4712
imp 4713 952
imp 952 4713
imp 4715 89
imp 4714 4716
= 2669 542
imp 4718 89
all 4719
imp 4720 89
= 2851 549
imp 4722 89
all 4723
imp 4724 89
= 7 2993
imp 4726 89
all 4727
imp 4728 89
+ 2998 5
= 1524 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
+ 394 2361
+ 142 2363
= 4738 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 2889 4746
all 4747
imp 4748 2105
imp 2105 4748
imp 4750 89
imp 4749 4751
imp 4752 89
imp 4737 4753
imp 4725 4754
= 25 720
imp 4756 89
all 4757
imp 4758 89
* 1519 5
+ 542 4760
* 1519 1
+ 394 4762
= 4761 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 453 4770
all 4771
imp 4772 2241
imp 2241 4772
imp 4774 89
imp 4773 4775
imp 4776 89
imp 2480 4777
imp 4759 4778
all 4779
= 25 1524
imp 4781 89
all 4782
imp 4783 89
* 2467 5
+ 549 4785
* 2467 1
+ 394 4787
= 4786 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 453 4795
all 4796
+ 542 69
= 4798 2234
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4797 4805
imp 4805 4797
imp 4807 89
imp 4806 4808
imp 4809 89
imp 2281 4810
imp 4784 4811
all 4812
all 4813
imp 2991 4814
imp 2969 4815
imp 2954 4816
imp 2918 4817
+ 720 1
= 4819 549
imp 4820 89
all 4821
imp 4822 89
= 184 2265
imp 4824 89
all 4825
imp 4826 89
* 183 2866
s 4828
= 7 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 5
= 3769 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
imp 4842 3868
imp 4827 4843
all 4844
all 4845
= 542 549
imp 4847 89
= 7 1524
imp 4849 89
all 4850
imp 4851 89
+ 1843 1
* 6 2420
s 4854
= 4853 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 720
= 2866 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
imp 4868 89
imp 4852 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4848 4874
imp 4875 89
imp 4846 4876
imp 4877 89
imp 4878 89
imp 4823 4879
imp 4880 89
= 184 3878
imp 4882 89
all 4883
imp 4884 89
imp 4885 1502
all 4886
all 4887
s 2717
* 4889 5
s 4890
= 4853 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 720
= 17 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
imp 4904 89
imp 4888 4905
imp 4906 89
imp 4907 89
imp 1478 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
* 51 1524
s 4917
= 1463 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 51
= 2265 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
* 5 1519
s 4932
+ 4933 1
* 1486 2272
s 4935
= 4934 4936
imp 4937 89
all 4938
imp 4939 89
* 1 4936
+ 4941 4932
= 2420 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4940 4947
imp 4948 89
imp 2429 4949
imp 4827 4950
all 4951
all 4952
= 25 2265
imp 4954 89
all 4955
imp 4956 89
* 2267 5
+ 542 4958
* 2267 1
+ 394 4960
= 4959 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 453 4968
all 4969
imp 4970 2241
imp 2241 4970
imp 4972 89
imp 4971 4973
imp 4974 89
imp 2429 4975
imp 4957 4976
all 4977
all 4978
imp 4953 4979
imp 4931 4980
imp 4916 4981
imp 4881 4982
all 4983
imp 4044 89
= 1851 3835
imp 4986 89
all 4987
imp 4988 89
+ 3840 394
= 17 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4989 4995
imp 4996 89
imp 4997 89
imp 3831 4998
imp 4999 89
imp 5000 89
imp 1478 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
* 51 2265
s 5010
= 1463 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 51
= 2272 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
* 1486 2420
s 5025
= 2337 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 2335
= 2866 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
imp 2875 5039
imp 3784 5040
all 5041
all 5042
= 25 2272
imp 5044 89
all 5045
imp 5046 89
imp 2875 2378
imp 5047 5048
all 5049
all 5050
imp 5043 5051
imp 5024 5052
imp 5009 5053
imp 4985 5054
all 5055
all 5056
+ 2265 1
= 5058 142
imp 5059 89
all 5060
imp 5061 89
= 184 2420
imp 5063 89
all 5064
imp 5065 89
* 183 3791
s 5067
= 7 5068
imp 5069 89
all 5070
imp 5071 89
v n16
* 1 5068
+ 5074 5
= 5073 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5072 5080
imp 5081 89
imp 5082 2285
imp 5066 5083
all 5084
all 5085
= 127 1524
imp 5087 89
= 7 2272
imp 5089 89
all 5090
imp 5091 89
* 6 3769
s 5093
= 1851 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 394
= 3791 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
imp 5107 89
imp 5092 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5088 5113
imp 5114 89
imp 5086 5115
imp 5116 89
imp 5117 89
imp 5062 5118
imp 5119 89
* 51 2272
s 5121
= 1463 5122
imp 5123 89
all 5124
imp 5125 89
* 1 5122
+ 5127 51
= 2420 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5126 5133
imp 5134 89
* 1486 2866
s 5136
= 2337 5137
imp 5138 89
all 5139
imp 5140 89
* 1 5137
+ 5142 2335
= 3769 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5141 5148
imp 5149 89
imp 4842 5150
imp 5066 5151
all 5152
all 5153
= 25 2420
imp 5155 89
all 5156
imp 5157 89
imp 4842 2378
imp 5158 5159
all 5160
all 5161
imp 5154 5162
imp 5135 5163
imp 1879 5164
imp 5120 5165
all 5166
all 5167
all 5168
* 183 5073
s 5170
= 7 5171
imp 5172 89
all 5173
imp 5174 89
v n17
* 1 5171
+ 5177 5
= 5176 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5175 5183
imp 5184 89
imp 5185 2285
imp 1647 5186
all 5187
all 5188
* 6 3791
s 5190
= 1851 5191
imp 5192 89
all 5193
imp 5194 89
* 1 5191
+ 5196 394
= 5073 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5195 5202
imp 5203 89
imp 5204 89
imp 1992 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 2291 5210
imp 5211 89
imp 5189 5212
imp 5213 89
imp 5214 89
imp 1842 5215
imp 5216 89
* 51 2420
s 5218
= 1463 5219
imp 5220 89
all 5221
imp 5222 89
* 1 5219
+ 5224 51
= 2866 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5223 5230
imp 5231 89
* 1486 3769
s 5233
= 2337 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 2335
= 3791 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
imp 3800 5247
imp 1647 5248
all 5249
all 5250
imp 3800 2378
imp 2360 5252
all 5253
all 5254
imp 5251 5255
imp 5232 5256
imp 1879 5257
imp 5217 5258
all 5259
all 5260
all 5261
all 5262
* 183 5176
s 5264
= 7 5265
imp 5266 89
all 5267
imp 5268 89
v n18
* 1 5265
+ 5271 5
= 5270 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5269 5277
imp 5278 89
imp 5279 2285
imp 1647 5280
all 5281
all 5282
* 6 5073
s 5284
= 1851 5285
imp 5286 89
all 5287
imp 5288 89
* 1 5285
+ 5290 394
= 5176 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5289 5296
imp 5297 89
imp 5298 89
imp 1992 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 2291 5304
imp 5305 89
imp 5283 5306
imp 5307 89
imp 5308 89
imp 1842 5309
imp 5310 89
= 3769 2327
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 2325 5316
imp 5317 89
= 5073 1526
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 1523 5323
imp 5324 89
= 5073 2345
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 2343 5330
imp 5331 89
imp 5325 5332
imp 1647 5333
all 5334
all 5335
imp 5325 2378
imp 2360 5337
all 5338
all 5339
imp 5336 5340
imp 5318 5341
imp 1879 5342
imp 5311 5343
all 5344
all 5345
all 5346
all 5347
all 5348
* 183 5270
s 5350
= 7 5351
imp 5352 89
all 5353
imp 5354 89
v n19
* 1 5351
+ 5357 5
= 5356 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5355 5363
imp 5364 89
imp 5365 2285
imp 1647 5366
all 5367
all 5368
* 6 5176
s 5370
= 1851 5371
imp 5372 89
all 5373
imp 5374 89
* 1 5371
+ 5376 394
= 5270 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5375 5382
imp 5383 89
imp 5384 89
imp 1992 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 2291 5390
imp 5391 89
imp 5369 5392
imp 5393 89
imp 5394 89
imp 1842 5395
imp 5396 89
imp 5397 2385
all 5398
all 5399
all 5400
all 5401
all 5402
all 5403
v n20
= 5405 2274
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 2271 5410
imp 5411 89
imp 5412 2285
imp 1647 5413
all 5414
all 5415
= 5356 2299
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 2297 5421
imp 5422 89
imp 5423 89
imp 1992 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 2291 5429
imp 5430 89
imp 5416 5431
imp 5432 89
imp 5433 89
imp 1842 5434
imp 5435 89
imp 5436 2385
all 5437
all 5438
all 5439
all 5440
all 5441
all 5442
all 5443
spec 2394 1524 3067
spec 5444 720 5445
spec 5404 549 5446
spec 5349 542 5447
spec 5263 394 5448
spec 5169 142 5449
spec 5057 127 5450
spec 4984 5 5451
spec 4818 1 5452
mp 2716 5453 3067
mp 2752 5454 3067
mp 2767 5455 3067
mp 2789 5456 3067
spec 4780 394 5457
spec 4755 17 5458
spec 107 394 3067
mp 4721 5459 5460
mp 2804 5461 3067
mp 4714 3067 3067
intro 5463
intro 5464
mp 4717 5462 5465
intro 5466
dne 5467
imp 2429 89
all 5469
imp 2875 89
all 5471
imp 5472 89
= 3769 348
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 337 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
all 5483
spec 365 2265 3067
spec 5484 1524 5485
spec 5473 1 5486
+ 142 2432
= 2805 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
+ 17 2430
= 5496 5488
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
* 591 720
s 5504
* 5505 5
+ 542 5506
* 5505 1
+ 127 5508
= 5507 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
+ 127 5506
+ 17 5508
= 5517 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 5507 5518
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5525 5532
imp 5516 5533
* 593 1524
s 5535
* 5536 5
+ 549 5537
* 5536 1
+ 127 5539
= 5538 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
+ 127 5537
+ 17 5539
= 5548 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 5538 5549
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5556 5563
imp 5547 5564
all 5565
* 1574 2265
s 5567
* 5568 5
+ 142 5569
* 5568 1
+ 127 5571
= 5570 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
+ 127 5569
+ 17 5571
= 5580 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
= 5570 5581
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5588 5595
imp 5579 5596
all 5597
all 5598
* 6 394
s 5600
spec 943 5601 3067
spec 5599 127 5602
spec 5566 1 5603
spec 5534 17 5604
= 695 1524
imp 5606 89
all 5607
imp 5608 89
* 313 2420
s 5610
= 7 5611
imp 5612 89
all 5613
imp 5614 89
* 1 5611
+ 5616 5
= 2866 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5615 5622
imp 5623 89
imp 5624 5532
imp 5609 5625
* 313 1524
s 5627
* 5628 5
+ 549 5629
* 5628 1
+ 17 5631
= 5630 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 4842 5639
imp 4827 5640
all 5641
spec 5642 5 3067
spec 5626 1 5643
mp 1794 5644 3067
mp 2429 5645 3067
mp 2812 5605 5646
+ 394 5506
= 5648 5518
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
+ 17 5506
+ 394 5508
= 5656 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5655 5664
+ 17 5537
= 5666 5540
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5556 5673
all 5674
spec 964 5601 3067
spec 5675 17 5676
spec 5665 1 5677
imp 5624 5655
imp 5609 5679
+ 542 5629
= 5681 5632
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 4842 5688
imp 4827 5689
all 5690
spec 5691 5 3067
spec 5680 1 5692
mp 1794 5693 3067
mp 2429 5694 3067
mp 2440 5678 5695
mp 5503 5647 5696
mp 5495 3067 5697
intro 5698
gen 5699
mp 5470 5487 5700
intro 5701
dne 5702
intro 5703
gen 5704
mp 4713 5468 5705
mp 952 4700 5706
mp 1541 5707 3067
mp 453 5708 3067
intro 5709
intro 5710
intro 5711
intro 5712
intro 5713
intro 5714
intro 5715
intro 5716
intro 5717
gen 5718
gen 5719
gen 5720
gen 5721
gen 5722
gen 5723
gen 5724
gen 5725
gen 5726
gen 5727
mp 2838 4681 5728
intro 5729
imp 294 1052
imp 136 5731
spec 229 5 3067
spec 5732 1 5733
+ 5 142
= 695 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 136
imp 938 5740
+ 5 394
= 184 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 123
imp 4693 5747
all 5748
spec 2661 17 3067
spec 5749 5 5750
spec 5741 1 5751
mp 952 5752 3067
= 128 2653
imp 5754 89
all 5755
imp 5756 89
imp 665 4134
imp 3010 5758
= 592 17
imp 5760 89
all 5761
imp 5762 89
= 592 5
imp 5764 89
all 5765
imp 5766 89
imp 123 5767
imp 5763 5768
all 5769
spec 140 6 3067
spec 5770 17 5771
spec 5759 42 5772
mp 1541 5773 3067
spec 5755 1 3067
spec 4390 1 4391
mp 4449 5775 5776
intro 5777
mp 5757 5774 5778
mp 2657 5753 5779
mp 123 5734 5780
= 7 2020
imp 5782 89
all 5783
imp 5784 89
= 184 5735
imp 5786 89
all 5787
imp 5788 89
imp 5789 123
imp 931 5790
spec 5749 1 5750
spec 5791 5 5792
+ 142 914
= 1119 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 938 5801
+ 17 1148
= 5803 2072
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 4693 5810
all 5811
spec 964 17 3067
spec 5812 5 5813
spec 5802 1 5814
mp 952 5815 3067
mp 961 5793 5816
= 128 2020
imp 5818 89
all 5819
imp 5820 89
imp 665 201
imp 1267 5822
+ 5 17
spec 4137 17 4138
spec 5823 5824 5825
mp 453 5826 3067
= 18 5824
spec 5819 5 3067
spec 4390 5 4391
mp 5828 5829 5830
intro 5831
mp 5821 5827 5832
mp 5785 5817 5833
mp 219 5781 5834
intro 5835
intro 5836
intro 5837
gen 5838
gen 5839
gen 5840
mp 2668 5730 5841
intro 5842
= 184 17
imp 5844 89
all 5845
imp 5846 89
spec 196 5 3067
+ 2653 1
= 5849 17
imp 5850 89
all 5851
imp 5852 89
= 695 2018
imp 5854 89
all 5855
imp 5856 89
+ 2018 1
= 5858 5
imp 5859 89
all 5860
imp 5861 89
imp 5862 4134
imp 5857 5863
spec 5770 42 5771
spec 5864 5 5865
mp 2657 5866 3067
imp 201 5862
imp 931 5868
+ 17 394
+ 5870 1
= 5871 5
imp 5872 89
all 5873
imp 5874 89
imp 201 5875
imp 4693 5876
all 5877
spec 2651 17 3067
spec 5878 1 5879
spec 5869 5 5880
mp 961 5881 5816
imp 302 453
spec 589 5 3067
spec 5883 1 5884
mp 215 5885 3067
mp 409 5882 5886
mp 5853 5867 5887
mp 5847 5848 5888
intro 5889
dne 5890
intro 5891
intro 5892
gen 5893
gen 5894
gen 5895
mp 2662 5843 5896
intro 5897
= 25 183
imp 5899 89
all 5900
imp 5901 89
= 128 313
imp 5903 89
all 5904
imp 5905 89
imp 4134 136
imp 5906 5907
= 143 17
imp 5909 89
all 5910
imp 5911 89
imp 123 665
imp 5912 5913
all 5914
spec 140 5 3067
spec 5915 6 5916
spec 5908 1 5917
spec 117 5 3067
mp 5902 5918 5919
mp 201 5920 3067
+ 127 142
+ 5922 1
= 5923 17
imp 5924 89
all 5925
imp 5926 89
= 174 17
imp 5928 89
all 5929
imp 5930 89
= 5923 150
imp 5932 89
all 5933
imp 5934 89
+ 142 394
+ 5936 1
= 5937 148
imp 5938 89
all 5939
imp 5940 89
= 149 5
imp 5942 89
all 5943
imp 5944 89
= 5937 5
imp 5946 89
all 5947
imp 5948 89
imp 5945 5949
imp 5941 5950
+ 394 542
+ 5952 1
= 5953 17
imp 5954 89
all 5955
imp 5956 89
= 5953 5
imp 5958 89
all 5959
imp 5960 89
imp 123 5961
imp 5957 5962
all 5963
spec 140 2020 3067
spec 5964 25 5965
spec 5951 5 5966
= 143 142
imp 5968 89
all 5969
imp 5970 89
+ 142 5
= 5937 5972
imp 5973 89
all 5974
imp 5975 89
imp 4229 5976
imp 5971 5977
= 1838 394
imp 5979 89
all 5980
imp 5981 89
+ 394 17
+ 5983 1
= 5984 505
imp 5985 89
all 5986
imp 5987 89
imp 123 5988
imp 5982 5989
all 5990
= 2669 127
imp 5992 89
all 5993
imp 5994 89
+ 542 17
+ 5996 1
= 5997 150
imp 5998 89
all 5999
imp 6000 89
imp 123 6001
imp 5995 6002
all 6003
all 6004
spec 159 17 3067
spec 6005 17 6006
spec 5991 127 6007
spec 5978 1 6008
mp 4300 6009 4342
imp 207 4229
imp 2083 6011
spec 769 127 3067
spec 6012 1 6013
+ 148 914
= 913 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 2059
imp 2059 6022
imp 6024 89
imp 6023 6025
+ 394 1148
+ 5983 2071
= 6027 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 2083
imp 2083 6035
imp 6037 89
imp 6036 6038
imp 6039 89
+ 127 1126
+ 2039 3610
= 6041 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 2087
imp 2087 6049
imp 6051 89
imp 6050 6052
imp 6053 89
all 6054
spec 2054 127 3067
spec 6055 17 6056
spec 6040 1 6057
mp 6023 3067 3067
intro 6059
intro 6060
mp 6026 6058 6061
intro 6062
dne 6063
= 6027 4686
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
= 1 150
refl 25
law 6073
subst 6072 25 5 3067 6074
subst 6071 5 25 6075 3067
mp 6022 6064 6076
mp 2059 6014 6077
mp 207 6078 3067
mp 665 6010 6079
mp 5935 5967 6080
= 150 1
imp 6082 5945
spec 125 25 3067
spec 6083 5 6084
mp 120 6085 3067
mp 5931 6081 6086
intro 6087
imp 4261 89
imp 5767 6089
spec 204 17 3067
spec 6090 5 6091
mp 4130 6092 3067
= 3552 1
= 3552 128
refl 4456
law 6096
subst 6095 0 1 4542 6097
subst 6094 25 5 3067 6098
= 1 3552
add0 17
law 6101
subst 6100 4456 17 6102 6097
subst 4261 4456 5 6099 6103
mp 37 6093 6104
intro 6105
mp 207 6088 6106
mp 5927 3067 6107
intro 6108
gen 6109
mp 122 5921 6110
intro 6111
dne 6112
intro 6113
intro 6114
gen 6115
gen 6116
gen 6117
mp 2652 5898 6118
intro 6119
* 593 542
s 6121
= 7 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 5
= 549 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
imp 2819 89
imp 409 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6135 6141
imp 5982 6142
= 25 542
imp 6144 89
all 6145
imp 6146 89
+ 142 3013
= 6148 3016
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 2875 6155
imp 541 6156
all 6157
all 6158
imp 6159 89
imp 409 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 729 6165
imp 6147 6166
all 6167
= 695 1854
imp 6169 89
all 6170
imp 6171 89
+ 1859 127
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
imp 6180 89
imp 1850 6181
imp 6182 89
imp 6183 89
imp 1478 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
= 1950 2339
imp 6193 89
all 6194
imp 6195 89
+ 2344 1948
= 1524 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6196 6202
imp 6203 89
imp 1533 6204
imp 1647 6205
all 6206
all 6207
imp 4842 2440
imp 541 6209
all 6210
all 6211
imp 6212 89
imp 409 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 1533 6218
imp 2360 6219
all 6220
all 6221
imp 6208 6222
imp 2334 6223
imp 6192 6224
imp 2319 6225
= 2669 17
imp 6227 89
all 6228
imp 6229 89
imp 2429 393
imp 1794 6231
all 6232
all 6233
= 5 394
imp 6235 89
= 695 2690
imp 6237 89
all 6238
imp 6239 89
+ 2695 127
= 2272 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 6240 6246
imp 6247 89
imp 6248 89
imp 2687 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6236 6254
imp 6255 89
imp 6234 6256
imp 6257 89
imp 6258 89
imp 6230 6259
imp 6260 89
= 1950 2772
imp 6262 89
all 6263
imp 6264 89
+ 2777 1948
= 2265 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 2480 6273
imp 1794 6274
all 6275
all 6276
imp 3800 2440
imp 541 6278
all 6279
all 6280
imp 6281 89
imp 409 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 2480 6287
imp 4759 6288
all 6289
all 6290
imp 6277 6291
imp 2767 6292
imp 1643 6293
imp 6261 6294
all 6295
imp 2875 393
imp 541 6297
all 6298
all 6299
= 695 2892
imp 6301 89
all 6302
imp 6303 89
+ 2897 127
= 2420 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6304 6310
imp 6311 89
imp 6312 89
imp 1006 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 1904 6318
imp 6319 89
imp 6300 6320
imp 6321 89
imp 6322 89
imp 132 6323
imp 6324 89
= 1950 2974
imp 6326 89
all 6327
imp 6328 89
+ 2979 1948
= 2272 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 2281 6337
imp 541 6338
all 6339
all 6340
imp 5082 2440
imp 541 6342
all 6343
all 6344
imp 6345 89
imp 409 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 2281 6351
imp 2413 6352
all 6353
all 6354
imp 6341 6355
imp 2969 6356
imp 1643 6357
imp 6325 6358
all 6359
all 6360
imp 4842 393
imp 541 6362
all 6363
all 6364
= 695 4855
imp 6366 89
all 6367
imp 6368 89
+ 4860 127
= 2866 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6377 89
imp 1006 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 1904 6383
imp 6384 89
imp 6365 6385
imp 6386 89
imp 6387 89
imp 132 6388
imp 6389 89
= 2265 1940
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 1938 6395
imp 6396 89
= 2420 551
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 548 6402
imp 6403 89
= 2420 1958
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 1956 6409
imp 6410 89
imp 6404 6411
imp 541 6412
all 6413
all 6414
imp 5185 2440
imp 541 6416
all 6417
all 6418
imp 6419 89
imp 409 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6404 6425
imp 2413 6426
all 6427
all 6428
imp 6415 6429
imp 6397 6430
imp 1643 6431
imp 6390 6432
all 6433
all 6434
all 6435
imp 3800 393
imp 541 6437
all 6438
all 6439
= 695 4014
imp 6441 89
all 6442
imp 6443 89
+ 4019 127
= 3769 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 6452 89
imp 1006 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 1904 6458
imp 6459 89
imp 6440 6460
imp 6461 89
imp 6462 89
imp 132 6463
imp 6464 89
imp 5279 2440
imp 541 6466
all 6467
all 6468
imp 6469 89
imp 409 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 558 6475
imp 2413 6476
all 6477
all 6478
imp 1969 6479
imp 1947 6480
imp 1643 6481
imp 6465 6482
all 6483
all 6484
all 6485
all 6486
imp 5325 393
imp 541 6488
all 6489
all 6490
= 3791 1912
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 1910 6496
imp 6497 89
imp 6498 89
imp 1006 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 1904 6504
imp 6505 89
imp 6491 6506
imp 6507 89
imp 6508 89
imp 132 6509
imp 6510 89
= 5356 2422
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 2419 6516
imp 6517 89
imp 6518 2440
imp 541 6519
all 6520
all 6521
imp 6522 89
imp 409 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 558 6528
imp 2413 6529
all 6530
all 6531
imp 1969 6532
imp 1947 6533
imp 1643 6534
imp 6511 6535
all 6536
all 6537
all 6538
all 6539
all 6540
spec 2464 549 3067
spec 6541 542 6542
spec 6487 394 6543
spec 6436 142 6544
spec 6361 127 6545
spec 6296 17 6546
spec 6226 5 6547
mp 2518 6548 3067
mp 2554 6549 3067
mp 2569 6550 3067
mp 2591 6551 3067
spec 6168 127 6552
spec 6143 1 6553
spec 107 127 3067
mp 5971 6554 6555
mp 2606 6556 3067
intro 6557
intro 6558
intro 6559
intro 6560
intro 6561
gen 6562
gen 6563
gen 6564
gen 6565
gen 6566
gen 6567
gen 6568
gen 6569
mp 2642 6120 6570
intro 6571
= 7 1952
imp 6573 89
all 6574
imp 6575 89
+ 1957 5
= 549 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6576 6582
imp 6583 89
imp 4118 2441
all 6585
all 6586
imp 6587 89
imp 409 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6584 6593
imp 541 6594
all 6595
imp 2453 6596
all 6597
= 2 142
imp 6599 89
all 6600
imp 6601 89
= 7 2556
imp 6603 89
all 6604
imp 6605 89
+ 2561 5
= 542 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 1482 2620
all 6615
all 6616
imp 6617 89
imp 409 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6614 6623
imp 6602 6624
all 6625
ind 2453
* 414 5
+ 0 6628
+ 17 415
= 6629 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 2480 6637
imp 1482 6638
all 6639
all 6640
imp 6641 89
imp 259 6642
imp 6643 89
spec 6621 0 3067
= 184 2321
imp 6646 89
all 6647
imp 6648 89
+ 2326 17
= 549 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
= 7 2321
imp 6658 89
all 6659
imp 6660 89
+ 2326 5
= 549 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6661 6667
imp 6668 89
imp 6669 119
imp 6657 6670
= 184 2754
imp 6672 89
all 6673
imp 6674 89
+ 2759 17
= 720 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6675 6681
imp 6682 89
= 7 2754
imp 6684 89
all 6685
imp 6686 89
+ 2759 5
= 720 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
imp 6695 119
imp 6683 6696
all 6697
= 184 3012
imp 6699 89
all 6700
imp 6701 89
* 1 3012
+ 6703 17
= 1524 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
= 7 3012
imp 6712 89
all 6713
imp 6714 89
+ 6703 5
= 1524 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6715 6721
imp 6722 89
imp 6723 119
imp 6711 6724
all 6725
all 6726
= 2265 492
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 490 6732
imp 6733 89
= 2265 647
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 646 6739
imp 6740 89
imp 6741 119
imp 6734 6742
all 6743
all 6744
all 6745
spec 660 394 3067
spec 6746 142 6747
spec 6727 0 6748
spec 6698 1 6749
spec 6671 51 6750
mp 6614 6751 3067
mp 2569 6752 3067
subst 4539 1 51 6753 4541
subst 259 51 1 6754 4571
mp 259 3067 6755
= 695 0
imp 6757 89
all 6758
imp 6759 89
imp 112 4134
imp 6760 6761
spec 5770 0 5771
spec 6762 5 6763
mp 1482 6764 3067
mp 4513 6765 4520
mp 5847 5848 6766
intro 6767
dne 6768
intro 6769
intro 6770
gen 6771
gen 6772
mp 6641 6756 6773
intro 6774
mp 6644 6645 6775
intro 6776
intro 6777
intro 6778
gen 6779
mp 6626 6627 6780
= 7 1975
imp 6782 89
all 6783
imp 6784 89
+ 1980 5
= 720 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6785 6791
imp 6792 89
imp 6793 89
all 6794
imp 1533 89
all 6796
imp 6797 89
= 2265 348
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 337 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
all 6808
spec 365 542 3067
spec 6809 394 6810
spec 6798 5 6811
imp 1578 6156
all 6813
all 6814
imp 6815 89
imp 453 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 713 6156
all 6822
all 6823
imp 6824 89
imp 409 6825
imp 6826 89
imp 6827 89
all 6828
= 143 549
imp 6830 89
all 6831
imp 6832 89
= 7 5505
imp 6834 89
all 6835
imp 6836 89
* 1 5505
+ 6838 5
= 1524 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
+ 142 5629
= 6847 5632
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 4842 6854
imp 1647 6855
all 6856
all 6857
imp 6858 89
imp 409 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6846 6864
imp 6833 6865
spec 6866 1 3067
= 695 542
imp 6868 89
all 6869
imp 6870 89
= 143 591
imp 6872 89
all 6873
imp 6874 89
imp 5767 665
imp 6875 6876
spec 4232 183 4233
spec 6877 394 6878
spec 117 17 3067
mp 5906 6879 6880
mp 6871 6881 3067
mp 1973 6867 6882
mp 6793 6883 3067
imp 2523 6855
all 6885
all 6886
imp 6887 89
imp 1006 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
* 593 2272
s 6894
= 7 6895
imp 6896 89
all 6897
imp 6898 89
* 1 6895
+ 6900 5
= 2420 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6899 6906
imp 6907 89
imp 6908 89
all 6909
spec 5473 127 5486
+ 142 3803
= 6912 3806
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 3800 6919
imp 1847 6920
all 6921
all 6922
imp 6923 89
imp 1045 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
* 2993 5
+ 2018 6930
* 2993 1
+ 127 6932
= 6931 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
* 2790 127
+ 17 6943
+ 6944 127
* 2791 5
+ 6945 6946
* 2791 1
+ 17 6948
= 6947 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
* 2592 5
+ 1 6957
spec 6941 6958 3067
* 2992 142
+ 127 6960
+ 6961 142
+ 6962 6930
+ 17 6932
= 6963 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
+ 17 6930
= 6972 6933
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
* 2593 5
+ 6980 1
+ 6958 5
* 6122 17
+ 6983 5
= 6984 1
* 142 394
* 5 6986
* 5 394
+ 6987 6988
+ 5 6989
+ 1 6990
* 6121 17
+ 5 6992
+ 6993 17
= 1 6994
= 6994 1
+ 1 6989
+ 6997 5
* 394 542
* 17 6999
* 17 542
+ 7000 7001
+ 5 7002
+ 7003 17
= 7004 1
+ 6989 5
+ 1 7006
+ 7002 17
+ 5 7008
= 7009 8
= 7008 1
+ 5 6988
+ 6987 7012
+ 7000 25
+ 7000 1
+ 17 7015
= 7014 7016
* 542 549
* 127 7018
+ 7019 8
+ 7019 1
+ 5 7021
= 7020 7022
all 7023
spec 34 6987 3067
spec 7024 5 7025
spec 7017 6988 7026
+ 6988 5
+ 6987 7028
+ 7001 17
+ 7000 7030
= 7031 7015
+ 7001 1
+ 1 7001
= 7033 7034
spec 15 6988 3067
spec 7035 5 7036
refl 7029
law 7038
subst 7032 7028 7012 7037 7039
+ 7002 1
+ 7000 7033
= 7041 7042
+ 7019 5
+ 7044 1
= 7045 7020
all 7046
spec 23 6987 3067
spec 7047 6988 7048
spec 7043 5 7049
subst 7011 7029 7013 7040 7050
subst 7011 7013 6990 7027 7051
refl 7007
law 7053
subst 7010 7006 6990 7052 7054
+ 7003 1
+ 5 7041
= 7056 7057
spec 22 6989 3406
spec 7058 5 7059
subst 7005 7007 6991 7055 7060
= 6994 42
= 6993 8
= 6992 1
+ 6986 394
* 7065 5
+ 6999 542
* 7067 17
= 7068 1
* 6986 5
+ 7070 912
* 6999 17
+ 7072 1219
= 7073 1
+ 6987 912
+ 7000 1219
= 7076 7015
= 2071 3363
spec 66 394 3067
spec 7078 5 7079
refl 7075
law 7081
subst 7077 912 6988 7080 7082
+ 1 1219
= 7073 7084
= 7072 1
* 142 6988
* 394 7001
= 7088 1
* 3625 394
* 1336 1
* 17 914
= 7091 7092
* 163 1
* 127 59
= 7094 7095
all 7096
spec 86 5 3067
spec 7097 142 7098
spec 7093 394 7099
* 749 394
* 1146 542
= 7102 3363
* 1 394
= 914 7104
spec 66 142 3067
spec 7105 5 7106
refl 7101
law 7108
subst 7103 749 3625 7107 7109
= 1 7102
* 1146 1
* 394 70
= 7112 7113
* 1148 1
* 542 59
= 7115 7116
all 7117
spec 86 142 3067
spec 7118 5 7119
spec 7114 394 7120
subst 7111 7101 7087 7121 7109
subst 7089 7101 7090 7110 7122
subst 7089 7090 6987 7100 7123
* 142 912
* 394 1219
= 7126 914
refl 7125
law 7128
subst 7127 912 6988 7080 7129
* 6999 1
* 394 2071
= 7131 7132
spec 7118 394 7119
spec 7133 5 7134
subst 7086 7125 7087 7130 7135
subst 7086 7087 6987 7124 7136
refl 7071
law 7138
subst 7085 7070 6987 7137 7139
subst 7074 7075 6989 7083 7140
* 7067 1
+ 7131 2071
= 7142 7143
+ 7018 5
* 7145 1
* 7018 1
+ 7147 59
= 7146 7148
all 7149
spec 80 6986 3067
spec 7150 394 7151
spec 7144 5 7152
subst 7069 7071 6989 7141 7153
* 1 17
= 6992 7155
= 6121 1
* 3515 394
+ 51 394
* 7159 542
= 7160 1
+ 394 6986
+ 1 542
= 2669 7163
spec 15 394 3067
spec 7164 6986 7165
+ 2555 6986
+ 2320 6999
+ 1 6999
= 7168 7169
spec 56 394 3067
refl 7167
law 7172
subst 7170 2555 394 7171 7173
* 7159 1
+ 55 914
= 7175 7176
spec 3535 142 3536
spec 7177 394 7178
subst 7161 7167 7162 7174 7179
subst 7161 7162 7065 7166 7180
= 6121 3363
= 593 1
+ 1 394
= 1838 7184
spec 15 142 3067
spec 7185 51 7186
+ 394 51
= 1 7188
= 7188 1
+ 394 0
s 7191
= 7192 208
add0 142
law 7194
refl 3555
law 7196
subst 7193 3554 142 7195 7197
addS 142 0
law 7199
subst 7190 3555 591 7198 7200
refl 3549
law 7202
subst 7189 3549 591 7201 7203
subst 7183 3549 3515 7187 7204
refl 2592
law 7206
subst 7182 591 3515 7205 7207
subst 7157 7158 7065 7181 7208
refl 6957
law 7210
subst 7156 2592 7065 7209 7211
subst 7064 7066 6989 7154 7212
refl 6958
law 7214
subst 7063 6957 6989 7213 7215
refl 6982
law 7217
subst 7062 6958 6997 7216 7218
subst 6996 6998 6991 7061 7219
subst 6995 6982 6991 7220 7218
+ 6990 1
+ 17 7002
+ 7223 5
= 7224 1
+ 5 6997
+ 127 8
+ 5 128
= 7227 7228
all 7229
spec 34 5 3067
spec 7230 1 7231
spec 32 6989 7232
+ 6989 1
+ 5 7234
+ 7002 5
+ 17 7236
= 7237 25
= 7236 1
+ 1 6988
+ 6987 7240
+ 7000 8
+ 5 7015
= 7242 7243
spec 7024 1 7025
spec 7244 6988 7245
+ 6988 1
+ 6987 7247
+ 7001 5
+ 7000 7249
= 7250 7015
spec 7035 1 7036
refl 7248
law 7253
subst 7251 7247 7240 7252 7254
spec 7043 1 7049
subst 7239 7248 7241 7255 7256
subst 7239 7241 6997 7246 7257
refl 7235
law 7259
subst 7238 7234 6997 7258 7260
+ 7223 1
+ 17 7041
= 7262 7263
= 174 7227
all 7265
spec 23 5 3067
spec 7266 6989 7267
spec 7264 1 7268
subst 7225 7235 7226 7261 7269
subst 7225 7226 6991 7233 7270
= 6984 13
= 6983 1
+ 51 7065
* 7274 5
+ 51 7067
* 7276 17
= 7277 1
+ 1464 7066
+ 4257 7068
= 7280 1
+ 5 7066
+ 17 7068
= 7283 25
refl 7282
law 7285
subst 7284 7066 6989 7154 7286
+ 1 7068
= 7280 7288
spec 56 5 3067
refl 7279
law 7291
subst 7289 1464 5 7290 7292
subst 7281 7282 6990 7287 7293
* 7276 1
+ 55 7142
= 7295 7296
spec 3535 7065 3536
spec 7297 5 7298
subst 7278 7279 6990 7294 7299
= 6983 7155
= 6122 1
+ 7065 51
+ 7067 51
= 7304 1
+ 6986 7159
+ 6999 246
+ 6999 1
+ 51 7308
= 7307 7309
+ 7018 8
+ 7018 1
+ 5 7312
= 7311 7313
all 7314
spec 34 6986 3067
spec 7315 51 7316
spec 7310 394 7317
+ 6986 7188
+ 6999 3469
= 7320 7308
spec 7164 51 7165
refl 7319
law 7323
subst 7321 7188 7159 7322 7324
+ 7067 1
+ 6999 2669
= 7326 7327
+ 7145 1
= 7329 7311
all 7330
spec 23 6986 3067
spec 7331 394 7332
spec 7328 51 7333
subst 7305 7319 7306 7325 7334
subst 7305 7306 7274 7318 7335
s 7065
= 1 7304
+ 7065 0
s 7339
+ 7067 0
s 7341
= 7342 208
add0 7065
law 7344
refl 7340
law 7346
subst 7343 7339 7065 7345 7347
addS 7065 0
law 7349
subst 7305 7340 7337 7348 7350
refl 7303
law 7352
subst 7338 7303 7337 7351 7353
= 6122 208
refl 2593
law 7356
subst 7355 2592 7065 7209 7357
subst 7302 7337 7303 7354 7358
subst 7302 7303 7274 7336 7359
refl 6980
law 7361
subst 7301 2593 7274 7360 7362
subst 7273 7275 6990 7300 7363
refl 6981
law 7365
subst 7272 6980 6990 7364 7366
subst 6985 7222 6991 7271 7367
subst 6985 6991 6982 7221 7368
* 2993 142
+ 7370 17
+ 7371 6930
= 7372 6964
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
* 1843 1524
s 7380
* 7381 127
+ 7382 17
* 7381 5
+ 7383 7384
* 7381 1
+ 17 7386
= 7385 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
all 7394
spec 761 2593 3067
spec 7395 5 7396
spec 7379 1 7397
subst 6979 6981 6982 7369 7398
subst 6971 1 1 4541 7399
mp 6956 6959 7400
intro 7401
* 313 2272
s 7403
* 7404 5
+ 142 7405
* 7404 1
+ 17 7407
= 7406 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 5082 7415
imp 2721 7416
all 7417
all 7418
imp 7419 89
imp 1992 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
+ 1219 7384
+ 127 7386
= 7426 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 4729 7435
imp 7436 89
imp 7437 89
all 7438
= 246 2791
imp 7440 89
all 7441
imp 7442 89
= 55 142
imp 7444 89
all 7445
imp 7446 89
= 55 2791
imp 7448 89
all 7449
imp 7450 89
= 59 2993
imp 7452 89
all 7453
imp 7454 89
imp 7455 1247
imp 398 7456
all 7457
imp 7458 89
imp 7451 7459
imp 7460 89
imp 7461 89
imp 7447 7462
imp 7463 89
= 55 394
imp 7465 89
all 7466
imp 7467 89
= 55 2993
imp 7469 89
all 7470
imp 7471 89
= 59 7381
imp 7473 89
all 7474
imp 7475 89
imp 7476 1247
imp 1326 7477
all 7478
imp 7479 89
imp 7472 7480
imp 7481 89
imp 7482 89
imp 7468 7483
imp 7484 89
= 246 2993
imp 7486 89
all 7487
imp 7488 89
= 7 7381
imp 7490 89
all 7491
imp 7492 89
* 549 17
* 2717 2265
s 7495
* 7496 5
+ 7494 7497
* 7496 1
+ 127 7499
= 7498 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7493 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7489 7513
imp 97 7514
imp 7485 7515
= 70 542
imp 7517 89
all 7518
imp 7519 89
= 70 7381
imp 7521 89
all 7522
imp 7523 89
= 59 549
imp 7525 89
all 7526
imp 7527 89
= 59 7496
imp 7529 89
all 7530
imp 7531 89
imp 7532 446
imp 7528 7533
all 7534
imp 7535 89
imp 7524 7536
imp 7537 89
imp 7538 89
imp 7520 7539
imp 7540 89
= 246 7381
imp 7542 89
all 7543
imp 7544 89
= 7 7496
imp 7546 89
all 7547
imp 7548 89
* 2919 2272
s 7550
* 7551 5
+ 1113 7552
* 7551 1
+ 127 7554
= 7553 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7549 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7545 7568
imp 766 7569
imp 7541 7570
all 7571
= 70 549
imp 7573 89
all 7574
imp 7575 89
= 59 720
imp 7577 89
all 7578
imp 7579 89
imp 7580 789
all 7581
imp 7582 89
imp 788 7583
imp 7584 89
imp 7585 89
imp 7576 7586
imp 7587 89
* 1524 17
+ 7589 912
= 7590 915
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 1006 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 523 7603
imp 766 7604
imp 7588 7605
all 7606
all 7607
spec 1239 127 3067
spec 7608 6122 7609
spec 7572 51 7610
spec 7516 1 7611
spec 97 127 3067
mp 7447 3067 7613
spec 97 6122 3067
mp 7451 3067 7615
spec 1242 1 3067
spec 1241 51 7617
imp 7476 1248
imp 1326 7619
= 2890 2265
imp 7621 89
all 7622
imp 7623 89
* 2519 2272
s 7625
= 1851 7626
imp 7627 89
all 7628
imp 7629 89
* 1 7626
+ 7631 394
= 2420 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7630 7637
imp 7638 89
= 2851 2265
imp 7640 89
all 7641
imp 7642 89
= 4819 2272
imp 7644 89
all 7645
imp 7646 89
* 1843 2420
s 7648
= 2688 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 542
= 2866 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
= 4819 5
imp 7663 89
all 7664
imp 7665 89
= 59 2267
imp 7667 89
all 7668
imp 7669 89
imp 7670 1248
imp 7528 7671
all 7672
imp 5092 7673
imp 7666 7674
imp 7662 7675
imp 7647 7676
= 4037 2420
imp 7678 89
all 7679
imp 7680 89
* 2717 2866
s 7682
= 184 7683
imp 7684 89
all 7685
imp 7686 89
* 1 7683
+ 7688 17
= 3769 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7687 7694
imp 7695 89
= 4037 5
imp 7697 89
all 7698
imp 7699 89
= 7 2420
imp 7701 89
all 7702
imp 7703 89
= 59 2415
imp 7705 89
all 7706
imp 7707 89
imp 7708 1248
imp 446 7709
all 7710
imp 7704 7711
imp 7700 7712
imp 7696 7713
imp 7681 7714
all 7715
= 128 2866
imp 7717 89
all 7718
imp 7719 89
* 313 3769
s 7721
= 184 7722
imp 7723 89
all 7724
imp 7725 89
* 1 7722
+ 7727 17
= 3791 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7726 7733
imp 7734 89
= 7 2866
imp 7736 89
all 7737
imp 7738 89
= 59 2861
imp 7740 89
all 7741
imp 7742 89
imp 7743 1248
imp 446 7744
all 7745
imp 7739 7746
imp 136 7747
imp 7735 7748
imp 7720 7749
all 7750
all 7751
* 5 2267
s 7753
+ 7754 1
= 7755 5137
imp 7756 89
all 7757
imp 7758 89
+ 5142 7753
= 3769 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7759 7765
imp 7766 89
imp 4842 7767
imp 5066 7768
all 7769
all 7770
= 5058 1524
imp 7772 89
all 7773
imp 7774 89
imp 5082 3956
imp 5066 7776
all 7777
all 7778
= 720 1524
imp 7780 89
= 3877 5094
imp 7782 89
all 7783
imp 7784 89
+ 5099 2265
= 3791 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 7793 89
imp 5092 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7781 7799
imp 7800 89
imp 7779 7801
imp 7802 89
imp 7803 89
imp 7775 7804
imp 7805 89
+ 2272 1
= 7807 2265
imp 7808 89
all 7809
imp 7810 89
= 184 2866
imp 7812 89
all 7813
imp 7814 89
= 8 2420
imp 7816 89
all 7817
imp 7818 89
imp 5185 7819
imp 7815 7820
all 7821
all 7822
= 1524 2265
imp 7824 89
= 3921 5191
imp 7826 89
all 7827
imp 7828 89
+ 5196 2272
= 5073 7830
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7829 7835
imp 7836 89
imp 7837 89
imp 7704 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7825 7843
imp 7844 89
imp 7823 7845
imp 7846 89
imp 7847 89
imp 7811 7848
imp 7849 89
= 695 3924
imp 7851 89
all 7852
imp 7853 89
+ 3929 127
= 17 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
imp 7862 89
imp 3920 7863
imp 7864 89
imp 7865 89
imp 1478 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
= 1950 5234
imp 7875 89
all 7876
imp 7877 89
+ 5239 1948
= 3791 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7878 7884
imp 7885 89
imp 3800 7886
imp 7815 7887
all 7888
all 7889
= 128 3769
imp 7891 89
all 7892
imp 7893 89
* 313 3791
s 7895
= 184 7896
imp 7897 89
all 7898
imp 7899 89
* 1 7896
+ 7901 17
= 5073 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7900 7907
imp 7908 89
= 7 3769
imp 7910 89
all 7911
imp 7912 89
imp 7913 1999
imp 136 7914
imp 7909 7915
imp 7894 7916
all 7917
all 7918
all 7919
imp 7890 7920
imp 5232 7921
imp 7874 7922
imp 7850 7923
+ 2420 1
= 7925 17
imp 7926 89
all 7927
imp 7928 89
= 184 3769
imp 7930 89
all 7931
imp 7932 89
imp 5279 393
imp 7933 7934
all 7935
all 7936
= 5 2272
imp 7938 89
= 695 5285
imp 7940 89
all 7941
imp 7942 89
+ 5290 127
= 5176 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
imp 7951 89
imp 7739 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7939 7957
imp 7958 89
imp 7937 7959
imp 7960 89
imp 7961 89
imp 7929 7962
imp 7963 89
* 51 2866
s 7965
= 1463 7966
imp 7967 89
all 7968
imp 7969 89
* 1 7966
+ 7971 51
= 3769 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7970 7977
imp 7978 89
* 1486 3791
s 7980
= 1950 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 1948
= 5073 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
imp 5082 7994
imp 7933 7995
all 7996
all 7997
= 128 3791
imp 7999 89
all 8000
imp 8001 89
* 313 5073
s 8003
= 184 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 17
= 5176 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
= 7 3791
imp 8018 89
all 8019
imp 8020 89
imp 8021 1999
imp 136 8022
imp 8017 8023
imp 8002 8024
all 8025
all 8026
all 8027
imp 7998 8028
imp 7979 8029
imp 1643 8030
imp 7964 8031
all 8032
imp 5365 393
imp 541 8034
all 8035
all 8036
= 695 5371
imp 8038 89
all 8039
imp 8040 89
+ 5376 127
= 5270 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
imp 8049 89
imp 1006 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 1904 8055
imp 8056 89
imp 8037 8057
imp 8058 89
imp 8059 89
imp 132 8060
imp 8061 89
* 51 3769
s 8063
= 1463 8064
imp 8065 89
all 8066
imp 8067 89
* 1 8064
+ 8069 51
= 3791 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
* 1486 5073
s 8078
= 1950 8079
imp 8080 89
all 8081
imp 8082 89
* 1 8079
+ 8084 1948
= 5176 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8083 8090
imp 8091 89
imp 5185 8092
imp 541 8093
all 8094
all 8095
* 313 5176
s 8097
= 184 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 17
= 5270 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
imp 8111 2001
imp 1973 8112
all 8113
all 8114
all 8115
imp 8096 8116
imp 8077 8117
imp 1643 8118
imp 8062 8119
all 8120
all 8121
* 183 5356
s 8123
= 7 8124
imp 8125 89
all 8126
imp 8127 89
* 1 8124
+ 8129 5
= 5405 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8128 8135
imp 8136 89
imp 8137 393
imp 541 8138
all 8139
all 8140
* 6 5270
s 8142
= 695 8143
imp 8144 89
all 8145
imp 8146 89
* 1 8143
+ 8148 127
= 5356 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8147 8154
imp 8155 89
imp 8156 89
imp 1006 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 1904 8162
imp 8163 89
imp 8141 8164
imp 8165 89
imp 8166 89
imp 132 8167
imp 8168 89
= 5073 1940
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 1938 8174
imp 8175 89
= 5270 551
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 548 8181
imp 8182 89
= 5270 1958
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 1956 8188
imp 8189 89
imp 8183 8190
imp 541 8191
all 8192
all 8193
= 5356 1981
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 1979 8199
imp 8200 89
imp 8201 2001
imp 1973 8202
all 8203
all 8204
all 8205
imp 8194 8206
imp 8176 8207
imp 1643 8208
imp 8169 8209
all 8210
all 8211
all 8212
* 183 5405
s 8214
= 7 8215
imp 8216 89
all 8217
imp 8218 89
v n21
* 1 8215
+ 8221 5
= 8220 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8219 8227
imp 8228 89
imp 8229 393
imp 541 8230
all 8231
all 8232
* 6 5356
s 8234
= 695 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 127
= 5405 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
imp 8248 89
imp 1006 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 1904 8254
imp 8255 89
imp 8233 8256
imp 8257 89
imp 8258 89
imp 132 8259
imp 8260 89
imp 8261 2009
all 8262
all 8263
all 8264
all 8265
v n22
= 8267 1526
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 1523 8272
imp 8273 89
imp 8274 393
imp 541 8275
all 8276
all 8277
= 8220 1912
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 1910 8283
imp 8284 89
imp 8285 89
imp 1006 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 1904 8291
imp 8292 89
imp 8278 8293
imp 8294 89
imp 8295 89
imp 132 8296
imp 8297 89
imp 8298 2009
all 8299
all 8300
all 8301
all 8302
all 8303
spec 2016 2866 3067
spec 8304 2420 8305
spec 8266 2272 8306
spec 8213 2265 8307
spec 8122 1524 8308
spec 8033 720 8309
spec 7924 549 8310
mp 7806 8311 3067
mp 3906 8312 3067
mp 5135 8313 3067
mp 7771 8314 3067
spec 7752 542 8315
spec 7716 142 8316
spec 7677 542 8317
= 2851 2519
imp 8319 89
all 8320
imp 8321 89
= 4819 1843
imp 8323 89
all 8324
imp 8325 89
= 4853 5
imp 8327 89
all 8328
imp 8329 89
imp 8330 7666
imp 8326 8331
= 4037 17
imp 8333 89
all 8334
imp 8335 89
imp 123 7700
imp 8336 8337
all 8338
spec 140 542 3067
spec 8339 1574 8340
spec 8332 1524 8341
spec 117 542 3067
mp 8322 8342 8343
mp 7624 8344 3067
mp 7643 8318 8345
mp 7639 8346 3067
spec 107 542 3067
mp 4725 8347 8348
mp 7624 8349 3067
spec 7620 1 8350
mp 398 8351 3067
mp 7455 8352 3067
mp 1248 7618 8353
intro 8354
intro 8355
gen 8356
mp 7458 7616 8357
intro 8358
mp 7461 7614 8359
intro 8360
mp 7464 7612 8361
spec 97 1 3067
mp 97 8362 8363
spec 250 6121 3067
mp 7443 8364 8365
* 5611 5
+ 142 8367
* 5611 1
+ 17 8369
= 8368 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 5185 8377
imp 2923 8378
all 8379
all 8380
imp 8381 89
imp 2687 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
+ 912 142
s 8388
+ 8389 1
= 8390 542
imp 8391 89
all 8392
imp 8393 89
* 720 142
+ 8395 549
+ 8396 7405
= 8397 7408
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 5082 8404
imp 2721 8405
all 8406
all 8407
imp 8408 89
imp 8394 8409
imp 8410 89
+ 751 127
spec 8385 8412 3067
+ 1219 394
s 8414
+ 8415 1
= 8416 5
imp 8417 89
all 8418
imp 8419 89
* 142 2791
= 1 542
* 394 2993
s 8423
+ 8424 1
* 2725 2272
s 8426
= 8425 8427
imp 8428 89
all 8429
imp 8430 89
* 1 8427
+ 8432 8423
= 2420 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8431 8438
imp 8439 89
= 2688 8427
imp 8441 89
all 8442
imp 8443 89
+ 8432 542
= 2420 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8444 8450
imp 8451 89
* 2927 2420
s 8453
= 2890 8454
imp 8455 89
all 8456
imp 8457 89
* 1 8454
+ 8459 549
= 2866 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8458 8465
imp 8466 89
= 7 8454
imp 8468 89
all 8469
imp 8470 89
+ 8459 5
= 2866 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8471 8477
imp 8478 89
= 542 1
imp 8479 8480
imp 8467 8481
* 4889 2866
s 8483
= 184 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 17
= 3769 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
= 7 8484
imp 8498 89
all 8499
imp 8500 89
+ 8489 5
= 3769 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8501 8507
imp 8508 89
imp 8509 119
imp 8497 8510
all 8511
= 7 7722
imp 8513 89
all 8514
imp 8515 89
+ 7727 5
= 3791 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8516 8522
imp 8523 89
imp 8524 119
imp 7735 8525
all 8526
all 8527
= 5073 492
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 490 8533
imp 8534 89
= 5073 647
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 646 8540
imp 8541 89
imp 8542 119
imp 8535 8543
all 8544
all 8545
all 8546
spec 660 2272 3067
spec 8547 2265 8548
spec 8528 1574 8549
spec 8512 394 8550
spec 8482 8421 8551
mp 8452 8552 3067
= 4853 2272
imp 8554 89
all 8555
imp 8556 89
= 7 7649
imp 8558 89
all 8559
imp 8560 89
+ 7654 5
= 2866 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8561 8567
imp 8568 89
* 5 7381
s 8570
+ 8571 1
= 8572 8454
imp 8573 89
all 8574
imp 8575 89
+ 8459 8570
= 2866 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8576 8582
imp 8583 89
imp 8569 8584
imp 8557 8585
spec 7770 542 3067
spec 8586 142 8587
mp 7624 8588 3067
mp 7639 8589 3067
mp 8440 8553 8590
refl 394
law 8592
subst 8422 394 8421 8591 8593
+ 912 394
+ 8595 1
= 8596 8423
imp 8597 89
all 8598
imp 8599 89
= 8390 8595
imp 8601 89
all 8602
imp 8603 89
+ 1219 542
= 8416 8605
imp 8606 89
all 8607
imp 8608 89
+ 8605 1
= 8610 5
imp 8611 89
all 8612
imp 8613 89
imp 8614 8420
imp 8609 8615
+ 1121 542
s 8617
+ 8618 1
= 8619 17
imp 8620 89
all 8621
imp 8622 89
= 8619 5
imp 8624 89
all 8625
imp 8626 89
imp 123 8627
imp 8623 8628
all 8629
+ 751 142
s 8412
spec 140 8632 3067
spec 8630 8631 8633
spec 8616 8421 8634
+ 591 912
+ 8636 1
= 8637 8595
imp 8638 89
all 8639
imp 8640 89
= 8390 8636
imp 8642 89
all 8643
imp 8644 89
+ 593 1219
= 8416 8646
imp 8647 89
all 8648
imp 8649 89
+ 8646 1
= 8651 5
imp 8652 89
all 8653
imp 8654 89
imp 8655 8420
imp 8650 8656
+ 313 751
spec 8630 8658 8633
spec 8657 8631 8659
= 8632 8658
= 8389 1
imp 8662 8420
spec 125 8632 3067
spec 8663 8658 8664
+ 3635 127
+ 51 8666
= 1 8636
= 8636 1
+ 3513 3635
+ 3515 6988
= 8671 1
+ 127 3635
+ 51 8673
+ 142 6988
+ 51 8675
= 8676 246
spec 3546 3635 3547
refl 8674
law 8679
subst 8677 8673 8666 8678 8680
+ 3515 1
+ 51 143
= 8682 8683
+ 3531 1
+ 51 8
= 8685 8686
all 8687
spec 23 51 3067
spec 8688 127 8689
spec 8684 3635 8690
subst 8672 8674 8667 8681 8691
+ 3513 751
+ 3515 912
= 8694 8682
spec 7105 1 7106
refl 8693
law 8697
subst 8695 751 3635 8696 8698
+ 1 912
= 8636 8700
refl 8658
law 8702
subst 8701 313 3513 3568 8703
subst 8669 8693 8670 8699 8704
subst 8669 8670 8667 8692 8705
subst 8668 8658 8667 8706 8703
+ 8666 51
+ 6988 142
+ 8709 51
= 8710 1
+ 3635 3513
+ 6988 246
+ 51 7247
= 8713 8714
+ 7001 8
+ 5 7033
= 8716 8717
all 8718
spec 34 3635 3067
spec 8719 51 8720
spec 8715 127 8721
+ 3635 3544
+ 6988 3549
= 8724 7247
refl 8723
law 8726
subst 8725 3544 3513 3548 8727
+ 8709 1
+ 6988 143
= 8729 8730
+ 7249 1
= 8732 8716
all 8733
spec 23 3635 3067
spec 8734 127 8735
spec 8731 51 8736
subst 8711 8723 8712 8728 8737
subst 8711 8712 8667 8722 8738
s 8666
= 1 8710
+ 8666 0
s 8742
+ 8709 0
s 8744
= 8745 208
add0 8666
law 8747
refl 8743
law 8749
subst 8746 8742 8666 8748 8750
addS 8666 0
law 8752
subst 8711 8743 8740 8751 8753
refl 8708
law 8755
subst 8741 8708 8740 8754 8756
= 8389 208
= 8388 3545
refl 8412
law 8760
subst 8759 751 3635 8696 8761
refl 8632
law 8763
subst 8758 8412 8666 8762 8764
subst 8662 8740 8708 8757 8765
subst 8662 8708 8667 8739 8766
subst 8662 8667 8658 8707 8767
mp 8661 8665 8768
mp 8645 8660 8769
+ 394 912
+ 8771 1
= 8772 8595
imp 8773 89
all 8774
imp 8775 89
= 8637 8771
imp 8777 89
all 8778
imp 8779 89
+ 542 1219
= 8651 8781
imp 8782 89
all 8783
imp 8784 89
+ 8781 1
= 8786 5
imp 8787 89
all 8788
imp 8789 89
imp 8790 8655
imp 8785 8791
+ 1574 1121
+ 8793 1
= 8794 17
imp 8795 89
all 8796
imp 8797 89
= 8794 5
imp 8799 89
all 8800
imp 8801 89
imp 123 8802
imp 8798 8803
all 8804
+ 142 751
spec 140 8658 3067
spec 8805 8806 8807
spec 8792 8631 8808
+ 912 1
= 8810 912
imp 8811 89
all 8812
imp 8813 89
= 592 394
imp 8815 89
all 8816
imp 8817 89
= 1851 542
imp 8819 89
all 8820
imp 8821 89
+ 1219 1
= 8823 5
imp 8824 89
all 8825
imp 8826 89
+ 542 5
= 8651 8828
imp 8829 89
all 8830
imp 8831 89
imp 8827 8832
imp 8822 8833
= 2688 549
imp 8835 89
all 8836
imp 8837 89
+ 1574 17
+ 8839 1
+ 549 5
= 8840 8841
imp 8842 89
all 8843
imp 8844 89
imp 123 8845
imp 8838 8846
all 8847
= 2890 127
imp 8849 89
all 8850
imp 8851 89
+ 2519 17
+ 8853 1
= 8854 150
imp 8855 89
all 8856
imp 8857 89
imp 123 8858
imp 8852 8859
all 8860
all 8861
spec 159 313 3067
spec 8862 142 8863
spec 8848 751 8864
spec 8834 751 8865
mp 8818 8866 3067
spec 107 751 3067
mp 8814 8867 8868
mp 8780 8809 8869
= 8806 8631
= 8771 1
imp 8872 8790
spec 125 8806 3067
spec 8873 8631 8874
+ 3635 142
= 1 8595
= 8595 7184
refl 8631
law 8879
subst 8878 751 3635 8696 8880
subst 8877 8631 8876 8881 8880
+ 142 3635
spec 7185 3635 7186
= 8771 1838
refl 8806
law 8886
subst 8885 751 3635 8696 8887
subst 8872 8883 8876 8884 8888
subst 8872 8876 8631 8882 8889
mp 8871 8875 8890
mp 8776 8870 8891
mp 8641 8770 8892
mp 8604 8635 8893
* 394 6
+ 8895 1
= 8896 8423
imp 8897 89
all 8898
imp 8899 89
= 8596 8895
imp 8901 89
all 8902
imp 8903 89
* 542 183
= 8610 8905
imp 8906 89
all 8907
imp 8908 89
+ 8905 1
= 8910 5
imp 8911 89
all 8912
imp 8913 89
imp 8914 8614
imp 8909 8915
+ 1121 549
+ 8917 1
= 8918 17
imp 8919 89
all 8920
imp 8921 89
= 8918 5
imp 8923 89
all 8924
imp 8925 89
imp 123 8926
imp 8922 8927
all 8928
* 142 208
spec 140 8631 3067
spec 8929 8930 8931
spec 8916 8421 8932
= 8631 8930
= 8595 1
imp 8935 8614
spec 125 8631 3067
spec 8936 8930 8937
= 1 8895
= 8895 1
* 142 246
* 394 3531
= 8942 1
* 142 51
+ 8944 751
* 394 51
+ 8946 912
= 8947 1
= 8947 8700
spec 53 142 3067
refl 8945
law 8951
subst 8949 8944 142 8950 8952
subst 8948 8806 8883 8888 8953
* 394 246
+ 8946 914
= 8955 8956
* 542 8
+ 1148 2071
= 8958 8959
all 8960
spec 74 142 3067
spec 8961 51 8962
spec 8957 1 8963
subst 8943 8945 8883 8954 8964
subst 8943 8883 8876 8884 8965
= 8895 914
= 6 1
spec 15 1 3067
spec 14 51 8969
= 1 4448
= 4448 1
+ 1 0
s 8973
= 4455 208
add0 1
law 8976
refl 8974
law 8978
subst 8975 8973 1 8977 8979
addS 1 0
law 8981
subst 8972 8974 208 8980 8982
refl 4479
law 8984
subst 8971 4479 208 8983 8985
subst 8968 4479 246 8970 8986
refl 8930
law 8988
subst 8967 208 246 8987 8989
subst 8940 8941 8876 8966 8990
subst 8939 8930 8876 8991 8989
subst 8935 8876 8930 8992 8881
mp 8934 8938 8993
mp 8904 8933 8994
+ 8423 1
= 8996 8423
imp 8997 89
all 8998
imp 8999 89
* 542 7381
= 8910 9001
imp 9002 89
all 9003
imp 9004 89
+ 9001 1
= 9006 5
imp 9007 89
all 9008
imp 9009 89
imp 9010 8914
imp 9005 9011
* 549 313
+ 9013 1
= 9014 17
imp 9015 89
all 9016
imp 9017 89
= 9014 5
imp 9019 89
all 9020
imp 9021 89
imp 123 9022
imp 9018 9023
all 9024
spec 140 8930 3067
spec 9025 8421 9026
spec 9012 8421 9027
= 8910 1148
imp 9029 89
all 9030
imp 9031 89
imp 201 9032
imp 4721 9033
+ 7494 1
= 9035 1126
imp 9036 89
all 9037
imp 9038 89
imp 123 9039
imp 4725 9040
all 9041
= 4819 127
imp 9043 89
all 9044
imp 9045 89
+ 1113 1
= 9047 163
imp 9048 89
all 9049
imp 9050 89
imp 123 9051
imp 9046 9052
all 9053
all 9054
spec 172 142 3067
spec 9055 142 9056
spec 9042 208 9057
spec 9034 2791 9058
spec 107 142 3067
mp 5982 9059 9060
mp 4729 9061 3067
mp 8900 9028 9062
= 8421 8421
= 8423 1
imp 9065 9010
spec 125 8421 3067
spec 9066 8421 9067
refl 8421
law 9069
mp 9064 9068 9070
mp 9000 9063 9071
mp 8900 8995 9072
mp 8600 8894 9073
subst 8420 8421 394 8594 9074
mp 8394 3067 9075
= 5 720
imp 9077 89
+ 549 7405
= 9079 7408
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
+ 549 7407
= 8397 9087
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
* 1524 394
+ 9095 720
* 3741 5
+ 9096 9097
* 3741 1
+ 720 9099
= 9098 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
+ 720 9097
+ 17 9099
= 9108 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
= 9098 9109
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9116 9123
imp 9107 9124
* 2265 542
+ 9126 1524
* 3764 5
+ 9127 9128
* 3764 1
+ 127 9130
= 9129 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
+ 127 9128
+ 17 9130
= 9139 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
= 9129 9140
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9147 9154
imp 9138 9155
all 9156
* 1574 3769
s 9158
* 9159 5
+ 142 9160
* 9159 1
+ 127 9162
= 9161 9163
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
+ 127 9160
+ 17 9162
= 9171 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
= 9161 9172
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9179 9186
imp 9170 9187
all 9188
all 9189
spec 943 2293 3067
spec 9190 8414 9191
spec 9157 394 9192
spec 9125 1 9193
* 2861 5
+ 9096 9195
* 2861 1
+ 720 9197
= 9196 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 4012 9205
* 720 5
+ 8396 9207
+ 549 1115
= 9208 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
all 9206
imp 9217 9216
imp 9216 9217
imp 9219 89
imp 9218 9220
= 2890 7683
imp 9222 89
all 9223
imp 9224 89
+ 7688 549
= 3769 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9225 9231
imp 9232 89
= 5058 2866
imp 9234 89
all 9235
imp 9236 89
* 2919 3769
s 9238
= 7 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 5
= 3791 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
* 4829 5
+ 9127 9253
* 4829 1
+ 1524 9255
= 9254 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 5092 9263
all 9264
+ 9096 69
+ 720 70
= 9266 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9265 9274
imp 9274 9265
imp 9276 89
imp 9275 9277
imp 9278 89
imp 9252 9279
imp 9237 9280
= 25 3769
imp 9282 89
all 9283
imp 9284 89
* 2272 549
+ 9286 2265
* 3786 5
+ 9287 9288
* 3786 1
+ 2265 9290
= 9289 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 453 9298
all 9299
+ 9127 69
+ 1524 70
= 9301 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9300 9309
imp 9309 9300
imp 9311 89
imp 9310 9312
imp 9313 89
imp 5082 9314
imp 9285 9315
all 9316
* 5 2861
s 9318
+ 9319 1
= 9320 7981
imp 9321 89
all 9322
imp 9323 89
+ 7986 9318
= 5073 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9324 9330
imp 9331 89
imp 5082 9332
imp 7933 9333
all 9334
all 9335
+ 3824 1
= 9337 3967
imp 9338 89
all 9339
imp 9340 89
+ 3972 2420
= 17 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9341 9347
imp 9348 89
imp 9349 89
imp 3964 9350
imp 9351 89
imp 9352 89
imp 1478 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
= 7925 2272
imp 9362 89
all 9363
imp 9364 89
= 8 2866
imp 9366 89
all 9367
imp 9368 89
imp 5279 9369
imp 7933 9370
all 9371
all 9372
= 2265 2272
imp 9374 89
= 9337 5285
imp 9376 89
all 9377
imp 9378 89
+ 5290 2420
= 5176 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9379 9385
imp 9386 89
imp 9387 89
imp 7739 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9375 9393
imp 9394 89
imp 9373 9395
imp 9396 89
imp 9397 89
imp 9365 9398
imp 9399 89
+ 2866 1
= 9401 2420
imp 9402 89
all 9403
imp 9404 89
= 184 3791
imp 9406 89
all 9407
imp 9408 89
= 8 3769
imp 9410 89
all 9411
imp 9412 89
imp 5365 9413
imp 9409 9414
all 9415
all 9416
= 2272 2420
imp 9418 89
+ 3869 1
= 9420 5371
imp 9421 89
all 9422
imp 9423 89
+ 5376 2866
= 5270 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 9424 9430
imp 9431 89
imp 9432 89
imp 7913 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9419 9438
imp 9439 89
imp 9417 9440
imp 9441 89
imp 9442 89
imp 9405 9443
imp 9444 89
s 5073
= 184 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 1502
all 9451
all 9452
s 3913
* 9454 5
s 9455
= 9420 9456
imp 9457 89
all 9458
imp 9459 89
* 1 9456
+ 9461 2866
= 17 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 9460 9467
imp 9468 89
imp 9469 89
imp 9453 9470
imp 9471 89
imp 9472 89
imp 1478 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
* 5 4829
s 9482
+ 9483 1
= 9484 8079
imp 9485 89
all 9486
imp 9487 89
+ 8084 9482
= 5176 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 9488 9494
imp 9495 89
imp 5185 9496
imp 9409 9497
all 9498
all 9499
= 25 3791
imp 9501 89
all 9502
imp 9503 89
* 2420 720
+ 9505 2272
* 5068 5
+ 9506 9507
* 5068 1
+ 394 9509
= 9508 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 453 9517
all 9518
+ 9287 69
= 9520 2234
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9519 9527
imp 9527 9519
imp 9529 89
imp 9528 9530
imp 9531 89
imp 5185 9532
imp 9504 9533
all 9534
all 9535
imp 9500 9536
imp 8077 9537
imp 9481 9538
imp 9445 9539
+ 3769 1
= 9541 2866
imp 9542 89
all 9543
imp 9544 89
= 184 5073
imp 9546 89
all 9547
imp 9548 89
= 8 3791
imp 9550 89
all 9551
imp 9552 89
imp 8137 9553
imp 9549 9554
all 9555
all 9556
= 2420 2866
imp 9558 89
+ 3913 1
= 9560 8143
imp 9561 89
all 9562
imp 9563 89
+ 8148 3769
= 5356 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9564 9570
imp 9571 89
imp 9572 89
imp 8021 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9559 9578
imp 9579 89
imp 9557 9580
imp 9581 89
imp 9582 89
imp 9545 9583
imp 9584 89
s 5176
= 184 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 1502
all 9591
all 9592
s 3957
* 9594 5
s 9595
= 9560 9596
imp 9597 89
all 9598
imp 9599 89
* 1 9596
+ 9601 3769
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
imp 9609 89
imp 9593 9610
imp 9611 89
imp 9612 89
imp 1478 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
* 51 3791
s 9622
= 1463 9623
imp 9624 89
all 9625
imp 9626 89
* 1 9623
+ 9628 51
= 5073 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9627 9634
imp 9635 89
* 5 3786
s 9637
+ 9638 1
* 1486 5176
s 9640
= 9639 9641
imp 9642 89
all 9643
imp 9644 89
* 1 9641
+ 9646 9637
= 5270 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9645 9652
imp 9653 89
imp 5279 9654
imp 9549 9655
all 9656
all 9657
= 25 5073
imp 9659 89
all 9660
imp 9661 89
* 5171 5
+ 542 9663
* 5171 1
+ 394 9665
= 9664 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 453 9673
all 9674
imp 9675 2241
imp 2241 9675
imp 9677 89
imp 9676 9678
imp 9679 89
imp 5279 9680
imp 9662 9681
all 9682
all 9683
imp 9658 9684
imp 9636 9685
imp 9621 9686
imp 9585 9687
all 9688
+ 3791 1
= 9690 3769
imp 9691 89
all 9692
imp 9693 89
= 184 5176
imp 9695 89
all 9696
imp 9697 89
= 8 5073
imp 9699 89
all 9700
imp 9701 89
imp 8229 9702
imp 9698 9703
all 9704
all 9705
= 2866 3769
imp 9707 89
= 7 5073
imp 9709 89
all 9710
imp 9711 89
+ 3957 1
= 9713 8235
imp 9714 89
all 9715
imp 9716 89
+ 8240 3791
= 5405 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9717 9723
imp 9724 89
imp 9725 89
imp 9712 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9708 9731
imp 9732 89
imp 9706 9733
imp 9734 89
imp 9735 89
imp 9694 9736
imp 9737 89
s 5270
= 184 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 1502
all 9744
all 9745
s 9446
* 9747 5
s 9748
= 1851 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 394
= 17 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
imp 9762 89
imp 9746 9763
imp 9764 89
imp 9765 89
imp 1478 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
* 51 5073
s 9775
= 1463 9776
imp 9777 89
all 9778
imp 9779 89
* 1 9776
+ 9781 51
= 5176 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9780 9787
imp 9788 89
* 1486 5270
s 9790
= 2337 9791
imp 9792 89
all 9793
imp 9794 89
* 1 9791
+ 9796 2335
= 5356 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 9795 9802
imp 9803 89
imp 5365 9804
imp 9698 9805
all 9806
all 9807
= 25 5176
imp 9809 89
all 9810
imp 9811 89
imp 5365 2378
imp 9812 9813
all 9814
all 9815
imp 9808 9816
imp 9789 9817
imp 9774 9818
imp 9738 9819
all 9820
all 9821
+ 5073 1
= 9823 142
imp 9824 89
all 9825
imp 9826 89
= 184 5270
imp 9828 89
all 9829
imp 9830 89
* 183 8220
s 9832
= 7 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 5
= 8267 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
imp 9846 2285
imp 9831 9847
all 9848
all 9849
= 127 3791
imp 9851 89
= 7 5176
imp 9853 89
all 9854
imp 9855 89
* 6 5405
s 9857
= 1851 9858
imp 9859 89
all 9860
imp 9861 89
* 1 9858
+ 9863 394
= 8220 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9862 9869
imp 9870 89
imp 9871 89
imp 9856 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9852 9877
imp 9878 89
imp 9850 9879
imp 9880 89
imp 9881 89
imp 9827 9882
imp 9883 89
* 51 5176
s 9885
= 1463 9886
imp 9887 89
all 9888
imp 9889 89
* 1 9886
+ 9891 51
= 5270 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9890 9897
imp 9898 89
* 1486 5356
s 9900
= 2337 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 2335
= 5405 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 8137 9914
imp 9831 9915
all 9916
all 9917
= 25 5270
imp 9919 89
all 9920
imp 9921 89
imp 8137 2378
imp 9922 9923
all 9924
all 9925
imp 9918 9926
imp 9899 9927
imp 1879 9928
imp 9884 9929
all 9930
all 9931
all 9932
* 183 8267
s 9934
= 7 9935
imp 9936 89
all 9937
imp 9938 89
v n23
* 1 9935
+ 9941 5
= 9940 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9939 9947
imp 9948 89
imp 9949 2285
imp 1647 9950
all 9951
all 9952
* 6 8220
s 9954
= 1851 9955
imp 9956 89
all 9957
imp 9958 89
* 1 9955
+ 9960 394
= 8267 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 9959 9966
imp 9967 89
imp 9968 89
imp 1992 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 2291 9974
imp 9975 89
imp 9953 9976
imp 9977 89
imp 9978 89
imp 1842 9979
imp 9980 89
* 51 5270
s 9982
= 1463 9983
imp 9984 89
all 9985
imp 9986 89
* 1 9983
+ 9988 51
= 5356 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9987 9994
imp 9995 89
* 1486 5405
s 9997
= 2337 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 2335
= 8220 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
imp 8229 10011
imp 1647 10012
all 10013
all 10014
imp 8229 2378
imp 2360 10016
all 10017
all 10018
imp 10015 10019
imp 9996 10020
imp 1879 10021
imp 9981 10022
all 10023
all 10024
all 10025
all 10026
* 183 9940
s 10028
= 7 10029
imp 10030 89
all 10031
imp 10032 89
v n24
* 1 10029
+ 10035 5
= 10034 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10033 10041
imp 10042 89
imp 10043 2285
imp 1647 10044
all 10045
all 10046
* 6 8267
s 10048
= 1851 10049
imp 10050 89
all 10051
imp 10052 89
* 1 10049
+ 10054 394
= 9940 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10053 10060
imp 10061 89
imp 10062 89
imp 1992 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 2291 10068
imp 10069 89
imp 10047 10070
imp 10071 89
imp 10072 89
imp 1842 10073
imp 10074 89
= 5405 2327
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 2325 10080
imp 10081 89
= 8267 2345
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 2343 10087
imp 10088 89
imp 8274 10089
imp 1647 10090
all 10091
all 10092
imp 8274 2378
imp 2360 10094
all 10095
all 10096
imp 10093 10097
imp 10082 10098
imp 1879 10099
imp 10075 10100
all 10101
all 10102
all 10103
all 10104
all 10105
* 183 10034
s 10107
= 7 10108
imp 10109 89
all 10110
imp 10111 89
v n25
* 1 10108
+ 10114 5
= 10113 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10112 10120
imp 10121 89
imp 10122 2285
imp 1647 10123
all 10124
all 10125
* 6 9940
s 10127
= 1851 10128
imp 10129 89
all 10130
imp 10131 89
* 1 10128
+ 10133 394
= 10034 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10132 10139
imp 10140 89
imp 10141 89
imp 1992 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 2291 10147
imp 10148 89
imp 10126 10149
imp 10150 89
imp 10151 89
imp 1842 10152
imp 10153 89
imp 10154 2385
all 10155
all 10156
all 10157
all 10158
all 10159
all 10160
v n26
= 10162 2274
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 2271 10167
imp 10168 89
imp 10169 2285
imp 1647 10170
all 10171
all 10172
= 10113 2299
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 2297 10178
imp 10179 89
imp 10180 89
imp 1992 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 2291 10186
imp 10187 89
imp 10173 10188
imp 10189 89
imp 10190 89
imp 1842 10191
imp 10192 89
imp 10193 2385
all 10194
all 10195
all 10196
all 10197
all 10198
all 10199
all 10200
spec 2394 3791 3067
spec 10201 3769 10202
spec 10161 2866 10203
spec 10106 2420 10204
spec 10027 2272 10205
spec 9933 2265 10206
spec 9822 1524 10207
spec 9689 8414 10208
spec 9540 394 10209
mp 9400 10210 3067
mp 9361 10211 3067
mp 7979 10212 3067
mp 9336 10213 3067
spec 9317 720 10214
spec 9281 542 10215
= 3832 2420
imp 10217 89
all 10218
imp 10219 89
= 4037 2717
imp 10221 89
all 10222
imp 10223 89
= 5058 2919
imp 10225 89
all 10226
imp 10227 89
= 3877 5
imp 10229 89
all 10230
imp 10231 89
= 5058 5
imp 10233 89
all 10234
imp 10235 89
imp 10232 10236
imp 10228 10237
= 7807 17
imp 10239 89
all 10240
imp 10241 89
= 7807 5
imp 10243 89
all 10244
imp 10245 89
imp 123 10246
imp 10242 10247
all 10248
spec 140 720 3067
spec 10249 1843 10250
spec 10238 2272 10251
spec 117 720 3067
mp 10224 10252 10253
mp 10220 10254 3067
mp 7681 10216 10255
mp 9233 10256 3067
mp 9219 3067 3067
intro 10258
intro 10259
mp 9221 10257 10260
intro 10261
dne 10262
* 1524 5
+ 9096 10264
* 1524 1
+ 17 10266
= 10265 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
+ 17 10264
+ 720 10266
= 10275 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
refl 8414
law 10284
+ 9095 17
+ 10286 10264
= 10287 10267
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
* 2265 127
+ 10295 17
* 2265 5
+ 10296 10297
* 2265 1
+ 17 10299
= 10298 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
all 10307
spec 761 542 3067
spec 10308 17 10309
spec 10294 394 10310
subst 10283 8414 8414 10285 10311
subst 10274 394 394 8593 10312
mp 9216 10263 10313
spec 9206 5 10314
imp 1053 4134
imp 136 10316
spec 225 5 3067
spec 10317 720 10318
= 695 6
imp 10320 89
all 10321
imp 10322 89
imp 10323 136
spec 282 5 3067
spec 10324 720 10325
mp 2721 10326 3067
mp 4784 10319 10327
mp 9078 10328 3067
mp 2859 10315 10329
mp 9094 9194 10330
= 695 2265
imp 10332 89
all 10333
imp 10334 89
= 7 8004
imp 10336 89
all 10337
imp 10338 89
+ 8009 5
= 5176 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 10339 10345
imp 10346 89
imp 10347 9116
imp 10335 10348
* 313 2866
s 10350
* 10351 5
+ 1524 10352
* 10351 1
+ 17 10354
= 10353 10355
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 5279 10362
imp 3784 10363
all 10364
spec 10365 5 3067
spec 10349 1 10366
mp 2859 10367 10329
mp 5082 10368 3067
mp 9086 10331 10369
mp 8404 3067 10370
intro 10371
+ 127 9197
= 9196 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
subst 863 5 720 3067 3344
* 3878 2420
s 10382
* 10383 5
+ 9096 10384
* 10383 1
+ 17 10386
= 10385 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
* 2717 3791
s 10395
= 7 10396
imp 10397 89
all 10398
imp 10399 89
* 1 10396
+ 10401 5
= 5073 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10400 10407
imp 10408 89
= 1851 10396
imp 10410 89
all 10411
imp 10412 89
+ 10401 394
= 5073 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10413 10419
imp 10420 89
* 2919 5073
s 10422
= 2688 10423
imp 10424 89
all 10425
imp 10426 89
* 1 10423
+ 10428 542
= 5176 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10427 10434
imp 10435 89
= 7 10423
imp 10437 89
all 10438
imp 10439 89
+ 10428 5
= 5176 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10440 10446
imp 10447 89
= 394 1
imp 10448 10449
imp 10436 10450
* 3878 5176
s 10452
= 184 10453
imp 10454 89
all 10455
imp 10456 89
* 1 10453
+ 10458 17
= 5270 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 10457 10464
imp 10465 89
= 7 10453
imp 10467 89
all 10468
imp 10469 89
+ 10458 5
= 5270 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10470 10476
imp 10477 89
imp 10478 119
imp 10466 10479
all 10480
* 313 5270
s 10482
= 184 10483
imp 10484 89
all 10485
imp 10486 89
* 1 10483
+ 10488 17
= 5356 10489
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 10487 10494
imp 10495 89
= 7 10483
imp 10497 89
all 10498
imp 10499 89
+ 10488 5
= 5356 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10500 10506
imp 10507 89
imp 10508 119
imp 10496 10509
all 10510
all 10511
= 5405 492
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 490 10517
imp 10518 89
= 5405 647
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 646 10524
imp 10525 89
imp 10526 119
imp 10519 10527
all 10528
all 10529
all 10530
spec 660 3791 3067
spec 10531 3769 10532
spec 10512 720 10533
spec 10481 142 10534
spec 10451 1 10535
mp 10421 10536 3067
= 184 5285
imp 10538 89
all 10539
imp 10540 89
+ 5290 17
= 5176 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10541 10547
imp 10548 89
subst 10549 5 720 3067 3067
mp 10409 10537 10550
+ 394 549
+ 10552 7552
+ 542 7554
= 10553 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
+ 8396 7552
+ 10552 7554
= 10562 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
+ 542 720
+ 10571 10386
= 10385 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
+ 10571 10384
= 10580 10387
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 10394
imp 10579 10588
* 3824 2866
s 10590
* 10591 5
+ 9127 10592
* 10591 1
+ 127 10594
= 10593 10595
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
+ 127 10592
+ 17 10594
= 10603 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
= 10593 10604
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10611 10618
imp 10602 10619
all 10620
+ 127 394
* 3869 3769
s 10623
* 10624 5
+ 142 10625
* 10624 1
+ 127 10627
= 10626 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
+ 127 10625
+ 17 10627
= 10636 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
= 10626 10637
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10644 10651
imp 10635 10652
all 10653
all 10654
spec 943 7381 3067
spec 10655 8414 10656
spec 10621 10622 10657
spec 10589 142 10658
+ 8395 7552
+ 394 7554
= 10660 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
+ 9095 10384
+ 542 10386
= 10669 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
+ 10286 10384
+ 5996 10386
= 10678 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10677 10686
+ 9126 10592
= 10688 10595
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
+ 9126 17
+ 10696 10592
+ 2039 10594
= 10697 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10695 10705
all 10706
+ 148 10625
+ 2039 10627
= 10708 10709
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10635 10716
all 10717
all 10718
spec 2408 7381 3067
spec 10719 1219 10720
spec 10707 127 10721
spec 10687 394 10722
mp 10668 10723 3067
mp 10570 10659 10724
mp 10561 10725 3067
subst 10394 142 1 10551 10726
subst 10380 720 5 10381 10727
mp 8404 3067 10728
intro 10729
mp 9078 10372 10730
intro 10731
dne 10732
intro 10733
intro 10734
gen 10735
gen 10736
mp 8408 9076 10737
intro 10738
mp 8411 8413 10739
intro 10740
intro 10741
mp 7434 3067 3067
intro 10743
intro 10744
mp 7436 3067 10745
intro 10746
dne 10747
mp 7434 10742 10748
intro 10749
mp 4729 3067 3067
intro 10751
intro 10752
mp 7436 3067 10753
intro 10754
dne 10755
mp 4729 10750 10756
intro 10757
mp 7437 10758 3067
mp 8387 3067 10759
intro 10760
gen 10761
mp 7439 8366 10762
intro 10763
dne 10764
mp 7425 3067 10765
intro 10766
gen 10767
mp 6942 7402 10768
intro 10769
dne 10770
mp 6929 3067 10771
intro 10772
gen 10773
mp 6910 6911 10774
intro 10775
dne 10776
intro 10777
mp 6824 3067 3067
intro 10779
intro 10780
mp 6826 3067 10781
intro 10782
dne 10783
mp 6824 10778 10784
intro 10785
mp 409 3067 3067
intro 10787
intro 10788
mp 6826 3067 10789
intro 10790
dne 10791
mp 409 10786 10792
intro 10793
mp 6827 10794 3067
mp 6893 3067 10795
intro 10796
gen 10797
mp 6829 6884 10798
intro 10799
dne 10800
mp 6821 3067 10801
intro 10802
gen 10803
mp 6795 6812 10804
intro 10805
dne 10806
intro 10807
intro 10808
gen 10809
intro 10810
gen 10811
mp 6598 6781 10812
intro 10813
intro 10814
intro 10815
intro 10816
gen 10817
gen 10818
gen 10819
gen 10820
gen 10821
gen 10822
gen 10823
mp 2465 6572 10824
intro 10825
+ 394 127
+ 10827 1148
+ 142 127
+ 10829 2071
= 10828 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
+ 1756 1126
+ 394 142
+ 10839 3610
= 10838 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
+ 10827 1219
= 10848 10830
imp 10849 89
all 10850
imp 10851 89
spec 10845 5 3067
spec 10850 1 3067
= 10848 1
+ 913 17
+ 394 1219
+ 10857 127
= 10858 1
+ 915 17
+ 2070 127
= 10861 1
+ 7104 2020
+ 10829 1148
= 1 10864
= 10864 1
+ 2020 7104
* 5 542
+ 5922 10868
= 10869 1
+ 7104 127
+ 17 10871
+ 10868 1
+ 127 10873
+ 10868 128
= 10874 10875
+ 142 8
+ 5 143
= 10877 10878
all 10879
spec 34 17 3067
spec 10880 7104 10881
spec 10876 127 10882
+ 127 7104
+ 17 10884
+ 142 10868
+ 127 10886
= 10887 128
spec 3546 7104 3547
refl 10885
law 10890
subst 10888 10884 10871 10889 10891
+ 127 143
= 5923 10893
+ 5972 1
= 10895 10877
all 10896
spec 23 17 3067
spec 10897 127 10898
spec 10894 7104 10899
subst 10870 10885 10872 10892 10900
subst 10870 10872 10863 10883 10901
+ 5922 1148
= 10903 5923
spec 7078 1 7079
refl 2021
law 10906
subst 10904 914 7104 10905 10907
+ 1 1148
= 10864 10909
spec 3546 17 3547
refl 2397
law 10912
subst 10910 2039 2020 10911 10913
subst 10866 2021 10867 10908 10914
subst 10866 10867 10863 10902 10915
subst 10865 2397 10863 10916 10913
+ 10871 17
+ 10868 142
+ 10919 127
= 10920 1
+ 7104 2039
+ 10868 10829
= 10923 10873
refl 10922
law 10925
subst 10924 2039 2020 10911 10926
+ 10919 1
+ 10868 143
= 10928 10929
* 17 549
+ 10931 5
+ 10932 1
+ 10931 8
= 10933 10934
all 10935
spec 23 7104 3067
spec 10936 127 10937
spec 10930 17 10938
subst 10921 10922 10863 10927 10939
= 10861 4389
= 2070 1
= 2070 143
refl 915
law 10944
subst 10943 914 7104 10905 10945
subst 10942 10884 10871 10889 10946
refl 10860
law 10948
subst 10941 915 10871 10947 10949
subst 10862 10918 10863 10940 10950
subst 10862 10863 2397 10917 10951
= 10858 4389
refl 10856
law 10954
subst 10953 913 915 3067 10955
subst 10859 10860 2397 10952 10956
+ 6988 2018
= 1 10858
+ 8709 17
+ 7001 394
+ 10961 127
= 10962 1
+ 6988 148
+ 7001 10827
= 10965 7033
spec 7185 17 7186
refl 10964
law 10968
subst 10966 148 2018 10967 10969
+ 10961 1
+ 7001 1838
= 10971 10972
* 127 549
+ 10974 5
+ 10975 1
+ 10974 8
= 10976 10977
all 10978
spec 23 6988 3067
spec 10979 142 10980
spec 10973 17 10981
subst 10963 10964 10958 10970 10982
= 10857 1
spec 7185 6988 7186
= 10857 1838
refl 913
law 10987
subst 10986 912 6988 7080 10988
subst 10984 8675 8709 10985 10989
subst 10953 913 8709 10990 10955
subst 10859 10960 10958 10983 10991
subst 10959 10856 10958 10992 10955
+ 2018 6988
+ 10622 7001
= 10995 1
+ 17 8709
+ 127 7033
+ 7001 128
= 10998 10999
spec 10880 6988 10881
spec 11000 142 11001
+ 17 8675
+ 394 7001
+ 127 11004
= 11005 128
refl 11003
law 11007
subst 11006 8675 8709 10985 11008
+ 10622 1
+ 127 1838
= 11010 11011
spec 10897 142 10898
spec 11012 6988 11013
subst 10996 11003 10997 11009 11014
subst 10996 10997 10958 11002 11015
+ 10622 1219
= 11017 11010
refl 2019
law 11019
subst 11018 912 6988 7080 11020
= 10848 7084
refl 2396
law 11023
subst 11022 148 2018 10967 11024
subst 10855 2019 10994 11021 11025
subst 10855 10994 10958 11016 11026
subst 10855 10958 10856 10993 11027
subst 10855 10856 2397 10957 11028
mp 2398 10854 11029
intro 11030
mp 10852 10853 11031
intro 11032
mp 10847 3067 11033
intro 11034
gen 11035
mp 918 3067 11036
intro 11037
dne 11038
mp 10837 3067 11039
intro 11040
gen 11041
mp 921 3067 11042
intro 11043
dne 11044
intro 11045
gen 11046
gen 11047
gen 11048
gen 11049
mp 2409 10826 11050
intro 11051
= 7 2339
imp 11053 89
all 11054
imp 11055 89
+ 2344 5
= 1524 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 11056 11062
imp 11063 89
imp 317 2371
all 11065
imp 11066 2241
imp 2241 11066
imp 11068 89
imp 11067 11069
imp 11070 89
imp 11064 11071
imp 1647 11072
all 11073
imp 2381 11074
all 11075
= 2 542
imp 11077 89
all 11078
imp 11079 89
+ 394 4701
+ 142 4703
= 11081 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 2158 11089
all 11090
imp 11091 2105
imp 2105 11091
imp 11093 89
imp 11092 11094
imp 11095 89
imp 6695 11096
imp 11080 11097
all 11098
ind 2381
= 184 2956
imp 11101 89
all 11102
imp 11103 89
+ 2961 17
= 1524 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11104 11110
imp 11111 89
= 7 2956
imp 11113 89
all 11114
imp 11115 89
+ 2961 5
= 1524 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11116 11122
imp 11123 89
imp 11124 119
imp 11112 11125
= 184 4918
imp 11127 89
all 11128
imp 11129 89
+ 4923 17
= 2265 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
= 7 4918
imp 11139 89
all 11140
imp 11141 89
+ 4923 5
= 2265 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11142 11148
imp 11149 89
imp 11150 119
imp 11138 11151
all 11152
= 184 3802
imp 11154 89
all 11155
imp 11156 89
* 1 3802
+ 11158 17
= 2272 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
= 7 3802
imp 11167 89
all 11168
imp 11169 89
+ 11158 5
= 2272 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 11170 11176
imp 11177 89
imp 11178 119
imp 11166 11179
all 11180
all 11181
= 2420 492
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 490 11187
imp 11188 89
= 2420 647
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 646 11194
imp 11195 89
imp 11196 119
imp 11189 11197
all 11198
all 11199
all 11200
spec 660 549 3067
spec 11201 542 11202
spec 11182 0 11203
spec 11153 1 11204
spec 11126 51 11205
mp 6695 11206 3067
mp 2767 11207 3067
subst 4539 1 51 11208 4541
+ 127 4257
+ 17 55
= 11210 11211
imp 11212 89
all 11213
imp 11214 89
+ 142 1464
+ 127 55
= 11216 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
spec 11222 5 3067
+ 17 1464
+ 5 4257
= 11224 11225
spec 11213 17 3067
= 11210 1
+ 17 4236
= 1 11229
= 11229 25
refl 11225
law 11232
subst 11231 4257 17 4266 11233
subst 11230 11225 5824 11234 11233
= 11210 128
refl 11224
law 11237
subst 11236 1464 5 7290 11238
subst 11228 18 5824 5830 11239
subst 11228 5824 11225 11235 11240
mp 11226 11227 11241
intro 11242
mp 11215 11223 11243
intro 11244
subst 2241 51 1 11209 11245
intro 11246
mp 11092 3067 11247
spec 196 1 3067
imp 112 201
imp 1482 11250
spec 4137 0 4138
spec 11251 1 11252
mp 2158 11253 3067
mp 112 11254 4549
mp 195 11249 11255
intro 11256
dne 11257
intro 11258
gen 11259
intro 11260
mp 11093 11248 11261
intro 11262
intro 11263
intro 11264
gen 11265
mp 11099 11100 11266
= 7 5628
imp 11268 89
all 11269
imp 11270 89
* 1 5628
+ 11272 5
= 2265 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
imp 11280 89
all 11281
imp 2281 89
all 11283
imp 11284 89
= 2420 348
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 337 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
all 11295
spec 365 720 3067
spec 11296 549 11297
spec 11285 5 11298
+ 549 4760
+ 542 4762
= 11300 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 4114 11308
all 11309
+ 542 163
+ 394 268
= 11311 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11310 11319
imp 11319 11310
imp 11321 89
imp 11320 11322
imp 11323 89
+ 549 69
+ 542 70
= 11325 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
* 5 2608
s 11334
+ 11335 1
s 313
* 11337 1524
s 11338
= 11336 11339
imp 11340 89
all 11341
imp 11342 89
* 1 11339
+ 11344 11334
= 2265 11345
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
imp 11343 11350
imp 11351 89
= 184 11339
imp 11353 89
all 11354
imp 11355 89
+ 11344 17
= 2265 11357
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11356 11362
imp 11363 89
* 1585 2265
s 11365
= 695 11366
imp 11367 89
all 11368
imp 11369 89
* 1 11366
+ 11371 127
= 2272 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11370 11377
imp 11378 89
= 7 11366
imp 11380 89
all 11381
imp 11382 89
+ 11371 5
= 2272 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11383 11389
imp 11390 89
imp 11391 1052
imp 11379 11392
* 2527 2272
s 11394
= 184 11395
imp 11396 89
all 11397
imp 11398 89
* 1 11395
+ 11400 17
= 2420 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11399 11406
imp 11407 89
= 7 11395
imp 11409 89
all 11410
imp 11411 89
+ 11400 5
= 2420 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11412 11418
imp 11419 89
imp 11420 119
imp 11408 11421
all 11422
= 184 5611
imp 11424 89
all 11425
imp 11426 89
+ 5616 17
= 2866 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 5624 119
imp 11435 11436
all 11437
all 11438
= 3769 492
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 490 11444
imp 11445 89
= 3769 647
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 646 11451
imp 11452 89
imp 11453 119
imp 11446 11454
all 11455
all 11456
all 11457
spec 660 1524 3067
spec 11458 720 11459
spec 11439 183 11460
spec 11423 5 11461
spec 11393 3032 11462
mp 11364 11463 3067
= 695 720
imp 11465 89
all 11466
imp 11467 89
* 591 2265
s 11469
= 7 11470
imp 11471 89
all 11472
imp 11473 89
* 1 11470
+ 11475 5
= 2272 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
s 3367
+ 11484 1
= 11485 11366
imp 11486 89
all 11487
imp 11488 89
+ 11371 3367
= 2272 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11489 11495
imp 11496 89
imp 11483 11497
imp 3758 11498
spec 4952 17 3067
spec 11499 1 11500
mp 11468 11501 3067
mp 11280 11502 3067
mp 11352 11464 11503
subst 863 5 3032 11504 3344
+ 394 70
= 4798 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
+ 542 3354
* 3130 1
+ 394 11515
= 11514 11516
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11513 11524
imp 11525 89
* 17 3130
* 11527 5
+ 542 11528
* 11527 1
+ 394 11530
= 11529 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11526 11538
imp 11538 11526
imp 11540 89
imp 11539 11541
= 59 3130
imp 11543 89
all 11544
imp 11545 89
imp 11546 1248
imp 298 11547
all 11548
+ 549 163
+ 542 268
= 11550 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11333 89
imp 11558 11559
imp 11560 89
+ 549 2245
+ 542 1300
= 11562 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11561 11570
imp 11570 11561
imp 11572 89
imp 11571 11573
imp 11574 89
imp 1358 11575
+ 720 163
+ 549 268
= 11577 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
+ 720 69
+ 549 70
= 11586 11587
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11585 11595
imp 11596 89
+ 720 2245
+ 549 1300
= 11598 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11597 11606
imp 11606 11597
imp 11608 89
imp 11607 11609
imp 11610 89
imp 1358 11611
all 11612
+ 1524 163
= 11614 1077
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
+ 1524 69
= 11622 2234
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 11621 11630
imp 11631 89
+ 1524 2245
= 11633 2247
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11632 11640
imp 11640 11632
imp 11642 89
imp 11641 11643
imp 11644 89
imp 1358 11645
all 11646
all 11647
spec 2263 142 3067
spec 11648 127 11649
spec 11613 1 11650
spec 11576 411 11651
= 143 1524
imp 11653 89
all 11654
imp 11655 89
= 184 11470
imp 11657 89
all 11658
imp 11659 89
+ 11475 17
= 2272 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11660 11666
imp 11667 89
= 59 1519
imp 11669 89
all 11670
imp 11671 89
imp 11672 1248
imp 446 11673
all 11674
imp 4852 11675
imp 665 11676
imp 11668 11677
imp 11656 11678
= 1838 2265
imp 11680 89
all 11681
imp 11682 89
= 184 6895
imp 11684 89
all 11685
imp 11686 89
+ 6900 17
= 2420 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 11687 11693
imp 11694 89
= 59 2467
imp 11696 89
all 11697
imp 11698 89
imp 11699 1248
imp 446 11700
all 11701
imp 4012 11702
imp 4229 11703
imp 11695 11704
imp 11683 11705
all 11706
= 128 2272
imp 11708 89
all 11709
imp 11710 89
imp 446 7671
all 11712
imp 5092 11713
imp 136 11714
imp 11435 11715
imp 11711 11716
all 11717
all 11718
= 695 3835
imp 11720 89
all 11721
imp 11722 89
+ 3840 127
= 17 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11723 11729
imp 11730 89
imp 11731 89
imp 3831 11732
imp 11733 89
imp 11734 89
imp 1478 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
= 1950 5026
imp 11744 89
all 11745
imp 11746 89
+ 5031 1948
= 2866 11748
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 11747 11753
imp 11754 89
imp 2875 11755
imp 3784 11756
all 11757
all 11758
= 128 2420
imp 11760 89
all 11761
imp 11762 89
= 184 10351
imp 11764 89
all 11765
imp 11766 89
* 1 10351
+ 11768 17
= 3769 11769
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 11767 11774
imp 11775 89
imp 7704 1999
imp 136 11777
imp 11776 11778
imp 11763 11779
all 11780
all 11781
all 11782
imp 11759 11783
imp 5024 11784
imp 11743 11785
imp 4985 11786
= 5058 17
imp 11788 89
all 11789
imp 11790 89
imp 5082 393
imp 5066 11792
all 11793
all 11794
= 5 1524
imp 11796 89
= 695 5094
imp 11798 89
all 11799
imp 11800 89
+ 5099 127
= 3791 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11801 11807
imp 11808 89
imp 11809 89
imp 5092 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11797 11815
imp 11816 89
imp 11795 11817
imp 11818 89
imp 11819 89
imp 11791 11820
imp 11821 89
= 1950 5137
imp 11823 89
all 11824
imp 11825 89
+ 5142 1948
= 3769 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11826 11832
imp 11833 89
imp 4842 11834
imp 5066 11835
all 11836
all 11837
imp 7739 1999
imp 136 11839
imp 7735 11840
imp 7720 11841
all 11842
all 11843
all 11844
imp 11838 11845
imp 5135 11846
imp 1643 11847
imp 11822 11848
all 11849
imp 5185 393
imp 541 11851
all 11852
all 11853
= 695 5191
imp 11855 89
all 11856
imp 11857 89
+ 5196 127
= 5073 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11858 11864
imp 11865 89
imp 11866 89
imp 1006 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 1904 11872
imp 11873 89
imp 11854 11874
imp 11875 89
imp 11876 89
imp 132 11877
imp 11878 89
imp 541 7887
all 11880
all 11881
imp 7909 2001
imp 1973 11883
all 11884
all 11885
all 11886
imp 11882 11887
imp 5232 11888
imp 1643 11889
imp 11879 11890
all 11891
all 11892
imp 541 7934
all 11894
all 11895
imp 1006 7952
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 1904 11901
imp 11902 89
imp 11896 11903
imp 11904 89
imp 11905 89
imp 132 11906
imp 11907 89
= 3769 1940
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 1938 11913
imp 11914 89
= 5073 551
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 548 11920
imp 11921 89
= 5073 1958
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 1956 11927
imp 11928 89
imp 11922 11929
imp 541 11930
all 11931
all 11932
= 5176 1981
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 1979 11938
imp 11939 89
imp 11940 2001
imp 1973 11941
all 11942
all 11943
all 11944
imp 11933 11945
imp 11915 11946
imp 1643 11947
imp 11908 11948
all 11949
all 11950
all 11951
imp 8062 2009
all 11953
all 11954
all 11955
all 11956
= 5405 1526
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 1523 11962
imp 11963 89
imp 11964 393
imp 541 11965
all 11966
all 11967
= 5356 1912
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 1910 11973
imp 11974 89
imp 11975 89
imp 1006 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 1904 11981
imp 11982 89
imp 11968 11983
imp 11984 89
imp 11985 89
imp 132 11986
imp 11987 89
imp 11988 2009
all 11989
all 11990
all 11991
all 11992
all 11993
spec 2016 2272 3067
spec 11994 2265 11995
spec 11957 1524 11996
spec 11952 720 11997
spec 11893 549 11998
spec 11850 542 11999
spec 11787 394 12000
mp 4881 12001 3067
mp 4916 12002 3067
mp 4931 12003 3067
mp 4953 12004 3067
spec 11719 17 12005
spec 11707 1 12006
spec 11679 17 12007
spec 6877 549 6878
mp 5906 12009 6880
mp 11468 12010 3067
mp 3864 12008 12011
mp 11280 12012 3067
mp 4300 12013 4342
mp 11468 12014 3067
mp 11549 11652 12015
mp 11539 3067 3067
intro 12017
intro 12018
mp 11542 12016 12019
intro 12020
dne 12021
imp 1006 11308
all 12023
imp 12024 11513
imp 11513 12024
imp 12026 89
imp 12025 12027
+ 720 4785
+ 549 4787
= 12029 12030
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 1045 12037
all 12038
imp 12039 11333
imp 11333 12039
imp 12041 89
imp 12040 12042
imp 12043 89
imp 11483 12044
imp 11656 12045
spec 12046 1 3067
mp 3864 12047 12011
mp 11280 12048 3067
mp 12025 3067 3067
intro 12050
intro 12051
mp 12028 12049 12052
intro 12053
dne 12054
= 7 593
imp 12056 89
all 12057
imp 12058 89
imp 12059 12037
spec 12060 1 3067
imp 4229 201
imp 541 12062
spec 4137 127 4138
spec 12063 313 12064
mp 1006 12065 3067
spec 117 127 3067
mp 6875 12066 12067
mp 4114 12061 12068
intro 12069
gen 12070
mp 12024 12055 12071
mp 11513 3067 12072
= 695 313
imp 12074 89
all 12075
imp 12076 89
spec 11309 17 3067
spec 107 183 3067
mp 12077 12078 12079
mp 11523 12073 12080
intro 12081
mp 11526 12022 12082
subst 11333 3032 5 11505 12083
intro 12084
mp 11320 3067 12085
imp 843 89
imp 12039 11558
imp 11558 12039
imp 12089 89
imp 12088 12090
+ 1524 4958
+ 720 4960
= 12092 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 1992 12100
all 12101
imp 12102 11594
imp 11594 12102
imp 12104 89
imp 12103 12105
imp 12106 89
imp 6908 12107
imp 11683 12108
spec 12109 5 3067
= 1838 593
imp 12111 89
all 12112
imp 12113 89
imp 4122 4229
imp 12114 12115
= 2669 5
imp 12117 89
all 12118
imp 12119 89
imp 123 12120
imp 6230 12121
all 12122
spec 140 127 3067
spec 12123 313 12124
spec 12116 720 12125
mp 6875 12126 12067
mp 3758 12127 3067
mp 11656 12110 12128
mp 11668 12129 3067
mp 12089 3067 3067
intro 12131
intro 12132
mp 12091 12130 12133
intro 12134
dne 12135
+ 549 3160
= 12137 3231
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
imp 11558 12145
* 127 3159
* 12147 5
+ 549 12148
* 12147 1
+ 542 12150
= 12149 12151
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12146 89
imp 12159 12158
imp 12158 12159
imp 12161 89
imp 12160 12162
= 59 3159
imp 12164 89
all 12165
imp 12166 89
imp 12167 1248
imp 446 12168
all 12169
+ 720 749
+ 549 751
= 12171 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 11595
imp 12180 89
* 161 5
+ 720 12182
* 161 1
+ 549 12184
= 12183 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12181 12192
imp 12192 12181
imp 12194 89
imp 12193 12195
imp 12196 89
imp 1404 12197
+ 720 268
= 11614 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
= 11622 9267
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12206 12214
imp 12215 89
+ 720 1300
= 11633 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12216 12224
imp 12224 12216
imp 12226 89
imp 12225 12227
imp 12228 89
imp 1358 12229
all 12230
+ 2265 163
= 12232 1077
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
+ 2265 69
= 12240 2234
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12239 12248
imp 12249 89
+ 2265 2245
= 12251 2247
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12250 12258
imp 12258 12250
imp 12260 89
imp 12259 12261
imp 12262 89
imp 1358 12263
all 12264
all 12265
spec 2263 394 3067
spec 12266 142 12267
spec 12231 5 12268
spec 12198 2608 12269
= 695 6895
imp 12271 89
all 12272
imp 12273 89
+ 6900 127
= 2420 12275
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
imp 12274 12280
imp 12281 89
imp 527 11700
all 12283
imp 4012 12284
imp 4229 12285
imp 12282 12286
imp 11683 12287
= 2669 2272
imp 12289 89
all 12290
imp 12291 89
* 1574 2420
s 12293
= 184 12294
imp 12295 89
all 12296
imp 12297 89
* 1 12294
+ 12299 17
= 2866 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12298 12305
imp 12306 89
imp 12120 11714
imp 12307 12308
imp 12292 12309
all 12310
imp 136 7712
imp 11776 12312
imp 11763 12313
all 12314
all 12315
* 5 2467
s 12317
+ 12318 1
= 12319 5026
imp 12320 89
all 12321
imp 12322 89
+ 5031 12317
= 2866 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12323 12329
imp 12330 89
imp 2875 12331
imp 3784 12332
all 12333
all 12334
= 695 3881
imp 12336 89
all 12337
imp 12338 89
+ 3886 127
= 17 12340
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 12339 12345
imp 12346 89
imp 12347 89
imp 3876 12348
imp 12349 89
imp 12350 89
imp 1478 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 11847
imp 7806 12360
imp 7815 11851
all 12362
all 12363
= 5 2265
imp 12365 89
imp 7704 11867
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12366 12371
imp 12372 89
imp 12364 12373
imp 12374 89
imp 12375 89
imp 10242 12376
imp 12377 89
imp 1643 7922
imp 12378 12379
all 12380
imp 541 7995
all 12382
all 12383
imp 8017 2001
imp 1973 12385
all 12386
all 12387
all 12388
imp 12384 12389
imp 7979 12390
imp 1643 12391
imp 11908 12392
all 12393
all 12394
= 3791 1940
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 1938 12400
imp 12401 89
= 5176 551
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 548 12407
imp 12408 89
= 5176 1958
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 1956 12414
imp 12415 89
imp 12409 12416
imp 541 12417
all 12418
all 12419
= 5270 1981
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 1979 12425
imp 12426 89
imp 12427 2001
imp 1973 12428
all 12429
all 12430
all 12431
imp 12420 12432
imp 12402 12433
imp 1643 12434
imp 8062 12435
all 12436
all 12437
all 12438
imp 8169 2009
all 12440
all 12441
all 12442
all 12443
= 8220 1526
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 1523 12449
imp 12450 89
imp 12451 393
imp 541 12452
all 12453
all 12454
= 5405 1912
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 1910 12460
imp 12461 89
imp 12462 89
imp 1006 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 1904 12468
imp 12469 89
imp 12455 12470
imp 12471 89
imp 12472 89
imp 132 12473
imp 12474 89
imp 12475 2009
all 12476
all 12477
all 12478
all 12479
all 12480
spec 2016 2420 3067
spec 12481 2272 12482
spec 12444 2265 12483
spec 12439 1524 12484
spec 12395 720 12485
spec 12381 549 12486
spec 12361 542 12487
mp 4985 12488 3067
mp 3860 12489 3067
mp 5024 12490 3067
mp 12335 12491 3067
spec 12316 127 12492
spec 12311 5 12493
spec 12288 127 12494
mp 11656 12495 12128
mp 11668 12496 3067
mp 5971 12497 6555
mp 3758 12498 3067
mp 12170 12270 12499
mp 12161 3067 3067
intro 12501
intro 12502
mp 12163 12500 12503
intro 12504
dne 12505
s 11527
+ 12507 1
= 12508 11366
imp 12509 89
all 12510
imp 12511 89
+ 11371 11527
= 2272 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12512 12518
imp 12519 89
= 592 11395
imp 12521 89
all 12522
imp 12523 89
+ 11400 142
= 2420 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12524 12530
imp 12531 89
imp 11420 4261
imp 12532 12533
* 1852 2420
s 12535
= 184 12536
imp 12537 89
all 12538
imp 12539 89
* 1 12536
+ 12541 17
= 2866 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12540 12547
imp 12548 89
= 7 12536
imp 12550 89
all 12551
imp 12552 89
+ 12541 5
= 2866 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12553 12559
imp 12560 89
imp 12561 119
imp 12549 12562
all 12563
= 7 10351
imp 12565 89
all 12566
imp 12567 89
+ 11768 5
= 3769 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12568 12574
imp 12575 89
imp 12576 119
imp 11776 12577
all 12578
all 12579
= 3791 492
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 490 12585
imp 12586 89
= 3791 647
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 646 12592
imp 12593 89
imp 12594 119
imp 12587 12595
all 12596
all 12597
all 12598
spec 660 2265 3067
spec 12599 1524 12600
spec 12580 313 12601
spec 12564 17 12602
spec 12534 11334 12603
mp 11379 12604 3067
* 5 3159
s 12606
+ 12607 1
= 12608 11395
imp 12609 89
all 12610
imp 12611 89
+ 11400 12606
= 2420 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12612 12618
imp 12619 89
imp 6908 12620
imp 3762 12621
spec 12334 127 3067
spec 12622 5 12623
mp 3758 12624 3067
mp 11668 12625 3067
mp 12520 12605 12626
subst 11594 17 11334 12627 3067
mp 12158 12506 12628
mp 11558 3067 3067
intro 12630
intro 12631
mp 12146 12629 12632
intro 12633
dne 12634
mp 11558 12136 12635
spec 12038 1 12636
spec 225 1 3067
spec 224 127 12638
spec 282 1 3067
spec 281 127 12640
mp 4114 12641 3067
mp 393 12639 12642
mp 12087 12643 3067
mp 1006 12637 12644
mp 11308 3067 12645
intro 12646
subst 4539 1 127 3067 4541
mp 12144 3067 3067
intro 12649
intro 12650
mp 12146 12629 12651
intro 12652
dne 12653
subst 12037 127 1 12648 12654
mp 11308 3067 12655
intro 12656
mp 12087 12647 12657
intro 12658
dne 12659
intro 12660
gen 12661
intro 12662
mp 11321 12086 12663
intro 12664
mp 11324 3067 12665
intro 12666
gen 12667
mp 11282 11299 12668
intro 12669
dne 12670
intro 12671
intro 12672
gen 12673
intro 12674
gen 12675
mp 11076 11267 12676
intro 12677
intro 12678
intro 12679
intro 12680
gen 12681
gen 12682
gen 12683
gen 12684
gen 12685
gen 12686
gen 12687
gen 12688
gen 12689
mp 2395 11052 12690
intro 12691
+ 542 749
+ 394 751
= 12693 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 889 766
imp 2059 12702
all 12703
imp 12704 89
imp 766 12705
imp 12706 89
imp 12707 89
imp 889 12708
imp 12709 89
imp 12710 11513
imp 11319 12711
imp 12701 12712
+ 549 912
= 12714 915
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
+ 549 749
= 12722 954
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
= 11325 2098
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 2194 12736
imp 12729 12737
imp 12721 12738
all 12739
+ 142 1126
+ 127 3610
= 12741 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
= 3610 5
imp 12750 89
all 12751
imp 12752 89
imp 12753 2088
all 12754
imp 12755 89
imp 2059 12756
imp 12757 89
imp 12758 89
imp 2087 12759
imp 12760 89
imp 12761 2105
imp 922 12762
imp 12749 12763
all 12764
all 12765
all 12766
spec 2112 5 3067
spec 12767 1 12768
spec 2110 127 12769
spec 12740 17 12770
spec 12713 59 12771
mp 2232 3067 3067
intro 12773
intro 12774
mp 2243 3067 12775
intro 12776
dne 12777
mp 2232 12772 12778
mp 2241 3067 3067
intro 12780
intro 12781
mp 2243 3067 12782
intro 12783
dne 12784
mp 2241 12779 12785
= 268 163
imp 12787 89
all 12788
imp 12789 89
= 59 163
imp 12791 89
all 12792
imp 12793 89
= 12184 5
imp 12795 89
all 12796
imp 12797 89
imp 766 12798
imp 2059 12799
all 12800
imp 12801 89
imp 12794 12802
imp 12803 89
imp 12804 89
imp 12790 12805
imp 12806 89
imp 1404 12807
spec 2223 5 3067
spec 12808 1 12809
mp 1358 12810 3067
mp 2221 12786 12811
intro 12812
mp 2255 3067 12813
= 268 378
imp 12815 89
all 12816
imp 12817 89
* 747 5
+ 542 12819
* 747 1
+ 17 12821
= 12820 12822
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
= 12693 752
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 12829 12836
imp 12818 12837
= 751 747
imp 12839 89
all 12840
imp 12841 89
* 394 142
* 12843 5
+ 127 12844
* 12843 1
+ 17 12846
= 12845 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 931
imp 12842 12855
all 12856
= 914 127
imp 12858 89
all 12859
imp 12860 89
imp 952 4693
imp 12861 12862
all 12863
all 12864
spec 974 5 3067
spec 12865 59 12866
spec 12857 127 12867
spec 12838 17 12868
= 59 59
spec 2202 1 3067
refl 59
law 12872
mp 12870 12871 12873
intro 12874
mp 2204 12869 12875
mp 2254 12876 3067
mp 2232 3067 12877
= 70 378
imp 12879 89
all 12880
imp 12881 89
+ 17 268
= 11311 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12829 12890
imp 12882 12891
= 268 747
imp 12893 89
all 12894
imp 12895 89
imp 12854 952
imp 12896 12897
all 12898
spec 974 1 3067
spec 973 59 12900
spec 12899 127 12901
spec 12892 17 12902
= 64 59
spec 2206 5 3067
= 1 69
= 70 7155
spec 66 5 3067
spec 12907 1 12908
subst 12906 59 64 12909 12873
mp 12904 12905 12910
intro 12911
mp 2208 12903 12912
mp 2254 12913 3067
mp 2241 12878 12914
intro 12915
intro 12916
mp 2256 12814 12917
intro 12918
intro 12919
gen 12920
gen 12921
gen 12922
gen 12923
mp 2264 12692 12924
intro 12925
= 51 0
imp 12927 99
= 246 51
imp 12929 89
all 12930
imp 12931 89
= 7 51
imp 12933 89
all 12934
imp 12935 89
* 51 69
+ 12937 1
= 12938 69
imp 12939 89
imp 12936 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12932 12945
imp 12946 89
imp 12928 12947
imp 12948 89
= 55 127
imp 12950 89
all 12951
imp 12952 89
imp 446 1247
imp 527 12954
all 12955
imp 12956 89
imp 1362 12957
imp 12958 89
imp 12959 89
imp 12953 12960
imp 12961 89
imp 12927 206
+ 1464 1
= 12964 378
imp 12965 89
imp 12936 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12932 12971
imp 12972 89
imp 12963 12973
imp 12974 89
imp 12975 12710
imp 12962 12976
= 70 394
imp 12978 89
all 12979
imp 12980 89
imp 1326 789
all 12982
imp 12983 89
imp 788 12984
imp 12985 89
imp 12986 89
imp 12981 12987
imp 12988 89
= 828 1123
imp 12990 89
imp 453 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 255 12996
imp 12997 89
imp 1024 12998
imp 12999 89
imp 2087 2186
all 13001
imp 13002 89
imp 889 13003
imp 13004 89
imp 13005 89
imp 2083 13006
imp 13007 89
imp 13000 13008
imp 12989 13009
all 13010
all 13011
spec 2199 5 3067
spec 13012 1 13013
spec 2197 51 13014
spec 12977 59 13015
imp 527 1363
all 13017
imp 13018 89
imp 97 13019
imp 13020 89
imp 13021 89
imp 12953 13022
imp 13023 89
imp 1404 13024
spec 1373 5 3067
spec 13025 1 13026
mp 1358 13027 3067
mp 1371 13016 13028
* 51 59
+ 13030 0
= 13031 59
imp 13032 89
imp 12932 13033
imp 13034 89
= 69 0
imp 12927 13036
* 51 378
+ 13038 1
= 13039 378
imp 13040 89
imp 12936 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 12932 13046
imp 13047 89
imp 13037 13048
imp 13049 89
imp 12942 13050
imp 12927 862
= 4320 747
imp 13053 89
imp 12936 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 12932 13059
imp 13060 89
imp 13052 13061
imp 13062 89
imp 12968 13063
all 13064
= 1007 12843
imp 13066 89
imp 1006 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 523 13072
imp 13073 89
imp 1002 13074
imp 13075 89
imp 2178 13076
all 13077
all 13078
spec 1022 59 3067
spec 13079 51 13080
spec 13065 59 13081
spec 13051 0 13082
mp 12932 3067 4571
+ 12937 0
= 13085 1
+ 64 0
add0 64
law 13088
= 13085 8973
= 12937 1
* 51 64
spec 56 64 3067
= 12937 55
refl 13030
law 13095
subst 13094 59 64 12909 13096
subst 13091 13092 64 13093 13097
refl 13031
law 13099
subst 13090 13030 64 13098 13100
subst 13086 13087 64 13089 13101
subst 13086 64 59 12910 13102
mp 13032 13084 13103
intro 13104
mp 13035 13083 13105
mp 12949 13029 13106
intro 13107
gen 13108
gen 13109
mp 2224 12926 13110
intro 13111
mp 794 3067 3067
intro 13113
intro 13114
mp 796 3067 13115
intro 13116
dne 13117
mp 788 3067 3067
intro 13119
intro 13120
mp 793 13118 13121
intro 13122
dne 13123
= 914 17
imp 13125 89
all 13126
imp 13127 89
spec 13126 1 3067
= 127 208
imp 13130 89
all 13131
spec 213 17 3067
mp 1309 13133 3067
= 912 17
* 912 208
= 13136 235
* 1219 208
* 127 208
= 13138 13139
= 1219 127
imp 13140 13141
* 1121 208
= 13143 236
= 1121 5
imp 13144 13145
all 13146
spec 244 912 3067
spec 13147 17 13148
spec 13142 1 13149
* 1219 1
= 13151 268
* 1219 142
= 13153 1
* 394 163
* 542 161
= 13156 1
* 542 394
= 13158 1
spec 3636 17 3637
= 1 747
imp 1261 842
+ 747 1
= 13163 13158
imp 13164 89
imp 1045 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 389 13170
imp 13171 89
imp 13162 13172
imp 13173 89
= 751 13158
imp 13175 89
all 13176
imp 13177 89
* 549 542
= 914 13179
imp 13180 89
all 13181
imp 13182 89
= 142 0
imp 13184 206
= 246 394
imp 13186 89
all 13187
imp 13188 89
= 8810 13179
imp 13190 89
imp 1992 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13189 13196
imp 13197 89
imp 13185 13198
imp 13199 89
imp 13200 13175
imp 13183 13201
= 2071 17
imp 13203 89
all 13204
imp 13205 89
= 394 0
imp 13207 206
= 246 542
imp 13209 89
all 13210
imp 13211 89
+ 1148 1
= 13213 17
imp 13214 89
imp 2687 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13212 13220
imp 13221 89
imp 13208 13222
imp 13223 89
imp 13224 2080
imp 13206 13225
all 13226
spec 2147 127 3067
spec 13227 12843 13228
spec 13202 17 13229
= 751 542
imp 13231 89
all 13232
imp 13233 89
= 914 549
imp 13235 89
all 13236
imp 13237 89
= 914 1126
imp 13239 89
all 13240
imp 13241 89
imp 13238 13242
= 2071 69
imp 13244 89
all 13245
imp 13246 89
imp 13206 13247
all 13248
spec 279 127 3067
spec 13249 394 13250
spec 13243 142 13251
= 751 394
imp 13253 89
all 13254
imp 13255 89
imp 1326 398
imp 7528 13257
all 13258
imp 13259 89
imp 13256 13260
imp 13261 89
imp 13262 89
imp 13234 13263
mp 13234 3067 3067
intro 13265
intro 13266
mp 13264 3067 13267
intro 13268
dne 13269
mp 13234 13252 13270
mp 13178 13230 13271
mp 13174 13272 3067
refl 378
law 13274
subst 13161 378 12843 13273 13275
subst 13159 378 1191 13160 13276
= 13156 2071
refl 13155
law 13279
subst 13278 163 142 3067 13280
subst 13157 12843 1191 13277 13281
* 127 394
* 5 13283
= 1 13156
* 5 127
* 394 13286
* 542 1189
= 13288 1
* 5 1123
* 542 142
* 17 13291
= 13292 70
spec 7078 127 7079
refl 13290
law 13295
subst 13293 1123 13283 13294 13296
* 6988 127
* 7001 1
* 17 2071
= 13299 13300
spec 7097 394 7098
spec 13301 127 13302
* 912 127
= 13153 3635
refl 13304
law 13306
subst 13305 912 6988 7080 13307
= 1 13153
* 542 70
= 13151 13310
* 1126 1
* 549 59
= 13312 13313
all 13314
spec 86 394 3067
spec 13315 5 13316
spec 13311 127 13317
subst 13309 13304 13287 13318 13307
subst 13289 13304 13298 13308 13319
subst 13289 13298 13290 13303 13320
subst 13289 13290 13284 13297 13321
spec 3636 5 3637
subst 13278 163 13286 13323 13280
subst 13157 13287 13284 13322 13324
subst 13285 13155 13284 13325 13280
* 7001 142
= 13327 1
subst 13328 13290 13284 13297 13303
subst 13154 13298 13284 13329 13308
subst 13154 13284 13155 13326 13330
subst 13154 13155 1191 13282 13331
subst 13152 127 208 3067 13332
mp 13137 13150 13333
mp 13135 3067 13334
intro 13335
gen 13336
mp 13132 13134 13337
intro 13338
dne 13339
mp 2056 13129 13340
intro 13341
mp 13128 3067 13342
intro 13343
gen 13344
mp 787 13124 13345
intro 13346
dne 13347
mp 2059 3067 13348
mp 784 3067 3067
intro 13350
intro 13351
mp 796 3067 13352
intro 13353
dne 13354
= 751 17
imp 13356 89
all 13357
imp 13358 89
spec 13357 1 3067
= 749 17
* 749 208
= 13362 235
* 1146 208
= 13364 13139
= 1146 127
imp 13365 13366
* 1145 208
= 13368 236
= 1145 5
imp 13369 13370
all 13371
spec 244 749 3067
spec 13372 17 13373
spec 13367 1 13374
= 7112 268
* 1146 142
= 13377 1
* 163 142
* 161 394
= 13380 1
= 13380 7104
refl 13379
law 13383
subst 13382 163 394 3067 13384
subst 13381 12843 1191 13277 13385
* 5 4376
= 1 13380
* 13286 142
* 1189 1
* 17 751
= 13390 13391
spec 7097 127 7098
spec 13392 142 13393
subst 13382 163 13286 13323 13384
subst 13381 13389 13387 13394 13395
subst 13388 13379 13387 13396 13384
* 3625 127
* 1336 142
= 13399 1
* 5 747
* 17 12843
= 13402 70
spec 7105 127 7106
refl 13401
law 13405
subst 13403 747 4376 13404 13406
spec 7093 127 7099
subst 13400 13401 13387 13407 13408
= 13377 3635
* 749 127
refl 13411
law 13412
subst 13410 749 3625 7107 13413
subst 13378 13398 13387 13409 13414
subst 13378 13387 13379 13397 13415
subst 13378 13379 1191 13386 13416
subst 13376 127 208 3067 13417
mp 13363 13375 13418
mp 13361 3067 13419
intro 13420
gen 13421
mp 13132 13134 13422
intro 13423
dne 13424
mp 886 13360 13425
intro 13426
mp 13359 3067 13427
intro 13428
gen 13429
mp 783 13355 13430
intro 13431
dne 13432
mp 889 3067 13433
= 914 3625
imp 13435 89
all 13436
= 914 6988
imp 13438 89
all 13439
imp 13440 89
= 914 10868
imp 13442 89
all 13443
imp 13444 89
imp 13264 89
= 914 542
imp 13447 89
all 13448
imp 13449 89
imp 7528 1326
imp 7580 13451
all 13452
imp 13453 89
imp 13450 13454
imp 13455 89
imp 13456 89
imp 13238 13457
imp 13458 89
= 59 10931
imp 13460 89
all 13461
imp 13462 89
= 59 7001
imp 13464 89
all 13465
imp 13466 89
imp 13467 1340
imp 13463 13468
imp 13459 13469
= 2071 720
imp 13471 89
all 13472
imp 13473 89
= 2071 549
imp 13475 89
all 13476
imp 13477 89
= 59 1524
imp 13479 89
all 13480
imp 13481 89
imp 7580 7528
imp 13482 13483
all 13484
imp 13485 89
imp 13478 13486
imp 13487 89
imp 13488 89
imp 13474 13489
imp 13490 89
* 17 720
= 59 13492
imp 13493 89
all 13494
imp 13495 89
imp 13463 13467
imp 13496 13497
imp 13491 13498
all 13499
= 268 1524
imp 13501 89
all 13502
imp 13503 89
= 268 720
imp 13505 89
all 13506
imp 13507 89
= 59 2265
imp 13509 89
all 13510
imp 13511 89
imp 13482 527
imp 13512 13513
all 13514
imp 13515 89
imp 13508 13516
imp 13517 89
imp 13518 89
imp 13504 13519
imp 13520 89
* 17 1524
= 59 13522
imp 13523 89
all 13524
imp 13525 89
imp 13496 1348
imp 13526 13527
imp 13521 13528
all 13529
all 13530
= 268 2265
imp 13532 89
all 13533
imp 13534 89
= 59 2272
imp 13536 89
all 13537
imp 13538 89
imp 13539 1327
all 13540
imp 13541 89
imp 1322 13542
imp 13543 89
imp 13544 89
imp 13535 13545
imp 13546 89
* 17 2265
= 59 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 1349
imp 13547 13553
all 13554
all 13555
all 13556
spec 1355 394 3067
spec 13557 142 13558
spec 13531 127 13559
spec 13500 1 13560
spec 13470 142 13561
mp 13446 13562 3067
= 1 1148
refl 914
law 13565
subst 13564 914 5 3067 13566
subst 1052 914 7104 10905 13567
subst 2087 5 7104 13568 3067
mp 13445 13563 13569
spec 13439 1 3067
mp 3636 13571 8696
intro 13572
mp 13441 13570 13573
spec 967 1 3067
= 394 208
imp 13576 89
all 13577
imp 13184 89
spec 213 142 3067
mp 13579 13580 3067
= 749 127
= 13362 13139
= 13364 8930
= 1146 142
imp 13584 13585
spec 13372 127 13373
spec 13586 1 13587
= 7112 751
= 7102 1
* 13158 17
= 13591 1
* 13179 5
* 720 549
* 13594 17
= 13595 1
* 549 1148
* 720 7494
= 13598 1
* 549 1336
* 720 3361
= 13601 1
* 7494 394
* 720 127
* 13604 542
= 13605 3363
refl 13603
law 13607
subst 13606 7494 127 3067 13608
* 394 549
* 17 13610
= 1 13605
= 13605 1
* 10931 394
* 127 720
* 13615 542
= 13616 1
* 549 394
* 17 13618
* 720 542
* 127 13620
= 13621 268
* 1 720
= 1115 13623
spec 66 549 3067
spec 13624 394 13625
refl 13619
law 13627
subst 13622 13618 13610 13626 13628
* 13615 1
* 127 1115
= 13630 13631
all 3645
spec 86 17 3067
spec 13633 549 13634
spec 13632 394 13635
subst 13617 13619 13611 13629 13636
spec 13624 17 13625
subst 13606 7494 10931 13638 13608
subst 13613 13614 13611 13637 13639
subst 13612 13603 13611 13640 13608
* 13604 1
* 720 268
= 13642 13643
* 10264 1
* 1524 59
= 13645 13646
all 13647
spec 86 549 3067
spec 13648 17 13649
spec 13644 394 13650
subst 13612 13603 13600 13651 13608
subst 13602 13603 13614 13639 13652
subst 13602 13614 13619 13636 13653
subst 13602 13619 13611 13629 13654
subst 13602 13611 13603 13641 13655
subst 13602 13603 13283 13609 13656
= 13598 1115
refl 13597
law 13659
subst 13658 1148 1336 3067 13660
subst 13599 13600 13283 13657 13661
* 5 7018
= 1 13598
* 549 10868
* 720 10931
= 13666 1
* 5 13179
* 17 13594
= 13669 70
spec 13624 542 13625
refl 13668
law 13672
subst 13670 13179 7018 13671 13673
* 3376 542
* 13492 1
* 17 1115
= 13676 13677
spec 7097 549 7098
spec 13678 542 13679
* 1126 542
* 1113 549
= 13682 3541
spec 13624 5 13625
refl 13681
law 13685
subst 13683 1126 3376 13684 13686
= 1 13682
* 1113 1
* 720 70
= 13689 13690
spec 13648 5 13649
spec 13691 542 13692
subst 13688 13681 13665 13693 13686
subst 13667 13681 13675 13687 13694
subst 13667 13675 13668 13680 13695
subst 13667 13668 13663 13674 13696
spec 3611 5 3612
subst 13658 1148 10868 13698 13660
subst 13599 13665 13663 13697 13699
subst 13664 13597 13663 13700 13660
* 7018 5
* 549 720
* 13703 17
= 13704 1
* 542 3376
* 549 13492
= 13707 1
* 10868 549
* 10931 1
* 17 3610
= 13710 13711
spec 7097 542 7098
spec 13712 549 13713
* 1148 549
* 7494 720
= 13716 13623
refl 13715
law 13718
subst 13717 1148 10868 13698 13719
= 1 13716
* 7494 1
* 549 70
= 13722 13723
* 9207 1
* 720 59
= 13725 13726
all 13727
spec 86 542 3067
spec 13728 5 13729
spec 13724 549 13730
subst 13721 13715 13706 13731 13719
subst 13708 13715 13709 13720 13732
subst 13708 13709 13663 13714 13733
* 542 1126
* 549 1113
= 13736 3610
refl 13735
law 13738
subst 13737 1126 3376 13684 13739
* 13703 1
* 549 1115
= 13741 13742
spec 13728 549 13729
spec 13743 5 13744
subst 13705 13735 13706 13740 13745
subst 13705 13706 13663 13734 13746
= 13595 7155
refl 13593
law 13749
subst 13748 13179 7018 13671 13750
subst 13596 13702 13663 13747 13751
subst 13596 13663 13597 13701 13752
subst 13596 13597 13283 13662 13753
= 13591 7155
imp 13207 13184
+ 13158 1
= 13757 13594
imp 13758 89
imp 2687 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13212 13764
imp 13765 89
imp 13756 13766
imp 13767 89
= 2071 13594
imp 13769 89
all 13770
imp 13771 89
* 1524 720
= 3610 13773
imp 13774 89
all 13775
imp 13776 89
= 542 0
imp 13778 206
= 246 549
imp 13780 89
all 13781
imp 13782 89
+ 1126 1
= 13784 13773
imp 13785 89
imp 2889 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 13783 13791
imp 13792 89
imp 13779 13793
imp 13794 89
imp 13795 13769
imp 13777 13796
= 1115 17
imp 13798 89
all 13799
imp 13800 89
= 549 0
imp 13802 206
= 246 720
imp 13804 89
all 13805
imp 13806 89
+ 9207 1
= 13808 17
imp 13809 89
imp 4852 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13807 13815
imp 13816 89
imp 13803 13817
imp 13818 89
imp 13819 12750
imp 13801 13820
all 13821
spec 2147 394 3067
spec 13822 13179 13823
spec 13797 142 13824
= 3610 1524
imp 13826 89
all 13827
imp 13828 89
= 3610 10264
imp 13830 89
all 13831
imp 13832 89
imp 13829 13833
= 1115 69
imp 13835 89
all 13836
imp 13837 89
imp 13801 13838
all 13839
spec 279 394 3067
spec 13840 549 13841
spec 13834 542 13842
mp 13474 3067 3067
intro 13844
intro 13845
mp 13490 3067 13846
intro 13847
dne 13848
mp 13474 13843 13849
mp 13772 13825 13850
mp 13768 13851 3067
refl 12844
law 13853
subst 13755 12843 13179 13852 13854
subst 13592 13593 13283 13754 13855
= 1 13591
spec 7078 142 7079
subst 13755 12843 6986 13858 13854
subst 13592 7070 6987 7137 13859
subst 13857 12844 6987 13860 13854
subst 13590 7090 6987 7100 7110
subst 13590 6987 12844 13861 13862
subst 13590 12844 13283 13856 13863
subst 13589 394 208 3067 13864
mp 13583 13588 13865
mp 13582 3067 13866
intro 13867
gen 13868
mp 13578 13581 13869
intro 13870
dne 13871
mp 269 13575 13872
intro 13873
mp 969 3067 13874
intro 13875
gen 13876
mp 13437 13574 13877
intro 13878
dne 13879
mp 272 3067 13880
intro 13881
gen 13882
mp 2082 3067 13883
intro 13884
dne 13885
intro 13886
intro 13887
gen 13888
mp 2188 13434 13889
intro 13890
mp 2191 13349 13891
intro 13892
mp 2194 3067 13893
intro 13894
= 2160 747
imp 13896 89
imp 2158 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 2154 13902
imp 13903 89
imp 2150 13904
imp 13905 89
= 2160 12843
imp 13907 89
imp 2158 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 2154 13913
imp 13914 89
imp 2150 13915
imp 13916 89
imp 13917 206
spec 2173 378 3067
spec 13918 1 13919
imp 206 862
+ 4361 1
= 13922 12843
imp 13923 89
imp 409 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 259 13929
imp 13930 89
imp 13921 13931
imp 13932 89
subst 13933 5 0 3067 3067
mp 13906 13920 13934
subst 4539 1 0 13935 4541
= 268 0
imp 13937 89
all 13938
imp 13939 89
imp 2059 774
imp 2083 13941
all 13942
imp 13943 89
imp 13940 13944
imp 13945 89
= 751 0
imp 13947 89
all 13948
imp 13949 89
spec 102 127 3067
mp 13950 3067 13951
spec 102 17 3067
mp 13940 3067 13953
imp 2087 2059
imp 13234 13955
imp 766 2083
imp 13128 13957
all 13958
spec 1298 17 3067
spec 13959 142 13960
spec 13956 1 13961
mp 1318 3067 3067
intro 13963
intro 13964
mp 1334 3067 13965
intro 13966
dne 13967
mp 1318 13962 13968
mp 2083 13969 3067
subst 298 17 0 3067 13970
intro 13971
intro 13972
gen 13973
mp 13943 13954 13974
intro 13975
mp 13946 13952 13976
intro 13977
subst 2096 0 1 13936 13978
mp 2194 3067 13979
intro 13980
mp 4499 13895 13981
intro 13982
dne 13983
intro 13984
intro 13985
gen 13986
gen 13987
gen 13988
gen 13989
mp 2200 13112 13990
intro 13991
mp 2150 3067 3067
intro 13993
intro 13994
mp 2170 3067 13995
intro 13996
dne 13997
mp 2149 13998 4523
intro 13999
gen 14000
gen 14001
mp 2174 13992 14002
intro 14003
= 163 17
imp 1261 89
= 161 1
= 161 751
imp 1261 206
= 1046 127
imp 14010 89
imp 1045 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 389 14016
imp 14017 89
imp 14009 14018
imp 14019 89
imp 1261 862
= 162 127
imp 14022 89
imp 1045 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 389 14028
imp 14029 89
imp 14021 14030
imp 14031 89
imp 13184 842
+ 1123 1
= 14034 142
imp 14035 89
imp 1992 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 13189 14041
imp 14042 89
imp 14033 14043
imp 14044 89
= 8810 142
imp 14046 89
imp 1992 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 13189 14052
imp 14053 89
imp 13185 14054
imp 14055 89
imp 14056 1052
imp 14045 14057
imp 13207 862
= 8823 394
imp 14060 89
imp 2687 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 13212 14066
imp 14067 89
imp 14059 14068
imp 14069 89
= 13213 394
imp 14071 89
imp 2687 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 13212 14077
imp 14078 89
imp 13208 14079
imp 14080 89
imp 14081 119
imp 14070 14082
all 14083
= 1007 542
imp 14085 89
imp 1006 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 523 14091
imp 14092 89
imp 1002 14093
imp 14094 89
= 2115 542
imp 14096 89
imp 1006 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 523 14102
imp 14103 89
imp 2114 14104
imp 14105 89
imp 14106 119
imp 14095 14107
all 14108
all 14109
spec 2131 17 3067
spec 14110 127 14111
spec 14084 5 14112
spec 14058 1 14113
mp 14032 14114 3067
+ 268 0
= 14116 17
imp 14117 89
imp 389 14118
imp 14119 89
imp 13184 862
+ 1146 1
= 14122 142
imp 14123 89
imp 1992 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 13189 14129
imp 14130 89
imp 14121 14131
imp 14132 89
imp 14013 14133
imp 14049 14070
all 14135
= 828 394
imp 14137 89
imp 453 14138
imp 14139 89
imp 14140 14095
all 14141
all 14142
spec 1022 17 3067
spec 14143 127 14144
spec 14136 1 14145
spec 14134 0 14146
= 0 127
imp 14148 89
spec 4517 127 4518
spec 112 127 3067
mp 6602 14150 14151
subst 206 0 127 3067 4523
mp 1261 3067 14153
intro 14154
mp 14149 14152 14155
mp 389 3067 14156
+ 749 0
= 14158 1
= 1 749
refl 268
law 14161
subst 14160 268 3623 3638 14162
+ 3623 0
add0 3623
law 14165
= 14158 8973
refl 14116
law 14168
subst 14167 268 3623 3638 14169
subst 14159 14164 3623 14166 14170
subst 14159 3623 268 14163 14171
subst 14159 268 17 3067 14172
mp 14117 14157 14173
intro 14174
mp 14120 14147 14175
mp 14020 14115 14176
refl 163
law 14178
subst 14008 5 1 14177 14179
subst 14007 268 17 3067 14180
mp 14005 3067 14181
intro 14182
* 0 17
= 14184 1
= 2159 1
= 2159 64
= 1 142
refl 127
law 14189
subst 14188 127 0 3067 14190
refl 48
law 14192
subst 14187 0 127 14191 14193
subst 14186 268 17 3067 14194
= 1 2159
spec 49 1 3067
subst 14196 48 0 14197 14193
spec 49 5 3067
subst 14185 0 48 14198 14199
subst 14185 48 17 14195 14200
= 161 7155
subst 14202 127 0 3067 14179
subst 14007 2159 17 14201 14203
mp 14005 3067 14204
intro 14205
mp 14006 14183 14206
intro 14207
dne 14208
mp 14005 3067 14209
intro 14210
gen 14211
mp 271 3067 14212
intro 14213
dne 14214
intro 14215
intro 14216
gen 14217
gen 14218
gen 14219
mp 2148 14004 14220
intro 14221
mp 1015 3067 3067
intro 14223
intro 14224
mp 1017 3067 14225
intro 14226
dne 14227
= 0 17
imp 14229 89
= 2 127
imp 14231 89
all 14232
imp 14233 89
spec 4517 17 4518
spec 112 17 3067
mp 14234 14235 14236
subst 206 0 17 3067 4523
mp 842 3067 14238
intro 14239
mp 14230 14237 14240
mp 523 14228 14241
= 162 394
imp 14243 89
imp 1045 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 389 14249
imp 14250 89
imp 14021 14251
mp 14250 3067 3067
intro 14253
intro 14254
mp 14252 3067 14255
intro 14256
dne 14257
mp 389 14258 14156
= 127 17
imp 14260 202
+ 747 5
= 14262 394
imp 14263 89
imp 541 14264
imp 14265 89
+ 12843 17
= 14267 542
imp 14268 89
imp 6871 14269
imp 14270 89
= 14034 542
imp 14272 89
imp 1992 14273
imp 14274 89
= 142 127
imp 14276 1053
imp 14277 89
imp 14275 14278
imp 14271 14279
= 592 549
imp 14281 89
all 14282
imp 14283 89
+ 13158 127
= 14285 549
imp 14286 89
imp 14284 14287
imp 14288 89
= 13213 549
imp 14290 89
imp 2687 14291
imp 14292 89
= 394 5
imp 14294 6089
imp 14295 89
imp 14293 14296
imp 14289 14297
all 14298
+ 13179 17
= 14300 720
imp 14301 89
imp 11468 14302
imp 14303 89
= 13784 720
imp 14305 89
imp 2889 14306
imp 14307 89
= 542 5
imp 14309 1053
imp 14310 89
imp 14308 14311
imp 14304 14312
all 14313
all 14314
+ 13604 17
= 14316 1524
imp 14317 89
imp 5609 14318
imp 14319 89
= 13808 1524
imp 14321 89
imp 4852 14322
imp 14323 89
imp 14324 1055
imp 14320 14325
all 14326
all 14327
all 14328
= 748 2265
imp 14330 89
imp 1037 14331
imp 14332 89
= 1046 2265
imp 14334 89
imp 1045 14335
imp 14336 89
imp 14337 1055
imp 14333 14338
all 14339
all 14340
all 14341
all 14342
spec 1062 394 3067
spec 14343 142 14344
spec 14329 127 14345
spec 14315 5 14346
spec 14299 17 14347
spec 14280 1 14348
mp 14266 14349 3067
mp 14246 14350 3067
mp 14260 3067 3067
intro 14352
intro 14353
mp 14261 14351 14354
intro 14355
dne 14356
intro 14357
mp 14243 3067 3067
intro 14359
intro 14360
mp 14245 3067 14361
intro 14362
dne 14363
mp 14243 14358 14364
intro 14365
mp 1045 3067 3067
intro 14367
intro 14368
mp 14245 3067 14369
intro 14370
dne 14371
mp 1045 14366 14372
intro 14373
mp 14246 14374 3067
mp 14260 3067 14375
intro 14376
gen 14377
mp 14248 14259 14378
intro 14379
dne 14380
intro 14381
mp 1008 3067 3067
intro 14383
intro 14384
mp 1010 3067 14385
intro 14386
dne 14387
mp 1008 14382 14388
intro 14389
mp 1006 3067 3067
intro 14391
intro 14392
mp 1010 3067 14393
intro 14394
dne 14395
mp 1006 14390 14396
intro 14397
mp 1011 14398 3067
mp 37 3067 14399
intro 14400
gen 14401
mp 1013 14242 14402
intro 14403
dne 14404
mp 119 3067 14405
intro 14406
mp 2114 3067 3067
intro 14408
intro 14409
mp 2125 3067 14410
intro 14411
dne 14412
mp 842 14413 3067
subst 4539 1 0 14414 4541
mp 1002 3067 3067
intro 14416
intro 14417
mp 1017 3067 14418
intro 14419
dne 14420
mp 842 14421 3067
subst 1052 0 1 14415 14422
mp 119 3067 14423
intro 14424
mp 1309 14407 14425
intro 14426
dne 14427
intro 14428
intro 14429
gen 14430
gen 14431
gen 14432
gen 14433
mp 2132 14222 14434
intro 14435
imp 132 89
+ 127 69
= 14438 2234
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
+ 142 163
= 14446 12883
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 1084
spec 964 1 3067
spec 963 5 14455
spec 14454 17 14456
imp 665 89
imp 14458 393
spec 221 17 3067
spec 14459 5 14460
mp 14437 14461 3067
= 14446 11312
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 766
imp 766 14469
imp 14471 89
imp 14470 14472
+ 394 749
+ 542 751
= 14474 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 889
imp 889 14482
imp 14484 89
imp 14483 14485
imp 14486 89
imp 1141 14487
+ 542 912
= 14489 915
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 14496 2059
imp 2059 14496
imp 14498 89
imp 14497 14499
imp 14500 89
imp 662 14501
all 14502
imp 2079 2083
imp 2083 2079
imp 14505 89
imp 14504 14506
imp 14507 89
imp 120 14508
all 14509
all 14510
spec 2068 5 3067
spec 14511 17 14512
spec 14503 127 14513
spec 14488 1 14514
mp 402 14515 3067
mp 14471 3067 3067
intro 14517
intro 14518
mp 14473 14516 14519
intro 14520
dne 14521
imp 2087 889
imp 12753 14523
all 14524
imp 14525 89
imp 13128 14526
imp 14527 89
imp 14528 89
imp 13206 14529
mp 14528 3067 3067
intro 14531
intro 14532
mp 14530 3067 14533
intro 14534
dne 14535
mp 14525 3067 3067
intro 14537
intro 14538
mp 14527 14536 14539
intro 14540
dne 14541
spec 14524 1 14542
+ 394 3610
= 12741 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 2087
imp 2087 14551
imp 14553 89
imp 14552 14554
+ 394 9207
+ 542 1115
= 14556 14557
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 12753
imp 12753 14564
imp 14566 89
imp 14565 14567
imp 14568 89
imp 1141 14569
+ 542 10264
+ 127 10266
= 14571 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
= 1115 5
imp 14580 89
all 14581
imp 14582 89
imp 14579 14583
imp 14583 14579
imp 14585 89
imp 14584 14586
imp 14587 89
imp 662 14588
all 14589
+ 142 10297
+ 127 10299
= 14591 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
= 10266 5
imp 14600 89
all 14601
imp 14602 89
imp 14599 14603
imp 14603 14599
imp 14605 89
imp 14604 14606
imp 14607 89
imp 120 14608
all 14609
all 14610
spec 2068 394 3067
spec 14611 17 14612
spec 14590 127 14613
spec 14570 1 14614
mp 402 14615 3067
mp 14552 3067 3067
intro 14617
intro 14618
mp 14555 14616 14619
intro 14620
dne 14621
+ 394 1126
+ 142 3610
= 14623 14624
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
+ 542 9207
+ 17 1115
= 14632 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
+ 17 9207
= 14641 14557
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14640 14648
+ 127 10264
= 14650 10267
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
= 10275 14572
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14657 14664
all 14665
spec 964 394 3067
spec 14666 127 14667
spec 14649 17 14668
mp 14631 14669 3067
mp 14551 14622 14670
mp 2087 14543 14671
+ 394 2071
= 2070 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 2083
imp 2083 14680
imp 14682 89
imp 14681 14683
+ 542 3610
= 14623 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 2087
imp 2087 14692
imp 14694 89
imp 14693 14695
imp 14696 89
imp 1141 14697
+ 127 1115
= 14632 14699
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 12753
imp 12753 14706
imp 14708 89
imp 14707 14709
imp 14710 89
imp 662 14711
all 14712
+ 142 10264
= 14714 14572
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 14583
imp 14583 14721
imp 14723 89
imp 14722 14724
imp 14725 89
imp 120 14726
all 14727
all 14728
spec 2068 142 3067
spec 14729 17 14730
spec 14713 127 14731
spec 14698 1 14732
mp 402 14733 3067
mp 14681 3067 3067
intro 14735
intro 14736
mp 14684 14734 14737
intro 14738
dne 14739
+ 142 2071
= 6027 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
+ 542 1126
+ 17 3610
= 14749 14750
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
+ 17 1126
= 14758 14685
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14757 14765
+ 127 9207
= 14767 14633
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
= 14641 14699
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 14774 14781
all 14782
spec 964 142 3067
spec 14783 127 14784
spec 14766 17 14785
mp 14748 14786 3067
mp 14680 14740 14787
mp 2083 14672 14788
mp 766 14522 14789
mp 14469 3067 14790
intro 14791
gen 14792
mp 404 14462 14793
intro 14794
dne 14795
mp 14445 14457 14796
mp 2105 3067 14797
intro 14798
imp 2232 766
imp 766 2232
imp 14801 89
imp 14800 14802
imp 12701 889
imp 889 12701
imp 14805 89
imp 14804 14806
imp 14807 89
imp 144 14808
imp 12721 2059
imp 2059 12721
imp 14811 89
imp 14810 14812
imp 14813 89
imp 4226 14814
all 14815
spec 14511 127 14512
spec 14816 17 14817
spec 14809 1 14818
mp 129 14819 3067
mp 14801 3067 3067
intro 14821
intro 14822
mp 14803 14820 14823
intro 14824
dne 14825
imp 14631 2087
imp 2087 14631
imp 14828 89
imp 14827 14829
+ 394 1115
= 14632 14831
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 12753
imp 12753 14838
imp 14840 89
imp 14839 14841
imp 14842 89
imp 144 14843
+ 549 10264
= 14845 14572
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 14583
imp 14583 14852
imp 14854 89
imp 14853 14855
imp 14856 89
imp 4226 14857
all 14858
spec 14611 127 14612
spec 14859 17 14860
spec 14844 1 14861
mp 129 14862 3067
mp 14827 3067 3067
intro 14864
intro 14865
mp 14830 14863 14866
intro 14867
dne 14868
mp 14631 14869 3067
mp 2087 14543 14870
imp 14748 2083
imp 2083 14748
imp 14873 89
imp 14872 14874
= 14749 14544
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14882 2087
imp 2087 14882
imp 14884 89
imp 14883 14885
imp 14886 89
imp 144 14887
+ 549 9207
= 14889 14699
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 12753
imp 12753 14896
imp 14898 89
imp 14897 14899
imp 14900 89
imp 4226 14901
all 14902
spec 14729 127 14730
spec 14903 17 14904
spec 14888 1 14905
mp 129 14906 3067
mp 14872 3067 3067
intro 14908
intro 14909
mp 14875 14907 14910
intro 14911
dne 14912
mp 14748 14913 3067
mp 2083 14871 14914
mp 766 14826 14915
mp 2232 3067 14916
intro 14917
gen 14918
mp 131 3067 14919
intro 14920
dne 14921
mp 2105 3067 14922
intro 14923
mp 14437 14799 14924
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
mp 2113 14436 14935
intro 14936
intro 6077
mp 2060 3067 14938
mp 6024 3067 3067
intro 14940
intro 14941
mp 6026 6058 14942
intro 14943
dne 14944
mp 2059 14945 3067
subst 6071 25 5 3067 14946
intro 14947
mp 2061 14939 14948
intro 14949
intro 14950
gen 14951
gen 14952
gen 14953
gen 14954
mp 2069 14937 14955
intro 14956
+ 0 751
= 953 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
+ 0 914
= 1119 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 2059
spec 910 17 3067
spec 14974 1 14975
+ 2039 749
+ 3552 751
= 14977 14978
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
+ 2020 912
+ 4456 914
= 14986 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
= 923 14966
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 14994 15001
+ 2018 1148
+ 2020 2071
= 15003 15004
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 15011 2079
all 15012
+ 2018 1126
+ 2020 3610
= 15014 15015
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 15022 12749
all 15023
all 15024
spec 2032 17 3067
spec 15025 1 15026
spec 15013 0 15027
spec 15002 5 15028
+ 10829 912
= 15030 924
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
= 1 4456
refl 4454
law 15039
subst 15038 4454 5 4460 15040
refl 8
law 15042
spec 5802 8 5814
mp 2047 15044 3067
subst 5801 8 8 15043 15045
subst 15037 5 4454 15041 15046
mp 14985 15029 15047
mp 14965 14976 15048
intro 15049
mp 2048 3067 15050
= 14977 954
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
+ 10829 914
= 1119 15059
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15037 15066
spec 5812 8 5813
spec 15067 5 15068
+ 3554 914
= 1119 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15001 14994
imp 2079 15011
all 15079
imp 12749 15022
all 15081
all 15082
spec 2037 17 3067
spec 15083 1 15084
spec 15080 0 15085
spec 15078 5 15086
imp 2059 14973
spec 977 17 3067
spec 15088 1 15089
mp 889 15090 3067
mp 14965 15087 15091
subst 15077 8 8 15043 15092
subst 15037 4454 5 4460 15093
mp 15058 15069 15094
intro 15095
mp 2049 15051 15096
intro 15097
gen 15098
gen 15099
gen 15100
mp 2055 14957 15101
intro 15102
+ 10622 1148
+ 5922 2071
= 15104 15105
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
+ 142 542
+ 15113 1126
+ 5936 3610
= 15114 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
= 11017 15105
imp 15123 89
all 15124
imp 15125 89
spec 15120 5 3067
spec 15124 1 3067
= 11017 1
+ 17 913
+ 127 10857
= 15131 1
+ 17 915
+ 127 2070
= 15134 1
= 1 10903
= 10903 1
subst 15137 10867 10863 10902 10908
subst 15136 2021 10863 15138 10907
= 15134 128
refl 15133
law 15141
subst 15140 915 10871 10947 15142
subst 15135 10872 10863 10883 15143
subst 15135 10863 2021 15139 15144
= 15131 128
refl 15130
law 15147
subst 15146 913 915 3067 15148
subst 15132 15133 2021 15145 15149
= 1 15131
subst 15146 913 8709 10990 15148
subst 15132 10997 10958 11002 15152
subst 15151 15130 10958 15153 15148
subst 15129 10994 10958 11016 11021
subst 15129 10958 15130 15154 15155
subst 15129 15130 2021 15150 15156
mp 2022 15128 15157
intro 15158
mp 15126 15127 15159
intro 15160
mp 15122 3067 15161
intro 15162
gen 15163
mp 918 3067 15164
intro 15165
dne 15166
mp 15112 3067 15167
intro 15168
gen 15169
mp 921 3067 15170
intro 15171
dne 15172
intro 15173
gen 15174
gen 15175
gen 15176
gen 15177
mp 2038 15103 15178
intro 15179
= 10857 14741
imp 15181 89
all 15182
imp 15183 89
spec 14880 5 3067
spec 15182 1 3067
= 15130 15133
+ 1 10857
+ 1 2070
= 15188 15189
= 10857 2070
imp 15190 15191
+ 542 1121
+ 1 15193
= 15194 13
= 15193 5
imp 15195 15196
all 15197
spec 46 913 3067
spec 15198 915 15199
spec 15192 17 15200
= 1 15134
subst 15202 15133 10863 15144 15142
subst 15137 10863 15133 15203 15138
subst 15129 2021 15133 15204 3067
= 1 11017
subst 15206 2019 10958 15155 11020
subst 15132 10958 2019 15207 15153
subst 15132 2019 15133 15205 15208
mp 15187 15201 15209
mp 916 15186 15210
intro 15211
mp 15184 15185 15212
intro 15213
mp 14882 3067 15214
intro 15215
gen 15216
mp 2024 3067 15217
intro 15218
dne 15219
mp 14748 3067 15220
intro 15221
gen 15222
mp 2027 3067 15223
intro 15224
dne 15225
intro 15226
gen 15227
gen 15228
gen 15229
gen 15230
mp 2033 15180 15231
intro 15232
* 11337 549
s 15234
= 184 15235
imp 15236 89
all 15237
imp 15238 89
* 1 15235
+ 15240 17
= 720 15241
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
imp 15239 15246
imp 15247 89
imp 4134 2000
imp 15248 15249
imp 6871 15250
all 15251
all 15252
imp 2005 15253
all 15254
= 2 394
imp 15256 89
all 15257
imp 15258 89
imp 446 1888
all 15260
imp 1045 15261
imp 112 15262
imp 6657 15263
imp 15259 15264
all 15265
all 15266
ind 2005
= 59 414
imp 15269 89
all 15270
imp 15271 89
imp 15272 1248
imp 298 15273
all 15274
= 695 2754
imp 15276 89
all 15277
imp 15278 89
+ 2759 127
= 720 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 15279 15285
imp 15286 89
imp 6695 1052
imp 15287 15288
all 11126
= 184 5628
imp 15291 89
all 15292
imp 15293 89
+ 11272 17
= 2265 15295
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
imp 15294 15300
imp 15301 89
imp 11280 119
imp 15302 15303
all 15304
all 15305
= 2272 492
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 490 15311
imp 15312 89
= 2272 647
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 646 15318
imp 15319 89
imp 15320 119
imp 15313 15321
all 15322
all 15323
all 15324
spec 660 542 3067
spec 15325 394 15326
spec 15306 0 15327
spec 15290 5 15328
spec 15289 51 15329
mp 6657 15330 3067
mp 2334 15331 3067
subst 863 5 51 15332 3344
imp 1247 1888
all 15334
imp 15335 1254
imp 1254 15335
imp 15337 89
imp 15336 15338
* 208 17
s 15340
spec 1259 15341 3067
mp 15337 3067 3067
intro 15343
intro 15344
mp 15339 15342 15345
intro 15346
dne 15347
intro 3067
mp 1254 15348 15349
subst 15275 51 5 15333 15350
intro 15351
intro 15352
intro 15353
intro 15354
gen 15355
gen 15356
mp 15267 15268 15357
imp 6846 89
all 15359
imp 2480 89
all 15361
imp 15362 89
= 2272 348
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 337 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
all 15373
spec 365 549 3067
spec 15374 542 15375
spec 15363 17 15376
= 59 2608
imp 15378 89
all 15379
imp 15380 89
imp 15381 1248
imp 527 15382
all 15383
* 5 2593
s 15385
+ 15386 1
* 1585 720
s 15388
= 15387 15389
imp 15390 89
all 15391
imp 15392 89
* 1 15389
+ 15394 15385
= 1524 15395
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
imp 15393 15400
imp 15401 89
= 695 15389
imp 15403 89
all 15404
imp 15405 89
+ 15394 127
= 1524 15407
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
imp 15406 15412
imp 15413 89
* 2527 1524
s 15415
= 592 15416
imp 15417 89
all 15418
imp 15419 89
* 1 15416
+ 15421 142
= 2265 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15420 15427
imp 15428 89
= 7 15416
imp 15430 89
all 15431
imp 15432 89
+ 15421 5
= 2265 15434
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 15433 15439
imp 15440 89
imp 15441 4261
imp 15429 15442
* 1852 2265
s 15444
= 184 15445
imp 15446 89
all 15447
imp 15448 89
* 1 15445
+ 15450 17
= 2272 15451
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
imp 15449 15456
imp 15457 89
= 7 15445
imp 15459 89
all 15460
imp 15461 89
+ 15450 5
= 2272 15463
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 119
imp 15458 15471
all 15472
= 184 7404
imp 15474 89
all 15475
imp 15476 89
* 1 7404
+ 15478 17
= 2420 15479
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
imp 15477 15484
imp 15485 89
= 7 7404
imp 15487 89
all 15488
imp 15489 89
+ 15478 5
= 2420 15491
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 15490 15496
imp 15497 89
imp 15498 119
imp 15486 15499
all 15500
all 15501
= 2866 492
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 490 15507
imp 15508 89
= 2866 647
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 646 15514
imp 15515 89
imp 15516 119
imp 15509 15517
all 15518
all 15519
all 15520
spec 660 720 3067
spec 15521 549 15522
spec 15502 313 15523
spec 15473 17 15524
spec 15443 491 15525
mp 15414 15526 3067
= 1851 720
imp 15528 89
all 15529
imp 15530 89
= 7 5536
imp 15532 89
all 15533
imp 15534 89
* 1 5536
+ 15536 5
= 2265 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15535 15542
imp 15543 89
* 5 6122
s 15545
+ 15546 1
= 15547 15416
imp 15548 89
all 15549
imp 15550 89
+ 15421 15545
= 2265 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15551 15557
imp 15558 89
imp 15544 15559
imp 15531 15560
spec 2990 127 3067
spec 15561 1 15562
mp 14284 15563 3067
mp 6846 15564 3067
mp 15402 15527 15565
refl 17
law 15567
subst 843 17 491 15566 15568
= 59 6122
imp 15570 89
all 15571
imp 15572 89
imp 15573 15382
all 15574
imp 298 15382
all 15576
= 59 2791
imp 15578 89
all 15579
imp 15580 89
imp 15581 1251
all 15582
* 127 2791
= 59 15584
imp 15585 89
all 15586
imp 15587 89
imp 15588 1251
all 15589
imp 15583 15590
imp 1358 15591
spec 1422 1 3067
spec 1421 458 15593
spec 15592 455 15594
= 1838 720
imp 15596 89
all 15597
imp 15598 89
= 184 5536
imp 15600 89
all 15601
imp 15602 89
+ 15536 17
= 2265 15604
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 15603 15609
imp 15610 89
= 59 715
imp 15612 89
all 15613
imp 15614 89
imp 15615 1248
imp 446 15616
all 15617
imp 2889 15618
imp 4229 15619
imp 15611 15620
imp 15599 15621
= 2669 1524
imp 15623 89
all 15624
imp 15625 89
= 184 5568
imp 15627 89
all 15628
imp 15629 89
* 1 5568
+ 15631 17
= 2272 15632
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 15630 15637
imp 15638 89
imp 12120 11676
imp 15639 15640
imp 15626 15641
all 15642
spec 15643 1 3067
spec 15622 5 15644
spec 12116 542 12125
mp 6875 15646 12067
mp 14284 15647 3067
mp 6833 15645 15648
mp 6846 15649 3067
spec 12116 5 12125
mp 6875 15651 12067
mp 5763 15652 3067
mp 5912 15650 15653
mp 1647 15654 3067
mp 15577 15595 15655
imp 15581 15616
all 15657
imp 2889 15658
imp 4122 15659
imp 4916 15660
imp 4823 15661
= 59 3012
imp 15663 89
all 15664
imp 15665 89
imp 15666 11673
all 15667
imp 4852 15668
imp 201 15669
imp 3860 15670
imp 4041 15671
all 15672
= 1851 3881
imp 15674 89
all 15675
imp 15676 89
+ 3886 394
= 17 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15677 15683
imp 15684 89
imp 15685 89
imp 3876 15686
imp 15687 89
imp 15688 89
imp 1478 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 4012 1890
imp 201 15698
imp 15697 15699
imp 7775 15700
all 15701
all 15702
= 7807 142
imp 15704 89
all 15705
imp 15706 89
imp 5092 1890
imp 201 15708
imp 1879 15709
imp 15707 15710
all 15711
all 15712
all 15713
spec 1898 542 3067
spec 15714 394 15715
spec 15703 142 15716
spec 15673 127 15717
spec 15662 5 15718
mp 2855 3067 3067
intro 15720
intro 15721
mp 2917 3067 15722
intro 15723
dne 15724
mp 2855 15719 15725
mp 2954 15726 3067
mp 5763 15727 3067
mp 1647 15728 3067
mp 15575 15656 15729
subst 11549 491 17 15569 15730
mp 15384 3067 15731
intro 15732
gen 15733
mp 15360 15377 15734
intro 15735
dne 15736
intro 15737
intro 15738
intro 15739
intro 15740
gen 15741
gen 15742
intro 15743
gen 15744
mp 15255 15358 15745
intro 15746
intro 15747
intro 15748
intro 15749
gen 15750
gen 15751
gen 15752
gen 15753
gen 15754
gen 15755
gen 15756
mp 2017 15233 15757
intro 15758
+ 2592 51
= 59 15760
imp 15761 89
all 15762
imp 15763 89
imp 15764 1251
all 15765
+ 15340 51
* 6 127
+ 15768 51
= 15769 1
+ 7155 17
+ 51 15771
s 15768
= 1 15773
= 15773 1
+ 15771 51
+ 13286 127
+ 15777 51
= 15778 1
+ 7155 4370
+ 13286 246
+ 13286 1
+ 51 15782
= 15781 15783
+ 1189 8
+ 1189 1
+ 5 15786
= 15785 15787
all 15788
spec 34 7155 3067
spec 15789 51 15790
spec 15784 17 15791
+ 7155 4385
+ 13286 3544
= 15794 15782
refl 15793
law 15796
subst 15795 4385 4370 4392 15797
+ 15777 1
+ 13286 128
= 15799 15800
+ 1189 5
+ 15802 1
= 15803 15785
all 15804
spec 23 7155 3067
spec 15805 17 15806
spec 15801 51 15807
subst 15779 15793 15780 15798 15808
subst 15779 15780 15772 15792 15809
s 15771
= 1 15778
+ 15771 0
s 15813
+ 15777 0
s 15815
= 15816 208
add0 15771
law 15818
refl 15814
law 15820
subst 15817 15813 15771 15819 15821
addS 15771 0
law 15823
subst 15779 15814 15811 15822 15824
refl 15776
law 15826
subst 15812 15776 15811 15825 15827
= 15773 208
= 15768 1
* 246 17
* 3531 127
= 15832 1
+ 17 7155
spec 4390 7155 4391
+ 4257 7155
+ 4236 13286
+ 1 13286
= 15837 15838
refl 15836
law 15840
subst 15839 4257 17 4266 15841
spec 3535 1 3536
spec 3534 17 15843
subst 15833 15836 15834 15842 15844
subst 15833 15834 15771 15835 15845
= 15768 3623
refl 15340
law 15848
subst 15847 208 246 8987 15849
subst 15830 15831 15771 15846 15850
refl 15341
law 15852
subst 15829 15340 15771 15851 15853
subst 15775 15811 15776 15828 15854
subst 15775 15776 15772 15810 15855
subst 15774 15341 15772 15856 15853
= 15769 4479
refl 15767
law 15859
subst 15858 15340 15771 15851 15860
subst 15770 15776 15772 15810 15861
subst 15770 15772 15341 15857 15862
= 695 183
imp 15864 89
all 15865
imp 15866 89
imp 15867 185
imp 616 206
imp 15869 89
imp 15868 15870
imp 15871 89
imp 15872 527
all 15873
= 592 313
imp 15875 89
all 15876
imp 15877 89
imp 15878 15864
= 695 591
imp 15880 89
all 15881
imp 15882 89
imp 15883 206
imp 15884 89
imp 15879 15885
imp 15886 89
imp 15887 298
all 15888
* 591 17
+ 15890 51
= 59 15891
imp 15892 89
all 15893
imp 15894 89
* 313 17
+ 15896 51
= 59 15897
imp 15898 89
all 15899
imp 15900 89
imp 15901 1248
imp 15895 15902
all 15903
imp 15889 15904
= 1851 127
imp 15906 89
all 15907
imp 15908 89
imp 15909 5760
= 128 593
imp 15911 89
all 15912
imp 15913 89
imp 15914 206
imp 15915 89
imp 15910 15916
imp 15917 89
imp 15918 298
all 15919
* 593 17
+ 15921 51
= 59 15922
imp 15923 89
all 15924
imp 15925 89
imp 15926 1455
all 15927
imp 15920 15928
all 15929
spec 1460 6 3067
spec 15930 208 15931
spec 15905 17 15932
= 695 2929
imp 15934 89
all 15935
imp 15936 89
+ 2934 127
= 17 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15937 15943
imp 15944 89
imp 15945 89
imp 2926 15946
imp 15947 89
imp 15948 89
imp 1478 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 766
= 8 593
imp 15959 89
all 15960
imp 15961 89
spec 1836 1 3067
spec 1835 591 15963
spec 4517 1 4518
mp 112 15965 4549
= 183 6
+ 11337 1
= 15968 183
imp 15969 89
all 15970
imp 15971 89
+ 1585 1
= 15973 5
imp 15974 89
all 15975
imp 15976 89
= 313 1
imp 15978 89
imp 15977 15979
spec 204 183 3067
spec 15980 6 15981
= 15973 6
imp 15983 89
all 15984
imp 15985 89
imp 5767 15986
spec 190 183 3067
spec 15987 5 15988
mp 4130 15989 3067
mp 15972 15982 15990
+ 183 0
+ 313 0
= 15993 1
= 15993 695
refl 15992
law 15996
subst 15995 0 1 4542 15997
subst 15994 184 6 3067 15998
= 1 15993
+ 4370 0
add0 4370
law 16002
= 15993 8973
= 1 3544
= 3544 1
= 3553 208
refl 4457
law 16008
subst 16007 4456 17 6102 16009
addS 17 0
law 16011
subst 16006 4457 183 16010 16012
refl 4385
law 16014
subst 16005 4385 183 16013 16015
subst 15978 4385 4370 4392 16016
subst 16004 183 4370 16017 15997
subst 15994 16001 4370 16003 16018
subst 16000 15992 4370 16019 15997
subst 15978 4370 15992 16020 16017
subst 15978 15992 6 15999 16021
mp 15967 15991 16022
intro 16023
subst 206 0 1 3067 4523
mp 206 16024 16025
intro 16026
mp 4515 15966 16027
mp 259 15964 16028
= 8 183
imp 16030 89
all 16031
imp 16032 89
= 25 313
imp 16034 89
all 16035
imp 16036 89
imp 4134 123
imp 16037 16038
spec 140 1 3067
spec 139 6 16040
spec 16039 591 16041
+ 1 183
= 16043 6
spec 16031 183 3067
+ 5 313
= 16046 1
+ 51 42
+ 313 5
= 1 16049
= 16049 1
+ 4370 1
+ 3513 5
= 16053 1
+ 51 25
+ 51 150
= 16056 246
refl 16055
law 16058
subst 16057 25 42 5776 16059
+ 3513 1
+ 51 128
= 16061 16062
spec 8688 17 8689
spec 16063 1 16064
subst 16054 16055 16048 16060 16065
= 16049 13
refl 184
law 16068
subst 16067 183 4370 16017 16069
subst 16051 16052 16048 16066 16070
subst 16050 184 16048 16071 16069
+ 1 4370
+ 5 246
= 16074 8686
spec 34 1 3067
spec 33 51 16076
spec 16075 17 16077
= 16046 8
refl 16043
law 16080
subst 16079 183 4370 16017 16081
subst 16047 16073 16048 16078 16082
subst 16047 16048 184 16072 16083
subst 16047 184 6 3067 16084
mp 16044 16045 16085
intro 16086
mp 16033 16042 16087
= 2669 593
imp 16089 89
all 16090
imp 16091 89
= 695 549
imp 16093 89
all 16094
imp 16095 89
= 2851 5
imp 16097 89
all 16098
imp 16099 89
imp 16100 4134
imp 16096 16101
spec 5770 394 5771
spec 16102 591 16103
mp 713 16104 3067
imp 12120 16100
imp 2855 16106
= 4819 17
imp 16108 89
all 16109
imp 16110 89
imp 123 7666
imp 16111 16112
all 16113
spec 140 394 3067
spec 16114 142 16115
spec 16107 591 16116
mp 2673 16117 3067
spec 117 142 3067
mp 12114 16118 16119
mp 16092 16105 16120
mp 4118 16088 16121
mp 15962 16029 16122
spec 15958 127 16123
mp 2752 16124 3067
intro 16125
mp 15868 3067 3067
intro 16127
intro 16128
mp 15871 3067 16129
intro 16130
dne 16131
= 592 6
imp 16133 89
all 16134
imp 16135 89
imp 665 16136
spec 190 17 3067
spec 16137 5 16138
spec 6877 5 6878
mp 5906 16140 6880
mp 4130 16141 3067
mp 132 16139 16142
mp 15867 16132 16143
mp 185 16126 16144
intro 16145
gen 16146
mp 15874 15933 16147
subst 15766 15767 15341 15863 16148
subst 15275 4356 4126 4485 16149
intro 16150
intro 16151
intro 16152
intro 16153
gen 16154
gen 16155
gen 16156
gen 16157
gen 16158
mp 1899 15759 16159
intro 16160
imp 4623 89
all 16162
spec 1618 17 3067
imp 766 2087
imp 13206 16165
all 16166
spec 1298 127 3067
spec 16167 1 16168
spec 13958 5 16169
imp 2859 1502
all 16171
all 16172
* 2519 5
s 16174
= 695 16175
imp 16176 89
all 16177
imp 16178 89
* 1 16175
+ 16180 127
= 17 16181
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
imp 16179 16186
imp 16187 89
imp 16188 89
imp 16173 16189
imp 16190 89
imp 16191 89
imp 1478 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 2083
imp 13189 16201
spec 1691 127 3067
spec 16202 1 16203
mp 389 16204 3067
mp 4623 16205 3067
mp 2059 16170 16206
= 592 16175
imp 16208 89
all 16209
imp 16210 89
+ 16180 142
= 17 16212
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 16211 16217
imp 16218 89
imp 16219 89
imp 16173 16220
imp 16221 89
imp 16222 89
imp 1478 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 4623 766
imp 16231 16232
imp 4827 1502
all 16234
all 16235
* 1843 5
s 16237
= 592 16238
imp 16239 89
all 16240
imp 16241 89
* 1 16238
+ 16243 142
= 17 16244
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16242 16249
imp 16250 89
imp 16251 89
imp 16236 16252
imp 16253 89
imp 16254 89
imp 1478 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16200 766
imp 16263 16264
all 16265
imp 3784 1502
all 16267
all 16268
* 2717 5
s 16270
= 592 16271
imp 16272 89
all 16273
imp 16274 89
* 1 16271
+ 16276 142
= 17 16277
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 16275 16282
imp 16283 89
imp 16284 89
imp 16269 16285
imp 16286 89
imp 16287 89
imp 1478 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 16296 1825
all 16297
all 16298
imp 4229 16299
spec 1830 127 3067
spec 16300 17 16301
mp 147 16302 3067
spec 16266 1 16303
spec 16233 5 16304
mp 4623 16305 3067
mp 1742 16306 3067
mp 298 16207 16307
mp 13359 3067 16308
intro 16309
gen 16310
mp 16163 16164 16311
intro 16312
dne 16313
intro 16314
gen 16315
intro 16316
intro 16317
gen 16318
gen 16319
mp 1837 16161 16320
intro 16321
+ 1524 394
= 184 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 1502
all 16328
all 16329
+ 549 127
s 16331
* 16332 5
s 16333
= 592 16334
imp 16335 89
all 16336
imp 16337 89
* 1 16334
+ 16339 142
= 17 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16338 16345
imp 16346 89
imp 16347 89
imp 16330 16348
imp 16349 89
imp 16350 89
imp 1478 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
+ 2265 542
= 184 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 1502
all 16365
all 16366
+ 720 142
s 16368
* 16369 5
s 16370
= 695 16371
imp 16372 89
all 16373
imp 16374 89
* 1 16371
+ 16376 127
= 17 16377
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 16375 16382
imp 16383 89
imp 16384 89
imp 16367 16385
imp 16386 89
imp 16387 89
imp 1478 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16396 2059
+ 2272 542
= 184 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 1502
all 16403
all 16404
+ 1524 142
s 16406
* 16407 5
s 16408
= 695 16409
imp 16410 89
all 16411
imp 16412 89
* 1 16409
+ 16414 127
= 17 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16413 16420
imp 16421 89
imp 16422 89
imp 16405 16423
imp 16424 89
imp 16425 89
imp 1478 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 2083
all 16435
= 1851 16175
imp 16437 89
all 16438
imp 16439 89
+ 16180 394
= 17 16441
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
imp 16440 16446
imp 16447 89
imp 16448 89
imp 16173 16449
imp 16450 89
imp 16451 89
imp 1478 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
= 695 16238
imp 16461 89
all 16462
imp 16463 89
+ 16243 127
= 17 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16464 16470
imp 16471 89
imp 16472 89
imp 16236 16473
imp 16474 89
imp 16475 89
imp 1478 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
+ 2420 542
= 184 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 1502
all 16490
all 16491
+ 2265 142
s 16493
* 16494 5
s 16495
= 695 16496
imp 16497 89
all 16498
imp 16499 89
* 1 16496
+ 16501 127
= 17 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16500 16507
imp 16508 89
imp 16509 89
imp 16492 16510
imp 16511 89
imp 16512 89
imp 1478 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 889
all 16522
all 16523
imp 16484 16524
spec 1789 142 3067
spec 16525 17 16526
mp 16460 16527 3067
spec 16436 1 16528
spec 16397 5 16529
imp 541 1502
all 16531
all 16532
s 4309
= 1851 16534
imp 16535 89
all 16536
imp 16537 89
* 1 16534
+ 16539 394
= 17 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16538 16545
imp 16546 89
imp 16547 89
imp 16533 16548
imp 16549 89
imp 16550 89
imp 1478 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
= 1 505
refl 143
law 16561
subst 16560 143 127 3067 16562
subst 16559 127 143 16563 3067
mp 16359 16530 16564
mp 272 3067 16565
intro 16566
gen 16567
mp 146 3067 16568
intro 16569
dne 16570
intro 16571
intro 16572
gen 16573
gen 16574
intro 16575
gen 16576
gen 16577
mp 1831 16322 16578
intro 16579
+ 720 1574
= 184 16581
imp 16582 89
all 16583
imp 16584 89
imp 16585 1502
all 16586
all 16587
+ 542 591
s 16589
* 16590 5
s 16591
= 695 16592
imp 16593 89
all 16594
imp 16595 89
* 1 16592
+ 16597 127
= 17 16598
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 16596 16603
imp 16604 89
imp 16605 89
imp 16588 16606
imp 16607 89
imp 16608 89
imp 1478 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
imp 16617 889
all 16618
imp 1786 16619
all 16620
+ 549 0
= 184 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 1502
all 16627
all 16628
* 7192 5
s 16630
= 695 16631
imp 16632 89
all 16633
imp 16634 89
* 1 16631
+ 16636 127
= 17 16637
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 16635 16642
imp 16643 89
imp 16644 89
imp 16629 16645
imp 16646 89
imp 16647 89
imp 1478 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 766
all 16657
ind 1786
imp 1052 889
spec 1242 5 3067
spec 16660 1 16661
= 1851 1799
imp 16663 89
all 16664
imp 16665 89
+ 1804 394
= 17 16667
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
imp 16666 16672
imp 16673 89
imp 16674 89
imp 1797 16675
imp 16676 89
imp 16677 89
imp 1478 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 4623 1052
imp 16686 16687
imp 16200 119
imp 16231 16689
all 16690
spec 1746 17 3067
spec 16691 5 16692
spec 16688 1 16693
mp 1742 16694 3067
= 592 16534
imp 16696 89
all 16697
imp 16698 89
+ 16539 142
= 17 16700
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
imp 16699 16705
imp 16706 89
imp 16707 89
imp 16533 16708
imp 16709 89
imp 16710 89
imp 1478 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
subst 16719 4456 17 6102 3067
mp 1677 16695 16720
mp 119 16662 16721
intro 16722
gen 16723
mp 16658 16659 16724
+ 1524 549
= 184 16726
imp 16727 89
all 16728
imp 16729 89
imp 16730 1502
all 16731
all 16732
+ 549 394
s 16734
* 16735 5
s 16736
= 695 16737
imp 16738 89
all 16739
imp 16740 89
* 1 16737
+ 16742 127
= 17 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16741 16748
imp 16749 89
imp 16750 89
imp 16733 16751
imp 16752 89
imp 16753 89
imp 1478 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
s 148
* 16763 1
= 5 16764
imp 16765 89
imp 16762 16766
imp 16767 89
imp 16768 89
all 16769
s 1748
= 184 16771
imp 16772 89
all 16773
imp 16774 89
imp 16775 1502
all 16776
all 16777
s 1757
* 16779 5
s 16780
= 695 16781
imp 16782 89
all 16783
imp 16784 89
* 1 16781
+ 16786 127
= 17 16787
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16785 16792
imp 16793 89
imp 16794 89
imp 16778 16795
imp 16796 89
imp 16797 89
imp 1478 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
s 16726
= 184 16807
imp 16808 89
all 16809
imp 16810 89
imp 16811 1502
all 16812
all 16813
s 16735
* 16815 5
s 16816
= 695 16817
imp 16818 89
all 16819
imp 16820 89
* 1 16817
+ 16822 127
= 17 16823
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 16821 16828
imp 16829 89
imp 16830 89
imp 16814 16831
imp 16832 89
imp 16833 89
imp 1478 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
+ 2265 720
= 184 16843
imp 16844 89
all 16845
imp 16846 89
imp 16847 1502
all 16848
all 16849
* 16771 5
s 16851
= 695 16852
imp 16853 89
all 16854
imp 16855 89
* 1 16852
+ 16857 127
= 17 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 16856 16863
imp 16864 89
imp 16865 89
imp 16850 16866
imp 16867 89
imp 16868 89
imp 1478 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
s 10827
* 16878 1
= 5 16879
imp 16880 89
imp 16877 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16842 16886
spec 1687 150 3067
spec 16887 1 16888
+ 127 6
s 150
+ 142 183
= 16892 1
+ 51 2653
= 1 16763
= 16763 1
+ 2653 51
+ 2018 51
= 16898 1
+ 5 3513
+ 17 246
= 16901 16055
spec 7230 51 7231
spec 16902 127 16903
+ 5 3544
+ 17 3549
= 16906 25
refl 16905
law 16908
subst 16907 3544 3513 3548 16909
+ 17 143
= 5858 16911
spec 7266 127 7267
spec 16912 51 16913
subst 16899 16905 16900 16910 16914
subst 16899 16900 16894 16904 16915
s 2653
= 1 16898
+ 2653 0
s 16919
+ 2018 0
s 16921
= 16922 208
add0 2653
law 16924
refl 16920
law 16926
subst 16923 16919 2653 16925 16927
addS 2653 0
law 16929
subst 16899 16920 16917 16928 16930
refl 16897
law 16932
subst 16918 16897 16917 16931 16933
= 16763 208
spec 3546 5 3547
refl 16891
law 16937
subst 16935 150 2653 16936 16938
subst 16896 16917 16897 16934 16939
subst 16896 16897 16894 16916 16940
subst 16895 16891 16894 16941 16938
+ 127 3531
+ 142 4370
= 16944 1
+ 51 148
= 16946 246
refl 16056
law 16948
subst 16947 150 2653 16936 16949
+ 142 246
= 16951 8683
+ 394 8
+ 5 1838
= 16953 16954
all 16955
spec 34 127 3067
spec 16956 51 16957
spec 16952 5 16958
subst 16945 16056 16894 16950 16959
= 16892 143
refl 16890
law 16962
subst 16961 6 3531 4470 16963
subst 16893 16943 16894 16960 16964
subst 16893 16894 16891 16942 16965
subst 16719 16890 16891 16966 3067
mp 16806 16889 16967
subst 863 5 16764 3067 3344
* 1 16763
* 5 16878
= 16971 1
+ 7155 3635
+ 1 16973
* 16878 5
= 1 16975
= 16975 1
+ 51 2018
* 16978 1
+ 51 10622
* 16980 5
= 16981 1
* 2018 1
+ 55 16983
* 10622 5
+ 1464 16985
= 16986 1
+ 1 16983
+ 5 16985
= 16989 8
= 16985 1
+ 70 751
+ 163 912
= 16993 1
+ 7155 751
+ 13286 912
= 16996 15782
refl 16995
law 16998
subst 16997 751 3635 8696 16999
= 16993 8700
= 268 3623
spec 66 17 3067
spec 17002 1 17003
refl 16992
law 17005
subst 17001 70 7155 17004 17006
subst 16994 16995 16973 17000 17007
* 10622 1
+ 268 914
= 17009 17010
* 5972 1
+ 751 59
= 17012 17013
all 17014
spec 80 17 3067
spec 17015 142 17016
spec 17011 1 17017
subst 16991 16992 16973 17008 17018
refl 16988
law 17020
subst 16990 16983 16973 17019 17021
+ 1 16985
= 16986 17023
refl 16984
law 17025
subst 17024 55 1 3690 17026
subst 16987 16988 16974 17022 17027
* 16980 1
+ 55 17009
= 17029 17030
spec 3535 2018 3536
spec 17031 1 17032
subst 16982 16984 16974 17028 17033
= 16975 64
= 16878 1
+ 10622 51
= 17037 1
+ 17 3515
+ 127 246
= 17040 16062
spec 10880 51 10881
spec 17041 142 17042
+ 127 7188
= 17044 128
refl 16906
law 17046
subst 17045 3549 3515 7187 17047
spec 11012 51 11013
subst 17038 16906 17039 17048 17049
subst 17038 17039 16978 17043 17050
s 2018
= 1 17037
+ 10622 0
s 17054
= 17055 208
add0 2018
law 17057
refl 16922
law 17059
subst 17056 16921 2018 17058 17060
addS 2018 0
law 17062
subst 17038 16922 17052 17061 17063
refl 16898
law 17065
subst 17053 16898 17052 17064 17066
= 16878 208
refl 16763
law 17069
subst 17068 148 2018 10967 17070
subst 17036 17052 16898 17067 17071
subst 17036 16898 16978 17051 17072
refl 16764
law 17074
subst 17035 16763 16978 17073 17075
subst 16977 16979 16974 17034 17076
subst 16976 16764 16974 17077 17075
* 1 16978
* 5 16980
= 17080 1
* 1 2018
+ 52 17082
* 5 10622
+ 3421 17084
= 17085 1
+ 1 17082
+ 5 17084
= 17088 8
* 5 128
+ 13286 59
= 17090 17091
spec 73 17 3432
spec 17092 142 17093
refl 17087
law 17095
subst 17089 17082 16973 17094 17096
+ 1 17084
= 17085 17098
refl 17083
law 17100
subst 17099 52 1 3440 17101
subst 17086 17087 16974 17097 17102
spec 3447 2018 3448
subst 17081 17083 16974 17103 17104
= 16971 59
refl 16970
law 17107
subst 17106 16763 16978 17073 17108
subst 16972 17079 16974 17105 17109
subst 16972 16974 16764 17078 17110
= 914 69
imp 17112 89
all 17113
imp 17114 89
imp 13128 17115
spec 13249 1 13250
spec 17116 16763 17117
imp 16877 2083
spec 17119 1 3067
mp 16762 17120 3067
mp 2059 17118 17121
subst 2083 16970 16764 17111 17122
subst 2083 16764 5 16969 17123
intro 17124
mp 16765 3067 3067
intro 17126
intro 17127
mp 16767 3067 17128
intro 17129
dne 17130
mp 16765 17125 17131
intro 17132
mp 16762 3067 3067
intro 17134
intro 17135
mp 16767 3067 17136
intro 17137
dne 17138
mp 16762 17133 17139
intro 17140
mp 16768 17141 3067
mp 13359 3067 17142
intro 17143
gen 17144
mp 16770 16968 17145
intro 17146
dne 17147
intro 17148
gen 17149
intro 17150
gen 17151
mp 16621 16725 17152
intro 17153
gen 17154
gen 17155
mp 1790 16580 17156
intro 17157
imp 4599 119
imp 2554 17159
all 17160
all 17161
imp 1746 17162
all 17163
= 592 1465
imp 17165 89
all 17166
imp 17167 89
+ 1470 142
= 17 17169
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 17168 17174
imp 17175 89
imp 17176 89
imp 1505 17177
imp 17178 89
imp 17179 89
imp 1478 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 1716 119
imp 17188 17189
all 17190
all 17191
ind 1746
spec 1717 5 3067
mp 17188 17194 3067
subst 1052 51 1 4570 17195
intro 17196
intro 17197
gen 17198
gen 17199
mp 17192 17193 17200
= 17 318
imp 17202 89
imp 4623 17203
imp 17204 89
imp 17205 89
all 17206
= 5 601
imp 17208 89
imp 16200 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 6192 17214
spec 1687 17 3067
spec 17215 5 17216
mp 2554 17217 3067
= 17 601
imp 17219 89
imp 16200 17220
imp 17221 89
imp 17222 89
all 17223
= 592 1854
imp 17225 89
all 17226
imp 17227 89
+ 1859 142
= 17 17229
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
imp 17228 17234
imp 17235 89
imp 17236 89
imp 1850 17237
imp 17238 89
imp 17239 89
imp 1478 17240
imp 17241 89
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
* 593 1
= 5 17249
imp 17250 89
imp 16484 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 4196 17256
spec 1687 127 3067
spec 17257 5 17258
mp 17248 17259 3067
= 142 1
= 15921 1
mp 17219 3067 3067
intro 17263
intro 17264
mp 17221 3067 17265
intro 17266
dne 17267
subst 843 17 601 17268 15568
= 15921 17249
= 1851 16238
imp 17271 89
all 17272
imp 17273 89
+ 16243 394
= 17 17275
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 17274 17280
imp 17281 89
imp 17282 89
imp 16236 17283
imp 17284 89
imp 17285 89
imp 1478 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 16484 1052
imp 17294 17295
= 695 16271
imp 17297 89
all 17298
imp 17299 89
+ 16276 127
= 17 17301
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
imp 17300 17306
imp 17307 89
imp 17308 89
imp 16269 17309
imp 17310 89
imp 17311 89
imp 1478 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17320 119
imp 16296 17321
all 17322
spec 17323 5 3067
spec 17296 1 17324
= 127 598
imp 17326 89
imp 16231 17327
mp 16231 3067 3067
intro 17329
intro 17330
mp 17328 3067 17331
intro 17332
dne 17333
mp 16231 17325 17334
mp 16200 3067 3067
intro 17336
intro 17337
mp 17221 3067 17338
intro 17339
dne 17340
mp 16200 17335 17341
refl 598
law 17343
subst 17270 5 1 17342 17344
subst 17262 601 17 17269 17345
mp 17326 3067 3067
intro 17347
intro 17348
mp 17328 3067 17349
intro 17350
dne 17351
subst 17261 598 17 17346 17352
mp 14260 3067 17353
intro 17354
gen 17355
mp 17224 17260 17356
intro 17357
dne 17358
mp 37 3067 17359
intro 17360
gen 17361
mp 17207 17218 17362
intro 17363
dne 17364
intro 17365
intro 17366
gen 17367
gen 17368
intro 17369
gen 17370
mp 17164 17201 17371
mp 1747 17158 17372
intro 17373
= 5 51
= 17 51
s 4257
= 592 17377
imp 17378 89
all 17379
imp 17380 89
* 1 17377
+ 17382 142
= 127 17383
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
imp 17381 17388
imp 17389 89
= 7 17377
imp 17391 89
all 17392
imp 17393 89
+ 17382 5
= 127 17395
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 17394 17400
imp 17401 89
imp 17402 4261
imp 17390 17403
s 4236
= 184 17405
imp 17406 89
all 17407
imp 17408 89
* 1 17405
+ 17410 17
= 142 17411
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 17409 17416
imp 17417 89
= 7 17405
imp 17419 89
all 17420
imp 17421 89
+ 17410 5
= 142 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17422 17428
imp 17429 89
imp 17430 119
imp 17418 17431
all 17432
= 542 492
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
imp 490 17438
imp 17439 89
= 542 647
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 646 17445
imp 17446 89
imp 17447 119
imp 17440 17448
all 17449
all 17450
all 17451
spec 660 5 3067
spec 17452 1 17453
spec 658 0 17454
spec 17433 17 17455
spec 17404 51 17456
mp 1704 17457 3067
mp 1478 17458 3067
intro 17459
mp 1704 3067 3067
intro 17461
intro 17462
mp 1706 3067 17463
intro 17464
dne 17465
mp 1704 17460 17466
intro 17467
mp 1505 3067 3067
intro 17469
intro 17470
mp 1706 3067 17471
intro 17472
dne 17473
mp 1505 17468 17474
intro 17475
mp 1707 3067 3067
intro 17477
intro 17478
mp 1709 3067 17479
intro 17480
dne 17481
mp 1707 17476 17482
intro 17483
mp 1478 3067 3067
intro 17485
intro 17486
mp 1709 3067 17487
intro 17488
dne 17489
mp 1478 17484 17490
intro 17491
mp 1710 17492 3067
mp 17376 3067 17493
intro 17494
gen 17495
mp 1712 3067 17496
intro 17497
dne 17498
mp 17375 3067 17499
intro 17500
gen 17501
mp 1715 3067 17502
intro 17503
dne 17504
intro 17505
gen 17506
mp 1718 17374 17507
intro 17508
= 17 208
imp 17510 89
all 17511
spec 367 5 3067
mp 255 17513 3067
= 17 58
imp 17515 89
imp 1573 17516
imp 17517 89
imp 17518 89
all 17519
imp 4118 1502
all 17521
all 17522
* 11337 5
s 17524
= 592 17525
imp 17526 89
all 17527
imp 17528 89
* 1 17525
+ 17530 142
= 17 17531
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 17529 17536
imp 17537 89
imp 17538 89
imp 17523 17539
imp 17540 89
imp 17541 89
imp 1478 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
all 17548
imp 17549 89
spec 1687 1 3067
spec 1686 5 17551
subst 16559 17 208 3067 3067
mp 17550 17552 17553
= 749 1
subst 843 17 58 3067 15568
= 749 64
subst 17557 127 6 3067 14162
subst 17555 58 17 17556 17558
mp 269 13575 17559
intro 17560
intro 17561
mp 17515 3067 3067
intro 17563
intro 17564
mp 17517 3067 17565
intro 17566
dne 17567
mp 17515 17562 17568
intro 17569
mp 1573 3067 3067
intro 17571
intro 17572
mp 17517 3067 17573
intro 17574
dne 17575
mp 1573 17570 17576
intro 17577
mp 17518 17578 3067
mp 969 3067 17579
intro 17580
gen 17581
mp 17520 17554 17582
intro 17583
dne 17584
mp 272 3067 17585
intro 17586
gen 17587
mp 17512 17514 17588
intro 17589
dne 17590
intro 17591
intro 17592
gen 17593
gen 17594
mp 1692 17509 17595
intro 17596
imp 17207 89
= 127 601
imp 17599 89
imp 16200 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
s 15921
= 7 17606
imp 17607 89
all 17608
imp 17609 89
* 1 17606
+ 17611 5
= 127 17612
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 17610 17617
imp 17618 89
imp 17619 89
all 17620
= 394 348
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
imp 337 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
all 17631
spec 365 5 3067
spec 17632 1 17633
spec 363 127 17634
= 142 17249
imp 17636 89
imp 16484 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
spec 17640 1 3067
= 142 1471
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
imp 1469 17648
imp 17649 89
= 542 1494
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
imp 1492 17655
imp 17656 89
imp 3109 17657
imp 1794 17658
all 17659
all 17660
= 184 1799
imp 17662 89
all 17663
imp 17664 89
+ 1804 17
= 142 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
imp 17673 89
imp 17661 17674
imp 17675 89
imp 17676 89
imp 17650 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
spec 16198 17 3067
= 1463 17377
imp 17684 89
all 17685
imp 17686 89
+ 17382 51
= 127 17688
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 17687 17693
imp 17694 89
* 1486 142
s 17696
= 1485 17697
imp 17698 89
all 17699
imp 17700 89
* 1 17697
+ 17702 1483
= 394 17703
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 17701 17708
imp 17709 89
imp 1548 17710
imp 1647 17711
all 17712
all 17713
imp 17714 17620
imp 17715 89
imp 17716 89
imp 17695 17717
imp 17718 89
spec 17680 5 3067
mp 17695 3067 3067
= 695 1843
imp 17722 89
all 17723
imp 17724 89
= 7 414
imp 17726 89
all 17727
imp 17728 89
* 1 414
+ 17730 5
= 542 17731
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 17729 17736
imp 17737 89
+ 16534 1
* 11337 394
s 17740
= 17739 17741
imp 17742 89
all 17743
imp 17744 89
* 1 17741
+ 17746 4309
= 542 17747
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 17745 17752
imp 17753 89
imp 17738 17754
imp 17725 17755
= 1485 1952
imp 17757 89
all 17758
imp 17759 89
+ 1957 1483
= 549 17761
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
imp 17760 17766
imp 17767 89
imp 558 17768
imp 2721 17769
all 17770
spec 17771 5 3067
spec 17756 1 17772
imp 7666 4134
imp 11468 17774
spec 5770 542 5771
spec 17775 1574 17776
mp 1647 17777 3067
mp 8322 17778 8343
mp 2523 17773 17779
mp 1548 17780 3067
intro 17781
intro 17782
gen 17783
gen 17784
mp 17714 3067 17785
mp 17619 17786 3067
intro 17787
mp 17716 17721 17788
intro 17789
mp 17719 17720 17790
intro 17791
mp 17682 17683 17792
intro 17793
mp 16200 3067 17794
+ 1652 1
* 2527 17
s 17797
= 17796 17798
imp 17799 89
all 17800
imp 17801 89
* 1 17798
+ 17803 1651
= 127 17804
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 17802 17809
imp 17810 89
= 592 17798
imp 17812 89
all 17813
imp 17814 89
+ 17803 142
= 127 17816
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
imp 17815 17821
imp 17822 89
* 1852 127
s 17824
= 1851 17825
imp 17826 89
all 17827
imp 17828 89
* 1 17825
+ 17830 394
= 142 17831
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
imp 17829 17836
imp 17837 89
= 7 17825
imp 17839 89
all 17840
imp 17841 89
+ 17830 5
= 142 17843
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
imp 17842 17848
imp 17849 89
imp 17850 17261
imp 17838 17851
* 2725 142
s 17853
= 184 17854
imp 17855 89
all 17856
imp 17857 89
* 1 17854
+ 17859 17
= 394 17860
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 17858 17865
imp 17866 89
= 7 17854
imp 17868 89
all 17869
imp 17870 89
+ 17859 5
= 394 17872
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
imp 17871 17877
imp 17878 89
imp 17879 119
imp 17867 17880
all 17881
= 184 414
imp 17883 89
all 17884
imp 17885 89
+ 17730 17
= 542 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 17886 17892
imp 17893 89
imp 17738 119
imp 17894 17895
all 17896
all 17897
= 549 492
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
imp 490 17903
imp 17904 89
= 549 647
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 646 17910
imp 17911 89
imp 17912 119
imp 17905 17913
all 17914
all 17915
all 17916
spec 660 17 3067
spec 17917 5 17918
spec 17898 591 17919
spec 17882 127 17920
spec 17852 601 17921
mp 17823 17922 3067
= 1851 593
imp 17924 89
all 17925
imp 17926 89
= 2688 1574
imp 17928 89
all 17929
imp 17930 89
* 1574 127
s 17932
= 7 17933
imp 17934 89
all 17935
imp 17936 89
* 1 17933
+ 17938 5
= 142 17939
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 17937 17944
imp 17945 89
+ 1799 1
= 17947 17825
imp 17948 89
all 17949
imp 17950 89
+ 17830 1798
= 142 17952
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
imp 17951 17957
imp 17958 89
imp 17946 17959
imp 17931 17960
imp 2523 17711
all 17962
spec 17963 142 3067
spec 17961 1 17964
spec 107 591 3067
mp 17927 17965 17966
mp 17619 17967 3067
mp 17811 17923 17968
mp 17599 17795 17969
intro 17970
mp 17602 17643 17971
intro 17972
mp 17642 3067 17973
intro 17974
gen 17975
mp 17621 17635 17976
intro 17977
dne 17978
intro 17979
mp 1631 3067 3067
intro 17981
intro 17982
mp 1633 3067 17983
intro 17984
dne 17985
mp 1631 17980 17986
intro 17987
mp 1581 3067 3067
intro 17989
intro 17990
mp 1633 3067 17991
intro 17992
dne 17993
mp 1581 17988 17994
intro 17995
mp 1634 3067 3067
intro 17997
intro 17998
mp 1636 3067 17999
intro 18000
dne 18001
mp 1634 17996 18002
intro 18003
mp 1636 3067 17487
intro 18005
dne 18006
mp 1478 18004 18007
intro 18008
mp 1637 18009 3067
mp 17605 3067 18010
intro 18011
gen 18012
mp 1639 3067 18013
intro 18014
dne 18015
mp 17598 3067 18016
intro 18017
gen 18018
mp 1642 3067 18019
intro 18020
dne 18021
intro 18022
gen 18023
gen 18024
mp 1688 17597 18025
intro 18026
imp 1643 89
all 18028
imp 18029 89
imp 1618 18030
all 18031
imp 1716 89
all 18033
imp 18034 89
ind 1618
spec 18033 51 3067
mp 1517 18037 3067
intro 18038
mp 18035 18036 18039
imp 4599 89
all 18041
imp 18042 89
spec 18041 58 3067
* 593 127
s 18045
+ 18046 1
= 18047 2529
imp 18048 89
all 18049
imp 18050 89
+ 2534 18045
= 17 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 18051 18057
imp 18058 89
imp 18059 89
imp 2526 18060
imp 18061 89
imp 18062 89
imp 1478 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
all 18069
imp 18070 89
imp 1677 18071
spec 1614 5 3067
spec 18072 1 18073
mp 1573 18074 3067
mp 1612 18044 18075
intro 18076
mp 18043 3067 18077
intro 18078
gen 18079
mp 1617 3067 18080
intro 18081
dne 18082
intro 18083
gen 18084
mp 18032 18040 18085
mp 1619 18027 18086
intro 18087
* 593 142
s 18089
+ 18090 1
= 18091 2529
imp 18092 89
all 18093
imp 18094 89
+ 2534 18089
= 17 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18095 18101
imp 18102 89
imp 18103 89
imp 2526 18104
imp 18105 89
imp 18106 89
imp 1478 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
* 1574 394
s 18116
+ 18117 1
= 18118 1854
imp 18119 89
all 18120
imp 18121 89
+ 1859 18116
= 17 18123
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
imp 18122 18128
imp 18129 89
imp 18130 89
imp 1850 18131
imp 18132 89
imp 18133 89
imp 1478 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
= 542 3033
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 3031 18147
imp 18148 89
imp 18149 355
imp 1847 18150
all 18151
all 18152
imp 18153 89
imp 18130 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
all 18160
imp 558 355
imp 2721 18162
all 18163
all 18164
imp 18165 89
imp 4184 18166
imp 18167 89
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
= 1524 722
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 719 18179
imp 18180 89
imp 18181 355
imp 713 18182
all 18183
all 18184
imp 18185 89
imp 709 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
all 18194
all 18195
spec 745 5 3067
spec 18196 1 18197
spec 743 313 18198
spec 18174 15896 18199
* 2519 542
s 18201
+ 18202 1
= 18203 2727
imp 18204 89
all 18205
imp 18206 89
+ 2732 18201
= 17 18208
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
imp 18207 18213
imp 18214 89
imp 18215 89
imp 2724 18216
imp 18217 89
imp 18218 89
imp 1478 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
* 1843 549
s 18228
+ 18229 1
= 18230 2929
imp 18231 89
all 18232
imp 18233 89
+ 2934 18228
= 17 18235
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
imp 18234 18240
imp 18241 89
imp 18242 89
imp 2926 18243
imp 18244 89
imp 18245 89
imp 1478 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
= 127 1471
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
imp 1469 18259
imp 18260 89
= 394 1494
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
imp 1492 18266
imp 18267 89
imp 17628 18268
imp 2721 18269
all 18270
all 18271
= 127 18208
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 18207 18277
imp 18278 89
imp 18279 89
imp 18272 18280
imp 18281 89
imp 18282 89
imp 18261 18283
imp 18284 89
imp 18285 89
all 18286
imp 18287 89
spec 18252 5 3067
spec 18286 1 3067
= 1463 17405
imp 18291 89
all 18292
imp 18293 89
+ 17410 51
= 142 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
imp 18294 18300
imp 18301 89
= 246 1574
imp 18303 89
all 18304
imp 18305 89
= 246 2519
imp 18307 89
all 18308
imp 18309 89
= 7 1934
imp 18311 89
all 18312
imp 18313 89
+ 1939 5
= 394 18315
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
imp 18314 18320
imp 18321 89
imp 18322 17402
imp 18310 18323
spec 18152 0 3067
spec 18324 51 18325
spec 250 394 3067
mp 18306 18326 18327
mp 18302 18328 3067
mp 1478 3067 18329
= 5 549
imp 18331 89
* 1486 394
s 18333
= 1485 18334
imp 18335 89
all 18336
imp 18337 89
* 1 18334
+ 18339 1483
= 542 18340
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 18338 18345
imp 18346 89
+ 1486 1
= 18348 1843
imp 18349 89
all 18350
imp 18351 89
= 15968 2717
imp 18353 89
all 18354
imp 18355 89
* 11337 542
s 18357
= 7 18358
imp 18359 89
all 18360
imp 18361 89
* 1 18358
+ 18363 5
= 549 18364
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
imp 18362 18369
imp 18370 89
* 11337 142
s 18372
= 7 18373
imp 18374 89
all 18375
imp 18376 89
* 1 18373
+ 18378 5
= 394 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 18377 18384
imp 18385 89
imp 18371 18386
imp 18356 18387
imp 729 18149
imp 2923 18389
all 18390
spec 18391 6 3067
spec 18388 58 18392
= 15968 6
imp 18394 89
all 18395
imp 18396 89
imp 4134 18397
spec 190 6 3067
spec 18398 549 18399
mp 1794 18400 3067
mp 18352 18393 18401
= 549 3083
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 3081 18407
imp 18408 89
= 17739 18358
imp 18410 89
all 18411
imp 18412 89
+ 18363 4309
= 549 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18413 18419
imp 18420 89
imp 18409 18421
imp 5609 18422
= 1485 2574
imp 18424 89
all 18425
imp 18426 89
+ 2579 1483
= 720 18428
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 18427 18433
imp 18434 89
imp 729 18435
imp 4827 18436
all 18437
spec 18438 5 3067
spec 18423 1 18439
mp 1794 18440 3067
all 18391
imp 4885 1534
all 18443
all 18444
= 695 2717
imp 18446 89
all 18447
imp 18448 89
imp 654 18409
imp 18449 18450
imp 18445 18451
imp 2480 729
imp 3828 18453
all 18454
all 18455
imp 18149 729
imp 2923 18457
imp 18456 18458
all 18459
imp 2281 1533
imp 541 18461
all 18462
all 18463
imp 558 1533
imp 1541 18465
imp 18464 18466
all 18467
all 18468
= 2265 551
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
imp 548 18474
imp 18475 89
imp 2429 18476
imp 541 18477
all 18478
all 18479
= 720 673
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 671 18485
imp 18486 89
imp 18487 2480
imp 1541 18488
imp 18480 18489
all 18490
all 18491
all 18492
imp 2875 558
imp 541 18494
all 18495
all 18496
imp 1548 2281
imp 1541 18498
imp 18497 18499
all 18500
all 18501
all 18502
all 18503
= 3769 1526
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
imp 1523 18509
imp 18510 89
imp 18511 558
imp 541 18512
all 18513
all 18514
imp 1548 6404
imp 1541 18516
imp 18515 18517
all 18518
all 18519
all 18520
all 18521
all 18522
spec 1557 394 3067
spec 18523 142 18524
spec 18504 127 18525
spec 18493 17 18526
spec 18469 2519 18527
spec 18460 5 18528
spec 18452 1 18529
mp 18442 18530 3067
mp 1847 18531 3067
mp 355 18532 3067
mp 18149 18441 18533
mp 18347 18402 18534
intro 18535
spec 10317 549 10318
spec 10324 549 10325
mp 1847 18538 3067
mp 4759 18537 18539
mp 18332 18540 3067
mp 1794 18536 18541
mp 1501 3067 18542
intro 18543
+ 4126 1
s 6
* 18546 142
s 18547
= 18545 18548
imp 18549 89
all 18550
imp 18551 89
* 1 18548
+ 18553 4125
= 394 18554
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
imp 18552 18559
imp 18560 89
subst 863 5 549 3067 3344
+ 16271 1
* 4889 142
s 18564
= 18563 18565
imp 18566 89
all 18567
imp 18568 89
* 1 18565
+ 18570 16270
= 394 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 18569 18576
imp 18577 89
* 1843 127
s 18579
= 7 18580
imp 18581 89
all 18582
imp 18583 89
* 1 18580
+ 18585 5
= 142 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18584 18591
imp 18592 89
= 2890 18580
imp 18594 89
all 18595
imp 18596 89
+ 18585 549
= 142 18598
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 18597 18603
imp 18604 89
* 2717 142
s 18606
= 4853 18607
imp 18608 89
all 18609
imp 18610 89
* 1 18607
+ 18612 720
= 394 18613
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 18611 18618
imp 18619 89
= 7 18607
imp 18621 89
all 18622
imp 18623 89
+ 18612 5
= 394 18625
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 18624 18630
imp 18631 89
= 549 1
imp 18632 18633
imp 18620 18634
* 2919 394
s 18636
= 184 18637
imp 18638 89
all 18639
imp 18640 89
* 1 18637
+ 18642 17
= 542 18643
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
imp 18641 18648
imp 18649 89
= 7 18637
imp 18651 89
all 18652
imp 18653 89
+ 18642 5
= 542 18655
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 18654 18660
imp 18661 89
imp 18662 119
imp 18650 18663
all 18664
= 549 3121
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
imp 3120 18670
imp 18671 89
imp 18409 119
imp 18672 18673
all 18674
all 18675
= 720 492
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
imp 490 18681
imp 18682 89
= 720 647
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 646 18688
imp 18689 89
imp 18690 119
imp 18683 18691
all 18692
all 18693
all 18694
spec 660 127 3067
spec 18695 17 18696
spec 18676 549 18697
spec 18665 542 18698
spec 18635 1 18699
* 1843 394
s 18701
= 2890 18702
imp 18703 89
all 18704
imp 18705 89
* 1 18702
+ 18707 549
= 542 18708
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
imp 18706 18713
imp 18714 89
= 4853 1843
imp 18716 89
all 18717
imp 18718 89
= 3832 2717
imp 18720 89
all 18721
imp 18722 89
* 2717 542
s 18724
= 7 18725
imp 18726 89
all 18727
imp 18728 89
* 1 18725
+ 18730 5
= 549 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 18729 18736
imp 18737 89
imp 18738 18632
imp 18723 18739
spec 18391 549 3067
spec 18740 542 18741
spec 107 2519 3067
mp 18719 18742 18743
mp 18715 18744 3067
mp 18605 18700 18745
= 184 455
imp 18747 89
all 18748
imp 18749 89
* 1 455
+ 18751 17
= 394 18752
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 18750 18757
imp 18758 89
subst 18759 5 549 3067 3067
mp 18593 18746 18760
subst 18578 542 1 18761 3067
subst 18561 549 5 18562 18762
mp 1501 3067 18763
intro 18764
mp 18332 18544 18765
intro 18766
dne 18767
intro 18768
intro 18769
gen 18770
gen 18771
mp 1850 3067 18772
mp 18130 18773 3067
intro 18774
mp 18133 18330 18775
intro 18776
mp 18136 18290 18777
intro 18778
mp 18288 18289 18779
intro 18780
intro 18781
mp 18153 3067 3067
intro 18783
intro 18784
mp 18155 3067 18785
intro 18786
dne 18787
mp 18153 18782 18788
intro 18789
mp 18130 3067 3067
intro 18791
intro 18792
mp 18155 3067 18793
intro 18794
dne 18795
mp 18130 18790 18796
intro 18797
mp 18156 18798 3067
mp 18254 3067 18799
intro 18800
gen 18801
mp 18158 3067 18802
intro 18803
dne 18804
mp 18227 3067 18805
intro 18806
gen 18807
mp 18161 18200 18808
intro 18809
dne 18810
intro 18811
mp 709 3067 3067
intro 18813
intro 18814
mp 1563 3067 18815
intro 18816
dne 18817
mp 709 18812 18818
intro 18819
mp 1561 3067 3067
intro 18821
intro 18822
mp 1563 3067 18823
intro 18824
dne 18825
mp 1561 18820 18826
intro 18827
mp 1564 3067 3067
intro 18829
intro 18830
mp 1566 3067 18831
intro 18832
dne 18833
mp 1564 18828 18834
intro 18835
mp 1566 3067 17487
intro 18837
dne 18838
mp 1478 18836 18839
intro 18840
mp 1567 18841 3067
mp 18142 3067 18842
intro 18843
gen 18844
mp 1569 3067 18845
intro 18846
dne 18847
mp 18115 3067 18848
intro 18849
gen 18850
mp 1572 3067 18851
intro 18852
dne 18853
intro 18854
gen 18855
gen 18856
mp 1615 18088 18857
intro 18858
* 591 542
s 18860
= 184 18861
imp 18862 89
all 18863
imp 18864 89
* 1 18861
+ 18866 17
= 549 18867
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
imp 18865 18872
imp 18873 89
= 7 18861
imp 18875 89
all 18876
imp 18877 89
+ 18866 5
= 549 18879
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
imp 18878 18884
imp 18885 89
imp 18886 119
imp 18874 18887
* 593 549
s 18889
= 184 18890
imp 18891 89
all 18892
imp 18893 89
* 1 18890
+ 18895 17
= 720 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
imp 18894 18901
imp 18902 89
= 7 18890
imp 18904 89
all 18905
imp 18906 89
+ 18895 5
= 720 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 18907 18913
imp 18914 89
imp 18915 119
imp 18903 18916
all 18917
spec 6727 17 6748
spec 18918 1 18919
spec 18888 5 18920
imp 6846 18886
imp 8818 18922
imp 713 18453
all 18924
spec 18925 17 3067
spec 18923 1 18926
mp 3010 18927 3067
mp 6793 18928 3067
mp 17738 18921 18929
mp 17894 18930 3067
subst 6846 1 5 18931 3067
mp 1988 3067 18932
intro 18933
gen 18934
mp 6795 6812 18935
intro 18936
dne 18937
intro 18938
intro 18939
intro 18940
gen 18941
gen 18942
gen 18943
gen 18944
gen 18945
gen 18946
gen 18947
mp 1558 18859 18948
intro 18949
= 51 1471
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
imp 1469 18955
imp 18956 89
= 51 348
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
imp 337 18962
imp 18963 89
= 51 1494
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
imp 1492 18969
imp 18970 89
imp 18964 18971
imp 1482 18972
all 18973
all 18974
imp 18957 89
imp 18975 18976
imp 18977 89
imp 18978 89
imp 18957 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
spec 1515 51 3067
* 51 51
s 18986
= 1463 18987
imp 18988 89
all 18989
imp 18990 89
* 1 18987
+ 18992 51
= 51 18993
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
imp 18991 18998
imp 18999 89
* 183 51
s 19001
= 7 19002
imp 19003 89
all 19004
imp 19005 89
* 1 19002
+ 19007 5
= 51 19008
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
imp 19006 19013
imp 19014 89
* 1486 51
s 19016
= 1485 19017
imp 19018 89
all 19019
imp 19020 89
* 1 19017
+ 19022 1483
= 51 19023
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
imp 19021 19028
imp 19029 89
imp 19015 19030
imp 1482 19031
all 19032
all 19033
imp 19000 89
imp 19034 19035
imp 19036 89
imp 19037 89
imp 19000 19038
imp 19039 89
spec 18982 51 3067
+ 1462 0
= 19042 18987
spec 18989 0 3067
= 19042 1
+ 51 51
= 1 18987
= 18987 1
= 1 19046
= 19046 1
+ 51 0
s 19051
= 19052 208
add0 51
law 19054
refl 19052
law 19056
subst 19053 19051 51 19055 19057
addS 51 0
law 19059
subst 19050 19052 1462 19058 19060
refl 19046
law 19062
subst 19049 19046 1462 19061 19063
= 18987 208
spec 56 51 3067
refl 18987
law 19067
subst 19065 18986 51 19066 19068
subst 19048 1462 19046 19064 19069
subst 19047 18987 19046 19070 19068
+ 19046 0
add0 19046
law 19073
= 19042 8973
refl 19042
law 19076
subst 19075 1462 19046 19064 19077
subst 19045 19072 19046 19074 19078
subst 19045 19046 18987 19071 19079
mp 19043 19044 19080
intro 19081
mp 18991 3067 19082
* 0 18987
+ 19084 51
= 51 19085
spec 18995 0 3067
= 1 19085
= 19085 1
+ 0 51
spec 3 51 3067
= 19085 4479
= 19084 1
* 0 19046
spec 49 19046 3067
= 19084 48
refl 19084
law 19097
subst 19096 18987 19046 19070 19098
subst 19093 19094 0 19095 19099
refl 19085
law 19101
subst 19092 19084 0 19100 19102
subst 19089 19090 51 19091 19103
subst 19088 19085 51 19104 19102
mp 19086 19087 19105
intro 19106
mp 18997 19083 19107
intro 19108
mp 19000 3067 19109
mp 19034 3067 6773
mp 19000 19111 19109
intro 19112
mp 19037 19110 19113
intro 19114
mp 19040 19041 19115
intro 19116
mp 18984 18985 19117
intro 19118
mp 1517 18950 19119
intro 19120
imp 1842 144
= 143 394
imp 19123 89
all 19124
imp 19125 89
imp 19126 206
imp 19127 89
imp 19122 19128
imp 19129 89
imp 19130 89
all 19131
imp 2413 390
imp 4225 206
imp 19134 89
imp 19133 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
spec 1441 17 3067
spec 19140 127 19141
= 70 17
imp 19143 89
all 19144
imp 19145 89
imp 446 1391
spec 19147 5 3067
spec 92 5 3067
mp 19146 19148 19149
imp 766 2059
imp 13359 19151
all 19152
spec 1298 5 3067
spec 19153 1 19154
spec 1296 17 19155
= 70 13286
imp 19157 89
all 19158
imp 19159 89
imp 19160 766
imp 766 19160
imp 19162 89
imp 19161 19163
all 19147
imp 398 1248
imp 298 19166
all 19167
imp 1344 298
imp 298 1344
imp 19170 89
imp 19169 19171
imp 19172 89
imp 19168 19173
spec 1389 1 3067
spec 1388 17 19175
spec 19174 5 19176
mp 19165 19177 3067
mp 19161 3067 3067
intro 19179
intro 19180
mp 19164 19178 19181
intro 19182
dne 19183
imp 1842 89
= 1 13286
= 3623 0
mp 19127 3067 3067
intro 19188
intro 19189
mp 19129 3067 19190
intro 19191
dne 19192
imp 12120 89
imp 19194 2285
spec 221 142 3067
spec 19195 127 19196
mp 19185 19197 3067
mp 19126 19193 19198
subst 4539 1 0 19199 4541
spec 49 17 3067
subst 19187 0 1 19200 19201
refl 7155
law 19203
subst 19186 7155 0 19202 19204
spec 102 5 3067
subst 889 0 7155 19205 19206
mp 19160 3067 19207
intro 19208
+ 1123 51
+ 19210 13286
= 70 19211
imp 19212 89
all 19213
imp 19214 89
= 70 19210
imp 19216 89
all 19217
imp 19218 89
+ 13291 51
= 268 19220
imp 19221 89
all 19222
imp 19223 89
+ 19220 5
= 268 19225
imp 19226 89
all 19227
imp 19228 89
imp 19229 889
imp 19224 19230
= 751 18
imp 19232 89
all 19233
imp 19234 89
imp 19235 2059
imp 13359 19236
all 19237
spec 893 5 3067
spec 19238 1450 19239
spec 19231 7155 19240
mp 19219 19241 3067
+ 1450 7155
+ 747 51
= 19244 1
* 143 17
+ 19246 51
* 505 127
+ 19248 51
= 19249 1
+ 7155 1189
+ 51 19251
= 1 19211
= 19211 1
+ 51 1189
+ 19255 7155
+ 51 13283
+ 19257 13286
= 19258 1
+ 1189 7155
+ 51 19260
+ 13283 13286
+ 51 19262
= 19263 246
+ 13283 1
+ 1 13283
= 19265 19266
spec 15 1189 3067
spec 19267 7155 19268
refl 19261
law 19270
subst 19264 19260 19251 19269 19271
+ 19257 1
+ 51 19265
= 19273 19274
spec 8688 1189 8689
spec 19275 7155 19276
subst 19259 19261 19252 19272 19277
= 19211 15838
= 19210 1
+ 1189 51
spec 19267 51 19268
= 19210 4479
spec 7105 17 7106
refl 1450
law 19285
subst 19283 161 1189 19284 19286
subst 19280 19281 19255 19282 19287
refl 19243
law 19289
subst 19279 1450 19255 19288 19290
subst 19254 19256 19252 19278 19291
subst 19253 19243 19252 19292 19290
+ 19251 51
+ 13286 13283
+ 19295 51
= 19296 1
+ 7155 19255
spec 15784 1189 15791
+ 7155 19281
+ 13283 51
+ 13286 19301
= 19302 15782
refl 19300
law 19304
subst 19303 19281 19255 19282 19305
+ 19295 1
+ 13286 19265
= 19307 19308
spec 15805 1189 15806
spec 19309 51 19310
subst 19297 19300 19298 19306 19311
subst 19297 19298 19252 19299 19312
= 19249 4479
= 19248 1
* 3545 17
* 5742 127
= 19317 1
+ 7155 161
+ 13286 1123
= 19320 15782
refl 19319
law 19322
subst 19321 161 1189 19284 19323
* 5742 1
+ 59 914
= 19325 19326
spec 80 1 3067
spec 79 142 19328
spec 19327 17 19329
subst 19318 19319 19251 19324 19330
= 19248 3623
spec 7185 1 7186
refl 19246
law 19334
subst 19332 143 3545 19333 19335
subst 19315 19316 19251 19331 19336
refl 19247
law 19338
subst 19314 19246 19251 19337 19339
subst 19250 19294 19252 19313 19340
subst 19250 19252 19243 19293 19341
+ 3623 51
= 19343 19249
mp 19122 3067 3067
intro 19345
intro 19346
mp 19129 3067 19347
intro 19348
dne 19349
mp 1842 19350 3067
subst 16560 143 127 19351 16562
subst 14188 127 143 19352 14190
subst 19344 143 127 19353 19339
subst 19245 19247 19243 19342 19354
subst 889 1424 19243 19355 3067
mp 19215 19242 19356
mp 19160 3067 19357
intro 19358
mp 19185 19209 19359
intro 19360
dne 19361
mp 19160 19184 19362
mp 766 19156 19363
imp 2673 1839
= 1838 542
imp 19366 89
all 19367
imp 19368 89
imp 19369 206
imp 19370 89
imp 19365 19371
imp 19372 89
imp 19373 527
spec 19374 1 3067
mp 19130 19375 3067
mp 446 19364 19376
mp 788 19150 19377
mp 17375 3067 19378
intro 19379
gen 19380
mp 19132 19142 19381
intro 19382
dne 19383
intro 19384
= 59 19210
imp 19386 89
all 19387
imp 19388 89
imp 19389 1375
all 19390
= 59 19220
imp 19392 89
all 19393
imp 19394 89
imp 19395 1251
all 19396
imp 19397 1358
imp 19219 19398
+ 163 51
spec 1408 1 3067
spec 1407 19400 19401
spec 19399 5 19402
mp 1454 19403 3067
+ 1219 51
= 59 19405
imp 19406 89
all 19407
imp 19408 89
imp 19409 1251
all 19410
spec 1431 127 3067
spec 19411 5 19412
mp 19391 19404 19413
mp 1377 19385 19414
intro 19415
intro 19416
gen 19417
intro 19418
gen 19419
gen 19420
gen 19421
mp 1461 19121 19422
intro 19423
imp 302 294
spec 221 5 3067
spec 19425 1 19426
mp 215 19427 3067
imp 1144 402
imp 147 206
imp 19430 89
imp 19429 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
spec 19434 1 3067
mp 1433 3067 15349
mp 132 3067 3067
intro 19439
dne 19440
intro 19441
mp 1434 19438 19442
intro 19443
mp 1437 19437 19444
intro 19445
mp 19436 3067 19446
intro 19447
gen 19448
mp 218 19428 19449
intro 19450
dne 19451
mp 1440 3067 19452
intro 19453
= 8973 5
imp 219 19455
imp 123 2149
imp 19457 89
imp 19456 19458
imp 19459 89
spec 1438 0 3067
= 4454 1
spec 229 1 3067
spec 228 5 19463
mp 219 19464 3067
mp 123 19465 3067
subst 19462 1 5 19466 8977
intro 19467
mp 19456 3067 19468
intro 4523
mp 19457 19469 19470
intro 19471
mp 19460 19461 19472
intro 19473
mp 1440 3067 19474
intro 19475
mp 215 19454 19476
intro 19477
dne 19478
gen 19479
gen 19480
mp 1442 19424 19481
intro 19482
spec 1249 1 3067
= 70 747
imp 19485 89
all 19486
imp 19487 89
= 70 14262
imp 19489 89
all 19490
imp 19491 89
imp 19492 766
imp 19488 19493
spec 893 1 3067
spec 892 69 19495
spec 19494 51 19496
= 1 378
spec 17002 5 17003
refl 69
law 19500
subst 19498 69 4361 19499 19501
= 70 163
imp 19503 89
all 19504
imp 19505 89
imp 788 19506
spec 279 1 3067
spec 278 5 19508
spec 19507 17 19509
mp 298 19510 3067
subst 766 4361 69 19502 19511
mp 1381 19497 19512
mp 1428 19513 3067
mp 1247 19484 19514
intro 19515
intro 19516
gen 19517
gen 19518
gen 19519
mp 1432 19483 19520
intro 19521
imp 527 1375
spec 19523 1 3067
imp 1416 446
imp 446 1416
imp 19526 89
imp 19525 19527
imp 1326 1248
imp 298 19529
all 19530
= 59 12843
imp 19532 89
all 19533
imp 19534 89
imp 19535 527
imp 527 19535
imp 19537 89
imp 19536 19538
imp 19539 89
imp 19531 19540
imp 7528 1248
imp 298 19542
all 19543
= 59 1219
imp 19545 89
all 19546
imp 19547 89
imp 19548 298
imp 298 19548
imp 19550 89
imp 19549 19551
imp 19552 89
imp 19544 19553
all 19554
spec 1401 127 3067
spec 19555 17 19556
spec 19541 1 19557
imp 446 19166
all 19559
imp 1404 1358
imp 788 19561
spec 1407 5 19401
spec 19562 127 19563
mp 298 19564 3067
imp 398 1375
all 19566
imp 1326 1251
all 19568
imp 19569 19531
spec 1411 127 3067
spec 19570 5 19571
mp 19567 19572 3067
mp 19560 19565 19573
mp 19168 19558 19574
mp 19525 3067 3067
intro 19576
intro 19577
mp 19528 19575 19578
intro 19579
dne 19580
mp 1416 19581 3067
mp 446 19524 19582
mp 298 19583 3067
intro 19584
intro 19585
gen 19586
intro 19587
intro 19588
gen 19589
gen 19590
gen 19591
mp 1423 19522 19592
intro 19593
mp 446 19524 3067
mp 298 19595 3067
intro 19596
intro 19597
gen 19598
intro 19599
gen 19600
gen 19601
mp 1412 19594 19602
intro 19603
imp 12981 2088
spec 1298 1 3067
spec 1297 127 19606
spec 19605 17 19607
mp 527 19608 3067
mp 969 19609 3067
mp 446 19524 19610
mp 298 19611 3067
intro 19612
intro 19613
gen 19614
intro 19615
intro 19616
gen 19617
gen 19618
gen 19619
mp 1409 19604 19620
intro 19621
imp 1348 298
imp 298 1348
imp 19624 89
imp 19623 19625
= 59 4376
imp 19627 89
all 19628
imp 19629 89
imp 19630 446
imp 446 19630
imp 19632 89
imp 19631 19633
imp 19634 89
imp 19168 19635
= 59 161
imp 19637 89
all 19638
imp 19639 89
imp 19640 527
imp 527 19640
imp 19642 89
imp 19641 19643
imp 19644 89
imp 1377 19645
all 19646
spec 1389 5 3067
spec 19647 17 19648
spec 19636 1 19649
mp 1393 19650 3067
mp 19623 3067 3067
intro 19652
intro 19653
mp 19626 19651 19654
intro 19655
dne 19656
subst 766 69 4361 19499 3067
mp 1348 19657 19658
intro 19659
mp 1394 3067 19660
intro 19512
mp 1395 19661 19662
intro 19663
intro 19664
gen 19665
gen 19666
gen 19667
mp 1402 19622 19668
intro 19669
* 17 51
spec 53 17 3067
imp 298 12954
all 19673
imp 19674 89
imp 1362 19675
imp 19676 89
imp 19677 89
imp 97 19678
imp 19679 89
imp 527 1247
imp 446 19681
all 19682
imp 19683 89
imp 12953 19684
imp 19685 89
imp 19686 89
imp 1362 19687
imp 19688 89
= 59 8944
imp 19690 89
all 19691
imp 19692 89
imp 1416 19693
imp 19640 19694
imp 19689 19695
imp 398 1247
imp 527 19697
all 19698
imp 19699 89
imp 7447 19700
imp 19701 89
imp 19702 89
imp 12953 19703
imp 19704 89
= 59 19671
imp 19706 89
all 19707
imp 19708 89
imp 1344 19709
imp 1348 19710
imp 19705 19711
all 19712
imp 1326 527
imp 398 19714
all 19715
imp 19716 89
imp 1318 19717
imp 19718 89
imp 19719 89
imp 1322 19720
imp 19721 89
imp 1340 1348
imp 1344 19723
imp 19722 19724
all 19725
all 19726
spec 1355 1 3067
spec 1354 5 19728
spec 19727 51 19729
spec 19713 17 19730
spec 19696 1 19731
spec 1373 1 3067
spec 1372 5 19733
mp 1377 19734 3067
mp 19680 19732 19735
= 7155 70
spec 12792 17 3067
= 1 163
refl 70
law 19740
subst 19739 70 7155 17004 19741
mp 19737 19738 19742
intro 19743
mp 12794 19736 19744
mp 1381 19745 3067
subst 766 19671 17 19672 19746
intro 19747
mp 1382 3067 19748
= 70 749
imp 19750 89
all 19751
imp 19752 89
imp 784 19753
spec 278 17 19508
spec 19754 5 19755
mp 446 19756 3067
intro 19757
mp 1383 19749 19758
intro 19759
intro 19760
gen 19761
gen 19762
gen 19763
mp 1390 19670 19764
intro 19765
spec 97 5 3067
mp 1362 3067 19767
mp 97 3067 8363
mp 1248 7618 19596
intro 19770
intro 19771
gen 19772
mp 1365 19769 19773
intro 19774
mp 1368 19768 19775
intro 19776
intro 19777
gen 19778
gen 19779
mp 1374 19766 19780
intro 19781
= 59 3361
imp 19783 89
all 19784
imp 19785 89
= 59 13283
imp 19787 89
all 19788
imp 19789 89
= 59 3374
imp 19791 89
all 19792
imp 19793 89
* 142 542
= 59 19795
imp 19796 89
all 19797
imp 19798 89
imp 19799 298
imp 19794 19800
all 19801
imp 19802 89
imp 19790 19803
imp 19804 89
imp 19805 89
imp 19786 19806
imp 19807 89
imp 19808 89
all 19809
= 59 3390
imp 19811 89
all 19812
imp 19813 89
imp 19814 1089
all 19815
imp 19816 89
imp 298 19817
imp 19818 89
imp 19819 89
imp 19794 19820
imp 19821 89
imp 19822 89
all 19823
imp 19824 89
spec 1293 3625 3067
spec 19825 13286 19826
= 70 4376
imp 19828 89
all 19829
imp 19830 89
= 268 13283
imp 19832 89
all 19833
imp 19834 89
= 268 3361
imp 19836 89
all 19837
imp 19838 89
mp 19805 3067 3067
intro 19840
intro 19841
mp 19807 3067 19842
intro 19843
dne 19844
mp 19802 3067 3067
intro 19846
intro 19847
mp 19804 19845 19848
intro 19849
dne 19850
spec 19801 17 19851
= 1336 1336
spec 19837 394 3067
refl 1336
law 19855
mp 19853 19854 19856
intro 19857
mp 19839 19852 19858
= 1189 1189
spec 19833 142 3067
refl 1189
law 19862
mp 19860 19861 19863
intro 19864
mp 19835 19859 19865
= 268 6986
imp 19867 89
all 19868
imp 19869 89
= 70 6986
imp 19871 89
all 19872
imp 19873 89
imp 889 2059
imp 969 19875
spec 13959 5 13960
spec 19876 4376 19877
= 268 19795
imp 19879 89
all 19880
imp 19881 89
= 268 3374
imp 19883 89
all 19884
imp 19885 89
= 59 13610
imp 19887 89
all 19888
imp 19889 89
imp 19890 446
imp 19814 19891
= 70 19795
imp 19893 89
all 19894
imp 19895 89
all 19892
imp 19897 89
imp 19896 19898
= 70 3374
imp 19900 89
all 19901
imp 19902 89
imp 19899 89
imp 19904 89
imp 19903 19905
mp 19904 3067 3067
intro 19907
intro 19908
mp 19906 3067 19909
intro 19910
dne 19911
mp 19897 3067 3067
intro 19913
intro 19914
mp 19899 19912 19915
intro 19916
dne 19917
spec 19892 17 19918
mp 19886 19919 3067
mp 19882 19920 3067
mp 272 19878 19921
= 59 6999
imp 19923 89
all 19924
imp 19925 89
= 7112 912
imp 19927 89
all 19928
imp 19929 89
imp 766 19930
= 13151 1148
imp 19932 89
all 19933
imp 19934 89
imp 766 19935
all 19936
spec 1307 127 3067
spec 19937 1 19938
spec 19931 142 19939
mp 13456 3067 3067
intro 19941
intro 19942
mp 13458 3067 19943
intro 19944
dne 19945
mp 13453 3067 3067
intro 19947
intro 19948
mp 13455 19946 19949
intro 19950
dne 19951
spec 13452 1 19952
= 3643 3374
imp 19954 89
all 19955
imp 19956 89
imp 19930 766
imp 13579 19958
imp 13207 89
imp 19935 766
imp 19960 19961
all 19962
spec 1313 127 3067
spec 19963 1 19964
spec 19959 542 19965
mp 14006 19966 3067
subst 14160 268 5 3067 14162
mp 19903 3067 3067
intro 19969
intro 19970
mp 19906 3067 19971
intro 19972
dne 19973
subst 19814 5 268 19968 19974
mp 19957 19967 19975
mp 7528 19953 19976
= 3643 19795
imp 19978 89
all 19979
imp 19980 89
spec 19959 394 19965
mp 14006 19982 3067
mp 19896 3067 3067
intro 19984
intro 19985
mp 19899 19912 19986
intro 19987
dne 19988
subst 19890 5 268 19968 19989
mp 19981 19983 19990
mp 1326 19977 19991
mp 398 19940 19992
subst 19926 268 5 3067 19993
mp 19874 19922 19994
mp 19870 3067 19995
intro 19996
gen 19997
mp 888 19866 19998
intro 19999
dne 20000
mp 19831 3067 20001
intro 20002
gen 20003
mp 19810 19827 20004
intro 20005
dne 20006
mp 1348 3067 20007
intro 20008
= 1 1191
subst 19187 0 5 4548 19201
refl 4361
law 20012
subst 20010 4361 0 20011 20013
spec 102 1 3067
subst 766 0 4361 20014 20015
mp 1348 3067 20016
intro 20017
mp 4499 20009 20018
intro 20019
dne 20020
intro 20021
intro 20022
intro 20023
gen 20024
gen 20025
gen 20026
gen 20027
gen 20028
mp 1356 19782 20029
intro 20030
spec 270 1 3067
= 142 208
imp 20033 89
all 20034
spec 213 127 3067
mp 14006 20036 3067
* 163 208
= 20038 235
* 161 208
= 20040 13139
= 161 127
imp 20041 20042
* 1123 208
= 20044 236
= 1123 5
imp 20045 20046
all 20047
spec 244 163 3067
spec 20048 17 20049
spec 20043 1 20050
= 12184 268
* 12843 17
= 20053 1
subst 20054 161 1189 19284 3067
= 1 20053
* 4376 5
* 6986 17
= 20058 1
* 127 3625
* 142 1336
= 20061 1
* 142 70
= 12184 20063
spec 3649 5 3650
spec 20064 142 20065
subst 13388 13379 20060 20066 13384
subst 20062 13379 13389 13395 20067
subst 20062 13389 13387 13394 20068
* 127 749
* 142 1146
= 20071 751
refl 20070
law 20073
subst 20072 749 3625 7107 20074
* 6986 1
* 142 914
= 20076 20077
spec 3649 142 3650
spec 20078 5 20079
subst 20059 20070 20060 20075 20080
subst 20059 20060 13387 20069 20081
= 20053 7155
refl 12819
law 20084
subst 20083 747 4376 13404 20085
subst 20054 20057 13387 20082 20086
subst 20056 12819 13387 20087 20085
subst 13381 13387 12819 20088 13396
subst 13381 12819 1189 20055 20089
subst 20052 142 208 3067 20090
mp 20039 20051 20091
mp 14005 3067 20092
intro 20093
gen 20094
mp 20035 20037 20095
intro 20096
dne 20097
mp 763 20032 20098
intro 20099
mp 272 3067 20100
intro 20101
gen 20102
mp 1303 3067 20103
intro 20104
dne 20105
intro 20106
intro 20107
gen 20108
gen 20109
gen 20110
mp 1314 20031 20111
intro 20112
= 12821 161
imp 20114 89
all 20115
imp 20116 89
spec 20115 1 3067
= 12819 1
* 127 70
* 142 163
= 20121 751
refl 20120
law 20123
subst 20122 70 5 3067 20124
* 1 1191
= 1 20121
= 20121 1
* 127 7155
* 142 13286
= 20130 1
* 1 378
= 13401 59
refl 20132
law 20134
subst 20133 378 1191 13160 20135
* 3623 17
spec 3628 17 3630
* 268 17
= 13411 3623
refl 20139
law 20141
subst 20140 268 3623 3638 20142
= 1 13411
spec 3645 17 3651
subst 20144 20139 20129 20145 20142
subst 20131 20139 20137 20143 20146
subst 20131 20137 20132 20138 20147
subst 20131 20132 20126 20136 20148
subst 20122 70 7155 17004 20124
subst 20128 20129 20126 20149 20150
subst 20127 20120 20126 20151 20124
* 1191 1
= 20057 1
* 17 3623
= 20060 1
* 7155 127
* 13286 1
* 5 268
= 20158 20159
spec 85 17 3629
spec 20160 127 20161
* 70 127
= 13379 3635
refl 20163
law 20165
subst 20164 70 7155 17004 20166
= 1 13379
spec 13633 1 13634
spec 7096 127 20169
subst 20168 20163 20155 20170 20166
subst 20156 20163 20157 20167 20171
subst 20156 20157 20126 20162 20172
* 17 268
= 20070 268
refl 20174
law 20176
subst 20175 268 3623 3638 20177
* 4376 1
* 127 751
= 20179 20180
spec 13633 127 13634
spec 20181 1 20182
subst 20154 20174 20155 20178 20183
subst 20154 20155 20126 20173 20184
= 12819 64
refl 1300
law 20187
subst 20186 378 1191 13160 20188
subst 20119 20153 20126 20185 20189
subst 20119 20126 20120 20152 20190
subst 20119 20120 163 20125 20191
mp 1301 20118 20192
intro 20193
mp 20117 3067 20194
intro 20195
gen 20196
mp 765 3067 20197
intro 20198
dne 20199
intro 20200
gen 20201
gen 20202
gen 20203
mp 1308 20113 20204
intro 20205
= 3644 17
spec 12859 59 3067
* 394 69
= 20209 1
* 1146 5
= 20211 1
= 20211 64
refl 3643
law 20214
subst 20213 749 127 3067 20215
subst 20212 268 17 3067 20216
= 1 20211
spec 7114 1 7120
subst 20218 3643 3644 20219 20215
subst 20210 3643 17 20217 20220
mp 20207 20208 20221
intro 20222
mp 12861 3067 20223
intro 20224
gen 20225
mp 271 3067 20226
intro 20227
dne 20228
mp 13359 3067 20229
intro 20230
gen 20231
mp 271 3067 20232
intro 20233
dne 20234
intro 20235
intro 20236
gen 20237
gen 20238
gen 20239
mp 1299 20206 20240
intro 20241
= 25 17
imp 20243 89
all 20244
imp 20245 89
imp 398 1089
all 20247
imp 20248 89
imp 298 20249
imp 20250 89
imp 20251 89
imp 527 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 4300 20257
= 25 142
imp 20259 89
all 20260
imp 20261 89
imp 20262 1288
all 20263
spec 1291 5 3067
spec 20264 5 20265
spec 20258 1 20266
spec 107 5 3067
mp 20246 20267 20268
gen 20269
gen 20270
mp 1294 20242 20271
intro 20272
imp 16037 1288
all 20274
all 20275
imp 1291 20276
all 20277
= 25 0
imp 20279 89
all 20280
imp 20281 89
imp 20282 1288
all 20283
all 20284
ind 1291
imp 446 818
all 20287
imp 20288 89
imp 92 20289
imp 20290 89
imp 20291 89
imp 298 20292
imp 20293 89
spec 1286 1 3067
imp 446 446
imp 298 20296
all 20297
imp 20298 89
imp 19146 20299
imp 20300 89
imp 20301 89
imp 766 20302
imp 20303 89
spec 816 5 3067
mp 20282 20305 3067
subst 863 5 0 20306 3344
spec 826 1 3067
subst 20304 0 5 20307 20308
mp 20294 20295 20309
intro 20310
intro 20311
gen 20312
gen 20313
mp 20285 20286 20314
imp 842 4539
= 845 17
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
imp 453 20321
imp 20322 89
imp 523 20323
imp 20324 89
imp 20316 20325
imp 20326 89
imp 20327 89
all 20328
spec 880 1 3067
spec 879 5 20330
imp 806 89
all 20332
imp 20333 89
imp 995 89
all 20335
imp 2413 1288
imp 6147 1288
all 20338
spec 20339 1 3067
spec 20337 17 20340
= 128 591
imp 20342 89
all 20343
imp 20344 89
spec 5823 313 5825
mp 20324 3067 3067
intro 20347
intro 20348
mp 20326 3067 20349
intro 20350
dne 20351
mp 523 20352 14241
mp 453 3067 3067
intro 20354
intro 20355
mp 20322 20353 20356
intro 20357
dne 20358
mp 453 20346 20359
mp 20345 20360 3067
mp 4114 12641 20361
mp 393 20341 20362
imp 1326 979
all 20364
imp 20365 89
imp 527 20366
imp 20367 89
imp 20368 89
imp 398 20369
imp 20370 89
imp 20371 89
all 20372
imp 20373 89
spec 20372 1 3067
imp 13184 2489
+ 914 127
= 20377 142
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 1037 20382
imp 20383 89
imp 13189 20384
imp 20385 89
imp 20376 20386
imp 20387 89
imp 1326 298
imp 527 20389
all 20390
imp 20391 89
imp 398 20392
imp 20393 89
imp 20394 89
imp 446 20395
imp 20396 89
imp 20397 20371
imp 20388 20398
= 5 142
imp 13207 20400
+ 2071 17
= 20402 394
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
imp 713 20407
imp 20408 89
imp 13212 20409
imp 20410 89
imp 20401 20411
imp 20412 89
imp 7528 298
imp 446 20414
all 20415
imp 20416 89
imp 1326 20417
imp 20418 89
imp 20419 89
imp 298 20420
imp 20421 89
imp 7528 20389
all 20423
imp 20424 89
imp 398 20425
imp 20426 89
imp 20427 89
imp 1326 20428
imp 20429 89
imp 20422 20430
imp 20413 20431
all 20432
imp 13778 1262
+ 3610 17
= 20435 127
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
imp 1647 20440
imp 20441 89
imp 13783 20442
imp 20443 89
imp 20434 20444
imp 20445 89
imp 7580 298
imp 446 20447
all 20448
imp 20449 89
imp 7528 20450
imp 20451 89
imp 20452 89
imp 298 20453
imp 20454 89
imp 7580 798
all 20456
imp 20457 89
imp 446 20458
imp 20459 89
imp 20460 89
imp 7528 20461
imp 20462 89
imp 20455 20463
imp 20446 20464
all 20465
all 20466
spec 1284 127 3067
spec 20467 17 20468
spec 20433 5 20469
spec 20399 1 20470
mp 1279 20471 3067
mp 995 20472 3067
mp 806 20375 20473
intro 20474
mp 20374 3067 20475
intro 20476
gen 20477
mp 20336 20363 20478
intro 20479
dne 20480
mp 20334 3067 20481
intro 20482
gen 20483
mp 20329 20331 20484
intro 20485
dne 20486
mp 1288 3067 20487
intro 20488
subst 20304 0 5 4548 20308
mp 20294 20295 20490
intro 20491
mp 1288 3067 20492
intro 20493
mp 4499 20489 20494
intro 20495
dne 20496
intro 20497
gen 20498
gen 20499
intro 20500
gen 20501
mp 20278 20315 20502
mp 1292 20273 20503
intro 20504
imp 398 20389
all 20506
imp 20507 89
imp 398 20508
imp 20509 89
imp 20510 89
imp 527 20511
imp 20512 89
imp 20513 20371
imp 1326 1089
all 20515
imp 20516 89
imp 298 20517
imp 20518 89
imp 20519 89
imp 398 20520
imp 20521 89
imp 446 20389
all 20523
imp 20524 89
imp 398 20525
imp 20526 89
imp 20527 89
imp 298 20528
imp 20529 89
imp 20522 20530
all 20531
spec 1108 17 3067
spec 20532 127 20533
spec 20514 1 20534
= 923 5794
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 20397 20513
imp 14680 20543
= 14623 12742
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 398 20414
all 20552
imp 20553 89
imp 1326 20554
imp 20555 89
imp 20556 89
imp 527 20557
imp 20558 89
imp 20559 20422
imp 20551 20560
all 20561
+ 142 9207
= 20563 14699
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 527 20447
all 20571
imp 20572 89
imp 7528 20573
imp 20574 89
imp 20575 89
imp 446 20576
imp 20577 89
imp 20578 20455
imp 20570 20579
all 20580
all 20581
spec 1000 127 3067
spec 20582 5 20583
spec 20562 17 20584
spec 20544 1 20585
imp 13184 843
+ 914 5
= 20588 142
imp 20589 89
all 20590
imp 20591 89
imp 20592 89
imp 1045 20593
imp 20594 89
imp 13189 20595
imp 20596 89
imp 20587 20597
imp 20598 89
= 5803 14673
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
imp 20599 20606
imp 862 14188
= 865 394
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 409 20613
imp 20614 89
imp 255 20615
imp 20616 89
imp 20608 20617
imp 20618 89
= 900 11551
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20619 20626
all 20627
spec 1087 17 3067
spec 20628 127 20629
spec 20607 5 20630
mp 1279 20631 3067
mp 20542 20586 20632
mp 995 20633 3067
mp 987 20535 20634
intro 20635
intro 20636
gen 20637
gen 20638
gen 20639
gen 20640
mp 1285 20505 20641
intro 20642
intro 15349
mp 1255 3067 20644
mp 1247 19484 3067
intro 20646
intro 20647
gen 20648
intro 20649
mp 1256 20645 20650
intro 20651
gen 20652
mp 1260 20643 20653
intro 20654
spec 779 1 3067
spec 778 51 20656
mp 1247 20657 3067
mp 97 20658 8363
intro 20659
gen 20660
mp 1250 20655 20661
intro 20662
subst 889 5 1 3067 19149
intro 20664
gen 20665
gen 20666
mp 1243 20663 20667
intro 20668
+ 7494 1148
= 20670 14741
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 1045 20678
imp 20679 89
imp 20680 89
all 20681
imp 20682 89
= 20670 14673
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
all 20691
+ 1113 1126
= 20693 12742
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
imp 13189 20703
imp 20430 20704
imp 7580 1089
all 20706
imp 20707 89
imp 298 20708
imp 20709 89
imp 20710 89
imp 7528 20711
imp 20712 89
+ 7589 749
= 20714 954
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
all 20722
imp 20723 89
imp 255 20724
imp 20713 20725
all 20726
spec 1187 142 3067
spec 20727 127 20728
spec 20705 17 20729
mp 1335 20730 3067
mp 389 20731 3067
= 20693 14544
imp 20733 89
all 20734
imp 20735 89
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
imp 1992 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
= 1 4361
imp 13207 20746
+ 2071 5
= 20748 1191
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
imp 1992 20753
imp 20754 89
imp 13212 20755
imp 20756 89
imp 20747 20757
imp 20758 89
imp 20759 89
all 20760
imp 862 20010
= 865 4376
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
imp 409 20767
imp 20768 89
imp 255 20769
imp 20770 89
imp 20762 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
spec 880 64 3067
spec 20776 142 20777
+ 7589 9207
= 20779 14557
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
imp 2687 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
spec 20790 1 3067
mp 20756 3067 3067
intro 20794
intro 20795
mp 20758 3067 20796
intro 20797
dne 20798
mp 13212 20799 3067
mp 1992 3067 3067
intro 20801
intro 20802
mp 20754 20800 20803
intro 20804
dne 20805
mp 1992 3067 20806
* 720 4376
+ 20808 1126
= 20809 14544
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
+ 20808 3610
= 20693 20817
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
* 1524 127
+ 20825 9207
* 1524 6986
+ 20827 1115
= 20826 20828
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
+ 20827 9207
= 20836 14633
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
= 20826 14633
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
imp 20843 20850
imp 20835 20851
* 2265 142
+ 20853 10264
= 20854 14572
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
all 20859
imp 20860 89
= 20854 10267
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 14657 20868
imp 20861 20869
all 20870
* 542 4361
+ 127 10297
= 20873 10300
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
= 14591 10300
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 20880 20887
imp 14599 20888
all 20889
all 20890
spec 943 394 3067
spec 20891 2071 20892
spec 20871 20872 20893
spec 20852 127 20894
+ 4376 3610
= 14758 20896
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
+ 6986 1115
= 14767 20904
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
+ 1191 9207
* 17 6986
+ 20913 1115
= 20912 20914
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 20911 20921
+ 1189 10264
+ 1191 10266
= 20923 20924
imp 20925 89
all 20926
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 14721 20931
all 20932
+ 1189 10297
+ 1191 10299
= 20934 20935
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 14599 20942
all 20943
all 20944
spec 1203 394 3067
spec 20945 1 20946
spec 20933 4361 20947
spec 20922 542 20948
imp 13778 20010
+ 3610 5
= 20951 4376
imp 20952 89
all 20953
imp 20954 89
imp 20955 89
imp 2687 20956
imp 20957 89
imp 13783 20958
imp 20959 89
imp 20950 20960
imp 20961 89
= 14641 20904
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
imp 20962 20969
= 1 4376
imp 862 20971
= 865 6986
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
imp 409 20977
imp 20978 89
imp 255 20979
imp 20980 89
imp 20972 20981
imp 20982 89
+ 6999 268
= 900 20984
imp 20985 89
all 20986
imp 20987 89
imp 20988 89
all 20989
imp 20990 89
imp 20983 20991
all 20992
spec 1087 4361 3067
spec 20993 394 20994
spec 20970 1 20995
mp 20759 20996 3067
mp 20903 20949 20997
mp 20824 20895 20998
+ 13618 1115
= 14641 21000
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
* 1148 17
* 7494 127
= 21009 1
* 5 7001
* 549 1191
= 1 21012
= 21012 1
* 5 1219
* 17 1121
= 21016 70
spec 3611 17 3612
refl 21015
law 21019
subst 21017 1219 7001 21018 21020
* 10868 17
spec 13712 17 13713
= 21009 3623
refl 21008
law 21025
subst 21024 1148 10868 13698 21026
= 1 21009
spec 13724 17 13730
subst 21028 21008 20872 21029 21026
subst 21014 21008 21022 21027 21030
subst 21014 21022 21015 21023 21031
subst 21014 21015 21011 21021 21032
refl 20872
law 21034
subst 21013 20872 21011 21033 21035
* 10931 127
= 21037 1
subst 21038 21015 21011 21021 21023
subst 21010 21022 21011 21039 21027
subst 21010 21011 20872 21036 21040
+ 13604 1126
= 21042 14685
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
* 1524 142
+ 21050 9207
= 21051 9209
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
* 21050 17
+ 21059 9207
+ 7494 1115
= 21060 21061
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 21058 21068
* 2265 394
+ 21070 10264
= 21071 14572
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
* 21070 17
+ 21079 10264
+ 378 10266
= 21080 21081
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
imp 21078 21088
all 21089
+ 161 10297
+ 378 10299
= 21091 21092
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 14599 21099
all 21100
all 21101
spec 1217 394 3067
spec 21102 1148 21103
spec 21090 142 21104
spec 21069 17 21105
mp 21049 21106 3067
subst 21007 21008 20872 21041 21107
subst 20843 161 127 3067 21108
mp 20816 20999 21109
mp 20739 20807 21110
intro 21111
mp 20742 20793 21112
intro 21113
mp 20792 3067 21114
intro 21115
gen 21116
mp 20761 20778 21117
intro 21118
dne 21119
mp 20745 3067 21120
intro 21121
gen 21122
mp 20692 20732 21123
intro 21124
dne 21125
mp 20683 3067 21126
intro 21127
gen 21128
mp 765 3067 21129
intro 21130
dne 21131
intro 21132
intro 21133
intro 21134
gen 21135
gen 21136
gen 21137
gen 21138
mp 1240 20669 21139
intro 21140
+ 1123 1148
+ 747 2071
= 21142 21143
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
+ 13291 1126
+ 12843 3610
= 21151 21152
imp 21153 89
all 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
* 542 378
+ 1123 21160
= 21161 21143
imp 21162 89
all 21163
imp 21164 89
spec 21157 69 3067
+ 161 20209
+ 378 7113
= 21167 21168
spec 21163 70 3067
= 21161 1
* 913 17
* 10857 127
= 21173 1
* 915 17
* 2070 127
= 21176 1
* 1 1336
+ 21178 1191
* 542 163
+ 747 21180
= 1 21181
= 21181 1
+ 1191 21178
+ 1 4376
= 4378 21185
spec 15 1191 3067
spec 21186 21178 21187
+ 1191 7113
+ 4376 21180
= 21190 4378
= 21180 1
* 394 7155
* 542 13286
= 21194 1
* 1 1146
* 5 1145
= 21197 59
spec 7078 17 7079
refl 21196
law 21200
subst 21198 1146 1336 21199 21201
* 7104 17
* 10868 1
* 5 2071
= 21204 21205
spec 85 394 3629
spec 21206 17 21207
* 914 17
* 1148 127
= 21210 3623
refl 21209
law 21212
subst 21211 914 7104 10905 21213
= 1 21210
spec 13315 1 13316
spec 7117 17 21216
subst 21215 21209 21193 21217 21213
subst 21195 21209 21203 21214 21218
subst 21195 21203 21196 21208 21219
subst 21195 21196 21178 21202 21220
= 21180 2071
refl 7113
law 21223
subst 21222 70 7155 17004 21224
subst 21192 21193 21178 21221 21225
refl 21189
law 21227
subst 21191 7113 21178 21226 21228
+ 1 21180
= 21181 21230
refl 21168
law 21232
subst 21231 378 1191 13160 21233
subst 21183 21189 21184 21229 21234
subst 21183 21184 21179 21188 21235
subst 21182 21168 21179 21236 21233
* 10871 17
* 10919 127
= 21239 1
+ 21203 378
* 10868 127
+ 21242 747
= 21243 1
+ 21178 378
* 5 3361
+ 21246 747
+ 21246 1
= 21247 21248
refl 21245
law 21250
subst 21249 378 1191 13160 21251
+ 1 747
= 21243 21253
= 21242 1
subst 21255 21196 21178 21202 21208
refl 21241
law 21257
subst 21254 21203 21178 21256 21258
subst 21244 21245 21179 21252 21259
* 10919 1
+ 21204 751
= 21261 21262
* 10932 1
+ 13710 59
= 21264 21265
all 21266
spec 80 7104 3067
spec 21267 127 21268
spec 21263 17 21269
subst 21240 21241 21179 21260 21270
= 21176 3623
refl 21175
law 21273
subst 21272 915 10871 10947 21274
subst 21177 21238 21179 21271 21275
subst 21177 21179 21168 21237 21276
= 21173 3623
refl 21172
law 21279
subst 21278 913 915 3067 21280
subst 21174 21175 21168 21277 21281
* 5 1336
+ 21283 1189
= 1 21173
* 8709 17
* 10961 127
= 21287 1
* 6988 17
+ 21289 161
* 7001 127
+ 21291 1123
= 21292 1
+ 21283 161
* 17 3361
+ 21295 1123
+ 21295 1
= 21296 21297
refl 21294
law 21299
subst 21298 161 1189 19284 21300
= 21292 1124
= 21291 1
* 5 1146
* 17 1145
= 21305 70
refl 21304
law 21307
subst 21306 1146 1336 21199 21308
spec 13301 17 13302
subst 21303 21304 21283 21309 21310
refl 21290
law 21312
subst 21302 21289 21283 21311 21313
subst 21293 21294 21284 21301 21314
* 10961 1
+ 13299 914
= 21316 21317
* 10975 1
* 10974 1
+ 21320 59
= 21319 21321
all 21322
spec 80 6988 3067
spec 21323 142 21324
spec 21318 17 21325
subst 21288 21290 21284 21315 21326
subst 21278 913 8709 10990 21280
subst 21174 21286 21284 21327 21328
subst 21285 21172 21284 21329 21280
+ 1189 21283
spec 19267 21283 19268
+ 1189 20209
+ 13283 21160
= 21334 19265
= 21160 1
* 394 4361
* 542 1191
= 21338 1
* 912 17
* 1219 127
= 21341 3623
refl 21340
law 21343
subst 21342 912 6988 7080 21344
= 1 21341
spec 13311 17 13317
subst 21346 21340 21337 21347 21344
subst 21339 21340 21289 21345 21348
subst 21339 21289 21304 21310 21349
subst 21339 21304 21283 21309 21350
= 21160 2071
refl 20209
law 21353
subst 21352 69 4361 19499 21354
subst 21336 21337 21283 21351 21355
refl 21333
law 21357
subst 21335 20209 21283 21356 21358
+ 1 21160
= 21161 21360
refl 21167
law 21362
subst 21361 161 1189 19284 21363
subst 21171 21333 21331 21359 21364
subst 21171 21331 21284 21332 21365
subst 21171 21284 21172 21330 21366
subst 21171 21172 21168 21282 21367
mp 21169 21170 21368
intro 21369
mp 21165 21166 21370
intro 21371
mp 21159 3067 21372
intro 21373
gen 21374
mp 918 3067 21375
intro 21376
dne 21377
mp 21150 3067 21378
intro 21379
gen 21380
mp 921 3067 21381
intro 21382
dne 21383
intro 21384
gen 21385
gen 21386
gen 21387
gen 21388
mp 1218 21141 21389
intro 21390
+ 13283 1148
+ 4376 2071
= 21392 21393
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
+ 19795 1126
+ 6986 3610
= 21401 21402
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
= 21334 21393
imp 21410 89
all 21411
imp 21412 89
spec 21407 69 3067
= 21333 21189
spec 21411 70 3067
= 21334 1
* 17 913
* 127 10857
= 21419 1
* 17 915
* 127 2070
= 21422 1
= 1 21190
= 21190 1
subst 21425 21184 21179 21188 21229
subst 21424 21189 21179 21426 21228
* 17 10871
* 127 10919
= 21429 1
* 17 7104
+ 21431 1191
* 127 10868
+ 21433 4376
= 21434 21185
= 21433 1
* 7155 394
spec 20160 394 20161
* 70 394
* 163 542
= 21440 3363
refl 21439
law 21442
subst 21441 70 7155 17004 21443
= 1 21440
spec 7096 394 20169
subst 21445 21439 21431 21446 21443
subst 21436 21439 21437 21444 21447
subst 21436 21437 21178 21438 21448
refl 21432
law 21450
subst 21435 21431 21178 21449 21451
* 127 10873
+ 21433 268
= 21453 21454
* 142 8
+ 749 751
= 21456 21457
all 21458
spec 74 17 3067
spec 21459 7104 21460
spec 21455 127 21461
subst 21430 21432 21179 21452 21462
= 21422 268
refl 21421
law 21465
subst 21464 915 10871 10947 21466
subst 21423 21428 21179 21463 21467
subst 21423 21179 21189 21427 21468
= 21419 268
refl 21418
law 21471
subst 21470 913 915 3067 21472
subst 21420 21421 21189 21469 21473
= 1 21419
* 17 8709
* 127 10961
= 21477 1
* 17 6988
+ 21479 1189
* 127 7001
+ 21481 13283
= 21482 19266
= 21481 1
* 4361 394
= 20153 20174
spec 7097 17 7098
spec 21486 394 21487
* 69 394
* 378 542
= 21490 3363
refl 21489
law 21492
subst 21491 69 4361 19499 21493
= 1 21490
= 1300 20120
spec 13633 5 13634
spec 21496 394 21497
subst 21495 21489 21479 21498 21493
subst 21484 21489 21485 21494 21499
subst 21484 21485 21283 21488 21500
refl 21480
law 21502
subst 21483 21479 21283 21501 21503
* 127 7033
+ 21481 268
= 21505 21506
spec 21459 6988 21460
spec 21507 142 21508
subst 21478 21480 21284 21504 21509
subst 21470 913 8709 10990 21472
subst 21420 21476 21284 21510 21511
subst 21475 21418 21284 21512 21472
subst 21417 21331 21284 21332 21359
subst 21417 21284 21418 21513 21514
subst 21417 21418 21189 21474 21515
mp 21415 21416 21516
intro 21517
mp 21413 21414 21518
intro 21519
mp 21409 3067 21520
intro 21521
gen 21522
mp 918 3067 21523
intro 21524
dne 21525
mp 21400 3067 21526
intro 21527
gen 21528
mp 921 3067 21529
intro 21530
dne 21531
intro 21532
gen 21533
gen 21534
gen 21535
gen 21536
mp 1204 21391 21537
intro 21538
+ 1121 1219
+ 1126 2071
+ 21541 142
= 21540 21542
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 806 21555
+ 13604 1146
+ 9207 914
+ 21558 142
= 21557 21559
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
imp 21569 89
all 21570
imp 21571 89
imp 20522 21572
all 21573
spec 1171 17 3067
spec 21574 5 21575
spec 21556 1 21576
mp 1097 21577 3067
= 1220 5794
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 20692 89
= 20693 14685
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
imp 21596 89
all 21597
imp 21598 89
= 20779 9209
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
imp 21606 89
all 21607
imp 21608 89
= 542 208
imp 21610 89
all 21611
spec 367 394 3067
mp 13212 21613 3067
* 2265 17
+ 21615 10264
= 21616 10276
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 21623 89
all 21624
imp 21625 89
+ 542 1189
* 1524 21627
+ 21628 9207
= 21629 9209
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
+ 142 7155
spec 21624 21637 3067
+ 394 13286
* 720 21639
* 549 142
+ 21640 21641
= 21642 14685
imp 21643 89
all 21644
imp 21645 89
spec 21634 127 3067
* 549 21637
+ 21648 1145
+ 7494 5
* 542 21650
+ 394 21651
= 21649 21652
spec 21644 21650 3067
= 21642 1
+ 21641 1145
* 3610 17
+ 21656 21657
+ 1110 21641
* 9207 127
+ 21659 21660
= 21661 1
+ 20670 394
+ 21663 21657
+ 13604 7155
+ 21665 542
+ 21666 21660
* 1 14316
+ 542 21668
= 21667 21669
= 1 549
refl 542
law 21672
subst 21671 542 208 3067 21673
+ 13604 4125
+ 21675 542
+ 21676 21660
= 21677 1
* 1 10931
+ 10931 394
+ 5 21680
+ 21679 21681
+ 64 21682
* 208 21650
+ 394 21684
* 6 14316
+ 542 21686
= 1 21687
= 21687 1
+ 5 10931
+ 21679 21690
+ 64 21691
+ 394 21692
* 5 13615
+ 17 13615
+ 21694 21695
+ 4361 21696
+ 542 21697
= 21698 1
+ 394 21691
+ 64 21700
+ 542 21696
+ 4361 21702
= 21703 13922
= 21702 1
+ 394 21690
+ 21679 21706
+ 542 21695
+ 21694 21708
+ 21694 1
= 21709 21710
= 21708 1
+ 394 10931
+ 5 21713
+ 542 13615
+ 17 21715
= 21716 25
spec 7164 10931 7165
refl 21714
law 21719
subst 21717 21713 21680 21718 21720
+ 542 25
+ 17 2669
= 21722 21723
+ 549 8
+ 5 2851
= 21725 21726
all 21727
spec 34 394 3067
spec 21728 5 21729
spec 21724 10931 21730
subst 21712 21714 21681 21721 21731
refl 21707
law 21733
subst 21711 21706 21681 21732 21734
+ 542 21710
+ 21694 2669
= 21736 21737
spec 21728 21679 21729
spec 21738 21690 21739
subst 21705 21707 21682 21735 21740
refl 21701
law 21742
subst 21704 21700 21682 21741 21743
+ 542 13922
+ 4361 2669
= 21745 21746
spec 21728 64 21729
spec 21747 21691 21748
subst 21699 21701 21683 21744 21749
= 21687 2669
= 21686 1
* 246 21690
* 3531 21695
= 21754 1
+ 64 21679
+ 21690 21756
+ 4361 21694
+ 21695 21758
= 21759 1
+ 21679 10931
+ 64 21761
+ 5 21762
+ 21694 13615
+ 4361 21764
+ 17 21765
= 21766 1
+ 5 21761
+ 64 21768
+ 17 21764
+ 4361 21770
= 21771 13922
+ 17 21710
+ 21694 25
= 21773 21774
spec 7230 21679 7231
spec 21775 10931 21776
refl 21769
law 21778
subst 21772 21768 21691 21777 21779
+ 17 13922
+ 4361 25
= 21781 21782
spec 7230 64 7231
spec 21783 21761 21784
subst 21767 21769 21692 21780 21785
+ 10931 21756
+ 5 21787
+ 13615 21758
+ 17 21789
= 21790 25
= 21789 1
+ 10931 21679
+ 64 21793
+ 13615 21694
+ 4361 21795
= 21796 13922
+ 13615 1
+ 1 13615
= 21798 21799
spec 15 10931 3067
spec 21800 21679 21801
refl 21794
law 21803
subst 21797 21793 21761 21802 21804
+ 13615 13922
+ 4361 21798
= 21806 21807
* 142 1524
+ 21809 8
+ 21809 1
+ 5 21811
= 21810 21812
all 21813
spec 34 10931 3067
spec 21814 64 21815
spec 21808 21679 21816
subst 21792 21794 21762 21805 21817
refl 21788
law 21819
subst 21791 21787 21762 21818 21820
+ 21695 1
+ 17 21798
= 21822 21823
spec 7266 10931 7267
spec 21824 21756 21825
subst 21760 21788 21763 21821 21826
subst 21760 21763 21692 21786 21827
* 51 21690
* 1 21690
+ 21829 21830
* 51 21695
* 5 21695
+ 21832 21833
= 21834 1
+ 21690 21830
+ 21695 21833
= 21837 21822
* 5 25
+ 4361 59
= 21839 21840
spec 73 5 3432
spec 21841 10931 21842
refl 21836
law 21844
subst 21838 21830 21756 21843 21845
+ 1 21833
= 21834 21847
= 21832 1
* 51 10931
+ 1464 21850
* 51 13615
+ 4257 21852
= 21853 1
+ 5 21850
+ 17 21852
= 21856 25
spec 56 10931 3067
refl 21855
law 21859
subst 21857 21850 10931 21858 21860
+ 1 21852
= 21853 21862
refl 21851
law 21864
subst 21863 1464 5 7290 21865
subst 21854 21855 21690 21861 21866
* 51 25
+ 4257 55
= 21868 21869
* 51 8
+ 1464 55
= 21871 21872
all 21873
spec 74 51 3067
spec 21874 5 21875
spec 21870 10931 21876
subst 21849 21851 21690 21867 21877
refl 21831
law 21879
subst 21848 21829 21690 21878 21880
subst 21835 21836 21757 21846 21881
spec 3534 21690 15843
subst 21755 21831 21757 21882 21883
subst 21755 21757 21692 21828 21884
* 246 21650
* 3531 14316
= 21887 3532
= 14316 1
spec 21800 5 21801
= 14316 42
refl 21650
law 21892
subst 21891 7494 10931 13638 21893
subst 21889 10932 21690 21890 21894
refl 21886
law 21896
subst 21888 21650 21690 21895 21897
= 21686 21668
refl 21684
law 21900
subst 21899 208 246 8987 21901
subst 21752 21886 21753 21898 21902
subst 21752 21753 21692 21885 21903
refl 21685
law 21905
subst 21751 21684 21692 21904 21906
subst 21689 21693 21683 21750 21907
subst 21688 21685 21683 21908 21906
+ 64 21681
+ 21910 21679
+ 13615 542
+ 17 21912
+ 4361 21913
+ 21914 21694
= 21915 1
+ 21681 21679
+ 64 21917
+ 21913 21694
+ 4361 21919
= 21920 13922
= 21919 1
+ 21679 21680
+ 5 21923
spec 21775 21680 21776
+ 21680 21679
+ 5 21926
+ 21912 21694
+ 17 21928
= 21929 25
= 21928 1
+ 21679 394
+ 10931 21932
+ 13615 21710
+ 21694 21798
= 21934 21935
spec 21814 21679 21815
spec 21936 394 21937
+ 394 21679
+ 10931 21939
+ 542 21694
+ 13615 21941
= 21942 21798
spec 7164 21679 7165
refl 21940
law 21945
subst 21943 21939 21932 21944 21946
+ 21912 1
+ 13615 2669
= 21948 21949
+ 21809 5
+ 21951 1
= 21952 21810
all 21953
spec 23 10931 3067
spec 21954 394 21955
spec 21950 21679 21956
subst 21931 21940 21933 21947 21957
subst 21931 21933 21923 21938 21958
refl 21927
law 21960
subst 21930 21926 21923 21959 21961
+ 21913 1
+ 17 21948
= 21963 21964
spec 7266 21680 7267
spec 21965 21679 21966
subst 21922 21927 21924 21962 21967
subst 21922 21924 21682 21925 21968
refl 21918
law 21970
subst 21921 21917 21682 21969 21971
+ 21914 1
+ 4361 21963
= 21973 21974
+ 1191 5
+ 21976 1
+ 1191 8
= 21977 21978
all 21979
spec 23 64 3067
spec 21980 21681 21981
spec 21975 21679 21982
subst 21916 21918 21683 21972 21983
+ 21910 21657
+ 21914 21660
= 21986 21973
= 21660 1
* 3541 17
* 5 720
* 21990 127
= 21991 1
* 1 7494
* 5 13604
= 21994 59
refl 21993
law 21996
subst 21995 7494 10931 13638 21997
* 21990 1
* 5 1115
= 21999 22000
spec 85 549 3629
spec 22001 17 22002
subst 21992 21993 21679 21998 22003
= 21660 3623
spec 13624 1 13625
refl 21657
law 22007
subst 22005 3610 3541 22006 22008
subst 21988 21989 21679 22004 22009
refl 21985
law 22011
subst 21987 21657 21679 22010 22012
+ 1 21660
= 21677 22014
* 208 5
+ 7494 22016
+ 22017 394
= 21676 1
+ 64 21690
+ 22020 394
+ 4361 21695
+ 22022 542
= 22023 1
+ 21690 394
+ 64 22025
+ 21695 542
+ 4361 22027
= 22028 13922
spec 21824 394 21825
refl 22026
law 22031
subst 22029 22025 21681 22030 22032
+ 22022 1
+ 4361 21822
= 22034 22035
spec 21980 21690 21981
spec 22036 394 22037
subst 22024 22026 21910 22033 22038
= 21676 7163
= 21675 1
+ 64 5
+ 10931 22042
+ 13615 4362
= 22044 1
+ 64 10932
+ 13615 17
+ 4361 22047
= 22048 13922
refl 22046
law 22050
subst 22049 10932 21690 21890 22051
spec 21808 5 21816
subst 22045 22046 22020 22052 22053
+ 10931 22016
+ 13615 4125
= 22056 21798
= 4125 1
* 246 5
= 4427 1
+ 5 64
spec 4449 64 4450
+ 1464 64
+ 1 4361
= 4432 22064
refl 22063
law 22066
subst 22065 1464 5 7290 22067
spec 3534 5 15843
subst 22060 22063 22061 22068 22069
subst 22060 22061 22042 22062 22070
= 4125 7155
refl 22016
law 22073
subst 22072 208 246 8987 22074
subst 22058 22059 22042 22071 22075
refl 22055
law 22077
subst 22057 22016 22042 22076 22078
+ 1 4125
= 21675 22080
refl 22017
law 22082
subst 22081 7494 10931 13638 22083
subst 22041 22055 22043 22079 22084
subst 22041 22043 22020 22054 22085
refl 22018
law 22087
subst 22040 22017 22020 22086 22088
subst 22019 22021 21910 22039 22089
+ 22018 21657
refl 22091
law 22092
subst 22015 22018 21910 22090 22093
subst 21678 21985 21911 22013 22094
subst 21678 21911 21683 21984 22095
subst 21678 21683 21685 21909 22096
subst 21670 208 542 21674 22097
= 21661 22014
refl 21658
law 22100
subst 22099 21656 21663 3067 22101
subst 21662 21664 21652 22098 22102
+ 3361 3374
+ 21679 22104
= 1 21661
+ 22104 21679
+ 3374 3390
+ 22108 21694
= 22109 1
+ 21679 3374
+ 3361 22111
+ 3374 21710
+ 21694 3428
= 22113 22114
spec 3465 21679 3466
spec 22115 3374 22116
+ 3374 21679
+ 3361 22118
+ 3390 21694
+ 3374 22120
= 22121 3428
+ 1 3390
= 3462 22123
spec 15 3374 3067
spec 22124 21679 22125
refl 22119
law 22127
subst 22122 22118 22111 22126 22128
+ 22108 1
+ 3374 3462
= 22130 22131
spec 3487 3374 3488
spec 22132 21679 22133
subst 22110 22119 22112 22129 22134
subst 22110 22112 22105 22117 22135
+ 22104 21657
+ 22108 21660
= 22138 22130
refl 22137
law 22140
subst 22139 21657 21679 22010 22141
= 21659 1
+ 3374 3361
spec 22124 3361 22125
+ 3374 1145
+ 3390 21641
= 22147 3462
spec 3611 127 3612
refl 22146
law 22150
subst 22148 1145 3361 22149 22151
+ 1 21641
= 21659 22153
spec 13624 142 13625
refl 21656
law 22156
subst 22154 21641 3374 22155 22157
subst 22143 22146 22144 22152 22158
subst 22143 22144 22104 22145 22159
subst 22099 21656 22104 22160 22101
subst 21662 22137 22107 22142 22161
subst 21662 22107 22105 22136 22162
subst 22106 21658 22105 22163 22101
+ 22111 3361
+ 21694 3390
+ 22166 3374
= 22167 1
+ 21679 22144
+ 3390 3374
+ 21694 22170
= 22171 21710
refl 22169
law 22173
subst 22172 22144 22104 22145 22174
+ 22166 1
+ 21694 3462
= 22176 22177
* 17 21809
+ 22179 5
+ 22180 1
+ 22179 8
= 22181 22182
all 22183
spec 23 21679 3067
spec 22184 3374 22185
spec 22178 3361 22186
subst 22168 22169 22105 22175 22187
+ 22111 1145
+ 22166 21641
= 22190 22176
refl 22189
law 22192
subst 22191 1145 3361 22149 22193
= 21642 22153
= 21640 1
+ 7155 142
* 549 22197
+ 13286 394
* 720 22199
= 22200 1
* 549 7155
+ 22202 21641
* 720 13286
+ 22204 1110
= 22205 1
+ 21679 21641
+ 21694 1110
= 22208 21710
refl 22207
law 22210
subst 22209 21641 3374 22155 22211
+ 1 1110
= 22205 22213
= 22204 1
= 1 21660
spec 13648 1 13649
spec 13727 17 22217
subst 22216 21657 22202 22218 22008
subst 22215 21657 21989 22009 22219
subst 22215 21989 21993 22003 22220
subst 22215 21993 21679 21998 22221
refl 22203
law 22223
subst 22214 22202 21679 22222 22224
subst 22206 22207 22111 22212 22225
* 720 15782
+ 22204 1115
= 22227 22228
* 1524 8
+ 10264 10266
= 22230 22231
all 22232
spec 74 549 3067
spec 22233 7155 22234
spec 22229 142 22235
subst 22201 22203 22111 22226 22236
= 21640 1115
spec 7185 7155 7186
refl 21648
law 22240
subst 22238 21637 22197 22239 22241
subst 22196 22198 22111 22237 22242
refl 21649
law 22244
subst 22195 21648 22111 22243 22245
subst 21655 22189 22165 22194 22246
subst 21655 22165 22105 22188 22247
subst 21655 22105 21658 22164 22248
subst 21655 21658 21652 22103 22249
mp 21653 21654 22250
intro 22251
mp 21646 21647 22252
intro 22253
mp 21636 21638 22254
intro 22255
mp 21626 3067 22256
intro 22257
gen 22258
mp 21612 21614 22259
intro 22260
dne 22261
mp 21609 3067 22262
intro 22263
gen 22264
mp 1153 3067 22265
intro 22266
dne 22267
mp 21599 3067 22268
intro 22269
gen 22270
mp 1156 3067 22271
intro 22272
dne 22273
mp 21589 3067 22274
intro 22275
gen 22276
mp 1159 3067 22277
intro 22278
dne 22279
mp 21588 3067 22280
intro 22281
gen 22282
mp 1162 21578 22283
intro 22284
dne 22285
intro 22286
intro 22287
gen 22288
gen 22289
gen 22290
mp 1188 21539 22291
intro 22292
imp 5971 21556
imp 5982 21573
all 22295
imp 1973 1164
all 22297
all 22298
spec 1168 17 3067
spec 22299 17 22300
spec 22296 5 22301
spec 22294 1 22302
mp 4300 22303 4342
mp 1097 22304 3067
intro 22305
gen 22306
gen 22307
gen 22308
mp 1172 22293 22309
intro 22310
imp 20345 1164
all 22312
all 22313
all 22314
imp 1168 22315
all 22316
= 128 0
imp 22318 89
all 22319
imp 22320 89
imp 22321 1164
all 22322
all 22323
all 22324
ind 1168
* 394 0
+ 22327 161
+ 912 751
+ 22329 127
= 22328 22330
imp 22331 89
all 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
spec 1161 0 3067
* 142 0
* 127 51
+ 22342 22343
+ 749 268
+ 22345 17
= 22344 22346
imp 22347 89
all 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
spec 22338 51 3067
* 127 0
+ 22355 19671
+ 22355 70
+ 22357 5
= 22356 22358
imp 22359 89
all 22360
imp 22361 89
spec 22351 0 3067
* 17 0
+ 22364 3421
* 5 0
+ 22364 22366
+ 22367 1
= 22365 22368
spec 22360 0 3067
+ 22355 22364
+ 22371 1
= 22356 22372
imp 527 20296
all 22374
imp 22375 89
imp 19146 22376
imp 22377 89
imp 22378 89
imp 788 22379
imp 22380 89
imp 398 446
imp 1326 22382
all 22383
imp 22384 89
imp 784 22385
imp 22386 89
imp 22387 89
imp 12981 22388
imp 22389 89
imp 20371 119
imp 22390 22391
all 22392
imp 7528 789
all 22394
imp 22395 89
imp 788 22396
imp 22397 89
imp 22398 89
imp 7520 22399
imp 22400 89
imp 7528 798
all 22402
imp 22403 89
imp 446 22404
imp 22405 89
imp 22406 89
imp 1326 22407
imp 22408 89
imp 22409 119
imp 22401 22410
all 22411
all 22412
spec 811 17 3067
spec 22413 5 22414
spec 22393 1 22415
spec 808 5 22416
mp 1097 22417 3067
= 268 127
imp 22419 89
all 22420
imp 22421 89
imp 527 527
imp 298 22423
all 22424
imp 22425 89
imp 22422 22426
imp 22427 89
imp 22428 89
imp 889 22429
imp 22430 89
spec 816 17 3067
mp 22321 22432 3067
subst 843 17 0 22433 15568
spec 826 5 3067
subst 22431 0 17 22434 22435
mp 22381 22418 22436
subst 4539 1 5 22437 4541
= 22356 1
+ 22367 5
+ 22371 17
= 1 22441
= 22441 1
+ 0 5
spec 3 5 3067
= 22441 42
= 22371 1
+ 0 0
add0 0
law 22449
+ 0 22366
+ 0 22364
= 22452 2
mul0 5
law 22454
refl 22451
law 22456
subst 22453 22366 0 22455 22457
+ 1 22364
= 22371 22459
mul0 17
law 22461
refl 22367
law 22463
subst 22460 22364 0 22462 22464
subst 22447 22451 22448 22458 22465
subst 22447 22448 0 22450 22466
refl 22440
law 22468
subst 22446 22367 0 22467 22469
subst 22443 22444 5 22445 22470
subst 22442 22440 5 22471 22469
+ 0 3421
+ 0 19671
= 22474 2
spec 53 5 3067
refl 22473
law 22477
subst 22475 3421 5 22476 22478
+ 1 19671
= 22356 22480
refl 22365
law 22482
subst 22481 22364 0 22462 22483
subst 22439 22473 22444 22479 22484
subst 22439 22444 5 22445 22485
subst 22439 5 22440 22472 22486
subst 22373 5 1 22438 22487
mp 22369 22370 22488
intro 22489
mp 22362 22363 22490
intro 22491
mp 22353 22354 22492
intro 22493
mp 22340 22341 22494
intro 22495
intro 22496
intro 22497
gen 22498
gen 22499
gen 22500
mp 22325 22326 22501
imp 1261 863
+ 751 5
= 22504 127
imp 22505 89
all 22506
imp 22507 89
imp 22508 89
imp 1006 22509
imp 22510 89
imp 389 22511
imp 22512 89
imp 22503 22513
imp 22514 89
imp 22515 89
all 22516
imp 862 843
= 865 142
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
imp 409 22523
imp 22524 89
imp 255 22525
imp 22526 89
imp 22518 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
spec 880 5 3067
spec 22532 17 22533
+ 21541 394
= 21540 22535
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
+ 13604 7494
+ 9207 3610
+ 22550 542
= 22549 22551
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 541 22506
imp 22565 89
+ 1123 1113
+ 912 1115
+ 22568 542
= 22567 22569
imp 22570 89
all 22571
imp 22572 89
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
all 22580
imp 446 19714
all 22582
imp 22583 89
imp 1318 22584
imp 22585 89
imp 22586 89
imp 272 22587
imp 22588 89
= 128 549
imp 22590 89
all 22591
imp 22592 89
imp 527 20414
all 22594
imp 22595 89
imp 1326 22596
imp 22597 89
imp 22598 89
imp 446 22599
imp 22600 89
+ 1145 7589
+ 1148 10266
+ 22603 142
= 22602 22604
imp 22605 89
all 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
all 22612
imp 22613 89
imp 22614 89
all 22615
imp 22616 89
imp 22601 22617
imp 22593 22618
= 143 720
imp 22620 89
all 22621
imp 22622 89
+ 1121 1146
+ 1126 914
+ 22625 142
= 22624 22626
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
all 22637
imp 22638 89
imp 20254 22639
imp 22623 22640
all 22641
= 128 1524
imp 22643 89
all 22644
imp 22645 89
imp 22646 1164
all 22647
all 22648
spec 22649 5 3067
spec 22642 142 22650
spec 22619 17 22651
spec 10324 394 10325
= 1838 1574
imp 22654 89
all 22655
imp 22656 89
imp 12120 4134
imp 6871 22658
spec 5770 142 5771
spec 22659 593 22660
mp 541 22661 3067
mp 22657 22662 3067
mp 1578 22653 22663
mp 6147 22652 22664
= 6027 2072
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
= 14749 14624
imp 22673 89
all 22674
imp 22675 89
imp 22676 89
all 22677
imp 22678 89
imp 1326 20414
all 22680
imp 22681 89
imp 1326 22682
imp 22683 89
imp 22684 89
imp 398 22685
imp 22686 89
imp 22687 22601
imp 22679 22688
imp 7528 20447
all 22690
imp 22691 89
imp 7528 22692
imp 22693 89
imp 22694 89
imp 1326 22695
imp 22696 89
imp 22697 20455
imp 14896 22698
all 22699
imp 13482 298
imp 527 22701
all 22702
imp 22703 89
imp 7580 22704
imp 22705 89
imp 22706 89
imp 446 22707
imp 22708 89
imp 446 22701
all 22710
imp 22711 89
imp 7580 22712
imp 22713 89
imp 22714 89
imp 298 22715
imp 22716 89
imp 22709 22717
imp 14721 22718
all 22719
all 22720
spec 1000 142 3067
spec 22721 127 22722
spec 22700 5 22723
spec 22689 17 22724
= 4685 14673
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
= 12741 14750
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
all 22737
imp 22738 89
= 14758 14624
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22739 22746
spec 14783 5 14784
spec 22747 127 22748
= 5 127
imp 13184 22750
+ 914 17
= 22752 142
imp 22753 89
all 22754
imp 22755 89
imp 22756 89
imp 541 22757
imp 22758 89
imp 13189 22759
imp 22760 89
imp 22751 22761
imp 22762 89
imp 13207 14188
= 20748 394
imp 22765 89
all 22766
imp 22767 89
imp 22768 89
imp 1992 22769
imp 22770 89
imp 13212 22771
imp 22772 89
imp 22764 22773
imp 22774 89
imp 22775 14765
imp 862 3357
= 865 542
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
imp 409 22782
imp 22783 89
imp 255 22784
imp 22785 89
imp 22777 22786
imp 22787 89
= 900 11578
imp 22789 89
all 22790
imp 22791 89
imp 22792 89
all 22793
imp 22794 89
imp 22788 22795
all 22796
spec 1087 127 3067
spec 22797 142 22798
spec 22776 5 22799
mp 22763 22800 3067
mp 22732 22749 22801
mp 22672 22725 22802
imp 20430 22687
imp 20713 20455
all 22805
spec 1108 142 3067
spec 22806 127 22807
spec 22804 17 22808
mp 1335 22809 3067
mp 19722 22803 22810
mp 22589 22665 22811
+ 20825 1113
+ 10264 1115
+ 22814 549
= 22813 22815
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
all 22820
imp 22821 89
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
all 22826
imp 22827 89
+ 10295 7589
+ 10297 10266
+ 22830 720
= 22829 22831
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
* 2272 127
+ 22845 21615
* 2272 5
+ 22847 10299
+ 22848 1524
= 22846 22849
imp 22850 89
all 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
* 2420 127
* 2272 17
+ 22863 22864
* 2420 5
* 2272 1
+ 22866 22867
+ 22868 2265
= 22865 22869
imp 22870 89
all 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
+ 394 21641
* 2272 22883
+ 22884 21615
= 22885 22849
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
all 22893
imp 22894 89
spec 22880 953 3067
+ 142 1145
* 2265 22897
+ 22898 9095
= 22899 22831
imp 22900 89
all 22901
imp 22902 89
imp 22903 89
all 22904
imp 22905 89
spec 22893 127 3067
+ 127 1146
* 1524 22908
+ 22909 8395
+ 5 12843
* 1524 22911
+ 22912 1115
+ 22913 549
= 22910 22914
imp 22915 89
all 22916
imp 22917 89
spec 22904 21253 3067
* 720 953
+ 22920 1121
* 720 21253
+ 22922 1126
+ 22923 542
= 22921 22924
spec 22916 5 3067
+ 8395 394
= 22927 549
+ 9095 542
= 22929 720
+ 13291 20825
+ 1219 10266
+ 22932 549
= 22931 22933
+ 1 12843
* 1524 22935
+ 22936 1113
+ 22937 549
= 22910 22938
imp 22934 22939
imp 22930 22940
+ 9126 549
= 22942 1524
+ 13618 20853
+ 1126 10299
+ 22945 720
= 22944 22946
* 2265 2070
+ 22948 9095
+ 1 13158
* 2265 22950
+ 22951 10264
+ 22952 720
= 22949 22953
imp 22947 22954
imp 22943 22955
all 22956
+ 9286 720
= 22958 2265
+ 13620 22864
+ 9207 22867
+ 22961 1524
= 22960 22962
* 2272 14758
+ 22964 9126
+ 1 13179
* 2272 22966
+ 22967 10297
+ 22968 1524
= 22965 22969
imp 22963 22970
imp 22959 22971
all 22972
all 22973
+ 9505 1524
= 22975 2272
* 2420 17
+ 20825 22977
* 2420 1
+ 10264 22979
+ 22980 2265
= 22978 22981
* 2420 14641
+ 22983 22845
+ 1 13604
* 2420 22985
+ 22986 22847
+ 22987 2265
= 22984 22988
imp 22982 22989
imp 22976 22990
all 22991
all 22992
all 22993
* 2866 1524
+ 22995 142
= 22996 2420
* 2866 17
+ 747 22998
* 2866 1
+ 749 23000
+ 23001 2272
= 22999 23002
* 2866 10275
+ 23004 22863
+ 1 20825
* 2866 23006
+ 23007 22866
+ 23008 2272
= 23005 23009
imp 23003 23010
imp 22997 23011
all 23012
all 23013
all 23014
all 23015
* 3769 394
+ 23017 142
= 23018 2866
* 3769 17
+ 747 23020
* 3769 1
+ 749 23022
+ 23023 2420
= 23021 23024
* 3769 1119
* 2866 127
+ 23026 23027
* 3769 1124
* 2866 5
+ 23029 23030
+ 23031 2420
= 23028 23032
imp 23025 23033
imp 23019 23034
all 23035
all 23036
all 23037
all 23038
all 23039
* 3791 394
+ 23041 142
= 23042 3769
* 3791 17
+ 747 23044
* 3791 1
+ 749 23046
+ 23047 542
= 23045 23048
* 3791 1119
* 3769 127
+ 23050 23051
* 3791 1124
* 3769 5
+ 23053 23054
+ 23055 542
= 23052 23056
imp 23049 23057
imp 23043 23058
all 23059
all 23060
all 23061
all 23062
all 23063
all 23064
* 5073 394
+ 23066 142
= 23067 549
* 5073 17
+ 747 23069
* 5073 1
+ 749 23071
+ 23072 542
= 23070 23073
* 5073 1119
+ 23075 1121
* 5073 1124
+ 23077 1126
+ 23078 542
= 23076 23079
imp 23074 23080
imp 23068 23081
all 23082
all 23083
all 23084
all 23085
all 23086
all 23087
all 23088
spec 1139 720 3067
spec 23089 549 23090
spec 23065 542 23091
spec 23040 142 23092
spec 23016 394 23093
spec 22994 127 23094
spec 22974 17 23095
spec 22957 5 23096
spec 22941 1 23097
mp 22928 23098 3067
mp 22570 23099 3067
mp 22925 22926 23100
intro 23101
mp 22918 22919 23102
intro 23103
mp 22906 22907 23104
intro 23105
mp 22895 22896 23106
intro 23107
mp 22882 3067 23108
intro 23109
gen 23110
mp 22572 3067 23111
intro 23112
dne 23113
mp 22862 3067 23114
intro 23115
gen 23116
mp 22575 3067 23117
intro 23118
dne 23119
mp 22844 3067 23120
intro 23121
gen 23122
mp 22578 3067 23123
intro 23124
dne 23125
mp 22828 3067 23126
intro 23127
gen 23128
mp 22581 22812 23129
intro 23130
dne 23131
intro 23132
mp 541 3067 3067
mp 22505 23134 3067
intro 23135
mp 22566 23133 23136
mp 22564 3067 23137
intro 23138
gen 23139
mp 22507 3067 23140
intro 23141
dne 23142
intro 23143
mp 22508 3067 3067
intro 23145
intro 23146
mp 22510 3067 23147
intro 23148
dne 23149
mp 22508 23144 23150
intro 23151
mp 22510 3067 14393
intro 23153
dne 23154
mp 1006 23152 23155
intro 23156
mp 22512 3067 3067
intro 23158
intro 23159
mp 22514 3067 23160
intro 23161
dne 23162
mp 389 23163 14156
mp 22511 23157 23164
mp 22548 3067 23165
intro 23166
gen 23167
mp 22517 22534 23168
intro 23169
dne 23170
mp 1163 3067 23171
intro 23172
subst 843 17 0 3067 15568
subst 22431 0 17 23174 22435
mp 22381 22418 23175
subst 4539 1 5 23176 4541
subst 22373 5 1 23177 22487
mp 22369 22370 23178
intro 23179
mp 22362 22363 23180
intro 23181
mp 22353 22354 23182
intro 23183
mp 22340 22341 23184
intro 23185
mp 1163 3067 23186
intro 23187
mp 1309 23173 23188
intro 23189
dne 23190
intro 23191
intro 23192
gen 23193
gen 23194
gen 23195
intro 23196
gen 23197
mp 22317 22502 23198
mp 1169 22311 23199
intro 23200
+ 127 1219
* 1524 23202
+ 23203 3635
+ 5 13291
* 1524 23205
+ 23206 7155
+ 23207 549
= 23204 23208
= 1 720
* 1524 542
+ 23211 394
= 1 23212
refl 1111
law 23214
subst 23213 1111 549 3067 23215
refl 549
law 23217
subst 23210 549 1111 23216 23218
* 23212 142
+ 23203 23220
= 23221 1
* 1110 150
+ 1114 23223
* 1111 5
+ 1125 23225
+ 23226 542
+ 12843 20825
* 23211 148
+ 23228 23229
= 23230 1
+ 1117 23223
+ 1146 10264
+ 23233 549
+ 23234 23229
= 23235 1
* 5 3390
* 127 3390
+ 23238 542
+ 23237 23239
+ 3625 23240
+ 13623 23241
* 23212 17
+ 23206 23243
+ 23244 549
= 1 23245
= 23245 1
+ 23237 23238
+ 3625 23248
+ 13623 23249
+ 23250 542
* 5 1524
* 542 1524
* 17 23253
* 142 23253
+ 23254 23255
+ 1336 23256
+ 23252 23257
+ 23258 549
= 23259 1
+ 23249 542
+ 13623 23261
+ 23257 549
+ 23252 23263
+ 23252 1
= 23264 23265
= 23263 1
+ 23248 542
+ 3625 23268
+ 23256 549
+ 1336 23270
+ 1336 1
= 23271 23272
+ 23256 1
+ 23255 1
+ 23254 23275
= 23274 23276
* 549 2265
* 127 23278
+ 23279 5
+ 23280 1
+ 23279 8
= 23281 23282
all 23283
spec 23 23237 3067
spec 23284 23238 23285
spec 23277 542 23286
refl 23269
law 23288
subst 23273 23268 23240 23287 23289
+ 23257 1
+ 1336 23274
= 23291 23292
+ 3361 5
+ 23294 1
+ 3361 8
= 23295 23296
all 23297
spec 23 3625 3067
spec 23298 23248 23299
spec 23293 542 23300
subst 23267 23269 23241 23290 23301
refl 23262
law 23303
subst 23266 23261 23241 23302 23304
+ 23258 1
+ 23252 23291
= 23306 23307
+ 13548 5
+ 23309 1
+ 13548 8
= 23310 23311
all 23312
spec 23 13623 3067
spec 23313 23249 23314
spec 23308 542 23315
subst 23260 23262 23242 23305 23316
= 23245 3474
= 23244 1
+ 13623 23238
+ 3625 23237
+ 23320 23321
+ 23252 23255
+ 1336 23254
+ 23323 23324
= 23325 1
+ 23238 23321
+ 13623 23327
+ 23255 23324
+ 23252 23329
= 23330 23265
= 23329 1
+ 23238 23237
+ 3625 23333
+ 23255 23254
+ 1336 23335
= 23336 23272
+ 1 23255
= 23275 23338
spec 15 23238 3067
spec 23339 23237 23340
refl 23334
law 23342
subst 23337 23333 23248 23341 23343
+ 23255 23272
+ 1336 23275
= 23345 23346
* 394 23278
+ 23348 8
+ 23348 1
+ 5 23350
= 23349 23351
all 23352
spec 34 23238 3067
spec 23353 3625 23354
spec 23347 23237 23355
subst 23332 23334 23249 23344 23356
refl 23328
law 23358
subst 23331 23327 23249 23357 23359
+ 23323 1
+ 23252 23275
= 23361 23362
spec 23313 23238 23314
spec 23363 23321 23364
subst 23326 23328 23250 23360 23365
+ 23320 23225
+ 23323 23243
= 23368 23361
= 23243 1
+ 142 3390
* 23371 5
+ 394 23253
* 23373 17
= 23374 1
* 3390 5
+ 749 23376
* 23253 17
+ 1146 23378
= 23379 1
+ 3625 23376
+ 1336 23378
= 23382 23272
= 23378 1
* 394 21990
* 542 13522
= 23386 1
* 6988 720
spec 13301 720 13302
* 912 720
* 1219 1524
* 1 1524
= 23391 23392
refl 23390
law 23394
subst 23393 912 6988 7080 23395
= 1 23391
spec 13311 720 13317
subst 23397 23390 23385 23398 23395
subst 23387 23390 23388 23396 23399
subst 23387 23388 23237 23389 23400
* 394 9207
* 542 7589
= 23403 2071
= 10266 23392
spec 66 720 3067
spec 23405 5 23406
refl 23402
law 23408
subst 23404 9207 21990 23407 23409
* 23253 1
* 542 10266
= 23411 23412
spec 13315 720 13316
spec 23413 5 23414
subst 23384 23402 23385 23410 23415
subst 23384 23385 23237 23401 23416
refl 23381
law 23418
subst 23383 23376 23237 23417 23419
+ 1 23378
= 23379 23421
refl 23377
law 23423
subst 23422 749 3625 7107 23424
subst 23380 23381 23321 23420 23425
* 23373 1
+ 914 23411
= 23427 23428
* 8828 1
+ 2071 59
= 23430 23431
all 23432
spec 80 142 3067
spec 23433 3390 23434
spec 23429 5 23435
subst 23375 23377 23321 23426 23436
= 23243 7155
= 23212 1
+ 3390 142
+ 23253 1
+ 1 23253
= 23441 23442
spec 15 3390 3067
spec 23443 142 23444
= 23212 7184
spec 23405 394 23406
subst 23446 1110 3390 23447 23215
subst 23439 23440 23371 23445 23448
refl 23225
law 23450
subst 23438 1111 23371 23449 23451
subst 23370 23372 23321 23437 23452
refl 23367
law 23454
subst 23369 23225 23321 23453 23455
+ 1 23243
= 23244 23457
= 23206 1
* 720 19266
+ 5 19795
* 1524 23461
= 23462 1
* 720 13283
+ 1115 23464
* 1524 19795
+ 10264 23466
= 23467 1
+ 13623 23464
+ 23252 23466
= 23470 23265
= 23466 1
* 127 1110
* 142 23211
= 23474 751
refl 23473
law 23476
subst 23475 1110 3390 23447 23477
* 13615 394
* 21809 1
* 142 10266
= 23480 23481
spec 3649 720 3650
spec 23482 394 23483
* 13604 394
* 21050 542
= 23486 3363
spec 23405 127 23406
refl 23485
law 23489
subst 23487 13604 13615 23488 23490
= 1 23486
* 21050 1
* 1524 751
= 23493 23494
* 10297 1
* 2265 59
= 23496 23497
all 23498
spec 86 720 3067
spec 23499 127 23500
spec 23495 394 23501
subst 23492 23485 23464 23502 23490
subst 23472 23485 23479 23491 23503
subst 23472 23479 23473 23484 23504
subst 23472 23473 23238 23478 23505
refl 23469
law 23507
subst 23471 23464 23238 23506 23508
+ 1 23466
= 23467 23510
spec 23405 1 23406
refl 23465
law 23513
subst 23511 1115 13623 23512 23514
subst 23468 23469 23320 23509 23515
* 2265 8
+ 10297 10299
= 23517 23518
all 23519
spec 74 720 3067
spec 23520 1 23521
spec 22232 13283 23522
subst 23463 23465 23320 23516 23523
= 23206 10266
= 23205 8
refl 1124
law 23527
subst 23526 1123 13283 13294 23528
refl 1125
law 23530
subst 23525 1124 19266 23529 23531
subst 23459 23460 23320 23524 23532
refl 23226
law 23534
subst 23458 1125 23320 23533 23535
subst 23319 23367 23322 23456 23536
subst 23319 23322 23250 23366 23537
refl 23227
law 23539
subst 23318 23226 23250 23538 23540
subst 23247 23251 23242 23317 23541
subst 23246 23227 23242 23542 23540
+ 3625 542
+ 13623 23544
+ 23545 23248
+ 1336 549
+ 23252 23547
+ 23548 23256
= 23549 1
+ 23544 23248
+ 13623 23551
+ 23547 23256
+ 23252 23553
= 23554 23265
= 23553 1
+ 542 23248
+ 3625 23557
+ 549 23256
+ 1336 23559
= 23560 23272
= 23559 1
+ 542 23238
+ 23237 23563
+ 549 23255
+ 23254 23565
+ 23254 1
= 23566 23567
spec 3475 23238 3476
refl 23564
law 23570
subst 23568 23563 23239 23569 23571
+ 549 23567
+ 23254 2851
= 23573 23574
+ 720 8
+ 5 4819
= 23576 23577
all 23578
spec 34 542 3067
spec 23579 23237 23580
spec 23575 23238 23581
subst 23562 23564 23240 23572 23582
refl 23558
law 23584
subst 23561 23557 23240 23583 23585
+ 23547 1
+ 1336 2851
= 23587 23588
spec 23298 542 23299
spec 23589 23248 23590
subst 23556 23558 23241 23586 23591
refl 23552
law 23593
subst 23555 23551 23241 23592 23594
+ 23548 1
+ 23252 23587
= 23596 23597
spec 23313 23544 23314
spec 23598 23248 23599
subst 23550 23552 23242 23595 23600
+ 23545 23223
+ 23548 23229
= 23603 23596
= 23229 1
* 3390 2653
* 23253 2018
= 23607 1
* 3390 127
+ 23376 23609
* 23253 142
+ 23378 23611
= 23612 1
+ 23237 23609
+ 23254 23611
= 23615 23567
= 23611 1
* 394 13615
* 542 21809
= 23619 1
* 13283 720
* 19795 1
* 142 2071
= 23622 23623
spec 3649 394 3650
spec 23624 720 23625
* 1123 720
* 13291 1524
= 23628 23392
refl 23627
law 23630
subst 23629 1123 13283 13294 23631
= 1 23628
* 13291 1
* 542 751
= 23634 23635
spec 13315 127 13316
spec 23636 720 23637
subst 23633 23627 23618 23638 23631
subst 23620 23627 23621 23632 23639
subst 23620 23621 23238 23626 23640
* 394 13604
* 542 21050
= 23643 2071
refl 23642
law 23645
subst 23644 13604 13615 23488 23646
spec 23413 127 23414
subst 23617 23642 23618 23647 23648
subst 23617 23618 23238 23641 23649
refl 23614
law 23651
subst 23616 23609 23238 23650 23652
+ 1 23611
= 23612 23654
refl 23610
law 23656
subst 23655 23376 23237 23417 23657
subst 23613 23614 23248 23653 23658
* 23253 25
+ 23378 23411
= 23660 23661
* 23278 8
* 23278 5
* 23278 1
+ 23664 23665
= 23663 23666
all 23667
spec 74 3390 3067
spec 23668 5 23669
spec 23662 127 23670
subst 23608 23610 23248 23659 23671
* 3390 150
* 23253 148
= 23674 23411
refl 23673
law 23676
subst 23675 150 2653 16936 23677
* 1 148
= 23229 23679
refl 23223
law 23681
subst 23680 1110 3390 23447 23682
subst 23605 23673 23606 23678 23683
subst 23605 23606 23248 23672 23684
refl 23602
law 23686
subst 23604 23223 23248 23685 23687
+ 1 23229
= 23235 23689
= 23234 1
+ 13623 3625
+ 23692 542
+ 23252 1336
+ 23694 1
+ 23252 23272
= 23695 23696
spec 23313 3625 23314
spec 23697 542 23698
= 23234 3474
= 23233 1
+ 3625 13623
+ 1 1336
= 23272 23703
spec 15 3625 3067
spec 23704 13623 23705
+ 3625 1115
+ 1336 10264
= 23708 23272
refl 23707
law 23710
subst 23709 1115 13623 23512 23711
+ 1 10264
= 23233 23713
refl 1116
law 23715
subst 23714 749 3625 7107 23716
subst 23701 23707 23702 23712 23717
subst 23701 23702 23692 23706 23718
refl 1117
law 23720
subst 23700 1116 23692 23719 23721
subst 23691 23693 23545 23699 23722
refl 23232
law 23724
subst 23690 1117 23545 23723 23725
subst 23236 23602 23546 23688 23726
subst 23236 23546 23242 23601 23727
subst 23236 23242 23227 23543 23728
= 23230 23689
refl 23224
law 23731
subst 23730 1114 1117 3067 23732
subst 23231 23232 23227 23729 23733
+ 4376 23238
+ 13492 23735
+ 23237 23736
= 1 23230
+ 13492 4376
+ 23739 23248
* 127 1524
+ 23741 6986
+ 23742 23256
= 23743 1
+ 23237 23735
+ 13492 23745
+ 23741 23567
+ 23741 1
+ 23254 23748
= 23747 23749
* 142 2265
+ 23751 8
+ 23751 1
+ 5 23753
= 23752 23754
all 23755
spec 34 13492 3067
spec 23756 23237 23757
spec 23750 23735 23758
+ 4376 23248
+ 13492 23760
+ 6986 23256
+ 23741 23762
= 23763 23748
+ 6986 23567
+ 6986 1
+ 23254 23766
= 23765 23767
+ 6999 8
+ 5 7308
= 23769 23770
all 23771
spec 34 4376 3067
spec 23772 23237 23773
spec 23768 23238 23774
refl 23761
law 23776
subst 23764 23760 23745 23775 23777
+ 23742 1
+ 23741 23766
= 23779 23780
+ 23751 5
+ 23782 1
= 23783 23752
all 23784
spec 23 13492 3067
spec 23785 4376 23786
spec 23781 23248 23787
subst 23744 23761 23746 23778 23788
subst 23744 23746 23737 23759 23789
+ 23739 23223
+ 23742 23229
= 23792 23779
refl 23791
law 23794
subst 23793 23223 23248 23685 23795
= 23228 1
+ 4376 13492
+ 1 6986
= 23766 23799
spec 15 4376 3067
spec 23800 13492 23801
+ 4376 1113
+ 6986 20825
= 23804 23766
spec 23405 17 23406
refl 23803
law 23807
subst 23805 1113 13492 23806 23808
= 23228 23006
refl 1114
law 23811
subst 23810 747 4376 13404 23812
subst 23797 23803 23798 23809 23813
subst 23797 23798 23739 23802 23814
subst 23730 1114 23739 23815 23732
subst 23231 23791 23740 23796 23816
subst 23231 23740 23737 23790 23817
subst 23738 23224 23737 23818 23732
+ 23237 13492
+ 23820 23735
+ 23254 23741
+ 23822 1
= 23823 23749
spec 23284 13492 23285
spec 23824 23735 23825
* 1111 127
+ 23820 23827
+ 23822 23220
= 23829 23823
= 23220 1
* 23371 127
* 23373 142
= 23833 1
+ 747 23609
+ 12843 23611
= 23836 1
+ 4376 23609
+ 6986 23611
= 23839 23766
refl 23838
law 23841
subst 23840 23609 23238 23650 23842
= 23836 23654
refl 23835
law 23845
subst 23844 747 4376 13404 23846
subst 23837 23838 23735 23843 23847
spec 23429 127 23435
subst 23834 23835 23735 23848 23849
= 23220 3635
refl 23827
law 23852
subst 23851 1111 23371 23449 23853
subst 23831 23832 23735 23850 23854
refl 23828
law 23856
subst 23830 23827 23735 23855 23857
+ 1 23220
= 23221 23859
= 23203 1
+ 6988 17
* 720 23862
+ 7001 127
* 1524 23864
= 23865 1
* 720 6988
+ 23867 1113
* 1524 7001
+ 23869 20825
= 23870 1
+ 23237 1113
+ 23254 20825
= 23873 23567
refl 23872
law 23875
subst 23874 1113 13492 23806 23876
= 23870 23006
= 23869 1
* 5 1110
* 17 23211
= 23881 70
refl 23880
law 23883
subst 23882 1110 3390 23447 23884
* 21990 394
* 13522 1
* 17 10266
= 23887 23888
spec 7097 720 7098
spec 23889 394 23890
* 9207 394
* 7589 542
= 23893 3363
refl 23892
law 23895
subst 23894 9207 21990 23407 23896
= 1 23893
* 7589 1
* 1524 70
= 23899 23900
spec 23499 5 23500
spec 23901 394 23902
subst 23898 23892 23867 23903 23896
subst 23879 23892 23886 23897 23904
subst 23879 23886 23880 23891 23905
subst 23879 23880 23237 23885 23906
refl 23868
law 23908
subst 23878 23867 23237 23907 23909
subst 23871 23872 23820 23877 23910
* 1524 7033
+ 23869 10266
= 23912 23913
spec 23520 6988 23521
spec 23914 17 23915
subst 23866 23868 23820 23911 23916
= 23203 10266
= 23202 1
+ 17 6988
spec 4390 6988 4391
= 23202 128
refl 1119
law 23923
subst 23922 912 6988 7080 23924
subst 23919 23920 23862 23921 23925
refl 1120
law 23927
subst 23918 1119 23862 23926 23928
subst 23861 23863 23820 23917 23929
+ 1120 23827
refl 23931
law 23932
subst 23860 1120 23820 23930 23933
subst 23222 23828 23821 23858 23934
subst 23222 23821 23737 23826 23935
subst 23222 23737 23224 23819 23936
subst 23222 23224 23227 23734 23937
subst 23209 1111 549 23219 23938
intro 23939
intro 23940
gen 23941
gen 23942
gen 23943
gen 23944
gen 23945
gen 23946
gen 23947
gen 23948
gen 23949
mp 1140 23201 23950
intro 23951
mp 1094 3067 3067
intro 23953
intro 23954
mp 1096 3067 23955
intro 23956
dne 23957
mp 298 3067 3067
intro 23959
intro 23960
mp 1093 23958 23961
intro 23962
dne 23963
mp 298 3067 23964
mp 446 3067 3067
intro 23966
intro 23967
mp 1096 3067 23968
intro 23969
dne 23970
mp 446 3067 23971
mp 791 3067 3067
intro 23973
intro 23974
mp 793 13118 23975
intro 23976
dne 23977
spec 790 1 23978
mp 527 23979 3067
mp 446 23980 3067
intro 23981
intro 23982
gen 23983
mp 1099 23972 23984
intro 23985
mp 1102 23965 23986
intro 23987
intro 23988
gen 23989
gen 23990
gen 23991
mp 1109 23952 23992
intro 23993
imp 2126 89
all 23995
imp 14140 89
all 23997
imp 23998 89
imp 255 23999
imp 24000 89
imp 1024 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
spec 1032 17 3067
spec 24006 5 24007
= 945 12694
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
spec 24013 1 3067
+ 5 70
+ 127 22364
= 24017 24018
spec 1079 0 3067
= 900 1
+ 163 17
= 24022 1
+ 142 22355
= 1 24024
= 24024 1
= 24024 143
refl 24018
law 24028
subst 24027 22364 0 22462 24029
subst 24026 3552 127 3558 24030
subst 24025 24018 127 24031 24029
imp 842 22750
+ 268 17
= 24034 142
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
imp 1541 24039
imp 24040 89
imp 523 24041
imp 24042 89
imp 24033 24043
imp 24044 89
imp 14252 89
imp 1261 14188
= 22504 394
imp 24048 89
all 24049
imp 24050 89
imp 24051 89
imp 1006 24052
imp 24053 89
imp 389 24054
imp 24055 89
imp 24047 24056
imp 24057 89
imp 24058 2116
imp 24046 24059
= 14122 542
imp 24061 89
imp 1992 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
imp 13189 24067
imp 24068 89
imp 14121 24069
imp 24070 89
imp 13184 3357
= 20588 542
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
imp 1045 24077
imp 24078 89
imp 13189 24079
imp 24080 89
imp 24072 24081
imp 24082 89
imp 24083 1047
imp 24071 24084
all 24085
= 1007 549
imp 24087 89
imp 1006 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 523 24093
imp 24094 89
imp 1002 24095
imp 24096 89
imp 842 8422
= 845 549
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
imp 453 24103
imp 24104 89
imp 523 24105
imp 24106 89
imp 24098 24107
imp 24108 89
= 828 542
imp 24109 24110
imp 24097 24111
all 24112
all 24113
spec 1075 127 3067
spec 24114 17 24115
spec 24086 1 24116
spec 24060 5 24117
mp 2126 24118 3067
mp 24045 24119 3067
subst 24023 127 24018 24032 24120
+ 7155 5
= 1 24022
= 24022 42
refl 865
law 24125
subst 24124 70 7155 17004 24126
subst 24123 865 24122 24127 24126
+ 5 7155
spec 4449 7155 4450
= 900 25
refl 24017
law 24132
subst 24131 70 7155 17004 24133
subst 24021 24129 24122 24130 24134
subst 24021 24122 865 24128 24135
subst 24021 865 24018 24121 24136
mp 24019 24020 24137
intro 24138
mp 1081 24016 24139
intro 24140
mp 24015 3067 24141
intro 24142
gen 24143
mp 23996 24008 24144
intro 24145
dne 24146
intro 24147
gen 24148
gen 24149
gen 24150
mp 1088 23994 24151
intro 24152
= 13163 394
imp 24154 89
imp 1045 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
imp 389 24160
imp 24161 89
imp 13162 24162
imp 24163 89
imp 24058 1011
imp 24164 24165
imp 389 24166
imp 24083 1050
imp 24071 24168
imp 13189 24169
all 24170
imp 24110 89
imp 453 24172
imp 24173 89
imp 24109 24174
imp 24097 24175
imp 523 24176
all 24177
all 24178
spec 1069 127 3067
spec 24179 17 24180
spec 24171 5 24181
spec 24167 1 24182
mp 523 24183 14241
mp 1018 24184 3067
mp 856 24185 3067
mp 829 3067 3067
intro 24187
intro 24188
mp 831 24186 24189
intro 24190
dne 24191
mp 829 3067 24192
intro 24193
= 475 1
mp 844 3067 3067
intro 24196
intro 24197
mp 855 3067 24198
intro 24199
dne 24200
mp 842 24201 3067
spec 3 1 3067
= 475 13
= 378 1
= 378 7155
subst 24206 17 0 3067 19501
subst 24205 2159 0 14199 24207
refl 828
law 24209
subst 24204 69 0 24208 24210
subst 24195 2 1 24203 24211
subst 24195 1 127 24202 24212
mp 829 3067 24213
intro 24214
mp 1309 24194 24215
intro 24216
dne 24217
intro 24218
intro 24219
gen 24220
gen 24221
gen 24222
gen 24223
mp 1076 24153 24224
intro 24225
mp 523 14228 3067
= 475 142
imp 24228 89
imp 1267 24229
imp 24230 89
= 1268 394
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
imp 1267 24236
imp 24237 89
imp 1037 24233
imp 24239 89
+ 12843 1
= 24241 542
imp 24242 89
imp 1992 24243
imp 24244 89
imp 4261 1904
= 8810 542
imp 24247 89
imp 1992 24248
imp 24249 89
= 142 5
imp 24251 1053
imp 24252 89
imp 24250 24253
imp 14271 24254
spec 14299 1 14347
spec 24255 17 24256
mp 14266 24257 3067
mp 24240 24258 3067
mp 1262 3067 3067
intro 24260
intro 24261
mp 24246 24259 24262
intro 24263
dne 24264
subst 24245 5 17 24265 3067
intro 24266
mp 1037 3067 3067
mp 24232 24268 3067
intro 24269
mp 24240 24267 24270
mp 1041 3067 24271
intro 24272
gen 24273
mp 24234 3067 24274
intro 24275
dne 24276
intro 24277
mp 24235 3067 3067
intro 24279
intro 24280
mp 24237 3067 24281
intro 24282
dne 24283
mp 24235 24278 24284
intro 24285
mp 1267 3067 3067
intro 24287
intro 24288
mp 24237 3067 24289
intro 24290
dne 24291
mp 1267 24286 24292
intro 24293
imp 1261 20400
imp 389 24238
imp 24296 89
imp 24295 24297
mp 24296 3067 3067
intro 24299
intro 24300
mp 24298 3067 24301
intro 24302
dne 24303
mp 389 24304 3067
mp 24238 24294 24305
intro 24306
mp 1008 24307 14388
intro 24308
mp 1006 24309 14396
intro 24310
mp 1011 24311 3067
mp 24231 3067 24312
intro 24313
gen 24314
mp 1013 24227 24315
intro 24316
dne 24317
intro 24318
intro 24319
intro 24320
gen 24321
gen 24322
gen 24323
gen 24324
mp 1070 24226 24325
intro 24326
spec 367 142 3067
imp 5767 259
imp 4319 24329
imp 123 259
imp 255 24331
all 24332
spec 140 51 3067
spec 24333 183 24334
spec 24330 142 24335
imp 112 250
spec 190 0 3067
spec 24337 17 24338
mp 14234 24339 14236
mp 4308 24336 24340
intro 24268
intro 24342
mp 1040 3067 24343
intro 24344
dne 24345
mp 1037 24341 24346
mp 13189 24328 24347
= 142 17
imp 1051 89
imp 24349 24350
imp 24351 89
* 208 142
+ 24353 127
= 24354 542
imp 24355 89
imp 16136 24356
imp 24357 89
+ 15340 5
= 24359 542
imp 24360 89
imp 188 24361
imp 24362 89
= 128 394
imp 24364 89
all 24365
imp 24366 89
= 1838 127
imp 24368 89
all 24369
imp 24370 89
imp 2285 10449
imp 12120 24372
spec 229 142 3067
spec 24373 17 24374
+ 15768 17
= 24376 549
+ 58 142
= 24378 549
imp 24379 393
imp 24377 24380
imp 15867 24381
+ 1483 127
= 24383 720
+ 1678 394
= 24385 720
imp 24386 219
imp 24384 24387
imp 15878 24388
all 24389
= 1851 591
imp 24391 89
all 24392
imp 24393 89
+ 4309 142
= 24395 1524
= 617 1524
imp 24397 219
imp 24396 24398
imp 24394 24399
all 24400
all 24401
= 599 2265
= 602 2265
imp 24404 219
imp 24403 24405
imp 597 24406
all 24407
all 24408
all 24409
= 599 2272
= 602 2272
imp 24412 219
imp 24411 24413
imp 597 24414
all 24415
all 24416
all 24417
all 24418
spec 611 542 3067
spec 24419 1 24420
spec 24410 5 24421
spec 24402 127 24422
spec 24390 17 24423
spec 24382 142 24424
mp 188 24425 3067
mp 24360 24426 3067
mp 24355 24427 3067
mp 24371 24375 24428
= 1851 183
imp 24430 89
all 24431
imp 24432 89
+ 5600 142
= 24434 549
+ 58 17
= 24436 549
imp 24437 2285
imp 24435 24438
imp 24433 24439
= 2688 313
imp 24441 89
all 24442
imp 24443 89
+ 1483 394
= 24445 720
+ 1678 127
= 24447 720
imp 24448 219
imp 24446 24449
imp 24444 24450
all 24451
= 2890 591
imp 24453 89
all 24454
imp 24455 89
+ 4309 542
= 24457 1524
imp 24458 24398
imp 24456 24459
all 24460
all 24461
spec 24410 127 24421
spec 24462 5 24463
spec 24452 142 24464
spec 24440 17 24465
mp 16136 24466 3067
mp 24355 24467 3067
mp 24360 24468 3067
mp 24367 24429 24469
mp 24349 3067 24470
+ 24353 5
= 24354 24472
= 3545 42
imp 24474 24349
= 7184 13
imp 24476 14294
all 24477
spec 46 127 3067
spec 24478 5 24479
spec 24475 24353 24480
= 24434 1
= 24376 24436
subst 3357 142 17 24470 3359
refl 24359
law 24485
subst 24483 17 142 24484 24486
= 1 24376
subst 24488 24359 542 3067 24486
subst 18633 24359 24472 24487 24489
subst 24482 542 24472 24490 3067
mp 24473 24481 24491
mp 1051 24471 24492
intro 24493
intro 24494
mp 24360 3067 3067
intro 24496
intro 24497
mp 24362 3067 24498
intro 24499
dne 24500
mp 24360 24495 24501
intro 24502
mp 188 3067 3067
intro 24504
intro 24505
mp 24362 3067 24506
intro 24507
dne 24508
mp 188 24503 24509
intro 24510
+ 3623 17
= 24512 549
imp 24513 89
imp 4134 24514
imp 24515 89
subst 24516 394 208 3067 3067
mp 24363 24511 24517
intro 24518
mp 24355 3067 3067
intro 24520
intro 24521
mp 24357 3067 24522
intro 24523
dne 24524
mp 24355 24519 24525
intro 24526
mp 16136 3067 3067
intro 24528
intro 24529
mp 24357 3067 24530
intro 24531
dne 24532
mp 16136 24527 24533
intro 24534
+ 7104 142
= 24536 549
imp 24537 89
imp 4122 24538
imp 24539 89
subst 24540 394 208 3067 3067
mp 24358 24535 24541
mp 24352 3067 24542
intro 24543
gen 24544
mp 13578 24348 24545
intro 24546
dne 24547
intro 24548
intro 24549
gen 24550
gen 24551
gen 24552
gen 24553
gen 24554
gen 24555
mp 1063 24327 24556
intro 24557
= 828 142
imp 24559 89
imp 453 24560
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
all 24566
imp 24567 89
imp 259 24568
spec 840 5 3067
spec 24569 1 24570
mp 206 3067 16025
intro 24572
mp 4515 15966 24573
mp 259 24571 24574
imp 23996 89
imp 1050 89
all 24577
imp 24578 89
imp 389 24579
imp 24580 89
imp 14009 24581
imp 24582 89
imp 24583 89
all 24584
imp 24585 89
spec 24584 5 3067
imp 1011 24164
imp 1050 24071
all 24589
imp 24174 24097
all 24591
all 24592
spec 1022 127 3067
spec 24593 17 24594
spec 24590 5 24595
spec 24588 1 24596
mp 832 24597 3067
mp 1018 24587 24598
intro 24599
mp 24586 3067 24600
intro 24601
gen 24602
mp 834 3067 24603
intro 24604
dne 24605
mp 24576 3067 24606
intro 24607
gen 24608
mp 837 24575 24609
intro 24610
dne 24611
mp 1031 3067 24612
intro 24613
imp 206 2149
+ 22366 1
= 24616 17
imp 24617 89
imp 409 24618
imp 24619 89
imp 24620 89
all 24621
imp 24622 89
imp 259 24623
imp 24624 89
imp 24615 24625
imp 24626 89
spec 1029 0 3067
mp 24615 3067 19470
mp 259 4533 3067
mp 4514 24630 4542
intro 24631
dne 24632
intro 24633
mp 24624 24629 24634
intro 24635
mp 24627 24628 24636
intro 24637
mp 1031 3067 24638
intro 24639
mp 207 24614 24640
intro 24641
dne 24642
gen 24643
gen 24644
mp 1033 24558 24645
intro 24646
spec 4531 17 4532
imp 201 259
imp 4304 24649
spec 24333 208 24334
spec 24650 17 24651
spec 24337 1 24338
mp 112 24653 4549
mp 250 24652 24654
mp 831 3067 20356
intro 24656
dne 24657
mp 453 24655 24658
mp 523 24648 24659
mp 14229 24660 23174
intro 24661
dne 24662
intro 24663
mp 1002 3067 24664
spec 1012 1 3067
mp 832 24666 3067
intro 24667
intro 24668
mp 1015 24665 24669
intro 24670
intro 24671
gen 24672
gen 24673
gen 24674
gen 24675
mp 1023 24647 24676
intro 24677
+ 0 70
= 14438 24679
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
spec 910 1 3067
spec 909 5 24687
= 2097 24679
imp 24689 89
all 24690
imp 24691 89
imp 24692 89
all 24693
imp 24694 89
= 2225 12883
imp 24696 89
all 24697
imp 24698 89
imp 24699 89
all 24700
imp 24701 89
imp 24702 14453
imp 14469 24703
= 14474 954
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
= 14474 752
imp 24712 89
all 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
imp 952 24718
imp 24711 24719
all 24720
spec 943 1 3067
spec 942 5 24722
spec 24721 17 24723
spec 24704 0 24724
= 900 11312
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
all 24730
imp 24731 89
imp 24702 24732
spec 963 17 14455
spec 24733 5 24734
imp 6071 24702
imp 12981 24736
= 268 542
imp 24738 89
all 24739
imp 24740 89
= 6041 14750
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
all 24746
imp 24747 89
imp 24748 952
imp 24741 24749
all 24750
spec 973 127 12900
spec 24751 17 24752
spec 24737 5 24753
mp 984 3067 3067
intro 24755
intro 24756
mp 986 3067 24757
intro 24758
dne 24759
mp 527 3067 3067
intro 24761
intro 24762
mp 983 24760 24763
intro 24764
dne 24765
mp 527 24754 24766
mp 922 24767 3067
mp 2105 24735 24768
mp 14445 24725 24769
spec 977 1 3067
spec 976 17 24771
mp 986 3067 23968
intro 24773
dne 24774
mp 446 24772 24775
mp 24695 24770 24776
mp 24686 24688 24777
mp 298 3067 24778
mp 527 3067 24766
imp 1326 446
imp 398 24781
all 24782
imp 24783 89
imp 12981 24784
imp 24785 89
imp 24786 89
imp 784 24787
mp 24786 3067 3067
intro 24789
intro 24790
mp 24788 3067 24791
intro 24792
dne 24793
mp 24783 3067 3067
intro 24795
intro 24796
mp 24785 24794 24797
intro 24798
dne 24799
spec 24782 1 24800
= 2233 24679
imp 24802 89
all 24803
imp 24804 89
imp 24805 89
all 24806
imp 24807 89
spec 909 127 24687
imp 24702 12890
imp 11319 24810
= 12722 752
imp 24812 89
all 24813
imp 24814 89
imp 24815 89
all 24816
imp 24817 89
imp 952 24818
imp 12729 24819
all 24820
spec 942 127 24722
spec 24821 17 24822
spec 24811 0 24823
= 2097 11506
imp 24825 89
all 24826
imp 24827 89
imp 24828 89
all 24829
imp 24830 89
spec 24733 127 24734
= 14623 14750
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 24839 24702
imp 7520 24840
= 268 549
imp 24842 89
all 24843
imp 24844 89
imp 14774 952
imp 24845 24846
all 24847
spec 973 142 12900
spec 24848 17 24849
spec 24841 127 24850
mp 398 24851 3067
mp 14680 24852 14787
mp 24831 24832 24853
mp 2241 24824 24854
mp 446 24772 3067
mp 24695 24855 24856
mp 24808 24809 24857
mp 527 24801 24858
mp 398 24859 3067
intro 24860
intro 24861
gen 24862
mp 989 24780 24863
intro 24864
mp 992 24779 24865
intro 24866
intro 24867
intro 24868
gen 24869
gen 24870
gen 24871
gen 24872
mp 1001 24678 24873
intro 24874
= 945 14958
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
all 24880
imp 24881 89
+ 17 22355
= 24883 901
imp 24884 89
all 24885
imp 24886 89
spec 24880 0 3067
+ 5 22364
= 24889 24679
spec 24885 1 3067
= 24883 1
= 163 1
+ 0 163
= 1 24894
= 24894 1
+ 0 7155
spec 3 7155 3067
= 24894 2
refl 24679
law 24900
subst 24899 70 7155 17004 24901
subst 24896 24897 7155 24898 24902
subst 24895 24679 7155 24903 24901
subst 24893 7155 24679 24904 17004
subst 19739 70 5 3067 19741
subst 1052 70 24679 24905 24906
= 24883 25
refl 24889
law 24909
subst 24908 22364 0 22462 24910
subst 24892 4454 5 4460 24911
subst 24892 5 24679 24907 24912
mp 24890 24891 24913
intro 24914
mp 24887 24888 24915
intro 24916
mp 24882 3067 24917
intro 24918
gen 24919
mp 765 3067 24920
intro 24921
dne 24922
intro 24923
gen 24924
gen 24925
mp 978 24875 24926
intro 24927
* 549 378
+ 394 24929
= 24930 14624
imp 24931 89
all 24932
imp 24933 89
spec 14836 69 3067
* 542 69
+ 142 24936
+ 127 13310
= 24937 24938
spec 24932 70 3067
= 24930 1
* 1219 5
+ 142 24942
* 1121 17
+ 394 24944
= 24945 1
+ 127 13151
* 1121 5
+ 142 24948
= 24949 1
* 1 7001
+ 24951 127
* 549 163
+ 142 24953
= 1 24954
= 24954 1
+ 127 24951
spec 3546 24951 3547
= 24954 143
= 24953 1
* 542 7155
* 549 13286
= 24962 1
* 1 1219
* 5 1121
= 24965 59
refl 24964
law 24967
subst 24966 1219 7001 21018 24968
* 3363 17
* 3376 1
* 5 3610
= 24971 24972
spec 85 542 3629
spec 24973 17 24974
* 2071 17
* 1126 127
= 24977 3623
refl 24976
law 24979
subst 24978 2071 3363 3613 24980
= 1 24977
spec 13728 1 13729
spec 13314 17 24983
subst 24982 24976 24961 24984 24980
subst 24963 24976 24970 24981 24985
subst 24963 24970 24964 24975 24986
subst 24963 24964 24951 24969 24987
= 24953 3610
refl 13310
law 24990
subst 24989 70 7155 17004 24991
subst 24960 24961 24951 24988 24992
refl 24938
law 24994
subst 24959 13310 24951 24993 24995
subst 24956 24957 24952 24958 24996
subst 24955 24938 24952 24997 24995
= 24949 143
= 24948 1
* 10974 5
= 25001 1
* 17 3363
* 127 3376
= 25004 1
* 7155 542
spec 20160 542 20161
* 70 542
* 163 549
= 25009 3541
refl 25008
law 25011
subst 25010 70 7155 17004 25012
= 1 25009
spec 7096 542 20169
subst 25014 25008 25003 25015 25012
subst 25005 25008 25006 25013 25016
subst 25005 25006 24951 25007 25017
* 127 1126
= 25019 268
refl 13300
law 25021
subst 25020 2071 3363 3613 25022
* 127 3610
= 21320 25024
spec 13633 542 13634
spec 25025 1 25026
subst 25002 13300 25003 25023 25027
subst 25002 25003 24951 25018 25028
= 24948 64
refl 13151
law 25031
subst 25030 1219 7001 21018 25032
subst 25000 13299 24951 25029 25033
refl 24947
law 25035
subst 24999 13151 24951 25034 25036
subst 24950 24957 24952 24958 25037
subst 24950 24952 24938 24998 25038
+ 142 64
= 2070 25040
= 1 1121
refl 1219
law 25043
subst 25042 1219 394 3067 25044
subst 25041 394 1219 25045 10945
subst 10942 24947 24938 25039 25046
subst 10984 915 24938 25047 3067
+ 394 7155
= 24945 25049
refl 24943
law 25051
subst 25050 1219 394 3067 25052
subst 24946 913 24938 25048 25053
+ 21011 142
= 1 24945
+ 142 21011
spec 7185 21011 7186
= 24945 1838
= 24944 1
* 7001 5
* 10974 17
= 25062 1
* 17 10868
* 127 10931
= 25065 1
* 4361 542
spec 21486 542 21487
* 69 542
* 378 549
= 25070 3541
refl 25069
law 25072
subst 25071 69 4361 19499 25073
= 1 25070
spec 21496 542 21497
subst 25075 25069 25064 25076 25073
subst 25066 25069 25067 25074 25077
subst 25066 25067 21011 25068 25078
* 17 1148
* 127 7494
= 25081 268
refl 25080
law 25083
subst 25082 1148 10868 13698 25084
spec 25025 5 25026
subst 25063 25080 25064 25085 25086
subst 25063 25064 21011 25079 25087
= 24944 7155
refl 24942
law 25090
subst 25089 1219 7001 21018 25091
subst 25060 25061 21011 25088 25092
subst 25059 24942 21011 25093 25052
subst 24946 25057 25055 25058 25094
subst 25056 24943 25055 25095 25052
= 24930 1838
= 24929 1
= 24929 3610
refl 24936
law 25100
subst 25099 69 4361 19499 25101
subst 25098 20872 21011 21033 25102
refl 24937
law 25104
subst 25097 24936 21011 25103 25105
subst 24941 25057 25055 25058 25106
subst 24941 25055 24943 25096 25107
subst 24941 24943 24938 25054 25108
mp 24939 24940 25109
intro 25110
mp 24934 24935 25111
intro 25112
mp 14838 3067 25113
intro 25114
gen 25115
mp 918 3067 25116
intro 25117
dne 25118
mp 14631 3067 25119
intro 25120
gen 25121
mp 921 3067 25122
intro 25123
dne 25124
mp 2079 3067 25125
intro 25126
gen 25127
mp 968 3067 25128
intro 25129
dne 25130
intro 25131
intro 25132
gen 25133
gen 25134
gen 25135
gen 25136
mp 975 24928 25137
intro 25138
spec 14678 1 3067
= 752 945
spec 20537 5 3067
+ 142 1146
= 1 25143
refl 945
law 25145
subst 25144 945 752 3067 25146
mp 25141 25142 25147
intro 25148
mp 20539 25140 25149
intro 25150
mp 14680 3067 25151
intro 25152
gen 25153
mp 948 3067 25154
intro 25155
dne 25156
mp 20542 3067 25157
intro 25158
gen 25159
mp 951 3067 25160
intro 25161
dne 25162
intro 25163
gen 25164
gen 25165
gen 25166
mp 965 25139 25167
intro 25168
= 14889 14831
imp 25170 89
all 25171
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
+ 720 10264
+ 542 10266
= 25177 25178
imp 25179 89
all 25180
imp 25181 89
imp 25182 89
all 25183
imp 25184 89
* 720 148
+ 549 25186
= 25187 14831
imp 25188 89
all 25189
imp 25190 89
spec 25183 150 3067
* 549 150
+ 542 25193
* 549 25
+ 142 25195
= 25194 25196
spec 25189 25 3067
= 25187 1
+ 15193 1126
+ 549 8395
+ 25201 1113
= 25202 1
+ 394 7494
+ 25204 1126
+ 542 13604
+ 25206 1113
= 25207 1
+ 14623 7494
+ 542 1113
+ 25210 13604
= 25211 1
+ 14624 7494
+ 14556 13604
= 25214 1
+ 10931 142
+ 3541 25216
* 720 150
+ 394 25218
= 1 25219
= 25219 1
+ 3541 10931
+ 142 25222
+ 21990 13615
+ 394 25224
= 25225 1
+ 142 10931
+ 3541 25227
+ 394 13615
+ 21990 25229
+ 21990 1
= 25230 25231
spec 7185 10931 7186
refl 25228
law 25234
subst 25232 25227 25216 25233 25235
+ 394 25231
+ 21990 1838
= 25237 25238
+ 542 8
+ 5 2669
= 25240 25241
all 25242
spec 34 142 3067
spec 25243 3541 25244
spec 25239 10931 25245
subst 25226 25228 25217 25236 25246
= 25219 1838
= 25218 1
* 549 42
* 720 2653
= 25251 1
+ 3610 7494
+ 9207 13604
= 25254 1
+ 3541 7494
+ 21990 13604
= 25257 25231
refl 25256
law 25259
subst 25258 7494 10931 13638 25260
= 25254 22985
refl 25253
law 25263
subst 25262 3610 3541 22006 25264
subst 25255 25256 25222 25261 25265
* 720 8
+ 9207 1115
= 25267 25268
spec 22233 1 22234
spec 25269 17 25270
subst 25252 25253 25222 25266 25271
= 25218 1115
refl 25195
law 25274
subst 25273 25 42 5776 25275
subst 25249 25250 25222 25272 25276
refl 25196
law 25278
subst 25248 25195 25222 25277 25279
subst 25221 25223 25217 25247 25280
subst 25220 25196 25217 25281 25279
+ 3541 142
+ 25283 10931
+ 21990 394
+ 25285 13615
= 25286 1
+ 25285 1
= 25288 25238
+ 13522 5
+ 25290 1
+ 13522 8
= 25291 25292
all 25293
spec 23 3541 3067
spec 25294 142 25295
spec 25289 10931 25296
subst 25287 25228 25217 25236 25297
+ 25283 7494
+ 25285 13604
= 25300 25288
refl 25299
law 25302
subst 25301 7494 10931 13638 25303
= 25214 22985
= 14556 1
+ 142 3541
spec 7185 3541 7186
= 14556 1838
refl 14624
law 25310
subst 25309 3610 3541 22006 25311
subst 25306 25307 25283 25308 25312
refl 25213
law 25314
subst 25305 14624 25283 25313 25315
subst 25215 25299 25284 25304 25316
subst 25215 25284 25217 25298 25317
subst 25215 25217 25196 25282 25318
= 25211 22985
refl 25209
law 25321
subst 25320 14623 14624 3067 25322
subst 25212 25213 25196 25319 25323
+ 3376 21680
= 1 25211
+ 3376 394
+ 25327 10931
+ 13492 542
+ 25329 13615
= 25330 1
+ 3376 21713
+ 13492 21715
+ 13492 1
= 25333 25334
refl 25332
law 25336
subst 25335 21713 21680 21718 25337
+ 25329 1
+ 13492 2669
= 25339 25340
+ 23741 5
+ 25342 1
+ 23741 8
= 25343 25344
all 25345
spec 23 3376 3067
spec 25346 394 25347
spec 25341 10931 25348
subst 25331 25332 25325 25338 25349
+ 25327 7494
+ 25329 13604
= 25352 25339
refl 25351
law 25354
subst 25353 7494 10931 13638 25355
= 25210 1
+ 394 3376
spec 7164 3376 7165
= 25210 2669
refl 14623
law 25361
subst 25360 1126 3376 13684 25362
subst 25357 25358 25327 25359 25363
subst 25320 14623 25327 25364 25322
subst 25212 25351 25328 25356 25365
subst 25212 25328 25325 25350 25366
subst 25326 25209 25325 25367 25322
+ 21680 3376
+ 21912 13492
= 25370 1
+ 10931 25327
+ 13615 25334
+ 13492 21798
= 25373 25374
spec 21814 3376 21815
spec 25375 394 25376
+ 10931 25358
+ 542 13492
+ 13615 25379
= 25380 21798
refl 25378
law 25382
subst 25381 25358 25327 25359 25383
spec 21950 3376 21956
subst 25371 25378 25372 25384 25385
subst 25371 25372 25325 25377 25386
+ 21680 1126
+ 21912 1113
= 25389 21948
refl 25388
law 25391
subst 25390 1126 3376 13684 25392
+ 1 1113
= 25207 25394
= 25206 1
= 25206 2669
refl 25204
law 25398
subst 25397 7494 10931 13638 25399
subst 25396 21713 21680 21718 25400
refl 25205
law 25402
subst 25395 25204 21680 25401 25403
subst 25208 25388 25369 25393 25404
subst 25208 25369 25325 25387 25405
subst 25208 25325 25209 25368 25406
subst 25208 25209 25196 25324 25407
= 25202 25394
refl 25200
law 25410
subst 25409 15193 25204 3067 25411
subst 25203 25205 25196 25408 25412
+ 10974 542
+ 3376 25414
= 1 25202
+ 25414 3376
* 142 720
+ 25418 549
+ 25419 13492
= 25420 1
+ 3376 542
+ 10974 25422
+ 25418 25334
+ 25418 1
+ 13492 25425
= 25424 25426
* 394 1524
+ 25428 8
+ 25428 1
+ 5 25430
= 25429 25431
all 25432
spec 34 10974 3067
spec 25433 3376 25434
spec 25427 542 25435
+ 542 3376
+ 10974 25437
+ 549 13492
+ 25418 25439
= 25440 25425
spec 3475 3376 3476
refl 25438
law 25443
subst 25441 25437 25422 25442 25444
+ 25419 1
+ 25418 2851
= 25446 25447
+ 25428 5
+ 25449 1
= 25450 25429
all 25451
spec 23 10974 3067
spec 25452 542 25453
spec 25448 3376 25454
subst 25421 25438 25423 25445 25455
subst 25421 25423 25415 25436 25456
+ 25414 1126
+ 25419 1113
= 25459 25446
refl 25458
law 25461
subst 25460 1126 3376 13684 25462
= 25201 1
+ 542 10974
spec 3475 10974 3476
= 25201 2851
spec 13624 127 13625
refl 15193
law 25469
subst 25467 1121 10974 25468 25470
subst 25464 25465 25414 25466 25471
subst 25409 15193 25414 25472 25411
subst 25203 25458 25417 25463 25473
subst 25203 25417 25415 25457 25474
subst 25416 25200 25415 25475 25411
+ 3376 10974
+ 542 25477
+ 13492 25418
+ 549 25479
= 25480 1
+ 3376 25465
+ 549 25418
+ 13492 25483
= 25484 25334
refl 25482
law 25486
subst 25485 25465 25414 25466 25487
+ 549 25334
+ 13492 2851
= 25489 25490
spec 23579 3376 23580
spec 25491 10974 25492
subst 25481 25482 25415 25488 25493
= 25187 2851
= 25186 1
* 549 2653
* 720 2018
= 25498 1
+ 1126 1121
+ 1113 8395
= 25501 1
+ 3376 1121
+ 13492 8395
= 25504 25334
refl 25503
law 25506
subst 25505 1121 10974 25468 25507
+ 1 8395
= 25501 25509
refl 25500
law 25511
subst 25510 1126 3376 13684 25512
subst 25502 25503 25477 25508 25513
* 720 25
+ 1113 1115
= 25515 25516
spec 22233 5 22234
spec 25517 127 25518
subst 25499 25500 25477 25514 25519
= 25186 1115
refl 25193
law 25522
subst 25521 150 2653 16936 25523
subst 25496 25497 25477 25520 25524
refl 25194
law 25526
subst 25495 25193 25477 25525 25527
subst 25199 25478 25415 25494 25528
subst 25199 25415 25200 25476 25529
subst 25199 25200 25196 25413 25530
mp 25197 25198 25531
intro 25532
mp 25191 25192 25533
intro 25534
mp 25185 3067 25535
intro 25536
gen 25537
mp 14627 3067 25538
intro 25539
dne 25540
mp 25176 3067 25541
intro 25542
gen 25543
mp 14630 3067 25544
intro 25545
dne 25546
mp 22679 3067 25547
intro 25548
gen 25549
mp 918 3067 25550
intro 25551
dne 25552
mp 22672 3067 25553
intro 25554
gen 25555
mp 921 3067 25556
intro 25557
dne 25558
intro 25559
intro 25560
gen 25561
gen 25562
gen 25563
gen 25564
mp 944 25169 25565
intro 25566
+ 127 161
= 751 25568
imp 25569 89
all 25570
imp 25571 89
= 751 161
imp 25573 89
all 25574
imp 25575 89
= 914 5972
imp 25577 89
all 25578
imp 25579 89
= 914 142
imp 25581 89
all 25582
imp 25583 89
imp 25580 25584
imp 2083 25585
= 2071 18
imp 25587 89
all 25588
imp 25589 89
imp 25590 13206
imp 2087 25591
all 25592
spec 898 127 3067
spec 25593 17 25594
spec 25586 163 25595
= 163 163
spec 25574 5 3067
mp 25597 25598 14179
intro 25599
mp 25576 25596 25600
= 268 900
spec 25570 1 3067
= 1 25568
refl 900
law 25605
subst 25604 900 901 3067 25606
+ 0 749
= 1 25608
= 25608 1
+ 0 3623
spec 3 3623 3067
= 25608 2
refl 901
law 25614
subst 25613 268 3623 3638 25615
subst 25610 25611 3623 25612 25616
subst 25609 901 3623 25617 25615
subst 17555 3623 901 25618 3638
subst 17555 901 900 25607 25619
mp 25602 25603 25620
intro 25621
mp 25572 25601 25622
mp 969 3067 25623
intro 25624
gen 25625
mp 904 3067 25626
intro 25627
dne 25628
mp 272 3067 25629
intro 25630
gen 25631
mp 907 3067 25632
intro 25633
dne 25634
intro 25635
gen 25636
gen 25637
mp 911 25567 25638
intro 25639
= 268 5824
imp 25641 89
all 25642
imp 25643 89
= 914 18
imp 25645 89
all 25646
imp 25647 89
imp 25648 2083
imp 13128 25649
all 25650
spec 893 17 3067
spec 25651 1 25652
spec 19237 5 25653
mp 889 25654 3067
spec 4449 1 4450
subst 2059 8 13 25656 3067
mp 25644 25655 25657
intro 25658
intro 25659
gen 25660
gen 25661
gen 25662
mp 899 25640 25663
intro 25664
= 751 2039
imp 25666 89
all 25667
+ 10829 1
= 25669 142
imp 25670 89
all 25671
imp 25672 89
spec 102 142 3067
subst 2087 0 17 23174 25674
intro 25675
+ 0 142
= 5923 25677
imp 25678 89
all 25679
imp 25680 89
= 10895 22444
imp 25682 89
all 25683
imp 25684 89
= 143 0
imp 25686 89
all 25687
imp 25688 89
imp 25685 25689
+ 505 1
= 25691 18
imp 25692 89
all 25693
imp 25694 89
imp 25695 4225
all 25696
spec 181 17 3067
spec 25697 0 25698
spec 25690 127 25699
= 25669 25677
imp 25701 89
all 25702
imp 25703 89
= 5923 10829
imp 25705 89
all 25706
imp 25707 89
= 5937 10839
imp 25709 89
all 25710
imp 25711 89
+ 10839 1
= 25713 5
imp 25714 89
all 25715
imp 25716 89
imp 25717 5949
imp 25712 25718
+ 0 127
spec 5964 2039 5965
spec 25719 25720 25721
= 2020 2039
= 5922 1
imp 25724 5949
spec 125 2020 3067
spec 25725 2039 25726
= 1 10829
refl 2039
law 25729
subst 25728 2039 2020 10911 25730
mp 25723 25727 25731
mp 25708 25722 25732
= 143 25677
imp 25734 89
all 25735
imp 25736 89
= 25713 394
imp 25738 89
all 25739
imp 25740 89
imp 4229 25717
imp 25741 25742
+ 542 394
+ 25744 1
= 25745 17
imp 25746 89
all 25747
imp 25748 89
= 25745 5
imp 25750 89
all 25751
imp 25752 89
imp 123 25753
imp 25749 25754
all 25755
spec 140 2039 3067
spec 25756 127 25757
spec 25743 25720 25758
mp 25673 25759 3067
= 127 25720
imp 17261 4229
spec 125 127 3067
spec 25762 25720 25763
= 1 25677
spec 3 127 3067
refl 25720
law 25767
subst 25765 25720 127 25766 25768
mp 25761 25764 25769
mp 25737 25760 25770
mp 25704 25733 25771
mp 25681 25700 25772
mp 22321 22432 25773
mp 842 25676 25774
intro 25775
all 14047
imp 25777 89
= 25669 912
imp 25779 89
all 25780
imp 25781 89
= 25713 1219
imp 25783 89
all 25784
imp 25785 89
imp 8827 25717
imp 25786 25787
spec 25756 751 25757
spec 25788 127 25789
= 2039 751
= 10829 1
imp 25792 25717
spec 125 2039 3067
spec 25793 751 25794
= 1 912
refl 751
law 25797
subst 25796 751 2039 3067 25798
mp 25791 25795 25799
mp 25782 25790 25800
all 14124
imp 25802 89
= 8810 1146
imp 25804 89
all 25805
imp 25806 89
= 8823 1145
imp 25808 89
all 25809
imp 25810 89
+ 1145 1
= 25812 5
imp 25813 89
all 25814
imp 25815 89
imp 25816 8827
imp 25811 25817
+ 1121 1
= 25819 17
imp 25820 89
all 25821
imp 25822 89
= 25819 5
imp 25824 89
all 25825
imp 25826 89
imp 123 25827
imp 25823 25828
all 25829
spec 140 751 3067
spec 25830 749 25831
spec 25818 127 25832
= 8823 1148
imp 25834 89
all 25835
imp 25836 89
imp 123 25837
imp 4721 25838
spec 9042 1 9057
spec 25839 5 25840
mp 5982 25841 9060
mp 219 25842 19428
mp 25807 25833 25843
= 1146 1
imp 25845 25816
spec 125 749 3067
spec 25846 127 25847
mp 13582 25848 3067
mp 25803 25844 25849
mp 25778 25801 25850
mp 25673 25776 25851
mp 12861 3067 25852
intro 25853
= 2071 142
imp 25855 89
all 25856
imp 25857 89
spec 25856 1 3067
= 5794 10829
= 10909 3545
= 1148 142
imp 25861 25862
+ 1 7494
= 25864 13
= 7494 5
imp 25865 25866
all 25867
spec 46 914 3067
spec 25868 127 25869
spec 25863 142 25870
= 6027 1
+ 1146 914
+ 1145 1148
= 25874 1
* 394 25
* 542 150
= 25877 1
= 25877 2071
refl 25876
law 25880
subst 25879 25 5 3067 25881
subst 25878 912 10829 3067 25882
= 1 25877
* 542 128
+ 1145 2071
= 25885 25886
* 549 8
+ 1126 3610
= 25888 25889
all 25890
spec 74 394 3067
spec 25891 17 25892
spec 25887 1 25893
subst 25884 25876 25873 25894 25881
subst 25875 25876 10829 25883 25895
= 6027 10909
= 1 1145
refl 1146
law 25899
subst 25898 1146 142 3067 25900
refl 5794
law 25902
subst 25897 142 1146 25901 25903
subst 25872 25873 10829 25896 25904
mp 25860 25871 25905
mp 12858 25859 25906
intro 25907
mp 25858 3067 25908
intro 25909
gen 25910
mp 122 3067 25911
intro 25912
dne 25913
mp 12861 3067 25914
intro 25915
mp 215 25854 25916
intro 25917
dne 25918
mp 12861 3067 25919
intro 25920
gen 25921
mp 25668 3067 25922
intro 25923
dne 25924
mp 13359 3067 25925
intro 25926
gen 25927
mp 271 3067 25928
intro 25929
dne 25930
intro 25931
intro 25932
gen 25933
gen 25934
gen 25935
mp 894 25665 25936
intro 25937
imp 856 89
all 25939
imp 25940 89
imp 24058 89
all 25942
imp 25943 89
spec 25942 1 3067
imp 1011 24058
imp 1050 24083
all 25947
imp 24174 24109
all 25949
all 25950
spec 860 127 3067
spec 25951 17 25952
spec 25948 5 25953
spec 25946 1 25954
mp 832 25955 3067
mp 856 25945 25956
intro 25957
mp 25944 3067 25958
intro 25959
gen 25960
mp 834 3067 25961
intro 25962
dne 25963
mp 25941 3067 25964
intro 25965
gen 25966
mp 837 24575 25967
intro 25968
dne 25969
mp 879 3067 25970
intro 25971
= 5 5
imp 206 25973
+ 59 17
= 25975 17
imp 25976 89
all 25977
imp 25978 89
imp 25979 89
imp 201 25980
imp 25981 89
imp 259 25982
imp 25983 89
imp 25974 25984
imp 25985 89
spec 877 5 3067
intro 3344
mp 25974 3067 25988
mp 25983 25989 24634
intro 25990
mp 25986 25987 25991
intro 25992
mp 879 3067 25993
intro 25994
mp 207 25972 25995
intro 25996
dne 25997
gen 25998
gen 25999
mp 881 25938 26000
intro 26001
mp 844 3067 24664
mp 453 3067 24658
spec 847 5 3067
mp 831 3067 24189
intro 26006
dne 26007
mp 829 26005 26008
intro 26009
mp 849 26004 26010
intro 26011
intro 26012
mp 853 26003 26013
intro 26014
intro 26015
gen 26016
gen 26017
gen 26018
gen 26019
mp 861 26002 26020
intro 26021
spec 367 1 3067
mp 259 26023 3067
imp 2122 89
all 26025
imp 26026 89
imp 23999 89
all 26028
imp 26029 89
subst 863 5 208 3067 3344
= 7 183
imp 26032 89
all 26033
imp 26034 89
+ 1678 5
= 26036 142
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
imp 26035 26041
imp 26042 89
imp 26043 89
all 26044
spec 330 1 3067
spec 329 17 26046
+ 4309 1
= 26048 394
imp 26049 89
imp 4114 26050
imp 26051 89
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
all 26056
imp 26057 89
+ 598 1
= 26059 542
imp 26060 89
imp 12059 26061
imp 26062 89
imp 26063 89
all 26064
imp 26065 89
imp 26066 89
all 26067
imp 26068 89
spec 26067 1 3067
imp 616 26038
imp 26071 89
spec 26053 5 3067
mp 616 3067 3067
mp 26037 26074 3067
intro 26075
mp 26072 26073 26076
intro 26077
mp 26055 26070 26078
intro 26079
mp 26069 3067 26080
intro 26081
gen 26082
mp 26039 3067 26083
intro 26084
dne 26085
intro 26086
mp 26040 3067 3067
intro 26088
intro 26089
mp 26042 3067 26090
intro 26091
dne 26092
mp 26040 26087 26093
intro 26094
mp 26035 3067 3067
intro 26096
intro 26097
mp 26042 3067 26098
intro 26099
dne 26100
mp 26035 26095 26101
intro 26102
mp 26043 26103 3067
mp 26058 3067 26104
intro 26105
gen 26106
mp 26045 26047 26107
intro 26108
dne 26109
subst 26030 208 5 26031 26110
mp 26027 3067 26111
intro 26112
gen 26113
mp 211 26024 26114
intro 26115
dne 26116
intro 26117
gen 26118
gen 26119
mp 841 26022 26120
intro 26121
mp 102 3067 20015
spec 92 1 3067
mp 92 3067 26124
gen 20644
mp 820 26125 26126
intro 26127
mp 823 26123 26128
intro 26129
gen 26130
mp 827 26122 26131
intro 26132
spec 228 0 19463
mp 815 26134 3067
mp 112 26135 4549
intro 26136
gen 26137
mp 817 26133 26138
intro 26139
imp 446 1052
imp 889 26141
spec 779 5 3067
spec 26142 1 26143
mp 803 3067 3067
intro 26145
intro 26146
mp 805 3067 26147
intro 26148
dne 26149
mp 800 3067 3067
intro 26151
intro 26152
mp 802 26150 26153
intro 26154
dne 26155
spec 799 5 26156
mp 784 26157 13355
mp 788 26158 13124
mp 766 26144 26159
mp 805 3067 24763
intro 26161
dne 26162
mp 527 23979 26163
mp 802 26150 23968
intro 26165
dne 26166
mp 446 26164 26167
mp 298 26160 26168
intro 26169
intro 26170
gen 26171
gen 26172
gen 26173
gen 26174
mp 812 26140 26175
intro 26176
mp 766 4503 3067
mp 207 26178 3067
mp 123 5734 26179
spec 769 1 3067
spec 768 5 26181
mp 298 26182 3067
mp 4499 26183 3067
mp 219 26180 26184
mp 119 3067 26185
intro 26186
subst 119 0 5 4548 3067
intro 26188
= 48 17
imp 26190 89
all 26191
imp 26192 89
spec 775 5 3067
subst 446 1 0 3067 3067
mp 26193 26194 26195
mp 862 26189 26196
subst 4539 1 5 26197 4541
mp 119 3067 26198
intro 26199
mp 207 26187 26200
intro 26201
dne 26202
mp 119 3067 26203
intro 26204
subst 1052 0 1 4542 3067
intro 26206
spec 775 1 3067
subst 298 5 0 3067 3067
mp 774 26208 26209
mp 206 26207 26210
mp 119 3067 26211
intro 26212
mp 4499 26205 26213
intro 26214
dne 26215
intro 26216
intro 26217
gen 26218
gen 26219
mp 780 26177 26220
intro 26221
subst 14196 48 5 3067 14193
subst 1052 48 0 14197 26223
mp 862 3067 26224
intro 26225
gen 26226
mp 773 3067 26227
intro 26228
dne 26229
intro 26230
gen 26231
mp 776 26222 26232
intro 26233
all 2134
imp 26235 89
= 128 163
imp 26237 89
all 26238
imp 26239 89
= 143 161
imp 26241 89
all 26242
imp 26243 89
= 162 5
imp 26245 89
all 26246
imp 26247 89
imp 26248 665
imp 26244 26249
spec 4232 70 4233
spec 26250 5 26251
= 143 749
imp 26253 89
all 26254
imp 26255 89
imp 259 26256
spec 289 17 3067
spec 26257 1 26258
mp 259 26259 24574
mp 26240 26252 26260
imp 24893 26248
spec 125 70 3067
spec 26262 5 26263
mp 763 26264 3067
mp 26236 26261 26265
intro 26266
= 163 268
subst 26268 1 0 3067 19741
subst 24893 22364 0 22462 26269
subst 1052 70 0 26270 24906
mp 862 3067 26271
intro 26272
mp 207 26267 26273
mp 132 3067 26274
intro 26275
gen 26276
mp 765 3067 26277
intro 26278
dne 26279
intro 26280
intro 26281
gen 26282
gen 26283
mp 770 26234 26284
intro 26285
+ 475 22355
+ 5 268
= 26287 26288
imp 26289 89
all 26290
imp 26291 89
spec 757 0 3067
+ 828 22364
+ 1 69
= 26294 26295
spec 26290 5 3067
= 26287 1
+ 5 378
= 1 26299
= 26299 8
refl 26295
law 26302
subst 26301 69 4361 19499 26303
subst 26300 26295 22064 26304 26303
+ 22064 0
add0 22064
law 26307
+ 22064 22364
+ 5 1191
+ 26310 22355
+ 26310 1
= 26311 26312
refl 26309
law 26314
subst 26313 22364 0 22462 26315
+ 1 22355
= 26287 26317
= 4373 4434
spec 15 4361 3067
spec 26319 1 26320
subst 24204 69 4361 19499 24210
subst 24195 13922 22064 26321 26322
refl 26294
law 26324
subst 26318 828 22064 26323 26325
subst 26298 26309 26306 26316 26326
subst 26298 26306 22064 26308 26327
subst 26298 22064 26295 26305 26328
mp 26296 26297 26329
intro 26330
mp 26292 26293 26331
intro 26332
gen 26333
gen 26334
gen 26335
mp 762 26286 26336
intro 26337
imp 393 298
imp 259 26339
all 26340
= 5984 5
imp 26342 89
all 26343
imp 26344 89
imp 26345 89
imp 26341 26346
imp 26347 89
imp 26348 89
imp 259 26349
imp 26350 89
imp 26351 89
all 26352
+ 542 127
+ 26354 1
= 26355 5
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
imp 301 26360
imp 26361 89
imp 26362 89
imp 259 26363
imp 26364 89
imp 26365 89
all 26366
imp 26367 89
spec 311 128 3067
spec 26368 5 26369
imp 1533 355
imp 1647 26371
all 26372
all 26373
imp 26374 89
imp 1730 26375
imp 26376 89
imp 26377 89
all 26378
imp 26379 89
imp 26380 89
all 26381
imp 26382 89
imp 729 680
imp 713 26384
all 26385
all 26386
imp 26387 89
all 26388
imp 2484 298
imp 259 26390
all 26391
imp 1533 680
imp 1647 26393
all 26394
all 26395
imp 26396 89
all 26397
imp 26398 89
imp 12120 26399
imp 26392 26400
imp 259 26401
imp 2480 680
imp 541 26403
all 26404
all 26405
imp 26406 89
all 26407
imp 26408 89
imp 16100 26409
imp 301 26410
imp 259 26411
all 26412
= 2272 551
imp 26414 89
all 26415
imp 26416 89
imp 26417 89
imp 548 26418
imp 26419 89
imp 26420 680
imp 541 26421
all 26422
all 26423
imp 26424 89
all 26425
imp 26426 89
imp 7666 26427
imp 301 26428
imp 259 26429
all 26430
all 26431
spec 693 142 3067
spec 26432 127 26433
spec 26413 17 26434
spec 26402 1 26435
mp 259 26436 3067
mp 26341 26437 3067
= 1838 5983
imp 26439 89
all 26440
imp 26441 89
= 2669 26354
imp 26443 89
all 26444
imp 26445 89
imp 26359 12120
imp 26446 26447
= 2851 17
imp 26449 89
all 26450
imp 26451 89
imp 123 16100
imp 26452 26453
all 26454
spec 140 142 3067
spec 26455 5972 26456
spec 26448 1 26457
= 5972 5972
spec 26440 5 3067
refl 5972
law 26461
mp 26459 26460 26462
intro 26463
mp 26442 26458 26464
mp 26345 26465 3067
mp 4229 26438 26466
imp 2480 355
imp 1794 26468
all 26469
all 26470
imp 26471 89
imp 16674 26472
imp 26473 89
imp 26474 89
all 26475
imp 26476 89
imp 26477 89
all 26478
imp 26479 89
= 592 18046
imp 26481 89
all 26482
imp 26483 89
* 1 18046
+ 26485 142
= 5 26486
imp 26487 89
all 26488
imp 26489 89
imp 26490 89
imp 26484 26491
imp 26492 89
= 142 3033
imp 26494 89
all 26495
imp 26496 89
imp 26497 89
imp 3031 26498
imp 26499 89
imp 26500 3040
imp 1647 26501
all 26502
all 26503
imp 26504 89
imp 26493 26505
imp 26506 89
imp 26507 89
all 26508
imp 2484 446
imp 259 26510
all 26511
imp 2285 527
imp 259 26513
all 26514
* 1574 142
s 26516
= 184 26517
imp 26518 89
all 26519
imp 26520 89
* 1 26517
+ 26522 17
= 5 26523
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
imp 26521 26528
imp 26529 89
= 394 551
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
imp 548 26535
imp 26536 89
imp 26537 565
imp 1794 26538
all 26539
all 26540
imp 26541 89
imp 26530 26542
imp 26543 89
imp 26544 89
all 26545
imp 26546 89
imp 294 26547
imp 26515 26548
imp 523 26549
imp 294 398
imp 259 26551
all 26552
= 5 17887
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
imp 17886 26558
imp 26559 89
= 542 722
imp 26561 89
all 26562
imp 26563 89
imp 26564 89
imp 719 26565
imp 26566 89
= 127 722
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
imp 719 26572
imp 26573 89
imp 26567 26574
imp 541 26575
all 26576
all 26577
imp 26578 89
imp 26560 26579
imp 26580 89
imp 26581 89
all 26582
imp 26583 89
imp 393 26584
imp 26553 26585
imp 389 26586
all 26587
spec 581 1 3067
spec 580 5 26589
spec 26588 127 26590
spec 26550 17 26591
mp 255 26592 3067
mp 26512 26593 3067
= 26355 17
imp 26595 89
all 26596
imp 26597 89
= 128 26354
imp 26599 89
all 26600
imp 26601 89
+ 549 142
= 143 26603
imp 26604 89
all 26605
imp 26606 89
+ 26603 1
= 26608 5
imp 26609 89
all 26610
imp 26611 89
imp 26612 665
imp 26607 26613
spec 4232 5983 4233
spec 26614 5 26615
= 5870 5983
spec 26600 394 3067
spec 4390 394 4391
mp 26617 26618 26619
intro 26620
mp 26602 26616 26621
mp 26598 26622 3067
mp 132 26594 26623
= 2688 16175
imp 26625 89
all 26626
imp 26627 89
+ 16180 542
= 17 26629
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
imp 26628 26634
imp 26635 89
imp 2281 355
imp 2859 26637
all 26638
all 26639
imp 26640 89
imp 26636 26641
imp 26642 89
imp 26643 89
all 26644
imp 26645 89
imp 26646 89
all 26647
imp 26648 89
spec 26647 1 3067
imp 1533 3040
imp 1647 26651
all 26652
all 26653
imp 26654 89
imp 26493 26655
imp 26656 89
spec 26475 17 3067
mp 26493 3067 3067
= 394 3083
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
imp 3081 26664
imp 26665 89
imp 26666 3090
imp 11468 26667
imp 26567 3099
imp 2859 26669
all 26670
spec 26671 5 3067
spec 26668 1 26672
mp 1647 26673 3067
imp 11280 26666
imp 11468 26675
imp 2281 26567
imp 2859 26677
all 26678
spec 26679 5 3067
spec 26676 1 26680
mp 1647 26681 3067
mp 1533 26682 3067
mp 26500 26674 26683
intro 26684
intro 26685
gen 26686
gen 26687
mp 26654 26659 26688
intro 26689
mp 26657 26658 26690
intro 26691
mp 26477 26650 26692
intro 26693
intro 26694
mp 26504 3067 3067
intro 26696
intro 26697
mp 26506 3067 26698
intro 26699
dne 26700
mp 26504 26695 26701
intro 26702
intro 26659
intro 26704
mp 26506 3067 26705
intro 26706
dne 26707
mp 26493 26703 26708
intro 26709
mp 26507 26710 3067
mp 26649 3067 26711
intro 26712
gen 26713
mp 26509 26624 26714
intro 26715
dne 26716
mp 26480 3067 26717
intro 26718
gen 26719
mp 26389 26467 26720
intro 26721
dne 26722
intro 26723
mp 26345 3067 3067
intro 26725
intro 26726
mp 26347 3067 26727
intro 26728
dne 26729
mp 26345 26724 26730
intro 26731
mp 26341 3067 3067
intro 26733
intro 26734
mp 26347 3067 26735
intro 26736
dne 26737
mp 26341 26732 26738
intro 26739
mp 26348 3067 3067
intro 26741
intro 26742
mp 26350 3067 26743
intro 26744
dne 26745
mp 26348 26740 26746
intro 26747
mp 259 3067 3067
intro 26749
intro 26750
mp 26350 3067 26751
intro 26752
dne 26753
mp 259 26748 26754
intro 26755
mp 26351 26756 3067
mp 26383 3067 26757
intro 26758
gen 26759
mp 26353 26370 26760
intro 26761
dne 26762
gen 26763
gen 26764
gen 26765
gen 26766
mp 746 26338 26767
intro 26768
imp 729 3040
imp 1267 26770
all 26771
all 26772
imp 26773 89
all 26774
imp 26775 89
imp 294 26776
all 26777
spec 26777 5 3067
mp 20246 26779 20268
intro 26780
= 184 591
imp 26782 89
all 26783
imp 26784 89
imp 26785 26770
all 26786
all 26787
imp 26788 89
all 26789
imp 26790 89
imp 453 26791
imp 26777 26792
all 26793
imp 1482 681
all 26795
all 26796
imp 26797 89
all 26798
imp 26799 89
imp 4513 26800
ind 26777
= 0 348
imp 26803 89
all 26804
imp 26805 89
imp 26806 89
imp 337 26807
imp 26808 89
imp 18149 26809
imp 1482 26810
all 26811
all 26812
spec 26798 0 3067
mp 26813 26814 6773
intro 26815
intro 26816
mp 26801 26802 26817
mp 294 3067 3067
imp 1533 565
imp 4118 26820
all 26821
all 26822
imp 26823 89
all 26824
imp 26825 89
imp 18409 89
all 26827
imp 729 89
all 26829
imp 26830 89
= 1524 348
imp 26832 89
all 26833
imp 26834 89
imp 26835 89
imp 337 26836
imp 26837 89
imp 26838 89
all 26839
imp 26840 89
all 26841
spec 365 394 3067
spec 26842 142 26843
spec 26831 5 26844
imp 2480 26574
imp 1578 26846
all 26847
all 26848
imp 26849 89
all 26850
imp 26851 89
= 184 2593
imp 26853 89
all 26854
imp 26855 89
+ 2598 17
= 5 26857
imp 26858 89
all 26859
imp 26860 89
imp 26861 89
imp 26856 26862
imp 26863 89
imp 3099 26574
imp 713 26865
all 26866
all 26867
imp 26868 89
imp 26864 26869
imp 26870 89
imp 26871 89
all 26872
imp 2484 1326
imp 259 26874
all 26875
= 184 6122
imp 26877 89
all 26878
imp 26879 89
+ 6127 17
= 5 26881
imp 26882 89
all 26883
imp 26884 89
imp 26885 89
imp 26880 26886
imp 26887 89
= 542 1526
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
imp 1523 26893
imp 26894 89
= 127 1526
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
imp 1523 26900
imp 26901 89
imp 26895 26902
imp 1647 26903
all 26904
all 26905
imp 26906 89
imp 26888 26907
imp 26908 89
imp 26909 89
all 26910
imp 26911 89
imp 2484 26912
imp 26876 26913
imp 13189 26914
imp 294 7528
imp 259 26916
all 26917
= 5 1981
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 1979 26923
imp 26924 89
= 549 2473
imp 26926 89
all 26927
imp 26928 89
imp 26929 89
imp 2471 26930
imp 26931 89
= 127 2473
imp 26933 89
all 26934
imp 26935 89
imp 26936 89
imp 2471 26937
imp 26938 89
imp 26932 26939
imp 541 26940
all 26941
all 26942
imp 26943 89
imp 26925 26944
imp 26945 89
imp 26946 89
all 26947
imp 26948 89
imp 2285 26949
imp 26918 26950
imp 13212 26951
all 26952
= 720 551
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
imp 548 26958
imp 26959 89
imp 26960 565
imp 541 26961
all 26962
all 26963
imp 26964 89
imp 537 26965
imp 26966 89
imp 26967 89
all 26968
imp 26969 89
imp 294 26970
imp 530 26971
imp 523 26972
all 26973
all 26974
spec 581 5 3067
spec 26975 127 26976
spec 26953 17 26977
spec 26915 1 26978
mp 389 26979 3067
imp 2677 1326
imp 259 26981
spec 26982 1 3067
mp 259 26983 3067
= 143 542
imp 26985 89
all 26986
imp 26987 89
imp 4229 123
imp 2413 26989
spec 139 127 16040
spec 26990 394 26991
mp 393 26992 3067
mp 26988 26993 3067
mp 2285 26984 26994
intro 26995
intro 26996
gen 26997
mp 401 26980 26998
= 2851 142
imp 27000 89
all 27001
imp 27002 89
imp 7666 123
imp 4759 27004
spec 139 542 16040
spec 27005 127 27006
= 720 3136
imp 27008 89
all 27009
imp 27010 89
imp 27011 89
imp 3134 27012
imp 27013 89
imp 27014 2879
imp 1533 3868
all 27016
imp 6805 3912
all 27018
all 27019
spec 586 542 3067
spec 27020 394 27021
spec 27017 17 27022
spec 27015 1 27023
mp 18409 27024 3067
mp 2677 27007 27025
mp 27003 27026 3067
mp 393 26999 27027
imp 2281 26902
imp 2523 27029
all 27030
all 27031
imp 27032 89
all 27033
imp 27034 89
spec 27033 1 3067
= 542 6716
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
imp 6715 27041
imp 27042 89
= 142 6716
imp 27044 89
all 27045
imp 27046 89
imp 27047 89
imp 6715 27048
imp 27049 89
imp 27043 27050
imp 16096 27051
= 394 2473
imp 27053 89
all 27054
imp 27055 89
imp 27056 89
imp 2471 27057
imp 27058 89
imp 26932 27059
imp 1794 27060
all 27061
spec 27062 5 3067
spec 27052 1 27063
mp 713 27064 3067
imp 11178 27043
imp 16096 27066
imp 2429 26932
imp 1794 27068
all 27069
spec 27070 5 3067
spec 27067 1 27071
mp 713 27072 3067
mp 2480 27073 3067
mp 3099 27065 27074
intro 27075
spec 10317 394 10318
mp 1578 22653 3067
mp 6147 27077 27078
mp 6236 27079 3067
mp 713 27076 27080
mp 26574 3067 27081
intro 27082
= 184 2492
imp 27084 89
all 27085
imp 27086 89
+ 2497 17
= 142 27088
imp 27089 89
all 27090
imp 27091 89
imp 27092 89
imp 27087 27093
imp 27094 89
subst 863 5 394 3067 3344
* 1 3172
+ 27097 5
= 2265 27098
imp 27099 89
all 27100
imp 27101 89
imp 27102 89
imp 3215 27103
imp 27104 89
= 142 4730
imp 27106 89
all 27107
imp 27108 89
imp 27109 89
imp 4729 27110
imp 27111 89
= 592 3172
imp 27113 89
all 27114
imp 27115 89
+ 27097 142
= 2265 27117
imp 27118 89
all 27119
imp 27120 89
imp 27121 89
imp 27116 27122
imp 27123 89
= 1851 3196
imp 27125 89
all 27126
imp 27127 89
* 1 3196
+ 27129 394
= 2272 27130
imp 27131 89
all 27132
imp 27133 89
imp 27134 89
imp 27128 27135
imp 27136 89
= 7 3196
imp 27138 89
all 27139
imp 27140 89
+ 27129 5
= 2272 27142
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 27141 27147
imp 27148 89
imp 27149 17261
imp 27137 27150
= 184 3277
imp 27152 89
all 27153
imp 27154 89
* 1 3277
+ 27156 17
= 2420 27157
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
imp 27155 27162
imp 27163 89
= 7 3277
imp 27165 89
all 27166
imp 27167 89
+ 27156 5
= 2420 27169
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
imp 27168 27174
imp 27175 89
imp 27176 119
imp 27164 27177
all 27178
spec 11439 394 11460
spec 27179 127 27180
spec 27151 1 27181
mp 27124 27182 3067
mp 27105 27183 3067
subst 27112 127 1 27184 3067
intro 27185
= 184 2690
imp 27187 89
all 27188
imp 27189 89
+ 2695 17
= 2272 27191
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
imp 27190 27196
imp 27197 89
subst 8422 394 5 27096 8593
subst 27198 5 394 27199 3067
mp 27105 27186 27200
subst 27095 394 5 27096 27201
mp 26574 3067 27202
intro 27203
mp 6236 27083 27204
intro 27205
dne 27206
intro 27207
intro 27208
gen 27209
gen 27210
mp 26849 27036 27211
intro 27212
intro 27213
mp 26868 3067 3067
intro 27215
intro 27216
mp 26870 3067 27217
intro 27218
dne 27219
mp 26868 27214 27220
intro 27221
mp 26864 3067 3067
intro 27223
intro 27224
mp 26870 3067 27225
intro 27226
dne 27227
mp 26864 27222 27228
intro 27229
mp 26871 27230 3067
mp 27035 3067 27231
intro 27232
gen 27233
mp 26873 27028 27234
intro 27235
dne 27236
mp 26852 3067 27237
intro 27238
gen 27239
mp 26828 26845 27240
intro 27241
dne 27242
mp 26826 3067 27243
intro 27244
gen 27245
mp 26775 26819 27246
intro 27247
dne 27248
intro 27249
imp 201 123
imp 5902 27251
spec 139 208 16040
spec 27252 17 27253
spec 117 1 3067
mp 117 27254 27255
mp 453 27256 3067
mp 294 27250 27257
intro 27258
intro 27259
gen 27260
mp 26794 26818 27261
mp 26778 26781 27262
intro 27263
intro 27264
intro 27265
gen 27266
gen 27267
gen 27268
gen 27269
mp 694 26769 27270
intro 27271
+ 500 5
= 27273 394
imp 27274 89
all 27275
imp 27276 89
imp 27277 89
imp 646 27278
imp 27279 89
+ 500 17
= 27281 394
imp 27282 89
all 27283
imp 27284 89
imp 27285 89
imp 490 27286
imp 27287 89
= 695 2593
imp 27289 89
all 27290
imp 27291 89
* 2593 1
+ 27293 127
= 27294 542
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
imp 27292 27299
imp 27300 89
+ 27293 5
= 27302 542
imp 27303 89
all 27304
imp 27305 89
imp 27306 89
imp 2597 27307
imp 27308 89
imp 27309 1052
imp 27301 27310
* 6122 1
+ 27312 17
= 27313 549
imp 27314 89
all 27315
imp 27316 89
imp 27317 89
imp 26880 27318
imp 27319 89
+ 27312 5
= 27321 549
imp 27322 89
all 27323
imp 27324 89
imp 27325 89
imp 6126 27326
imp 27327 89
imp 27328 119
imp 27320 27329
all 27330
= 617 720
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
imp 616 27336
imp 27337 89
= 319 720
imp 27339 89
all 27340
imp 27341 89
imp 27342 89
imp 317 27343
imp 27344 89
imp 27345 119
imp 27338 27346
all 27347
all 27348
spec 636 142 3067
spec 27349 332 27350
spec 27331 5 27351
spec 27311 1 27352
imp 2606 27309
+ 4703 5
= 27355 549
imp 27356 89
all 27357
imp 27358 89
imp 27359 89
imp 548 27360
imp 27361 89
imp 558 27362
all 27363
= 720 348
imp 27365 89
all 27366
imp 27367 89
imp 27368 89
imp 337 27369
imp 27370 89
= 339 720
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 337 27376
imp 27377 89
imp 27371 27378
all 27379
all 27380
spec 641 142 3067
spec 27381 127 27382
spec 27364 17 27383
spec 27354 5 27384
mp 499 27385 3067
mp 27288 27353 27386
spec 27354 1 27384
mp 654 27388 3067
mp 27280 27387 27389
intro 27390
intro 27391
gen 27392
gen 27393
gen 27394
gen 27395
gen 27396
mp 661 27272 27397
intro 27398
mp 337 3067 3067
intro 27400
intro 27401
mp 354 3067 27402
intro 27403
dne 27404
mp 337 3067 27405
mp 352 3067 3067
intro 27407
intro 27408
mp 354 3067 27409
intro 27410
dne 27411
spec 27283 1 3067
* 458 5
+ 27414 17
= 27415 1
subst 3357 142 348 3067 3359
= 27415 42
= 500 491
spec 66 333 3067
spec 27419 1 27420
refl 339
law 27422
subst 27418 338 347 27421 27423
subst 27416 348 142 27417 27424
mp 340 27413 27425
intro 27426
mp 27285 3067 27427
intro 27428
gen 27429
mp 351 27412 27430
intro 27431
dne 27432
mp 343 27406 27433
intro 27434
intro 27435
gen 27436
gen 27437
gen 27438
gen 27439
mp 642 27399 27440
intro 27441
imp 603 89
all 27443
+ 598 17
= 599 27445
= 3545 4389
imp 27447 14276
spec 24478 17 24479
spec 27448 598 27449
+ 15921 142
= 27451 1
+ 17249 127
+ 15921 127
= 27453 27454
= 695 593
imp 27456 89
all 27457
imp 27458 89
= 592 1574
imp 27460 89
all 27461
imp 27462 89
+ 1651 127
= 27464 542
+ 17249 142
= 27466 542
imp 27467 219
imp 27465 27468
imp 27463 27469
= 1851 2519
imp 27471 89
all 27472
imp 27473 89
+ 1798 142
= 27475 549
* 1574 1
+ 27477 394
= 27478 549
imp 27479 219
imp 27476 27480
imp 27474 27481
all 27482
= 2688 1843
imp 27484 89
all 27485
imp 27486 89
+ 16174 394
= 27488 720
* 2519 1
+ 27490 17
= 27491 720
imp 27492 219
imp 27489 27493
imp 27487 27494
all 27495
all 27496
= 592 2717
imp 27498 89
all 27499
imp 27500 89
+ 16237 127
= 27502 1524
* 1843 1
+ 27504 17
= 27505 1524
imp 27506 219
imp 27503 27507
imp 27501 27508
all 27509
all 27510
all 27511
all 24410
spec 611 394 3067
spec 27513 142 27514
spec 27512 17 27515
spec 27497 127 27516
spec 27483 1 27517
spec 27470 5 27518
mp 27459 27519 3067
mp 603 27520 3067
mp 600 27521 3067
mp 123 5734 27522
= 1851 1574
imp 27524 89
all 27525
imp 27526 89
= 27451 542
= 27453 542
imp 27529 294
imp 27528 27530
imp 27527 27531
= 2688 2519
imp 27533 89
all 27534
imp 27535 89
+ 1798 394
= 27537 549
+ 27477 142
= 27539 549
imp 27540 219
imp 27538 27541
imp 27536 27542
all 27543
= 2890 1843
imp 27545 89
all 27546
imp 27547 89
+ 16174 542
= 27549 720
imp 27550 27493
imp 27548 27551
all 27552
all 27553
spec 27512 127 27515
spec 27554 17 27555
spec 27544 5 27556
spec 27532 1 27557
mp 597 27558 3067
mp 600 27559 3067
mp 603 27560 3067
mp 219 27523 27561
subst 863 5 1 27562 3344
subst 4539 1 5 27563 4541
refl 27445
law 27565
subst 27455 5 1 27564 27566
= 1 27464
refl 602
law 27569
subst 27568 602 394 3067 27570
subst 8480 602 27445 27567 27571
subst 27452 394 27445 27572 3067
mp 27446 27450 27573
mp 14260 3067 27574
intro 27575
gen 27576
mp 27444 3067 27577
intro 27578
dne 27579
mp 37 3067 27580
intro 27581
gen 27582
mp 620 3067 27583
intro 27584
dne 27585
intro 27586
mp 628 3067 3067
intro 27588
intro 27589
mp 630 3067 27590
intro 27591
dne 27592
mp 628 27587 27593
intro 27594
mp 317 3067 3067
intro 27596
intro 27597
mp 630 3067 27598
intro 27599
dne 27600
mp 317 27595 27601
intro 27602
mp 631 27603 3067
intro 27604
mp 621 3067 3067
intro 27606
intro 27607
mp 623 3067 27608
intro 27609
dne 27610
mp 621 27605 27611
intro 27612
intro 26074
intro 27614
mp 623 3067 27615
intro 27616
dne 27617
mp 616 27613 27618
intro 27619
mp 624 27620 3067
intro 27621
intro 27622
gen 27623
gen 27624
gen 27625
gen 27626
mp 637 27442 27627
intro 27628
s 27451
+ 27630 1
= 27631 27451
imp 27632 89
all 27633
imp 27634 89
spec 196 599 3067
+ 27464 1
= 27637 27451
imp 27638 89
all 27639
imp 27640 89
= 27631 27464
imp 27642 89
all 27643
imp 27644 89
+ 17932 394
s 27646
+ 27647 1
* 1574 17
+ 27649 142
= 27648 27650
imp 27651 89
all 27652
imp 27653 89
+ 27650 1
= 27655 5
imp 27656 89
all 27657
imp 27658 89
= 27648 5
imp 27660 89
all 27661
imp 27662 89
imp 27659 27663
imp 27654 27664
* 2519 142
+ 27666 542
s 27667
+ 27668 1
= 27669 17
imp 27670 89
all 27671
imp 27672 89
= 27669 5
imp 27674 89
all 27675
imp 27676 89
imp 123 27677
imp 27673 27678
all 27679
s 599
spec 140 27681 3067
spec 27680 602 27682
spec 27665 599 27683
+ 15921 593
+ 27685 1
= 27686 27464
imp 27687 89
all 27688
imp 27689 89
= 27631 27685
imp 27691 89
all 27692
imp 27693 89
+ 17932 1574
= 27648 27695
imp 27696 89
all 27697
imp 27698 89
+ 27695 1
= 27700 5
imp 27701 89
all 27702
imp 27703 89
imp 27704 27663
imp 27699 27705
+ 598 591
spec 27680 27707 27682
spec 27706 602 27708
+ 15921 591
+ 27710 1
= 27711 27685
imp 27712 89
all 27713
imp 27714 89
= 27631 27710
imp 27716 89
all 27717
imp 27718 89
+ 17932 593
= 27648 27720
imp 27721 89
all 27722
imp 27723 89
+ 27720 1
= 27725 5
imp 27726 89
all 27727
imp 27728 89
imp 27729 27663
imp 27724 27730
+ 598 313
spec 27680 27732 27682
spec 27731 27707 27733
= 27681 27732
= 27630 1
imp 27736 27663
spec 125 27681 3067
spec 27737 27732 27738
= 1 27710
addS 598 127
law 27741
refl 27732
law 27743
subst 27740 27732 27681 27742 27744
mp 27735 27739 27745
mp 27719 27734 27746
+ 15921 1
= 27748 15921
imp 27749 89
all 27750
imp 27751 89
+ 17932 1
= 27753 17932
imp 27754 89
all 27755
imp 27756 89
+ 17932 5
= 27725 27758
imp 27759 89
all 27760
imp 27761 89
imp 4122 27762
imp 27757 27763
+ 27666 1
= 27765 27666
imp 27766 89
all 27767
imp 27768 89
+ 27666 17
+ 27770 1
+ 27666 5
= 27771 27772
imp 27773 89
all 27774
imp 27775 89
imp 123 27776
imp 27769 27777
all 27778
+ 18701 1
= 27780 127
imp 27781 89
all 27782
imp 27783 89
+ 18701 17
+ 27785 1
= 27786 150
imp 27787 89
all 27788
imp 27789 89
imp 123 27790
imp 27784 27791
all 27792
all 27793
spec 159 598 3067
spec 27794 598 27795
spec 27779 313 27796
spec 27764 591 27797
spec 107 598 3067
mp 27752 27798 27799
mp 597 27800 3067
mp 27715 27747 27801
mp 27694 27709 27802
+ 1651 1
= 27804 27464
imp 27805 89
all 27806
imp 27807 89
= 27686 1651
imp 27809 89
all 27810
imp 27811 89
= 27700 27649
imp 27813 89
all 27814
imp 27815 89
+ 27649 1
= 27817 5
imp 27818 89
all 27819
imp 27820 89
imp 27821 27704
imp 27816 27822
+ 27666 2519
+ 27824 1
= 27825 17
imp 27826 89
all 27827
imp 27828 89
= 27825 5
imp 27830 89
all 27831
imp 27832 89
imp 123 27833
imp 27829 27834
all 27835
spec 140 27707 3067
spec 27836 601 27837
spec 27823 602 27838
* 593 183
+ 27840 1
= 27841 1651
imp 27842 89
all 27843
imp 27844 89
= 27686 27840
imp 27846 89
all 27847
imp 27848 89
* 1574 313
= 27700 27850
imp 27851 89
all 27852
imp 27853 89
+ 27850 1
= 27855 5
imp 27856 89
all 27857
imp 27858 89
imp 27859 27704
imp 27854 27860
* 591 6
spec 27836 27862 27837
spec 27861 601 27863
= 27707 27862
= 27685 1
imp 27866 27704
spec 125 27707 3067
spec 27867 27862 27868
= 1 27840
mulS 591 5
law 27871
refl 27862
law 27873
subst 27870 27862 27707 27872 27874
mp 27865 27869 27875
mp 27849 27864 27876
= 27855 1798
imp 27878 89
all 27879
imp 27880 89
imp 4134 27881
imp 17931 27882
= 2890 2519
imp 27884 89
all 27885
imp 27886 89
* 2519 17
+ 27888 1
= 27889 16174
imp 27890 89
all 27891
imp 27892 89
imp 123 27893
imp 27887 27894
all 27895
= 4853 127
imp 27897 89
all 27898
imp 27899 89
* 1843 17
+ 27901 1
= 27902 163
imp 27903 89
all 27904
imp 27905 89
imp 123 27906
imp 27900 27907
all 27908
all 27909
spec 172 591 3067
spec 27910 591 27911
spec 27896 6 27912
spec 27883 1 27913
mp 17927 27914 17966
mp 201 27915 3067
mp 27845 27877 27916
mp 27812 27839 27917
= 602 602
spec 27806 17 3067
mp 27919 27920 27570
intro 27921
mp 27808 27918 27922
mp 27690 27803 27923
mp 27645 27684 27924
= 602 599
= 27464 1
imp 27927 27659
spec 125 602 3067
spec 27928 599 27929
= 1 27451
refl 599
law 27932
subst 27931 599 394 3067 27933
subst 27927 394 599 27934 3067
mp 27926 27930 27935
mp 27641 27925 27936
mp 27635 27636 27937
intro 27938
imp 219 89
spec 589 1 3067
spec 588 5 27941
mp 27940 27942 3067
mp 201 27939 27943
intro 27944
dne 27945
intro 27946
intro 27947
intro 27948
gen 27949
gen 27950
gen 27951
gen 27952
gen 27953
gen 27954
mp 612 27629 27955
intro 27956
imp 4539 89
spec 224 5 12638
mp 219 27959 19428
imp 1052 136
spec 125 5 3067
spec 27961 1 27962
subst 4539 1 5 3067 4541
mp 119 27963 27964
mp 123 3067 27965
intro 27966
mp 27958 27960 27967
intro 27968
gen 27969
gen 27970
mp 590 27957 27971
intro 27972
+ 5 347
= 27974 142
spec 2411 347 3067
* 5 458
+ 17 27977
= 27978 1
spec 4449 347 4450
subst 27979 348 142 27417 27980
mp 27975 27976 27981
intro 27982
mp 2413 3067 27983
intro 27984
gen 27985
mp 351 27412 27986
intro 27987
dne 27988
intro 27989
gen 27990
gen 27991
gen 27992
gen 27993
mp 587 27973 27994
intro 27995
* 5601 1
* 2593 17
s 27998
= 27997 27999
imp 28000 89
all 28001
imp 28002 89
imp 1006 28003
all 28004
imp 28005 89
all 28006
imp 219 398
imp 259 28008
all 28009
* 6 542
s 28011
* 28012 1
* 2608 17
s 28014
= 28013 28015
imp 28016 89
all 28017
imp 28018 89
imp 453 28019
all 28020
imp 28021 89
all 28022
imp 28023 89
imp 28010 28024
imp 389 28025
spec 472 17 3067
spec 28026 5 28027
mp 523 28028 3067
mp 530 28029 3067
+ 2598 127
= 5 28031
imp 28032 89
all 28033
imp 28034 89
imp 28035 89
imp 27292 28036
imp 28037 89
imp 729 26574
imp 713 28039
all 28040
all 28041
imp 28042 89
imp 28038 28043
imp 28044 89
imp 28045 89
all 28046
imp 28047 89
s 27414
* 457 394
+ 28050 17
* 28049 28051
+ 394 28052
= 28053 492
imp 28054 89
all 28055
imp 28056 89
imp 28057 89
imp 490 28058
imp 28059 89
* 6122 127
s 28061
* 6121 549
+ 28063 142
* 28062 28064
+ 549 28065
= 28066 551
imp 28067 89
all 28068
imp 28069 89
imp 28070 89
imp 548 28071
imp 28072 89
imp 558 28073
imp 541 28074
all 28075
all 28076
imp 28077 89
imp 28060 28078
imp 28079 89
s 338
* 332 142
+ 28082 5
* 28081 28083
+ 142 28084
spec 28046 28085 3067
= 25 457
imp 28087 89
all 28088
imp 28089 89
imp 136 10323
spec 190 5 3067
spec 28091 332 28092
imp 4229 136
imp 24367 28094
spec 5915 127 5916
spec 28095 332 28096
mp 20262 28097 3067
= 1838 2555
imp 28099 89
all 28100
imp 28101 89
imp 4290 4229
imp 28102 28103
spec 12123 4236 12124
spec 28104 332 28105
= 127 4236
spec 25762 4236 25763
= 1 1933
spec 56 127 3067
refl 4236
law 28111
subst 28109 4236 127 28110 28112
mp 28107 28108 28113
mp 4249 28106 28114
= 4282 598
imp 28116 89
all 28117
imp 28118 89
imp 4229 28119
imp 4319 28120
= 246 593
imp 28122 89
all 28123
imp 28124 89
= 4320 1651
imp 28126 89
all 28127
imp 28128 89
imp 123 28129
imp 28125 28130
all 28131
spec 4335 183 4336
spec 28132 127 28133
spec 28121 127 28134
mp 4308 28135 4644
mp 5971 28136 6555
mp 4279 28115 28137
mp 4214 28098 28138
mp 28090 28093 28139
mp 490 3067 28140
* 1 28083
+ 28142 142
* 28143 333
+ 28144 5
= 28085 28145
spec 28055 28143 3067
s 500
* 28148 28051
+ 394 28149
* 1 28051
+ 28151 394
* 28152 458
+ 28153 17
= 28150 28154
s 27293
* 2592 542
+ 28157 5
* 28156 28158
+ 542 28159
* 1 28158
+ 28161 542
* 28162 2593
+ 28163 5
= 28160 28164
all 28165
s 27312
+ 6992 5
* 28167 28168
+ 17 28169
* 1 28168
+ 28171 17
* 28172 6122
+ 28173 5
= 28170 28174
all 28175
all 28176
spec 485 332 3067
spec 28177 142 28178
spec 28166 5 28179
spec 28155 1 28180
mp 28146 28147 28181
intro 28182
mp 28057 28141 28183
intro 28184
mp 28060 3067 28185
= 4703 28065
imp 28187 89
all 28188
imp 28189 89
= 2432 5
imp 28191 89
all 28192
imp 28193 89
+ 720 5
= 28195 1981
imp 28196 89
all 28197
imp 28198 89
imp 28199 89
imp 1979 28200
imp 28201 89
imp 28194 28202
imp 1988 28203
+ 28157 127
* 27999 28205
= 184 5505
imp 28207 89
all 28208
imp 28209 89
+ 6838 17
= 1524 28211
imp 28212 89
all 28213
imp 28214 89
imp 28215 89
imp 28210 28216
imp 28217 89
= 5508 5
imp 28219 89
all 28220
imp 28221 89
+ 1524 5
= 28223 28211
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
imp 28210 28228
imp 28229 89
imp 28222 28230
imp 28218 28231
all 28232
= 5631 5
imp 28234 89
all 28235
imp 28236 89
+ 2265 5
= 28238 15295
imp 28239 89
all 28240
imp 28241 89
imp 28242 89
imp 15294 28243
imp 28244 89
imp 28237 28245
imp 15302 28246
all 28247
all 28248
+ 2272 5
= 28250 492
imp 28251 89
all 28252
imp 28253 89
imp 28254 89
imp 490 28255
imp 28256 89
imp 504 28257
imp 15313 28258
all 28259
all 28260
all 28261
spec 518 542 3067
spec 28262 394 28263
spec 28249 5 28264
spec 28233 1 28265
spec 28204 28206 28266
mp 558 28267 3067
= 4703 28062
imp 28269 89
all 28270
imp 28271 89
* 2791 142
s 28273
= 2432 28274
imp 28275 89
all 28276
imp 28277 89
* 28274 5
= 2432 28279
imp 28280 89
all 28281
imp 28282 89
imp 28278 28283
= 5508 17
imp 28285 89
all 28286
imp 28287 89
= 5508 69
imp 28289 89
all 28290
imp 28291 89
imp 28288 28292
all 28293
spec 279 5601 3067
spec 28294 27999 28295
spec 28284 28205 28296
* 1906 1
= 28298 28274
imp 28299 89
all 28300
imp 28301 89
imp 1992 28302
spec 28303 5 3067
mp 541 28304 3067
mp 28272 28297 28305
mp 28190 28268 28306
intro 28307
intro 28308
gen 28309
gen 28310
mp 28077 28186 28311
intro 28312
mp 28080 28086 28313
intro 28314
mp 28048 3067 28315
intro 28316
gen 28317
mp 28007 28030 28318
intro 28319
dne 28320
intro 28321
intro 28322
intro 28323
gen 28324
gen 28325
gen 28326
gen 28327
mp 582 27996 28328
intro 28329
mp 490 3067 3067
intro 28331
intro 28332
mp 498 3067 28333
intro 28334
dne 28335
mp 490 3067 28336
mp 496 3067 3067
intro 28338
intro 28339
mp 498 3067 28340
intro 28341
dne 28342
= 5996 28031
imp 28344 89
all 28345
imp 28346 89
= 27293 17
imp 28348 89
all 28349
+ 6127 142
= 16331 28351
imp 28352 89
all 28353
imp 28354 89
* 8 2593
+ 28356 127
= 5996 28357
spec 28353 8 3067
* 18 6122
+ 28360 142
= 4389 28361
+ 15385 127
subst 21671 542 28363 3067 21673
* 17 6122
+ 28365 142
+ 28366 1
= 28367 28361
* 6122 5
= 1 28369
refl 27293
law 28371
subst 28370 27293 17 3067 28372
subst 843 17 27293 28373 15568
+ 28366 28369
= 28375 1
* 1 6986
+ 6988 127
+ 6987 28378
+ 5 28379
+ 7104 28380
+ 28377 28381
+ 1 28382
= 1 28361
= 28361 1
+ 7104 6990
+ 28377 28386
+ 1 28387
+ 28388 127
* 5 6999
+ 10868 7223
+ 28390 28391
+ 5 28392
+ 28393 142
= 28394 1
+ 28387 127
+ 1 28396
+ 28392 142
+ 5 28398
= 28399 8
= 28398 1
+ 28386 127
+ 28377 28402
+ 28391 142
+ 28390 28404
+ 28390 1
= 28405 28406
= 28404 1
+ 6990 127
+ 7104 28409
+ 7223 142
+ 10868 28411
= 28412 10873
= 28411 1
+ 6989 127
+ 5 28415
+ 7002 142
+ 17 28417
= 28418 25
spec 7043 127 7049
refl 28416
law 28421
subst 28419 28415 28379 28420 28422
spec 7264 127 7268
subst 28414 28416 28380 28423 28424
refl 28410
law 28426
subst 28413 28409 28380 28425 28427
+ 28391 1
+ 10868 7262
= 28429 28430
spec 10936 6990 10937
spec 28431 127 28432
subst 28408 28410 28381 28428 28433
refl 28403
law 28435
subst 28407 28402 28381 28434 28436
+ 28392 1
+ 28390 28429
= 28438 28439
* 17 7018
+ 28441 5
+ 28442 1
+ 28441 8
= 28443 28444
all 28445
spec 23 28377 3067
spec 28446 28386 28447
spec 28440 127 28448
subst 28401 28403 28382 28437 28449
refl 28397
law 28451
subst 28400 28396 28382 28450 28452
+ 28393 1
+ 5 28438
= 28454 28455
spec 22 28387 3406
spec 28456 127 28457
subst 28395 28397 28383 28453 28458
= 28361 3545
= 28360 1
* 13 7274
* 5824 7276
= 28463 1
+ 28377 7104
+ 1 28465
+ 28466 6990
+ 28390 10868
+ 5 28468
+ 28469 7223
= 28470 1
+ 28465 6990
+ 1 28472
+ 28468 7223
+ 5 28474
= 28475 8
+ 28468 1
+ 28390 10873
= 28477 28478
spec 28446 7104 28447
spec 28479 6990 28480
refl 28473
law 28482
subst 28476 28472 28387 28481 28483
+ 28469 1
+ 5 28477
= 28485 28486
spec 22 28465 3406
spec 28487 6990 28488
subst 28471 28473 28388 28484 28489
* 1 7274
* 5 7274
+ 28491 28492
* 5 7276
* 17 7276
+ 28494 28495
= 28496 1
+ 28466 28492
+ 28469 28495
= 28499 28485
= 28495 1
* 5 7065
+ 3421 28502
* 17 7067
+ 19671 28504
= 28505 1
+ 5 28502
+ 17 28504
= 28508 25
* 17 7308
+ 7000 70
= 28510 28511
* 127 8
+ 163 268
= 28513 28514
all 28515
spec 74 5 3067
spec 28516 6986 28517
spec 28512 394 28518
refl 28507
law 28520
subst 28509 28502 6989 28519 28521
+ 1 28504
= 28505 28523
refl 28503
law 28525
subst 28524 3421 5 22476 28526
subst 28506 28507 6990 28522 28527
* 17 246
+ 19671 70
= 28529 28530
spec 28516 51 28517
spec 28531 7065 28532
subst 28501 28503 6990 28528 28533
refl 28498
law 28535
subst 28500 28492 6990 28534 28536
+ 1 28495
= 28496 28538
= 28494 1
* 1 7065
+ 52 28541
* 5 7067
+ 3421 28543
= 28544 1
+ 1 28541
+ 5 28543
= 28547 8
* 5 7308
+ 28390 59
= 28549 28550
spec 73 6986 3432
spec 28551 394 28552
refl 28546
law 28554
subst 28548 28541 28465 28553 28555
+ 1 28543
= 28544 28557
refl 28542
law 28559
subst 28558 52 1 3440 28560
subst 28545 28546 28466 28556 28561
spec 3447 7065 3448
subst 28540 28542 28466 28562 28563
refl 28493
law 28565
subst 28539 28491 28466 28564 28566
subst 28497 28498 28467 28537 28567
* 5824 1
+ 59 70
= 28569 28570
spec 79 5 19328
spec 28571 7274 28572
subst 28464 28493 28467 28568 28573
subst 28464 28467 28388 28490 28574
* 13 2593
* 5824 6122
= 28577 28569
refl 28576
law 28579
subst 28578 2593 7274 7360 28580
= 28360 6127
refl 28356
law 28583
subst 28582 8 13 25656 28584
subst 28461 28576 28462 28581 28585
subst 28461 28462 28388 28575 28586
refl 28357
law 28588
subst 28460 28356 28388 28587 28589
subst 28385 28389 28383 28459 28590
subst 28384 28357 28383 28591 28589
+ 28380 28466
+ 7001 142
+ 7000 28594
+ 17 28595
+ 28596 28469
= 28597 1
+ 7104 28379
+ 28377 28599
+ 1 28600
+ 5 28601
+ 10868 28595
+ 28390 28603
+ 5 28604
+ 17 28605
= 28606 1
+ 5 28600
+ 1 28608
+ 17 28604
+ 5 28610
= 28611 8
= 28610 1
+ 5 28599
+ 28377 28614
+ 17 28603
+ 28390 28616
= 28617 28406
+ 17 10873
+ 10868 25
= 28619 28620
spec 7230 7104 7231
spec 28621 28379 28622
refl 28615
law 28624
subst 28618 28614 28381 28623 28625
+ 17 28406
+ 28390 25
= 28627 28628
spec 7230 28377 7231
spec 28629 28599 28630
subst 28613 28615 28382 28626 28631
refl 28609
law 28633
subst 28612 28608 28382 28632 28634
spec 32 28600 7232
subst 28607 28609 28383 28635 28636
+ 28379 28466
+ 5 28638
+ 28595 28469
+ 17 28640
= 28641 25
= 28640 1
+ 7104 28378
+ 28377 28644
+ 1 28645
+ 6987 28646
+ 10868 28594
+ 28390 28648
+ 5 28649
+ 7000 28650
= 28651 1
+ 6987 28645
+ 1 28653
+ 7000 28649
+ 5 28655
= 28656 8
= 28655 1
+ 6987 28644
+ 28377 28659
+ 7000 28648
+ 28390 28661
= 28662 28406
+ 7000 10873
+ 10868 7015
= 28664 28665
spec 7024 7104 7025
spec 28666 28378 28667
refl 28660
law 28669
subst 28663 28659 28599 28668 28670
+ 7000 28406
+ 28390 7015
= 28672 28673
spec 7024 28377 7025
spec 28674 28644 28675
subst 28658 28660 28600 28671 28676
refl 28654
law 28678
subst 28657 28653 28600 28677 28679
spec 7244 28645 7245
subst 28652 28654 28601 28680 28681
+ 28378 28466
+ 6987 28683
+ 28594 28469
+ 7000 28685
= 28686 7015
= 28685 1
+ 28377 10871
+ 1 28689
+ 6988 28690
+ 28390 10919
+ 5 28692
+ 7001 28693
= 28694 1
+ 6988 28689
+ 1 28696
+ 7001 28692
+ 5 28698
= 28699 8
= 28698 1
+ 6988 10871
+ 28377 28702
+ 7001 10919
+ 28390 28704
= 28705 28406
+ 7001 10873
+ 10868 7033
= 28707 28708
+ 10974 1
+ 5 28710
= 10977 28711
all 28712
spec 34 6988 3067
spec 28713 7104 28714
spec 28709 127 28715
refl 28703
law 28717
subst 28706 28702 28644 28716 28718
+ 7001 28406
+ 28390 7033
= 28720 28721
spec 28713 28377 28714
spec 28722 10871 28723
subst 28701 28703 28645 28719 28724
refl 28697
law 28726
subst 28700 28696 28645 28725 28727
spec 28713 1 28714
spec 8718 28689 28729
subst 28695 28697 28646 28728 28730
+ 127 28466
+ 6988 28732
+ 142 28469
+ 7001 28734
= 28735 7033
= 28734 1
+ 127 28465
+ 1 28738
+ 142 28468
+ 5 28740
= 28741 8
= 28740 1
+ 28377 10884
+ 28390 10886
= 28745 28406
refl 28744
law 28747
subst 28746 10884 10871 10889 28748
+ 142 28406
+ 28390 143
= 28750 28751
spec 16956 28377 16957
spec 28752 7104 28753
subst 28743 28744 28689 28749 28754
refl 28739
law 28756
subst 28742 28738 28689 28755 28757
spec 16956 1 16957
spec 10879 28465 28759
subst 28737 28739 28690 28758 28760
refl 28733
law 28762
subst 28736 28732 28690 28761 28763
+ 28594 1
+ 7001 143
= 28765 28766
spec 10979 127 10980
spec 28767 28466 28768
subst 28688 28733 28691 28764 28769
subst 28688 28691 28646 28731 28770
refl 28684
law 28772
subst 28687 28683 28646 28771 28773
+ 28595 1
+ 7000 28765
= 28775 28776
spec 7047 28378 7048
spec 28777 28466 28778
subst 28643 28684 28647 28774 28779
subst 28643 28647 28601 28682 28780
refl 28639
law 28782
subst 28642 28638 28601 28781 28783
+ 28596 1
+ 17 28775
= 28785 28786
spec 7266 28379 7267
spec 28787 28466 28788
subst 28598 28639 28602 28784 28789
subst 28598 28602 28383 28637 28790
+ 28380 27293
+ 28596 28369
= 28793 28785
= 28369 1
* 7274 1
* 7276 5
= 28797 1
* 7065 1
+ 55 28799
* 7067 5
+ 1464 28801
= 28802 1
+ 1 28799
+ 5 28801
= 28805 8
= 28801 1
+ 20076 914
* 6999 5
+ 28809 1148
= 28810 1
+ 28377 914
+ 28390 1148
= 28813 28406
refl 28812
law 28815
subst 28814 914 7104 10905 28816
= 28810 10909
= 28809 1
* 142 7104
* 394 10868
= 28821 1
* 3635 394
* 6988 1
* 5 914
= 28824 28825
spec 85 142 3629
spec 28826 394 28827
* 751 394
* 912 542
= 28830 3363
refl 28829
law 28832
subst 28831 751 3635 8696 28833
= 1 28830
spec 7118 1 7119
spec 3648 394 28836
subst 28835 28829 28820 28837 28833
subst 28822 28829 28823 28834 28838
subst 28822 28823 28377 28828 28839
* 394 1148
= 28841 914
refl 20077
law 28843
subst 28842 914 7104 10905 28844
spec 7133 1 7134
subst 28819 20077 28820 28845 28846
subst 28819 28820 28377 28840 28847
refl 28808
law 28849
subst 28818 20076 28377 28848 28850
subst 28811 28812 28465 28817 28851
spec 7144 1 7152
subst 28807 28808 28465 28852 28853
refl 28804
law 28855
subst 28806 28799 28465 28854 28856
+ 1 28801
= 28802 28858
refl 28800
law 28860
subst 28859 55 1 3690 28861
subst 28803 28804 28466 28857 28862
spec 7297 1 7298
subst 28798 28800 28466 28863 28864
= 28369 64
subst 28866 2593 7274 7360 28372
subst 28795 28796 28466 28865 28867
refl 28792
law 28869
subst 28794 27293 28466 28868 28870
+ 1 28369
= 28375 28872
= 28366 1
= 28366 3545
= 28365 1
= 28365 70
refl 15385
law 28878
subst 28877 2593 7274 7360 28879
subst 28876 28492 6990 28534 28880
refl 28363
law 28882
subst 28875 15385 6990 28881 28883
subst 28874 28409 28380 28425 28884
+ 28363 27293
refl 28886
law 28887
subst 28873 28363 28380 28885 28888
subst 28376 28792 28593 28871 28889
subst 28376 28593 28383 28791 28890
subst 28376 28383 28357 28592 28891
subst 28368 27293 17 28374 28892
subst 28362 28363 542 28364 28893
mp 28358 28359 28894
intro 28895
mp 28355 3067 28896
intro 28897
gen 28898
mp 28350 3067 28899
intro 28900
dne 28901
mp 28347 3067 28902
intro 28903
gen 28904
mp 495 28343 28905
intro 28906
dne 28907
mp 509 28337 28908
intro 28909
intro 28910
intro 28911
gen 28912
gen 28913
gen 28914
gen 28915
gen 28916
mp 519 28330 28917
intro 28918
* 696 748
+ 127 28920
= 28921 1
* 1 13286
* 127 127
* 17 28924
* 1 28925
+ 17 1191
+ 5 28927
+ 28926 28928
+ 20126 28929
+ 28923 28930
+ 64 28931
* 5 748
+ 28933 127
* 28934 591
+ 28935 17
= 1 28936
= 28936 1
+ 28926 28927
+ 20126 28939
+ 28923 28940
+ 64 28941
+ 28942 5
* 5 1189
* 142 142
* 127 28945
* 5 28946
+ 127 4376
+ 28947 28948
+ 13387 28949
+ 28944 28950
+ 4361 28951
+ 28952 17
= 28953 1
+ 28941 5
+ 64 28955
+ 28951 17
+ 4361 28957
= 28958 13922
= 28957 1
+ 28940 5
+ 28923 28961
+ 28950 17
+ 28944 28963
+ 28944 1
= 28964 28965
= 28963 1
+ 28939 5
+ 20126 28968
+ 28949 17
+ 13387 28970
+ 13387 1
= 28971 28972
= 28970 1
+ 28927 5
+ 28926 28975
+ 28948 17
+ 28947 28977
+ 28947 1
= 28978 28979
= 28977 1
+ 17 26310
+ 127 25
+ 17 128
= 28983 28984
spec 10880 5 10881
spec 28985 1191 28986
+ 17 21976
+ 4376 17
+ 127 28989
= 28990 128
spec 21186 5 21187
refl 28988
law 28993
subst 28991 21976 26310 28992 28994
+ 28948 1
+ 127 4378
= 28996 28997
spec 10897 1191 10898
spec 28998 5 28999
subst 28981 28988 28982 28995 29000
subst 28981 28982 28928 28987 29001
refl 28976
law 29003
subst 28980 28975 28928 29002 29004
+ 28949 1
+ 28947 28996
= 29006 29007
* 394 394
* 142 29009
* 17 29010
+ 29011 5
+ 29012 1
+ 29011 8
= 29013 29014
all 29015
spec 23 28926 3067
spec 29016 28927 29017
spec 29008 5 29018
subst 28974 28976 28929 29005 29019
refl 28969
law 29021
subst 28973 28968 28929 29020 29022
+ 28950 1
+ 13387 29006
= 29024 29025
+ 20913 5
+ 29027 1
+ 20913 8
= 29028 29029
all 29030
spec 23 20126 3067
spec 29031 28939 29032
spec 29026 5 29033
subst 28967 28969 28930 29023 29034
refl 28962
law 29036
subst 28966 28961 28930 29035 29037
+ 28951 1
+ 28944 29024
= 29039 29040
* 17 13283
+ 29042 5
+ 29043 1
+ 29042 8
= 29044 29045
all 29046
spec 23 28923 3067
spec 29047 28940 29048
spec 29041 5 29049
subst 28960 28962 28931 29038 29050
refl 28956
law 29052
subst 28959 28955 28931 29051 29053
+ 28952 1
+ 4361 29039
= 29055 29056
spec 21980 28941 21981
spec 29057 5 29058
subst 28954 28956 28932 29054 29059
= 28936 42
= 28935 1
+ 20126 17
+ 64 29063
* 29064 3513
+ 13387 127
+ 4361 29066
* 29067 3515
= 29068 1
+ 64 28923
+ 29070 28940
+ 4361 28944
+ 29072 1
+ 4361 28965
= 29073 29074
spec 21980 28923 21981
spec 29075 28940 29076
* 64 3513
* 29063 3513
+ 29078 29079
* 4361 3515
* 29066 3515
+ 29081 29082
= 29083 1
+ 29070 29079
+ 29072 29082
= 29086 29073
= 29082 1
+ 20126 28926
+ 29089 28927
+ 13387 28947
+ 29091 1
+ 13387 28979
= 29092 29093
spec 29031 28926 29032
spec 29094 28927 29095
* 20126 3513
* 17 3513
+ 29097 29098
* 13387 3515
* 127 3515
+ 29100 29101
= 29102 1
+ 29089 29098
+ 29091 29101
= 29105 29092
= 29101 1
+ 19671 1191
+ 22343 4376
= 29109 21185
refl 29108
law 29111
subst 29110 19671 17 19672 29112
* 127 246
+ 22343 268
= 29114 29115
spec 21459 51 21460
spec 29116 127 29117
subst 29107 29108 28927 29113 29118
refl 29104
law 29120
subst 29106 29098 28927 29119 29121
+ 1 29101
= 29102 29123
= 29100 1
* 20126 51
* 20126 127
+ 29126 29127
* 13387 51
* 13387 142
+ 29129 29130
= 29131 1
+ 20126 29127
+ 13387 29130
= 29134 28972
= 29130 1
* 1191 127
* 1 29137
* 4376 142
* 5 29139
= 29140 59
spec 20181 127 20182
refl 29138
law 29143
subst 29141 29137 28925 29142 29144
* 13387 1
* 5 20179
= 29146 29147
spec 85 1191 3629
spec 29148 127 29149
subst 29136 29138 28926 29145 29150
refl 29133
law 29152
subst 29135 29127 28926 29151 29153
+ 1 29130
= 29131 29155
spec 53 20126 3067
refl 29128
law 29158
subst 29156 29126 20126 29157 29159
subst 29132 29133 29089 29154 29160
* 13387 246
+ 29129 29146
= 29162 29163
* 20913 8
* 20913 5
* 20913 1
+ 29166 29167
= 29165 29168
all 29169
spec 74 20126 3067
spec 29170 51 29171
spec 29164 127 29172
subst 29125 29128 29089 29161 29173
refl 29099
law 29175
subst 29124 29097 29089 29174 29176
subst 29103 29104 29090 29122 29177
* 29066 1
+ 29146 268
= 29179 29180
* 29027 1
+ 29167 59
= 29182 29183
all 29184
spec 80 20126 3067
spec 29185 17 29186
spec 29181 3513 29187
subst 29088 29099 29090 29178 29188
subst 29088 29090 28940 29096 29189
refl 29085
law 29191
subst 29087 29079 28940 29190 29192
+ 1 29082
= 29083 29194
= 29081 1
* 64 51
* 64 127
+ 29197 29198
* 4361 51
* 4361 142
+ 29200 29201
= 29202 1
+ 64 29198
+ 4361 29201
= 29205 13922
* 4361 1
* 5 70
= 29207 29208
spec 85 5 3629
spec 29209 127 29210
refl 29204
law 29212
subst 29206 29198 28923 29211 29213
+ 1 29201
= 29202 29215
spec 53 64 3067
refl 29199
law 29218
subst 29216 29197 64 29217 29219
subst 29203 29204 29070 29214 29220
* 4361 246
+ 29200 29207
= 29222 29223
* 1191 8
* 1191 5
+ 29226 20153
= 29225 29227
all 29228
spec 74 64 3067
spec 29229 51 29230
spec 29224 127 29231
subst 29196 29199 29070 29221 29232
refl 29080
law 29234
subst 29195 29078 29070 29233 29235
subst 29084 29085 29071 29193 29236
* 29067 1
+ 29207 29179
= 29238 29239
* 21976 1
+ 20153 59
= 29241 29242
all 29243
spec 80 64 3067
spec 29244 29063 29245
spec 29240 3513 29246
subst 29069 29080 29071 29237 29247
subst 29069 29071 28942 29077 29248
* 29064 313
* 29067 591
= 29251 29238
refl 29250
law 29253
subst 29252 313 3513 3568 29254
* 1 591
= 28935 29256
= 28934 1
+ 64 20126
+ 29259 17
+ 4361 13387
+ 29261 1
+ 4361 28972
= 29262 29263
spec 21980 20126 21981
spec 29264 17 29265
= 28934 4389
= 28933 1
* 1 26310
spec 21841 1191 21842
= 28933 59
= 748 1
= 748 42
refl 475
law 29274
subst 29273 378 1191 13160 29275
subst 29272 21976 26310 28992 29276
refl 478
law 29278
subst 29271 475 26310 29277 29279
subst 29268 29269 29259 29270 29280
refl 479
law 29282
subst 29267 478 29259 29281 29283
subst 29258 29260 29064 29266 29284
refl 480
law 29286
subst 29257 479 29064 29285 29287
subst 29062 29250 29065 29255 29288
subst 29062 29065 28942 29249 29289
refl 481
law 29291
subst 29061 480 28942 29290 29292
subst 28938 28943 28932 29060 29293
subst 28937 481 28932 29294 29292
+ 28926 26310
+ 20126 29296
+ 28923 29297
+ 64 29298
+ 17 29299
+ 17 4376
+ 28947 29301
+ 13387 29302
+ 28944 29303
+ 4361 29304
+ 127 29305
= 29306 1
+ 17 29298
+ 64 29308
+ 127 29304
+ 4361 29310
= 29311 13922
= 29310 1
+ 17 29297
+ 28923 29314
+ 127 29303
+ 28944 29316
= 29317 28965
= 29316 1
+ 17 29296
+ 20126 29320
+ 127 29302
+ 13387 29322
= 29323 28972
= 29322 1
+ 28926 28982
+ 127 29301
+ 28947 29327
= 29328 28979
refl 29326
law 29330
subst 29329 28982 28928 28987 29331
+ 127 28979
+ 28947 128
= 29333 29334
spec 10880 28926 10881
spec 29335 26310 29336
subst 29325 29326 28929 29332 29337
refl 29321
law 29339
subst 29324 29320 28929 29338 29340
+ 127 28972
+ 13387 128
= 29342 29343
spec 10880 20126 10881
spec 29344 29296 29345
subst 29319 29321 28930 29341 29346
refl 29315
law 29348
subst 29318 29314 28930 29347 29349
+ 127 28965
+ 28944 128
= 29351 29352
spec 10880 28923 10881
spec 29353 29297 29354
subst 29313 29315 28931 29350 29355
refl 29309
law 29357
subst 29312 29308 28931 29356 29358
+ 127 13922
+ 4361 128
= 29360 29361
spec 10880 64 10881
spec 29362 29298 29363
subst 29307 29309 28932 29359 29364
= 28921 128
= 28920 1
+ 1 3623
+ 51 29368
* 29369 26310
+ 5 3625
+ 51 29371
* 29372 29301
= 29373 1
+ 28923 29089
+ 64 29375
+ 26310 29376
+ 28944 29091
+ 4361 29378
+ 29301 29379
= 29380 1
+ 28926 1191
+ 20126 29382
+ 28923 29383
+ 64 29384
+ 5 29385
+ 28947 4376
+ 13387 29387
+ 28944 29388
+ 4361 29389
+ 17 29390
= 29391 1
+ 5 29384
+ 64 29393
+ 17 29389
+ 4361 29395
= 29396 13922
= 29395 1
+ 5 29383
+ 28923 29399
+ 17 29388
+ 28944 29401
= 29402 28965
= 29401 1
+ 5 29382
+ 20126 29405
+ 17 29387
+ 13387 29407
= 29408 28972
+ 17 28979
+ 28947 25
= 29410 29411
spec 7230 28926 7231
spec 29412 1191 29413
refl 29406
law 29415
subst 29409 29405 29296 29414 29416
+ 17 28972
+ 13387 25
= 29418 29419
spec 7230 20126 7231
spec 29420 29382 29421
subst 29404 29406 29297 29417 29422
refl 29400
law 29424
subst 29403 29399 29297 29423 29425
+ 17 28965
+ 28944 25
= 29427 29428
spec 7230 28923 7231
spec 29429 29383 29430
subst 29398 29400 29298 29426 29431
refl 29394
law 29433
subst 29397 29393 29298 29432 29434
spec 21783 29384 21784
subst 29392 29394 29299 29435 29436
+ 1191 29376
+ 5 29438
+ 4376 29379
+ 17 29440
= 29441 25
= 29440 1
+ 1191 29375
+ 64 29444
+ 4376 29378
+ 4361 29446
= 29447 13922
= 29446 1
+ 1191 29089
+ 28923 29450
+ 4376 29091
+ 28944 29452
= 29453 28965
= 29452 1
+ 1191 28926
+ 20126 29456
+ 4376 28947
+ 13387 29458
= 29459 28972
spec 21186 28926 21187
refl 29457
law 29462
subst 29460 29456 29382 29461 29463
+ 4376 28972
+ 13387 4378
= 29465 29466
+ 6986 8
+ 5 23766
= 29468 29469
all 29470
spec 34 1191 3067
spec 29471 20126 29472
spec 29467 28926 29473
subst 29455 29457 29383 29464 29474
refl 29451
law 29476
subst 29454 29450 29383 29475 29477
+ 4376 28965
+ 28944 4378
= 29479 29480
spec 29471 28923 29472
spec 29481 29089 29482
subst 29449 29451 29384 29478 29483
refl 29445
law 29485
subst 29448 29444 29384 29484 29486
+ 4376 13922
+ 4361 4378
= 29488 29489
spec 29471 64 29472
spec 29490 29375 29491
subst 29443 29445 29385 29487 29492
refl 29439
law 29494
subst 29442 29438 29385 29493 29495
+ 29301 1
+ 17 4378
= 29497 29498
spec 7266 1191 7267
spec 29499 29376 29500
subst 29381 29439 29386 29496 29501
subst 29381 29386 29299 29437 29502
* 51 26310
* 29368 26310
+ 29504 29505
* 51 29301
* 29371 29301
+ 29507 29508
= 29509 1
+ 26310 29505
+ 29301 29508
= 29512 29497
= 29508 1
+ 28923 28926
+ 29259 29515
+ 28944 28947
+ 29261 29517
= 29518 1
+ 20126 29515
+ 64 29520
+ 13387 29517
+ 4361 29522
= 29523 13922
+ 13387 28965
+ 28944 28972
= 29525 29526
+ 20913 1
+ 5 29528
= 29029 29529
all 29530
spec 34 20126 3067
spec 29531 28923 29532
spec 29527 28926 29533
refl 29521
law 29535
subst 29524 29520 29375 29534 29536
spec 29264 29515 29265
subst 29519 29521 29376 29537 29538
* 3623 26310
+ 29269 29540
* 5 29301
* 3625 29301
+ 29542 29543
= 29544 1
+ 29259 29540
+ 29261 29543
= 29547 29262
= 29543 1
* 3623 5
* 3623 1191
+ 29550 29551
* 3625 17
* 3625 4376
+ 29553 29554
= 29555 1
+ 28923 29551
+ 28944 29554
= 29558 28965
= 29554 1
* 127 1191
* 1 29561
* 142 4376
* 5 29563
= 29564 59
= 29563 1
* 378 127
* 747 142
= 29568 3635
refl 29567
law 29570
subst 29569 378 1191 13160 29571
= 1 29568
* 142 268
= 12821 29574
spec 3649 17 3650
spec 29575 127 29576
subst 29573 29567 29561 29577 29571
subst 29566 29567 29137 29572 29578
subst 29566 29137 28925 29142 29579
refl 29562
law 29581
subst 29565 29561 28925 29580 29582
spec 3628 1191 3630
subst 29560 29562 28926 29583 29584
refl 29557
law 29586
subst 29559 29551 28926 29585 29587
+ 1 29554
= 29555 29589
= 29553 1
* 1 163
* 5 161
= 29593 59
refl 29592
law 29595
subst 29594 163 13286 13323 29596
spec 3628 5 3630
subst 29591 29592 28923 29597 29598
refl 29552
law 29600
subst 29590 29550 28923 29599 29601
subst 29556 29557 29515 29588 29602
* 3625 25
+ 29553 3626
= 29604 29605
* 1336 8
* 1336 5
+ 29608 7091
= 29607 29609
all 29610
spec 74 3623 3067
spec 29611 5 29612
spec 29606 1191 29613
subst 29549 29552 29515 29603 29614
refl 29546
law 29616
subst 29548 29540 29515 29615 29617
+ 1 29543
= 29544 29619
refl 29541
law 29621
subst 29620 29269 29259 29270 29622
subst 29545 29546 29516 29618 29623
* 29371 1
+ 59 3626
= 29625 29626
spec 79 3623 19328
spec 29627 26310 29628
subst 29514 29541 29516 29624 29629
subst 29514 29516 29376 29539 29630
refl 29511
law 29632
subst 29513 29505 29376 29631 29633
+ 1 29508
= 29509 29635
= 29507 1
* 51 1191
+ 1464 29638
* 51 4376
+ 4257 29640
= 29641 1
+ 5 29638
+ 17 29640
= 29644 25
spec 56 1191 3067
refl 29643
law 29647
subst 29645 29638 1191 29646 29648
+ 1 29640
= 29641 29650
refl 29639
law 29652
subst 29651 1464 5 7290 29653
subst 29642 29643 26310 29649 29654
spec 21870 1191 21876
subst 29637 29639 26310 29655 29656
refl 29506
law 29658
subst 29636 29504 26310 29657 29659
subst 29510 29511 29377 29634 29660
* 29372 1
+ 55 29625
= 29662 29663
spec 3535 29368 3536
spec 29664 26310 29665
subst 29374 29506 29377 29661 29666
subst 29374 29377 29299 29503 29667
* 29369 475
* 29372 748
= 29670 29662
refl 29669
law 29672
subst 29671 475 26310 29277 29673
* 1 748
= 28920 29675
= 696 1
+ 29368 51
+ 29371 51
= 29679 1
+ 51 3623
+ 1 29681
spec 16075 3623 16077
+ 1 19343
+ 3625 51
+ 5 29685
= 29686 8
+ 3625 1
+ 1 3625
= 29688 29689
spec 15 3623 3067
spec 29690 51 29691
refl 29684
law 29693
subst 29687 19343 29681 29692 29694
+ 29371 1
+ 5 29688
= 29696 29697
spec 22 3623 3406
spec 29698 51 29699
subst 29680 29684 29682 29695 29700
subst 29680 29682 29369 29683 29701
s 29368
= 1 29679
+ 29368 0
s 29705
+ 29371 0
s 29707
= 29708 208
add0 29368
law 29710
refl 29706
law 29712
subst 29709 29705 29368 29711 29713
addS 29368 0
law 29715
subst 29680 29706 29703 29714 29716
refl 29678
law 29718
subst 29704 29678 29703 29717 29719
= 696 208
= 598 1
* 3513 1
* 3515 5
= 29724 1
+ 55 268
+ 1464 749
= 29727 1
+ 1 268
+ 5 749
= 29730 8
refl 29729
law 29732
subst 29731 268 3623 3638 29733
+ 1 749
= 29727 29735
refl 29726
law 29737
subst 29736 55 1 3690 29738
subst 29728 29729 29368 29734 29739
spec 3530 1 3537
subst 29725 29726 29368 29740 29741
= 598 64
refl 318
law 29744
subst 29743 313 3513 3568 29745
subst 29722 29723 29368 29742 29746
refl 474
law 29748
subst 29721 318 29368 29747 29749
subst 29677 29703 29678 29720 29750
subst 29677 29678 29369 29702 29751
refl 476
law 29753
subst 29676 474 29369 29752 29754
subst 29367 29669 29370 29674 29755
subst 29367 29370 29299 29668 29756
refl 477
law 29758
subst 29366 476 29299 29757 29759
subst 28922 29300 28932 29365 29760
subst 28922 28932 481 29295 29761
gen 29762
gen 29763
gen 29764
gen 29765
mp 486 28919 29766
intro 29767
imp 453 28003
all 29769
imp 29770 89
all 29771
imp 29772 89
imp 219 29773
all 29774
spec 29774 1 3067
spec 107 1 3067
mp 107 29776 29777
intro 29778
imp 317 28003
all 29780
imp 29781 89
all 29782
imp 29783 89
imp 409 29784
imp 29774 29785
all 29786
imp 2158 464
all 29788
imp 29789 89
all 29790
imp 29791 89
imp 112 29792
ind 29774
* 15773 1
* 333 0
s 29796
= 29795 29797
imp 29798 89
all 29799
imp 29800 89
imp 2158 29801
all 29802
spec 29790 0 3067
mp 29803 29804 11260
intro 29805
intro 29806
mp 29793 29794 29807
spec 27252 5 27253
mp 117 29809 27255
mp 409 29810 3067
mp 219 3067 29811
s 6983
= 28013 29813
imp 29814 89
all 29815
imp 29816 89
imp 4114 29817
all 29818
imp 29819 89
all 29820
imp 29821 89
= 6628 28156
imp 29823 89
all 29824
imp 29825 89
imp 29826 89
all 29827
= 4701 28167
imp 29829 89
all 29830
imp 29831 89
imp 29832 89
all 29833
imp 29834 89
imp 1006 29835
imp 5971 29836
imp 26876 29837
imp 13189 29838
imp 2285 7528
imp 259 29840
all 29841
s 2432
= 2361 29843
imp 29844 89
all 29845
imp 29846 89
imp 29847 89
all 29848
imp 29849 89
imp 409 29850
imp 2413 29851
imp 29842 29852
imp 13212 29853
all 29854
imp 393 7580
imp 259 29856
all 29857
s 3015
= 4760 29859
imp 29860 89
all 29861
imp 29862 89
imp 29863 89
all 29864
imp 29865 89
imp 409 29866
imp 405 29867
imp 29858 29868
imp 13783 29869
all 29870
all 29871
spec 430 127 3067
spec 29872 17 29873
spec 29855 17 29874
spec 29839 5 29875
mp 389 29876 3067
mp 401 29877 3067
mp 4300 29878 4342
mp 1541 29879 3067
* 2791 17
s 29881
= 28298 29882
imp 29883 89
all 29884
imp 29885 89
imp 12059 29886
all 29887
imp 29888 89
all 29889
imp 29890 89
= 7 1574
imp 29892 89
all 29893
imp 29894 89
* 2492 1
* 2993 17
s 29897
= 29896 29898
imp 29899 89
all 29900
imp 29901 89
imp 29895 29902
all 29903
imp 29904 89
all 29905
imp 29906 89
* 142 29882
+ 29908 17
* 2791 29909
s 29910
= 28298 29911
imp 29912 89
all 29913
imp 29914 89
imp 12059 29915
all 29916
* 17 28156
+ 29918 1
spec 29905 29919 3067
= 4762 5
imp 29921 89
all 29922
imp 29923 89
s 28369
* 28062 29925
* 127 29925
+ 29927 5
* 6122 29928
s 29929
= 1 29911
s 6948
* 142 29932
+ 29933 1
* 2791 29934
s 29935
* 28274 29932
= 29936 29937
s 6932
* 5 29939
+ 29940 1
* 2993 29941
s 29942
s 6930
* 29944 29939
= 29943 29945
all 29946
spec 441 6122 3067
spec 29947 127 29948
spec 29938 5 29949
refl 29930
law 29951
subst 29931 29930 29926 29950 29952
imp 14188 89
* 28274 29882
= 28298 29955
imp 29956 89
all 29957
imp 29958 89
* 2993 394
s 29960
= 4762 29961
imp 29962 89
all 29963
imp 29964 89
* 29961 5
= 4762 29966
imp 29967 89
all 29968
imp 29969 89
imp 29965 29970
= 5631 17
imp 29972 89
all 29973
imp 29974 89
= 5631 69
imp 29976 89
all 29977
imp 29978 89
imp 29975 29979
all 29980
* 208 542
s 29982
spec 279 29983 3067
spec 29981 28062 29984
spec 29971 29925 29985
= 29896 29961
imp 29987 89
all 29988
imp 29989 89
imp 1992 29990
spec 29991 1 3067
spec 224 142 12638
spec 281 142 12640
mp 12059 29994 3067
mp 2484 29993 29995
mp 29954 29996 3067
mp 1045 29992 29997
mp 28302 29986 29998
mp 29959 3067 29999
intro 30000
* 2993 127
s 30002
* 29961 30003
= 29896 30004
imp 30005 89
all 30006
imp 30007 89
subst 4539 1 142 3067 4541
* 1574 720
s 30010
* 30011 1
= 30012 5
imp 30013 89
all 30014
imp 30015 89
* 29925 28062
= 1 29955
* 28274 1
* 1 28274
= 30019 30020
spec 66 28062 3067
spec 30021 29925 30022
refl 29926
law 30024
subst 30018 29926 30017 30023 30025
* 18890 1
= 30027 29882
imp 30028 89
all 30029
imp 30030 89
= 30012 30003
imp 30032 89
all 30033
imp 30034 89
* 30003 5
= 30012 30036
imp 30037 89
all 30038
imp 30039 89
imp 30035 30040
* 2519 1524
s 30042
* 30043 1
= 30044 17
imp 30045 89
all 30046
imp 30047 89
= 30044 69
imp 30049 89
all 30050
imp 30051 89
imp 30048 30052
all 30053
spec 279 18861 3067
spec 30054 29925 30055
spec 30041 28062 30056
* 18861 17
= 30058 29925
spec 30029 17 3067
mp 30059 30060 3067
intro 30061
mp 30031 30057 30062
subst 30016 30017 29926 30026 30063
subst 30008 142 1 30009 30064
mp 29959 3067 30065
intro 30066
mp 29954 30001 30067
intro 30068
dne 30069
subst 29924 29926 29930 29953 30070
intro 30071
gen 30072
mp 29917 29920 30073
intro 30074
mp 29907 3067 30075
intro 30076
gen 30077
mp 29825 3067 30078
intro 30079
dne 30080
mp 29891 3067 30081
intro 30082
gen 30083
mp 29828 29880 30084
intro 30085
dne 30086
mp 29822 3067 30087
intro 30088
gen 30089
mp 29772 29812 30090
intro 30091
dne 30092
intro 30093
intro 30094
gen 30095
mp 29787 29808 30096
mp 29775 29779 30097
intro 30098
intro 30099
gen 30100
gen 30101
mp 473 29768 30102
intro 30103
s 163
* 17 30105
+ 30106 5
* 127 30107
s 30108
= 30109 1
* 17 17
* 5 30111
* 1 30112
+ 7155 4361
+ 30113 30114
+ 51 30115
s 378
* 30117 30105
= 1 30118
= 30118 1
+ 51 4361
+ 51 7155
* 30121 30122
+ 51 1191
+ 51 13286
* 30124 30125
= 30126 1
+ 30113 4361
+ 30122 30128
* 5 28925
+ 30130 1191
+ 30125 30131
= 30132 1
+ 7155 30128
+ 51 30134
+ 13286 30131
+ 51 30136
= 30137 246
+ 30130 1
+ 13286 30139
+ 30130 15782
= 30140 30141
spec 15789 30113 15790
spec 30142 4361 30143
refl 30135
law 30145
subst 30138 30134 30115 30144 30146
+ 30125 1
= 30148 15783
spec 8688 7155 8689
spec 30149 30128 30150
subst 30133 30135 30116 30147 30151
* 51 30122
* 4361 30122
+ 30153 30154
* 51 30125
* 1191 30125
+ 30156 30157
= 30158 1
+ 30122 30154
+ 30125 30157
= 30161 30148
= 30157 1
+ 4361 30113
spec 26319 30113 26320
* 4361 7155
+ 29200 30166
* 1191 51
* 1191 13286
+ 30168 30169
= 30170 1
+ 4361 30166
+ 1191 30169
= 30173 4373
= 30169 1
* 1 30111
* 5 30176
* 5 28924
* 17 30178
= 30179 1
* 64 30111
spec 29209 30111 29210
* 59 30111
* 69 28924
* 1 28924
= 30184 30185
refl 30183
law 30187
subst 30186 59 64 12909 30188
= 1 30184
spec 7097 1 7098
spec 84 30111 30191
subst 30190 30183 30177 30192 30188
subst 30180 30183 30181 30189 30193
subst 30180 30181 30113 30182 30194
* 17 7155
* 5 30196
* 127 13286
* 17 30198
= 30199 70
= 30198 1
* 7155 17
spec 20160 17 20161
* 70 17
* 163 127
= 30205 3623
refl 30204
law 30207
subst 30206 70 7155 17004 30208
= 1 30205
spec 7096 17 20169
subst 30210 30204 30196 30211 30208
subst 30201 30204 30202 30209 30212
subst 30201 30202 30176 30203 30213
refl 30197
law 30215
subst 30200 30196 30176 30214 30216
spec 21486 7155 21487
subst 30175 30197 30177 30217 30218
subst 30175 30177 30113 30195 30219
refl 30172
law 30221
subst 30174 30166 30113 30220 30222
+ 1 30169
= 30170 30224
spec 53 4361 3067
refl 30167
law 30227
subst 30225 29200 4361 30226 30228
subst 30171 30172 30164 30223 30229
* 1191 246
+ 30168 20153
= 30231 30232
* 4376 8
+ 20057 20179
= 30234 30235
all 30236
spec 74 4361 3067
spec 30237 51 30238
spec 30233 7155 30239
subst 30163 30167 30164 30230 30240
subst 30163 30164 30128 30165 30241
refl 30160
law 30243
subst 30162 30154 30128 30242 30244
+ 1 30157
= 30158 30246
= 30156 1
* 51 7155
+ 18986 30249
* 51 13286
+ 18986 30251
= 30252 1
+ 51 30249
+ 51 30251
= 30255 246
spec 56 7155 3067
refl 30254
law 30258
subst 30256 30249 7155 30257 30259
+ 1 30251
= 30252 30261
refl 30250
law 30263
subst 30262 18986 51 19066 30264
subst 30253 30254 30122 30260 30265
* 51 246
+ 18986 55
= 30267 30268
spec 21874 51 21875
spec 30269 7155 30270
subst 30248 30250 30122 30266 30271
refl 30155
law 30273
subst 30247 30153 30122 30272 30274
subst 30159 30160 30129 30245 30275
* 30124 1
+ 55 20153
= 30277 30278
spec 3535 4361 3536
spec 30279 30122 30280
subst 30127 30155 30129 30276 30281
subst 30127 30129 30116 30152 30282
* 30121 432
* 30124 30105
= 30285 30277
= 30105 1
+ 7155 51
= 15782 15838
spec 15 7155 3067
spec 30289 51 30290
s 7155
+ 13286 51
= 1 30293
= 30293 1
+ 7155 0
s 30296
+ 13286 0
s 30298
= 30299 208
add0 7155
law 30301
refl 30297
law 30303
subst 30300 30296 7155 30302 30304
addS 7155 0
law 30306
subst 30295 30297 30292 30305 30307
refl 30288
law 30309
subst 30294 30288 30292 30308 30310
= 30105 208
refl 432
law 30313
subst 30312 70 7155 17004 30314
subst 30287 30292 30288 30311 30315
subst 30287 30288 30122 30291 30316
refl 30284
law 30318
subst 30286 432 30122 30317 30319
* 1 30105
= 30118 30321
= 30117 1
+ 4361 51
spec 26319 51 26320
s 4361
+ 1191 51
= 1 30327
= 30327 1
+ 4361 0
s 30330
+ 1191 0
s 30332
= 30333 208
add0 4361
law 30335
refl 30331
law 30337
subst 30334 30330 4361 30336 30338
addS 4361 0
law 30340
subst 30329 30331 30326 30339 30341
refl 30324
law 30343
subst 30328 30324 30326 30342 30344
= 30117 208
refl 437
law 30347
subst 30346 69 4361 19499 30348
subst 30323 30326 30324 30345 30349
subst 30323 30324 30121 30325 30350
refl 438
law 30352
subst 30322 437 30121 30351 30353
subst 30120 30284 30123 30320 30354
subst 30120 30123 30116 30283 30355
subst 30119 438 30116 30356 30353
+ 30115 51
+ 13286 1191
+ 30130 30359
+ 30360 51
= 30361 1
+ 51 30114
+ 30113 30363
+ 30130 246
+ 51 30139
= 30365 30366
* 17 28946
+ 30368 8
+ 30368 1
+ 5 30370
= 30369 30371
all 30372
spec 34 30113 3067
spec 30373 51 30374
spec 30367 30114 30375
+ 30114 51
+ 30113 30377
+ 30359 51
+ 30130 30379
= 30380 30139
= 30379 1
+ 7155 30121
spec 15784 4361 15791
+ 7155 30324
+ 13286 30327
= 30386 15782
refl 30385
law 30388
subst 30387 30324 30121 30325 30389
+ 30359 1
+ 13286 4373
= 30391 30392
spec 15805 4361 15806
spec 30393 51 30394
subst 30382 30385 30383 30390 30395
subst 30382 30383 30363 30384 30396
refl 30378
law 30398
subst 30381 30377 30363 30397 30399
+ 30360 1
+ 30130 30391
= 30401 30402
+ 30368 5
+ 30404 1
= 30405 30369
all 30406
spec 23 30113 3067
spec 30407 30114 30408
spec 30403 51 30409
subst 30362 30378 30364 30400 30410
subst 30362 30364 30116 30376 30411
s 30115
= 1 30361
+ 30115 0
s 30415
+ 30360 0
s 30417
= 30418 208
add0 30115
law 30420
refl 30416
law 30422
subst 30419 30415 30115 30421 30423
addS 30115 0
law 30425
subst 30362 30416 30413 30424 30426
refl 30358
law 30428
subst 30414 30358 30413 30427 30429
= 30109 208
= 30108 1
* 1 4361
+ 30433 5
+ 1 30434
* 17 30435
* 5 1191
+ 30437 17
+ 5 30438
* 127 30439
= 30440 1
* 17 30434
+ 70 30442
* 127 30438
+ 163 30444
= 30445 1
+ 7155 30442
+ 13286 30444
= 30448 15782
= 30444 1
* 17 30433
+ 30451 69
* 127 30437
+ 30453 378
= 30454 1
+ 30113 69
+ 30130 378
= 30457 30139
refl 30456
law 30459
subst 30458 69 4361 19499 30460
+ 1 378
= 30454 30462
= 30453 1
* 17 4361
* 1 30465
* 5 29561
= 30467 59
= 29561 1
* 4361 17
spec 21486 17 21487
* 69 17
= 29567 3623
refl 30472
law 30474
subst 30473 69 4361 19499 30475
= 1 29567
spec 21496 17 21497
subst 30477 30472 30465 30478 30475
subst 30469 30472 30470 30476 30479
subst 30469 30470 30112 30471 30480
refl 30466
law 30482
subst 30468 30465 30112 30481 30483
* 7155 4361
spec 20160 4361 20161
* 70 4361
* 163 1191
= 30488 20126
refl 30487
law 30490
subst 30489 70 7155 17004 30491
= 1 30488
spec 7096 4361 20169
subst 30493 30487 30451 30494 30491
subst 30464 30487 30485 30492 30495
subst 30464 30485 30466 30486 30496
subst 30464 30466 30113 30484 30497
refl 30452
law 30499
subst 30463 30451 30113 30498 30500
subst 30455 30456 30128 30461 30501
+ 30437 1
* 127 30503
+ 30453 268
= 30504 30505
spec 21459 30433 21460
spec 30506 5 30507
subst 30450 30452 30128 30502 30508
refl 30447
law 30510
subst 30449 30442 30128 30509 30511
+ 1 30444
= 30445 30513
refl 30443
law 30515
subst 30514 70 7155 17004 30516
subst 30446 30447 30134 30512 30517
spec 21459 1 21460
spec 28515 30434 30519
subst 30441 30443 30134 30518 30520
subst 30441 30134 30115 30144 30521
= 30108 268
= 30107 1
+ 30434 1
+ 30438 5
= 30526 1
+ 30433 13
+ 30437 8
+ 5 30503
= 30529 30530
* 17 4376
+ 30532 8
+ 30532 1
+ 5 30534
= 30533 30535
all 30536
spec 34 30433 3067
spec 30537 1 30538
spec 30531 5 30539
+ 30433 8
+ 30437 18
= 30542 30503
refl 30541
law 30544
subst 30543 8 13 25656 30545
+ 30438 1
+ 30437 25
= 30547 30548
+ 30532 5
+ 30550 1
= 30551 30533
all 30552
spec 23 30433 3067
spec 30553 5 30554
spec 30549 1 30555
subst 30527 30541 30528 30546 30556
subst 30527 30528 30435 30540 30557
= 30107 13
= 30106 1
* 5 30122
* 17 30125
= 30562 1
+ 5 30433
spec 4449 30433 4450
* 5 7155
+ 3421 30566
* 17 13286
+ 19671 30568
= 30569 1
+ 5 30566
+ 17 30568
= 30572 25
= 30568 1
* 64 17
spec 29209 17 29210
* 59 17
* 69 127
= 30578 3623
refl 30577
law 30580
subst 30579 59 64 12909 30581
= 1 30578
spec 84 17 30191
subst 30583 30577 30566 30584 30581
subst 30574 30577 30575 30582 30585
subst 30574 30575 30433 30576 30586
refl 30571
law 30588
subst 30573 30566 30433 30587 30589
+ 1 30568
= 30569 30591
refl 30567
law 30593
subst 30592 3421 5 22476 30594
subst 30570 30571 30564 30590 30595
spec 28531 7155 28532
subst 30563 30567 30564 30596 30597
subst 30563 30564 30434 30565 30598
= 30106 70
refl 433
law 30601
subst 30600 432 30122 30317 30602
subst 30560 30561 30434 30599 30603
refl 434
law 30605
subst 30559 433 30434 30604 30606
subst 30524 30525 30435 30558 30607
refl 435
law 30609
subst 30523 434 30435 30608 30610
subst 30432 30436 30115 30522 30611
refl 436
law 30613
subst 30431 435 30115 30612 30614
subst 30110 30413 30358 30430 30615
subst 30110 30358 30116 30412 30616
subst 30110 30116 438 30357 30617
gen 30618
gen 30619
gen 30620
mp 442 30104 30621
intro 30622
* 18861 1
s 30624
= 2609 30625
imp 30626 89
all 30627
imp 30628 89
imp 30629 89
all 30630
imp 30631 89
= 58 394
imp 30633 89
all 30634
spec 26875 208 3067
spec 250 1 3067
mp 250 30636 30637
spec 5823 127 5825
+ 208 5
= 30640 17
spec 451 5 3067
+ 6 17
= 30643 1
+ 51 13
+ 183 5
= 1 30646
= 30646 1
+ 4370 5
= 30649 1
+ 51 18
= 30651 246
refl 8686
law 30653
subst 30652 8 13 25656 30654
= 16052 16055
spec 8688 5 8689
spec 30656 1 30657
subst 30650 8686 30645 30655 30658
= 30646 13
refl 7
law 30661
subst 30660 6 3531 4470 30662
subst 30648 8685 30645 30659 30663
subst 30647 7 30645 30664 30662
+ 246 5
spec 8688 1 8689
spec 8687 5 30667
= 30643 42
refl 30640
law 30670
subst 30669 208 246 8987 30671
subst 30644 30666 30645 30668 30672
subst 30644 30645 7 30665 30673
subst 30644 7 17 3067 30674
mp 30641 30642 30675
intro 30676
mp 453 30639 30677
mp 1144 30678 3067
mp 1006 30638 30679
s 30027
= 3354 30681
imp 30682 89
all 30683
imp 30684 89
imp 30685 89
all 30686
imp 30687 89
* 2607 2607
* 2607 30689
s 30690
= 2611 30691
imp 30692 89
all 30693
= 246 2607
imp 30695 89
all 30696
imp 30697 89
spec 376 410 3067
spec 4641 394 4642
mp 4308 30700 4644
mp 13212 30701 3067
mp 30698 30699 30702
s 30012
= 3160 30704
imp 30705 89
all 30706
imp 30707 89
imp 30708 89
all 30709
imp 30710 89
* 591 3129
* 15890 30712
+ 30713 5
* 3130 30714
= 30715 30681
imp 30716 89
all 30717
imp 30718 89
* 313 2607
* 4309 30720
+ 30721 1
spec 30709 30722 3067
* 2608 30722
* 18861 30721
s 30725
= 30724 30726
spec 30717 30721 3067
= 30715 1
* 2608 30721
+ 30730 2611
* 3130 30713
+ 30732 3354
= 30733 1
+ 30730 30691
* 3129 3129
* 3129 30736
s 30737
+ 30732 30738
= 30739 1
* 543 30721
s 30741
+ 30730 30742
* 1974 30713
s 30744
+ 30732 30745
= 30746 1
+ 2608 543
* 30748 30721
s 30749
+ 3130 1974
* 30751 30713
s 30752
* 1 30713
s 30754
= 30753 30755
= 1 18890
= 18890 1
+ 313 183
* 30759 542
s 30760
+ 591 313
* 30762 549
s 30763
= 30764 1
+ 2607 543
s 30766
= 1 30751
+ 3130 1
+ 3129 1
s 30770
= 30769 30771
spec 11 2607 3067
spec 30772 543 30773
refl 30748
law 30775
subst 30768 30748 30767 30774 30776
= 30764 208
* 30762 1
+ 601 318
= 30779 30780
+ 593 5
* 30782 1
+ 17249 59
= 30783 30784
all 30785
spec 80 313 3067
spec 30786 183 30787
spec 30781 542 30788
refl 30761
law 30790
subst 30778 30760 30766 30789 30791
subst 30765 30767 30748 30777 30792
s 3541
= 18890 30794
+ 313 17
s 30796
= 1 30762
addS 313 17
law 30799
refl 30759
law 30801
subst 30798 30759 30797 30800 30802
= 593 208
+ 591 127
= 1 30805
refl 30796
law 30807
subst 30806 30796 142 3067 30808
refl 591
law 30810
subst 30804 142 30796 30809 30811
subst 7183 30797 30759 30803 30812
refl 18861
law 30814
subst 30795 591 30759 30813 30815
subst 30758 30761 30748 30793 30816
subst 30757 18861 30748 30817 30815
refl 30750
law 30819
subst 30756 30748 18861 30818 30820
+ 30730 30741
s 30822
+ 30732 30744
s 30824
= 30825 208
= 1 30752
* 30751 1
* 1974 1
+ 11515 30829
= 30828 30830
+ 3159 5
* 30832 1
+ 3162 59
= 30833 30834
all 30835
spec 80 2608 3067
spec 30836 543 30837
spec 30831 30721 30838
refl 30749
law 30840
subst 30827 30749 30822 30839 30841
refl 30823
law 30843
subst 30826 30822 30749 30842 30844
addS 30730 30741
law 30846
subst 30747 30823 30750 30845 30847
subst 30747 30750 30726 30821 30848
+ 30732 208
= 30739 30850
= 1 30744
= 30744 1
* 183 4309
* 542 30720
* 30854 30855
* 549 30712
* 1 30857
= 30858 30737
* 313 15890
= 1 30860
= 30860 1
* 313 1483
* 591 15896
= 30864 601
refl 30863
law 30866
subst 30865 1483 542 3067 30867
+ 30437 13286
+ 4361 30869
+ 5 30870
= 1 30864
= 30864 1
+ 5 4361
* 3513 30874
* 3515 28927
= 30876 1
+ 30874 30869
+ 28927 1
+ 17 4373
= 30879 30880
spec 7266 4361 7267
spec 30881 30869 30882
* 51 30874
* 127 30874
+ 30884 30885
* 51 28927
* 142 28927
+ 30887 30888
= 30889 1
+ 30874 30885
+ 28927 30888
= 30892 30879
= 30888 1
+ 13286 30437
+ 1 1189
= 15786 30896
spec 15 13286 3067
spec 30897 30437 30898
* 127 4361
+ 163 30900
* 142 1191
+ 161 30902
= 30903 1
+ 13286 30900
+ 1189 30902
= 30906 15786
= 30902 1
* 5 378
* 17 747
= 30910 70
refl 30909
law 30912
subst 30911 378 1191 13160 30913
* 13286 17
spec 13392 17 13393
* 163 17
* 161 127
= 30918 3623
refl 30917
law 30920
subst 30919 163 13286 13323 30921
= 1 30918
spec 20064 17 20065
subst 30923 30917 30900 30924 30921
subst 30908 30917 30915 30922 30925
subst 30908 30915 30909 30916 30926
subst 30908 30909 30437 30914 30927
refl 30905
law 30929
subst 30907 30900 30437 30928 30930
+ 1 30902
= 30903 30932
refl 30901
law 30934
subst 30933 163 13286 13323 30935
subst 30904 30905 30895 30931 30936
* 142 25
+ 161 751
= 30938 30939
* 394 8
+ 912 914
= 30941 30942
all 30943
spec 74 127 3067
spec 30944 5 30945
spec 30940 4361 30946
subst 30894 30901 30895 30937 30947
subst 30894 30895 30869 30899 30948
refl 30891
law 30950
subst 30893 30885 30869 30949 30951
+ 1 30888
= 30889 30953
= 30887 1
* 51 4361
+ 1464 30956
+ 4257 29638
= 30958 1
+ 5 30956
+ 17 29638
= 30961 25
spec 56 4361 3067
refl 30960
law 30964
subst 30962 30956 4361 30963 30965
+ 1 29638
= 30958 30967
refl 30957
law 30969
subst 30968 1464 5 7290 30970
subst 30959 30960 30874 30966 30971
spec 21870 4361 21876
subst 30955 30957 30874 30972 30973
refl 30886
law 30975
subst 30954 30884 30874 30974 30976
subst 30890 30891 30878 30952 30977
spec 3530 30874 3537
subst 30877 30886 30878 30978 30979
subst 30877 30878 30871 30883 30980
* 3513 1483
* 3515 15896
= 30983 3528
= 15896 1
* 4370 5
* 3513 17
= 30987 1
+ 1464 69
+ 4257 378
= 30990 1
+ 5 69
+ 17 378
= 30993 25
refl 30992
law 30995
subst 30994 69 4361 19499 30996
= 30990 30462
refl 30989
law 30999
subst 30998 1464 5 7290 31000
subst 30991 30992 30874 30997 31001
= 29723 29726
spec 3535 17 3536
spec 31003 5 31004
subst 30988 30989 30874 31002 31005
= 15896 7155
refl 1483
law 31008
subst 31007 183 4370 16017 31009
subst 30985 30986 30874 31006 31010
refl 30982
law 31012
subst 30984 1483 30874 31011 31013
* 1 15896
= 30864 31015
subst 31016 313 3513 3568 30867
subst 30873 30982 30875 31014 31017
subst 30873 30875 30871 30981 31018
subst 30872 30863 30871 31019 30867
+ 5 13286
* 4370 31021
+ 17 1189
* 3513 31023
= 31024 1
+ 4361 30437
+ 31021 31026
+ 1191 30532
+ 31023 31028
= 31029 1
+ 13286 31026
+ 5 31031
+ 1189 31028
+ 17 31033
= 31034 25
= 31033 1
+ 4361 30895
+ 1189 30532
+ 1191 31038
= 31039 4373
refl 31037
law 31041
subst 31040 30895 30869 30899 31042
+ 1189 4373
+ 1191 15786
= 31044 31045
+ 13283 8
+ 5 19265
= 31047 31048
all 31049
spec 34 13286 3067
spec 31050 4361 31051
spec 31046 30437 31052
subst 31036 31037 30870 31043 31053
refl 31032
law 31055
subst 31035 31031 30870 31054 31056
+ 31023 1
+ 17 15786
= 31058 31059
spec 7266 13286 7267
spec 31060 31026 31061
subst 31030 31032 30871 31057 31062
* 51 31021
* 17 31021
+ 31064 31065
* 51 31023
* 127 31023
+ 31067 31068
= 31069 1
+ 31021 31065
+ 31023 31068
= 31072 31058
= 31068 1
+ 69 30568
* 127 1189
+ 378 31076
= 31077 1
+ 4361 30568
+ 1191 31076
= 31080 4373
= 31076 1
* 4361 127
spec 21486 127 21487
* 378 142
= 31085 3635
refl 30578
law 31087
subst 31086 69 4361 19499 31088
= 1 31085
spec 21496 127 21497
subst 31090 30578 30568 31091 31088
subst 31082 30578 31083 31089 31092
subst 31082 31083 30437 31084 31093
refl 31079
law 31095
subst 31081 30568 30437 31094 31096
+ 1 31076
= 31077 31098
refl 31075
law 31100
subst 31099 69 4361 19499 31101
subst 31078 31079 31026 31097 31102
* 127 25
+ 378 268
= 31104 31105
spec 21459 5 21460
spec 31106 13286 31107
subst 31074 31075 31026 31103 31108
refl 31071
law 31110
subst 31073 31065 31026 31109 31111
+ 1 31068
= 31069 31113
= 31067 1
+ 1464 30251
* 51 1189
+ 4257 31117
= 31118 1
+ 5 30251
+ 17 31117
= 31121 25
spec 56 13286 3067
refl 31120
law 31124
subst 31122 30251 13286 31123 31125
+ 1 31117
= 31118 31127
refl 31116
law 31129
subst 31128 1464 5 7290 31130
subst 31119 31120 31021 31126 31131
spec 21870 13286 21876
subst 31115 31116 31021 31132 31133
refl 31066
law 31135
subst 31114 31064 31021 31134 31136
subst 31070 31071 31027 31112 31137
spec 31003 31021 31004
subst 31025 31066 31027 31138 31139
subst 31025 31027 30871 31063 31140
* 4370 4309
* 3513 15890
= 31143 29723
= 15890 1
* 3513 5
* 3515 17
= 31147 1
+ 1464 163
+ 4257 161
= 31150 1
+ 5 163
+ 17 161
= 31153 25
refl 31152
law 31155
subst 31154 163 13286 13323 31156
+ 1 161
= 31150 31158
refl 31149
law 31160
subst 31159 1464 5 7290 31161
subst 31151 31152 31021 31157 31162
spec 3530 5 3537
subst 31148 31149 31021 31163 31164
= 15890 7155
refl 4309
law 31167
subst 31166 313 3513 3568 31168
subst 31145 31146 31021 31165 31169
refl 31142
law 31171
subst 31144 4309 31021 31170 31172
* 1 15890
= 30860 31174
refl 30854
law 31176
subst 31175 183 4370 16017 31177
subst 30862 31142 31022 31173 31178
subst 30862 31022 30871 31141 31179
subst 30862 30871 30863 31020 31180
subst 30862 30863 2607 30868 31181
subst 30861 30854 2607 31182 31177
* 3129 1
= 31184 30737
= 1 30857
= 30857 1
* 542 313
* 31188 2607
* 549 591
* 31190 3129
* 1 3129
= 31191 31192
spec 3611 313 3612
refl 31189
law 31195
subst 31193 31188 2607 31194 31196
= 1 31191
* 31190 1
* 549 601
= 31199 31200
spec 13728 313 13729
spec 31201 2607 31202
subst 31198 31189 30855 31203 31196
subst 31187 31189 30689 31197 31204
refl 30855
law 31206
subst 31186 30855 30689 31205 31207
refl 30690
law 31209
subst 31185 30689 30855 31208 31210
subst 30859 2607 30854 31183 31211
* 15890 1
* 1974 31213
* 30860 3610
= 31214 31215
* 5504 59
* 598 1115
= 31217 31218
all 31219
* 15921 59
* 1651 70
= 31221 31222
all 31223
all 31224
spec 384 183 3067
spec 31225 542 31226
spec 31220 4309 31227
spec 31216 30720 31228
subst 30853 30856 30690 31212 31229
refl 30741
law 31231
subst 30852 30741 30690 31230 31232
refl 30735
law 31234
subst 30851 30690 30741 31233 31235
subst 30740 30743 30726 30849 31236
+ 30732 1
= 30733 31238
refl 30731
law 31240
subst 31239 2611 30691 3067 31241
subst 30734 30735 30726 31237 31242
+ 30713 1
* 3130 31244
+ 30732 11515
= 31245 31246
* 3159 8
+ 3160 3162
= 31248 31249
all 31250
spec 74 2608 3067
spec 31251 30721 31252
spec 31247 1 31253
subst 30729 30731 30726 31243 31254
mp 30727 30728 31255
intro 31256
mp 30719 30723 31257
intro 31258
mp 30711 3067 31259
intro 31260
gen 31261
mp 30694 30703 31262
intro 31263
dne 31264
mp 30688 3067 31265
intro 31266
gen 31267
mp 30635 30680 31268
intro 31269
dne 31270
mp 30632 3067 31271
intro 31272
gen 31273
mp 408 3067 31274
intro 31275
dne 31276
intro 31277
intro 31278
intro 31279
intro 31280
gen 31281
gen 31282
gen 31283
gen 31284
mp 431 30623 31285
intro 31286
* 747 69
= 31288 1
* 127 83
* 127 69
* 142 31291
= 31292 1
* 127 29208
* 161 163
= 1 31295
spec 20064 70 20065
refl 380
law 31298
subst 31296 380 31294 31297 31299
= 31292 751
= 31291 1
* 17 163
= 1 31303
= 31303 1
= 31303 70
refl 29208
law 31307
subst 31306 70 7155 17004 31308
subst 31305 30566 30433 30587 31309
subst 31304 29208 30433 31310 31308
* 17 64
= 30900 1
* 1 69
= 30909 59
refl 31314
law 31316
subst 31315 69 4361 19499 31317
* 7155 5
spec 20160 5 20161
* 70 5
= 30917 7155
refl 31321
law 31323
subst 31322 70 7155 17004 31324
= 1 30917
spec 7096 5 20169
subst 31326 31321 31312 31327 31324
subst 31313 31321 31319 31325 31328
subst 31313 31319 31314 31320 31329
subst 31313 31314 30433 31318 31330
= 31291 268
refl 83
law 31333
subst 31332 59 64 12909 31334
subst 31302 31312 30433 31331 31335
subst 31302 30433 29208 31311 31336
refl 31290
law 31338
subst 31301 83 29208 31337 31339
subst 31293 31294 380 31300 31340
spec 29575 59 29576
subst 31289 31290 380 31341 31342
gen 31343
gen 31344
gen 31345
gen 31346
mp 385 31287 31347
intro 31348
* 17 30111
s 31350
= 1678 31351
imp 31352 89
all 31353
imp 31354 89
s 59
* 6 31356
= 31357 371
spec 31353 31356 3067
s 64
* 208 31360
* 1 1
* 1 31362
s 31363
= 31361 31364
* 6 5
s 31366
* 18546 31367
= 31368 1
+ 31362 31363
+ 31362 31370
+ 31362 31371
+ 1 31372
+ 1 31373
+ 1 31374
+ 51 31375
+ 51 31376
* 208 208
* 208 31378
s 31379
* 6 6
* 6 31381
s 31382
= 1 31383
= 31383 1
+ 31376 51
+ 369 370
+ 369 31387
+ 369 31388
+ 5 31389
+ 5 31390
+ 5 31391
+ 51 31392
+ 31393 51
= 31394 1
+ 31375 51
+ 51 31396
+ 31392 51
+ 51 31398
= 31399 246
= 31398 1
+ 51 31374
+ 1 31402
spec 16075 31374 16077
+ 31374 51
+ 1 31405
+ 31391 51
+ 5 31407
= 31408 8
= 31407 1
+ 51 31373
+ 1 31411
spec 16075 31373 16077
+ 31373 51
+ 1 31414
+ 31390 51
+ 5 31416
= 31417 8
= 31416 1
+ 51 31372
+ 1 31420
spec 16075 31372 16077
+ 31372 51
+ 1 31423
+ 31389 51
+ 5 31425
= 31426 8
= 31425 1
+ 51 31371
+ 31362 31429
+ 369 246
+ 369 1
+ 51 31432
= 31431 31433
+ 30111 8
+ 30111 1
+ 5 31436
= 31435 31437
all 31438
spec 34 31362 3067
spec 31439 51 31440
spec 31434 31371 31441
+ 31371 51
+ 31362 31443
+ 31388 51
+ 369 31445
= 31446 31432
= 31445 1
+ 51 31370
+ 31362 31449
spec 31434 31370 31441
+ 31370 51
+ 31362 31452
+ 31387 51
+ 369 31454
= 31455 31432
= 31454 1
+ 51 31363
+ 31362 31458
spec 31434 31363 31441
+ 31363 51
+ 31362 31461
+ 370 51
+ 369 31463
= 31464 31432
+ 370 1
+ 1 370
= 31466 31467
spec 15 31363 3067
spec 31468 51 31469
refl 31462
law 31471
subst 31465 31461 31458 31470 31472
+ 31387 1
+ 369 31466
= 31474 31475
+ 30111 5
+ 31477 1
= 31478 31435
all 31479
spec 23 31362 3067
spec 31480 31363 31481
spec 31476 51 31482
subst 31457 31462 31459 31473 31483
subst 31457 31459 31449 31460 31484
refl 31453
law 31486
subst 31456 31452 31449 31485 31487
+ 31388 1
+ 369 31474
= 31489 31490
spec 31480 31370 31481
spec 31491 51 31492
subst 31448 31453 31450 31488 31493
subst 31448 31450 31429 31451 31494
refl 31444
law 31496
subst 31447 31443 31429 31495 31497
+ 31389 1
+ 369 31489
= 31499 31500
spec 31480 31371 31481
spec 31501 51 31502
subst 31428 31444 31430 31498 31503
subst 31428 31430 31420 31442 31504
refl 31424
law 31506
subst 31427 31423 31420 31505 31507
+ 31390 1
+ 5 31499
= 31509 31510
spec 22 31372 3406
spec 31511 51 31512
subst 31419 31424 31421 31508 31513
subst 31419 31421 31411 31422 31514
refl 31415
law 31516
subst 31418 31414 31411 31515 31517
+ 31391 1
+ 5 31509
= 31519 31520
spec 22 31373 3406
spec 31521 51 31522
subst 31410 31415 31412 31518 31523
subst 31410 31412 31402 31413 31524
refl 31406
law 31526
subst 31409 31405 31402 31525 31527
+ 31392 1
+ 5 31519
= 31529 31530
spec 22 31374 3406
spec 31531 51 31532
subst 31401 31406 31403 31528 31533
subst 31401 31403 31376 31404 31534
refl 31397
law 31536
subst 31400 31396 31376 31535 31537
+ 31393 1
+ 51 31529
= 31539 31540
spec 8688 31375 8689
spec 31541 51 31542
subst 31395 31397 31377 31538 31543
s 31376
= 1 31394
+ 31376 0
s 31547
+ 31393 0
s 31549
= 31550 208
add0 31376
law 31552
refl 31548
law 31554
subst 31551 31547 31376 31553 31555
addS 31376 0
law 31557
subst 31395 31548 31545 31556 31558
refl 31386
law 31560
subst 31546 31386 31545 31559 31561
= 31383 208
= 31382 1
+ 1 31362
+ 1 31565
+ 51 31566
* 246 31567
+ 5 369
+ 5 31569
+ 51 31570
* 3531 31571
= 31572 1
+ 1 31371
+ 31567 31574
+ 5 31388
+ 31571 31576
= 31577 1
+ 31566 31574
+ 51 31579
+ 31570 31576
+ 51 31581
= 31582 246
= 31581 1
+ 31565 31574
+ 1 31585
+ 31569 31576
+ 5 31587
= 31588 8
= 31587 1
+ 31362 31574
+ 1 31591
+ 369 31576
+ 5 31593
= 31594 8
+ 369 8
+ 5 31432
= 31596 31597
spec 31439 1 31440
spec 31598 31371 31599
refl 31592
law 31601
subst 31595 31591 31373 31600 31602
+ 31569 1
= 31604 31597
spec 22 31362 3406
spec 31605 31574 31606
subst 31590 31592 31374 31603 31607
refl 31586
law 31609
subst 31589 31585 31374 31608 31610
+ 31570 1
+ 5 31604
= 31612 31613
spec 22 31565 3406
spec 31614 31574 31615
subst 31584 31586 31375 31611 31616
refl 31580
law 31618
subst 31583 31579 31375 31617 31619
+ 31571 1
+ 51 31612
= 31621 31622
spec 8688 31566 8689
spec 31623 31574 31624
subst 31578 31580 31376 31620 31625
* 51 31567
* 1 31567
+ 31627 31628
* 51 31571
* 5 31571
+ 31630 31631
= 31632 1
+ 31567 31628
+ 31571 31631
= 31635 31621
= 31631 1
* 1 31566
+ 52 31638
* 5 31570
+ 3421 31640
= 31641 1
+ 1 31638
+ 5 31640
= 31644 8
= 31640 1
* 1 31565
+ 31362 31647
* 5 31569
+ 369 31649
= 31650 31432
* 5 8
+ 369 59
= 31652 31653
spec 73 1 3432
spec 31654 31362 31655
refl 31648
law 31657
subst 31651 31647 31370 31656 31658
spec 31654 31565 31655
subst 31646 31648 31371 31659 31660
refl 31643
law 31662
subst 31645 31638 31371 31661 31663
+ 1 31640
= 31641 31665
refl 31639
law 31667
subst 31666 52 1 3440 31668
subst 31642 31643 31574 31664 31669
spec 3447 31566 3448
subst 31637 31639 31574 31670 31671
refl 31634
law 31673
subst 31636 31628 31574 31672 31674
+ 1 31631
= 31632 31676
= 31630 1
* 51 31566
+ 18986 31679
* 51 31570
+ 18986 31681
= 31682 1
+ 51 31679
+ 51 31681
= 31685 246
= 31681 1
* 51 31565
+ 55 31688
* 51 31569
+ 1464 31690
= 31691 1
+ 1 31688
+ 5 31690
= 31694 8
= 31690 1
* 51 31362
+ 55 31697
* 51 369
+ 1464 31699
= 31700 1
+ 1 31697
+ 5 31699
= 31703 8
spec 56 31362 3067
refl 31702
law 31706
subst 31704 31697 31362 31705 31707
+ 1 31699
= 31700 31709
refl 31698
law 31711
subst 31710 55 1 3690 31712
subst 31701 31702 31565 31708 31713
spec 21874 1 21875
spec 21873 31362 31715
subst 31696 31698 31565 31714 31716
refl 31693
law 31718
subst 31695 31688 31565 31717 31719
+ 1 31690
= 31691 31721
refl 31689
law 31723
subst 31722 55 1 3690 31724
subst 31692 31693 31566 31720 31725
spec 21873 31565 31715
subst 31687 31689 31566 31726 31727
refl 31684
law 31729
subst 31686 31679 31566 31728 31730
+ 1 31681
= 31682 31732
refl 31680
law 31734
subst 31733 18986 51 19066 31735
subst 31683 31684 31567 31731 31736
spec 30269 31566 30270
subst 31678 31680 31567 31737 31738
refl 31629
law 31740
subst 31677 31627 31567 31739 31741
subst 31633 31634 31575 31675 31742
spec 3534 31567 15843
subst 31573 31629 31575 31743 31744
subst 31573 31575 31376 31626 31745
* 246 31378
* 3531 31381
= 31748 3532
= 31381 1
* 246 246
* 3531 3531
= 31752 1
+ 246 31565
spec 8687 31565 30667
* 1 246
+ 30267 31756
* 51 3531
* 5 3531
+ 31758 31759
= 31760 1
+ 246 31756
+ 3531 31759
= 31763 8685
= 31759 1
+ 52 31362
+ 3421 369
+ 1 369
= 31767 31768
refl 31766
law 31770
subst 31769 52 1 3440 31771
spec 3447 1 3448
subst 31765 31766 31565 31772 31773
refl 31762
law 31775
subst 31764 31756 31565 31774 31776
+ 1 31759
= 31760 31778
= 31758 1
+ 18986 1464
= 31781 1
+ 51 55
+ 51 1464
= 31784 246
refl 31783
law 31786
subst 31785 55 1 3690 31787
+ 1 1464
= 31781 31789
refl 30268
law 31791
subst 31790 18986 51 19066 31792
subst 31782 31783 246 31788 31793
spec 30269 1 30270
subst 31780 30268 246 31794 31795
refl 31757
law 31797
subst 31779 30267 246 31796 31798
subst 31761 31762 31754 31777 31799
spec 3534 246 15843
subst 31753 31757 31754 31800 31801
subst 31753 31754 31567 31755 31802
* 246 208
* 3531 6
= 31805 3532
refl 31804
law 31807
subst 31806 208 246 8987 31808
* 1 6
= 31381 31810
refl 31378
law 31812
subst 31811 208 246 8987 31813
subst 31750 31804 31751 31809 31814
subst 31750 31751 31567 31803 31815
refl 31747
law 31817
subst 31749 31378 31567 31816 31818
* 1 31381
= 31382 31820
refl 31379
law 31822
subst 31821 208 246 8987 31823
subst 31564 31747 31568 31819 31824
subst 31564 31568 31376 31746 31825
refl 31380
law 31827
subst 31563 31379 31376 31826 31828
subst 31385 31545 31386 31562 31829
subst 31385 31386 31377 31544 31830
subst 31384 31380 31377 31831 31828
+ 51 246
+ 51 31565
* 31833 31834
+ 51 3531
+ 51 31569
* 31836 31837
= 31838 1
+ 1 31574
+ 51 31840
+ 31834 31841
+ 5 31576
+ 51 31843
+ 31837 31844
= 31845 1
+ 31565 31841
+ 51 31847
+ 31569 31844
+ 51 31849
= 31850 246
= 31849 1
+ 31362 31841
+ 1 31853
+ 369 31844
+ 5 31855
= 31856 8
= 31855 1
+ 31362 31840
+ 51 31859
+ 369 31843
+ 51 31861
= 31862 246
= 31861 1
spec 31598 31574 31599
subst 31864 31592 31374 31603 31865
refl 31860
law 31867
subst 31863 31859 31374 31866 31868
spec 31434 31840 31441
subst 31858 31860 31402 31869 31870
refl 31854
law 31872
subst 31857 31853 31402 31871 31873
spec 31605 31841 31606
subst 31852 31854 31403 31874 31875
subst 31852 31403 31376 31404 31876
refl 31848
law 31878
subst 31851 31847 31376 31877 31879
+ 31837 1
+ 51 31604
= 31881 31882
spec 8688 31565 8689
spec 31883 31841 31884
subst 31846 31848 31377 31880 31885
* 51 31834
* 246 31834
+ 31887 31888
* 51 31837
* 3531 31837
+ 31890 31891
= 31892 1
+ 31834 31888
+ 31837 31891
= 31895 31881
= 31891 1
+ 1 31370
+ 31834 31898
+ 5 31387
+ 31837 31900
= 31901 1
+ 31565 31898
+ 51 31903
+ 31569 31900
+ 51 31905
= 31906 246
= 31905 1
+ 31362 31898
+ 1 31909
+ 369 31900
+ 5 31911
= 31912 8
spec 31598 31370 31599
refl 31910
law 31915
subst 31913 31909 31574 31914 31916
spec 31605 31898 31606
subst 31908 31910 31840 31917 31918
refl 31904
law 31920
subst 31907 31903 31840 31919 31921
spec 31883 31898 31884
subst 31902 31904 31841 31922 31923
* 1 31834
+ 31887 31925
* 5 31837
+ 31890 31927
= 31928 1
+ 31834 31925
+ 31837 31927
= 31931 31881
= 31927 1
+ 52 31647
+ 3421 31649
= 31935 1
+ 1 31647
+ 5 31649
= 31938 8
refl 31937
law 31940
subst 31939 31647 31370 31656 31941
+ 1 31649
= 31935 31943
refl 31934
law 31945
subst 31944 52 1 3440 31946
subst 31936 31937 31898 31942 31947
spec 3447 31565 3448
subst 31933 31934 31898 31948 31949
refl 31930
law 31951
subst 31932 31925 31898 31950 31952
+ 1 31927
= 31928 31954
= 31890 1
+ 18986 31688
+ 18986 31690
= 31958 1
+ 51 31688
+ 51 31690
= 31961 246
refl 31960
law 31963
subst 31962 31688 31565 31717 31964
= 31958 31721
refl 31957
law 31967
subst 31966 18986 51 19066 31968
subst 31959 31960 31834 31965 31969
spec 30269 31565 30270
subst 31956 31957 31834 31970 31971
refl 31926
law 31973
subst 31955 31887 31834 31972 31974
subst 31929 31930 31899 31953 31975
spec 3534 31834 15843
subst 31897 31926 31899 31976 31977
subst 31897 31899 31841 31924 31978
refl 31894
law 31980
subst 31896 31888 31841 31979 31981
+ 1 31891
= 31892 31983
refl 31889
law 31985
subst 31984 31887 31834 31972 31986
subst 31893 31894 31842 31982 31987
* 31836 1
+ 55 3532
= 31989 31990
spec 3535 246 3536
spec 31991 31834 31992
subst 31839 31889 31842 31988 31993
subst 31839 31842 31377 31886 31994
* 208 1
s 31996
* 31833 31997
* 31836 31367
= 31999 31989
= 31367 1
+ 31565 51
+ 31569 51
= 32003 1
+ 51 31362
+ 1 32005
spec 16075 31362 16077
+ 31362 51
+ 1 32008
+ 369 51
+ 5 32010
= 32011 8
= 31432 31768
spec 15 31362 3067
spec 32013 51 32014
refl 32009
law 32016
subst 32012 32008 32005 32015 32017
spec 31605 51 31606
subst 32004 32009 32006 32018 32019
subst 32004 32006 31834 32007 32020
s 31565
= 1 32003
+ 31565 0
s 32024
+ 31569 0
s 32026
= 32027 208
add0 31565
law 32029
refl 32025
law 32031
subst 32028 32024 31565 32030 32032
addS 31565 0
law 32034
subst 32004 32025 32022 32033 32035
refl 32002
law 32037
subst 32023 32002 32022 32036 32038
= 31367 208
= 31366 1
* 246 1
* 3531 5
= 32043 1
+ 55 31362
+ 1464 369
= 32046 31768
refl 32045
law 32048
subst 32047 55 1 3690 32049
spec 3534 1 15843
subst 32044 32045 31565 32050 32051
= 31366 64
refl 31996
law 32054
subst 32053 208 246 8987 32055
subst 32041 32042 31565 32052 32056
refl 31997
law 32058
subst 32040 31996 31565 32057 32059
subst 32001 32022 32002 32039 32060
subst 32001 32002 31834 32021 32061
refl 31998
law 32063
subst 32000 31997 31834 32062 32064
* 1 31367
= 31368 32066
s 208
= 18546 1
+ 246 51
+ 3531 51
= 32071 1
+ 51 4479
+ 51 4448
= 32074 246
refl 32073
law 32076
subst 32075 4479 246 8970 32077
spec 8687 51 30667
subst 32072 32073 31833 32078 32079
s 246
= 1 32071
+ 246 0
s 32083
+ 3531 0
s 32085
= 32086 208
add0 246
law 32088
refl 32084
law 32090
subst 32087 32083 246 32089 32091
addS 246 0
law 32093
subst 32072 32084 32081 32092 32094
refl 32070
law 32096
subst 32082 32070 32081 32095 32097
= 18546 208
refl 32068
law 32100
subst 32099 208 246 8987 32101
subst 32069 32081 32070 32098 32102
subst 32069 32070 31833 32080 32103
* 32068 31997
refl 32105
law 32106
subst 32067 32068 31833 32104 32107
subst 31369 31998 31835 32065 32108
subst 31369 31835 31377 31995 32109
subst 31369 31377 31380 31832 32110
subst 31365 208 5 26031 32111
mp 31358 31359 32112
intro 32113
mp 31355 3067 32114
intro 32115
gen 32116
mp 211 26024 32117
intro 32118
dne 32119
intro 32120
gen 32121
mp 377 31349 32122
intro 32123
spec 213 1 3067
mp 207 32125 24632
intro 32126
gen 32127
mp 368 32124 32128
intro 32129
imp 346 89
all 32131
= 27273 17
imp 32133 89
all 32134
imp 32135 89
imp 32136 89
imp 646 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
spec 330 22016 3067
spec 32142 17 32143
imp 654 89
all 32145
imp 32146 89
spec 32145 1 3067
imp 27280 654
* 411 1
+ 32150 5
= 32151 542
imp 32152 89
all 32153
imp 32154 89
imp 32155 89
imp 3031 32156
imp 32157 89
imp 32158 18149
all 32159
= 339 549
imp 32161 89
all 32162
imp 32163 89
imp 32164 89
imp 337 32165
imp 32166 89
= 549 348
imp 32168 89
all 32169
imp 32170 89
imp 32171 89
imp 337 32172
imp 32173 89
imp 32167 32174
all 32175
all 32176
spec 359 127 3067
spec 32177 17 32178
spec 32160 5 32179
spec 32149 1 32180
mp 346 32181 3067
mp 355 32148 32182
intro 32183
mp 32147 3067 32184
intro 32185
gen 32186
mp 32132 32144 32187
intro 32188
dne 32189
gen 32190
gen 32191
gen 32192
mp 366 32130 32193
intro 32194
mp 345 3067 27402
intro 32196
dne 32197
mp 337 3067 32198
mp 343 3067 3067
intro 32200
intro 32201
mp 345 3067 32202
intro 32203
dne 32204
spec 494 1 3067
= 1 27415
subst 32207 339 142 3067 27423
subst 10449 339 348 27424 32208
mp 349 32206 32209
intro 32210
mp 496 3067 32211
intro 32212
gen 32213
mp 342 32205 32214
intro 32215
dne 32216
mp 352 32199 32217
intro 32218
intro 32219
gen 32220
gen 32221
gen 32222
gen 32223
mp 360 32195 32224
intro 32225
= 319 183
imp 32227 89
all 32228
imp 32229 89
imp 32230 89
imp 317 32231
imp 32232 89
imp 32233 89
all 32234
imp 32235 89
imp 329 32236
all 32237
= 26036 0
imp 32239 89
all 32240
imp 32241 89
imp 32242 89
imp 26035 32243
imp 32244 89
imp 32245 89
all 32246
imp 32247 89
ind 329
+ 58 0
= 32250 0
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
imp 250 32255
imp 32256 89
spec 32246 0 3067
mp 250 3067 30637
* 208 0
+ 32260 0
= 32261 0
spec 32252 0 3067
* 6 0
+ 32264 0
= 32265 1
mul0 208
law 32267
add0 32260
law 32269
subst 32266 32260 0 32268 32270
mp 32262 32263 32271
intro 32272
mp 32254 32259 32273
intro 32274
mp 32257 32258 32275
intro 32276
mp 32248 32249 32277
+ 601 5
= 32279 313
imp 32280 89
all 32281
imp 32282 89
imp 32283 89
imp 4114 32284
imp 32285 89
imp 32286 89
all 32287
imp 32288 89
mp 323 3067 3067
intro 32290
intro 32291
mp 325 3067 32292
intro 32293
dne 32294
+ 17249 5
= 32296 591
imp 32297 89
all 32298
imp 32299 89
imp 32300 89
imp 12059 32301
imp 32302 89
imp 32303 89
all 32304
imp 32305 89
= 6 313
imp 32307 89
= 18348 591
imp 32309 89
all 32310
imp 32311 89
+ 601 183
= 32313 313
imp 32314 89
all 32315
imp 32316 89
imp 32317 89
imp 32312 32318
imp 32319 89
spec 32304 6 3067
imp 4447 89
= 15968 5
imp 32323 89
all 32324
imp 32325 89
imp 32322 32326
imp 4134 32327
spec 225 6 3067
spec 32328 313 32329
mp 26785 32330 3067
mp 32308 32331 3067
mp 32312 3067 32332
+ 318 6
= 32334 183
spec 32315 1 3067
+ 598 183
= 32337 1
s 319
s 27445
= 32340 208
refl 32339
law 32342
subst 32341 319 17 3067 32343
addS 318 5
law 32345
subst 32338 32339 183 32344 32346
mp 32335 32336 32347
intro 32348
mp 32317 32333 32349
intro 32350
mp 32320 32321 32351
intro 32352
mp 32306 3067 32353
intro 32354
+ 601 0
= 32356 313
imp 32357 89
all 32358
imp 32359 89
imp 32360 89
imp 4319 32361
imp 32362 89
spec 32304 0 3067
spec 250 127 3067
mp 4319 3067 32365
* 313 208
+ 32367 0
= 32368 183
spec 32358 208 3067
+ 27862 0
= 32371 1
+ 318 313
= 27707 1
+ 64 1
+ 64 183
= 32375 32376
= 1 591
= 1 183
refl 6
law 32380
subst 32379 6 313 3067 32381
refl 313
law 32383
subst 32378 313 6 32382 32384
+ 58 6
refl 32386
law 32387
subst 32377 6 313 32385 32388
subst 32374 32334 183 32347 32389
mulS 313 1
law 32391
add0 32367
law 32393
subst 32372 32367 32373 32392 32394
subst 32372 32373 183 32390 32395
mp 32369 32370 32396
intro 32397
mp 32360 32366 32398
intro 32399
mp 32363 32364 32400
intro 32401
mp 32306 3067 32402
intro 32403
mp 32308 32355 32404
intro 32405
dne 32406
mp 32306 3067 32407
intro 32408
gen 32409
mp 322 32295 32410
intro 32411
dne 32412
intro 32413
mp 325 3067 27598
intro 32415
dne 32416
mp 317 32414 32417
mp 32289 3067 32418
intro 32419
gen 32420
mp 328 3067 32421
intro 32422
dne 32423
intro 32424
gen 32425
mp 32238 32278 32426
gen 32427
mp 331 32226 32428
intro 32429
= 8 313
imp 32431 89
all 32432
imp 32433 89
imp 32434 298
imp 259 32435
all 32436
imp 32437 302
imp 32438 89
imp 32439 89
imp 259 32440
imp 32441 89
imp 32442 89
all 32443
imp 32444 89
imp 310 32445
all 32446
imp 815 298
imp 259 32448
all 32449
imp 32450 215
imp 32451 89
imp 32452 89
imp 259 32453
imp 32454 89
imp 32455 89
all 32456
imp 32457 89
ind 310
= 59 183
imp 32460 89
all 32461
imp 32462 89
imp 815 32463
imp 259 32464
all 32465
imp 117 89
imp 32466 32467
imp 32468 89
imp 32469 89
imp 250 32470
imp 32471 89
spec 32456 208 3067
spec 196 0 3067
spec 24333 1 24334
spec 24332 0 32475
mp 259 32476 3067
mp 815 32477 3067
mp 2154 32474 32478
intro 32479
dne 32480
intro 32481
intro 32482
gen 32483
mp 32466 3067 32484
mp 117 32485 27255
intro 32486
mp 32469 32259 32487
intro 32488
mp 32472 32473 32489
intro 32490
mp 32458 32459 32491
= 8 591
imp 32493 89
all 32494
imp 32495 89
imp 32496 298
imp 259 32497
all 32498
imp 32499 14458
imp 32500 89
imp 32501 89
imp 259 32502
imp 32503 89
imp 32504 89
all 32505
imp 32506 89
* 5 183
= 246 32508
imp 32509 89
all 32510
imp 32511 89
* 17 313
= 59 32513
imp 32514 89
all 32515
imp 32516 89
imp 32434 32517
imp 259 32518
all 32519
= 128 32508
imp 32521 89
all 32522
imp 32523 89
imp 32524 89
imp 32520 32525
imp 32526 89
imp 32527 89
imp 32512 32528
imp 32529 89
spec 32505 31810 3067
spec 266 1 3067
spec 265 6 32532
mp 259 32533 3067
mp 4304 32534 4340
mp 32512 3067 32535
imp 32379 89
spec 19507 183 19509
imp 393 446
imp 259 32539
spec 32540 1 3067
mp 259 32541 3067
spec 281 17 12640
spec 224 183 12638
mp 32434 32544 3067
mp 32537 32545 3067
mp 317 32543 32546
mp 294 32542 32547
mp 298 32538 32548
mp 32517 3067 32549
intro 32550
= 64 32508
spec 32515 5 3067
= 7155 32513
subst 4539 1 183 3067 4541
* 1 313
= 318 32556
spec 66 183 3067
spec 32557 5 32558
subst 32554 183 1 32555 32559
mp 32552 32553 32560
intro 32561
mp 32517 3067 32562
intro 32563
mp 32537 32551 32564
intro 32565
dne 32566
intro 32567
intro 32568
gen 32569
mp 32520 3067 32570
= 8 32508
imp 32572 89
all 32573
imp 32574 89
spec 4232 1 4233
spec 5914 31810 32576
mp 136 32577 3067
spec 289 1 3067
spec 288 6 32579
mp 4304 32580 4340
mp 32575 32578 32581
mp 32524 32571 32582
intro 32583
mp 32527 32536 32584
intro 32585
mp 32530 32531 32586
intro 32587
intro 32588
mp 136 3067 3067
intro 32590
intro 32591
mp 303 3067 32592
intro 32593
dne 32594
mp 136 32589 32595
intro 32596
mp 301 3067 3067
intro 32598
intro 32599
mp 303 3067 32600
intro 32601
dne 32602
mp 301 32597 32603
intro 32604
mp 304 3067 3067
intro 32606
intro 32607
mp 306 3067 32608
intro 32609
dne 32610
mp 304 32605 32611
intro 32612
mp 306 3067 26751
intro 32614
dne 32615
mp 259 32613 32616
intro 32617
mp 307 32618 3067
mp 32507 3067 32619
intro 32620
gen 32621
mp 309 3067 32622
intro 32623
dne 32624
intro 32625
gen 32626
mp 32447 32492 32627
gen 32628
mp 312 32430 32629
intro 32630
+ 19671 1
= 32632 69
imp 32633 89
all 32634
imp 32635 89
= 25 19671
imp 32637 89
all 32638
imp 32639 89
= 128 22343
imp 32641 89
all 32642
imp 32643 89
+ 22343 1
= 32645 5
imp 32646 89
all 32647
imp 32648 89
imp 32649 136
imp 32644 32650
spec 5915 3421 5916
spec 32651 59 32652
= 5 3421
spec 27961 3421 27962
= 1 19671
refl 3421
law 32657
subst 32656 3421 5 22476 32658
mp 32654 32655 32659
mp 32640 32653 32660
= 32645 163
imp 32662 89
all 32663
imp 32664 89
imp 259 32665
imp 4300 32666
= 162 749
imp 32668 89
all 32669
imp 32670 89
imp 123 32671
imp 5971 32672
all 32673
= 14122 163
imp 32675 89
all 32676
imp 32677 89
imp 123 32678
imp 24371 32679
all 32680
all 32681
spec 172 5 3067
spec 32682 5 32683
spec 32674 51 32684
spec 32667 1 32685
mp 20246 32686 20268
mp 259 32687 3067
mp 32636 32661 32688
intro 32689
gen 32690
gen 32691
mp 290 32631 32692
intro 32693
+ 4385 1
= 32695 4448
imp 32696 89
all 32697
imp 32698 89
= 10895 18
imp 32700 89
all 32701
imp 32702 89
imp 32703 5912
all 32704
spec 181 5 3067
spec 32705 1 32706
spec 179 51 32707
= 184 4448
imp 32709 89
all 32710
imp 32711 89
= 32695 183
imp 32713 89
all 32714
imp 32715 89
+ 3544 1
= 32717 313
imp 32718 89
all 32719
imp 32720 89
= 32717 5
imp 32722 89
all 32723
imp 32724 89
imp 4134 32725
imp 32721 32726
+ 3549 1
= 32728 17
imp 32729 89
all 32730
imp 32731 89
= 32728 5
imp 32733 89
all 32734
imp 32735 89
imp 123 32736
imp 32732 32737
all 32738
spec 140 4448 3067
spec 32739 6 32740
spec 32727 4479 32741
= 4448 6
imp 4453 32725
spec 125 4448 3067
spec 32744 6 32745
subst 32379 6 3531 4470 32381
subst 4453 3531 6 32747 4451
mp 32743 32746 32748
mp 32716 32742 32749
= 7 4448
imp 32751 89
all 32752
imp 32753 89
imp 201 4134
imp 15867 32755
spec 5770 208 5771
spec 32756 4479 32757
mp 188 32758 3067
= 208 4479
imp 8968 201
spec 125 208 3067
spec 32761 4479 32762
subst 8971 4479 246 8970 8985
subst 8968 246 4479 32764 8987
mp 32760 32763 32765
mp 32754 32759 32766
mp 32712 32750 32767
mp 32699 32708 32768
intro 32769
gen 32770
gen 32771
mp 283 32694 32772
intro 32773
= 751 378
imp 32775 89
all 32776
imp 32777 89
* 127 64
= 32779 69
spec 32776 64 3067
* 142 4361
= 32782 1
* 268 5
* 749 17
= 32785 7155
refl 32784
law 32787
subst 32786 268 17 3067 32788
= 1 32785
spec 3645 5 3651
subst 32790 32784 32779 32791 32788
subst 32783 32784 69 32789 32792
mp 32780 32781 32793
intro 32794
mp 32778 3067 32795
intro 32796
gen 32797
mp 271 3067 32798
intro 32799
dne 32800
intro 32801
gen 32802
gen 32803
gen 32804
mp 280 32774 32805
intro 32806
+ 18986 1
= 32808 69
imp 32809 89
all 32810
imp 32811 89
= 246 18986
imp 32813 89
all 32814
imp 32815 89
= 32808 5
imp 32817 89
all 32818
imp 32819 89
imp 32820 259
imp 32816 32821
spec 24333 18986 24334
spec 32822 59 32823
= 51 18986
= 51 1
imp 32826 259
spec 125 51 3067
spec 32827 18986 32828
= 1 18986
refl 18986
law 32831
subst 32830 18986 51 19066 32832
mp 32825 32829 32833
mp 32816 32824 32834
= 32808 163
imp 32836 89
all 32837
imp 32838 89
imp 259 32839
imp 523 32840
= 4320 749
imp 32842 89
all 32843
imp 32844 89
imp 123 32845
imp 389 32846
all 32847
spec 4335 5 4336
spec 32848 51 32849
spec 32841 1 32850
mp 255 32851 3067
mp 259 32852 3067
mp 32812 32835 32853
intro 32854
intro 32855
gen 32856
gen 32857
mp 267 32807 32858
intro 32859
gen 24654
mp 251 32860 32861
intro 32862
= 236 235
= 235 13139
imp 32865 2489
imp 1144 32866
= 13139 236
imp 32868 1051
imp 5912 32869
all 32870
spec 241 5 3067
spec 32871 17 32872
spec 32867 1 32873
mp 405 32874 14462
* 127 6
= 1 32876
refl 235
law 32878
subst 32877 235 236 3067 32879
mp 32864 32875 32880
subst 863 5 17 32881 3344
mp 37 3067 32882
intro 32883
= 13139 235
imp 32885 14260
imp 147 32886
= 8930 236
imp 32888 24251
imp 4225 32889
all 32890
spec 241 17 3067
spec 32891 5 32892
spec 32887 1 32893
mp 132 32894 3067
mp 237 32895 3067
mp 37 3067 32896
intro 32897
mp 14437 32884 32898
intro 32899
dne 32900
intro 32901
gen 32902
gen 32903
gen 32904
mp 245 32863 32905
intro 32906
= 31810 0
= 142 143
= 1 3554
refl 3552
law 32911
subst 32910 3552 127 3558 32912
subst 32909 0 1 4542 32913
subst 17261 128 17 3067 32914
intro 32915
= 32375 0
= 13922 0
imp 32918 206
spec 233 64 3067
spec 32919 1 32920
+ 4361 5
= 32922 1
= 1 32508
mulS 1 5
law 32925
refl 31810
law 32927
subst 32924 31810 32375 32926 32928
subst 32923 31810 0 3067 32929
mp 32917 32921 32930
mp 206 32916 32931
intro 32932
+ 32876 31810
+ 32876 0
= 32934 32935
+ 1 32508
= 32937 8973
= 32508 0
imp 32938 32939
+ 1 32513
= 32941 13
= 32513 5
imp 32942 32943
all 32944
spec 46 31810 3067
spec 32945 0 32946
spec 32940 32876 32947
* 142 183
+ 32949 32508
= 32950 1
* 128 6
* 5972 183
= 32953 1
* 17 6
* 127 183
= 32956 1
+ 32949 0
= 1 32958
add0 32876
law 32960
refl 32935
law 32962
subst 32959 32935 32876 32961 32963
= 1 32949
refl 32876
law 32966
subst 32965 32876 32955 3067 32967
subst 32957 32876 32935 32964 32968
* 1 183
= 32953 32970
refl 32952
law 32972
subst 32971 128 17 3067 32973
subst 32954 32955 32935 32969 32974
+ 64 15777
+ 1 32976
= 1 32953
* 4389 3531
* 5735 4370
= 32980 1
+ 1 64
+ 32982 15777
+ 30874 1
+ 5 13922
= 32984 32985
spec 22 64 3406
spec 32986 15777 32987
* 1 3531
* 127 3531
+ 32989 32990
* 5 4370
* 142 4370
+ 32992 32993
= 32994 1
+ 32982 32990
+ 30874 32993
= 32997 32984
= 32993 1
+ 127 13286
spec 3546 13286 3547
+ 22343 163
+ 8944 161
= 33003 1
+ 127 163
+ 142 161
= 33006 143
refl 33005
law 33008
subst 33007 163 13286 13323 33009
= 33003 31158
spec 53 127 3067
refl 33002
law 33013
subst 33011 22343 127 33012 33014
subst 33004 33005 33000 33010 33015
= 8941 8945
spec 30944 51 30945
spec 33017 5 33018
subst 32999 33002 33000 33016 33019
subst 32999 33000 15777 33001 33020
refl 32996
law 33022
subst 32998 32990 15777 33021 33023
+ 1 32993
= 32994 33025
= 32992 1
+ 52 64
+ 3421 4361
= 33029 22064
refl 33028
law 33031
subst 33030 52 1 3440 33032
spec 3447 5 3448
subst 33027 33028 32982 33033 33034
refl 32991
law 33036
subst 33026 32989 32982 33035 33037
subst 32995 32996 32983 33024 33038
* 5735 1
+ 59 751
= 33040 33041
spec 79 127 19328
spec 33042 3531 33043
subst 32981 32991 32983 33039 33044
subst 32981 32983 32977 32988 33045
* 4389 6
* 5735 183
= 33048 33040
refl 33047
law 33050
subst 33049 6 3531 4470 33051
spec 3546 1 3547
subst 32971 128 4389 33053 32973
subst 32954 33047 32979 33052 33054
subst 32954 32979 32977 33046 33055
subst 32978 32952 32977 33056 32973
+ 15777 32982
+ 1189 142
+ 33059 30874
= 33060 1
+ 64 127
+ 1 33062
+ 13286 33063
+ 4361 142
+ 5 33065
+ 1189 33066
= 33067 1
+ 13286 33062
+ 1 33069
+ 1189 33065
+ 5 33071
= 33072 8
+ 1189 13922
+ 4361 15786
= 33074 33075
spec 31050 64 31051
spec 33076 127 33077
refl 33070
law 33079
subst 33073 33069 32976 33078 33080
spec 31050 1 31051
spec 15788 33062 33082
subst 33068 33070 32977 33081 33083
+ 127 32982
+ 13286 33085
+ 142 30874
+ 1189 33087
= 33088 15786
= 33087 1
+ 127 64
+ 1 33091
+ 142 4361
+ 5 33093
= 33094 8
spec 3546 64 3547
refl 33092
law 33097
subst 33095 33091 33062 33096 33098
spec 10879 64 28759
subst 33090 33092 33063 33099 33100
refl 33086
law 33102
subst 33089 33085 33063 33101 33103
+ 33059 1
+ 1189 143
= 33105 33106
+ 13283 5
+ 33108 1
= 33109 31047
all 33110
spec 23 13286 3067
spec 33111 127 33112
spec 33107 32982 33113
subst 33061 33086 33064 33104 33114
subst 33061 33064 32977 33084 33115
+ 15777 31810
+ 33059 32508
= 33118 33105
= 32508 1
= 32508 59
subst 33121 6 3531 4470 32928
subst 33120 32989 32982 33035 33122
refl 33117
law 33124
subst 33119 31810 32982 33123 33125
= 32950 32937
= 32949 1
= 32949 751
subst 33129 6 3531 4470 32967
subst 33128 32990 15777 33021 33130
refl 32934
law 33132
subst 33127 32876 15777 33131 33133
subst 32951 33117 33058 33126 33134
subst 32951 33058 32977 33116 33135
subst 32951 32977 32952 33057 33136
subst 32951 32952 32935 32975 33137
mp 32936 32948 33138
mp 32908 32933 33139
mp 14260 3067 33140
intro 33141
gen 33142
mp 131 3067 33143
intro 33144
dne 33145
intro 33146
intro 33147
gen 33148
gen 33149
gen 33150
mp 242 32907 33151
intro 33152
+ 5 208
= 33154 0
= 208 0
imp 33155 33156
imp 232 33157
all 33158
= 8973 0
imp 33160 2149
ind 232
mp 33161 33162 19470
= 9 0
nz 8
law 33165
s 18
= 33167 1
+ 17 6
= 1 33169
addS 5 1
law 33171
refl 33154
law 33173
subst 33170 33154 9 33172 33174
subst 33168 33154 0 3067 33175
mp 33164 33166 33176
intro 33177
dne 33178
intro 33179
intro 33180
gen 33181
mp 33159 33163 33182
gen 33183
mp 234 33153 33184
intro 33185
spec 5770 1 5771
spec 4136 5 33187
spec 10317 1 10318
mp 123 33189 3067
mp 202 33190 3067
mp 201 33188 33191
mp 219 33192 3067
mp 5847 5848 33193
intro 33194
dne 33195
intro 33196
intro 33197
gen 33198
gen 33199
mp 230 33186 33200
intro 33201
mp 207 32125 3067
spec 4150 1 3067
+ 591 5
= 33205 1
= 1 148
refl 150
law 33208
subst 33207 150 17 3067 33209
subst 843 17 150 33210 15568
= 33205 143
+ 51 4389
+ 127 208
+ 142 6
= 1 33215
= 33215 1
+ 142 3531
= 33218 1
+ 51 5972
= 33220 246
refl 16062
law 33222
subst 33221 128 4389 33053 33223
spec 16952 1 16958
subst 33219 16062 33213 33224 33225
= 33215 143
refl 33214
law 33228
subst 33227 208 246 8987 33229
subst 33217 17040 33213 33226 33230
subst 33216 33214 33213 33231 33229
+ 3515 5
= 33233 1
spec 8684 1 8690
subst 33234 16062 33213 33224 33235
= 33205 13
refl 695
law 33238
subst 33237 313 3513 3568 33239
subst 33206 16061 33213 33236 33240
subst 33206 33213 33214 33232 33241
subst 33212 208 5 26031 33242
subst 33206 150 17 33211 33243
mp 4127 33204 33244
intro 33245
mp 4152 3067 33246
intro 33247
gen 33248
mp 211 33203 33249
intro 33250
dne 33251
mp 4130 3067 33252
intro 33253
= 127 128
subst 33255 0 1 4542 6103
subst 4261 25 5 3067 33256
mp 37 3067 33257
intro 33258
dne 33259
mp 4130 3067 33260
intro 33261
mp 207 33254 33262
intro 33263
dne 33264
mp 4130 3067 33265
intro 33266
gen 33267
mp 122 3067 33268
intro 33269
dne 33270
intro 33271
intro 33272
gen 33273
gen 33274
mp 226 33202 33275
intro 33276
imp 201 89
imp 33278 16033
all 33279
imp 221 33280
all 33281
imp 112 89
imp 33283 815
all 33284
ind 221
mp 112 3067 4549
intro 33287
dne 33288
intro 33289
gen 33290
mp 33285 33286 33291
spec 189 17 4141
spec 14459 1 3067
spec 16137 1 16138
mp 136 33295 3067
subst 5767 208 5 26031 33296
mp 4130 3067 33297
intro 33298
mp 302 33294 33299
mp 294 33293 33300
subst 32496 208 5 26031 33301
mp 16037 3067 33302
intro 33303
gen 33304
mp 211 33203 33305
intro 33306
dne 33307
mp 16033 3067 33308
intro 33309
spec 112 6 3067
subst 32434 0 1 4542 33311
mp 16033 3067 33312
intro 33313
mp 207 33310 33314
intro 33315
dne 33316
intro 33317
gen 33318
intro 33319
gen 33320
mp 33282 33292 33321
mp 222 33277 33322
intro 33323
imp 33156 89
= 6 208
imp 33326 89
all 33327
imp 33328 89
imp 33325 33329
imp 213 33330
all 33331
imp 2149 89
= 0 208
imp 33334 89
all 33335
imp 33336 89
imp 33333 33337
ind 213
mp 2149 3067 4523
intro 33340
dne 33341
intro 33342
mp 33338 33339 33343
= 208 208
spec 33327 1 3067
refl 208
law 33347
mp 33345 33346 33348
intro 33349
intro 33350
intro 33351
gen 33352
mp 33332 33344 33353
mp 214 33324 33354
intro 33355
mp 201 33188 3067
spec 125 1 3067
spec 124 5 33358
subst 863 5 1 3067 3344
mp 4539 33359 33360
mp 219 33357 33361
mp 5847 5848 33362
intro 33363
intro 33364
gen 33365
gen 33366
mp 205 33356 33367
intro 33368
nz 1
law 33370
= 33154 4454
+ 1 6
= 33373 8973
= 6 0
imp 33374 33375
= 16043 13
= 183 5
imp 33377 33378
all 33379
spec 46 208 3067
spec 33380 0 33381
spec 33376 5 33382
= 33169 1
subst 30648 5 4454 15041 3067
+ 17 3531
= 33386 1
spec 16902 1 16903
subst 33387 8686 30645 30655 33388
= 33169 25
subst 33390 208 246 8987 33174
subst 33384 16074 30645 33389 33391
subst 33384 30645 7 30665 33392
subst 33384 7 4454 33385 33393
mp 33372 33383 33394
mp 33156 33371 33395
mp 89 3067 33396
intro 33397
gen 33398
mp 194 3067 33399
intro 33400
dne 33401
intro 33402
gen 33403
mp 197 33369 33404
intro 33405
spec 15865 1 3067
= 16049 208
subst 863 5 25 6075 3344
s 25
= 1 16891
= 16891 1
+ 42 51
= 16897 1
+ 1 4385
= 16905 8
refl 33415
law 33417
subst 33416 4385 4370 4392 33418
= 5849 7228
spec 22 17 3406
spec 33420 51 33421
subst 33414 33415 16073 33419 33422
subst 33414 16073 16048 16078 33423
s 42
= 1 16897
+ 42 0
s 33427
= 16920 208
add0 42
law 33430
refl 33428
law 33432
subst 33429 33427 42 33431 33433
addS 42 0
law 33435
subst 33414 33428 33425 33434 33436
refl 33413
law 33438
subst 33426 33413 33425 33437 33439
= 16891 208
refl 33410
law 33442
subst 33441 25 42 5776 33443
subst 33412 33425 33413 33440 33444
subst 33412 33413 16048 33424 33445
subst 33411 33410 16048 33446 33443
subst 16051 16048 33410 33447 16071
subst 33408 25 5 33409 33448
mp 185 33407 33449
intro 33450
mp 15867 3067 33451
intro 33452
gen 33453
mp 122 3067 33454
intro 33455
dne 33456
intro 33457
gen 33458
gen 33459
mp 191 33406 33460
intro 33461
spec 145 1 3067
+ 128 5
= 33464 18
= 10895 128
= 5972 127
imp 33466 33467
= 5984 8
= 5983 5
imp 33469 33470
all 33471
spec 40 128 3067
spec 33472 17 33473
spec 33468 5 33474
+ 5972 17
= 33476 1
+ 1 2653
+ 148 5
= 1 33479
= 33479 1
+ 2018 5
= 33482 1
+ 5 4389
spec 32 127 7232
+ 17 5972
= 33486 25
refl 7228
law 33488
subst 33487 128 4389 33053 33489
spec 16912 1 16913
subst 33483 7228 33484 33490 33491
subst 33483 33484 33478 33485 33492
= 33479 13
refl 174
law 33495
subst 33494 150 2653 16936 33496
subst 33481 5849 33478 33493 33497
subst 33480 174 33478 33498 33496
+ 4389 5
+ 5735 17
= 33501 1
+ 1 150
+ 5 148
= 33504 8
refl 33503
law 33506
subst 33505 150 2653 16936 33507
+ 5735 1
= 33509 10878
spec 22 127 3406
spec 33510 5 33511
subst 33502 33503 33478 33508 33512
= 33476 42
refl 33464
law 33515
subst 33514 128 4389 33053 33516
subst 33477 33500 33478 33513 33517
subst 33477 33478 174 33499 33518
subst 33477 174 18 3067 33519
mp 33465 33475 33520
mp 129 33463 33521
intro 33522
mp 147 3067 33523
intro 33524
gen 33525
mp 177 3067 33526
intro 33527
dne 33528
intro 33529
gen 33530
gen 33531
gen 33532
mp 182 33462 33533
intro 33534
= 14034 161
imp 33536 89
all 33537
imp 33538 89
+ 13291 1
= 33540 1123
imp 33541 89
all 33542
imp 33543 89
+ 13286 751
+ 1123 33545
= 33546 161
spec 33542 33545 3067
+ 1189 64
+ 13291 33549
= 33550 3623
= 1 5996
refl 505
law 33553
subst 33552 505 142 3067 33554
subst 3357 142 505 33555 3359
* 5996 5
+ 1189 33557
+ 13291 33558
* 5996 1
= 33559 33560
= 1 5972
refl 128
law 33563
subst 33562 128 17 3067 33564
subst 843 17 128 33565 15568
= 33559 1
+ 7104 19295
+ 64 33568
* 505 128
* 5996 5972
= 1 33571
= 33571 1
* 5742 4389
+ 17 542
* 33575 5735
= 33576 1
+ 64 13286
+ 7104 13283
+ 33578 33579
+ 4361 1189
+ 10868 19795
+ 33581 33582
= 33583 1
+ 13286 33579
+ 64 33585
+ 1189 33582
+ 4361 33587
= 33588 13922
+ 1189 10873
+ 10868 15786
= 33590 33591
spec 31050 7104 31051
spec 33592 13283 33593
refl 33586
law 33595
subst 33589 33585 33568 33594 33596
+ 33581 1
= 33598 33075
spec 21980 13286 21981
spec 33599 33579 33600
subst 33584 33586 33569 33597 33601
* 5 4389
* 394 4389
+ 33603 33604
* 17 5735
* 542 5735
+ 33606 33607
= 33608 1
+ 33578 33604
+ 33581 33607
= 33611 33598
= 33607 1
+ 914 1123
+ 1148 13291
= 33615 1
+ 7104 1123
+ 10868 13291
= 33618 10873
refl 33617
law 33620
subst 33619 1123 13283 13294 33621
+ 1 13291
= 33615 33623
refl 33614
law 33625
subst 33624 914 7104 10905 33626
subst 33616 33617 33579 33622 33627
spec 25891 1 25892
spec 8960 127 33629
subst 33613 33614 33579 33628 33630
refl 33610
law 33632
subst 33612 33604 33579 33631 33633
+ 1 33607
= 33608 33635
= 33606 1
+ 59 13286
+ 69 1189
= 33639 30896
refl 33638
law 33641
subst 33640 59 64 12909 33642
spec 28516 1 28517
spec 72 127 33644
subst 33637 33638 33578 33643 33645
refl 33605
law 33647
subst 33636 33603 33578 33646 33648
subst 33609 33610 33580 33634 33649
* 33575 1
+ 70 2071
= 33651 33652
* 150 1
+ 268 59
= 33654 33655
all 33656
spec 80 5 3067
spec 33657 394 33658
spec 33653 4389 33659
subst 33577 33605 33580 33650 33660
subst 33577 33580 33569 33602 33661
* 5742 128
* 33575 5972
= 33664 33651
refl 33663
law 33666
subst 33665 128 4389 33053 33667
* 1 5972
= 33571 33669
spec 7164 5 7165
refl 33570
law 33672
subst 33670 505 5742 33671 33673
subst 33573 33663 33574 33668 33674
subst 33573 33574 33569 33662 33675
subst 33572 33570 33569 33676 33673
+ 7104 13286
+ 64 33678
+ 13283 33679
+ 10868 1189
+ 4361 33681
+ 19795 33682
= 33683 1
+ 13283 33678
+ 64 33685
+ 19795 33681
+ 4361 33687
= 33688 13922
= 33687 1
+ 7104 19262
+ 19795 1189
+ 10868 33692
= 33693 10873
+ 19795 1
+ 1 19795
= 33695 33696
spec 15 13283 3067
spec 33697 13286 33698
refl 33691
law 33700
subst 33694 19262 19295 33699 33701
+ 19795 10873
+ 10868 33695
= 33703 33704
+ 13610 8
+ 13610 1
+ 5 33707
= 33706 33708
all 33709
spec 34 13283 3067
spec 33710 7104 33711
spec 33705 13286 33712
subst 33690 33691 33568 33702 33713
refl 33686
law 33715
subst 33689 33685 33568 33714 33716
+ 19795 13922
+ 4361 33695
= 33718 33719
spec 33710 64 33711
spec 33720 33678 33721
subst 33684 33686 33569 33717 33722
* 505 1
+ 13286 33724
+ 13283 33725
+ 19795 33558
= 33727 33695
= 33558 1
+ 64 7104
+ 13286 33730
+ 4361 10868
+ 1189 33732
= 33733 1
+ 13286 7104
+ 64 33735
+ 1189 10868
+ 4361 33737
= 33738 13922
spec 30897 7104 30898
refl 33736
law 33741
subst 33739 33735 33678 33740 33742
spec 33076 7104 33077
subst 33734 33736 33679 33743 33744
= 33558 15786
= 33557 1
* 33575 5
= 33748 1
+ 69 1148
= 33750 1
+ 64 914
+ 4361 1148
= 33753 13922
refl 33752
law 33755
subst 33754 914 7104 10905 33756
= 33750 10909
refl 19326
law 33759
subst 33758 59 64 12909 33760
subst 33751 33752 33730 33757 33761
spec 33653 1 33659
subst 33749 19326 33730 33762 33763
= 33557 64
refl 33724
law 33766
subst 33765 505 5742 33671 33767
subst 33747 19325 33730 33764 33768
refl 33725
law 33770
subst 33746 33724 33730 33769 33771
subst 33729 33731 33679 33745 33772
refl 33726
law 33774
subst 33728 33725 33679 33773 33775
+ 1 33558
= 33559 33777
+ 1123 33725
refl 33779
law 33780
subst 33778 1123 13283 13294 33781
subst 33567 33726 33680 33776 33782
subst 33567 33680 33569 33723 33783
subst 33567 33569 33570 33677 33784
subst 33561 128 17 33566 33785
subst 33551 505 142 33556 33786
mp 33547 33548 33787
intro 33788
mp 33544 3067 33789
intro 33790
gen 33791
mp 131 3067 33792
intro 33793
dne 33794
mp 33539 3067 33795
intro 33796
gen 33797
mp 146 3067 33798
intro 33799
dne 33800
intro 33801
intro 33802
gen 33803
gen 33804
gen 33805
gen 33806
mp 173 33535 33807
intro 33808
+ 10827 1
= 33810 148
imp 33811 89
all 33812
imp 33813 89
+ 1756 1
= 33815 10827
imp 33816 89
all 33817
imp 33818 89
+ 10827 8
= 33820 148
spec 33817 8 3067
+ 1756 18
= 33823 4389
= 33823 5997
= 33823 1
+ 5 10622
+ 1 33827
+ 505 128
+ 5996 5972
= 1 33830
= 33830 1
+ 5742 4389
+ 33575 5735
= 33834 1
+ 1 10622
+ 5 33836
spec 32 10622 7232
+ 394 4389
+ 5 33839
+ 542 5735
+ 17 33841
= 33842 25
= 33841 1
+ 1 10827
+ 5 1756
= 33846 8
spec 7164 127 7165
refl 33845
law 33849
subst 33847 10827 10622 33848 33850
spec 21728 1 21729
spec 25242 127 33852
subst 33844 33845 33836 33851 33853
refl 33840
law 33855
subst 33843 33839 33836 33854 33856
+ 33575 1
= 33858 21723
spec 7266 394 7267
spec 33859 4389 33860
subst 33835 33840 33837 33857 33861
subst 33835 33837 33828 33838 33862
+ 5742 128
+ 33575 5972
= 33865 33858
refl 33864
law 33867
subst 33866 128 4389 33053 33868
+ 1 5972
= 33830 33870
refl 33829
law 33872
subst 33871 505 5742 33671 33873
subst 33832 33864 33833 33869 33874
subst 33832 33833 33828 33863 33875
subst 33831 33829 33828 33876 33873
+ 10622 13
+ 15113 5824
= 33879 1
+ 1 5742
+ 127 33881
+ 5 33575
+ 142 33883
= 33884 1
+ 127 5742
+ 1 33886
+ 142 33575
+ 5 33888
= 33889 8
+ 142 25
= 33891 16911
spec 16956 5 16957
spec 33892 394 33893
refl 33887
law 33895
subst 33890 33886 33827 33894 33896
spec 10879 5742 28759
subst 33885 33887 33828 33897 33898
+ 394 13
+ 127 33900
+ 542 5824
+ 142 33902
= 33903 143
= 33902 1
+ 1 505
+ 5 5996
= 33907 8
refl 33906
law 33909
subst 33908 505 5742 33671 33910
spec 25242 5 33852
subst 33905 33906 33881 33911 33912
refl 33901
law 33914
subst 33904 33900 33881 33913 33915
+ 15113 1
+ 142 2669
= 33917 33918
= 25691 16953
all 33920
spec 23 127 3067
spec 33921 394 33922
spec 33919 13 33923
subst 33880 33901 33882 33916 33924
subst 33880 33882 33828 33899 33925
+ 10622 8
+ 15113 18
= 33928 33917
refl 33927
law 33930
subst 33929 8 13 25656 33931
+ 1 18
= 33823 33933
refl 33820
law 33935
subst 33934 10827 10622 33848 33936
subst 33826 33927 33878 33932 33937
subst 33826 33878 33828 33926 33938
subst 33826 33828 33829 33877 33939
subst 33825 128 17 33566 33940
subst 33824 505 142 33556 33941
mp 33821 33822 33942
intro 33943
mp 33819 3067 33944
intro 33945
gen 33946
mp 131 3067 33947
intro 33948
dne 33949
mp 33814 3067 33950
intro 33951
gen 33952
mp 146 3067 33953
intro 33954
dne 33955
intro 33956
intro 33957
gen 33958
gen 33959
gen 33960
gen 33961
mp 160 33809 33962
intro 33963
= 10877 17
spec 24369 8 3067
+ 394 18
= 33967 1
= 33967 13
= 1 5983
subst 33970 5972 127 3067 26462
subst 14188 127 5972 33971 14190
+ 1 5735
+ 5983 5
= 1 33974
= 33974 1
+ 5870 5
= 33977 1
+ 5 3545
spec 32 142 7232
+ 17 505
= 33981 25
refl 10878
law 33983
subst 33982 143 3545 19333 33984
+ 17 1838
= 5871 33986
spec 7266 142 7267
spec 33987 1 33988
subst 33978 10878 33979 33985 33989
subst 33978 33979 33973 33980 33990
= 33974 13
spec 7185 5 7186
refl 10895
law 33994
subst 33992 5972 5735 33993 33995
subst 33976 33509 33973 33991 33996
subst 33975 10895 33973 33997 33995
+ 142 13
+ 394 5824
= 34000 1
+ 5 5983
= 34002 8
refl 33870
law 34004
subst 34003 5972 5735 33993 34005
spec 25243 1 25244
spec 16955 5 34007
subst 34001 33870 33973 34006 34008
= 33967 1838
refl 10877
law 34011
subst 34010 8 13 25656 34012
subst 33968 33999 33973 34009 34013
subst 33968 33973 10895 33998 34014
subst 33969 5972 127 33972 34015
subst 33968 128 17 33566 34016
mp 33965 33966 34017
intro 34018
mp 24371 3067 34019
intro 34020
gen 34021
mp 131 3067 34022
intro 34023
dne 34024
mp 5912 3067 34025
intro 34026
gen 34027
mp 131 3067 34028
intro 34029
dne 34030
intro 34031
intro 34032
gen 34033
gen 34034
gen 34035
mp 141 33964 34036
intro 34037
spec 121 0 3067
= 4456 1
subst 34040 5 1 3067 4460
mp 19462 34039 34041
intro 34042
intro 34043
gen 34044
gen 34045
mp 126 34038 34046
intro 34047
= 4479 208
spec 115 51 3067
= 1 6
subst 34051 208 246 8987 33348
subst 8972 246 208 34052 8970
mp 34049 34050 34053
intro 34054
gen 34055
mp 118 34048 34056
intro 34057
spec 110 1 3067
mp 3 34059 24203
intro 34060
gen 34061
mp 113 34058 34062
intro 34063
= 8973 1
spec 105 0 3067
mp 34065 34066 8977
intro 34067
gen 34068
mp 108 34064 34069
intro 34070
* 1 0
= 34072 0
spec 100 0 3067
mul0 1
law 34075
mp 34073 34074 34076
intro 34077
gen 34078
mp 103 34071 34079
intro 34080
spec 95 1 3067
mp 56 34082 3690
intro 34083
gen 34084
mp 98 34081 34085
intro 34086
spec 90 51 3067
mp 53 34088 3440
intro 34089
gen 34090
mp 93 34087 34091
intro 34092
* 69 208
* 17 236
= 34094 34095
imp 84 34096
all 34097
* 59 0
* 5 34072
= 34099 34100
ind 84
* 69 0
= 34103 1
= 22364 70
= 1 22366
refl 34072
law 34107
subst 34106 34072 0 34076 34108
refl 22366
law 34110
subst 34105 0 34072 34109 34111
= 1 22364
subst 34113 22366 0 22455 34111
subst 4514 22366 34100 34112 34114
mul0 59
law 34116
subst 34104 0 34100 34115 34117
mp 34101 34102 34118
* 378 6
= 34120 1
+ 82 69
+ 2245 378
= 34123 1
+ 83 69
+ 31291 378
= 34126 1
+ 59 5
* 17 34128
+ 69 17
* 127 34130
= 34131 268
= 1 32955
mulS 5 1
law 34134
refl 236
law 34136
subst 34133 236 34128 34135 34137
refl 34129
law 34139
subst 34132 34128 236 34138 34140
= 1 34131
* 127 828
+ 31291 268
= 34143 34144
spec 21459 59 21460
spec 34145 5 34146
subst 34142 34129 34125 34147 34140
subst 34127 34129 34095 34141 34148
= 34123 30462
refl 34122
law 34151
subst 34150 82 83 3067 34152
subst 34124 34125 34095 34149 34153
mulS 69 1
law 34155
subst 34121 34122 34095 34154 34156
intro 34157
gen 34158
mp 34098 34119 34159
gen 34160
gen 34161
mp 87 34093 34162
intro 34163
* 2039 5
= 34165 1
* 1 18
* 5 2039
= 34168 1
+ 7155 64
+ 13286 4361
= 34171 1
+ 70 64
+ 163 4361
= 34174 2115
spec 66 1 3067
spec 65 5 34176
refl 34173
law 34178
subst 34175 64 59 34177 34179
= 34171 22064
spec 65 17 34176
refl 34170
law 34183
subst 34181 7155 70 34182 34184
subst 34172 34173 77 34180 34185
spec 17092 5 17093
subst 34169 34170 77 34186 34187
* 2039 1
* 1 2039
= 34189 34190
spec 66 18 3067
spec 34191 1 34192
subst 34166 34167 77 34188 34193
gen 34194
gen 34195
gen 34196
mp 81 34164 34197
intro 34198
* 17 33154
+ 69 235
= 34200 34201
imp 72 34202
all 34203
* 5 8973
+ 59 22366
= 34205 34206
ind 72
* 17 4454
= 34209 1
= 69 1
+ 59 0
+ 69 0
= 34213 828
refl 34212
law 34215
subst 34214 0 22366 34114 34216
= 1 34213
add0 59
law 34219
subst 34218 34212 59 34220 34216
subst 34211 34212 34206 34217 34221
= 34209 70
refl 34205
law 34224
subst 34223 8973 1 8977 34225
subst 34210 59 34206 34222 34226
mp 34207 34208 34227
* 127 33169
= 34229 1
* 17 9
* 127 33167
= 34232 1
+ 68 17
* 127 18
+ 34235 127
= 34236 1
+ 71 17
+ 378 163
+ 34239 127
= 34240 1
+ 70 17
+ 69 34242
+ 163 127
+ 378 34244
= 34245 1007
mulS 17 1
law 34247
subst 32877 235 34242 34248 32879
refl 34243
law 34250
subst 34246 34242 235 34249 34251
+ 34239 1
+ 378 2115
= 34253 34254
+ 14262 1
+ 747 8
= 34256 34257
all 34258
spec 23 69 3067
spec 34259 70 34260
spec 34255 17 34261
subst 34241 34243 34201 34252 34262
= 34236 4389
refl 34234
law 34265
subst 34264 68 71 3067 34266
subst 34237 34238 34201 34263 34267
mulS 17 8
law 34269
subst 34233 34234 34201 34268 34270
= 34229 268
refl 34200
law 34273
subst 34272 33154 9 33172 34274
subst 34230 34231 34201 34271 34275
intro 34276
gen 34277
mp 34204 34228 34278
gen 34279
gen 34280
mp 75 34199 34281
intro 34282
= 236 22016
imp 65 34284
all 34285
= 34072 48
ind 65
= 22366 1
subst 34289 0 48 14198 34076
mp 34287 34288 34290
= 32955 1
= 34130 1
= 1 4125
spec 62 1 3067
spec 61 5 34295
subst 34294 22016 22042 34296 22074
= 34130 42
refl 34128
law 34299
subst 34298 59 64 3067 34300
subst 34293 22042 22016 34297 34301
subst 34292 34128 22016 34302 34135
intro 34303
gen 34304
mp 34286 34291 34305
gen 34306
mp 67 34283 34307
intro 34308
* 6 208
+ 236 208
= 34310 34311
imp 61 34312
all 34313
+ 34072 0
= 32260 34315
ind 61
= 32264 1
+ 22366 0
= 1 34319
add0 34072
law 34321
refl 34315
law 34323
subst 34320 34315 34072 34322 34324
subst 4514 34072 34315 34325 34109
subst 34318 0 34315 34326 32268
mp 34316 34317 34327
* 183 6
= 34329 1
+ 1483 183
= 34331 1
+ 60 6
+ 69 5
+ 34334 183
= 34335 1
+ 60 5
s 34337
+ 34334 17
s 34339
= 34340 1
+ 34128 1
s 34342
+ 34130 5
s 34344
= 34345 1
+ 34128 208
+ 34130 6
= 34348 33373
refl 34347
law 34350
subst 34349 34128 236 34138 34351
= 1 34348
addS 34128 1
law 34354
subst 34353 34347 34343 34355 34351
subst 34346 34347 34311 34352 34356
= 34340 208
+ 34334 1
+ 828 5
= 34359 34360
+ 475 1
+ 1007 5
= 34362 34363
all 34364
spec 29 59 3067
spec 34365 1 34366
spec 34361 5 34367
refl 34338
law 34369
subst 34358 34337 34342 34368 34370
subst 34341 34343 34311 34357 34371
addS 60 5
law 34373
subst 34336 34338 34311 34372 34374
= 34331 16043
subst 34376 58 60 3067 32388
subst 34332 34333 34311 34375 34377
mulS 6 1
law 34379
subst 34330 32386 34311 34378 34380
intro 34381
gen 34382
mp 34314 34328 34383
gen 34384
mp 63 34309 34385
intro 34386
* 51 208
= 34388 208
imp 56 34389
all 34390
* 51 0
= 34392 0
ind 56
mul0 51
law 34395
mp 34393 34394 34396
* 51 6
= 34398 1
+ 55 51
+ 1464 51
= 34401 1
+ 55 0
s 34403
+ 1464 0
s 34405
= 34406 1
s 55
= 1465 208
refl 34408
law 34410
subst 34409 55 1 3067 34411
= 34406 208
add0 55
law 34414
refl 34404
law 34416
subst 34413 34403 55 34415 34417
subst 34407 34408 208 34412 34418
addS 55 0
law 34420
subst 34402 34404 208 34419 34421
mulS 51 1
law 34423
subst 34399 34400 208 34422 34424
intro 34425
gen 34426
mp 34391 34397 34427
mp 57 34387 34428
intro 34429
= 3421 1
+ 34072 1
+ 22366 5
= 34433 1
= 34433 13
refl 34432
law 34436
subst 34435 34072 0 34076 34437
subst 34434 2 1 24203 34438
mulS 1 0
law 34440
subst 34431 34432 1 34439 34441
gen 34442
mp 54 34430 34443
intro 34444
* 0 208
= 34446 0
imp 49 34447
all 34448
* 0 0
= 34450 0
ind 49
mul0 0
law 34453
mp 34451 34452 34454
* 0 6
= 34456 1
+ 48 0
+ 2159 0
= 34459 1
add0 48
law 34461
subst 34460 48 0 3067 34462
mulS 0 1
law 34464
subst 34457 34458 0 34463 34465
intro 34466
gen 34467
mp 34449 34455 34468
mp 50 34445 34469
intro 34470
= 128 25
imp 34472 14260
= 143 8
imp 34474 24251
all 34475
spec 40 17 3067
spec 34476 5 34477
spec 34473 1 34478
= 2653 1
spec 14 5 8969
subst 34480 13 8 34481 3067
subst 6082 42 8 34482 5776
mp 36 34479 34483
intro 34484
gen 34485
gen 34486
gen 34487
mp 47 34471 34488
intro 34489
+ 17 208
= 34491 33154
imp 34492 37
imp 38 34493
all 34494
= 4454 8973
imp 34496 119
ind 38
subst 34040 8973 1 8977 3067
subst 1052 4454 1 34499 15041
intro 34500
mp 34497 34498 34501
= 33410 9
inj 25 8
law 34504
= 16890 1
subst 34506 33154 9 33172 3067
= 1 16890
addS 17 1
law 34509
refl 34491
law 34511
subst 34508 34491 33410 34510 34512
subst 33412 34491 9 34507 34513
mp 34503 34505 34514
mp 36 3067 34515
intro 34516
intro 34517
gen 34518
mp 34495 34502 34519
gen 34520
gen 34521
mp 41 34490 34522
intro 34523
+ 127 18
= 34525 1
+ 2039 5
= 34527 1
+ 5824 1
= 2643 28984
spec 7266 17 7267
spec 34530 1 34531
= 34527 13
refl 19
law 34534
subst 34533 18 5824 5830 34535
subst 34528 34529 31 34532 34536
= 1 34527
+ 2039 1
= 34539 28983
spec 10897 5 10898
spec 34540 1 34541
subst 34538 19 20 34542 34535
subst 34526 19 31 34537 34543
gen 34544
gen 34545
gen 34546
mp 35 34524 34547
intro 34548
+ 17 13
+ 150 17
= 1 34551
spec 10897 1 10898
spec 7265 5 34553
refl 26
law 34555
subst 34552 26 34550 34554 34556
= 34525 128
refl 20
law 34559
subst 34558 8 13 25656 34560
subst 34526 34550 26 34557 34561
subst 34528 20 26 34562 34542
gen 34563
gen 34564
gen 34565
mp 30 34549 34566
intro 34567
+ 18 208
+ 17 33154
= 34569 34570
imp 21 34571
all 34572
+ 8 0
+ 5 8973
= 34574 34575
ind 21
+ 18 0
= 34578 1
= 18 25
= 1 4454
refl 8973
law 34582
subst 34581 8973 1 8977 34583
subst 34580 1 8973 34584 15043
add0 8
law 34586
subst 34579 8 34575 34585 34587
mp 34576 34577 34588
+ 2039 6
= 34590 1
s 19
s 34527
= 34593 1
s 20
s 34525
= 34596 1
+ 17 9
+ 127 33167
= 34599 128
refl 34598
law 34601
subst 34600 9 33154 33175 34602
= 1 34599
addS 17 8
law 34605
subst 34604 34598 34595 34606 34602
subst 34597 34598 34570 34603 34607
= 34593 208
refl 34592
law 34610
subst 34609 19 20 3067 34611
subst 34594 34595 34570 34608 34612
addS 18 1
law 34614
subst 34591 34592 34570 34613 34615
intro 34616
gen 34617
mp 34573 34589 34618
gen 34619
gen 34620
mp 24 34568 34621
intro 34622
= 33154 30640
imp 14 34624
all 34625
= 8973 2
ind 14
= 1 22444
refl 2
law 34630
subst 34629 2 1 24203 34631
subst 19462 1 2 34632 8977
mp 34627 34628 34633
s 13
= 1 30643
spec 11 1 3067
spec 10 5 34637
subst 34636 30640 34635 34638 30671
= 33167 208
refl 9
law 34641
subst 34640 8 13 3067 34642
subst 33168 34635 30640 34639 34643
subst 33384 9 30640 34644 33172
intro 34645
gen 34646
mp 34626 34634 34647
gen 34648
mp 16 34623 34649
intro 34650
+ 6 208
s 33154
= 34652 34653
imp 10 34654
all 34655
+ 208 0
= 34657 8974
ind 10
+ 6 0
= 34660 1
subst 33326 1 8973 34584 33348
add0 208
law 34663
subst 34661 208 8974 34662 34664
mp 34658 34659 34665
+ 183 6
= 34667 1
s 7
s 30646
= 34670 1
s 9
s 33167
= 34673 208
refl 34672
law 34675
subst 34674 9 33154 33175 34676
= 34670 208
refl 34669
law 34679
subst 34678 7 9 3067 34680
subst 34671 34672 34653 34677 34681
addS 6 1
law 34683
subst 34668 34669 34653 34682 34684
intro 34685
gen 34686
mp 34656 34666 34687
gen 34688
mp 12 34651 34689
intro 34690
+ 0 208
= 34692 208
imp 3 34693
all 34694
= 22448 0
ind 3
mp 34696 34697 22450
+ 0 6
= 34699 1
s 2
s 22444
= 34702 208
refl 34701
law 34704
subst 34703 2 1 3067 34705
addS 0 1
law 34707
subst 34700 34701 208 34706 34708
intro 34709
gen 34710
mp 34695 34698 34711
mp 4 34691 34712"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((n4 + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = n5) → False)) → False))))) → ((((n5 = n4) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n8) * n1))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n5)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ ((Nat.succ n8) * n6)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n9 * (Nat.succ ((Nat.succ n8) * n6))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n7) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n8 + ((Nat.succ ((Nat.succ n9) * n6)) * n11)) = (n10 + ((Nat.succ ((Nat.succ n9) * n6)) * n12))) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, (((n4 + n10) = n5) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n5) → False)) → False))))) → ((((n5 = n4) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n10) * n1))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n5)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ ((Nat.succ n10) * n6)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n11 * (Nat.succ ((Nat.succ n10) * n6))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n8 + ((Nat.succ ((Nat.succ n10) * n6)) * n12)) = (n11 + ((Nat.succ ((Nat.succ n10) * n6)) * n13))) → False)) → False) → False)) → False))))) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n9 + ((Nat.succ ((Nat.succ n10) * n6)) * n12)) = (n11 + ((Nat.succ ((Nat.succ n10) * n6)) * n13))) → False)) → False) → False)) → False))))) → (n8 = n9)))))))))))))))))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, (((n4 + n11) = n5) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((n12 + n13) = n5) → False)) → False))))) → ((((n5 = n4) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n11) * n1))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n5)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n11) * n3))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ ((Nat.succ n11) * n6)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n12 * (Nat.succ ((Nat.succ n11) * n6))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n8 + ((Nat.succ ((Nat.succ n11) * n6)) * n13)) = (n12 + ((Nat.succ ((Nat.succ n11) * n6)) * n14))) → False)) → False) → False)) → False))))) → (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False))))))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, ((n4 + n8) = n5)) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = n5)))))) ∧ (((n5 = n4) → False) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n8) * n1))) + n5))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n5))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n9))) + n6)))))))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ ((Nat.succ n8) * n6)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n9 * (Nat.succ ((Nat.succ n8) * n6))))))))))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n7)) ∧ (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((n8 + ((Nat.succ ((Nat.succ n9) * n6)) * n11)) = (n10 + ((Nat.succ ((Nat.succ n9) * n6)) * n12)))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, ((n4 + n10) = n5)) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n5)))))) ∧ (((n5 = n4) → False) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) ∧ ((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n10) * n1))) + n5))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n5))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n11))) + n6)))))))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ ((Nat.succ n10) * n6)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n11 * (Nat.succ ((Nat.succ n10) * n6))))))))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n7)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, ((n8 + ((Nat.succ ((Nat.succ n10) * n6)) * n12)) = (n11 + ((Nat.succ ((Nat.succ n10) * n6)) * n13))))))))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n7)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, ((n9 + ((Nat.succ ((Nat.succ n10) * n6)) * n12)) = (n11 + ((Nat.succ ((Nat.succ n10) * n6)) * n13))))))))) → (n8 = n9))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, ((n4 + n11) = n5)) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (∃ n13 : Nat, ((n12 + n13) = n5)))))) ∧ (((n5 = n4) → False) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n4)) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n11) * n1))) + n5))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n5))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) + n6)))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n11) * n3))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ ((Nat.succ n11) * n6)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n12 * (Nat.succ ((Nat.succ n11) * n6))))))))))) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((n8 + ((Nat.succ ((Nat.succ n11) * n6)) * n13)) = (n12 + ((Nat.succ ((Nat.succ n11) * n6)) * n14))))))))) → ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))))))))))))))))))))))))) :=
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
