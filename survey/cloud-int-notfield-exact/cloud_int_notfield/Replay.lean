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
= 0 2
bot
imp 3 4
v n1
* 2 6
v n0
* 0 8
+ 7 9
+ 10 0
* 0 6
* 2 8
+ 12 13
+ 14 1
= 11 15
imp 16 4
all 17
all 18
imp 19 4
imp 5 20
imp 21 4"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 133 5
imp 147 80
all 148
imp 149 80
imp 90 80
imp 150 151
all 152
all 153
= 1 0
imp 155 80
s 1
= 5 157
imp 158 80
all 159
imp 160 80
imp 156 161
all 162
imp 94 80
= 8 17
imp 165 80
all 166
imp 167 80
imp 164 168
all 169
all 170
imp 151 150
imp 94 172
all 173
all 174
+ 51 1
= 176 6
imp 177 80
all 178
imp 179 80
all 180
= 7 17
imp 182 80
all 183
imp 184 80
imp 164 185
all 186
all 187
s 51
* 189 1
* 189 5
+ 191 51
= 190 192
imp 193 80
all 194
all 195
+ 191 48
+ 197 0
* 0 5
+ 199 190
+ 200 51
= 198 201
imp 202 80
all 203
all 204
= 0 189
imp 206 80
hyp
= 176 189
imp 209 80
all 210
imp 211 80
= 176 5
imp 213 80
all 214
imp 215 80
= 0 1
imp 217 80
imp 216 218
spec 153 0 208
spec 219 189 220
spec 180 51 208
mp 212 221 222
mp 207 208 223
* 189 17
+ 225 48
+ 226 0
* 0 17
+ 228 190
+ 229 51
= 227 230
imp 231 80
spec 204 5 208
spec 232 1 233
gen 234
gen 235
mp 205 224 236
intro 237
intro 238
+ 190 51
= 191 240
spec 195 1 208
spec 194 5 242
= 225 1
+ 225 199
+ 245 0
= 246 1
+ 228 191
+ 248 51
= 249 1
+ 1 1
+ 51 251
= 1 192
= 192 1
+ 251 51
+ 5 5
+ 256 51
= 257 1
+ 1 176
+ 5 176
+ 51 8
= 260 261
spec 34 1 208
spec 33 51 263
spec 262 1 264
+ 1 51
+ 1 266
+ 5 51
+ 5 268
= 269 8
spec 15 1 208
spec 14 51 271
refl 267
law 273
subst 270 266 176 272 274
+ 256 1
+ 5 8
= 276 277
spec 23 1 208
spec 22 1 279
spec 278 51 280
subst 258 267 259 275 281
subst 258 259 252 265 282
= 192 266
= 191 1
+ 51 51
* 286 1
* 286 5
= 288 1
+ 52 52
* 51 5
+ 291 291
= 292 1
+ 1 52
+ 5 291
= 295 8
spec 53 1 208
refl 294
law 298
subst 296 52 1 297 299
+ 1 291
= 292 301
refl 290
law 303
subst 302 52 1 297 304
subst 293 294 251 300 305
= 287 290
+ 51 5
* 308 1
+ 52 56
= 309 310
all 311
spec 77 51 208
spec 312 51 313
spec 307 1 314
subst 289 290 251 306 315
= 191 61
= 1 286
= 286 1
+ 51 0
s 320
= 321 157
add0 51
law 323
refl 321
law 325
subst 322 320 51 324 326
addS 51 0
law 328
subst 319 321 189 327 329
refl 286
law 331
subst 318 286 189 330 332
refl 190
law 334
subst 317 189 286 333 335
subst 285 287 251 316 336
refl 240
law 338
subst 284 190 251 337 339
subst 254 255 252 283 340
subst 253 240 252 341 339
= 249 266
= 248 1
+ 0 251
spec 3 251 208
+ 0 190
+ 0 191
= 348 2
refl 347
law 350
subst 349 190 251 337 351
+ 1 191
= 248 353
spec 49 5 208
refl 200
law 356
subst 354 199 0 355 357
subst 344 347 345 352 358
subst 344 345 251 346 359
refl 201
law 361
subst 343 200 251 360 362
subst 250 255 252 283 363
subst 250 252 240 342 364
subst 247 201 240 365 208
= 1 246
+ 256 0
add0 256
law 369
+ 1 0
= 246 371
= 245 1
+ 256 48
+ 17 17
+ 375 199
+ 375 1
= 376 377
spec 49 1 208
refl 374
law 380
subst 378 48 0 379 381
+ 1 199
= 245 383
* 286 17
= 385 1
* 51 17
+ 387 387
= 388 1
+ 17 387
= 390 25
spec 53 5 208
refl 295
law 393
subst 391 291 5 392 394
+ 1 387
= 388 396
refl 292
law 398
subst 397 291 5 392 399
subst 389 295 256 395 400
spec 307 5 314
subst 386 292 256 401 402
* 1 17
= 225 404
refl 191
law 406
subst 405 189 286 333 407
subst 244 288 256 403 408
refl 197
law 410
subst 384 191 256 409 411
subst 373 374 368 382 412
subst 373 368 256 370 413
refl 198
law 415
subst 372 197 256 414 416
subst 247 368 256 370 417
subst 367 198 256 418 416
subst 244 256 198 419 409
subst 244 198 240 366 420
mp 241 243 421
intro 422
dne 423
intro 424
gen 425
gen 426
mp 205 239 427
intro 428
imp 168 80
+ 225 51
s 431
+ 432 1
= 433 431
imp 434 80
all 435
imp 436 80
spec 145 192 208
+ 431 1
= 439 431
imp 440 80
all 441
imp 442 80
* 189 98
+ 444 51
s 445
+ 446 1
= 447 445
imp 448 80
all 449
imp 450 80
+ 445 1
= 452 5
imp 453 80
all 454
imp 455 80
= 447 5
imp 457 80
all 458
imp 459 80
imp 456 460
imp 451 461
* 189 113
+ 463 51
s 464
+ 465 1
= 466 17
imp 467 80
all 468
imp 469 80
= 466 5
imp 471 80
all 472
imp 473 80
imp 94 474
imp 470 475
all 476
s 192
spec 111 478 208
spec 477 192 479
spec 462 192 480
* 189 132
+ 482 1
= 483 431
imp 484 80
all 485
imp 486 80
= 433 482
imp 488 80
all 489
imp 490 80
s 98
* 189 492
= 447 493
imp 494 80
all 495
imp 496 80
+ 493 1
= 498 5
imp 499 80
all 500
imp 501 80
imp 502 460
imp 497 503
* 189 6
spec 477 505 479
spec 504 192 506
= 478 505
= 432 1
imp 509 460
spec 96 478 208
spec 510 505 511
+ 51 256
+ 51 513
= 1 482
= 482 1
* 286 308
+ 51 17
* 286 518
= 519 1
+ 308 308
+ 518 518
= 522 1
+ 5 308
+ 51 524
+ 17 518
+ 51 526
= 527 176
+ 17 176
+ 51 25
= 529 530
+ 98 8
+ 5 99
= 532 533
all 534
spec 34 5 208
spec 535 51 536
spec 531 5 537
refl 525
law 539
subst 528 524 513 538 540
+ 518 1
= 542 530
+ 308 1
= 544 261
all 545
spec 23 51 208
spec 546 5 547
spec 543 308 548
subst 523 525 514 541 549
* 51 308
+ 551 551
* 51 518
+ 553 553
= 554 1
+ 308 551
+ 518 553
= 557 542
= 553 1
* 51 51
+ 560 291
+ 560 387
= 562 1
+ 51 291
+ 51 387
= 565 176
refl 564
law 567
subst 566 291 5 392 568
= 562 396
spec 53 51 208
refl 561
law 572
subst 570 560 51 571 573
subst 563 564 308 569 574
* 51 176
+ 560 52
= 576 577
* 51 8
+ 291 52
= 579 580
all 581
spec 71 51 208
spec 582 51 583
spec 578 5 584
subst 559 561 308 575 585
refl 556
law 587
subst 558 551 308 586 588
+ 1 553
= 554 590
refl 552
law 592
subst 591 551 308 586 593
subst 555 556 521 589 594
spec 307 308 314
subst 520 552 521 595 596
subst 520 521 514 550 597
* 286 6
* 286 132
= 600 287
= 132 1
= 25 42
spec 15 5 208
spec 603 51 604
+ 17 51
= 1 606
= 606 1
+ 5 0
s 609
+ 17 0
s 611
= 612 157
add0 5
law 614
refl 610
law 616
subst 613 609 5 615 617
addS 5 0
law 619
subst 608 610 6 618 620
refl 268
law 622
subst 607 268 6 621 623
subst 602 268 308 605 624
refl 599
law 626
subst 601 6 308 625 627
* 1 132
= 482 629
refl 505
law 631
subst 630 189 286 333 632
subst 516 599 517 628 633
subst 516 517 514 598 634
subst 515 505 514 635 632
+ 513 51
+ 51 375
+ 638 51
= 639 1
+ 51 257
+ 375 51
+ 51 642
= 643 176
= 642 1
+ 17 606
= 646 25
refl 269
law 648
subst 647 268 308 605 649
+ 17 25
= 377 651
+ 98 5
+ 653 1
= 654 532
all 655
spec 23 5 208
spec 656 5 657
spec 652 51 658
subst 645 269 524 650 659
subst 645 524 513 538 660
refl 641
law 662
subst 644 257 513 661 663
+ 638 1
+ 51 377
= 665 666
spec 546 256 547
spec 667 51 668
subst 640 641 514 664 669
s 513
= 1 639
+ 513 0
s 673
+ 638 0
s 675
= 676 157
add0 513
law 678
refl 674
law 680
subst 677 673 513 679 681
addS 513 0
law 683
subst 640 674 671 682 684
refl 637
law 686
subst 672 637 671 685 687
= 432 157
= 431 1
= 431 266
refl 192
law 692
subst 691 191 256 409 693
subst 690 257 513 661 694
refl 478
law 696
subst 689 192 513 695 697
subst 509 671 637 688 698
subst 509 637 514 670 699
subst 509 514 505 636 700
mp 508 512 701
mp 491 507 702
+ 191 1
= 704 431
imp 705 80
all 706
imp 707 80
= 483 191
imp 709 80
all 710
imp 711 80
= 498 225
imp 713 80
all 714
imp 715 80
+ 225 1
= 717 5
imp 718 80
all 719
imp 720 80
imp 721 502
imp 716 722
s 113
* 189 724
+ 725 1
= 726 17
imp 727 80
all 728
imp 729 80
= 726 5
imp 731 80
all 732
imp 733 80
imp 94 734
imp 730 735
all 736
spec 111 505 208
spec 737 190 738
spec 723 192 739
+ 189 1
= 741 189
imp 742 80
all 743
imp 744 80
+ 492 1
= 746 5
imp 747 80
all 748
imp 749 80
= 498 191
imp 751 80
all 752
imp 753 80
imp 750 754
imp 745 755
= 717 191
imp 757 80
all 758
imp 759 80
imp 94 760
imp 745 761
all 762
= 741 98
imp 764 80
all 765
imp 766 80
= 717 121
imp 768 80
all 769
imp 770 80
imp 94 771
imp 767 772
all 773
all 774
spec 130 189 208
spec 775 189 776
spec 763 6 777
spec 756 1 778
spec 83 189 208
mp 745 779 780
spec 187 1 208
spec 186 5 782
mp 430 783 208
mp 150 781 784
mp 712 740 785
imp 285 721
spec 96 190 208
spec 787 192 788
mp 193 789 208
mp 708 786 790
mp 487 703 791
mp 437 481 792
spec 83 192 208
mp 443 793 794
mp 437 438 795
mp 80 208 796
intro 797
s 225
+ 799 1
= 800 225
imp 801 80
all 802
imp 803 80
spec 145 191 208
= 717 225
imp 806 80
all 807
imp 808 80
s 444
+ 810 1
= 811 444
imp 812 80
all 813
imp 814 80
+ 444 1
= 816 5
imp 817 80
all 818
imp 819 80
= 811 5
imp 821 80
all 822
imp 823 80
imp 820 824
imp 815 825
s 463
+ 827 1
= 828 17
imp 829 80
all 830
imp 831 80
= 828 5
imp 833 80
all 834
imp 835 80
imp 94 836
imp 832 837
all 838
s 191
spec 111 840 208
spec 839 191 841
spec 826 191 842
= 704 225
imp 844 80
all 845
imp 846 80
= 800 191
imp 848 80
all 849
imp 850 80
= 811 225
imp 852 80
all 853
imp 854 80
imp 721 824
imp 855 856
spec 839 190 841
spec 857 191 858
= 840 190
= 799 1
imp 861 824
spec 96 840 208
spec 862 190 863
= 1 191
subst 865 190 192 208 335
= 1 431
subst 867 192 513 695 693
s 256
= 1 642
s 368
+ 375 0
s 872
= 873 157
refl 871
law 875
subst 874 368 256 370 876
addS 256 0
law 878
subst 645 871 869 877 879
refl 257
law 881
subst 870 257 869 880 882
= 799 157
refl 840
law 885
subst 884 191 256 409 886
subst 861 869 257 883 887
subst 861 257 513 661 888
subst 861 513 192 868 889
subst 861 192 190 866 890
mp 860 864 891
mp 851 859 892
spec 763 1 777
spec 762 5 894
mp 745 895 780
mp 168 896 208
mp 847 893 897
mp 804 843 898
spec 83 191 208
mp 809 899 900
mp 804 805 901
mp 80 208 902
intro 903
mp 430 798 904
intro 905
dne 906
intro 907
gen 908
gen 909
mp 196 429 910
intro 911
= 1 5
imp 913 80
spec 174 1 208
spec 173 5 915
imp 107 80
= 8 98
imp 918 80
all 919
imp 920 80
imp 917 921
spec 170 5 208
spec 922 1 923
mp 164 924 208
mp 168 916 925
= 17 1
imp 927 107
spec 96 5 208
spec 928 1 929
refl 1
law 931
subst 913 1 5 208 932
mp 90 930 933
mp 94 208 934
intro 935
mp 914 926 936
intro 937
gen 938
gen 939
mp 188 912 940
intro 941
imp 88 180
spec 139 0 208
spec 943 1 944
spec 88 1 208
mp 88 945 946
gen 947
mp 181 942 948
intro 949
= 746 17
imp 951 80
all 952
imp 953 80
spec 162 1 208
mp 156 955 208
+ 724 1
= 957 98
imp 958 80
all 959
imp 960 80
spec 959 1 208
+ 724 5
= 963 1
= 1 98
+ 113 17
= 1 966
refl 653
law 968
subst 967 653 17 208 969
refl 17
law 971
subst 965 17 653 970 972
= 963 114
= 1 17
refl 5
law 976
subst 975 5 157 208 977
+ 1 98
+ 51 979
+ 98 157
+ 113 6
= 1 982
= 982 1
+ 98 176
+ 113 308
= 986 1
+ 51 99
+ 113 5
+ 51 989
= 990 176
+ 1 113
= 114 992
spec 15 98 208
spec 993 1 994
refl 988
law 996
subst 991 99 979 995 997
+ 113 176
+ 51 114
= 999 1000
v n5
+ 1002 8
+ 1002 1
+ 5 1004
= 1003 1005
all 1006
spec 34 98 208
spec 1007 51 1008
spec 1001 1 1009
subst 987 988 980 998 1010
= 982 114
= 6 1
= 1 268
= 268 1
s 371
= 610 157
add0 1
law 1018
refl 1016
law 1020
subst 1017 371 1 1019 1021
addS 1 0
law 1023
subst 1015 1016 157 1022 1024
refl 266
law 1026
subst 1014 266 157 1025 1027
subst 1013 266 176 272 1028
refl 981
law 1030
subst 1012 157 176 1029 1031
subst 984 985 980 1011 1032
subst 983 981 980 1033 1031
+ 51 98
+ 1035 1
+ 51 113
+ 1037 5
= 1038 1
+ 1037 1
= 1040 1000
spec 546 98 547
spec 1041 1 1042
subst 1039 988 980 998 1043
= 963 13
= 724 1
+ 98 51
spec 993 51 994
+ 113 51
= 1 1049
= 1049 1
+ 98 0
s 1052
+ 113 0
s 1054
= 1055 157
add0 98
law 1057
refl 1053
law 1059
subst 1056 1052 98 1058 1060
addS 98 0
law 1062
subst 1051 1053 492 1061 1063
refl 1047
law 1065
subst 1050 1047 492 1064 1066
subst 1046 1047 1035 1048 1067
refl 746
law 1069
subst 1045 492 1035 1068 1070
subst 964 1036 980 1044 1071
subst 964 980 981 1034 1072
subst 974 157 5 978 1073
subst 964 653 17 973 1074
mp 951 962 1075
intro 1076
mp 961 208 1077
intro 1078
gen 1079
mp 160 956 1080
intro 1081
dne 1082
mp 954 208 1083
intro 1084
= 98 1
= 98 99
subst 913 1 0 208 932
= 1 1052
add0 17
law 1090
refl 611
law 1092
subst 1089 611 17 1091 1093
subst 1087 0 1 1088 1094
subst 1086 25 5 208 1095
mp 37 208 1096
intro 1097
dne 1098
mp 954 208 1099
intro 1100
mp 156 1085 1101
intro 1102
dne 1103
mp 954 208 1104
intro 1105
gen 1106
mp 93 208 1107
intro 1108
dne 1109
intro 1110
intro 1111
gen 1112
gen 1113
mp 175 950 1114
intro 1115
imp 150 80
= 8 132
imp 1118 80
all 1119
imp 1120 80
imp 1117 1121
all 1122
imp 170 1123
all 1124
imp 88 80
= 8 0
imp 1127 80
all 1128
imp 1129 80
imp 1126 1130
all 1131
ind 170
mp 88 208 946
intro 1134
dne 1135
intro 1136
gen 1137
mp 1132 1133 1138
= 25 492
imp 1140 80
all 1141
imp 1142 80
= 8 724
imp 1144 80
all 1145
imp 1146 80
spec 139 1 208
spec 138 17 1148
= 114 5
imp 1150 80
all 1151
imp 1152 80
imp 1153 80
= 8 113
imp 1155 80
all 1156
imp 1157 80
imp 1154 1158
spec 1159 1 208
= 957 5
imp 1161 80
all 1162
imp 1163 80
= 957 6
imp 1165 80
all 1166
imp 1167 80
imp 1153 1168
spec 139 17 208
spec 1169 1 1170
mp 107 1171 208
subst 1164 157 5 978 1172
mp 954 208 1173
intro 1174
mp 917 1160 1175
mp 921 1149 1176
subst 1147 157 5 978 1177
mp 1143 208 1178
intro 1179
gen 1180
mp 160 956 1181
intro 1182
dne 1183
mp 1121 208 1184
intro 1185
= 8 492
imp 1187 80
all 1188
imp 1189 80
spec 88 6 208
subst 1190 0 1 1088 1191
mp 1121 208 1192
intro 1193
mp 156 1186 1194
intro 1195
dne 1196
intro 1197
gen 1198
intro 1199
gen 1200
mp 1125 1139 1201
mp 171 1116 1202
intro 1203
= 157 0
imp 1205 80
= 6 157
imp 1207 80
all 1208
imp 1209 80
imp 1206 1210
imp 162 1211
all 1212
= 0 0
imp 1214 80
= 0 157
imp 1216 80
all 1217
imp 1218 80
imp 1215 1219
ind 162
refl 0
law 1222
mp 1214 208 1223
intro 1224
dne 1225
intro 1226
mp 1220 1221 1227
= 157 157
spec 1208 1 208
refl 157
law 1231
mp 1229 1230 1232
intro 1233
intro 1234
intro 1235
gen 1236
mp 1213 1228 1237
mp 163 1204 1238
intro 1239
= 133 17
imp 1241 80
all 1242
imp 1243 80
spec 145 5 208
imp 94 750
imp 954 1246
= 957 17
imp 1248 80
all 1249
imp 1250 80
imp 94 1164
imp 1251 1252
all 1253
spec 111 6 208
spec 1254 1 1255
spec 1247 5 1256
mp 150 1257 208
spec 96 1 208
spec 95 5 1259
subst 975 5 1 208 977
mp 913 1260 1261
mp 168 1258 1262
mp 1244 1245 1263
intro 1264
intro 1265
gen 1266
gen 1267
mp 154 1240 1268
intro 1269
nz 1
law 1271
+ 5 157
= 1273 609
+ 1 6
= 1275 371
= 6 0
imp 1276 1277
+ 1 132
= 1279 13
= 132 5
imp 1280 1281
all 1282
spec 46 157 208
spec 1283 0 1284
spec 1278 5 1285
+ 17 6
= 1287 1
+ 132 5
= 1289 1
= 1 611
refl 609
law 1292
subst 1291 609 5 615 1293
subst 1290 5 609 1294 208
+ 51 13
= 1 1289
+ 518 5
= 1298 1
+ 51 18
= 1300 176
spec 603 1 604
refl 261
law 1303
subst 1301 8 13 1302 1304
spec 543 1 548
subst 1299 261 1296 1305 1306
= 1289 13
refl 7
law 1309
subst 1308 6 308 625 1310
subst 1290 544 1296 1307 1311
subst 1297 7 1296 1312 1310
+ 17 308
= 1314 1
spec 531 1 537
subst 1315 261 1296 1305 1316
= 1287 25
refl 1273
law 1319
subst 1318 157 176 1029 1320
subst 1288 260 1296 1317 1321
subst 1288 1296 7 1313 1322
subst 1288 7 609 1295 1323
mp 1274 1286 1324
mp 1205 1272 1325
mp 80 208 1326
intro 1327
gen 1328
mp 143 208 1329
intro 1330
dne 1331
intro 1332
gen 1333
mp 146 1270 1334
intro 1335
= 746 132
imp 1337 80
all 1338
imp 1339 80
spec 1338 1 208
+ 492 5
= 1342 157
= 1 653
refl 25
law 1345
subst 1344 25 5 208 1346
subst 975 5 25 1347 977
= 1342 1
+ 51 42
s 25
s 653
= 1 1352
= 1352 1
+ 42 51
+ 5 98
+ 1356 51
= 1357 1
+ 1 518
spec 262 17 264
+ 1 606
+ 5 1047
= 1362 8
= 99 979
spec 15 17 208
spec 1364 51 1365
refl 1361
law 1367
subst 1363 606 518 1366 1368
+ 1356 1
= 1370 533
spec 22 17 279
spec 1371 51 1372
subst 1358 1361 1359 1369 1373
subst 1358 1359 1350 1360 1374
s 42
= 1 1357
+ 42 0
s 1378
+ 1356 0
s 1380
= 1381 157
add0 42
law 1383
refl 1379
law 1385
subst 1382 1378 42 1384 1386
addS 42 0
law 1388
subst 1358 1379 1376 1387 1389
refl 1355
law 1391
subst 1377 1355 1376 1390 1392
= 1352 157
spec 1364 1 1365
refl 1351
law 1396
subst 1394 25 42 1395 1397
subst 1354 1376 1355 1393 1398
subst 1354 1355 1350 1375 1399
subst 1353 1351 1350 1400 1397
+ 1035 5
= 1402 1
+ 51 653
= 1404 176
refl 530
law 1406
subst 1405 25 42 1395 1407
= 1036 988
spec 546 17 547
spec 1409 1 1410
subst 1403 530 1350 1408 1411
= 1342 13
= 492 1
= 1 1047
= 1047 1
= 1053 157
refl 612
law 1418
subst 1417 611 17 1091 1419
addS 17 0
law 1421
subst 1416 612 132 1420 1422
refl 606
law 1424
subst 1415 606 132 1423 1425
subst 1414 606 518 1366 1426
refl 133
law 1428
subst 1413 132 518 1427 1429
subst 1349 542 1350 1412 1430
subst 1349 1350 1351 1401 1431
subst 1343 25 5 1348 1432
mp 134 1341 1433
intro 1434
mp 1340 208 1435
intro 1436
gen 1437
mp 93 208 1438
intro 1439
dne 1440
intro 1441
gen 1442
gen 1443
mp 140 1336 1444
intro 1445
* 1002 98
+ 1447 1
= 1448 119
imp 1449 80
all 1450
imp 1451 80
v n6
* 1453 113
+ 1454 1
= 1455 1447
imp 1456 80
all 1457
imp 1458 80
* 5 98
* 113 1
+ 1460 1461
+ 1447 1462
= 1463 119
spec 1457 1462 208
* 17 113
+ 1466 61
+ 1454 1467
* 1 98
= 1468 1469
+ 1002 5
= 1 1002
+ 1453 17
= 1 1473
refl 1471
law 1475
subst 1474 1471 113 208 1476
refl 113
law 1478
subst 1472 113 1471 1477 1479
* 1473 5
+ 1466 1481
+ 1454 1482
* 1473 1
= 1483 1484
= 1 989
refl 99
law 1487
subst 1486 99 17 208 1488
subst 965 17 99 1489 972
= 1483 1
* 1 1002
* 98 1002
+ 1460 1493
+ 1492 1494
+ 61 1495
* 1471 99
* 1473 989
= 1 1498
= 1498 1
+ 5 1002
* 1501 979
+ 17 1453
+ 5 113
* 1503 1504
= 1505 1
+ 61 1460
+ 1492 1493
+ 1507 1508
* 5 17
+ 1510 1466
* 5 1453
* 113 1453
+ 1512 1513
+ 1511 1514
= 1515 1
+ 1460 1508
+ 61 1517
+ 1466 1514
+ 1510 1519
+ 1510 1
= 1520 1521
+ 1512 1
+ 1466 1523
+ 1466 1
+ 1512 1525
= 1524 1526
+ 1493 8
+ 1493 1
+ 5 1529
= 1528 1530
all 1531
spec 34 1460 208
spec 1532 1492 1533
spec 1527 1493 1534
refl 1518
law 1536
subst 1522 1517 1495 1535 1537
+ 1511 1
+ 1510 1525
= 1539 1540
* 17 98
+ 1542 5
+ 1543 1
+ 1542 8
= 1544 1545
all 1546
spec 23 61 208
spec 1547 1460 1548
spec 1541 1508 1549
subst 1516 1518 1496 1538 1550
* 5 979
* 1002 979
+ 1552 1553
* 17 1504
* 1453 1504
+ 1555 1556
= 1557 1
+ 1507 1553
+ 1511 1556
= 1560 1539
= 1556 1
* 1002 1
+ 1563 1447
* 1453 5
+ 1565 1454
= 1566 1
+ 1492 1447
+ 1512 1454
= 1569 1523
* 1453 1
* 1 1453
= 1571 1572
spec 63 1002 208
spec 1573 98 1574
refl 1568
law 1576
subst 1570 1447 1493 1575 1577
+ 1 1454
= 1566 1579
spec 1573 1 1574
refl 1564
law 1582
subst 1580 1563 1492 1581 1583
subst 1567 1568 1508 1578 1584
* 1453 8
+ 1565 1571
= 1586 1587
v n7
* 1589 8
* 1589 5
* 1589 1
+ 1591 1592
= 1590 1593
all 1594
spec 71 1002 208
spec 1595 1 1596
spec 1588 98 1597
subst 1562 1564 1508 1585 1598
refl 1559
law 1600
subst 1561 1553 1508 1599 1601
+ 1 1556
= 1557 1603
= 1555 1
+ 56 1460
+ 66 1466
+ 1 1466
= 1607 1608
= 67 404
spec 63 5 208
spec 1610 1 1611
refl 1606
law 1613
subst 1609 56 61 1612 1614
* 98 8
* 98 1
+ 121 1617
= 1616 1618
all 1619
spec 71 5 208
spec 1620 1 1621
spec 69 98 1622
subst 1605 1606 1507 1615 1623
refl 1554
law 1625
subst 1604 1552 1507 1624 1626
subst 1558 1559 1509 1602 1627
* 1503 1
+ 67 1571
= 1629 1630
* 653 1
+ 1617 56
= 1632 1633
all 1634
spec 77 5 208
spec 1635 1002 1636
spec 1631 979 1637
subst 1506 1554 1509 1628 1638
subst 1506 1509 1496 1551 1639
* 1501 99
* 1503 989
= 1642 1629
refl 1641
law 1644
subst 1643 99 979 995 1645
* 1 989
= 1498 1647
+ 1453 1
+ 1 1453
= 1649 1650
spec 15 1002 208
spec 1651 5 1652
refl 1497
law 1654
subst 1648 1471 1501 1653 1655
subst 1500 1641 1502 1646 1656
subst 1500 1502 1496 1640 1657
subst 1499 1497 1496 1658 1655
+ 1492 1460
+ 61 1660
+ 1493 1661
+ 1512 1466
+ 1510 1663
+ 1513 1664
= 1665 1
+ 1493 1660
+ 61 1667
+ 1513 1663
+ 1510 1669
= 1670 1521
= 1669 1
+ 1493 1460
+ 1492 1673
+ 1513 1466
+ 1512 1675
= 1676 1523
+ 1513 1
+ 1 1513
= 1678 1679
spec 15 1493 208
spec 1680 1460 1681
refl 1674
law 1683
subst 1677 1673 1494 1682 1684
+ 1513 1523
+ 1512 1678
= 1686 1687
* 1002 1589
+ 1689 8
+ 1689 1
+ 5 1691
= 1690 1692
all 1693
spec 34 1493 208
spec 1694 1492 1695
spec 1688 1460 1696
subst 1672 1674 1495 1685 1697
refl 1668
law 1699
subst 1671 1667 1495 1698 1700
+ 1513 1521
+ 1510 1678
= 1702 1703
spec 1694 61 1695
spec 1704 1660 1705
subst 1666 1668 1496 1701 1706
* 1471 1
+ 1460 1708
+ 1493 1709
+ 1513 1482
= 1711 1678
= 1482 1
+ 61 1492
+ 1460 1714
+ 1510 1512
+ 1466 1716
= 1717 1
+ 1460 1492
+ 61 1719
+ 1466 1512
+ 1510 1721
= 1722 1521
= 1525 1608
spec 15 1460 208
spec 1724 1492 1725
refl 1720
law 1727
subst 1723 1719 1660 1726 1728
+ 1466 1521
= 1730 1540
spec 1532 61 1533
spec 1731 1492 1732
subst 1718 1720 1661 1729 1733
= 1482 1525
= 1481 1
* 1501 1
* 1503 5
= 1738 1
+ 56 1563
+ 66 1565
= 1741 1
+ 61 1563
+ 1510 1565
= 1744 1521
refl 1743
law 1746
subst 1745 1563 1492 1581 1747
+ 1 1565
= 1741 1749
refl 1740
law 1751
subst 1750 56 61 1612 1752
subst 1742 1743 1714 1748 1753
spec 1631 1 1637
subst 1739 1740 1714 1754 1755
= 1481 61
refl 1708
law 1758
subst 1757 1471 1501 1653 1759
subst 1736 1737 1714 1756 1760
refl 1709
law 1762
subst 1735 1708 1714 1761 1763
subst 1713 1715 1661 1734 1764
refl 1710
law 1766
subst 1712 1709 1661 1765 1767
+ 1 1482
= 1483 1769
+ 1447 1709
refl 1771
law 1772
subst 1770 1447 1493 1575 1773
subst 1491 1710 1662 1768 1774
subst 1491 1662 1496 1707 1775
subst 1491 1496 1497 1659 1776
subst 1485 99 17 1490 1777
subst 1470 1471 113 1480 1778
mp 1464 1465 1779
intro 1780
mp 1459 208 1781
intro 1782
gen 1783
mp 102 208 1784
intro 1785
dne 1786
mp 1452 208 1787
intro 1788
gen 1789
mp 117 208 1790
intro 1791
dne 1792
intro 1793
intro 1794
gen 1795
gen 1796
gen 1797
gen 1798
mp 131 1446 1799
intro 1800
= 114 17
imp 1802 80
all 1803
imp 1804 80
= 1004 98
imp 1806 80
all 1807
imp 1808 80
+ 113 8
= 1810 17
spec 1807 8 208
+ 1002 18
= 1813 1
= 1813 13
= 1 113
+ 1002 17
= 1 1817
refl 989
law 1819
subst 1818 989 98 208 1820
refl 98
law 1822
subst 1816 98 989 1821 1823
+ 1 1504
+ 989 1
+ 1817 5
= 1 1827
= 1827 1
+ 1504 1
+ 17 1002
+ 1831 5
= 1832 1
+ 5 992
spec 535 1 536
spec 32 113 1835
+ 5 114
+ 17 1471
= 1838 25
+ 1 1002
= 1004 1840
spec 15 113 208
spec 1841 1 1842
refl 1837
law 1844
subst 1839 114 992 1843 1845
+ 1831 1
+ 17 1004
= 1847 1848
spec 656 113 657
spec 1849 1 1850
subst 1833 1837 1834 1846 1851
subst 1833 1834 1825 1836 1852
= 1827 13
spec 1841 5 1842
refl 1826
law 1856
subst 1854 989 1504 1855 1857
subst 1829 1830 1825 1853 1858
subst 1828 1826 1825 1859 1857
+ 113 13
+ 5 17
+ 1002 1862
= 1863 1
+ 1 989
+ 5 1817
= 1866 8
refl 1865
law 1868
subst 1867 989 1504 1855 1869
+ 1453 8
+ 5 1649
= 1871 1872
all 1873
spec 34 113 208
spec 1874 1 1875
spec 1006 5 1876
subst 1864 1865 1825 1870 1877
= 1813 1004
refl 1810
law 1880
subst 1879 8 13 1302 1881
subst 1814 1861 1825 1878 1882
subst 1814 1825 1826 1860 1883
subst 1815 989 98 1824 1884
subst 1814 99 17 1490 1885
mp 1811 1812 1886
intro 1887
mp 1809 208 1888
intro 1889
gen 1890
mp 102 208 1891
intro 1892
dne 1893
mp 1805 208 1894
intro 1895
gen 1896
mp 102 208 1897
intro 1898
dne 1899
intro 1900
intro 1901
gen 1902
gen 1903
gen 1904
mp 112 1801 1905
intro 1906
= 609 1
spec 92 0 208
= 611 1
subst 1910 5 1 208 615
mp 1908 1909 1911
intro 1912
intro 1913
gen 1914
gen 1915
mp 97 1907 1916
intro 1917
spec 86 1 208
spec 3 1 208
mp 3 1919 1920
intro 1921
gen 1922
mp 89 1918 1923
intro 1924
= 371 1
spec 81 0 208
mp 1926 1927 1019
intro 1928
gen 1929
mp 84 1925 1930
intro 1931
+ 98 17
* 1933 5
= 1934 1
* 1 18
* 5 1933
= 1937 1
+ 404 61
+ 1460 1510
= 1940 1
+ 67 61
+ 121 1510
+ 121 1
= 1943 1944
spec 63 1 208
spec 62 5 1946
refl 1942
law 1948
subst 1945 61 56 1947 1949
+ 1 1510
= 1940 1951
spec 62 17 1946
refl 1939
law 1954
subst 1952 404 67 1953 1955
subst 1941 1942 74 1950 1956
* 5 99
+ 1460 56
= 1958 1959
spec 71 1 208
spec 70 17 1961
spec 1960 5 1962
subst 1938 1939 74 1957 1963
* 1933 1
* 1 1933
= 1965 1966
spec 63 18 208
spec 1967 1 1968
subst 1935 1936 74 1964 1969
gen 1970
gen 1971
gen 1972
mp 78 1932 1973
intro 1974
* 17 1273
* 17 157
+ 66 1977
= 1976 1978
imp 69 1979
all 1980
* 5 371
* 5 0
+ 56 1983
= 1982 1984
ind 69
* 17 609
= 1987 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1991 1992
* 17 0
= 1 1994
mul0 5
law 1996
refl 1983
law 1998
subst 1995 1983 0 1997 1999
refl 1990
law 2001
subst 1993 0 1983 2000 2002
= 1 1991
add0 56
law 2005
subst 2004 1990 56 2006 2002
subst 1989 1990 1984 2003 2007
= 1987 67
refl 1982
law 2010
subst 2009 371 1 1019 2011
subst 1988 56 1984 2008 2012
mp 1985 1986 2013
* 98 1287
= 2015 1
* 17 9
s 18
* 98 2018
= 2019 1
+ 65 17
* 98 18
+ 2022 98
= 2023 1
+ 68 17
* 98 17
+ 2026 121
+ 2027 98
= 2028 1
+ 67 17
+ 66 2030
+ 121 98
+ 2026 2032
+ 2026 1
= 2033 2034
* 98 6
= 1 2036
mulS 17 1
law 2038
refl 1977
law 2040
subst 2037 1977 2030 2039 2041
refl 2031
law 2043
subst 2035 2030 1977 2042 2044
+ 2027 1
+ 2026 1944
= 2046 2047
* 113 98
+ 2049 5
+ 2050 1
+ 2049 8
= 2051 2052
all 2053
spec 23 66 208
spec 2054 67 2055
spec 2048 17 2056
subst 2029 2031 1978 2045 2057
= 2023 979
refl 2021
law 2060
subst 2059 65 68 208 2061
subst 2024 2025 1978 2058 2062
mulS 17 8
law 2064
subst 2020 2021 1978 2063 2065
= 2015 1617
addS 5 1
law 2068
refl 1976
law 2070
subst 2067 1273 9 2069 2071
subst 2016 2017 1978 2066 2072
intro 2073
gen 2074
mp 1981 2014 2075
gen 2076
gen 2077
mp 72 1975 2078
intro 2079
* 5 157
* 157 5
= 2081 2082
imp 62 2083
all 2084
* 1 0
= 2086 48
ind 62
= 1983 1
= 1 199
refl 48
law 2091
subst 2090 48 0 379 2092
mul0 1
law 2094
subst 2089 0 48 2093 2095
mp 2087 2088 2096
* 17 6
= 2098 1
+ 56 5
+ 66 17
= 2101 1
+ 61 5
* 6 17
= 1 2104
spec 59 1 208
spec 58 5 2106
refl 2082
law 2108
subst 2105 2082 2103 2107 2109
= 2101 42
refl 2100
law 2112
subst 2111 56 61 208 2113
subst 2102 2103 2082 2110 2114
mulS 5 1
law 2116
subst 2099 2100 2082 2115 2117
intro 2118
gen 2119
mp 2085 2097 2120
gen 2121
mp 64 2080 2122
intro 2123
* 6 157
+ 2081 157
= 2125 2126
imp 58 2127
all 2128
* 157 0
+ 2086 0
= 2130 2131
ind 58
* 6 0
= 2134 1
+ 1983 0
= 1 2136
add0 2086
law 2138
refl 2131
law 2140
subst 2137 2131 2086 2139 2141
= 1 1983
refl 2086
law 2144
subst 2143 2086 0 2095 2145
subst 217 2086 2131 2142 2146
mul0 157
law 2148
subst 2135 0 2131 2147 2149
mp 2132 2133 2150
* 132 6
= 2152 1
+ 55 6
* 132 5
+ 2155 132
= 2156 1
+ 57 6
+ 66 5
+ 2159 132
= 2160 1
+ 57 5
s 2162
+ 2159 17
s 2164
= 2165 1
+ 2100 1
s 2167
+ 2101 5
s 2169
= 2170 1
+ 2100 157
+ 2101 6
= 2173 1275
= 1 2098
refl 2081
law 2176
subst 2175 2081 2100 2117 2177
refl 2172
law 2179
subst 2174 2100 2081 2178 2180
= 1 2173
addS 2100 1
law 2183
subst 2182 2172 2168 2184 2180
subst 2171 2172 2126 2181 2185
= 2165 157
+ 2159 1
+ 1992 5
= 2188 2189
+ 2026 5
+ 2191 1
+ 2034 5
= 2192 2193
all 2194
spec 29 56 208
spec 2195 1 2196
spec 2190 5 2197
refl 2163
law 2199
subst 2187 2162 2167 2198 2200
subst 2166 2168 2126 2186 2201
addS 57 5
law 2203
subst 2161 2163 2126 2202 2204
= 2156 1279
refl 2154
law 2207
subst 2206 55 57 208 2208
subst 2157 2158 2126 2205 2209
mulS 6 1
law 2211
subst 2153 2154 2126 2210 2212
intro 2213
gen 2214
mp 2129 2151 2215
gen 2216
mp 60 2124 2217
intro 2218
* 51 157
= 2220 157
imp 53 2221
all 2222
* 51 0
= 2224 0
ind 53
mul0 51
law 2227
mp 2225 2226 2228
* 51 6
= 2230 1
+ 52 51
+ 291 51
= 2233 1
+ 52 0
s 2235
+ 291 0
s 2237
= 2238 1
s 52
s 291
= 2241 157
refl 2240
law 2243
subst 2242 52 1 208 2244
= 2238 157
add0 52
law 2247
refl 2236
law 2249
subst 2246 2235 52 2248 2250
subst 2239 2240 157 2245 2251
addS 52 0
law 2253
subst 2234 2236 157 2252 2254
mulS 51 1
law 2256
subst 2231 2232 157 2255 2257
intro 2258
gen 2259
mp 2223 2229 2260
mp 54 2219 2261
intro 2262
* 0 157
= 2264 0
imp 49 2265
all 2266
* 0 0
= 2268 0
ind 49
mul0 0
law 2271
mp 2269 2270 2272
* 0 6
= 2274 1
+ 48 0
+ 199 0
= 2277 1
add0 48
law 2279
subst 2278 48 0 208 2280
mulS 0 1
law 2282
subst 2275 2276 0 2281 2283
intro 2284
gen 2285
mp 2267 2273 2286
mp 50 2263 2287
intro 2288
= 99 25
= 98 17
imp 2290 2291
= 114 8
= 113 5
imp 2293 2294
all 2295
spec 40 17 208
spec 2296 5 2297
spec 2292 1 2298
= 653 1
= 1356 1
spec 14 5 271
subst 2301 13 8 2302 208
subst 2300 42 8 2303 1395
mp 36 2299 2304
intro 2305
gen 2306
gen 2307
gen 2308
mp 47 2289 2309
intro 2310
+ 17 157
= 2312 1273
imp 2313 37
imp 38 2314
all 2315
= 609 371
imp 2317 90
ind 38
subst 1910 371 1 1019 208
subst 927 609 1 2320 1294
intro 2321
mp 2318 2319 2322
= 1351 9
inj 25 8
law 2325
+ 98 6
= 2327 1
subst 2328 1273 9 2069 208
= 1 2327
addS 17 1
law 2331
refl 2312
law 2333
subst 2330 2312 1351 2332 2334
subst 1354 2312 9 2329 2335
mp 2324 2326 2336
mp 36 208 2337
intro 2338
intro 2339
gen 2340
mp 2316 2323 2341
gen 2342
gen 2343
mp 41 2311 2344
intro 2345
+ 98 18
= 2347 1
+ 1933 5
= 2349 1
+ 1862 1
+ 17 98
+ 2352 1
+ 17 99
= 2353 2354
spec 656 17 657
spec 2355 1 2356
= 2349 13
spec 1364 5 1365
refl 19
law 2360
subst 2358 18 1862 2359 2361
subst 2350 2351 31 2357 2362
= 1 2349
+ 1933 1
+ 98 25
= 2365 2366
= 1826 1810
all 2368
spec 23 17 208
spec 2369 5 2370
spec 2367 1 2371
subst 2364 19 20 2372 2361
subst 2348 19 31 2363 2373
gen 2374
gen 2375
gen 2376
mp 35 2346 2377
intro 2378
+ 17 13
+ 653 17
= 1 2381
spec 2369 1 2370
spec 655 5 2383
refl 26
law 2385
subst 2382 26 2380 2384 2386
= 2347 99
refl 20
law 2389
subst 2388 8 13 1302 2390
subst 2348 2380 26 2387 2391
subst 2350 20 26 2392 2372
gen 2393
gen 2394
gen 2395
mp 30 2379 2396
intro 2397
+ 18 157
+ 17 1273
= 2399 2400
imp 21 2401
all 2402
+ 8 0
+ 5 371
= 2404 2405
ind 21
+ 18 0
= 2408 1
= 18 25
= 1 609
refl 371
law 2412
subst 2411 371 1 1019 2413
refl 8
law 2415
subst 2410 1 371 2414 2416
add0 8
law 2418
subst 2409 8 2405 2417 2419
mp 2406 2407 2420
+ 1933 6
= 2422 1
s 19
s 2349
= 2425 1
s 20
s 2347
= 2428 1
+ 17 9
+ 98 2018
= 2431 99
= 1 1287
subst 2433 1273 9 2069 1320
refl 2430
law 2435
subst 2432 9 1273 2434 2436
= 1 2431
addS 17 8
law 2439
subst 2438 2430 2427 2440 2436
subst 2429 2430 2400 2437 2441
= 2425 157
refl 2424
law 2444
subst 2443 19 20 208 2445
subst 2426 2427 2400 2442 2446
addS 18 1
law 2448
subst 2423 2424 2400 2447 2449
intro 2450
gen 2451
mp 2403 2421 2452
gen 2453
gen 2454
mp 24 2398 2455
intro 2456
+ 157 5
= 1273 2458
imp 14 2459
all 2460
= 371 2
ind 14
+ 0 5
= 1 2464
refl 2
law 2466
subst 2465 2 1 1920 2467
subst 1908 1 2 2468 1019
mp 2462 2463 2469
= 2018 1
s 13
+ 6 17
= 1 2473
spec 11 1 208
spec 10 5 2475
refl 2458
law 2477
subst 2474 2458 2472 2476 2478
= 2018 157
refl 9
law 2481
subst 2480 8 13 208 2482
subst 2471 2472 2458 2479 2483
subst 1288 9 2458 2484 2069
intro 2485
gen 2486
mp 2461 2470 2487
gen 2488
mp 16 2457 2489
intro 2490
+ 6 157
s 1273
= 2492 2493
imp 10 2494
all 2495
+ 157 0
= 2497 1016
ind 10
+ 6 0
= 2500 1
subst 1207 1 371 2414 1232
add0 157
law 2503
subst 2501 157 1016 2502 2504
mp 2498 2499 2505
+ 132 6
= 2507 1
s 7
s 1289
= 2510 1
s 9
s 2018
= 2513 157
refl 2512
law 2515
subst 2514 9 1273 2434 2516
= 2510 157
refl 2509
law 2519
subst 2518 7 9 208 2520
subst 2511 2512 2493 2517 2521
addS 6 1
law 2523
subst 2508 2509 2493 2522 2524
intro 2525
gen 2526
mp 2496 2506 2527
gen 2528
mp 12 2491 2529
intro 2530
+ 0 157
= 2532 157
imp 3 2533
all 2534
+ 0 0
= 2536 0
ind 3
add0 0
law 2539
mp 2537 2538 2540
+ 0 6
= 2542 1
s 2
s 2464
= 2545 157
refl 2544
law 2547
subst 2546 2 1 208 2548
addS 0 1
law 2550
subst 2543 2544 157 2549 2551
intro 2552
gen 2553
mp 2535 2541 2554
mp 4 2531 2555"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((0 = (Nat.succ (Nat.succ 0))) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + 0) = (((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + (Nat.succ 0))) → False))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((0 = (Nat.succ (Nat.succ 0))) → False) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + 0) = (((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + (Nat.succ 0))) → False)))) :=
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
