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
  peanis_table% "v n6
v n3
+ 0 1
v n0
+ 2 3
v n5
v n4
+ 5 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
+ 0 13
v n1
+ 1 15
+ 14 16
+ 17 3
+ 5 15
+ 6 13
+ 19 20
= 18 21
imp 22 9
all 23
imp 24 9
imp 12 25
all 26
all 27
all 28
all 29
all 30
all 31
imp 25 12
all 33
all 34
all 35
all 36
all 37
all 38
s 2
+ 40 3
= 41 7
imp 42 9
all 43
imp 44 9
s 17
+ 46 3
= 47 21
imp 48 9
all 49
imp 50 9
imp 45 51
all 52
all 53
all 54
all 55
all 56
all 57
imp 51 45
all 59
all 60
all 61
all 62
all 63
all 64
+ 6 15
+ 66 3
+ 1 13
= 67 68
imp 69 9
all 70
imp 71 9
+ 15 6
+ 73 3
+ 13 1
= 74 75
imp 76 9
all 77
imp 78 9
imp 72 79
all 80
all 81
all 82
all 83
imp 79 72
all 85
all 86
all 87
all 88
s 66
+ 90 3
= 91 68
imp 92 9
all 93
imp 94 9
s 73
+ 96 3
= 97 75
imp 98 9
all 99
imp 100 9
imp 95 101
all 102
all 103
all 104
all 105
imp 101 95
all 107
all 108
all 109
all 110
s 6
+ 112 15
+ 113 3
= 114 68
imp 115 9
all 116
imp 117 9
imp 95 118
all 119
all 120
all 121
all 122
imp 118 95
all 124
all 125
all 126
all 127
+ 13 15
s 129
+ 130 3
s 13
+ 132 15
= 131 133
imp 134 9
all 135
imp 136 9
all 137
all 138
s 68
+ 140 3
= 141 113
imp 142 9
all 143
imp 144 9
+ 1 3
= 146 129
imp 145 147
imp 72 148
all 149
all 150
all 151
all 152
+ 68 3
= 154 113
imp 155 9
all 156
imp 157 9
s 1
+ 159 3
= 129 160
imp 158 161
imp 95 162
all 163
all 164
all 165
all 166
imp 167 9
imp 153 168
imp 169 9
imp 170 9
imp 139 171
imp 172 9
imp 173 9
imp 128 174
imp 175 9
imp 176 9
imp 123 177
imp 178 9
imp 179 9
imp 111 180
imp 181 9
imp 182 9
imp 106 183
imp 184 9
imp 185 9
imp 89 186
imp 187 9
imp 188 9
imp 84 189
imp 190 9
imp 191 9
imp 65 192
imp 193 9
imp 194 9
imp 58 195
imp 196 9
imp 197 9
imp 39 198
imp 199 9
imp 200 9
imp 32 201
imp 202 9"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
v n4
+ 72 1
= 73 57
imp 74 44
all 75
imp 76 44
+ 72 17
+ 78 1
+ 57 5
= 79 80
imp 81 44
all 82
imp 83 44
imp 53 84
imp 77 85
all 86
all 87
all 88
all 89
+ 80 1
= 91 18
imp 92 44
all 93
imp 94 44
imp 95 62
all 96
all 97
all 98
= 7 5
imp 100 44
all 101
imp 102 44
imp 103 44
all 104
= 1 0
imp 106 44
s 1
= 5 108
imp 109 44
all 110
imp 111 44
imp 107 112
all 113
imp 49 44
s 17
+ 116 1
= 117 5
imp 118 44
all 119
imp 120 44
imp 115 121
imp 53 122
all 123
all 124
= 8 17
imp 126 44
all 127
imp 128 44
imp 129 49
imp 53 130
all 131
all 132
v n6
+ 134 57
+ 135 1
v n5
+ 137 72
= 136 138
imp 139 44
all 140
imp 141 44
+ 134 17
+ 143 80
+ 144 1
+ 137 5
+ 146 78
= 145 147
imp 148 44
all 149
imp 150 44
imp 142 151
all 152
all 153
all 154
all 155
all 156
all 157
imp 151 142
all 159
all 160
all 161
all 162
all 163
all 164
s 72
+ 166 1
= 167 57
imp 168 44
all 169
imp 170 44
s 78
+ 172 1
= 173 80
imp 174 44
all 175
imp 176 44
imp 53 177
imp 171 178
all 179
all 180
all 181
all 182
s 135
+ 184 1
= 185 138
imp 186 44
all 187
imp 188 44
s 144
+ 190 1
= 191 147
imp 192 44
all 193
imp 194 44
imp 189 195
all 196
all 197
all 198
all 199
all 200
all 201
s 80
+ 203 1
= 204 18
imp 205 44
all 206
imp 207 44
s 57
+ 209 1
= 210 17
imp 211 44
all 212
imp 213 44
imp 208 214
all 215
all 216
all 217
imp 195 189
all 219
all 220
all 221
all 222
all 223
all 224
+ 72 5
+ 226 1
+ 57 17
= 227 228
imp 229 44
all 230
imp 231 44
+ 5 72
+ 233 1
+ 17 57
= 234 235
imp 236 44
all 237
imp 238 44
imp 232 239
all 240
all 241
all 242
all 243
imp 239 232
all 245
all 246
all 247
all 248
s 226
+ 250 1
= 251 228
imp 252 44
all 253
imp 254 44
s 233
+ 256 1
= 257 235
imp 258 44
all 259
imp 260 44
imp 255 261
all 262
all 263
all 264
all 265
imp 261 255
all 267
all 268
all 269
all 270
+ 166 5
+ 272 1
= 273 228
imp 274 44
all 275
imp 276 44
imp 255 277
all 278
all 279
all 280
all 281
imp 277 255
all 283
all 284
all 285
all 286
s 18
+ 288 1
+ 116 5
= 289 290
imp 291 44
all 292
imp 293 44
all 294
all 295
= 117 6
imp 297 44
all 298
imp 299 44
imp 300 53
all 301
all 302
s 228
+ 304 1
= 305 272
imp 306 44
all 307
imp 308 44
= 58 18
imp 309 310
imp 232 311
all 312
all 313
all 314
all 315
+ 228 1
= 317 272
imp 318 44
all 319
imp 320 44
= 18 210
imp 321 322
imp 255 323
all 324
all 325
all 326
all 327
imp 328 44
imp 316 329
imp 330 44
imp 331 44
imp 296 332
imp 333 44
imp 334 44
imp 287 335
imp 336 44
imp 337 44
imp 282 338
imp 339 44
imp 340 44
imp 271 341
imp 342 44
imp 343 44
imp 266 344
imp 345 44
imp 346 44
imp 249 347
imp 348 44
imp 349 44
imp 244 350
imp 351 44
imp 352 44
imp 225 353
imp 354 44
imp 355 44
imp 202 356
imp 357 44
imp 358 44
imp 165 359
imp 360 44
hyp
mp 158 362 362
mp 165 362 362
mp 202 362 362
mp 225 362 362
mp 244 362 362
mp 249 362 362
mp 266 362 362
mp 271 362 362
mp 282 362 362
mp 287 362 362
mp 296 362 362
mp 316 362 362
mp 328 374 362
intro 375
mp 331 373 376
intro 377
mp 334 372 378
intro 379
mp 337 371 380
intro 381
mp 340 370 382
intro 383
mp 343 369 384
intro 385
mp 346 368 386
intro 387
mp 349 367 388
intro 389
mp 352 366 390
intro 391
mp 355 365 392
intro 393
mp 358 364 394
intro 395
mp 361 363 396
intro 397
intro 398
+ 72 57
+ 400 1
= 401 5
imp 402 44
all 403
imp 404 44
= 8 400
imp 406 44
all 407
imp 408 44
= 228 1
imp 409 410
imp 405 411
spec 132 18 362
spec 412 210 413
mp 321 414 362
= 273 250
imp 416 44
all 417
imp 418 44
s 137
+ 420 17
+ 421 1
+ 137 17
s 423
= 422 424
imp 425 44
all 426
imp 427 44
+ 424 1
= 429 5
imp 430 44
all 431
imp 432 44
= 422 5
imp 434 44
all 435
imp 436 44
imp 433 437
imp 428 438
s 134
+ 440 57
+ 441 1
= 442 17
imp 443 44
all 444
imp 445 44
= 442 5
imp 447 44
all 448
imp 449 44
imp 53 450
imp 446 451
all 452
s 58
spec 70 210 362
spec 453 454 455
spec 439 18 456
= 210 454
= 272 1
imp 459 437
spec 55 210 362
spec 460 454 461
s 0
+ 1 57
+ 463 464
= 1 250
= 250 1
+ 464 463
+ 233 463
= 469 1
+ 463 57
+ 1 471
+ 463 1
+ 5 473
+ 463 8
= 474 475
spec 29 1 362
spec 28 463 477
spec 476 57 478
+ 57 463
+ 1 480
+ 72 463
+ 5 482
= 483 8
+ 1 72
= 73 485
spec 15 57 362
spec 486 463 487
refl 481
law 489
subst 484 480 471 488 490
+ 5 73
= 234 492
spec 23 1 362
spec 22 57 494
spec 493 463 495
subst 470 481 472 491 496
subst 470 472 465 479 497
s 464
= 1 469
+ 464 0
s 501
+ 233 0
s 503
= 504 108
add0 464
law 506
refl 502
law 508
subst 505 501 464 507 509
addS 464 0
law 511
subst 470 502 499 510 512
refl 468
law 514
subst 500 468 499 513 515
= 250 108
spec 486 1 487
refl 454
law 519
subst 517 58 464 518 520
subst 467 499 468 516 521
subst 467 468 465 498 522
subst 466 454 465 523 520
+ 471 1
+ 463 72
+ 526 5
= 527 1
+ 463 58
+ 463 226
= 530 473
refl 529
law 532
subst 531 58 464 518 533
+ 526 1
+ 463 73
= 535 536
+ 463 5
+ 538 1
= 539 475
all 540
spec 23 463 362
spec 541 57 542
spec 537 1 543
subst 528 529 465 534 544
= 272 13
= 166 1
= 1 482
= 482 1
+ 57 0
s 550
+ 72 0
s 552
= 553 108
add0 57
law 555
refl 551
law 557
subst 554 550 57 556 558
addS 57 0
law 560
subst 549 551 209 559 561
refl 480
law 563
subst 548 480 209 562 564
subst 547 480 471 488 565
refl 210
law 567
subst 546 209 471 566 568
subst 459 525 465 545 569
subst 459 465 454 524 570
mp 458 462 571
mp 419 457 572
= 317 228
imp 574 44
all 575
imp 576 44
= 429 400
imp 578 44
all 579
imp 580 44
imp 405 433
imp 581 582
= 185 17
imp 584 44
all 585
imp 586 44
= 185 5
imp 588 44
all 589
imp 590 44
imp 53 591
imp 587 592
all 593
spec 70 454 362
spec 594 18 595
spec 583 18 596
mp 255 597 362
= 18 18
imp 410 405
spec 55 18 362
spec 600 18 601
refl 18
law 603
mp 599 602 604
mp 577 598 605
mp 255 573 606
mp 277 415 607
intro 608
intro 609
gen 610
gen 611
gen 612
gen 613
mp 328 399 614
intro 615
= 317 226
imp 617 44
all 618
imp 619 44
+ 423 1
= 621 5
imp 622 44
all 623
imp 624 44
= 8 423
imp 626 44
all 627
imp 628 44
= 226 1
imp 629 630
imp 625 631
spec 132 58 362
spec 632 18 633
mp 232 634 362
= 305 250
imp 636 44
all 637
imp 638 44
s 400
+ 640 1
= 641 6
imp 642 44
all 643
imp 644 44
imp 645 405
spec 302 18 362
spec 646 58 647
= 305 304
imp 649 44
all 650
imp 651 44
= 641 640
imp 653 44
all 654
imp 655 44
= 641 5
imp 657 44
all 658
imp 659 44
imp 660 660
imp 656 661
s 138
+ 663 1
= 664 17
imp 665 44
all 666
imp 667 44
= 664 5
imp 669 44
all 670
imp 671 44
imp 53 672
imp 668 673
all 674
spec 70 288 362
spec 675 288 676
spec 662 454 677
= 288 288
= 304 1
imp 680 660
spec 55 288 362
spec 681 288 682
refl 288
law 684
mp 679 683 685
mp 652 678 686
= 641 421
imp 688 44
all 689
imp 690 44
imp 437 660
imp 691 692
spec 675 210 676
spec 693 454 694
mp 309 695 362
mp 419 696 572
mp 639 687 697
mp 639 648 698
mp 620 635 699
intro 700
intro 701
gen 702
gen 703
gen 704
gen 705
mp 316 616 706
intro 707
+ 17 463
+ 709 1
+ 5 463
= 710 711
imp 712 44
all 713
imp 714 44
= 227 18
imp 716 44
all 717
imp 718 44
= 73 17
imp 720 44
all 721
imp 722 44
imp 719 723
all 724
spec 98 5 362
spec 725 1 726
spec 96 463 727
= 117 711
imp 729 44
all 730
imp 731 44
= 710 116
imp 733 44
all 734
imp 735 44
+ 480 1
= 737 209
imp 738 44
all 739
imp 740 44
= 210 5
imp 742 44
all 743
imp 744 44
= 737 5
imp 746 44
all 747
imp 748 44
imp 745 749
imp 741 750
+ 1 463
+ 482 1
= 753 17
imp 754 44
all 755
imp 756 44
= 753 5
imp 758 44
all 759
imp 760 44
imp 53 761
imp 757 762
all 763
spec 70 711 362
spec 764 6 765
spec 751 752 766
= 711 6
= 709 1
imp 769 749
spec 55 711 362
spec 770 6 771
= 1 116
= 116 1
= 25 37
spec 15 5 362
spec 775 463 776
= 1 709
+ 5 0
s 779
+ 17 0
s 781
= 782 108
add0 5
law 784
refl 780
law 786
subst 783 779 5 785 787
addS 5 0
law 789
subst 769 780 6 788 790
refl 711
law 792
subst 778 711 6 791 793
subst 774 711 538 777 794
refl 6
law 796
subst 773 6 538 795 797
subst 769 538 6 798 777
mp 768 772 799
mp 736 767 800
= 7 711
imp 802 44
all 803
imp 804 44
= 210 116
imp 806 44
all 807
imp 808 44
imp 121 745
imp 809 810
= 167 17
imp 812 44
all 813
imp 814 44
= 167 5
imp 816 44
all 817
imp 818 44
imp 53 819
imp 815 820
all 821
spec 70 6 362
spec 822 108 823
spec 811 752 824
mp 300 825 362
= 108 752
= 6 1
imp 828 121
spec 55 108 362
spec 829 752 830
= 1 711
spec 15 1 362
spec 14 463 833
refl 752
law 835
subst 832 752 473 834 836
= 711 1
+ 1 0
s 839
= 780 108
add0 1
law 842
refl 840
law 844
subst 841 839 1 843 845
addS 1 0
law 847
subst 838 840 108 846 848
subst 832 752 108 849 836
subst 828 752 473 834 850
subst 828 473 752 837 851
mp 827 831 852
mp 805 826 853
mp 732 801 854
mp 715 728 855
intro 856
gen 857
gen 858
mp 303 708 859
intro 860
= 9 7
= 288 1
= 305 5
imp 864 44
all 865
imp 866 44
imp 863 867
spec 55 9 362
spec 868 7 869
+ 463 13
= 1 290
= 290 1
+ 463 17
+ 874 5
= 875 1
+ 463 18
= 877 473
spec 775 1 776
refl 475
law 880
subst 878 8 13 879 881
+ 874 1
+ 463 25
= 883 884
spec 541 5 542
spec 885 1 886
subst 876 475 871 882 887
= 290 13
refl 7
law 890
subst 889 6 538 795 891
subst 873 539 871 888 892
subst 872 7 871 893 891
+ 13 463
+ 5 17
+ 896 463
= 897 1
+ 1 538
spec 476 5 478
+ 1 711
+ 5 709
= 902 8
refl 901
law 904
subst 903 711 538 777 905
+ 896 1
= 907 26
spec 22 5 494
spec 908 463 909
subst 898 901 899 906 910
subst 898 899 871 900 911
s 13
= 1 897
+ 13 0
s 915
+ 896 0
s 917
= 918 108
add0 13
law 920
refl 916
law 922
subst 919 915 13 921 923
addS 13 0
law 925
subst 898 916 913 924 926
refl 895
law 928
subst 914 895 913 927 929
= 288 108
refl 9
law 932
subst 931 8 13 879 933
subst 863 913 895 930 934
subst 863 895 871 912 935
subst 863 871 7 894 936
mp 862 870 937
gen 938
gen 939
mp 296 861 940
intro 941
= 251 272
imp 943 44
all 944
imp 945 44
= 429 421
imp 947 44
all 948
imp 949 44
imp 437 433
imp 950 951
spec 594 210 595
spec 952 18 953
= 454 210
imp 467 433
spec 55 454 362
spec 956 210 957
= 1 272
subst 959 210 465 570 568
subst 467 465 210 960 523
mp 955 958 961
mp 946 954 962
= 422 400
imp 964 44
all 965
imp 966 44
imp 405 437
imp 967 968
spec 453 18 455
spec 969 18 970
mp 277 971 362
mp 577 972 605
mp 277 963 973
intro 974
gen 975
gen 976
gen 977
gen 978
mp 287 942 979
intro 980
intro 607
gen 982
gen 983
gen 984
gen 985
mp 282 981 986
intro 987
= 257 228
imp 989 44
all 990
imp 991 44
= 251 256
imp 993 44
all 994
imp 995 44
+ 17 137
s 997
= 429 998
imp 999 44
all 1000
imp 1001 44
+ 998 1
= 1003 5
imp 1004 44
all 1005
imp 1006 44
imp 1007 433
imp 1002 1008
spec 594 499 595
spec 1009 18 1010
= 454 499
spec 956 499 957
= 1 256
= 256 1
subst 1015 468 465 498 516
refl 499
law 1017
subst 1014 499 465 1016 1018
subst 467 465 499 1019 523
mp 1012 1013 1020
mp 996 1011 1021
+ 235 1
= 1023 228
imp 1024 44
all 1025
imp 1026 44
+ 57 72
= 1003 1028
imp 1029 44
all 1030
imp 1031 44
+ 1028 1
= 1033 5
imp 1034 44
all 1035
imp 1036 44
imp 1037 1007
imp 1032 1038
+ 57 134
s 1040
+ 1041 1
= 1042 17
imp 1043 44
all 1044
imp 1045 44
= 1042 5
imp 1047 44
all 1048
imp 1049 44
imp 53 1050
imp 1046 1051
all 1052
spec 70 499 362
spec 1053 896 1054
spec 1039 18 1055
mp 261 1056 362
= 896 18
= 235 1
imp 1059 1037
spec 55 896 362
spec 1060 18 1061
= 1 228
= 58 464
spec 15 17 362
spec 1064 5 1065
subst 1063 18 896 1066 604
mp 1058 1062 1067
mp 1027 1057 1068
mp 992 1022 1069
intro 1070
gen 1071
gen 1072
gen 1073
gen 1074
mp 271 988 1075
intro 1076
= 251 235
imp 1078 44
all 1079
imp 1080 44
= 257 250
imp 1082 44
all 1083
imp 1084 44
= 1003 424
imp 1086 44
all 1087
imp 1088 44
imp 433 1007
imp 1089 1090
spec 1053 454 1054
spec 1091 896 1092
= 499 454
imp 1015 1007
spec 55 499 362
spec 1095 454 1096
subst 1015 465 454 524 1016
mp 1094 1097 1098
mp 1085 1093 1099
= 317 235
imp 1101 44
all 1102
imp 1103 44
spec 583 896 596
mp 255 1105 362
= 18 896
spec 600 896 601
mp 1107 1108 1066
mp 1104 1106 1109
mp 1081 1100 1110
intro 1111
gen 1112
gen 1113
gen 1114
gen 1115
mp 266 1077 1116
intro 1117
= 234 228
imp 1119 44
all 1120
imp 1121 44
= 227 233
imp 1123 44
all 1124
imp 1125 44
= 621 997
imp 1127 44
all 1128
imp 1129 44
+ 997 1
= 1131 5
imp 1132 44
all 1133
imp 1134 44
imp 1135 625
imp 1130 1136
= 136 17
imp 1138 44
all 1139
imp 1140 44
= 136 5
imp 1142 44
all 1143
imp 1144 44
imp 53 1145
imp 1141 1146
all 1147
spec 70 58 362
spec 1148 464 1149
spec 1137 18 1150
imp 630 625
spec 55 58 362
spec 1152 464 1153
mp 1064 1154 518
mp 1126 1151 1155
= 1131 1028
imp 1157 44
all 1158
imp 1159 44
imp 1037 1135
imp 1160 1161
+ 1040 1
= 1163 17
imp 1164 44
all 1165
imp 1166 44
= 1163 5
imp 1168 44
all 1169
imp 1170 44
imp 53 1171
imp 1167 1172
all 1173
spec 70 464 362
spec 1174 896 1175
spec 1162 18 1176
mp 239 1177 362
mp 1027 1178 1068
mp 1122 1156 1179
intro 1180
gen 1181
gen 1182
gen 1183
gen 1184
mp 249 1118 1185
intro 1186
= 227 235
imp 1188 44
all 1189
imp 1190 44
= 234 226
imp 1192 44
all 1193
imp 1194 44
= 1131 423
imp 1196 44
all 1197
imp 1198 44
imp 625 1135
imp 1199 1200
spec 1174 58 1175
spec 1201 896 1202
= 464 58
= 233 1
imp 1205 1135
spec 55 464 362
spec 1206 58 1207
= 1 226
refl 58
law 1210
subst 1209 58 464 518 1211
mp 1204 1208 1212
mp 1195 1203 1213
= 621 400
imp 1215 44
all 1216
imp 1217 44
imp 405 625
imp 1218 1219
spec 1148 18 1149
spec 1220 896 1221
mp 232 1222 362
mp 1104 1223 1109
mp 1191 1214 1224
intro 1225
gen 1226
gen 1227
gen 1228
gen 1229
mp 244 1187 1230
intro 1231
+ 135 18
s 1233
+ 1234 1
+ 138 18
= 1235 1236
imp 1237 44
all 1238
imp 1239 44
v n7
+ 1241 72
+ 1242 5
s 1243
+ 1244 1
+ 134 137
+ 1246 5
= 1245 1247
imp 1248 44
all 1249
imp 1250 44
s 1242
+ 1252 1
= 1253 1246
imp 1254 44
all 1255
imp 1256 44
imp 1251 1257
v n8
+ 1259 137
+ 1260 5
s 1261
+ 1262 1
= 1263 18
imp 1264 44
all 1265
imp 1266 44
s 1260
+ 1268 1
= 1269 17
imp 1270 44
all 1271
imp 1272 44
imp 1267 1273
all 1274
spec 217 423 362
spec 1275 400 1276
spec 1258 8 1277
= 191 1236
imp 1279 44
all 1280
imp 1281 44
= 1235 190
imp 1283 44
all 1284
imp 1285 44
+ 1242 228
s 1287
+ 1288 1
+ 1241 57
+ 1290 78
s 1291
= 1289 1292
imp 1293 44
all 1294
imp 1295 44
+ 1292 1
= 1297 5
imp 1298 44
all 1299
imp 1300 44
= 1289 5
imp 1302 44
all 1303
imp 1304 44
imp 1301 1305
imp 1296 1306
+ 400 8
+ 1260 400
s 1309
+ 1310 1
= 1311 17
imp 1312 44
all 1313
imp 1314 44
= 1311 5
imp 1316 44
all 1317
imp 1318 44
imp 53 1319
imp 1315 1320
all 1321
+ 146 25
s 1323
+ 423 8
s 1325
spec 70 1326 362
spec 1322 1324 1327
spec 1307 1308 1328
= 1326 1324
= 1234 1
imp 1331 1305
spec 55 1326 362
spec 1332 1324 1333
+ 5 997
+ 1 1335
+ 463 1336
= 1 190
= 190 1
+ 1336 463
+ 17 1040
+ 5 1341
+ 1342 463
= 1343 1
+ 463 1335
+ 1 1345
spec 476 1335 478
+ 1335 463
+ 1 1348
+ 1341 463
+ 5 1350
= 1351 8
= 1350 1
+ 463 997
+ 5 1354
+ 17 473
= 1356 884
+ 57 8
+ 5 58
= 1358 1359
all 1360
spec 29 5 362
spec 1361 463 1362
spec 1357 997 1363
+ 997 463
+ 5 1365
+ 1040 463
+ 17 1367
= 1368 25
= 1367 1
+ 463 137
+ 17 1371
+ 57 473
= 1373 529
+ 72 8
= 1375 492
all 1376
spec 29 17 362
spec 1377 463 1378
spec 1374 137 1379
+ 137 463
+ 17 1381
+ 134 463
+ 57 1383
= 1384 58
+ 134 1
+ 1 134
= 1386 1387
spec 15 137 362
spec 1388 463 1389
refl 1382
law 1391
subst 1385 1381 1371 1390 1392
+ 57 1386
= 1163 1394
= 227 1375
all 1396
spec 23 17 362
spec 1397 137 1398
spec 1395 463 1399
subst 1370 1382 1372 1393 1400
subst 1370 1372 1354 1380 1401
refl 1366
law 1403
subst 1369 1365 1354 1402 1404
+ 1341 1
+ 17 1163
= 1406 1407
= 91 1358
all 1409
spec 23 5 362
spec 1410 997 1411
spec 1408 463 1412
subst 1353 1366 1355 1405 1413
subst 1353 1355 1345 1364 1414
refl 1349
law 1416
subst 1352 1348 1345 1415 1417
+ 1342 1
+ 5 1406
= 1419 1420
spec 22 1335 494
spec 1421 463 1422
subst 1344 1349 1346 1418 1423
subst 1344 1346 1337 1347 1424
s 1336
= 1 1343
+ 1336 0
s 1428
+ 1342 0
s 1430
= 1431 108
add0 1336
law 1433
refl 1429
law 1435
subst 1432 1428 1336 1434 1436
addS 1336 0
law 1438
subst 1344 1429 1426 1437 1439
refl 1340
law 1441
subst 1427 1340 1426 1440 1442
= 190 108
= 144 1
+ 5 137
+ 1446 37
+ 17 134
+ 5 57
+ 1448 1449
= 1450 1
+ 1 997
+ 5 1452
spec 1361 1 1362
spec 27 997 1454
+ 137 37
+ 5 1456
+ 134 1449
+ 17 1458
= 1459 25
= 1458 1
+ 1 423
+ 5 135
= 1463 8
spec 1388 17 1389
refl 1462
law 1466
subst 1464 423 997 1465 1467
+ 134 8
+ 5 1386
= 1469 1470
+ 1241 8
+ 1241 1
+ 5 1473
= 1472 1474
all 1475
spec 29 137 362
spec 1476 1 1477
spec 1471 17 1478
subst 1461 1462 1452 1468 1479
refl 1457
law 1481
subst 1460 1456 1452 1480 1482
+ 1448 1
+ 17 1386
= 1484 1485
spec 1410 137 1411
spec 1486 37 1487
subst 1451 1457 1453 1483 1488
subst 1451 1453 1336 1455 1489
+ 1446 25
+ 1448 80
= 1492 1484
spec 1064 1 1065
refl 1491
law 1495
subst 1493 25 37 1494 1496
+ 1 80
= 144 1498
spec 1388 5 1389
refl 1323
law 1501
subst 1499 146 1446 1500 1502
subst 1445 1491 1447 1497 1503
subst 1445 1447 1336 1490 1504
refl 1324
law 1506
subst 1444 1323 1336 1505 1507
subst 1339 1426 1340 1443 1508
subst 1339 1340 1337 1425 1509
subst 1338 1324 1337 1510 1507
= 1234 108
= 1233 1
+ 997 13
+ 1040 896
= 1515 1
+ 1 1446
+ 17 1517
+ 5 1448
+ 57 1519
= 1520 1
+ 17 1446
+ 1 1522
+ 57 1448
+ 5 1524
= 1525 8
+ 57 25
+ 17 58
= 1527 1528
spec 1377 5 1378
spec 1529 137 1530
refl 1523
law 1532
subst 1526 1522 1335 1531 1533
spec 1377 1 1378
spec 1360 1446 1535
subst 1521 1523 1336 1534 1536
+ 137 13
+ 17 1538
+ 134 896
+ 57 1540
= 1541 58
= 1540 1
+ 1 146
+ 5 143
= 1545 8
refl 1544
law 1547
subst 1546 146 1446 1500 1548
spec 1471 5 1478
subst 1543 1544 1517 1549 1550
refl 1539
law 1552
subst 1542 1538 1517 1551 1553
spec 1395 13 1399
subst 1516 1539 1518 1554 1555
subst 1516 1518 1336 1537 1556
+ 997 8
+ 1040 18
= 1559 1163
refl 1558
law 1561
subst 1560 8 13 879 1562
+ 1 18
= 1233 1564
refl 1325
law 1566
subst 1565 423 997 1465 1567
subst 1513 1558 1514 1563 1568
subst 1513 1514 1336 1557 1569
refl 1326
law 1571
subst 1512 1325 1336 1570 1572
subst 1331 1426 1340 1443 1573
subst 1331 1340 1337 1425 1574
subst 1331 1337 1324 1511 1575
mp 1330 1334 1576
mp 1286 1329 1577
+ 147 1
= 1579 1236
imp 1580 44
all 1581
imp 1582 44
+ 137 57
+ 143 1584
= 1297 1585
imp 1586 44
all 1587
imp 1588 44
+ 1585 1
= 1590 5
imp 1591 44
all 1592
imp 1593 44
imp 1594 1301
imp 1589 1595
+ 1259 72
+ 1597 1584
s 1598
+ 1599 1
= 1600 17
imp 1601 44
all 1602
imp 1603 44
= 1600 5
imp 1605 44
all 1606
imp 1607 44
imp 53 1608
imp 1604 1609
all 1610
+ 73 80
spec 70 1324 362
spec 1611 1612 1613
spec 1596 1308 1614
mp 195 1615 362
= 1612 1308
= 147 1
imp 1618 1594
spec 55 1612 362
spec 1619 1308 1620
+ 5 1028
+ 1 1622
= 1 1236
= 1236 1
+ 1028 13
+ 72 137
+ 1627 896
= 1628 1
+ 1 233
+ 57 1630
+ 72 1335
= 1632 1
+ 57 233
+ 1 1634
+ 72 997
+ 5 1636
= 1637 8
+ 72 25
+ 17 73
= 1639 1640
+ 137 8
+ 137 1
+ 5 1643
= 1642 1644
all 1645
spec 29 57 362
spec 1646 5 1647
spec 1641 72 1648
refl 1635
law 1650
subst 1638 1634 1622 1649 1651
spec 1646 1 1647
spec 1376 233 1653
subst 1633 1635 1623 1652 1654
+ 72 13
+ 57 1656
+ 137 896
+ 72 1658
= 1659 73
= 1658 1
+ 1 226
+ 5 423
= 1663 8
+ 1 137
= 1643 1665
spec 15 72 362
spec 1666 5 1667
refl 1662
law 1669
subst 1664 226 233 1668 1670
all 1471
spec 29 72 362
spec 1672 1 1673
spec 1645 5 1674
subst 1661 1662 1630 1671 1675
refl 1657
law 1677
subst 1660 1656 1630 1676 1678
+ 1627 1
+ 72 1643
= 1680 1681
+ 146 1
= 1683 1642
all 1684
spec 23 57 362
spec 1685 72 1686
spec 1682 13 1687
subst 1629 1657 1631 1679 1688
subst 1629 1631 1623 1655 1689
+ 1028 8
+ 1627 18
= 1692 1680
refl 1691
law 1694
subst 1693 8 13 879 1695
= 1236 1564
spec 1666 57 1667
refl 1308
law 1699
subst 1697 400 1028 1698 1700
subst 1625 1691 1626 1696 1701
subst 1625 1626 1623 1690 1702
subst 1624 1308 1623 1703 1700
+ 485 1449
+ 17 72
+ 1446 1706
= 1707 1
+ 72 1449
+ 1 1709
+ 137 1706
+ 5 1711
= 1712 8
= 1711 1
+ 5 400
+ 17 138
= 1716 25
refl 1715
law 1718
subst 1717 400 1028 1698 1719
+ 137 25
+ 17 1643
= 1721 1722
spec 1672 5 1673
spec 1723 57 1724
subst 1714 1715 1622 1720 1725
refl 1710
law 1727
subst 1713 1709 1622 1726 1728
+ 1446 1
= 1730 1644
spec 22 72 494
spec 1731 1449 1732
subst 1708 1710 1623 1729 1733
+ 485 80
+ 1446 78
= 1736 1730
spec 486 5 487
refl 1735
law 1739
subst 1737 80 1449 1738 1740
+ 1 78
= 147 1742
spec 1666 1 1667
refl 1612
law 1745
subst 1743 73 485 1744 1746
subst 1618 1735 1705 1741 1747
subst 1618 1705 1623 1734 1748
subst 1618 1623 1308 1704 1749
mp 1617 1621 1750
mp 1583 1616 1751
mp 1282 1578 1752
mp 1240 1278 1753
intro 1754
gen 1755
gen 1756
gen 1757
gen 1758
gen 1759
gen 1760
mp 225 1232 1761
intro 1762
+ 209 5
+ 1764 1
= 1765 18
imp 1766 44
all 1767
imp 1768 44
= 273 80
imp 1770 44
all 1771
imp 1772 44
imp 1773 171
+ 420 5
+ 1775 1
= 1776 18
imp 1777 44
all 1778
imp 1779 44
+ 420 1
= 1781 17
imp 1782 44
all 1783
imp 1784 44
imp 1780 1785
all 1786
spec 98 116 362
spec 1787 5 1788
spec 1774 1 1789
= 1765 203
imp 1791 44
all 1792
imp 1793 44
+ 166 17
+ 1795 1
= 1796 172
imp 1797 44
all 1798
imp 1799 44
= 173 5
imp 1801 44
all 1802
imp 1803 44
= 1796 5
imp 1805 44
all 1806
imp 1807 44
imp 1804 1808
imp 1800 1809
+ 420 57
+ 1811 1
= 1812 17
imp 1813 44
all 1814
imp 1815 44
= 1812 5
imp 1817 44
all 1818
imp 1819 44
imp 53 1820
imp 1816 1821
all 1822
s 25
spec 70 117 362
spec 1823 1824 1825
spec 1810 8 1826
= 117 1824
= 1764 1
imp 1829 1808
spec 55 117 362
spec 1830 1824 1831
spec 11 17 362
spec 458 1 1833
mp 1828 1832 1834
mp 1794 1827 1835
mp 208 1836 362
mp 1769 1790 1837
intro 1838
gen 1839
gen 1840
gen 1841
mp 218 1763 1842
intro 1843
= 1235 147
imp 1845 44
all 1846
imp 1847 44
= 191 1234
imp 1849 44
all 1850
imp 1851 44
= 1297 1288
imp 1853 44
all 1854
imp 1855 44
imp 1305 1301
imp 1856 1857
spec 1611 1326 1613
spec 1858 1612 1859
= 1324 1326
imp 1339 1301
spec 55 1324 362
spec 1862 1326 1863
= 1 1234
subst 1865 1326 1337 1575 1572
subst 1339 1337 1326 1866 1510
mp 1861 1864 1867
mp 1852 1860 1868
+ 1236 1
= 1870 147
imp 1871 44
all 1872
imp 1873 44
+ 1246 228
= 1289 1875
imp 1876 44
all 1877
imp 1878 44
+ 1875 1
= 1880 5
imp 1881 44
all 1882
imp 1883 44
imp 1884 1305
imp 1879 1885
spec 1322 1308 1327
spec 1886 1612 1887
= 19 18
imp 1889 44
all 1890
imp 1891 44
= 317 5
imp 1893 44
all 1894
imp 1895 44
= 1289 1247
imp 1897 44
all 1898
imp 1899 44
imp 1896 1900
imp 1257 1901
+ 1241 134
= 1269 1903
imp 1904 44
all 1905
imp 1906 44
+ 1260 17
s 1908
+ 1909 1
+ 1903 5
= 1910 1911
imp 1912 44
all 1913
imp 1914 44
imp 53 1915
imp 1907 1916
all 1917
v n9
+ 1919 134
s 1920
+ 1921 1
= 1922 57
imp 1923 44
all 1924
imp 1925 44
+ 1920 17
s 1927
+ 1928 1
= 1929 80
imp 1930 44
all 1931
imp 1932 44
imp 53 1933
imp 1926 1934
all 1935
all 1936
spec 182 423 362
spec 1937 400 1938
spec 1918 8 1939
spec 1902 8 1940
mp 189 1941 362
spec 47 8 362
mp 1892 1942 1943
mp 1240 1888 1944
= 1308 1612
imp 1625 1884
spec 55 1308 362
spec 1947 1612 1948
= 1 147
subst 1950 1612 1623 1749 1746
subst 1625 1623 1612 1951 1703
mp 1946 1949 1952
mp 1874 1945 1953
mp 1848 1869 1954
intro 1955
gen 1956
gen 1957
gen 1958
gen 1959
gen 1960
gen 1961
mp 202 1844 1962
intro 1963
= 1796 80
imp 1965 44
all 1966
imp 1967 44
= 173 1795
imp 1969 44
all 1970
imp 1971 44
s 1584
+ 1973 1
= 1974 1811
imp 1975 44
all 1976
imp 1977 44
= 1974 5
imp 1979 44
all 1980
imp 1981 44
imp 1820 1982
imp 1978 1983
+ 134 72
s 1985
+ 1986 1
= 1987 17
imp 1988 44
all 1989
imp 1990 44
= 1987 5
imp 1992 44
all 1993
imp 1994 44
imp 53 1995
imp 1991 1996
all 1997
spec 70 203 362
spec 1998 1764 1999
spec 1984 25 2000
= 203 1764
= 172 1
imp 2003 1982
spec 55 203 362
spec 2004 1764 2005
= 1 1795
s 73
= 167 2008
spec 11 57 362
spec 2009 5 2010
refl 1764
law 2012
subst 2007 1764 203 2011 2013
mp 2002 2006 2014
mp 1972 2001 2015
= 1781 72
imp 2017 44
all 2018
imp 2019 44
= 1812 226
imp 2021 44
all 2022
imp 2023 44
imp 66 2024
imp 2020 2025
+ 440 1
= 2027 137
imp 2028 44
all 2029
imp 2030 44
+ 440 17
+ 2032 1
= 2033 146
imp 2034 44
all 2035
imp 2036 44
imp 53 2037
imp 2031 2038
all 2039
s 1241
+ 2041 1
= 2042 57
imp 2043 44
all 2044
imp 2045 44
+ 2041 17
+ 2047 1
= 2048 80
imp 2049 44
all 2050
imp 2051 44
imp 53 2052
imp 2046 2053
all 2054
all 2055
spec 89 209 362
spec 2056 17 2057
spec 2040 5 2058
spec 2026 1 2059
mp 171 2060 362
mp 53 2061 362
mp 1968 2016 2062
intro 2063
intro 2064
gen 2065
gen 2066
gen 2067
gen 2068
mp 183 1964 2069
intro 2070
+ 1233 1
= 2072 1236
imp 2073 44
all 2074
imp 2075 44
+ 1243 1
= 2077 1247
imp 2078 44
all 2079
imp 2080 44
+ 1242 1
= 2082 1246
imp 2083 44
all 2084
imp 2085 44
imp 2081 2086
+ 1261 1
= 2088 18
imp 2089 44
all 2090
imp 2091 44
+ 1260 1
= 2093 17
imp 2094 44
all 2095
imp 2096 44
imp 2092 2097
all 2098
spec 98 423 362
spec 2099 400 2100
spec 2087 8 2101
= 145 1236
imp 2103 44
all 2104
imp 2105 44
= 2072 144
imp 2107 44
all 2108
imp 2109 44
+ 1287 1
= 2111 1291
imp 2112 44
all 2113
imp 2114 44
+ 1291 1
= 2116 5
imp 2117 44
all 2118
imp 2119 44
= 2111 5
imp 2121 44
all 2122
imp 2123 44
imp 2120 2124
imp 2115 2125
+ 1309 1
= 2127 17
imp 2128 44
all 2129
imp 2130 44
= 2127 5
imp 2132 44
all 2133
imp 2134 44
imp 53 2135
imp 2131 2136
all 2137
spec 70 1325 362
spec 2138 1323 2139
spec 2126 1308 2140
= 1325 1323
imp 1513 2124
spec 55 1325 362
spec 2143 1323 2144
= 1 144
subst 2146 1323 1336 1505 1502
subst 1513 1336 1323 2147 1570
mp 2142 2145 2148
mp 2110 2141 2149
= 2116 1585
imp 2151 44
all 2152
imp 2153 44
imp 1594 2120
imp 2154 2155
+ 1598 1
= 2157 17
imp 2158 44
all 2159
imp 2160 44
= 2157 5
imp 2162 44
all 2163
imp 2164 44
imp 53 2165
imp 2161 2166
all 2167
spec 70 1323 362
spec 2168 1612 2169
spec 2156 1308 2170
mp 151 2171 362
mp 1583 2172 1751
mp 2106 2150 2173
mp 2076 2102 2174
intro 2175
gen 2176
gen 2177
gen 2178
gen 2179
gen 2180
gen 2181
mp 165 2071 2182
intro 2183
= 2072 147
imp 2185 44
all 2186
imp 2187 44
= 145 1233
imp 2189 44
all 2190
imp 2191 44
= 2116 1287
imp 2193 44
all 2194
imp 2195 44
imp 2124 2120
imp 2196 2197
spec 2168 1325 2169
spec 2198 1612 2199
= 1323 1325
imp 1445 2120
spec 55 1323 362
spec 2202 1325 2203
= 1 1233
subst 2205 1325 1336 1570 1567
subst 1445 1336 1325 2206 1505
mp 2201 2204 2207
mp 2192 2200 2208
= 2111 1875
imp 2210 44
all 2211
imp 2212 44
imp 1884 2124
imp 2213 2214
spec 2138 1308 2139
spec 2215 1612 2216
= 2111 1247
imp 2218 44
all 2219
imp 2220 44
imp 1896 2221
imp 2086 2222
= 2093 1903
imp 2224 44
all 2225
imp 2226 44
+ 1908 1
= 2228 1911
imp 2229 44
all 2230
imp 2231 44
imp 53 2232
imp 2227 2233
all 2234
+ 1920 1
= 2236 57
imp 2237 44
all 2238
imp 2239 44
+ 1927 1
= 2241 80
imp 2242 44
all 2243
imp 2244 44
imp 53 2245
imp 2240 2246
all 2247
all 2248
spec 89 423 362
spec 2249 400 2250
spec 2235 8 2251
spec 2223 8 2252
mp 142 2253 362
mp 1892 2254 1943
mp 2076 2217 2255
mp 1874 2256 1953
mp 2188 2209 2257
intro 2258
gen 2259
gen 2260
gen 2261
gen 2262
gen 2263
gen 2264
mp 158 2184 2265
intro 2266
= 117 17
imp 2268 44
all 2269
imp 2270 44
spec 104 5 362
imp 53 745
imp 214 2273
spec 822 1 823
spec 2274 5 2275
= 17 1
imp 2277 44
imp 2278 745
imp 66 2279
spec 124 5 362
spec 2280 1 2281
mp 53 2282 362
mp 115 2283 362
mp 121 2276 2284
mp 129 2285 362
mp 2271 2272 2286
intro 2287
dne 2288
intro 2289
intro 2290
gen 2291
gen 2292
mp 133 2267 2293
intro 2294
spec 113 1 362
mp 107 2296 362
spec 169 1 362
= 1 57
= 1 78
refl 80
law 2301
subst 2300 80 17 362 2302
refl 17
law 2304
subst 2299 17 80 2303 2305
= 272 73
= 1 17
refl 5
law 2309
subst 2308 5 108 362 2310
+ 57 108
+ 72 6
= 1 2313
= 2313 1
+ 72 538
= 2316 1
+ 72 473
= 2318 536
spec 1646 463 1647
spec 2319 1 2320
subst 2317 529 465 534 2321
= 2313 73
refl 2312
law 2324
subst 2323 108 473 851 2325
subst 2315 1373 465 2322 2326
subst 2314 2312 465 2327 2325
subst 459 465 2312 2328 570
subst 2307 108 5 2311 2329
subst 459 80 17 2306 2330
mp 211 2298 2331
intro 2332
mp 171 362 2333
intro 2334
gen 2335
mp 111 2297 2336
intro 2337
dne 2338
mp 214 362 2339
intro 2340
= 57 1
= 57 58
= 1 5
refl 1
law 2345
subst 2344 1 0 362 2346
= 1 550
add0 17
law 2349
refl 781
law 2351
subst 2348 781 17 2350 2352
subst 2343 0 1 2347 2353
subst 2342 25 5 362 2354
mp 32 362 2355
intro 2356
dne 2357
mp 214 362 2358
intro 2359
mp 107 2341 2360
intro 2361
dne 2362
mp 214 362 2363
intro 2364
gen 2365
mp 52 362 2366
intro 2367
dne 2368
intro 2369
intro 2370
gen 2371
gen 2372
mp 125 2295 2373
intro 2374
= 108 0
imp 2376 44
= 6 108
imp 2378 44
all 2379
imp 2380 44
imp 2377 2381
imp 113 2382
all 2383
= 0 0
imp 2385 44
= 0 108
imp 2387 44
all 2388
imp 2389 44
imp 2386 2390
ind 113
refl 0
law 2393
mp 2385 362 2394
intro 2395
dne 2396
intro 2397
mp 2391 2392 2398
= 108 108
spec 2379 1 362
refl 108
law 2402
mp 2400 2401 2403
intro 2404
intro 2405
intro 2406
gen 2407
mp 2384 2399 2408
mp 114 2375 2409
intro 2410
nz 1
law 2412
+ 5 108
= 2414 779
+ 1 6
= 2416 839
= 6 0
imp 2417 2418
+ 1 116
= 2420 13
= 116 5
imp 2421 2422
all 2423
spec 41 108 362
spec 2424 0 2425
spec 2419 5 2426
+ 17 6
= 2428 1
= 1 781
refl 779
law 2431
subst 2430 779 5 785 2432
subst 873 5 779 2433 362
+ 17 538
= 2435 1
spec 1357 1 1363
subst 2436 475 871 882 2437
= 2428 25
refl 2414
law 2440
subst 2439 108 473 851 2441
subst 2429 474 871 2438 2442
subst 2429 871 7 894 2443
subst 2429 7 779 2434 2444
mp 2415 2427 2445
mp 2376 2413 2446
mp 44 362 2447
intro 2448
gen 2449
mp 102 362 2450
intro 2451
dne 2452
intro 2453
gen 2454
mp 105 2411 2455
intro 2456
spec 75 1 362
+ 58 5
= 2459 18
= 227 58
= 226 57
imp 2461 2462
= 621 8
= 423 5
imp 2464 2465
all 2466
spec 35 58 362
spec 2467 17 2468
spec 2463 5 2469
+ 226 17
= 2471 1
+ 1 1449
+ 78 5
= 1 2474
= 2474 1
+ 1449 1
+ 1706 5
= 2478 1
+ 5 464
spec 27 57 1454
+ 17 226
= 2482 25
refl 1359
law 2484
subst 2483 58 464 518 2485
+ 1706 1
= 2487 1640
spec 1410 57 1411
spec 2488 1 2489
subst 2479 1359 2480 2486 2490
subst 2479 2480 2473 2481 2491
= 2474 13
refl 91
law 2494
subst 2493 80 1449 1738 2495
subst 2476 2477 2473 2492 2496
subst 2475 91 2473 2497 2495
+ 464 5
+ 233 17
= 2500 1
+ 5 78
= 2502 8
refl 1498
law 2504
subst 2503 80 1449 1738 2505
spec 493 5 495
subst 2501 1498 2473 2506 2507
= 2471 37
refl 2459
law 2510
subst 2509 58 464 518 2511
subst 2472 2499 2473 2508 2512
subst 2472 2473 91 2498 2513
subst 2472 91 18 362 2514
mp 2460 2470 2515
mp 59 2458 2516
intro 2517
mp 77 362 2518
intro 2519
gen 2520
mp 94 362 2521
intro 2522
dne 2523
intro 2524
gen 2525
gen 2526
gen 2527
mp 99 2457 2528
intro 2529
+ 1584 1
= 2531 78
imp 2532 44
all 2533
imp 2534 44
+ 1985 1
= 2536 1584
imp 2537 44
all 2538
imp 2539 44
+ 1584 8
= 2541 78
spec 2538 8 362
+ 1985 18
= 2544 464
= 1 137
= 1 143
refl 146
law 2548
subst 2547 146 72 362 2549
refl 72
law 2551
subst 2546 72 146 2550 2552
+ 143 1
= 2544 2554
subst 1209 58 17 362 1211
subst 2299 17 58 2556 2305
= 2544 1
+ 57 137
+ 5 2559
+ 1 2560
+ 146 58
+ 143 226
= 1 2563
= 2563 1
+ 1446 464
+ 1448 233
= 2567 1
+ 1 2559
+ 5 2569
spec 27 2559 1454
+ 137 464
+ 5 2572
+ 134 233
+ 17 2574
= 2575 25
= 2574 1
+ 1 1584
+ 5 1985
= 2579 8
spec 1388 57 1389
refl 2578
law 2582
subst 2580 1584 2559 2581 2583
spec 1471 57 1478
subst 2577 2578 2569 2584 2585
refl 2573
law 2587
subst 2576 2572 2569 2586 2588
spec 1486 464 1487
subst 2568 2573 2570 2589 2590
subst 2568 2570 2561 2571 2591
+ 1446 58
+ 1448 226
= 2594 1484
refl 2593
law 2596
subst 2595 58 464 518 2597
= 2563 1662
refl 2562
law 2600
subst 2599 146 1446 1500 2601
subst 2565 2593 2566 2598 2602
subst 2565 2566 2561 2592 2603
subst 2564 2562 2561 2604 2601
+ 2559 13
+ 72 134
+ 2607 896
= 2608 1
+ 57 1517
+ 72 1519
= 2611 1
+ 57 1446
+ 1 2613
+ 72 1448
+ 5 2615
= 2616 8
spec 1641 137 1648
refl 2614
law 2619
subst 2617 2613 2560 2618 2620
spec 1376 1446 1653
subst 2612 2614 2561 2621 2622
+ 57 1538
+ 72 1540
= 2625 73
refl 2624
law 2627
subst 2626 1538 1517 1551 2628
+ 2607 1
+ 72 1386
= 2630 2631
spec 1685 137 1686
spec 2632 13 2633
subst 2609 2624 2610 2629 2634
subst 2609 2610 2561 2623 2635
+ 2559 8
+ 2607 18
= 2638 2630
refl 2637
law 2640
subst 2639 8 13 879 2641
= 2544 1564
refl 2541
law 2644
subst 2643 1584 2559 2581 2645
subst 2558 2637 2606 2642 2646
subst 2558 2606 2561 2636 2647
subst 2558 2561 2562 2605 2648
subst 2555 58 17 2557 2649
subst 2545 146 72 2553 2650
mp 2542 2543 2651
intro 2652
mp 2540 362 2653
intro 2654
gen 2655
mp 61 362 2656
intro 2657
dne 2658
mp 2535 362 2659
intro 2660
gen 2661
mp 76 362 2662
intro 2663
dne 2664
intro 2665
intro 2666
gen 2667
gen 2668
gen 2669
gen 2670
mp 90 2530 2671
intro 2672
= 1643 57
imp 2674 44
all 2675
imp 2676 44
= 1375 17
spec 2675 8 362
+ 137 18
= 2680 1
= 2680 13
= 1 72
= 1 423
refl 226
law 2685
subst 2684 226 57 362 2686
refl 57
law 2688
subst 2683 57 226 2687 2689
+ 423 5
= 1 2691
= 2691 1
+ 997 5
= 2694 1
+ 5 485
spec 27 72 1454
+ 17 146
= 2698 25
refl 492
law 2700
subst 2699 73 485 1744 2701
= 1131 1722
spec 1410 72 1411
spec 2703 1 2704
subst 2695 492 2696 2702 2705
subst 2695 2696 1630 2697 2706
= 2691 13
refl 227
law 2709
subst 2708 226 233 1668 2710
subst 2693 234 1630 2707 2711
subst 2692 227 1630 2712 2710
= 2680 1643
refl 1375
law 2715
subst 2714 8 13 879 2716
subst 2681 1656 1630 1676 2717
subst 2681 1630 227 2713 2718
subst 2682 226 57 2690 2719
subst 2681 58 17 2557 2720
mp 2678 2679 2721
intro 2722
mp 2677 362 2723
intro 2724
gen 2725
mp 61 362 2726
intro 2727
dne 2728
mp 723 362 2729
intro 2730
gen 2731
mp 61 362 2732
intro 2733
dne 2734
intro 2735
intro 2736
gen 2737
gen 2738
gen 2739
mp 71 2673 2740
intro 2741
= 779 1
spec 51 0 362
= 781 1
subst 2745 5 1 362 785
mp 2743 2744 2746
intro 2747
intro 2748
gen 2749
gen 2750
mp 56 2742 2751
intro 2752
= 839 1
spec 45 0 362
mp 2754 2755 843
intro 2756
gen 2757
mp 48 2753 2758
intro 2759
= 58 25
= 57 17
imp 2761 2762
= 73 8
= 72 5
imp 2764 2765
all 2766
spec 35 17 362
spec 2767 5 2768
spec 2763 1 2769
= 80 1
= 1449 1
spec 14 5 833
subst 2772 13 8 2773 362
subst 2771 37 8 2774 1494
mp 31 2770 2775
intro 2776
gen 2777
gen 2778
gen 2779
mp 42 2760 2780
intro 2781
+ 17 108
= 2783 2414
imp 2784 32
imp 33 2785
all 2786
= 779 839
imp 2788 49
ind 33
subst 2745 839 1 843 362
subst 2277 779 1 2791 2433
intro 2792
mp 2789 2790 2793
= 1824 9
inj 25 8
law 2796
= 203 1
+ 57 6
= 2799 1
addS 5 1
law 2801
subst 2800 2414 9 2802 362
= 1 2799
addS 17 1
law 2805
refl 2783
law 2807
subst 2804 2783 1824 2806 2808
subst 2798 2783 9 2803 2809
mp 2795 2797 2810
mp 31 362 2811
intro 2812
intro 2813
gen 2814
mp 2787 2794 2815
gen 2816
gen 2817
mp 36 2782 2818
intro 2819
+ 57 18
= 2821 1
+ 228 5
= 2823 1
= 1023 1528
spec 1410 17 1411
spec 2825 1 2826
= 2823 13
refl 19
law 2829
subst 2828 18 896 1066 2830
subst 2824 907 26 2827 2831
= 1 2823
= 317 1527
spec 1397 5 1398
spec 2834 1 2835
subst 2833 19 20 2836 2830
subst 2822 19 26 2832 2837
gen 2838
gen 2839
gen 2840
mp 30 2820 2841
intro 2842
+ 18 108
+ 17 2414
= 2844 2845
imp 21 2846
all 2847
+ 8 0
+ 5 839
= 2849 2850
ind 21
+ 18 0
= 2853 1
= 18 25
= 1 779
refl 839
law 2857
subst 2856 839 1 843 2858
refl 8
law 2860
subst 2855 1 839 2859 2861
add0 8
law 2863
subst 2854 8 2850 2862 2864
mp 2851 2852 2865
+ 228 6
= 2867 1
s 19
s 2823
= 2870 1
s 20
s 2821
= 2873 1
+ 17 9
+ 57 288
= 2876 58
= 1 2428
subst 2878 2414 9 2802 2441
refl 2875
law 2880
subst 2877 9 2414 2879 2881
= 1 2876
addS 17 8
law 2884
subst 2883 2875 2872 2885 2881
subst 2874 2875 2845 2882 2886
= 2870 108
refl 2869
law 2889
subst 2888 19 20 362 2890
subst 2871 2872 2845 2887 2891
addS 18 1
law 2893
subst 2868 2869 2845 2892 2894
intro 2895
gen 2896
mp 2848 2866 2897
gen 2898
gen 2899
mp 24 2843 2900
intro 2901
+ 108 5
= 2414 2903
imp 14 2904
all 2905
= 839 2
ind 14
+ 0 5
= 1 2909
spec 3 1 362
refl 2
law 2912
subst 2910 2 1 2911 2913
subst 2743 1 2 2914 843
mp 2907 2908 2915
+ 6 17
= 1 2917
spec 11 1 362
spec 10 5 2919
refl 2903
law 2921
subst 2918 2903 913 2920 2922
subst 931 8 13 362 933
subst 863 913 2903 2923 2924
subst 2429 9 2903 2925 2802
intro 2926
gen 2927
mp 2906 2916 2928
gen 2929
mp 16 2902 2930
intro 2931
+ 6 108
s 2414
= 2933 2934
imp 10 2935
all 2936
+ 108 0
= 2938 840
ind 10
+ 6 0
= 2941 1
subst 2378 1 839 2859 2403
add0 108
law 2944
subst 2942 108 840 2943 2945
mp 2939 2940 2946
+ 116 6
= 2948 1
s 7
s 290
= 2951 1
s 9
s 288
= 2954 108
refl 2953
law 2956
subst 2955 9 2414 2879 2957
= 2951 108
refl 2950
law 2960
subst 2959 7 9 362 2961
subst 2952 2953 2934 2958 2962
addS 6 1
law 2964
subst 2949 2950 2934 2963 2965
intro 2966
gen 2967
mp 2937 2947 2968
gen 2969
mp 12 2932 2970
intro 2971
+ 0 108
= 2973 108
imp 3 2974
all 2975
+ 0 0
= 2977 0
ind 3
add0 0
law 2980
mp 2978 2979 2981
+ 0 6
= 2983 1
s 2
s 2909
= 2986 108
refl 2985
law 2988
subst 2987 2 1 362 2989
addS 0 1
law 2991
subst 2984 2985 108 2990 2992
intro 2993
gen 2994
mp 2976 2982 2995
mp 4 2972 2996"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False) → ((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False) → ((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (n0 + n3)) + n6) = (n1 + n2)) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ ((n0 + n4) + (n3 + n5))) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ ((n0 + n4) + (n3 + n5))) + n6) = ((n1 + n5) + (n2 + n4))) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ (n0 + n3)) + n6) = (n1 + n2)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 + n3) + n4) = (n1 + n2)) → False)) → False) → ((∀ n4 : Nat, ((((n3 + n0) + n4) = (n2 + n1)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((n3 + n0) + n4) = (n2 + n1)) → False)) → False) → ((∀ n4 : Nat, ((((n0 + n3) + n4) = (n1 + n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (n0 + n3)) + n4) = (n1 + n2)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n3 + n0)) + n4) = (n2 + n1)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (n3 + n0)) + n4) = (n2 + n1)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n3)) + n4) = (n1 + n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (n0 + n3)) + n4) = (n1 + n2)) → False)) → False) → ((∀ n4 : Nat, (((((Nat.succ n0) + n3) + n4) = (n1 + n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ n0) + n3) + n4) = (n1 + n2)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n3)) + n4) = (n1 + n2)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ (n0 + n1)) + n2) = ((Nat.succ n0) + n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 + n3) + n4) = (n1 + n2)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (n1 + n2)) + n4) = ((Nat.succ n0) + n3)) → False)) → False) → ((n0 + n3) = (n1 + n2)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (n0 + n3)) + n4) = (n1 + n2)) → False)) → False) → (((∀ n4 : Nat, ((((n1 + n2) + n4) = ((Nat.succ n0) + n3)) → False)) → False) → ((n1 + n2) = ((Nat.succ n0) + n3)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2))) → (∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((((n0 + n4) + (n3 + n5)) + n6) = ((n1 + n5) + (n2 + n4)))) → (∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (n0 + n3)) + n6) = (n1 + n2))) → (∃ n6 : Nat, (((Nat.succ ((n0 + n4) + (n3 + n5))) + n6) = ((n1 + n5) + (n2 + n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ ((n0 + n4) + (n3 + n5))) + n6) = ((n1 + n5) + (n2 + n4)))) → (∃ n6 : Nat, (((Nat.succ (n0 + n3)) + n6) = (n1 + n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((n0 + n3) + n4) = (n1 + n2))) → (∃ n4 : Nat, (((n3 + n0) + n4) = (n2 + n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((n3 + n0) + n4) = (n2 + n1))) → (∃ n4 : Nat, (((n0 + n3) + n4) = (n1 + n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (n0 + n3)) + n4) = (n1 + n2))) → (∃ n4 : Nat, (((Nat.succ (n3 + n0)) + n4) = (n2 + n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (n3 + n0)) + n4) = (n2 + n1))) → (∃ n4 : Nat, (((Nat.succ (n0 + n3)) + n4) = (n1 + n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (n0 + n3)) + n4) = (n1 + n2))) → (∃ n4 : Nat, ((((Nat.succ n0) + n3) + n4) = (n1 + n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((((Nat.succ n0) + n3) + n4) = (n1 + n2))) → (∃ n4 : Nat, (((Nat.succ (n0 + n3)) + n4) = (n1 + n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((Nat.succ (n0 + n1)) + n2) = ((Nat.succ n0) + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((n0 + n3) + n4) = (n1 + n2))) → ((∃ n4 : Nat, (((Nat.succ (n1 + n2)) + n4) = ((Nat.succ n0) + n3))) → ((n0 + n3) = (n1 + n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (n0 + n3)) + n4) = (n1 + n2))) → ((∃ n4 : Nat, (((n1 + n2) + n4) = ((Nat.succ n0) + n3))) → ((n1 + n2) = ((Nat.succ n0) + n3)))))))))))))))))))) :=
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
