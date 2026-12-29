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
z
= 0 1
v n3
v n5
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n7
= 9 10
bot
imp 11 12
all 13
imp 14 12
v n4
s 16
+ 17 8
= 18 10
imp 19 12
all 20
imp 21 12
* 10 8
+ 23 16
= 24 0
imp 25 12
all 26
imp 27 12
imp 28 12
imp 22 29
imp 30 12
imp 15 31
imp 32 12
imp 6 33
imp 34 12
v n2
= 36 16
imp 2 37
s 3
+ 39 8
= 40 10
imp 41 12
all 42
imp 43 12
+ 23 3
= 45 4
imp 46 12
all 47
imp 48 12
imp 49 12
imp 44 50
imp 51 12
imp 15 52
imp 53 12
imp 38 54
imp 55 12
v n1
= 57 1
imp 2 58
s 57
+ 60 8
v n8
= 61 62
imp 63 12
all 64
imp 65 12
* 10 36
+ 67 8
= 68 0
imp 69 12
imp 66 70
imp 71 12
imp 72 12
all 73
imp 74 12
imp 15 75
imp 76 12
imp 59 77
imp 78 12
= 8 1
imp 2 80
* 10 57
+ 82 8
= 83 4
imp 84 12
imp 66 85
imp 86 12
imp 87 12
all 88
imp 89 12
imp 15 90
imp 91 12
imp 81 92
imp 93 12
= 3 36
* 0 8
+ 4 96
* 0 57
+ 16 98
= 97 99
imp 95 100
* 62 57
+ 10 102
* 62 8
+ 0 104
= 103 105
= 4 16
imp 106 107
all 108
all 109
imp 110 12
imp 101 111
imp 112 12
imp 94 113
imp 79 114
imp 56 115
imp 35 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123"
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
imp 216 193
all 217
= 7 17
imp 219 80
all 220
imp 221 80
imp 196 222
all 223
all 224
s 123
+ 226 1
v n5
s 228
= 227 229
imp 230 80
all 231
imp 232 80
* 226 5
+ 234 108
= 235 228
* 226 1
+ 237 17
= 238 228
imp 239 200
imp 236 240
imp 233 241
all 242
all 243
all 244
all 245
all 246
all 247
s 108
+ 249 1
= 250 228
imp 251 80
all 252
imp 253 80
* 123 108
+ 255 17
= 256 228
imp 257 80
imp 254 258
imp 259 80
= 7 228
imp 261 80
all 262
imp 263 80
* 123 5
+ 265 1
= 266 228
imp 267 80
imp 264 268
imp 269 80
= 108 5
= 17 1
imp 272 80
imp 271 273
imp 274 80
imp 270 275
imp 260 276
all 277
all 278
all 279
all 280
all 281
all 282
= 212 108
imp 284 80
all 285
imp 286 80
= 17 0
= 5 0
imp 288 289
= 7 123
imp 291 80
all 292
imp 293 80
* 108 17
+ 295 1
= 296 123
imp 297 80
imp 294 298
imp 299 80
imp 300 80
all 301
imp 302 80
imp 287 303
imp 304 80
imp 290 305
imp 306 80
= 1 108
imp 288 308
= 7 108
imp 310 80
all 311
imp 312 80
* 108 1
+ 314 5
= 315 123
imp 316 80
all 317
imp 318 80
imp 319 80
imp 313 320
imp 321 80
imp 287 322
imp 323 80
imp 309 324
imp 325 80
+ 66 1
= 327 108
imp 328 80
imp 313 329
imp 330 80
imp 326 331
imp 307 332
imp 287 333
all 334
all 335
all 336
all 337
imp 326 328
imp 307 339
all 340
all 341
all 342
all 343
= 25 66
imp 345 80
all 346
imp 347 80
imp 216 348
all 349
all 350
= 67 5
imp 352 80
all 353
imp 354 80
imp 188 104
imp 355 356
all 357
all 358
= 8 0
imp 360 80
all 361
imp 362 80
imp 363 187
all 364
= 314 17
imp 366 80
all 367
imp 368 80
= 314 18
imp 370 80
all 371
imp 372 80
= 314 5
imp 374 80
all 375
imp 376 80
imp 373 377
imp 369 378
all 379
all 380
all 381
imp 373 369
imp 377 383
all 384
all 385
all 386
+ 17 144
+ 0 314
= 388 389
imp 390 80
all 391
imp 392 80
imp 393 80
all 394
imp 395 80
imp 396 355
all 397
all 398
+ 17 123
* 228 5
+ 400 401
+ 17 108
* 228 1
+ 403 404
= 402 405
imp 406 80
all 407
imp 408 80
imp 409 80
all 410
imp 411 80
+ 123 401
+ 108 404
= 413 414
imp 415 80
all 416
imp 417 80
imp 418 80
all 419
imp 420 80
imp 412 421
all 422
all 423
all 424
all 425
+ 108 265
* 123 1
+ 17 428
= 427 429
imp 430 80
all 431
imp 432 80
imp 433 80
all 434
imp 435 80
+ 17 265
+ 108 428
= 437 438
imp 439 80
all 440
imp 441 80
imp 442 80
all 443
imp 444 80
imp 436 445
all 446
all 447
all 448
imp 421 412
all 450
all 451
all 452
all 453
imp 355 396
all 455
all 456
+ 108 17
+ 458 428
= 427 459
imp 460 80
all 461
imp 462 80
imp 463 80
all 464
imp 465 80
imp 466 377
imp 377 466
imp 468 80
imp 467 469
imp 470 80
all 471
all 472
all 473
+ 403 1
= 475 5
imp 476 80
all 477
imp 478 80
imp 182 479
imp 436 480
all 481
all 482
all 483
+ 5 108
= 165 485
imp 486 80
all 487
imp 488 80
imp 489 104
imp 436 490
all 491
all 492
all 493
= 165 108
imp 495 80
all 496
imp 497 80
imp 313 100
imp 498 499
imp 436 500
all 501
all 502
all 503
+ 108 401
+ 17 404
= 505 506
imp 507 80
all 508
imp 509 80
imp 510 80
all 511
imp 512 80
= 413 506
imp 514 80
all 515
imp 516 80
imp 517 80
all 518
imp 519 80
imp 513 520
imp 421 521
all 522
all 523
all 524
all 525
= 212 6
imp 527 80
all 528
imp 529 80
all 530
= 7 249
imp 532 80
all 533
imp 534 80
* 249 1
+ 536 5
= 537 17
imp 538 80
all 539
imp 540 80
imp 541 80
imp 535 542
imp 543 80
imp 544 80
all 545
imp 546 80
all 547
all 548
imp 331 80
all 550
imp 551 80
imp 552 80
all 553
imp 554 80
imp 216 555
all 556
all 557
imp 331 307
all 559
all 560
all 561
all 562
imp 289 187
= 212 17
imp 565 80
all 566
imp 567 80
imp 568 552
imp 569 80
imp 564 570
imp 571 80
imp 572 80
all 573
imp 574 80
all 575
all 576
= 1 17
imp 289 578
+ 67 5
= 580 108
imp 581 80
all 582
imp 583 80
imp 584 80
imp 222 585
imp 586 80
imp 568 587
imp 588 80
imp 579 589
imp 590 80
+ 123 314
= 388 592
imp 593 80
all 594
imp 595 80
imp 596 80
all 597
imp 598 80
imp 591 599
all 600
all 601
all 602
+ 17 314
= 388 604
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
all 611
all 612
* 0 5
+ 108 614
+ 17 48
= 615 616
imp 617 80
all 618
imp 619 80
imp 620 80
all 621
imp 622 80
imp 623 100
imp 100 623
imp 625 80
imp 624 626
imp 627 80
all 628
all 629
= 123 0
= 5 108
imp 631 632
= 212 228
imp 634 80
all 635
imp 636 80
= 165 228
imp 638 80
all 639
imp 640 80
+ 404 17
= 642 123
imp 643 80
all 644
imp 645 80
imp 646 80
imp 641 647
imp 648 80
imp 637 649
imp 650 80
imp 633 651
imp 652 80
imp 631 578
+ 404 5
= 655 108
imp 656 80
all 657
imp 658 80
imp 659 80
imp 264 660
imp 661 80
imp 637 662
imp 663 80
imp 654 664
imp 665 80
v n6
* 667 5
+ 228 668
* 667 1
+ 123 670
= 669 671
imp 672 80
all 673
imp 674 80
imp 675 80
all 676
imp 677 80
imp 678 100
imp 100 678
imp 680 80
imp 679 681
imp 682 80
imp 666 683
imp 653 684
all 685
all 686
all 687
all 688
all 689
v n7
v n8
* 692 5
+ 691 693
* 692 1
+ 667 695
= 694 696
= 228 123
imp 697 698
all 699
all 700
= 108 17
+ 228 670
+ 123 668
= 703 704
imp 702 705
hyp
* 691 5
+ 667 708
= 709 1
+ 668 108
+ 711 670
* 691 17
+ 713 123
+ 714 708
= 715 1
+ 670 108
+ 717 668
+ 708 123
+ 719 713
= 720 1
+ 670 17
+ 722 668
+ 708 108
+ 724 713
+ 1 713
= 725 726
= 667 0
= 17 123
imp 728 729
= 212 691
imp 731 80
all 732
imp 733 80
= 250 691
imp 735 80
all 736
imp 737 80
* 691 1
+ 739 108
= 740 228
imp 741 80
all 742
imp 743 80
imp 744 80
imp 738 745
imp 746 80
imp 734 747
imp 748 80
imp 730 749
imp 750 80
imp 728 187
= 7 692
imp 753 80
all 754
imp 755 80
+ 708 1
= 757 228
imp 758 80
imp 756 759
imp 760 80
imp 761 80
all 762
imp 763 80
imp 734 764
imp 765 80
imp 752 766
imp 767 80
= 691 0
imp 769 289
= 212 692
imp 771 80
all 772
imp 773 80
v n9
= 7 775
imp 776 80
all 777
imp 778 80
* 692 17
+ 780 1
= 781 667
imp 782 80
imp 779 783
imp 784 80
imp 785 80
all 786
imp 787 80
imp 774 788
imp 789 80
imp 770 790
imp 791 80
= 1 228
imp 769 793
+ 695 5
= 795 667
imp 796 80
all 797
imp 798 80
imp 799 80
imp 756 800
imp 801 80
imp 774 802
imp 803 80
imp 794 804
imp 805 80
imp 806 758
imp 792 807
= 692 0
imp 809 289
= 212 775
imp 811 80
all 812
imp 813 80
v n10
= 7 815
imp 816 80
all 817
imp 818 80
* 775 17
+ 820 1
= 821 691
imp 822 80
imp 819 823
imp 824 80
imp 825 80
all 826
imp 827 80
imp 814 828
imp 829 80
imp 810 830
imp 831 80
= 1 667
imp 809 833
* 775 1
+ 835 5
= 836 691
imp 837 80
all 838
imp 839 80
imp 840 80
imp 779 841
imp 842 80
imp 814 843
imp 844 80
imp 834 845
imp 846 80
+ 693 1
= 848 667
imp 847 849
imp 832 850
all 851
= 296 692
imp 853 80
imp 294 854
imp 855 80
imp 856 80
all 857
imp 858 80
imp 287 859
imp 860 80
imp 290 861
imp 862 80
= 1 691
imp 288 864
= 315 692
imp 866 80
all 867
imp 868 80
imp 869 80
imp 313 870
imp 871 80
imp 287 872
imp 873 80
imp 865 874
imp 875 80
= 327 691
imp 876 877
imp 863 878
all 879
all 880
spec 343 123 707
spec 881 667 882
spec 852 1 883
spec 808 17 884
mp 768 885 707
mp 751 886 707
refl 723
law 888
subst 727 722 123 887 889
+ 757 713
= 720 891
refl 718
law 893
subst 892 108 17 707 894
subst 721 723 704 890 895
* 1 667
* 5 667
+ 898 108
+ 897 899
= 1 720
+ 897 108
+ 902 898
* 5 691
+ 904 123
* 17 691
+ 905 906
= 907 1
+ 108 898
+ 897 909
+ 123 906
+ 904 911
+ 904 1
= 912 913
+ 1 123
= 124 915
spec 15 108 707
spec 916 898 917
refl 910
law 919
subst 914 909 899 918 920
+ 905 1
+ 904 124
= 922 923
* 17 692
+ 925 5
+ 926 1
+ 925 8
= 927 928
all 929
spec 23 897 707
spec 930 108 931
spec 924 898 932
subst 908 910 900 921 933
+ 902 668
+ 905 713
= 936 922
* 1 691
= 739 938
spec 63 667 707
spec 939 5 940
refl 935
law 942
subst 937 668 898 941 943
= 720 726
= 719 915
spec 939 1 940
refl 717
law 948
subst 946 670 897 947 949
subst 945 717 902 950 894
subst 721 935 903 944 951
subst 721 903 900 934 952
subst 901 718 900 953 894
+ 899 897
+ 906 123
+ 956 904
= 957 1
+ 898 902
+ 906 913
+ 906 1
+ 904 961
= 960 962
* 108 692
+ 964 8
+ 964 1
+ 5 966
= 965 967
all 968
spec 34 898 707
spec 969 897 970
spec 963 108 971
+ 108 897
+ 898 973
+ 123 904
+ 906 975
= 976 961
spec 916 897 917
refl 974
law 979
subst 977 973 902 978 980
+ 956 1
+ 906 124
= 982 983
+ 964 5
+ 985 1
= 986 965
all 987
spec 23 898 707
spec 988 108 989
spec 984 897 990
subst 958 974 959 981 991
subst 958 959 900 972 992
+ 899 670
+ 956 708
= 995 982
refl 994
law 997
subst 996 670 897 947 998
+ 1 708
= 715 1000
= 714 915
refl 711
law 1003
subst 1002 668 898 941 1004
refl 712
law 1006
subst 1001 711 899 1005 1007
subst 716 994 955 999 1008
subst 716 955 900 993 1009
subst 716 900 718 954 1010
subst 716 718 704 896 1011
= 709 1000
= 1 714
= 108 228
imp 728 1015
= 227 691
imp 1017 80
all 1018
imp 1019 80
+ 739 123
= 1021 667
imp 1022 80
all 1023
imp 1024 80
imp 1025 80
imp 1020 1026
imp 1027 80
imp 734 1028
imp 1029 80
imp 1016 1030
imp 1031 80
imp 728 289
+ 713 1
= 1034 667
imp 1035 80
imp 756 1036
imp 1037 80
imp 1038 80
all 1039
imp 1040 80
imp 734 1041
imp 1042 80
imp 1033 1043
imp 1044 80
imp 769 288
* 692 108
+ 1047 1
= 1048 691
imp 1049 80
imp 779 1050
imp 1051 80
imp 1052 80
all 1053
imp 1054 80
imp 774 1055
imp 1056 80
imp 1046 1057
imp 1058 80
imp 769 833
= 795 691
imp 1061 80
all 1062
imp 1063 80
imp 1064 80
imp 756 1065
imp 1066 80
imp 774 1067
imp 1068 80
imp 1060 1069
imp 1070 80
imp 1071 1035
imp 1059 1072
= 821 692
imp 1074 80
imp 819 1075
imp 1076 80
imp 1077 80
all 1078
imp 1079 80
imp 814 1080
imp 1081 80
imp 810 1082
imp 1083 80
imp 809 864
= 836 692
imp 1086 80
all 1087
imp 1088 80
imp 1089 80
imp 779 1090
imp 1091 80
imp 814 1092
imp 1093 80
imp 1085 1094
imp 1095 80
= 848 691
imp 1096 1097
imp 1084 1098
all 1099
= 296 775
imp 1101 80
imp 294 1102
imp 1103 80
imp 1104 80
all 1105
imp 1106 80
imp 287 1107
imp 1108 80
imp 290 1109
imp 1110 80
= 1 692
imp 288 1112
= 315 775
imp 1114 80
all 1115
imp 1116 80
imp 1117 80
imp 313 1118
imp 1119 80
imp 287 1120
imp 1121 80
imp 1113 1122
imp 1123 80
= 327 692
imp 1124 1125
imp 1111 1126
all 1127
all 1128
spec 343 228 707
spec 1129 667 1130
spec 1100 5 1131
spec 1073 108 1132
mp 1045 1133 707
mp 1032 1134 707
subst 1014 711 228 1135 1004
refl 703
law 1137
subst 1013 228 711 1136 1138
subst 710 712 704 1012 1139
intro 1140
mp 706 707 1141
* 815 5
+ 775 1143
* 815 1
+ 692 1145
= 1144 1146
imp 1147 80
all 1148
imp 1149 80
imp 1150 80
all 1151
imp 1152 80
imp 1153 698
imp 698 1153
imp 1155 80
imp 1154 1156
= 123 667
imp 809 1158
+ 229 1
= 1160 775
imp 1161 80
all 1162
imp 1163 80
+ 835 228
= 1165 691
imp 1166 80
all 1167
imp 1168 80
imp 1169 80
imp 1164 1170
imp 1171 80
imp 814 1172
imp 1173 80
imp 1159 1174
imp 1175 80
= 228 691
imp 809 1177
s 667
+ 1179 1
= 1180 775
imp 1181 80
all 1182
imp 1183 80
+ 835 667
= 1185 692
imp 1186 80
all 1187
imp 1188 80
imp 1189 80
imp 1184 1190
imp 1191 80
imp 814 1192
imp 1193 80
imp 1178 1194
imp 1195 80
= 775 0
= 667 692
imp 1197 1198
= 212 815
imp 1200 80
all 1201
imp 1202 80
s 691
+ 1204 1
= 1205 815
imp 1206 80
all 1207
imp 1208 80
+ 1145 691
= 1210 775
imp 1211 80
all 1212
imp 1213 80
imp 1214 80
imp 1209 1215
imp 1216 80
imp 1203 1217
imp 1218 80
imp 1199 1219
imp 1220 80
imp 1197 864
+ 1145 5
= 1223 692
imp 1224 80
all 1225
imp 1226 80
imp 1227 80
imp 819 1228
imp 1229 80
imp 1203 1230
imp 1231 80
imp 1222 1232
imp 1233 80
v n11
* 1235 5
+ 815 1236
* 1235 1
+ 775 1238
= 1237 1239
imp 1240 80
all 1241
imp 1242 80
imp 1243 80
all 1244
imp 1245 80
= 667 1
imp 1246 1247
imp 1247 1246
imp 1249 80
imp 1248 1250
imp 1251 80
imp 1234 1252
imp 1221 1253
= 815 0
= 5 775
imp 1255 1256
= 212 1235
imp 1258 80
all 1259
imp 1260 80
= 165 1235
imp 1262 80
all 1263
imp 1264 80
+ 1238 17
= 1266 815
imp 1267 80
all 1268
imp 1269 80
imp 1270 80
imp 1265 1271
imp 1272 80
imp 1261 1273
imp 1274 80
imp 1257 1275
imp 1276 80
imp 1255 1112
= 7 1235
imp 1279 80
all 1280
imp 1281 80
+ 1238 5
= 1283 775
imp 1284 80
all 1285
imp 1286 80
imp 1287 80
imp 1282 1288
imp 1289 80
imp 1261 1290
imp 1291 80
imp 1278 1292
imp 1293 80
v n12
* 1295 5
+ 1235 1296
* 1295 1
+ 815 1298
= 1297 1299
imp 1300 80
all 1301
imp 1302 80
imp 1303 80
all 1304
imp 1305 80
imp 1306 100
imp 100 1306
imp 1308 80
imp 1307 1309
imp 1310 80
imp 1294 1311
imp 1277 1312
all 1313
= 1235 0
= 5 815
imp 1315 1316
= 212 1295
imp 1318 80
all 1319
imp 1320 80
= 165 1295
imp 1322 80
all 1323
imp 1324 80
+ 1298 17
= 1326 1235
imp 1327 80
all 1328
imp 1329 80
imp 1330 80
imp 1325 1331
imp 1332 80
imp 1321 1333
imp 1334 80
imp 1317 1335
imp 1336 80
imp 1315 578
= 7 1295
imp 1339 80
all 1340
imp 1341 80
+ 1298 5
= 1343 108
imp 1344 80
all 1345
imp 1346 80
imp 1347 80
imp 1342 1348
imp 1349 80
imp 1321 1350
imp 1351 80
imp 1338 1352
imp 1353 80
v n13
* 1355 5
+ 1295 1356
* 1355 1
+ 123 1358
= 1357 1359
imp 1360 80
all 1361
imp 1362 80
imp 1363 80
all 1364
imp 1365 80
imp 1366 100
imp 100 1366
imp 1368 80
imp 1367 1369
imp 1370 80
imp 1354 1371
imp 1337 1372
all 1373
all 1374
= 1295 0
imp 1376 632
= 212 1355
imp 1378 80
all 1379
imp 1380 80
= 165 1355
imp 1382 80
all 1383
imp 1384 80
+ 1358 17
= 1386 123
imp 1387 80
all 1388
imp 1389 80
imp 1390 80
imp 1385 1391
imp 1392 80
imp 1381 1393
imp 1394 80
imp 1377 1395
imp 1396 80
imp 1376 578
= 7 1355
imp 1399 80
all 1400
imp 1401 80
+ 1358 5
= 1403 108
imp 1404 80
all 1405
imp 1406 80
imp 1407 80
imp 1402 1408
imp 1409 80
imp 1381 1410
imp 1411 80
imp 1398 1412
imp 1413 80
v n14
* 1415 5
+ 228 1416
* 1415 1
+ 123 1418
= 1417 1419
imp 1420 80
all 1421
imp 1422 80
imp 1423 80
all 1424
imp 1425 80
imp 1426 100
imp 100 1426
imp 1428 80
imp 1427 1429
imp 1430 80
imp 1414 1431
imp 1397 1432
all 1433
all 1434
all 1435
spec 689 692 707
spec 1436 691 1437
spec 1375 667 1438
spec 1314 228 1439
spec 1254 123 1440
mp 1196 1441 707
mp 1176 1442 707
mp 1154 707 707
intro 1444
intro 1445
mp 1157 1443 1446
intro 1447
dne 1448
+ 692 820
+ 691 835
= 1450 1451
imp 1452 80
all 1453
imp 1454 80
spec 1151 5 707
spec 1453 1 707
mp 697 1457 707
intro 1458
mp 1455 1456 1459
intro 1460
mp 1153 1449 1461
intro 1462
gen 1463
gen 1464
mp 701 1142 1465
intro 1466
intro 1467
intro 1468
intro 1469
intro 1470
gen 1471
gen 1472
gen 1473
gen 1474
gen 1475
gen 1476
gen 1477
intro 1478
imp 631 80
+ 108 668
+ 17 670
= 1481 1482
imp 1483 80
all 1484
imp 1485 80
imp 1486 80
all 1487
imp 1488 80
+ 123 708
+ 17 739
= 1490 1491
imp 1492 80
all 1493
imp 1494 80
imp 1495 80
all 1496
imp 1497 80
= 250 667
imp 1499 80
all 1500
imp 1501 80
= 7 667
imp 1503 80
all 1504
imp 1505 80
imp 1506 272
imp 1502 1507
imp 1498 1508
+ 108 693
+ 17 695
= 1510 1511
imp 1512 80
all 1513
imp 1514 80
imp 1515 80
all 1516
imp 1517 80
= 165 691
imp 1519 80
all 1520
imp 1521 80
= 7 691
imp 1523 80
all 1524
imp 1525 80
imp 1526 100
imp 1522 1527
imp 1518 1528
all 1529
spec 503 123 707
spec 1530 5 1531
spec 1509 1 1532
= 669 1482
imp 1534 80
all 1535
imp 1536 80
imp 1537 80
all 1538
imp 1539 80
= 1481 703
imp 1541 80
all 1542
imp 1543 80
imp 1544 80
all 1545
imp 1546 80
+ 667 739
= 1490 1548
imp 1549 80
all 1550
imp 1551 80
imp 1552 80
all 1553
imp 1554 80
= 709 1491
imp 1556 80
all 1557
imp 1558 80
imp 1559 80
all 1560
imp 1561 80
imp 1562 1498
imp 1555 1563
+ 228 693
+ 108 695
= 1565 1566
imp 1567 80
all 1568
imp 1569 80
imp 1570 80
all 1571
imp 1572 80
= 1565 1511
imp 1574 80
all 1575
imp 1576 80
imp 1577 80
all 1578
imp 1579 80
imp 1518 1580
imp 1573 1581
all 1582
* 775 5
+ 123 1584
+ 108 835
= 1585 1586
imp 1587 80
all 1588
imp 1589 80
imp 1590 80
all 1591
imp 1592 80
+ 108 1584
+ 17 835
= 1594 1595
imp 1596 80
all 1597
imp 1598 80
imp 1599 80
all 1600
imp 1601 80
= 1585 1595
imp 1603 80
all 1604
imp 1605 80
imp 1606 80
all 1607
imp 1608 80
imp 1602 1609
imp 1593 1610
all 1611
all 1612
spec 525 123 707
spec 1613 5 1614
spec 1583 108 1615
spec 1564 1 1616
= 228 0
= 1 123
imp 1618 1619
= 212 667
imp 1621 80
all 1622
imp 1623 80
+ 670 5
= 1625 228
imp 1626 80
all 1627
imp 1628 80
imp 1629 80
imp 1506 1630
imp 1631 80
imp 1624 1632
imp 1633 80
imp 1620 1634
imp 1635 80
+ 17 708
= 1637 1548
imp 1638 80
all 1639
imp 1640 80
imp 1641 80
all 1642
imp 1643 80
imp 1636 1644
imp 289 793
= 580 667
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
imp 222 1651
imp 1652 80
imp 568 1653
imp 1654 80
imp 1646 1655
imp 1656 80
+ 691 314
= 388 1658
imp 1659 80
all 1660
imp 1661 80
imp 1662 80
all 1663
imp 1664 80
imp 1657 1665
all 1666
spec 602 108 707
spec 1667 123 1668
spec 1645 5 1669
mp 653 1670 707
mp 1547 1617 1671
= 704 1482
imp 1673 80
all 1674
imp 1675 80
imp 1676 80
all 1677
imp 1678 80
+ 228 739
= 709 1680
imp 1681 80
all 1682
imp 1683 80
imp 1684 80
all 1685
imp 1686 80
+ 228 708
= 1688 1491
imp 1689 80
all 1690
imp 1691 80
imp 1692 80
all 1693
imp 1694 80
imp 1695 1562
imp 1687 1696
= 694 1566
imp 1698 80
all 1699
imp 1700 80
imp 1701 80
all 1702
imp 1703 80
= 694 1511
imp 1705 80
all 1706
imp 1707 80
imp 1708 80
all 1709
imp 1710 80
imp 1518 1711
imp 1704 1712
all 1713
spec 1613 108 1614
spec 1714 17 1715
spec 1697 1 1716
mp 678 1717 707
+ 17 668
= 1719 671
imp 1720 80
all 1721
imp 1722 80
imp 1723 80
all 1724
imp 1725 80
+ 108 708
= 1727 1491
imp 1728 80
all 1729
imp 1730 80
imp 1731 80
all 1732
imp 1733 80
+ 108 739
= 1637 1735
imp 1736 80
all 1737
imp 1738 80
imp 1739 80
all 1740
imp 1741 80
imp 1734 1742
+ 17 693
= 1744 1566
imp 1745 80
all 1746
imp 1747 80
imp 1748 80
all 1749
imp 1750 80
imp 1518 1751
all 1752
spec 448 123 707
spec 1753 1 1754
spec 1743 17 1755
imp 1618 308
= 1625 123
imp 1758 80
all 1759
imp 1760 80
imp 1761 80
imp 1506 1762
imp 1763 80
imp 1624 1764
imp 1765 80
imp 1757 1766
imp 1767 80
= 1637 1680
imp 1769 80
all 1770
imp 1771 80
imp 1772 80
all 1773
imp 1774 80
imp 1768 1775
imp 289 1619
= 580 228
imp 1778 80
all 1779
imp 1780 80
imp 1781 80
imp 222 1782
imp 1783 80
imp 568 1784
imp 1785 80
imp 1777 1786
imp 1787 80
+ 667 314
= 388 1789
imp 1790 80
all 1791
imp 1792 80
imp 1793 80
all 1794
imp 1795 80
imp 1788 1796
all 1797
spec 602 17 707
spec 1798 123 1799
spec 1776 1 1800
mp 666 1801 707
mp 1726 1756 1802
mp 1679 1718 1803
mp 1540 1672 1804
mp 1489 1533 1805
mp 650 707 707
intro 1807
intro 1808
mp 652 707 1809
intro 1810
dne 1811
= 0 123
imp 1813 80
= 2 228
imp 1815 80
all 1816
imp 1817 80
= 0 1
imp 1819 80
imp 1820 216
imp 93 1821
spec 206 0 707
spec 1822 123 1823
spec 93 123 707
mp 1818 1824 1825
refl 0
law 1827
subst 187 0 123 707 1828
mp 631 707 1829
intro 1830
mp 1814 1826 1831
mp 637 1812 1832
mp 641 707 707
intro 1834
intro 1835
mp 648 1833 1836
intro 1837
dne 1838
mp 641 1806 1839
mp 663 707 707
intro 1841
intro 1842
mp 665 707 1843
intro 1844
dne 1845
mp 637 1846 1832
mp 264 707 707
intro 1848
intro 1849
mp 661 1847 1850
intro 1851
dne 1852
mp 264 1840 1853
mp 100 707 1854
intro 1855
= 123 1
= 1 5
mp 654 707 707
intro 1859
intro 1860
mp 665 707 1861
intro 1862
dne 1863
mp 631 1864 707
refl 1
law 1866
subst 1858 1 17 1865 1867
+ 228 614
+ 123 48
= 1869 1870
imp 1871 80
all 1872
imp 1873 80
imp 1874 80
all 1875
imp 1876 80
imp 1877 702
imp 702 1877
imp 1879 80
imp 1878 1880
+ 667 614
= 1882 616
imp 1883 80
all 1884
imp 1885 80
imp 1886 80
all 1887
imp 1888 80
imp 1889 1857
imp 1857 1889
imp 1891 80
imp 1890 1892
imp 1893 80
spec 629 108 707
spec 1894 17 1895
mp 1878 707 707
intro 1897
intro 1898
mp 1881 1896 1899
intro 1900
dne 1901
+ 667 66
+ 228 67
= 1903 1904
imp 1905 80
all 1906
imp 1907 80
imp 1908 80
all 1909
imp 1910 80
subst 1911 123 0 707 707
mp 1877 1902 1912
subst 1857 17 1 1868 1913
mp 633 707 707
intro 1915
intro 1916
mp 652 707 1917
intro 1918
dne 1919
mp 631 1920 707
subst 272 108 1 1914 1921
mp 100 707 1922
intro 1923
mp 1480 1856 1924
intro 1925
dne 1926
intro 1927
mp 679 707 1928
= 1481 671
imp 1930 80
all 1931
imp 1932 80
imp 1933 80
all 1934
imp 1935 80
+ 108 670
= 669 1937
imp 1938 80
all 1939
imp 1940 80
imp 1941 80
all 1942
imp 1943 80
+ 123 739
= 709 1945
imp 1946 80
all 1947
imp 1948 80
imp 1949 80
all 1950
imp 1951 80
imp 1498 1562
imp 1952 1953
spec 1714 5 1715
spec 1954 17 1955
= 1637 1945
imp 1957 80
all 1958
imp 1959 80
imp 1960 80
all 1961
imp 1962 80
imp 1498 1963
spec 1753 5 1754
spec 1964 108 1965
mp 1547 1966 1671
mp 1944 1956 1967
refl 5
law 1969
subst 578 5 1 707 1970
subst 1775 1 5 1971 1802
mp 1936 1968 1972
intro 1973
mp 680 1929 1974
intro 1975
intro 1976
intro 1977
gen 1978
gen 1979
gen 1980
gen 1981
gen 1982
mp 690 1479 1983
intro 1984
* 0 17
+ 123 1986
= 1987 1
= 615 1
+ 17 0
add0 17
law 1991
= 615 109
spec 49 1 707
refl 616
law 1995
subst 1993 48 0 1994 1996
subst 1989 1990 17 1992 1997
subst 1988 616 17 1998 707
= 1 1987
+ 108 0
add0 108
law 2002
= 1987 124
spec 49 5 707
refl 615
law 2006
subst 2004 614 0 2005 2007
subst 1988 2001 108 2003 2008
subst 2000 615 108 2009 2007
subst 1857 615 17 1999 2010
mp 702 707 2011
intro 2012
gen 2013
mp 619 707 2014
intro 2015
dne 2016
mp 37 707 2017
intro 2018
gen 2019
mp 622 707 2020
intro 2021
dne 2022
intro 2023
mp 624 707 2024
+ 123 614
= 2026 616
imp 2027 80
all 2028
imp 2029 80
imp 2030 80
all 2031
imp 2032 80
+ 17 614
= 2034 616
imp 2035 80
all 2036
imp 2037 80
imp 2038 80
all 2039
imp 2040 80
spec 612 0 707
spec 2041 5 2042
subst 2033 5 1 707 2043
intro 2044
mp 625 2025 2045
intro 2046
gen 2047
gen 2048
mp 630 1985 2049
intro 2050
* 17 0
+ 5 2052
+ 5 67
= 2053 2054
imp 2055 80
all 2056
imp 2057 80
spec 609 0 707
* 5 0
+ 1 2060
= 2061 2061
spec 2056 0 707
refl 2061
law 2064
mp 2062 2063 2065
intro 2066
mp 2058 2059 2067
intro 2068
gen 2069
gen 2070
mp 613 2051 2071
intro 2072
imp 288 187
+ 144 1
= 2075 123
imp 2076 80
imp 294 2077
imp 2078 80
imp 2079 80
all 2080
imp 2081 80
imp 287 2082
imp 2083 80
imp 2074 2084
imp 2085 80
imp 2086 80
all 2087
= 327 228
imp 2089 80
imp 313 2090
imp 2091 80
imp 2092 80
all 2093
imp 2094 80
imp 568 2095
imp 2096 80
imp 564 2097
imp 2098 80
imp 2099 80
all 2100
imp 2101 80
spec 576 17 707
spec 2102 5 2103
+ 228 428
= 427 2105
imp 2106 80
all 2107
imp 2108 80
imp 2109 80
all 2110
imp 2111 80
spec 2110 1 707
+ 108 2052
= 2054 2114
spec 594 0 707
= 388 1
+ 144 17
= 2118 1
* 108 0
+ 123 2120
= 1 2121
= 2121 1
= 2121 124
mul0 17
law 2125
refl 2114
law 2127
subst 2124 2052 0 2126 2128
subst 2123 2001 108 2003 2129
subst 2122 2114 108 2130 2128
imp 288 632
+ 314 17
= 2133 123
imp 2134 80
all 2135
imp 2136 80
imp 2137 80
imp 498 2138
imp 2139 80
imp 287 2140
imp 2141 80
imp 2132 2142
imp 2143 80
= 108 0
imp 2145 289
= 212 123
imp 2147 80
all 2148
imp 2149 80
= 143 228
imp 2151 80
imp 264 2152
imp 2153 80
imp 2154 80
all 2155
imp 2156 80
imp 2150 2157
imp 2158 80
imp 2146 2159
imp 2160 80
imp 2145 1619
+ 428 5
= 2163 228
imp 2164 80
all 2165
imp 2166 80
imp 2167 80
imp 294 2168
imp 2169 80
imp 2150 2170
imp 2171 80
imp 2162 2172
imp 2173 80
imp 2174 2076
imp 2161 2175
imp 631 289
* 228 17
+ 2178 1
= 2179 667
imp 2180 80
imp 1506 2181
imp 2182 80
imp 2183 80
all 2184
imp 2185 80
imp 637 2186
imp 2187 80
imp 2177 2188
imp 2189 80
imp 631 793
= 655 667
imp 2192 80
all 2193
imp 2194 80
imp 2195 80
imp 264 2196
imp 2197 80
imp 637 2198
imp 2199 80
imp 2191 2200
imp 2201 80
imp 2202 267
imp 2190 2203
all 2204
= 296 691
imp 2206 80
imp 294 2207
imp 2208 80
imp 2209 80
all 2210
imp 2211 80
imp 287 2212
imp 2213 80
imp 290 2214
imp 2215 80
imp 288 833
= 315 691
imp 2218 80
all 2219
imp 2220 80
imp 2221 80
imp 313 2222
imp 2223 80
imp 287 2224
imp 2225 80
imp 2217 2226
imp 2227 80
= 327 667
imp 2228 2229
imp 2216 2230
all 2231
all 2232
spec 343 108 707
spec 2233 17 2234
spec 2205 1 2235
spec 2176 5 2236
mp 2086 2237 707
mp 2144 2238 707
subst 2119 108 2114 2131 2239
* 1 17
+ 2241 5
= 1 2118
= 2118 42
* 1 108
= 314 2245
spec 63 17 707
spec 2246 1 2247
refl 580
law 2249
subst 2244 67 2241 2248 2250
subst 2243 580 2242 2251 2250
+ 5 2241
= 25 42
spec 15 5 707
spec 2254 2241 2255
= 388 25
refl 2054
law 2258
subst 2257 67 2241 2248 2259
subst 2117 2253 2242 2256 2260
subst 2117 2242 580 2252 2261
subst 2117 580 2114 2240 2262
mp 2115 2116 2263
intro 2264
mp 596 2113 2265
intro 2266
mp 2112 707 2267
intro 2268
gen 2269
mp 2088 2104 2270
intro 2271
dne 2272
intro 2273
gen 2274
gen 2275
gen 2276
mp 603 2073 2277
intro 2278
= 327 123
imp 2280 80
imp 313 2281
imp 2282 80
imp 2283 80
all 2284
imp 2285 80
imp 2286 80
all 2287
imp 2288 80
imp 216 2289
spec 557 5 707
spec 2290 1 2291
spec 1822 1 1823
spec 93 1 707
mp 93 2293 2294
subst 187 0 1 707 1828
mp 187 707 2296
intro 2297
mp 1820 2295 2298
mp 216 2292 2299
imp 2088 80
imp 2145 187
imp 270 80
all 2303
imp 2304 80
imp 2150 2305
imp 2306 80
imp 2302 2307
imp 2308 80
imp 2309 80
all 2310
imp 2311 80
spec 2310 5 707
imp 2145 288
+ 255 1
= 2315 228
imp 2316 80
imp 264 2317
imp 2318 80
imp 2319 80
all 2320
imp 2321 80
imp 2150 2322
imp 2323 80
imp 2314 2324
imp 2325 80
imp 300 2326
imp 270 2190
all 2328
imp 2229 80
imp 313 2330
imp 2331 80
imp 2332 2216
all 2333
all 2334
spec 562 108 707
spec 2335 17 2336
spec 2329 5 2337
spec 2327 1 2338
mp 331 2339 707
mp 307 2313 2340
intro 2341
mp 2312 707 2342
intro 2343
gen 2344
mp 551 707 2345
intro 2346
dne 2347
mp 2301 707 2348
intro 2349
gen 2350
mp 554 2300 2351
intro 2352
dne 2353
mp 575 707 2354
intro 2355
= 0 0
imp 187 2357
+ 2060 1
= 2359 17
imp 2360 80
imp 222 2361
imp 2362 80
imp 2363 80
all 2364
imp 2365 80
imp 216 2366
imp 2367 80
imp 2358 2368
imp 2369 80
spec 573 0 707
intro 1828
mp 2358 707 2372
imp 216 1820
spec 185 0 707
spec 2374 1 2375
mp 216 2376 707
subst 1858 1 0 707 1867
mp 1819 2377 2378
intro 2379
dne 2380
intro 2381
mp 2367 2373 2382
intro 2383
mp 2370 2371 2384
intro 2385
mp 575 707 2386
intro 2387
mp 188 2356 2388
intro 2389
dne 2390
gen 2391
gen 2392
mp 577 2279 2393
intro 2394
= 0 17
spec 2374 17 2375
= 212 164
imp 2398 80
all 2399
imp 2400 80
imp 182 216
imp 2401 2402
imp 104 216
imp 568 2404
all 2405
spec 121 51 707
spec 2406 189 2407
spec 2403 17 2408
imp 93 530
spec 171 0 707
spec 2410 1 2411
mp 93 2412 2294
mp 530 2409 2413
mp 313 707 707
intro 2415
intro 2416
mp 330 707 2417
intro 2418
dne 2419
mp 313 2414 2420
mp 287 2397 2421
refl 17
law 2423
subst 308 17 0 707 2424
mp 2396 2422 2425
intro 2426
dne 2427
intro 2428
mp 290 707 2429
spec 301 1 707
mp 331 2431 707
intro 2432
intro 2433
mp 304 2430 2434
intro 2435
intro 2436
gen 2437
gen 2438
gen 2439
gen 2440
mp 563 2395 2441
intro 2442
spec 217 1 707
mp 216 2444 707
imp 2082 80
all 2446
imp 2447 80
imp 2095 80
all 2449
imp 2450 80
subst 578 5 189 707 1970
= 7 164
imp 2453 80
all 2454
imp 2455 80
* 164 1
+ 2457 5
= 2458 123
imp 2459 80
all 2460
imp 2461 80
imp 2462 80
imp 2456 2463
imp 2464 80
imp 2465 80
all 2466
spec 548 1 707
spec 547 17 2468
= 7 226
imp 2470 80
all 2471
imp 2472 80
* 249 5
+ 2474 1
= 2475 228
imp 2476 80
imp 2473 2477
imp 2478 80
imp 2479 80
all 2480
imp 2481 80
imp 2482 80
all 2483
imp 2484 80
= 7 229
imp 2486 80
all 2487
imp 2488 80
+ 234 1
= 2490 667
imp 2491 80
imp 2489 2492
imp 2493 80
imp 2494 80
all 2495
imp 2496 80
imp 2497 80
all 2498
imp 2499 80
spec 2498 1 707
= 165 249
imp 2502 80
all 2503
imp 2504 80
imp 2505 2460
imp 2506 80
spec 2480 5 707
mp 2505 707 707
mp 2459 2509 707
intro 2510
mp 2507 2508 2511
intro 2512
mp 2482 2501 2513
intro 2514
mp 2500 707 2515
intro 2516
gen 2517
mp 2461 707 2518
intro 2519
dne 2520
intro 2521
mp 2462 707 707
intro 2523
intro 2524
mp 2464 707 2525
intro 2526
dne 2527
mp 2462 2522 2528
intro 2529
mp 2456 707 707
intro 2531
intro 2532
mp 2464 707 2533
intro 2534
dne 2535
mp 2456 2530 2536
intro 2537
mp 2465 2538 707
mp 2485 707 2539
intro 2540
gen 2541
mp 2467 2469 2542
intro 2543
dne 2544
subst 2451 189 5 2452 2545
mp 2448 707 2546
intro 2547
gen 2548
mp 192 2445 2549
intro 2550
dne 2551
intro 2552
gen 2553
gen 2554
mp 558 2443 2555
intro 2556
= 537 164
imp 2558 80
all 2559
imp 2560 80
imp 2561 80
imp 535 2562
imp 2563 80
imp 2564 80
all 2565
imp 2566 80
imp 547 2567
all 2568
= 2458 0
imp 2570 80
all 2571
imp 2572 80
imp 2573 80
imp 2456 2574
imp 2575 80
imp 2576 80
all 2577
imp 2578 80
ind 547
+ 55 0
= 2581 0
imp 2582 80
all 2583
imp 2584 80
imp 2585 80
imp 530 2586
imp 2587 80
spec 2577 0 707
spec 530 1 707
mp 530 707 2590
* 189 0
+ 2592 0
= 2593 0
spec 2583 0 707
* 6 0
+ 2596 0
= 2597 1
mul0 189
law 2599
add0 2592
law 2601
subst 2598 2592 0 2600 2602
mp 2594 2595 2603
intro 2604
mp 2585 2591 2605
intro 2606
mp 2588 2589 2607
intro 2608
mp 2579 2580 2609
+ 237 5
= 2611 249
imp 2612 80
all 2613
imp 2614 80
imp 2615 80
imp 2473 2616
imp 2617 80
imp 2618 80
all 2619
imp 2620 80
mp 541 707 707
intro 2622
intro 2623
mp 543 707 2624
intro 2625
dne 2626
* 229 1
+ 2628 5
= 2629 226
imp 2630 80
all 2631
imp 2632 80
imp 2633 80
imp 2489 2634
imp 2635 80
imp 2636 80
all 2637
imp 2638 80
= 6 249
imp 2640 80
s 164
+ 2642 1
= 2643 226
imp 2644 80
all 2645
imp 2646 80
+ 237 164
= 2648 249
imp 2649 80
all 2650
imp 2651 80
imp 2652 80
imp 2647 2653
imp 2654 80
spec 2637 6 707
= 165 226
imp 2657 80
all 2658
imp 2659 80
= 250 5
imp 2661 80
all 2662
imp 2663 80
= 164 1
imp 2665 80
s 249
+ 2667 1
= 2668 5
imp 2669 80
all 2670
imp 2671 80
imp 2666 2672
imp 2664 2673
spec 206 6 707
spec 2674 249 2675
mp 2660 2676 707
mp 2641 2677 707
mp 2647 707 2678
+ 536 6
= 2680 164
spec 2650 1 707
+ 234 164
= 2683 1
s 537
+ 234 17
s 2686
= 2687 189
refl 2685
law 2689
subst 2688 537 17 707 2690
addS 536 5
law 2692
subst 2684 2685 164 2691 2693
mp 2681 2682 2694
intro 2695
mp 2652 2679 2696
intro 2697
mp 2655 2656 2698
intro 2699
mp 2639 707 2700
intro 2701
= 212 226
imp 2703 80
all 2704
imp 2705 80
+ 237 0
= 2707 249
imp 2708 80
all 2709
imp 2710 80
imp 2711 80
imp 2706 2712
imp 2713 80
spec 2637 0 707
spec 530 108 707
mp 2706 707 2716
* 249 189
+ 2718 0
= 2719 164
spec 2709 189 707
* 226 6
+ 2722 0
= 2723 1
+ 536 249
+ 234 226
= 2726 1
+ 61 1
+ 61 164
= 2728 2729
= 1 226
= 1 164
refl 6
law 2733
subst 2732 6 249 707 2734
refl 249
law 2736
subst 2731 249 6 2735 2737
+ 55 6
refl 2739
law 2740
subst 2730 6 249 2738 2741
subst 2727 2680 164 2694 2742
mulS 249 1
law 2744
add0 2718
law 2746
subst 2724 2718 2725 2745 2747
subst 2724 2725 164 2743 2748
mp 2720 2721 2749
intro 2750
mp 2711 2717 2751
intro 2752
mp 2714 2715 2753
intro 2754
mp 2639 707 2755
intro 2756
mp 2641 2702 2757
intro 2758
dne 2759
mp 2639 707 2760
intro 2761
gen 2762
mp 540 2627 2763
intro 2764
dne 2765
intro 2766
mp 535 707 707
intro 2768
intro 2769
mp 543 707 2770
intro 2771
dne 2772
mp 535 2767 2773
mp 2621 707 2774
intro 2775
gen 2776
mp 546 707 2777
intro 2778
dne 2779
intro 2780
gen 2781
mp 2569 2610 2782
gen 2783
mp 549 2557 2784
intro 2785
gen 2413
mp 531 2786 2787
intro 2788
= 1688 1945
imp 2790 80
all 2791
imp 2792 80
imp 2793 80
all 2794
+ 228 695
= 694 2796
imp 2797 80
all 2798
imp 2799 80
imp 2800 80
all 2801
imp 2802 80
+ 692 1584
+ 667 835
= 2804 2805
imp 2806 80
all 2807
imp 2808 80
imp 2809 80
all 2810
imp 2811 80
* 692 129
+ 691 2813
= 2814 2796
imp 2815 80
all 2816
imp 2817 80
spec 2810 131 707
* 691 131
+ 667 2820
* 691 25
+ 123 2822
= 2821 2823
spec 2816 25 707
= 2814 1
* 691 108
+ 667 2827
+ 2828 708
* 692 123
+ 691 2830
+ 2831 780
= 2832 1
+ 228 713
+ 2834 708
+ 667 1047
+ 2836 780
= 2837 1
+ 1688 713
+ 667 780
+ 2840 1047
= 2841 1
+ 1945 713
+ 1565 1047
= 2844 1
+ 938 956
* 692 131
+ 228 2847
= 1 2848
= 2848 1
+ 938 906
+ 123 2851
* 5 692
+ 2853 964
+ 228 2854
= 2855 1
+ 938 911
+ 228 964
+ 2853 2858
+ 2853 1
= 2859 2860
+ 228 1
+ 1 228
= 2862 2863
spec 15 123 707
spec 2864 906 2865
refl 2857
law 2867
subst 2861 911 956 2866 2868
+ 228 2860
+ 2853 2862
= 2870 2871
+ 667 8
+ 667 1
+ 5 2874
= 2873 2875
all 2876
spec 34 123 707
spec 2877 938 2878
spec 2872 906 2879
subst 2856 2857 2846 2869 2880
= 2848 2862
= 2847 1
* 691 42
* 692 485
= 2885 1
+ 739 713
+ 693 1047
= 2888 1
+ 938 713
+ 2853 1047
= 2891 2860
* 1 692
= 695 2893
spec 63 691 707
spec 2894 17 2895
refl 2890
law 2897
subst 2892 713 906 2896 2898
+ 1 1047
= 2888 2900
spec 2894 1 2895
refl 2887
law 2903
subst 2901 739 938 2902 2904
subst 2889 2890 2851 2899 2905
* 692 8
+ 693 695
= 2907 2908
* 775 8
+ 1584 835
= 2910 2911
all 2912
spec 71 691 707
spec 2913 1 2914
spec 2909 17 2915
subst 2886 2887 2851 2906 2916
= 2847 695
+ 1 108
= 109 2919
spec 15 17 707
spec 2920 1 2921
refl 2822
law 2923
subst 2918 25 42 2922 2924
subst 2883 2884 2851 2917 2925
refl 2823
law 2927
subst 2882 2822 2851 2926 2928
subst 2850 2852 2846 2881 2929
subst 2849 2823 2846 2930 2928
+ 938 123
+ 2932 906
+ 2853 228
+ 2934 964
= 2935 1
+ 2934 1
= 2937 2871
* 17 775
+ 2939 5
+ 2940 1
+ 2939 8
= 2941 2942
all 2943
spec 23 938 707
spec 2944 123 2945
spec 2938 906 2946
subst 2936 2857 2846 2869 2947
+ 2932 713
+ 2934 1047
= 2950 2937
refl 2949
law 2952
subst 2951 713 906 2896 2953
= 2844 2900
= 1565 1
+ 123 938
spec 2864 938 2865
= 1565 2862
refl 1945
law 2960
subst 2959 739 938 2902 2961
subst 2956 2957 2932 2958 2962
refl 2843
law 2964
subst 2955 1945 2932 2963 2965
subst 2845 2949 2933 2954 2966
subst 2845 2933 2846 2948 2967
subst 2845 2846 2823 2931 2968
= 2841 2900
refl 2839
law 2971
subst 2970 1688 1945 707 2972
subst 2842 2843 2823 2969 2973
+ 906 228
+ 904 2975
= 1 2841
+ 904 228
+ 2978 906
+ 925 667
+ 2980 964
= 2981 1
+ 228 906
+ 904 2983
+ 667 964
+ 925 2985
+ 925 1
= 2986 2987
+ 1 667
= 2874 2989
spec 15 228 707
spec 2990 906 2991
refl 2984
law 2993
subst 2988 2983 2975 2992 2994
+ 2980 1
+ 925 2874
= 2996 2997
* 108 775
+ 2999 5
+ 3000 1
+ 2999 8
= 3001 3002
all 3003
spec 23 904 707
spec 3004 228 3005
spec 2998 906 3006
subst 2982 2984 2976 2995 3007
+ 2978 713
+ 2980 1047
= 3010 2996
refl 3009
law 3012
subst 3011 713 906 2896 3013
= 2840 1
+ 228 904
spec 2990 904 2991
= 2840 2874
spec 2894 5 2895
refl 1688
law 3020
subst 3018 708 904 3019 3021
subst 3015 3016 2978 3017 3022
subst 2970 1688 2978 3023 2972
subst 2842 3009 2979 3014 3024
subst 2842 2979 2976 3008 3025
subst 2977 2839 2976 3026 2972
+ 2975 904
+ 964 667
+ 3029 925
= 3030 1
+ 906 2978
+ 964 2987
+ 925 966
= 3033 3034
* 123 775
+ 3036 8
+ 3036 1
+ 5 3038
= 3037 3039
all 3040
spec 34 906 707
spec 3041 904 3042
spec 3035 228 3043
+ 906 3016
+ 667 925
+ 964 3046
= 3047 966
refl 3045
law 3049
subst 3048 3016 2978 3017 3050
+ 3029 1
+ 964 2874
= 3052 3053
+ 3036 5
+ 3055 1
= 3056 3037
all 3057
spec 23 906 707
spec 3058 228 3059
spec 3054 904 3060
subst 3031 3045 3032 3051 3061
subst 3031 3032 2976 3044 3062
+ 2975 708
+ 3029 780
= 3065 3052
refl 3064
law 3067
subst 3066 708 904 3019 3068
+ 1 780
= 2837 3070
= 2836 1
= 2836 2874
refl 2834
law 3074
subst 3073 713 906 2896 3075
subst 3072 2983 2975 2992 3076
refl 2835
law 3078
subst 3071 2834 2975 3077 3079
subst 2838 3064 3028 3069 3080
subst 2838 3028 2976 3063 3081
subst 2838 2976 2839 3027 3082
subst 2838 2839 2823 2974 3083
= 2832 3070
refl 2829
law 3086
subst 3085 2828 2834 707 3087
subst 2833 2835 2823 3084 3088
* 108 691
+ 3090 667
+ 904 3091
= 1 2832
+ 3091 904
* 123 692
+ 3095 691
+ 3096 925
= 3097 1
+ 904 667
+ 3090 3099
+ 3095 2987
+ 3095 1
+ 925 3102
= 3101 3103
* 228 775
+ 3105 8
+ 3105 1
+ 5 3107
= 3106 3108
all 3109
spec 34 3090 707
spec 3110 904 3111
spec 3104 667 3112
+ 667 904
+ 3090 3114
+ 691 925
+ 3095 3116
= 3117 3102
+ 691 1
+ 1 691
= 3119 3120
spec 15 667 707
spec 3121 904 3122
refl 3115
law 3124
subst 3118 3114 3099 3123 3125
+ 3096 1
+ 3095 3119
= 3127 3128
+ 3105 5
+ 3130 1
= 3131 3106
all 3132
spec 23 3090 707
spec 3133 667 3134
spec 3129 904 3135
subst 3098 3115 3100 3126 3136
subst 3098 3100 3092 3113 3137
+ 3091 708
+ 3096 780
= 3140 3127
refl 3139
law 3142
subst 3141 708 904 3019 3143
= 2831 1
+ 667 3090
spec 3121 3090 3122
= 2831 3119
spec 2894 108 2895
refl 2828
law 3150
subst 3148 2827 3090 3149 3151
subst 3145 3146 3091 3147 3152
subst 3085 2828 3091 3153 3087
subst 2833 3139 3094 3144 3154
subst 2833 3094 3092 3138 3155
subst 3093 2829 3092 3156 3087
+ 904 3090
+ 667 3158
+ 925 3095
+ 691 3160
= 3161 1
+ 904 3146
+ 691 3095
+ 925 3164
= 3165 2987
refl 3163
law 3167
subst 3166 3146 3091 3147 3168
+ 691 2987
+ 925 3119
= 3170 3171
+ 692 8
+ 692 1
+ 5 3174
= 3173 3175
all 3176
spec 34 667 707
spec 3177 904 3178
spec 3172 3090 3179
subst 3162 3163 3092 3169 3180
= 2814 3119
= 2813 1
* 691 485
* 692 400
= 3185 1
+ 708 2827
+ 780 2830
= 3188 1
+ 904 2827
+ 925 2830
= 3191 2987
refl 3190
law 3193
subst 3192 2827 3090 3149 3194
+ 1 2830
= 3188 3196
refl 3187
law 3198
subst 3197 708 904 3019 3199
subst 3189 3190 3158 3195 3200
* 692 25
+ 780 695
= 3202 3203
spec 2913 5 2914
spec 3204 108 3205
subst 3186 3187 3158 3201 3206
= 2813 695
spec 916 5 917
refl 2820
law 3210
subst 3208 131 485 3209 3211
subst 3183 3184 3158 3207 3212
refl 2821
law 3214
subst 3182 2820 3158 3213 3215
subst 2826 3159 3092 3181 3216
subst 2826 3092 2829 3157 3217
subst 2826 2829 2823 3089 3218
mp 2824 2825 3219
intro 3220
mp 2818 2819 3221
intro 3222
mp 2812 707 3223
intro 3224
gen 3225
mp 2792 707 3226
intro 3227
dne 3228
mp 2803 707 3229
intro 3230
gen 3231
mp 2795 707 3232
intro 3233
dne 3234
mp 1952 707 3235
intro 3236
gen 3237
mp 417 707 3238
intro 3239
dne 3240
mp 1944 707 3241
intro 3242
gen 3243
mp 420 707 3244
intro 3245
dne 3246
intro 3247
intro 3248
gen 3249
gen 3250
gen 3251
gen 3252
mp 526 2789 3253
intro 3254
= 8 108
imp 3256 80
all 3257
imp 3258 80
imp 3259 272
imp 117 3260
spec 210 5 707
spec 3261 1 3262
+ 5 123
= 250 3264
imp 3265 80
all 3266
imp 3267 80
imp 3268 117
imp 520 3269
+ 5 228
= 165 3271
imp 3272 80
all 3273
imp 3274 80
imp 3275 104
imp 1489 3276
all 3277
spec 493 17 707
spec 3278 5 3279
spec 3270 1 3280
mp 436 3281 707
= 109 485
imp 3283 80
all 3284
imp 3285 80
= 250 123
imp 3287 80
all 3288
imp 3289 80
= 124 5
imp 3291 80
all 3292
imp 3293 80
imp 3294 2664
imp 3290 3295
= 227 17
imp 3297 80
all 3298
imp 3299 80
= 227 5
imp 3301 80
all 3302
imp 3303 80
imp 104 3304
imp 3300 3305
all 3306
spec 121 6 707
spec 3307 17 3308
spec 3296 42 3309
mp 498 3310 707
spec 3284 1 707
mp 2254 3312 2922
intro 3313
mp 3286 3311 3314
mp 489 3282 3315
mp 104 3263 3316
= 7 403
imp 3318 80
all 3319
imp 3320 80
= 165 3264
imp 3322 80
all 3323
imp 3324 80
imp 3325 104
imp 513 3326
spec 3278 1 3279
spec 3327 5 3328
+ 17 401
+ 123 404
= 3330 3331
imp 3332 80
all 3333
imp 3334 80
imp 3335 80
all 3336
imp 3337 80
imp 520 3338
= 1719 1937
imp 3340 80
all 3341
imp 3342 80
imp 3343 80
all 3344
imp 3345 80
imp 1489 3346
all 3347
spec 448 17 707
spec 3348 5 3349
spec 3339 1 3350
mp 436 3351 707
mp 445 3329 3352
= 109 403
imp 3354 80
all 3355
imp 3356 80
= 165 123
imp 3358 80
all 3359
imp 3360 80
imp 3294 182
imp 3361 3362
+ 5 17
= 250 17
imp 3365 80
all 3366
imp 3367 80
imp 104 2664
imp 3368 3369
all 3370
spec 121 189 707
spec 3371 17 3372
spec 3363 3364 3373
mp 313 3374 707
= 18 3364
spec 3355 5 707
spec 2920 5 2921
mp 3376 3377 3378
intro 3379
mp 3357 3375 3380
mp 3321 3353 3381
mp 200 3317 3382
intro 3383
intro 3384
intro 3385
gen 3386
gen 3387
gen 3388
mp 504 3255 3389
intro 3390
= 165 17
imp 3392 80
all 3393
imp 3394 80
spec 177 5 707
+ 485 1
= 3397 17
imp 3398 80
all 3399
imp 3400 80
= 250 400
imp 3402 80
all 3403
imp 3404 80
+ 400 1
= 3406 5
imp 3407 80
all 3408
imp 3409 80
imp 3410 2664
imp 3405 3411
spec 3307 42 3308
spec 3412 5 3413
mp 489 3414 707
imp 182 3410
imp 513 3416
+ 17 228
+ 3418 1
= 3419 5
imp 3420 80
all 3421
imp 3422 80
imp 182 3423
imp 1489 3424
all 3425
spec 483 17 707
spec 3426 1 3427
spec 3417 5 3428
mp 445 3429 3352
imp 117 80
imp 3431 313
spec 224 5 707
spec 3432 1 3433
mp 196 3434 707
mp 222 3430 3435
mp 3401 3415 3436
mp 3395 3396 3437
intro 3438
dne 3439
intro 3440
intro 3441
gen 3442
gen 3443
gen 3444
mp 494 3391 3445
intro 3446
= 25 164
imp 3448 80
all 3449
imp 3450 80
= 109 249
imp 3452 80
all 3453
imp 3454 80
imp 2664 117
imp 3455 3456
= 124 17
imp 3458 80
all 3459
imp 3460 80
imp 104 3294
imp 3461 3462
all 3463
spec 121 5 707
spec 3464 6 3465
spec 3457 1 3466
spec 98 5 707
mp 3451 3467 3468
mp 182 3469 707
+ 108 123
+ 3471 1
= 3472 17
imp 3473 80
all 3474
imp 3475 80
= 155 17
imp 3477 80
all 3478
imp 3479 80
= 3472 131
imp 3481 80
all 3482
imp 3483 80
+ 123 228
+ 3485 1
= 3486 129
imp 3487 80
all 3488
imp 3489 80
= 130 5
imp 3491 80
all 3492
imp 3493 80
= 3486 5
imp 3495 80
all 3496
imp 3497 80
imp 3494 3498
imp 3490 3499
+ 228 667
+ 3501 1
= 3502 17
imp 3503 80
all 3504
imp 3505 80
= 3502 5
imp 3507 80
all 3508
imp 3509 80
imp 104 3510
imp 3506 3511
all 3512
spec 121 403 707
spec 3513 25 3514
spec 3500 5 3515
= 109 108
imp 3517 80
all 3518
imp 3519 80
= 124 123
imp 3521 80
all 3522
imp 3523 80
= 2862 5
imp 3525 80
all 3526
imp 3527 80
+ 123 5
= 3486 3529
imp 3530 80
all 3531
imp 3532 80
imp 3528 3533
imp 3524 3534
= 2862 228
imp 3536 80
all 3537
imp 3538 80
+ 228 17
+ 3540 1
+ 228 5
= 3541 3542
imp 3543 80
all 3544
imp 3545 80
imp 104 3546
imp 3539 3547
all 3548
= 2874 108
imp 3550 80
all 3551
imp 3552 80
+ 667 17
+ 3554 1
= 3555 131
imp 3556 80
all 3557
imp 3558 80
imp 104 3559
imp 3553 3560
all 3561
all 3562
spec 140 17 707
spec 3563 17 3564
spec 3549 108 3565
spec 3535 1 3566
spec 88 17 707
mp 3520 3567 3568
= 428 5
imp 3570 80
all 3571
imp 3572 80
= 404 5
imp 3574 80
all 3575
imp 3576 80
imp 188 3528
imp 3577 3578
spec 358 108 707
spec 3579 1 3580
+ 129 404
= 413 3582
imp 3583 80
all 3584
imp 3585 80
imp 3586 80
all 3587
imp 3588 80
imp 3589 3573
imp 3573 3589
imp 3591 80
imp 3590 3592
+ 3540 670
= 669 3594
imp 3595 80
all 3596
imp 3597 80
imp 3598 80
all 3599
imp 3600 80
imp 3601 3577
imp 3577 3601
imp 3603 80
imp 3602 3604
imp 3605 80
+ 458 739
= 1727 3607
imp 3608 80
all 3609
imp 3610 80
imp 3611 80
all 3612
imp 3613 80
= 670 5
imp 3615 80
all 3616
imp 3617 80
imp 3614 3618
imp 3618 3614
imp 3620 80
imp 3619 3621
imp 3622 80
all 3623
spec 473 108 707
spec 3624 17 3625
spec 3606 1 3626
mp 3590 707 707
intro 3628
intro 3629
mp 3593 3627 3630
intro 3631
dne 3632
= 1 131
refl 25
law 3635
subst 3634 25 5 707 3636
subst 1540 5 25 3637 707
mp 3589 3633 3638
mp 3573 3581 3639
mp 188 3640 707
mp 3294 3569 3641
mp 3484 3516 3642
= 131 1
imp 3644 3494
spec 106 25 707
spec 3645 5 3646
mp 101 3647 707
mp 3480 3643 3648
intro 3649
= 108 1
imp 3651 80
imp 3304 3652
spec 185 17 707
spec 3653 5 3654
mp 3368 3655 707
= 2001 1
= 2001 109
refl 1990
law 3659
subst 3658 0 1 2378 3660
subst 3657 25 5 707 3661
= 1 2001
subst 3663 1990 17 1992 3660
subst 3651 1990 5 3662 3664
mp 37 3656 3665
intro 3666
mp 188 3650 3667
mp 3476 707 3668
intro 3669
gen 3670
mp 103 3470 3671
intro 3672
dne 3673
intro 3674
intro 3675
gen 3676
gen 3677
gen 3678
mp 484 3447 3679
intro 3680
+ 0 428
= 437 3682
imp 3683 80
all 3684
imp 3685 80
imp 3686 80
all 3687
imp 3688 80
+ 0 404
= 3330 3690
imp 3691 80
all 3692
imp 3693 80
imp 3694 80
all 3695
imp 3696 80
imp 3697 3573
spec 398 17 707
spec 3698 1 3699
+ 458 265
+ 2001 428
= 3701 3702
imp 3703 80
all 3704
imp 3705 80
imp 3706 80
all 3707
imp 3708 80
+ 403 401
+ 1990 404
= 3710 3711
imp 3712 80
all 3713
imp 3714 80
imp 3715 80
all 3716
imp 3717 80
= 505 3690
imp 3719 80
all 3720
imp 3721 80
imp 3722 80
all 3723
imp 3724 80
imp 3718 3725
+ 400 668
+ 403 670
= 3727 3728
imp 3729 80
all 3730
imp 3731 80
imp 3732 80
all 3733
imp 3734 80
= 704 1937
imp 3736 80
all 3737
imp 3738 80
imp 3739 80
all 3740
imp 3741 80
imp 3735 3742
all 3743
+ 400 708
+ 403 739
= 3745 3746
imp 3747 80
all 3748
imp 3749 80
imp 3750 80
all 3751
imp 3752 80
= 1490 1735
imp 3754 80
all 3755
imp 3756 80
imp 3757 80
all 3758
imp 3759 80
imp 3753 3760
all 3761
all 3762
spec 425 17 707
spec 3763 1 3764
spec 3744 0 3765
spec 3726 5 3766
+ 123 108
+ 3768 401
= 3769 506
imp 3770 80
all 3771
imp 3772 80
imp 3773 80
all 3774
imp 3775 80
+ 5 0
= 1 1990
add0 5
law 3779
refl 3777
law 3781
subst 3778 3777 5 3780 3782
refl 8
law 3784
spec 3339 8 3350
mp 466 3786 707
subst 3338 8 8 3785 3787
subst 3776 5 3777 3783 3788
mp 3709 3767 3789
mp 3689 3700 3790
intro 3791
mp 467 707 3792
= 3701 438
imp 3794 80
all 3795
imp 3796 80
imp 3797 80
all 3798
imp 3799 80
+ 3768 404
= 3330 3801
imp 3802 80
all 3803
imp 3804 80
imp 3805 80
all 3806
imp 3807 80
imp 3776 3808
spec 3348 8 3349
spec 3809 5 3810
+ 123 0
+ 3812 404
= 3330 3813
imp 3814 80
all 3815
imp 3816 80
imp 3817 80
all 3818
imp 3819 80
imp 3725 3718
imp 3742 3735
all 3822
imp 3760 3753
all 3824
all 3825
spec 453 17 707
spec 3826 1 3827
spec 3823 0 3828
spec 3821 5 3829
imp 3573 3697
spec 456 17 707
spec 3831 1 3832
mp 377 3833 707
mp 3689 3830 3834
subst 3820 8 8 3785 3835
subst 3776 3777 5 3780 3836
mp 3800 3811 3837
intro 3838
mp 468 3793 3839
intro 3840
gen 3841
gen 3842
gen 3843
mp 474 3681 3844
intro 3845
= 427 3682
imp 3847 80
all 3848
imp 3849 80
imp 3850 80
all 3851
imp 3852 80
+ 17 2120
= 3854 389
imp 3855 80
all 3856
imp 3857 80
spec 3851 0 707
+ 0 67
= 2053 3860
spec 3856 1 707
= 3854 1
= 144 1
+ 0 144
= 1 3865
= 3865 1
+ 0 2241
spec 3 2241 707
= 3865 2
refl 3860
law 3871
subst 3870 67 2241 2248 3872
subst 3867 3868 2241 3869 3873
subst 3866 3860 2241 3874 3872
subst 3864 2241 3860 3875 2248
= 1 144
refl 67
law 3878
subst 3877 67 5 707 3879
subst 272 67 3860 3876 3880
= 3854 25
refl 2053
law 3883
subst 3882 2052 0 2126 3884
subst 3863 3777 5 3780 3885
subst 3863 5 3860 3881 3886
mp 3861 3862 3887
intro 3888
mp 3858 3859 3889
intro 3890
mp 3853 707 3891
intro 3892
gen 3893
mp 354 707 3894
intro 3895
dne 3896
intro 3897
gen 3898
gen 3899
mp 457 3846 3900
intro 3901
+ 108 228
+ 3903 668
+ 3471 670
= 3904 3905
imp 3906 80
all 3907
imp 3908 80
imp 3909 80
all 3910
imp 3911 80
+ 123 667
+ 3913 708
+ 3485 739
= 3914 3915
imp 3916 80
all 3917
imp 3918 80
imp 3919 80
all 3920
imp 3921 80
* 667 17
+ 3903 3923
= 3924 3905
imp 3925 80
all 3926
imp 3927 80
spec 3920 5 707
spec 3926 1 707
= 3924 1
+ 17 413
+ 228 3923
+ 108 3933
= 3934 1
+ 17 414
+ 108 704
= 3937 1
* 1 228
+ 3939 403
+ 3471 668
= 1 3941
= 3941 1
+ 403 3939
+ 3471 898
= 3945 1
+ 3939 108
+ 17 3947
+ 898 1
+ 108 3949
+ 898 109
= 3950 3951
+ 123 8
+ 5 124
= 3953 3954
all 3955
spec 34 17 707
spec 3956 3939 3957
spec 3952 108 3958
+ 108 3939
+ 17 3960
+ 123 898
+ 108 3962
= 3963 109
spec 916 3939 917
refl 3961
law 3966
subst 3964 3960 3947 3965 3967
+ 108 124
= 3472 3969
+ 3529 1
= 3971 3953
all 3972
spec 23 17 707
spec 3973 108 3974
spec 3970 3939 3975
subst 3946 3961 3948 3968 3976
subst 3946 3948 3940 3959 3977
= 3941 3472
= 670 897
spec 63 228 707
spec 3980 1 3981
refl 405
law 3983
subst 3979 404 3939 3982 3984
subst 3943 3944 3940 3978 3985
subst 3942 405 3940 3986 3984
= 3937 109
= 704 1
= 704 124
refl 414
law 3991
subst 3990 404 3939 3982 3992
subst 3989 3960 3947 3965 3993
refl 3936
law 3995
subst 3988 414 3947 3994 3996
subst 3938 3948 3940 3959 3997
subst 3938 3940 405 3987 3998
= 3934 109
refl 3932
law 4001
subst 4000 413 414 707 4002
subst 3935 3936 405 3999 4003
* 5 228
+ 4005 400
= 1 3934
+ 4005 123
+ 17 4008
* 17 667
+ 4010 1
+ 108 4011
+ 4010 109
= 4012 4013
spec 3956 4005 3957
spec 4014 123 4015
= 3933 1
+ 123 4005
spec 2864 4005 2865
= 3933 2862
spec 3980 5 3981
refl 413
law 4022
subst 4020 401 4005 4021 4023
subst 4017 4018 4008 4019 4024
subst 4000 413 4008 4025 4002
subst 3935 4009 4006 4016 4026
subst 4007 3932 4006 4027 4002
+ 400 4005
+ 3903 4010
= 4030 1
+ 17 4018
+ 228 4010
+ 108 4033
= 4034 109
refl 4032
law 4036
subst 4035 4018 4008 4019 4037
+ 3903 1
+ 108 2862
= 4039 4040
spec 3973 123 3974
spec 4041 4005 4042
subst 4031 4032 4009 4038 4043
subst 4031 4009 4006 4016 4044
= 3924 4039
refl 402
law 4047
subst 4046 401 4005 4021 4048
subst 3931 4029 4006 4045 4049
subst 3931 4006 3932 4028 4050
subst 3931 3932 405 4004 4051
mp 406 3930 4052
intro 4053
mp 3928 3929 4054
intro 4055
mp 3922 707 4056
intro 4057
gen 4058
mp 417 707 4059
intro 4060
dne 4061
mp 3912 707 4062
intro 4063
gen 4064
mp 420 707 4065
intro 4066
dne 4067
intro 4068
gen 4069
gen 4070
gen 4071
gen 4072
mp 454 3902 4073
intro 4074
= 505 3331
imp 4076 80
all 4077
imp 4078 80
imp 4079 80
all 4080
imp 4081 80
= 704 703
imp 4083 80
all 4084
imp 4085 80
imp 4086 80
all 4087
imp 4088 80
spec 4087 1 707
= 429 427
spec 4077 5 707
+ 123 2178
= 1 4093
refl 427
law 4095
subst 4094 427 429 707 4096
mp 4091 4092 4097
intro 4098
mp 4079 4090 4099
intro 4100
mp 4089 707 4101
intro 4102
gen 4103
mp 432 707 4104
intro 4105
dne 4106
mp 4082 707 4107
intro 4108
gen 4109
mp 435 707 4110
intro 4111
dne 4112
intro 4113
gen 4114
gen 4115
gen 4116
mp 449 4075 4117
intro 4118
= 3933 671
imp 4120 80
all 4121
imp 4122 80
spec 1685 5 707
spec 4121 1 707
= 3932 3936
+ 1 3933
+ 1 704
= 4127 4128
= 3933 704
imp 4129 4130
+ 1 2828
= 4132 13
= 2828 5
imp 4133 4134
all 4135
spec 46 413 707
spec 4136 414 4137
spec 4131 17 4138
= 1 3937
subst 4140 3936 3940 3998 3996
subst 3943 3940 3936 4141 3986
subst 3931 405 3936 4142 707
= 1 3924
subst 4144 402 4006 4050 4048
subst 3935 4006 402 4145 4027
subst 3935 402 3936 4143 4146
mp 4126 4139 4147
mp 415 4125 4148
intro 4149
mp 4123 4124 4150
intro 4151
mp 1687 707 4152
intro 4153
gen 4154
mp 408 707 4155
intro 4156
dne 4157
mp 678 707 4158
intro 4159
gen 4160
mp 411 707 4161
intro 4162
dne 4163
intro 4164
gen 4165
gen 4166
gen 4167
gen 4168
mp 426 4119 4169
intro 4170
= 428 108
imp 4172 80
all 4173
imp 4174 80
+ 108 142
= 428 4176
imp 4177 80
all 4178
imp 4179 80
= 428 142
imp 4181 80
all 4182
imp 4183 80
= 404 3529
imp 4185 80
all 4186
imp 4187 80
= 404 123
imp 4189 80
all 4190
imp 4191 80
imp 4188 4192
imp 3577 4193
= 670 18
imp 4195 80
all 4196
imp 4197 80
= 670 17
imp 4199 80
all 4200
imp 4201 80
imp 4198 4202
imp 3618 4203
all 4204
spec 386 108 707
spec 4205 17 4206
spec 4194 144 4207
= 144 144
spec 4182 5 707
refl 144
law 4211
mp 4209 4210 4212
intro 4213
mp 4184 4208 4214
= 314 388
spec 4178 1 707
= 265 1
= 1 4176
refl 388
law 4220
subst 4219 388 389 707 4221
+ 0 265
= 1 4223
= 4223 1
+ 0 2245
spec 3 2245 707
= 4223 2
* 1 123
= 428 4229
spec 63 108 707
spec 4230 1 4231
refl 389
law 4233
subst 4228 314 2245 4232 4234
subst 4225 4226 2245 4227 4235
subst 4224 389 2245 4236 4234
subst 4218 2245 389 4237 4232
subst 4218 389 388 4222 4238
mp 4216 4217 4239
intro 4240
mp 4180 4215 4241
mp 4175 707 4242
intro 4243
gen 4244
mp 392 707 4245
intro 4246
dne 4247
mp 369 707 4248
intro 4249
gen 4250
mp 395 707 4251
intro 4252
dne 4253
intro 4254
gen 4255
gen 4256
mp 399 4171 4257
intro 4258
= 314 3364
imp 4260 80
all 4261
imp 4262 80
= 428 17
imp 4264 80
all 4265
imp 4266 80
= 428 18
imp 4268 80
all 4269
imp 4270 80
imp 4271 3573
imp 4267 4272
= 404 17
imp 4274 80
all 4275
imp 4276 80
= 404 18
imp 4278 80
all 4279
imp 4280 80
imp 4281 3577
imp 4277 4282
all 4283
spec 381 17 707
spec 4284 1 4285
spec 4273 5 4286
mp 377 4287 707
spec 2254 1 2255
subst 3573 8 13 4289 707
mp 4263 4288 4290
intro 4291
intro 4292
gen 4293
gen 4294
gen 4295
mp 387 4259 4296
intro 4297
= 428 458
imp 4299 80
all 4300
= 404 108
imp 4302 80
all 4303
imp 4304 80
+ 3768 1
= 4306 123
imp 4307 80
all 4308
imp 4309 80
spec 83 123 707
subst 3618 0 17 2425 4311
intro 4312
= 109 0
imp 4314 80
all 4315
imp 4316 80
spec 364 17 707
+ 0 123
= 3472 4319
imp 4320 80
all 4321
imp 4322 80
+ 0 5
= 3971 4324
imp 4325 80
all 4326
imp 4327 80
= 124 0
imp 4329 80
all 4330
imp 4331 80
imp 4328 4332
+ 3542 1
= 4334 18
imp 4335 80
all 4336
imp 4337 80
= 2862 17
imp 4339 80
all 4340
imp 4341 80
imp 4338 4342
all 4343
spec 162 17 707
spec 4344 0 4345
spec 4333 108 4346
= 4306 4319
imp 4348 80
all 4349
imp 4350 80
= 3472 3768
imp 4352 80
all 4353
imp 4354 80
+ 228 123
= 3486 4356
imp 4357 80
all 4358
imp 4359 80
+ 4356 1
= 4361 5
imp 4362 80
all 4363
imp 4364 80
imp 4365 3498
imp 4360 4366
+ 0 108
spec 3513 458 3514
spec 4367 4368 4369
= 403 458
= 3471 1
imp 4372 3498
spec 106 403 707
spec 4373 458 4374
= 1 3768
spec 916 17 917
refl 458
law 4378
subst 4376 458 403 4377 4379
mp 4371 4375 4380
mp 4355 4370 4381
= 124 4319
imp 4383 80
all 4384
imp 4385 80
= 4361 228
imp 4387 80
all 4388
imp 4389 80
imp 3528 4365
imp 4390 4391
+ 667 228
+ 4393 1
= 4394 17
imp 4395 80
all 4396
imp 4397 80
= 4394 5
imp 4399 80
all 4400
imp 4401 80
imp 104 4402
imp 4398 4403
all 4404
spec 121 458 707
spec 4405 108 4406
spec 4392 4368 4407
mp 4310 4408 707
= 108 4368
imp 1857 3528
spec 106 108 707
spec 4411 4368 4412
= 1 4319
spec 3 108 707
refl 4368
law 4416
subst 4414 4368 108 4415 4417
mp 4410 4413 4418
mp 4386 4409 4419
mp 4351 4382 4420
mp 4323 4347 4421
mp 4317 4318 4422
mp 288 4313 4423
intro 4424
+ 401 1
= 4426 123
imp 4427 80
all 4428
imp 4429 80
= 4306 401
imp 4431 80
all 4432
imp 4433 80
= 4361 3923
imp 4435 80
all 4436
imp 4437 80
+ 3923 1
= 4439 5
imp 4440 80
all 4441
imp 4442 80
imp 4443 4365
imp 4438 4444
spec 4405 428 4406
spec 4445 108 4446
= 458 428
= 3768 1
imp 4449 4365
spec 106 458 707
spec 4450 428 4451
= 1 401
refl 428
law 4454
subst 4453 428 458 707 4455
mp 4448 4452 4456
mp 4434 4447 4457
= 2179 123
imp 4459 80
all 4460
imp 4461 80
= 4426 2178
imp 4463 80
all 4464
imp 4465 80
* 667 108
= 4439 4467
imp 4468 80
all 4469
imp 4470 80
+ 4467 1
= 4472 5
imp 4473 80
all 4474
imp 4475 80
imp 4476 4443
imp 4471 4477
+ 2827 1
= 4479 17
imp 4480 80
all 4481
imp 4482 80
= 4479 5
imp 4484 80
all 4485
imp 4486 80
imp 104 4487
imp 4483 4488
all 4489
spec 121 428 707
spec 4490 265 4491
spec 4478 108 4492
= 2874 667
imp 4494 80
all 4495
imp 4496 80
= 4439 668
imp 4498 80
all 4499
imp 4500 80
imp 104 4501
imp 4497 4502
= 3119 691
imp 4504 80
all 4505
imp 4506 80
= 1034 708
imp 4508 80
all 4509
imp 4510 80
imp 104 4511
imp 4507 4512
all 4513
= 3174 108
imp 4515 80
all 4516
imp 4517 80
= 781 144
imp 4519 80
all 4520
imp 4521 80
imp 104 4522
imp 4518 4523
all 4524
all 4525
spec 153 123 707
spec 4526 123 4527
spec 4514 1 4528
spec 4503 5 4529
spec 88 123 707
mp 3539 4530 4531
imp 3431 3259
spec 202 5 707
spec 4533 1 4534
mp 196 4535 707
mp 200 4532 4536
mp 4466 4493 4537
= 265 108
= 2178 1
imp 4540 4476
spec 106 265 707
spec 4541 108 4542
mp 4539 4543 707
mp 4462 4538 4544
mp 4430 4458 4545
mp 4310 4425 4546
mp 4305 707 4547
intro 4548
= 670 123
imp 4550 80
all 4551
imp 4552 80
spec 4551 1 707
= 3331 3768
+ 1 668
= 4556 915
= 668 123
imp 4557 4558
= 726 13
= 713 5
imp 4560 4561
all 4562
spec 46 404 707
spec 4563 108 4564
spec 4559 123 4565
= 669 1
+ 2178 404
+ 4467 668
= 4569 1
* 228 25
* 667 131
= 4572 1
= 4572 670
refl 4571
law 4575
subst 4574 25 5 707 4576
subst 4573 401 3768 707 4577
= 1 4572
* 667 109
+ 4467 670
= 4580 4581
* 691 8
+ 708 739
= 4583 4584
all 4585
spec 71 228 707
spec 4586 17 4587
spec 4582 1 4588
subst 4579 4571 4568 4589 4576
subst 4570 4571 3768 4578 4590
= 669 4556
= 1 4467
refl 2178
law 4594
subst 4593 2178 123 707 4595
refl 3331
law 4597
subst 4592 123 2178 4596 4598
subst 4567 4568 3768 4591 4599
mp 4555 4566 4600
mp 4302 4554 4601
intro 4602
mp 4553 707 4603
intro 4604
gen 4605
mp 103 707 4606
intro 4607
dne 4608
mp 4305 707 4609
intro 4610
mp 196 4549 4611
intro 4612
dne 4613
mp 4305 707 4614
intro 4615
gen 4616
mp 4301 707 4617
intro 4618
dne 4619
mp 4267 707 4620
intro 4621
gen 4622
mp 368 707 4623
intro 4624
dne 4625
intro 4626
intro 4627
gen 4628
gen 4629
gen 4630
mp 382 4298 4631
intro 4632
spec 210 1 707
spec 209 0 4634
mp 363 4635 707
mp 93 4636 2294
intro 4637
gen 4638
mp 365 4633 4639
intro 4640
= 2075 17
imp 4642 80
all 4643
imp 4644 80
= 109 144
imp 4646 80
all 4647
imp 4648 80
= 124 142
imp 4650 80
all 4651
imp 4652 80
= 143 5
imp 4654 80
all 4655
imp 4656 80
imp 4657 3294
imp 4653 4658
imp 104 3528
imp 4342 4660
all 4661
spec 121 17 707
spec 4662 67 4663
spec 4659 5 4664
= 124 265
imp 4666 80
all 4667
imp 4668 80
imp 216 4669
spec 350 17 707
spec 4670 1 4671
mp 216 4672 2299
mp 4649 4665 4673
imp 3864 4657
spec 106 67 707
spec 4675 5 4676
mp 352 4677 707
mp 4645 4674 4678
intro 4679
= 144 314
subst 4681 1 0 707 3879
subst 3864 2052 0 2126 4682
subst 272 67 0 4683 3880
mp 289 707 4684
intro 4685
mp 188 4680 4686
mp 113 707 4687
intro 4688
gen 4689
mp 354 707 4690
intro 4691
dne 4692
intro 4693
intro 4694
gen 4695
gen 4696
mp 359 4641 4697
intro 4698
* 17 51
+ 4700 1
= 4701 66
imp 4702 80
all 4703
imp 4704 80
= 25 4700
imp 4706 80
all 4707
imp 4708 80
* 108 51
= 109 4710
imp 4711 80
all 4712
imp 4713 80
+ 4710 1
= 4715 5
imp 4716 80
all 4717
imp 4718 80
imp 4719 117
imp 4714 4720
* 5 51
spec 3464 4722 3465
spec 4721 56 4723
= 5 4722
imp 272 117
spec 106 5 707
spec 4726 4722 4727
= 1 4700
spec 53 5 707
refl 4722
law 4731
subst 4729 4722 5 4730 4732
mp 4725 4728 4733
mp 4709 4724 4734
= 25 17
imp 4736 80
all 4737
imp 4738 80
= 4715 144
imp 4740 80
all 4741
imp 4742 80
imp 216 4743
imp 3520 4744
= 143 265
imp 4746 80
all 4747
imp 4748 80
imp 104 4749
imp 3524 4750
all 4751
= 2862 108
imp 4753 80
all 4754
imp 4755 80
= 2179 144
imp 4757 80
all 4758
imp 4759 80
imp 104 4760
imp 4756 4761
all 4762
all 4763
spec 153 5 707
spec 4764 5 4765
spec 4752 51 4766
spec 4745 1 4767
spec 88 5 707
mp 4739 4768 4769
mp 216 4770 707
mp 4705 4735 4771
intro 4772
gen 4773
gen 4774
mp 351 4699 4775
intro 4776
imp 288 80
imp 2174 300
imp 2326 4779
imp 2150 4780
imp 2202 270
imp 2190 4782
imp 637 4783
all 4784
imp 2228 2332
imp 2216 4786
imp 287 4787
all 4788
all 4789
spec 337 108 707
spec 4790 17 4791
spec 4785 5 4792
spec 4781 1 4793
imp 2396 80
= 2 108
imp 4796 80
all 4797
imp 4798 80
spec 1822 17 1823
spec 93 17 707
mp 4799 4800 4801
subst 187 0 17 707 1828
mp 288 707 4803
intro 4804
mp 4795 4802 4805
mp 287 4794 4806
mp 307 4807 707
mp 326 4808 707
mp 328 707 707
intro 4810
intro 4811
mp 330 4809 4812
intro 4813
dne 4814
mp 328 707 4815
intro 4816
+ 295 5
= 4818 1
mp 309 707 707
intro 4820
intro 4821
mp 325 707 4822
intro 4823
dne 4824
mp 288 4825 707
spec 3 1 707
= 4818 13
= 295 1
= 295 2241
refl 66
law 4831
subst 4830 17 0 707 4832
subst 4829 614 0 2005 4833
refl 327
law 4835
subst 4828 66 0 4834 4836
subst 4819 2 1 4827 4837
subst 4819 1 108 4826 4838
mp 328 707 4839
intro 4840
mp 4778 4817 4841
intro 4842
dne 4843
intro 4844
intro 4845
gen 4846
gen 4847
gen 4848
gen 4849
mp 344 4777 4850
intro 4851
mp 304 707 707
intro 4853
intro 4854
mp 306 707 4855
intro 4856
dne 4857
mp 287 4858 707
= 4818 123
imp 4860 80
imp 3361 4861
imp 4862 80
+ 428 17
= 4864 228
imp 4865 80
all 4866
imp 4867 80
imp 4868 80
imp 3361 4869
imp 4870 80
imp 254 4866
imp 4872 80
* 228 123
+ 4874 1
= 4875 667
imp 4876 80
imp 1506 4877
imp 4878 80
= 5 17
imp 4880 80
imp 3651 4881
+ 255 5
= 4883 228
imp 4884 80
imp 641 4885
imp 4886 80
+ 4874 17
= 4888 667
imp 4889 80
imp 1502 4890
imp 4891 80
= 4426 667
imp 4893 80
imp 1506 4894
imp 4895 80
= 123 5
imp 4897 273
imp 4898 80
imp 4896 4899
imp 4892 4900
* 667 228
+ 4902 108
= 4903 691
imp 4904 80
imp 1020 4905
imp 4906 80
+ 668 1
= 4908 691
imp 4909 80
imp 1526 4910
imp 4911 80
= 228 5
imp 4913 3652
imp 4914 80
imp 4912 4915
imp 4907 4916
all 4917
= 250 692
imp 4919 80
all 4920
imp 4921 80
* 691 667
+ 4923 17
= 4924 692
imp 4925 80
imp 4922 4926
imp 4927 80
= 757 692
imp 4929 80
imp 756 4930
imp 4931 80
= 667 5
imp 4933 273
imp 4934 80
imp 4932 4935
imp 4928 4936
all 4937
all 4938
= 250 775
imp 4940 80
all 4941
imp 4942 80
+ 1047 17
= 4944 775
imp 4945 80
imp 4943 4946
imp 4947 80
= 848 775
imp 4949 80
imp 779 4950
imp 4951 80
imp 4952 275
imp 4948 4953
all 4954
all 4955
all 4956
= 256 815
imp 4958 80
imp 254 4959
imp 4960 80
= 266 815
imp 4962 80
imp 264 4963
imp 4964 80
imp 4965 275
imp 4961 4966
all 4967
all 4968
all 4969
all 4970
spec 282 228 707
spec 4971 123 4972
spec 4957 108 4973
spec 4939 5 4974
spec 4918 1 4975
spec 4901 17 4976
mp 4887 4977 707
mp 4873 4978 707
mp 4880 707 707
intro 4980
intro 4981
mp 4882 4979 4982
intro 4983
dne 4984
subst 4879 5 17 4985 707
intro 4986
mp 254 707 707
mp 4865 4988 707
intro 4989
mp 4873 4987 4990
mp 260 707 4991
intro 4992
gen 4993
mp 4867 707 4994
intro 4995
dne 4996
intro 4997
mp 4868 707 707
intro 4999
intro 5000
mp 4870 707 5001
intro 5002
dne 5003
mp 4868 4998 5004
intro 5005
mp 3361 707 707
intro 5007
intro 5008
mp 4870 707 5009
intro 5010
dne 5011
mp 3361 5006 5012
intro 5013
= 5 123
imp 2145 5015
imp 2150 4871
imp 5017 80
imp 5016 5018
mp 5017 707 707
intro 5020
intro 5021
mp 5019 707 5022
intro 5023
dne 5024
mp 2150 5025 707
mp 4871 5014 5026
intro 5027
mp 297 707 707
intro 5029
intro 5030
mp 299 707 5031
intro 5032
dne 5033
mp 297 5028 5034
intro 5035
mp 294 707 707
intro 5037
intro 5038
mp 299 707 5039
intro 5040
dne 5041
mp 294 5036 5042
intro 5043
mp 300 5044 707
mp 4863 707 5045
intro 5046
gen 5047
mp 302 4859 5048
intro 5049
dne 5050
intro 5051
intro 5052
intro 5053
gen 5054
gen 5055
gen 5056
gen 5057
mp 338 4852 5058
intro 5059
= 228 189
imp 5061 80
all 5062
spec 217 123 707
= 212 249
imp 5065 80
all 5066
imp 5067 80
imp 3304 216
imp 2706 5069
spec 2406 164 2407
spec 5070 123 5071
spec 2410 17 2411
mp 4799 5073 4801
mp 5068 5072 5074
intro 4988
intro 5076
mp 259 707 5077
intro 5078
dne 5079
mp 254 5075 5080
mp 637 5064 5081
= 123 17
imp 271 80
imp 5083 5084
imp 5085 80
= 227 6
imp 5087 80
all 5088
imp 5089 80
* 189 123
+ 5091 108
= 5092 667
imp 5093 80
imp 5090 5094
imp 5095 80
* 189 17
+ 5097 5
= 5098 667
imp 5099 80
imp 169 5100
imp 5101 80
= 109 228
imp 5103 80
all 5104
imp 5105 80
= 2874 5
imp 5107 80
all 5108
imp 5109 80
= 8 667
imp 5111 80
all 5112
imp 5113 80
= 228 1
imp 5114 5115
imp 5110 5116
spec 210 123 707
spec 5117 17 5118
= 250 164
imp 5120 80
all 5121
imp 5122 80
* 6 108
+ 5124 17
= 5125 691
+ 55 123
= 5127 691
= 8 123
imp 5129 80
all 5130
imp 5131 80
imp 5128 5132
imp 5126 5133
imp 5123 5134
= 227 249
imp 5136 80
all 5137
imp 5138 80
* 164 5
+ 5140 108
= 5141 692
+ 2457 228
= 5143 692
imp 5144 200
imp 5142 5145
imp 5139 5146
all 5147
= 1160 226
imp 5149 80
all 5150
imp 5151 80
+ 2474 123
= 5153 775
+ 536 17
= 5155 775
imp 5156 200
imp 5154 5157
imp 5152 5158
all 5159
all 5160
= 235 815
= 238 815
imp 5163 200
imp 5162 5164
imp 233 5165
all 5166
all 5167
all 5168
= 235 1235
= 238 1235
imp 5171 200
imp 5170 5172
imp 233 5173
all 5174
all 5175
all 5176
all 5177
spec 247 667 707
spec 5178 1 5179
spec 5169 5 5180
spec 5161 108 5181
spec 5148 17 5182
spec 5135 123 5183
mp 169 5184 707
mp 5099 5185 707
mp 5093 5186 707
mp 4756 5119 5187
= 1160 164
imp 5189 80
all 5190
imp 5191 80
* 6 228
+ 5193 123
= 5194 691
+ 55 17
= 5196 691
imp 5197 5114
imp 5195 5198
imp 5192 5199
= 1180 249
imp 5201 80
all 5202
imp 5203 80
+ 5140 228
= 5205 692
+ 2457 108
= 5207 692
imp 5208 200
imp 5206 5209
imp 5204 5210
all 5211
= 1205 226
imp 5213 80
all 5214
imp 5215 80
+ 2474 667
= 5217 775
imp 5218 5157
imp 5216 5219
all 5220
all 5221
spec 5169 108 5180
spec 5222 5 5223
spec 5212 123 5224
spec 5200 17 5225
mp 5090 5226 707
mp 5093 5227 707
mp 5099 5228 707
mp 5106 5188 5229
mp 5083 707 5230
+ 5091 5
= 5092 5232
= 915 42
imp 5234 5083
= 2863 13
imp 5236 4913
all 5237
spec 46 108 707
spec 5238 5 5239
spec 5235 5091 5240
= 5194 1
= 691 1
= 5125 5196
refl 123
law 5245
subst 793 123 17 5230 5246
refl 5098
law 5248
subst 5244 17 123 5247 5249
= 1 5125
subst 5251 5098 667 707 5249
subst 5243 5098 5232 5250 5252
subst 5242 667 5232 5253 707
mp 5233 5241 5254
mp 271 5231 5255
intro 5256
intro 5257
mp 5099 707 707
intro 5259
intro 5260
mp 5101 707 5261
intro 5262
dne 5263
mp 5099 5258 5264
intro 5265
mp 169 707 707
intro 5267
intro 5268
mp 5101 707 5269
intro 5270
dne 5271
mp 169 5266 5272
intro 5273
+ 2245 17
= 5275 691
imp 5276 80
imp 2664 5277
imp 5278 80
subst 5279 228 189 707 707
mp 5102 5274 5280
intro 5281
mp 5093 707 707
intro 5283
intro 5284
mp 5095 707 5285
intro 5286
dne 5287
mp 5093 5282 5288
intro 5289
mp 5090 707 707
intro 5291
intro 5292
mp 5095 707 5293
intro 5294
dne 5295
mp 5090 5290 5296
intro 5297
= 1160 5
imp 5299 80
all 5300
imp 5301 80
+ 3939 123
= 5303 691
imp 5304 80
imp 5302 5305
imp 5306 80
subst 5307 228 189 707 707
mp 5096 5298 5308
mp 5086 707 5309
intro 5310
gen 5311
mp 5063 5082 5312
intro 5313
dne 5314
intro 5315
intro 5316
gen 5317
gen 5318
gen 5319
gen 5320
gen 5321
gen 5322
mp 283 5060 5323
intro 5324
* 229 17
+ 5326 123
s 5327
+ 5328 1
= 5329 5327
imp 5330 80
all 5331
imp 5332 80
spec 177 235 707
* 229 5
+ 5335 108
+ 5336 1
= 5337 5327
imp 5338 80
all 5339
imp 5340 80
= 5329 5336
imp 5342 80
all 5343
imp 5344 80
* 1179 108
+ 5346 228
s 5347
+ 5348 1
* 1179 17
+ 5350 123
= 5349 5351
imp 5352 80
all 5353
imp 5354 80
+ 5351 1
= 5356 5
imp 5357 80
all 5358
imp 5359 80
= 5349 5
imp 5361 80
all 5362
imp 5363 80
imp 5360 5364
imp 5355 5365
* 1204 123
+ 5367 667
s 5368
+ 5369 1
= 5370 17
imp 5371 80
all 5372
imp 5373 80
= 5370 5
imp 5375 80
all 5376
imp 5377 80
imp 104 5378
imp 5374 5379
all 5380
s 235
spec 121 5382 707
spec 5381 238 5383
spec 5366 235 5384
+ 5326 229
+ 5386 1
= 5387 5336
imp 5388 80
all 5389
imp 5390 80
= 5329 5386
imp 5392 80
all 5393
imp 5394 80
+ 5346 1179
= 5349 5396
imp 5397 80
all 5398
imp 5399 80
+ 5396 1
= 5401 5
imp 5402 80
all 5403
imp 5404 80
imp 5405 5364
imp 5400 5406
spec 5381 2726 5383
spec 5407 238 5408
+ 5326 226
+ 5410 1
= 5411 5386
imp 5412 80
all 5413
imp 5414 80
= 5329 5410
imp 5416 80
all 5417
imp 5418 80
+ 5346 229
= 5349 5420
imp 5421 80
all 5422
imp 5423 80
+ 5420 1
= 5425 5
imp 5426 80
all 5427
imp 5428 80
imp 5429 5364
imp 5424 5430
+ 234 249
spec 5381 5432 5383
spec 5431 2726 5433
= 5382 5432
= 5328 1
imp 5436 5364
spec 106 5382 707
spec 5437 5432 5438
= 1 5410
addS 234 108
law 5441
refl 5432
law 5443
subst 5440 5432 5382 5442 5444
mp 5435 5439 5445
mp 5419 5434 5446
+ 5326 1
= 5448 5326
imp 5449 80
all 5450
imp 5451 80
+ 5346 1
= 5453 5346
imp 5454 80
all 5455
imp 5456 80
+ 5346 5
= 5425 5458
imp 5459 80
all 5460
imp 5461 80
imp 5302 5462
imp 5457 5463
+ 5367 1
= 5465 5367
imp 5466 80
all 5467
imp 5468 80
+ 5367 17
+ 5470 1
+ 5367 5
= 5471 5472
imp 5473 80
all 5474
imp 5475 80
imp 104 5476
imp 5469 5477
all 5478
s 692
* 5480 228
+ 5481 1
= 5482 108
imp 5483 80
all 5484
imp 5485 80
+ 5481 17
+ 5487 1
= 5488 131
imp 5489 80
all 5490
imp 5491 80
imp 104 5492
imp 5486 5493
all 5494
all 5495
spec 140 234 707
spec 5496 234 5497
spec 5479 249 5498
spec 5464 226 5499
spec 88 234 707
mp 5452 5500 5501
mp 233 5502 707
mp 5415 5447 5503
mp 5395 5409 5504
+ 5335 1
= 5506 5336
imp 5507 80
all 5508
imp 5509 80
= 5387 5335
imp 5511 80
all 5512
imp 5513 80
= 5401 5350
imp 5515 80
all 5516
imp 5517 80
+ 5350 1
= 5519 5
imp 5520 80
all 5521
imp 5522 80
imp 5523 5405
imp 5518 5524
+ 5367 1204
+ 5526 1
= 5527 17
imp 5528 80
all 5529
imp 5530 80
= 5527 5
imp 5532 80
all 5533
imp 5534 80
imp 104 5535
imp 5531 5536
all 5537
spec 121 2726 707
spec 5538 237 5539
spec 5525 238 5540
* 229 164
+ 5542 1
= 5543 5335
imp 5544 80
all 5545
imp 5546 80
= 5387 5542
imp 5548 80
all 5549
imp 5550 80
* 1179 249
= 5401 5552
imp 5553 80
all 5554
imp 5555 80
+ 5552 1
= 5557 5
imp 5558 80
all 5559
imp 5560 80
imp 5561 5405
imp 5556 5562
spec 5538 2722 5539
spec 5563 237 5564
= 2726 2722
= 5386 1
imp 5567 5405
spec 106 2726 707
spec 5568 2722 5569
= 1 5542
mulS 226 5
law 5572
refl 2722
law 5574
subst 5571 2722 2726 5573 5575
mp 5566 5570 5576
mp 5551 5565 5577
= 1160 229
imp 5579 80
all 5580
imp 5581 80
= 1180 1179
imp 5583 80
all 5584
imp 5585 80
* 1179 5
= 5557 5587
imp 5588 80
all 5589
imp 5590 80
imp 2664 5591
imp 5586 5592
= 1205 1204
imp 5594 80
all 5595
imp 5596 80
* 1204 17
+ 5598 1
* 1204 5
= 5599 5600
imp 5601 80
all 5602
imp 5603 80
imp 104 5604
imp 5597 5605
all 5606
+ 5480 1
= 5608 108
imp 5609 80
all 5610
imp 5611 80
* 5480 17
+ 5613 1
= 5614 144
imp 5615 80
all 5616
imp 5617 80
imp 104 5618
imp 5612 5619
all 5620
all 5621
spec 153 226 707
spec 5622 226 5623
spec 5607 6 5624
spec 5593 1 5625
spec 88 226 707
mp 5582 5626 5627
mp 182 5628 707
mp 5547 5578 5629
mp 5514 5541 5630
= 238 238
spec 5508 17 707
refl 238
law 5634
mp 5632 5633 5635
intro 5636
mp 5510 5631 5637
mp 5391 5505 5638
mp 5345 5385 5639
= 238 235
= 5336 1
imp 5642 5360
spec 106 238 707
spec 5643 235 5644
= 1 5327
refl 235
law 5647
subst 5646 235 228 707 5648
subst 5642 228 235 5649 707
mp 5641 5645 5650
mp 5341 5640 5651
mp 5333 5334 5652
intro 5653
imp 200 80
spec 224 1 707
spec 223 5 5656
mp 5655 5657 707
mp 182 5654 5658
intro 5659
dne 5660
intro 5661
intro 5662
intro 5663
gen 5664
gen 5665
gen 5666
gen 5667
gen 5668
gen 5669
mp 248 5325 5670
intro 5671
imp 1858 80
spec 206 1 707
spec 205 5 5674
mp 200 5675 4536
spec 4726 1 4727
subst 1858 1 5 707 1867
mp 100 5677 5678
mp 104 707 5679
intro 5680
mp 5673 5676 5681
intro 5682
gen 5683
gen 5684
mp 225 5672 5685
intro 5686
spec 194 1 707
mp 188 5688 2380
intro 5689
gen 5690
mp 218 5687 5691
intro 5692
spec 3307 1 3308
spec 3370 5 5694
imp 273 2664
imp 117 5696
spec 206 5 707
spec 5697 1 5698
mp 104 5699 707
mp 183 5700 707
mp 182 5695 5701
mp 200 5702 707
mp 3395 3396 5703
intro 5704
dne 5705
intro 5706
intro 5707
gen 5708
gen 5709
mp 211 5693 5710
intro 5711
mp 188 5688 707
= 227 108
imp 5714 80
all 5715
imp 5716 80
spec 5715 1 707
+ 226 5
= 5719 1
= 1 129
refl 131
law 5722
subst 5721 131 17 707 5723
subst 308 17 131 5724 2424
= 5719 124
+ 51 2919
+ 108 189
+ 123 6
= 1 5729
= 5729 1
+ 108 212
+ 51 5
+ 123 5733
= 5734 1
+ 51 109
+ 51 3529
= 5737 212
spec 916 1 917
refl 5736
law 5740
subst 5738 109 2919 5739 5741
+ 123 212
+ 51 124
= 5743 5744
+ 228 8
+ 5 2862
= 5746 5747
all 5748
spec 34 108 707
spec 5749 51 5750
spec 5745 1 5751
subst 5735 5736 5727 5742 5752
= 5729 124
= 6 1
+ 1 51
spec 15 1 707
spec 14 51 5757
+ 5 51
= 1 5759
= 5759 1
+ 1 0
s 5762
s 3777
= 5764 189
add0 1
law 5766
refl 5763
law 5768
subst 5765 5762 1 5767 5769
addS 1 0
law 5771
subst 5761 5763 189 5770 5772
refl 5756
law 5774
subst 5760 5756 189 5773 5775
subst 5755 5756 212 5758 5776
refl 5728
law 5778
subst 5754 189 212 5777 5779
subst 5731 5732 5727 5753 5780
subst 5730 5728 5727 5781 5779
+ 51 108
+ 5783 1
+ 51 123
+ 5785 5
= 5786 1
+ 5785 1
= 5788 5744
+ 5733 1
+ 51 8
= 5790 5791
all 5792
spec 23 51 707
spec 5793 108 5794
spec 5789 1 5795
subst 5787 5736 5727 5742 5796
= 5719 13
= 226 1
+ 108 51
spec 916 51 917
+ 123 51
= 1 5802
= 5802 1
s 2001
s 3812
= 5806 189
refl 5805
law 5808
subst 5807 2001 108 2003 5809
addS 108 0
law 5811
subst 5804 5805 249 5810 5812
refl 5800
law 5814
subst 5803 5800 249 5813 5815
subst 5799 5800 5783 5801 5816
refl 250
law 5818
subst 5798 249 5783 5817 5819
subst 5720 5784 5727 5797 5820
subst 5720 5727 5728 5782 5821
subst 5726 189 5 2452 5822
subst 5720 131 17 5725 5823
mp 3365 5718 5824
intro 5825
mp 5717 707 5826
intro 5827
gen 5828
mp 192 5713 5829
intro 5830
dne 5831
mp 3368 707 5832
intro 5833
= 108 109
subst 5835 0 1 2378 3664
subst 3651 25 5 707 5836
mp 37 707 5837
intro 5838
dne 5839
mp 3368 707 5840
intro 5841
mp 188 5834 5842
intro 5843
dne 5844
mp 3368 707 5845
intro 5846
gen 5847
mp 103 707 5848
intro 5849
dne 5850
intro 5851
intro 5852
gen 5853
gen 5854
mp 207 5712 5855
intro 5856
imp 182 80
= 8 164
imp 5859 80
all 5860
imp 5861 80
imp 5858 5862
all 5863
imp 202 5864
all 5865
imp 93 80
imp 5867 363
all 5868
ind 202
mp 93 707 2294
intro 5871
dne 5872
intro 5873
gen 5874
mp 5869 5870 5875
= 25 249
imp 5877 80
all 5878
imp 5879 80
= 8 226
imp 5881 80
all 5882
imp 5883 80
spec 171 1 707
spec 170 17 5885
imp 3294 80
imp 5887 5132
spec 5888 1 707
imp 3294 5090
spec 171 17 707
spec 5890 1 5891
mp 117 5892 707
subst 3304 189 5 2452 5893
mp 3368 707 5894
intro 5895
mp 3431 5889 5896
mp 3259 5886 5897
subst 5884 189 5 2452 5898
mp 5880 707 5899
intro 5900
gen 5901
mp 192 5713 5902
intro 5903
dne 5904
mp 5862 707 5905
intro 5906
= 8 249
imp 5908 80
all 5909
imp 5910 80
spec 93 6 707
subst 5911 0 1 2378 5912
mp 5862 707 5913
intro 5914
mp 188 5907 5915
intro 5916
dne 5917
intro 5918
gen 5919
intro 5920
gen 5921
mp 5866 5876 5922
mp 203 5857 5923
intro 5924
= 189 0
imp 5926 80
= 6 189
imp 5928 80
all 5929
imp 5930 80
imp 5927 5931
imp 194 5932
all 5933
imp 2357 80
= 0 189
imp 5936 80
all 5937
imp 5938 80
imp 5935 5939
ind 194
mp 2357 707 1828
intro 5942
dne 5943
intro 5944
mp 5940 5941 5945
= 189 189
spec 5929 1 707
refl 189
law 5949
mp 5947 5948 5950
intro 5951
intro 5952
intro 5953
gen 5954
mp 5934 5946 5955
mp 195 5925 5956
intro 5957
mp 182 5695 707
spec 106 1 707
spec 105 5 5960
mp 1858 5961 1971
mp 200 5959 5962
mp 3395 3396 5963
intro 5964
intro 5965
gen 5966
gen 5967
mp 186 5958 5968
intro 5969
nz 1
law 5971
+ 5 189
= 5973 3777
+ 1 6
= 5975 5762
= 6 0
imp 5976 5977
+ 1 164
= 5979 13
= 164 5
imp 5980 5981
all 5982
spec 46 189 707
spec 5983 0 5984
spec 5978 5 5985
+ 17 6
= 5987 1
+ 164 5
= 5989 1
subst 5990 5 3777 3783 707
+ 51 13
= 1 5989
+ 51 17
+ 5994 5
= 5995 1
+ 51 18
= 5997 212
refl 5791
law 5999
subst 5998 8 13 4289 6000
+ 5994 1
+ 51 25
= 6002 6003
spec 5793 5 5794
spec 6004 1 6005
subst 5996 5791 5992 6001 6006
= 5989 13
spec 2254 51 2255
+ 17 51
= 1 6010
= 6010 1
s 1990
= 6013 189
refl 5764
law 6015
subst 6014 3777 5 3780 6016
addS 5 0
law 6018
subst 6012 5764 6 6017 6019
refl 5759
law 6021
subst 6011 5759 6 6020 6022
subst 2665 5759 5733 6009 6023
refl 7
law 6025
subst 6008 6 5733 6024 6026
subst 5990 5790 5992 6007 6027
subst 5993 7 5992 6028 6026
+ 5 212
+ 17 5733
= 6031 1
+ 17 212
= 6033 6003
+ 108 8
+ 5 109
= 6035 6036
all 6037
spec 34 5 707
spec 6038 51 6039
spec 6034 1 6040
subst 6032 5791 5992 6001 6041
= 5987 25
refl 5973
law 6044
subst 6043 189 212 5777 6045
subst 5988 6030 5992 6042 6046
subst 5988 5992 7 6029 6047
subst 5988 7 3777 5991 6048
mp 5974 5986 6049
mp 5926 5972 6050
mp 80 707 6051
intro 6052
gen 6053
mp 175 707 6054
intro 6055
dne 6056
intro 6057
gen 6058
mp 178 5970 6059
intro 6060
spec 5121 1 707
+ 249 5
= 6063 189
subst 578 5 25 3637 1970
= 6063 1
+ 51 42
s 25
s 131
= 1 6069
= 6069 1
+ 42 51
+ 485 51
= 6073 1
+ 1 5994
= 6030 5791
spec 34 1 707
spec 33 51 6077
spec 6076 17 6078
+ 1 6010
+ 5 5800
= 6081 8
spec 2920 51 2921
refl 6080
law 6084
subst 6082 6010 5994 6083 6085
= 3397 6036
spec 23 1 707
spec 22 17 6088
spec 6087 51 6089
subst 6074 6080 6075 6086 6090
subst 6074 6075 6067 6079 6091
s 42
= 1 6073
+ 42 0
s 6095
+ 485 0
s 6097
= 6098 189
add0 42
law 6100
refl 6096
law 6102
subst 6099 6095 42 6101 6103
addS 42 0
law 6105
subst 6074 6096 6093 6104 6106
refl 6072
law 6108
subst 6094 6072 6093 6107 6109
= 6069 189
refl 6068
law 6112
subst 6111 25 42 2922 6113
subst 6071 6093 6072 6110 6114
subst 6071 6072 6067 6092 6115
subst 6070 6068 6067 6116 6113
+ 5783 5
= 6118 1
+ 51 131
= 6120 212
refl 6003
law 6122
subst 6121 25 42 2922 6123
= 5784 5736
spec 5793 17 5794
spec 6125 1 6126
subst 6119 6003 6067 6124 6127
= 6063 13
= 249 1
= 1 5800
= 5800 1
= 5805 189
refl 6013
law 6134
subst 6133 1990 17 1992 6135
addS 17 0
law 6137
subst 6132 6013 164 6136 6138
refl 6010
law 6140
subst 6131 6010 164 6139 6141
subst 6130 6010 5994 6083 6142
refl 165
law 6144
subst 6129 164 5994 6143 6145
subst 6066 6002 6067 6128 6146
subst 6066 6067 6068 6117 6147
subst 6064 25 5 6065 6148
mp 166 6062 6149
intro 6150
mp 5123 707 6151
intro 6152
gen 6153
mp 103 707 6154
intro 6155
dne 6156
intro 6157
gen 6158
gen 6159
mp 172 6061 6160
intro 6161
spec 126 1 707
+ 109 5
= 6164 18
= 3971 109
= 3529 108
imp 6166 6167
= 3541 8
= 3540 5
imp 6169 6170
all 6171
spec 40 109 707
spec 6172 17 6173
spec 6168 5 6174
+ 3529 17
= 6176 1
+ 1 485
+ 129 5
= 1 6179
= 6179 1
+ 400 5
= 6182 1
+ 5 2919
spec 6038 1 6039
spec 32 108 6185
+ 17 3529
= 6187 25
refl 6036
law 6189
subst 6188 109 2919 5739 6190
+ 17 124
= 3406 6192
= 155 6035
all 6194
spec 23 5 707
spec 6195 108 6196
spec 6193 1 6197
subst 6183 6036 6184 6191 6198
subst 6183 6184 6178 6186 6199
= 6179 13
refl 155
law 6202
subst 6201 131 485 3209 6203
subst 6181 3397 6178 6200 6204
subst 6180 155 6178 6205 6203
+ 2919 5
+ 3264 17
= 6208 1
+ 1 131
+ 5 129
= 6211 8
refl 6210
law 6213
subst 6212 131 485 3209 6214
+ 3264 1
= 6216 3954
spec 22 108 6088
spec 6217 5 6218
subst 6209 6210 6178 6215 6219
= 6176 42
refl 6164
law 6222
subst 6221 109 2919 5739 6223
subst 6177 6207 6178 6220 6224
subst 6177 6178 155 6206 6225
subst 6177 155 18 707 6226
mp 6165 6175 6227
mp 110 6163 6228
intro 6229
mp 128 707 6230
intro 6231
gen 6232
mp 158 707 6233
intro 6234
dne 6235
intro 6236
gen 6237
gen 6238
gen 6239
mp 163 6162 6240
intro 6241
* 228 108
+ 6243 1
= 6244 142
imp 6245 80
all 6246
imp 6247 80
* 667 123
+ 6249 1
= 6250 6243
imp 6251 80
all 6252
imp 6253 80
* 5 108
+ 6255 428
+ 6243 6256
= 6257 142
spec 6252 6256 707
* 17 123
+ 6260 61
+ 6249 6261
= 6262 2245
= 1 3554
refl 3542
law 6265
subst 6264 3542 123 707 6266
subst 793 123 3542 6267 5246
* 3554 5
+ 6260 6269
+ 6249 6270
* 3554 1
= 6271 6272
= 1 3529
refl 109
law 6275
subst 6274 109 17 707 6276
subst 308 17 109 6277 2424
= 6271 1
* 108 228
+ 6255 6280
+ 3939 6281
+ 61 6282
* 3542 109
* 3554 3529
= 1 6285
= 6285 1
* 3271 2919
+ 17 667
* 6289 3264
= 6290 1
+ 61 6255
+ 3939 6280
+ 6292 6293
* 5 17
+ 6295 6260
* 123 667
+ 898 6297
+ 6296 6298
= 6299 1
+ 6255 6293
+ 61 6301
+ 6260 6298
+ 6295 6303
+ 6295 1
= 6304 6305
+ 6260 3949
+ 6260 1
+ 898 6308
= 6307 6309
+ 6280 8
+ 6280 1
+ 5 6312
= 6311 6313
all 6314
spec 34 6255 707
spec 6315 3939 6316
spec 6310 6280 6317
refl 6302
law 6319
subst 6306 6301 6282 6318 6320
+ 6296 1
+ 6295 6308
= 6322 6323
* 17 108
+ 6325 5
+ 6326 1
+ 6325 8
= 6327 6328
all 6329
spec 23 61 707
spec 6330 6255 6331
spec 6324 6293 6332
subst 6300 6302 6283 6321 6333
* 5 2919
* 228 2919
+ 6335 6336
* 17 3264
* 667 3264
+ 6338 6339
= 6340 1
+ 6292 6336
+ 6296 6339
= 6343 6322
= 6339 1
+ 404 6243
+ 668 6249
= 6347 1
+ 3939 6243
+ 898 6249
= 6350 3949
spec 3980 108 3981
refl 6349
law 6353
subst 6351 6243 6280 6352 6354
+ 1 6249
= 6347 6356
refl 6346
law 6358
subst 6357 404 3939 3982 6359
subst 6348 6349 6293 6355 6360
* 667 8
+ 668 670
= 6362 6363
spec 4586 1 4587
spec 6364 108 6365
subst 6345 6346 6293 6361 6366
refl 6342
law 6368
subst 6344 6336 6293 6367 6369
+ 1 6339
= 6340 6371
= 6338 1
+ 56 6255
+ 66 6260
+ 1 6260
= 6375 6376
= 67 2241
spec 63 5 707
spec 6378 1 6379
refl 6374
law 6381
subst 6377 56 61 6380 6382
* 108 8
+ 144 314
= 6384 6385
all 6386
spec 71 5 707
spec 6387 1 6388
spec 69 108 6389
subst 6373 6374 6292 6383 6390
refl 6337
law 6392
subst 6372 6335 6292 6391 6393
subst 6341 6342 6294 6370 6394
* 6289 1
+ 67 670
= 6396 6397
* 131 1
+ 314 56
= 6399 6400
all 6401
spec 77 5 707
spec 6402 228 6403
spec 6398 2919 6404
subst 6291 6337 6294 6395 6405
subst 6291 6294 6283 6334 6406
* 3271 109
* 6289 3529
= 6409 6396
refl 6408
law 6411
subst 6410 109 2919 5739 6412
* 1 3529
= 6285 6414
spec 2990 5 2991
refl 6284
law 6417
subst 6415 3542 3271 6416 6418
subst 6287 6408 6288 6413 6419
subst 6287 6288 6283 6407 6420
subst 6286 6284 6283 6421 6418
+ 3939 6255
+ 61 6423
+ 6280 6424
+ 898 6260
+ 6295 6426
+ 6297 6427
= 6428 1
+ 6280 6423
+ 61 6430
+ 6297 6426
+ 6295 6432
= 6433 6305
= 6432 1
+ 6280 6255
+ 3939 6436
+ 6297 6260
+ 898 6438
= 6439 3949
+ 6297 1
+ 1 6297
= 6441 6442
spec 15 6280 707
spec 6443 6255 6444
refl 6437
law 6446
subst 6440 6436 6281 6445 6447
+ 6297 3949
+ 898 6441
= 6449 6450
* 228 691
+ 6452 8
+ 6452 1
+ 5 6454
= 6453 6455
all 6456
spec 34 6280 707
spec 6457 3939 6458
spec 6451 6255 6459
subst 6435 6437 6282 6448 6460
refl 6431
law 6462
subst 6434 6430 6282 6461 6463
+ 6297 6305
+ 6295 6441
= 6465 6466
spec 6457 61 6458
spec 6467 6423 6468
subst 6429 6431 6283 6464 6469
* 3542 1
+ 6255 6471
+ 6280 6472
+ 6297 6270
= 6474 6441
= 6270 1
+ 61 3939
+ 6255 6477
+ 6295 898
+ 6260 6479
= 6480 1
+ 6255 3939
+ 61 6482
+ 6260 898
+ 6295 6484
= 6485 6305
= 6308 6376
spec 15 6255 707
spec 6487 3939 6488
refl 6483
law 6490
subst 6486 6482 6423 6489 6491
+ 6260 6305
= 6493 6323
spec 6315 61 6316
spec 6494 3939 6495
subst 6481 6483 6424 6492 6496
= 6270 6308
= 6269 1
* 3271 1
* 6289 5
= 6501 1
+ 56 404
+ 66 668
= 6504 1
+ 61 404
+ 6295 668
= 6507 6305
refl 6506
law 6509
subst 6508 404 3939 3982 6510
= 6504 4556
refl 6503
law 6513
subst 6512 56 61 6380 6514
subst 6505 6506 6477 6511 6515
spec 6398 1 6404
subst 6502 6503 6477 6516 6517
= 6269 61
refl 6471
law 6520
subst 6519 3542 3271 6416 6521
subst 6499 6500 6477 6518 6522
refl 6472
law 6524
subst 6498 6471 6477 6523 6525
subst 6476 6478 6424 6497 6526
refl 6473
law 6528
subst 6475 6472 6424 6527 6529
+ 1 6270
= 6271 6531
+ 6243 6472
refl 6533
law 6534
subst 6532 6243 6280 6352 6535
subst 6279 6473 6425 6530 6536
subst 6279 6425 6283 6470 6537
subst 6279 6283 6284 6422 6538
subst 6273 109 17 6278 6539
subst 6263 3542 123 6268 6540
mp 6258 6259 6541
intro 6542
mp 6254 707 6543
intro 6544
gen 6545
mp 112 707 6546
intro 6547
dne 6548
mp 6248 707 6549
intro 6550
gen 6551
mp 127 707 6552
intro 6553
dne 6554
intro 6555
intro 6556
gen 6557
gen 6558
gen 6559
gen 6560
mp 154 6242 6561
intro 6562
+ 228 108
+ 6564 1
= 6565 129
imp 6566 80
all 6567
imp 6568 80
+ 667 123
+ 6570 1
= 6571 6564
imp 6572 80
all 6573
imp 6574 80
+ 6564 8
= 6576 129
spec 6573 8 707
+ 6570 18
= 6579 2919
= 6579 3555
= 6579 1
+ 5 3903
+ 1 6583
+ 3542 109
+ 3554 3529
= 1 6586
= 6586 1
+ 3271 2919
+ 6289 3264
= 6590 1
+ 1 3903
+ 5 6592
spec 32 3903 6185
+ 228 2919
+ 5 6595
+ 667 3264
+ 17 6597
= 6598 25
= 6597 1
+ 1 6564
+ 5 6570
= 6602 8
spec 2990 108 2991
refl 6601
law 6605
subst 6603 6564 3903 6604 6606
+ 691 8
+ 5 3119
= 6608 6609
all 6610
spec 34 228 707
spec 6611 1 6612
spec 2876 108 6613
subst 6600 6601 6592 6607 6614
refl 6596
law 6616
subst 6599 6595 6592 6615 6617
+ 6289 1
+ 17 2874
= 6619 6620
spec 6195 228 6196
spec 6621 2919 6622
subst 6591 6596 6593 6618 6623
subst 6591 6593 6584 6594 6624
+ 3271 109
+ 6289 3529
= 6627 6619
refl 6626
law 6629
subst 6628 109 2919 5739 6630
+ 1 3529
= 6586 6632
refl 6585
law 6634
subst 6633 3542 3271 6416 6635
subst 6588 6626 6589 6631 6636
subst 6588 6589 6584 6625 6637
subst 6587 6585 6584 6638 6635
+ 3903 13
+ 3913 3364
= 6641 1
+ 1 3271
+ 108 6643
+ 5 6289
+ 123 6645
= 6646 1
+ 108 3271
+ 1 6648
+ 123 6289
+ 5 6650
= 6651 8
+ 123 25
= 6653 6192
spec 5749 5 5750
spec 6654 228 6655
refl 6649
law 6657
subst 6652 6648 6583 6656 6658
spec 5749 1 5750
spec 3955 3271 6660
subst 6647 6649 6584 6659 6661
+ 228 13
+ 108 6663
+ 667 3364
+ 123 6665
= 6666 124
= 6665 1
+ 1 3542
+ 5 3554
= 6670 8
refl 6669
law 6672
subst 6671 3542 3271 6416 6673
spec 2876 5 6613
subst 6668 6669 6643 6674 6675
refl 6664
law 6677
subst 6667 6663 6643 6676 6678
+ 3913 1
+ 123 2874
= 6680 6681
= 4334 5746
all 6683
spec 23 108 707
spec 6684 228 6685
spec 6682 13 6686
subst 6642 6664 6644 6679 6687
subst 6642 6644 6584 6662 6688
+ 3903 8
+ 3913 18
= 6691 6680
refl 6690
law 6693
subst 6692 8 13 4289 6694
+ 1 18
= 6579 6696
refl 6576
law 6698
subst 6697 6564 3903 6604 6699
subst 6582 6690 6640 6695 6700
subst 6582 6640 6584 6689 6701
subst 6582 6584 6585 6639 6702
subst 6581 109 17 6278 6703
subst 6580 3542 123 6268 6704
mp 6577 6578 6705
intro 6706
mp 6575 707 6707
intro 6708
gen 6709
mp 112 707 6710
intro 6711
dne 6712
mp 6569 707 6713
intro 6714
gen 6715
mp 127 707 6716
intro 6717
dne 6718
intro 6719
intro 6720
gen 6721
gen 6722
gen 6723
gen 6724
mp 141 6563 6725
intro 6726
= 3953 17
spec 4754 8 707
+ 228 18
= 6730 1
= 6730 13
= 1 3540
refl 3529
law 6734
subst 6733 3529 108 707 6735
refl 108
law 6737
subst 1619 108 3529 6736 6738
+ 1 3264
+ 3540 5
= 1 6741
= 6741 1
+ 3418 5
= 6744 1
+ 5 915
spec 32 123 6185
+ 17 3542
= 6748 25
spec 2864 1 2865
refl 3954
law 6751
subst 6749 124 915 6750 6752
+ 17 2862
= 3419 6754
spec 6195 123 6196
spec 6755 1 6756
subst 6745 3954 6746 6753 6757
subst 6745 6746 6740 6747 6758
= 6741 13
spec 2864 5 2865
refl 3971
law 6762
subst 6760 3529 3264 6761 6763
subst 6743 6216 6740 6759 6764
subst 6742 3971 6740 6765 6763
+ 123 13
+ 228 3364
= 6768 1
+ 5 3540
= 6770 8
refl 6632
law 6772
subst 6771 3529 3264 6761 6773
spec 2877 1 2878
spec 5748 5 6775
subst 6769 6632 6740 6774 6776
= 6730 2862
refl 3953
law 6779
subst 6778 8 13 4289 6780
subst 6731 6767 6740 6777 6781
subst 6731 6740 3971 6766 6782
subst 6732 3529 108 6739 6783
subst 6731 109 17 6278 6784
mp 6728 6729 6785
intro 6786
mp 4756 707 6787
intro 6788
gen 6789
mp 112 707 6790
intro 6791
dne 6792
mp 3461 707 6793
intro 6794
gen 6795
mp 112 707 6796
intro 6797
dne 6798
intro 6799
intro 6800
gen 6801
gen 6802
gen 6803
mp 122 6727 6804
intro 6805
= 3777 1
spec 102 0 707
= 1990 1
subst 6809 5 1 707 3780
mp 6807 6808 6810
intro 6811
intro 6812
gen 6813
gen 6814
mp 107 6806 6815
intro 6816
= 5756 189
spec 96 51 707
= 1 6
subst 6820 189 212 5777 5950
subst 5761 212 189 6821 5758
mp 6818 6819 6822
intro 6823
gen 6824
mp 99 6817 6825
intro 6826
spec 91 1 707
mp 3 6828 4827
intro 6829
gen 6830
mp 94 6827 6831
intro 6832
= 5762 1
spec 86 0 707
mp 6834 6835 5767
intro 6836
gen 6837
mp 89 6833 6838
intro 6839
* 1 0
= 6841 0
spec 81 0 707
mul0 1
law 6844
mp 6842 6843 6845
intro 6846
gen 6847
mp 84 6840 6848
intro 6849
* 458 5
= 6851 1
* 1 18
* 5 458
= 6854 1
+ 2241 61
+ 6255 6295
= 6857 1
+ 67 61
+ 144 6295
= 6860 2075
spec 63 1 707
spec 62 5 6862
refl 6859
law 6864
subst 6861 61 56 6863 6865
+ 1 6295
= 6857 6867
spec 62 17 6862
refl 6856
law 6870
subst 6868 2241 67 6869 6871
subst 6858 6859 74 6866 6872
* 5 109
+ 6255 56
= 6874 6875
spec 71 1 707
spec 70 17 6877
spec 6876 5 6878
subst 6855 6856 74 6873 6879
* 458 1
* 1 458
= 6881 6882
spec 63 18 707
spec 6883 1 6884
subst 6852 6853 74 6880 6885
gen 6886
gen 6887
gen 6888
mp 78 6850 6889
intro 6890
* 17 5973
* 17 189
+ 66 6893
= 6892 6894
imp 69 6895
all 6896
* 5 5762
+ 56 2060
= 6898 6899
ind 69
* 17 3777
= 6902 1
= 66 1
+ 56 0
+ 66 0
= 6906 327
= 1 2052
mul0 5
law 6909
refl 2060
law 6911
subst 6908 2060 0 6910 6912
refl 6905
law 6914
subst 6907 0 2060 6913 6915
= 1 6906
add0 56
law 6918
subst 6917 6905 56 6919 6915
subst 6904 6905 6899 6916 6920
= 6902 67
refl 6898
law 6923
subst 6922 5762 1 5767 6924
subst 6903 56 6899 6921 6925
mp 6900 6901 6926
* 108 5987
= 6928 1
* 17 9
s 18
* 108 6931
= 6932 1
+ 65 17
* 108 18
+ 6935 108
= 6936 1
+ 68 17
+ 295 144
+ 6939 108
= 6940 1
+ 67 17
+ 66 6942
+ 144 108
+ 295 6944
= 6945 296
* 108 6
= 1 6947
mulS 17 1
law 6949
refl 6893
law 6951
subst 6948 6893 6942 6950 6952
refl 6943
law 6954
subst 6946 6942 6893 6953 6955
+ 6939 1
+ 295 2075
= 6957 6958
+ 4883 1
+ 255 8
= 6960 6961
all 6962
spec 23 66 707
spec 6963 67 6964
spec 6959 17 6965
subst 6941 6943 6894 6956 6966
= 6936 2919
refl 6934
law 6969
subst 6968 65 68 707 6970
subst 6937 6938 6894 6967 6971
mulS 17 8
law 6973
subst 6933 6934 6894 6972 6974
= 6928 314
addS 5 1
law 6977
refl 6892
law 6979
subst 6976 5973 9 6978 6980
subst 6929 6930 6894 6975 6981
intro 6982
gen 6983
mp 6897 6927 6984
gen 6985
gen 6986
mp 72 6891 6987
intro 6988
* 5 189
* 189 5
= 6990 6991
imp 62 6992
all 6993
= 6841 48
ind 62
= 2060 1
= 1 614
refl 48
law 6999
subst 6998 48 0 1994 7000
subst 6997 0 48 7001 6845
mp 6995 6996 7002
* 17 6
= 7004 1
+ 56 5
+ 66 17
= 7007 1
+ 61 5
* 6 17
= 1 7010
spec 59 1 707
spec 58 5 7012
refl 6991
law 7014
subst 7011 6991 7009 7013 7015
= 7007 42
refl 7006
law 7018
subst 7017 56 61 707 7019
subst 7008 7009 6991 7016 7020
mulS 5 1
law 7022
subst 7005 7006 6991 7021 7023
intro 7024
gen 7025
mp 6994 7003 7026
gen 7027
mp 64 6989 7028
intro 7029
* 6 189
+ 6990 189
= 7031 7032
imp 58 7033
all 7034
+ 6841 0
= 2592 7036
ind 58
= 2596 1
+ 2060 0
= 1 7040
add0 6841
law 7042
refl 7036
law 7044
subst 7041 7036 6841 7043 7045
= 1 2060
refl 6841
law 7048
subst 7047 6841 0 6845 7049
subst 1819 6841 7036 7046 7050
subst 7039 0 7036 7051 2600
mp 7037 7038 7052
* 164 6
= 7054 1
+ 5140 164
= 7056 1
+ 57 6
+ 66 5
+ 7059 164
= 7060 1
+ 57 5
s 7062
+ 7059 17
s 7064
= 7065 1
+ 7006 1
s 7067
+ 7007 5
s 7069
= 7070 1
+ 7006 189
+ 7007 6
= 7073 5975
= 1 7004
refl 6990
law 7076
subst 7075 6990 7006 7023 7077
refl 7072
law 7079
subst 7074 7006 6990 7078 7080
= 1 7073
addS 7006 1
law 7083
subst 7082 7072 7068 7084 7080
subst 7071 7072 7032 7081 7085
= 7065 189
+ 7059 1
+ 327 5
= 7088 7089
+ 4818 1
+ 296 5
= 7091 7092
all 7093
spec 29 56 707
spec 7094 1 7095
spec 7090 5 7096
refl 7063
law 7098
subst 7087 7062 7067 7097 7099
subst 7066 7068 7032 7086 7100
addS 57 5
law 7102
subst 7061 7063 7032 7101 7103
= 7056 5979
subst 7105 55 57 707 2741
subst 7057 7058 7032 7104 7106
mulS 6 1
law 7108
subst 7055 2739 7032 7107 7109
intro 7110
gen 7111
mp 7035 7053 7112
gen 7113
mp 60 7030 7114
intro 7115
= 4722 1
+ 6841 1
+ 2060 5
= 7119 1
= 7119 13
refl 7118
law 7122
subst 7121 6841 0 6845 7123
subst 7120 2 1 4827 7124
mulS 1 0
law 7126
subst 7117 7118 1 7125 7127
gen 7128
mp 54 7116 7129
intro 7130
* 0 189
= 7132 0
imp 49 7133
all 7134
* 0 0
= 7136 0
ind 49
mul0 0
law 7139
mp 7137 7138 7140
* 0 6
= 7142 1
+ 48 0
+ 614 0
= 7145 1
add0 48
law 7147
subst 7146 48 0 707 7148
mulS 0 1
law 7150
subst 7143 7144 0 7149 7151
intro 7152
gen 7153
mp 7135 7141 7154
mp 50 7131 7155
intro 7156
= 109 25
imp 7158 702
= 124 8
imp 7160 4897
all 7161
spec 40 17 707
spec 7162 5 7163
spec 7159 1 7164
= 485 1
spec 14 5 5757
subst 7166 13 8 7167 707
subst 3644 42 8 7168 2922
mp 36 7165 7169
intro 7170
gen 7171
gen 7172
gen 7173
mp 47 7157 7174
intro 7175
+ 17 189
= 7177 5973
imp 7178 37
imp 38 7179
all 7180
= 3777 5762
imp 7182 100
ind 38
subst 6809 5762 1 5767 707
subst 272 3777 1 7185 3783
intro 7186
mp 7183 7184 7187
= 6068 9
inj 25 8
law 7190
+ 108 6
= 7192 1
subst 7193 5973 9 6978 707
= 1 7192
addS 17 1
law 7196
refl 7177
law 7198
subst 7195 7177 6068 7197 7199
subst 6071 7177 9 7194 7200
mp 7189 7191 7201
mp 36 707 7202
intro 7203
intro 7204
gen 7205
mp 7181 7188 7206
gen 7207
gen 7208
mp 41 7176 7209
intro 7210
+ 108 18
= 7212 1
+ 458 5
= 7214 1
+ 3364 1
+ 17 109
= 475 7217
spec 6195 17 6196
spec 7218 1 7219
= 7214 13
refl 19
law 7222
subst 7221 18 3364 3378 7223
subst 7215 7216 31 7220 7224
= 1 7214
+ 458 1
+ 108 25
= 7227 7228
spec 3973 5 3974
spec 7229 1 7230
subst 7226 19 20 7231 7223
subst 7213 19 31 7225 7232
gen 7233
gen 7234
gen 7235
mp 35 7211 7236
intro 7237
+ 17 13
+ 131 17
= 1 7240
spec 3973 1 3974
spec 6194 5 7242
refl 26
law 7244
subst 7241 26 7239 7243 7245
= 7212 109
refl 20
law 7248
subst 7247 8 13 4289 7249
subst 7213 7239 26 7246 7250
subst 7215 20 26 7251 7231
gen 7252
gen 7253
gen 7254
mp 30 7238 7255
intro 7256
+ 18 189
+ 17 5973
= 7258 7259
imp 21 7260
all 7261
+ 8 0
+ 5 5762
= 7263 7264
ind 21
+ 18 0
= 7267 1
= 18 25
= 1 3777
refl 5762
law 7271
subst 7270 5762 1 5767 7272
subst 7269 1 5762 7273 3785
add0 8
law 7275
subst 7268 8 7264 7274 7276
mp 7265 7266 7277
+ 458 6
= 7279 1
s 19
s 7214
= 7282 1
s 20
s 7212
= 7285 1
+ 17 9
+ 108 6931
= 7288 109
= 1 5987
subst 7290 5973 9 6978 6045
refl 7287
law 7292
subst 7289 9 5973 7291 7293
= 1 7288
addS 17 8
law 7296
subst 7295 7287 7284 7297 7293
subst 7286 7287 7259 7294 7298
= 7282 189
refl 7281
law 7301
subst 7300 19 20 707 7302
subst 7283 7284 7259 7299 7303
addS 18 1
law 7305
subst 7280 7281 7259 7304 7306
intro 7307
gen 7308
mp 7262 7278 7309
gen 7310
gen 7311
mp 24 7257 7312
intro 7313
+ 189 5
= 5973 7315
imp 14 7316
all 7317
= 5762 2
ind 14
= 1 4324
refl 2
law 7322
subst 7321 2 1 4827 7323
subst 6807 1 2 7324 5767
mp 7319 7320 7325
= 6931 1
s 13
+ 6 17
= 1 7329
spec 11 1 707
spec 10 5 7331
refl 7315
law 7333
subst 7330 7315 7328 7332 7334
= 6931 189
refl 9
law 7337
subst 7336 8 13 707 7338
subst 7327 7328 7315 7335 7339
subst 5988 9 7315 7340 6978
intro 7341
gen 7342
mp 7318 7326 7343
gen 7344
mp 16 7314 7345
intro 7346
+ 6 189
s 5973
= 7348 7349
imp 10 7350
all 7351
+ 189 0
= 7353 5763
ind 10
+ 6 0
= 7356 1
subst 5928 1 5762 7273 5950
add0 189
law 7359
subst 7357 189 5763 7358 7360
mp 7354 7355 7361
+ 164 6
= 7363 1
s 7
s 5989
= 7366 1
s 9
s 6931
= 7369 189
refl 7368
law 7371
subst 7370 9 5973 7291 7372
= 7366 189
refl 7365
law 7375
subst 7374 7 9 707 7376
subst 7367 7368 7349 7373 7377
addS 6 1
law 7379
subst 7364 7365 7349 7378 7380
intro 7381
gen 7382
mp 7352 7362 7383
gen 7384
mp 12 7347 7385
intro 7386
+ 0 189
= 7388 189
imp 3 7389
all 7390
+ 0 0
= 7392 0
ind 3
add0 0
law 7395
mp 7393 7394 7396
+ 0 6
= 7398 1
s 2
s 4324
= 7401 189
refl 7400
law 7403
subst 7402 2 1 707 7404
addS 0 1
law 7406
subst 7399 7400 189 7405 7407
intro 7408
gen 7409
mp 7391 7397 7410
mp 4 7387 7411"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = n2)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → ((((n0 * n5) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → ((((n0 * n6) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((n3 = n4) → ((n1 + (n0 * n6)) = (n2 + (n0 * n5)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((n1 + (n0 * n7)) = (n2 + (n0 * n8))) → (n3 = n4)))) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n0)) ∧ (((n0 * n5) + n7) = n1))))) → ((((n0 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n0)) ∧ (((n0 * n6) + n7) = n2))))) → (((n3 = n4) → ((n1 + (n0 * n6)) = (n2 + (n0 * n5)))) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (((n1 + (n0 * n7)) = (n2 + (n0 * n8))) → (n3 = n4)))))))))))))))) :=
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
