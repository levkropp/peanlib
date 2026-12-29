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
v n5
z
= 82 83
imp 84 10
= 4 83
imp 86 10
+ 26 2
= 88 82
imp 89 10
all 90
imp 91 10
+ 4 2
= 93 0
imp 94 10
all 95
imp 96 10
s 83
s 98
+ 99 2
* 98 6
s 101
= 100 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 98
= 14 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 25 40
imp 116 10
all 117
imp 118 10
v n10
* 6 120
s 121
+ 122 2
s 24
* 124 0
s 125
= 123 126
imp 127 10
all 128
imp 129 10
* 2 126
+ 131 121
= 4 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 130 137
imp 138 10
imp 64 139
imp 119 140
all 141
all 142
+ 5 2
s 26
* 145 6
s 146
= 144 147
imp 148 10
all 149
imp 150 10
* 2 147
+ 152 4
= 14 153
imp 154 10
all 155
imp 156 10
imp 157 10
imp 151 158
imp 159 10
imp 160 10
imp 143 161
imp 162 10
imp 163 10
imp 115 164
imp 165 10
imp 166 10
all 167
imp 168 10
imp 169 10
all 170
imp 171 10
= 25 33
imp 173 10
all 174
imp 175 10
v n9
* 6 177
s 178
+ 179 2
= 180 126
imp 181 10
all 182
imp 183 10
+ 131 178
= 4 185
imp 186 10
all 187
imp 188 10
imp 189 10
imp 184 190
imp 191 10
imp 64 192
imp 176 193
all 194
all 195
s 82
* 197 6
s 198
= 3 199
imp 200 10
all 201
imp 202 10
* 2 199
+ 204 0
= 14 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 203 210
imp 211 10
imp 212 10
imp 196 213
imp 214 10
imp 215 10
imp 115 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
+ 14 2
= 225 6
imp 226 10
all 227
imp 228 10
imp 224 229
imp 172 230
imp 97 231
imp 92 232
imp 87 233
imp 85 234
all 235
all 236
all 237
all 238
all 239
all 240
= 0 83
imp 242 10
= 14 83
imp 244 10
= 144 0
imp 246 10
all 247
imp 248 10
* 6 40
s 250
+ 251 2
= 252 126
imp 253 10
all 254
imp 255 10
+ 131 250
= 4 257
imp 258 10
all 259
imp 260 10
imp 261 10
imp 256 262
imp 263 10
imp 64 264
imp 119 265
all 266
all 267
imp 268 161
imp 269 10
imp 270 10
imp 115 271
imp 272 10
imp 273 10
all 274
imp 275 10
imp 276 10
all 277
imp 278 10
* 6 33
s 280
+ 281 2
= 282 126
imp 283 10
all 284
imp 285 10
+ 131 280
= 4 287
imp 288 10
all 289
imp 290 10
imp 291 10
imp 286 292
imp 293 10
imp 64 294
imp 176 295
all 296
all 297
imp 298 213
imp 299 10
imp 300 10
imp 115 301
imp 302 10
imp 303 10
all 304
imp 305 10
imp 306 10
all 307
imp 308 10
= 25 6
imp 310 10
all 311
imp 312 10
imp 309 313
imp 279 314
imp 249 315
imp 245 316
imp 243 317
all 318
all 319
all 320
all 321
imp 322 10
imp 241 323
imp 324 10
imp 325 10
imp 81 326
imp 327 10"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 169 0
imp 734 89
all 735
imp 736 89
* 5 364
s 738
+ 739 1
s 168
* 741 112
s 742
= 740 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 738
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 325 756
imp 737 757
all 758
all 759
imp 733 89
imp 760 761
imp 762 89
imp 763 89
imp 733 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
all 772
* 168 690
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 528
imp 511 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 364 643
imp 798 89
all 799
imp 800 89
imp 801 89
imp 641 802
imp 803 89
imp 804 528
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 519
s 815
+ 816 1
= 817 743
imp 818 89
all 819
imp 820 89
+ 748 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 325 829
imp 683 830
all 831
all 832
imp 679 89
imp 833 834
imp 835 89
imp 836 89
imp 733 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 512
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 364
s 854
+ 855 1
s 561
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 733 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 512
s 894
+ 895 1
= 896 743
imp 897 89
all 898
imp 899 89
+ 748 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 325 908
imp 737 909
all 910
all 911
= 665 720
imp 913 89
all 914
imp 915 89
+ 725 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 733 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 665 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 733 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 519
imp 965 89
all 966
imp 967 89
* 5 690
s 969
+ 970 1
= 971 743
imp 972 89
all 973
imp 974 89
+ 748 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 325 983
imp 968 984
all 985
all 986
* 563 5
s 988
= 665 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 733 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
* 5 780
s 1027
+ 1028 1
= 1029 743
imp 1030 89
all 1031
imp 1032 89
+ 748 1027
= 127 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 325 1041
imp 968 1042
all 1043
all 1044
= 562 989
imp 1046 89
all 1047
imp 1048 89
+ 994 127
= 17 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1049 1055
imp 1056 89
imp 1057 89
imp 1045 1058
imp 1059 89
imp 1060 89
imp 733 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1014 108
imp 1069 1070
all 1071
all 1072
all 1073
imp 108 1074
all 1075
all 1076
= 70 5
imp 1078 89
all 1079
imp 1080 89
imp 192 108
imp 1081 1082
all 1083
all 1084
imp 987 1058
imp 1086 89
imp 1087 89
imp 733 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1014 104
imp 1096 1097
all 1098
all 1099
all 1100
all 1101
imp 683 1042
all 1103
all 1104
imp 1105 834
imp 1106 89
imp 1107 89
imp 733 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 690 512
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1042
all 1122
all 1123
* 364 112
s 1125
+ 1126 1
+ 512 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 733 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 845 1159
all 1160
all 1161
all 1162
= 169 690
imp 1164 89
all 1165
imp 1166 89
imp 1167 1042
all 1168
all 1169
* 846 5
s 1171
= 562 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 733 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1045 1003
imp 1198 89
imp 1199 89
imp 733 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 1081
imp 1197 1209
imp 132 1210
all 1211
all 1212
all 1213
all 1214
all 1215
imp 845 229
all 1217
all 1218
imp 229 1219
all 1220
= 216 364
imp 1222 89
all 1223
imp 1224 89
imp 1208 108
imp 1197 1226
imp 132 1227
imp 1225 1228
all 1229
all 1230
all 1231
all 1232
all 1233
= 364 0
imp 1235 89
= 127 0
imp 1237 89
+ 512 1
= 1239 364
imp 1240 89
all 1241
imp 1242 89
v n10
* 5 1244
s 1245
+ 1246 1
= 1247 743
imp 1248 89
all 1249
imp 1250 89
+ 748 1245
= 127 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 325 1259
imp 1167 1260
all 1261
all 1262
imp 1263 1186
imp 1264 89
imp 1265 89
imp 733 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 1226
imp 132 1275
imp 1243 1276
imp 1238 1277
imp 1236 1278
all 1279
all 1280
all 1281
all 1282
all 1283
all 1284
= 562 112
imp 1286 89
all 1287
imp 1288 89
s 146
+ 1290 1
= 1291 148
imp 1292 89
all 1293
imp 1294 89
imp 108 1295
imp 225 1296
imp 1289 1297
all 1298
all 1299
all 1300
all 1301
+ 563 1
= 1303 127
imp 1304 89
all 1305
imp 1306 89
s 519
= 169 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 1042
all 1313
all 1314
s 563
* 1316 5
s 1317
= 562 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 127
= 17 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
imp 1331 89
imp 1315 1332
imp 1333 89
imp 1334 89
imp 733 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1312 984
all 1344
all 1345
= 665 1318
imp 1347 89
all 1348
imp 1349 89
+ 1323 112
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
imp 1358 89
imp 1346 1359
imp 1360 89
imp 1361 89
imp 733 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 186
imp 1343 1371
imp 1307 1372
all 1373
all 1374
all 1375
all 1376
all 1377
= 112 0
imp 1379 89
= 17 0
imp 1381 89
imp 1167 984
all 1383
all 1384
imp 1385 1186
imp 1386 89
imp 1387 89
imp 733 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 968 830
all 1397
all 1398
imp 1399 1003
imp 1400 89
imp 1401 89
imp 733 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 186
imp 1396 1411
imp 1289 1412
imp 1382 1413
imp 1380 1414
all 1415
all 1416
all 1417
all 1418
imp 1419 89
imp 1285 1420
imp 1421 89
hyp
imp 789 325
imp 968 1424
all 1425
all 1426
imp 1427 89
imp 1002 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
* 168 780
s 1437
= 7 1438
imp 1439 89
all 1440
imp 1441 89
* 1 1438
+ 1443 5
= 1244 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1442 1449
imp 1450 89
imp 1451 325
imp 683 1452
all 1453
all 1454
imp 1455 89
imp 679 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
all 1464
v n11
= 1466 692
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 689 1471
imp 1472 89
imp 1473 325
imp 683 1474
all 1475
all 1476
imp 1477 89
imp 679 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
all 1486
all 1487
spec 715 112 1423
spec 1488 17 1489
spec 1465 5 1490
spec 1436 1 1491
gen 1492
gen 1493
gen 1494
gen 1495
mp 716 1423 1496
= 512 0
imp 1498 89
+ 519 1
= 1500 512
imp 1501 89
all 1502
imp 1503 89
+ 364 1
= 1505 127
imp 1506 89
all 1507
imp 1508 89
= 169 780
imp 1510 89
all 1511
imp 1512 89
* 5 1466
s 1514
+ 1515 1
= 1516 743
imp 1517 89
all 1518
imp 1519 89
+ 748 1514
= 127 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 325 1528
imp 1513 1529
all 1530
all 1531
* 1308 5
s 1533
= 1303 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 364
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
imp 1547 89
imp 1532 1548
imp 1549 89
imp 1550 89
imp 733 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
= 665 1172
imp 1560 89
all 1561
imp 1562 89
+ 1177 112
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 1571 89
imp 1263 1572
imp 1573 89
imp 1574 89
imp 733 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 121
imp 1559 1584
imp 1509 1585
imp 1504 1586
imp 1236 1587
imp 1499 1588
= 519 0
imp 1590 89
+ 690 1
= 1592 519
imp 1593 89
all 1594
imp 1595 89
= 169 1244
imp 1597 89
all 1598
imp 1599 89
v n12
* 5 1601
s 1602
+ 1603 1
= 1604 743
imp 1605 89
all 1606
imp 1607 89
+ 748 1602
= 127 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 325 1616
imp 1600 1617
all 1618
all 1619
s 690
* 1621 5
s 1622
= 562 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 733 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 665 1534
imp 1649 89
all 1650
imp 1651 89
+ 1539 112
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1532 1661
imp 1662 89
imp 1663 89
imp 733 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 108
imp 1648 1673
imp 1243 1674
imp 1596 1675
imp 1499 1676
imp 1591 1677
all 1678
= 690 0
imp 1680 89
+ 780 1
= 1682 690
imp 1683 89
all 1684
imp 1685 89
= 1500 112
imp 1687 89
all 1688
imp 1689 89
= 169 1466
imp 1691 89
all 1692
imp 1693 89
v n13
* 5 1695
s 1696
+ 1697 1
= 1698 743
imp 1699 89
all 1700
imp 1701 89
+ 748 1696
= 127 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1702 1708
imp 1709 89
imp 325 1710
imp 1694 1711
all 1712
all 1713
s 780
* 1715 5
s 1716
= 562 1717
imp 1718 89
all 1719
imp 1720 89
* 1 1717
+ 1722 127
= 17 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1721 1728
imp 1729 89
imp 1730 89
imp 1714 1731
imp 1732 89
imp 1733 89
imp 733 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 968 1617
all 1743
all 1744
imp 1745 1003
imp 1746 89
imp 1747 89
imp 733 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 108
imp 1742 1757
imp 1690 1758
imp 1686 1759
imp 1591 1760
imp 1681 1761
all 1762
all 1763
= 780 0
imp 1765 89
+ 1244 1
= 1767 780
imp 1768 89
all 1769
imp 1770 89
v n14
* 5 1772
s 1773
+ 1774 1
= 1775 743
imp 1776 89
all 1777
imp 1778 89
+ 748 1773
= 127 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 325 1787
imp 1167 1788
all 1789
all 1790
imp 1791 1186
imp 1792 89
imp 1793 89
imp 733 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 968 1711
all 1803
all 1804
imp 1805 1003
imp 1806 89
imp 1807 89
imp 733 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 108
imp 1802 1817
imp 132 1818
imp 1771 1819
imp 1681 1820
imp 1766 1821
all 1822
all 1823
all 1824
= 1244 0
imp 1826 89
+ 1466 1
= 1828 364
imp 1829 89
all 1830
imp 1831 89
v n15
* 5 1833
s 1834
+ 1835 1
= 1836 743
imp 1837 89
all 1838
imp 1839 89
+ 748 1834
= 127 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 325 1848
imp 1167 1849
all 1850
all 1851
imp 1852 1186
imp 1853 89
imp 1854 89
imp 733 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 1226
imp 132 1864
imp 1832 1865
imp 1238 1866
imp 1827 1867
all 1868
all 1869
all 1870
all 1871
spec 1284 364 1423
spec 1872 127 1873
spec 1825 112 1874
spec 1764 17 1875
spec 1679 5 1876
spec 1589 1 1877
mp 1236 1878 1423
mp 1238 1879 1423
mp 1243 1880 1423
mp 132 1881 1423
mp 1274 1882 1423
mp 1208 1883 1423
intro 1884
intro 1885
intro 1886
intro 1887
intro 1888
intro 1889
gen 1890
gen 1891
gen 1892
gen 1893
gen 1894
gen 1895
mp 1285 1423 1896
imp 1513 1042
all 1898
all 1899
imp 1900 1548
imp 1901 89
imp 1902 89
imp 733 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1385 1572
imp 1912 89
imp 1913 89
imp 733 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 665 5
imp 1923 89
all 1924
imp 1925 89
imp 1922 1926
imp 1911 1927
imp 1307 1928
imp 1380 1929
imp 1238 1930
+ 846 1
= 1932 364
imp 1933 89
all 1934
imp 1935 89
imp 1600 1260
all 1937
all 1938
imp 1939 1637
imp 1940 89
imp 1941 89
imp 733 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1900 1661
imp 1951 89
imp 1952 89
imp 733 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 186
imp 1950 1962
imp 1936 1963
imp 1238 1964
imp 1236 1965
all 1966
+ 1308 1
= 1968 112
imp 1969 89
all 1970
imp 1971 89
imp 1694 1529
all 1973
all 1974
imp 1975 1731
imp 1976 89
imp 1977 89
imp 733 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 1411
imp 1972 1987
imp 1382 1988
imp 1499 1989
all 1990
all 1991
spec 1418 112 1423
spec 1992 17 1993
spec 1967 5 1994
spec 1931 1 1995
mp 1380 1996 1423
mp 1382 1997 1423
mp 1289 1998 1423
mp 1396 1999 1423
mp 1410 2000 1423
intro 2001
intro 2002
intro 2003
intro 2004
intro 2005
gen 2006
gen 2007
gen 2008
gen 2009
mp 1419 1897 2010
intro 2011
mp 1422 1497 2012
intro 2013
intro 2014
imp 1513 984
all 2016
all 2017
imp 2018 1661
imp 2019 89
imp 2020 89
imp 733 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 1116 89
all 2032
imp 2033 89
spec 892 17 1423
spec 2034 112 2035
= 665 17
imp 2037 89
all 2038
imp 2039 89
= 562 17
imp 2041 89
all 2042
imp 2043 89
= 562 5
imp 2045 89
all 2046
imp 2047 89
imp 108 2048
imp 2044 2049
= 1303 17
imp 2051 89
all 2052
imp 2053 89
= 1303 5
imp 2055 89
all 2056
imp 2057 89
imp 108 2058
imp 2054 2059
all 2060
spec 125 168 1423
spec 2061 1 2062
spec 2050 5 2063
= 364 193
imp 2065 89
all 2066
spec 337 127 1423
= 0 127
imp 2069 89
= 2 364
imp 2071 89
all 2072
imp 2073 89
= 0 1
imp 2075 89
imp 2076 229
imp 97 2077
spec 210 0 1423
spec 2078 127 2079
spec 97 127 1423
mp 2074 2080 2081
refl 0
law 2083
subst 191 0 127 1423 2084
mp 1237 1423 2085
intro 2086
mp 2070 2082 2087
mp 1225 2068 2088
= 169 563
imp 2090 89
all 2091
imp 2092 89
imp 2093 1042
all 2094
all 2095
s 283
* 2097 5
s 2098
= 562 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 127
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2096 2113
imp 2114 89
imp 2115 89
imp 733 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2093 1260
all 2125
all 2126
= 1932 2099
imp 2128 89
all 2129
imp 2130 89
+ 2104 512
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 2139 89
imp 2127 2140
imp 2141 89
imp 2142 89
imp 733 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
= 1968 512
imp 2152 89
all 2153
imp 2154 89
imp 850 1529
all 2156
all 2157
= 1968 859
imp 2159 89
all 2160
imp 2161 89
+ 864 519
= 17 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 2170 89
imp 2158 2171
imp 2172 89
imp 2173 89
imp 733 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 850 1260
all 2183
all 2184
imp 2185 953
imp 2186 89
imp 2187 89
imp 733 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 2058
imp 2182 2197
imp 2155 2198
+ 1621 1
= 2200 519
imp 2201 89
all 2202
imp 2203 89
imp 1312 1617
all 2205
all 2206
imp 2207 1332
imp 2208 89
imp 2209 89
imp 733 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 1312 1529
all 2219
all 2220
imp 2221 1359
imp 2222 89
imp 2223 89
imp 733 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 186
imp 2218 2233
imp 2204 2234
all 2235
+ 1715 1
= 2237 690
imp 2238 89
all 2239
imp 2240 89
imp 1312 1711
all 2242
all 2243
imp 2244 1332
imp 2245 89
imp 2246 89
imp 733 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2207 1359
imp 2256 89
imp 2257 89
imp 733 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 186
imp 2255 2267
imp 2241 2268
all 2269
all 2270
s 1244
+ 2272 1
= 2273 127
imp 2274 89
all 2275
imp 2276 89
imp 1312 1788
all 2278
all 2279
imp 2280 1332
imp 2281 89
imp 2282 89
imp 733 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 1371
imp 2277 2292
all 2293
all 2294
all 2295
spec 1377 364 1423
spec 2296 127 2297
spec 2271 1 2298
spec 2236 112 2299
spec 2199 5 2300
mp 1936 2301 1423
imp 511 1529
all 2303
all 2304
* 283 5
s 2306
= 1968 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 519
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2320 89
imp 2305 2321
imp 2322 89
imp 2323 89
imp 733 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
subst 2332 364 193 1423 1423
mp 2151 2302 2333
imp 511 1260
all 2335
all 2336
= 1303 2307
imp 2338 89
all 2339
imp 2340 89
+ 2312 364
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
imp 2349 89
imp 2337 2350
imp 2351 89
imp 2352 89
imp 733 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
subst 2361 364 193 1423 1423
mp 2124 2334 2362
mp 2044 1423 2363
intro 2364
gen 2365
mp 2067 2089 2366
intro 2367
dne 2368
mp 1926 2064 2369
imp 1600 1042
all 2371
all 2372
imp 2373 1637
imp 2374 89
imp 2375 89
imp 733 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 1961 108
imp 2384 2385
imp 1243 2386
imp 1225 2387
= 216 512
imp 2389 89
all 2390
imp 2391 89
imp 1694 1260
all 2393
all 2394
imp 2395 1731
imp 2396 89
imp 2397 89
imp 733 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
= 665 1623
imp 2407 89
all 2408
imp 2409 89
+ 1628 112
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 1939 2419
imp 2420 89
imp 2421 89
imp 733 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 108
imp 2406 2431
imp 1504 2432
imp 2392 2433
all 2434
= 216 519
imp 2436 89
all 2437
imp 2438 89
= 1592 112
imp 2440 89
all 2441
imp 2442 89
= 169 1601
imp 2444 89
all 2445
imp 2446 89
imp 2447 1529
all 2448
all 2449
* 2272 5
s 2451
= 562 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 127
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
imp 2465 89
imp 2450 2466
imp 2467 89
imp 2468 89
imp 733 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 968 1529
all 2478
all 2479
imp 2480 1003
imp 2481 89
imp 2482 89
imp 733 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 108
imp 2477 2492
imp 2443 2493
imp 2439 2494
all 2495
all 2496
= 216 690
imp 2498 89
all 2499
imp 2500 89
imp 1167 1617
all 2502
all 2503
imp 2504 1186
imp 2505 89
imp 2506 89
imp 733 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 1757
imp 132 2516
imp 2501 2517
all 2518
all 2519
all 2520
spec 1233 112 1423
spec 2521 127 2522
spec 2497 112 2523
spec 2435 1 2524
spec 2388 5 2525
= 0 112
imp 2527 89
= 2 127
imp 2529 89
all 2530
imp 2531 89
spec 2078 112 2079
spec 97 112 1423
mp 2532 2533 2534
subst 191 0 112 1423 2084
mp 1379 1423 2536
intro 2537
mp 2528 2535 2538
mp 359 2526 2539
= 1505 563
imp 2541 89
all 2542
imp 2543 89
= 1239 846
imp 2545 89
all 2546
imp 2547 89
= 1932 5
imp 2549 89
all 2550
imp 2551 89
= 1239 5
imp 2553 89
all 2554
imp 2555 89
imp 2552 2556
imp 2548 2557
= 1500 17
imp 2559 89
all 2560
imp 2561 89
= 1500 5
imp 2563 89
all 2564
imp 2565 89
imp 108 2566
imp 2562 2567
all 2568
spec 125 127 1423
spec 2569 561 2570
spec 2558 112 2571
spec 102 127 1423
mp 2544 2572 2573
mp 1307 2574 1423
mp 1509 2540 2575
mp 2029 2576 1423
mp 1396 2577 1423
mp 204 2370 2578
mp 2040 1423 2579
intro 2580
gen 2581
mp 2031 2036 2582
intro 2583
dne 2584
intro 2585
intro 2586
intro 2587
intro 2588
intro 2589
gen 2590
gen 2591
gen 2592
gen 2593
mp 1419 2015 2594
intro 2595
* 1 364
= 17 2597
imp 2598 89
imp 1583 2599
imp 2600 89
imp 2601 89
all 2602
= 169 1621
imp 2604 89
all 2605
imp 2606 89
imp 2607 1260
all 2608
all 2609
s 846
* 2611 5
s 2612
= 665 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 112
= 17 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
imp 2626 89
imp 2610 2627
imp 2628 89
imp 2629 89
imp 733 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
* 1 512
= 5 2639
imp 2640 89
imp 1672 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2638 2646
imp 2158 953
imp 2648 89
imp 2649 89
imp 733 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
* 1 519
= 5 2659
imp 2660 89
imp 1756 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2658 2666
all 2667
spec 1025 127 1423
spec 2668 17 2669
spec 2647 5 2670
mp 1343 2671 1423
imp 1513 1260
all 2673
all 2674
imp 2675 1661
imp 2676 89
imp 2677 89
imp 733 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 2599
imp 2687 89
imp 2688 89
all 2689
imp 2607 1042
all 2691
all 2692
= 562 2613
imp 2694 89
all 2695
imp 2696 89
+ 2618 127
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2697 2703
imp 2704 89
imp 2705 89
imp 2693 2706
imp 2707 89
imp 2708 89
imp 733 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
= 169 1715
imp 2718 89
all 2719
imp 2720 89
imp 2721 1260
all 2722
all 2723
s 1308
* 2725 5
s 2726
= 665 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 112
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
imp 733 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 1600 1529
all 2753
all 2754
imp 2755 2419
imp 2756 89
imp 2757 89
imp 733 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 2641
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2752 2771
spec 2668 112 2669
spec 2772 5 2773
mp 2717 2774 1423
* 17 519
s 2776
+ 2777 1
= 2778 112
imp 2779 89
all 2780
imp 2781 89
= 562 2777
imp 2783 89
all 2784
imp 2785 89
* 112 690
s 2787
= 1303 2788
imp 2789 89
all 2790
imp 2791 89
+ 2788 1
= 2793 5
imp 2794 89
all 2795
imp 2796 89
imp 2797 2058
imp 2792 2798
= 1932 17
imp 2800 89
all 2801
imp 2802 89
imp 108 2552
imp 2803 2804
all 2805
spec 125 283 1423
spec 2806 895 2807
spec 2799 17 2808
= 283 895
= 561 1
imp 2811 2058
spec 110 283 1423
spec 2812 895 2813
= 561 193
refl 283
law 2816
subst 2815 112 894 1423 2817
mp 2810 2814 2818
mp 2786 2809 2819
+ 894 1
= 2821 112
imp 2822 89
all 2823
imp 2824 89
= 2778 894
imp 2826 89
all 2827
imp 2828 89
= 2793 2776
imp 2830 89
all 2831
imp 2832 89
+ 2776 1
= 2834 5
imp 2835 89
all 2836
imp 2837 89
imp 2838 2797
imp 2833 2839
* 127 780
s 2841
+ 2842 1
= 2843 17
imp 2844 89
all 2845
imp 2846 89
= 2843 5
imp 2848 89
all 2849
imp 2850 89
imp 108 2851
imp 2847 2852
all 2853
spec 125 895 1423
spec 2854 2597 2855
spec 2840 17 2856
= 817 894
imp 2858 89
all 2859
imp 2860 89
= 2778 816
imp 2862 89
all 2863
imp 2864 89
* 17 690
s 2866
= 2793 2867
imp 2868 89
all 2869
imp 2870 89
+ 2867 1
= 2872 5
imp 2873 89
all 2874
imp 2875 89
imp 2876 2797
imp 2871 2877
s 2639
spec 2854 2879 2855
spec 2878 2597 2880
= 2834 815
imp 2882 89
all 2883
imp 2884 89
+ 2787 1
= 2886 5
imp 2887 89
all 2888
imp 2889 89
= 2793 6
imp 2891 89
all 2892
imp 2893 89
imp 2890 2894
spec 175 894 1423
spec 2895 2639 2896
= 1500 519
imp 2898 89
all 2899
imp 2900 89
= 1592 5
imp 2902 89
all 2903
imp 2904 89
= 2886 69
imp 2906 89
all 2907
imp 2908 89
imp 2905 2909
imp 117 2910
= 1505 112
imp 2912 89
all 2913
imp 2914 89
* 364 17
+ 2916 1
= 2917 148
imp 2918 89
all 2919
imp 2920 89
imp 108 2921
imp 2915 2922
all 2923
all 2924
spec 157 5 1423
spec 2925 1 2926
spec 155 512 2927
spec 2911 512 2928
= 562 1534
imp 2930 89
all 2931
imp 2932 89
+ 1539 127
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 2941 89
imp 1532 2942
imp 2943 89
imp 2944 89
imp 733 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
= 1303 1623
imp 2954 89
all 2955
imp 2956 89
+ 1628 364
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 2965 89
imp 1620 2966
imp 2967 89
imp 2968 89
imp 733 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2766 121
imp 2977 2978
imp 1694 1617
all 2980
all 2981
= 665 1717
imp 2983 89
all 2984
imp 2985 89
+ 1722 112
= 17 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 89
imp 2982 2995
imp 2996 89
imp 2997 89
imp 733 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 108
imp 1742 3007
all 3008
imp 968 1788
all 3010
all 3011
imp 3012 1058
imp 3013 89
imp 3014 89
imp 733 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 1817
all 3024
all 3025
imp 968 1849
all 3027
all 3028
imp 3029 1058
imp 3030 89
imp 3031 89
imp 733 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 1070
all 3041
all 3042
all 3043
imp 2905 3044
spec 1076 512 1423
spec 3045 364 3046
= 1500 1308
imp 3048 89
all 3049
imp 3050 89
= 1592 1621
imp 3052 89
all 3053
imp 3054 89
= 2200 5
imp 3056 89
all 3057
imp 3058 89
imp 3059 2905
imp 3055 3060
= 1682 17
imp 3062 89
all 3063
imp 3064 89
= 1682 5
imp 3066 89
all 3067
imp 3068 89
imp 108 3069
imp 3065 3070
all 3071
spec 125 512 1423
spec 3072 846 3073
spec 3061 364 3074
spec 102 512 1423
mp 3051 3075 3076
mp 2155 3077 1423
mp 1504 3047 3078
spec 3026 127 3079
spec 3009 5 3080
spec 2979 1 3081
mp 2953 3082 1423
mp 2686 3083 1423
mp 108 2929 3084
spec 92 512 1423
mp 2901 3085 3086
mp 2885 2897 3087
mp 2865 2881 3088
* 519 5
s 3090
+ 3091 1
= 3092 894
imp 3093 89
all 3094
imp 3095 89
= 817 3091
imp 3097 89
all 3098
imp 3099 89
* 690 17
s 3101
= 2872 3102
imp 3103 89
all 3104
imp 3105 89
+ 3102 1
= 3107 5
imp 3108 89
all 3109
imp 3110 89
imp 3111 2876
imp 3106 3112
* 112 780
s 3114
+ 3115 1
= 3116 17
imp 3117 89
all 3118
imp 3119 89
= 3116 5
imp 3121 89
all 3122
imp 3123 89
imp 108 3124
imp 3120 3125
all 3126
* 512 1
s 3128
spec 125 2879 1423
spec 3127 3129 3130
spec 3113 2597 3131
= 2879 3129
= 816 1
imp 3134 2876
spec 110 2879 1423
spec 3135 3129 3136
+ 51 2639
= 1 3091
= 3091 1
+ 2639 51
+ 815 1
+ 1 815
= 3142 3143
spec 15 2639 1423
spec 3144 51 3145
+ 815 51
= 1 3147
= 3147 1
+ 2639 0
s 3150
+ 815 0
s 3152
= 3153 193
add0 2639
law 3155
refl 3151
law 3157
subst 3154 3150 2639 3156 3158
addS 2639 0
law 3160
subst 3149 3151 2879 3159 3161
refl 3141
law 3163
subst 3148 3141 2879 3162 3164
= 3091 193
* 519 1
= 3167 2659
spec 66 512 1423
spec 3168 1 3169
refl 3129
law 3171
subst 3166 3128 2639 3170 3172
subst 3140 2879 3141 3165 3173
subst 3140 3141 3138 3146 3174
subst 3139 3129 3138 3175 3172
subst 3134 3141 3138 3146 3165
subst 3134 3138 3129 3176 3177
mp 3133 3137 3178
mp 3100 3132 3179
* 512 5
+ 3181 1
= 3182 894
imp 3183 89
all 3184
imp 3185 89
= 3092 3181
imp 3187 89
all 3188
imp 3189 89
* 519 17
= 3107 3191
imp 3192 89
all 3193
imp 3194 89
+ 3191 1
= 3196 5
imp 3197 89
all 3198
imp 3199 89
imp 3200 3111
imp 3195 3201
* 780 112
s 3203
+ 3204 1
= 3205 17
imp 3206 89
all 3207
imp 3208 89
= 3205 5
imp 3210 89
all 3211
imp 3212 89
imp 108 3213
imp 3209 3214
all 3215
* 364 1
spec 125 3129 1423
spec 3216 3217 3218
spec 3202 2597 3219
= 3107 3090
imp 3221 89
all 3222
imp 3223 89
imp 108 3224
imp 225 3225
imp 2204 3226
* 780 17
s 3228
+ 3229 1
* 690 5
= 3230 3231
imp 3232 89
all 3233
imp 3234 89
imp 108 3235
imp 225 3236
imp 2241 3237
all 3238
= 2273 112
imp 3240 89
all 3241
imp 3242 89
* 1244 17
s 3244
+ 3245 1
= 3246 148
imp 3247 89
all 3248
imp 3249 89
imp 108 3250
imp 225 3251
imp 3243 3252
all 3253
all 3254
spec 1301 512 1423
spec 3255 364 3256
spec 3239 1 3257
spec 3227 1 3258
mp 2155 3259 1423
imp 2766 229
imp 683 1617
all 3262
all 3263
imp 3264 834
imp 3265 89
imp 3266 89
imp 733 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 229
all 3276
spec 1220 364 1423
= 216 1308
imp 3279 89
all 3280
imp 3281 89
= 216 1621
imp 3283 89
all 3284
imp 3285 89
imp 3059 229
imp 3286 3287
imp 108 229
imp 225 3289
all 3290
spec 125 51 1423
spec 3291 846 3292
spec 3288 364 3293
= 2 519
imp 3295 89
all 3296
imp 3297 89
imp 97 220
spec 175 0 1423
spec 3299 512 3300
spec 97 512 1423
mp 3298 3301 3302
mp 3282 3294 3303
mp 2155 3304 1423
mp 2392 3278 3305
spec 3277 127 3306
spec 3261 1 3307
mp 2686 3308 1423
mp 229 3260 3309
spec 92 1 1423
mp 92 3310 3311
mp 3190 3220 3312
= 3217 2597
= 3181 1
imp 3315 3200
spec 110 3217 1423
spec 3316 2597 3317
= 3128 2639
spec 66 364 1423
spec 3319 1 3320
mp 3314 3318 3321
mp 3186 3313 3322
mp 3096 3180 3323
mp 2861 3089 3324
mp 2829 2857 3325
= 2597 17
= 894 1
imp 3328 2838
spec 110 2597 1423
spec 3329 17 3330
= 1 112
refl 17
law 3333
subst 3332 17 2597 1423 3334
mp 3327 3331 3335
mp 2825 3326 3336
mp 2782 2820 3337
intro 3338
mp 2598 1423 1423
intro 3340
intro 3341
mp 2687 1423 3342
intro 3343
dne 3344
mp 2598 3339 3345
intro 3346
mp 2686 1423 1423
intro 3348
intro 3349
mp 2687 1423 3350
intro 3351
dne 3352
mp 2686 3347 3353
intro 3354
mp 2688 3355 1423
mp 1289 1423 3356
intro 3357
gen 3358
mp 2690 2775 3359
intro 3360
dne 3361
intro 3362
mp 2600 1423 3342
intro 3364
dne 3365
mp 2598 3363 3366
intro 3367
mp 1583 1423 1423
intro 3369
intro 3370
mp 2600 1423 3371
intro 3372
dne 3373
mp 1583 3368 3374
intro 3375
mp 2601 3376 1423
mp 2040 1423 3377
intro 3378
gen 3379
mp 2603 2672 3380
intro 3381
dne 3382
intro 3383
intro 3384
intro 3385
gen 3386
gen 3387
gen 3388
gen 3389
gen 3390
mp 1378 2596 3391
intro 3392
* 561 17
+ 3394 1
= 3395 148
imp 3396 89
all 3397
imp 3398 89
= 1291 3394
imp 3400 89
all 3401
imp 3402 89
* 563 112
= 1127 3404
imp 3405 89
all 3406
imp 3407 89
+ 3404 1
= 3409 5
imp 3410 89
all 3411
imp 3412 89
= 1127 5
imp 3414 89
all 3415
imp 3416 89
imp 3413 3417
imp 3408 3418
* 512 127
s 3420
+ 3421 1
= 3422 17
imp 3423 89
all 3424
imp 3425 89
= 3422 5
imp 3427 89
all 3428
imp 3429 89
imp 108 3430
imp 3426 3431
all 3432
s 148
spec 125 3434 1423
spec 3433 2306 3435
spec 3419 70 3436
+ 146 51
+ 3438 1
= 3439 3394
imp 3440 89
all 3441
imp 3442 89
= 1291 3438
imp 3444 89
all 3445
imp 3446 89
+ 1125 51
= 1127 3448
imp 3449 89
all 3450
imp 3451 89
+ 3448 1
= 3453 5
imp 3454 89
all 3455
imp 3456 89
imp 3457 3417
imp 3452 3458
+ 148 51
spec 3433 3460 3435
spec 3459 2306 3461
= 3434 3460
= 1290 1
imp 3464 3417
spec 110 3434 1423
spec 3465 3460 3466
* 5 112
+ 51 3468
= 1 3438
= 3438 1
+ 3468 51
* 17 127
+ 3473 1
+ 1 3473
= 3474 3475
spec 15 3468 1423
spec 3476 51 3477
+ 1 51
= 3438 3479
* 127 1
* 1 127
= 3481 3482
spec 66 112 1423
spec 3483 5 3484
refl 3460
law 3486
subst 3480 148 3468 3485 3487
subst 3471 3472 3469 3478 3488
subst 3470 3460 3469 3489 3487
s 3468
+ 3473 51
= 1 3492
= 3492 1
+ 3468 0
s 3495
+ 3473 0
s 3497
= 3498 193
add0 3468
law 3500
refl 3496
law 3502
subst 3499 3495 3468 3501 3503
addS 3468 0
law 3505
subst 3494 3496 3491 3504 3506
refl 3472
law 3508
subst 3493 3472 3491 3507 3509
= 1290 193
refl 3434
law 3512
subst 3511 148 3468 3485 3513
subst 3464 3491 3472 3510 3514
subst 3464 3472 3469 3478 3515
subst 3464 3469 3460 3490 3516
mp 3463 3467 3517
mp 3447 3462 3518
+ 146 17
+ 3520 1
= 3521 3394
imp 3522 89
all 3523
imp 3524 89
= 3439 3520
imp 3526 89
all 3527
imp 3528 89
+ 1125 112
= 3453 3530
imp 3531 89
all 3532
imp 3533 89
+ 3530 1
= 3535 5
imp 3536 89
all 3537
imp 3538 89
imp 3539 3457
imp 3534 3540
+ 3420 51
+ 3542 1
= 3543 17
imp 3544 89
all 3545
imp 3546 89
= 3543 5
imp 3548 89
all 3549
imp 3550 89
imp 108 3551
imp 3547 3552
all 3553
+ 148 5
spec 125 3460 1423
spec 3554 3555 3556
spec 3541 2306 3557
= 147 146
imp 3559 89
all 3560
imp 3561 89
+ 1125 1
= 3563 1125
imp 3564 89
all 3565
imp 3566 89
+ 1125 5
= 3453 3568
imp 3569 89
all 3570
imp 3571 89
imp 229 3572
imp 3567 3573
+ 3420 1
= 3575 3420
imp 3576 89
all 3577
imp 3578 89
+ 3420 17
+ 3580 1
+ 3420 5
= 3581 3582
imp 3583 89
all 3584
imp 3585 89
imp 108 3586
imp 3579 3587
all 3588
* 519 364
+ 3590 1
= 3591 112
imp 3592 89
all 3593
imp 3594 89
+ 3590 17
+ 3596 1
= 3597 135
imp 3598 89
all 3599
imp 3600 89
imp 108 3601
imp 3595 3602
all 3603
all 3604
spec 144 148 1423
spec 3605 148 3606
spec 3589 51 3607
spec 3574 5 3608
spec 92 148 1423
mp 3562 3609 3610
mp 225 3611 1423
mp 3529 3558 3612
= 3555 2306
= 3520 1
imp 3615 3539
spec 110 3555 1423
spec 3616 2306 3617
+ 5 3468
= 1 3394
= 3394 1
+ 51 112
* 3622 5
+ 51 127
* 3624 17
= 3625 1
+ 719 148
* 51 17
+ 3628 146
= 3629 1
+ 5 148
+ 17 146
= 3632 25
refl 3631
law 3634
subst 3633 148 3468 3485 3635
+ 1 146
= 3629 3637
spec 56 5 1423
refl 3627
law 3640
subst 3638 719 5 3639 3641
subst 3630 3631 3619 3636 3642
* 3624 1
+ 55 3481
= 3644 3645
+ 51 5
* 3647 1
+ 55 59
= 3648 3649
all 3650
spec 80 51 1423
spec 3651 112 3652
spec 3646 5 3653
subst 3626 3627 3619 3643 3654
* 1 17
= 3394 3656
+ 112 51
+ 1 127
= 128 3659
spec 15 112 1423
spec 3660 51 3661
+ 127 51
= 1 3663
= 3663 1
+ 112 0
s 3666
+ 127 0
s 3668
= 3669 193
add0 112
law 3671
refl 3667
law 3673
subst 3670 3666 112 3672 3674
addS 112 0
law 3676
subst 3665 3667 283 3675 3677
refl 3658
law 3679
subst 3664 3658 283 3678 3680
subst 2811 3658 3622 3662 3681
refl 2306
law 3683
subst 3657 283 3622 3682 3684
subst 3621 3623 3619 3655 3685
subst 3620 2306 3619 3686 3684
+ 3468 5
spec 3476 5 3477
= 3520 42
refl 3555
law 3691
subst 3690 148 3468 3485 3692
subst 3615 3688 3619 3689 3693
subst 3615 3619 2306 3687 3694
mp 3614 3618 3695
mp 3525 3613 3696
mp 3443 3519 3697
mp 3403 3437 3698
* 127 5
= 3409 3700
imp 3701 89
all 3702
imp 3703 89
imp 121 3704
imp 1307 3705
* 846 17
+ 3707 1
* 364 5
= 3708 3709
imp 3710 89
all 3711
imp 3712 89
imp 108 3713
imp 1936 3714
all 3715
* 1308 17
+ 3717 1
= 3718 148
imp 3719 89
all 3720
imp 3721 89
imp 108 3722
imp 1972 3723
all 3724
all 3725
spec 157 283 1423
spec 3726 17 3727
spec 3716 5 3728
spec 3706 1 3729
mp 1289 3730 1423
mp 108 3731 1423
mp 3399 3699 3732
intro 3733
intro 3734
intro 3735
gen 3736
gen 3737
gen 3738
gen 3739
mp 1302 3393 3740
intro 3741
imp 2686 89
all 3743
imp 683 1529
all 3745
all 3746
imp 3747 834
imp 3748 89
imp 3749 89
imp 733 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
spec 892 127 1423
spec 3761 112 3762
= 128 17
imp 3764 89
all 3765
imp 3766 89
imp 108 635
imp 3767 3768
= 1505 17
imp 3770 89
all 3771
imp 3772 89
= 1505 5
imp 3774 89
all 3775
imp 3776 89
imp 108 3777
imp 3773 3778
all 3779
spec 125 17 1423
spec 3780 1 3781
spec 3769 5 3782
= 1932 1623
imp 3784 89
all 3785
imp 3786 89
+ 1628 512
= 17 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3794 89
imp 3795 89
imp 1620 3796
imp 3797 89
imp 3798 89
imp 733 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 2766 635
imp 3807 3808
mp 1504 3047 1423
spec 3026 127 3810
spec 3009 17 3811
spec 3809 1 3812
mp 1559 3813 1423
mp 2686 3814 1423
mp 121 3783 3815
imp 2755 1637
imp 3817 89
imp 3818 89
imp 733 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 1673
imp 1243 3828
imp 2439 3829
imp 2982 1731
imp 3831 89
imp 3832 89
imp 733 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 1620 2419
imp 3842 89
imp 3843 89
imp 733 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 108
imp 3841 3853
imp 1504 3854
imp 2501 3855
all 3856
= 216 780
imp 3858 89
all 3859
imp 3860 89
imp 2447 1711
all 3862
all 3863
imp 3864 2466
imp 3865 89
imp 3866 89
imp 733 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 1817
imp 2443 3876
imp 3861 3877
all 3878
all 3879
= 216 1244
imp 3881 89
all 3882
imp 3883 89
imp 3012 1003
imp 3885 89
imp 3886 89
imp 733 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 108
imp 1802 3896
imp 132 3897
imp 3884 3898
all 3899
all 3900
all 3901
spec 1233 364 1423
spec 3902 127 3903
spec 3880 112 3904
spec 3857 1 3905
spec 3830 5 3906
= 0 364
imp 3908 89
= 2 512
imp 3910 89
all 3911
imp 3912 89
spec 2078 364 2079
spec 97 364 1423
mp 3913 3914 3915
subst 191 0 364 1423 2084
mp 1235 1423 3917
intro 3918
mp 3909 3916 3919
mp 2392 3907 3920
mp 1509 3921 1423
mp 2686 3922 1423
mp 1274 3923 1423
mp 204 3816 3924
mp 117 1423 3925
intro 3926
gen 3927
mp 3744 3763 3928
intro 3929
dne 3930
intro 3931
intro 3932
intro 3933
intro 3934
intro 3935
intro 3936
gen 3937
gen 3938
gen 3939
gen 3940
gen 3941
gen 3942
mp 1285 3742 3943
intro 3944
= 238 5
imp 3946 89
all 3947
imp 3948 89
imp 192 121
imp 3949 3950
spec 1084 5 1423
spec 3951 1 3952
imp 2675 1548
imp 3954 89
imp 3955 89
imp 733 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 1583 3949
imp 3964 3965
imp 1509 3966
imp 1672 1081
imp 3827 3968
imp 1243 3969
all 3970
imp 1756 1081
imp 3841 3972
imp 1690 3973
all 3974
all 3975
imp 1167 1711
all 3977
all 3978
imp 3979 1186
imp 3980 89
imp 3981 89
imp 733 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 1816 1081
imp 3990 3991
imp 132 3992
all 3993
all 3994
all 3995
spec 1215 127 1423
spec 3996 112 3997
spec 3976 17 3998
spec 3971 5 3999
spec 3967 1 4000
mp 132 4001 1423
mp 1197 4002 1423
mp 1208 4003 1423
mp 1081 3953 4004
imp 229 2076
spec 189 0 1423
spec 4006 1 4007
imp 1583 229
imp 3758 229
all 4010
spec 1220 127 1423
mp 1225 4012 1423
spec 4011 17 4013
spec 4009 1 4014
mp 1208 4015 1423
mp 229 4008 4016
= 1 5
refl 1
law 4019
subst 4018 1 0 1423 4020
mp 2075 4017 4021
intro 4022
mp 192 4005 4023
intro 4024
intro 4025
intro 4026
intro 4027
gen 4028
gen 4029
gen 4030
gen 4031
gen 4032
mp 1234 3945 4033
intro 4034
imp 964 229
all 4036
imp 1218 4037
all 4038
imp 936 229
all 4040
ind 1218
imp 737 830
all 4043
all 4044
imp 4045 925
imp 4046 89
imp 4047 89
imp 733 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 937
spec 939 5 1423
spec 4057 1 4058
mp 936 4059 1423
subst 4018 1 51 4060 4020
spec 92 51 1423
subst 229 51 1 4061 4062
intro 4063
gen 4064
mp 4041 4042 4065
imp 1170 1572
imp 4067 89
imp 4068 89
imp 733 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
= 5 3482
imp 4078 89
imp 4077 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 1370 4084
imp 850 1042
all 4086
all 4087
imp 4088 953
imp 4089 89
imp 4090 89
imp 733 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 968 1260
all 4100
all 4101
imp 4102 1003
imp 4103 89
imp 4104 89
imp 733 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
= 5 2597
imp 4114 89
imp 4113 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4099 4120
all 4121
spec 1025 17 1423
spec 4122 5 4123
spec 4085 1 4124
mp 964 4125 1423
= 1 17
mp 1016 1423 1423
intro 4128
intro 4129
mp 1018 1423 4130
intro 4131
dne 4132
refl 5
law 4134
subst 4127 5 1015 4133 4135
spec 236 1 1423
spec 235 112 4137
imp 4077 229
spec 4139 1 1423
mp 1014 1423 1423
intro 4141
intro 4142
mp 1018 1423 4143
intro 4144
dne 4145
mp 1014 4140 4146
mp 229 4138 4147
mp 359 4148 1423
subst 229 1015 5 4136 4149
mp 225 1423 4150
intro 4151
gen 4152
mp 1021 4126 4153
intro 4154
dne 4155
intro 4156
gen 4157
intro 4158
gen 4159
mp 4039 4066 4160
intro 4161
gen 4162
mp 1221 4035 4163
intro 4164
imp 3275 89
all 4166
imp 4167 89
spec 892 364 1423
spec 4168 1 4169
= 3481 112
imp 4171 89
all 4172
imp 4173 89
= 3217 5
imp 4175 89
all 4176
imp 4177 89
* 512 112
s 4179
+ 4180 1
= 4181 1534
imp 4182 89
all 4183
imp 4184 89
+ 1539 4179
= 17 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
imp 4193 89
imp 1532 4194
imp 4195 89
imp 4196 89
imp 733 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
* 519 127
s 4206
+ 4207 1
= 4208 1623
imp 4209 89
all 4210
imp 4211 89
+ 1628 4206
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 1620 4221
imp 4222 89
imp 4223 89
imp 733 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
= 3700 1
imp 3852 4233
imp 4232 4234
imp 1714 2995
imp 4236 89
imp 4237 89
imp 733 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 104
imp 1742 4247
all 4248
imp 3895 104
imp 3023 4250
all 4251
all 4252
spec 1101 512 1423
spec 4253 127 4254
spec 4249 238 4255
spec 4235 17 4256
imp 511 1617
all 4258
all 4259
= 4208 2307
imp 4261 89
all 4262
imp 4263 89
+ 2312 4206
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 4272 89
imp 4260 4273
imp 4274 89
imp 4275 89
imp 733 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
+ 1466 519
= 169 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 1617
all 4290
all 4291
* 519 112
s 4293
+ 4294 1
+ 780 364
s 4296
* 4297 5
s 4298
= 4295 4299
imp 4300 89
all 4301
imp 4302 89
* 1 4299
+ 4304 4293
= 17 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4303 4310
imp 4311 89
imp 4312 89
imp 4292 4313
imp 4314 89
imp 4315 89
imp 733 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 1756 4324
imp 683 1711
all 4326
all 4327
imp 4328 834
imp 4329 89
imp 4330 89
imp 733 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
+ 1601 512
= 169 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 1711
all 4345
all 4346
* 690 112
s 4348
+ 4349 1
+ 1244 127
s 4351
* 4352 5
s 4353
= 4350 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 4348
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
imp 4367 89
imp 4347 4368
imp 4369 89
imp 4370 89
imp 733 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4339 4379
all 4380
imp 2755 3796
imp 4382 89
imp 4383 89
imp 733 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 683 1788
all 4393
all 4394
imp 4395 834
imp 4396 89
imp 4397 89
imp 733 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
+ 1695 512
= 169 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 1788
all 4412
all 4413
+ 1466 127
s 4415
* 4416 5
s 4417
= 1127 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 1125
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
imp 4431 89
imp 4414 4432
imp 4433 89
imp 4434 89
imp 733 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4406 4443
all 4444
all 4445
imp 3006 4446
imp 683 1849
all 4448
all 4449
imp 4450 834
imp 4451 89
imp 4452 89
imp 733 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 1121 1849
all 4462
all 4463
imp 4464 1145
imp 4465 89
imp 4466 89
imp 733 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4461 4475
all 4476
all 4477
imp 4339 4478
all 4479
spec 1162 512 1423
spec 4480 364 4481
spec 4447 112 4482
mp 4392 4483 1423
spec 4381 5 4484
spec 4325 1 4485
mp 3758 4486 1423
subst 4284 475 127 1423 4487
mp 4205 4257 4488
mp 1559 4489 1423
= 238 238
= 3481 3700
imp 4492 89
spec 4493 1 1423
refl 238
law 4495
mp 4491 4494 4496
intro 4497
subst 4178 238 17 4490 4498
mp 4174 1423 4499
intro 4500
gen 4501
mp 3760 4170 4502
intro 4503
dne 4504
mp 242 1423 4505
intro 4506
gen 4507
mp 131 1423 4508
intro 4509
dne 4510
intro 4511
intro 4512
intro 4513
gen 4514
gen 4515
gen 4516
gen 4517
gen 4518
mp 1216 4165 4519
intro 4520
+ 690 846
= 169 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 1042
all 4527
all 4528
+ 512 561
s 4530
* 4531 5
s 4532
= 1127 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 1125
= 17 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
imp 4546 89
imp 4529 4547
imp 4548 89
imp 4549 89
imp 733 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4099 4558
all 4559
imp 1158 4560
all 4561
imp 737 984
all 4563
all 4564
imp 4565 925
imp 4566 89
imp 4567 89
imp 733 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
+ 519 0
= 169 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 984
all 4582
all 4583
* 127 112
s 4585
+ 4586 1
+ 364 0
s 4588
* 4589 5
s 4590
= 4587 4591
imp 4592 89
all 4593
imp 4594 89
* 1 4591
+ 4596 4585
= 17 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4595 4602
imp 4603 89
imp 4604 89
imp 4584 4605
imp 4606 89
imp 4607 89
imp 733 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4576 4616
all 4617
ind 1158
+ 690 0
= 169 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 1042
all 4625
all 4626
+ 512 0
s 4628
* 4629 5
s 4630
= 665 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 112
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 4644 89
imp 4627 4645
imp 4646 89
imp 4647 89
imp 733 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
= 1 69
= 70 17
imp 737 1042
all 4659
all 4660
imp 4661 925
imp 4662 89
imp 4663 89
imp 733 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 937
spec 939 112 1423
spec 4673 1 4674
mp 4576 4675 1423
subst 4018 1 51 4676 4020
spec 53 5 1423
subst 4658 51 1 4677 4678
refl 59
law 4680
subst 4657 59 5 4679 4681
imp 511 1042
all 4683
all 4684
imp 4685 2350
imp 4686 89
imp 4687 89
imp 733 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
+ 17 0
= 1 3666
add0 17
law 4699
refl 4697
law 4701
subst 4698 4697 17 4700 4702
subst 4696 17 4697 4703 1423
subst 4656 5 59 4682 4704
intro 4705
gen 4706
mp 4618 4619 4707
imp 1312 1260
all 4709
all 4710
imp 4711 1359
imp 4712 89
imp 4713 89
imp 733 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 1167 1529
all 4723
all 4724
imp 4725 1572
imp 4726 89
imp 4727 89
imp 733 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 2641
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4722 4741
spec 2668 5 2669
spec 4742 1 4743
mp 4099 4744 1423
+ 780 1308
= 169 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 1260
all 4751
all 4752
+ 519 563
s 4754
* 4755 5
s 4756
= 3422 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 3420
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
imp 4770 89
imp 4753 4771
imp 4772 89
imp 4773 89
imp 733 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
+ 1244 1621
= 169 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 1529
all 4788
all 4789
s 4522
* 4791 5
s 4792
= 665 4793
imp 4794 89
all 4795
imp 4796 89
* 1 4793
+ 4798 112
= 17 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4797 4804
imp 4805 89
imp 4806 89
imp 4790 4807
imp 4808 89
imp 4809 89
imp 733 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
* 238 364
* 3700 512
= 4820 1
* 112 2597
* 127 894
= 4823 3481
subst 4127 5 2597 1423 4135
refl 4822
law 4826
subst 4824 2597 5 4825 4827
* 1 854
= 1 4823
= 4823 1
* 1015 364
* 5 127
* 4833 1
* 5 3481
= 4834 4835
spec 86 1 1423
spec 85 112 4837
spec 4836 364 4838
= 4820 2639
spec 3483 1 3484
refl 4819
law 4842
subst 4840 238 1015 4841 4843
= 1 4820
* 3700 1
* 127 59
= 4846 4847
* 3709 1
* 364 59
= 4849 4850
all 4851
spec 86 112 1423
spec 4852 1 4853
spec 4848 364 4854
subst 4845 4819 4822 4855 4843
subst 4831 4819 4832 4844 4856
subst 4831 4832 4829 4839 4857
subst 4830 4822 4829 4858 4827
subst 4821 4832 4829 4839 4844
subst 4821 4829 4822 4859 4860
subst 4821 4822 148 4828 4861
* 4206 780
s 4863
+ 4864 1
= 4865 2307
imp 4866 89
all 4867
imp 4868 89
+ 2312 4863
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 89
imp 2305 4878
imp 4879 89
imp 4880 89
imp 733 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
s 133
+ 127 168
+ 364 112
s 4892
= 4893 1
+ 17 127
+ 51 4895
+ 364 283
= 1 4897
= 4897 1
+ 51 17
+ 127 4900
+ 364 3622
= 4902 1
+ 51 133
+ 51 4892
= 4905 216
+ 1 364
= 1505 4907
spec 15 127 1423
spec 4908 17 4909
refl 4904
law 4911
subst 4906 133 4895 4910 4912
+ 364 216
+ 51 1505
= 4914 4915
+ 512 8
+ 5 1239
= 4917 4918
all 4919
spec 34 127 1423
spec 4920 51 4921
spec 4916 17 4922
subst 4903 4904 4896 4913 4923
= 4897 1505
= 283 1
+ 17 51
+ 1 112
= 113 4928
spec 15 17 1423
spec 4929 51 4930
= 1 3658
= 3658 1
s 4697
= 3667 193
refl 4934
law 4936
subst 4935 4697 17 4700 4937
addS 17 0
law 4939
subst 4933 4934 168 4938 4940
refl 4927
law 4942
subst 4932 4927 168 4941 4943
subst 4926 4927 4900 4931 4944
refl 4891
law 4946
subst 4925 168 4900 4945 4947
subst 4899 4901 4896 4924 4948
subst 4898 4891 4896 4949 4947
+ 4895 51
+ 112 364
+ 4952 51
= 4953 1
+ 17 3624
+ 112 216
+ 51 113
= 4956 4957
+ 127 8
+ 5 128
= 4959 4960
all 4961
spec 34 17 1423
spec 4962 51 4963
spec 4958 127 4964
+ 17 3663
+ 364 51
+ 112 4967
= 4968 113
spec 4908 51 4909
refl 4966
law 4971
subst 4969 3663 3624 4970 4972
+ 4952 1
+ 112 1505
= 4974 4975
+ 127 5
+ 4977 1
= 4978 4959
all 4979
spec 23 17 1423
spec 4980 127 4981
spec 4976 51 4982
subst 4954 4966 4955 4973 4983
subst 4954 4955 4896 4965 4984
s 4895
= 1 4953
+ 4895 0
s 4988
+ 4952 0
s 4990
= 4991 193
add0 4895
law 4993
refl 4989
law 4995
subst 4992 4988 4895 4994 4996
addS 4895 0
law 4998
subst 4954 4989 4986 4997 4999
refl 4951
law 5001
subst 4987 4951 4986 5000 5002
= 4893 193
refl 4890
law 5005
subst 5004 133 4895 4910 5006
subst 4894 4986 4951 5003 5007
subst 4894 4951 4896 4985 5008
subst 4894 4896 4891 4950 5009
+ 780 519
= 169 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 1260
all 5016
all 5017
+ 519 364
s 5019
* 5020 5
s 5021
= 4181 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 4179
= 17 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
imp 5035 89
imp 5018 5036
imp 5037 89
imp 5038 89
imp 733 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
+ 1244 690
= 169 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 1529
all 5053
all 5054
s 1117
* 5056 5
s 5057
= 665 5058
imp 5059 89
all 5060
imp 5061 89
* 1 5058
+ 5063 112
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5062 5069
imp 5070 89
imp 5071 89
imp 5055 5072
imp 5073 89
imp 5074 89
imp 733 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
s 5048
= 169 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 1529
all 5089
all 5090
s 5056
* 5092 5
s 5093
= 3116 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 3114
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
imp 5107 89
imp 5091 5108
imp 5109 89
imp 5110 89
imp 733 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5083 5119
imp 850 1617
all 5121
all 5122
* 112 1244
s 5124
+ 5125 1
= 5126 859
imp 5127 89
all 5128
imp 5129 89
+ 864 5124
= 17 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5130 5136
imp 5137 89
imp 5138 89
imp 5123 5139
imp 5140 89
imp 5141 89
imp 733 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 3275 5150
all 5151
spec 887 364 1423
spec 5152 133 5153
spec 5120 238 5154
= 4295 5058
imp 5156 89
all 5157
imp 5158 89
+ 5063 4293
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
imp 5167 89
imp 5055 5168
imp 5169 89
imp 5170 89
imp 733 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 4736 5179
spec 5180 1 1423
mp 4113 5181 1423
mp 5047 5155 5182
subst 4889 4890 4891 5010 5183
subst 4818 4819 148 4862 5184
intro 5185
mp 4114 1423 1423
intro 5187
intro 5188
mp 4116 1423 5189
intro 5190
dne 5191
mp 4114 5186 5192
intro 5193
mp 4113 1423 1423
intro 5195
intro 5196
mp 4116 1423 5197
intro 5198
dne 5199
mp 4113 5194 5200
intro 5201
mp 4117 5202 1423
mp 4782 1423 5203
intro 5204
gen 5205
mp 4119 4745 5206
intro 5207
dne 5208
intro 5209
gen 5210
intro 5211
gen 5212
mp 4562 4708 5213
intro 5214
gen 5215
gen 5216
gen 5217
mp 1163 4521 5218
intro 5219
imp 1346 1332
imp 5221 89
imp 5222 89
imp 733 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 1370 104
imp 5231 5232
all 5233
all 5234
imp 1100 5235
all 5236
= 562 720
imp 5238 89
all 5239
imp 5240 89
+ 725 127
= 17 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5249 89
imp 4045 5250
imp 5251 89
imp 5252 89
imp 733 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 4056 104
imp 5261 5262
all 5263
all 5264
ind 1100
= 17 1
imp 4576 937
spec 939 17 1423
spec 5268 1 5269
mp 4056 5270 1423
subst 4018 1 51 5271 4020
spec 5268 5 5269
mp 5261 5273 1423
subst 5267 51 1 5272 5274
intro 5275
intro 5276
gen 5277
gen 5278
mp 5265 5266 5279
= 17 3482
imp 5281 89
imp 4077 5282
imp 5283 89
imp 5284 89
all 5285
imp 2693 2627
imp 5287 89
imp 5288 89
imp 733 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 2686 4115
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5297 5302
imp 2491 2641
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 2196 5308
all 5309
spec 1025 112 1423
spec 5310 17 5311
spec 5303 5 5312
mp 5231 5313 1423
= 112 17
= 127 1
* 17 512
= 5317 1
subst 3332 17 2597 3345 3334
= 5317 2639
imp 2675 2942
imp 5321 89
imp 5322 89
imp 733 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 2755 2966
imp 5332 89
imp 5333 89
imp 733 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 2766 5267
imp 5342 5343
imp 3006 104
imp 3841 5345
all 5346
spec 5347 5 1423
spec 5344 1 5348
= 112 738
imp 5350 89
imp 5331 5351
mp 5331 1423 1423
intro 5353
intro 5354
mp 5352 1423 5355
intro 5356
dne 5357
mp 5331 5349 5358
mp 2686 5359 3353
refl 738
law 5361
subst 5320 5 1 5360 5362
subst 5318 2597 17 5319 5363
mp 5350 1423 1423
intro 5365
intro 5366
mp 5352 1423 5367
intro 5368
dne 5369
subst 5316 738 17 5364 5370
mp 5315 1423 5371
intro 5372
gen 5373
mp 2690 2775 5374
intro 5375
dne 5376
mp 37 1423 5377
intro 5378
gen 5379
mp 5286 5314 5380
intro 5381
dne 5382
intro 5383
intro 5384
gen 5385
gen 5386
intro 5387
gen 5388
mp 5237 5280 5389
gen 5390
mp 1102 5220 5391
intro 5392
+ 148 1
= 5394 17
imp 5395 89
all 5396
imp 5397 89
= 113 148
imp 5399 89
all 5400
imp 5401 89
= 128 146
imp 5403 89
all 5404
imp 5405 89
= 147 5
imp 5407 89
all 5408
imp 5409 89
imp 5410 635
imp 5406 5411
spec 3780 70 3781
spec 5412 5 5413
= 128 3700
imp 5415 89
all 5416
imp 5417 89
imp 229 5418
spec 259 17 1423
spec 5419 1 5420
spec 2078 1 2079
spec 97 1 1423
mp 97 5422 5423
subst 191 0 1 1423 2084
mp 191 1423 5425
intro 5426
mp 2076 5424 5427
mp 229 5421 5428
mp 5402 5414 5429
= 148 1
imp 5431 5410
spec 110 70 1423
spec 5432 5 5433
mp 1078 5434 1423
mp 5398 5430 5435
intro 5436
= 5 0
* 17 0
mul0 17
law 5440
= 148 238
refl 70
law 5443
subst 5442 1 0 1423 5444
subst 5431 5439 0 5441 5445
= 1 148
subst 5447 70 5 1423 5444
subst 5267 70 0 5446 5448
mp 5438 1423 5449
intro 5450
mp 192 5437 5451
mp 117 1423 5452
intro 5453
gen 5454
mp 1080 1423 5455
intro 5456
dne 5457
intro 5458
intro 5459
gen 5460
gen 5461
mp 1085 5393 5462
intro 5463
imp 1370 108
imp 1343 5465
all 5466
all 5467
imp 1073 5468
all 5469
imp 4565 5250
imp 5471 89
imp 5472 89
imp 733 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 4056 108
imp 5481 5482
all 5483
all 5484
ind 1073
imp 5267 121
spec 110 5 1423
spec 5487 1 5488
spec 4673 5 4674
mp 5481 5490 1423
subst 4127 5 51 5491 4135
= 51 1
refl 51
law 5494
subst 5493 51 1 5272 5495
subst 4018 51 5 5492 5496
mp 104 5489 5497
intro 5498
intro 5499
gen 5500
gen 5501
mp 5485 5486 5502
= 2834 112
imp 5504 89
all 5505
imp 5506 89
= 128 2776
imp 5508 89
all 5509
imp 5510 89
= 1505 2787
imp 5512 89
all 5513
imp 5514 89
imp 2890 3777
imp 5515 5516
= 1239 17
imp 5518 89
all 5519
imp 5520 89
imp 108 2556
imp 5521 5522
all 5523
spec 125 112 1423
spec 5524 894 5525
spec 5517 17 5526
= 112 894
imp 5316 3777
spec 110 112 1423
spec 5529 894 5530
mp 5528 5531 1423
mp 5511 5527 5532
= 2834 894
imp 5534 89
all 5535
imp 5536 89
= 2886 2776
imp 5538 89
all 5539
imp 5540 89
imp 2838 2890
imp 5541 5542
+ 2841 1
= 5544 17
imp 5545 89
all 5546
imp 5547 89
= 5544 5
imp 5549 89
all 5550
imp 5551 89
imp 108 5552
imp 5548 5553
all 5554
spec 125 894 1423
spec 5555 2597 5556
spec 5543 17 5557
spec 2911 364 2928
spec 3009 5 1423
spec 2979 1 5560
mp 2953 5561 1423
mp 2686 5562 1423
mp 108 5559 5563
mp 1504 5564 1423
mp 5537 5558 5565
mp 2825 5566 3336
mp 5507 5533 5567
intro 5568
mp 2598 5569 3345
intro 5570
mp 2686 5571 3353
intro 5572
mp 2688 5573 1423
mp 132 1423 5574
intro 5575
gen 5576
mp 2690 2775 5577
intro 5578
dne 5579
intro 5580
mp 2598 5581 3366
intro 5582
mp 1583 5583 3374
intro 5584
mp 2601 5585 1423
mp 117 1423 5586
intro 5587
gen 5588
mp 2603 2672 5589
intro 5590
dne 5591
intro 5592
intro 5593
gen 5594
gen 5595
intro 5596
gen 5597
mp 5470 5503 5598
intro 5599
gen 5600
gen 5601
mp 1077 5464 5602
intro 5603
imp 5286 89
= 112 2597
imp 5606 89
imp 2686 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
* 563 17
s 5613
= 7 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 5
= 112 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5627 89
all 5628
= 364 318
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 307 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
all 5639
spec 335 5 1423
spec 5640 1 5641
spec 333 112 5642
= 127 2639
imp 5644 89
imp 2766 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
spec 5648 1 1423
= 127 726
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 724 5656
imp 5657 89
= 512 318
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 307 5663
imp 5664 89
= 512 1034
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 1033 5670
imp 5671 89
imp 5665 5672
imp 1167 5673
all 5674
all 5675
= 169 1172
imp 5677 89
all 5678
imp 5679 89
+ 1177 17
= 127 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5680 5686
imp 5687 89
imp 5688 89
imp 5676 5689
imp 5690 89
imp 5691 89
imp 5658 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
spec 2684 17 1423
s 3628
= 718 5699
imp 5700 89
all 5701
imp 5702 89
* 1 5699
+ 5704 51
= 112 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5703 5710
imp 5711 89
* 741 127
s 5713
= 971 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 969
= 364 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 804 5727
imp 968 5728
all 5729
all 5730
imp 5731 5628
imp 5732 89
imp 5733 89
imp 5712 5734
imp 5735 89
spec 5695 5 1423
mp 5712 1423 1423
= 665 1621
imp 5739 89
all 5740
imp 5741 89
= 7 384
imp 5743 89
all 5744
imp 5745 89
* 1 384
+ 5747 5
= 512 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
* 2097 364
s 5756
= 1029 5757
imp 5758 89
all 5759
imp 5760 89
* 1 5757
+ 5762 1027
= 512 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
imp 5755 5770
imp 5742 5771
* 741 512
s 5773
= 1247 5774
imp 5775 89
all 5776
imp 5777 89
* 1 5774
+ 5779 1245
= 519 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5778 5785
imp 5786 89
imp 528 5787
imp 2721 5788
all 5789
spec 5790 5 1423
spec 5772 1 5791
= 665 690
imp 5793 89
all 5794
imp 5795 89
imp 2905 1926
imp 5796 5797
all 2050
spec 125 6 1423
spec 5799 512 5800
spec 5798 846 5801
mp 968 5802 1423
mp 3051 5803 3076
mp 1312 5792 5804
mp 804 5805 1423
intro 5806
intro 5807
gen 5808
gen 5809
mp 5731 1423 5810
mp 5627 5811 1423
intro 5812
mp 5733 5738 5813
intro 5814
mp 5736 5737 5815
intro 5816
mp 5697 5698 5817
intro 5818
mp 2686 1423 5819
* 1316 17
s 5821
= 896 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 894
= 112 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
= 562 5822
imp 5836 89
all 5837
imp 5838 89
+ 5827 127
= 112 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5839 5845
imp 5846 89
* 2611 112
s 5848
= 1303 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 364
= 127 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
= 7 5849
imp 5863 89
all 5864
imp 5865 89
+ 5854 5
= 127 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5866 5872
imp 5873 89
imp 5874 5316
imp 5862 5875
* 2725 127
s 5877
= 169 5878
imp 5879 89
all 5880
imp 5881 89
* 1 5878
+ 5883 17
= 364 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5882 5889
imp 5890 89
= 7 5878
imp 5892 89
all 5893
imp 5894 89
+ 5883 5
= 364 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 5903 104
imp 5891 5904
all 5905
= 169 384
imp 5907 89
all 5908
imp 5909 89
+ 5747 17
= 512 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5910 5916
imp 5917 89
imp 5755 104
imp 5918 5919
all 5920
all 5921
= 519 462
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 460 5927
imp 5928 89
= 519 617
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 616 5934
imp 5935 89
imp 5936 104
imp 5929 5937
all 5938
all 5939
all 5940
spec 630 17 1423
spec 5941 5 5942
spec 5922 561 5943
spec 5906 112 5944
spec 5876 2597 5945
mp 5847 5946 1423
= 1303 563
imp 5948 89
all 5949
imp 5950 89
= 1932 846
imp 5952 89
all 5953
imp 5954 89
* 846 112
s 5956
= 7 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 5
= 127 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
= 817 5849
imp 5971 89
all 5972
imp 5973 89
+ 5854 815
= 127 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5974 5980
imp 5981 89
imp 5970 5982
imp 5955 5983
imp 1312 5728
all 5985
spec 5986 127 1423
spec 5984 1 5987
spec 92 561 1423
mp 5951 5988 5989
mp 5627 5990 1423
mp 5835 5947 5991
mp 5606 5820 5992
intro 5993
mp 5609 5651 5994
intro 5995
mp 5650 1423 5996
intro 5997
gen 5998
mp 5629 5643 5999
intro 6000
dne 6001
intro 6002
mp 952 1423 1423
intro 6004
intro 6005
mp 954 1423 6006
intro 6007
dne 6008
mp 952 6003 6009
intro 6010
mp 853 1423 1423
intro 6012
intro 6013
mp 954 1423 6014
intro 6015
dne 6016
mp 853 6011 6017
intro 6018
mp 955 1423 1423
intro 6020
intro 6021
mp 957 1423 6022
intro 6023
dne 6024
mp 955 6019 6025
intro 6026
mp 733 1423 1423
intro 6028
intro 6029
mp 957 1423 6030
intro 6031
dne 6032
mp 733 6027 6033
intro 6034
mp 958 6035 1423
mp 5612 1423 6036
intro 6037
gen 6038
mp 960 1423 6039
intro 6040
dne 6041
mp 5605 1423 6042
intro 6043
gen 6044
mp 963 1423 6045
intro 6046
dne 6047
intro 6048
gen 6049
gen 6050
gen 6051
mp 1026 5604 6052
intro 6053
= 5 51
= 17 51
= 562 5699
imp 6057 89
all 6058
imp 6059 89
+ 5704 127
= 112 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
= 7 5699
imp 6069 89
all 6070
imp 6071 89
+ 5704 5
= 112 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
= 112 1
imp 6080 6081
imp 6068 6082
* 51 112
s 6084
= 169 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 17
= 127 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
= 7 6085
imp 6099 89
all 6100
imp 6101 89
+ 6090 5
= 127 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6102 6108
imp 6109 89
imp 6110 104
imp 6098 6111
all 6112
= 512 462
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 460 6118
imp 6119 89
= 512 617
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 616 6125
imp 6126 89
imp 6127 104
imp 6120 6128
all 6129
all 6130
all 6131
spec 630 5 1423
spec 6132 1 6133
spec 628 0 6134
spec 6113 17 6135
spec 6083 51 6136
mp 924 6137 1423
mp 733 6138 1423
intro 6139
mp 924 1423 1423
intro 6141
intro 6142
mp 926 1423 6143
intro 6144
dne 6145
mp 924 6140 6146
intro 6147
mp 912 1423 1423
intro 6149
intro 6150
mp 926 1423 6151
intro 6152
dne 6153
mp 912 6148 6154
intro 6155
mp 927 1423 1423
intro 6157
intro 6158
mp 929 1423 6159
intro 6160
dne 6161
mp 927 6156 6162
intro 6163
mp 929 1423 6030
intro 6165
dne 6166
mp 733 6164 6167
intro 6168
mp 930 6169 1423
mp 6056 1423 6170
intro 6171
gen 6172
mp 932 1423 6173
intro 6174
dne 6175
mp 6055 1423 6176
intro 6177
gen 6178
mp 935 1423 6179
intro 6180
dne 6181
intro 6182
gen 6183
gen 6184
mp 940 6054 6185
intro 6186
imp 964 89
all 6188
imp 6189 89
imp 891 6190
all 6191
imp 936 89
all 6193
imp 6194 89
ind 891
spec 6193 51 1423
spec 772 1 1423
mp 772 6197 6198
intro 6199
mp 6195 6196 6200
imp 1370 89
all 6202
imp 6203 89
spec 6202 3656 1423
* 112 512
s 6206
+ 6207 1
= 6208 1318
imp 6209 89
all 6210
imp 6211 89
+ 1323 6206
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6212 6218
imp 6219 89
imp 6220 89
imp 1346 6221
imp 6222 89
imp 6223 89
imp 733 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 1014 6232
* 112 519
s 6234
+ 6235 1
= 6236 859
imp 6237 89
all 6238
imp 6239 89
+ 864 6234
= 17 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 6240 6246
imp 6247 89
imp 6248 89
imp 4088 6249
imp 6250 89
imp 6251 89
imp 733 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 1116 6260
all 6261
spec 887 17 1423
spec 6262 5 6263
spec 6233 1 6264
mp 845 6265 1423
mp 884 6205 6266
intro 6267
mp 6204 1423 6268
intro 6269
gen 6270
mp 890 1423 6271
intro 6272
dne 6273
intro 6274
gen 6275
mp 6192 6201 6276
gen 6277
mp 893 6187 6278
intro 6279
* 127 512
s 6281
+ 6282 1
= 6283 1318
imp 6284 89
all 6285
imp 6286 89
+ 1323 6281
= 17 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6295 89
imp 1346 6296
imp 6297 89
imp 6298 89
imp 733 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
* 364 519
s 6308
+ 6309 1
= 6310 2613
imp 6311 89
all 6312
imp 6313 89
+ 2618 6308
= 17 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6314 6320
imp 6321 89
imp 6322 89
imp 2693 6323
imp 6324 89
imp 6325 89
imp 733 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
= 7 381
imp 6335 89
all 6336
imp 6337 89
* 1 381
+ 6339 5
= 512 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
imp 6347 325
imp 2607 6348
all 6349
all 6350
imp 6351 89
imp 6322 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 528 325
imp 2721 6360
all 6361
all 6362
imp 6363 89
imp 2740 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
= 780 692
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 689 6377
imp 6378 89
imp 6379 325
imp 683 6380
all 6381
all 6382
imp 6383 89
imp 679 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
all 6392
all 6393
spec 715 5 1423
spec 6394 1 6395
spec 713 283 6396
spec 6372 3473 6397
* 512 690
s 6399
+ 6400 1
= 6401 2727
imp 6402 89
all 6403
imp 6404 89
+ 2732 6399
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6413 89
imp 2724 6414
imp 6415 89
imp 6416 89
imp 733 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
= 169 2272
imp 6426 89
all 6427
imp 6428 89
imp 6429 1529
all 6430
all 6431
* 519 780
s 6433
+ 6434 1
s 1621
* 6436 5
s 6437
= 6435 6438
imp 6439 89
all 6440
imp 6441 89
* 1 6438
+ 6443 6433
= 17 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6442 6449
imp 6450 89
imp 6451 89
imp 6432 6452
imp 6453 89
imp 6454 89
imp 733 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
= 112 726
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 724 6468
imp 6469 89
= 364 1252
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 1251 6475
imp 6476 89
imp 5636 6477
imp 2721 6478
all 6479
all 6480
= 112 6406
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6405 6486
imp 6487 89
imp 6488 89
imp 6481 6489
imp 6490 89
imp 6491 89
imp 6470 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
spec 6461 5 1423
spec 6495 1 1423
= 718 6085
imp 6500 89
all 6501
imp 6502 89
+ 6090 51
= 127 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
= 216 846
imp 6512 89
all 6513
imp 6514 89
* 51 127
s 6516
= 7 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 5
= 364 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
imp 6530 6080
imp 3282 6531
spec 6350 0 1423
spec 6532 51 6533
spec 220 364 1423
mp 6515 6534 6535
mp 6511 6536 1423
mp 733 1423 6537
= 5 519
imp 6539 89
* 741 364
s 6541
= 1029 6542
imp 6543 89
all 6544
imp 6545 89
* 1 6542
+ 6547 1027
= 512 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
+ 741 1
= 6556 1621
imp 6557 89
all 6558
imp 6559 89
+ 2097 1
= 6561 1715
imp 6562 89
all 6563
imp 6564 89
* 2097 512
s 6566
= 7 6567
imp 6568 89
all 6569
imp 6570 89
* 1 6567
+ 6572 5
= 519 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6571 6578
imp 6579 89
* 2097 127
s 6581
= 7 6582
imp 6583 89
all 6584
imp 6585 89
* 1 6582
+ 6587 5
= 364 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6586 6593
imp 6594 89
imp 6580 6595
imp 6565 6596
* 1 690
imp 699 6347
imp 6429 6599
all 6600
spec 6601 6 1423
spec 6597 6598 6602
= 6561 6
imp 6604 89
all 6605
imp 6606 89
imp 1926 6607
spec 175 6 1423
spec 6608 519 6609
mp 1167 6610 1423
mp 6560 6603 6611
= 665 780
imp 6613 89
all 6614
imp 6615 89
* 283 512
s 6617
= 7 6618
imp 6619 89
all 6620
imp 6621 89
* 1 6618
+ 6623 5
= 519 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6622 6629
imp 6630 89
= 1247 6567
imp 6632 89
all 6633
imp 6634 89
+ 6572 1245
= 519 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6631 6643
imp 6616 6644
* 741 519
s 6646
= 1516 6647
imp 6648 89
all 6649
imp 6650 89
* 1 6647
+ 6652 1514
= 690 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6651 6658
imp 6659 89
imp 699 6660
imp 1600 6661
all 6662
spec 6663 5 1423
spec 6645 1 6664
mp 1167 6665 1423
all 6601
s 1466
= 169 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 790
all 6673
all 6674
= 665 1715
imp 6676 89
all 6677
imp 6678 89
imp 624 6631
imp 6679 6680
imp 6675 6681
s 1601
= 169 6683
imp 6684 89
all 6685
imp 6686 89
imp 1451 699
imp 6687 6688
all 6689
all 6690
imp 6347 699
imp 6429 6692
imp 6691 6693
all 6694
* 168 1244
s 6696
= 7 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 5
= 1466 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
imp 6710 789
imp 511 6711
all 6712
all 6713
imp 528 789
imp 797 6715
imp 6714 6716
all 6717
all 6718
* 168 1466
s 6720
= 7 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 5
= 1601 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
= 1244 521
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 518 6739
imp 6740 89
imp 6734 6741
imp 511 6742
all 6743
all 6744
= 690 643
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 641 6750
imp 6751 89
imp 6752 1451
imp 797 6753
imp 6745 6754
all 6755
all 6756
all 6757
* 168 1601
s 6759
= 7 6760
imp 6761 89
all 6762
imp 6763 89
* 1 6760
+ 6765 5
= 1695 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6764 6771
imp 6772 89
imp 6773 528
imp 511 6774
all 6775
all 6776
imp 804 6710
imp 797 6778
imp 6777 6779
all 6780
all 6781
all 6782
all 6783
= 1772 782
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 779 6789
imp 6790 89
imp 6791 528
imp 511 6792
all 6793
all 6794
= 1601 521
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 518 6800
imp 6801 89
imp 804 6802
imp 797 6803
imp 6795 6804
all 6805
all 6806
all 6807
all 6808
all 6809
spec 813 364 1423
spec 6810 127 6811
spec 6784 112 6812
spec 6758 17 6813
spec 6719 1308 6814
spec 6695 5 6815
spec 6682 1 6816
mp 6667 6817 1423
mp 2607 6818 1423
mp 325 6819 1423
mp 6347 6666 6820
mp 6555 6612 6821
intro 6822
= 25 690
imp 6824 89
all 6825
imp 6826 89
imp 5267 89
imp 6828 1926
imp 121 6829
spec 210 5 1423
spec 6830 519 6831
= 665 6
imp 6833 89
all 6834
imp 6835 89
imp 6836 121
spec 252 5 1423
spec 6837 519 6838
mp 2607 6839 1423
mp 6827 6832 6840
mp 6540 6841 1423
mp 1167 6823 6842
mp 1041 1423 6843
intro 6844
* 17 1244
s 6846
+ 6847 1
s 6
* 6849 127
s 6850
= 6848 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 6846
= 364 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
subst 4127 5 519 1423 4135
s 1715
* 6866 127
s 6867
= 1247 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 1245
= 364 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
* 1621 112
s 6882
= 7 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 5
= 127 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
= 1968 6883
imp 6897 89
all 6898
imp 6899 89
+ 6888 519
= 127 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6900 6906
imp 6907 89
* 1715 127
s 6909
= 2200 6910
imp 6911 89
all 6912
imp 6913 89
* 1 6910
+ 6915 690
= 364 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6914 6921
imp 6922 89
= 7 6910
imp 6924 89
all 6925
imp 6926 89
+ 6915 5
= 364 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
= 519 1
imp 6935 6936
imp 6923 6937
* 2272 364
s 6939
= 169 6940
imp 6941 89
all 6942
imp 6943 89
* 1 6940
+ 6945 17
= 512 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6944 6951
imp 6952 89
= 7 6940
imp 6954 89
all 6955
imp 6956 89
+ 6945 5
= 512 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6957 6963
imp 6964 89
imp 6965 104
imp 6953 6966
all 6967
= 169 6618
imp 6969 89
all 6970
imp 6971 89
+ 6623 17
= 519 6973
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 6972 6978
imp 6979 89
imp 6631 104
imp 6980 6981
all 6982
all 6983
= 690 462
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 460 6989
imp 6990 89
= 690 617
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 616 6996
imp 6997 89
imp 6998 104
imp 6991 6999
all 7000
all 7001
all 7002
spec 630 112 1423
spec 7003 17 7004
spec 6984 519 7005
spec 6968 512 7006
spec 6938 1 7007
* 1621 364
s 7009
= 1968 7010
imp 7011 89
all 7012
imp 7013 89
* 1 7010
+ 7015 519
= 512 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
= 2200 1621
imp 7024 89
all 7025
imp 7026 89
= 2237 1715
imp 7028 89
all 7029
imp 7030 89
* 1715 512
s 7032
= 7 7033
imp 7034 89
all 7035
imp 7036 89
* 1 7033
+ 7038 5
= 519 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7037 7044
imp 7045 89
imp 7046 6935
imp 7031 7047
spec 6601 519 1423
spec 7048 512 7049
spec 92 1308 1423
mp 7027 7050 7051
mp 7023 7052 1423
mp 6908 7008 7053
= 169 425
imp 7055 89
all 7056
imp 7057 89
* 1 425
+ 7059 17
= 364 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
subst 7067 5 519 1423 1423
mp 6896 7054 7068
subst 6881 512 1 7069 1423
subst 6864 519 5 6865 7070
mp 1041 1423 7071
intro 7072
mp 6540 6845 7073
intro 7074
dne 7075
intro 7076
intro 7077
gen 7078
gen 7079
mp 2693 1423 7080
mp 6322 7081 1423
intro 7082
mp 6325 6538 7083
intro 7084
mp 6328 6499 7085
intro 7086
mp 6497 6498 7087
intro 7088
intro 7089
mp 6351 1423 1423
intro 7091
intro 7092
mp 6353 1423 7093
intro 7094
dne 7095
mp 6351 7090 7096
intro 7097
mp 6322 1423 1423
intro 7099
intro 7100
mp 6353 1423 7101
intro 7102
dne 7103
mp 6322 7098 7104
intro 7105
mp 6354 7106 1423
mp 6463 1423 7107
intro 7108
gen 7109
mp 6356 1423 7110
intro 7111
dne 7112
mp 6425 1423 7113
intro 7114
gen 7115
mp 6359 6398 7116
intro 7117
dne 7118
intro 7119
mp 679 1423 1423
intro 7121
intro 7122
mp 835 1423 7123
intro 7124
dne 7125
mp 679 7120 7126
intro 7127
mp 833 1423 1423
intro 7129
intro 7130
mp 835 1423 7131
intro 7132
dne 7133
mp 833 7128 7134
intro 7135
mp 836 1423 1423
intro 7137
intro 7138
mp 838 1423 7139
intro 7140
dne 7141
mp 836 7136 7142
intro 7143
mp 838 1423 6030
intro 7145
dne 7146
mp 733 7144 7147
intro 7148
mp 839 7149 1423
mp 6334 1423 7150
intro 7151
gen 7152
mp 841 1423 7153
intro 7154
dne 7155
mp 6307 1423 7156
intro 7157
gen 7158
mp 844 1423 7159
intro 7160
dne 7161
intro 7162
gen 7163
gen 7164
gen 7165
mp 888 6280 7166
intro 7167
* 283 519
s 7169
= 7 7170
imp 7171 89
all 7172
imp 7173 89
* 1 7170
+ 7175 5
= 690 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7174 7181
imp 7182 89
imp 7183 89
all 7184
imp 789 89
all 7186
imp 7187 89
= 1244 318
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 307 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
all 7198
spec 335 512 1423
spec 7199 364 7200
spec 7188 5 7201
= 169 7170
imp 7203 89
all 7204
imp 7205 89
+ 7175 17
= 690 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
* 561 690
s 7215
= 7 7216
imp 7217 89
all 7218
imp 7219 89
* 1 7216
+ 7221 5
= 780 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7220 7227
imp 7228 89
* 561 512
s 7230
= 169 7231
imp 7232 89
all 7233
imp 7234 89
* 1 7231
+ 7236 17
= 519 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7235 7242
imp 7243 89
= 7 7231
imp 7245 89
all 7246
imp 7247 89
+ 7236 5
= 519 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7248 7254
imp 7255 89
imp 7256 104
imp 7244 7257
* 563 519
s 7259
= 169 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 17
= 690 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
= 7 7260
imp 7274 89
all 7275
imp 7276 89
+ 7265 5
= 690 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 104
imp 7273 7286
all 7287
* 283 690
s 7289
= 169 7290
imp 7291 89
all 7292
imp 7293 89
* 1 7290
+ 7295 17
= 780 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7294 7301
imp 7302 89
= 7 7290
imp 7304 89
all 7305
imp 7306 89
+ 7295 5
= 780 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
imp 7315 104
imp 7303 7316
all 7317
all 7318
= 1244 462
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 460 7324
imp 7325 89
= 1244 617
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 616 7331
imp 7332 89
imp 7333 104
imp 7326 7334
all 7335
all 7336
all 7337
spec 630 364 1423
spec 7338 127 7339
spec 7319 17 7340
spec 7288 1 7341
spec 7258 5 7342
= 665 127
imp 7344 89
all 7345
imp 7346 89
= 562 364
imp 7348 89
all 7349
imp 7350 89
imp 7229 7256
imp 7351 7352
imp 683 6688
all 7354
spec 7355 17 1423
spec 7353 1 7356
mp 7347 7357 1423
mp 7183 7358 1423
mp 5755 7343 7359
mp 5918 7360 1423
subst 7229 1 5 7361 1423
mp 7214 1423 7362
intro 7363
gen 7364
mp 7185 7202 7365
intro 7366
dne 7367
intro 7368
intro 7369
intro 7370
gen 7371
gen 7372
gen 7373
gen 7374
gen 7375
gen 7376
gen 7377
mp 814 7168 7378
intro 7379
= 51 726
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 724 7385
imp 7386 89
= 51 318
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 307 7392
imp 7393 89
s 4833
+ 7395 1
= 7396 743
imp 7397 89
all 7398
imp 7399 89
+ 748 4833
= 51 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
imp 7394 7408
imp 737 7409
all 7410
all 7411
imp 7387 89
imp 7412 7413
imp 7414 89
imp 7415 89
imp 7387 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
spec 770 51 1423
* 51 51
s 7423
= 718 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 51
= 51 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
* 168 51
s 7438
= 7 7439
imp 7440 89
all 7441
imp 7442 89
* 1 7439
+ 7444 5
= 51 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7443 7450
imp 7451 89
+ 3491 1
* 741 51
s 7454
= 7453 7455
imp 7456 89
all 7457
imp 7458 89
* 1 7455
+ 7460 3468
= 51 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7459 7466
imp 7467 89
imp 7452 7468
imp 737 7469
all 7470
all 7471
imp 7437 89
imp 7472 7473
imp 7474 89
imp 7475 89
imp 7437 7476
imp 7477 89
spec 7419 51 1423
+ 717 0
= 7480 7424
spec 7426 0 1423
= 7480 1
+ 51 51
= 1 7424
= 7424 1
= 1 7484
= 7484 1
+ 51 0
s 7489
= 7490 193
add0 51
law 7492
refl 7490
law 7494
subst 7491 7489 51 7493 7495
addS 51 0
law 7497
subst 7488 7490 717 7496 7498
refl 7484
law 7500
subst 7487 7484 717 7499 7501
= 7424 193
spec 56 51 1423
refl 7424
law 7505
subst 7503 7423 51 7504 7506
subst 7486 717 7484 7502 7507
subst 7485 7424 7484 7508 7506
+ 7484 0
add0 7484
law 7511
+ 1 0
= 7480 7513
refl 7480
law 7515
subst 7514 717 7484 7502 7516
subst 7483 7510 7484 7512 7517
subst 7483 7484 7424 7509 7518
mp 7481 7482 7519
intro 7520
mp 7428 1423 7521
* 0 7424
+ 7523 51
= 51 7524
spec 7432 0 1423
= 1 7524
= 7524 1
+ 0 51
spec 3 51 1423
= 7524 3479
= 7523 1
* 0 7484
spec 49 7484 1423
= 7523 48
refl 7523
law 7536
subst 7535 7424 7484 7508 7537
subst 7532 7533 0 7534 7538
refl 7524
law 7540
subst 7531 7523 0 7539 7541
subst 7528 7529 51 7530 7542
subst 7527 7524 51 7543 7541
mp 7525 7526 7544
intro 7545
mp 7434 7522 7546
intro 7547
mp 7437 1423 7548
= 169 17
imp 7550 89
all 7551
imp 7552 89
spec 181 5 1423
= 2 17
imp 7555 89
all 7556
imp 7557 89
= 665 0
imp 7559 89
all 7560
imp 7561 89
imp 97 1926
imp 7562 7563
spec 5799 0 5800
spec 7564 5 7565
mp 737 7566 1423
spec 97 5 1423
mp 7558 7567 7568
mp 7553 7554 7569
intro 7570
dne 7571
intro 7572
intro 7573
gen 7574
gen 7575
mp 7472 1423 7576
mp 7437 7577 7548
intro 7578
mp 7475 7549 7579
intro 7580
mp 7478 7479 7581
intro 7582
mp 7421 7422 7583
intro 7584
gen 7585
mp 773 7380 7586
intro 7587
imp 363 268
imp 229 7589
all 7590
+ 364 17
+ 7592 1
= 7593 5
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7591 7598
imp 7599 89
imp 7600 89
imp 229 7601
imp 7602 89
imp 7603 89
all 7604
+ 512 112
+ 7606 1
= 7607 5
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 271 7612
imp 7613 89
imp 7614 89
imp 229 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
spec 281 113 1423
spec 7620 5 7621
imp 1057 1428
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 699 650
imp 683 7631
all 7632
all 7633
imp 7634 89
all 7635
= 8 364
imp 7637 89
all 7638
imp 7639 89
imp 7640 268
imp 229 7641
all 7642
imp 789 650
imp 968 7644
all 7645
all 7646
imp 7647 89
all 7648
imp 7649 89
imp 2556 7650
imp 7643 7651
imp 229 7652
imp 1451 650
imp 511 7654
all 7655
all 7656
imp 7657 89
all 7658
imp 7659 89
imp 2566 7660
imp 271 7661
imp 229 7662
all 7663
= 1466 521
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 518 7669
imp 7670 89
imp 7671 650
imp 511 7672
all 7673
all 7674
imp 7675 89
all 7676
imp 7677 89
imp 2905 7678
imp 271 7679
imp 229 7680
all 7681
all 7682
spec 663 127 1423
spec 7683 112 7684
spec 7664 17 7685
spec 7653 1 7686
mp 229 7687 1423
mp 7591 7688 1423
= 1505 7592
imp 7690 89
all 7691
imp 7692 89
= 1239 7606
imp 7694 89
all 7695
imp 7696 89
imp 7611 2556
imp 7697 7698
spec 2569 4977 2570
spec 7699 1 7700
= 4977 4977
spec 7691 5 1423
refl 4977
law 7704
mp 7702 7703 7705
intro 7706
mp 7693 7701 7707
mp 7597 7708 1423
mp 3777 7689 7709
= 1303 1172
imp 7711 89
all 7712
imp 7713 89
+ 1177 364
= 17 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7714 7720
imp 7721 89
imp 1167 1452
all 7723
all 7724
imp 7725 89
imp 7722 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
s 3404
= 562 7735
imp 7736 89
all 7737
imp 7738 89
* 1 7735
+ 7740 127
= 5 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7739 7746
imp 7747 89
= 127 6340
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 6338 7753
imp 7754 89
= 112 6340
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 6338 7760
imp 7761 89
imp 7755 7762
imp 968 7763
all 7764
all 7765
imp 7766 89
imp 7748 7767
imp 7768 89
imp 7769 89
all 7770
imp 7640 416
imp 229 7772
all 7773
= 8 512
imp 7775 89
all 7776
imp 7777 89
imp 7778 497
imp 229 7779
all 7780
* 846 127
s 7782
= 169 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 17
= 5 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
= 364 521
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 518 7801
imp 7802 89
imp 7803 535
imp 1167 7804
all 7805
all 7806
imp 7807 89
imp 7796 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 264 7813
imp 7781 7814
imp 493 7815
imp 264 368
imp 229 7817
all 7818
= 5 5911
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 5910 7824
imp 7825 89
= 512 692
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 689 7831
imp 7832 89
= 112 692
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 689 7838
imp 7839 89
imp 7833 7840
imp 511 7841
all 7842
all 7843
imp 7844 89
imp 7826 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 363 7850
imp 7819 7851
imp 359 7852
all 7853
spec 551 1 1423
spec 550 5 7855
spec 7854 112 7856
spec 7816 17 7857
mp 225 7858 1423
mp 7774 7859 1423
= 7607 17
imp 7861 89
all 7862
imp 7863 89
= 113 7606
imp 7865 89
all 7866
imp 7867 89
+ 519 127
= 128 7869
imp 7870 89
all 7871
imp 7872 89
+ 7869 1
= 7874 5
imp 7875 89
all 7876
imp 7877 89
imp 7878 635
imp 7873 7879
spec 3780 7592 3781
spec 7880 5 7881
+ 17 364
= 7883 7592
spec 7866 364 1423
spec 4929 364 4930
mp 7884 7885 7886
intro 7887
mp 7868 7882 7888
mp 7864 7889 1423
mp 117 7860 7890
= 1932 1534
imp 7892 89
all 7893
imp 7894 89
+ 1539 512
= 17 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7895 7901
imp 7902 89
imp 6710 325
imp 1513 7904
all 7905
all 7906
imp 7907 89
imp 7903 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
spec 7914 1 1423
imp 789 7762
imp 968 7918
all 7919
all 7920
imp 7921 89
imp 7748 7922
imp 7923 89
spec 7729 17 1423
mp 7748 1423 1423
= 364 6624
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 6622 7931
imp 7932 89
= 127 6624
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 6622 7938
imp 7939 89
imp 7933 7940
imp 5796 7941
= 364 692
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 689 7947
imp 7948 89
imp 7833 7949
imp 1513 7950
all 7951
spec 7952 5 1423
spec 7942 1 7953
mp 968 7954 1423
* 283 780
s 7956
= 7 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 5
= 1244 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
imp 7970 7933
imp 5796 7971
imp 6710 7833
imp 1513 7973
all 7974
spec 7975 5 1423
spec 7972 1 7976
mp 968 7977 1423
mp 789 7978 1423
mp 7755 7955 7979
intro 7980
intro 7981
gen 7982
gen 7983
mp 7921 7926 7984
intro 7985
mp 7924 7925 7986
intro 7987
mp 7731 7917 7988
intro 7989
intro 7990
mp 7766 1423 1423
intro 7992
intro 7993
mp 7768 1423 7994
intro 7995
dne 7996
mp 7766 7991 7997
intro 7998
intro 7926
intro 8000
mp 7768 1423 8001
intro 8002
dne 8003
mp 7748 7999 8004
intro 8005
mp 7769 8006 1423
mp 7916 1423 8007
intro 8008
gen 8009
mp 7771 7891 8010
intro 8011
dne 8012
mp 7734 1423 8013
intro 8014
gen 8015
mp 7636 7710 8016
intro 8017
dne 8018
intro 8019
mp 7597 1423 1423
intro 8021
intro 8022
mp 7599 1423 8023
intro 8024
dne 8025
mp 7597 8020 8026
intro 8027
mp 7591 1423 1423
intro 8029
intro 8030
mp 7599 1423 8031
intro 8032
dne 8033
mp 7591 8028 8034
intro 8035
mp 7600 1423 1423
intro 8037
intro 8038
mp 7602 1423 8039
intro 8040
dne 8041
mp 7600 8036 8042
intro 8043
mp 229 1423 1423
intro 8045
intro 8046
mp 7602 1423 8047
intro 8048
dne 8049
mp 229 8044 8050
intro 8051
mp 7603 8052 1423
mp 7630 1423 8053
intro 8054
gen 8055
mp 7605 7622 8056
intro 8057
dne 8058
gen 8059
gen 8060
gen 8061
gen 8062
mp 716 7588 8063
intro 8064
= 169 127
imp 8066 89
all 8067
imp 8068 89
imp 699 7762
imp 8069 8070
all 8071
all 8072
imp 8073 89
all 8074
imp 8075 89
imp 264 8076
all 8077
= 25 17
imp 8079 89
all 8080
imp 8081 89
spec 8077 5 1423
spec 92 5 1423
mp 8082 8083 8084
intro 8085
= 169 561
imp 8087 89
all 8088
imp 8089 89
imp 8090 8070
all 8091
all 8092
imp 8093 89
all 8094
imp 8095 89
imp 423 8096
imp 8077 8097
all 8098
imp 737 651
all 8100
all 8101
imp 8102 89
all 8103
imp 8104 89
imp 7558 8105
ind 8077
= 0 318
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 307 8112
imp 8113 89
imp 6347 8114
imp 737 8115
all 8116
all 8117
spec 8103 0 1423
mp 8118 8119 7576
intro 8120
intro 8121
mp 8106 8107 8122
mp 264 1423 1423
imp 789 535
imp 2093 8125
all 8126
all 8127
imp 8128 89
all 8129
imp 8130 89
imp 6631 89
all 8132
imp 699 89
all 8134
imp 8135 89
= 780 318
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 307 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
all 8146
spec 335 364 1423
spec 8147 127 8148
spec 8136 5 8149
imp 1451 7840
imp 850 8151
all 8152
all 8153
imp 8154 89
all 8155
imp 8156 89
* 561 364
s 8158
= 169 8159
imp 8160 89
all 8161
imp 8162 89
* 1 8159
+ 8164 17
= 5 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8163 8170
imp 8171 89
imp 7949 7840
imp 683 8173
all 8174
all 8175
imp 8176 89
imp 8172 8177
imp 8178 89
imp 8179 89
all 8180
= 59 512
imp 8182 89
all 8183
imp 8184 89
imp 7640 8185
imp 229 8186
all 8187
* 563 512
s 8189
= 169 8190
imp 8191 89
all 8192
imp 8193 89
* 1 8190
+ 8195 17
= 5 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8194 8201
imp 8202 89
= 512 782
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 779 8208
imp 8209 89
= 112 782
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 779 8215
imp 8216 89
imp 8210 8217
imp 968 8218
all 8219
all 8220
imp 8221 89
imp 8203 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 7640 8227
imp 8188 8228
imp 1225 8229
= 59 519
imp 8231 89
all 8232
imp 8233 89
imp 264 8234
imp 229 8235
all 8236
= 5 7207
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 7206 8242
imp 8243 89
= 519 1444
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 1442 8249
imp 8250 89
= 112 1444
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 1442 8256
imp 8257 89
imp 8251 8258
imp 511 8259
all 8260
all 8261
imp 8262 89
imp 8244 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 7778 8268
imp 8237 8269
imp 2392 8270
all 8271
= 690 521
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 518 8277
imp 8278 89
imp 8279 535
imp 511 8280
all 8281
all 8282
imp 8283 89
imp 507 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 264 8289
imp 500 8290
imp 493 8291
all 8292
all 8293
spec 551 5 1423
spec 8294 112 8295
spec 8272 17 8296
spec 8230 1 8297
mp 359 8298 1423
= 8 519
imp 8300 89
all 8301
imp 8302 89
imp 8303 8185
imp 229 8304
spec 8305 1 1423
mp 229 8306 1423
= 128 512
imp 8308 89
all 8309
imp 8310 89
= 25 364
imp 8312 89
all 8313
imp 8314 89
imp 3777 108
imp 8315 8316
spec 125 1 1423
spec 124 112 8318
spec 8317 364 8319
mp 363 8320 1423
mp 8311 8321 1423
mp 7778 8307 8322
intro 8323
intro 8324
gen 8325
mp 371 8299 8326
= 1500 127
imp 8328 89
all 8329
imp 8330 89
imp 2905 108
imp 6827 8332
spec 124 512 8318
spec 8333 112 8334
* 561 519
s 8336
= 7 8337
imp 8338 89
all 8339
imp 8340 89
* 1 8337
+ 8342 5
= 690 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8341 8348
imp 8349 89
= 8 690
imp 8351 89
all 8352
imp 8353 89
imp 8350 8354
= 8 780
imp 8356 89
all 8357
imp 8358 89
imp 789 8359
all 8360
= 8 1244
imp 8362 89
all 8363
imp 8364 89
imp 7195 8365
all 8366
all 8367
spec 556 512 1423
spec 8368 364 8369
spec 8361 17 8370
spec 8355 1 8371
mp 6631 8372 1423
mp 8303 8335 8373
mp 8331 8374 1423
mp 363 8327 8375
imp 6710 8217
imp 1312 8377
all 8378
all 8379
imp 8380 89
all 8381
imp 8382 89
spec 8381 1 1423
= 5 364
imp 8385 89
= 665 519
imp 8387 89
all 8388
imp 8389 89
= 512 7308
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 7307 8395
imp 8396 89
= 127 7308
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 7307 8402
imp 8403 89
imp 8397 8404
imp 8390 8405
= 364 1444
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 1442 8411
imp 8412 89
imp 8251 8413
imp 1167 8414
all 8415
spec 8416 5 1423
spec 8406 1 8417
mp 683 8418 1423
* 283 1244
s 8420
= 7 8421
imp 8422 89
all 8423
imp 8424 89
* 1 8421
+ 8426 5
= 1466 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8425 8432
imp 8433 89
imp 8434 8397
imp 8390 8435
imp 6734 8251
imp 1167 8437
all 8438
spec 8439 5 1423
spec 8436 1 8440
mp 683 8441 1423
mp 1451 8442 1423
mp 7949 8419 8443
intro 8444
= 25 512
imp 8446 89
all 8447
imp 8448 89
spec 6830 364 6831
spec 6837 364 6838
mp 850 8451 1423
mp 8449 8450 8452
mp 8386 8453 1423
mp 683 8445 8454
mp 7840 1423 8455
intro 8456
* 6 690
s 8458
= 169 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 17
= 127 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
subst 4127 5 364 1423 4135
* 846 780
s 8474
= 7 8475
imp 8476 89
all 8477
imp 8478 89
* 1 8475
+ 8480 5
= 1244 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8479 8486
imp 8487 89
* 1308 690
s 8489
= 7 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 5
= 127 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 562 8475
imp 8504 89
all 8505
imp 8506 89
+ 8480 127
= 1244 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
* 1308 1244
s 8516
= 1303 8517
imp 8518 89
all 8519
imp 8520 89
* 1 8517
+ 8522 364
= 1466 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8521 8528
imp 8529 89
= 7 8517
imp 8531 89
all 8532
imp 8533 89
+ 8522 5
= 1466 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
imp 8542 5316
imp 8530 8543
* 1621 1466
s 8545
= 169 8546
imp 8547 89
all 8548
imp 8549 89
* 1 8546
+ 8551 17
= 1601 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8550 8557
imp 8558 89
= 7 8546
imp 8560 89
all 8561
imp 8562 89
+ 8551 5
= 1601 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
imp 8571 104
imp 8559 8572
all 8573
* 283 1601
s 8575
= 169 8576
imp 8577 89
all 8578
imp 8579 89
* 1 8576
+ 8581 17
= 1695 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
= 7 8576
imp 8590 89
all 8591
imp 8592 89
+ 8581 5
= 1695 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8593 8599
imp 8600 89
imp 8601 104
imp 8589 8602
all 8603
all 8604
= 1772 462
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 460 8610
imp 8611 89
= 1772 617
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 616 8617
imp 8618 89
imp 8619 104
imp 8612 8620
all 8621
all 8622
all 8623
spec 630 780 1423
spec 8624 690 8625
spec 8605 364 8626
spec 8574 112 8627
spec 8544 1 8628
mp 8515 8629 1423
mp 8488 8630 1423
subst 8503 112 1 8631 1423
intro 8632
* 6 1244
s 8634
= 169 8635
imp 8636 89
all 8637
imp 8638 89
* 1 8635
+ 8640 17
= 1466 8641
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 8639 8646
imp 8647 89
= 1 512
refl 364
law 8650
subst 8649 364 5 8473 8651
subst 8648 5 364 8652 1423
mp 8488 8633 8653
subst 8472 364 5 8473 8654
mp 7840 1423 8655
intro 8656
mp 8386 8457 8657
intro 8658
dne 8659
intro 8660
intro 8661
gen 8662
gen 8663
mp 8154 8384 8664
intro 8665
intro 8666
mp 8176 1423 1423
intro 8668
intro 8669
mp 8178 1423 8670
intro 8671
dne 8672
mp 8176 8667 8673
intro 8674
mp 8172 1423 1423
intro 8676
intro 8677
mp 8178 1423 8678
intro 8679
dne 8680
mp 8172 8675 8681
intro 8682
mp 8179 8683 1423
mp 8383 1423 8684
intro 8685
gen 8686
mp 8181 8376 8687
intro 8688
dne 8689
mp 8157 1423 8690
intro 8691
gen 8692
mp 8133 8150 8693
intro 8694
dne 8695
mp 8131 1423 8696
intro 8697
gen 8698
mp 8075 8124 8699
intro 8700
dne 8701
intro 8702
= 25 168
imp 8704 89
all 8705
imp 8706 89
imp 186 108
imp 8707 8708
spec 124 193 8318
spec 8709 17 8710
spec 102 1 1423
mp 102 8711 8712
mp 423 8713 1423
mp 264 8703 8714
intro 8715
intro 8716
gen 8717
mp 8099 8123 8718
mp 8078 8086 8719
intro 8720
intro 8721
intro 8722
gen 8723
gen 8724
gen 8725
gen 8726
mp 664 8065 8727
intro 8728
+ 470 5
= 8730 364
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 616 8735
imp 8736 89
+ 470 17
= 8738 364
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 460 8743
imp 8744 89
= 665 8159
imp 8746 89
all 8747
imp 8748 89
* 8159 1
+ 8750 112
= 8751 512
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8749 8756
imp 8757 89
= 7 8159
imp 8759 89
all 8760
imp 8761 89
+ 8750 5
= 8763 512
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 8762 8768
imp 8769 89
imp 8770 5267
imp 8758 8771
* 8190 1
+ 8773 17
= 8774 519
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8194 8779
imp 8780 89
= 7 8190
imp 8782 89
all 8783
imp 8784 89
+ 8773 5
= 8786 519
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8785 8791
imp 8792 89
imp 8793 104
imp 8781 8794
all 8795
= 587 690
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 586 8801
imp 8802 89
= 289 690
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 287 8808
imp 8809 89
imp 8810 104
imp 8803 8811
all 8812
all 8813
spec 606 127 1423
spec 8814 302 8815
spec 8796 5 8816
spec 8772 1 8817
+ 8164 5
= 512 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8762 8824
imp 8825 89
imp 8826 8770
* 514 1
+ 8828 5
= 8829 519
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 518 8834
imp 8835 89
imp 528 8836
all 8837
= 690 318
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 307 8843
imp 8844 89
= 309 690
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 307 8850
imp 8851 89
imp 8845 8852
all 8853
all 8854
spec 611 127 1423
spec 8855 112 8856
spec 8838 17 8857
spec 8827 5 8858
mp 469 8859 1423
mp 8745 8818 8860
spec 8827 1 8858
mp 624 8862 1423
mp 8737 8861 8863
intro 8864
intro 8865
gen 8866
gen 8867
gen 8868
gen 8869
gen 8870
mp 631 8729 8871
intro 8872
mp 307 1423 1423
intro 8874
intro 8875
mp 324 1423 8876
intro 8877
dne 8878
mp 307 1423 8879
mp 322 1423 1423
intro 8881
intro 8882
mp 324 1423 8883
intro 8884
dne 8885
spec 8740 1 1423
* 428 5
+ 8888 17
= 8889 1
= 1 364
refl 127
law 8892
subst 8891 127 318 1423 8893
= 8889 42
= 470 461
spec 66 303 1423
spec 8896 1 8897
refl 309
law 8899
subst 8895 308 317 8898 8900
subst 8890 318 127 8894 8901
mp 310 8887 8902
intro 8903
mp 8742 1423 8904
intro 8905
gen 8906
mp 321 8886 8907
intro 8908
dne 8909
mp 313 8880 8910
intro 8911
intro 8912
gen 8913
gen 8914
gen 8915
gen 8916
mp 612 8873 8917
intro 8918
imp 573 89
all 8920
+ 568 17
= 569 8922
= 3659 4928
= 127 112
imp 8924 8925
= 4907 13
= 364 5
imp 8927 8928
all 8929
spec 46 112 1423
spec 8930 17 8931
spec 8926 568 8932
+ 5613 127
= 8934 1
= 512 1
* 563 1
+ 8937 112
+ 5613 112
= 8938 8939
imp 264 5267
imp 121 8941
spec 214 5 1423
spec 8942 1 8943
= 665 563
imp 8945 89
all 8946
imp 8947 89
= 562 846
imp 8949 89
all 8950
imp 8951 89
+ 988 112
= 8953 512
+ 8937 127
= 8955 512
imp 8956 204
imp 8954 8957
imp 8952 8958
= 1303 1308
imp 8960 89
all 8961
imp 8962 89
+ 1171 127
= 8964 519
* 846 1
+ 8966 364
= 8967 519
imp 8968 204
imp 8965 8969
imp 8963 8970
all 8971
= 1932 1621
imp 8973 89
all 8974
imp 8975 89
+ 1533 364
= 8977 690
* 1308 1
+ 8979 17
= 8980 690
imp 8981 204
imp 8978 8982
imp 8976 8983
all 8984
all 8985
= 562 1715
imp 8987 89
all 8988
imp 8989 89
+ 1622 112
= 8991 780
* 1621 1
+ 8993 17
= 8994 780
imp 8995 204
imp 8992 8996
imp 8990 8997
all 8998
all 8999
all 9000
= 569 1244
= 572 1244
imp 9003 204
imp 9002 9004
imp 567 9005
all 9006
all 9007
all 9008
all 9009
spec 581 364 1423
spec 9010 127 9011
spec 9001 17 9012
spec 8986 112 9013
spec 8972 1 9014
spec 8959 5 9015
mp 8948 9016 1423
mp 573 9017 1423
mp 570 9018 1423
mp 108 8944 9019
= 1303 846
imp 9021 89
all 9022
imp 9023 89
= 8934 512
= 8938 512
imp 9026 264
imp 9025 9027
imp 9024 9028
= 1932 1308
imp 9030 89
all 9031
imp 9032 89
+ 1171 364
= 9034 519
+ 8966 127
= 9036 519
imp 9037 204
imp 9035 9038
imp 9033 9039
all 9040
= 1968 1621
imp 9042 89
all 9043
imp 9044 89
+ 1533 512
= 9046 690
imp 9047 8982
imp 9045 9048
all 9049
all 9050
spec 9001 112 9012
spec 9051 17 9052
spec 9041 5 9053
spec 9029 1 9054
mp 567 9055 1423
mp 570 9056 1423
mp 573 9057 1423
mp 204 9020 9058
subst 4127 5 1 9059 4135
subst 4018 1 5 9060 4020
refl 8922
law 9062
subst 8940 5 1 9061 9063
= 1 8953
refl 572
law 9066
subst 9065 572 364 1423 9067
subst 8936 572 8922 9064 9068
subst 8935 364 8922 9069 1423
mp 8923 8933 9070
mp 5315 1423 9071
intro 9072
gen 9073
mp 8921 1423 9074
intro 9075
dne 9076
mp 37 1423 9077
intro 9078
gen 9079
mp 590 1423 9080
intro 9081
dne 9082
intro 9083
mp 598 1423 1423
intro 9085
intro 9086
mp 600 1423 9087
intro 9088
dne 9089
mp 598 9084 9090
intro 9091
mp 287 1423 1423
intro 9093
intro 9094
mp 600 1423 9095
intro 9096
dne 9097
mp 287 9092 9098
intro 9099
mp 601 9100 1423
intro 9101
mp 591 1423 1423
intro 9103
intro 9104
mp 593 1423 9105
intro 9106
dne 9107
mp 591 9102 9108
intro 9109
mp 586 1423 1423
intro 9111
intro 9112
mp 593 1423 9113
intro 9114
dne 9115
mp 586 9110 9116
intro 9117
mp 594 9118 1423
intro 9119
intro 9120
gen 9121
gen 9122
gen 9123
gen 9124
mp 607 8919 9125
intro 9126
s 8934
+ 9128 1
= 9129 8934
imp 9130 89
all 9131
imp 9132 89
spec 181 569 1423
+ 8953 1
= 9135 8934
imp 9136 89
all 9137
imp 9138 89
= 9129 8953
imp 9140 89
all 9141
imp 9142 89
+ 5956 364
s 9144
+ 9145 1
+ 3707 127
= 9146 9147
imp 9148 89
all 9149
imp 9150 89
+ 9147 1
= 9152 5
imp 9153 89
all 9154
imp 9155 89
= 9146 5
imp 9157 89
all 9158
imp 9159 89
imp 9156 9160
imp 9151 9161
* 1308 127
+ 9163 512
s 9164
+ 9165 1
= 9166 17
imp 9167 89
all 9168
imp 9169 89
= 9166 5
imp 9171 89
all 9172
imp 9173 89
imp 108 9174
imp 9170 9175
all 9176
s 569
spec 125 9178 1423
spec 9177 572 9179
spec 9162 569 9180
+ 5613 563
+ 9182 1
= 9183 8953
imp 9184 89
all 9185
imp 9186 89
= 9129 9182
imp 9188 89
all 9189
imp 9190 89
+ 5956 846
= 9146 9192
imp 9193 89
all 9194
imp 9195 89
+ 9192 1
= 9197 5
imp 9198 89
all 9199
imp 9200 89
imp 9201 9160
imp 9196 9202
+ 568 561
spec 9177 9204 9179
spec 9203 572 9205
+ 5613 561
+ 9207 1
= 9208 9182
imp 9209 89
all 9210
imp 9211 89
= 9129 9207
imp 9213 89
all 9214
imp 9215 89
+ 5956 563
= 9146 9217
imp 9218 89
all 9219
imp 9220 89
+ 9217 1
= 9222 5
imp 9223 89
all 9224
imp 9225 89
imp 9226 9160
imp 9221 9227
+ 568 283
spec 9177 9229 9179
spec 9228 9204 9230
= 9178 9229
= 9128 1
imp 9233 9160
spec 110 9178 1423
spec 9234 9229 9235
= 1 9207
addS 568 112
law 9238
refl 9229
law 9240
subst 9237 9229 9178 9239 9241
mp 9232 9236 9242
mp 9216 9231 9243
+ 5613 1
= 9245 5613
imp 9246 89
all 9247
imp 9248 89
+ 5956 1
= 9250 5956
imp 9251 89
all 9252
imp 9253 89
+ 5956 5
= 9222 9255
imp 9256 89
all 9257
imp 9258 89
imp 2058 9259
imp 9254 9260
+ 9163 1
= 9262 9163
imp 9263 89
all 9264
imp 9265 89
+ 9163 17
+ 9267 1
+ 9163 5
= 9268 9269
imp 9270 89
all 9271
imp 9272 89
imp 108 9273
imp 9266 9274
all 9275
+ 7009 1
= 9277 112
imp 9278 89
all 9279
imp 9280 89
+ 7009 17
+ 9282 1
= 9283 135
imp 9284 89
all 9285
imp 9286 89
imp 108 9287
imp 9281 9288
all 9289
all 9290
spec 144 568 1423
spec 9291 568 9292
spec 9276 283 9293
spec 9261 561 9294
spec 92 568 1423
mp 9249 9295 9296
mp 567 9297 1423
mp 9212 9244 9298
mp 9191 9206 9299
+ 988 1
= 9301 8953
imp 9302 89
all 9303
imp 9304 89
= 9183 988
imp 9306 89
all 9307
imp 9308 89
= 9197 3707
imp 9310 89
all 9311
imp 9312 89
= 3708 5
imp 9314 89
all 9315
imp 9316 89
imp 9317 9201
imp 9313 9318
+ 9163 1308
+ 9320 1
= 9321 17
imp 9322 89
all 9323
imp 9324 89
= 9321 5
imp 9326 89
all 9327
imp 9328 89
imp 108 9329
imp 9325 9330
all 9331
spec 125 9204 1423
spec 9332 571 9333
spec 9319 572 9334
* 563 168
+ 9336 1
= 9337 988
imp 9338 89
all 9339
imp 9340 89
= 9183 9336
imp 9342 89
all 9343
imp 9344 89
* 846 283
= 9197 9346
imp 9347 89
all 9348
imp 9349 89
+ 9346 1
= 9351 5
imp 9352 89
all 9353
imp 9354 89
imp 9355 9201
imp 9350 9356
* 561 6
spec 9332 9358 9333
spec 9357 571 9359
= 9204 9358
= 9182 1
imp 9362 9201
spec 110 9204 1423
spec 9363 9358 9364
= 1 9336
mulS 561 5
law 9367
refl 9358
law 9369
subst 9366 9358 9204 9368 9370
mp 9361 9365 9371
mp 9345 9360 9372
= 9351 1171
imp 9374 89
all 9375
imp 9376 89
imp 1926 9377
imp 5955 9378
= 1968 1308
imp 9380 89
all 9381
imp 9382 89
= 3718 1533
imp 9384 89
all 9385
imp 9386 89
imp 108 9387
imp 9383 9388
all 9389
= 2200 112
imp 9391 89
all 9392
imp 9393 89
* 1621 17
+ 9395 1
= 9396 148
imp 9397 89
all 9398
imp 9399 89
imp 108 9400
imp 9394 9401
all 9402
all 9403
spec 157 561 1423
spec 9404 561 9405
spec 9390 6 9406
spec 9379 1 9407
mp 5951 9408 5989
mp 186 9409 1423
mp 9341 9373 9410
mp 9309 9335 9411
= 572 572
spec 9303 17 1423
mp 9413 9414 9067
intro 9415
mp 9305 9412 9416
mp 9187 9300 9417
mp 9143 9181 9418
= 572 569
= 8953 1
imp 9421 9156
spec 110 572 1423
spec 9422 569 9423
= 1 8934
refl 569
law 9426
subst 9425 569 364 1423 9427
subst 9421 364 569 9428 1423
mp 9420 9424 9429
mp 9139 9419 9430
mp 9133 9134 9431
intro 9432
imp 204 89
spec 559 1 1423
spec 558 5 9435
mp 9434 9436 1423
mp 186 9433 9437
intro 9438
dne 9439
intro 9440
intro 9441
intro 9442
gen 9443
gen 9444
gen 9445
gen 9446
gen 9447
gen 9448
mp 582 9127 9449
intro 9450
imp 4018 89
spec 210 1 1423
spec 209 5 9453
imp 272 264
spec 206 5 1423
spec 9455 1 9456
mp 200 9457 1423
mp 204 9454 9458
subst 4018 1 5 1423 4020
mp 104 5489 9460
mp 108 1423 9461
intro 9462
mp 9452 9459 9463
intro 9464
gen 9465
gen 9466
mp 560 9451 9467
intro 9468
+ 5 317
= 9470 127
spec 8313 317 1423
* 5 428
+ 17 9473
= 9474 1
= 25 42
spec 15 5 1423
spec 9476 317 9477
subst 9475 318 127 8894 9478
mp 9471 9472 9479
intro 9480
mp 8315 1423 9481
intro 9482
gen 9483
mp 321 8886 9484
intro 9485
dne 9486
intro 9487
gen 9488
gen 9489
gen 9490
gen 9491
mp 557 9469 9492
intro 9493
= 7 127
imp 9495 89
all 9496
imp 9497 89
* 6 364
s 9499
* 9500 1
* 8159 17
s 9502
= 9501 9503
imp 9504 89
all 9505
imp 9506 89
imp 9498 9507
all 9508
imp 9509 89
all 9510
imp 204 368
imp 229 9512
all 9513
* 6 512
s 9515
* 9516 1
* 6618 17
s 9518
= 9517 9519
imp 9520 89
all 9521
imp 9522 89
imp 423 9523
all 9524
imp 9525 89
all 9526
imp 9527 89
imp 9514 9528
imp 359 9529
spec 442 17 1423
spec 9530 5 9531
mp 493 9532 1423
mp 500 9533 1423
+ 8164 112
= 5 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 8749 9540
imp 9541 89
imp 699 7840
imp 683 9543
all 9544
all 9545
imp 9546 89
imp 9542 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
s 8888
* 427 364
+ 9554 17
* 9553 9555
+ 364 9556
= 9557 462
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 460 9562
imp 9563 89
* 8190 112
s 9565
* 8189 519
+ 9567 127
* 9566 9568
+ 519 9569
= 9570 521
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 518 9575
imp 9576 89
imp 528 9577
imp 511 9578
all 9579
all 9580
imp 9581 89
imp 9564 9582
imp 9583 89
s 308
* 302 127
+ 9586 5
* 9585 9587
+ 127 9588
spec 9550 9589 1423
= 25 427
imp 9591 89
all 9592
imp 9593 89
imp 121 6836
spec 175 5 1423
spec 9595 302 9596
= 128 427
imp 9598 89
all 9599
imp 9600 89
= 25 127
imp 9602 89
all 9603
imp 9604 89
= 113 364
imp 9606 89
all 9607
imp 9608 89
imp 3777 121
imp 9609 9610
all 3769
spec 125 5 1423
spec 9612 112 9613
spec 9611 302 9614
mp 9605 9615 1423
+ 6516 1
= 9617 427
imp 9618 89
all 9619
imp 9620 89
= 128 6516
imp 9622 89
all 9623
imp 9624 89
* 51 364
= 1505 9626
imp 9627 89
all 9628
imp 9629 89
+ 9626 1
= 9631 5
imp 9632 89
all 9633
imp 9634 89
imp 9635 3777
imp 9630 9636
spec 5524 6084 5525
spec 9637 302 9638
= 112 6084
spec 5529 6084 5530
= 1 6516
spec 56 112 1423
refl 6084
law 9644
subst 9642 6084 112 9643 9645
mp 9640 9641 9646
mp 9625 9639 9647
= 128 127
imp 9649 89
all 9650
imp 9651 89
= 216 283
imp 9653 89
all 9654
imp 9655 89
= 216 561
imp 9657 89
all 9658
imp 9659 89
= 9631 568
imp 9661 89
all 9662
imp 9663 89
imp 3777 9664
imp 9660 9665
= 216 563
imp 9667 89
all 9668
imp 9669 89
+ 3628 1
= 9671 988
imp 9672 89
all 9673
imp 9674 89
imp 108 9675
imp 9670 9676
all 9677
= 9671 148
imp 9679 89
all 9680
imp 9681 89
imp 108 9682
imp 493 9683
all 9684
all 9685
spec 157 51 1423
spec 9686 168 9687
spec 9678 112 9688
spec 9666 112 9689
spec 220 17 1423
mp 9656 9690 9691
spec 92 112 1423
mp 9652 9692 9693
mp 9621 9648 9694
mp 9601 9616 9695
mp 9594 9597 9696
mp 460 1423 9697
* 1 9587
+ 9699 127
* 9700 303
+ 9701 5
= 9589 9702
spec 9559 9700 1423
s 470
* 9705 9555
+ 364 9706
* 1 9555
+ 9708 364
* 9709 428
+ 9710 17
= 9707 9711
s 8750
* 8158 512
+ 9714 5
* 9713 9715
+ 512 9716
* 1 9715
+ 9718 512
* 9719 8159
+ 9720 5
= 9717 9721
all 9722
s 8773
* 8189 17
+ 9725 5
* 9724 9726
+ 17 9727
* 1 9726
+ 9729 17
* 9730 8190
+ 9731 5
= 9728 9732
all 9733
all 9734
spec 455 302 1423
spec 9735 127 9736
spec 9723 5 9737
spec 9712 1 9738
mp 9703 9704 9739
intro 9740
mp 9561 9698 9741
intro 9742
mp 9564 1423 9743
= 8828 9569
imp 9745 89
all 9746
imp 9747 89
* 7170 1
= 9749 5
imp 9750 89
all 9751
imp 9752 89
+ 690 5
= 9754 7207
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 7206 9759
imp 9760 89
imp 9753 9761
imp 7214 9762
+ 9714 112
* 9503 9764
= 169 7216
imp 9766 89
all 9767
imp 9768 89
+ 7221 17
= 780 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9769 9775
imp 9776 89
* 7216 1
= 9778 5
imp 9779 89
all 9780
imp 9781 89
+ 780 5
= 9783 9770
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9769 9788
imp 9789 89
imp 9782 9790
imp 9777 9791
all 9792
= 169 7957
imp 9794 89
all 9795
imp 9796 89
+ 7962 17
= 1244 9798
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 9797 9803
imp 9804 89
* 7957 1
= 9806 5
imp 9807 89
all 9808
imp 9809 89
+ 1244 5
= 9811 9798
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9797 9816
imp 9817 89
imp 9810 9818
imp 9805 9819
all 9820
all 9821
= 1466 462
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 460 9827
imp 9828 89
+ 1466 5
= 9830 462
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 460 9835
imp 9836 89
imp 474 9837
imp 9829 9838
all 9839
all 9840
all 9841
spec 488 512 1423
spec 9842 364 9843
spec 9822 5 9844
spec 9793 1 9845
spec 9763 9765 9846
mp 528 9847 1423
= 8828 9566
imp 9849 89
all 9850
imp 9851 89
* 846 519
s 9853
* 9854 127
s 9855
= 9749 9856
imp 9857 89
all 9858
imp 9859 89
* 9856 5
= 9749 9861
imp 9862 89
all 9863
imp 9864 89
imp 9860 9865
= 9778 17
imp 9867 89
all 9868
imp 9869 89
= 9778 69
imp 9871 89
all 9872
imp 9873 89
imp 9870 9874
all 9875
spec 249 9500 1423
spec 9876 9503 9877
spec 9866 9764 9878
= 7 512
imp 9880 89
all 9881
imp 9882 89
* 6 519
s 9884
* 9885 1
= 9886 9856
imp 9887 89
all 9888
imp 9889 89
imp 9883 9890
spec 9891 5 1423
mp 511 9892 1423
mp 9852 9879 9893
mp 9748 9848 9894
intro 9895
intro 9896
gen 9897
gen 9898
mp 9581 9744 9899
intro 9900
mp 9584 9590 9901
intro 9902
mp 9552 1423 9903
intro 9904
gen 9905
mp 9511 9534 9906
intro 9907
dne 9908
intro 9909
intro 9910
intro 9911
gen 9912
gen 9913
gen 9914
gen 9915
mp 552 9494 9916
intro 9917
mp 460 1423 1423
intro 9919
intro 9920
mp 468 1423 9921
intro 9922
dne 9923
mp 460 1423 9924
mp 466 1423 1423
intro 9926
intro 9927
mp 468 1423 9928
intro 9929
dne 9930
+ 512 17
= 9932 9535
imp 9933 89
all 9934
imp 9935 89
= 8750 17
imp 9937 89
all 9938
+ 519 112
+ 8195 127
= 9940 9941
imp 9942 89
all 9943
imp 9944 89
* 8 8159
+ 9946 112
= 9932 9947
spec 9943 8 1423
* 18 8190
+ 9950 127
= 4928 9951
* 5 8159
+ 9953 112
= 1 519
refl 512
law 9956
subst 9955 512 9954 1423 9957
* 17 8190
+ 9959 127
+ 9960 1
= 9961 9951
* 8190 5
= 1 9963
refl 8750
law 9965
subst 9964 8750 17 1423 9966
subst 3332 17 8750 9967 3334
+ 9960 9963
= 9969 1
* 127 364
* 1 9971
* 5 9971
+ 738 112
+ 9973 9974
+ 5 9975
+ 2597 9976
+ 9972 9977
+ 1 9978
= 1 9951
= 9951 1
+ 9973 738
+ 5 9982
+ 2597 9983
+ 9972 9984
+ 1 9985
+ 9986 112
* 364 512
* 5 9988
* 17 9988
+ 9990 5317
+ 17 9991
+ 894 9992
+ 9989 9993
+ 5 9994
+ 9995 127
= 9996 1
+ 9985 112
+ 1 9998
+ 9994 127
+ 5 10000
= 10001 8
= 10000 1
+ 9984 112
+ 9972 10004
+ 9993 127
+ 9989 10006
+ 9989 1
= 10007 10008
= 10006 1
+ 9983 112
+ 2597 10011
+ 9992 127
+ 894 10013
= 10014 2821
= 10013 1
+ 9982 112
+ 5 10017
+ 9991 127
+ 17 10019
= 10020 25
+ 9991 1
+ 5317 1
+ 9990 10023
= 10022 10024
* 512 519
* 112 10026
+ 10027 5
+ 10028 1
+ 10027 8
= 10029 10030
all 10031
spec 23 9973 1423
spec 10032 738 10033
spec 10025 112 10034
refl 10018
law 10036
subst 10021 10017 9975 10035 10037
+ 9992 1
+ 17 10022
= 10039 10040
+ 112 8
= 159 10042
all 10043
spec 23 5 1423
spec 10044 9982 10045
spec 10041 112 10046
subst 10016 10018 9976 10038 10047
refl 10012
law 10049
subst 10015 10011 9976 10048 10050
+ 9993 1
+ 894 10039
= 10052 10053
+ 2776 5
+ 10055 1
+ 2776 8
= 10056 10057
all 10058
spec 23 2597 1423
spec 10059 9983 10060
spec 10054 112 10061
subst 10010 10012 9977 10051 10062
refl 10005
law 10064
subst 10009 10004 9977 10063 10065
+ 9994 1
+ 9989 10052
= 10067 10068
* 17 10026
+ 10070 5
+ 10071 1
+ 10070 8
= 10072 10073
all 10074
spec 23 9972 1423
spec 10075 9984 10076
spec 10069 112 10077
subst 10003 10005 9978 10066 10078
refl 9999
law 10080
subst 10002 9998 9978 10079 10081
+ 9995 1
+ 5 10067
= 10083 10084
spec 23 1 1423
spec 22 9985 10086
spec 10085 112 10087
subst 9997 9999 9979 10082 10088
= 9951 3659
= 9950 1
+ 9971 364
+ 51 10092
* 13 10093
+ 5 17
+ 9988 512
+ 51 10096
* 10095 10097
= 10098 1
+ 9972 2597
+ 1 10100
+ 10101 9983
+ 9989 894
+ 5 10103
+ 10104 9992
= 10105 1
+ 10100 9983
+ 1 10107
+ 10103 9992
+ 5 10109
= 10110 8
+ 10103 1
+ 9989 2821
= 10112 10113
spec 10075 2597 10076
spec 10114 9983 10115
refl 10108
law 10117
subst 10111 10107 9985 10116 10118
+ 10104 1
+ 5 10112
= 10120 10121
spec 22 10100 10086
spec 10122 9983 10123
subst 10106 10108 9986 10119 10124
* 1 10093
* 5 10093
+ 10126 10127
* 5 10097
* 17 10097
+ 10129 10130
= 10131 1
+ 10101 10127
+ 10104 10130
= 10134 10120
= 10130 1
* 5 51
* 5 10092
+ 10137 10138
* 17 51
* 17 10096
+ 10140 10141
= 10142 1
+ 5 10138
+ 17 10141
= 10145 25
+ 9988 1
* 17 10147
+ 9990 70
= 10148 10149
* 112 8
+ 148 238
= 10151 10152
all 10153
spec 74 5 1423
spec 10154 9971 10155
spec 10150 364 10156
refl 10144
law 10158
subst 10146 10138 9982 10157 10159
+ 1 10141
= 10142 10161
refl 10139
law 10163
subst 10162 10137 5 4678 10164
subst 10143 10144 9983 10160 10165
* 17 216
+ 10140 70
= 10167 10168
spec 10154 51 10155
spec 10169 10092 10170
subst 10136 10139 9983 10166 10171
refl 10133
law 10173
subst 10135 10127 9983 10172 10174
+ 1 10130
= 10131 10176
= 10129 1
* 1 10092
+ 52 10179
* 5 10096
+ 10137 10181
= 10182 1
+ 1 10179
+ 5 10181
= 10185 8
* 5 10147
+ 9989 59
= 10187 10188
spec 74 1 1423
spec 73 9971 10190
spec 10189 364 10191
refl 10184
law 10193
subst 10186 10179 10100 10192 10194
+ 1 10181
= 10182 10196
spec 53 1 1423
refl 10180
law 10199
subst 10197 52 1 10198 10200
subst 10183 10184 10101 10195 10201
* 5 216
+ 10137 59
= 10203 10204
spec 73 51 10190
spec 10205 10092 10206
subst 10178 10180 10101 10202 10207
refl 10128
law 10209
subst 10177 10126 10101 10208 10210
subst 10132 10133 10102 10175 10211
* 10095 1
+ 59 70
= 10213 10214
spec 80 1 1423
spec 79 5 10216
spec 10215 10093 10217
subst 10099 10128 10102 10212 10218
subst 10099 10102 9986 10125 10219
* 13 8159
* 10095 8190
= 10222 10213
= 8190 1
+ 10092 51
+ 10096 51
= 10226 1
+ 51 364
+ 9971 10228
+ 9988 216
+ 51 10147
= 10230 10231
+ 10026 8
+ 10026 1
+ 5 10234
= 10233 10235
all 10236
spec 34 9971 1423
spec 10237 51 10238
spec 10232 364 10239
+ 9971 4967
+ 512 51
+ 9988 10242
= 10243 10147
+ 1 512
= 1239 10245
spec 15 364 1423
spec 10246 51 10247
refl 10241
law 10249
subst 10244 4967 10228 10248 10250
+ 10096 1
+ 9988 1239
= 10252 10253
+ 10026 5
+ 10255 1
= 10256 10233
all 10257
spec 23 9971 1423
spec 10258 364 10259
spec 10254 51 10260
subst 10227 10241 10229 10251 10261
subst 10227 10229 10093 10240 10262
s 10092
= 1 10226
+ 10092 0
s 10266
+ 10096 0
s 10268
= 10269 193
add0 10092
law 10271
refl 10267
law 10273
subst 10270 10266 10092 10272 10274
addS 10092 0
law 10276
subst 10227 10267 10264 10275 10277
refl 10225
law 10279
subst 10265 10225 10264 10278 10280
= 8190 193
= 8189 1
* 3624 364
* 10228 512
= 10285 1
+ 364 9971
spec 10246 9971 10247
+ 9626 9971
* 51 512
+ 10290 9988
+ 1 9988
= 10291 10292
spec 56 364 1423
refl 10289
law 10295
subst 10293 9626 364 10294 10296
* 10228 1
+ 55 3217
= 10298 10299
spec 3651 127 3652
spec 10300 364 10301
subst 10286 10289 10287 10297 10302
subst 10286 10287 10092 10288 10303
= 8189 2639
= 563 1
= 1 4967
= 4967 1
= 4589 193
add0 127
law 10310
refl 3669
law 10312
subst 10309 3668 127 10311 10313
addS 127 0
law 10315
subst 10308 3669 561 10314 10316
refl 3663
law 10318
subst 10307 3663 561 10317 10319
subst 10306 3663 3624 4970 10320
refl 8158
law 10322
subst 10305 561 3624 10321 10323
subst 10283 10284 10092 10304 10324
refl 8159
law 10326
subst 10282 8158 10092 10325 10327
subst 10224 10264 10225 10281 10328
subst 10224 10225 10093 10263 10329
refl 10221
law 10331
subst 10223 8159 10093 10330 10332
= 9950 8195
spec 9476 1 9477
refl 9946
law 10336
subst 10334 8 13 10335 10337
subst 10091 10221 10094 10333 10338
subst 10091 10094 9986 10220 10339
refl 9947
law 10341
subst 10090 9946 9986 10340 10342
subst 9981 9987 9979 10089 10343
subst 9980 9947 9979 10344 10342
+ 9976 10101
+ 5317 127
+ 9990 10347
+ 17 10348
+ 10349 10104
= 10350 1
+ 2597 9975
+ 9972 10352
+ 1 10353
+ 5 10354
+ 894 10348
+ 9989 10356
+ 5 10357
+ 17 10358
= 10359 1
+ 5 10353
+ 1 10361
+ 17 10357
+ 5 10363
= 10364 8
= 10363 1
+ 5 10352
+ 9972 10367
+ 17 10356
+ 9989 10369
= 10370 10008
+ 17 2821
+ 894 25
= 10372 10373
+ 5 113
= 10042 10375
all 10376
spec 34 5 1423
spec 10377 2597 10378
spec 10374 9975 10379
refl 10368
law 10381
subst 10371 10367 9977 10380 10382
+ 17 10008
+ 9989 25
= 10384 10385
spec 10377 9972 10378
spec 10386 10352 10387
subst 10366 10368 9978 10383 10388
refl 10362
law 10390
subst 10365 10361 9978 10389 10391
spec 10377 1 10378
spec 32 10353 10393
subst 10360 10362 9979 10392 10394
+ 9975 10101
+ 5 10396
+ 10348 10104
+ 17 10398
= 10399 25
= 10398 1
+ 2597 9974
+ 9972 10402
+ 1 10403
+ 9973 10404
+ 894 10347
+ 9989 10406
+ 5 10407
+ 9990 10408
= 10409 1
+ 9973 10403
+ 1 10411
+ 9990 10407
+ 5 10413
= 10414 8
= 10413 1
+ 9973 10402
+ 9972 10417
+ 9990 10406
+ 9989 10419
= 10420 10008
+ 9990 2821
+ 9990 1
+ 894 10423
= 10422 10424
+ 10027 1
+ 5 10426
= 10030 10427
all 10428
spec 34 9973 1423
spec 10429 2597 10430
spec 10425 9974 10431
refl 10418
law 10433
subst 10421 10417 10352 10432 10434
+ 9990 10008
+ 9989 10423
= 10436 10437
spec 10429 9972 10430
spec 10438 10402 10439
subst 10416 10418 10353 10435 10440
refl 10412
law 10442
subst 10415 10411 10353 10441 10443
+ 9990 8
+ 5 10423
= 10445 10446
spec 10429 1 10430
spec 10447 10403 10448
subst 10410 10412 10354 10444 10449
+ 9974 10101
+ 9973 10451
+ 10347 10104
+ 9990 10453
= 10454 10423
= 10453 1
+ 2597 112
+ 9972 10457
+ 1 10458
+ 738 10459
+ 894 127
+ 9989 10461
+ 5 10462
+ 5317 10463
= 10464 1
+ 738 10458
+ 1 10466
+ 5317 10462
+ 5 10468
= 10469 8
= 10468 1
+ 738 10457
+ 9972 10472
+ 5317 10461
+ 9989 10474
= 10475 10008
+ 5317 2821
+ 894 10023
= 10477 10478
+ 6234 8
+ 6234 1
+ 5 10481
= 10480 10482
all 10483
spec 34 738 1423
spec 10484 2597 10485
spec 10479 112 10486
refl 10473
law 10488
subst 10476 10472 10402 10487 10489
+ 5317 10008
+ 9989 10023
= 10491 10492
spec 10484 9972 10485
spec 10493 10457 10494
subst 10471 10473 10403 10490 10495
refl 10467
law 10497
subst 10470 10466 10403 10496 10498
+ 5317 8
+ 5 10023
= 10500 10501
spec 10484 1 10485
spec 10502 10458 10503
subst 10465 10467 10404 10499 10504
+ 112 10101
+ 738 10506
+ 127 10104
+ 5317 10508
= 10509 10023
= 10508 1
+ 112 10100
+ 1 10512
+ 127 10103
+ 5 10514
= 10515 8
= 10514 1
+ 112 2597
+ 9972 10518
+ 127 894
+ 9989 10520
= 10521 10008
spec 3660 2597 3661
refl 10519
law 10524
subst 10522 10518 10457 10523 10525
+ 127 10008
+ 9989 128
= 10527 10528
+ 364 8
+ 5 1505
= 10530 10531
all 10532
spec 34 112 1423
spec 10533 9972 10534
spec 10529 2597 10535
subst 10517 10519 10458 10526 10536
refl 10513
law 10538
subst 10516 10512 10458 10537 10539
spec 10533 1 10534
spec 4961 10100 10541
subst 10511 10513 10459 10540 10542
refl 10507
law 10544
subst 10510 10506 10459 10543 10545
+ 10347 1
+ 5317 128
= 10547 10548
+ 6234 5
+ 10550 1
= 10551 10480
all 10552
spec 23 738 1423
spec 10553 112 10554
spec 10549 10101 10555
subst 10456 10507 10460 10546 10556
subst 10456 10460 10404 10505 10557
refl 10452
law 10559
subst 10455 10451 10404 10558 10560
+ 10348 1
+ 9990 10547
= 10562 10563
spec 10032 9974 10033
spec 10564 10101 10565
subst 10401 10452 10405 10561 10566
subst 10401 10405 10354 10450 10567
refl 10397
law 10569
subst 10400 10396 10354 10568 10570
+ 10349 1
+ 17 10562
= 10572 10573
spec 10044 9975 10045
spec 10574 10101 10575
subst 10351 10397 10355 10571 10576
subst 10351 10355 9979 10395 10577
+ 9976 8750
+ 10349 9963
= 10580 10572
= 9963 1
* 10093 1
* 10097 5
= 10584 1
* 10092 1
+ 55 10586
* 10096 5
+ 719 10588
= 10589 1
+ 1 10586
+ 5 10588
= 10592 8
= 10588 1
* 9971 1
+ 10595 3217
* 9988 5
+ 10597 3181
= 10598 1
+ 9972 3217
+ 9989 3181
= 10601 10008
refl 10600
law 10603
subst 10602 3217 2597 3321 10604
+ 1 3181
= 10598 10606
= 10597 1
* 127 2597
* 364 894
= 10610 1
* 3482 364
* 738 1
* 5 3217
= 10613 10614
spec 85 127 4837
spec 10615 364 10616
* 3481 364
* 3709 512
= 10619 2639
spec 66 127 1423
spec 3314 1 10621
refl 10618
law 10623
subst 10620 3481 3482 10622 10624
= 1 10619
* 3181 1
* 512 59
= 10627 10628
all 10629
spec 86 127 1423
spec 10630 1 10631
spec 4851 364 10632
subst 10626 10618 10609 10633 10624
subst 10611 10618 10612 10625 10634
subst 10611 10612 9972 10617 10635
* 127 3217
* 364 3181
= 10638 3217
refl 10637
law 10640
subst 10639 3217 2597 3321 10641
* 9988 1
* 364 3128
= 10643 10644
spec 10630 364 10631
spec 10645 1 10646
subst 10608 10637 10609 10642 10647
subst 10608 10609 9972 10636 10648
refl 10596
law 10650
subst 10607 10595 9972 10649 10651
subst 10599 10600 10100 10605 10652
* 10096 1
+ 10643 3128
= 10654 10655
* 10255 1
* 10026 1
+ 10658 59
= 10657 10659
all 10660
spec 80 9971 1423
spec 10661 364 10662
spec 10656 1 10663
subst 10594 10596 10100 10653 10664
refl 10591
law 10666
subst 10593 10586 10100 10665 10667
+ 1 10588
= 10589 10669
spec 56 1 1423
refl 10587
law 10672
subst 10670 55 1 10671 10673
subst 10590 10591 10101 10668 10674
* 10097 1
+ 55 10654
= 10676 10677
spec 3651 10092 3652
spec 10678 1 10679
subst 10585 10587 10101 10675 10680
= 9963 64
subst 10682 8159 10093 10330 9966
subst 10582 10583 10101 10681 10683
refl 10579
law 10685
subst 10581 8750 10101 10684 10686
+ 1 9963
= 9969 10688
= 9960 1
= 9960 3659
= 9959 1
= 9959 70
refl 9953
law 10694
subst 10693 8159 10093 10330 10695
subst 10692 10127 9983 10172 10696
refl 9954
law 10698
subst 10691 9953 9983 10697 10699
subst 10690 10011 9976 10048 10700
+ 9954 8750
refl 10702
law 10703
subst 10689 9954 9976 10701 10704
subst 9970 10579 10346 10687 10705
subst 9970 10346 9979 10578 10706
subst 9970 9979 9947 10345 10707
subst 9962 8750 17 9968 10708
subst 9952 9954 512 9958 10709
mp 9948 9949 10710
intro 10711
mp 9945 1423 10712
intro 10713
gen 10714
mp 9939 1423 10715
intro 10716
dne 10717
mp 9936 1423 10718
intro 10719
gen 10720
mp 465 9931 10721
intro 10722
dne 10723
mp 479 9925 10724
intro 10725
intro 10726
intro 10727
gen 10728
gen 10729
gen 10730
gen 10731
gen 10732
mp 489 9918 10733
intro 10734
+ 4585 17
* 666 10736
+ 112 10737
= 10738 1
* 1 3468
* 17 112
* 1 10741
* 112 112
* 17 10743
* 1 10744
+ 17 10741
+ 5 10746
+ 10745 10747
+ 10742 10748
+ 10740 10749
+ 64 10750
* 5 10736
+ 10752 112
* 10753 561
+ 10754 17
= 1 10755
= 10755 1
+ 10745 10746
+ 10742 10758
+ 10740 10759
+ 64 10760
+ 10761 5
* 5 17
* 5 3473
* 112 127
* 5 10765
* 127 127
* 112 10767
* 5 10768
+ 112 10765
+ 10769 10770
+ 10766 10771
+ 10764 10772
+ 10763 10773
+ 10774 17
= 10775 1
+ 10760 5
+ 64 10777
+ 10773 17
+ 10763 10779
+ 10763 1
= 10780 10781
= 10779 1
+ 10759 5
+ 10740 10784
+ 10772 17
+ 10764 10786
+ 10764 1
= 10787 10788
= 10786 1
+ 10758 5
+ 10742 10791
+ 10771 17
+ 10766 10793
+ 10766 1
= 10794 10795
= 10793 1
+ 10746 5
+ 10745 10798
+ 10770 17
+ 10769 10800
+ 10769 1
= 10801 10802
= 10800 1
+ 5 10741
+ 17 10805
+ 112 25
+ 17 113
= 10807 10808
spec 4962 5 4963
spec 10809 10741 10810
+ 10741 5
+ 17 10812
+ 10765 17
+ 112 10814
= 10815 113
+ 10765 1
+ 1 10765
= 10817 10818
spec 15 10741 1423
spec 10819 5 10820
refl 10813
law 10822
subst 10816 10812 10805 10821 10823
+ 10770 1
+ 112 10817
= 10825 10826
spec 4980 10741 4981
spec 10827 5 10828
subst 10804 10813 10806 10824 10829
subst 10804 10806 10747 10811 10830
refl 10799
law 10832
subst 10803 10798 10747 10831 10833
+ 10771 1
+ 10769 10825
= 10835 10836
* 364 364
* 127 10838
* 17 10839
+ 10840 5
+ 10841 1
+ 10840 8
= 10842 10843
all 10844
spec 23 10745 1423
spec 10845 10746 10846
spec 10837 5 10847
subst 10797 10799 10748 10834 10848
refl 10792
law 10850
subst 10796 10791 10748 10849 10851
+ 10772 1
+ 10766 10835
= 10853 10854
* 17 9971
+ 10856 5
+ 10857 1
+ 10856 8
= 10858 10859
all 10860
spec 23 10742 1423
spec 10861 10758 10862
spec 10855 5 10863
subst 10790 10792 10749 10852 10864
refl 10785
law 10866
subst 10789 10784 10749 10865 10867
+ 10773 1
+ 10764 10853
= 10869 10870
* 17 854
+ 10872 5
+ 10873 1
+ 10872 8
= 10874 10875
all 10876
spec 23 10740 1423
spec 10877 10759 10878
spec 10871 5 10879
subst 10783 10785 10750 10868 10880
refl 10778
law 10882
subst 10782 10777 10750 10881 10883
+ 10774 1
+ 10763 10869
= 10885 10886
+ 10812 1
+ 10741 8
= 10888 10889
all 10890
spec 23 64 1423
spec 10891 10760 10892
spec 10887 5 10893
subst 10776 10778 10751 10884 10894
= 10755 42
= 10754 1
+ 10742 17
+ 64 10898
* 10899 3622
+ 10766 112
+ 10763 10901
* 10902 3624
= 10903 1
+ 64 10740
+ 10905 10759
+ 10763 10764
+ 10907 1
+ 10763 10788
= 10908 10909
spec 10891 10740 10892
spec 10910 10759 10911
* 64 3622
* 10898 3622
+ 10913 10914
* 10763 3624
* 10901 3624
+ 10916 10917
= 10918 1
+ 10905 10914
+ 10907 10917
= 10921 10908
= 10917 1
+ 10742 10745
+ 10924 10746
+ 10766 10769
+ 10926 1
+ 10766 10802
= 10927 10928
spec 10861 10745 10862
spec 10929 10746 10930
* 10742 3622
* 17 3622
+ 10932 10933
* 10766 3624
* 112 3624
+ 10935 10936
= 10937 1
+ 10924 10933
+ 10926 10936
= 10940 10927
= 10936 1
+ 10140 10741
* 112 51
+ 10944 10765
= 10945 10818
spec 53 17 1423
refl 10943
law 10948
subst 10946 10140 17 10947 10949
* 112 216
+ 10944 238
= 10951 10952
* 127 8
+ 3700 3481
= 10954 10955
all 10956
spec 74 17 1423
spec 10957 51 10958
spec 10953 112 10959
subst 10942 10943 10746 10950 10960
refl 10939
law 10962
subst 10941 10933 10746 10961 10963
+ 1 10936
= 10937 10965
= 10935 1
* 10742 51
* 10742 112
+ 10968 10969
* 10766 51
* 10766 127
+ 10971 10972
= 10973 1
+ 10742 10969
+ 10766 10972
= 10976 10795
= 10972 1
* 10741 112
* 1 10979
* 10765 127
* 5 10981
= 10982 59
* 10765 1
* 112 3481
= 10984 10985
all 4848
spec 86 17 1423
spec 10987 112 10988
spec 10986 112 10989
refl 10980
law 10991
subst 10983 10979 10744 10990 10992
* 10766 1
* 5 10984
= 10994 10995
spec 85 10741 4837
spec 10996 112 10997
subst 10978 10980 10745 10993 10998
refl 10975
law 11000
subst 10977 10969 10745 10999 11001
+ 1 10972
= 10973 11003
spec 53 10742 1423
refl 10970
law 11006
subst 11004 10968 10742 11005 11007
subst 10974 10975 10924 11002 11008
* 10766 216
+ 10971 10994
= 11010 11011
* 10856 8
* 10856 5
* 10856 1
+ 11014 11015
= 11013 11016
all 11017
spec 74 10742 1423
spec 11018 51 11019
spec 11012 112 11020
subst 10967 10970 10924 11009 11021
refl 10934
law 11023
subst 10966 10932 10924 11022 11024
subst 10938 10939 10925 10964 11025
* 10901 1
+ 10994 238
= 11027 11028
* 10857 1
+ 11015 59
= 11030 11031
all 11032
spec 80 10742 1423
spec 11033 17 11034
spec 11029 3622 11035
subst 10923 10934 10925 11026 11036
subst 10923 10925 10759 10931 11037
refl 10920
law 11039
subst 10922 10914 10759 11038 11040
+ 1 10917
= 10918 11042
= 10916 1
* 64 51
* 64 112
+ 11045 11046
* 10763 51
* 10763 127
+ 11048 11049
= 11050 1
+ 64 11046
+ 10763 11049
= 11053 10781
* 10763 1
* 5 70
= 11055 11056
spec 85 5 4837
spec 11057 112 11058
refl 11052
law 11060
subst 11054 11046 10740 11059 11061
+ 1 11049
= 11050 11063
spec 53 64 1423
refl 11047
law 11066
subst 11064 11045 64 11065 11067
subst 11051 11052 10905 11062 11068
* 10763 216
+ 11048 11055
= 11070 11071
* 10741 8
* 10741 5
* 10741 1
+ 11074 11075
= 11073 11076
all 11077
spec 74 64 1423
spec 11078 51 11079
spec 11072 112 11080
subst 11044 11047 10905 11069 11081
refl 10915
law 11083
subst 11043 10913 10905 11082 11084
subst 10919 10920 10906 11041 11085
* 10902 1
+ 11055 11027
= 11087 11088
* 10812 1
+ 11075 59
= 11090 11091
all 11092
spec 80 64 1423
spec 11093 10898 11094
spec 11089 3622 11095
subst 10904 10915 10906 11086 11096
subst 10904 10906 10761 10912 11097
* 10899 283
* 10902 561
= 11100 11087
refl 11099
law 11102
subst 11101 283 3622 3682 11103
* 1 561
= 10754 11105
= 10753 1
+ 64 10742
+ 11108 17
+ 10763 10766
+ 11110 1
+ 10763 10795
= 11111 11112
spec 10891 10742 10892
spec 11113 17 11114
= 10753 4928
= 10752 1
* 1 10805
* 5 25
+ 10763 59
= 11119 11120
spec 73 5 10190
spec 11121 10741 11122
= 10752 59
= 10736 1
= 10736 42
spec 3483 17 3484
refl 445
law 11128
subst 11126 348 10741 11127 11129
subst 11125 10812 10805 10821 11130
refl 448
law 11132
subst 11124 445 10805 11131 11133
subst 11117 11118 11108 11123 11134
refl 449
law 11136
subst 11116 448 11108 11135 11137
subst 11107 11109 10899 11115 11138
refl 450
law 11140
subst 11106 449 10899 11139 11141
subst 10897 11099 10900 11104 11142
subst 10897 10900 10761 11098 11143
refl 451
law 11145
subst 10896 450 10761 11144 11146
subst 10757 10762 10751 10895 11147
subst 10756 451 10751 11148 11146
+ 10745 10805
+ 10742 11150
+ 10740 11151
+ 64 11152
+ 17 11153
+ 17 10765
+ 10769 11155
+ 10766 11156
+ 10764 11157
+ 10763 11158
+ 112 11159
= 11160 1
+ 17 11152
+ 64 11162
+ 112 11158
+ 10763 11164
= 11165 10781
= 11164 1
+ 17 11151
+ 10740 11168
+ 112 11157
+ 10764 11170
= 11171 10788
= 11170 1
+ 17 11150
+ 10742 11174
+ 112 11156
+ 10766 11176
= 11177 10795
= 11176 1
+ 10745 10806
+ 112 11155
+ 10769 11181
= 11182 10802
refl 11180
law 11184
subst 11183 10806 10747 10811 11185
+ 112 10802
+ 10769 113
= 11187 11188
spec 4962 10745 4963
spec 11189 10805 11190
subst 11179 11180 10748 11186 11191
refl 11175
law 11193
subst 11178 11174 10748 11192 11194
+ 112 10795
+ 10766 113
= 11196 11197
spec 4962 10742 4963
spec 11198 11150 11199
subst 11173 11175 10749 11195 11200
refl 11169
law 11202
subst 11172 11168 10749 11201 11203
+ 112 10788
+ 10764 113
= 11205 11206
spec 4962 10740 4963
spec 11207 11151 11208
subst 11167 11169 10750 11204 11209
refl 11163
law 11211
subst 11166 11162 10750 11210 11212
+ 112 10781
+ 10763 113
= 11214 11215
spec 4962 64 4963
spec 11216 11152 11217
subst 11161 11163 10751 11213 11218
= 10738 113
= 10737 1
+ 1 1015
+ 51 11222
* 11223 10805
+ 5 4833
+ 51 11225
* 11226 11155
= 11227 1
+ 10740 10924
+ 64 11229
+ 10805 11230
+ 10764 10926
+ 10763 11232
+ 11155 11233
= 11234 1
+ 10745 10741
+ 10742 11236
+ 10740 11237
+ 64 11238
+ 5 11239
+ 10769 10765
+ 10766 11241
+ 10764 11242
+ 10763 11243
+ 17 11244
= 11245 1
+ 5 11238
+ 64 11247
+ 17 11243
+ 10763 11249
= 11250 10781
= 11249 1
+ 5 11237
+ 10740 11253
+ 17 11242
+ 10764 11255
= 11256 10788
= 11255 1
+ 5 11236
+ 10742 11259
+ 17 11241
+ 10766 11261
= 11262 10795
+ 17 10802
+ 10769 25
= 11264 11265
spec 10377 10745 10378
spec 11266 10741 11267
refl 11260
law 11269
subst 11263 11259 11150 11268 11270
+ 17 10795
+ 10766 25
= 11272 11273
spec 10377 10742 10378
spec 11274 11236 11275
subst 11258 11260 11151 11271 11276
refl 11254
law 11278
subst 11257 11253 11151 11277 11279
+ 17 10788
+ 10764 25
= 11281 11282
spec 10377 10740 10378
spec 11283 11237 11284
subst 11252 11254 11152 11280 11285
refl 11248
law 11287
subst 11251 11247 11152 11286 11288
+ 17 10781
+ 10763 25
= 11290 11291
spec 10377 64 10378
spec 11292 11238 11293
subst 11246 11248 11153 11289 11294
+ 10741 11230
+ 5 11296
+ 10765 11233
+ 17 11298
= 11299 25
= 11298 1
+ 10741 11229
+ 64 11302
+ 10765 11232
+ 10763 11304
= 11305 10781
= 11304 1
+ 10741 10924
+ 10740 11308
+ 10765 10926
+ 10764 11310
= 11311 10788
= 11310 1
+ 10741 10745
+ 10742 11314
+ 10765 10769
+ 10766 11316
= 11317 10795
spec 10819 10745 10820
refl 11315
law 11320
subst 11318 11314 11236 11319 11321
+ 10765 10795
+ 10766 10817
= 11323 11324
+ 9971 8
+ 9971 1
+ 5 11327
= 11326 11328
all 11329
spec 34 10741 1423
spec 11330 10742 11331
spec 11325 10745 11332
subst 11313 11315 11237 11322 11333
refl 11309
law 11335
subst 11312 11308 11237 11334 11336
+ 10765 10788
+ 10764 10817
= 11338 11339
spec 11330 10740 11331
spec 11340 10924 11341
subst 11307 11309 11238 11337 11342
refl 11303
law 11344
subst 11306 11302 11238 11343 11345
+ 10765 10781
+ 10763 10817
= 11347 11348
spec 11330 64 11331
spec 11349 11229 11350
subst 11301 11303 11239 11346 11351
refl 11297
law 11353
subst 11300 11296 11239 11352 11354
+ 11155 1
+ 17 10817
= 11356 11357
spec 10044 10741 10045
spec 11358 11230 11359
subst 11235 11297 11240 11355 11360
subst 11235 11240 11153 11295 11361
* 51 10805
* 11222 10805
+ 11363 11364
* 51 11155
* 11225 11155
+ 11366 11367
= 11368 1
+ 10805 11364
+ 11155 11367
= 11371 11356
= 11367 1
+ 10740 10745
+ 11108 11374
+ 10764 10769
+ 11110 11376
= 11377 1
+ 10742 11374
+ 64 11379
+ 10766 11376
+ 10763 11381
= 11382 10781
+ 10766 10788
+ 10764 10795
= 11384 11385
+ 10856 1
+ 5 11387
= 10859 11388
all 11389
spec 34 10742 1423
spec 11390 10740 11391
spec 11386 10745 11392
refl 11380
law 11394
subst 11383 11379 11229 11393 11395
spec 11113 11374 11114
subst 11378 11380 11230 11396 11397
* 1015 10805
+ 11118 11399
* 5 11155
* 4833 11155
+ 11401 11402
= 11403 1
+ 11108 11399
+ 11110 11402
= 11406 11111
= 11402 1
* 1015 5
* 1015 10741
+ 11409 11410
* 4833 17
* 4833 10765
+ 11412 11413
= 11414 1
+ 10740 11410
+ 10764 11413
= 11417 10788
= 11413 1
* 112 10741
* 1 11420
* 127 10765
* 5 11422
= 11423 59
= 11422 1
* 348 112
* 4585 127
= 11427 3482
refl 11426
law 11429
subst 11428 348 10741 11127 11430
= 1 11427
* 4585 1
* 127 238
= 11433 11434
spec 4852 17 4853
spec 11435 112 11436
subst 11432 11426 11420 11437 11430
subst 11425 11426 10979 11431 11438
subst 11425 10979 10744 10990 11439
refl 11421
law 11441
subst 11424 11420 10744 11440 11442
spec 4836 10741 4838
subst 11419 11421 10745 11443 11444
refl 11416
law 11446
subst 11418 11410 10745 11445 11447
+ 1 11413
= 11414 11449
= 11412 1
* 1 148
* 5 146
= 11453 59
refl 11452
law 11455
subst 11454 148 3468 3485 11456
spec 4836 5 4838
subst 11451 11452 10740 11457 11458
refl 11411
law 11460
subst 11450 11409 10740 11459 11461
subst 11415 11416 11374 11448 11462
* 4833 25
+ 11412 4834
= 11464 11465
* 17 364
* 11467 8
* 11467 5
* 11467 1
+ 11469 11470
= 11468 11471
all 11472
spec 74 1015 1423
spec 11473 5 11474
spec 11466 10741 11475
subst 11408 11411 11374 11463 11476
refl 11405
law 11478
subst 11407 11399 11374 11477 11479
+ 1 11402
= 11403 11481
refl 11400
law 11483
subst 11482 11118 11108 11123 11484
subst 11404 11405 11375 11480 11485
* 11225 1
+ 59 4834
= 11487 11488
spec 79 1015 10216
spec 11489 10805 11490
subst 11373 11400 11375 11486 11491
subst 11373 11375 11230 11398 11492
refl 11370
law 11494
subst 11372 11364 11230 11493 11495
+ 1 11367
= 11368 11497
= 11366 1
* 51 10741
+ 719 11500
* 51 10765
+ 3628 11502
= 11503 1
+ 5 11500
+ 17 11502
= 11506 25
spec 56 10741 1423
refl 11505
law 11509
subst 11507 11500 10741 11508 11510
+ 1 11502
= 11503 11512
refl 11501
law 11514
subst 11513 719 5 3639 11515
subst 11504 11505 10805 11511 11516
* 51 25
+ 3628 55
= 11518 11519
* 51 8
+ 719 55
= 11521 11522
all 11523
spec 74 51 1423
spec 11524 5 11525
spec 11520 10741 11526
subst 11499 11501 10805 11517 11527
refl 11365
law 11529
subst 11498 11363 10805 11528 11530
subst 11369 11370 11231 11496 11531
* 11226 1
+ 55 11487
= 11533 11534
spec 3651 11222 3652
spec 11535 10805 11536
subst 11228 11365 11231 11532 11537
subst 11228 11231 11153 11362 11538
* 11223 445
* 11226 10736
= 11541 11533
refl 11540
law 11543
subst 11542 445 10805 11131 11544
* 1 10736
= 10737 11546
= 666 1
+ 11222 51
+ 11225 51
= 11550 1
+ 51 1015
+ 1 11552
+ 5 216
+ 51 8
= 11554 11555
spec 34 1 1423
spec 33 51 11557
spec 11556 1015 11558
+ 1015 51
+ 1 11560
+ 4833 51
+ 5 11562
= 11563 8
+ 4833 1
+ 1 4833
= 11565 11566
spec 15 1015 1423
spec 11567 51 11568
refl 11561
law 11570
subst 11564 11560 11552 11569 11571
+ 11225 1
+ 5 11565
= 11573 11574
spec 22 1015 10086
spec 11575 51 11576
subst 11551 11561 11553 11572 11577
subst 11551 11553 11223 11559 11578
s 11222
= 1 11550
+ 11222 0
s 11582
+ 11225 0
s 11584
= 11585 193
add0 11222
law 11587
refl 11583
law 11589
subst 11586 11582 11222 11588 11590
addS 11222 0
law 11592
subst 11551 11583 11580 11591 11593
refl 11549
law 11595
subst 11581 11549 11580 11594 11596
= 666 193
= 568 1
* 3622 1
* 3624 5
= 11601 1
+ 55 238
+ 719 3700
= 11604 1
+ 1 238
+ 5 3700
= 11607 8
refl 11606
law 11609
subst 11608 238 1015 4841 11610
+ 1 3700
= 11604 11612
refl 11603
law 11614
subst 11613 55 1 10671 11615
subst 11605 11606 11222 11611 11616
spec 3646 1 3653
subst 11602 11603 11222 11617 11618
= 568 64
refl 288
law 11621
subst 11620 283 3622 3682 11622
subst 11599 11600 11222 11619 11623
refl 444
law 11625
subst 11598 288 11222 11624 11626
subst 11548 11580 11549 11597 11627
subst 11548 11549 11223 11579 11628
refl 446
law 11630
subst 11547 444 11223 11629 11631
subst 11221 11540 11224 11545 11632
subst 11221 11224 11153 11539 11633
refl 447
law 11635
subst 11220 446 11153 11634 11636
subst 10739 11154 10751 11219 11637
subst 10739 10751 451 11149 11638
gen 11639
gen 11640
gen 11641
gen 11642
mp 456 10735 11643
intro 11644
imp 423 9507
all 11646
imp 11647 89
all 11648
imp 11649 89
imp 204 11650
all 11651
spec 11651 1 1423
mp 92 11653 3311
intro 11654
imp 287 9507
all 11656
imp 11657 89
all 11658
imp 11659 89
imp 379 11660
imp 11651 11661
all 11662
= 7 0
imp 11664 89
all 11665
imp 11666 89
imp 11667 434
all 11668
imp 11669 89
all 11670
imp 11671 89
imp 97 11672
ind 11651
* 6 112
s 11675
* 11676 1
* 303 0
s 11678
= 11677 11679
imp 11680 89
all 11681
imp 11682 89
imp 11667 11683
all 11684
spec 11670 0 1423
spec 181 1 1423
imp 97 186
imp 737 11688
imp 108 1926
imp 2040 11690
all 11691
spec 125 193 1423
spec 11692 0 11693
spec 11689 1 11694
mp 11667 11695 1423
mp 97 11696 5423
mp 180 11687 11697
intro 11698
dne 11699
intro 11700
gen 11701
mp 11685 11686 11702
intro 11703
intro 11704
mp 11673 11674 11705
spec 8709 5 8710
mp 102 11707 8712
mp 379 11708 1423
mp 204 1423 11709
= 7 561
imp 11711 89
all 11712
imp 11713 89
* 8190 17
s 11715
= 9517 11716
imp 11717 89
all 11718
imp 11719 89
imp 11714 11720
all 11721
imp 11722 89
all 11723
imp 11724 89
* 384 5
= 11726 9713
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
= 113 112
imp 11733 89
all 11734
imp 11735 89
* 514 5
= 11737 9724
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 9498 11744
imp 9652 11745
imp 8188 11746
imp 1225 11747
imp 7778 8234
imp 229 11749
all 11750
* 685 5
s 9749
= 11752 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 379 11760
imp 8315 11761
imp 11751 11762
imp 2392 11763
all 11764
= 59 690
imp 11766 89
all 11767
imp 11768 89
imp 363 11769
imp 229 11770
all 11771
* 775 5
* 7290 1
s 11774
= 11773 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 379 11782
imp 375 11783
imp 11772 11784
imp 2439 11785
all 11786
all 11787
spec 400 112 1423
spec 11788 17 11789
spec 11765 17 11790
spec 11748 5 11791
mp 359 11792 1423
mp 371 11793 1423
spec 92 17 1423
mp 11736 11794 11795
mp 797 11796 1423
= 7 563
imp 11798 89
all 11799
imp 11800 89
* 9854 17
s 11802
= 9886 11803
imp 11804 89
all 11805
imp 11806 89
imp 11801 11807
all 11808
imp 11809 89
all 11810
imp 11811 89
= 7 846
imp 11813 89
all 11814
imp 11815 89
* 8459 1
* 8490 17
s 11818
= 11817 11819
imp 11820 89
all 11821
imp 11822 89
imp 11816 11823
all 11824
imp 11825 89
all 11826
imp 11827 89
* 127 11803
+ 11829 17
* 9854 11830
s 11831
= 9886 11832
imp 11833 89
all 11834
imp 11835 89
imp 11801 11836
all 11837
* 17 9713
+ 11839 1
spec 11826 11840 1423
* 775 1
= 11842 5
imp 11843 89
all 11844
imp 11845 89
s 9963
* 9566 11847
* 112 11847
+ 11849 5
* 8190 11850
s 11851
= 1 11832
* 9854 1
s 11854
* 127 11855
+ 11856 1
* 9854 11857
s 11858
* 9856 11855
= 11859 11860
* 8490 1
s 11862
* 5 11863
+ 11864 1
* 8490 11865
s 11866
* 8490 5
s 11868
* 11869 11863
= 11867 11870
all 11871
spec 411 8190 1423
spec 11872 112 11873
spec 11861 5 11874
refl 11852
law 11876
subst 11853 11852 11848 11875 11877
= 1 127
imp 11879 89
* 9856 11803
= 9886 11881
imp 11882 89
all 11883
imp 11884 89
* 8490 364
s 11886
= 11842 11887
imp 11888 89
all 11889
imp 11890 89
* 11887 5
= 11842 11892
imp 11893 89
all 11894
imp 11895 89
imp 11891 11896
= 9806 17
imp 11898 89
all 11899
imp 11900 89
= 9806 69
imp 11902 89
all 11903
imp 11904 89
imp 11901 11905
all 11906
* 193 512
s 11908
spec 249 11909 1423
spec 11907 9566 11910
spec 11897 11847 11911
= 7 364
imp 11913 89
all 11914
imp 11915 89
= 11817 11887
imp 11917 89
all 11918
imp 11919 89
imp 9883 11920
spec 11921 1 1423
spec 209 127 9453
spec 252 1 1423
spec 251 127 11924
mp 11801 11925 1423
mp 7640 11923 11926
mp 11880 11927 1423
mp 11916 11922 11928
mp 9890 11912 11929
mp 11885 1423 11930
intro 11931
* 8490 112
s 11933
* 11887 11934
= 11817 11935
imp 11936 89
all 11937
imp 11938 89
subst 4018 1 127 1423 4020
* 846 690
s 11941
* 11942 1
= 11943 5
imp 11944 89
all 11945
imp 11946 89
* 11847 9566
= 1 11881
* 9856 1
* 1 9856
= 11950 11951
spec 66 9566 1423
spec 11952 11847 11953
refl 11848
law 11955
subst 11949 11848 11948 11954 11956
* 7260 1
= 11958 11803
imp 11959 89
all 11960
imp 11961 89
= 11943 11934
imp 11963 89
all 11964
imp 11965 89
* 11934 5
= 11943 11967
imp 11968 89
all 11969
imp 11970 89
imp 11966 11971
* 1308 780
s 11973
* 11974 1
= 11975 17
imp 11976 89
all 11977
imp 11978 89
= 11975 69
imp 11980 89
all 11981
imp 11982 89
imp 11979 11983
all 11984
spec 249 7231 1423
spec 11985 11847 11986
spec 11972 9566 11987
* 7231 17
= 11989 11847
spec 11960 17 1423
mp 11990 11991 1423
intro 11992
mp 11962 11988 11993
subst 11947 11948 11848 11957 11994
subst 11939 127 1 11940 11995
mp 11885 1423 11996
intro 11997
mp 11880 11932 11998
intro 11999
dne 12000
subst 11846 11848 11852 11878 12001
intro 12002
gen 12003
mp 11838 11841 12004
intro 12005
mp 11828 1423 12006
intro 12007
gen 12008
mp 11729 1423 12009
intro 12010
dne 12011
mp 11812 1423 12012
intro 12013
gen 12014
mp 11732 11797 12015
intro 12016
dne 12017
mp 11725 1423 12018
intro 12019
gen 12020
mp 11649 11710 12021
intro 12022
dne 12023
intro 12024
intro 12025
gen 12026
mp 11663 11706 12027
mp 11652 11655 12028
intro 12029
intro 12030
gen 12031
gen 12032
mp 443 11645 12033
intro 12034
* 17 3434
+ 12036 5
* 112 12037
s 12038
= 12039 1
* 17 17
* 5 12041
* 1 12042
+ 3656 10763
+ 12043 12044
+ 51 12045
s 348
* 12047 3434
= 1 12048
= 12048 1
+ 51 10763
+ 51 3656
* 12051 12052
+ 51 10741
* 12054 3469
= 12055 1
+ 12043 10763
+ 12052 12057
* 5 10744
+ 12059 10741
+ 3469 12060
= 12061 1
+ 3656 12057
+ 51 12063
+ 3468 12060
+ 51 12065
= 12066 216
+ 12059 1
+ 3468 12068
+ 3468 1
+ 12059 12070
= 12069 12071
+ 3473 8
+ 5 3474
= 12073 12074
all 12075
spec 34 3656 1423
spec 12076 12043 12077
spec 12072 10763 12078
refl 12064
law 12080
subst 12067 12063 12045 12079 12081
+ 3469 1
+ 51 12070
= 12083 12084
+ 3647 1
= 12086 11555
all 12087
spec 23 51 1423
spec 12088 3656 12089
spec 12085 12057 12090
subst 12062 12064 12046 12082 12091
* 51 12052
* 10763 12052
+ 12093 12094
* 51 3469
* 10741 3469
+ 12096 12097
= 12098 1
+ 12052 12094
+ 3469 12097
= 12101 12083
= 12097 1
+ 10763 12043
+ 10741 1
+ 1 10741
= 12105 12106
spec 15 10763 1423
spec 12107 12043 12108
* 10763 3656
+ 11048 12110
* 10741 51
* 10741 3468
+ 12112 12113
= 12114 1
+ 10763 12110
+ 10741 12113
= 12117 12105
= 12113 1
* 1 12041
* 5 12120
* 5 10743
* 17 12122
= 12123 1
* 64 12041
spec 11057 12041 11058
* 59 12041
* 69 10743
* 1 10743
= 12128 12129
= 70 3656
spec 66 5 1423
spec 12131 1 12132
refl 12127
law 12134
subst 12130 59 64 12133 12135
= 1 12128
* 148 1
* 112 59
= 12138 12139
all 12140
spec 86 5 1423
spec 12141 1 12142
spec 84 12041 12143
subst 12137 12127 12121 12144 12135
subst 12124 12127 12125 12136 12145
subst 12124 12125 12043 12126 12146
* 17 3656
* 5 12148
* 112 3468
* 17 12150
= 12151 70
= 12150 1
* 3656 17
* 3468 1
* 5 238
= 12155 12156
spec 85 17 4837
spec 12157 17 12158
* 70 17
* 148 112
= 12161 1015
= 238 1015
spec 66 17 1423
spec 12163 1 12164
refl 12160
law 12166
subst 12162 70 3656 12165 12167
= 1 12161
spec 10987 1 10988
spec 12140 17 12170
subst 12169 12160 12148 12171 12167
subst 12153 12160 12154 12168 12172
subst 12153 12154 12120 12159 12173
refl 12149
law 12175
subst 12152 12148 12120 12174 12176
* 17 238
= 11075 12178
spec 12141 17 12142
spec 12179 3656 12180
subst 12119 12149 12121 12177 12181
subst 12119 12121 12043 12147 12182
refl 12116
law 12184
subst 12118 12110 12043 12183 12185
+ 1 12113
= 12114 12187
spec 53 10763 1423
refl 12111
law 12190
subst 12188 11048 10763 12189 12191
subst 12115 12116 12104 12186 12192
* 10741 216
+ 12112 11075
= 12194 12195
* 10765 8
* 10765 5
+ 12198 10984
= 12197 12199
all 12200
spec 74 10763 1423
spec 12201 51 12202
spec 12196 3656 12203
subst 12103 12111 12104 12193 12204
subst 12103 12104 12057 12109 12205
refl 12100
law 12207
subst 12102 12094 12057 12206 12208
+ 1 12097
= 12098 12210
= 12096 1
* 51 3656
+ 7423 12213
* 51 3468
+ 7423 12215
= 12216 1
+ 51 12213
+ 51 12215
= 12219 216
spec 56 3656 1423
refl 12218
law 12222
subst 12220 12213 3656 12221 12223
+ 1 12215
= 12216 12225
refl 12214
law 12227
subst 12226 7423 51 7504 12228
subst 12217 12218 12052 12224 12229
* 51 216
+ 7423 55
= 12231 12232
spec 11524 51 11525
spec 12233 3656 12234
subst 12212 12214 12052 12230 12235
refl 12095
law 12237
subst 12211 12093 12052 12236 12238
subst 12099 12100 12058 12209 12239
* 12054 1
+ 55 11075
= 12241 12242
spec 3651 10763 3652
spec 12243 12052 12244
subst 12056 12095 12058 12240 12245
subst 12056 12058 12046 12092 12246
* 12051 402
* 12054 3434
= 12249 12241
= 3434 1
+ 3656 51
+ 1 3468
= 12070 12253
spec 15 3656 1423
spec 12254 51 12255
s 3656
= 1 3472
= 3472 1
+ 3656 0
s 12260
= 3496 193
add0 3656
law 12263
refl 12261
law 12265
subst 12262 12260 3656 12264 12266
addS 3656 0
law 12268
subst 12259 12261 12257 12267 12269
refl 12252
law 12271
subst 12258 12252 12257 12270 12272
= 3434 193
refl 402
law 12275
subst 12274 70 3656 12165 12276
subst 12251 12257 12252 12273 12277
subst 12251 12252 12052 12256 12278
refl 12248
law 12280
subst 12250 402 12052 12279 12281
* 1 3434
= 12048 12283
= 12047 1
+ 10763 51
spec 12107 51 12108
s 10763
+ 10741 51
= 1 12289
= 12289 1
+ 10763 0
s 12292
+ 10741 0
s 12294
= 12295 193
add0 10763
law 12297
refl 12293
law 12299
subst 12296 12292 10763 12298 12300
addS 10763 0
law 12302
subst 12291 12293 12288 12301 12303
refl 12286
law 12305
subst 12290 12286 12288 12304 12306
= 12047 193
spec 12163 5 12164
refl 407
law 12310
subst 12308 69 10763 12309 12311
subst 12285 12288 12286 12307 12312
subst 12285 12286 12051 12287 12313
refl 408
law 12315
subst 12284 407 12051 12314 12316
subst 12050 12248 12053 12282 12317
subst 12050 12053 12046 12247 12318
subst 12049 408 12046 12319 12316
+ 12045 51
+ 3468 10741
+ 12059 12322
+ 12323 51
= 12324 1
+ 51 12044
+ 12043 12326
+ 12059 216
+ 51 12068
= 12328 12329
* 17 10768
+ 12331 8
+ 12331 1
+ 5 12333
= 12332 12334
all 12335
spec 34 12043 1423
spec 12336 51 12337
spec 12330 12044 12338
+ 12044 51
+ 12043 12340
+ 12322 51
+ 12059 12342
= 12343 12068
= 12342 1
+ 3656 12051
+ 3468 216
= 12347 12084
spec 12076 51 12077
spec 12348 10763 12349
+ 3656 12286
+ 3468 12289
= 12352 12070
refl 12351
law 12354
subst 12353 12286 12051 12287 12355
+ 12322 1
+ 3468 12105
= 12357 12358
+ 3473 5
+ 12360 1
= 12361 12073
all 12362
spec 23 3656 1423
spec 12363 10763 12364
spec 12359 51 12365
subst 12345 12351 12346 12356 12366
subst 12345 12346 12326 12350 12367
refl 12341
law 12369
subst 12344 12340 12326 12368 12370
+ 12323 1
+ 12059 12357
= 12372 12373
+ 12331 5
+ 12375 1
= 12376 12332
all 12377
spec 23 12043 1423
spec 12378 12044 12379
spec 12374 51 12380
subst 12325 12341 12327 12371 12381
subst 12325 12327 12046 12339 12382
s 12045
= 1 12324
+ 12045 0
s 12386
+ 12323 0
s 12388
= 12389 193
add0 12045
law 12391
refl 12387
law 12393
subst 12390 12386 12045 12392 12394
addS 12045 0
law 12396
subst 12325 12387 12384 12395 12397
refl 12321
law 12399
subst 12385 12321 12384 12398 12400
= 12039 193
= 12038 1
* 1 10763
+ 12404 5
+ 1 12405
* 17 12406
* 5 10741
+ 12408 17
+ 5 12409
* 112 12410
= 12411 1
* 17 12405
+ 70 12413
* 112 12409
+ 148 12415
= 12416 1
+ 3656 12413
+ 3468 12415
= 12419 12070
= 12415 1
* 17 12404
+ 12422 69
* 112 12408
+ 12424 348
= 12425 1
+ 12043 69
+ 12059 348
= 12428 12068
refl 12427
law 12430
subst 12429 69 10763 12309 12431
+ 1 348
= 12425 12433
= 12424 1
* 17 10763
* 1 12436
* 5 11420
= 12438 59
= 11420 1
* 10763 17
spec 12179 17 12180
* 69 17
= 11426 1015
refl 12443
law 12445
subst 12444 69 10763 12309 12446
= 1 11426
* 348 1
* 112 70
= 12449 12450
spec 10987 5 10988
spec 12451 17 12452
subst 12448 12443 12436 12453 12446
subst 12440 12443 12441 12447 12454
subst 12440 12441 12042 12442 12455
refl 12437
law 12457
subst 12439 12436 12042 12456 12458
* 3656 10763
spec 12157 10763 12158
* 70 10763
* 148 10741
= 12463 10742
refl 12462
law 12465
subst 12464 70 3656 12165 12466
= 1 12463
spec 12140 10763 12170
subst 12468 12462 12422 12469 12466
subst 12435 12462 12460 12467 12470
subst 12435 12460 12437 12461 12471
subst 12435 12437 12043 12459 12472
refl 12423
law 12474
subst 12434 12422 12043 12473 12475
subst 12426 12427 12057 12432 12476
+ 12408 1
* 112 12478
+ 12424 238
= 12479 12480
spec 10957 12404 10958
spec 12481 5 12482
subst 12421 12423 12057 12477 12483
refl 12418
law 12485
subst 12420 12413 12057 12484 12486
+ 1 12415
= 12416 12488
refl 12414
law 12490
subst 12489 70 3656 12165 12491
subst 12417 12418 12063 12487 12492
spec 10957 1 10958
spec 10153 12405 12494
subst 12412 12414 12063 12493 12495
subst 12412 12063 12045 12079 12496
= 12038 238
= 12037 1
+ 12405 1
+ 12409 5
= 12501 1
+ 12404 13
+ 12408 8
+ 5 12478
= 12504 12505
* 17 10765
+ 12507 8
+ 12507 1
+ 5 12509
= 12508 12510
all 12511
spec 34 12404 1423
spec 12512 1 12513
spec 12506 5 12514
+ 12404 8
+ 12408 18
= 12517 12478
refl 12516
law 12519
subst 12518 8 13 10335 12520
+ 12409 1
+ 12408 25
= 12522 12523
+ 12507 5
+ 12525 1
= 12526 12508
all 12527
spec 23 12404 1423
spec 12528 5 12529
spec 12524 1 12530
subst 12502 12516 12503 12521 12531
subst 12502 12503 12406 12515 12532
= 12037 13
= 12036 1
* 5 12052
* 17 3469
= 12537 1
+ 5 12404
spec 9476 12404 9477
* 5 3656
+ 10137 12541
* 17 3468
+ 10140 12543
= 12544 1
+ 5 12541
+ 17 12543
= 12547 25
= 12543 1
* 64 17
spec 11057 17 11058
* 59 17
* 69 112
= 12553 1015
refl 12552
law 12555
subst 12554 59 64 12133 12556
= 1 12553
spec 84 17 12143
subst 12558 12552 12541 12559 12556
subst 12549 12552 12550 12557 12560
subst 12549 12550 12404 12551 12561
refl 12546
law 12563
subst 12548 12541 12404 12562 12564
+ 1 12543
= 12544 12566
refl 12542
law 12568
subst 12567 10137 5 4678 12569
subst 12545 12546 12539 12565 12570
spec 10169 3656 10170
subst 12538 12542 12539 12571 12572
subst 12538 12539 12405 12540 12573
= 12036 70
refl 403
law 12576
subst 12575 402 12052 12279 12577
subst 12535 12536 12405 12574 12578
refl 404
law 12580
subst 12534 403 12405 12579 12581
subst 12499 12500 12406 12533 12582
refl 405
law 12584
subst 12498 404 12406 12583 12585
subst 12403 12407 12045 12497 12586
refl 406
law 12588
subst 12402 405 12045 12587 12589
subst 12040 12384 12321 12401 12590
subst 12040 12321 12046 12383 12591
subst 12040 12046 408 12320 12592
gen 12593
gen 12594
gen 12595
mp 412 12035 12596
intro 12597
* 6618 5
* 7231 1
s 12600
= 12599 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
= 58 364
imp 12609 89
all 12610
spec 8187 193 1423
spec 220 1 1423
mp 220 12612 12613
= 113 127
imp 12615 89
all 12616
imp 12617 89
imp 635 186
imp 8069 12619
spec 11692 17 11693
spec 12620 112 12621
+ 193 5
= 12623 17
spec 421 5 1423
+ 6 17
= 12626 1
+ 51 13
+ 168 5
= 1 12629
= 12629 1
+ 4900 5
= 12632 1
+ 51 18
= 12634 216
refl 11555
law 12636
subst 12635 8 13 10335 12637
+ 4900 1
+ 51 25
= 12639 12640
spec 12088 5 12089
spec 12641 1 12642
subst 12633 11555 12628 12638 12643
= 12629 13
= 168 1
+ 5 51
spec 9476 51 9477
= 1 4927
= 4927 1
+ 5 0
s 12651
= 4934 193
add0 5
law 12654
refl 12652
law 12656
subst 12653 12651 5 12655 12657
addS 5 0
law 12659
subst 12650 12652 6 12658 12660
refl 12647
law 12662
subst 12649 12647 6 12661 12663
subst 12646 12647 3647 12648 12664
refl 7
law 12666
subst 12645 6 3647 12665 12667
subst 12631 12086 12628 12644 12668
subst 12630 7 12628 12669 12667
+ 216 5
spec 12088 1 12089
spec 12087 5 12672
= 12626 42
= 6 1
spec 15 1 1423
spec 14 51 12676
= 1 12647
= 12647 1
s 7513
= 12652 193
add0 1
law 12682
refl 12680
law 12684
subst 12681 7513 1 12683 12685
addS 1 0
law 12687
subst 12679 12680 193 12686 12688
refl 3479
law 12690
subst 12678 3479 193 12689 12691
subst 12675 3479 216 12677 12692
refl 12623
law 12694
subst 12674 193 216 12693 12695
subst 12627 12671 12628 12673 12696
subst 12627 12628 7 12670 12697
subst 12627 7 17 1423 12698
mp 12624 12625 12699
intro 12700
mp 423 12622 12701
mp 12618 12702 1423
mp 9498 12614 12703
* 8337 5
s 11958
= 12705 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
* 6618 1
* 6617 6617
* 6617 12715
s 12716
= 12714 12717
imp 12718 89
all 12719
= 216 6617
imp 12721 89
all 12722
imp 12723 89
spec 346 380 1423
= 216 568
imp 12726 89
all 12727
imp 12728 89
imp 229 12729
imp 9660 12730
spec 236 168 1423
spec 12731 364 12732
mp 9656 12733 9691
mp 2392 12734 1423
mp 12724 12725 12735
* 563 690
s 12737
* 12738 5
s 11943
= 12739 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
* 561 8336
* 3394 12748
+ 12749 5
* 8337 12750
= 12751 12706
imp 12752 89
all 12753
imp 12754 89
* 283 6617
* 2306 12756
+ 12757 1
spec 12745 12758 1423
* 6618 12758
* 7231 12757
s 12761
= 12760 12762
spec 12753 12757 1423
= 12751 1
* 6618 12757
+ 12766 12714
* 8337 12749
+ 12768 12705
= 12769 1
+ 12766 12717
* 8336 8336
* 8336 12772
s 12773
+ 12768 12774
= 12775 1
* 513 12757
s 12777
+ 12766 12778
* 7169 12749
s 12780
+ 12768 12781
= 12782 1
+ 6618 513
* 12784 12757
s 12785
+ 8337 7169
* 12787 12749
s 12788
* 1 12749
s 12790
= 12789 12791
= 1 7260
= 7260 1
+ 283 168
* 12795 512
s 12796
+ 561 283
* 12798 519
s 12799
= 12800 1
+ 6617 513
s 12802
= 1 12787
+ 8337 1
+ 8336 1
s 12806
= 12805 12807
spec 11 6617 1423
spec 12808 513 12809
refl 12784
law 12811
subst 12804 12784 12803 12810 12812
= 12800 193
* 12798 1
+ 571 288
= 12815 12816
+ 563 5
* 12818 1
+ 8937 59
= 12819 12820
all 12821
spec 80 283 1423
spec 12822 168 12823
spec 12817 512 12824
refl 12797
law 12826
subst 12814 12796 12802 12825 12827
subst 12801 12803 12784 12813 12828
s 2659
= 7260 12830
+ 283 17
s 12832
= 1 12798
addS 283 17
law 12835
refl 12795
law 12837
subst 12834 12795 12833 12836 12838
= 563 193
+ 561 112
= 1 12841
refl 12832
law 12843
subst 12842 12832 127 1423 12844
refl 561
law 12846
subst 12840 127 12832 12845 12847
subst 10306 12833 12795 12839 12848
refl 7231
law 12850
subst 12831 561 12795 12849 12851
subst 12794 12797 12784 12829 12852
subst 12793 7231 12784 12853 12851
refl 12786
law 12855
subst 12792 12784 7231 12854 12856
+ 12766 12777
s 12858
+ 12768 12780
s 12860
= 12861 193
= 1 12788
* 12787 1
* 8337 1
* 7169 1
+ 12865 12866
= 12864 12867
+ 12738 5
* 12869 1
* 12738 1
+ 12871 59
= 12870 12872
all 12873
spec 80 6618 1423
spec 12874 513 12875
spec 12868 12757 12876
refl 12785
law 12878
subst 12863 12785 12858 12877 12879
refl 12859
law 12881
subst 12862 12858 12785 12880 12882
addS 12766 12777
law 12884
subst 12783 12859 12786 12883 12885
subst 12783 12786 12762 12857 12886
+ 12768 193
= 12775 12888
= 1 12780
= 12780 1
* 168 2306
* 512 12756
* 12892 12893
* 519 12748
* 1 12895
= 12896 12773
* 283 3394
= 1 12898
= 12898 1
* 168 5
* 283 12901
* 283 17
* 561 12903
= 12904 571
refl 12902
law 12906
subst 12905 12901 512 1423 12907
+ 12408 3468
+ 10763 12909
+ 5 12910
= 1 12904
= 12904 1
+ 5 10763
* 3622 12914
* 3624 10746
= 12916 1
+ 12914 12909
+ 10746 1
+ 17 12105
= 12919 12920
spec 10044 10763 10045
spec 12921 12909 12922
* 51 12914
* 112 12914
+ 12924 12925
* 51 10746
* 127 10746
+ 12927 12928
= 12929 1
+ 12914 12925
+ 10746 12928
= 12932 12919
= 12928 1
+ 3468 12408
spec 3476 12408 3477
* 112 10763
+ 148 12937
* 127 10741
+ 146 12939
= 12940 1
+ 3468 12937
+ 3473 12939
= 12943 3474
= 12939 1
* 5 348
* 17 4585
= 12947 70
refl 12946
law 12949
subst 12948 348 10741 11127 12950
* 3468 17
* 3473 1
* 17 3481
= 12953 12954
spec 12141 112 12142
spec 12955 17 12956
* 148 17
* 146 112
= 12959 1015
refl 12958
law 12961
subst 12960 148 3468 3485 12962
= 1 12959
* 146 1
* 127 70
= 12965 12966
spec 4852 5 4853
spec 12967 17 12968
subst 12964 12958 12937 12969 12962
subst 12945 12958 12952 12963 12970
subst 12945 12952 12946 12957 12971
subst 12945 12946 12408 12951 12972
refl 12942
law 12974
subst 12944 12937 12408 12973 12975
+ 1 12939
= 12940 12977
refl 12938
law 12979
subst 12978 148 3468 3485 12980
subst 12941 12942 12935 12976 12981
* 127 25
+ 146 3481
= 12983 12984
* 364 8
+ 3709 3217
= 12986 12987
all 12988
spec 74 112 1423
spec 12989 5 12990
spec 12985 10763 12991
subst 12934 12938 12935 12982 12992
subst 12934 12935 12909 12936 12993
refl 12931
law 12995
subst 12933 12925 12909 12994 12996
+ 1 12928
= 12929 12998
= 12927 1
* 51 10763
+ 719 13001
+ 3628 11500
= 13003 1
+ 5 13001
+ 17 11500
= 13006 25
spec 56 10763 1423
refl 13005
law 13009
subst 13007 13001 10763 13008 13010
+ 1 11500
= 13003 13012
refl 13002
law 13014
subst 13013 719 5 3639 13015
subst 13004 13005 12914 13011 13016
spec 11520 10763 11526
subst 13000 13002 12914 13017 13018
refl 12926
law 13020
subst 12999 12924 12914 13019 13021
subst 12930 12931 12918 12997 13022
spec 3646 12914 3653
subst 12917 12926 12918 13023 13024
subst 12917 12918 12911 12923 13025
* 3622 12901
* 3624 12903
= 13028 3644
= 12903 1
* 4900 5
* 3622 17
= 13032 1
+ 719 69
+ 3628 348
= 13035 1
+ 5 69
+ 17 348
= 13038 25
refl 13037
law 13040
subst 13039 69 10763 12309 13041
= 13035 12433
refl 13034
law 13044
subst 13043 719 5 3639 13045
subst 13036 13037 12914 13042 13046
= 11600 11603
spec 3651 17 3652
spec 13048 5 13049
subst 13033 13034 12914 13047 13050
= 12903 3656
refl 12901
law 13053
subst 13052 168 4900 4945 13054
subst 13030 13031 12914 13051 13055
refl 13027
law 13057
subst 13029 12901 12914 13056 13058
* 1 12903
= 12904 13060
subst 13061 283 3622 3682 12907
subst 12913 13027 12915 13059 13062
subst 12913 12915 12911 13026 13063
subst 12912 12902 12911 13064 12907
* 4900 3619
+ 17 3473
* 3622 13067
= 13068 1
+ 10763 12408
+ 3619 13070
+ 10741 12507
+ 13067 13072
= 13073 1
+ 3468 13070
+ 5 13075
+ 3473 13072
+ 17 13077
= 13078 25
= 13077 1
+ 10763 12935
+ 3473 12507
+ 10741 13082
= 13083 12105
refl 13081
law 13085
subst 13084 12935 12909 12936 13086
+ 3473 12105
+ 10741 3474
= 13088 13089
+ 854 8
+ 854 1
+ 5 13092
= 13091 13093
all 13094
spec 34 3468 1423
spec 13095 10763 13096
spec 13090 12408 13097
subst 13080 13081 12910 13087 13098
refl 13076
law 13100
subst 13079 13075 12910 13099 13101
+ 13067 1
+ 17 3474
= 13103 13104
spec 10044 3468 10045
spec 13105 13070 13106
subst 13074 13076 12911 13102 13107
* 51 3619
* 17 3619
+ 13109 13110
* 51 13067
* 112 13067
+ 13112 13113
= 13114 1
+ 3619 13110
+ 13067 13113
= 13117 13103
= 13113 1
+ 69 12543
* 112 3473
+ 348 13121
= 13122 1
+ 10763 12543
+ 10741 13121
= 13125 12105
= 13121 1
* 10763 112
spec 12179 112 12180
* 348 127
= 13130 3482
refl 12553
law 13132
subst 13131 69 10763 12309 13133
= 1 13130
spec 12451 112 12452
subst 13135 12553 12543 13136 13133
subst 13127 12553 13128 13134 13137
subst 13127 13128 12408 13129 13138
refl 13124
law 13140
subst 13126 12543 12408 13139 13141
+ 1 13121
= 13122 13143
refl 13120
law 13145
subst 13144 69 10763 12309 13146
subst 13123 13124 13070 13142 13147
* 112 25
+ 348 238
= 13149 13150
spec 10957 5 10958
spec 13151 3468 13152
subst 13119 13120 13070 13148 13153
refl 13116
law 13155
subst 13118 13110 13070 13154 13156
+ 1 13113
= 13114 13158
= 13112 1
+ 719 12215
* 51 3473
+ 3628 13162
= 13163 1
+ 5 12215
+ 17 13162
= 13166 25
spec 56 3468 1423
refl 13165
law 13169
subst 13167 12215 3468 13168 13170
+ 1 13162
= 13163 13172
refl 13161
law 13174
subst 13173 719 5 3639 13175
subst 13164 13165 3619 13171 13176
spec 11520 3468 11526
subst 13160 13161 3619 13177 13178
refl 13111
law 13180
subst 13159 13109 3619 13179 13181
subst 13115 13116 13071 13157 13182
spec 13048 3619 13049
subst 13069 13111 13071 13183 13184
subst 13069 13071 12911 13108 13185
* 4900 2306
* 3622 3394
= 13188 11600
refl 13187
law 13190
subst 13189 2306 3619 3686 13191
* 1 3394
= 12898 13193
refl 12892
law 13195
subst 13194 168 4900 4945 13196
subst 12900 13187 13066 13192 13197
subst 12900 13066 12911 13186 13198
subst 12900 12911 12902 13065 13199
subst 12900 12902 6617 12908 13200
subst 12899 12892 6617 13201 13196
* 8336 1
= 13203 12773
= 1 12895
= 12895 1
* 512 283
* 13207 6617
* 519 561
* 13209 8336
* 1 8336
= 13210 13211
spec 3168 283 3169
refl 13208
law 13214
subst 13212 13207 6617 13213 13215
= 1 13210
* 13209 1
* 519 571
= 13218 13219
* 3231 1
* 690 59
= 13221 13222
all 13223
spec 86 512 1423
spec 13224 283 13225
spec 13220 6617 13226
subst 13217 13208 12893 13227 13215
subst 13206 13208 12715 13216 13228
refl 12893
law 13230
subst 13205 12893 12715 13229 13231
refl 12716
law 13233
subst 13204 12715 12893 13232 13234
subst 12897 6617 12892 13202 13235
* 3394 1
* 7169 13237
* 12898 3167
= 13238 13239
* 7215 59
* 690 1
* 568 13242
= 13241 13243
all 13244
* 5613 59
* 988 70
= 13246 13247
all 13248
all 13249
spec 354 168 1423
spec 13250 512 13251
spec 13245 2306 13252
spec 13240 12756 13253
subst 12891 12894 12716 13236 13254
refl 12777
law 13256
subst 12890 12777 12716 13255 13257
refl 12771
law 13259
subst 12889 12716 12777 13258 13260
subst 12776 12779 12762 12887 13261
+ 12768 1
= 12769 13263
refl 12767
law 13265
subst 13264 12714 12717 1423 13266
subst 12770 12771 12762 13262 13267
+ 12749 1
* 8337 13269
+ 12768 12865
= 13270 13271
* 12738 8
+ 12739 12871
= 13273 13274
all 13275
spec 74 6618 1423
spec 13276 12757 13277
spec 13272 1 13278
subst 12765 12767 12762 13268 13279
mp 12763 12764 13280
intro 13281
mp 12755 12759 13282
intro 13283
mp 12747 1423 13284
intro 13285
gen 13286
mp 12720 12736 13287
intro 13288
dne 13289
mp 12713 1423 13290
intro 13291
gen 13292
mp 12611 12704 13293
intro 13294
dne 13295
mp 12608 1423 13296
intro 13297
gen 13298
mp 378 1423 13299
intro 13300
dne 13301
intro 13302
intro 13303
intro 13304
intro 13305
gen 13306
gen 13307
gen 13308
gen 13309
mp 401 12598 13310
intro 13311
* 4585 69
= 13313 1
* 112 83
* 112 69
* 127 13316
= 13317 1
* 112 11056
* 146 148
= 1 13320
spec 12967 70 12968
refl 350
law 13323
subst 13321 350 13319 13322 13324
= 13317 3481
= 13316 1
* 17 148
= 1 13328
= 13328 1
= 13328 70
refl 11056
law 13332
subst 13331 70 3656 12165 13333
subst 13330 12541 12404 12562 13334
subst 13329 11056 12404 13335 13333
* 17 64
= 12937 1
* 1 69
= 12946 59
refl 13339
law 13341
subst 13340 69 10763 12309 13342
* 3656 5
spec 12157 5 12158
* 70 5
= 12958 3656
refl 13346
law 13348
subst 13347 70 3656 12165 13349
= 1 12958
spec 12140 5 12170
subst 13351 13346 13337 13352 13349
subst 13338 13346 13344 13350 13353
subst 13338 13344 13339 13345 13354
subst 13338 13339 12404 13343 13355
= 13316 238
refl 83
law 13358
subst 13357 59 64 12133 13359
subst 13327 13337 12404 13356 13360
subst 13327 12404 11056 13336 13361
refl 13315
law 13363
subst 13326 83 11056 13362 13364
subst 13318 13319 350 13325 13365
spec 11435 59 11436
subst 13314 13315 350 13366 13367
gen 13368
gen 13369
gen 13370
gen 13371
mp 355 13312 13372
intro 13373
spec 337 1 1423
mp 229 13375 1423
* 168 1
* 17 12041
s 13378
= 13377 13379
imp 13380 89
all 13381
imp 13382 89
s 59
* 6 13384
= 13385 341
spec 13381 13384 1423
s 64
* 193 13388
* 1 1
* 1 13390
s 13391
= 13389 13392
subst 4127 5 193 1423 4135
* 6 5
s 13395
* 6849 13396
= 13397 1
+ 13390 13391
+ 13390 13399
+ 13390 13400
+ 1 13401
+ 1 13402
+ 1 13403
+ 51 13404
+ 51 13405
* 193 193
* 193 13407
s 13408
* 6 6
* 6 13410
s 13411
= 1 13412
= 13412 1
+ 13405 51
+ 339 340
+ 339 13416
+ 339 13417
+ 5 13418
+ 5 13419
+ 5 13420
+ 51 13421
+ 13422 51
= 13423 1
+ 13404 51
+ 51 13425
+ 13421 51
+ 51 13427
= 13428 216
= 13427 1
+ 51 13403
+ 1 13431
spec 11556 13403 11558
+ 13403 51
+ 1 13434
+ 13420 51
+ 5 13436
= 13437 8
= 13436 1
+ 51 13402
+ 1 13440
spec 11556 13402 11558
+ 13402 51
+ 1 13443
+ 13419 51
+ 5 13445
= 13446 8
= 13445 1
+ 51 13401
+ 1 13449
spec 11556 13401 11558
+ 13401 51
+ 1 13452
+ 13418 51
+ 5 13454
= 13455 8
= 13454 1
+ 51 13400
+ 13390 13458
+ 339 216
+ 339 1
+ 51 13461
= 13460 13462
+ 12041 8
+ 12041 1
+ 5 13465
= 13464 13466
all 13467
spec 34 13390 1423
spec 13468 51 13469
spec 13463 13400 13470
+ 13400 51
+ 13390 13472
+ 13417 51
+ 339 13474
= 13475 13461
= 13474 1
+ 51 13399
+ 13390 13478
spec 13463 13399 13470
+ 13399 51
+ 13390 13481
+ 13416 51
+ 339 13483
= 13484 13461
= 13483 1
+ 51 13391
+ 13390 13487
spec 13463 13391 13470
+ 13391 51
+ 13390 13490
+ 340 51
+ 339 13492
= 13493 13461
+ 340 1
+ 1 340
= 13495 13496
spec 15 13391 1423
spec 13497 51 13498
refl 13491
law 13500
subst 13494 13490 13487 13499 13501
+ 13416 1
+ 339 13495
= 13503 13504
+ 12041 5
+ 13506 1
= 13507 13464
all 13508
spec 23 13390 1423
spec 13509 13391 13510
spec 13505 51 13511
subst 13486 13491 13488 13502 13512
subst 13486 13488 13478 13489 13513
refl 13482
law 13515
subst 13485 13481 13478 13514 13516
+ 13417 1
+ 339 13503
= 13518 13519
spec 13509 13399 13510
spec 13520 51 13521
subst 13477 13482 13479 13517 13522
subst 13477 13479 13458 13480 13523
refl 13473
law 13525
subst 13476 13472 13458 13524 13526
+ 13418 1
+ 339 13518
= 13528 13529
spec 13509 13400 13510
spec 13530 51 13531
subst 13457 13473 13459 13527 13532
subst 13457 13459 13449 13471 13533
refl 13453
law 13535
subst 13456 13452 13449 13534 13536
+ 13419 1
+ 5 13528
= 13538 13539
spec 22 13401 10086
spec 13540 51 13541
subst 13448 13453 13450 13537 13542
subst 13448 13450 13440 13451 13543
refl 13444
law 13545
subst 13447 13443 13440 13544 13546
+ 13420 1
+ 5 13538
= 13548 13549
spec 22 13402 10086
spec 13550 51 13551
subst 13439 13444 13441 13547 13552
subst 13439 13441 13431 13442 13553
refl 13435
law 13555
subst 13438 13434 13431 13554 13556
+ 13421 1
+ 5 13548
= 13558 13559
spec 22 13403 10086
spec 13560 51 13561
subst 13430 13435 13432 13557 13562
subst 13430 13432 13405 13433 13563
refl 13426
law 13565
subst 13429 13425 13405 13564 13566
+ 13422 1
+ 51 13558
= 13568 13569
spec 12088 13404 12089
spec 13570 51 13571
subst 13424 13426 13406 13567 13572
s 13405
= 1 13423
+ 13405 0
s 13576
+ 13422 0
s 13578
= 13579 193
add0 13405
law 13581
refl 13577
law 13583
subst 13580 13576 13405 13582 13584
addS 13405 0
law 13586
subst 13424 13577 13574 13585 13587
refl 13415
law 13589
subst 13575 13415 13574 13588 13590
= 13412 193
= 13411 1
+ 1 13390
+ 1 13594
+ 51 13595
* 216 13596
+ 5 339
+ 5 13598
+ 51 13599
* 3647 13600
= 13601 1
+ 1 13400
+ 13596 13603
+ 5 13417
+ 13600 13605
= 13606 1
+ 13595 13603
+ 51 13608
+ 13599 13605
+ 51 13610
= 13611 216
= 13610 1
+ 13594 13603
+ 1 13614
+ 13598 13605
+ 5 13616
= 13617 8
= 13616 1
+ 13390 13603
+ 1 13620
+ 339 13605
+ 5 13622
= 13623 8
+ 339 8
+ 5 13461
= 13625 13626
spec 13468 1 13469
spec 13627 13400 13628
refl 13621
law 13630
subst 13624 13620 13402 13629 13631
+ 13598 1
= 13633 13626
spec 22 13390 10086
spec 13634 13603 13635
subst 13619 13621 13403 13632 13636
refl 13615
law 13638
subst 13618 13614 13403 13637 13639
+ 13599 1
+ 5 13633
= 13641 13642
spec 22 13594 10086
spec 13643 13603 13644
subst 13613 13615 13404 13640 13645
refl 13609
law 13647
subst 13612 13608 13404 13646 13648
+ 13600 1
+ 51 13641
= 13650 13651
spec 12088 13595 12089
spec 13652 13603 13653
subst 13607 13609 13405 13649 13654
* 51 13596
* 1 13596
+ 13656 13657
* 51 13600
* 5 13600
+ 13659 13660
= 13661 1
+ 13596 13657
+ 13600 13660
= 13664 13650
= 13660 1
* 1 13595
+ 52 13667
* 5 13599
+ 10137 13669
= 13670 1
+ 1 13667
+ 5 13669
= 13673 8
= 13669 1
* 1 13594
+ 13390 13676
* 5 13598
+ 339 13678
= 13679 13461
* 5 8
+ 339 59
= 13681 13682
spec 73 1 10190
spec 13683 13390 13684
refl 13677
law 13686
subst 13680 13676 13399 13685 13687
spec 13683 13594 13684
subst 13675 13677 13400 13688 13689
refl 13672
law 13691
subst 13674 13667 13400 13690 13692
+ 1 13669
= 13670 13694
refl 13668
law 13696
subst 13695 52 1 10198 13697
subst 13671 13672 13603 13693 13698
spec 10205 13595 10206
subst 13666 13668 13603 13699 13700
refl 13663
law 13702
subst 13665 13657 13603 13701 13703
+ 1 13660
= 13661 13705
= 13659 1
* 51 13595
+ 7423 13708
* 51 13599
+ 7423 13710
= 13711 1
+ 51 13708
+ 51 13710
= 13714 216
= 13710 1
* 51 13594
+ 55 13717
* 51 13598
+ 719 13719
= 13720 1
+ 1 13717
+ 5 13719
= 13723 8
= 13719 1
* 51 13390
+ 55 13726
* 51 339
+ 719 13728
= 13729 1
+ 1 13726
+ 5 13728
= 13732 8
spec 56 13390 1423
refl 13731
law 13735
subst 13733 13726 13390 13734 13736
+ 1 13728
= 13729 13738
refl 13727
law 13740
subst 13739 55 1 10671 13741
subst 13730 13731 13594 13737 13742
spec 11524 1 11525
spec 11523 13390 13744
subst 13725 13727 13594 13743 13745
refl 13722
law 13747
subst 13724 13717 13594 13746 13748
+ 1 13719
= 13720 13750
refl 13718
law 13752
subst 13751 55 1 10671 13753
subst 13721 13722 13595 13749 13754
spec 11523 13594 13744
subst 13716 13718 13595 13755 13756
refl 13713
law 13758
subst 13715 13708 13595 13757 13759
+ 1 13710
= 13711 13761
refl 13709
law 13763
subst 13762 7423 51 7504 13764
subst 13712 13713 13596 13760 13765
spec 12233 13595 12234
subst 13707 13709 13596 13766 13767
refl 13658
law 13769
subst 13706 13656 13596 13768 13770
subst 13662 13663 13604 13704 13771
spec 3651 1 3652
spec 3650 13596 13773
subst 13602 13658 13604 13772 13774
subst 13602 13604 13405 13655 13775
* 216 13407
* 3647 13410
= 13778 3648
= 13410 1
* 216 216
* 3647 3647
= 13782 1
+ 216 13594
spec 12087 13594 12672
* 1 216
+ 12231 13786
* 51 3647
* 5 3647
+ 13788 13789
= 13790 1
+ 216 13786
+ 3647 13789
= 13793 12086
= 13789 1
+ 52 13390
+ 10137 339
+ 1 339
= 13797 13798
refl 13796
law 13800
subst 13799 52 1 10198 13801
spec 10205 1 10206
subst 13795 13796 13594 13802 13803
refl 13792
law 13805
subst 13794 13786 13594 13804 13806
+ 1 13789
= 13790 13808
= 13788 1
+ 7423 719
= 13811 1
+ 51 55
+ 51 719
= 13814 216
refl 13813
law 13816
subst 13815 55 1 10671 13817
+ 1 719
= 13811 13819
refl 12232
law 13821
subst 13820 7423 51 7504 13822
subst 13812 13813 216 13818 13823
spec 12233 1 12234
subst 13810 12232 216 13824 13825
refl 13787
law 13827
subst 13809 12231 216 13826 13828
subst 13791 13792 13784 13807 13829
spec 3650 216 13773
subst 13783 13787 13784 13830 13831
subst 13783 13784 13596 13785 13832
* 216 193
* 3647 6
= 13835 3648
refl 13834
law 13837
subst 13836 193 216 12693 13838
* 1 6
= 13410 13840
refl 13407
law 13842
subst 13841 193 216 12693 13843
subst 13780 13834 13781 13839 13844
subst 13780 13781 13596 13833 13845
refl 13777
law 13847
subst 13779 13407 13596 13846 13848
* 1 13410
= 13411 13850
refl 13408
law 13852
subst 13851 193 216 12693 13853
subst 13593 13777 13597 13849 13854
subst 13593 13597 13405 13776 13855
refl 13409
law 13857
subst 13592 13408 13405 13856 13858
subst 13414 13574 13415 13591 13859
subst 13414 13415 13406 13573 13860
subst 13413 13409 13406 13861 13858
+ 51 216
+ 51 13594
* 13863 13864
+ 51 3647
+ 51 13598
* 13866 13867
= 13868 1
+ 1 13603
+ 51 13870
+ 13864 13871
+ 5 13605
+ 51 13873
+ 13867 13874
= 13875 1
+ 13594 13871
+ 51 13877
+ 13598 13874
+ 51 13879
= 13880 216
= 13879 1
+ 13390 13871
+ 1 13883
+ 339 13874
+ 5 13885
= 13886 8
= 13885 1
+ 13390 13870
+ 51 13889
+ 339 13873
+ 51 13891
= 13892 216
= 13891 1
spec 13627 13603 13628
subst 13894 13621 13403 13632 13895
refl 13890
law 13897
subst 13893 13889 13403 13896 13898
spec 13463 13870 13470
subst 13888 13890 13431 13899 13900
refl 13884
law 13902
subst 13887 13883 13431 13901 13903
spec 13634 13871 13635
subst 13882 13884 13432 13904 13905
subst 13882 13432 13405 13433 13906
refl 13878
law 13908
subst 13881 13877 13405 13907 13909
+ 13867 1
+ 51 13633
= 13911 13912
spec 12088 13594 12089
spec 13913 13871 13914
subst 13876 13878 13406 13910 13915
* 51 13864
* 216 13864
+ 13917 13918
* 51 13867
* 3647 13867
+ 13920 13921
= 13922 1
+ 13864 13918
+ 13867 13921
= 13925 13911
= 13921 1
+ 1 13399
+ 13864 13928
+ 5 13416
+ 13867 13930
= 13931 1
+ 13594 13928
+ 51 13933
+ 13598 13930
+ 51 13935
= 13936 216
= 13935 1
+ 13390 13928
+ 1 13939
+ 339 13930
+ 5 13941
= 13942 8
spec 13627 13399 13628
refl 13940
law 13945
subst 13943 13939 13603 13944 13946
spec 13634 13928 13635
subst 13938 13940 13870 13947 13948
refl 13934
law 13950
subst 13937 13933 13870 13949 13951
spec 13913 13928 13914
subst 13932 13934 13871 13952 13953
* 1 13864
+ 13917 13955
* 5 13867
+ 13920 13957
= 13958 1
+ 13864 13955
+ 13867 13957
= 13961 13911
= 13957 1
+ 52 13676
+ 10137 13678
= 13965 1
+ 1 13676
+ 5 13678
= 13968 8
refl 13967
law 13970
subst 13969 13676 13399 13685 13971
+ 1 13678
= 13965 13973
refl 13964
law 13975
subst 13974 52 1 10198 13976
subst 13966 13967 13928 13972 13977
spec 10205 13594 10206
subst 13963 13964 13928 13978 13979
refl 13960
law 13981
subst 13962 13955 13928 13980 13982
+ 1 13957
= 13958 13984
= 13920 1
+ 7423 13717
+ 7423 13719
= 13988 1
+ 51 13717
+ 51 13719
= 13991 216
refl 13990
law 13993
subst 13992 13717 13594 13746 13994
= 13988 13750
refl 13987
law 13997
subst 13996 7423 51 7504 13998
subst 13989 13990 13864 13995 13999
spec 12233 13594 12234
subst 13986 13987 13864 14000 14001
refl 13956
law 14003
subst 13985 13917 13864 14002 14004
subst 13959 13960 13929 13983 14005
spec 3650 13864 13773
subst 13927 13956 13929 14006 14007
subst 13927 13929 13871 13954 14008
refl 13924
law 14010
subst 13926 13918 13871 14009 14011
+ 1 13921
= 13922 14013
refl 13919
law 14015
subst 14014 13917 13864 14002 14016
subst 13923 13924 13872 14012 14017
* 13866 1
+ 55 3648
= 14019 14020
spec 3651 216 3652
spec 14021 13864 14022
subst 13869 13919 13872 14018 14023
subst 13869 13872 13406 13916 14024
* 193 1
s 14026
* 13863 14027
* 13866 13396
= 14029 14019
= 13396 1
+ 13594 51
+ 13598 51
= 14033 1
+ 51 13390
+ 1 14035
spec 11556 13390 11558
+ 13390 51
+ 1 14038
+ 339 51
+ 5 14040
= 14041 8
= 13461 13798
spec 15 13390 1423
spec 14043 51 14044
refl 14039
law 14046
subst 14042 14038 14035 14045 14047
spec 13634 51 13635
subst 14034 14039 14036 14048 14049
subst 14034 14036 13864 14037 14050
s 13594
= 1 14033
+ 13594 0
s 14054
+ 13598 0
s 14056
= 14057 193
add0 13594
law 14059
refl 14055
law 14061
subst 14058 14054 13594 14060 14062
addS 13594 0
law 14064
subst 14034 14055 14052 14063 14065
refl 14032
law 14067
subst 14053 14032 14052 14066 14068
= 13396 193
= 13395 1
* 216 1
* 3647 5
= 14073 1
+ 55 13390
+ 719 339
= 14076 13798
refl 14075
law 14078
subst 14077 55 1 10671 14079
spec 3650 1 13773
subst 14074 14075 13594 14080 14081
= 13395 64
refl 14026
law 14084
subst 14083 193 216 12693 14085
subst 14071 14072 13594 14082 14086
refl 14027
law 14088
subst 14070 14026 13594 14087 14089
subst 14031 14052 14032 14069 14090
subst 14031 14032 13864 14051 14091
refl 14028
law 14093
subst 14030 14027 13864 14092 14094
* 1 13396
= 13397 14096
s 193
= 6849 1
+ 216 51
+ 3647 51
= 14101 1
+ 51 3479
+ 51 12647
= 14104 216
refl 14103
law 14106
subst 14105 3479 216 12677 14107
spec 12087 51 12672
subst 14102 14103 13863 14108 14109
s 216
= 1 14101
+ 216 0
s 14113
+ 3647 0
s 14115
= 14116 193
add0 216
law 14118
refl 14114
law 14120
subst 14117 14113 216 14119 14121
addS 216 0
law 14123
subst 14102 14114 14111 14122 14124
refl 14100
law 14126
subst 14112 14100 14111 14125 14127
= 6849 193
refl 14098
law 14130
subst 14129 193 216 12693 14131
subst 14099 14111 14100 14128 14132
subst 14099 14100 13863 14110 14133
* 14098 14027
refl 14135
law 14136
subst 14097 14098 13863 14134 14137
subst 13398 14028 13865 14095 14138
subst 13398 13865 13406 14025 14139
subst 13398 13406 13409 13862 14140
subst 13393 193 5 13394 14141
mp 13386 13387 14142
intro 14143
mp 13383 1423 14144
intro 14145
gen 14146
mp 196 13376 14147
intro 14148
dne 14149
intro 14150
gen 14151
mp 347 13374 14152
intro 14153
spec 198 1 1423
mp 229 4008 1423
mp 2075 14156 4021
intro 14157
mp 192 14155 14158
intro 14159
gen 14160
mp 338 14154 14161
intro 14162
imp 316 89
all 14164
= 8730 17
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 616 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
* 193 5
spec 300 14176 1423
spec 14175 17 14177
imp 624 89
all 14179
imp 14180 89
spec 14179 1 1423
imp 8737 624
* 381 1
+ 14184 5
= 14185 512
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 6338 14190
imp 14191 89
imp 14192 6347
all 14193
= 309 519
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 307 14199
imp 14200 89
= 519 318
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 307 14206
imp 14207 89
imp 14201 14208
all 14209
all 14210
spec 329 112 1423
spec 14211 17 14212
spec 14194 5 14213
spec 14183 1 14214
mp 316 14215 1423
mp 325 14182 14216
intro 14217
mp 14181 1423 14218
intro 14219
gen 14220
mp 14165 14178 14221
intro 14222
dne 14223
gen 14224
gen 14225
gen 14226
mp 336 14163 14227
intro 14228
mp 315 1423 8876
intro 14230
dne 14231
mp 307 1423 14232
mp 313 1423 1423
intro 14234
intro 14235
mp 315 1423 14236
intro 14237
dne 14238
spec 464 1 1423
= 364 1
= 1 8889
subst 14242 309 127 1423 8900
subst 14241 309 318 8901 14243
mp 319 14240 14244
intro 14245
mp 466 1423 14246
intro 14247
gen 14248
mp 312 14239 14249
intro 14250
dne 14251
mp 322 14233 14252
intro 14253
intro 14254
gen 14255
gen 14256
gen 14257
gen 14258
mp 330 14229 14259
intro 14260
= 289 168
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 287 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 299 14271
all 14272
= 7 168
imp 14274 89
all 14275
imp 14276 89
+ 13377 5
= 14278 0
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 14277 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
ind 299
+ 58 0
= 14290 0
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 220 14295
imp 14296 89
spec 14286 0 1423
mp 220 1423 12613
* 193 0
+ 14300 0
= 14301 0
spec 14292 0 1423
* 6 0
+ 14304 0
= 14305 1
mul0 193
law 14307
add0 14300
law 14309
subst 14306 14300 0 14308 14310
mp 14302 14303 14311
intro 14312
mp 14294 14299 14313
intro 14314
mp 14297 14298 14315
intro 14316
mp 14288 14289 14317
+ 571 5
= 14319 283
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 11714 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
mp 293 1423 1423
intro 14330
intro 14331
mp 295 1423 14332
intro 14333
dne 14334
+ 8937 5
= 14336 561
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 11801 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
= 6 283
imp 14347 89
= 6556 561
imp 14349 89
all 14350
imp 14351 89
+ 571 168
= 14353 283
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 14352 14358
imp 14359 89
spec 14344 6 1423
imp 12646 89
= 6561 5
imp 14363 89
all 14364
imp 14365 89
imp 14362 14366
imp 1926 14367
spec 210 6 1423
spec 14368 283 14369
mp 8090 14370 1423
mp 14348 14371 1423
mp 14352 1423 14372
+ 288 6
= 14374 168
spec 14355 1 1423
+ 568 168
= 14377 1
s 289
s 8922
= 14380 193
refl 14379
law 14382
subst 14381 289 17 1423 14383
addS 288 5
law 14385
subst 14378 14379 168 14384 14386
mp 14375 14376 14387
intro 14388
mp 14357 14373 14389
intro 14390
mp 14360 14361 14391
intro 14392
mp 14346 1423 14393
intro 14394
+ 571 0
= 14396 283
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 9660 14401
imp 14402 89
spec 14344 0 1423
spec 220 112 1423
mp 9660 1423 14405
* 283 193
+ 14407 0
= 14408 168
spec 14398 193 1423
+ 9358 0
= 14411 1
+ 288 283
= 9204 1
+ 64 1
+ 64 168
= 14415 14416
= 1 561
= 1 168
refl 6
law 14420
subst 14419 6 283 1423 14421
subst 14418 283 6 14422 2817
+ 58 6
refl 14424
law 14425
subst 14417 6 283 14423 14426
subst 14414 14374 168 14387 14427
mulS 283 1
law 14429
add0 14407
law 14431
subst 14412 14407 14413 14430 14432
subst 14412 14413 168 14428 14433
mp 14409 14410 14434
intro 14435
mp 14400 14406 14436
intro 14437
mp 14403 14404 14438
intro 14439
mp 14346 1423 14440
intro 14441
mp 14348 14395 14442
intro 14443
dne 14444
mp 14346 1423 14445
intro 14446
gen 14447
mp 292 14335 14448
intro 14449
dne 14450
intro 14451
mp 295 1423 9095
intro 14453
dne 14454
mp 287 14452 14455
mp 14329 1423 14456
intro 14457
gen 14458
mp 298 1423 14459
intro 14460
dne 14461
intro 14462
gen 14463
mp 14273 14318 14464
gen 14465
mp 301 14261 14466
intro 14467
= 8 283
imp 14469 89
all 14470
imp 14471 89
imp 14472 268
imp 229 14473
all 14474
imp 14475 272
imp 14476 89
imp 14477 89
imp 229 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 280 14483
all 14484
= 8 0
imp 14486 89
all 14487
imp 14488 89
imp 14489 268
imp 229 14490
all 14491
imp 14492 200
imp 14493 89
imp 14494 89
imp 229 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
ind 280
= 59 168
imp 14502 89
all 14503
imp 14504 89
imp 14489 14505
imp 229 14506
all 14507
imp 102 89
imp 14508 14509
imp 14510 89
imp 14511 89
imp 220 14512
imp 14513 89
spec 14498 193 1423
= 216 0
imp 14516 89
all 14517
imp 14518 89
spec 181 0 1423
spec 3291 1 3292
spec 3290 0 14521
mp 229 14522 1423
mp 14489 14523 1423
mp 14519 14520 14524
intro 14525
dne 14526
intro 14527
intro 14528
gen 14529
mp 14508 1423 14530
mp 102 14531 8712
intro 14532
mp 14511 14299 14533
intro 14534
mp 14514 14515 14535
intro 14536
mp 14500 14501 14537
= 8 561
imp 14539 89
all 14540
imp 14541 89
imp 14542 268
imp 229 14543
all 14544
imp 635 89
imp 14545 14546
imp 14547 89
imp 14548 89
imp 229 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
* 5 168
= 216 14555
imp 14556 89
all 14557
imp 14558 89
* 17 283
= 59 14560
imp 14561 89
all 14562
imp 14563 89
imp 14472 14564
imp 229 14565
all 14566
= 113 14555
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14567 14572
imp 14573 89
imp 14574 89
imp 14559 14575
imp 14576 89
spec 14552 13840 1423
= 216 168
imp 14579 89
all 14580
imp 14581 89
spec 235 6 4137
mp 229 14583 1423
spec 220 5 1423
mp 14582 14584 14585
mp 14559 1423 14586
imp 14419 89
= 70 112
imp 14589 89
all 14590
imp 14591 89
= 70 148
imp 14593 89
all 14594
imp 14595 89
imp 14592 14596
spec 249 1 1423
spec 248 5 14598
spec 14597 168 14599
imp 363 416
imp 229 14601
spec 14602 1 1423
mp 229 14603 1423
spec 251 17 11924
spec 209 168 9453
mp 14472 14606 1423
mp 14588 14607 1423
mp 287 14605 14608
mp 264 14604 14609
mp 268 14600 14610
mp 14564 1423 14611
intro 14612
= 64 14555
spec 14562 5 1423
= 3656 14560
subst 4018 1 168 1423 4020
* 1 283
= 288 14618
spec 66 168 1423
spec 14619 5 14620
subst 14616 168 1 14617 14621
mp 14614 14615 14622
intro 14623
mp 14564 1423 14624
intro 14625
mp 14588 14613 14626
intro 14627
dne 14628
intro 14629
intro 14630
gen 14631
mp 14567 1423 14632
= 8 14555
imp 14634 89
all 14635
imp 14636 89
spec 3769 13840 3782
mp 121 14638 1423
spec 259 1 1423
spec 258 6 14640
mp 14582 14641 14585
mp 14637 14639 14642
mp 14571 14633 14643
intro 14644
mp 14574 14587 14645
intro 14646
mp 14577 14578 14647
intro 14648
intro 14649
mp 121 1423 1423
intro 14651
intro 14652
mp 273 1423 14653
intro 14654
dne 14655
mp 121 14650 14656
intro 14657
mp 271 1423 1423
intro 14659
intro 14660
mp 273 1423 14661
intro 14662
dne 14663
mp 271 14658 14664
intro 14665
mp 274 1423 1423
intro 14667
intro 14668
mp 276 1423 14669
intro 14670
dne 14671
mp 274 14666 14672
intro 14673
mp 276 1423 8047
intro 14675
dne 14676
mp 229 14674 14677
intro 14678
mp 277 14679 1423
mp 14554 1423 14680
intro 14681
gen 14682
mp 279 1423 14683
intro 14684
dne 14685
intro 14686
gen 14687
mp 14485 14538 14688
gen 14689
mp 282 14468 14690
intro 14691
+ 10140 1
= 14693 69
imp 14694 89
all 14695
imp 14696 89
= 25 10140
imp 14698 89
all 14699
imp 14700 89
= 113 10944
imp 14702 89
all 14703
imp 14704 89
+ 10944 1
= 14706 5
imp 14707 89
all 14708
imp 14709 89
imp 14710 121
imp 14705 14711
spec 9612 10137 9613
spec 14712 59 14713
= 5 10137
spec 5487 10137 5488
= 1 10140
refl 10137
law 14718
subst 14717 10137 5 4678 14719
mp 14715 14716 14720
mp 14701 14714 14721
= 14706 148
imp 14723 89
all 14724
imp 14725 89
imp 229 14726
imp 11736 14727
= 147 3700
imp 14729 89
all 14730
imp 14731 89
imp 108 14732
imp 9652 14733
all 14734
spec 2925 5 2926
spec 14735 51 14736
spec 14728 1 14737
mp 8082 14738 8084
mp 229 14739 1423
mp 14697 14722 14740
intro 14741
gen 14742
gen 14743
mp 260 14692 14744
intro 14745
+ 4927 1
= 14747 12647
imp 14748 89
all 14749
imp 14750 89
= 4978 18
imp 14752 89
all 14753
imp 14754 89
imp 14755 3767
all 14756
spec 166 5 1423
spec 14757 1 14758
spec 164 51 14759
= 169 12647
imp 14761 89
all 14762
imp 14763 89
= 14747 168
imp 14765 89
all 14766
imp 14767 89
+ 3658 1
= 14769 283
imp 14770 89
all 14771
imp 14772 89
= 14769 5
imp 14774 89
all 14775
imp 14776 89
imp 1926 14777
imp 14773 14778
+ 3663 1
= 14780 17
imp 14781 89
all 14782
imp 14783 89
= 14780 5
imp 14785 89
all 14786
imp 14787 89
imp 108 14788
imp 14784 14789
all 14790
spec 125 12647 1423
spec 14791 6 14792
spec 14779 3479 14793
= 12647 6
imp 12650 14777
spec 110 12647 1423
spec 14796 6 14797
subst 14419 6 3647 12665 14421
subst 12650 3647 6 14799 12648
mp 14795 14798 14800
mp 14768 14794 14801
= 7 12647
imp 14803 89
all 14804
imp 14805 89
= 665 168
imp 14807 89
all 14808
imp 14809 89
imp 186 1926
imp 14810 14811
spec 5799 193 5800
spec 14812 3479 14813
mp 173 14814 1423
= 193 3479
imp 12675 186
spec 110 193 1423
spec 14817 3479 14818
subst 12678 3479 216 12677 12691
subst 12675 216 3479 14820 12693
mp 14816 14819 14821
mp 14806 14815 14822
mp 14764 14802 14823
mp 14751 14760 14824
intro 14825
gen 14826
gen 14827
mp 253 14746 14828
intro 14829
= 3481 348
imp 14831 89
all 14832
imp 14833 89
* 112 64
= 14835 69
spec 14832 64 1423
* 127 10763
= 14838 1
* 238 5
* 3700 17
= 14841 3656
refl 14840
law 14843
subst 14842 238 17 1423 14844
= 1 14841
spec 4848 5 4854
subst 14846 14840 14835 14847 14844
subst 14839 14840 69 14845 14848
mp 14836 14837 14849
intro 14850
mp 14834 1423 14851
intro 14852
gen 14853
mp 241 1423 14854
intro 14855
dne 14856
intro 14857
gen 14858
gen 14859
gen 14860
mp 250 14830 14861
intro 14862
+ 7423 1
= 14864 69
imp 14865 89
all 14866
imp 14867 89
= 216 7423
imp 14869 89
all 14870
imp 14871 89
= 14864 5
imp 14873 89
all 14874
imp 14875 89
imp 14876 229
imp 14872 14877
spec 3291 7423 3292
spec 14878 59 14879
= 51 7423
imp 5493 229
spec 110 51 1423
spec 14882 7423 14883
= 1 7423
refl 7423
law 14886
subst 14885 7423 51 7504 14887
mp 14881 14884 14888
mp 14872 14880 14889
= 14864 148
imp 14891 89
all 14892
imp 14893 89
imp 229 14894
imp 493 14895
= 9671 3700
imp 14897 89
all 14898
imp 14899 89
imp 108 14900
imp 359 14901
all 14902
spec 9686 5 9687
spec 14903 51 14904
spec 14896 1 14905
mp 225 14906 1423
mp 229 14907 1423
mp 14868 14890 14908
intro 14909
intro 14910
gen 14911
gen 14912
mp 237 14863 14913
intro 14914
spec 3299 1 3300
mp 97 14916 5423
gen 14917
mp 221 14915 14918
intro 14919
spec 5799 1 5800
spec 11691 5 14921
spec 6830 1 6831
mp 108 14923 1423
mp 187 14924 1423
mp 186 14922 14925
mp 204 14926 1423
mp 7553 7554 14927
intro 14928
dne 14929
intro 14930
intro 14931
gen 14932
gen 14933
mp 215 14920 14934
intro 14935
mp 192 14155 1423
spec 1287 1 1423
+ 561 5
= 14939 1
= 1 133
refl 135
law 14942
subst 14941 135 17 1423 14943
subst 3332 17 135 14944 3334
= 14939 128
+ 51 4928
+ 112 193
+ 127 6
= 1 14949
= 14949 1
+ 127 3647
= 14952 1
+ 51 4977
= 14954 216
spec 3660 1 3661
refl 4957
law 14957
subst 14955 113 4928 14956 14958
+ 127 216
+ 51 128
= 14960 14961
spec 10533 51 10534
spec 14962 1 14963
subst 14953 4957 14947 14959 14964
= 14949 128
refl 14948
law 14967
subst 14966 193 216 12693 14968
subst 14951 4956 14947 14965 14969
subst 14950 14948 14947 14970 14968
+ 3622 1
+ 3624 5
= 14973 1
+ 3624 1
= 14975 14961
spec 12088 112 12089
spec 14976 1 14977
subst 14974 4957 14947 14959 14978
= 14939 13
refl 665
law 14981
subst 14980 283 3622 3682 14982
subst 14940 14972 14947 14979 14983
subst 14940 14947 14948 14971 14984
subst 14946 193 5 13394 14985
subst 14940 135 17 14945 14986
mp 2037 14938 14987
intro 14988
mp 1289 1423 14989
intro 14990
gen 14991
mp 196 14937 14992
intro 14993
dne 14994
mp 2040 1423 14995
intro 14996
= 112 113
subst 14998 0 1 4021 4703
subst 6081 25 5 1423 14999
mp 37 1423 15000
intro 15001
dne 15002
mp 2040 1423 15003
intro 15004
mp 192 14997 15005
intro 15006
dne 15007
mp 2040 1423 15008
intro 15009
gen 15010
mp 107 1423 15011
intro 15012
dne 15013
intro 15014
intro 15015
gen 15016
gen 15017
mp 211 14936 15018
intro 15019
imp 186 89
= 8 168
imp 15022 89
all 15023
imp 15024 89
imp 15021 15025
all 15026
imp 206 15027
all 15028
imp 97 89
imp 15030 14489
all 15031
ind 206
mp 97 1423 5423
intro 15034
dne 15035
intro 15036
gen 15037
mp 15032 15033 15038
= 25 283
imp 15040 89
all 15041
imp 15042 89
spec 175 1 1423
spec 174 17 15044
imp 14546 363
spec 15046 1 1423
= 562 6
imp 15048 89
all 15049
imp 15050 89
imp 635 15051
spec 175 17 1423
spec 15052 1 15053
mp 121 15054 1423
subst 2048 193 5 13394 15055
mp 2040 1423 15056
intro 15057
mp 272 15047 15058
mp 264 15045 15059
subst 14542 193 5 13394 15060
mp 15043 1423 15061
intro 15062
gen 15063
mp 196 14937 15064
intro 15065
dne 15066
mp 15025 1423 15067
intro 15068
spec 97 6 1423
subst 14472 0 1 4021 15070
mp 15025 1423 15071
intro 15072
mp 192 15069 15073
intro 15074
dne 15075
intro 15076
gen 15077
intro 15078
gen 15079
mp 15029 15039 15080
mp 207 15020 15081
intro 15082
= 193 0
imp 15084 89
= 6 193
imp 15086 89
all 15087
imp 15088 89
imp 15085 15089
imp 198 15090
all 15091
= 0 0
imp 15093 89
= 0 193
imp 15095 89
all 15096
imp 15097 89
imp 15094 15098
ind 198
mp 15093 1423 2084
intro 15101
dne 15102
intro 15103
mp 15099 15100 15104
= 193 193
spec 15087 1 1423
refl 193
law 15108
mp 15106 15107 15109
intro 15110
intro 15111
intro 15112
gen 15113
mp 15092 15105 15114
mp 199 15083 15115
intro 15116
mp 186 14922 1423
spec 110 1 1423
spec 109 5 15119
subst 4127 5 1 1423 4135
mp 4018 15120 15121
mp 204 15118 15122
mp 7553 7554 15123
intro 15124
intro 15125
gen 15126
gen 15127
mp 190 15117 15128
intro 15129
nz 1
law 15131
+ 5 193
= 15133 12651
+ 1 6
= 15135 7513
= 6 0
imp 15136 15137
+ 1 168
= 15139 13
= 168 5
imp 15140 15141
all 15142
spec 46 193 1423
spec 15143 0 15144
spec 15138 5 15145
+ 17 6
= 15147 1
= 1 4697
refl 12651
law 15150
subst 15149 12651 5 12655 15151
subst 12631 5 12651 15152 1423
+ 17 3647
= 15154 1
+ 17 216
= 15156 12640
spec 10377 51 10378
spec 15157 1 15158
subst 15155 11555 12628 12638 15159
= 15147 25
refl 15133
law 15162
subst 15161 193 216 12693 15163
subst 15148 11554 12628 15160 15164
subst 15148 12628 7 12670 15165
subst 15148 7 12651 15153 15166
mp 15134 15146 15167
mp 15084 15132 15168
mp 89 1423 15169
intro 15170
gen 15171
mp 179 1423 15172
intro 15173
dne 15174
intro 15175
gen 15176
mp 182 15130 15177
intro 15178
spec 14808 1 1423
+ 283 5
= 15181 193
= 1 135
refl 25
law 15184
subst 15183 25 5 1423 15185
subst 4127 5 25 15186 4135
= 15181 1
+ 51 42
s 25
s 135
= 1 15191
= 15191 1
+ 42 51
+ 5 112
+ 15195 51
= 15196 1
+ 1 4900
spec 11556 17 11558
+ 1 4927
+ 5 3658
= 15201 8
refl 15200
law 15203
subst 15202 4927 4900 4931 15204
+ 15195 1
= 15206 10375
spec 22 17 10086
spec 15207 51 15208
subst 15197 15200 15198 15205 15209
subst 15197 15198 15189 15199 15210
s 42
= 1 15196
+ 42 0
s 15214
+ 15195 0
s 15216
= 15217 193
add0 42
law 15219
refl 15215
law 15221
subst 15218 15214 42 15220 15222
addS 42 0
law 15224
subst 15197 15215 15212 15223 15225
refl 15194
law 15227
subst 15213 15194 15212 15226 15228
= 15191 193
spec 4929 1 4930
refl 15190
law 15232
subst 15230 25 42 15231 15233
subst 15193 15212 15194 15229 15234
subst 15193 15194 15189 15211 15235
subst 15192 15190 15189 15236 15233
+ 3622 5
= 15238 1
+ 51 135
= 15240 216
refl 12640
law 15242
subst 15241 25 42 15231 15243
= 14972 4957
spec 12088 17 12089
spec 15245 1 15246
subst 15239 12640 15189 15244 15247
= 15181 13
refl 169
law 15250
subst 15249 168 4900 4945 15251
subst 15188 12639 15189 15248 15252
subst 15188 15189 15190 15237 15253
subst 15182 25 5 15187 15254
mp 170 15180 15255
intro 15256
mp 14810 1423 15257
intro 15258
gen 15259
mp 107 1423 15260
intro 15261
dne 15262
intro 15263
gen 15264
gen 15265
mp 176 15179 15266
intro 15267
spec 130 1 1423
+ 113 5
= 15270 18
= 4978 113
= 4977 112
imp 15272 15273
= 7593 8
= 7592 5
imp 15275 15276
all 15277
spec 40 113 1423
spec 15278 17 15279
spec 15274 5 15280
+ 4977 17
= 15282 1
+ 1 15195
+ 133 5
= 1 15285
= 15285 1
+ 4895 5
= 15288 1
+ 5 4928
spec 32 112 10393
+ 17 4977
= 15292 25
refl 10375
law 15294
subst 15293 113 4928 14956 15295
+ 4895 1
+ 17 128
= 15297 15298
spec 10044 112 10045
spec 15299 1 15300
subst 15289 10375 15290 15296 15301
subst 15289 15290 15284 15291 15302
= 15285 13
spec 3660 5 3661
refl 159
law 15306
subst 15304 135 15195 15305 15307
subst 15287 15206 15284 15303 15308
subst 15286 159 15284 15309 15307
+ 4928 5
+ 5 127
+ 15312 17
= 15313 1
+ 1 135
+ 5 133
= 15316 8
refl 15315
law 15318
subst 15317 135 15195 15305 15319
+ 15312 1
= 15321 4960
spec 22 112 10086
spec 15322 5 15323
subst 15314 15315 15284 15320 15324
= 15282 42
refl 15270
law 15327
subst 15326 113 4928 14956 15328
subst 15283 15311 15284 15325 15329
subst 15283 15284 159 15310 15330
subst 15283 159 18 1423 15331
mp 15271 15281 15332
mp 114 15269 15333
intro 15334
mp 132 1423 15335
intro 15336
gen 15337
mp 162 1423 15338
intro 15339
dne 15340
intro 15341
gen 15342
gen 15343
gen 15344
mp 167 15268 15345
intro 15346
= 3563 146
imp 15348 89
all 15349
imp 15350 89
= 3575 1125
imp 15352 89
all 15353
imp 15354 89
+ 3468 3481
+ 1125 15356
= 15357 146
spec 15353 15356 1423
+ 3473 64
+ 3420 15360
= 15361 1015
= 1 9932
refl 475
law 15364
subst 15363 475 127 1423 15365
subst 8891 127 475 15366 8893
* 9932 5
+ 3473 15368
+ 3420 15369
* 9932 1
= 15370 15371
= 1 4977
refl 113
law 15374
subst 15373 113 17 1423 15375
subst 3332 17 113 15376 3334
= 15370 1
+ 3468 854
+ 2597 15379
+ 64 15380
* 475 113
* 9932 4977
= 1 15383
= 15383 1
+ 5 364
* 15386 4928
+ 17 512
* 15388 15312
= 15389 1
+ 64 3468
+ 2597 854
+ 15391 15392
+ 10763 3473
+ 894 6281
+ 15394 15395
= 15396 1
+ 3468 15392
+ 64 15398
+ 3473 15395
+ 10763 15400
= 15401 10781
+ 3473 2821
+ 894 3474
= 15403 15404
spec 13095 2597 13096
spec 15405 854 15406
refl 15399
law 15408
subst 15402 15398 15380 15407 15409
+ 15394 1
+ 10763 3474
= 15411 15412
spec 10891 3468 10892
spec 15413 15392 15414
subst 15397 15399 15381 15410 15415
* 5 4928
* 364 4928
+ 15417 15418
* 17 15312
* 512 15312
+ 15420 15421
= 15422 1
+ 15391 15418
+ 15394 15421
= 15425 15411
= 15421 1
+ 3217 1125
+ 3181 3420
= 15429 1
+ 2597 1125
+ 894 3420
= 15432 2821
spec 3319 112 3320
refl 15431
law 15435
subst 15433 1125 854 15434 15436
+ 1 3420
= 15429 15438
refl 15428
law 15440
subst 15439 3217 2597 3321 15441
subst 15430 15431 15392 15437 15442
* 512 8
+ 3181 3128
= 15444 15445
* 519 8
+ 3090 3167
= 15447 15448
all 15449
spec 74 364 1423
spec 15450 1 15451
spec 15446 112 15452
subst 15427 15428 15392 15443 15453
refl 15424
law 15455
subst 15426 15418 15392 15454 15456
+ 1 15421
= 15422 15458
= 15420 1
+ 59 3468
+ 69 3473
= 15462 3475
refl 15461
law 15464
subst 15463 59 64 12133 15465
spec 10154 1 10155
spec 72 112 15467
subst 15460 15461 15391 15466 15468
refl 15419
law 15470
subst 15459 15417 15391 15469 15471
subst 15423 15424 15393 15457 15472
* 15388 1
+ 70 3128
= 15474 15475
* 135 1
+ 238 59
= 15477 15478
all 15479
spec 80 5 1423
spec 15480 364 15481
spec 15476 4928 15482
subst 15390 15419 15393 15473 15483
subst 15390 15393 15381 15416 15484
* 15386 113
* 15388 4977
= 15487 15474
refl 15486
law 15489
subst 15488 113 4928 14956 15490
* 1 4977
= 15383 15492
spec 10246 5 10247
refl 15382
law 15495
subst 15493 475 15386 15494 15496
subst 15385 15486 15387 15491 15497
subst 15385 15387 15381 15485 15498
subst 15384 15382 15381 15499 15496
+ 2597 3468
+ 64 15501
+ 854 15502
+ 894 3473
+ 10763 15504
+ 6281 15505
= 15506 1
+ 854 15501
+ 64 15508
+ 6281 15504
+ 10763 15510
= 15511 10781
= 15510 1
+ 854 3468
+ 2597 15514
+ 6281 3473
+ 894 15516
= 15517 2821
+ 6281 1
+ 1 6281
= 15519 15520
spec 15 854 1423
spec 15521 3468 15522
refl 15515
law 15524
subst 15518 15514 15379 15523 15525
+ 6281 2821
+ 894 15519
= 15527 15528
+ 6308 8
+ 6308 1
+ 5 15531
= 15530 15532
all 15533
spec 34 854 1423
spec 15534 2597 15535
spec 15529 3468 15536
subst 15513 15515 15380 15526 15537
refl 15509
law 15539
subst 15512 15508 15380 15538 15540
+ 6281 10781
+ 10763 15519
= 15542 15543
spec 15534 64 15535
spec 15544 15501 15545
subst 15507 15509 15381 15541 15546
* 475 1
+ 3468 15548
+ 854 15549
+ 6281 15369
= 15551 15519
= 15369 1
+ 64 2597
+ 3468 15554
+ 10763 894
+ 3473 15556
= 15557 1
+ 3468 2597
+ 64 15559
+ 3473 894
+ 10763 15561
= 15562 10781
spec 3476 2597 3477
refl 15560
law 15565
subst 15563 15559 15501 15564 15566
+ 3473 10781
= 15568 15412
spec 13095 64 13096
spec 15569 2597 15570
subst 15558 15560 15502 15567 15571
= 15369 3474
= 15368 1
* 15386 1
* 15388 5
= 15576 1
+ 59 3217
+ 69 3181
= 15579 1
+ 64 3217
+ 10763 3181
= 15582 10781
refl 15581
law 15584
subst 15583 3217 2597 3321 15585
= 15579 10606
refl 15578
law 15588
subst 15587 59 64 12133 15589
subst 15580 15581 15554 15586 15590
spec 15476 1 15482
subst 15577 15578 15554 15591 15592
= 15368 64
refl 15548
law 15595
subst 15594 475 15386 15494 15596
subst 15574 15575 15554 15593 15597
refl 15549
law 15599
subst 15573 15548 15554 15598 15600
subst 15553 15555 15502 15572 15601
refl 15550
law 15603
subst 15552 15549 15502 15602 15604
+ 1 15369
= 15370 15606
+ 1125 15549
refl 15608
law 15609
subst 15607 1125 854 15434 15610
subst 15378 15550 15503 15605 15611
subst 15378 15503 15381 15547 15612
subst 15378 15381 15382 15500 15613
subst 15372 113 17 15377 15614
subst 15362 475 127 15367 15615
mp 15358 15359 15616
intro 15617
mp 15355 1423 15618
intro 15619
gen 15620
mp 116 1423 15621
intro 15622
dne 15623
mp 15351 1423 15624
intro 15625
gen 15626
mp 131 1423 15627
intro 15628
dne 15629
intro 15630
intro 15631
gen 15632
gen 15633
gen 15634
gen 15635
mp 158 15347 15636
intro 15637
+ 4892 1
= 15639 133
imp 15640 89
all 15641
imp 15642 89
+ 1128 1
= 15644 4892
imp 15645 89
all 15646
imp 15647 89
+ 4892 8
= 15649 133
spec 15646 8 1423
+ 1128 18
= 15652 4928
+ 9932 1
= 15652 15654
= 15652 1
+ 5 4952
+ 1 15657
+ 475 113
+ 9932 4977
= 1 15660
= 15660 1
+ 15386 4928
+ 15388 15312
= 15664 1
+ 1 4952
+ 5 15666
spec 32 4952 10393
+ 364 4928
+ 5 15669
+ 512 15312
+ 17 15671
= 15672 25
= 15671 1
+ 1 4892
+ 5 1128
= 15676 8
spec 10246 112 10247
refl 15675
law 15679
subst 15677 4892 4952 15678 15680
+ 519 8
+ 5 1500
= 15682 15683
all 15684
spec 34 364 1423
spec 15685 1 15686
spec 4919 112 15687
subst 15674 15675 15666 15681 15688
refl 15670
law 15690
subst 15673 15669 15666 15689 15691
+ 15388 1
+ 17 1239
= 15693 15694
spec 10044 364 10045
spec 15695 4928 15696
subst 15665 15670 15667 15692 15697
subst 15665 15667 15658 15668 15698
+ 15386 113
+ 15388 4977
= 15701 15693
refl 15700
law 15703
subst 15702 113 4928 14956 15704
+ 1 4977
= 15660 15706
refl 15659
law 15708
subst 15707 475 15386 15494 15709
subst 15662 15700 15663 15705 15710
subst 15662 15663 15658 15699 15711
subst 15661 15659 15658 15712 15709
+ 4952 13
+ 127 512
+ 15715 10095
= 15716 1
+ 1 15386
+ 112 15718
+ 5 15388
+ 127 15720
= 15721 1
+ 112 15386
+ 1 15723
+ 127 15388
+ 5 15725
= 15726 8
+ 127 25
= 15728 15298
spec 10533 5 10534
spec 15729 364 15730
refl 15724
law 15732
subst 15727 15723 15657 15731 15733
spec 4961 15386 10541
subst 15722 15724 15658 15734 15735
+ 364 13
+ 112 15737
+ 512 10095
+ 127 15739
= 15740 128
= 15739 1
+ 1 475
+ 5 9932
= 15744 8
refl 15743
law 15746
subst 15745 475 15386 15494 15747
spec 4919 5 15687
subst 15742 15743 15718 15748 15749
refl 15738
law 15751
subst 15741 15737 15718 15750 15752
+ 15715 1
+ 127 1239
= 15754 15755
+ 475 1
= 15757 10530
all 15758
spec 23 112 1423
spec 15759 364 15760
spec 15756 13 15761
subst 15717 15738 15719 15753 15762
subst 15717 15719 15658 15736 15763
+ 4952 8
+ 15715 18
= 15766 15754
refl 15765
law 15768
subst 15767 8 13 10335 15769
+ 1 18
= 15652 15771
refl 15649
law 15773
subst 15772 4892 4952 15678 15774
subst 15656 15765 15714 15770 15775
subst 15656 15714 15658 15764 15776
subst 15656 15658 15659 15713 15777
subst 15655 113 17 15377 15778
subst 15653 475 127 15367 15779
mp 15650 15651 15780
intro 15781
mp 15648 1423 15782
intro 15783
gen 15784
mp 116 1423 15785
intro 15786
dne 15787
mp 15643 1423 15788
intro 15789
gen 15790
mp 131 1423 15791
intro 15792
dne 15793
intro 15794
intro 15795
gen 15796
gen 15797
gen 15798
gen 15799
mp 145 15638 15800
intro 15801
= 4959 17
spec 2913 8 1423
+ 364 18
= 15805 1
= 15805 13
= 1 7592
subst 15808 4977 112 1423 7705
refl 112
law 15810
subst 11879 112 4977 15809 15811
+ 1 15312
+ 7592 5
= 1 15814
= 15814 1
+ 7883 5
= 15817 1
+ 5 3659
spec 32 127 10393
+ 17 475
= 15821 25
spec 4908 1 4909
refl 4960
law 15824
subst 15822 128 3659 15823 15825
+ 7883 1
+ 17 1505
= 15827 15828
spec 10044 127 10045
spec 15829 1 15830
subst 15818 4960 15819 15826 15831
subst 15818 15819 15813 15820 15832
= 15814 13
spec 4908 5 4909
refl 4978
law 15836
subst 15834 4977 15312 15835 15837
subst 15816 15321 15813 15833 15838
subst 15815 4978 15813 15839 15837
+ 127 13
+ 364 10095
= 15842 1
+ 5 7592
= 15844 8
refl 15706
law 15846
subst 15845 4977 15312 15835 15847
spec 4920 1 4921
spec 10532 5 15849
subst 15843 15706 15813 15848 15850
= 15805 1505
refl 4959
law 15853
subst 15852 8 13 10335 15854
subst 15806 15841 15813 15851 15855
subst 15806 15813 4978 15840 15856
subst 15807 4977 112 15812 15857
subst 15806 113 17 15377 15858
mp 15803 15804 15859
intro 15860
mp 2915 1423 15861
intro 15862
gen 15863
mp 116 1423 15864
intro 15865
dne 15866
mp 3767 1423 15867
intro 15868
gen 15869
mp 116 1423 15870
intro 15871
dne 15872
intro 15873
intro 15874
gen 15875
gen 15876
gen 15877
mp 126 15802 15878
intro 15879
= 12651 1
spec 106 0 1423
= 4697 1
subst 15883 5 1 1423 12655
mp 15881 15882 15884
intro 15885
intro 15886
gen 15887
gen 15888
mp 111 15880 15889
intro 15890
= 3479 193
spec 100 51 1423
= 1 6
subst 15894 193 216 12693 15109
subst 12679 216 193 15895 12677
mp 15892 15893 15896
intro 15897
gen 15898
mp 103 15891 15899
intro 15900
spec 95 1 1423
spec 3 1 1423
mp 3 15902 15903
intro 15904
gen 15905
mp 98 15901 15906
intro 15907
= 7513 1
spec 90 0 1423
mp 15909 15910 12683
intro 15911
gen 15912
mp 93 15908 15913
intro 15914
* 69 193
* 5 193
* 17 15917
= 15916 15918
imp 84 15919
all 15920
* 59 0
* 1 0
* 5 15923
= 15922 15924
ind 84
* 69 0
= 15927 1
* 5 0
= 5439 70
= 1 15929
mul0 1
law 15932
refl 15923
law 15934
subst 15931 15923 0 15933 15935
refl 15929
law 15937
subst 15930 0 15923 15936 15938
= 1 5439
mul0 5
law 15941
subst 15940 15929 0 15942 15938
subst 2075 15929 15924 15939 15943
mul0 59
law 15945
subst 15928 0 15924 15944 15946
mp 15925 15926 15947
* 348 6
= 15949 1
+ 82 69
* 348 5
+ 15952 348
= 15953 1
+ 83 69
+ 13316 348
= 15956 1
+ 59 5
* 17 15958
+ 69 17
* 112 15960
= 15961 238
* 17 6
= 1 15963
mulS 5 1
law 15965
refl 15917
law 15967
subst 15964 15917 15958 15966 15968
refl 15959
law 15970
subst 15962 15958 15917 15969 15971
= 1 15961
+ 69 1
* 112 15974
+ 13316 238
= 15975 15976
spec 10957 59 10958
spec 15977 5 15978
subst 15973 15959 15955 15979 15971
subst 15957 15959 15918 15972 15980
= 15953 12433
refl 15951
law 15983
subst 15982 82 83 1423 15984
subst 15954 15955 15918 15981 15985
mulS 69 1
law 15987
subst 15950 15951 15918 15986 15988
intro 15989
gen 15990
mp 15921 15948 15991
gen 15992
gen 15993
mp 87 15915 15994
intro 15995
+ 112 17
* 15997 5
= 15998 1
* 1 18
* 5 15997
= 16001 1
+ 3656 64
+ 3468 10763
= 16004 1
+ 70 64
+ 148 10763
= 16007 5394
spec 66 1 1423
spec 65 5 16009
refl 16006
law 16011
subst 16008 64 59 16010 16012
+ 1 10763
= 16004 16014
spec 65 17 16009
refl 16003
law 16017
subst 16015 3656 70 16016 16018
subst 16005 16006 77 16013 16019
* 5 113
+ 3468 59
= 16021 16022
spec 73 17 10190
spec 16023 5 16024
subst 16002 16003 77 16020 16025
* 15997 1
* 1 15997
= 16027 16028
spec 66 18 1423
spec 16029 1 16030
subst 15999 16000 77 16026 16031
gen 16032
gen 16033
gen 16034
mp 81 15996 16035
intro 16036
* 17 15133
* 17 193
+ 69 16039
= 16038 16040
imp 72 16041
all 16042
* 5 7513
+ 59 15929
= 16044 16045
ind 72
* 17 12651
= 16048 1
= 69 1
+ 59 0
+ 69 0
= 16052 15974
refl 16051
law 16054
subst 16053 0 15929 15943 16055
= 1 16052
add0 59
law 16058
subst 16057 16051 59 16059 16055
subst 16050 16051 16045 16056 16060
= 16048 70
refl 16044
law 16063
subst 16062 7513 1 12683 16064
subst 16049 59 16045 16061 16065
mp 16046 16047 16066
* 112 15147
= 16068 1
* 17 9
s 18
* 112 16071
= 16072 1
+ 68 17
* 112 18
+ 16075 112
= 16076 1
+ 71 17
+ 348 148
+ 16079 112
= 16080 1
+ 70 17
+ 69 16082
+ 148 112
+ 348 16084
+ 348 1
= 16085 16086
* 112 6
= 1 16088
mulS 17 1
law 16090
refl 16039
law 16092
subst 16089 16039 16082 16091 16093
refl 16083
law 16095
subst 16087 16082 16039 16094 16096
+ 16079 1
+ 348 5394
= 16098 16099
+ 4585 5
+ 16101 1
+ 4585 8
= 16102 16103
all 16104
spec 23 69 1423
spec 16105 70 16106
spec 16100 17 16107
subst 16081 16083 16040 16097 16108
= 16076 4928
refl 16074
law 16111
subst 16110 68 71 1423 16112
subst 16077 16078 16040 16109 16113
mulS 17 8
law 16115
subst 16073 16074 16040 16114 16116
= 16068 238
addS 5 1
law 16119
refl 16038
law 16121
subst 16118 15133 9 16120 16122
subst 16069 16070 16040 16117 16123
intro 16124
gen 16125
mp 16043 16067 16126
gen 16127
gen 16128
mp 75 16037 16129
intro 16130
= 15917 14176
imp 65 16132
all 16133
= 15923 48
ind 65
= 15929 1
* 0 5
= 1 16138
spec 49 1 1423
refl 48
law 16141
subst 16139 48 0 16140 16142
subst 16137 0 48 16143 15933
mp 16135 16136 16144
= 15963 1
= 15960 1
+ 64 5
* 6 17
= 1 16149
spec 62 1 1423
spec 61 5 16151
refl 14176
law 16153
subst 16150 14176 16148 16152 16154
= 15960 42
refl 15958
law 16157
subst 16156 59 64 1423 16158
subst 16147 16148 14176 16155 16159
subst 16146 15958 14176 16160 15966
intro 16161
gen 16162
mp 16134 16145 16163
gen 16164
mp 67 16131 16165
intro 16166
* 6 193
+ 15917 193
= 16168 16169
imp 61 16170
all 16171
+ 15923 0
= 14300 16173
ind 61
= 14304 1
+ 15929 0
= 1 16177
add0 15923
law 16179
refl 16173
law 16181
subst 16178 16173 15923 16180 16182
subst 2075 15923 16173 16183 15936
subst 16176 0 16173 16184 14308
mp 16174 16175 16185
* 168 6
= 16187 1
+ 12901 168
= 16189 1
+ 60 6
+ 69 5
+ 16192 168
= 16193 1
+ 60 5
s 16195
+ 16192 17
s 16197
= 16198 1
+ 15958 1
s 16200
+ 15960 5
s 16202
= 16203 1
+ 15958 193
+ 15960 6
= 16206 15135
refl 16205
law 16208
subst 16207 15958 15917 15969 16209
= 1 16206
addS 15958 1
law 16212
subst 16211 16205 16201 16213 16209
subst 16204 16205 16169 16210 16214
= 16198 193
+ 16192 1
+ 15974 5
= 16217 16218
+ 445 1
+ 16086 5
= 16220 16221
all 16222
spec 29 59 1423
spec 16223 1 16224
spec 16219 5 16225
refl 16196
law 16227
subst 16216 16195 16200 16226 16228
subst 16199 16201 16169 16215 16229
addS 60 5
law 16231
subst 16194 16196 16169 16230 16232
= 16189 15139
subst 16234 58 60 1423 14426
subst 16190 16191 16169 16233 16235
mulS 6 1
law 16237
subst 16188 14424 16169 16236 16238
intro 16239
gen 16240
mp 16172 16186 16241
gen 16242
mp 63 16167 16243
intro 16244
* 51 193
= 16246 193
imp 56 16247
all 16248
* 51 0
= 16250 0
ind 56
mul0 51
law 16253
mp 16251 16252 16254
* 51 6
= 16256 1
+ 55 51
+ 719 51
= 16259 1
+ 55 0
s 16261
+ 719 0
s 16263
= 16264 1
s 55
= 720 193
refl 16266
law 16268
subst 16267 55 1 1423 16269
= 16264 193
add0 55
law 16272
refl 16262
law 16274
subst 16271 16261 55 16273 16275
subst 16265 16266 193 16270 16276
addS 55 0
law 16278
subst 16260 16262 193 16277 16279
mulS 51 1
law 16281
subst 16257 16258 193 16280 16282
intro 16283
gen 16284
mp 16249 16255 16285
mp 57 16245 16286
intro 16287
= 10137 1
+ 15923 1
+ 15929 5
= 16291 1
= 16291 13
refl 16290
law 16294
subst 16293 15923 0 15933 16295
subst 16292 2 1 15903 16296
mulS 1 0
law 16298
subst 16289 16290 1 16297 16299
gen 16300
mp 54 16288 16301
intro 16302
* 0 193
= 16304 0
imp 49 16305
all 16306
* 0 0
= 16308 0
ind 49
mul0 0
law 16311
mp 16309 16310 16312
* 0 6
= 16314 1
+ 48 0
+ 16138 0
= 16317 1
add0 48
law 16319
subst 16318 48 0 1423 16320
mulS 0 1
law 16322
subst 16315 16316 0 16321 16323
intro 16324
gen 16325
mp 16307 16313 16326
mp 50 16303 16327
intro 16328
= 113 25
imp 16330 5315
= 128 8
= 127 5
imp 16332 16333
all 16334
spec 40 17 1423
spec 16335 5 16336
spec 16331 1 16337
= 135 1
= 15195 1
spec 14 5 12676
subst 16340 13 8 16341 1423
subst 16339 42 8 16342 15231
mp 36 16338 16343
intro 16344
gen 16345
gen 16346
gen 16347
mp 47 16329 16348
intro 16349
+ 17 193
= 16351 15133
imp 16352 37
imp 38 16353
all 16354
= 12651 7513
imp 16356 104
ind 38
subst 15883 7513 1 12683 1423
subst 5267 12651 1 16359 15152
intro 16360
mp 16357 16358 16361
= 15190 9
inj 25 8
law 16364
+ 112 6
= 16366 1
subst 16367 15133 9 16120 1423
= 1 16366
addS 17 1
law 16370
refl 16351
law 16372
subst 16369 16351 15190 16371 16373
subst 15193 16351 9 16368 16374
mp 16363 16365 16375
mp 36 1423 16376
intro 16377
intro 16378
gen 16379
mp 16355 16362 16380
gen 16381
gen 16382
mp 41 16350 16383
intro 16384
+ 112 18
= 16386 1
+ 15997 5
= 16388 1
+ 10095 1
+ 17 112
+ 16391 1
= 16392 10808
spec 10044 17 10045
spec 16393 1 16394
= 16388 13
spec 4929 5 4930
refl 19
law 16398
subst 16396 18 10095 16397 16399
subst 16389 16390 31 16395 16400
= 1 16388
+ 15997 1
= 16403 10807
spec 4980 5 4981
spec 16404 1 16405
subst 16402 19 20 16406 16399
subst 16387 19 31 16401 16407
gen 16408
gen 16409
gen 16410
mp 35 16385 16411
intro 16412
+ 17 13
+ 135 17
= 1 16415
spec 4980 1 4981
spec 10043 5 16417
refl 26
law 16419
subst 16416 26 16414 16418 16420
= 16386 113
refl 20
law 16423
subst 16422 8 13 10335 16424
subst 16387 16414 26 16421 16425
subst 16389 20 26 16426 16406
gen 16427
gen 16428
gen 16429
mp 30 16413 16430
intro 16431
+ 18 193
+ 17 15133
= 16433 16434
imp 21 16435
all 16436
+ 8 0
+ 5 7513
= 16438 16439
ind 21
+ 18 0
= 16442 1
= 18 25
= 1 12651
refl 7513
law 16446
subst 16445 7513 1 12683 16447
refl 8
law 16449
subst 16444 1 7513 16448 16450
add0 8
law 16452
subst 16443 8 16439 16451 16453
mp 16440 16441 16454
+ 15997 6
= 16456 1
s 19
s 16388
= 16459 1
s 20
s 16386
= 16462 1
+ 17 9
+ 112 16071
= 16465 113
= 1 15147
subst 16467 15133 9 16120 15163
refl 16464
law 16469
subst 16466 9 15133 16468 16470
= 1 16465
addS 17 8
law 16473
subst 16472 16464 16461 16474 16470
subst 16463 16464 16434 16471 16475
= 16459 193
refl 16458
law 16478
subst 16477 19 20 1423 16479
subst 16460 16461 16434 16476 16480
addS 18 1
law 16482
subst 16457 16458 16434 16481 16483
intro 16484
gen 16485
mp 16437 16455 16486
gen 16487
gen 16488
mp 24 16432 16489
intro 16490
= 15133 12623
imp 14 16492
all 16493
= 7513 2
ind 14
+ 0 5
= 1 16497
refl 2
law 16499
subst 16498 2 1 15903 16500
subst 15881 1 2 16501 12683
mp 16495 16496 16502
= 16071 1
s 13
= 1 12626
spec 11 1 1423
spec 10 5 16507
subst 16506 12623 16505 16508 12695
= 16071 193
refl 9
law 16511
subst 16510 8 13 1423 16512
subst 16504 16505 12623 16509 16513
subst 15148 9 12623 16514 16120
intro 16515
gen 16516
mp 16494 16503 16517
gen 16518
mp 16 16491 16519
intro 16520
+ 6 193
s 15133
= 16522 16523
imp 10 16524
all 16525
+ 193 0
= 16527 12680
ind 10
+ 6 0
= 16530 1
subst 15086 1 7513 16448 15109
add0 193
law 16533
subst 16531 193 12680 16532 16534
mp 16528 16529 16535
+ 168 6
= 16537 1
s 7
s 12629
= 16540 1
s 9
s 16071
= 16543 193
refl 16542
law 16545
subst 16544 9 15133 16468 16546
= 16540 193
refl 16539
law 16549
subst 16548 7 9 1423 16550
subst 16541 16542 16523 16547 16551
addS 6 1
law 16553
subst 16538 16539 16523 16552 16554
intro 16555
gen 16556
mp 16526 16536 16557
gen 16558
mp 12 16521 16559
intro 16560
+ 0 193
= 16562 193
imp 3 16563
all 16564
+ 0 0
= 16566 0
ind 3
add0 0
law 16569
mp 16567 16568 16570
+ 0 6
= 16572 1
s 2
s 16497
= 16575 193
refl 16574
law 16577
subst 16576 2 1 1423 16578
addS 0 1
law 16580
subst 16573 16574 193 16579 16581
intro 16582
gen 16583
mp 16565 16571 16584
mp 4 16561 16585"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, ((n2 + n6) = n3)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n4 + n6) = n5)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))))))) :=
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
