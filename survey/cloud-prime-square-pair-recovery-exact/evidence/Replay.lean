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
= 2 0
= 11 0
imp 27 28
+ 1 3
= 30 2
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
= 36 2
imp 37 7
all 38
imp 39 7
v n2
* 2 41
+ 42 3
= 43 5
imp 44 7
imp 40 45
imp 46 7
imp 47 7
all 48
imp 49 7
imp 34 50
imp 51 7
imp 29 52
imp 53 7
+ 41 3
= 55 13
imp 56 7
all 57
imp 58 7
+ 11 3
= 60 13
imp 61 7
all 62
imp 63 7
* 5 5
* 41 41
+ 65 66
v n6
* 68 11
+ 67 69
* 68 3
+ 13 71
= 70 72
imp 73 7
all 74
imp 75 7
imp 76 7
all 77
imp 78 7
imp 79 7
imp 64 80
imp 81 7
imp 82 7
imp 59 83
imp 84 7
imp 85 7
all 86
imp 87 7
imp 88 7
all 89
imp 90 7
imp 54 91
imp 26 92
all 93
all 94
all 95"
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
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 5 0
imp 295 296
= 246 127
imp 298 89
all 299
imp 300 89
= 7 142
imp 302 89
all 303
imp 304 89
* 127 17
+ 306 1
= 307 142
imp 308 89
imp 305 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 301 314
imp 315 89
imp 297 316
imp 317 89
imp 285 318
all 319
all 320
all 321
all 322
imp 296 206
= 246 17
imp 325 89
all 326
imp 327 89
imp 328 288
imp 329 89
imp 324 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
all 336
= 1 127
imp 295 338
* 127 1
+ 340 5
= 341 142
imp 342 89
all 343
imp 344 89
imp 345 89
imp 280 346
imp 347 89
imp 301 348
imp 349 89
imp 339 350
imp 351 89
imp 285 352
all 353
all 354
all 355
all 356
= 1 17
imp 296 358
= 7 17
imp 360 89
all 361
imp 362 89
+ 70 5
= 364 127
imp 365 89
all 366
imp 367 89
imp 368 89
imp 363 369
imp 370 89
imp 328 371
imp 372 89
imp 359 373
imp 374 89
imp 375 89
all 376
imp 377 89
all 378
all 379
imp 188 123
all 381
all 382
s 51
= 384 0
= 1 5
imp 385 386
= 246 384
imp 388 89
all 389
imp 390 89
= 7 384
imp 392 89
all 393
imp 394 89
* 384 1
+ 396 5
= 397 17
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
imp 391 404
imp 405 89
imp 387 406
imp 407 89
= 1 51
imp 207 409
imp 408 410
all 411
all 412
+ 1 1
= 5 414
imp 415 89
all 416
imp 417 89
= 396 5
imp 419 89
all 420
imp 421 89
imp 418 422
imp 422 418
imp 424 89
imp 423 425
imp 426 89
all 427
imp 231 89
all 429
imp 430 89
imp 431 206
all 432
= 340 17
imp 434 89
all 435
imp 436 89
= 340 18
imp 438 89
all 439
imp 440 89
= 340 5
imp 442 89
all 443
imp 444 89
imp 441 445
imp 437 446
all 447
all 448
all 449
imp 441 437
imp 445 451
all 452
all 453
all 454
+ 17 163
+ 0 340
= 456 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
= 70 5
imp 465 89
all 466
imp 467 89
imp 464 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
imp 215 363
all 496
all 497
s 142
+ 499 1
v n5
s 501
= 500 502
imp 503 89
all 504
imp 505 89
* 499 5
+ 507 127
= 508 501
* 499 1
+ 510 17
= 511 501
imp 512 219
imp 509 513
imp 506 514
all 515
all 516
all 517
all 518
all 519
all 520
+ 258 1
= 522 501
imp 523 89
all 524
imp 525 89
* 142 127
+ 527 17
= 528 501
imp 529 89
imp 526 530
imp 531 89
= 7 501
imp 533 89
all 534
imp 535 89
+ 472 1
= 537 501
imp 538 89
imp 536 539
imp 540 89
= 127 5
= 17 1
imp 543 89
imp 542 544
imp 545 89
imp 541 546
imp 532 547
all 548
all 549
all 550
all 551
all 552
all 553
imp 352 285
imp 318 555
imp 301 556
all 557
all 558
all 559
all 560
imp 352 282
imp 318 562
all 563
all 564
all 565
all 566
+ 142 340
= 456 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 375 575
all 576
all 577
all 578
= 25 69
imp 580 89
all 581
imp 582 89
imp 250 583
all 584
all 585
imp 207 123
imp 468 587
all 588
all 589
+ 17 142
* 501 5
+ 591 592
+ 17 127
* 501 1
+ 594 595
= 593 596
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
+ 142 592
+ 127 595
= 604 605
imp 606 89
all 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 603 612
all 613
all 614
all 615
all 616
imp 612 603
all 618
all 619
all 620
all 621
imp 468 464
all 623
all 624
+ 127 17
+ 626 474
= 473 627
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 445
imp 445 634
imp 636 89
imp 635 637
imp 638 89
all 639
all 640
all 641
+ 594 1
= 643 5
imp 644 89
all 645
imp 646 89
imp 201 647
imp 482 648
all 649
all 650
all 651
+ 5 127
= 184 653
imp 654 89
all 655
imp 656 89
imp 657 123
imp 482 658
all 659
all 660
all 661
= 184 127
imp 663 89
all 664
imp 665 89
imp 280 119
imp 666 667
imp 482 668
all 669
all 670
all 671
+ 127 592
+ 17 595
= 673 674
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
= 604 674
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 681 688
imp 612 689
all 690
all 691
all 692
all 693
+ 17 340
= 456 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
all 702
all 703
* 0 5
+ 127 705
+ 17 48
= 706 707
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 119
imp 119 714
imp 716 89
imp 715 717
imp 718 89
all 719
all 720
= 142 0
= 5 127
imp 722 723
= 246 501
imp 725 89
all 726
imp 727 89
= 184 501
imp 729 89
all 730
imp 731 89
+ 595 17
= 733 142
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
imp 728 740
imp 741 89
imp 724 742
imp 743 89
imp 722 358
+ 595 5
= 746 127
imp 747 89
all 748
imp 749 89
imp 750 89
imp 536 751
imp 752 89
imp 728 753
imp 754 89
imp 745 755
imp 756 89
v n6
* 758 5
+ 501 759
* 758 1
+ 142 761
= 760 762
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 119
imp 119 769
imp 771 89
imp 770 772
imp 773 89
imp 757 774
imp 744 775
all 776
all 777
all 778
all 779
all 780
imp 295 723
+ 340 17
= 783 142
imp 784 89
all 785
imp 786 89
imp 787 89
imp 666 788
imp 789 89
imp 301 790
imp 791 89
imp 782 792
imp 793 89
imp 352 119
imp 794 795
all 796
all 797
all 798
all 799
= 364 0
imp 801 89
all 802
imp 803 89
imp 804 89
imp 363 805
imp 806 89
imp 328 807
imp 808 89
imp 324 809
imp 810 89
imp 811 206
all 812
all 813
= 70 127
imp 815 89
all 816
imp 817 89
imp 206 818
imp 818 206
imp 820 89
imp 819 821
imp 822 89
imp 375 823
all 824
all 825
all 826
+ 142 69
+ 127 70
= 828 829
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 296 338
= 364 142
imp 838 89
all 839
imp 840 89
imp 841 89
imp 363 842
imp 843 89
imp 328 844
imp 845 89
imp 837 846
imp 847 89
imp 848 358
all 849
imp 201 850
imp 836 851
all 852
all 853
all 854
imp 408 206
all 856
imp 418 857
imp 857 418
imp 859 89
imp 858 860
imp 861 89
all 862
imp 418 89
imp 408 409
all 865
imp 864 866
imp 866 864
imp 868 89
imp 867 869
imp 870 89
all 871
* 384 5
+ 873 51
= 396 874
imp 875 89
all 876
all 877
imp 877 89
imp 879 89
all 880
= 874 414
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
+ 396 51
= 5 888
imp 889 89
all 890
imp 891 89
imp 864 892
imp 892 864
imp 894 89
imp 893 895
imp 896 89
all 897
* 0 0
+ 899 1
= 900 0
imp 901 89
all 902
imp 903 89
* 51 51
= 246 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 201 89
imp 913 219
all 914
all 915
* 5 5
s 917
+ 918 1
* 6 6
= 919 920
imp 921 89
all 922
imp 923 89
all 924
+ 917 1
= 926 917
imp 927 89
all 928
imp 929 89
imp 924 89
imp 930 931
imp 932 89
all 933
= 926 17
imp 935 89
all 936
imp 937 89
= 184 920
imp 939 89
all 940
imp 941 89
imp 942 89
imp 938 943
imp 944 89
= 926 258
imp 946 89
all 947
imp 948 89
s 258
+ 950 1
= 951 920
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 945 961
all 962
all 963
imp 945 89
all 965
imp 966 89
all 967
= 5 51
imp 969 89
+ 384 1
= 971 5
imp 972 89
all 973
imp 974 89
= 59 17
imp 976 89
all 977
imp 978 89
imp 409 89
imp 980 386
imp 979 981
all 982
imp 983 89
imp 975 984
imp 985 89
imp 986 89
imp 202 987
imp 970 988
imp 468 989
all 990
all 991
= 971 17
imp 993 89
all 994
imp 995 89
imp 201 987
imp 996 997
imp 468 998
all 999
all 1000
= 500 127
imp 1002 89
all 1003
imp 1004 89
s 161
+ 1006 1
= 1007 163
imp 1008 89
all 1009
imp 1010 89
imp 123 1011
imp 328 1012
imp 1005 1013
all 1014
all 1015
all 1016
all 1017
= 7 917
imp 1019 89
all 1020
imp 1021 89
imp 975 1022
all 1023
imp 945 363
imp 996 1025
all 1026
all 1027
all 1025
imp 975 1029
all 1030
imp 386 89
imp 1032 89
imp 980 1033
imp 1034 89
imp 1035 89
imp 979 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 987 1041
imp 975 1042
all 1043
= 48 5
imp 1045 89
all 1046
imp 1047 89
imp 1048 206
all 1049
imp 296 89
imp 207 1051
imp 468 1052
all 1053
all 1054
imp 363 89
imp 975 1056
imp 1057 89
imp 1058 89
imp 979 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 987 1064
imp 975 1065
all 1066
* 17 17
+ 1068 1
= 1069 127
imp 1070 89
all 1071
imp 1072 89
= 926 127
imp 1074 89
all 1075
imp 1076 89
= 522 920
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1077 1082
imp 1083 89
imp 1084 123
imp 1073 1085
all 1086
all 1087
all 1088
all 1085
imp 979 89
imp 1090 1091
imp 975 1092
all 1093
imp 1094 89
imp 975 1095
imp 1096 89
imp 986 1097
imp 1097 986
imp 1099 89
imp 1098 1100
imp 1101 89
all 1102
= 59 127
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 219 1108
imp 975 1109
all 1110
imp 980 358
imp 1107 1112
all 1113
imp 1114 89
imp 996 1115
imp 1116 89
imp 1111 1117
imp 942 1118
imp 996 1119
all 1120
all 1121
= 971 384
imp 1123 89
all 1124
imp 1125 89
= 59 384
imp 1127 89
all 1128
imp 1129 89
= 1 384
imp 980 1131
imp 1130 1132
all 1133
imp 1134 89
imp 1126 1135
imp 1136 89
imp 1131 89
imp 1138 892
imp 986 1139
all 1140
imp 295 206
+ 163 1
= 1143 142
imp 1144 89
imp 305 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 301 1150
imp 1151 89
imp 1142 1152
imp 1153 89
imp 1154 119
imp 318 1155
all 1156
all 1157
all 1158
all 1159
= 246 69
imp 1161 89
all 1162
imp 1163 89
imp 250 1164
imp 328 1165
all 1166
all 1167
= 340 69
imp 1169 89
all 1170
imp 1171 89
imp 437 1172
all 1173
all 1174
all 1175
= 8 127
imp 1177 89
all 1178
imp 1179 89
imp 1180 979
imp 250 1181
all 1182
imp 136 89
imp 1183 1184
imp 1185 89
imp 1186 89
imp 250 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
all 1192
all 1193
* 183 127
s 1195
= 7 1196
imp 1197 89
all 1198
imp 1199 89
* 1196 1
+ 1201 5
= 1202 142
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
* 1 1196
+ 1210 5
= 142 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1200 1216
imp 1217 89
imp 1209 1218
all 1219
all 1220
all 1221
all 1222
imp 1218 89
all 1224
imp 1225 89
all 1226
all 1227
all 1228
* 5 917
s 1230
= 58 1231
imp 1232 89
all 1233
imp 1234 89
imp 250 1235
all 1236
* 306 59
* 163 70
= 1238 1239
all 1240
all 1241
all 1242
all 1243
= 246 142
imp 1245 89
all 1246
imp 1247 89
= 8 142
imp 1249 89
all 1250
imp 1251 89
= 59 501
imp 1253 89
all 1254
imp 1255 89
imp 1252 1256
imp 250 1257
all 1258
= 25 127
imp 1260 89
all 1261
imp 1262 89
* 183 501
s 1264
* 1265 5
* 258 501
s 1267
* 1268 1
s 1269
= 1266 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 363 1277
imp 1263 1278
imp 1259 1279
imp 1248 1280
all 1281
all 1282
all 1283
all 1284
s 70
* 5 1286
+ 1287 1
* 17 1288
s 1289
s 69
* 1291 1286
= 1290 1292
all 1293
all 1294
all 1295
imp 219 1107
imp 250 1297
all 1298
* 6 142
s 1300
* 1301 1
* 258 142
s 1303
* 1304 17
s 1305
= 1302 1306
imp 1307 89
all 1308
imp 1309 89
imp 280 1310
all 1311
imp 1312 89
all 1313
imp 1314 89
imp 1299 1315
imp 328 1316
all 1317
all 1318
s 263
+ 306 5
* 1320 1321
+ 17 1322
* 1 1321
+ 1324 17
* 1325 258
+ 1326 5
= 1323 1327
all 1328
all 1329
all 1330
all 1331
= 184 1304
imp 1333 89
all 1334
imp 1335 89
* 1 1304
+ 1337 17
= 501 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1336 1343
imp 1344 89
* 1304 1
= 1346 5
imp 1347 89
all 1348
imp 1349 89
+ 501 5
= 1351 1338
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1336 1356
imp 1357 89
imp 1350 1358
imp 1345 1359
all 1360
all 1361
all 1362
all 1363
all 1364
= 59 142
imp 1366 89
all 1367
imp 1368 89
imp 1180 1369
imp 250 1370
all 1371
= 5 1338
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1336 1377
imp 1378 89
* 183 758
s 1380
= 7 1381
imp 1382 89
all 1383
imp 1384 89
v n7
* 1 1381
+ 1387 5
= 1386 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1385 1393
imp 1394 89
= 127 1388
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1385 1400
imp 1401 89
imp 1395 1402
imp 732 1403
all 1404
all 1405
imp 1406 89
imp 1379 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1180 1412
imp 1372 1413
imp 301 1414
all 1415
all 1416
all 1417
all 1418
imp 1218 1252
all 1420
all 1421
all 1422
all 1423
= 184 258
imp 1425 89
all 1426
imp 1427 89
+ 263 17
= 1429 142
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1428 1434
imp 1435 89
= 264 142
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 262 1441
imp 1442 89
imp 1443 119
imp 1436 1444
all 1445
all 1446
all 1447
all 1448
imp 1218 1209
all 1450
all 1451
all 1452
all 1453
= 7 1304
imp 1455 89
all 1456
imp 1457 89
+ 1337 5
= 501 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 119
imp 1345 1467
all 1468
all 1469
all 1470
all 1471
all 1472
= 143 5
imp 1474 89
all 1475
imp 1476 89
* 183 142
s 1478
= 7 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 5
= 127 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1395 1492
imp 732 1493
all 1494
all 1495
imp 1496 89
all 1497
imp 1498 89
imp 1477 1499
imp 1183 1500
imp 250 1501
all 1502
all 1503
all 1504
all 1505
s 507
= 522 1507
imp 1508 89
all 1509
imp 1510 89
* 1 1507
+ 1512 127
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
= 184 758
imp 1521 89
all 1522
imp 1523 89
* 183 1386
s 1525
= 7 1526
imp 1527 89
all 1528
imp 1529 89
v n8
* 1 1526
+ 1532 5
= 1531 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1530 1538
imp 1539 89
imp 1540 1218
imp 1524 1541
all 1542
all 1543
imp 1544 89
imp 1520 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
all 1553
all 1554
all 1555
all 1556
* 183 1531
s 1558
= 7 1559
imp 1560 89
all 1561
imp 1562 89
v n9
* 1 1559
+ 1565 5
= 1564 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1563 1571
imp 1572 89
imp 1573 1395
imp 732 1574
all 1575
all 1576
= 501 1485
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1483 1582
imp 1583 89
imp 1584 1395
imp 666 1585
imp 1577 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
all 1593
= 7 758
imp 1595 89
all 1596
imp 1597 89
= 184 502
imp 1599 89
all 1600
imp 1601 89
* 127 127
* 1386 5
+ 1603 1604
* 1386 1
+ 17 1606
= 1605 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1602 1614
+ 502 1
= 1616 17
imp 1617 89
all 1618
imp 1619 89
+ 127 1068
* 1531 5
+ 1621 1622
* 1531 1
+ 758 1624
= 1623 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1617 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1620 1638
imp 1639 89
imp 1615 1640
imp 1641 89
imp 1642 89
imp 1598 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 363 1648
all 1649
= 7 1531
imp 1651 89
all 1652
imp 1653 89
s 1386
= 184 1655
imp 1656 89
all 1657
imp 1658 89
* 1564 5
+ 1603 1660
* 1564 1
+ 17 1662
= 1661 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1659 1670
+ 1655 1
= 1672 17
imp 1673 89
all 1674
imp 1675 89
v n10
* 1677 5
+ 1621 1678
* 1677 1
+ 1531 1680
= 1679 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1673 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1676 1694
imp 1695 89
imp 1671 1696
imp 1697 89
imp 1698 89
imp 1654 1699
imp 1700 89
imp 1218 1701
imp 732 1702
all 1703
all 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1650 1711
all 1712
all 1713
all 1714
all 1715
+ 148 592
+ 626 595
= 1717 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 612 1725
all 1726
all 1727
all 1728
all 1729
+ 528 472
= 1731 475
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
all 1738
all 1739
all 1740
* 384 17
+ 1742 51
= 127 1743
+ 17 1603
+ 1745 759
= 1746 762
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 536 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1744 1759
imp 1248 1760
all 1761
all 1762
all 1763
all 1764
* 258 1386
s 1766
= 7 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 5
= 1531 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
= 1 501
= 5 142
imp 1781 1782
imp 1781 89
imp 1784 119
imp 1785 89
imp 1783 1786
imp 1787 89
imp 1788 89
imp 1780 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 363 1797
all 1798
* 258 1564
s 1800
= 7 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 5
= 1677 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
= 1 1386
= 5 758
imp 1815 1816
imp 1815 89
imp 1818 119
imp 1819 89
imp 1817 1820
imp 1821 89
imp 1822 89
imp 1814 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1218 1828
imp 732 1829
all 1830
all 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1799 1838
all 1839
all 1840
all 1841
all 1842
all 1843
= 142 127
imp 1845 358
imp 1845 89
imp 1847 386
imp 1848 89
imp 1846 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
all 1854
all 1855
all 1856
all 1857
all 1838
all 1859
all 1860
all 1861
all 1862
= 128 142
imp 1864 89
all 1865
imp 1866 89
= 25 142
imp 1868 89
all 1869
imp 1870 89
= 5 17
imp 1872 89
imp 723 358
imp 723 89
imp 1875 386
imp 1876 89
imp 1874 1877
imp 1878 89
imp 1879 305
imp 1873 1880
imp 1871 1881
imp 1867 1882
all 1883
all 1884
all 1885
all 1886
= 17 127
imp 1888 89
= 17 142
imp 1890 338
imp 1890 89
imp 1892 358
imp 1893 89
imp 1891 1894
imp 1895 89
imp 1782 338
imp 1782 89
imp 1898 386
imp 1899 89
imp 1897 1900
imp 1901 89
imp 1902 37
imp 1896 1903
imp 1875 1904
imp 1889 1905
all 1906
all 1907
all 1908
all 1909
all 1910
= 7 499
imp 1912 89
all 1913
imp 1914 89
imp 1573 1915
imp 1602 1916
all 1917
all 1918
s 758
= 522 1920
imp 1921 89
all 1922
imp 1923 89
= 184 1920
imp 1925 89
all 1926
imp 1927 89
* 183 1564
s 1929
= 7 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 5
= 1677 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
imp 1943 37
imp 1814 1944
imp 1928 1945
imp 1924 1946
all 1947
all 1948
all 1949
* 258 758
s 1951
= 7 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 5
= 1386 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
= 1 142
imp 1966 723
imp 1966 89
imp 1968 119
imp 1969 89
imp 1967 1970
imp 1971 89
imp 1972 89
imp 1814 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1395 1978
imp 732 1979
all 1980
all 1981
imp 1395 305
imp 732 1983
all 1984
all 1985
= 522 758
imp 1987 89
all 1988
imp 1989 89
imp 1540 37
imp 1780 1991
imp 1524 1992
imp 1990 1993
all 1994
all 1995
all 1996
imp 1997 89
imp 1986 1998
imp 1999 89
imp 1982 2000
imp 1965 2001
imp 1950 2002
imp 1919 2003
all 2004
all 2005
all 2006
all 2007
all 2008
all 2009
all 2010
= 7 1564
imp 2012 89
all 2013
imp 2014 89
imp 1218 2015
imp 732 2016
all 2017
all 2018
imp 1584 37
imp 1466 2020
imp 1524 2021
imp 1990 2022
all 2023
all 2024
all 2025
= 128 1386
imp 2027 89
all 2028
imp 2029 89
imp 2026 2030
imp 2019 2031
all 2032
all 2033
all 2034
= 7 1920
imp 2036 89
all 2037
imp 2038 89
imp 1218 2039
imp 1602 2040
all 2041
all 2042
imp 1928 2021
imp 1924 2044
all 2045
all 2046
all 2047
= 522 499
imp 2049 89
all 2050
imp 2051 89
imp 2048 2052
imp 2043 2053
imp 2035 2054
all 2055
all 2056
all 2057
all 2058
imp 1218 1598
imp 732 2060
all 2061
all 2062
imp 2026 1867
imp 2063 2064
all 2065
all 2066
all 2067
all 2068
s 150
+ 2070 1
= 2071 18
imp 2072 89
all 2073
imp 2074 89
= 522 17
imp 2076 89
all 2077
imp 2078 89
imp 2075 2079
all 2080
all 2081
all 2082
imp 979 979
imp 102 2084
all 2085
imp 2086 89
imp 92 2087
imp 2088 89
imp 2089 89
imp 102 2090
imp 2091 89
all 2092
imp 1107 979
imp 1369 2094
all 2095
imp 2096 89
imp 979 2097
imp 2098 89
imp 2099 89
imp 1107 2100
imp 2101 89
imp 1369 979
imp 1107 2103
all 2104
imp 2105 89
imp 1107 2106
imp 2107 89
imp 2108 89
imp 979 2109
imp 2110 89
imp 2102 2111
all 2112
all 2113
all 2114
= 474 127
imp 2116 89
all 2117
imp 2118 89
imp 482 681
imp 2119 2120
all 2121
all 2122
all 2123
all 2124
imp 1256 979
imp 1369 2126
all 2127
imp 2128 89
imp 1369 2129
imp 2130 89
imp 2131 89
imp 1107 2132
imp 2133 89
imp 1107 2126
all 2135
imp 2136 89
imp 1369 2137
imp 2138 89
imp 2139 89
imp 979 2140
imp 2141 89
imp 2134 2142
imp 612 2143
all 2144
all 2145
all 2146
all 2147
= 127 0
imp 2149 1872
= 184 142
imp 2151 89
all 2152
imp 2153 89
+ 474 17
= 2155 127
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 1248 2162
imp 2163 89
imp 2150 2164
imp 2165 89
imp 1256 2103
all 2167
imp 2168 89
imp 1107 2169
imp 2170 89
imp 2171 89
imp 1369 2172
imp 2173 89
imp 2142 2174
imp 2166 2175
all 2176
all 2177
all 2178
all 2179
imp 2102 89
all 2181
imp 2182 89
imp 1263 2183
all 2184
all 2185
all 2186
all 2183
all 2188
imp 468 445
imp 437 2190
all 2191
all 2192
all 2193
* 306 1
= 2195 163
imp 2196 89
all 2197
imp 2198 89
imp 468 2199
all 2200
all 2201
all 2202
imp 295 89
imp 2199 468
imp 2204 2205
all 2206
all 2207
all 2208
= 340 501
imp 2210 89
all 2211
imp 2212 89
= 340 142
imp 2214 89
all 2215
imp 2216 89
= 59 758
imp 2218 89
all 2219
imp 2220 89
imp 1256 1369
imp 2221 2222
all 2223
imp 2224 89
imp 2217 2225
imp 2226 89
imp 2227 89
imp 2213 2228
imp 2229 89
* 17 501
= 59 2231
imp 2232 89
all 2233
imp 2234 89
* 17 142
= 59 2236
imp 2237 89
all 2238
imp 2239 89
* 17 127
= 59 2241
imp 2242 89
all 2243
imp 2244 89
imp 2240 2245
imp 2235 2246
imp 2230 2247
all 2248
all 2249
all 2250
all 2251
all 2252
imp 119 468
all 2254
all 2255
imp 979 409
imp 1107 2257
all 2258
= 55 17
imp 2260 89
all 2261
imp 2262 89
= 59 51
imp 2264 89
all 2265
imp 2266 89
imp 979 2267
imp 1107 2268
all 2269
imp 2270 89
imp 97 2271
imp 2272 89
imp 2273 89
imp 2263 2274
imp 2275 89
imp 2259 2276
all 2277
all 2278
imp 1107 409
imp 979 2280
all 2281
= 59 306
imp 2283 89
all 2284
imp 2285 89
imp 2286 1107
imp 1107 2286
imp 2288 89
imp 2287 2289
imp 2290 89
imp 2282 2291
all 2292
all 2293
all 2294
imp 1369 409
imp 979 2296
all 2297
imp 2286 979
imp 979 2286
imp 2300 89
imp 2299 2301
imp 2302 89
imp 2298 2303
all 2304
all 2305
all 2306
= 971 127
imp 2308 89
all 2309
imp 2310 89
imp 980 338
imp 1369 2312
all 2313
imp 2314 89
imp 2311 2315
imp 2316 89
imp 437 89
imp 445 89
imp 1172 89
imp 2319 2320
imp 2318 2321
imp 2317 2322
all 2323
all 2324
all 2325
s 148
+ 2327 1
= 2328 150
imp 2329 89
all 2330
imp 2331 89
imp 123 2332
imp 1005 2333
all 2334
all 2335
all 2336
all 2337
= 971 501
imp 2339 89
all 2340
imp 2341 89
imp 980 1781
imp 2221 2343
all 2344
imp 2345 89
imp 2342 2346
imp 2347 89
* 384 127
+ 2349 51
= 142 2350
= 184 499
imp 2352 89
all 2353
imp 2354 89
* 142 142
+ 2356 759
+ 1603 761
= 2357 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 37
imp 120 2366
imp 2355 2367
imp 2052 2368
imp 2351 2369
imp 2348 2370
all 2371
all 2372
all 2373
all 2374
all 2375
= 971 142
imp 2377 89
all 2378
imp 2379 89
imp 980 1966
imp 1256 2381
all 2382
imp 2383 89
imp 2380 2384
imp 2385 89
+ 1603 592
+ 1068 595
= 2387 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 119
imp 262 2396
imp 1428 2397
imp 1744 2398
imp 2386 2399
all 2400
all 2401
all 2402
all 2403
imp 1725 612
all 2405
all 2406
all 2407
all 2408
s 384
+ 2410 1
= 2411 127
imp 2412 89
all 2413
imp 2414 89
= 17 874
+ 1603 1068
+ 2417 759
= 2418 762
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 1252 2426
imp 2427 89
imp 2428 89
imp 1871 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2416 2437
imp 2415 2438
imp 2317 2439
all 2440
all 2441
all 2442
= 17 384
imp 2444 89
hyp
= 127 888
imp 2447 89
all 2448
spec 1140 17 2446
mp 2317 2450 2446
mp 2445 2451 2446
= 25 501
imp 2453 89
all 2454
imp 2455 89
= 8 501
imp 2457 89
all 2458
imp 2459 89
+ 2417 1604
+ 501 1606
= 2461 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2460 2470
imp 2471 89
imp 2472 89
imp 2456 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 385 206
+ 873 1
= 2483 142
imp 2484 89
imp 395 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 391 2490
imp 2491 89
imp 2482 2492
imp 2493 89
+ 2417 1622
= 2495 1625
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 1180 2503
imp 2504 89
imp 2505 89
imp 1263 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 385 295
+ 2349 1
= 2516 142
imp 2517 89
imp 395 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 391 2523
imp 2524 89
imp 2515 2525
imp 2526 89
imp 385 296
+ 1742 1
= 2529 501
imp 2530 89
imp 395 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 391 2536
imp 2537 89
imp 2528 2538
imp 2539 89
= 2483 501
imp 2541 89
imp 395 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 391 2547
imp 2548 89
imp 2482 2549
imp 2550 89
imp 2551 119
imp 2540 2552
= 2529 758
imp 2554 89
imp 395 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 391 2560
imp 2561 89
imp 2528 2562
imp 2563 89
= 2483 758
imp 2565 89
imp 395 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 391 2571
imp 2572 89
imp 2482 2573
imp 2574 89
imp 2575 119
imp 2564 2576
all 2577
= 307 1386
imp 2579 89
imp 305 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 301 2585
imp 2586 89
imp 297 2587
imp 2588 89
= 1143 1386
imp 2590 89
imp 305 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 301 2596
imp 2597 89
imp 1142 2598
imp 2599 89
imp 2600 119
imp 2589 2601
all 2602
all 2603
spec 1159 127 2446
spec 2604 384 2605
spec 2578 1 2606
spec 2553 17 2607
mp 2494 2608 2446
mp 2527 2609 2446
= 2411 142
imp 2611 89
all 2612
imp 2613 89
= 2411 501
imp 2615 89
all 2616
imp 2617 89
= 142 874
+ 142 1624
= 2495 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 1252 2628
imp 2629 89
imp 2630 89
imp 1871 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2619 2639
imp 2618 2640
imp 2348 2641
= 971 758
imp 2643 89
all 2644
imp 2645 89
= 59 1386
imp 2647 89
all 2648
imp 2649 89
= 1 758
imp 980 2651
imp 2650 2652
all 2653
imp 2654 89
imp 2646 2655
imp 2656 89
= 2411 758
imp 2658 89
all 2659
imp 2660 89
= 501 874
+ 2417 1660
+ 142 1662
= 2663 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 1252 2672
imp 2673 89
imp 2674 89
imp 1871 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2662 2683
imp 2661 2684
imp 2657 2685
all 2686
spec 2442 127 2446
spec 2687 1 2688
spec 2642 5 2689
mp 2386 2690 2446
= 384 127
imp 2692 89
= 384 1
imp 2694 89
= 2411 5
imp 2696 89
all 2697
imp 2698 89
imp 2695 2699
imp 975 2700
spec 225 384 2446
spec 2701 127 2702
mp 2380 2446 2446
intro 2704
intro 2705
mp 2385 2446 2706
intro 2707
dne 2708
mp 2380 2703 2709
= 127 384
refl 384
law 2712
subst 1131 384 127 2446 2713
mp 2711 2446 2714
intro 2715
mp 2693 2710 2716
mp 2614 2691 2717
mp 2447 2718 2446
subst 2514 1 17 2610 2719
intro 2720
= 888 127
imp 2722 89
imp 1126 2723
imp 2724 89
imp 2487 2540
imp 2544 2564
all 2727
= 281 758
imp 2729 89
imp 280 2730
imp 2731 89
imp 2732 2589
all 2733
all 2734
spec 322 127 2446
spec 2735 384 2736
spec 2728 1 2737
spec 2726 51 2738
+ 384 0
= 2740 384
spec 1124 0 2446
= 2740 1
+ 51 51
= 1 2744
= 2744 1
+ 51 0
s 2747
= 2748 208
add0 51
law 2750
refl 2748
law 2752
subst 2749 2747 51 2751 2753
addS 51 0
law 2755
subst 2746 2748 384 2754 2756
refl 2744
law 2758
subst 2745 2744 384 2757 2759
subst 1131 384 2744 2760 2713
+ 2744 0
add0 2744
law 2763
+ 1 0
= 2740 2765
refl 2740
law 2767
subst 2766 384 2744 2760 2768
subst 2743 2762 2744 2764 2769
subst 2743 2744 384 2761 2770
mp 2741 2742 2771
intro 2772
mp 1126 2446 2773
refl 127
law 2775
subst 1966 127 888 2446 2776
mp 2722 2774 2777
intro 2778
mp 2725 2739 2779
mp 2494 2721 2780
mp 2481 2446 2781
intro 2782
gen 2783
mp 2449 2452 2784
intro 2785
dne 2786
mp 2437 2446 2787
intro 2788
= 51 0
imp 385 2790
* 384 51
+ 2792 1
= 2793 127
imp 2794 89
imp 395 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 391 2800
imp 2801 89
imp 2791 2802
imp 2803 89
imp 1180 2470
imp 2805 89
imp 2806 89
imp 1263 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
= 2529 127
imp 2816 89
imp 395 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 391 2822
imp 2823 89
imp 2528 2824
imp 2825 89
= 2793 142
imp 2827 89
imp 395 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 391 2833
imp 2834 89
imp 2791 2835
imp 2836 89
= 51 1
imp 2494 2838
imp 2837 2839
all 2553
= 307 758
imp 2842 89
imp 305 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 301 2848
imp 2849 89
imp 297 2850
imp 2851 89
= 1143 758
imp 2853 89
imp 305 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 301 2859
imp 2860 89
imp 1142 2861
imp 2862 89
imp 2863 119
imp 2852 2864
all 2865
all 2866
spec 1159 17 2446
spec 2867 384 2868
spec 2841 51 2869
spec 2840 5 2870
mp 2804 2871 2446
mp 2826 2872 2446
= 537 17
imp 2874 89
imp 536 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
spec 293 1 2446
spec 292 17 2883
imp 975 250
imp 391 2885
imp 123 250
imp 328 2887
all 2888
spec 140 51 2446
spec 2889 384 2890
spec 2886 17 2891
= 2 51
imp 2893 89
all 2894
imp 2895 89
imp 112 256
spec 190 0 2446
spec 2897 51 2898
spec 112 51 2446
mp 2896 2899 2900
mp 391 2892 2901
mp 2311 2446 2446
intro 2903
intro 2904
mp 2316 2446 2905
intro 2906
dne 2907
mp 2311 2902 2908
mp 301 2884 2909
= 25 51
imp 2911 89
all 2912
imp 2913 89
= 8 51
imp 2915 89
all 2916
imp 2917 89
imp 2918 2470
imp 2919 89
imp 2920 89
imp 2914 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2918 2503
imp 2930 89
imp 2931 89
imp 2914 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
= 246 51
imp 2941 89
all 2942
imp 2943 89
+ 905 1068
+ 2945 1604
= 2946 2462
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2918 2954
imp 2955 89
imp 2956 89
imp 2944 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
spec 2938 51 2446
+ 905 899
+ 2964 759
= 2965 762
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2896 2973
imp 2974 89
imp 2975 89
imp 2944 2976
imp 2977 89
spec 2960 0 2446
spec 107 51 2446
mp 2944 2446 2980
mp 2896 2446 2900
+ 2964 1604
= 2983 1607
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
refl 17
law 2991
+ 17 1604
= 2993 2462
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 1 2964
= 2964 1
+ 51 899
= 3003 246
mul0 0
law 3005
refl 3003
law 3007
subst 3004 899 0 3006 3008
+ 1 899
= 2964 3010
spec 56 51 2446
refl 2964
law 3013
subst 3011 905 51 3012 3014
subst 3002 3003 2747 3009 3015
subst 3002 2747 51 2751 3016
subst 3001 2964 51 3017 3014
subst 119 51 2964 3018 2446
+ 142 759
+ 17 761
= 3020 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
+ 501 1604
= 3029 1607
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 3000
+ 127 1622
+ 17 1624
= 3038 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
+ 17 1622
+ 127 1624
= 3047 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3046 3055
all 3056
spec 494 142 2446
spec 3057 17 3058
spec 3037 1 3059
+ 127 1606
= 2993 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
mp 2874 2446 2446
intro 3069
intro 3070
mp 2876 2446 3071
intro 3072
dne 3073
* 1386 142
+ 3075 17
+ 3076 1604
= 3077 1607
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
* 1531 127
+ 3085 17
+ 3086 1622
= 3087 3039
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
all 3094
spec 1740 142 2446
spec 3095 5 3096
spec 3084 1 3097
subst 3068 537 17 3074 3098
mp 3028 3060 3099
subst 3000 1 2964 3019 3100
subst 2990 17 17 2992 3101
mp 2972 2982 3102
intro 3103
mp 2975 2981 3104
intro 3105
mp 2978 2979 3106
intro 3107
mp 2962 2963 3108
intro 3109
intro 3110
spec 229 1 2446
spec 228 51 3112
spec 382 1 2446
spec 381 51 3114
mp 395 3115 2446
mp 2918 3113 3116
= 0 1
imp 3118 89
imp 3119 250
imp 112 3120
spec 225 0 2446
spec 3121 1 3122
spec 112 1 2446
mp 112 3123 3124
refl 0
law 3126
subst 206 0 1 2446 3127
mp 206 2446 3128
intro 3129
mp 3119 3125 3130
mp 250 3117 3131
mp 409 3111 3132
mp 2940 2446 3133
intro 3134
+ 899 1068
+ 3136 1604
= 3137 2462
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 2918 3145
imp 3146 89
imp 3147 89
imp 2896 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
spec 2938 0 2446
+ 899 899
+ 3155 759
= 3156 762
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 2896 3164
imp 3165 89
imp 3166 89
imp 2896 3167
imp 3168 89
spec 3151 0 2446
+ 3155 1604
= 3171 1607
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
= 1 3155
= 3155 1
+ 0 0
add0 0
law 3182
+ 0 899
= 3184 2
refl 3184
law 3186
subst 3185 899 0 3006 3187
= 3155 3010
refl 3155
law 3190
subst 3189 899 0 3006 3191
subst 3180 3184 3181 3188 3192
subst 3180 3181 0 3183 3193
subst 3179 3155 0 3194 3191
subst 119 0 3155 3195 2446
subst 3000 1 3155 3196 3100
subst 3178 17 17 2992 3197
mp 3163 2982 3198
intro 3199
mp 3166 2982 3200
intro 3201
mp 3169 3170 3202
intro 3203
mp 3153 3154 3204
intro 3205
mp 2940 2446 3206
intro 3207
mp 207 3135 3208
intro 3209
dne 3210
intro 3211
subst 201 142 384 2446 2446
mp 395 3212 3213
intro 3214
mp 2874 3215 3074
intro 3216
mp 536 2446 2446
intro 3218
intro 3219
mp 2876 2446 3220
intro 3221
dne 3222
mp 536 3217 3223
intro 3224
mp 2877 3225 2446
mp 2940 2446 3226
intro 3227
gen 3228
mp 2879 2446 3229
intro 3230
dne 3231
mp 2929 2446 3232
intro 3233
gen 3234
mp 2882 2910 3235
intro 3236
dne 3237
subst 2815 51 5 2873 3238
intro 3239
+ 2792 0
= 3241 17
imp 3242 89
imp 391 3243
imp 3244 89
imp 2797 2837
all 2726
= 281 501
imp 3248 89
imp 280 3249
imp 3250 89
imp 3251 2852
all 3252
all 3253
spec 322 17 2446
spec 3254 384 3255
spec 3247 51 3256
spec 3246 0 3257
= 2744 384
spec 389 51 2446
mp 3259 3260 2761
intro 3261
mp 391 2446 3262
= 3241 1
subst 338 17 384 2446 2992
= 3241 2765
= 2792 1
* 2744 51
= 3268 1
+ 905 905
= 3270 1
+ 51 905
= 3272 246
refl 3272
law 3274
subst 3273 905 51 3012 3275
+ 1 905
= 3270 3277
refl 3270
law 3279
subst 3278 905 51 3012 3280
subst 3271 3272 2744 3276 3281
* 2744 1
+ 55 55
= 3283 3284
+ 51 5
* 3286 1
+ 55 59
= 3287 3288
all 3289
spec 80 51 2446
spec 3290 51 3291
spec 3285 51 3292
subst 3269 3270 2744 3282 3293
= 2792 52
refl 2792
law 3296
subst 3295 384 2744 2760 3297
subst 3267 3268 2744 3294 3298
refl 3241
law 3300
subst 3266 2792 2744 3299 3301
subst 3264 2762 2744 2764 3302
subst 3264 2744 384 2761 3303
subst 3264 384 17 3265 3304
mp 3242 3263 3305
intro 3306
mp 3245 3258 3307
mp 2804 3240 3308
mp 2437 2446 3309
intro 3310
mp 2445 2789 3311
intro 3312
dne 3313
intro 3314
intro 3315
gen 3316
gen 3317
gen 3318
intro 3319
* 384 1920
= 184 3321
imp 3322 89
all 3323
imp 3324 89
= 7 1386
imp 3326 89
all 3327
imp 3328 89
+ 1603 1622
= 3330 3039
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 1928 3337
+ 1920 1
= 3339 17
imp 3340 89
all 3341
imp 3342 89
+ 1621 1660
+ 1386 1662
= 3344 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3340 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3343 3358
imp 3359 89
imp 3338 3360
imp 3361 89
imp 3362 89
imp 3329 3363
imp 3364 89
imp 1218 3365
imp 3325 3366
all 3367
all 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
* 384 258
= 7 3375
imp 3376 89
all 3377
imp 3378 89
+ 1603 759
= 3380 3021
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 2355 3387
= 500 17
imp 3389 89
all 3390
imp 3391 89
+ 1621 1604
= 3393 2462
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3389 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3392 3406
imp 3407 89
imp 3388 3408
imp 3409 89
imp 3410 89
imp 536 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3379 3416
all 3417
* 384 6
+ 758 1662
= 3344 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3340 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3343 3433
imp 3434 89
imp 3338 3435
imp 3436 89
imp 3437 89
imp 3329 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 363 3443
all 3444
s 1531
= 184 3446
imp 3447 89
all 3448
imp 3449 89
+ 1603 1678
+ 17 1680
= 3451 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3450 3459
+ 3446 1
= 3461 17
imp 3462 89
all 3463
imp 3464 89
v n11
* 3466 5
+ 1621 3467
* 3466 1
+ 1531 3469
= 3468 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3462 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3465 3483
imp 3484 89
imp 3460 3485
imp 3486 89
imp 3487 89
imp 2015 3488
imp 3489 89
imp 1218 3490
imp 732 3491
all 3492
all 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3445 3500
all 3501
imp 1602 1670
+ 758 1680
= 1679 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 1617 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 1620 3517
imp 3518 89
imp 3503 3519
imp 3520 89
imp 3521 89
imp 1654 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 363 3527
all 3528
= 7 1677
imp 3530 89
all 3531
imp 3532 89
+ 1603 3467
+ 17 3469
= 3534 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 1659 3542
v n12
* 3544 5
+ 1621 3545
* 3544 1
+ 1531 3547
= 3546 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 1673 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 1676 3561
imp 3562 89
imp 3543 3563
imp 3564 89
imp 3565 89
imp 3533 3566
imp 3567 89
imp 1218 3568
imp 732 3569
all 3570
all 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3529 3578
all 3579
all 3580
spec 1715 17 2446
spec 3581 5 3582
spec 3502 1 3583
spec 1712 3419 3584
imp 262 89
= 522 5
imp 3587 89
all 3588
spec 915 1 2446
spec 914 183 3590
mp 3586 3591 2446
= 522 502
imp 3593 89
all 3594
imp 3595 89
+ 2356 1604
= 3597 1607
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3596 3604
= 1616 127
imp 3606 89
all 3607
imp 3608 89
imp 3606 1633
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3609 3614
imp 3615 89
imp 3605 3616
imp 3617 89
imp 3618 89
imp 1598 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
+ 1745 1604
= 3625 2462
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 1598 3633
imp 3634 89
imp 3635 89
all 3636
= 246 758
imp 3638 89
all 3639
imp 3640 89
* 384 142
+ 3642 51
= 501 3643
+ 1745 1622
= 3645 1625
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3329 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3644 3658
imp 3641 3659
= 246 1386
imp 3661 89
all 3662
imp 3663 89
* 384 501
+ 3665 51
= 758 3666
+ 1745 1660
= 3668 2664
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 1654 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3667 3681
imp 3664 3682
all 3683
= 246 1531
imp 3685 89
all 3686
imp 3687 89
= 1386 1743
+ 1745 1678
+ 142 1680
= 3690 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 2015 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3689 3704
imp 3688 3705
all 3706
all 3707
spec 1764 142 2446
spec 3708 127 3709
spec 3684 17 3710
spec 3660 1 3711
spec 2886 142 2891
mp 391 3713 2901
mp 2342 2446 2446
intro 3715
intro 3716
mp 2347 2446 3717
intro 3718
dne 3719
mp 2342 3714 3720
mp 728 3712 3721
mp 2351 3722 2446
= 500 1920
imp 3724 89
all 3725
imp 3726 89
* 501 501
+ 3728 1622
= 3729 3039
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3727 3736
= 3339 142
imp 3738 89
all 3739
imp 3740 89
imp 3738 3353
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3741 3746
imp 3747 89
imp 3737 3748
imp 3749 89
imp 3750 89
imp 3329 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
spec 3754 1 2446
mp 1598 2446 2446
= 522 127
imp 3759 89
all 3760
imp 3761 89
spec 196 17 2446
= 3339 5
imp 3764 89
all 3765
imp 3766 89
= 500 5
imp 3768 89
all 3769
imp 3770 89
imp 3767 3771
imp 3727 3772
= 1616 5
imp 3774 89
all 3775
imp 3776 89
imp 123 3777
imp 1620 3778
all 3779
spec 140 183 2446
spec 3780 499 3781
spec 3773 17 3782
mp 3596 3783 2446
imp 3596 89
imp 3771 89
imp 3786 1252
spec 915 17 2446
spec 3787 499 3788
mp 3785 3789 2446
mp 3609 3784 3790
mp 3762 3763 3791
intro 3792
dne 3793
intro 3794
mp 3605 2446 3795
+ 499 5
= 3797 17
imp 3798 3633
imp 3799 89
spec 3612 5 2446
mp 3798 2446 2446
mp 3632 3802 2446
intro 3803
mp 3800 3801 3804
intro 3805
intro 3806
mp 3615 3796 3807
intro 3808
mp 3618 3758 3809
intro 3810
mp 3621 3757 3811
intro 3812
intro 3813
mp 3632 2446 2446
intro 3815
intro 3816
mp 3634 2446 3817
intro 3818
dne 3819
mp 3632 3814 3820
intro 3821
intro 3758
intro 3823
mp 3634 2446 3824
intro 3825
dne 3826
mp 1598 3822 3827
intro 3828
mp 3635 3829 2446
mp 3756 2446 3830
intro 3831
gen 3832
mp 3637 3723 3833
intro 3834
dne 3835
mp 3624 2446 3836
intro 3837
gen 3838
mp 3589 3592 3839
intro 3840
dne 3841
mp 3416 2446 3842
intro 3843
+ 592 1
= 3845 1068
imp 3846 89
imp 1598 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
= 281 1603
imp 3855 89
imp 280 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 250 3864
* 1 1
spec 293 3866 2446
spec 3865 127 3867
spec 2886 127 2891
mp 391 3869 2901
mp 2380 3870 2709
mp 1248 3868 3871
mp 3848 2446 3824
intro 3873
dne 3874
mp 1598 2446 3875
mp 3846 2446 2446
intro 3877
intro 3878
mp 3848 2446 3879
intro 3880
dne 3881
* 1531 142
+ 3883 17
+ 3884 1622
= 3885 3039
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
* 1564 127
+ 3893 17
+ 3894 1660
= 3895 1663
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
all 3902
spec 1740 501 2446
spec 3903 5 3904
spec 3892 1 3905
subst 3055 3845 1068 3882 3906
intro 3907
mp 3605 2446 3908
mp 3609 3784 2446
mp 3762 3763 3910
intro 3911
dne 3912
intro 3913
mp 3615 3909 3914
intro 3915
mp 3618 3876 3916
intro 3917
mp 3621 3757 3918
intro 3919
mp 3756 2446 3920
intro 3921
gen 3922
mp 3851 2446 3923
intro 3924
dne 3925
mp 3624 2446 3926
intro 3927
gen 3928
mp 3854 3872 3929
intro 3930
dne 3931
mp 3416 2446 3932
intro 3933
mp 3586 3844 3934
intro 3935
dne 3936
intro 3937
gen 3938
mp 3418 3585 3939
= 1616 501
imp 3941 89
all 3942
imp 3943 89
spec 196 142 2446
* 384 499
+ 3946 1
= 3947 501
imp 3948 89
all 3949
imp 3950 89
= 1616 3946
imp 3952 89
all 3953
imp 3954 89
* 384 502
= 3339 3956
imp 3957 89
all 3958
imp 3959 89
+ 3956 1
= 3961 5
imp 3962 89
all 3963
imp 3964 89
imp 3965 3767
imp 3960 3966
= 1672 5
imp 3968 89
all 3969
imp 3970 89
imp 123 3971
imp 1676 3972
all 3973
spec 140 499 2446
spec 3974 3375 3975
spec 3967 142 3976
= 7 3956
imp 3978 89
all 3979
imp 3980 89
refl 142
law 3982
subst 1781 142 2350 2446 3983
s 2350
+ 3985 0
= 3986 3375
s 3643
+ 3988 1
= 3989 3946
imp 3990 89
spec 3991 0 2446
+ 3988 0
= 3993 1
+ 127 127
+ 51 3995
+ 51 3996
= 1 3946
= 3946 1
+ 51 127
* 2744 4000
+ 51 142
* 2744 4002
= 4003 1
+ 4000 4000
+ 4002 4002
= 4006 1
+ 127 4000
+ 51 4008
+ 142 4002
+ 51 4010
= 4011 246
+ 142 246
+ 51 143
= 4013 4014
+ 501 8
+ 501 1
+ 5 4017
= 4016 4018
all 4019
spec 34 127 2446
spec 4020 51 4021
spec 4015 127 4022
refl 4009
law 4024
subst 4012 4008 3996 4023 4025
+ 4002 1
= 4027 4014
+ 3286 1
+ 51 8
= 4029 4030
all 4031
spec 23 51 2446
spec 4032 127 4033
spec 4028 4000 4034
subst 4007 4009 3997 4026 4035
* 51 4000
+ 4037 4037
* 51 4002
+ 4039 4039
= 4040 1
+ 4000 4037
+ 4002 4039
= 4043 4027
= 4039 1
* 51 127
+ 905 4046
* 51 142
+ 905 4048
= 4049 1
+ 51 4046
+ 51 4048
= 4052 246
spec 56 127 2446
refl 4051
law 4055
subst 4053 4046 127 4054 4056
+ 1 4048
= 4049 4058
refl 4047
law 4060
subst 4059 905 51 3012 4061
subst 4050 4051 4000 4057 4062
* 51 246
+ 905 55
= 4064 4065
* 51 8
* 51 5
+ 4068 55
= 4067 4069
all 4070
spec 74 51 2446
spec 4071 51 4072
spec 4066 127 4073
subst 4045 4047 4000 4063 4074
refl 4042
law 4076
subst 4044 4037 4000 4075 4077
+ 1 4039
= 4040 4079
refl 4038
law 4081
subst 4080 4037 4000 4075 4082
subst 4041 4042 4005 4078 4083
spec 3285 4000 3292
subst 4004 4038 4005 4084 4085
subst 4004 4005 3997 4036 4086
* 2744 258
* 2744 499
= 4089 3283
= 499 1
+ 127 51
+ 1 142
= 143 4093
spec 15 127 2446
spec 4094 51 4095
+ 142 51
= 1 4097
= 4097 1
+ 127 0
s 4100
+ 142 0
s 4102
= 4103 208
add0 127
law 4105
refl 4101
law 4107
subst 4104 4100 127 4106 4108
addS 127 0
law 4110
subst 4099 4101 258 4109 4111
refl 4092
law 4113
subst 4098 4092 258 4112 4114
subst 4091 4092 4000 4096 4115
refl 4088
law 4117
subst 4090 258 4000 4116 4118
* 1 499
= 3946 4120
refl 3375
law 4122
subst 4121 384 2744 2760 4123
subst 3999 4088 4001 4119 4124
subst 3999 4001 3997 4087 4125
subst 3998 3375 3997 4126 4123
+ 3997 0
add0 3997
law 4129
= 3993 2765
= 3988 1
+ 3996 51
+ 142 142
+ 51 4134
+ 4135 51
= 4136 1
+ 3995 51
+ 51 4138
+ 4134 51
+ 51 4140
= 4141 246
= 4140 1
+ 127 4092
+ 142 4097
= 4145 143
refl 4144
law 4147
subst 4146 4092 4000 4096 4148
+ 4134 1
+ 142 143
= 4150 4151
+ 1351 1
= 4153 4016
all 4154
spec 23 127 2446
spec 4155 127 4156
spec 4152 51 4157
subst 4143 4144 4008 4149 4158
subst 4143 4008 3996 4023 4159
refl 4139
law 4161
subst 4142 4138 3996 4160 4162
+ 4135 1
+ 51 4150
= 4164 4165
spec 4032 3995 4033
spec 4166 51 4167
subst 4137 4139 3997 4163 4168
s 3996
= 1 4136
+ 3996 0
s 4172
+ 4135 0
s 4174
= 4175 208
add0 3996
law 4177
refl 4173
law 4179
subst 4176 4172 3996 4178 4180
addS 3996 0
law 4182
subst 4137 4173 4170 4181 4183
refl 4133
law 4185
subst 4171 4133 4170 4184 4186
= 3988 208
= 3643 1
+ 1 51
= 3643 4190
= 3642 1
* 2744 127
* 2744 142
= 4194 1
+ 4046 4046
+ 4048 4048
= 4197 1
+ 127 4046
+ 142 4048
= 4200 143
refl 4199
law 4202
subst 4201 4046 127 4054 4203
= 4197 4058
refl 4196
law 4206
subst 4205 4046 127 4054 4207
subst 4198 4199 3995 4204 4208
spec 3285 127 3292
subst 4195 4196 3995 4209 4210
* 1 142
= 3642 4212
refl 2349
law 4214
subst 4213 384 2744 2760 4215
subst 4192 4193 3995 4211 4216
refl 2350
law 4218
subst 4191 2349 3995 4217 4219
subst 4189 4138 3996 4160 4220
refl 3985
law 4222
subst 4188 2350 3996 4221 4223
subst 4132 4170 4133 4187 4224
subst 4132 4133 3997 4169 4225
refl 3986
law 4227
subst 4131 3985 3997 4226 4228
subst 3994 4128 3997 4130 4229
subst 3994 3997 3375 4127 4230
mp 3987 3992 4231
intro 4232
subst 3981 2350 142 3984 4233
mp 3955 3977 4234
* 384 1655
= 522 4236
imp 4237 89
all 4238
imp 4239 89
= 184 4236
imp 4241 89
all 4242
imp 4243 89
imp 4244 2021
imp 4240 4245
all 4246
all 4247
all 4248
imp 1218 3329
imp 3325 4250
all 4251
all 4252
= 501 1211
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 1200 4258
imp 4259 89
imp 4260 1654
imp 4244 4261
all 4262
all 4263
* 384 3446
= 522 4265
imp 4266 89
all 4267
imp 4268 89
= 184 4265
imp 4270 89
all 4271
imp 4272 89
= 758 1459
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 1458 4278
imp 4279 89
= 758 1485
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 1483 4285
imp 4286 89
imp 4287 37
imp 4280 4288
imp 4273 4289
imp 4269 4290
all 4291
all 4292
all 4293
= 3961 758
imp 4295 89
all 4296
imp 4297 89
imp 4294 4298
imp 4264 4299
imp 4273 2016
all 4301
all 4302
s 1564
* 384 4304
= 522 4305
imp 4306 89
all 4307
imp 4308 89
= 184 4305
imp 4310 89
all 4311
imp 4312 89
imp 4313 2021
imp 4309 4314
all 4315
all 4316
all 4317
+ 3321 1
= 4319 1386
imp 4320 89
all 4321
imp 4322 89
imp 4318 4323
imp 4303 4324
all 4325
imp 1218 3533
imp 732 4327
all 4328
all 4329
= 128 1531
imp 4331 89
all 4332
imp 4333 89
imp 2026 4334
imp 4330 4335
all 4336
all 4337
spec 2068 142 2446
spec 4338 3375 4339
spec 4326 5 4340
spec 4300 1 4341
intro 2446
mp 3359 2446 2446
intro 4344
intro 4345
mp 3361 2446 4346
intro 4347
dne 4348
mp 3359 4343 4349
intro 4350
mp 3338 2446 2446
intro 4352
intro 4353
mp 3361 2446 4354
intro 4355
dne 4356
mp 3338 4351 4357
intro 4358
mp 3362 2446 2446
intro 4360
intro 4361
mp 3364 2446 4362
intro 4363
dne 4364
mp 3362 4359 4365
intro 4366
mp 3329 2446 2446
intro 4368
intro 4369
mp 3364 2446 4370
intro 4371
dne 4372
mp 3329 4367 4373
intro 4374
= 522 1655
imp 4376 89
all 4377
imp 4378 89
+ 2356 1660
= 4380 1663
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4379 4387
= 1672 127
imp 4389 89
all 4390
imp 4391 89
imp 4389 1689
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4392 4397
imp 4398 89
imp 4388 4399
imp 4400 89
imp 4401 89
imp 1654 4402
imp 4403 89
imp 1466 4404
imp 4240 4405
= 7 1265
imp 4407 89
all 4408
imp 4409 89
* 1 1265
+ 4411 5
= 758 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
+ 1564 3469
= 3468 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 3462 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 3465 4433
imp 4434 89
imp 3460 4435
imp 4436 89
imp 4437 89
imp 2015 4438
imp 4439 89
imp 4419 4440
imp 4273 4441
all 4442
spec 4443 5 2446
spec 4406 1 4444
mp 3325 4445 2446
mp 1218 4446 2446
mp 3365 4375 4447
intro 4448
intro 4449
gen 4450
gen 4451
mp 4253 4342 4452
imp 4379 89
imp 1659 89
spec 3787 1920 3788
mp 4454 4456 2446
mp 4392 2446 4457
= 127 17
= 3461 127
+ 142 1068
+ 4461 3467
= 4462 4420
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4460 4470
imp 4471 89
imp 4472 89
all 4473
imp 4460 89
all 4475
imp 4476 89
= 522 3446
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
spec 3787 1655 3788
mp 4482 4483 2446
mp 4477 2446 4484
= 184 4304
imp 4486 89
all 4487
imp 4488 89
= 7 4304
imp 4490 89
all 4491
imp 4492 89
= 501 1
+ 3446 5
+ 4304 17
= 4496 1
+ 4304 1
+ 4304 5
= 4498 4499
refl 5
law 4501
subst 358 5 1 2446 4502
refl 3461
law 4504
subst 4500 1 5 4503 4505
subst 4497 3461 127 2446 4506
= 1 4496
refl 4495
law 4509
subst 4508 4495 142 2446 4510
subst 4494 4495 127 4507 4511
intro 4512
+ 1068 3469
= 3534 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
* 384 1531
+ 4522 51
= 1564 4523
= 971 1677
imp 4525 89
all 4526
imp 4527 89
= 59 3466
imp 4529 89
all 4530
imp 4531 89
= 1 1677
imp 980 4533
imp 4532 4534
all 4535
imp 4536 89
imp 4528 4537
imp 4538 89
= 971 3466
imp 4540 89
all 4541
imp 4542 89
= 59 3544
imp 4544 89
all 4545
imp 4546 89
= 1 3466
imp 980 4548
imp 4547 4549
all 4550
imp 4551 89
imp 4543 4552
imp 4553 89
* 384 1564
+ 4555 51
= 1677 4556
s 1677
= 522 4558
imp 4559 89
all 4560
imp 4561 89
= 7 4558
imp 4563 89
all 4564
imp 4565 89
+ 2356 3545
+ 1068 3547
= 4567 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 543
imp 4566 4576
imp 4562 4577
imp 4557 4578
imp 4554 4579
= 971 3544
imp 4581 89
all 4582
imp 4583 89
v n13
= 59 4585
imp 4586 89
all 4587
imp 4588 89
= 1 3544
imp 980 4590
imp 4589 4591
all 4592
imp 4593 89
imp 4584 4594
imp 4595 89
* 384 1677
+ 4597 51
= 3466 4598
s 3466
= 184 4600
imp 4601 89
all 4602
imp 4603 89
= 7 4600
imp 4605 89
all 4606
imp 4607 89
* 4585 5
+ 1603 4609
* 4585 1
+ 1068 4611
= 4610 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 119
imp 4608 4620
imp 4604 4621
imp 4599 4622
imp 4596 4623
all 4624
= 971 4585
imp 4626 89
all 4627
imp 4628 89
v n14
= 59 4630
imp 4631 89
all 4632
imp 4633 89
= 1 4585
imp 980 4635
imp 4634 4636
all 4637
imp 4638 89
imp 4629 4639
imp 4640 89
= 3544 1743
* 4630 5
+ 1603 4643
* 4630 1
+ 1068 4645
= 4644 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 119
imp 262 4654
imp 1428 4655
imp 4642 4656
imp 4641 4657
all 4658
all 4659
spec 2403 1564 2446
spec 4660 1531 4661
spec 4625 5 4662
spec 4580 1 4663
mp 4539 4664 2446
mp 4524 4665 2446
mp 4489 4666 2446
mp 4493 4667 2446
+ 1603 142
+ 4669 3467
+ 1068 142
+ 4671 3469
= 4670 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
+ 2356 17
+ 4680 3545
+ 1603 17
+ 4682 3547
= 4681 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
+ 1603 3547
= 4567 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4690 4698
+ 3728 17
+ 4700 4609
+ 626 4611
= 4701 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
+ 3728 4609
+ 127 4611
= 4710 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4709 4718
all 4719
+ 148 4643
+ 626 4645
= 4721 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
+ 142 4643
+ 127 4645
= 4730 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4729 4738
all 4739
all 4740
spec 2408 1564 2446
spec 4741 917 4742
spec 4720 3866 4743
spec 4699 17 4744
+ 2356 501
+ 4746 3545
+ 17 3547
= 4747 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
+ 17 3866
+ 3866 17
+ 1 127
= 128 4758
spec 15 17 2446
spec 4759 3866 4760
+ 17 3545
+ 501 1603
+ 4763 3547
= 4762 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
+ 17 917
+ 917 17
spec 4759 917 4760
+ 1564 3467
+ 4461 3469
= 4775 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
+ 142 1603
+ 4784 3467
= 4785 4420
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
+ 501 2356
+ 4793 3545
+ 1677 3547
= 4794 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
+ 1677 3545
= 4803 4748
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
= 4794 4748
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4810 4817
imp 4802 4818
+ 758 3728
+ 4820 4609
= 4821 4711
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
+ 127 4609
+ 17 4611
= 4829 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
= 4821 4830
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4837 4844
imp 4828 4845
all 4846
+ 127 4643
+ 17 4645
= 4848 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
= 4730 4849
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4856 4863
imp 4738 4864
all 4865
all 4866
spec 693 1564 2446
spec 4867 4772 4868
spec 4847 1386 4869
spec 4819 4756 4870
mp 4792 4871 2446
+ 4763 3545
= 4873 4748
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 4771
+ 17 4609
= 4882 4711
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4837 4889
all 4890
spec 494 1564 2446
spec 4891 4756 4892
spec 4881 1386 4893
mp 4469 4894 2446
mp 4783 4872 4895
subst 4771 4772 4773 4774 4896
subst 4755 4756 4757 4761 4897
mp 4679 4745 4898
mp 4521 4668 4899
mp 119 4513 4900
intro 4901
+ 5 4304
s 4903
+ 4904 1
+ 4304 4304
= 4905 4906
imp 4907 89
all 4908
imp 4909 89
s 18
+ 4911 1
+ 4558 5
= 4912 4913
imp 4914 89
all 4915
imp 4916 89
= 184 4558
imp 4918 89
all 4919
imp 4920 89
imp 4917 4921
spec 2082 1 2446
spec 2081 3446 4923
spec 4922 3446 4924
+ 4558 4558
= 7 4926
imp 4927 89
all 4928
imp 4929 89
+ 1 3446
= 142 1
= 4499 1
+ 1 1531
+ 51 4934
= 1 4903
= 4903 1
+ 51 1531
+ 1 4938
+ 5 246
= 4940 4030
spec 34 1 2446
spec 33 51 4942
spec 4941 1531 4943
= 4903 8
= 4304 1
+ 1531 51
+ 1564 1
+ 1 1564
= 4948 4949
spec 15 1531 2446
spec 4950 51 4951
+ 1564 51
= 1 4953
= 4953 1
+ 1531 0
s 4956
+ 1564 0
s 4958
= 4959 208
add0 1531
law 4961
refl 4957
law 4963
subst 4960 4956 1531 4962 4964
addS 1531 0
law 4966
subst 4955 4957 3446 4965 4967
refl 4947
law 4969
subst 4954 4947 3446 4968 4970
subst 4946 4947 4938 4952 4971
refl 4931
law 4973
subst 4945 3446 4938 4972 4974
subst 4937 4939 4935 4944 4975
subst 4936 4931 4935 4976 4974
+ 4938 1
+ 51 1564
+ 4979 5
= 4980 1
+ 1531 1
+ 51 4982
+ 1564 5
+ 51 4984
= 4985 246
spec 4950 1 4951
refl 4983
law 4988
subst 4986 4982 4934 4987 4989
+ 4979 1
+ 51 4948
= 4991 4992
spec 4032 1531 4033
spec 4993 1 4994
subst 4981 4983 4935 4990 4995
= 4499 13
subst 4997 3446 4938 4972 4505
subst 4933 4978 4935 4996 4998
subst 4933 4935 4931 4977 4999
= 1 4499
subst 5001 3461 127 2446 4505
subst 4932 3461 4931 5000 5002
+ 3446 3446
= 4305 1
+ 1531 1531
+ 51 5006
+ 51 5007
= 1 4906
= 4906 1
+ 4938 4938
+ 4979 4979
= 5012 1
+ 1531 4938
+ 51 5014
+ 1564 4979
+ 51 5016
= 5017 246
+ 1564 246
= 5019 4992
+ 1677 8
+ 1677 1
+ 5 5022
= 5021 5023
all 5024
spec 34 1531 2446
spec 5025 51 5026
spec 5020 1531 5027
refl 5015
law 5029
subst 5018 5014 5007 5028 5030
spec 4993 4938 4994
subst 5013 5015 5008 5031 5032
+ 4938 3446
+ 4979 4304
= 5035 4991
refl 5034
law 5037
subst 5036 3446 4938 4972 5038
+ 1 4304
= 4906 5040
refl 5004
law 5042
subst 5041 3446 4938 4972 5043
subst 5010 5034 5011 5039 5044
subst 5010 5011 5008 5033 5045
subst 5009 5004 5008 5046 5043
* 2744 4938
* 2744 4979
= 5049 1
* 51 4938
+ 5051 5051
* 51 4979
+ 5053 5053
= 5054 1
+ 4938 5051
+ 4979 5053
= 5057 4991
= 5053 1
* 51 1531
+ 905 5060
* 51 1564
+ 905 5062
= 5063 1
+ 51 5060
+ 51 5062
= 5066 246
spec 56 1531 2446
refl 5065
law 5069
subst 5067 5060 1531 5068 5070
+ 1 5062
= 5063 5072
refl 5061
law 5074
subst 5073 905 51 3012 5075
subst 5064 5065 4938 5071 5076
spec 4066 1531 4073
subst 5059 5061 4938 5077 5078
refl 5056
law 5080
subst 5058 5051 4938 5079 5081
+ 1 5053
= 5054 5083
refl 5052
law 5085
subst 5084 5051 4938 5079 5086
subst 5055 5056 5011 5082 5087
spec 3285 4938 3292
subst 5050 5052 5011 5088 5089
subst 5050 5011 5008 5033 5090
* 2744 3446
* 2744 4304
= 5093 3283
refl 5092
law 5095
subst 5094 3446 4938 4972 5096
* 1 4304
= 4305 5098
refl 4265
law 5100
subst 5099 384 2744 2760 5101
subst 5005 5092 5048 5097 5102
subst 5005 5048 5008 5091 5103
subst 5005 5008 5004 5047 5104
subst 3777 4265 5004 5105 2446
subst 4930 127 4931 5003 5106
mp 4910 4925 5107
mp 4493 4902 5108
intro 5109
+ 17 4304
s 5111
+ 5112 1
= 5113 4906
imp 5114 89
all 5115
imp 5116 89
= 2071 4913
imp 5118 89
all 5119
imp 5120 89
imp 5121 4562
+ 142 5
s 5123
+ 5124 1
= 5125 18
imp 5126 89
all 5127
imp 5128 89
imp 5129 3392
all 5130
spec 2082 5 2446
spec 5131 3446 5132
spec 5122 3446 5133
+ 5 3446
+ 5 1531
+ 51 5136
= 1 5111
= 5111 1
+ 5 4938
+ 17 246
+ 51 25
= 5141 5142
+ 127 8
+ 5 128
= 5144 5145
all 5146
spec 34 5 2446
spec 5147 51 5148
spec 5143 1531 5149
= 5111 25
refl 5135
law 5152
subst 5151 3446 4938 4972 5153
subst 5139 5140 5137 5150 5154
subst 5138 5135 5137 5155 5153
+ 4938 5
+ 4979 17
= 5158 1
+ 1531 5
+ 51 5160
+ 1564 17
+ 51 5162
= 5163 246
spec 4950 5 4951
refl 5161
law 5166
subst 5164 5160 5136 5165 5167
spec 4993 5 4994
subst 5159 5161 5137 5168 5169
= 4496 42
subst 5171 3446 4938 4972 4510
subst 4497 5157 5137 5170 5172
subst 4497 5137 5135 5156 5173
subst 4494 4495 5135 5174 4511
subst 3767 4265 5004 5105 2446
subst 4930 142 5135 5175 5176
mp 5117 5134 5177
mp 4489 5110 5178
intro 5179
mp 4469 2446 2446
intro 5181
intro 5182
mp 4471 2446 5183
intro 5184
dne 5185
mp 4469 5180 5186
intro 5187
mp 4460 2446 2446
intro 5189
intro 5190
mp 4471 2446 5191
intro 5192
dne 5193
mp 4460 5188 5194
intro 5195
mp 4472 5196 2446
mp 1845 2446 5197
intro 5198
gen 5199
mp 4474 4485 5200
intro 5201
dne 5202
intro 5203
mp 1688 2446 2446
intro 5205
intro 5206
mp 4393 2446 5207
intro 5208
dne 5209
mp 1688 5204 5210
intro 5211
mp 4389 2446 2446
intro 5213
intro 5214
mp 4393 2446 5215
intro 5216
dne 5217
mp 4389 5212 5218
intro 5219
mp 4394 5220 2446
mp 4459 2446 5221
intro 5222
gen 5223
mp 4396 4458 5224
intro 5225
dne 5226
mp 37 2446 5227
intro 5228
= 7 3446
imp 5230 89
all 5231
imp 5232 89
= 25 1677
imp 5234 89
all 5235
imp 5236 89
= 8 1677
imp 5238 89
all 5239
imp 5240 89
+ 2417 3545
= 5242 4795
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5241 5250
imp 5251 89
imp 5252 89
imp 5237 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
= 143 1564
imp 5262 89
all 5263
imp 5264 89
= 8 1564
imp 5266 89
all 5267
imp 5268 89
+ 3728 1068
+ 5270 3467
= 5271 4420
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5269 5279
imp 5280 89
imp 5281 89
imp 5265 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
spec 5259 17 2446
= 8 1531
imp 5289 89
all 5290
imp 5291 89
+ 2356 1068
+ 5293 1678
= 5294 1681
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5292 5302
imp 5303 89
imp 5304 89
imp 4334 5305
imp 5306 89
spec 5285 1 2446
= 500 6
imp 5309 89
all 5310
imp 5311 89
imp 5312 1477
spec 382 17 2446
spec 5313 1386 5314
mp 4481 5315 2446
mp 4334 2446 5316
spec 381 1386 3114
mp 5233 5318 2446
mp 5292 2446 5319
+ 1621 1680
= 5294 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
+ 3728 1603
+ 5329 3467
+ 4784 3469
= 5330 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
= 4785 3535
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
= 5330 3535
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5345 5352
imp 5338 5353
* 758 758
+ 5355 2356
+ 5356 3545
+ 127 3547
= 5357 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
+ 127 3545
= 5366 4748
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
= 5357 4748
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5373 5380
imp 5365 5381
all 5382
+ 5 3866
+ 142 4609
= 5385 4711
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
= 5385 4830
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 4837 5399
imp 5392 5400
all 5401
all 5402
+ 1068 3866
spec 693 1531 2446
spec 5403 5404 5405
spec 5383 5384 5406
spec 5354 758 5407
+ 2356 1678
+ 127 1680
= 5409 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
+ 3728 3467
+ 142 3469
= 5418 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
+ 4700 3467
+ 148 3469
= 5427 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5426 5435
+ 5355 3545
= 5437 5358
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
+ 5355 17
+ 5445 3545
+ 626 3547
= 5446 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5444 5454
all 5455
+ 148 4609
= 5457 4702
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5392 5464
all 5465
all 5466
spec 1729 1531 2446
spec 5467 1068 5468
spec 5456 5 5469
spec 5436 3866 5470
mp 4481 2446 2446
mp 5417 5471 5472
mp 5328 5408 5473
mp 1688 5474 2446
mp 5301 5320 5475
intro 5476
mp 5304 5317 5477
intro 5478
mp 5307 5308 5479
intro 5480
mp 5287 5288 5481
intro 5482
mp 5261 2446 5483
intro 5484
dne 5485
intro 5486
s 5135
+ 5488 1
= 5489 5004
imp 5490 89
all 5491
imp 5492 89
= 4912 4499
imp 5494 89
all 5495
imp 5496 89
imp 5497 4489
spec 2081 1655 4923
spec 5498 1655 5499
= 7 4906
imp 5501 89
all 5502
imp 5503 89
+ 1 1655
= 4495 1
+ 1 1386
+ 51 5507
= 1 5135
= 5135 1
+ 51 1386
+ 1 5511
spec 4941 1386 4943
= 5135 8
= 3446 1
+ 1386 51
= 4982 4934
spec 15 1386 2446
spec 5517 51 5518
= 1 4947
= 4947 1
+ 1386 0
s 5522
= 4957 208
add0 1386
law 5525
refl 5523
law 5527
subst 5524 5522 1386 5526 5528
addS 1386 0
law 5530
subst 5521 5523 1655 5529 5531
refl 5516
law 5533
subst 5520 5516 1655 5532 5534
subst 5515 5516 5511 5519 5535
refl 5505
law 5537
subst 5514 1655 5511 5536 5538
subst 5510 5512 5508 5513 5539
subst 5509 5505 5508 5540 5538
+ 5511 1
= 5157 1
+ 1386 1
+ 51 5544
= 5161 246
spec 5517 1 5518
refl 5545
law 5548
subst 5546 5544 5507 5547 5549
= 4978 4983
spec 4032 1386 4033
spec 5551 1 5552
subst 5543 5545 5508 5550 5553
= 4495 13
refl 1672
law 5556
subst 5555 1655 5511 5536 5557
subst 5506 5542 5508 5554 5558
subst 5506 5508 5505 5541 5559
= 1 4495
subst 5561 1672 127 2446 5557
subst 4932 1672 5505 5560 5562
+ 1655 1655
= 4265 1
+ 1386 1386
+ 51 5566
+ 51 5567
= 1 5004
= 5004 1
+ 5511 5511
= 5011 1
+ 1386 5511
+ 51 5573
= 5015 246
+ 1531 246
= 5576 4983
+ 1564 8
+ 5 4948
= 5578 5579
all 5580
spec 34 1386 2446
spec 5581 51 5582
spec 5577 1386 5583
refl 5574
law 5585
subst 5575 5573 5567 5584 5586
spec 5551 5511 5552
subst 5572 5574 5568 5587 5588
+ 5511 1655
= 5034 4978
refl 5590
law 5592
subst 5591 1655 5511 5536 5593
= 5004 4931
refl 5564
law 5596
subst 5595 1655 5511 5536 5597
subst 5570 5590 5571 5594 5598
subst 5570 5571 5568 5589 5599
subst 5569 5564 5568 5600 5597
* 2744 5511
= 5048 1
* 51 5511
+ 5604 5604
= 5052 1
+ 5511 5604
= 5056 4978
= 5051 1
* 51 1386
+ 905 5610
= 5061 1
+ 51 5610
= 5065 246
spec 56 1386 2446
refl 5613
law 5616
subst 5614 5610 1386 5615 5617
+ 1 5060
= 5061 5619
refl 5611
law 5621
subst 5620 905 51 3012 5622
subst 5612 5613 5511 5618 5623
spec 4066 1386 4073
subst 5609 5611 5511 5624 5625
refl 5607
law 5627
subst 5608 5604 5511 5626 5628
+ 1 5051
= 5052 5630
refl 5605
law 5632
subst 5631 5604 5511 5626 5633
subst 5606 5607 5571 5629 5634
spec 3285 5511 3292
subst 5603 5605 5571 5635 5636
subst 5603 5571 5568 5589 5637
* 2744 1655
= 5092 3283
refl 5639
law 5641
subst 5640 1655 5511 5536 5642
* 1 3446
= 4265 5644
refl 4236
law 5646
subst 5645 384 2744 2760 5647
subst 5565 5639 5602 5643 5648
subst 5565 5602 5568 5638 5649
subst 5565 5568 5564 5601 5650
subst 3777 4236 5564 5651 2446
subst 5504 127 5505 5563 5652
mp 5493 5500 5653
mp 5233 5487 5654
intro 5655
mp 1688 5656 5210
intro 5657
mp 4389 5658 5218
intro 5659
mp 4394 5660 2446
mp 4459 2446 5661
intro 5662
gen 5663
mp 4396 4458 5664
intro 5665
dne 5666
mp 37 2446 5667
intro 5668
mp 4455 5229 5669
intro 5670
dne 5671
mp 37 2446 5672
intro 5673
imp 3589 89
imp 5675 89
imp 5676 1180
spec 915 5 2446
spec 5677 1920 5678
mp 4455 5679 2446
mp 1676 2446 5680
= 4017 1564
imp 5682 89
all 5683
imp 5684 89
+ 5355 1068
+ 5686 3467
= 5687 4420
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5269 5695
imp 5696 89
imp 5697 89
imp 5685 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
spec 5259 127 2446
= 143 1531
imp 5705 89
all 5706
imp 5707 89
+ 5270 1678
= 5709 1681
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5292 5717
imp 5718 89
imp 5719 89
imp 5708 5720
imp 5721 89
spec 5701 1 2446
= 500 3446
imp 5724 89
all 5725
imp 5726 89
= 1616 6
imp 5728 89
all 5729
imp 5730 89
= 4017 5
imp 5732 89
all 5733
imp 5734 89
imp 5731 5735
spec 382 127 2446
spec 5736 1386 5737
mp 5727 5738 2446
mp 5708 2446 5739
= 5709 5321
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
+ 5355 1603
+ 5748 3467
= 5749 5331
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
= 5749 3535
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5345 5763
imp 5756 5764
* 1386 1386
+ 5766 2356
+ 5767 3545
= 5768 5358
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
= 5768 4748
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5373 5782
imp 5775 5783
all 5784
+ 1603 3866
spec 5403 5786 5405
spec 5785 5384 5787
spec 5765 758 5788
+ 3728 1678
= 5790 5410
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
+ 5355 3467
= 5798 5419
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
+ 5445 3467
= 5806 5428
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5805 5813
+ 5766 3545
= 5815 5358
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
+ 5766 17
+ 5823 3545
= 5824 5447
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5822 5831
all 5832
spec 5467 1603 5468
spec 5833 5 5834
spec 5814 3866 5835
mp 5727 2446 2446
mp 5797 5836 5837
mp 5747 5789 5838
mp 1688 5839 2446
mp 5716 5320 5840
intro 5841
mp 5719 5740 5842
intro 5843
mp 5722 5723 5844
intro 5845
mp 5703 5704 5846
intro 5847
mp 5261 2446 5848
intro 5849
dne 5850
intro 5851
= 127 1
subst 5561 1672 17 2446 5557
subst 5853 1672 5505 5560 5854
subst 3771 4236 5564 5651 2446
subst 5504 17 5505 5855 5856
mp 5493 5500 5857
mp 5233 5852 5858
intro 5859
mp 1690 2446 5207
intro 5861
dne 5862
mp 1688 5860 5863
intro 5864
mp 1673 2446 2446
intro 5866
intro 5867
mp 1690 2446 5868
intro 5869
dne 5870
mp 1673 5865 5871
intro 5872
mp 1691 5873 2446
mp 4459 2446 5874
intro 5875
gen 5876
mp 1693 5681 5877
intro 5878
dne 5879
mp 37 2446 5880
intro 5881
+ 1603 1662
= 4380 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
* 384 758
+ 5891 51
= 1386 5892
= 971 1531
imp 5894 89
all 5895
imp 5896 89
= 59 1564
imp 5898 89
all 5899
imp 5900 89
= 1 1531
imp 980 5902
imp 5901 5903
all 5904
imp 5905 89
imp 5897 5906
imp 5907 89
= 971 1564
imp 5909 89
all 5910
imp 5911 89
= 59 1677
imp 5913 89
all 5914
imp 5915 89
= 1 1564
imp 980 5917
imp 5916 5918
all 5919
imp 5920 89
imp 5912 5921
imp 5922 89
* 384 1386
+ 5924 51
= 1531 5925
+ 1068 1680
= 5790 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 5853
imp 5233 5935
imp 5727 5936
imp 5926 5937
imp 5923 5938
imp 4521 119
imp 4493 5940
imp 4489 5941
imp 4524 5942
imp 4539 5943
all 5944
= 1677 1743
+ 1603 3545
= 5947 4568
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 119
imp 262 5955
imp 1428 5956
imp 5946 5957
imp 4554 5958
all 5959
all 5960
spec 2403 1386 2446
spec 5961 758 5962
spec 5945 17 5963
spec 5939 5 5964
mp 5908 5965 2446
mp 5893 5966 2446
mp 4379 5967 2446
mp 1659 5968 2446
+ 17 1660
= 5970 5883
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
+ 127 1678
= 5978 3452
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
= 5790 3452
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5985 5992
imp 5797 5993
+ 127 3469
= 5798 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
+ 127 3467
= 6003 3535
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
= 5798 3535
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6010 6017
imp 6002 6018
all 6019
+ 142 3545
= 6021 5358
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
= 6021 4748
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 5373 6035
imp 6028 6036
all 6037
all 6038
spec 693 1386 2446
spec 6039 1068 6040
spec 6020 1 6041
spec 5994 917 6042
mp 4379 2446 2446
mp 4387 6043 6044
= 5409 3452
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
+ 17 1678
+ 2356 1680
= 6053 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6052 6061
+ 17 3467
= 6063 5995
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6010 6070
all 6071
spec 494 1386 2446
spec 6072 917 6073
spec 6062 1 6074
mp 1659 2446 2446
mp 1670 6075 6076
mp 5977 6045 6077
mp 5890 5969 6078
mp 37 2446 6079
intro 6080
mp 4455 5882 6081
intro 6082
dne 6083
mp 37 2446 6084
intro 6085
mp 4454 5674 6086
intro 6087
dne 6088
intro 6089
mp 1695 2446 2446
intro 6091
intro 6092
mp 1697 2446 6093
intro 6094
dne 6095
mp 1695 6090 6096
intro 6097
mp 1671 2446 2446
intro 6099
intro 6100
mp 1697 2446 6101
intro 6102
dne 6103
mp 1671 6098 6104
intro 6105
mp 1698 2446 2446
intro 6107
intro 6108
mp 1700 2446 6109
intro 6110
dne 6111
mp 1698 6106 6112
intro 6113
mp 1654 2446 2446
intro 6115
intro 6116
mp 1700 2446 6117
intro 6118
dne 6119
mp 1654 6114 6120
intro 6121
= 7 1268
imp 6123 89
all 6124
imp 6125 89
* 1 1268
+ 6127 5
= 758 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
imp 4481 6052
imp 4460 4428
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 4477 6141
imp 6142 89
imp 6136 6143
imp 6144 89
imp 6145 89
imp 2015 6146
imp 6147 89
imp 6135 6148
imp 4269 6149
imp 4489 3542
= 4498 17
imp 6152 89
all 6153
imp 6154 89
= 3546 4795
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6152 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6155 6168
imp 6169 89
imp 6151 6170
imp 6171 89
imp 6172 89
imp 3533 6173
imp 6174 89
imp 1395 6175
imp 4313 6176
all 6177
spec 6178 5 2446
spec 6150 1 6179
mp 4244 6180 2446
mp 1584 6181 2446
mp 1701 6122 6182
intro 6183
mp 4398 2446 2446
intro 6185
intro 6186
mp 4400 2446 6187
intro 6188
dne 6189
mp 4398 6184 6190
intro 6191
mp 4388 2446 2446
intro 6193
intro 6194
mp 4400 2446 6195
intro 6196
dne 6197
mp 4388 6192 6198
intro 6199
mp 4401 2446 2446
intro 6201
intro 6202
mp 4403 2446 6203
intro 6204
dne 6205
mp 4401 6200 6206
intro 6207
mp 4403 2446 6117
intro 6209
dne 6210
mp 1654 6208 6211
intro 6212
= 500 4265
imp 6214 89
all 6215
imp 6216 89
* 499 501
s 6218
= 7 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 5
= 758 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
imp 5727 5992
= 3461 142
imp 6234 89
all 6235
imp 6236 89
imp 6234 4428
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6237 6242
imp 6243 89
imp 6233 6244
imp 6245 89
imp 6246 89
imp 2015 6247
imp 6248 89
imp 6232 6249
imp 6217 6250
spec 6178 17 2446
spec 6251 1 6252
mp 4240 6253 2446
mp 1466 6254 2446
mp 4404 6213 6255
intro 6256
intro 6257
intro 6258
intro 6259
gen 6260
gen 6261
gen 6262
mp 4249 4453 6263
mp 3951 4235 6264
mp 3944 3945 6265
mp 89 2446 6266
intro 6267
gen 6268
mp 3371 2446 6269
intro 6270
dne 6271
mp 89 2446 6272
intro 6273
gen 6274
mp 3374 3940 6275
intro 6276
dne 6277
intro 6278
dne 6279
intro 6280
intro 6281
intro 6282
gen 6283
gen 6284
gen 6285
mp 2443 3320 6286
intro 6287
+ 758 1604
= 6289 2462
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
* 758 17
+ 501 6297
= 6298 762
imp 6299 89
all 6300
imp 6301 89
spec 6294 5 2446
spec 6300 1 2446
+ 17 604
+ 17 605
= 6305 6306
+ 1 6298
+ 1 3020
= 6308 6309
= 6298 3020
imp 6310 6311
* 1386 127
+ 758 6313
+ 1 6314
= 6315 13
= 6314 5
imp 6316 6317
all 6318
spec 46 604 2446
spec 6319 605 6320
spec 6312 17 6321
+ 127 6298
= 6323 1
+ 501 127
+ 6325 6297
= 6326 1
+ 142 127
+ 6328 759
= 6329 1
* 1 501
+ 6331 594
+ 127 3020
= 1 6333
= 6333 1
+ 6331 127
+ 17 6336
* 5 758
+ 6338 1
+ 127 6339
+ 6338 128
= 6340 6341
+ 142 8
+ 5 143
= 6343 6344
all 6345
spec 34 17 2446
spec 6346 6331 6347
spec 6342 127 6348
= 6333 128
= 3020 1
+ 127 6331
spec 4094 6331 4095
= 3020 143
* 1 758
= 761 6355
spec 66 501 2446
spec 6356 1 6357
refl 605
law 6359
subst 6354 595 6331 6358 6360
subst 6351 6352 6336 6353 6361
refl 6306
law 6363
subst 6350 605 6336 6362 6364
subst 6335 6337 6332 6349 6365
subst 6334 6306 6332 6366 6364
+ 594 6331
+ 127 142
+ 6369 6338
= 6370 1
+ 17 6352
+ 142 6338
+ 127 6373
= 6374 128
refl 6372
law 6376
subst 6375 6352 6336 6353 6377
+ 6369 1
+ 127 143
= 6379 6380
+ 5123 1
= 6382 6343
all 6383
spec 23 17 2446
spec 6384 127 6385
spec 6381 6331 6386
subst 6371 6372 6337 6378 6387
subst 6371 6337 6332 6349 6388
+ 6369 759
= 6390 6379
refl 596
law 6392
subst 6391 595 6331 6358 6393
+ 1 759
= 6329 6395
spec 4094 17 4095
refl 1718
law 6398
subst 6396 626 594 6397 6399
subst 6330 596 6368 6394 6400
subst 6330 6368 6332 6389 6401
subst 6330 6332 6306 6367 6402
subst 6327 1718 6306 6403 2446
* 5 501
+ 6405 591
= 1 6326
+ 591 6405
+ 127 501
* 17 758
+ 6409 6410
= 6411 1
+ 6405 142
+ 17 6413
+ 6410 1
+ 127 6415
+ 6410 128
= 6416 6417
spec 6346 6405 6347
spec 6418 142 6419
+ 142 6405
+ 17 6421
+ 501 6410
+ 127 6423
= 6424 128
+ 1 501
= 4017 6426
spec 15 142 2446
spec 6427 6405 6428
refl 6422
law 6430
subst 6425 6421 6413 6429 6431
+ 6409 1
+ 127 4017
= 6433 6434
spec 6384 142 6385
spec 6435 6405 6436
subst 6412 6422 6414 6432 6437
subst 6412 6414 6406 6420 6438
+ 6409 6297
= 6440 6433
spec 6356 5 6357
refl 593
law 6443
subst 6441 592 6405 6442 6444
+ 1 6297
= 6326 6446
spec 6427 17 6428
refl 1717
law 6449
subst 6447 148 591 6448 6450
subst 6327 593 6408 6445 6451
subst 6327 6408 6406 6439 6452
subst 6407 1717 6406 6453 6450
= 6323 128
= 6298 1
= 6298 4017
refl 604
law 6458
subst 6457 592 6405 6442 6459
subst 6456 6421 6413 6429 6460
refl 6305
law 6462
subst 6455 604 6413 6461 6463
subst 6324 6414 6406 6420 6464
subst 6324 6406 1717 6454 6465
subst 6324 1717 6306 6404 6466
mp 6307 6322 6467
mp 606 6304 6468
intro 6469
mp 6302 6303 6470
intro 6471
mp 6296 2446 6472
intro 6473
gen 6474
mp 1721 2446 6475
intro 6476
dne 6477
mp 769 2446 6478
intro 6479
gen 6480
mp 1724 2446 6481
intro 6482
dne 6483
intro 6484
gen 6485
gen 6486
gen 6487
gen 6488
mp 2409 6288 6489
intro 6490
imp 1184 1180
spec 221 5 2446
spec 6492 1 6493
mp 215 6494 2446
+ 2356 761
= 3380 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
+ 3728 1606
= 3597 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 1888
imp 1260 6512
imp 506 6513
imp 3596 6514
imp 3644 6515
imp 2657 6516
= 971 1386
imp 6518 89
all 6519
imp 6520 89
= 59 1531
imp 6522 89
all 6523
imp 6524 89
imp 980 1815
imp 6525 6526
all 6527
imp 6528 89
imp 6521 6529
imp 6530 89
+ 1603 1624
= 3729 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 542
imp 133 6540
imp 1928 6541
imp 3727 6542
imp 3667 6543
imp 6531 6544
all 6545
imp 5890 37
imp 120 6547
imp 1659 6548
imp 4379 6549
imp 5893 6550
imp 5908 6551
all 6552
all 6553
= 1531 2350
+ 1603 1680
= 5409 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 37
imp 120 6564
imp 2355 6565
imp 2052 6566
imp 6555 6567
imp 5923 6568
all 6569
all 6570
all 6571
spec 2375 142 2446
spec 6572 127 6573
spec 6554 5 6574
spec 6546 17 6575
spec 6517 1 6576
mp 2348 6577 2446
mp 2351 6578 2446
mp 2355 6579 2446
mp 2052 6580 2446
mp 216 6581 2446
+ 3728 1604
= 6583 1607
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
= 2993 6504
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6590 6597
spec 3057 1068 3058
spec 6598 917 6599
mp 2365 6600 2446
mp 6503 6582 6601
subst 358 5 17 6602 4502
mp 37 2446 6603
intro 6604
gen 6605
mp 218 6495 6606
intro 6607
dne 6608
mp 119 2446 6609
intro 6610
+ 2356 1606
= 6583 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 4459
imp 129 6620
imp 3596 6621
imp 506 6622
imp 3644 6623
imp 2657 6624
= 1616 1920
imp 6626 89
all 6627
imp 6628 89
+ 5355 1622
= 6630 6532
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
= 142 5
imp 6637 6638
imp 1474 6639
imp 1928 6640
imp 6629 6641
imp 3667 6642
imp 6531 6643
all 6644
spec 6554 17 6574
spec 6645 5 6646
spec 6625 1 6647
mp 2348 6648 2446
mp 2351 6649 2446
mp 2052 6650 2446
mp 2355 6651 2446
mp 120 6652 2446
mp 2365 6653 2446
mp 37 2446 6654
intro 6655
gen 6656
mp 122 2446 6657
intro 6658
dne 6659
mp 119 2446 6660
intro 6661
mp 215 6611 6662
intro 6663
dne 6664
intro 6665
intro 6666
intro 6667
intro 6668
intro 6669
gen 6670
gen 6671
gen 6672
gen 6673
mp 2404 6491 6674
intro 6675
imp 37 89
* 5 626
= 595 6678
imp 6679 89
all 6680
imp 6681 89
= 595 626
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
= 595 5
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
= 761 17
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
= 761 5
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
= 761 69
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6702 6707
imp 6697 6708
imp 2657 6709
= 1606 17
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
= 1606 5
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
= 1606 69
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6720 6725
imp 6715 6726
imp 6531 6727
all 6728
spec 2325 142 2446
spec 6729 1 6730
spec 6710 18 6731
mp 2348 6732 2446
spec 196 1 2446
+ 758 1
= 6735 5
imp 6736 89
all 6737
imp 6738 89
imp 6739 201
imp 1524 6740
imp 123 5675
imp 2079 6742
all 6743
spec 140 208 2446
spec 6744 142 6745
spec 6741 1 6746
s 626
+ 6748 1
= 6749 501
imp 6750 89
all 6751
imp 6752 89
= 7 6748
imp 6754 89
all 6755
imp 6756 89
s 6328
= 184 6758
imp 6759 89
all 6760
imp 6761 89
+ 6758 1
= 6763 5
imp 6764 89
all 6765
imp 6766 89
imp 6767 201
imp 6762 6768
spec 6744 4911 6745
spec 6769 142 6770
= 8 626
imp 6772 89
all 6773
imp 6774 89
spec 190 1 2446
spec 189 18 6776
= 174 626
imp 6778 89
all 6779
imp 6780 89
= 8 150
imp 6782 89
all 6783
imp 6784 89
= 25 148
imp 6786 89
all 6787
imp 6788 89
= 149 5
imp 6790 89
all 6791
imp 6792 89
imp 6793 123
imp 6789 6794
spec 140 1 2446
spec 139 25 6796
spec 6795 18 6797
= 42 25
spec 6783 17 2446
= 1 150
spec 4759 1 4760
refl 25
law 6803
subst 6801 25 42 6802 6804
mp 6799 6800 6805
intro 6806
mp 6785 6798 6807
= 8 6328
imp 6809 89
all 6810
imp 6811 89
subst 6801 25 5 2446 6804
+ 5 17
= 6814 18
= 25 626
imp 6816 89
spec 6817 17 2446
= 1 626
spec 4759 5 4760
refl 18
law 6821
subst 6819 18 6814 6820 6822
mp 6815 6818 6823
intro 6824
subst 6812 5 25 6813 6825
mp 6781 6808 6826
mp 6775 6777 6827
mp 6757 6771 6828
+ 258 127
+ 499 142
= 6831 1
= 1 3643
subst 6833 2350 3996 4221 4219
+ 4000 127
spec 4028 127 4034
= 6831 4093
refl 6830
law 6838
subst 6837 258 4000 4116 6839
subst 6832 6835 3996 6836 6840
subst 6832 3996 2350 6834 6841
subst 6832 2350 142 3984 6842
+ 502 5
= 6763 6844
imp 6845 89
all 6846
imp 6847 89
imp 136 6848
imp 506 6849
+ 501 17
s 6851
+ 6852 1
+ 1920 5
= 6853 6854
imp 6855 89
all 6856
imp 6857 89
imp 123 6858
imp 6629 6859
all 6860
= 3339 127
imp 6862 89
all 6863
imp 6864 89
+ 758 17
s 6866
+ 6867 1
= 6868 150
imp 6869 89
all 6870
imp 6871 89
imp 123 6872
imp 6865 6873
all 6874
all 6875
spec 2337 17 2446
spec 6876 258 6877
spec 6861 5 6878
spec 6850 127 6879
mp 2052 6880 2446
= 522 6
imp 6882 89
all 6883
imp 6884 89
imp 6885 136
spec 382 5 2446
spec 6886 127 6887
mp 2355 6888 2446
mp 1871 6881 6889
subst 6767 6830 142 6843 6890
mp 6753 6829 6891
mp 536 6747 6892
imp 207 6739
imp 6701 6894
spec 589 142 2446
spec 6895 1 6896
mp 6691 6897 2446
= 127 128
refl 1
law 6900
subst 386 1 0 2446 6901
= 1 4100
+ 17 0
add0 17
law 6905
refl 6904
law 6907
subst 6903 6904 17 6906 6908
subst 6899 0 1 6902 6909
subst 5853 25 5 2446 6910
mp 37 2446 6911
intro 6912
mp 207 6898 6913
mp 5735 6893 6914
mp 195 6734 6915
intro 6916
mp 6692 6733 6917
= 6749 626
imp 6919 89
all 6920
imp 6921 89
spec 196 18 2446
= 4017 626
imp 6924 89
all 6925
imp 6926 89
= 6763 758
imp 6928 89
all 6929
imp 6930 89
imp 6739 6767
imp 6931 6932
+ 501 142
s 6934
+ 6935 1
= 6936 17
imp 6937 89
all 6938
imp 6939 89
= 6936 5
imp 6941 89
all 6942
imp 6943 89
imp 123 6944
imp 6940 6945
all 6946
spec 140 4911 2446
spec 6947 142 6948
spec 6933 18 6949
mp 6753 6950 6891
= 18 0
imp 6952 89
spec 6895 18 6896
mp 6686 6954 2446
spec 228 0 3112
+ 626 1
= 6957 0
imp 6958 89
all 6959
imp 6960 89
= 25 6328
imp 6962 89
all 6963
imp 6964 89
+ 6328 1
= 6966 5
imp 6967 89
all 6968
imp 6969 89
imp 6970 123
imp 6965 6971
spec 139 18 6796
spec 6972 0 6973
mp 6775 6974 6827
= 626 1
imp 6976 6970
spec 125 18 2446
spec 6977 0 6978
mp 6952 6979 2446
mp 6961 6975 6980
mp 431 6956 6981
mp 112 6982 3124
mp 206 6913 6983
intro 6984
mp 6953 6955 6985
mp 6927 6951 6986
mp 6922 6923 6987
intro 6988
mp 6687 6918 6989
* 17 6328
+ 6991 759
+ 0 761
= 6992 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
+ 0 1606
= 2993 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 6701
* 1 18
spec 470 142 2446
spec 7009 7010 7011
+ 0 759
+ 6991 761
= 7013 7014
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
+ 0 1604
= 7022 1607
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 7008
spec 3057 0 3058
spec 7030 7010 7031
+ 2356 0
+ 7033 759
+ 2356 6991
+ 7035 761
= 7034 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
+ 6904 1604
* 127 6934
+ 17 7045
+ 7046 1606
= 7044 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
+ 7045 1606
= 7022 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7054 7062
+ 6904 1622
+ 594 1624
= 7064 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
+ 0 1622
= 7073 3048
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7072 7080
all 7081
+ 591 1660
+ 594 1662
= 7083 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
+ 142 1660
+ 127 1662
= 7092 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7091 7100
all 7101
all 7102
spec 616 142 2446
spec 7103 0 7104
spec 7082 7010 7105
spec 7063 1068 7106
+ 3728 0
+ 7108 1604
= 7109 1607
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
+ 1068 7010
= 1068 1
* 25 25
* 150 150
= 7120 1
+ 17 25
* 1 7122
+ 1068 7123
* 5 128
+ 1603 7125
+ 1603 6678
= 7126 7127
refl 7117
law 7129
subst 7128 5 25 6813 7130
* 1 17
+ 7132 1068
+ 7132 7133
+ 3866 7134
+ 127 150
* 5 7136
+ 1603 7137
= 1 7138
= 7138 1
+ 7132 7132
+ 3866 7141
+ 1068 7142
* 5 127
+ 7144 7144
+ 917 7145
+ 1603 7146
= 7147 1
+ 1068 7141
+ 3866 7149
+ 1603 7145
+ 917 7151
= 7152 926
= 7151 1
+ 1068 7132
+ 7132 7155
+ 1603 7144
+ 7144 7157
+ 7144 1
= 7158 7159
+ 1603 1
+ 1 1603
= 7161 7162
spec 15 1068 2446
spec 7163 7132 7164
refl 7156
law 7166
subst 7160 7155 7133 7165 7167
+ 1603 7159
+ 7144 7161
= 7169 7170
+ 2356 8
+ 2356 1
+ 5 7173
= 7172 7174
all 7175
spec 34 1068 2446
spec 7176 7132 7177
spec 7171 7132 7178
subst 7154 7156 7134 7168 7179
refl 7150
law 7181
subst 7153 7149 7134 7180 7182
+ 1603 926
+ 917 7161
= 7184 7185
spec 7176 3866 7177
spec 7186 7141 7187
subst 7148 7150 7135 7183 7188
= 7138 7161
= 7137 1
+ 17 17
+ 1 7192
* 1 7193
+ 5 3995
* 5 7195
= 7196 1
* 1 7192
+ 3866 7198
* 5 3995
+ 917 7200
= 7201 926
+ 7144 59
= 7125 7203
spec 74 1 2446
spec 73 17 7205
spec 7204 17 7206
refl 7199
law 7208
subst 7202 7198 7141 7207 7209
* 5 8
+ 917 59
= 7211 7212
spec 73 1 7205
spec 7213 7192 7214
subst 7197 7199 7142 7210 7215
= 7137 59
= 7136 1
+ 17 42
spec 6346 1 6347
spec 5146 17 7220
= 7136 128
refl 7122
law 7223
subst 7222 25 42 6802 7224
subst 7218 7219 7193 7221 7225
refl 7123
law 7227
subst 7217 7122 7193 7226 7228
subst 7191 7194 7142 7216 7229
refl 7124
law 7231
subst 7190 7123 7142 7230 7232
subst 7140 7143 7135 7189 7233
subst 7139 7124 7135 7234 7232
* 42 42
* 653 653
= 7237 1
+ 3866 7132
+ 7239 7133
+ 917 7144
+ 7241 1
+ 917 7159
= 7242 7243
+ 1068 5
+ 7245 1
+ 1068 8
= 7246 7247
all 7248
spec 23 3866 2446
spec 7249 7132 7250
spec 7244 7133 7251
* 1 42
* 17 42
+ 7253 7254
* 5 653
* 127 653
+ 7256 7257
= 7258 1
+ 7239 7254
+ 7241 7257
= 7261 7242
= 7257 1
+ 70 1068
+ 163 1603
= 7265 7162
* 1 127
= 340 7267
spec 66 17 2446
spec 7268 1 7269
refl 7264
law 7271
subst 7266 70 7132 7270 7272
* 127 8
+ 163 340
= 7274 7275
* 142 8
+ 472 474
= 7277 7278
all 7279
spec 74 17 2446
spec 7280 1 7281
spec 7276 17 7282
subst 7263 7264 7133 7273 7283
refl 7260
law 7285
subst 7262 7254 7133 7284 7286
+ 1 7257
= 7258 7288
spec 7213 17 7214
refl 7255
law 7291
subst 7289 7253 7239 7290 7292
subst 7259 7260 7240 7287 7293
* 653 1
+ 59 340
= 7295 7296
spec 80 1 2446
spec 79 17 7298
spec 7297 42 7299
subst 7238 7255 7240 7294 7300
subst 7238 7240 7135 7252 7301
* 42 25
* 653 150
= 7304 7295
refl 7303
law 7306
subst 7305 25 42 6802 7307
* 1 150
= 7120 7309
refl 7119
law 7311
subst 7310 25 42 6802 7312
subst 7121 7303 7236 7308 7313
subst 7121 7236 7135 7302 7314
subst 7121 7135 7124 7235 7315
subst 7121 7124 7117 7131 7316
= 3866 7120
subst 358 5 25 6813 4502
subst 7318 25 5 7319 7312
subst 7118 7119 7117 7317 7320
= 2993 6612
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
+ 1068 0
+ 1603 0
= 1 7330
add0 1068
law 7332
refl 7329
law 7334
subst 7331 7329 1068 7333 7335
subst 7328 1068 7329 7336 2446
subst 7116 917 7117 7321 7337
mp 7043 7107 7338
mp 7021 7032 7339
mp 7000 7012 7340
mp 6682 6990 7341
intro 7342
dne 7343
mp 37 2446 7344
intro 7345
mp 37 2446 2446
intro 7347
mp 6677 7346 7348
intro 7349
dne 7350
intro 7351
intro 7352
intro 7353
intro 7354
intro 7355
intro 7356
gen 7357
gen 7358
gen 7359
gen 7360
gen 7361
mp 2376 6676 7362
intro 7363
+ 499 17
+ 7365 1
= 7366 150
imp 7367 89
all 7368
imp 7369 89
= 2328 7365
imp 7371 89
all 7372
imp 7373 89
s 6325
+ 7375 1
+ 502 127
= 7376 7377
imp 7378 89
all 7379
imp 7380 89
+ 7377 1
= 7382 5
imp 7383 89
all 7384
imp 7385 89
= 7376 5
imp 7387 89
all 7388
imp 7389 89
imp 7386 7390
imp 7381 7391
+ 758 142
s 7393
+ 7394 1
= 7395 17
imp 7396 89
all 7397
imp 7398 89
= 7395 5
imp 7400 89
all 7401
imp 7402 89
imp 123 7403
imp 7399 7404
all 7405
+ 258 5
spec 140 2070 2446
spec 7406 7407 7408
spec 7392 25 7409
= 2070 7407
= 2327 1
imp 7412 7390
spec 125 2070 2446
spec 7413 7407 7414
= 1 7365
s 143
= 500 7417
spec 11 127 2446
spec 7418 5 7419
refl 7407
law 7421
subst 7416 7407 2070 7420 7422
mp 7411 7415 7423
mp 7374 7410 7424
= 1616 142
imp 7426 89
all 7427
imp 7428 89
= 7382 5123
imp 7430 89
all 7431
imp 7432 89
imp 136 7433
imp 7429 7434
= 3339 501
imp 7436 89
all 7437
imp 7438 89
+ 1920 17
+ 7440 1
= 7441 1351
imp 7442 89
all 7443
imp 7444 89
imp 123 7445
imp 7439 7446
all 7447
+ 1655 17
+ 7449 1
= 7450 150
imp 7451 89
all 7452
imp 7453 89
imp 123 7454
imp 4392 7455
all 7456
all 7457
spec 159 258 2446
spec 7458 17 7459
spec 7448 5 7460
spec 7435 1 7461
mp 1005 7462 2446
mp 123 7463 2446
mp 7370 7425 7464
intro 7465
intro 7466
gen 7467
gen 7468
gen 7469
gen 7470
mp 2338 7364 7471
intro 7472
imp 1172 445
imp 445 1172
imp 7475 89
imp 7474 7476
imp 1369 2280
all 7478
imp 1256 409
imp 979 7480
all 7481
= 59 161
imp 7483 89
all 7484
imp 7485 89
imp 7486 979
imp 979 7486
imp 7488 89
imp 7487 7489
imp 7490 89
imp 7482 7491
all 7492
spec 2306 5 2446
spec 7493 1 7494
spec 2304 17 7495
mp 2383 2446 2446
intro 7497
intro 7498
mp 2385 2446 7499
intro 7500
dne 7501
spec 2382 1 7502
mp 1369 7503 2446
mp 980 7504 2446
subst 1369 1 127 7505 2446
mp 2119 2446 7506
intro 7507
dne 7508
intro 7509
intro 7510
gen 7511
mp 7479 7496 7512
mp 7474 2446 2446
intro 7514
intro 7515
mp 7477 7513 7516
intro 7517
dne 7518
mp 1172 7519 2446
mp 445 2446 7520
intro 7521
intro 7522
intro 7523
intro 7524
gen 7525
gen 7526
gen 7527
mp 2326 7473 7528
intro 7529
imp 2245 979
imp 979 2245
imp 7532 89
imp 7531 7533
* 127 142
= 59 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 1107
imp 1107 7539
imp 7541 89
imp 7540 7542
imp 7543 89
imp 7482 7544
imp 7486 1369
imp 1369 7486
imp 7547 89
imp 7546 7548
imp 7549 89
imp 2282 7550
all 7551
spec 2294 5 2446
spec 7552 17 7553
spec 7545 1 7554
mp 2298 7555 2446
mp 7531 2446 2446
intro 7557
intro 7558
mp 7534 7556 7559
intro 7560
dne 7561
* 5 17
spec 7268 5 7269
subst 468 69 7563 7564 2446
mp 2245 7562 7565
intro 7566
mp 2299 2446 7567
= 1 306
refl 69
law 7570
subst 7569 69 7563 7564 7571
= 70 163
imp 7573 89
all 7574
imp 7575 89
imp 818 7576
spec 1175 1 2446
spec 1174 5 7578
spec 7577 17 7579
mp 979 7580 2446
subst 468 7563 69 7572 7581
intro 7582
mp 2300 7568 7583
intro 7584
intro 7585
gen 7586
gen 7587
gen 7588
mp 2307 7530 7589
intro 7590
* 17 51
spec 53 17 2446
= 59 163
imp 7594 89
all 7595
imp 7596 89
imp 1107 2267
imp 979 7598
all 7599
imp 7600 89
imp 2263 7601
imp 7602 89
imp 7603 89
imp 97 7604
imp 7605 89
= 55 127
imp 7607 89
all 7608
imp 7609 89
imp 1369 2267
imp 1107 7611
all 7612
imp 7613 89
imp 7610 7614
imp 7615 89
imp 7616 89
imp 2263 7617
imp 7618 89
= 59 527
imp 7620 89
all 7621
imp 7622 89
* 142 51
= 59 7624
imp 7625 89
all 7626
imp 7627 89
imp 7623 7628
imp 7486 7629
imp 7619 7630
= 55 142
imp 7632 89
all 7633
imp 7634 89
imp 1256 2267
imp 1369 7636
all 7637
imp 7638 89
imp 7635 7639
imp 7640 89
imp 7641 89
imp 7610 7642
imp 7643 89
= 59 7592
imp 7645 89
all 7646
imp 7647 89
imp 2240 7648
imp 2245 7649
imp 7644 7650
all 7651
imp 2221 1369
imp 1256 7653
all 7654
imp 7655 89
imp 2213 7656
imp 7657 89
imp 7658 89
imp 2217 7659
imp 7660 89
imp 2235 2245
imp 2240 7662
imp 7661 7663
all 7664
all 7665
spec 2252 1 2446
spec 2251 5 7667
spec 7666 51 7668
spec 7652 17 7669
spec 7631 1 7670
spec 2278 1 2446
spec 2277 5 7672
mp 2282 7673 2446
mp 7606 7671 7674
= 7132 70
spec 7595 17 2446
= 1 163
refl 70
law 7679
subst 7678 70 7132 7270 7680
mp 7676 7677 7681
intro 7682
mp 7597 7675 7683
mp 2286 7684 2446
subst 468 7592 17 7593 7685
intro 7686
mp 2287 2446 7687
= 70 142
imp 7689 89
all 7690
imp 7691 89
= 70 472
imp 7693 89
all 7694
imp 7695 89
imp 7692 7696
spec 1174 17 7578
spec 7697 5 7698
mp 1107 7699 2446
intro 7700
mp 2288 7688 7701
intro 7702
intro 7703
gen 7704
gen 7705
gen 7706
mp 2295 7591 7707
intro 7708
spec 97 5 2446
mp 2263 2446 7710
spec 97 1 2446
mp 97 2446 7712
spec 2255 1 2446
spec 2254 51 7714
spec 7478 1 2446
mp 1107 7716 2446
mp 979 7717 2446
mp 409 7715 7718
intro 7719
intro 7720
gen 7721
mp 2270 7713 7722
intro 7723
mp 2273 7711 7724
intro 7725
intro 7726
gen 7727
gen 7728
mp 2279 7709 7729
intro 7730
spec 92 5 2446
subst 445 5 1 2446 7732
intro 7733
gen 7734
gen 7735
mp 2256 7731 7736
intro 7737
* 127 758
= 59 7739
imp 7740 89
all 7741
imp 7742 89
* 127 501
= 59 7744
imp 7745 89
all 7746
imp 7747 89
* 142 1386
= 59 7749
imp 7750 89
all 7751
imp 7752 89
* 142 758
= 59 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 979
imp 7753 7759
all 7760
imp 7761 89
imp 7748 7762
imp 7763 89
imp 7764 89
imp 7743 7765
imp 7766 89
imp 7767 89
all 7768
* 501 1531
= 59 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 2094
all 7775
imp 7776 89
imp 979 7777
imp 7778 89
imp 7779 89
imp 7753 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
* 5 142
spec 2188 7786 2446
spec 7785 7144 7787
= 70 7535
imp 7789 89
all 7790
imp 7791 89
= 340 7744
imp 7793 89
all 7794
imp 7795 89
= 340 7739
imp 7797 89
all 7798
imp 7799 89
mp 7764 2446 2446
intro 7801
intro 7802
mp 7766 2446 7803
intro 7804
dne 7805
mp 7761 2446 2446
intro 7807
intro 7808
mp 7763 7806 7809
intro 7810
dne 7811
spec 7760 17 7812
= 2231 2231
spec 7798 501 2446
refl 2231
law 7816
mp 7814 7815 7817
intro 7818
mp 7800 7813 7819
= 2236 2236
spec 7794 142 2446
refl 2236
law 7823
mp 7821 7822 7824
intro 7825
mp 7796 7820 7826
* 142 501
= 340 7828
imp 7829 89
all 7830
imp 7831 89
= 70 7828
imp 7833 89
all 7834
imp 7835 89
= 474 5
imp 7837 89
all 7838
imp 7839 89
imp 445 7840
imp 2119 7841
= 595 17
imp 7843 89
all 7844
imp 7845 89
imp 468 6691
imp 7846 7847
all 7848
spec 2193 17 2446
spec 7849 5 7850
spec 7842 7535 7851
= 340 7754
imp 7853 89
all 7854
imp 7855 89
= 340 7749
imp 7857 89
all 7858
imp 7859 89
* 501 1386
= 59 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 1107
imp 7774 7866
= 70 7754
imp 7868 89
all 7869
imp 7870 89
all 7867
imp 7872 89
imp 7871 7873
= 70 7749
imp 7875 89
all 7876
imp 7877 89
imp 7874 89
imp 7879 89
imp 7878 7880
mp 7879 2446 2446
intro 7882
intro 7883
mp 7881 2446 7884
intro 7885
dne 7886
mp 7872 2446 2446
intro 7888
intro 7889
mp 7874 7887 7890
intro 7891
dne 7892
spec 7867 17 7893
mp 7860 7894 2446
mp 7856 7895 2446
mp 437 7852 7896
* 501 758
= 59 7898
imp 7899 89
all 7900
imp 7901 89
* 501 17
* 7903 1
= 7904 592
imp 7905 89
all 7906
imp 7907 89
imp 468 7908
* 6297 1
= 7910 759
imp 7911 89
all 7912
imp 7913 89
imp 468 7914
all 7915
spec 2202 127 2446
spec 7916 1 7917
spec 7909 142 7918
imp 2650 2221
imp 6525 7920
= 595 758
imp 7922 89
all 7923
imp 7924 89
all 7921
imp 7926 89
imp 7925 7927
= 595 1386
imp 7929 89
all 7930
imp 7931 89
imp 7928 89
imp 7933 89
imp 7932 7934
mp 7933 2446 2446
intro 7936
intro 7937
mp 7935 2446 7938
intro 7939
dne 7940
mp 7926 2446 2446
intro 7942
intro 7943
mp 7928 7941 7944
intro 7945
dne 7946
spec 7921 1 7947
* 472 1
= 7949 7749
imp 7950 89
all 7951
imp 7952 89
imp 2149 89
imp 722 89
imp 7908 468
imp 7955 7956
= 501 0
imp 7958 89
imp 7914 468
imp 7959 7960
all 7961
spec 2208 127 2446
spec 7962 1 7963
spec 7957 758 7964
mp 7954 7965 2446
= 1 472
refl 340
law 7968
subst 7967 340 5 2446 7969
mp 7878 2446 2446
intro 7971
intro 7972
mp 7881 2446 7973
intro 7974
dne 7975
subst 7774 5 340 7970 7976
mp 7953 7966 7977
mp 2650 7948 7978
= 7949 7754
imp 7980 89
all 7981
imp 7982 89
spec 7957 501 7964
mp 7954 7984 2446
mp 7871 2446 2446
intro 7986
intro 7987
mp 7874 7887 7988
intro 7989
dne 7990
subst 7865 5 340 7970 7991
mp 7983 7985 7992
mp 2221 7979 7993
mp 1256 7919 7994
subst 7902 340 5 2446 7995
mp 7836 7897 7996
mp 7832 2446 7997
intro 7998
gen 7999
mp 444 7827 8000
intro 8001
dne 8002
mp 7792 2446 8003
intro 8004
gen 8005
mp 7769 7788 8006
intro 8007
dne 8008
mp 2245 2446 8009
intro 8010
= 1 2241
= 7267 0
subst 358 5 0 2446 4502
spec 49 17 2446
subst 8013 0 5 8014 8015
refl 7563
law 8017
subst 8012 7563 0 8016 8018
spec 102 1 2446
subst 468 0 7563 8019 8020
mp 2245 2446 8021
intro 8022
mp 1051 8011 8023
intro 8024
dne 8025
intro 8026
intro 8027
intro 8028
gen 8029
gen 8030
gen 8031
gen 8032
gen 8033
mp 2253 7738 8034
intro 8035
spec 435 1 2446
= 142 208
imp 8038 89
all 8039
spec 213 127 2446
mp 7954 8041 2446
= 163 17
* 163 208
= 8044 235
* 161 208
* 127 208
= 8046 8047
= 161 127
imp 8048 8049
* 501 127
* 8051 208
= 8052 236
= 8051 5
imp 8053 8054
all 8055
spec 244 163 2446
spec 8056 17 8057
spec 8050 1 8058
* 161 1
= 8060 340
* 161 501
= 8062 1
* 527 5
* 501 142
* 8065 17
= 8066 1
= 595 6331
spec 66 142 2446
spec 8068 17 8069
subst 8067 161 2236 8070 2446
* 5 7535
= 1 8066
* 7535 5
* 7828 17
= 8075 1
* 127 7786
* 142 2231
= 8078 1
* 7144 142
* 2236 1
* 17 474
= 8081 8082
* 163 1
* 127 59
= 8084 8085
all 8086
spec 86 5 2446
spec 8087 127 8088
spec 8083 142 8089
* 163 142
= 8062 6331
= 474 4212
spec 66 127 2446
spec 8093 5 8094
refl 8091
law 8096
subst 8092 163 7144 8095 8097
= 1 8062
* 142 70
= 8060 8100
* 592 1
* 501 59
= 8102 8103
all 8104
spec 86 127 2446
spec 8105 5 8106
spec 8101 142 8107
subst 8099 8091 8077 8108 8097
subst 8079 8091 8080 8098 8109
subst 8079 8080 8072 8090 8110
* 127 472
* 142 7903
= 8113 474
spec 8068 5 8069
refl 8112
law 8116
subst 8114 472 7786 8115 8117
* 7828 1
* 142 595
= 8119 8120
spec 8105 142 8106
spec 8121 5 8122
subst 8076 8112 8077 8118 8123
subst 8076 8077 8072 8111 8124
= 8066 7132
spec 8068 127 8069
refl 8064
law 8128
subst 8126 527 7535 8127 8129
subst 8067 8074 8072 8125 8130
subst 8073 8064 8072 8131 8129
subst 8063 8080 8072 8090 8098
subst 8063 8072 8064 8132 8133
subst 8063 8064 2236 8071 8134
subst 8061 142 208 2446 8135
mp 8045 8059 8136
mp 8043 2446 8137
intro 8138
gen 8139
mp 8040 8042 8140
intro 8141
dne 8142
mp 465 8037 8143
intro 8144
mp 437 2446 8145
intro 8146
gen 8147
mp 2198 2446 8148
intro 8149
dne 8150
intro 8151
intro 8152
gen 8153
gen 8154
gen 8155
mp 2209 8036 8156
intro 8157
* 527 1
= 8159 161
imp 8160 89
all 8161
imp 8162 89
spec 8161 1 2446
= 8064 1
* 127 70
* 142 163
= 8167 474
refl 8166
law 8169
subst 8168 70 5 2446 8170
* 1 2241
= 1 8167
= 8167 1
* 127 7132
* 142 7144
= 8176 1
* 1 306
* 5 527
= 8179 59
spec 8093 17 8094
refl 8178
law 8182
subst 8180 306 2241 8181 8183
* 7267 17
* 7786 1
* 5 474
= 8186 8187
spec 86 1 2446
spec 85 127 8189
spec 8188 17 8190
* 340 17
* 472 127
= 8193 7267
spec 8093 1 8094
refl 8192
law 8196
subst 8194 340 7267 8195 8197
= 1 8193
* 142 59
= 7949 8200
spec 8105 1 8106
spec 8201 17 8202
subst 8199 8192 8175 8203 8197
subst 8177 8192 8185 8198 8204
subst 8177 8185 8178 8191 8205
subst 8177 8178 8172 8184 8206
subst 8168 70 7132 7270 8170
subst 8174 8175 8172 8207 8208
subst 8173 8166 8172 8209 8170
* 2241 1
= 8074 1
* 17 7267
= 8077 1
* 7132 127
* 7144 1
* 5 340
= 8216 8217
spec 85 17 8189
spec 8218 127 8219
* 70 127
= 8091 4212
refl 8221
law 8223
subst 8222 70 7132 7270 8224
= 1 8091
all 8201
spec 86 17 2446
spec 8227 1 8228
spec 8086 127 8229
subst 8226 8221 8213 8230 8224
subst 8214 8221 8215 8225 8231
subst 8214 8215 8172 8220 8232
* 17 340
= 8112 340
refl 8234
law 8236
subst 8235 340 7267 8195 8237
* 7535 1
* 127 474
= 8239 8240
spec 8227 127 8228
spec 8241 1 8242
subst 8212 8234 8213 8238 8243
subst 8212 8213 8172 8233 8244
= 8064 64
refl 2195
law 8247
subst 8246 306 2241 8181 8248
subst 8165 8211 8172 8245 8249
subst 8165 8172 8166 8210 8250
subst 8165 8166 163 8171 8251
mp 2196 8164 8252
intro 8253
mp 8163 2446 8254
intro 8255
gen 8256
mp 467 2446 8257
intro 8258
dne 8259
intro 8260
gen 8261
gen 8262
gen 8263
mp 2203 8158 8264
intro 8265
= 474 17
imp 8267 89
all 8268
imp 8269 89
= 595 127
imp 8271 89
all 8272
imp 8273 89
= 8200 17
spec 8272 59 2446
* 501 69
= 8277 1
* 7903 5
= 8279 1
= 8279 64
refl 7949
law 8282
subst 8281 472 127 2446 8283
subst 8280 340 17 2446 8284
= 1 8279
* 501 70
= 7904 8287
* 759 1
* 758 59
= 8289 8290
all 8291
spec 86 142 2446
spec 8292 5 8293
spec 8288 1 8294
subst 8286 7949 8200 8295 8283
subst 8278 7949 17 8285 8296
mp 8275 8276 8297
intro 8298
mp 8274 2446 8299
intro 8300
gen 8301
mp 436 2446 8302
intro 8303
dne 8304
mp 8270 2446 8305
intro 8306
gen 8307
mp 436 2446 8308
intro 8309
dne 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
mp 2194 8266 8316
intro 8317
= 25 17
imp 8319 89
all 8320
imp 8321 89
= 128 127
imp 8323 89
all 8324
imp 8325 89
imp 1256 2094
all 8327
imp 8328 89
imp 979 8329
imp 8330 89
imp 8331 89
imp 1369 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8326 8337
imp 1871 2183
all 8339
spec 2186 5 2446
spec 8340 5 8341
spec 8338 1 8342
spec 107 5 2446
mp 8322 8343 8344
gen 8345
gen 8346
mp 2189 8318 8347
intro 8348
= 25 258
imp 8350 89
all 8351
imp 8352 89
imp 8353 2183
all 8354
all 8355
imp 2186 8356
all 8357
= 25 0
imp 8359 89
all 8360
imp 8361 89
imp 8362 2183
all 8363
all 8364
ind 2186
imp 1107 2084
all 8367
imp 8368 89
imp 92 8369
imp 8370 89
imp 8371 89
imp 979 8372
imp 8373 89
spec 2181 1 2446
= 70 17
imp 8376 89
all 8377
imp 8378 89
imp 1107 1107
imp 979 8380
all 8381
imp 8382 89
imp 8379 8383
imp 8384 89
imp 8385 89
imp 468 8386
imp 8387 89
spec 432 5 2446
mp 8362 8389 2446
subst 358 5 0 8390 4502
spec 2092 1 2446
subst 8388 0 5 8391 8392
mp 8374 8375 8393
intro 8394
intro 8395
gen 8396
gen 8397
mp 8365 8366 8398
imp 295 386
= 341 17
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 280 8405
imp 8406 89
imp 301 8407
imp 8408 89
imp 8400 8409
imp 8410 89
imp 8411 89
all 8412
spec 379 1 2446
spec 378 5 8414
imp 2174 89
all 8416
imp 8417 89
imp 2142 89
all 8419
imp 2456 2183
= 25 758
imp 8422 89
all 8423
imp 8424 89
imp 8425 2183
all 8426
spec 8427 1 2446
spec 8421 17 8428
spec 381 127 3114
= 128 499
imp 8431 89
all 8432
imp 8433 89
imp 1477 201
imp 2154 8435
spec 6744 17 6745
spec 8436 258 8437
mp 8408 2446 2446
intro 8439
intro 8440
mp 8410 2446 8441
intro 8442
dne 8443
= 0 17
imp 8445 89
= 2 127
imp 8447 89
all 8448
imp 8449 89
spec 3121 17 3122
spec 112 17 2446
mp 8450 8451 8452
subst 206 0 17 2446 3127
mp 295 2446 8454
intro 8455
mp 8446 8453 8456
mp 301 8444 8457
mp 280 2446 2446
intro 8459
intro 8460
mp 8406 8458 8461
intro 8462
dne 8463
mp 280 8438 8464
mp 8434 8465 2446
mp 1915 8430 8466
mp 1252 8429 8467
imp 2221 2126
all 8469
imp 8470 89
imp 1369 8471
imp 8472 89
imp 8473 89
imp 1256 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
spec 8477 1 2446
imp 722 1888
+ 595 127
= 8482 142
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 526 8487
imp 8488 89
imp 728 8489
imp 8490 89
imp 8481 8491
imp 8492 89
imp 2221 979
imp 1369 8494
all 8495
imp 8496 89
imp 1256 8497
imp 8498 89
imp 8499 89
imp 1107 8500
imp 8501 89
imp 8502 8476
imp 8493 8503
imp 7958 1782
+ 761 17
= 8506 501
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 1524 8511
imp 8512 89
imp 3641 8513
imp 8514 89
imp 8505 8515
imp 8516 89
imp 2650 979
imp 1107 8518
all 8519
imp 8520 89
imp 2221 8521
imp 8522 89
imp 8523 89
imp 979 8524
imp 8525 89
imp 2650 8494
all 8527
imp 8528 89
imp 1256 8529
imp 8530 89
imp 8531 89
imp 2221 8532
imp 8533 89
imp 8526 8534
imp 8517 8535
all 8536
= 758 0
imp 8538 1872
= 184 1386
imp 8540 89
all 8541
imp 8542 89
+ 1606 17
= 8544 127
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8543 8549
imp 8550 89
imp 3664 8551
imp 8552 89
imp 8539 8553
imp 8554 89
imp 6525 979
imp 1107 8556
all 8557
imp 8558 89
imp 2650 8559
imp 8560 89
imp 8561 89
imp 979 8562
imp 8563 89
imp 6525 2103
all 8565
imp 8566 89
imp 1107 8567
imp 8568 89
imp 8569 89
imp 2650 8570
imp 8571 89
imp 8564 8572
imp 8555 8573
all 8574
all 8575
spec 2179 127 2446
spec 8576 17 8577
spec 8537 5 8578
spec 8504 1 8579
mp 2166 8580 2446
mp 2142 8581 2446
mp 2174 8480 8582
intro 8583
mp 8479 2446 8584
intro 8585
gen 8586
mp 8420 8468 8587
intro 8588
dne 8589
mp 8418 2446 8590
intro 8591
gen 8592
mp 8413 8415 8593
intro 8594
dne 8595
mp 2183 2446 8596
intro 8597
subst 8388 0 5 8014 8392
mp 8374 8375 8599
intro 8600
mp 2183 2446 8601
intro 8602
mp 1051 8598 8603
intro 8604
dne 8605
intro 8606
gen 8607
gen 8608
intro 8609
gen 8610
mp 8358 8399 8611
mp 2187 8349 8612
intro 8613
imp 1256 8494
all 8615
imp 8616 89
imp 1256 8617
imp 8618 89
imp 8619 89
imp 1369 8620
imp 8621 89
imp 8622 8476
imp 2221 2094
all 8624
imp 8625 89
imp 979 8626
imp 8627 89
imp 8628 89
imp 1256 8629
imp 8630 89
imp 1107 8494
all 8632
imp 8633 89
imp 1256 8634
imp 8635 89
imp 8636 89
imp 979 8637
imp 8638 89
imp 8631 8639
all 8640
spec 2114 17 2446
spec 8641 127 8642
spec 8623 1 8643
+ 142 595
= 673 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
+ 501 761
= 3020 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8502 8622
imp 8660 8661
= 3029 3061
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 1256 8518
all 8670
imp 8671 89
imp 2221 8672
imp 8673 89
imp 8674 89
imp 1369 8675
imp 8676 89
imp 8677 8526
imp 8669 8678
all 8679
+ 142 1622
= 8681 3048
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 1369 8556
all 8689
imp 8690 89
imp 2650 8691
imp 8692 89
imp 8693 89
imp 1107 8694
imp 8695 89
imp 8696 8564
imp 8688 8697
all 8698
all 8699
spec 2147 127 2446
spec 8700 5 8701
spec 8680 17 8702
spec 8662 1 8703
imp 722 338
= 746 142
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 536 8710
imp 8711 89
imp 728 8712
imp 8713 89
imp 8705 8714
imp 8715 89
+ 17 759
= 8717 8653
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8716 8724
imp 296 1966
= 364 501
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 363 8731
imp 8732 89
imp 328 8733
imp 8734 89
imp 8726 8735
imp 8736 89
+ 758 340
= 456 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8737 8745
all 8746
spec 578 17 2446
spec 8747 127 8748
spec 8725 5 8749
mp 2166 8750 2446
mp 8652 8704 8751
mp 2142 8752 2446
mp 2134 8644 8753
intro 8754
intro 8755
gen 8756
gen 8757
gen 8758
gen 8759
mp 2180 8614 8760
intro 8761
+ 127 69
+ 0 70
= 8763 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
spec 470 1 2446
spec 469 5 8772
= 828 8764
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
+ 142 70
= 8763 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
+ 142 163
+ 501 340
= 8789 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
+ 501 163
= 8798 695
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
= 8789 695
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8805 8812
imp 8797 8813
+ 501 472
= 8815 484
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
= 8815 475
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 482 8829
imp 8822 8830
all 8831
spec 693 1 2446
spec 692 5 8833
spec 8832 17 8834
spec 8814 0 8835
= 456 8790
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8805 8843
spec 494 1 2446
spec 493 17 8845
spec 8844 5 8846
= 70 501
imp 8848 89
all 8849
imp 8850 89
= 760 3021
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 8805
imp 8851 8859
= 340 758
imp 8861 89
all 8862
imp 8863 89
+ 127 1604
= 8865 1607
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 482
imp 8864 8873
all 8874
spec 2124 1 2446
spec 2123 127 8876
spec 8875 17 8877
spec 8860 5 8878
mp 2131 2446 2446
intro 8880
intro 8881
mp 2133 2446 8882
intro 8883
dne 8884
mp 1369 2446 2446
intro 8886
intro 8887
mp 2130 8885 8888
intro 8889
dne 8890
mp 1369 8879 8891
mp 612 8892 2446
mp 836 8847 8893
mp 8788 8836 8894
spec 624 1 2446
spec 623 17 8896
mp 1107 2446 2446
intro 8898
intro 8899
mp 2133 2446 8900
intro 8901
dne 8902
mp 1107 8897 8903
mp 8780 8895 8904
mp 8771 8773 8905
mp 979 2446 8906
mp 1369 2446 8891
imp 2221 1107
imp 1256 8909
all 8910
imp 8911 89
imp 8851 8912
imp 8913 89
imp 8914 89
imp 7692 8915
mp 8914 2446 2446
intro 8917
intro 8918
mp 8916 2446 8919
intro 8920
dne 8921
mp 8911 2446 2446
intro 8923
intro 8924
mp 8913 8922 8925
intro 8926
dne 8927
spec 8910 1 8928
+ 501 69
= 8930 8764
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
spec 469 127 8772
= 8930 8781
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
+ 758 163
= 8946 8790
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
= 8946 695
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8805 8960
imp 8953 8961
+ 1386 472
= 8963 484
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
= 8963 475
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 482 8977
imp 8970 8978
all 8979
spec 692 127 8833
spec 8980 17 8981
spec 8962 0 8982
+ 501 70
= 828 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
spec 8844 127 8846
= 70 758
imp 8993 89
all 8994
imp 8995 89
imp 3036 8805
imp 8996 8997
= 340 1386
imp 8999 89
all 9000
imp 9001 89
imp 3046 482
imp 9002 9003
all 9004
spec 2123 142 8876
spec 9005 17 9006
spec 8998 127 9007
mp 1256 9008 2446
= 6289 1607
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
+ 758 1606
= 2993 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9016 9024
spec 3057 127 3058
spec 9025 17 9026
mp 769 9027 2446
mp 8660 9009 9028
mp 8991 8992 9029
mp 8945 8983 9030
mp 1107 8897 2446
mp 8780 9031 9032
mp 8937 8938 9033
mp 1369 8929 9034
mp 1256 9035 2446
intro 9036
intro 9037
gen 9038
mp 2136 8908 9039
intro 9040
mp 2139 8907 9041
intro 9042
intro 9043
intro 9044
gen 9045
gen 9046
gen 9047
gen 9048
mp 2148 8762 9049
intro 9050
+ 127 761
= 3020 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
+ 142 1606
= 3029 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
+ 758 1622
+ 501 1624
= 9068 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
* 1386 306
+ 501 9077
= 9078 9060
imp 9079 89
all 9080
imp 9081 89
spec 9074 69 2446
* 758 69
+ 142 9084
* 758 70
+ 127 9086
= 9085 9087
spec 9080 70 2446
= 9078 1
* 6297 5
+ 142 9091
* 6313 17
+ 501 9093
= 9094 1
+ 127 7910
* 6313 5
+ 142 9097
= 9098 1
* 1 6410
+ 9100 127
* 1386 163
+ 142 9102
= 1 9103
= 9103 1
+ 127 9100
spec 4094 9100 4095
= 9103 143
= 9102 1
* 758 7132
* 1386 7144
= 9111 1
* 1 6297
* 5 6313
= 9114 59
* 1 1386
= 1606 9116
spec 66 758 2446
spec 9117 17 9118
refl 9113
law 9120
subst 9115 6297 6410 9119 9121
* 6355 17
* 5 1386
* 9124 1
* 5 1606
= 9125 9126
spec 85 758 8189
spec 9127 17 9128
* 761 17
* 1604 127
= 9131 7267
spec 9117 1 9118
refl 9130
law 9134
subst 9132 761 6355 9133 9135
= 1 9131
* 1604 1
* 1386 59
= 9138 9139
* 1622 1
* 1531 59
= 9141 9142
all 9143
spec 86 758 2446
spec 9144 1 9145
spec 9140 17 9146
subst 9137 9130 9110 9147 9135
subst 9112 9130 9123 9136 9148
subst 9112 9123 9113 9129 9149
subst 9112 9113 9100 9122 9150
= 9102 1606
refl 9086
law 9153
subst 9152 70 7132 7270 9154
subst 9109 9110 9100 9151 9155
refl 9087
law 9157
subst 9108 9086 9100 9156 9158
subst 9105 9106 9101 9107 9159
subst 9104 9087 9101 9160 9158
= 9098 143
= 9097 1
* 6410 1
* 127 1386
* 9165 5
= 9166 1
* 17 6355
* 127 9124
= 9169 1
* 7132 758
spec 8218 758 8219
* 70 758
* 163 1386
= 9174 9116
refl 9173
law 9176
subst 9175 70 7132 7270 9177
= 1 9174
spec 8086 758 8229
subst 9179 9173 9168 9180 9177
subst 9170 9173 9171 9178 9181
subst 9170 9171 9100 9172 9182
* 17 761
* 127 1604
= 9185 340
refl 9184
law 9187
subst 9186 761 6355 9133 9188
* 9165 1
* 127 1606
= 9190 9191
spec 8227 758 8228
spec 9192 1 9193
subst 9167 9184 9168 9189 9194
subst 9167 9168 9100 9183 9195
= 9097 64
refl 7910
law 9198
subst 9197 6297 6410 9119 9199
subst 9163 9164 9100 9196 9200
refl 9096
law 9202
subst 9162 7910 9100 9201 9203
subst 9099 9106 9101 9107 9204
subst 9099 9101 9087 9161 9205
+ 142 64
= 3020 9207
= 1 6313
refl 6297
law 9210
subst 9209 6297 501 2446 9211
subst 9208 501 6297 9212 6360
subst 6351 9096 9087 9206 9213
subst 6456 605 9087 9214 2446
+ 501 7132
= 9094 9216
refl 9092
law 9218
subst 9217 6297 501 2446 9219
subst 9095 604 9087 9215 9220
* 5 6410
+ 9222 142
= 1 9094
+ 142 9222
spec 6427 9222 6428
= 9094 4017
= 9093 1
* 6410 5
* 9165 17
= 9230 1
* 17 6338
* 17 1386
* 127 9233
= 9234 1
* 7563 758
= 8211 8234
spec 8087 17 8088
spec 9237 758 9238
* 69 758
* 306 1386
= 9241 9116
refl 9240
law 9243
subst 9242 69 7563 7564 9244
= 1 9241
= 2195 8166
spec 8227 5 8228
spec 9247 758 9248
subst 9246 9240 9232 9249 9244
subst 9235 9240 9236 9245 9250
subst 9235 9236 9222 9239 9251
* 17 759
* 1386 17
* 127 9254
= 9255 340
spec 9117 5 9118
refl 9253
law 9258
subst 9256 759 6338 9257 9259
spec 9192 5 9193
subst 9231 9253 9232 9260 9261
subst 9231 9232 9222 9252 9262
= 9093 7132
refl 9091
law 9265
subst 9264 6297 6410 9119 9266
subst 9228 9229 9222 9263 9267
subst 9227 9091 9222 9268 9219
subst 9095 9225 9223 9226 9269
subst 9224 9092 9223 9270 9219
= 9078 4017
= 9077 1
* 758 7563
* 1386 2241
= 9275 1
* 5 6297
* 17 6313
= 9278 70
refl 9277
law 9280
subst 9279 6297 6410 9119 9281
* 6338 17
* 9233 1
* 17 1606
= 9284 9285
spec 8087 758 8088
spec 9286 17 9287
* 759 17
* 9254 127
= 9290 7267
refl 9289
law 9292
subst 9291 759 6338 9257 9293
= 1 9290
* 9254 1
* 1386 70
= 9296 9297
spec 9144 5 9145
spec 9298 17 9299
subst 9295 9289 9274 9300 9293
subst 9276 9289 9283 9294 9301
subst 9276 9283 9277 9288 9302
subst 9276 9277 9222 9282 9303
= 9077 1606
refl 9084
law 9306
subst 9305 69 7563 7564 9307
subst 9273 9274 9222 9304 9308
refl 9085
law 9310
subst 9272 9084 9222 9309 9311
subst 9090 9225 9223 9226 9312
subst 9090 9223 9092 9271 9313
subst 9090 9092 9087 9221 9314
mp 9088 9089 9315
intro 9316
mp 9082 9083 9317
intro 9318
mp 9076 2446 9319
intro 9320
gen 9321
mp 608 2446 9322
intro 9323
dne 9324
mp 9067 2446 9325
intro 9326
gen 9327
mp 611 2446 9328
intro 9329
dne 9330
mp 9059 2446 9331
intro 9332
gen 9333
mp 2118 2446 9334
intro 9335
dne 9336
intro 9337
intro 9338
gen 9339
gen 9340
gen 9341
gen 9342
mp 2125 9051 9343
intro 9344
mp 2099 2446 2446
intro 9346
intro 9347
mp 2101 2446 9348
intro 9349
dne 9350
mp 979 2446 2446
intro 9352
intro 9353
mp 2098 9351 9354
intro 9355
dne 9356
mp 979 2446 9357
mp 2101 2446 8900
intro 9359
dne 9360
mp 1107 2446 9361
imp 1369 1107
imp 1256 9363
all 9364
imp 9365 89
imp 818 9366
imp 9367 89
imp 9368 89
imp 7692 9369
mp 9368 2446 2446
intro 9371
intro 9372
mp 9370 2446 9373
intro 9374
dne 9375
mp 9365 2446 2446
intro 9377
intro 9378
mp 9367 9376 9379
intro 9380
dne 9381
spec 9364 1 9382
mp 1369 9383 2446
mp 1107 9384 2446
intro 9385
intro 9386
gen 9387
mp 2105 9362 9388
intro 9389
mp 2108 9358 9390
intro 9391
intro 9392
gen 9393
gen 9394
gen 9395
mp 2115 9345 9396
intro 9397
mp 102 2446 8020
spec 92 1 2446
mp 92 2446 9400
intro 4343
gen 9402
mp 2086 9401 9403
intro 9404
mp 2089 9399 9405
intro 9406
gen 9407
mp 2093 9398 9408
intro 9409
+ 7407 1
= 9411 18
imp 9412 89
all 9413
imp 9414 89
+ 3797 1
= 9416 150
imp 9417 89
all 9418
imp 9419 89
imp 9420 1005
+ 6844 1
= 9422 18
imp 9423 89
all 9424
imp 9425 89
imp 9426 1620
all 9427
spec 181 183 2446
spec 9428 5 9429
spec 9421 1 9430
= 9411 2070
imp 9432 89
all 9433
imp 9434 89
= 7366 2327
imp 9436 89
all 9437
imp 9438 89
= 2328 5
imp 9440 89
all 9441
imp 9442 89
= 7366 5
imp 9444 89
all 9445
imp 9446 89
imp 9443 9447
imp 9439 9448
= 7382 17
imp 9450 89
all 9451
imp 9452 89
imp 123 7386
imp 9453 9454
all 9455
s 25
spec 140 184 2446
spec 9456 9457 9458
spec 9449 8 9459
= 184 9457
= 7407 1
imp 9462 9447
spec 125 184 2446
spec 9463 9457 9464
s 128
= 522 9466
spec 11 17 2446
spec 9467 1 9468
mp 9461 9465 9469
mp 9435 9460 9470
mp 2075 9471 2446
mp 9415 9431 9472
intro 9473
gen 9474
gen 9475
gen 9476
mp 2083 9410 9477
intro 9478
imp 732 2040
all 9480
all 9481
imp 2026 8434
imp 9482 9483
all 9484
all 9485
all 9486
imp 2068 9487
all 9488
= 7 0
imp 9490 89
all 9491
imp 9492 89
imp 1218 9493
imp 732 9494
all 9495
all 9496
= 128 0
imp 9498 89
all 9499
imp 9500 89
imp 2026 9501
imp 9497 9502
all 9503
all 9504
all 9505
ind 2068
* 51 17
s 9508
= 7 9509
imp 9510 89
all 9511
imp 9512 89
* 1 9509
+ 9514 5
= 127 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9513 9520
imp 9521 89
imp 9522 89
all 9523
imp 4260 89
all 9525
imp 9526 89
all 9527
spec 1228 5 2446
spec 9528 1 9529
spec 1226 0 9530
= 143 0
imp 9532 89
all 9533
imp 9534 89
= 184 0
imp 9536 89
all 9537
imp 9538 89
imp 112 201
imp 9539 9540
spec 6744 0 6745
spec 9541 1 9542
s 4046
= 7 9544
imp 9545 89
all 9546
imp 9547 89
* 1 9544
+ 9549 5
= 142 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 9548 9555
imp 9556 89
imp 9557 9493
imp 728 9558
imp 1584 9493
imp 1524 9560
all 9561
spec 9562 0 2446
spec 9559 1 9563
= 0 127
imp 9565 89
= 2 142
imp 9567 89
all 9568
imp 9569 89
spec 3121 127 3122
spec 112 127 2446
mp 9570 9571 9572
subst 206 0 127 2446 3127
mp 2149 2446 9574
intro 9575
mp 9566 9573 9576
mp 1248 9564 9577
mp 9522 9578 2446
mp 9493 9543 9579
mp 112 9580 3124
mp 195 6734 9581
intro 9582
dne 9583
mp 9535 2446 9584
intro 9585
gen 9586
mp 9524 9531 9587
intro 9588
dne 9589
mp 9501 2446 9590
intro 9591
subst 338 17 0 2446 2992
spec 112 0 2446
subst 431 0 17 9593 9594
mp 9501 2446 9595
intro 9596
mp 2204 9592 9597
intro 9598
dne 9599
intro 9600
intro 9601
gen 9602
gen 9603
gen 9604
mp 9506 9507 9605
= 127 208
imp 9607 89
all 9608
spec 213 17 2446
mp 2204 9610 2446
= 143 502
imp 9612 89
all 9613
imp 9614 89
= 8 1920
imp 9616 89
all 9617
imp 9618 89
subst 1966 127 208 2446 2776
imp 4419 37
imp 6135 9621
imp 2355 9622
imp 2052 9623
all 9624
all 9625
all 9626
= 7 1655
imp 9628 89
all 9629
imp 9630 89
imp 1584 9631
imp 1428 9632
all 9633
all 9634
all 4338
= 7 3466
imp 9637 89
all 9638
imp 9639 89
imp 1218 9640
imp 732 9641
all 9642
all 9643
= 128 1564
imp 9645 89
all 9646
imp 9647 89
imp 2026 9648
imp 9644 9649
all 9650
all 9651
all 9652
= 758 1211
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 1200 9658
imp 9659 89
imp 9660 5233
imp 2355 9661
all 9662
all 9663
= 1386 1459
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 1458 9669
imp 9670 89
= 1386 1485
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 1483 9676
imp 9677 89
imp 9678 37
imp 9671 9679
imp 1602 9680
imp 3596 9681
all 9682
all 9683
all 9684
imp 9685 1928
imp 9664 9686
imp 9653 9687
= 7 3544
imp 9689 89
all 9690
imp 9691 89
imp 1218 9692
imp 732 9693
all 9694
all 9695
= 128 1677
imp 9697 89
all 9698
imp 9699 89
imp 2026 9700
imp 9696 9701
all 9702
all 9703
all 9704
imp 1218 4493
imp 1602 9706
all 9707
all 9708
imp 2048 4379
imp 9709 9710
imp 9705 9711
all 9712
= 7 4585
imp 9714 89
all 9715
imp 9716 89
imp 1218 9717
imp 732 9718
all 9719
all 9720
= 128 3466
imp 9722 89
all 9723
imp 9724 89
imp 2026 9725
imp 9721 9726
all 9727
all 9728
all 9729
imp 1218 4566
imp 1602 9731
all 9732
all 9733
imp 2048 4481
imp 9734 9735
imp 9730 9736
all 9737
all 9738
spec 2058 142 2446
spec 9739 1 9740
spec 9713 17 9741
spec 9688 5 9742
mp 9636 9743 2446
imp 4419 5233
imp 666 9745
all 9746
all 9747
subst 9748 127 208 2446 2446
mp 9635 9744 9749
= 522 142
imp 9751 89
all 9752
imp 9753 89
imp 1395 37
imp 1965 9755
imp 2154 9756
imp 9754 9757
all 9758
all 9759
all 9760
subst 9761 127 208 2446 2446
mp 9627 9750 9762
subst 9619 208 127 9620 9763
mp 9615 2446 9764
intro 9765
gen 9766
mp 9609 9611 9767
intro 9768
dne 9769
mp 8434 2446 9770
intro 9771
= 8 502
imp 9773 89
all 9774
imp 9775 89
spec 112 258 2446
subst 9776 0 17 9593 9777
mp 8434 2446 9778
intro 9779
mp 2204 9772 9780
intro 9781
dne 9782
intro 9783
intro 9784
gen 9785
gen 9786
gen 9787
intro 9788
gen 9789
mp 9489 9606 9790
mp 2069 9479 9791
intro 9792
* 499 17
s 9794
= 7 9795
imp 9796 89
all 9797
imp 9798 89
* 1 9795
+ 9800 5
= 127 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9799 9806
imp 9807 89
imp 9808 89
all 9809
spec 1226 17 9530
= 184 1531
imp 9812 89
all 9813
imp 9814 89
= 5 501
imp 5917 9816
imp 5917 89
imp 9818 119
imp 9819 89
imp 9817 9820
imp 9821 89
imp 9822 89
imp 1780 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 1218 9828
imp 9815 9829
all 9830
all 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
* 258 1531
s 9838
= 7 9839
imp 9840 89
all 9841
imp 9842 89
* 1 9839
+ 9844 5
= 1564 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9843 9850
imp 9851 89
imp 4533 1816
imp 4533 89
imp 9854 119
imp 9855 89
imp 9853 9856
imp 9857 89
imp 9858 89
imp 9852 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 1218 9864
imp 732 9865
all 9866
all 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 4548 1816
imp 4548 89
imp 9876 119
imp 9877 89
imp 9875 9878
imp 9879 89
imp 9880 89
imp 1814 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 1218 9886
imp 732 9887
all 9888
all 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
all 9896
* 258 1677
s 9898
= 7 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 5
= 3466 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
imp 9912 1823
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 1218 9917
imp 732 9918
all 9919
all 9920
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
all 9927
all 9928
= 3544 1807
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 1805 9934
imp 9935 89
imp 9936 1823
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 1218 9941
imp 732 9942
all 9943
all 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
all 9951
all 9952
all 9953
spec 1862 17 2446
spec 9954 5 9955
spec 9929 142 9956
spec 9897 1 9957
spec 9874 127 9958
= 3339 1655
imp 9960 89
all 9961
imp 9962 89
imp 9815 2016
all 9964
all 9965
= 522 1564
imp 9967 89
all 9968
imp 9969 89
= 184 1564
imp 9971 89
all 9972
imp 9973 89
imp 9974 2021
imp 9970 9975
all 9976
all 9977
all 9978
imp 9979 89
imp 9966 9980
imp 9981 89
= 6735 1386
imp 9983 89
all 9984
imp 9985 89
= 5544 5
imp 9987 89
all 9988
imp 9989 89
= 1672 6
imp 9991 89
all 9992
imp 9993 89
imp 9990 9994
spec 190 501 2446
spec 9995 758 9996
imp 4260 3533
imp 9974 9998
all 9999
all 10000
= 522 1677
imp 10002 89
all 10003
imp 10004 89
= 184 1677
imp 10006 89
all 10007
imp 10008 89
imp 10009 4289
imp 10005 10010
all 10011
all 10012
all 10013
= 5544 1531
imp 10015 89
all 10016
imp 10017 89
imp 10014 10018
imp 10001 10019
imp 10009 9641
all 10021
all 10022
= 522 3466
imp 10024 89
all 10025
imp 10026 89
= 184 3466
imp 10028 89
all 10029
imp 10030 89
imp 10031 2021
imp 10027 10032
all 10033
all 10034
all 10035
= 4982 1564
imp 10037 89
all 10038
imp 10039 89
imp 10036 10040
imp 10023 10041
all 10042
spec 9704 501 2446
spec 10043 5 10044
spec 10020 1 10045
mp 9966 10046 2446
mp 9979 10047 2446
mp 9986 9997 10048
intro 10049
mp 9979 2446 2446
intro 10051
intro 10052
mp 9981 2446 10053
intro 10054
dne 10055
mp 9979 10050 10056
intro 10057
mp 9966 2446 2446
intro 10059
intro 10060
mp 9981 2446 10061
intro 10062
dne 10063
mp 9966 10058 10064
intro 10065
* 1920 142
s 10067
= 522 10068
imp 10069 89
all 10070
imp 10071 89
* 1 10068
+ 10073 127
= 501 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10072 10079
imp 10080 89
= 522 4304
imp 10082 89
all 10083
imp 10084 89
imp 4489 1992
imp 10085 10086
all 10087
all 10088
all 10089
imp 1395 4493
imp 3450 10091
all 10092
all 10093
imp 1540 4566
imp 4489 10095
all 10096
all 10097
imp 1573 37
imp 9852 10099
imp 4921 10100
imp 4562 10101
all 10102
all 10103
all 10104
* 1655 501
s 10106
= 7 10107
imp 10108 89
all 10109
imp 10110 89
* 1 10107
+ 10112 5
= 758 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10111 10118
imp 10119 89
imp 4533 723
imp 10121 9856
imp 10122 89
imp 10123 89
imp 9852 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 1584 10129
imp 9974 10130
all 10131
all 10132
imp 1584 3533
imp 9974 10134
all 10135
all 10136
imp 10009 9622
imp 10005 10138
all 10139
all 10140
all 10141
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10133 10145
imp 10120 10146
imp 10105 10147
imp 10098 10148
imp 4921 1916
all 10150
all 10151
= 522 4600
imp 10153 89
all 10154
imp 10155 89
imp 4604 1945
imp 10156 10157
all 10158
all 10159
all 10160
* 3446 758
s 10162
= 7 10163
imp 10164 89
all 10165
imp 10166 89
* 1 10163
+ 10168 5
= 1386 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10167 10174
imp 10175 89
imp 4419 1978
imp 10009 10177
all 10178
all 10179
imp 4419 305
imp 10009 10181
all 10182
all 10183
imp 10031 9756
imp 10027 10185
all 10186
all 10187
all 10188
imp 10189 89
imp 10184 10190
imp 10191 89
imp 10180 10192
imp 10176 10193
imp 10161 10194
imp 10152 10195
all 10196
imp 1943 1915
imp 1602 10198
all 10199
all 10200
* 183 1677
s 10202
= 7 10203
imp 10204 89
all 10205
imp 10206 89
* 1 10203
+ 10208 5
= 3466 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10207 10214
imp 10215 89
imp 10216 37
imp 9912 10217
imp 1928 10218
imp 1924 10219
all 10220
all 10221
all 10222
imp 9912 1973
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 1395 10228
imp 732 10229
all 10230
all 10231
imp 10232 2000
imp 1780 10233
imp 10223 10234
imp 10201 10235
all 10236
all 10237
imp 10216 1915
imp 1602 10239
all 10240
all 10241
* 258 3466
s 10243
= 7 10244
imp 10245 89
all 10246
imp 10247 89
* 1 10244
+ 10249 5
= 3544 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 10248 10255
imp 10256 89
* 183 3466
s 10258
= 7 10259
imp 10260 89
all 10261
imp 10262 89
* 1 10259
+ 10264 5
= 3544 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10263 10270
imp 10271 89
imp 10272 37
imp 10257 10273
imp 1928 10274
imp 1924 10275
all 10276
all 10277
all 10278
= 1531 1388
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 1385 10284
imp 10285 89
imp 10257 1973
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10286 10291
imp 732 10292
all 10293
all 10294
imp 10286 305
imp 732 10296
all 10297
all 10298
= 1564 1773
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 1771 10304
imp 10305 89
= 1564 1533
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 1530 10311
imp 10312 89
imp 10313 37
imp 10306 10314
imp 1524 10315
imp 1990 10316
all 10317
all 10318
all 10319
imp 10320 89
imp 10299 10321
imp 10322 89
imp 10295 10323
imp 9852 10324
imp 10279 10325
imp 10242 10326
all 10327
all 10328
all 10329
imp 10272 1915
imp 1602 10331
all 10332
all 10333
* 258 3544
s 10335
= 7 10336
imp 10337 89
all 10338
imp 10339 89
* 1 10336
+ 10341 5
= 4585 10342
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 10340 10347
imp 10348 89
* 183 3544
s 10350
= 7 10351
imp 10352 89
all 10353
imp 10354 89
* 1 10351
+ 10356 5
= 4585 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10355 10362
imp 10363 89
imp 10364 37
imp 10349 10365
imp 1928 10366
imp 1924 10367
all 10368
all 10369
all 10370
imp 10349 1973
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 1395 10376
imp 732 10377
all 10378
all 10379
imp 10380 2000
imp 1814 10381
imp 10371 10382
imp 10334 10383
all 10384
all 10385
all 10386
all 10387
= 4585 1566
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 1563 10393
imp 10394 89
imp 10395 1915
imp 1602 10396
all 10397
all 10398
= 4630 1807
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 1805 10404
imp 10405 89
= 4630 1936
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
imp 1934 10411
imp 10412 89
imp 10413 37
imp 10406 10414
imp 1928 10415
imp 1924 10416
all 10417
all 10418
all 10419
= 3466 1958
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 1956 10425
imp 10426 89
imp 10406 1973
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 1395 10432
imp 732 10433
all 10434
all 10435
imp 10436 2000
imp 10427 10437
imp 10420 10438
imp 10399 10439
all 10440
all 10441
all 10442
all 10443
all 10444
spec 2010 142 2446
spec 10445 127 10446
spec 10388 5 10447
spec 10330 1 10448
spec 10238 501 10449
spec 10197 758 10450
spec 10149 17 10451
mp 10094 10452 2446
mp 10090 10453 2446
mp 10081 10454 2446
mp 9832 10455 2446
mp 9982 10066 10456
mp 9963 2446 10457
intro 10458
gen 10459
mp 9834 2446 10460
intro 10461
dne 10462
mp 6629 2446 10463
intro 10464
gen 10465
mp 9837 9959 10466
intro 10467
dne 10468
mp 506 2446 10469
intro 10470
gen 10471
mp 9810 9811 10472
intro 10473
dne 10474
intro 10475
intro 10476
intro 10477
gen 10478
gen 10479
gen 10480
gen 10481
mp 2059 9793 10482
intro 10483
* 499 1677
s 10485
= 7 10486
imp 10487 89
all 10488
imp 10489 89
* 1 10486
+ 10491 5
= 3466 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10490 10497
imp 10498 89
imp 10499 1789
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 1780 10504
imp 1990 10505
imp 2651 9816
imp 2651 89
imp 10508 119
imp 10509 89
imp 10507 10510
imp 10511 89
imp 10512 89
imp 10257 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 1573 10518
imp 8543 10519
all 10520
spec 10521 5 2446
spec 10506 1 10522
mp 732 10523 2446
mp 1395 10524 2446
imp 338 89
= 143 501
imp 10527 89
all 10528
imp 10529 89
= 4017 758
imp 10531 89
all 10532
imp 10533 89
imp 9816 1966
imp 9816 89
imp 10536 386
imp 10537 89
imp 10535 10538
imp 10539 89
imp 10540 1598
imp 1898 10541
imp 8425 10542
imp 10534 10543
= 25 1386
imp 10545 89
all 10546
imp 10547 89
imp 1816 1781
imp 1816 89
imp 10550 386
imp 10551 89
imp 10549 10552
imp 10553 89
imp 10554 3329
imp 10536 10555
imp 10548 10556
imp 9986 10557
all 10558
= 25 1531
imp 10560 89
all 10561
imp 10562 89
= 5 1386
imp 10564 358
imp 10564 89
imp 10566 386
imp 10567 89
imp 10565 10568
imp 10569 89
imp 10570 1654
imp 1873 10571
imp 10563 10572
imp 4334 10573
all 10574
all 10575
spec 1886 142 2446
spec 10576 127 10577
spec 10559 1 10578
spec 10544 5 10579
spec 5736 142 5737
* 1920 1564
s 10582
= 500 10583
imp 10584 89
all 10585
imp 10586 89
* 1 10583
+ 10588 142
= 1677 10589
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 10587 10594
imp 10595 89
= 3339 1920
imp 10597 89
all 10598
imp 10599 89
= 1672 1655
imp 10601 89
all 10602
imp 10603 89
* 1655 1677
s 10605
= 7 10606
imp 10607 89
all 10608
imp 10609 89
* 1 10606
+ 10611 5
= 3466 10612
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 10610 10617
imp 10618 89
imp 10619 2039
imp 10604 10620
imp 10272 9631
imp 3450 10622
all 10623
spec 10624 501 2446
spec 10621 127 10625
spec 107 502 2446
mp 10600 10626 10627
mp 10596 10628 2446
mp 506 10581 10629
mp 10530 10580 10630
= 7 502
imp 10632 89
all 10633
imp 10634 89
spec 381 142 3114
= 500 1655
imp 10637 89
all 10638
imp 10639 89
imp 10499 2039
imp 10640 10641
spec 10624 17 2446
spec 10642 1 10643
= 6735 1920
imp 10645 89
all 10646
imp 10647 89
= 500 1386
imp 10649 89
all 10650
imp 10651 89
imp 9990 3771
imp 10652 10653
spec 3780 501 3781
spec 10654 502 10655
mp 1990 10656 2446
spec 117 501 2446
mp 10648 10657 10658
mp 1924 10644 10659
mp 1814 10660 2446
mp 10635 10636 10661
mp 2460 10631 10662
= 17 501
imp 5853 89
imp 3771 10665
spec 204 17 2446
spec 10666 501 10667
mp 1990 10668 2446
= 500 1801
imp 10670 89
all 10671
imp 10672 89
+ 1806 142
= 1677 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10673 10679
imp 10680 89
= 127 758
imp 10619 10682
imp 10499 10683
imp 10604 10684
imp 10640 10685
= 1616 3446
imp 10687 89
all 10688
imp 10689 89
* 502 3466
s 10691
= 7 10692
imp 10693 89
all 10694
imp 10695 89
* 1 10692
+ 10697 5
= 3544 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10696 10703
imp 10704 89
imp 10272 6638
imp 10705 10706
imp 3450 10707
imp 10690 10708
all 10709
imp 4489 10366
imp 10085 10711
all 10712
all 10713
spec 10714 17 2446
spec 10710 501 10715
spec 10686 127 10716
mp 1924 10717 10659
mp 10600 10718 10627
subst 10499 1 127 2446 2446
mp 10681 10719 10720
mp 10596 10721 2446
mp 10664 10669 10722
intro 10723
mp 10526 10663 10724
mp 1972 10725 2446
intro 10726
mp 1972 2446 2446
intro 10728
intro 10729
mp 1974 2446 10730
intro 10731
dne 10732
mp 1972 10727 10733
intro 10734
mp 1814 2446 2446
intro 10736
intro 10737
mp 1974 2446 10738
intro 10739
dne 10740
mp 1814 10735 10741
intro 10742
mp 1975 10743 2446
mp 732 2446 10744
intro 10745
gen 10746
mp 1977 10525 10747
intro 10748
dne 10749
intro 10750
intro 10751
gen 10752
gen 10753
mp 1986 2446 10754
* 499 1531
s 10756
= 7 10757
imp 10758 89
all 10759
imp 10760 89
* 1 10757
+ 10762 5
= 1564 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10761 10768
imp 10769 89
imp 10705 10513
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10770 10775
imp 10652 10776
imp 10349 1823
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 1943 10782
imp 9815 10783
all 10784
spec 10785 17 2446
spec 10777 1 10786
mp 1990 10787 2446
mp 1780 10788 2446
* 499 3466
s 10790
= 7 10791
imp 10792 89
all 10793
imp 10794 89
* 1 10791
+ 10796 5
= 3544 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10795 10802
imp 10803 89
imp 2651 10664
imp 10508 543
imp 10806 89
imp 10805 10807
imp 10808 89
imp 10809 89
imp 10804 10810
imp 10811 89
imp 10812 89
all 10813
= 184 9839
imp 10815 89
all 10816
imp 10817 89
+ 9844 17
= 1564 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10818 10824
imp 10825 89
= 522 1386
imp 10827 89
all 10828
imp 10829 89
= 500 1531
imp 10831 89
all 10832
imp 10833 89
* 499 1564
s 10835
= 7 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 5
= 1677 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
* 502 3544
s 10850
= 7 10851
imp 10852 89
all 10853
imp 10854 89
* 1 10851
+ 10856 5
= 4585 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10855 10862
imp 10863 89
imp 10864 1823
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10849 10869
imp 10834 10870
* 258 4585
s 10872
= 7 10873
imp 10874 89
all 10875
imp 10876 89
* 1 10873
+ 10878 5
= 4630 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10877 10884
imp 10885 89
imp 5902 10564
imp 5902 89
imp 10888 119
imp 10889 89
imp 10887 10890
imp 10891 89
imp 10892 89
imp 10886 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10216 10898
imp 9974 10899
all 10900
spec 10901 17 2446
spec 10871 5 10902
mp 10830 10903 2446
mp 10826 10904 2446
= 3339 4304
imp 10906 89
all 10907
imp 10908 89
= 1616 4304
imp 10910 89
all 10911
imp 10912 89
* 1920 3544
s 10914
= 7 10915
imp 10916 89
all 10917
imp 10918 89
* 1 10915
+ 10920 5
= 4585 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10919 10926
imp 10927 89
= 501 142
imp 10864 10929
imp 10928 10930
imp 10913 10931
imp 10909 10932
= 1672 4558
imp 10934 89
all 10935
imp 10936 89
* 1655 4585
s 10938
= 7 10939
imp 10940 89
all 10941
imp 10942 89
* 1 10939
+ 10944 5
= 4630 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10943 10950
imp 10951 89
* 183 4585
s 10953
= 7 10954
imp 10955 89
all 10956
imp 10957 89
* 1 10954
+ 10959 5
= 4630 10960
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 10958 10965
imp 10966 89
= 758 5
imp 10967 10968
imp 10952 10969
imp 4921 10970
imp 10937 10971
all 10972
* 258 4630
s 10974
= 7 10975
imp 10976 89
all 10977
imp 10978 89
v n15
* 1 10975
+ 10981 5
= 10980 10982
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10979 10987
imp 10988 89
* 183 4630
s 10990
= 7 10991
imp 10992 89
all 10993
imp 10994 89
* 1 10991
+ 10996 5
= 10980 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10995 11002
imp 11003 89
imp 11004 37
imp 10989 11005
imp 4604 11006
imp 10156 11007
all 11008
all 11009
spec 11010 142 2446
spec 10973 127 11011
spec 10933 1 11012
= 4982 3446
imp 11014 89
all 11015
imp 11016 89
= 1616 1531
imp 11018 89
all 11019
imp 11020 89
= 3339 1564
imp 11022 89
all 11023
imp 11024 89
= 4948 5
imp 11026 89
all 11027
imp 11028 89
imp 11029 3767
imp 11025 11030
spec 3974 1386 3975
spec 11031 1655 11032
mp 11021 11033 2446
spec 117 1386 2446
mp 11017 11034 11035
mp 10690 11013 11036
= 1616 1564
imp 11038 89
all 11039
imp 11040 89
imp 11029 3777
imp 11041 11042
imp 123 3767
imp 3343 11044
all 11045
spec 140 258 2446
spec 11046 1386 11047
spec 11043 1655 11048
mp 10834 11049 2446
mp 11017 11050 11035
mp 5727 11037 11051
imp 1816 10664
imp 10550 37
imp 11054 89
imp 11053 11055
imp 11056 89
= 17 758
imp 11058 89
= 17 1386
imp 11060 2651
imp 11060 89
imp 11062 358
imp 11063 89
imp 11061 11064
imp 11065 89
imp 10564 2651
imp 11067 10568
imp 11068 89
imp 11069 37
imp 11066 11070
imp 10550 11071
imp 11059 11072
= 127 1386
imp 11074 89
= 127 1531
imp 11076 1815
imp 11076 89
imp 11078 338
imp 11079 89
imp 11077 11080
imp 11081 89
= 5 1531
imp 11083 1815
imp 11083 89
imp 11085 386
imp 11086 89
imp 11084 11087
imp 11088 89
imp 11089 542
imp 11082 11090
imp 10566 11091
imp 11075 11092
all 11093
= 17 1531
imp 11095 89
= 17 1564
imp 11097 5902
imp 11097 89
imp 11099 358
imp 11100 89
imp 11098 11101
imp 11102 89
= 5 1564
imp 11104 5902
imp 11104 89
imp 11106 386
imp 11107 89
imp 11105 11108
imp 11109 89
imp 11110 37
imp 11103 11111
imp 11085 11112
imp 11096 11113
all 11114
all 11115
= 17 1677
imp 11117 338
imp 11117 89
imp 11119 358
imp 11120 89
imp 11118 11121
imp 11122 89
= 5 1677
imp 11124 338
imp 11124 89
imp 11126 386
imp 11127 89
imp 11125 11128
imp 11129 89
imp 11130 37
imp 11123 11131
imp 1875 11132
imp 1889 11133
all 11134
all 11135
all 11136
spec 1910 758 2446
spec 11137 501 11138
spec 11116 5 11139
spec 11094 1 11140
spec 11073 17 11141
= 142 1386
imp 4494 89
imp 3767 11144
spec 204 142 2446
spec 11145 1386 11146
mp 11021 11147 2446
* 3446 3466
s 11149
= 3339 11150
imp 11151 89
all 11152
imp 11153 89
* 1 11150
+ 11155 758
= 3544 11156
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 11154 11161
imp 11162 89
= 3339 10692
imp 11164 89
all 11165
imp 11166 89
+ 10697 758
= 3544 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11167 11173
imp 11174 89
= 3461 3446
imp 11176 89
all 11177
imp 11178 89
= 4498 4304
imp 11180 89
all 11181
imp 11182 89
* 4304 3544
s 11184
= 7 11185
imp 11186 89
all 11187
imp 11188 89
* 1 11185
+ 11190 5
= 4585 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11189 11196
imp 11197 89
= 501 1531
imp 11198 11199
imp 10928 11200
imp 11183 11201
imp 10909 11202
spec 10973 1386 11011
spec 11203 501 11204
mp 10690 11205 11036
spec 107 1655 2446
mp 11179 11206 11207
subst 10928 5 501 2446 2446
mp 11175 11208 11209
mp 11163 11210 2446
mp 11143 11148 11211
intro 11212
mp 10536 11142 11213
imp 4932 89
imp 3777 11215
spec 204 127 2446
spec 11216 1386 11217
mp 10834 11218 2446
= 3339 10791
imp 11220 89
all 11221
imp 11222 89
+ 10796 758
= 3544 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
= 142 1531
imp 11198 11232
imp 10864 11233
imp 11183 11234
imp 10913 11235
= 3339 4558
imp 11237 89
all 11238
imp 11239 89
* 1920 4585
s 11241
= 7 11242
imp 11243 89
all 11244
imp 11245 89
* 1 11242
+ 11247 5
= 4630 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 11246 11253
imp 11254 89
= 501 5
imp 10967 11256
imp 11255 11257
imp 4921 11258
imp 11240 11259
all 11260
spec 11010 127 2446
spec 11261 1386 11262
spec 11236 501 11263
mp 5727 11264 11051
mp 11179 11265 11207
subst 10864 1 501 2446 2446
mp 11231 11266 11267
mp 11163 11268 2446
mp 11074 11219 11269
intro 11270
mp 1784 11214 11271
mp 11057 11272 2446
mp 10809 11273 2446
subst 10928 5 1 11274 2446
mp 10705 11052 11275
mp 10804 11276 2446
intro 11277
mp 10809 2446 2446
intro 11279
intro 11280
mp 10811 2446 11281
intro 11282
dne 11283
mp 10809 11278 11284
intro 11285
mp 10804 2446 2446
intro 11287
intro 11288
mp 10811 2446 11289
intro 11290
dne 11291
mp 10804 11286 11292
intro 11293
mp 10812 11294 2446
mp 1845 2446 11295
intro 11296
gen 11297
mp 10814 10905 11298
intro 11299
dne 11300
intro 11301
mp 1788 2446 2446
intro 11303
intro 11304
mp 10500 2446 11305
intro 11306
dne 11307
mp 1788 11302 11308
intro 11309
mp 10499 2446 2446
intro 11311
intro 11312
mp 10500 2446 11313
intro 11314
dne 11315
mp 10499 11310 11316
intro 11317
mp 10501 11318 2446
mp 4459 2446 11319
intro 11320
gen 11321
mp 10503 10789 11322
intro 11323
dne 11324
intro 11325
intro 11326
intro 11327
intro 11328
gen 11329
gen 11330
gen 11331
mp 1997 10755 11332
intro 11333
intro 11334
intro 11335
intro 11336
intro 11337
gen 11338
gen 11339
gen 11340
gen 11341
gen 11342
gen 11343
gen 11344
mp 2011 10484 11345
intro 11346
mp 1899 2446 2446
intro 11348
intro 11349
mp 1901 2446 11350
intro 11351
dne 11352
mp 1898 11353 2446
mp 1893 2446 2446
intro 11355
intro 11356
mp 1895 2446 11357
intro 11358
dne 11359
mp 1892 11360 2446
subst 386 1 17 11361 6901
subst 5853 1 5 11354 11362
mp 37 2446 11363
intro 11364
mp 1897 2446 2446
intro 11366
intro 11367
mp 1901 2446 11368
intro 11369
dne 11370
mp 1782 11371 2446
subst 5853 1 127 11372 11362
mp 1888 2446 11373
intro 11374
dne 11375
mp 37 2446 11376
intro 11377
mp 1898 11365 11378
intro 11379
dne 11380
mp 37 2446 11381
intro 11382
mp 1891 2446 2446
intro 11384
intro 11385
mp 1895 2446 11386
intro 11387
dne 11388
mp 1890 11389 2446
subst 386 1 5 11354 6901
subst 543 1 127 11390 11391
mp 723 2446 11392
intro 11393
dne 11394
mp 37 2446 11395
intro 11396
subst 358 5 142 2446 4502
subst 5853 142 5 11398 2446
mp 37 2446 11399
intro 11400
mp 1898 11397 11401
intro 11402
dne 11403
mp 37 2446 11404
intro 11405
mp 1892 11383 11406
intro 11407
dne 11408
intro 11409
intro 11410
intro 11411
intro 11412
gen 11413
gen 11414
gen 11415
gen 11416
gen 11417
mp 1911 11347 11418
intro 11419
mp 1876 2446 2446
intro 11421
intro 11422
mp 1878 2446 11423
intro 11424
dne 11425
mp 1875 11426 2446
subst 386 1 5 11427 6901
imp 544 5675
imp 136 11429
spec 225 5 2446
spec 11430 127 11431
mp 1871 11432 2446
mp 1875 11433 2446
subst 536 5 1 11428 11434
mp 305 2446 11435
intro 11436
mp 1874 2446 2446
intro 11438
intro 11439
mp 1878 2446 11440
intro 11441
dne 11442
mp 723 11443 2446
subst 386 1 17 11444 6901
imp 10665 3771
imp 1477 11446
spec 225 17 2446
spec 11447 127 11448
mp 1867 11449 2446
subst 338 17 127 2446 2992
subst 543 127 17 11451 2446
mp 1872 2446 11452
intro 11453
mp 1889 11450 11454
subst 536 17 1 11445 11455
mp 305 2446 11456
intro 11457
mp 1875 11437 11458
intro 11459
dne 11460
intro 11461
intro 11462
intro 11463
intro 11464
gen 11465
gen 11466
gen 11467
gen 11468
mp 1887 11420 11469
intro 11470
imp 9852 10513
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 363 11479
all 11480
imp 9912 10893
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 1218 11486
imp 732 11487
all 11488
all 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11481 11496
imp 1815 1782
imp 11498 1820
imp 11499 89
imp 11500 89
imp 1814 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 363 11509
all 11510
imp 5917 1816
imp 11512 9820
imp 11513 89
imp 11514 89
imp 10257 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 1218 11520
imp 732 11521
all 11522
all 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11511 11530
all 11531
imp 9912 1789
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 363 11540
all 11541
imp 1218 10782
imp 732 11543
all 11544
all 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11542 11552
all 11553
all 11554
= 3544 1773
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 1771 11560
imp 11561 89
imp 11562 1789
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 363 11570
all 11571
imp 10406 1823
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 1218 11577
imp 732 11578
all 11579
all 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11572 11587
all 11588
all 11589
all 11590
spec 1843 142 2446
spec 11591 127 11592
spec 11555 17 11593
spec 11532 5 11594
spec 11497 1 11595
imp 1395 89
all 11597
imp 1540 89
all 11599
imp 11600 89
= 1564 1211
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 1200 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
all 11611
spec 1228 501 2446
spec 11612 142 11613
spec 11601 1 11614
imp 10770 10513
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 10540 89
all 11624
imp 11058 1781
imp 11059 386
imp 11627 89
imp 11626 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11074 358
imp 11075 386
imp 11635 89
imp 11634 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
all 11641
spec 1857 1 2446
spec 1856 142 11643
spec 11642 127 11644
spec 11633 1 11645
* 502 1564
s 11647
= 7 11648
imp 11649 89
all 11650
imp 11651 89
* 1 11648
+ 11653 5
= 1677 11654
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11652 11659
imp 11660 89
imp 11661 1823
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
spec 11667 1 2446
= 184 1767
imp 11671 89
all 11672
imp 11673 89
+ 1772 17
= 1531 11675
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 11674 11680
imp 11681 89
imp 11682 11624
imp 11683 89
spec 11618 5 2446
mp 11682 2446 2446
mp 10540 11686 2446
intro 11687
mp 11684 11685 11688
intro 11689
mp 11620 11670 11690
intro 11691
mp 11669 2446 11692
intro 11693
gen 11694
mp 11625 11646 11695
intro 11696
dne 11697
mp 11623 2446 11698
intro 11699
gen 11700
mp 11598 11615 11701
intro 11702
dne 11703
intro 11704
gen 11705
mp 1799 11596 11706
gen 11707
gen 11708
gen 11709
gen 11710
gen 11711
mp 1863 11471 11712
intro 11713
imp 4459 89
imp 4459 386
= 1 1
imp 11715 11717
imp 11718 89
imp 11716 11719
imp 11720 89
spec 1852 1 2446
mp 4459 2446 2446
intro 11723
dne 11724
intro 11725
mp 11716 2446 11726
intro 6901
mp 11718 11727 11728
intro 11729
mp 11721 11722 11730
intro 11731
mp 1854 2446 11732
intro 11733
= 5 5
imp 4459 11735
imp 11715 119
imp 11737 89
imp 11736 11738
imp 11739 89
spec 1852 5 2446
intro 4502
mp 11736 2446 11742
mp 11737 11743 11726
intro 11744
mp 11740 11741 11745
intro 11746
mp 1854 2446 11747
intro 11748
mp 11715 11734 11749
intro 11750
dne 11751
gen 11752
gen 11753
gen 11754
gen 11755
mp 1858 11714 11756
intro 11757
= 7 183
imp 11759 89
all 11760
imp 11761 89
imp 11762 1797
all 11763
imp 1602 1829
all 11765
all 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11764 11773
imp 1839 11774
all 11775
imp 1965 1973
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 9493 11784
all 11785
imp 1218 11476
imp 9539 11787
all 11788
all 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11786 11796
ind 1839
= 0 1211
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 1200 11803
imp 11804 89
imp 11805 1794
imp 9539 11806
all 11807
all 11808
imp 11809 89
all 11810
imp 11811 89
spec 11794 0 2446
* 183 0
s 11814
= 7 11815
imp 11816 89
all 11817
imp 11818 89
* 1 11815
+ 11820 5
= 0 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 11819 11826
imp 11827 89
imp 11828 11781
imp 9539 11829
all 11830
all 11831
spec 11810 0 2446
= 184 17
imp 11834 89
all 11835
imp 11836 89
spec 196 5 2446
= 2 17
imp 11839 89
all 11840
imp 11841 89
= 522 0
imp 11843 89
all 11844
imp 11845 89
imp 112 5675
imp 11846 11847
imp 123 3771
imp 3392 11849
all 11850
spec 140 6 2446
spec 11851 0 11852
spec 11848 5 11853
mp 9539 11854 2446
spec 112 5 2446
mp 11842 11855 11856
mp 11837 11838 11857
intro 11858
dne 11859
intro 11860
intro 11861
gen 11862
gen 11863
mp 11832 11833 11864
intro 11865
mp 11812 11813 11866
intro 11867
intro 11868
mp 11797 11798 11869
imp 262 11479
spec 11871 1 2446
= 25 183
imp 11873 89
all 11874
imp 11875 89
imp 136 201
imp 666 11877
spec 6744 5 6745
spec 11878 6 11879
mp 363 11880 2446
spec 117 5 2446
mp 11876 11881 11882
mp 11762 11872 11883
intro 11884
gen 11885
mp 1799 2446 11886
imp 1928 11487
all 11888
all 11889
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 5917 11083
imp 11897 9820
imp 11898 89
imp 11899 89
imp 10257 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 1218 11905
imp 1659 11906
all 11907
all 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
* 502 1531
s 11916
= 7 11917
imp 11918 89
all 11919
imp 11920 89
* 1 11917
+ 11922 5
= 1564 11923
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
imp 11921 11928
imp 11929 89
imp 11930 10513
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
= 522 258
imp 11938 89
all 11939
imp 11940 89
imp 1828 89
all 11942
imp 11943 89
imp 1915 11944
spec 11945 17 2446
spec 107 183 2446
mp 11941 11946 11947
imp 4533 11104
imp 11949 9856
imp 11950 89
imp 11951 89
imp 10349 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 1218 11957
imp 3450 11958
all 11959
all 11960
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
* 1920 5
s 11968
= 522 11969
imp 11970 89
all 11971
imp 11972 89
* 1 11969
+ 11974 127
= 17 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11973 11980
imp 11981 89
imp 1395 1218
imp 9815 11983
all 11984
all 11985
imp 11986 89
imp 11982 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
* 1655 5
s 11995
= 522 11996
imp 11997 89
all 11998
imp 11999 89
* 1 11996
+ 12001 127
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12000 12007
imp 12008 89
imp 9974 1541
all 12010
all 12011
imp 12012 89
imp 12009 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 1573 1218
imp 1524 12022
all 12023
all 12024
imp 12025 89
imp 1520 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
all 12034
= 1677 1533
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 1530 12040
imp 12041 89
imp 12042 1218
imp 1524 12043
all 12044
all 12045
imp 12046 89
imp 1520 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
all 12055
all 12056
spec 1556 17 2446
spec 12057 5 12058
spec 12035 127 12059
spec 12021 1 12060
imp 4548 11124
imp 12062 9878
imp 12063 89
imp 12064 89
imp 10886 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 1218 12070
imp 4489 12071
all 12072
all 12073
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
= 5 3466
imp 4590 12081
imp 4590 89
imp 12083 119
imp 12084 89
imp 12082 12085
imp 12086 89
imp 12087 89
imp 10989 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 1218 12093
imp 4921 12094
all 12095
all 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 4260 12070
imp 4489 12104
all 12105
all 12106
imp 12107 89
all 12108
imp 12109 89
spec 12101 5 2446
spec 12108 1 2446
* 499 4585
s 12113
= 7 12114
imp 12115 89
all 12116
imp 12117 89
* 1 12114
+ 12119 5
= 4630 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12118 12125
imp 12126 89
imp 12127 12065
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 1780 12132
imp 9970 12133
imp 1573 12093
imp 10009 12135
all 12136
spec 12137 5 2446
spec 12134 1 12138
mp 9815 12139 2446
imp 1573 4419
imp 10009 12141
all 12142
all 12143
imp 1943 1395
imp 10031 12145
all 12146
all 12147
imp 1466 1780
imp 9970 12149
imp 12148 12150
= 184 3544
imp 12152 89
all 12153
imp 12154 89
imp 10216 1540
imp 12155 12156
all 12157
all 12158
imp 4419 1573
imp 10009 12160
imp 12159 12161
all 12162
imp 10272 1573
imp 732 12164
all 12165
all 12166
imp 1395 1943
imp 666 12168
imp 12167 12169
all 12170
all 12171
= 1677 1388
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 1385 12177
imp 12178 89
imp 10364 12179
imp 732 12180
all 12181
all 12182
= 1531 1485
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 1483 12188
imp 12189 89
imp 12190 10216
imp 666 12191
imp 12183 12192
all 12193
all 12194
all 12195
imp 10967 1395
imp 732 12197
all 12198
all 12199
imp 1584 10272
imp 666 12201
imp 12200 12202
all 12203
all 12204
all 12205
all 12206
= 10980 1566
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 1563 12212
imp 12213 89
imp 12214 1395
imp 732 12215
all 12216
all 12217
= 4585 1388
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 1385 12223
imp 12224 89
imp 1584 12225
imp 666 12226
imp 12218 12227
all 12228
all 12229
all 12230
all 12231
all 12232
spec 1593 758 2446
spec 12233 501 12234
spec 12207 127 12235
spec 12196 17 12236
spec 12172 1386 12237
spec 12163 5 12238
spec 12151 1 12239
mp 12144 12240 2446
mp 9815 12241 2446
mp 1218 12242 2446
mp 1395 12140 12243
intro 12244
spec 11430 1386 11431
spec 6886 1386 6887
mp 3450 12247 2446
mp 10563 12246 12248
mp 10566 12249 2446
mp 9815 12245 12250
mp 11957 2446 12251
intro 12252
imp 4548 11117
imp 9876 543
imp 12255 89
imp 12254 12256
imp 12257 89
imp 12258 89
imp 10967 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
subst 358 5 1386 2446 4502
* 4558 4585
s 12266
= 7 12267
imp 12268 89
all 12269
imp 12270 89
* 1 12267
+ 12272 5
= 4630 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12271 12278
imp 12279 89
imp 12280 12065
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
* 3446 127
s 12286
= 7 12287
imp 12288 89
all 12289
imp 12290 89
* 1 12287
+ 12292 5
= 142 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
imp 12291 12298
imp 12299 89
= 1616 12287
imp 12301 89
all 12302
imp 12303 89
+ 12292 501
= 142 12305
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 12304 12310
imp 12311 89
* 4304 142
s 12313
= 3339 12314
imp 12315 89
all 12316
imp 12317 89
* 1 12314
+ 12319 758
= 501 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
imp 12318 12325
imp 12326 89
= 7 12314
imp 12328 89
all 12329
imp 12330 89
+ 12319 5
= 501 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12331 12337
imp 12338 89
imp 12339 4494
imp 12327 12340
* 4558 501
s 12342
= 184 12343
imp 12344 89
all 12345
imp 12346 89
* 1 12343
+ 12348 17
= 758 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12347 12354
imp 12355 89
= 7 12343
imp 12357 89
all 12358
imp 12359 89
+ 12348 5
= 758 12361
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 12360 12366
imp 12367 89
imp 12368 119
imp 12356 12369
all 12370
= 184 1952
imp 12372 89
all 12373
imp 12374 89
+ 1957 17
= 1386 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12375 12381
imp 12382 89
imp 1965 119
imp 12383 12384
all 12385
all 12386
= 1531 1338
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
imp 1336 12392
imp 12393 89
= 1531 1459
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
imp 1458 12399
imp 12400 89
imp 12401 119
imp 12394 12402
all 12403
all 12404
all 12405
spec 1472 127 2446
spec 12406 17 12407
spec 12387 1386 12408
spec 12371 142 12409
spec 12341 1 12410
mp 12312 12411 2446
= 184 1301
imp 12413 89
all 12414
imp 12415 89
* 1 1301
+ 12417 17
= 501 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12416 12423
imp 12424 89
subst 12425 5 1386 2446 2446
mp 12300 12412 12426
subst 12285 142 1 12427 2446
subst 12264 1386 5 12265 12428
mp 11957 2446 12429
intro 12430
mp 10566 12253 12431
intro 12432
dne 12433
intro 12434
intro 12435
gen 12436
gen 12437
mp 11961 12112 12438
intro 12439
mp 12110 12111 12440
intro 12441
intro 12442
mp 11986 2446 2446
intro 12444
intro 12445
mp 11988 2446 12446
intro 12447
dne 12448
mp 11986 12443 12449
intro 12450
mp 11982 2446 2446
intro 12452
intro 12453
mp 11988 2446 12454
intro 12455
dne 12456
mp 11982 12451 12457
intro 12458
mp 11989 12459 2446
mp 12103 2446 12460
intro 12461
gen 12462
mp 11991 2446 12463
intro 12464
dne 12465
mp 12080 2446 12466
intro 12467
gen 12468
mp 11994 12061 12469
intro 12470
dne 12471
mp 11967 2446 12472
intro 12473
gen 12474
mp 11937 11948 12475
intro 12476
dne 12477
mp 11915 2446 12478
intro 12479
gen 12480
mp 1834 2446 12481
intro 12482
dne 12483
mp 11896 2446 12484
intro 12485
gen 12486
mp 1837 11887 12487
intro 12488
dne 12489
intro 12490
intro 12491
gen 12492
mp 11776 11870 12493
gen 12494
gen 12495
gen 12496
gen 12497
mp 1844 11758 12498
intro 12499
* 3642 1068
+ 127 12501
= 3845 12502
imp 12503 89
imp 1598 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
* 3665 1603
+ 142 12512
= 281 12513
imp 12514 89
imp 280 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 250 12523
* 1742 3866
+ 5 12525
spec 293 12526 2446
spec 12524 127 12527
mp 1248 12528 2446
+ 17 2356
+ 12530 1604
= 12531 2462
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 1598 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
+ 17 3728
+ 12545 1622
= 12546 1625
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 3329 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
spec 12557 1 2446
mp 12505 2446 3824
intro 12561
dne 12562
mp 1598 2446 12563
* 5891 2356
+ 501 12565
+ 12566 2356
+ 12567 1604
= 12568 2462
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
+ 12567 1606
= 12531 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
+ 127 3728
+ 12584 1622
* 5924 3728
+ 758 12586
+ 12587 3728
+ 12588 1624
= 12585 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
+ 12588 1622
= 12597 3039
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
= 12585 3039
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12604 12611
imp 12596 12612
+ 142 5355
+ 12614 1660
= 12615 7093
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
+ 127 1660
= 12623 1663
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
= 12615 1663
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12630 12637
imp 12622 12638
all 12639
+ 12502 1068
+ 142 1678
= 12642 5410
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
= 12642 3452
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 5985 12656
imp 12649 12657
all 12658
all 12659
+ 1 1068
spec 693 501 2446
spec 12660 12661 12662
spec 12640 12641 12663
spec 12613 127 12664
+ 12566 1606
= 2993 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
+ 12587 1624
= 3038 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
+ 626 1622
+ 12587 17
+ 12683 1624
= 12682 12684
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12681 12691
+ 148 1660
+ 626 1662
= 12693 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 7100 12701
all 12702
+ 148 1678
+ 626 1680
= 12704 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12649 12712
all 12713
all 12714
spec 1729 501 2446
spec 12715 1 12716
spec 12703 12502 12717
spec 12692 1068 12718
+ 12566 1604
= 12720 1607
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
+ 12587 1622
= 12728 3039
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
= 3047 12674
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12735 12742
= 5970 7093
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12630 12750
all 12751
spec 494 501 2446
spec 12752 12502 12753
spec 12743 1 12754
mp 12503 2446 2446
intro 12756
intro 12757
mp 12505 2446 12758
intro 12759
dne 12760
subst 3055 3845 12502 12761 3906
mp 12727 12755 12762
mp 12673 12719 12763
mp 12583 12665 12764
= 3047 1625
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
* 501 1068
+ 12773 127
* 758 1603
+ 12775 142
= 12776 1
* 3643 1068
+ 12778 127
* 3666 1603
+ 12780 142
= 12781 1
* 17 2236
+ 12783 127
+ 12783 12784
+ 1068 12785
+ 12513 1603
= 1 12787
= 12787 1
+ 12785 1068
* 127 7744
+ 12791 142
+ 12791 12792
+ 12793 1603
= 12794 1
+ 1068 12784
+ 12783 12796
+ 12791 7161
+ 12791 1
+ 1603 12799
= 12798 12800
* 142 7754
+ 12802 8
+ 12802 1
+ 5 12804
= 12803 12805
all 12806
spec 34 12783 2446
spec 12807 1068 12808
spec 12801 12784 12809
+ 12784 1068
+ 12783 12811
+ 12792 1603
+ 12791 12813
= 12814 12799
= 12813 1
+ 1068 127
+ 12783 12817
spec 12801 127 12809
+ 12783 1621
+ 12791 4784
= 12821 12799
spec 4094 1068 4095
refl 12820
law 12824
subst 12822 1621 12817 12823 12825
+ 12792 1
+ 12791 143
= 12827 12828
+ 12802 5
+ 12830 1
= 12831 12803
all 12832
spec 23 12783 2446
spec 12833 127 12834
spec 12829 1068 12835
subst 12816 12820 12818 12826 12836
subst 12816 12818 12796 12819 12837
refl 12812
law 12839
subst 12815 12811 12796 12838 12840
+ 12793 1
+ 12791 12827
= 12842 12843
spec 12833 12784 12834
spec 12844 1068 12845
subst 12795 12812 12797 12841 12846
subst 12795 12797 12786 12810 12847
= 12787 7162
= 12513 1
+ 12783 12783
+ 127 12851
+ 12791 12791
+ 142 12853
= 12854 1
+ 127 12783
+ 12783 12856
+ 142 12791
+ 12791 12858
= 12859 12799
spec 4094 12783 4095
refl 12857
law 12862
subst 12860 12856 12784 12861 12863
+ 142 12799
= 12865 12828
spec 4020 12783 4021
spec 12866 12783 12867
subst 12855 12857 12785 12864 12868
= 12513 143
= 12512 1
* 4134 1068
+ 501 501
* 12873 1603
= 12874 1
* 142 1068
+ 12876 12876
* 501 1603
+ 12878 12878
= 12879 1
+ 12783 12876
+ 12791 12878
= 12882 12799
= 12878 1
* 17 161
* 127 8051
= 12886 340
refl 12885
law 12888
subst 12887 161 2236 8070 12889
* 2236 17
* 7744 1
* 127 595
= 12892 12893
spec 8227 142 8228
spec 12894 17 12895
* 161 17
* 8051 127
= 12898 7267
refl 12897
law 12900
subst 12899 161 2236 8070 12901
= 1 12898
* 8051 1
* 501 340
= 12904 12905
spec 8292 17 8293
spec 12906 17 12907
subst 12903 12897 12876 12908 12901
subst 12884 12897 12891 12902 12909
subst 12884 12891 12885 12896 12910
subst 12884 12885 12783 12890 12911
refl 12881
law 12913
subst 12883 12876 12783 12912 12914
+ 1 12878
= 12879 12916
refl 12877
law 12918
subst 12917 12876 12783 12912 12919
subst 12880 12881 12851 12915 12920
* 12873 1
+ 595 595
= 12922 12923
+ 758 5
* 12925 1
+ 761 59
= 12926 12927
all 12928
spec 80 142 2446
spec 12929 142 12930
spec 12924 1068 12931
subst 12875 12877 12851 12921 12932
* 1 1603
= 12512 12934
= 3665 1
* 2744 501
= 12937 1
* 51 501
+ 12939 12939
= 12940 1
+ 501 12939
= 12942 4017
spec 56 142 2446
refl 4200
law 12945
subst 12943 4048 142 12944 12946
+ 1 12939
= 12940 12948
refl 4197
law 12950
subst 12949 4048 142 12944 12951
subst 12941 4200 4134 12947 12952
spec 3285 142 3292
subst 12938 4197 4134 12953 12954
= 3665 6331
refl 3642
law 12957
subst 12956 384 2744 2760 12958
subst 12936 4194 4134 12955 12959
refl 12501
law 12961
subst 12935 3642 4134 12960 12962
subst 12871 12872 12851 12933 12963
refl 12502
law 12965
subst 12870 12501 12851 12964 12966
subst 12850 12852 12785 12869 12967
refl 12641
law 12969
subst 12849 12502 12785 12968 12970
subst 12789 12790 12786 12848 12971
subst 12788 12641 12786 12972 12970
+ 1068 12851
+ 12974 127
+ 1603 12853
+ 12976 142
= 12977 1
+ 12851 127
+ 1068 12979
+ 12853 142
+ 1603 12981
= 12982 7161
+ 12853 1
+ 12791 12799
= 12984 12985
spec 12833 12783 12834
spec 12986 127 12987
refl 12980
law 12989
subst 12983 12979 12785 12988 12990
+ 12976 1
+ 1603 12984
= 12992 12993
+ 2356 5
+ 12995 1
= 12996 7172
all 12997
spec 23 1068 2446
spec 12998 12851 12999
spec 12994 127 13000
subst 12978 12980 12786 12991 13001
= 12781 4093
= 12780 1
* 4135 1068
+ 51 12873
* 13006 1603
= 13007 1
* 51 1068
+ 13009 12872
* 51 1603
+ 13011 12874
= 13012 1
+ 1068 12872
+ 1603 12874
= 13015 7161
refl 13014
law 13017
subst 13016 12872 12851 12933 13018
+ 1 12874
= 13012 13020
spec 56 1068 2446
refl 13010
law 13023
subst 13021 13009 1068 13022 13024
subst 13013 13014 12974 13019 13025
* 13006 1
+ 55 12922
= 13027 13028
spec 3290 4134 3291
spec 13029 1068 13030
subst 13008 13010 12974 13026 13031
= 12780 12934
= 3666 1
+ 12873 51
= 13035 1
+ 501 246
+ 51 4017
= 13037 13038
+ 758 8
+ 5 6735
= 13040 13041
all 13042
spec 34 142 2446
spec 13043 51 13044
spec 13039 142 13045
+ 501 51
+ 501 13047
= 13048 4017
spec 6427 51 6428
refl 4145
law 13051
subst 13049 4097 4002 13050 13052
+ 12873 1
+ 501 4017
= 13054 13055
+ 12925 1
= 13057 13040
all 13058
spec 23 142 2446
spec 13059 142 13060
spec 13056 51 13061
subst 13036 4145 4010 13053 13062
subst 13036 4010 4135 13046 13063
= 3666 4190
refl 3643
law 13066
subst 13065 3642 4134 12960 13067
subst 13034 4140 4135 13064 13068
refl 12778
law 13070
subst 13033 3643 4135 13069 13071
subst 13004 13005 12974 13032 13072
refl 12779
law 13074
subst 13003 12778 12974 13073 13075
subst 12782 12975 12786 13002 13076
subst 12782 12786 12641 12973 13077
+ 12934 142
= 13079 12781
refl 501
law 13081
subst 2651 501 3643 2446 13082
subst 13080 3643 501 13083 13075
subst 12777 12779 12641 13078 13084
* 1531 3728
+ 13086 17
+ 13087 1622
= 13088 3039
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
spec 3903 1068 3904
spec 13095 127 13096
subst 12772 12774 12641 13085 13097
subst 12604 127 127 2776 13098
mp 12575 12765 13099
mp 12538 12564 13100
intro 13101
mp 12541 12560 13102
intro 13103
mp 12559 2446 13104
intro 13105
gen 13106
mp 12508 2446 13107
intro 13108
dne 13109
mp 12544 2446 13110
intro 13111
gen 13112
mp 12511 12529 13113
intro 13114
dne 13115
intro 13116
intro 13117
gen 13118
gen 13119
gen 13120
gen 13121
mp 1765 12500 13122
intro 13123
* 127 0
+ 1321 13125
+ 5 340
= 13126 13127
imp 13128 89
all 13129
imp 13130 89
spec 1736 0 2446
* 17 0
+ 281 13133
+ 1 69
= 13134 13135
spec 13129 5 2446
= 13126 1
+ 1 7563
+ 5 306
= 1 13140
= 13140 8
refl 13135
law 13143
subst 13142 69 7563 7564 13144
subst 13141 13135 13139 13145 13144
+ 13139 0
add0 13139
law 13148
+ 13139 13133
+ 5 2241
+ 13151 13125
+ 13151 1
= 13152 13153
mul0 17
law 13155
refl 13150
law 13157
subst 13154 13133 0 13156 13158
+ 1 13125
= 13126 13160
= 1321 1
+ 7563 1
+ 2241 1
+ 1 2241
= 13164 13165
spec 15 7563 2446
spec 13166 1 13167
= 1321 13
refl 281
law 13170
subst 13169 69 7563 7564 13171
subst 13162 13163 13139 13168 13172
refl 13134
law 13174
subst 13161 281 13139 13173 13175
subst 13138 13150 13147 13159 13176
subst 13138 13147 13139 13149 13177
subst 13138 13139 13135 13146 13178
mp 13136 13137 13179
intro 13180
mp 13131 13132 13181
intro 13182
gen 13183
gen 13184
gen 13185
mp 1741 13124 13186
intro 13187
+ 6325 759
+ 6328 761
= 13189 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
+ 7393 1604
+ 6934 1606
= 13198 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
= 6326 13190
imp 13207 89
all 13208
imp 13209 89
spec 13204 5 2446
spec 13208 1 2446
+ 604 17
+ 6298 127
= 13214 1
+ 605 17
+ 3020 127
= 13217 1
= 1 6329
subst 13219 1718 6332 6402 6399
+ 6336 17
+ 6338 142
+ 13222 127
= 13223 1
+ 6331 626
+ 6338 6328
= 13226 6339
refl 13225
law 13228
subst 13227 626 594 6397 13229
+ 13222 1
+ 6338 143
= 13231 13232
+ 9233 5
+ 13234 1
+ 9233 8
= 13235 13236
all 13237
spec 23 6331 2446
spec 13238 127 13239
spec 13233 17 13240
subst 13224 13225 6332 13230 13241
= 13217 4758
refl 13216
law 13244
subst 13243 605 6336 6362 13245
subst 13218 13221 6332 13242 13246
subst 13218 6332 1718 13220 13247
= 13214 4758
refl 13213
law 13250
subst 13249 604 605 2446 13251
subst 13215 13216 1718 13248 13252
= 1 13214
+ 6413 17
+ 6410 501
+ 13256 127
= 13257 1
+ 6405 148
+ 6410 6325
= 13260 6415
refl 13259
law 13262
subst 13261 148 591 6448 13263
+ 13256 1
+ 6410 4017
= 13265 13266
+ 9165 5
+ 13268 1
+ 9165 8
= 13269 13270
all 13271
spec 23 6405 2446
spec 13272 142 13273
spec 13267 17 13274
subst 13258 13259 6406 13264 13275
subst 13249 604 6413 6461 13251
subst 13215 13255 6406 13276 13277
subst 13254 13213 6406 13278 13251
subst 6327 6406 13213 13279 6453
subst 6327 13213 1718 13253 13280
mp 1719 13212 13281
intro 13282
mp 13210 13211 13283
intro 13284
mp 13206 2446 13285
intro 13286
gen 13287
mp 608 2446 13288
intro 13289
dne 13290
mp 13197 2446 13291
intro 13292
gen 13293
mp 611 2446 13294
intro 13295
dne 13296
intro 13297
gen 13298
gen 13299
gen 13300
gen 13301
mp 1730 13188 13302
intro 13303
imp 11762 1648
all 13305
imp 1602 1702
all 13307
all 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 13306 13315
imp 1712 13316
all 13317
imp 9493 3416
all 13319
imp 9539 3366
all 13321
all 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13320 13329
ind 1712
imp 11805 1645
imp 9539 13332
all 13333
all 13334
imp 13335 89
all 13336
imp 13337 89
spec 13327 0 2446
imp 11828 3413
imp 9539 13340
all 13341
all 13342
spec 13336 0 2446
mp 13343 13344 11864
intro 13345
mp 13338 13339 13346
intro 13347
intro 13348
mp 13330 13331 13349
imp 3365 89
all 13351
imp 13352 89
imp 262 13353
spec 13354 1 2446
mp 11762 13355 11883
intro 13356
gen 13357
mp 1650 2446 13358
imp 1218 4440
imp 1928 13360
all 13361
all 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 1218 6175
imp 1659 13370
all 13371
all 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 1701 89
all 13380
imp 13381 89
imp 1915 13382
spec 13383 17 2446
mp 11941 13384 11947
= 5947 4748
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 4921 13392
+ 4558 1
= 13394 17
imp 13395 89
all 13396
imp 13397 89
+ 1621 4609
+ 3466 4611
= 13399 13400
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 13395 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13398 13413
imp 13414 89
imp 13393 13415
imp 13416 89
imp 13417 89
imp 9640 13418
imp 13419 89
imp 1218 13420
imp 3450 13421
all 13422
all 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
= 4610 4830
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 4604 13437
+ 4600 1
= 13439 17
imp 13440 89
all 13441
imp 13442 89
+ 1621 4643
+ 3544 4645
= 13444 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13440 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13443 13458
imp 13459 89
imp 13438 13460
imp 13461 89
imp 13462 89
imp 9692 13463
imp 13464 89
imp 1218 13465
imp 4489 13466
all 13467
all 13468
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
s 3544
= 184 13476
imp 13477 89
all 13478
imp 13479 89
= 4644 4849
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13480 13487
+ 13476 1
= 13489 17
imp 13490 89
all 13491
imp 13492 89
* 10980 5
+ 1621 13494
* 10980 1
+ 4585 13496
= 13495 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13490 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13493 13510
imp 13511 89
imp 13488 13512
imp 13513 89
imp 13514 89
imp 9717 13515
imp 13516 89
imp 1218 13517
imp 4921 13518
all 13519
all 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 4260 13465
imp 4489 13528
all 13529
all 13530
imp 13531 89
all 13532
imp 13533 89
spec 13525 5 2446
spec 13532 1 2446
+ 2356 4609
= 13537 4830
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 10156 13544
= 13439 127
imp 13546 89
all 13547
imp 13548 89
imp 13546 13453
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13549 13554
imp 13555 89
imp 13545 13556
imp 13557 89
imp 13558 89
imp 9692 13559
imp 13560 89
imp 1780 13561
imp 9970 13562
imp 1573 13517
imp 10009 13564
all 13565
spec 13566 5 2446
spec 13563 1 13567
mp 9815 13568 2446
mp 1395 13569 12243
intro 13570
mp 9815 13571 12250
mp 13420 2446 13572
intro 13573
+ 1068 4609
= 13575 4711
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 4608 13582
= 13439 5
imp 13584 89
all 13585
imp 13586 89
+ 4461 4643
= 13588 13445
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13584 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13587 13601
imp 13602 89
imp 13583 13603
imp 13604 89
imp 13605 89
imp 12155 13606
imp 13607 89
= 4498 4600
imp 13609 89
all 13610
imp 13611 89
* 1677 1677
+ 13613 4609
= 13614 4830
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13612 13621
= 13439 1564
imp 13623 89
all 13624
imp 13625 89
imp 13623 13453
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13626 13631
imp 13632 89
imp 13622 13633
imp 13634 89
imp 13635 89
imp 9692 13636
imp 13637 89
subst 13638 142 1 12427 2446
subst 13608 1386 5 12265 13639
mp 13420 2446 13640
intro 13641
mp 10566 13574 13642
intro 13643
dne 13644
intro 13645
intro 13646
gen 13647
gen 13648
mp 13424 13536 13649
intro 13650
mp 13534 13535 13651
intro 13652
intro 13653
mp 11986 13654 12449
intro 13655
mp 11982 13656 12457
intro 13657
mp 11989 13658 2446
mp 13527 2446 13659
intro 13660
gen 13661
mp 11991 2446 13662
intro 13663
dne 13664
mp 13475 2446 13665
intro 13666
gen 13667
mp 11994 12061 13668
intro 13669
dne 13670
mp 13430 2446 13671
intro 13672
gen 13673
mp 3755 13385 13674
intro 13675
dne 13676
mp 13379 2446 13677
intro 13678
gen 13679
mp 1707 2446 13680
intro 13681
dne 13682
mp 13369 2446 13683
intro 13684
gen 13685
mp 1710 13359 13686
intro 13687
dne 13688
intro 13689
intro 13690
gen 13691
mp 13318 13350 13692
gen 13693
gen 13694
gen 13695
mp 1716 13304 13696
intro 13697
imp 1780 89
all 13699
imp 1573 89
all 13701
imp 13702 89
= 1677 1211
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 1200 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
all 13713
spec 1228 758 2446
spec 13714 501 13715
spec 13703 5 13716
= 184 1268
imp 13718 89
all 13719
imp 13720 89
+ 6127 17
= 758 13722
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
imp 13721 13727
imp 13728 89
* 499 758
s 13730
= 184 13731
imp 13732 89
all 13733
imp 13734 89
* 1 13731
+ 13736 17
= 1386 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 13735 13742
imp 13743 89
= 7 13731
imp 13745 89
all 13746
imp 13747 89
+ 13736 5
= 1386 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 13748 13754
imp 13755 89
imp 13756 119
imp 13744 13757
* 502 1386
s 13759
= 184 13760
imp 13761 89
all 13762
imp 13763 89
* 1 13760
+ 13765 17
= 1531 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 13764 13771
imp 13772 89
= 7 13760
imp 13774 89
all 13775
imp 13776 89
+ 13765 5
= 1531 13778
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 13777 13783
imp 13784 89
imp 13785 119
imp 13773 13786
all 13787
imp 9852 119
imp 10826 13789
all 13790
all 13791
= 1677 1338
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 1336 13797
imp 13798 89
= 1677 1459
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 1458 13804
imp 13805 89
imp 13806 119
imp 13799 13807
all 13808
all 13809
all 13810
spec 1472 501 2446
spec 13811 142 13812
spec 13792 17 13813
spec 13788 1 13814
spec 13758 5 13815
= 500 501
imp 13817 89
all 13818
imp 13819 89
imp 10770 13756
imp 13820 13821
imp 1943 1540
imp 1524 13823
all 13824
spec 13825 17 2446
spec 13822 1 13826
mp 9754 13827 2446
mp 1780 13828 2446
mp 6135 13816 13829
mp 13729 13830 2446
subst 10770 1 5 13831 2446
mp 11682 2446 13832
intro 13833
gen 13834
mp 13700 13717 13835
intro 13836
dne 13837
intro 13838
intro 13839
intro 13840
gen 13841
gen 13842
gen 13843
gen 13844
gen 13845
gen 13846
gen 13847
mp 1594 13698 13848
intro 13849
imp 1252 979
imp 250 13851
all 13852
+ 6851 1
= 13854 5
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13853 13859
imp 13860 89
imp 13861 89
imp 250 13862
imp 13863 89
imp 13864 89
all 13865
+ 758 127
+ 13867 1
= 13868 5
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 1183 13873
imp 13874 89
imp 13875 89
imp 250 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
spec 1193 128 2446
spec 13881 5 13882
* 502 5
s 13884
= 500 13885
imp 13886 89
all 13887
imp 13888 89
* 1 13885
+ 13890 142
= 17 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13889 13896
imp 13897 89
imp 8543 12022
all 13899
all 13900
imp 13901 89
imp 13898 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 1540 1492
imp 1524 13911
all 13912
all 13913
imp 13914 89
all 13915
imp 2460 979
imp 250 13917
all 13918
imp 1573 1492
imp 8543 13920
all 13921
all 13922
imp 13923 89
all 13924
imp 13925 89
imp 6739 13926
imp 13919 13927
imp 250 13928
imp 1943 1492
imp 732 13930
all 13931
all 13932
imp 13933 89
all 13934
imp 13935 89
imp 9990 13936
imp 1183 13937
imp 250 13938
all 13939
= 4982 5
imp 13941 89
all 13942
imp 13943 89
= 3466 1388
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 1385 13949
imp 13950 89
imp 13951 1492
imp 732 13952
all 13953
all 13954
imp 13955 89
all 13956
imp 13957 89
imp 13944 13958
imp 1183 13959
imp 250 13960
all 13961
all 13962
spec 1505 142 2446
spec 13963 127 13964
spec 13940 17 13965
spec 13929 1 13966
mp 250 13967 2446
mp 13853 13968 2446
= 4017 6851
imp 13970 89
all 13971
imp 13972 89
= 6735 13867
imp 13974 89
all 13975
imp 13976 89
imp 13872 6739
imp 13977 13978
= 5544 17
imp 13980 89
all 13981
imp 13982 89
imp 123 9990
imp 13983 13984
all 13985
spec 140 142 2446
spec 13986 5123 13987
spec 13979 1 13988
= 5123 5123
spec 13971 5 2446
refl 5123
law 13992
mp 13990 13991 13993
intro 13994
mp 13973 13989 13995
mp 13858 13996 2446
mp 5735 13969 13997
= 1616 11969
imp 13999 89
all 14000
imp 14001 89
+ 11974 501
= 17 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14002 14008
imp 14009 89
imp 1943 1218
imp 9815 14011
all 14012
all 14013
imp 14014 89
imp 14010 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
* 502 127
s 14024
= 500 14025
imp 14026 89
all 14027
imp 14028 89
* 1 14025
+ 14030 142
= 5 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14029 14036
imp 14037 89
= 142 4412
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 4410 14043
imp 14044 89
= 127 4412
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 4410 14050
imp 14051 89
imp 14045 14052
imp 8543 14053
all 14054
all 14055
imp 14056 89
imp 14038 14057
imp 14058 89
imp 14059 89
all 14060
imp 2460 1107
imp 250 14062
all 14063
= 8 758
imp 14065 89
all 14066
imp 14067 89
imp 14068 1369
imp 250 14069
all 14070
= 184 10068
imp 14072 89
all 14073
imp 14074 89
+ 10073 17
= 5 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
= 501 1388
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 1385 14088
imp 14089 89
imp 14090 1402
imp 9815 14091
all 14092
all 14093
imp 14094 89
imp 14083 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 1180 14100
imp 14071 14101
imp 301 14102
imp 1180 1256
imp 250 14104
all 14105
= 5 13722
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 13721 14111
imp 14112 89
= 758 1533
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 1530 14118
imp 14119 89
= 127 1533
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 1530 14125
imp 14126 89
imp 14120 14127
imp 732 14128
all 14129
all 14130
imp 14131 89
imp 14113 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 1252 14137
imp 14106 14138
imp 1248 14139
all 14140
spec 1418 1 2446
spec 1417 5 14142
spec 14141 127 14143
spec 14103 17 14144
mp 328 14145 2446
mp 14064 14146 2446
= 13868 17
imp 14148 89
all 14149
imp 14150 89
= 128 13867
imp 14152 89
all 14153
imp 14154 89
+ 1386 142
= 143 14156
imp 14157 89
all 14158
imp 14159 89
+ 14156 1
= 14161 5
imp 14162 89
all 14163
imp 14164 89
imp 14165 1477
imp 14160 14166
= 4017 17
imp 14168 89
all 14169
imp 14170 89
imp 123 5735
imp 14171 14172
all 14173
spec 140 17 2446
spec 14174 6851 14175
spec 14167 5 14176
+ 17 501
= 14178 6851
spec 14153 501 2446
spec 4759 501 4760
mp 14179 14180 14181
intro 14182
mp 14155 14177 14183
mp 14151 14184 2446
mp 132 14147 14185
= 3339 11996
imp 14187 89
all 14188
imp 14189 89
+ 12001 758
= 17 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 14190 14196
imp 14197 89
imp 10216 1218
imp 9974 14199
all 14200
all 14201
imp 14202 89
imp 14198 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
spec 14209 1 2446
imp 1573 14052
imp 8543 14213
all 14214
all 14215
imp 14216 89
imp 14038 14217
imp 14218 89
spec 14018 17 2446
mp 14038 2446 2446
= 522 1531
imp 14222 89
all 14223
imp 14224 89
= 501 1958
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 1956 14230
imp 14231 89
= 142 1958
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 1956 14237
imp 14238 89
imp 14232 14239
imp 14225 14240
= 501 1533
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 1530 14246
imp 14247 89
imp 14120 14248
imp 9974 14249
all 14250
spec 14251 5 2446
spec 14241 1 14252
mp 8543 14253 2446
imp 1814 14232
imp 14225 14255
imp 10216 14120
imp 9974 14257
all 14258
spec 14259 5 2446
spec 14256 1 14260
mp 8543 14261 2446
mp 1573 14262 2446
mp 14045 14254 14263
intro 14264
intro 14265
gen 14266
gen 14267
mp 14216 14221 14268
intro 14269
mp 14219 14220 14270
intro 14271
mp 14020 14212 14272
intro 14273
intro 14274
mp 14056 2446 2446
intro 14276
intro 14277
mp 14058 2446 14278
intro 14279
dne 14280
mp 14056 14275 14281
intro 14282
intro 14221
intro 14284
mp 14058 2446 14285
intro 14286
dne 14287
mp 14038 14283 14288
intro 14289
mp 14059 14290 2446
mp 14211 2446 14291
intro 14292
gen 14293
mp 14061 14186 14294
intro 14295
dne 14296
mp 14023 2446 14297
intro 14298
gen 14299
mp 13916 13998 14300
intro 14301
dne 14302
intro 14303
mp 13858 2446 2446
intro 14305
intro 14306
mp 13860 2446 14307
intro 14308
dne 14309
mp 13858 14304 14310
intro 14311
mp 13853 2446 2446
intro 14313
intro 14314
mp 13860 2446 14315
intro 14316
dne 14317
mp 13853 14312 14318
intro 14319
mp 13861 2446 2446
intro 14321
intro 14322
mp 13863 2446 14323
intro 14324
dne 14325
mp 13861 14320 14326
intro 14327
mp 250 2446 2446
intro 14329
intro 14330
mp 13863 2446 14331
intro 14332
dne 14333
mp 250 14328 14334
intro 14335
mp 13864 14336 2446
mp 13910 2446 14337
intro 14338
gen 14339
mp 13866 13883 14340
intro 14341
dne 14342
gen 14343
gen 14344
gen 14345
gen 14346
mp 1557 13850 14347
intro 14348
imp 1540 14052
imp 2154 14350
all 14351
all 14352
imp 14353 89
all 14354
imp 14355 89
imp 1180 14356
all 14357
spec 14357 5 2446
mp 8322 14359 8344
intro 14360
imp 2355 14350
all 14362
all 14363
imp 14364 89
all 14365
imp 14366 89
imp 280 14367
imp 14357 14368
all 14369
imp 9539 1493
all 14371
all 14372
imp 14373 89
all 14374
imp 14375 89
imp 11842 14376
ind 14357
imp 4419 11805
imp 9539 14379
all 14380
all 14381
spec 14374 0 2446
mp 14382 14383 11864
intro 14384
intro 14385
mp 14377 14378 14386
mp 1180 2446 2446
imp 1573 1402
imp 1602 14389
all 14390
all 14391
imp 14392 89
all 14393
imp 14394 89
imp 1965 89
all 14396
spec 11601 5 11614
imp 1943 14127
imp 1928 14399
all 14400
all 14401
imp 14402 89
all 14403
imp 14404 89
= 184 6219
imp 14406 89
all 14407
imp 14408 89
+ 6224 17
= 5 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14409 14415
imp 14416 89
imp 14248 14127
imp 1524 14418
all 14419
all 14420
imp 14421 89
imp 14417 14422
imp 14423 89
imp 14424 89
all 14425
imp 2460 2221
imp 250 14427
all 14428
* 502 758
s 14430
= 184 14431
imp 14432 89
all 14433
imp 14434 89
* 1 14431
+ 14436 17
= 5 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14435 14442
imp 14443 89
= 758 1566
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 1563 14449
imp 14450 89
= 127 1566
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
imp 1563 14456
imp 14457 89
imp 14451 14458
imp 8543 14459
all 14460
all 14461
imp 14462 89
imp 14444 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 2460 14468
imp 14429 14469
imp 728 14470
imp 1180 2650
imp 250 14472
all 14473
= 5 11675
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 11674 14479
imp 14480 89
= 1386 1936
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 1934 14486
imp 14487 89
= 127 1936
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 1934 14493
imp 14494 89
imp 14488 14495
imp 732 14496
all 14497
all 14498
imp 14499 89
imp 14481 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
imp 14068 14505
imp 14474 14506
imp 3641 14507
all 14508
imp 10286 1402
imp 732 14510
all 14511
all 14512
imp 14513 89
imp 1379 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 1180 14519
imp 1372 14520
imp 301 14521
all 14522
all 14523
spec 1418 5 2446
spec 14524 127 14525
spec 14509 17 14526
spec 14471 1 14527
mp 1248 14528 2446
= 8 1386
imp 14530 89
all 14531
imp 14532 89
imp 14533 2221
imp 250 14534
spec 14535 1 2446
mp 250 14536 2446
= 143 758
imp 14538 89
all 14539
imp 14540 89
imp 5735 123
imp 2456 14542
spec 139 127 6796
spec 14543 501 14544
mp 1252 14545 2446
mp 14541 14546 2446
mp 14068 14537 14547
intro 14548
intro 14549
gen 14550
mp 1259 14529 14551
= 5544 142
imp 14553 89
all 14554
imp 14555 89
imp 13944 123
imp 10563 14557
spec 139 758 6796
spec 14558 127 14559
* 499 1386
s 14561
= 7 14562
imp 14563 89
all 14564
imp 14565 89
* 1 14562
+ 14567 5
= 1531 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14566 14573
imp 14574 89
imp 14575 5292
imp 1573 5269
all 14577
imp 13710 5241
all 14579
all 14580
spec 1423 758 2446
spec 14581 501 14582
spec 14578 17 14583
spec 14576 1 14584
mp 1965 14585 2446
mp 14533 14560 14586
mp 14556 14587 2446
mp 1252 14552 14588
imp 10216 14458
imp 1659 14590
all 14591
all 14592
imp 14593 89
all 14594
imp 14595 89
spec 14594 1 2446
= 758 9845
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 9843 14602
imp 14603 89
= 142 9845
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 9843 14609
imp 14610 89
imp 14604 14611
imp 10830 14612
= 501 1936
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 1934 14618
imp 14619 89
imp 14488 14620
imp 9815 14621
all 14622
spec 14623 5 2446
spec 14613 1 14624
mp 1524 14625 2446
imp 9912 14604
imp 10830 14627
imp 10272 14488
imp 9815 14629
all 14630
spec 14631 5 2446
spec 14628 1 14632
mp 1524 14633 2446
mp 1943 14634 2446
mp 14248 14626 14635
intro 14636
spec 11430 501 11431
spec 6886 501 6887
mp 1928 14639 2446
mp 8425 14638 14640
mp 10536 14641 2446
mp 1524 14637 14642
mp 14127 2446 14643
intro 14644
* 6 1531
s 14646
= 184 14647
imp 14648 89
all 14649
imp 14650 89
* 1 14647
+ 14652 17
= 142 14653
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 14651 14658
imp 14659 89
subst 358 5 501 2446 4502
= 7 10583
imp 14662 89
all 14663
imp 14664 89
+ 10588 5
= 1677 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 14665 14671
imp 14672 89
* 1655 1531
s 14674
= 7 14675
imp 14676 89
all 14677
imp 14678 89
* 1 14675
+ 14680 5
= 142 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14679 14686
imp 14687 89
= 1616 10606
imp 14689 89
all 14690
imp 14691 89
+ 10611 501
= 3466 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14692 14698
imp 14699 89
imp 10619 4932
imp 14700 14701
= 184 11150
imp 14703 89
all 14704
imp 14705 89
+ 11155 17
= 3544 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14706 14712
imp 14713 89
= 7 11150
imp 14715 89
all 14716
imp 14717 89
+ 11155 5
= 3544 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14718 14724
imp 14725 89
imp 14726 119
imp 14714 14727
all 14728
= 184 10336
imp 14730 89
all 14731
imp 14732 89
+ 10341 17
= 4585 14734
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 14733 14739
imp 14740 89
imp 10349 119
imp 14741 14742
all 14743
all 14744
= 4630 1338
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 1336 14750
imp 14751 89
= 4630 1459
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 1458 14757
imp 14758 89
imp 14759 119
imp 14752 14760
all 14761
all 14762
all 14763
spec 1472 1564 2446
spec 14764 1531 14765
spec 14745 501 14766
spec 14729 127 14767
spec 14702 1 14768
mp 10596 14769 2446
mp 14673 14770 2446
subst 14688 127 1 14771 2446
intro 14772
* 6 1677
s 14774
= 184 14775
imp 14776 89
all 14777
imp 14778 89
* 1 14775
+ 14780 17
= 3466 14781
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
imp 14779 14786
imp 14787 89
subst 2651 501 5 14661 13082
subst 14788 5 501 14789 2446
mp 14673 14773 14790
subst 14660 501 5 14661 14791
mp 14127 2446 14792
intro 14793
mp 10536 14645 14794
intro 14795
dne 14796
intro 14797
intro 14798
gen 14799
gen 14800
mp 14402 14597 14801
intro 14802
intro 14803
mp 14421 2446 2446
intro 14805
intro 14806
mp 14423 2446 14807
intro 14808
dne 14809
mp 14421 14804 14810
intro 14811
mp 14417 2446 2446
intro 14813
intro 14814
mp 14423 2446 14815
intro 14816
dne 14817
mp 14417 14812 14818
intro 14819
mp 14424 14820 2446
mp 14596 2446 14821
intro 14822
gen 14823
mp 14426 14589 14824
intro 14825
dne 14826
mp 14405 2446 14827
intro 14828
gen 14829
mp 14397 14398 14830
intro 14831
dne 14832
mp 14395 2446 14833
intro 14834
gen 14835
mp 14355 14388 14836
intro 14837
dne 14838
intro 14839
imp 201 123
imp 11876 14841
spec 139 208 6796
spec 14842 17 14843
spec 117 1 2446
mp 117 14844 14845
mp 280 14846 2446
mp 1180 14840 14847
intro 14848
intro 14849
gen 14850
mp 14370 14387 14851
mp 14358 14361 14852
intro 14853
intro 14854
intro 14855
gen 14856
gen 14857
gen 14858
gen 14859
mp 1506 14349 14860
intro 14861
+ 1346 5
= 14863 501
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 1458 14868
imp 14869 89
+ 1346 17
= 14871 501
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 1336 14876
imp 14877 89
= 522 6219
imp 14879 89
all 14880
imp 14881 89
* 6219 1
+ 14883 127
= 14884 758
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14882 14889
imp 14890 89
+ 14883 5
= 14892 758
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 6223 14897
imp 14898 89
imp 14899 543
imp 14891 14900
* 14431 1
+ 14902 17
= 14903 1386
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
imp 14435 14908
imp 14909 89
= 7 14431
imp 14911 89
all 14912
imp 14913 89
+ 14902 5
= 14915 1386
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
imp 14914 14920
imp 14921 89
imp 14922 119
imp 14910 14923
all 14924
= 1429 1531
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
imp 1428 14930
imp 14931 89
= 264 1531
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 262 14937
imp 14938 89
imp 14939 119
imp 14932 14940
all 14941
all 14942
spec 1448 142 2446
spec 14943 1195 14944
spec 14925 5 14945
spec 14901 1 14946
imp 6232 14899
* 1381 1
+ 14949 5
= 14950 1386
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
imp 1385 14955
imp 14956 89
imp 1395 14957
all 14958
= 1531 1211
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 1200 14964
imp 14965 89
= 1202 1531
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 1200 14971
imp 14972 89
imp 14966 14973
all 14974
all 14975
spec 1453 142 2446
spec 14976 127 14977
spec 14959 17 14978
spec 14948 5 14979
mp 1345 14980 2446
mp 14878 14947 14981
spec 14948 1 14979
mp 1466 14983 2446
mp 14870 14982 14984
intro 14985
intro 14986
gen 14987
gen 14988
gen 14989
gen 14990
gen 14991
mp 1473 14862 14992
intro 14993
mp 1200 2446 2446
intro 14995
intro 14996
mp 1217 2446 14997
intro 14998
dne 14999
mp 1200 2446 15000
mp 1215 2446 2446
intro 15002
intro 15003
mp 1217 2446 15004
intro 15005
dne 15006
spec 14873 1 2446
* 1304 5
+ 15009 17
= 15010 1
subst 1781 142 1211 2446 3983
= 15010 42
= 1346 1337
spec 66 1196 2446
spec 15014 1 15015
refl 1202
law 15017
subst 15013 1201 1210 15016 15018
subst 15011 1211 142 15012 15019
mp 1203 15008 15020
intro 15021
mp 14875 2446 15022
intro 15023
gen 15024
mp 1214 15007 15025
intro 15026
dne 15027
mp 1206 15001 15028
intro 15029
intro 15030
gen 15031
gen 15032
gen 15033
gen 15034
mp 1454 14994 15035
intro 15036
imp 512 89
all 15038
+ 507 17
= 508 15040
= 4093 4758
imp 15042 1845
= 6426 13
imp 15044 11256
all 15045
spec 46 127 2446
spec 15046 17 15047
spec 15043 507 15048
* 502 17
+ 15050 142
= 15051 1
= 758 1
* 502 1
+ 15054 127
+ 15050 127
= 15055 15056
imp 1180 543
imp 136 15058
spec 229 5 2446
spec 15059 1 15060
+ 13884 127
= 15062 758
+ 15054 142
= 15064 758
imp 15065 219
imp 15063 15066
imp 3727 15067
= 1616 1655
imp 15069 89
all 15070
imp 15071 89
+ 11968 142
= 15073 1386
* 1920 1
+ 15075 501
= 15076 1386
imp 15077 219
imp 15074 15078
imp 15072 15079
all 15080
= 3339 3446
imp 15082 89
all 15083
imp 15084 89
+ 11995 501
= 15086 1531
* 1655 1
+ 15088 17
= 15089 1531
imp 15090 219
imp 15087 15091
imp 15085 15092
all 15093
all 15094
= 500 4304
imp 15096 89
all 15097
imp 15098 89
* 3446 5
+ 15100 127
= 15101 1564
* 3446 1
+ 15103 17
= 15104 1564
imp 15105 219
imp 15102 15106
imp 15099 15107
all 15108
all 15109
all 15110
= 508 1677
= 511 1677
imp 15113 219
imp 15112 15114
imp 506 15115
all 15116
all 15117
all 15118
all 15119
spec 520 501 2446
spec 15120 142 15121
spec 15111 17 15122
spec 15095 127 15123
spec 15081 1 15124
spec 15068 5 15125
mp 3596 15126 2446
mp 512 15127 2446
mp 509 15128 2446
mp 123 15061 15129
= 15051 758
= 15055 758
imp 15132 1180
imp 15131 15133
imp 6629 15134
+ 11968 501
= 15136 1386
+ 15075 142
= 15138 1386
imp 15139 219
imp 15137 15140
imp 9963 15141
all 15142
= 1672 3446
imp 15144 89
all 15145
imp 15146 89
+ 11995 758
= 15148 1531
imp 15149 15091
imp 15147 15150
all 15151
all 15152
spec 15111 127 15122
spec 15153 17 15154
spec 15143 5 15155
spec 15135 1 15156
mp 506 15157 2446
mp 509 15158 2446
mp 512 15159 2446
mp 219 15130 15160
subst 358 5 1 15161 4502
subst 386 1 5 15162 6901
refl 15040
law 15164
subst 15057 5 1 15163 15165
= 1 15062
refl 511
law 15168
subst 15167 511 501 2446 15169
subst 15053 511 15040 15166 15170
subst 15052 501 15040 15171 2446
mp 15041 15049 15172
mp 4459 2446 15173
intro 15174
gen 15175
mp 15039 2446 15176
intro 15177
dne 15178
mp 37 2446 15179
intro 15180
gen 15181
mp 1432 2446 15182
intro 15183
dne 15184
intro 15185
mp 1440 2446 2446
intro 15187
intro 15188
mp 1442 2446 15189
intro 15190
dne 15191
mp 1440 15186 15192
intro 15193
mp 262 2446 2446
intro 15195
intro 15196
mp 1442 2446 15197
intro 15198
dne 15199
mp 262 15194 15200
intro 15201
mp 1443 15202 2446
intro 15203
mp 1433 2446 2446
intro 15205
intro 15206
mp 1435 2446 15207
intro 15208
dne 15209
mp 1433 15204 15210
intro 15211
mp 1428 2446 2446
intro 15213
intro 15214
mp 1435 2446 15215
intro 15216
dne 15217
mp 1428 15212 15218
intro 15219
mp 1436 15220 2446
intro 15221
intro 15222
gen 15223
gen 15224
gen 15225
gen 15226
mp 1449 15037 15227
intro 15228
+ 5 1210
= 15230 142
spec 2454 1210 2446
* 5 1304
+ 17 15233
= 15234 1
= 25 42
spec 15 5 2446
spec 15236 1210 15237
subst 15235 1211 142 15012 15238
mp 15231 15232 15239
intro 15240
mp 2456 2446 15241
intro 15242
gen 15243
mp 1214 15007 15244
intro 15245
dne 15246
intro 15247
gen 15248
gen 15249
gen 15250
gen 15251
mp 1424 15229 15252
intro 15253
* 6 501
s 15255
* 15256 1
* 6219 17
s 15258
= 15257 15259
imp 15260 89
all 15261
imp 15262 89
imp 305 15263
all 15264
imp 15265 89
all 15266
imp 219 1256
imp 250 15268
all 15269
* 6 758
s 15271
* 15272 1
* 1952 17
s 15274
= 15273 15275
imp 15276 89
all 15277
imp 15278 89
imp 280 15279
all 15280
imp 15281 89
all 15282
imp 15283 89
imp 15270 15284
imp 1248 15285
spec 1318 17 2446
spec 15286 5 15287
mp 301 15288 2446
mp 1372 15289 2446
+ 6224 127
= 5 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 14882 15296
imp 15297 89
imp 1540 14127
imp 1524 15299
all 15300
all 15301
imp 15302 89
imp 15298 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
s 15009
* 1303 501
+ 15310 17
* 15309 15311
+ 501 15312
= 15313 1338
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 1336 15318
imp 15319 89
* 14431 127
s 15321
* 14430 1386
+ 15323 142
* 15322 15324
+ 1386 15325
= 15326 1388
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 1385 15331
imp 15332 89
imp 1395 15333
imp 732 15334
all 15335
all 15336
imp 15337 89
imp 15320 15338
imp 15339 89
s 1201
* 1195 142
+ 15342 5
* 15341 15343
+ 142 15344
spec 15306 15345 2446
= 25 1303
imp 15347 89
all 15348
imp 15349 89
imp 136 6885
spec 190 5 2446
spec 15351 1195 15352
= 143 1303
imp 15354 89
all 15355
imp 15356 89
= 128 501
imp 15358 89
all 15359
imp 15360 89
imp 5735 136
imp 15361 15362
= 143 17
imp 15364 89
all 15365
imp 15366 89
imp 123 1477
imp 15367 15368
all 15369
spec 140 5 2446
spec 15370 127 15371
spec 15363 1195 15372
mp 1871 15373 2446
+ 4048 1
= 15375 1303
imp 15376 89
all 15377
imp 15378 89
= 143 4048
imp 15380 89
all 15381
imp 15382 89
= 4017 12939
imp 15384 89
all 15385
imp 15386 89
+ 12939 1
= 15388 5
imp 15389 89
all 15390
imp 15391 89
imp 15392 5735
imp 15387 15393
= 6735 17
imp 15395 89
all 15396
imp 15397 89
imp 123 6739
imp 15398 15399
all 15400
spec 140 127 2446
spec 15401 4046 15402
spec 15394 1195 15403
= 127 4046
imp 4932 5735
spec 125 127 2446
spec 15406 4046 15407
= 1 4048
refl 4046
law 15410
subst 15409 4046 127 4054 15411
mp 15405 15408 15412
mp 15383 15404 15413
= 143 142
imp 15415 89
all 15416
imp 15417 89
= 246 258
imp 15419 89
all 15420
imp 15421 89
= 246 499
imp 15423 89
all 15424
imp 15425 89
= 15388 507
imp 15427 89
all 15428
imp 15429 89
imp 5735 15430
imp 15426 15431
= 246 502
imp 15433 89
all 15434
imp 15435 89
+ 9508 1
= 15437 13884
imp 15438 89
all 15439
imp 15440 89
imp 123 15441
imp 15436 15442
all 15443
= 15437 163
imp 15445 89
all 15446
imp 15447 89
imp 123 15448
imp 301 15449
all 15450
all 15451
spec 172 51 2446
spec 15452 183 15453
spec 15444 127 15454
spec 15432 127 15455
spec 256 17 2446
mp 15422 15456 15457
spec 107 127 2446
mp 15418 15458 15459
mp 15379 15414 15460
mp 15357 15374 15461
mp 15350 15353 15462
mp 1336 2446 15463
* 1 15343
+ 15465 142
* 15466 1196
+ 15467 5
= 15345 15468
spec 15315 15466 2446
s 1346
* 15471 15311
+ 501 15472
* 1 15311
+ 15474 501
* 15475 1304
+ 15476 17
= 15473 15477
s 14883
* 6218 758
+ 15480 5
* 15479 15481
+ 758 15482
* 1 15481
+ 15484 758
* 15485 6219
+ 15486 5
= 15483 15487
all 15488
s 14902
* 14430 17
+ 15491 5
* 15490 15492
+ 17 15493
* 1 15492
+ 15495 17
* 15496 14431
+ 15497 5
= 15494 15498
all 15499
all 15500
spec 1331 1195 2446
spec 15501 142 15502
spec 15489 5 15503
spec 15478 1 15504
mp 15469 15470 15505
intro 15506
mp 15317 15464 15507
intro 15508
mp 15320 2446 15509
= 14949 15325
imp 15511 89
all 15512
imp 15513 89
* 1767 1
= 15515 5
imp 15516 89
all 15517
imp 15518 89
= 5160 11675
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 11674 15524
imp 15525 89
imp 15519 15526
imp 11682 15527
+ 15480 127
* 15259 15529
= 184 10757
imp 15531 89
all 15532
imp 15533 89
+ 10762 17
= 1564 15535
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
imp 15534 15540
imp 15541 89
* 10757 1
= 15543 5
imp 15544 89
all 15545
imp 15546 89
= 4984 15535
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15534 15552
imp 15553 89
imp 15547 15554
imp 15542 15555
all 15556
= 184 1801
imp 15558 89
all 15559
imp 15560 89
+ 1806 17
= 1677 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15561 15567
imp 15568 89
* 1801 1
= 15570 5
imp 15571 89
all 15572
imp 15573 89
+ 1677 5
= 15575 15562
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
imp 15561 15580
imp 15581 89
imp 15574 15582
imp 15569 15583
all 15584
all 15585
= 3466 1338
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 1336 15591
imp 15592 89
+ 3466 5
= 15594 1338
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 1336 15599
imp 15600 89
imp 1350 15601
imp 15593 15602
all 15603
all 15604
all 15605
spec 1364 758 2446
spec 15606 501 15607
spec 15586 5 15608
spec 15557 1 15609
spec 15528 15530 15610
mp 1395 15611 2446
= 14949 15322
imp 15613 89
all 15614
imp 15615 89
* 1920 1386
s 15617
* 15618 142
s 15619
= 15515 15620
imp 15621 89
all 15622
imp 15623 89
* 15620 5
= 15515 15625
imp 15626 89
all 15627
imp 15628 89
imp 15624 15629
= 15543 17
imp 15631 89
all 15632
imp 15633 89
= 15543 69
imp 15635 89
all 15636
imp 15637 89
imp 15634 15638
all 15639
spec 1175 15256 2446
spec 15640 15259 15641
spec 15630 15529 15642
* 6 1386
s 15644
* 15645 1
= 15646 15620
imp 15647 89
all 15648
imp 15649 89
imp 1598 15650
spec 15651 5 2446
mp 732 15652 2446
mp 15616 15643 15653
mp 15514 15612 15654
intro 15655
intro 15656
gen 15657
gen 15658
mp 15337 15510 15659
intro 15660
mp 15340 15346 15661
intro 15662
mp 15308 2446 15663
intro 15664
gen 15665
mp 15267 15290 15666
intro 15667
dne 15668
intro 15669
intro 15670
intro 15671
gen 15672
gen 15673
gen 15674
gen 15675
mp 1419 15254 15676
intro 15677
mp 1336 2446 2446
intro 15679
intro 15680
mp 1344 2446 15681
intro 15682
dne 15683
mp 1336 2446 15684
mp 1342 2446 2446
intro 15686
intro 15687
mp 1344 2446 15688
intro 15689
dne 15690
= 6866 15291
imp 15692 89
all 15693
imp 15694 89
= 14883 17
imp 15696 89
all 15697
+ 1386 127
+ 14436 142
= 15699 15700
imp 15701 89
all 15702
imp 15703 89
* 8 6219
+ 15705 127
= 6866 15706
spec 15702 8 2446
* 18 14431
+ 15709 142
= 4758 15710
* 5 6219
+ 15712 127
refl 758
law 15714
subst 1815 758 15713 2446 15715
* 17 14431
+ 15717 142
+ 15718 1
= 15719 15710
* 14431 5
= 1 15721
refl 14883
law 15723
subst 15722 14883 17 2446 15724
subst 338 17 14883 15725 2992
+ 15718 15721
= 15727 1
* 1 7828
* 5 7828
+ 6405 127
+ 15730 15731
+ 5 15732
+ 6331 15733
+ 15729 15734
+ 1 15735
= 1 15710
= 15710 1
+ 15730 6405
+ 5 15739
+ 6331 15740
+ 15729 15741
+ 1 15742
+ 15743 127
* 5 7898
* 17 7898
+ 15746 6410
+ 17 15747
+ 6338 15748
+ 15745 15749
+ 5 15750
+ 15751 142
= 15752 1
+ 15742 127
+ 1 15754
+ 15750 142
+ 5 15756
= 15757 8
= 15756 1
+ 15741 127
+ 15729 15760
+ 15749 142
+ 15745 15762
+ 15745 1
= 15763 15764
= 15762 1
+ 15740 127
+ 6331 15767
+ 15748 142
+ 6338 15769
= 15770 6339
= 15769 1
+ 15739 127
+ 5 15773
+ 15747 142
+ 17 15775
= 15776 25
+ 15747 1
+ 15746 6415
= 15778 15779
* 758 1386
* 127 15781
+ 15782 5
+ 15783 1
+ 15782 8
= 15784 15785
all 15786
spec 23 15730 2446
spec 15787 6405 15788
spec 15780 127 15789
refl 15774
law 15791
subst 15777 15773 15732 15790 15792
+ 15748 1
+ 17 15778
= 15794 15795
= 174 5144
all 15797
spec 23 5 2446
spec 15798 15739 15799
spec 15796 127 15800
subst 15772 15774 15733 15793 15801
refl 15768
law 15803
subst 15771 15767 15733 15802 15804
+ 15749 1
+ 6338 15794
= 15806 15807
spec 13238 15740 13239
spec 15808 127 15809
subst 15766 15768 15734 15805 15810
refl 15761
law 15812
subst 15765 15760 15734 15811 15813
+ 15750 1
+ 15745 15806
= 15815 15816
* 17 15781
+ 15818 5
+ 15819 1
+ 15818 8
= 15820 15821
all 15822
spec 23 15729 2446
spec 15823 15741 15824
spec 15817 127 15825
subst 15759 15761 15735 15814 15826
refl 15755
law 15828
subst 15758 15754 15735 15827 15829
+ 15751 1
+ 5 15815
= 15831 15832
spec 23 1 2446
spec 22 15742 15834
spec 15833 127 15835
subst 15753 15755 15736 15830 15836
= 15710 4093
= 15709 1
+ 7828 501
+ 51 15840
* 13 15841
+ 7898 758
+ 51 15843
* 6814 15844
= 15845 1
+ 15729 6331
+ 1 15847
+ 15848 15740
+ 15745 6338
+ 5 15850
+ 15851 15748
= 15852 1
+ 15847 15740
+ 1 15854
+ 15850 15748
+ 5 15856
= 15857 8
+ 15850 1
+ 15745 6339
= 15859 15860
spec 15823 6331 15824
spec 15861 15740 15862
refl 15855
law 15864
subst 15858 15854 15742 15863 15865
+ 15851 1
+ 5 15859
= 15867 15868
spec 22 15847 15834
spec 15869 15740 15870
subst 15853 15855 15743 15866 15871
* 1 15841
* 5 15841
+ 15873 15874
* 5 15844
* 17 15844
+ 15876 15877
= 15878 1
+ 15848 15874
+ 15851 15877
= 15881 15867
= 15877 1
* 5 51
* 5 15840
+ 15884 15885
* 17 15843
+ 7592 15887
= 15888 1
+ 5 15885
+ 17 15887
= 15891 25
+ 7898 1
* 17 15893
+ 15746 70
= 15894 15895
all 7276
spec 74 5 2446
spec 15897 7828 15898
spec 15896 501 15899
refl 15890
law 15901
subst 15892 15885 15739 15900 15902
+ 1 15887
= 15888 15904
spec 53 5 2446
refl 15886
law 15907
subst 15905 15884 5 15906 15908
subst 15889 15890 15740 15903 15909
* 17 246
+ 7592 70
= 15911 15912
spec 15897 51 15898
spec 15913 15840 15914
subst 15883 15886 15740 15910 15915
refl 15880
law 15917
subst 15882 15874 15740 15916 15918
+ 1 15877
= 15878 15920
= 15876 1
* 1 15840
+ 52 15923
* 5 15843
+ 15884 15925
= 15926 1
+ 1 15923
+ 5 15925
= 15929 8
* 5 15893
+ 15745 59
= 15931 15932
spec 73 7828 7205
spec 15933 501 15934
refl 15928
law 15936
subst 15930 15923 15847 15935 15937
+ 1 15925
= 15926 15939
spec 53 1 2446
refl 15924
law 15942
subst 15940 52 1 15941 15943
subst 15927 15928 15848 15938 15944
* 5 246
+ 15884 59
= 15946 15947
spec 73 51 7205
spec 15948 15840 15949
subst 15922 15924 15848 15945 15950
refl 15875
law 15952
subst 15921 15873 15848 15951 15953
subst 15879 15880 15849 15919 15954
* 6814 1
+ 59 70
= 15956 15957
spec 79 5 7298
spec 15958 15841 15959
subst 15846 15875 15849 15955 15960
subst 15846 15849 15743 15872 15961
* 13 6219
* 6814 14431
= 15964 15956
= 14431 1
+ 15840 51
+ 15843 51
= 15968 1
+ 51 501
+ 7828 15970
+ 7898 246
+ 51 15893
= 15972 15973
+ 15781 8
+ 15781 1
+ 5 15976
= 15975 15977
all 15978
spec 34 7828 2446
spec 15979 51 15980
spec 15974 501 15981
+ 7828 13047
+ 758 51
+ 7898 15984
= 15985 15893
+ 1 758
= 6735 15987
spec 15 501 2446
spec 15988 51 15989
refl 15983
law 15991
subst 15986 13047 15970 15990 15992
+ 15843 1
+ 7898 6735
= 15994 15995
+ 15781 5
+ 15997 1
= 15998 15975
all 15999
spec 23 7828 2446
spec 16000 501 16001
spec 15996 51 16002
subst 15969 15983 15971 15993 16003
subst 15969 15971 15841 15982 16004
s 15840
= 1 15968
+ 15840 0
s 16008
+ 15843 0
s 16010
= 16011 208
add0 15840
law 16013
refl 16009
law 16015
subst 16012 16008 15840 16014 16016
addS 15840 0
law 16018
subst 15969 16009 16006 16017 16019
refl 15967
law 16021
subst 16007 15967 16006 16020 16022
= 14431 208
= 14430 1
* 4002 501
* 15970 758
= 16027 1
+ 501 7828
spec 15988 7828 15989
+ 12939 7828
* 51 758
+ 16032 7898
+ 1 7898
= 16033 16034
spec 56 501 2446
refl 16031
law 16037
subst 16035 12939 501 16036 16038
* 15970 1
+ 55 595
= 16040 16041
spec 3290 142 3291
spec 16042 501 16043
subst 16028 16031 16029 16039 16044
subst 16028 16029 15840 16030 16045
= 14430 6355
= 502 1
= 1 13047
= 13047 1
+ 501 0
s 16051
= 16052 208
add0 142
law 16054
refl 4103
law 16056
subst 16053 4102 142 16055 16057
addS 142 0
law 16059
subst 16050 4103 499 16058 16060
refl 4097
law 16062
subst 16049 4097 499 16061 16063
subst 16048 4097 4002 13050 16064
refl 6218
law 16066
subst 16047 499 4002 16065 16067
subst 16025 16026 15840 16046 16068
refl 6219
law 16070
subst 16024 6218 15840 16069 16071
subst 15966 16006 15967 16023 16072
subst 15966 15967 15841 16005 16073
refl 15963
law 16075
subst 15965 6219 15841 16074 16076
= 15709 14436
spec 15236 1 15237
refl 15705
law 16080
subst 16078 8 13 16079 16081
subst 15839 15963 15842 16077 16082
subst 15839 15842 15743 15962 16083
refl 15706
law 16085
subst 15838 15705 15743 16084 16086
subst 15738 15744 15736 15837 16087
subst 15737 15706 15736 16088 16086
+ 15733 15848
+ 6410 142
+ 15746 16091
+ 17 16092
+ 16093 15851
= 16094 1
+ 6331 15732
+ 15729 16096
+ 1 16097
+ 5 16098
+ 6338 16092
+ 15745 16100
+ 5 16101
+ 17 16102
= 16103 1
+ 5 16097
+ 1 16105
+ 17 16101
+ 5 16107
= 16108 8
= 16107 1
+ 5 16096
+ 15729 16111
+ 17 16100
+ 15745 16113
= 16114 15764
+ 17 6339
+ 6338 25
= 16116 16117
spec 5147 6331 5148
spec 16118 15732 16119
refl 16112
law 16121
subst 16115 16111 15734 16120 16122
+ 17 15764
+ 15745 25
= 16124 16125
spec 5147 15729 5148
spec 16126 16096 16127
subst 16110 16112 15735 16123 16128
refl 16106
law 16130
subst 16109 16105 15735 16129 16131
spec 5147 1 5148
spec 32 16097 16133
subst 16104 16106 15736 16132 16134
+ 15732 15848
+ 5 16136
+ 16092 15851
+ 17 16138
= 16139 25
= 16138 1
+ 6331 15731
+ 15729 16142
+ 1 16143
+ 15730 16144
+ 6338 16091
+ 15745 16146
+ 5 16147
+ 15746 16148
= 16149 1
+ 15730 16143
+ 1 16151
+ 15746 16147
+ 5 16153
= 16154 8
= 16153 1
+ 15730 16142
+ 15729 16157
+ 15746 16146
+ 15745 16159
= 16160 15764
+ 15746 6339
+ 15746 1
+ 6338 16163
= 16162 16164
+ 15782 1
+ 5 16166
= 15785 16167
all 16168
spec 34 15730 2446
spec 16169 6331 16170
spec 16165 15731 16171
refl 16158
law 16173
subst 16161 16157 16096 16172 16174
+ 15746 15764
+ 15745 16163
= 16176 16177
spec 16169 15729 16170
spec 16178 16142 16179
subst 16156 16158 16097 16175 16180
refl 16152
law 16182
subst 16155 16151 16097 16181 16183
+ 15746 8
+ 5 16163
= 16185 16186
spec 16169 1 16170
spec 16187 16143 16188
subst 16150 16152 16098 16184 16189
+ 15731 15848
+ 15730 16191
+ 16091 15851
+ 15746 16193
= 16194 16163
= 16193 1
+ 15729 6336
+ 1 16197
+ 6405 16198
+ 15745 13222
+ 5 16200
+ 6410 16201
= 16202 1
+ 6405 16197
+ 1 16204
+ 6410 16200
+ 5 16206
= 16207 8
= 16206 1
+ 6405 6336
+ 15729 16210
+ 6410 13222
+ 15745 16212
= 16213 15764
+ 6410 6339
+ 6338 6415
= 16215 16216
+ 9165 1
+ 5 16218
= 13270 16219
all 16220
spec 34 6405 2446
spec 16221 6331 16222
spec 16217 127 16223
refl 16211
law 16225
subst 16214 16210 16142 16224 16226
+ 6410 15764
+ 15745 6415
= 16228 16229
spec 16221 15729 16222
spec 16230 6336 16231
subst 16209 16211 16143 16227 16232
refl 16205
law 16234
subst 16208 16204 16143 16233 16235
+ 6410 8
+ 5 6415
= 16237 16238
spec 16221 1 16222
spec 16239 16197 16240
subst 16203 16205 16144 16236 16241
+ 127 15848
+ 6405 16243
+ 142 15851
+ 6410 16245
= 16246 6415
= 16245 1
+ 127 15847
+ 1 16249
+ 142 15850
+ 5 16251
= 16252 8
= 16251 1
+ 15729 6352
+ 15745 6373
= 16256 15764
refl 16255
law 16258
subst 16257 6352 6336 6353 16259
+ 142 15764
+ 15745 143
= 16261 16262
spec 4020 15729 4021
spec 16263 6331 16264
subst 16254 16255 16197 16260 16265
refl 16250
law 16267
subst 16253 16249 16197 16266 16268
spec 4020 1 4021
spec 6345 15847 16270
subst 16248 16250 16198 16269 16271
refl 16244
law 16273
subst 16247 16243 16198 16272 16274
+ 16091 1
+ 6410 143
= 16276 16277
spec 13272 127 13273
spec 16278 15848 16279
subst 16196 16244 16199 16275 16280
subst 16196 16199 16144 16242 16281
refl 16192
law 16283
subst 16195 16191 16144 16282 16284
+ 16092 1
+ 15746 16276
= 16286 16287
spec 15787 15731 15788
spec 16288 15848 16289
subst 16141 16192 16145 16285 16290
subst 16141 16145 16098 16190 16291
refl 16137
law 16293
subst 16140 16136 16098 16292 16294
+ 16093 1
+ 17 16286
= 16296 16297
spec 15798 15732 15799
spec 16298 15848 16299
subst 16095 16137 16099 16295 16300
subst 16095 16099 15736 16135 16301
+ 15733 14883
+ 16093 15721
= 16304 16296
= 15721 1
* 15841 1
* 15844 5
= 16308 1
* 15840 1
+ 55 16310
* 15843 5
+ 4068 16312
= 16313 1
+ 1 16310
+ 5 16312
= 16316 8
= 16312 1
+ 8119 595
* 7898 5
+ 16320 759
= 16321 1
+ 15729 595
+ 15745 759
= 16324 15764
refl 16323
law 16326
subst 16325 595 6331 6358 16327
= 16321 6395
= 16320 1
* 142 6331
* 501 6338
= 16332 1
* 4212 501
* 6405 1
* 5 595
= 16335 16336
spec 85 142 8189
spec 16337 501 16338
* 474 501
* 592 758
= 16341 6355
spec 8068 1 8069
refl 16340
law 16344
subst 16342 474 4212 16343 16345
= 1 16341
spec 8292 1 8293
spec 8104 501 16348
subst 16347 16340 16331 16349 16345
subst 16333 16340 16334 16346 16350
subst 16333 16334 15729 16339 16351
* 501 759
= 16353 595
refl 8120
law 16355
subst 16354 595 6331 6358 16356
* 7898 1
* 501 761
= 16358 16359
spec 8292 501 8293
spec 16360 1 16361
subst 16330 8120 16331 16357 16362
subst 16330 16331 15729 16352 16363
refl 16319
law 16365
subst 16329 8119 15729 16364 16366
subst 16322 16323 15847 16328 16367
* 15843 1
+ 16358 761
= 16369 16370
* 15997 1
* 15781 1
+ 16373 59
= 16372 16374
all 16375
spec 80 7828 2446
spec 16376 501 16377
spec 16371 1 16378
subst 16318 16319 15847 16368 16379
refl 16315
law 16381
subst 16317 16310 15847 16380 16382
+ 1 16312
= 16313 16384
spec 56 1 2446
refl 16311
law 16387
subst 16385 55 1 16386 16388
subst 16314 16315 15848 16383 16389
* 15844 1
+ 55 16369
= 16391 16392
spec 3290 15840 3291
spec 16393 1 16394
subst 16309 16311 15848 16390 16395
= 15721 64
subst 16397 6219 15841 16074 15724
subst 16306 16307 15848 16396 16398
refl 16303
law 16400
subst 16305 14883 15848 16399 16401
+ 1 15721
= 15727 16403
= 15718 1
= 15718 4093
= 15717 1
= 15717 70
refl 15712
law 16409
subst 16408 6219 15841 16074 16410
subst 16407 15874 15740 15916 16411
refl 15713
law 16413
subst 16406 15712 15740 16412 16414
subst 16405 15767 15733 15802 16415
+ 15713 14883
refl 16417
law 16418
subst 16404 15713 15733 16416 16419
subst 15728 16303 16090 16402 16420
subst 15728 16090 15736 16302 16421
subst 15728 15736 15706 16089 16422
subst 15720 14883 17 15726 16423
subst 15711 15713 758 15716 16424
mp 15707 15708 16425
intro 16426
mp 15704 2446 16427
intro 16428
gen 16429
mp 15698 2446 16430
intro 16431
dne 16432
mp 15695 2446 16433
intro 16434
gen 16435
mp 1341 15691 16436
intro 16437
dne 16438
mp 1355 15685 16439
intro 16440
intro 16441
intro 16442
gen 16443
gen 16444
gen 16445
gen 16446
gen 16447
mp 1365 15678 16448
intro 16449
* 1507 528
+ 127 16451
= 16452 1
* 1 7144
* 17 1603
* 1 16455
+ 17 2241
+ 5 16457
+ 16456 16458
+ 8172 16459
+ 16454 16460
+ 64 16461
* 5 528
+ 16463 127
* 16464 499
+ 16465 17
= 1 16466
= 16466 1
+ 16456 16457
+ 8172 16469
+ 16454 16470
+ 64 16471
+ 16472 5
* 5 2236
* 127 2356
* 5 16475
+ 127 7535
+ 16476 16477
+ 8072 16478
+ 16474 16479
+ 7563 16480
+ 16481 17
= 16482 1
+ 16471 5
+ 64 16484
+ 16480 17
+ 7563 16486
= 16487 13163
= 16486 1
+ 16470 5
+ 16454 16490
+ 16479 17
+ 16474 16492
+ 16474 1
= 16493 16494
= 16492 1
+ 16469 5
+ 8172 16497
+ 16478 17
+ 8072 16499
+ 8072 1
= 16500 16501
= 16499 1
+ 16457 5
+ 16456 16504
+ 16477 17
+ 16476 16506
+ 16476 1
= 16507 16508
= 16506 1
+ 17 13151
+ 127 25
+ 17 128
= 16512 16513
spec 6346 5 6347
spec 16514 2241 16515
+ 2241 5
+ 17 16517
+ 7535 17
+ 127 16519
= 16520 128
+ 7535 1
+ 1 7535
= 16522 16523
spec 15 2241 2446
spec 16524 5 16525
refl 16518
law 16527
subst 16521 16517 13151 16526 16528
+ 16477 1
+ 127 16522
= 16530 16531
spec 6384 2241 6385
spec 16532 5 16533
subst 16510 16518 16511 16529 16534
subst 16510 16511 16458 16516 16535
refl 16505
law 16537
subst 16509 16504 16458 16536 16538
+ 16478 1
+ 16476 16530
= 16540 16541
* 142 3728
* 17 16543
+ 16544 5
+ 16545 1
+ 16544 8
= 16546 16547
all 16548
spec 23 16456 2446
spec 16549 16457 16550
spec 16542 5 16551
subst 16503 16505 16459 16539 16552
refl 16498
law 16554
subst 16502 16497 16459 16553 16555
+ 16479 1
+ 8072 16540
= 16557 16558
* 17 7828
+ 16560 5
+ 16561 1
+ 16560 8
= 16562 16563
all 16564
spec 23 8172 2446
spec 16565 16469 16566
spec 16559 5 16567
subst 16496 16498 16460 16556 16568
refl 16491
law 16570
subst 16495 16490 16460 16569 16571
+ 16480 1
+ 16474 16557
= 16573 16574
* 17 7744
+ 16576 5
+ 16577 1
+ 16576 8
= 16578 16579
all 16580
spec 23 16454 2446
spec 16581 16470 16582
spec 16575 5 16583
subst 16489 16491 16461 16572 16584
refl 16485
law 16586
subst 16488 16484 16461 16585 16587
+ 16481 1
+ 7563 16573
= 16589 16590
+ 16517 1
+ 2241 8
= 16592 16593
all 16594
spec 23 64 2446
spec 16595 16471 16596
spec 16591 5 16597
subst 16483 16485 16462 16588 16598
= 16466 42
= 16465 1
+ 8172 17
+ 64 16602
* 16603 4000
+ 8072 127
+ 7563 16605
* 16606 4002
= 16607 1
+ 64 16454
+ 16609 16470
+ 7563 16474
+ 16611 1
+ 7563 16494
= 16612 16613
spec 16595 16454 16596
spec 16614 16470 16615
* 64 4000
* 16602 4000
+ 16617 16618
* 7563 4002
* 16605 4002
+ 16620 16621
= 16622 1
+ 16609 16618
+ 16611 16621
= 16625 16612
= 16621 1
+ 8172 16456
+ 16628 16457
+ 8072 16476
+ 16630 1
+ 8072 16508
= 16631 16632
spec 16565 16456 16566
spec 16633 16457 16634
* 8172 4000
* 17 4000
+ 16636 16637
* 8072 4002
* 127 4002
+ 16639 16640
= 16641 1
+ 16628 16637
+ 16630 16640
= 16644 16631
= 16640 1
+ 7592 2241
* 127 51
+ 16648 7535
= 16649 16523
refl 16647
law 16651
subst 16650 7592 17 7593 16652
* 127 246
+ 16648 340
= 16654 16655
spec 7280 51 7281
spec 16656 127 16657
subst 16646 16647 16457 16653 16658
refl 16643
law 16660
subst 16645 16637 16457 16659 16661
+ 1 16640
= 16641 16663
= 16639 1
* 8172 51
* 8172 127
+ 16666 16667
* 8072 51
* 8072 142
+ 16669 16670
= 16671 1
+ 8172 16667
+ 8072 16670
= 16674 16501
= 16670 1
* 2241 127
* 1 16677
* 7535 142
* 5 16679
= 16680 59
spec 8241 127 8242
refl 16678
law 16683
subst 16681 16677 16455 16682 16684
* 8072 1
* 5 8239
= 16686 16687
spec 85 2241 8189
spec 16688 127 16689
subst 16676 16678 16456 16685 16690
refl 16673
law 16692
subst 16675 16667 16456 16691 16693
+ 1 16670
= 16671 16695
spec 53 8172 2446
refl 16668
law 16698
subst 16696 16666 8172 16697 16699
subst 16672 16673 16628 16694 16700
* 8072 246
+ 16669 16686
= 16702 16703
* 16560 8
* 16560 5
* 16560 1
+ 16706 16707
= 16705 16708
all 16709
spec 74 8172 2446
spec 16710 51 16711
spec 16704 127 16712
subst 16665 16668 16628 16701 16713
refl 16638
law 16715
subst 16664 16636 16628 16714 16716
subst 16642 16643 16629 16662 16717
* 16605 1
+ 16686 340
= 16719 16720
* 16561 1
+ 16707 59
= 16722 16723
all 16724
spec 80 8172 2446
spec 16725 17 16726
spec 16721 4000 16727
subst 16627 16638 16629 16718 16728
subst 16627 16629 16470 16635 16729
refl 16624
law 16731
subst 16626 16618 16470 16730 16732
+ 1 16621
= 16622 16734
= 16620 1
* 64 51
* 64 127
+ 16737 16738
* 7563 51
* 7563 142
+ 16740 16741
= 16742 1
+ 64 16738
+ 7563 16741
= 16745 13163
* 7563 1
* 5 70
= 16747 16748
spec 85 5 8189
spec 16749 127 16750
refl 16744
law 16752
subst 16746 16738 16454 16751 16753
+ 1 16741
= 16742 16755
spec 53 64 2446
refl 16739
law 16758
subst 16756 16737 64 16757 16759
subst 16743 16744 16609 16754 16760
* 7563 246
+ 16740 16747
= 16762 16763
* 2241 8
* 2241 5
+ 16766 8211
= 16765 16767
all 16768
spec 74 64 2446
spec 16769 51 16770
spec 16764 127 16771
subst 16736 16739 16609 16761 16772
refl 16619
law 16774
subst 16735 16617 16609 16773 16775
subst 16623 16624 16610 16733 16776
* 16606 1
+ 16747 16719
= 16778 16779
* 16517 1
+ 8211 59
= 16781 16782
all 16783
spec 80 64 2446
spec 16784 16602 16785
spec 16780 4000 16786
subst 16608 16619 16610 16777 16787
subst 16608 16610 16472 16616 16788
* 16603 258
* 16606 499
= 16791 16778
refl 16790
law 16793
subst 16792 258 4000 4116 16794
= 16465 4120
= 16464 1
+ 64 8172
+ 16798 17
+ 7563 8072
+ 16800 1
+ 7563 16501
= 16801 16802
spec 16595 8172 16596
spec 16803 17 16804
= 16464 4758
= 16463 1
* 1 13151
* 5 25
+ 7563 59
= 16809 16810
spec 73 5 7205
spec 16811 2241 16812
= 16463 59
= 528 1
= 528 42
refl 1321
law 16817
subst 16816 306 2241 8181 16818
subst 16815 16517 13151 16526 16819
refl 1324
law 16821
subst 16814 1321 13151 16820 16822
subst 16807 16808 16798 16813 16823
refl 1325
law 16825
subst 16806 1324 16798 16824 16826
subst 16797 16799 16603 16805 16827
refl 1326
law 16829
subst 16796 1325 16603 16828 16830
subst 16601 16790 16604 16795 16831
subst 16601 16604 16472 16789 16832
refl 1327
law 16834
subst 16600 1326 16472 16833 16835
subst 16468 16473 16462 16599 16836
subst 16467 1327 16462 16837 16835
+ 16456 13151
+ 8172 16839
+ 16454 16840
+ 64 16841
+ 17 16842
+ 17 7535
+ 16476 16844
+ 8072 16845
+ 16474 16846
+ 7563 16847
+ 127 16848
= 16849 1
+ 17 16841
+ 64 16851
+ 127 16847
+ 7563 16853
= 16854 13163
= 16853 1
+ 17 16840
+ 16454 16857
+ 127 16846
+ 16474 16859
= 16860 16494
= 16859 1
+ 17 16839
+ 8172 16863
+ 127 16845
+ 8072 16865
= 16866 16501
= 16865 1
+ 16456 16511
+ 127 16844
+ 16476 16870
= 16871 16508
refl 16869
law 16873
subst 16872 16511 16458 16516 16874
+ 127 16508
+ 16476 128
= 16876 16877
spec 6346 16456 6347
spec 16878 13151 16879
subst 16868 16869 16459 16875 16880
refl 16864
law 16882
subst 16867 16863 16459 16881 16883
+ 127 16501
+ 8072 128
= 16885 16886
spec 6346 8172 6347
spec 16887 16839 16888
subst 16862 16864 16460 16884 16889
refl 16858
law 16891
subst 16861 16857 16460 16890 16892
+ 127 16494
+ 16474 128
= 16894 16895
spec 6346 16454 6347
spec 16896 16840 16897
subst 16856 16858 16461 16893 16898
refl 16852
law 16900
subst 16855 16851 16461 16899 16901
+ 127 13163
+ 7563 128
= 16903 16904
spec 6346 64 6347
spec 16905 16841 16906
subst 16850 16852 16462 16902 16907
= 16452 128
= 16451 1
+ 1 7267
+ 51 16911
* 16912 13151
+ 5 7786
+ 51 16914
* 16915 16844
= 16916 1
+ 16454 16628
+ 64 16918
+ 13151 16919
+ 16474 16630
+ 7563 16921
+ 16844 16922
= 16923 1
+ 16456 2241
+ 8172 16925
+ 16454 16926
+ 64 16927
+ 5 16928
+ 16476 7535
+ 8072 16930
+ 16474 16931
+ 7563 16932
+ 17 16933
= 16934 1
+ 5 16927
+ 64 16936
+ 17 16932
+ 7563 16938
= 16939 13163
= 16938 1
+ 5 16926
+ 16454 16942
+ 17 16931
+ 16474 16944
= 16945 16494
= 16944 1
+ 5 16925
+ 8172 16948
+ 17 16930
+ 8072 16950
= 16951 16501
+ 17 16508
+ 16476 25
= 16953 16954
spec 5147 16456 5148
spec 16955 2241 16956
refl 16949
law 16958
subst 16952 16948 16839 16957 16959
+ 17 16501
+ 8072 25
= 16961 16962
spec 5147 8172 5148
spec 16963 16925 16964
subst 16947 16949 16840 16960 16965
refl 16943
law 16967
subst 16946 16942 16840 16966 16968
+ 17 16494
+ 16474 25
= 16970 16971
spec 5147 16454 5148
spec 16972 16926 16973
subst 16941 16943 16841 16969 16974
refl 16937
law 16976
subst 16940 16936 16841 16975 16977
+ 17 13163
+ 7563 25
= 16979 16980
spec 5147 64 5148
spec 16981 16927 16982
subst 16935 16937 16842 16978 16983
+ 2241 16919
+ 5 16985
+ 7535 16922
+ 17 16987
= 16988 25
= 16987 1
+ 2241 16918
+ 64 16991
+ 7535 16921
+ 7563 16993
= 16994 13163
= 16993 1
+ 2241 16628
+ 16454 16997
+ 7535 16630
+ 16474 16999
= 17000 16494
= 16999 1
+ 2241 16456
+ 8172 17003
+ 7535 16476
+ 8072 17005
= 17006 16501
spec 16524 16456 16525
refl 17004
law 17009
subst 17007 17003 16925 17008 17010
+ 7535 16501
+ 8072 16522
= 17012 17013
+ 7828 8
+ 7828 1
+ 5 17016
= 17015 17017
all 17018
spec 34 2241 2446
spec 17019 8172 17020
spec 17014 16456 17021
subst 17002 17004 16926 17011 17022
refl 16998
law 17024
subst 17001 16997 16926 17023 17025
+ 7535 16494
+ 16474 16522
= 17027 17028
spec 17019 16454 17020
spec 17029 16628 17030
subst 16996 16998 16927 17026 17031
refl 16992
law 17033
subst 16995 16991 16927 17032 17034
+ 7535 13163
+ 7563 16522
= 17036 17037
spec 17019 64 17020
spec 17038 16918 17039
subst 16990 16992 16928 17035 17040
refl 16986
law 17042
subst 16989 16985 16928 17041 17043
+ 16844 1
+ 17 16522
= 17045 17046
spec 15798 2241 15799
spec 17047 16919 17048
subst 16924 16986 16929 17044 17049
subst 16924 16929 16842 16984 17050
* 51 13151
* 16911 13151
+ 17052 17053
* 51 16844
* 16914 16844
+ 17055 17056
= 17057 1
+ 13151 17053
+ 16844 17056
= 17060 17045
= 17056 1
+ 16454 16456
+ 16798 17063
+ 16474 16476
+ 16800 17065
= 17066 1
+ 8172 17063
+ 64 17068
+ 8072 17065
+ 7563 17070
= 17071 13163
+ 8072 16494
+ 16474 16501
= 17073 17074
+ 16560 1
+ 5 17076
= 16563 17077
all 17078
spec 34 8172 2446
spec 17079 16454 17080
spec 17075 16456 17081
refl 17069
law 17083
subst 17072 17068 16918 17082 17084
spec 16803 17063 16804
subst 17067 17069 16919 17085 17086
* 7267 13151
+ 16808 17088
* 5 16844
* 7786 16844
+ 17090 17091
= 17092 1
+ 16798 17088
+ 16800 17091
= 17095 16801
= 17091 1
* 7267 5
* 7267 2241
+ 17098 17099
* 7786 17
* 7786 7535
+ 17101 17102
= 17103 1
+ 16454 17099
+ 16474 17102
= 17106 16494
= 17102 1
* 127 2241
* 1 17109
* 142 7535
* 5 17111
= 17112 59
= 17111 1
* 306 127
* 527 142
= 17116 4212
refl 17115
law 17118
subst 17117 306 2241 8181 17119
= 1 17116
* 142 340
= 8159 17122
spec 8105 17 8106
spec 17123 127 17124
subst 17121 17115 17109 17125 17119
subst 17114 17115 16677 17120 17126
subst 17114 16677 16455 16682 17127
refl 17110
law 17129
subst 17113 17109 16455 17128 17130
spec 8188 2241 8190
subst 17108 17110 16456 17131 17132
refl 17105
law 17134
subst 17107 17099 16456 17133 17135
+ 1 17102
= 17103 17137
= 17101 1
* 1 163
* 5 161
= 17141 59
refl 17140
law 17143
subst 17142 163 7144 8095 17144
spec 8188 5 8190
subst 17139 17140 16454 17145 17146
refl 17100
law 17148
subst 17138 17098 16454 17147 17149
subst 17104 17105 17063 17136 17150
* 7786 25
+ 17101 8186
= 17152 17153
* 2231 8
* 2231 5
* 2231 1
+ 17156 17157
= 17155 17158
all 17159
spec 74 7267 2446
spec 17160 5 17161
spec 17154 2241 17162
subst 17097 17100 17063 17151 17163
refl 17094
law 17165
subst 17096 17088 17063 17164 17166
+ 1 17091
= 17092 17168
refl 17089
law 17170
subst 17169 16808 16798 16813 17171
subst 17093 17094 17064 17167 17172
* 16914 1
+ 59 8186
= 17174 17175
spec 79 7267 7298
spec 17176 13151 17177
subst 17062 17089 17064 17173 17178
subst 17062 17064 16919 17087 17179
refl 17059
law 17181
subst 17061 17053 16919 17180 17182
+ 1 17056
= 17057 17184
= 17055 1
* 51 2241
+ 4068 17187
* 51 7535
+ 9508 17189
= 17190 1
+ 5 17187
+ 17 17189
= 17193 25
spec 56 2241 2446
refl 17192
law 17196
subst 17194 17187 2241 17195 17197
+ 1 17189
= 17190 17199
spec 56 5 2446
refl 17188
law 17202
subst 17200 4068 5 17201 17203
subst 17191 17192 13151 17198 17204
* 51 25
+ 9508 55
= 17206 17207
spec 4071 5 4072
spec 17208 2241 17209
subst 17186 17188 13151 17205 17210
refl 17054
law 17212
subst 17185 17052 13151 17211 17213
subst 17058 17059 16920 17183 17214
* 16915 1
+ 55 17174
= 17216 17217
spec 3290 16911 3291
spec 17218 13151 17219
subst 16917 17054 16920 17215 17220
subst 16917 16920 16842 17051 17221
* 16912 1321
* 16915 528
= 17224 17216
refl 17223
law 17226
subst 17225 1321 13151 16820 17227
* 1 528
= 16451 17229
= 1507 1
+ 16911 51
+ 16914 51
= 17233 1
+ 51 7267
+ 1 17235
spec 4941 7267 4943
+ 7267 51
+ 1 17238
+ 7786 51
+ 5 17240
= 17241 8
+ 7786 1
+ 1 7786
= 17243 17244
spec 15 7267 2446
spec 17245 51 17246
refl 17239
law 17248
subst 17242 17238 17235 17247 17249
+ 16914 1
+ 5 17243
= 17251 17252
spec 22 7267 15834
spec 17253 51 17254
subst 17234 17239 17236 17250 17255
subst 17234 17236 16912 17237 17256
s 16911
= 1 17233
+ 16911 0
s 17260
+ 16914 0
s 17262
= 17263 208
add0 16911
law 17265
refl 17261
law 17267
subst 17264 17260 16911 17266 17268
addS 16911 0
law 17270
subst 17234 17261 17258 17269 17271
refl 17232
law 17273
subst 17259 17232 17258 17272 17274
= 1507 208
= 507 1
* 4000 1
* 4002 5
= 17279 1
+ 55 340
+ 4068 472
= 17282 1
+ 1 340
+ 5 472
= 17285 8
refl 17284
law 17287
subst 17286 340 7267 8195 17288
+ 1 472
= 17282 17290
refl 17281
law 17292
subst 17291 55 1 16386 17293
subst 17283 17284 16911 17289 17294
* 4002 1
+ 55 474
= 17296 17297
spec 3290 127 3291
spec 17298 1 17299
subst 17280 17281 16911 17295 17300
= 507 64
refl 263
law 17303
subst 17302 258 4000 4116 17304
subst 17277 17278 16911 17301 17305
refl 1320
law 17307
subst 17276 263 16911 17306 17308
subst 17231 17258 17232 17275 17309
subst 17231 17232 16912 17257 17310
refl 1322
law 17312
subst 17230 1320 16912 17311 17313
subst 16910 17223 16913 17228 17314
subst 16910 16913 16842 17222 17315
refl 1323
law 17317
subst 16909 1322 16842 17316 17318
subst 16453 16843 16462 16908 17319
subst 16453 16462 1327 16838 17320
gen 17321
gen 17322
gen 17323
gen 17324
mp 1332 16450 17325
intro 17326
imp 280 15263
all 17328
imp 17329 89
all 17330
imp 17331 89
imp 219 17332
all 17333
spec 17333 1 2446
spec 107 1 2446
mp 107 17335 17336
intro 17337
imp 262 15263
all 17339
imp 17340 89
all 17341
imp 17342 89
imp 363 17343
imp 17333 17344
all 17345
imp 9493 1310
all 17347
imp 17348 89
all 17349
imp 17350 89
imp 112 17351
ind 17333
* 6 127
s 17354
* 17355 1
* 1196 0
s 17357
= 17356 17358
imp 17359 89
all 17360
imp 17361 89
imp 9493 17362
all 17363
spec 17349 0 2446
mp 9493 9543 2446
mp 112 17366 3124
mp 195 6734 17367
intro 17368
dne 17369
intro 17370
gen 17371
mp 17364 17365 17372
intro 17373
intro 17374
mp 17352 17353 17375
spec 14842 5 14843
mp 117 17377 14845
mp 363 17378 2446
mp 219 2446 17379
* 14431 17
s 17381
= 15273 17382
imp 17383 89
all 17384
imp 17385 89
imp 1915 17386
all 17387
imp 17388 89
all 17389
imp 17390 89
* 1268 5
= 17392 15479
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
all 17397
* 1381 5
= 17399 15490
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 305 17406
imp 15418 17407
imp 14429 17408
imp 728 17409
imp 14068 2650
imp 250 17411
all 17412
* 1526 5
s 15515
= 17414 17415
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 363 17422
imp 2456 17423
imp 17413 17424
imp 3641 17425
all 17426
imp 1252 6525
imp 250 17428
all 17429
* 1559 5
* 9839 1
s 17432
= 17431 17433
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 363 17440
imp 1263 17441
imp 17430 17442
imp 3664 17443
all 17444
all 17445
spec 1284 127 2446
spec 17446 17 17447
spec 17427 17 17448
spec 17410 5 17449
mp 1248 17450 2446
mp 1259 17451 2446
spec 107 17 2446
mp 8326 17452 17453
mp 666 17454 2446
* 15618 17
s 17456
= 15646 17457
imp 17458 89
all 17459
imp 17460 89
imp 10635 17461
all 17462
imp 17463 89
all 17464
imp 17465 89
* 14647 1
* 14675 17
s 17468
= 17467 17469
imp 17470 89
all 17471
imp 17472 89
imp 2039 17473
all 17474
imp 17475 89
all 17476
imp 17477 89
* 142 17457
+ 17479 17
* 15618 17480
s 17481
= 15646 17482
imp 17483 89
all 17484
imp 17485 89
imp 10635 17486
all 17487
* 17 15479
+ 17489 1
spec 17476 17490 2446
* 1559 1
= 17492 5
imp 17493 89
all 17494
imp 17495 89
s 15721
* 15322 17497
* 127 17497
+ 17499 5
* 14431 17500
s 17501
= 1 17482
* 15618 1
s 17504
* 142 17505
+ 17506 1
* 15618 17507
s 17508
* 15620 17505
= 17509 17510
* 14675 1
s 17512
* 5 17513
+ 17514 1
* 14675 17515
s 17516
* 14675 5
s 17518
* 17519 17513
= 17517 17520
all 17521
spec 1295 14431 2446
spec 17522 127 17523
spec 17511 5 17524
refl 17502
law 17526
subst 17503 17502 17498 17525 17527
* 15620 17457
= 15646 17529
imp 17530 89
all 17531
imp 17532 89
* 14675 501
s 17534
= 17492 17535
imp 17536 89
all 17537
imp 17538 89
* 17535 5
= 17492 17540
imp 17541 89
all 17542
imp 17543 89
imp 17539 17544
= 15570 17
imp 17546 89
all 17547
imp 17548 89
= 15570 69
imp 17550 89
all 17551
imp 17552 89
imp 17549 17553
all 17554
* 208 758
s 17556
spec 1175 17557 2446
spec 17555 15322 17558
spec 17545 17497 17559
= 17467 17535
imp 17561 89
all 17562
imp 17563 89
imp 1598 17564
spec 17565 1 2446
spec 225 1 2446
spec 224 142 17567
mp 10635 10636 2446
mp 2460 17568 17569
mp 1968 17570 2446
mp 536 17566 17571
mp 15650 17560 17572
mp 17533 2446 17573
intro 17574
* 14675 127
s 17576
* 17535 17577
= 17467 17578
imp 17579 89
all 17580
imp 17581 89
subst 386 1 142 2446 6901
* 1920 1531
s 17584
* 17585 1
= 17586 5
imp 17587 89
all 17588
imp 17589 89
* 17497 15322
= 1 17529
* 15620 1
* 1 15620
= 17593 17594
spec 66 15322 2446
spec 17595 17497 17596
refl 17498
law 17598
subst 17592 17498 17591 17597 17599
* 13760 1
= 17601 17457
imp 17602 89
all 17603
imp 17604 89
= 17586 17577
imp 17606 89
all 17607
imp 17608 89
* 17577 5
= 17586 17610
imp 17611 89
all 17612
imp 17613 89
imp 17609 17614
* 1655 1564
s 17616
* 17617 1
= 17618 17
imp 17619 89
all 17620
imp 17621 89
= 17618 69
imp 17623 89
all 17624
imp 17625 89
imp 17622 17626
all 17627
spec 1175 13731 2446
spec 17628 17497 17629
spec 17615 15322 17630
* 13731 17
= 17632 17497
spec 17603 17 2446
mp 17633 17634 2446
intro 17635
mp 17605 17631 17636
subst 17590 17591 17498 17600 17637
subst 17582 142 1 17583 17638
mp 17533 2446 17639
intro 17640
mp 1968 17575 17641
intro 17642
dne 17643
subst 17496 17498 17502 17528 17644
intro 17645
gen 17646
mp 17488 17491 17647
intro 17648
mp 17478 2446 17649
intro 17650
gen 17651
mp 17395 2446 17652
intro 17653
dne 17654
mp 17466 2446 17655
intro 17656
gen 17657
mp 17398 17455 17658
intro 17659
dne 17660
mp 17391 2446 17661
intro 17662
gen 17663
mp 17331 17380 17664
intro 17665
dne 17666
intro 17667
intro 17668
gen 17669
mp 17346 17376 17670
mp 17334 17338 17671
intro 17672
intro 17673
gen 17674
gen 17675
mp 1319 17327 17676
intro 17677
s 163
* 17 17679
+ 17680 5
* 127 17681
s 17682
= 17683 1
* 5 1068
* 1 17685
+ 7132 7563
+ 17686 17687
+ 51 17688
s 306
* 17690 17679
= 1 17691
= 17691 1
+ 51 7563
+ 51 7132
* 17694 17695
+ 51 2241
+ 51 7144
* 17697 17698
= 17699 1
+ 17686 7563
+ 17695 17701
* 5 16455
+ 17703 2241
+ 17698 17704
= 17705 1
+ 7132 17701
+ 51 17707
+ 7144 17704
+ 51 17709
= 17710 246
+ 17703 1
+ 7144 17712
+ 17703 7159
= 17713 17714
+ 2236 8
+ 2236 1
+ 5 17717
= 17716 17718
all 17719
spec 34 7132 2446
spec 17720 17686 17721
spec 17715 7563 17722
refl 17708
law 17724
subst 17711 17707 17688 17723 17725
+ 17698 1
+ 51 7159
= 17727 17728
spec 4032 7132 4033
spec 17729 17701 17730
subst 17706 17708 17689 17726 17731
* 51 17695
* 7563 17695
+ 17733 17734
* 51 17698
* 2241 17698
+ 17736 17737
= 17738 1
+ 17695 17734
+ 17698 17737
= 17741 17727
= 17737 1
+ 7563 17686
spec 13166 17686 13167
* 7563 7132
+ 16740 17746
* 2241 51
* 2241 7144
+ 17748 17749
= 17750 1
+ 7563 17746
+ 2241 17749
= 17753 13164
= 17749 1
* 1 1068
* 5 17756
* 5 1603
* 17 17758
= 17759 1
* 64 1068
spec 16749 1068 16750
* 59 1068
* 69 1603
= 17764 12934
= 70 7132
spec 66 5 2446
spec 17766 1 17767
refl 17763
law 17769
subst 17765 59 64 17768 17770
= 1 17764
spec 8087 1 8088
spec 84 1068 17773
subst 17772 17763 17757 17774 17770
subst 17760 17763 17761 17771 17775
subst 17760 17761 17686 17762 17776
* 17 7132
* 5 17778
* 127 7144
* 17 17780
= 17781 70
= 17780 1
* 7132 17
spec 8218 17 8219
* 70 17
* 163 127
= 17787 7267
refl 17786
law 17789
subst 17788 70 7132 7270 17790
= 1 17787
spec 8086 17 8229
subst 17792 17786 17778 17793 17790
subst 17783 17786 17784 17791 17794
subst 17783 17784 17756 17785 17795
refl 17779
law 17797
subst 17782 17778 17756 17796 17798
spec 9237 7132 9238
subst 17755 17779 17757 17799 17800
subst 17755 17757 17686 17777 17801
refl 17752
law 17803
subst 17754 17746 17686 17802 17804
+ 1 17749
= 17750 17806
spec 53 7563 2446
refl 17747
law 17809
subst 17807 16740 7563 17808 17810
subst 17751 17752 17744 17805 17811
* 2241 246
+ 17748 8211
= 17813 17814
* 7535 8
+ 8074 8239
= 17816 17817
all 17818
spec 74 7563 2446
spec 17819 51 17820
spec 17815 7132 17821
subst 17743 17747 17744 17812 17822
subst 17743 17744 17701 17745 17823
refl 17740
law 17825
subst 17742 17734 17701 17824 17826
+ 1 17737
= 17738 17828
= 17736 1
* 51 7132
+ 905 17831
* 51 7144
+ 905 17833
= 17834 1
+ 51 17831
+ 51 17833
= 17837 246
spec 56 7132 2446
refl 17836
law 17840
subst 17838 17831 7132 17839 17841
+ 1 17833
= 17834 17843
refl 17832
law 17845
subst 17844 905 51 3012 17846
subst 17835 17836 17695 17842 17847
spec 4066 7132 4073
subst 17830 17832 17695 17848 17849
refl 17735
law 17851
subst 17829 17733 17695 17850 17852
subst 17739 17740 17702 17827 17853
* 17697 1
+ 55 8211
= 17855 17856
spec 3290 7563 3291
spec 17857 17695 17858
subst 17700 17735 17702 17854 17859
subst 17700 17702 17689 17732 17860
* 17694 1286
* 17697 17679
= 17863 17855
= 17679 1
+ 7132 51
+ 1 7144
= 7159 17867
spec 15 7132 2446
spec 17868 51 17869
s 7132
+ 7144 51
= 1 17872
= 17872 1
+ 7132 0
s 17875
+ 7144 0
s 17877
= 17878 208
add0 7132
law 17880
refl 17876
law 17882
subst 17879 17875 7132 17881 17883
addS 7132 0
law 17885
subst 17874 17876 17871 17884 17886
refl 17866
law 17888
subst 17873 17866 17871 17887 17889
= 17679 208
refl 1286
law 17892
subst 17891 70 7132 7270 17893
subst 17865 17871 17866 17890 17894
subst 17865 17866 17695 17870 17895
refl 17862
law 17897
subst 17864 1286 17695 17896 17898
* 1 17679
= 17691 17900
= 17690 1
+ 7563 51
spec 13166 51 13167
s 7563
+ 2241 51
= 1 17906
= 17906 1
+ 7563 0
s 17909
+ 2241 0
s 17911
= 17912 208
add0 7563
law 17914
refl 17910
law 17916
subst 17913 17909 7563 17915 17917
addS 7563 0
law 17919
subst 17908 17910 17905 17918 17920
refl 17903
law 17922
subst 17907 17903 17905 17921 17923
= 17690 208
refl 1291
law 17926
subst 17925 69 7563 7564 17927
subst 17902 17905 17903 17924 17928
subst 17902 17903 17694 17904 17929
refl 1292
law 17931
subst 17901 1291 17694 17930 17932
subst 17693 17862 17696 17899 17933
subst 17693 17696 17689 17861 17934
subst 17692 1292 17689 17935 17932
+ 17688 51
+ 7144 2241
+ 17703 17938
+ 17939 51
= 17940 1
+ 51 17687
+ 17686 17942
+ 17703 246
+ 51 17712
= 17944 17945
* 17 16475
+ 17947 8
+ 17947 1
+ 5 17949
= 17948 17950
all 17951
spec 34 17686 2446
spec 17952 51 17953
spec 17946 17687 17954
+ 17687 51
+ 17686 17956
+ 17938 51
+ 17703 17958
= 17959 17712
= 17958 1
+ 7132 17694
+ 7144 246
= 17963 17728
spec 17720 51 17721
spec 17964 7563 17965
+ 7132 17903
+ 7144 17906
= 17968 7159
refl 17967
law 17970
subst 17969 17903 17694 17904 17971
+ 17938 1
+ 7144 13164
= 17973 17974
+ 2236 5
+ 17976 1
= 17977 17716
all 17978
spec 23 7132 2446
spec 17979 7563 17980
spec 17975 51 17981
subst 17961 17967 17962 17972 17982
subst 17961 17962 17942 17966 17983
refl 17957
law 17985
subst 17960 17956 17942 17984 17986
+ 17939 1
+ 17703 17973
= 17988 17989
+ 17947 5
+ 17991 1
= 17992 17948
all 17993
spec 23 17686 2446
spec 17994 17687 17995
spec 17990 51 17996
subst 17941 17957 17943 17987 17997
subst 17941 17943 17689 17955 17998
s 17688
= 1 17940
+ 17688 0
s 18002
+ 17939 0
s 18004
= 18005 208
add0 17688
law 18007
refl 18003
law 18009
subst 18006 18002 17688 18008 18010
addS 17688 0
law 18012
subst 17941 18003 18000 18011 18013
refl 17937
law 18015
subst 18001 17937 18000 18014 18016
= 17683 208
= 17682 1
* 1 7563
+ 18020 5
+ 1 18021
* 17 18022
* 5 2241
+ 18024 17
+ 5 18025
* 127 18026
= 18027 1
* 17 18021
+ 70 18029
* 127 18025
+ 163 18031
= 18032 1
+ 7132 18029
+ 7144 18031
= 18035 7159
= 18031 1
* 17 18020
+ 18038 69
* 127 18024
+ 18040 306
= 18041 1
+ 17686 69
+ 17703 306
= 18044 17712
refl 18043
law 18046
subst 18045 69 7563 7564 18047
+ 1 306
= 18041 18049
= 18040 1
* 17 7563
* 1 18052
* 5 17109
= 18054 59
= 17109 1
* 7563 17
spec 9237 17 9238
* 69 17
= 17115 7267
refl 18059
law 18061
subst 18060 69 7563 7564 18062
= 1 17115
spec 9247 17 9248
subst 18064 18059 18052 18065 18062
subst 18056 18059 18057 18063 18066
subst 18056 18057 17685 18058 18067
refl 18053
law 18069
subst 18055 18052 17685 18068 18070
* 7132 7563
spec 8218 7563 8219
* 70 7563
* 163 2241
= 18075 8172
refl 18074
law 18077
subst 18076 70 7132 7270 18078
= 1 18075
spec 8086 7563 8229
subst 18080 18074 18038 18081 18078
subst 18051 18074 18072 18079 18082
subst 18051 18072 18053 18073 18083
subst 18051 18053 17686 18071 18084
refl 18039
law 18086
subst 18050 18038 17686 18085 18087
subst 18042 18043 17701 18048 18088
+ 18024 1
* 127 18090
+ 18040 340
= 18091 18092
spec 7280 18020 7281
spec 18093 5 18094
subst 18037 18039 17701 18089 18095
refl 18034
law 18097
subst 18036 18029 17701 18096 18098
+ 1 18031
= 18032 18100
refl 18030
law 18102
subst 18101 70 7132 7270 18103
subst 18033 18034 17707 18099 18104
spec 7276 18021 7282
subst 18028 18030 17707 18105 18106
subst 18028 17707 17688 17723 18107
= 17682 340
= 17681 1
+ 18021 1
+ 18025 5
= 18112 1
+ 18020 13
+ 18024 8
+ 5 18090
= 18115 18116
* 17 7535
+ 18118 8
+ 18118 1
+ 5 18120
= 18119 18121
all 18122
spec 34 18020 2446
spec 18123 1 18124
spec 18117 5 18125
+ 18020 8
+ 18024 18
= 18128 18090
refl 18127
law 18130
subst 18129 8 13 16079 18131
+ 18025 1
+ 18024 25
= 18133 18134
+ 18118 5
+ 18136 1
= 18137 18119
all 18138
spec 23 18020 2446
spec 18139 5 18140
spec 18135 1 18141
subst 18113 18127 18114 18132 18142
subst 18113 18114 18022 18126 18143
= 17681 13
= 17680 1
* 5 17695
* 17 17698
= 18148 1
+ 5 18020
spec 15236 18020 15237
* 5 7132
+ 15884 18152
* 17 7144
+ 7592 18154
= 18155 1
+ 5 18152
+ 17 18154
= 18158 25
= 18154 1
* 64 17
spec 16749 17 16750
* 59 17
* 69 127
= 18164 7267
refl 18163
law 18166
subst 18165 59 64 17768 18167
= 1 18164
spec 84 17 17773
subst 18169 18163 18152 18170 18167
subst 18160 18163 18161 18168 18171
subst 18160 18161 18020 18162 18172
refl 18157
law 18174
subst 18159 18152 18020 18173 18175
+ 1 18154
= 18155 18177
refl 18153
law 18179
subst 18178 15884 5 15906 18180
subst 18156 18157 18150 18176 18181
spec 15913 7132 15914
subst 18149 18153 18150 18182 18183
subst 18149 18150 18021 18151 18184
= 17680 70
refl 1287
law 18187
subst 18186 1286 17695 17896 18188
subst 18146 18147 18021 18185 18189
refl 1288
law 18191
subst 18145 1287 18021 18190 18192
subst 18110 18111 18022 18144 18193
refl 1289
law 18195
subst 18109 1288 18022 18194 18196
subst 18019 18023 17688 18108 18197
refl 1290
law 18199
subst 18018 1289 17688 18198 18200
subst 17684 18000 17937 18017 18201
subst 17684 17937 17689 17999 18202
subst 17684 17689 1292 17936 18203
gen 18204
gen 18205
gen 18206
mp 1296 17678 18207
intro 18208
* 1952 5
* 13731 1
s 18211
= 18210 18212
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
= 58 501
imp 18220 89
all 18221
spec 14428 208 2446
spec 256 1 2446
mp 256 18223 18224
spec 8436 127 8437
+ 208 5
= 18227 17
spec 278 5 2446
+ 6 17
= 18230 1
+ 51 13
+ 183 5
= 1 18233
= 18233 1
+ 51 17
+ 18236 5
= 18237 1
+ 51 18
= 18239 246
refl 4030
law 18241
subst 18240 8 13 16079 18242
+ 18236 1
= 18244 5142
spec 4032 5 4033
spec 18245 1 18246
subst 18238 4030 18232 18243 18247
= 18233 13
= 183 1
+ 5 51
spec 15236 51 15237
+ 17 51
= 1 18253
= 18253 1
+ 5 0
s 18256
s 6904
= 18258 208
add0 5
law 18260
refl 18257
law 18262
subst 18259 18256 5 18261 18263
addS 5 0
law 18265
subst 18255 18257 6 18264 18266
refl 18251
law 18268
subst 18254 18251 6 18267 18269
subst 18250 18251 3286 18252 18270
refl 7
law 18272
subst 18249 6 3286 18271 18273
subst 18235 4029 18232 18248 18274
subst 18234 7 18232 18275 18273
+ 246 5
spec 4032 1 4033
spec 4031 5 18278
= 18230 42
= 6 1
spec 15 1 2446
spec 14 51 18282
= 1 18251
= 18251 1
s 2765
= 18257 208
add0 1
law 18288
refl 18286
law 18290
subst 18287 2765 1 18289 18291
addS 1 0
law 18293
subst 18285 18286 208 18292 18294
refl 4190
law 18296
subst 18284 4190 208 18295 18297
subst 18281 4190 246 18283 18298
refl 18227
law 18300
subst 18280 208 246 18299 18301
subst 18231 18277 18232 18279 18302
subst 18231 18232 7 18276 18303
subst 18231 7 17 2446 18304
mp 18228 18229 18305
intro 18306
mp 280 18226 18307
mp 1867 18308 2446
mp 305 18225 18309
* 14562 5
s 17601
= 18311 18312
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
* 1952 1
* 1951 1951
* 1951 18321
s 18322
= 18320 18323
imp 18324 89
all 18325
= 246 1951
imp 18327 89
all 18328
imp 18329 89
spec 1236 1264 2446
= 246 507
imp 18332 89
all 18333
imp 18334 89
imp 250 18335
imp 15426 18336
spec 1167 183 2446
spec 18337 501 18338
mp 15422 18339 15457
mp 3641 18340 2446
mp 18330 18331 18341
* 11917 5
s 17586
= 18343 18344
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
* 499 14561
* 9794 18352
+ 18353 5
* 14562 18354
= 18355 18312
imp 18356 89
all 18357
imp 18358 89
* 258 5
* 258 1951
* 18360 18361
+ 18362 1
spec 18349 18363 2446
* 1952 18363
* 13731 18362
s 18366
= 18365 18367
spec 18357 18362 2446
= 18355 1
* 1952 18362
+ 18371 18320
* 14562 18353
+ 18373 18311
= 18374 1
+ 18371 18323
* 14561 14561
* 14561 18377
s 18378
+ 18373 18379
= 18380 1
* 1380 18362
s 18382
+ 18371 18383
* 1766 18353
s 18385
+ 18373 18386
= 18387 1
+ 1952 1380
* 18389 18362
s 18390
+ 14562 1766
* 18392 18353
s 18393
* 1 18353
s 18395
= 18394 18396
= 1 13760
= 13760 1
+ 258 183
* 18400 758
s 18401
+ 499 258
* 18403 1386
s 18404
= 18405 1
+ 1951 1380
s 18407
= 1 18392
+ 14562 1
+ 14561 1
s 18411
= 18410 18412
spec 11 1951 2446
spec 18413 1380 18414
refl 18389
law 18416
subst 18409 18389 18408 18415 18417
= 18405 208
* 18403 1
+ 510 263
= 18420 18421
* 6844 1
+ 15054 59
= 18423 18424
all 18425
spec 80 258 2446
spec 18426 183 18427
spec 18422 758 18428
refl 18402
law 18430
subst 18419 18401 18407 18429 18431
subst 18406 18408 18389 18418 18432
s 9116
= 13760 18434
+ 258 17
s 18436
= 1 18403
addS 258 17
law 18439
refl 18400
law 18441
subst 18438 18400 18437 18440 18442
= 502 208
+ 499 127
= 1 18445
refl 18436
law 18447
subst 18446 18436 142 2446 18448
refl 499
law 18450
subst 18444 142 18436 18449 18451
subst 16048 18437 18400 18443 18452
refl 13731
law 18454
subst 18435 499 18400 18453 18455
subst 18399 18402 18389 18433 18456
subst 18398 13731 18389 18457 18455
refl 18391
law 18459
subst 18397 18389 13731 18458 18460
+ 18371 18382
s 18462
+ 18373 18385
s 18464
= 18465 208
= 1 18393
* 18392 1
* 14562 1
* 1766 1
+ 18469 18470
= 18468 18471
+ 11917 5
* 18473 1
* 11917 1
+ 18475 59
= 18474 18476
all 18477
spec 80 1952 2446
spec 18478 1380 18479
spec 18472 18362 18480
refl 18390
law 18482
subst 18467 18390 18462 18481 18483
refl 18463
law 18485
subst 18466 18462 18390 18484 18486
addS 18371 18382
law 18488
subst 18388 18463 18391 18487 18489
subst 18388 18391 18367 18461 18490
+ 18373 208
= 18380 18492
= 1 18385
= 18385 1
* 183 18360
* 758 18361
* 18496 18497
* 1386 18352
* 1 18499
= 18500 18378
* 258 9794
= 1 18502
= 18502 1
* 183 5
* 258 18505
* 258 17
* 499 18507
= 18508 510
refl 18506
law 18510
subst 18509 18505 758 2446 18511
+ 18024 7144
+ 7563 18513
+ 5 18514
= 1 18508
= 18508 1
+ 5 7563
* 4000 18518
* 4002 16457
= 18520 1
+ 18518 18513
+ 16457 1
+ 17 13164
= 18523 18524
spec 15798 7563 15799
spec 18525 18513 18526
* 51 18518
* 127 18518
+ 18528 18529
* 51 16457
* 142 16457
+ 18531 18532
= 18533 1
+ 18518 18529
+ 16457 18532
= 18536 18523
= 18532 1
+ 7144 18024
+ 1 2236
= 17717 18540
spec 15 7144 2446
spec 18541 18024 18542
* 127 7563
+ 163 18544
* 142 2241
+ 161 18546
= 18547 1
+ 7144 18544
+ 2236 18546
= 18550 17717
= 18546 1
* 5 306
* 17 527
= 18554 70
refl 18553
law 18556
subst 18555 306 2241 8181 18557
* 7144 17
spec 8083 17 8089
* 163 17
* 161 127
= 18562 7267
refl 18561
law 18564
subst 18563 163 7144 8095 18565
= 1 18562
spec 8101 17 8107
subst 18567 18561 18544 18568 18565
subst 18552 18561 18559 18566 18569
subst 18552 18559 18553 18560 18570
subst 18552 18553 18024 18558 18571
refl 18549
law 18573
subst 18551 18544 18024 18572 18574
+ 1 18546
= 18547 18576
refl 18545
law 18578
subst 18577 163 7144 8095 18579
subst 18548 18549 18539 18575 18580
* 142 25
+ 161 474
= 18582 18583
* 501 8
+ 592 595
= 18585 18586
all 18587
spec 74 127 2446
spec 18588 5 18589
spec 18584 7563 18590
subst 18538 18545 18539 18581 18591
subst 18538 18539 18513 18543 18592
refl 18535
law 18594
subst 18537 18529 18513 18593 18595
+ 1 18532
= 18533 18597
= 18531 1
* 51 7563
+ 4068 18600
+ 9508 17187
= 18602 1
+ 5 18600
+ 17 17187
= 18605 25
spec 56 7563 2446
refl 18604
law 18608
subst 18606 18600 7563 18607 18609
+ 1 17187
= 18602 18611
refl 18601
law 18613
subst 18612 4068 5 17201 18614
subst 18603 18604 18518 18610 18615
spec 17208 7563 17209
subst 18599 18601 18518 18616 18617
refl 18530
law 18619
subst 18598 18528 18518 18618 18620
subst 18534 18535 18522 18596 18621
spec 17298 18518 17299
subst 18521 18530 18522 18622 18623
subst 18521 18522 18515 18527 18624
* 4000 18505
* 4002 18507
= 18627 17296
= 18507 1
* 18236 5
* 4000 17
= 18631 1
+ 4068 69
+ 9508 306
= 18634 1
+ 5 69
+ 17 306
= 18637 25
refl 18636
law 18639
subst 18638 69 7563 7564 18640
= 18634 18049
refl 18633
law 18643
subst 18642 4068 5 17201 18644
subst 18635 18636 18518 18641 18645
= 17278 17281
spec 3290 17 3291
spec 18647 5 18648
subst 18632 18633 18518 18646 18649
= 18507 7132
= 258 1
spec 4759 51 4760
= 1 4092
= 4092 1
= 4101 208
refl 18258
law 18657
subst 18656 6904 17 6906 18658
addS 17 0
law 18660
subst 18655 18258 183 18659 18661
refl 18253
law 18663
subst 18654 18253 183 18662 18664
subst 18652 18253 18236 18653 18665
refl 18505
law 18667
subst 18651 183 18236 18666 18668
subst 18629 18630 18518 18650 18669
refl 18626
law 18671
subst 18628 18505 18518 18670 18672
* 1 18507
= 18508 18674
subst 18675 258 4000 4116 18511
subst 18517 18626 18519 18673 18676
subst 18517 18519 18515 18625 18677
subst 18516 18506 18515 18678 18511
+ 5 7144
* 18236 18680
+ 17 2236
* 4000 18682
= 18683 1
+ 7563 18024
+ 18680 18685
+ 2241 18118
+ 18682 18687
= 18688 1
+ 7144 18685
+ 5 18690
+ 2236 18687
+ 17 18692
= 18693 25
= 18692 1
+ 7563 18539
+ 2236 18118
+ 2241 18697
= 18698 13164
refl 18696
law 18700
subst 18699 18539 18513 18543 18701
+ 2236 13164
+ 2241 17717
= 18703 18704
+ 7744 8
+ 7744 1
+ 5 18707
= 18706 18708
all 18709
spec 34 7144 2446
spec 18710 7563 18711
spec 18705 18024 18712
subst 18695 18696 18514 18702 18713
refl 18691
law 18715
subst 18694 18690 18514 18714 18716
+ 18682 1
+ 17 17717
= 18718 18719
spec 15798 7144 15799
spec 18720 18685 18721
subst 18689 18691 18515 18717 18722
* 51 18680
* 17 18680
+ 18724 18725
* 51 18682
* 127 18682
+ 18727 18728
= 18729 1
+ 18680 18725
+ 18682 18728
= 18732 18718
= 18728 1
+ 69 18154
* 127 2236
+ 306 18736
= 18737 1
+ 7563 18154
+ 2241 18736
= 18740 13164
= 18736 1
* 7563 127
spec 9237 127 9238
* 306 142
= 18745 4212
refl 18164
law 18747
subst 18746 69 7563 7564 18748
= 1 18745
spec 9247 127 9248
subst 18750 18164 18154 18751 18748
subst 18742 18164 18743 18749 18752
subst 18742 18743 18024 18744 18753
refl 18739
law 18755
subst 18741 18154 18024 18754 18756
+ 1 18736
= 18737 18758
refl 18735
law 18760
subst 18759 69 7563 7564 18761
subst 18738 18739 18685 18757 18762
* 127 25
+ 306 340
= 18764 18765
spec 7280 5 7281
spec 18766 7144 18767
subst 18734 18735 18685 18763 18768
refl 18731
law 18770
subst 18733 18725 18685 18769 18771
+ 1 18728
= 18729 18773
= 18727 1
+ 4068 17833
* 51 2236
+ 9508 18777
= 18778 1
+ 5 17833
+ 17 18777
= 18781 25
spec 56 7144 2446
refl 18780
law 18784
subst 18782 17833 7144 18783 18785
+ 1 18777
= 18778 18787
refl 18776
law 18789
subst 18788 4068 5 17201 18790
subst 18779 18780 18680 18786 18791
spec 17208 7144 17209
subst 18775 18776 18680 18792 18793
refl 18726
law 18795
subst 18774 18724 18680 18794 18796
subst 18730 18731 18686 18772 18797
spec 18647 18680 18648
subst 18684 18726 18686 18798 18799
subst 18684 18686 18515 18723 18800
* 18236 18360
* 4000 9794
= 18803 17278
= 9794 1
* 4000 5
* 4002 17
= 18807 1
+ 4068 163
+ 9508 161
= 18810 1
+ 5 163
+ 17 161
= 18813 25
refl 18812
law 18815
subst 18814 163 7144 8095 18816
+ 1 161
= 18810 18818
refl 18809
law 18820
subst 18819 4068 5 17201 18821
subst 18811 18812 18680 18817 18822
spec 17298 5 17299
subst 18808 18809 18680 18823 18824
= 9794 7132
refl 18360
law 18827
subst 18826 258 4000 4116 18828
subst 18805 18806 18680 18825 18829
refl 18802
law 18831
subst 18804 18360 18680 18830 18832
* 1 9794
= 18502 18834
refl 18496
law 18836
subst 18835 183 18236 18666 18837
subst 18504 18802 18681 18833 18838
subst 18504 18681 18515 18801 18839
subst 18504 18515 18506 18679 18840
subst 18504 18506 1951 18512 18841
subst 18503 18496 1951 18842 18837
* 14561 1
= 18844 18378
= 1 18499
= 18499 1
* 758 258
* 18848 1951
* 1386 499
* 18850 14561
* 1 14561
= 18851 18852
spec 9117 258 9118
refl 18849
law 18855
subst 18853 18848 1951 18854 18856
= 1 18851
* 18850 1
* 1386 510
= 18859 18860
spec 9144 258 9145
spec 18861 1951 18862
subst 18858 18849 18497 18863 18856
subst 18847 18849 18321 18857 18864
refl 18497
law 18866
subst 18846 18497 18321 18865 18867
refl 18322
law 18869
subst 18845 18321 18497 18868 18870
subst 18501 1951 18496 18843 18871
* 9794 1
* 1766 18873
* 18502 1606
= 18874 18875
* 10756 59
* 507 1624
= 18877 18878
all 18879
* 15050 59
* 13884 70
= 18881 18882
all 18883
all 18884
spec 1243 183 2446
spec 18885 758 18886
spec 18880 18360 18887
spec 18876 18361 18888
subst 18495 18498 18322 18872 18889
refl 18382
law 18891
subst 18494 18382 18322 18890 18892
refl 18376
law 18894
subst 18493 18322 18382 18893 18895
subst 18381 18384 18367 18491 18896
+ 18373 1
= 18374 18898
refl 18372
law 18900
subst 18899 18320 18323 2446 18901
subst 18375 18376 18367 18897 18902
+ 18353 1
* 14562 18904
+ 18373 18469
= 18905 18906
* 11917 8
+ 18343 18475
= 18908 18909
all 18910
spec 74 1952 2446
spec 18911 18362 18912
spec 18907 1 18913
subst 18370 18372 18367 18903 18914
mp 18368 18369 18915
intro 18916
mp 18359 18364 18917
intro 18918
mp 18351 2446 18919
intro 18920
gen 18921
mp 18326 18342 18922
intro 18923
dne 18924
mp 18319 2446 18925
intro 18926
gen 18927
mp 18222 18310 18928
intro 18929
dne 18930
mp 18219 2446 18931
intro 18932
gen 18933
mp 362 2446 18934
intro 18935
dne 18936
intro 18937
intro 18938
intro 18939
intro 18940
gen 18941
gen 18942
gen 18943
gen 18944
mp 1285 18209 18945
intro 18946
* 527 69
= 18948 1
* 127 83
* 127 69
* 142 18951
= 18952 1
* 127 16748
* 161 163
= 1 18955
spec 8101 70 8107
refl 1239
law 18958
subst 18956 1239 18954 18957 18959
= 18952 474
= 18951 1
* 17 163
= 1 18963
= 18963 1
= 18963 70
refl 16748
law 18967
subst 18966 70 7132 7270 18968
subst 18965 18152 18020 18173 18969
subst 18964 16748 18020 18970 18968
* 17 64
= 18544 1
* 1 69
= 18553 59
refl 18974
law 18976
subst 18975 69 7563 7564 18977
* 7132 5
spec 8218 5 8219
* 70 5
= 18561 7132
refl 18981
law 18983
subst 18982 70 7132 7270 18984
= 1 18561
spec 8086 5 8229
subst 18986 18981 18972 18987 18984
subst 18973 18981 18979 18985 18988
subst 18973 18979 18974 18980 18989
subst 18973 18974 18020 18978 18990
= 18951 340
refl 83
law 18993
subst 18992 59 64 17768 18994
subst 18962 18972 18020 18991 18995
subst 18962 18020 16748 18971 18996
refl 18950
law 18998
subst 18961 83 16748 18997 18999
subst 18953 18954 1239 18960 19000
spec 17123 59 17124
subst 18949 18950 1239 19001 19002
gen 19003
gen 19004
gen 19005
gen 19006
mp 1244 18947 19007
intro 19008
spec 251 1 2446
mp 250 19010 2446
* 183 1
* 17 1068
s 19013
= 19012 19014
imp 19015 89
all 19016
imp 19017 89
s 59
* 6 19019
= 19020 1231
spec 19016 19019 2446
s 64
* 208 19023
* 1 3866
s 19025
= 19024 19026
subst 358 5 208 2446 4502
s 6
* 6 5
s 19030
* 19029 19031
= 19032 1
+ 3866 19025
+ 3866 19034
+ 3866 19035
+ 1 19036
+ 1 19037
+ 1 19038
+ 51 19039
+ 51 19040
* 208 208
* 208 19042
s 19043
* 6 920
s 19045
= 1 19046
= 19046 1
+ 19040 51
+ 917 1230
+ 917 19050
+ 917 19051
+ 5 19052
+ 5 19053
+ 5 19054
+ 51 19055
+ 19056 51
= 19057 1
+ 19039 51
+ 51 19059
+ 19055 51
+ 51 19061
= 19062 246
= 19061 1
+ 51 19038
+ 1 19065
spec 4941 19038 4943
+ 19038 51
+ 1 19068
+ 19054 51
+ 5 19070
= 19071 8
= 19070 1
+ 51 19037
+ 1 19074
spec 4941 19037 4943
+ 19037 51
+ 1 19077
+ 19053 51
+ 5 19079
= 19080 8
= 19079 1
+ 51 19036
+ 1 19083
spec 4941 19036 4943
+ 19036 51
+ 1 19086
+ 19052 51
+ 5 19088
= 19089 8
= 19088 1
+ 51 19035
+ 3866 19092
+ 917 246
+ 51 926
= 19094 19095
+ 5 1069
= 7247 19097
all 19098
spec 34 3866 2446
spec 19099 51 19100
spec 19096 19035 19101
+ 19035 51
+ 3866 19103
+ 19051 51
+ 917 19105
= 19106 926
= 19105 1
+ 51 19034
+ 3866 19109
spec 19096 19034 19101
+ 19034 51
+ 3866 19112
+ 19050 51
+ 917 19114
= 19115 926
= 19114 1
+ 51 19025
+ 3866 19118
spec 19096 19025 19101
+ 19025 51
+ 3866 19121
+ 1230 51
+ 917 19123
= 19124 926
+ 1230 1
+ 1 1230
= 19126 19127
spec 15 19025 2446
spec 19128 51 19129
refl 19122
law 19131
subst 19125 19121 19118 19130 19132
+ 19050 1
+ 917 19126
= 19134 19135
spec 7249 19025 7250
spec 19136 51 19137
subst 19117 19122 19119 19133 19138
subst 19117 19119 19109 19120 19139
refl 19113
law 19141
subst 19116 19112 19109 19140 19142
+ 19051 1
+ 917 19134
= 19144 19145
spec 7249 19034 7250
spec 19146 51 19147
subst 19108 19113 19110 19143 19148
subst 19108 19110 19092 19111 19149
refl 19104
law 19151
subst 19107 19103 19092 19150 19152
+ 19052 1
+ 917 19144
= 19154 19155
spec 7249 19035 7250
spec 19156 51 19157
subst 19091 19104 19093 19153 19158
subst 19091 19093 19083 19102 19159
refl 19087
law 19161
subst 19090 19086 19083 19160 19162
+ 19053 1
+ 5 19154
= 19164 19165
spec 22 19036 15834
spec 19166 51 19167
subst 19082 19087 19084 19163 19168
subst 19082 19084 19074 19085 19169
refl 19078
law 19171
subst 19081 19077 19074 19170 19172
+ 19054 1
+ 5 19164
= 19174 19175
spec 22 19037 15834
spec 19176 51 19177
subst 19073 19078 19075 19173 19178
subst 19073 19075 19065 19076 19179
refl 19069
law 19181
subst 19072 19068 19065 19180 19182
+ 19055 1
+ 5 19174
= 19184 19185
spec 22 19038 15834
spec 19186 51 19187
subst 19064 19069 19066 19183 19188
subst 19064 19066 19040 19067 19189
refl 19060
law 19191
subst 19063 19059 19040 19190 19192
+ 19056 1
+ 51 19184
= 19194 19195
spec 4032 19039 4033
spec 19196 51 19197
subst 19058 19060 19041 19193 19198
s 19040
= 1 19057
+ 19040 0
s 19202
+ 19056 0
s 19204
= 19205 208
add0 19040
law 19207
refl 19203
law 19209
subst 19206 19202 19040 19208 19210
addS 19040 0
law 19212
subst 19058 19203 19200 19211 19213
refl 19049
law 19215
subst 19201 19049 19200 19214 19216
= 19046 208
= 19045 1
+ 1 3866
+ 1 19220
+ 51 19221
* 246 19222
+ 5 917
+ 5 19224
+ 51 19225
* 3286 19226
= 19227 1
+ 1 19035
+ 19222 19229
+ 5 19051
+ 19226 19231
= 19232 1
+ 19221 19229
+ 51 19234
+ 19225 19231
+ 51 19236
= 19237 246
= 19236 1
+ 19220 19229
+ 1 19240
+ 19224 19231
+ 5 19242
= 19243 8
= 19242 1
+ 3866 19229
+ 1 19246
+ 917 19231
+ 5 19248
= 19249 8
+ 917 8
+ 5 926
= 19251 19252
spec 19099 1 19100
spec 19253 19035 19254
refl 19247
law 19256
subst 19250 19246 19037 19255 19257
+ 19224 1
= 19259 19252
spec 22 3866 15834
spec 19260 19229 19261
subst 19245 19247 19038 19258 19262
refl 19241
law 19264
subst 19244 19240 19038 19263 19265
+ 19225 1
+ 5 19259
= 19267 19268
spec 22 19220 15834
spec 19269 19229 19270
subst 19239 19241 19039 19266 19271
refl 19235
law 19273
subst 19238 19234 19039 19272 19274
+ 19226 1
+ 51 19267
= 19276 19277
spec 4032 19221 4033
spec 19278 19229 19279
subst 19233 19235 19040 19275 19280
* 51 19222
* 1 19222
+ 19282 19283
* 51 19226
* 5 19226
+ 19285 19286
= 19287 1
+ 19222 19283
+ 19226 19286
= 19290 19276
= 19286 1
* 1 19221
+ 52 19293
* 5 19225
+ 15884 19295
= 19296 1
+ 1 19293
+ 5 19295
= 19299 8
= 19295 1
* 1 19220
+ 3866 19302
* 5 19224
+ 917 19304
= 19305 926
spec 7213 3866 7214
refl 19303
law 19308
subst 19306 19302 19034 19307 19309
spec 7213 19220 7214
subst 19301 19303 19035 19310 19311
refl 19298
law 19313
subst 19300 19293 19035 19312 19314
+ 1 19295
= 19296 19316
refl 19294
law 19318
subst 19317 52 1 15941 19319
subst 19297 19298 19229 19315 19320
spec 15948 19221 15949
subst 19292 19294 19229 19321 19322
refl 19289
law 19324
subst 19291 19283 19229 19323 19325
+ 1 19286
= 19287 19327
= 19285 1
* 51 19221
+ 905 19330
* 51 19225
+ 905 19332
= 19333 1
+ 51 19330
+ 51 19332
= 19336 246
= 19332 1
* 51 19220
+ 55 19339
* 51 19224
+ 4068 19341
= 19342 1
+ 1 19339
+ 5 19341
= 19345 8
= 19341 1
* 51 3866
+ 55 19348
* 51 917
+ 4068 19350
= 19351 1
+ 1 19348
+ 5 19350
= 19354 8
spec 56 3866 2446
refl 19353
law 19357
subst 19355 19348 3866 19356 19358
+ 1 19350
= 19351 19360
refl 19349
law 19362
subst 19361 55 1 16386 19363
subst 19352 19353 19220 19359 19364
spec 4071 1 4072
spec 4070 3866 19366
subst 19347 19349 19220 19365 19367
refl 19344
law 19369
subst 19346 19339 19220 19368 19370
+ 1 19341
= 19342 19372
refl 19340
law 19374
subst 19373 55 1 16386 19375
subst 19343 19344 19221 19371 19376
spec 4070 19220 19366
subst 19338 19340 19221 19377 19378
refl 19335
law 19380
subst 19337 19330 19221 19379 19381
+ 1 19332
= 19333 19383
refl 19331
law 19385
subst 19384 905 51 3012 19386
subst 19334 19335 19222 19382 19387
spec 4066 19221 4073
subst 19329 19331 19222 19388 19389
refl 19284
law 19391
subst 19328 19282 19222 19390 19392
subst 19288 19289 19230 19326 19393
spec 3290 1 3291
spec 3289 19222 19395
subst 19228 19284 19230 19394 19396
subst 19228 19230 19040 19281 19397
* 246 19042
* 3286 920
= 19400 3287
= 920 1
* 246 246
* 3286 3286
= 19404 1
+ 246 19220
spec 4031 19220 18278
* 1 246
+ 4064 19408
* 51 3286
* 5 3286
+ 19410 19411
= 19412 1
+ 246 19408
+ 3286 19411
= 19415 4029
= 19411 1
+ 52 3866
+ 15884 917
+ 1 917
= 19419 19420
refl 19418
law 19422
subst 19421 52 1 15941 19423
spec 15948 1 15949
subst 19417 19418 19220 19424 19425
refl 19414
law 19427
subst 19416 19408 19220 19426 19428
+ 1 19411
= 19412 19430
= 19410 1
+ 905 4068
= 19433 1
+ 51 55
+ 51 4068
= 19436 246
refl 19435
law 19438
subst 19437 55 1 16386 19439
+ 1 4068
= 19433 19441
refl 4065
law 19443
subst 19442 905 51 3012 19444
subst 19434 19435 246 19440 19445
spec 4066 1 4073
subst 19432 4065 246 19446 19447
refl 19409
law 19449
subst 19431 4064 246 19448 19450
subst 19413 19414 19406 19429 19451
spec 3289 246 19395
subst 19405 19409 19406 19452 19453
subst 19405 19406 19222 19407 19454
* 246 208
* 3286 6
= 19457 3287
refl 19456
law 19459
subst 19458 208 246 18299 19460
* 1 6
= 920 19462
refl 19042
law 19464
subst 19463 208 246 18299 19465
subst 19402 19456 19403 19461 19466
subst 19402 19403 19222 19455 19467
refl 19399
law 19469
subst 19401 19042 19222 19468 19470
* 1 920
= 19045 19472
refl 19043
law 19474
subst 19473 208 246 18299 19475
subst 19219 19399 19223 19471 19476
subst 19219 19223 19040 19398 19477
refl 19044
law 19479
subst 19218 19043 19040 19478 19480
subst 19048 19200 19049 19217 19481
subst 19048 19049 19041 19199 19482
subst 19047 19044 19041 19483 19480
+ 51 246
+ 51 19220
* 19485 19486
+ 51 3286
+ 51 19224
* 19488 19489
= 19490 1
+ 1 19229
+ 51 19492
+ 19486 19493
+ 5 19231
+ 51 19495
+ 19489 19496
= 19497 1
+ 19220 19493
+ 51 19499
+ 19224 19496
+ 51 19501
= 19502 246
= 19501 1
+ 3866 19493
+ 1 19505
+ 917 19496
+ 5 19507
= 19508 8
= 19507 1
+ 3866 19492
+ 51 19511
+ 917 19495
+ 51 19513
= 19514 246
= 19513 1
spec 19253 19229 19254
subst 19516 19247 19038 19258 19517
refl 19512
law 19519
subst 19515 19511 19038 19518 19520
spec 19096 19492 19101
subst 19510 19512 19065 19521 19522
refl 19506
law 19524
subst 19509 19505 19065 19523 19525
spec 19260 19493 19261
subst 19504 19506 19066 19526 19527
subst 19504 19066 19040 19067 19528
refl 19500
law 19530
subst 19503 19499 19040 19529 19531
+ 19489 1
+ 51 19259
= 19533 19534
spec 4032 19220 4033
spec 19535 19493 19536
subst 19498 19500 19041 19532 19537
* 51 19486
* 246 19486
+ 19539 19540
* 51 19489
* 3286 19489
+ 19542 19543
= 19544 1
+ 19486 19540
+ 19489 19543
= 19547 19533
= 19543 1
+ 1 19034
+ 19486 19550
+ 5 19050
+ 19489 19552
= 19553 1
+ 19220 19550
+ 51 19555
+ 19224 19552
+ 51 19557
= 19558 246
= 19557 1
+ 3866 19550
+ 1 19561
+ 917 19552
+ 5 19563
= 19564 8
spec 19253 19034 19254
refl 19562
law 19567
subst 19565 19561 19229 19566 19568
spec 19260 19550 19261
subst 19560 19562 19492 19569 19570
refl 19556
law 19572
subst 19559 19555 19492 19571 19573
spec 19535 19550 19536
subst 19554 19556 19493 19574 19575
* 1 19486
+ 19539 19577
* 5 19489
+ 19542 19579
= 19580 1
+ 19486 19577
+ 19489 19579
= 19583 19533
= 19579 1
+ 52 19302
+ 15884 19304
= 19587 1
+ 1 19302
+ 5 19304
= 19590 8
refl 19589
law 19592
subst 19591 19302 19034 19307 19593
+ 1 19304
= 19587 19595
refl 19586
law 19597
subst 19596 52 1 15941 19598
subst 19588 19589 19550 19594 19599
spec 15948 19220 15949
subst 19585 19586 19550 19600 19601
refl 19582
law 19603
subst 19584 19577 19550 19602 19604
+ 1 19579
= 19580 19606
= 19542 1
+ 905 19339
+ 905 19341
= 19610 1
+ 51 19339
+ 51 19341
= 19613 246
refl 19612
law 19615
subst 19614 19339 19220 19368 19616
= 19610 19372
refl 19609
law 19619
subst 19618 905 51 3012 19620
subst 19611 19612 19486 19617 19621
spec 4066 19220 4073
subst 19608 19609 19486 19622 19623
refl 19578
law 19625
subst 19607 19539 19486 19624 19626
subst 19581 19582 19551 19605 19627
spec 3289 19486 19395
subst 19549 19578 19551 19628 19629
subst 19549 19551 19493 19576 19630
refl 19546
law 19632
subst 19548 19540 19493 19631 19633
+ 1 19543
= 19544 19635
refl 19541
law 19637
subst 19636 19539 19486 19624 19638
subst 19545 19546 19494 19634 19639
* 19488 1
+ 55 3287
= 19641 19642
spec 3290 246 3291
spec 19643 19486 19644
subst 19491 19541 19494 19640 19645
subst 19491 19494 19041 19538 19646
* 208 1
s 19648
* 19485 19649
* 19488 19031
= 19651 19641
= 19031 1
+ 19220 51
+ 19224 51
= 19655 1
+ 51 3866
+ 1 19657
spec 4941 3866 4943
+ 3866 51
+ 1 19660
+ 917 51
+ 5 19662
= 19663 8
= 926 19420
spec 15 3866 2446
spec 19665 51 19666
refl 19661
law 19668
subst 19664 19660 19657 19667 19669
spec 19260 51 19261
subst 19656 19661 19658 19670 19671
subst 19656 19658 19486 19659 19672
s 19220
= 1 19655
+ 19220 0
s 19676
+ 19224 0
s 19678
= 19679 208
add0 19220
law 19681
refl 19677
law 19683
subst 19680 19676 19220 19682 19684
addS 19220 0
law 19686
subst 19656 19677 19674 19685 19687
refl 19654
law 19689
subst 19675 19654 19674 19688 19690
= 19031 208
= 19030 1
* 246 1
* 3286 5
= 19695 1
+ 55 3866
+ 4068 917
= 19698 19420
refl 19697
law 19700
subst 19699 55 1 16386 19701
spec 3289 1 19395
subst 19696 19697 19220 19702 19703
= 19030 64
refl 19648
law 19706
subst 19705 208 246 18299 19707
subst 19693 19694 19220 19704 19708
refl 19649
law 19710
subst 19692 19648 19220 19709 19711
subst 19653 19674 19654 19691 19712
subst 19653 19654 19486 19673 19713
refl 19650
law 19715
subst 19652 19649 19486 19714 19716
* 1 19031
= 19032 19718
s 208
= 19029 1
+ 246 51
+ 3286 51
= 19723 1
+ 51 4190
+ 51 18251
= 19726 246
refl 19725
law 19728
subst 19727 4190 246 18283 19729
spec 4031 51 18278
subst 19724 19725 19485 19730 19731
s 246
= 1 19723
+ 246 0
s 19735
+ 3286 0
s 19737
= 19738 208
add0 246
law 19740
refl 19736
law 19742
subst 19739 19735 246 19741 19743
addS 246 0
law 19745
subst 19724 19736 19733 19744 19746
refl 19722
law 19748
subst 19734 19722 19733 19747 19749
= 19029 208
refl 19720
law 19752
subst 19751 208 246 18299 19753
subst 19721 19733 19722 19750 19754
subst 19721 19722 19485 19732 19755
* 19720 19649
refl 19757
law 19758
subst 19719 19720 19485 19756 19759
subst 19033 19650 19487 19717 19760
subst 19033 19487 19041 19647 19761
subst 19033 19041 19044 19484 19762
subst 19027 208 5 19028 19763
mp 19021 19022 19764
intro 19765
mp 19018 2446 19766
intro 19767
gen 19768
mp 211 19011 19769
intro 19770
dne 19771
intro 19772
gen 19773
mp 1237 19009 19774
intro 19775
imp 1209 89
all 19777
= 14863 17
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 1458 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
* 208 5
spec 275 19789 2446
spec 19788 17 19790
imp 1466 89
all 19792
imp 19793 89
spec 19792 1 2446
imp 14870 1466
* 1265 1
+ 19797 5
= 19798 758
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 4410 19803
imp 19804 89
imp 19805 4419
all 19806
= 1202 1386
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
imp 1200 19812
imp 19813 89
= 1386 1211
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 1200 19819
imp 19820 89
imp 19814 19821
all 19822
all 19823
spec 1222 127 2446
spec 19824 17 19825
spec 19807 5 19826
spec 19796 1 19827
mp 1209 19828 2446
mp 1218 19795 19829
intro 19830
mp 19794 2446 19831
intro 19832
gen 19833
mp 19778 19791 19834
intro 19835
dne 19836
gen 19837
gen 19838
gen 19839
mp 1229 19776 19840
intro 19841
mp 1208 2446 14997
intro 19843
dne 19844
mp 1200 2446 19845
mp 1206 2446 2446
intro 19847
intro 19848
mp 1208 2446 19849
intro 19850
dne 19851
spec 1340 1 2446
= 1 15010
subst 19854 1202 142 2446 15018
subst 4494 1202 1211 15019 19855
mp 1212 19853 19856
intro 19857
mp 1342 2446 19858
intro 19859
gen 19860
mp 1205 19852 19861
intro 19862
dne 19863
mp 1215 19846 19864
intro 19865
intro 19866
gen 19867
gen 19868
gen 19869
gen 19870
mp 1223 19842 19871
intro 19872
= 8 258
imp 19874 89
all 19875
imp 19876 89
imp 19877 979
imp 250 19878
all 19879
imp 19880 1184
imp 19881 89
imp 19882 89
imp 250 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
imp 1192 19888
all 19889
imp 431 979
imp 250 19891
all 19892
imp 19893 215
imp 19894 89
imp 19895 89
imp 250 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
ind 1192
= 59 183
imp 19903 89
all 19904
imp 19905 89
imp 431 19906
imp 250 19907
all 19908
imp 117 89
imp 19909 19910
imp 19911 89
imp 19912 89
imp 256 19913
imp 19914 89
spec 19899 208 2446
mp 256 2446 18224
= 246 0
imp 19918 89
all 19919
imp 19920 89
spec 196 0 2446
spec 2889 1 2890
spec 2888 0 19923
mp 250 19924 2446
mp 431 19925 2446
mp 19921 19922 19926
intro 19927
dne 19928
intro 19929
intro 19930
gen 19931
mp 19909 2446 19932
mp 117 19933 14845
intro 19934
mp 19912 19917 19935
intro 19936
mp 19915 19916 19937
intro 19938
mp 19901 19902 19939
= 8 499
imp 19941 89
all 19942
imp 19943 89
imp 19944 979
imp 250 19945
all 19946
imp 1477 89
imp 19947 19948
imp 19949 89
imp 19950 89
imp 250 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
* 5 183
= 246 19957
imp 19958 89
all 19959
imp 19960 89
* 17 258
= 59 19962
imp 19963 89
all 19964
imp 19965 89
imp 19877 19966
imp 250 19967
all 19968
= 128 19957
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
imp 19969 19974
imp 19975 89
imp 19976 89
imp 19961 19977
imp 19978 89
spec 19954 19462 2446
= 246 183
imp 19981 89
all 19982
imp 19983 89
spec 1167 1 2446
spec 1166 6 19985
mp 250 19986 2446
spec 256 5 2446
mp 19984 19987 19988
mp 19961 2446 19989
= 1 183
imp 19991 89
spec 7577 183 7579
imp 1252 1107
imp 250 19994
spec 19995 1 2446
mp 250 19996 2446
spec 381 17 3114
spec 224 183 17567
mp 19877 19999 2446
mp 19992 20000 2446
mp 262 19998 20001
mp 1180 19997 20002
mp 979 19993 20003
mp 19966 2446 20004
intro 20005
= 64 19957
spec 19964 5 2446
= 7132 19962
subst 386 1 183 2446 6901
* 1 258
= 263 20011
spec 66 183 2446
spec 20012 5 20013
subst 20009 183 1 20010 20014
mp 20007 20008 20015
intro 20016
mp 19966 2446 20017
intro 20018
mp 19992 20006 20019
intro 20020
dne 20021
intro 20022
intro 20023
gen 20024
mp 19969 2446 20025
= 8 19957
imp 20027 89
all 20028
imp 20029 89
spec 14174 1 14175
spec 15369 19462 20031
mp 136 20032 2446
spec 585 1 2446
spec 584 6 20034
mp 19984 20035 19988
mp 20030 20033 20036
mp 19973 20026 20037
intro 20038
mp 19976 19990 20039
intro 20040
mp 19979 19980 20041
intro 20042
intro 20043
mp 136 2446 2446
intro 20045
intro 20046
mp 1185 2446 20047
intro 20048
dne 20049
mp 136 20044 20050
intro 20051
mp 1183 2446 2446
intro 20053
intro 20054
mp 1185 2446 20055
intro 20056
dne 20057
mp 1183 20052 20058
intro 20059
mp 1186 2446 2446
intro 20061
intro 20062
mp 1188 2446 20063
intro 20064
dne 20065
mp 1186 20060 20066
intro 20067
mp 1188 2446 14331
intro 20069
dne 20070
mp 250 20068 20071
intro 20072
mp 1189 20073 2446
mp 19956 2446 20074
intro 20075
gen 20076
mp 1191 2446 20077
intro 20078
dne 20079
intro 20080
gen 20081
mp 19890 19940 20082
gen 20083
mp 1194 19873 20084
intro 20085
= 474 306
imp 20087 89
all 20088
imp 20089 89
* 127 64
= 20091 69
spec 20088 64 2446
* 142 7563
= 20094 1
* 340 5
* 472 17
= 20097 7132
refl 20096
law 20099
subst 20098 340 17 2446 20100
= 1 20097
spec 8201 5 8202
subst 20102 20096 20091 20103 20100
subst 20095 20096 69 20101 20104
mp 20092 20093 20105
intro 20106
mp 20090 2446 20107
intro 20108
gen 20109
mp 436 2446 20110
intro 20111
dne 20112
intro 20113
gen 20114
gen 20115
gen 20116
mp 1176 20086 20117
intro 20118
+ 905 1
= 20120 69
imp 20121 89
all 20122
imp 20123 89
= 20120 5
imp 20125 89
all 20126
imp 20127 89
imp 20128 250
imp 909 20129
spec 2889 905 2890
spec 20130 59 20131
= 51 905
imp 2838 250
spec 125 51 2446
spec 20134 905 20135
= 1 905
refl 905
law 20138
subst 20137 905 51 3012 20139
mp 20133 20136 20140
mp 909 20132 20141
= 20120 163
imp 20143 89
all 20144
imp 20145 89
imp 250 20146
imp 301 20147
= 15437 472
imp 20149 89
all 20150
imp 20151 89
imp 123 20152
imp 1248 20153
all 20154
spec 15452 5 15453
spec 20155 51 20156
spec 20148 1 20157
mp 328 20158 2446
mp 250 20159 2446
mp 20124 20142 20160
intro 20161
intro 20162
gen 20163
gen 20164
mp 1168 20119 20165
intro 20166
mp 315 2446 2446
intro 20168
intro 20169
mp 317 2446 20170
intro 20171
dne 20172
mp 301 20173 8457
= 162 501
imp 20175 89
imp 536 20176
imp 20177 89
imp 20178 89
all 20179
imp 2149 296
imp 20180 89
imp 1248 20182
imp 20183 89
imp 20181 20184
mp 20183 2446 2446
intro 20186
intro 20187
mp 20185 2446 20188
intro 20189
dne 20190
mp 1248 20191 9577
imp 4459 202
+ 527 5
= 20194 501
imp 20195 89
imp 732 20196
imp 20197 89
+ 8065 17
= 20199 758
imp 20200 89
imp 1990 20201
imp 20202 89
+ 8051 1
= 20204 758
imp 20205 89
imp 1598 20206
imp 20207 89
imp 1845 544
imp 20209 89
imp 20208 20210
imp 20203 20211
* 758 501
+ 20213 127
= 20214 1386
imp 20215 89
imp 10652 20216
imp 20217 89
+ 759 1
= 20219 1386
imp 20220 89
imp 3329 20221
imp 20222 89
imp 11256 10665
imp 20224 89
imp 20223 20225
imp 20218 20226
all 20227
* 1386 758
+ 20229 17
= 20230 1531
imp 20231 89
imp 14225 20232
imp 20233 89
+ 1604 1
= 20235 1531
imp 20236 89
imp 1654 20237
imp 20238 89
imp 10968 544
imp 20240 89
imp 20239 20241
imp 20234 20242
all 20243
all 20244
= 3086 1564
imp 20246 89
imp 9970 20247
imp 20248 89
+ 1622 1
= 20250 1564
imp 20251 89
imp 2015 20252
imp 20253 89
imp 20254 546
imp 20249 20255
all 20256
all 20257
all 20258
= 528 1677
imp 20260 89
imp 526 20261
imp 20262 89
= 537 1677
imp 20264 89
imp 536 20265
imp 20266 89
imp 20267 546
imp 20263 20268
all 20269
all 20270
all 20271
all 20272
spec 553 501 2446
spec 20273 142 20274
spec 20259 127 20275
spec 20245 5 20276
spec 20228 17 20277
spec 20212 1 20278
mp 20198 20279 2446
mp 20178 20280 2446
intro 11724
mp 20193 20281 20282
intro 20283
dne 20284
intro 20285
mp 20175 2446 2446
intro 20287
intro 20288
mp 20177 2446 20289
intro 20290
dne 20291
mp 20175 20286 20292
intro 20293
mp 20177 2446 3220
intro 20295
dne 20296
mp 536 20294 20297
intro 20298
mp 20178 20299 2446
mp 4459 2446 20300
intro 20301
gen 20302
mp 20180 20192 20303
intro 20304
dne 20305
intro 20306
mp 308 2446 2446
intro 20308
intro 20309
mp 310 2446 20310
intro 20311
dne 20312
mp 308 20307 20313
intro 20314
mp 305 2446 2446
intro 20316
intro 20317
mp 310 2446 20318
intro 20319
dne 20320
mp 305 20315 20321
intro 20322
mp 311 20323 2446
mp 37 2446 20324
intro 20325
gen 20326
mp 313 20174 20327
intro 20328
dne 20329
mp 119 2446 20330
intro 20331
mp 1142 2446 2446
intro 20333
intro 20334
mp 1153 2446 20335
intro 20336
dne 20337
mp 295 20338 2446
subst 386 1 0 20339 6901
mp 297 2446 2446
intro 20341
intro 20342
mp 317 2446 20343
intro 20344
dne 20345
mp 295 20346 2446
subst 543 0 1 20340 20347
mp 119 2446 20348
intro 20349
mp 2204 20332 20350
intro 20351
dne 20352
intro 20353
intro 20354
gen 20355
gen 20356
gen 20357
gen 20358
mp 1160 20167 20359
intro 20360
spec 897 1 2446
mp 893 2446 2446
intro 20363
intro 20364
mp 896 20362 20365
intro 20366
dne 20367
= 384 51
imp 20369 89
mp 983 2446 2446
intro 20371
intro 20372
mp 985 2446 20373
intro 20374
dne 20375
spec 982 384 20376
spec 427 1 2446
mp 423 2446 2446
intro 20379
intro 20380
mp 426 20378 20381
intro 20382
dne 20383
mp 418 20384 2446
mp 422 20377 20385
= 51 384
imp 2838 89
imp 975 20388
spec 204 51 2446
spec 20389 384 20390
mp 1126 2446 2446
intro 20392
intro 20393
mp 1136 2446 20394
intro 20395
dne 20396
mp 1126 20391 20397
subst 1131 384 51 2446 2713
mp 20387 20398 20399
intro 20400
mp 20370 20386 20401
subst 1131 384 1 20402 2713
mp 1131 2446 20403
intro 20404
mp 864 20368 20405
intro 20406
intro 20407
gen 20408
mp 1141 20361 20409
intro 20410
imp 1130 89
imp 2918 20412
imp 975 20413
all 20414
* 384 384
= 2411 20416
imp 20417 89
all 20418
imp 20419 89
= 2411 920
imp 20421 89
all 20422
imp 20423 89
imp 219 20412
imp 975 20425
all 20426
imp 20427 1137
imp 20424 20428
imp 1126 20429
spec 1121 384 2446
spec 20430 51 20431
mp 1126 20432 2773
+ 2410 51
= 20434 20416
spec 20418 51 2446
= 20434 1
+ 51 2744
+ 51 20438
= 1 20416
= 20416 1
* 2744 2744
= 20442 1
+ 2744 2744
+ 2744 1
= 20445 19485
spec 4032 51 4033
spec 20446 2744 20447
* 51 2744
+ 20449 20449
= 20450 1
+ 2744 20449
= 20452 20445
= 20449 1
spec 4066 51 4073
subst 20454 3270 2744 3282 20455
refl 20452
law 20457
subst 20453 20449 2744 20456 20458
+ 1 20449
= 20450 20460
refl 20450
law 20462
subst 20461 20449 2744 20456 20463
subst 20451 20452 20444 20459 20464
spec 3285 2744 3292
subst 20443 20450 20444 20465 20466
subst 20443 20444 20439 20448 20467
* 2744 384
= 20469 3283
refl 20469
law 20471
subst 20470 384 2744 2760 20472
* 1 384
= 20416 20474
refl 20416
law 20476
subst 20475 384 2744 2760 20477
subst 20441 20469 20442 20473 20478
subst 20441 20442 20439 20468 20479
subst 20440 20416 20439 20480 20477
+ 20438 51
= 20482 1
+ 2744 51
+ 51 20484
= 20485 246
spec 20446 51 20447
refl 20485
law 20488
subst 20486 20484 20438 20487 20489
+ 20438 1
+ 51 20445
= 20491 20492
spec 4032 2744 4033
spec 20493 51 20494
subst 20483 20485 20439 20490 20495
= 20434 4190
= 2410 1
s 2744
= 1 20484
= 20484 1
s 2762
= 20502 208
refl 20502
law 20504
subst 20503 2762 2744 2764 20505
addS 2744 0
law 20507
subst 20501 20502 20499 20506 20508
refl 20484
law 20510
subst 20500 20484 20499 20509 20511
= 2410 208
refl 2410
law 20514
subst 20513 384 2744 2760 20515
subst 20498 20499 20484 20512 20516
subst 20498 20484 20438 20487 20517
refl 20434
law 20519
subst 20497 2410 20438 20518 20520
subst 20437 20482 20439 20496 20521
subst 20437 20439 20416 20481 20522
mp 20435 20436 20523
intro 20524
mp 20420 20433 20525
= 971 51
imp 20527 89
all 20528
imp 20529 89
spec 196 51 2446
imp 123 975
imp 996 20532
all 20533
spec 140 384 2446
spec 20534 1 20535
spec 20533 51 20536
mp 975 20537 2446
mp 2918 20538 2446
mp 20530 20531 20539
intro 20540
intro 20541
intro 20542
gen 20543
mp 20415 20526 20544
mp 1137 20411 20545
intro 20546
= 926 142
imp 20548 89
all 20549
imp 20550 89
= 500 920
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20551 20556
imp 20557 89
imp 20558 123
all 20559
imp 20560 1108
imp 975 20561
all 20562
imp 20563 89
imp 996 20564
imp 20565 89
imp 1117 20566
imp 20566 1117
imp 20568 89
imp 20567 20569
spec 1102 5 2446
mp 20568 2446 2446
intro 20572
intro 20573
mp 20570 20571 20574
intro 20575
dne 20576
mp 996 2446 2446
imp 1369 89
imp 1180 20579
imp 975 20580
spec 20581 1 2446
mp 975 20582 2446
spec 5677 1 5678
imp 20558 89
all 20585
spec 967 17 2446
= 500 142
imp 20588 89
all 20589
imp 20590 89
spec 196 127 2446
* 258 258
+ 20593 1
= 20594 142
imp 20595 89
all 20596
imp 20597 89
= 500 20593
imp 20599 89
all 20600
imp 20601 89
* 499 499
= 1616 20603
imp 20604 89
all 20605
imp 20606 89
+ 20603 1
= 20608 5
imp 20609 89
all 20610
imp 20611 89
imp 20612 3777
imp 20607 20613
* 183 183
spec 11046 20615 11047
spec 20614 127 20616
mp 20602 20617 2446
= 20594 917
imp 20619 89
all 20620
imp 20621 89
= 20608 1068
imp 20623 89
all 20624
imp 20625 89
= 1069 5
imp 20627 89
all 20628
imp 20629 89
imp 20630 20612
imp 20626 20631
* 502 502
+ 20633 1
= 20634 17
imp 20635 89
all 20636
imp 20637 89
= 20634 5
imp 20639 89
all 20640
imp 20641 89
imp 123 20642
imp 20638 20643
all 20644
spec 140 20615 2446
spec 20645 3866 20646
spec 20632 127 20647
= 20608 69
imp 20649 89
all 20650
imp 20651 89
imp 3771 20652
imp 3392 20653
+ 15050 1
= 20655 163
imp 20656 89
all 20657
imp 20658 89
imp 123 20659
imp 3609 20660
all 20661
* 1920 17
+ 20663 1
= 20664 163
imp 20665 89
all 20666
imp 20667 89
imp 123 20668
imp 6865 20669
all 20670
all 20671
spec 172 183 2446
spec 20672 1 20673
spec 20662 183 20674
spec 20654 1 20675
imp 136 3771
imp 1005 20677
spec 3780 5 3781
spec 20678 1 20679
mp 2079 20680 2446
= 926 501
imp 20682 89
all 20683
imp 20684 89
= 1616 920
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
imp 20685 20690
imp 20691 89
imp 20692 136
spec 20693 1 2446
mp 20558 20694 2446
mp 123 20681 20695
mp 5675 20676 20696
mp 5675 20697 20696
mp 20622 20648 20698
mp 20551 2446 2446
intro 20700
intro 20701
mp 20557 2446 20702
intro 20703
dne 20704
mp 20551 20699 20705
mp 20598 20618 20706
mp 20591 20592 20707
mp 89 2446 20708
intro 20709
gen 20710
mp 20586 20587 20711
intro 20712
dne 20713
intro 20714
mp 913 20584 20715
mp 219 20583 20716
mp 1107 20717 2446
intro 20718
intro 20719
intro 20720
gen 20721
mp 20563 20578 20722
intro 20723
mp 20566 20577 20724
intro 20725
intro 20726
intro 20727
gen 20728
gen 20729
mp 1122 20547 20730
intro 20731
mp 975 2446 2446
intro 20733
intro 20734
mp 985 2446 20735
intro 20736
dne 20737
mp 975 2446 20738
imp 1084 89
all 20740
spec 967 5 2446
imp 5675 987
imp 2311 20743
imp 445 20744
spec 1000 5 2446
spec 20745 17 20746
mp 818 20747 2446
mp 996 20748 2446
= 522 183
imp 20750 89
all 20751
imp 20752 89
imp 201 5675
imp 20753 20754
spec 11851 208 11852
spec 20755 17 20756
spec 15351 1 15352
imp 20558 136
spec 20759 1 2446
mp 1084 20760 2446
mp 123 20758 20761
mp 188 20757 20762
imp 20558 305
spec 1030 17 2446
mp 2311 20765 2908
spec 20764 1 20766
mp 1084 20767 2446
mp 280 20763 20768
mp 666 20749 20769
mp 2317 20770 2446
mp 89 2446 20771
intro 20772
gen 20773
mp 20741 20742 20774
intro 20775
dne 20776
intro 20777
intro 20778
intro 20779
gen 20780
mp 1094 20739 20781
intro 20782
intro 20783
mp 1098 2446 20784
spec 1066 1 2446
mp 975 20786 2446
mp 987 20787 2446
imp 20692 123
all 20789
imp 20790 20579
imp 975 20791
spec 20792 1 2446
imp 20388 975
imp 250 20794
spec 225 51 2446
spec 20795 1 20796
spec 1054 1 2446
spec 1053 17 20798
= 64 17
spec 1105 5 2446
= 7563 1
= 1 69
refl 59
law 20804
subst 20803 59 64 17768 20805
subst 20802 59 17 2446 20806
mp 20800 20801 20807
intro 20808
mp 1107 20799 20809
imp 250 3119
spec 204 0 2446
spec 20811 17 20812
spec 117 51 2446
mp 391 2892 20814
mp 2311 20815 2446
mp 301 20813 20816
mp 8445 20817 9593
intro 20818
mp 2204 20810 20819
mp 206 20820 3128
intro 20821
mp 3119 3125 20822
mp 250 20797 20823
imp 5675 544
spec 204 5 2446
spec 20825 17 20826
mp 666 20827 2446
subst 386 1 51 2446 6901
subst 8376 51 1 20829 15906
subst 20803 59 5 20830 20805
subst 543 59 17 2446 20831
mp 1872 20828 20832
intro 20833
refl 51
law 20835
subst 409 51 1 2446 20836
mp 409 20834 20837
intro 20838
mp 20388 20824 20839
mp 975 20793 20840
= 1069 142
imp 20842 89
all 20843
imp 20844 89
= 7161 501
imp 20846 89
all 20847
imp 20848 89
imp 20849 20693
= 1069 758
imp 20851 89
all 20852
imp 20853 89
= 926 758
imp 20855 89
all 20856
imp 20857 89
= 3339 920
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
imp 20858 20863
imp 20864 89
imp 20865 123
imp 20854 20866
all 20867
spec 1088 127 2446
spec 20868 5 20869
spec 20850 1 20870
all 309
imp 20872 89
= 1069 306
imp 20874 89
all 20875
imp 20876 89
= 7161 527
imp 20878 89
all 20879
imp 20880 89
+ 527 1
= 20882 5
imp 20883 89
all 20884
imp 20885 89
= 7161 5
imp 20887 89
all 20888
imp 20889 89
imp 20886 20890
imp 20881 20891
= 7173 17
imp 20893 89
all 20894
imp 20895 89
= 7173 5
imp 20897 89
all 20898
imp 20899 89
imp 123 20900
imp 20896 20901
all 20902
spec 140 917 2446
spec 20903 69 20904
spec 20892 127 20905
= 7161 472
imp 20907 89
all 20908
imp 20909 89
imp 136 20910
imp 1867 20911
= 162 592
imp 20913 89
all 20914
imp 20915 89
imp 123 20916
imp 10530 20917
all 20918
= 4017 127
imp 20920 89
all 20921
imp 20922 89
+ 7903 1
= 20924 163
imp 20925 89
all 20926
imp 20927 89
imp 123 20928
imp 20923 20929
all 20930
all 20931
spec 172 5 2446
spec 20932 17 20933
spec 20919 5 20934
spec 20912 5 20935
imp 132 89
imp 19948 1252
spec 221 17 2446
spec 20938 5 20939
mp 20937 20940 2446
mp 1263 20936 20941
mp 8322 20942 8344
mp 20877 20906 20943
= 69 127
= 306 1
imp 20946 20886
spec 125 69 2446
spec 20947 127 20948
mp 20945 20949 2446
mp 20873 20944 20950
mp 20845 20871 20951
mp 20558 20952 2446
intro 20953
gen 20954
mp 20560 20841 20955
mp 1107 20956 20809
mp 89 2446 20957
intro 20958
all 20759
spec 20792 5 2446
mp 996 20961 2446
= 7161 142
imp 20963 89
all 20964
imp 20965 89
= 7173 501
imp 20967 89
all 20968
imp 20969 89
imp 20692 1477
imp 20970 20971
spec 20868 17 20869
spec 20972 1 20973
= 7161 306
imp 20975 89
all 20976
imp 20977 89
= 7173 527
imp 20979 89
all 20980
imp 20981 89
imp 20886 20900
imp 20982 20983
+ 3728 1
= 20985 17
imp 20986 89
all 20987
imp 20988 89
= 20985 5
imp 20990 89
all 20991
imp 20992 89
imp 123 20993
imp 20989 20994
all 20995
spec 140 1068 2446
spec 20996 69 20997
spec 20984 127 20998
= 7173 472
imp 21000 89
all 21001
imp 21002 89
imp 1477 21003
imp 15418 21004
= 4017 501
imp 21006 89
all 21007
imp 21008 89
= 20924 592
imp 21010 89
all 21011
imp 21012 89
imp 123 21013
imp 21009 21014
all 21015
= 6735 127
imp 21017 89
all 21018
imp 21019 89
+ 6297 1
= 21021 163
imp 21022 89
all 21023
imp 21024 89
imp 123 21025
imp 21020 21026
all 21027
all 21028
spec 172 17 2446
spec 21029 17 21030
spec 21016 17 21031
spec 21005 5 21032
mp 8326 21033 17453
mp 132 21034 2446
mp 20978 20999 21035
mp 20873 21036 20950
mp 20966 20974 21037
mp 20558 21038 2446
intro 21039
gen 21040
mp 20960 20962 21041
mp 818 21042 2446
mp 89 2446 21043
intro 21044
mp 215 20959 21045
intro 21046
dne 21047
mp 89 2446 21048
intro 21049
gen 21050
mp 978 2446 21051
intro 21052
dne 21053
intro 21054
mp 363 2446 2446
intro 21056
intro 21057
mp 1057 2446 21058
intro 21059
dne 21060
mp 363 21055 21061
intro 21062
mp 1057 2446 20735
intro 21064
dne 21065
mp 975 21063 21066
intro 21067
mp 1058 2446 2446
intro 21069
intro 21070
mp 1060 2446 21071
intro 21072
dne 21073
mp 1058 21068 21074
intro 21075
mp 1060 2446 9354
intro 21077
dne 21078
mp 979 21076 21079
intro 21080
mp 1061 21081 2446
mp 89 2446 21082
intro 21083
gen 21084
mp 1063 20788 21085
intro 21086
dne 21087
intro 21088
dne 21089
intro 21090
mp 1094 2446 2446
intro 21092
intro 21093
mp 1096 2446 21094
intro 21095
dne 21096
mp 1094 21091 21097
intro 21098
mp 1096 2446 20735
intro 21100
dne 21101
mp 975 21099 21102
intro 21103
mp 1097 21104 2446
intro 21105
mp 1099 20785 21106
intro 21107
gen 21108
mp 1103 20732 21109
intro 21110
spec 914 5 3590
+ 920 1
= 21113 127
imp 21114 89
all 21115
imp 21116 89
= 500 20615
imp 21118 89
all 21119
imp 21120 89
+ 20615 1
= 21122 5
imp 21123 89
all 21124
imp 21125 89
imp 21126 3771
imp 21121 21127
spec 3780 19042 3781
spec 21128 17 21129
mp 1081 2446 2446
intro 21131
intro 21132
mp 1083 2446 21133
intro 21134
dne 21135
mp 1081 21130 21136
= 21113 1068
imp 21138 89
all 21139
imp 21140 89
= 21122 1603
imp 21142 89
all 21143
imp 21144 89
imp 20890 21126
imp 21145 21146
= 20594 17
imp 21148 89
all 21149
imp 21150 89
= 20594 5
imp 21152 89
all 21153
imp 21154 89
imp 123 21155
imp 21151 21156
all 21157
spec 140 19042 2446
spec 21158 917 21159
spec 21147 17 21160
= 21122 163
imp 21162 89
all 21163
imp 21164 89
imp 201 21165
imp 666 21166
+ 18507 1
= 21168 472
imp 21169 89
all 21170
imp 21171 89
imp 123 21172
imp 9754 21173
all 21174
+ 9794 1
= 21176 163
imp 21177 89
all 21178
imp 21179 89
imp 123 21180
imp 1005 21181
all 21182
all 21183
spec 172 208 2446
spec 21184 5 21185
spec 21175 208 21186
spec 21167 5 21187
mp 363 21188 2446
mp 363 21189 2446
mp 21141 21161 21190
mp 1073 21191 2446
mp 21117 21137 21192
mp 3762 3763 21193
intro 21194
mp 1056 21112 21195
intro 21196
intro 21197
gen 21198
gen 21199
gen 21200
mp 1089 21111 21201
intro 21202
spec 1043 1 2446
mp 975 21204 2446
mp 987 21205 2446
imp 280 89
imp 975 21207
imp 21208 89
imp 21209 89
imp 1107 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
spec 21213 1 2446
spec 1053 5 20798
mp 979 21217 2446
= 0 5
spec 20811 5 20812
spec 2886 5 2891
mp 391 21221 20814
mp 996 21222 2446
mp 328 21220 21223
mp 21219 21224 8014
intro 21225
mp 1051 21218 21226
mp 206 21227 3128
intro 21228
mp 3119 3125 21229
mp 250 20797 21230
mp 409 2446 20837
intro 21232
mp 20388 21231 21233
mp 975 2446 21234
spec 224 5 17567
spec 589 1 2446
spec 588 5 21237
mp 979 21238 2446
mp 1051 21239 21226
mp 219 21236 21240
mp 1032 21241 2446
mp 363 21235 21242
intro 21243
mp 1058 9352 21244
intro 21245
mp 1061 21216 21246
intro 21247
intro 21248
mp 1032 2446 2446
intro 21250
intro 21251
mp 1034 2446 21252
intro 21253
dne 21254
mp 1032 21249 21255
intro 21256
mp 980 2446 2446
intro 21258
intro 21259
mp 1034 2446 21260
intro 21261
dne 21262
mp 980 21257 21263
intro 21264
mp 1035 2446 2446
intro 21266
intro 21267
mp 1037 2446 21268
intro 21269
dne 21270
mp 1035 21265 21271
intro 21272
mp 1037 2446 9354
intro 21274
dne 21275
mp 979 21273 21276
intro 21277
mp 1038 21278 2446
mp 21215 2446 21279
intro 21280
gen 21281
mp 1040 21206 21282
intro 21283
dne 21284
intro 21285
intro 21286
gen 21287
mp 1067 21203 21288
intro 21289
spec 1049 1 2446
subst 979 5 0 2446 2446
mp 1048 21291 21292
mp 206 2446 21293
intro 21294
intro 21295
intro 21296
gen 21297
gen 21298
mp 1055 21290 21299
intro 21300
spec 49 1 2446
= 1 705
refl 48
law 21304
subst 21303 48 5 2446 21305
subst 543 48 0 21302 21306
mp 296 2446 21307
intro 21308
gen 21309
mp 1047 2446 21310
intro 21311
dne 21312
intro 21313
gen 21314
mp 1050 21301 21315
intro 21316
imp 358 89
imp 21318 89
imp 980 21319
imp 21320 89
imp 21321 89
imp 1107 21322
imp 21323 89
imp 21324 89
all 21325
imp 21326 89
spec 21325 1 2446
mp 1032 21258 2446
intro 21329
mp 1035 9352 21330
intro 21331
mp 1038 21328 21332
intro 21333
mp 21327 2446 21334
intro 21335
dne 21336
intro 21337
intro 21338
gen 21339
mp 983 20733 21340
intro 21341
mp 986 2446 21342
intro 21343
dne 21344
intro 21345
intro 21346
gen 21347
mp 1044 21317 21348
intro 21349
imp 1084 280
imp 2311 21351
spec 1027 5 2446
spec 21352 1 21353
mp 996 21354 2446
mp 945 21355 2446
intro 21356
gen 21357
intro 21358
gen 21359
mp 1031 21350 21360
intro 21361
imp 1184 280
spec 497 5 2446
spec 21363 1 21364
= 1069 17
imp 21366 89
all 21367
imp 21368 89
= 184 1068
imp 21370 89
all 21371
imp 21372 89
= 522 1603
imp 21374 89
all 21375
imp 21376 89
imp 20890 5675
imp 21377 21378
spec 11851 917 11852
spec 21379 5 21380
spec 1023 5 2446
mp 996 21382 2446
mp 21373 21381 21383
= 1069 917
imp 21385 89
all 21386
imp 21387 89
= 7161 1068
imp 21389 89
all 21390
imp 21391 89
imp 20630 20890
imp 21392 21393
spec 20903 3866 20904
spec 21394 5 21395
= 7161 69
imp 21397 89
all 21398
imp 21399 89
imp 136 21400
imp 132 21401
spec 20932 1 20933
spec 170 5 21403
spec 21402 1 21404
mp 123 21405 2446
mp 123 21406 2446
mp 21388 21396 21407
mp 938 2446 2446
intro 21409
intro 21410
mp 944 2446 21411
intro 21412
dne 21413
mp 938 21408 21414
mp 21369 21384 21415
mp 11837 11838 21416
intro 21417
mp 215 21365 21418
intro 21419
intro 21420
gen 21421
gen 21422
mp 1028 21362 21423
intro 21424
s 4068
+ 21426 1
= 21427 917
imp 21428 89
all 21429
imp 21430 89
= 7 21426
imp 21432 89
all 21433
imp 21434 89
= 184 9509
imp 21436 89
all 21437
imp 21438 89
+ 9509 1
= 21440 5
imp 21441 89
all 21442
imp 21443 89
imp 21444 201
imp 21439 21445
s 55
spec 6744 21447 6745
spec 21446 3866 21448
= 208 21447
imp 18281 201
spec 125 208 2446
spec 21451 21447 21452
= 1 21426
= 21426 1
= 21426 208
refl 21447
law 21457
subst 21456 55 1 16386 21458
subst 21455 208 4190 18298 21459
subst 21455 4190 246 18283 21460
subst 21454 21447 246 21461 21458
subst 18281 246 21447 21462 18299
mp 21450 21453 21463
mp 21435 21449 21464
= 21440 1068
imp 21466 89
all 21467
imp 21468 89
imp 20630 21444
imp 21469 21470
+ 9544 1
= 21472 17
imp 21473 89
all 21474
imp 21475 89
= 21472 5
imp 21477 89
all 21478
imp 21479 89
imp 123 21480
imp 21476 21481
all 21482
spec 140 21447 2446
spec 21483 3866 21484
spec 21471 3866 21485
= 21440 69
imp 21487 89
all 21488
imp 21489 89
imp 123 21490
imp 328 21491
imp 996 21492
= 21440 163
imp 21494 89
all 21495
imp 21496 89
imp 123 21497
imp 328 21498
imp 2311 21499
all 21500
all 21501
spec 1017 51 2446
spec 21502 1 21503
spec 21501 1 21504
spec 21493 1 21505
mp 975 21506 2446
spec 2886 1 2891
mp 391 21508 20814
mp 975 21509 2446
mp 250 21507 21510
mp 107 21511 17336
mp 21431 21486 21512
= 3866 3866
= 917 1
imp 21515 20630
spec 125 3866 2446
spec 21516 3866 21517
refl 3866
law 21519
mp 21514 21518 21520
mp 930 21513 21521
mp 21431 21465 21522
intro 21523
gen 21524
mp 1024 21425 21525
intro 21526
= 1007 9794
imp 21528 89
all 21529
imp 21530 89
s 8051
+ 21532 1
= 21533 14024
imp 21534 89
all 21535
imp 21536 89
+ 14024 1
= 21538 5
imp 21539 89
all 21540
imp 21541 89
= 21533 5
imp 21543 89
all 21544
imp 21545 89
imp 21542 21546
imp 21537 21547
* 758 142
s 21549
+ 21550 1
= 21551 17
imp 21552 89
all 21553
imp 21554 89
= 21551 5
imp 21556 89
all 21557
imp 21558 89
imp 123 21559
imp 21555 21560
all 21561
spec 140 17679 2446
spec 21562 18360 21563
spec 21548 70 21564
+ 161 51
+ 21566 1
= 21567 9794
imp 21568 89
all 21569
imp 21570 89
= 1007 21566
imp 21572 89
all 21573
imp 21574 89
+ 8051 51
= 21533 21576
imp 21577 89
all 21578
imp 21579 89
+ 21576 1
= 21581 5
imp 21582 89
all 21583
imp 21584 89
imp 21585 21546
imp 21580 21586
+ 163 51
spec 21562 21588 21563
spec 21587 18360 21589
= 17679 21588
= 1006 1
imp 21592 21546
spec 125 17679 2446
spec 21593 21588 21594
= 1 21566
= 21566 1
spec 18541 51 18542
= 21566 4190
refl 21588
law 21600
subst 21599 163 7144 8095 21601
subst 21597 17872 17698 21598 21602
subst 21596 21588 17698 21603 21601
s 7144
+ 2236 51
= 1 21606
= 21606 1
+ 2236 0
s 21609
= 21610 208
add0 7144
law 21612
refl 17878
law 21614
subst 21611 17877 7144 21613 21615
addS 7144 0
law 21617
subst 21608 17878 21605 21616 21618
refl 17872
law 21620
subst 21607 17872 21605 21619 21621
= 1006 208
refl 17679
law 21624
subst 21623 163 7144 8095 21625
subst 21592 21605 17872 21622 21626
subst 21592 17872 17698 21598 21627
subst 21592 17698 21588 21604 21628
mp 21591 21595 21629
mp 21575 21590 21630
+ 161 17
+ 21632 1
= 21633 9794
imp 21634 89
all 21635
imp 21636 89
= 21567 21632
imp 21638 89
all 21639
imp 21640 89
+ 8051 127
= 21581 21642
imp 21643 89
all 21644
imp 21645 89
+ 21642 1
= 21647 5
imp 21648 89
all 21649
imp 21650 89
imp 21651 21585
imp 21646 21652
+ 21549 51
+ 21654 1
= 21655 17
imp 21656 89
all 21657
imp 21658 89
= 21655 5
imp 21660 89
all 21661
imp 21662 89
imp 123 21663
imp 21659 21664
all 21665
+ 163 5
spec 140 21588 2446
spec 21666 21667 21668
spec 21653 18360 21669
= 162 161
imp 21671 89
all 21672
imp 21673 89
= 20204 8051
imp 21675 89
all 21676
imp 21677 89
+ 8051 5
= 21581 21679
imp 21680 89
all 21681
imp 21682 89
imp 250 21683
imp 21678 21684
+ 21549 1
= 21686 21549
imp 21687 89
all 21688
imp 21689 89
+ 21549 17
+ 21691 1
+ 21549 5
= 21692 21693
imp 21694 89
all 21695
imp 21696 89
imp 123 21697
imp 21690 21698
all 21699
* 1386 501
+ 21701 1
= 21702 127
imp 21703 89
all 21704
imp 21705 89
+ 21701 17
+ 21707 1
= 21708 150
imp 21709 89
all 21710
imp 21711 89
imp 123 21712
imp 21706 21713
all 21714
all 21715
spec 159 163 2446
spec 21716 163 21717
spec 21700 51 21718
spec 21685 5 21719
spec 107 163 2446
mp 21674 21720 21721
mp 328 21722 2446
mp 21641 21670 21723
= 21667 18360
= 21632 1
imp 21726 21651
spec 125 21667 2446
spec 21727 18360 21728
= 1 9794
subst 21730 18360 18680 18830 18828
+ 7144 5
spec 18541 5 18542
= 21632 42
refl 21667
law 21735
subst 21734 163 7144 8095 21736
subst 21726 21732 18680 21733 21737
subst 21726 18680 18360 21731 21738
mp 21725 21729 21739
mp 21637 21724 21740
mp 21571 21631 21741
mp 21531 21565 21742
= 21538 472
imp 21744 89
all 21745
imp 21746 89
imp 136 21747
imp 7429 21748
= 20664 592
imp 21750 89
all 21751
imp 21752 89
imp 123 21753
imp 7439 21754
all 21755
* 1655 17
+ 21757 1
= 21758 163
imp 21759 89
all 21760
imp 21761 89
imp 123 21762
imp 4392 21763
all 21764
all 21765
spec 172 258 2446
spec 21766 17 21767
spec 21756 5 21768
spec 21749 1 21769
mp 1005 21770 2446
mp 123 21771 2446
mp 21180 21743 21772
intro 21773
intro 21774
intro 21775
gen 21776
gen 21777
gen 21778
gen 21779
mp 1018 21527 21780
intro 21781
= 17 51
imp 21783 89
imp 544 987
imp 21784 21785
imp 445 21786
spec 991 5 2446
spec 21787 1 21788
mp 468 21789 2446
= 51 5
spec 20389 5 20390
mp 996 21792 2446
subst 358 5 51 2446 4502
mp 21791 21793 21794
intro 21795
mp 970 21790 21796
spec 20825 1 20826
mp 201 21798 2446
mp 202 21797 21799
intro 21800
intro 21801
intro 21802
gen 21803
gen 21804
mp 1001 21782 21805
intro 21806
spec 982 5 20376
mp 468 21808 2446
mp 970 21809 2446
mp 119 2446 21810
intro 21811
intro 21812
intro 21813
intro 21814
gen 21815
gen 21816
mp 992 21807 21817
intro 21818
= 926 183
imp 21820 89
all 21821
imp 21822 89
s 183
+ 21824 1
= 21825 920
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
imp 21823 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 967 21835
all 21836
= 926 0
imp 21838 89
all 21839
imp 21840 89
= 246 920
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
imp 21841 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
ind 967
spec 21849 0 2446
mp 912 21853 2446
intro 21854
mp 21851 21852 21855
= 926 499
imp 21857 89
all 21858
imp 21859 89
s 499
+ 21861 1
= 21862 920
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
imp 21860 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 1084 21872
spec 963 5 2446
spec 21873 1 21874
mp 945 21875 2446
mp 961 2446 21876
intro 21877
gen 21878
mp 966 2446 21879
intro 21880
dne 21881
intro 21882
gen 21883
mp 21837 21856 21884
mp 968 21819 21885
intro 21886
= 21113 183
imp 21888 89
all 21889
imp 21890 89
* 19029 19029
= 21825 21892
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
imp 21891 21897
imp 21898 89
spec 959 208 2446
* 21824 21824
= 7 21901
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
imp 21126 21906
imp 21907 89
= 8 20615
imp 21909 89
all 21910
imp 21911 89
imp 21912 19402
imp 21126 21913
spec 229 19042 2446
spec 21914 6 21915
= 951 5
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
imp 21921 19877
spec 915 6 2446
spec 21922 19042 21923
mp 21830 21924 2446
mp 21891 21916 21925
mp 942 2446 2446
intro 21927
intro 21928
mp 944 2446 21929
intro 21930
dne 21931
mp 942 21926 21932
spec 933 208 2446
subst 21908 19042 6 21933 21934
mp 21899 21900 21935
intro 21936
mp 961 2446 21937
intro 21938
spec 959 1 2446
imp 136 20630
imp 1073 21941
= 7161 17
imp 21943 89
all 21944
imp 21945 89
imp 123 20890
imp 21946 21947
all 21948
spec 140 3866 2446
spec 21949 5 21950
spec 21942 6 21951
mp 938 21952 21414
mp 11876 21953 11882
mp 21823 2446 21954
mp 21829 21955 2446
intro 21956
mp 21832 21940 21957
intro 21958
mp 961 2446 21959
intro 21960
mp 21830 21939 21961
intro 21962
dne 21963
intro 21964
gen 21965
gen 21966
mp 964 21887 21967
intro 21968
spec 107 3866 2446
mp 930 2446 21970
spec 924 1 2446
mp 924 21971 21972
intro 21973
gen 21974
mp 934 21969 21975
intro 21976
s 3866
+ 21978 414
= 21979 19042
spec 922 414 2446
+ 5 5
+ 918 21982
= 21983 1
= 1 920
subst 21985 19042 19222 19468 19465
+ 19657 414
+ 51 917
+ 21988 21982
= 21989 1
+ 3866 414
+ 51 21991
+ 917 21982
+ 51 21993
= 21994 246
= 21993 1
+ 3866 1
+ 1 21997
+ 917 5
+ 5 21999
= 22000 8
spec 19665 1 19666
refl 21998
law 22003
subst 22001 21997 19220 22002 22004
spec 19253 1 19254
subst 21996 21998 19221 22005 22006
refl 21992
law 22008
subst 21995 21991 19221 22007 22009
+ 21988 1
= 22011 19095
spec 4032 3866 4033
spec 22012 414 22013
subst 21990 21992 19222 22010 22014
+ 1 21982
= 21983 22016
= 918 1
= 1 19662
= 19662 1
+ 3866 0
s 22021
+ 917 0
s 22023
= 22024 208
add0 3866
law 22026
refl 22022
law 22028
subst 22025 22021 3866 22027 22029
addS 3866 0
law 22031
subst 22020 22022 21978 22030 22032
refl 19660
law 22034
subst 22019 19660 21978 22033 22035
subst 22018 19660 19657 19667 22036
refl 21979
law 22038
subst 22017 21978 19657 22037 22039
subst 21984 21987 19222 22015 22040
subst 21984 19222 19042 21986 22041
mp 21980 21981 22042
intro 22043
gen 22044
mp 925 21977 22045
intro 22046
imp 219 89
spec 497 1 2446
spec 496 5 22049
mp 22048 22050 2446
mp 201 2446 22051
intro 22052
dne 22053
intro 22054
gen 22055
gen 22056
mp 916 22047 22057
intro 22058
+ 899 0
= 22060 0
spec 902 0 2446
= 22060 1
= 22060 2765
refl 22060
law 22065
subst 22064 899 0 3006 22066
subst 22063 3181 0 3183 22067
mp 22061 22062 22068
intro 22069
mp 904 2446 22070
= 2747 905
spec 907 0 2446
= 2747 1
subst 22074 51 905 20140 2751
mp 22072 22073 22075
intro 22076
mp 909 22071 22077
intro 22078
mp 912 22059 22079
intro 22080
= 2483 17
imp 22082 89
imp 395 22083
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
imp 391 22088
imp 22089 89
imp 2482 22090
imp 22091 89
imp 22092 89
all 22093
spec 336 1 2446
spec 335 384 22095
= 17 888
imp 22097 89
all 22098
imp 22099 89
imp 385 358
= 397 127
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
imp 395 22106
imp 22107 89
imp 391 22108
imp 22109 89
imp 22101 22110
imp 22111 89
imp 22112 89
all 22113
imp 848 89
all 22115
imp 22116 89
spec 379 5 2446
spec 22117 384 22118
imp 2449 89
spec 2448 5 2446
= 1 1743
= 1743 1
imp 385 338
= 397 142
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
imp 395 22129
imp 22130 89
imp 391 22131
imp 22132 89
imp 22124 22133
imp 22134 89
imp 22135 2816
imp 2527 22136
imp 385 1966
= 397 501
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 395 22143
imp 22144 89
imp 391 22145
imp 22146 89
imp 22138 22147
imp 22148 89
imp 22149 2484
imp 2540 22150
all 22151
imp 295 1781
= 341 758
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
imp 280 22158
imp 22159 89
imp 301 22160
imp 22161 89
imp 22153 22162
imp 22163 89
imp 22164 3248
imp 2852 22165
all 22166
all 22167
spec 566 17 2446
spec 22168 384 22169
spec 22152 5 22170
spec 22137 1 22171
mp 2826 22172 2446
mp 22112 22173 2446
= 1743 2529
imp 22135 409
= 127 414
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
all 22176
imp 22181 22182
imp 22182 22181
imp 22184 89
imp 22183 22185
spec 871 17 2446
mp 22183 2446 2446
intro 22188
intro 22189
mp 22186 22187 22190
intro 22191
dne 22192
mp 22181 22193 2446
spec 22176 1 22194
mp 22112 22195 2446
subst 386 1 51 22196 6901
refl 874
law 22198
subst 22175 51 1 22197 22199
subst 22123 2483 17 22174 22200
subst 22122 874 17 22201 22199
mp 2416 22121 22202
intro 22203
mp 22120 2446 22204
intro 22205
gen 22206
mp 22114 22119 22207
intro 22208
dne 22209
mp 22100 2446 22210
intro 22211
gen 22212
mp 22094 22096 22213
intro 22214
dne 22215
intro 22216
mp 893 2446 22217
= 17 414
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
subst 358 5 888 2446 4502
spec 886 1 2446
subst 864 888 5 22224 22225
mp 22223 2446 22226
intro 22227
gen 22228
mp 891 2446 22229
intro 22230
dne 22231
intro 22232
mp 894 22218 22233
intro 22234
gen 22235
mp 898 22081 22236
intro 22237
spec 880 1 2446
imp 885 879
imp 879 885
imp 22241 89
imp 22240 22242
spec 427 888 2446
mp 22240 2446 2446
intro 22245
intro 22246
mp 22243 22244 22247
intro 22248
dne 22249
mp 885 22250 2446
mp 879 22239 22251
intro 22252
gen 22253
mp 887 22238 22254
intro 22255
= 396 1743
imp 22257 89
spec 877 5 2446
spec 22258 1 22259
mp 875 22260 2446
mp 89 2446 22261
intro 22262
gen 22263
mp 877 2446 22264
intro 22265
dne 22266
intro 22267
gen 22268
mp 881 22256 22269
intro 22270
s 1743
+ 22272 1
= 22273 1743
imp 22274 89
all 22275
imp 22276 89
spec 196 874 2446
+ 1743 1
= 22279 1743
imp 22280 89
all 22281
imp 22282 89
+ 3985 1
= 22284 2350
imp 22285 89
all 22286
imp 22287 89
+ 2350 1
= 22289 5
imp 22290 89
all 22291
imp 22292 89
= 22284 5
imp 22294 89
all 22295
imp 22296 89
imp 22293 22297
imp 22288 22298
= 3989 17
imp 22300 89
all 22301
imp 22302 89
= 3989 5
imp 22304 89
all 22305
imp 22306 89
imp 123 22307
imp 22303 22308
all 22309
s 874
spec 140 22311 2446
spec 22310 874 22312
spec 22299 874 22313
* 384 183
+ 22315 1
= 22316 1743
imp 22317 89
all 22318
imp 22319 89
= 22273 22315
imp 22321 89
all 22322
imp 22323 89
= 22284 3375
imp 22325 89
all 22326
imp 22327 89
+ 3375 1
= 22329 5
imp 22330 89
all 22331
imp 22332 89
imp 22333 22297
imp 22328 22334
spec 22310 3419 22312
spec 22335 874 22336
= 22311 3419
= 22272 1
imp 22339 22297
spec 125 22311 2446
spec 22340 3419 22341
+ 51 21982
+ 51 22343
= 1 22315
= 22315 1
* 2744 3286
* 2744 18236
= 22348 1
+ 3286 3286
+ 18236 18236
= 22351 1
+ 5 3286
+ 51 22353
+ 17 18236
+ 51 22355
= 22356 246
spec 5143 5 5149
refl 22354
law 22359
subst 22357 22353 22343 22358 22360
spec 18245 3286 18246
subst 22352 22354 22344 22361 22362
+ 19410 19410
* 51 18236
+ 22365 22365
= 22366 1
+ 3286 19410
+ 18236 22365
= 22369 18244
= 22365 1
+ 905 9508
= 22372 1
+ 51 9508
= 22374 246
refl 19436
law 22376
subst 22375 4068 5 17201 22377
+ 1 9508
= 22372 22379
refl 19433
law 22381
subst 22380 905 51 3012 22382
subst 22373 19436 3286 22378 22383
spec 4066 5 4073
subst 22371 19433 3286 22384 22385
refl 22368
law 22387
subst 22370 19410 3286 22386 22388
+ 1 22365
= 22366 22390
refl 22364
law 22392
subst 22391 19410 3286 22386 22393
subst 22367 22368 22350 22389 22394
spec 3285 3286 3292
subst 22349 22364 22350 22395 22396
subst 22349 22350 22344 22363 22397
* 2744 6
* 2744 183
= 22400 3283
refl 22399
law 22402
subst 22401 6 3286 18271 22403
* 1 183
= 22315 22405
refl 3419
law 22407
subst 22406 384 2744 2760 22408
subst 22346 22399 22347 22404 22409
subst 22346 22347 22344 22398 22410
subst 22345 3419 22344 22411 22408
+ 22343 51
+ 51 7192
+ 22414 51
= 22415 1
+ 21982 51
+ 51 22417
+ 7192 51
+ 51 22419
= 22420 246
= 22419 1
+ 5 18251
+ 17 18253
= 22424 25
refl 22423
law 22426
subst 22425 18251 3286 18252 22427
+ 7192 1
= 22429 7122
spec 15798 5 15799
spec 22430 51 22431
subst 22422 22423 22353 22428 22432
subst 22422 22353 22343 22358 22433
refl 22418
law 22435
subst 22421 22417 22343 22434 22436
+ 22414 1
+ 51 22429
= 22438 22439
spec 4032 21982 4033
spec 22440 51 22441
subst 22416 22418 22344 22437 22442
s 22343
= 1 22415
+ 22343 0
s 22446
+ 22414 0
s 22448
= 22449 208
add0 22343
law 22451
refl 22447
law 22453
subst 22450 22446 22343 22452 22454
addS 22343 0
law 22456
subst 22416 22447 22444 22455 22457
refl 22413
law 22459
subst 22445 22413 22444 22458 22460
= 22272 208
= 1743 4190
= 1742 1
* 2744 5
* 2744 17
= 22466 1
+ 4068 4068
+ 9508 9508
= 22469 1
+ 5 4068
+ 17 9508
= 22472 25
refl 22471
law 22474
subst 22473 4068 5 17201 22475
= 22469 22379
refl 22468
law 22478
subst 22477 4068 5 17201 22479
subst 22470 22471 21982 22476 22480
spec 3285 5 3292
subst 22467 22468 21982 22481 22482
= 1742 7132
refl 873
law 22485
subst 22484 384 2744 2760 22486
subst 22464 22465 21982 22483 22487
subst 22463 873 21982 22488 22199
subst 22123 22417 22343 22434 22489
refl 22311
law 22491
subst 22462 874 22343 22490 22492
subst 22339 22444 22413 22461 22493
subst 22339 22413 22344 22443 22494
subst 22339 22344 3419 22412 22495
mp 22338 22342 22496
mp 22324 22337 22497
= 2483 1743
imp 22499 89
all 22500
imp 22501 89
= 22316 873
imp 22503 89
all 22504
imp 22505 89
= 22329 1742
imp 22507 89
all 22508
imp 22509 89
= 2529 5
imp 22511 89
all 22512
imp 22513 89
imp 22514 22333
imp 22510 22515
= 3947 17
imp 22517 89
all 22518
imp 22519 89
= 3947 5
imp 22521 89
all 22522
imp 22523 89
imp 123 22524
imp 22520 22525
all 22526
spec 140 3419 2446
spec 22527 396 22528
spec 22516 874 22529
= 22329 873
imp 22531 89
all 22532
imp 22533 89
imp 5675 22534
imp 1126 22535
= 2529 873
imp 22537 89
all 22538
imp 22539 89
imp 123 22540
imp 1126 22541
all 22542
= 2529 163
imp 22544 89
all 22545
imp 22546 89
imp 123 22547
imp 2311 22548
all 22549
all 22550
spec 172 384 2446
spec 22551 384 22552
spec 22543 6 22553
spec 22536 1 22554
spec 107 384 2446
mp 1126 22555 22556
mp 201 22557 22051
mp 22506 22530 22558
= 873 1
imp 22560 22514
spec 125 396 2446
spec 22561 874 22562
mp 875 22563 2446
mp 22502 22559 22564
mp 22320 22498 22565
mp 22277 22314 22566
spec 107 874 2446
mp 22283 22567 22568
mp 22277 22278 22569
mp 89 2446 22570
intro 22571
s 1742
+ 22573 1
= 22574 1742
imp 22575 89
all 22576
imp 22577 89
spec 196 873 2446
= 2529 1742
imp 22580 89
all 22581
imp 22582 89
s 2349
+ 22584 1
= 22585 2349
imp 22586 89
all 22587
imp 22588 89
= 2516 5
imp 22590 89
all 22591
imp 22592 89
= 22585 5
imp 22594 89
all 22595
imp 22596 89
imp 22593 22597
imp 22589 22598
s 3642
+ 22600 1
= 22601 17
imp 22602 89
all 22603
imp 22604 89
= 22601 5
imp 22606 89
all 22607
imp 22608 89
imp 123 22609
imp 22605 22610
all 22611
s 873
spec 140 22613 2446
spec 22612 873 22614
spec 22599 873 22615
= 2483 1742
imp 22617 89
all 22618
imp 22619 89
= 22574 873
imp 22621 89
all 22622
imp 22623 89
= 22585 1742
imp 22625 89
all 22626
imp 22627 89
imp 22514 22597
imp 22628 22629
spec 22612 396 22614
spec 22630 873 22631
= 22613 396
= 22573 1
imp 22634 22597
spec 125 22613 2446
spec 22635 396 22636
= 1 873
refl 396
law 22639
subst 22638 396 874 2446 22640
subst 22122 874 22343 22490 22199
s 21982
= 1 22419
+ 21982 0
s 22645
+ 7192 0
s 22647
= 22648 208
add0 21982
law 22650
refl 22646
law 22652
subst 22649 22645 21982 22651 22653
addS 21982 0
law 22655
subst 22422 22646 22643 22654 22656
refl 22417
law 22658
subst 22644 22417 22643 22657 22659
= 22573 208
refl 22613
law 22662
subst 22661 873 21982 22488 22663
subst 22634 22643 22417 22660 22664
subst 22634 22417 22343 22434 22665
subst 22634 22343 874 22642 22666
subst 22634 874 396 22641 22667
mp 22633 22637 22668
mp 22624 22632 22669
spec 22543 1 22553
spec 22542 5 22671
mp 1126 22672 22556
mp 219 22673 2446
mp 22620 22670 22674
mp 22578 22616 22675
spec 107 873 2446
mp 22583 22676 22677
mp 22578 22579 22678
mp 89 2446 22679
intro 22680
mp 22048 22572 22681
intro 22682
dne 22683
intro 22684
gen 22685
gen 22686
mp 878 22271 22687
intro 22688
imp 22112 410
spec 412 5 2446
spec 22690 1 22691
mp 408 22692 2446
= 396 17
imp 22694 89
all 22695
imp 22696 89
imp 22222 22697
imp 22697 22222
imp 22699 89
imp 22698 22700
spec 427 5 2446
mp 22699 2446 2446
intro 22703
intro 22704
mp 22701 22702 22705
intro 22706
dne 22707
imp 206 22697
imp 22697 206
imp 22710 89
imp 22709 22711
= 396 127
imp 22713 89
all 22714
imp 22715 89
imp 206 22716
imp 22716 206
imp 22718 89
imp 22717 22719
imp 22720 89
imp 22112 22721
imp 206 7692
imp 7692 206
imp 22724 89
imp 22723 22725
imp 22726 89
imp 848 22727
all 22728
spec 826 5 2446
spec 22729 384 22730
spec 22722 1 22731
mp 408 22732 2446
mp 22709 2446 2446
intro 22734
intro 22735
mp 22712 22733 22736
intro 22737
dne 22738
mp 206 22739 2446
mp 22697 22708 22740
mp 22222 2446 22741
intro 22742
mp 207 22693 22743
intro 22744
gen 22745
intro 22746
mp 867 2446 22747
imp 408 89
all 22749
spec 378 384 8414
= 0 51
spec 20811 51 20812
spec 256 0 2446
mp 2944 22753 22754
imp 22112 409
spec 22756 1 2446
mp 408 22757 2446
imp 22112 206
all 22759
imp 22222 22760
imp 22760 22222
imp 22762 89
imp 22761 22763
spec 862 5 2446
mp 22761 2446 2446
intro 22766
intro 22767
mp 22764 22765 22768
intro 22769
dne 22770
mp 22222 22771 2446
spec 22759 1 22772
mp 408 22773 2446
subst 386 1 0 22774 6901
subst 3118 1 51 22758 22775
mp 22752 22755 22776
mp 89 2446 22777
intro 22778
gen 22779
mp 22750 22751 22780
intro 22781
dne 22782
intro 22783
intro 22784
mp 868 22748 22785
intro 22786
gen 22787
mp 872 22689 22788
intro 22789
+ 17 873
+ 0 396
= 22791 22792
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
all 22797
imp 22798 89
imp 375 206
all 22800
imp 250 22801
imp 8771 22802
spec 854 1 2446
spec 853 0 22804
spec 22803 384 22805
imp 422 22799
spec 624 384 2446
spec 22807 1 22808
mp 422 22809 20385
mp 22799 22806 22810
mp 391 22811 3262
intro 22812
mp 858 2446 22813
mp 424 2446 2446
intro 22815
intro 22816
mp 426 20378 22817
intro 22818
dne 22819
imp 22799 422
spec 470 384 2446
spec 22821 1 22822
+ 127 873
= 22824 22792
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
+ 142 873
+ 17 396
= 22832 22833
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
all 22838
imp 22839 89
spec 22759 1 2446
mp 408 22841 2446
+ 127 396
= 22791 22843
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
= 22824 22833
imp 22851 89
all 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 22857 22850
all 22858
spec 494 384 2446
spec 22859 1 22860
spec 22858 5 22861
+ 142 396
= 22791 22863
imp 22864 89
all 22865
imp 22866 89
imp 22867 89
all 22868
imp 22869 89
imp 22112 22870
imp 848 8843
all 22872
spec 578 5 2446
spec 22873 384 22874
spec 22871 1 22875
mp 408 22876 2446
mp 22850 22862 22877
subst 22840 1 0 22842 22878
mp 22831 2446 22879
intro 22880
gen 22881
mp 22750 22751 22882
intro 22883
dne 22884
mp 22799 22823 22885
mp 422 22820 22886
intro 22887
mp 859 22814 22888
intro 22889
gen 22890
mp 863 22790 22891
intro 22892
imp 305 119
imp 2154 22894
imp 681 22895
all 22896
spec 671 5 2446
spec 22897 1 22898
spec 669 17 22899
= 8798 568
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
all 22905
imp 22906 89
+ 758 474
= 473 22908
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
+ 758 472
= 22916 475
imp 22917 89
all 22918
imp 22919 89
imp 22920 89
all 22921
imp 22922 89
imp 22923 482
imp 22915 22924
+ 127 759
= 22926 3021
imp 22927 89
all 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 3028
imp 9059 22934
all 22935
all 22936
spec 693 5 2446
spec 22937 1 22938
spec 691 127 22939
spec 22925 17 22940
imp 295 1966
= 341 501
imp 22943 89
all 22944
imp 22945 89
imp 22946 89
imp 280 22947
imp 22948 89
imp 301 22949
imp 22950 89
imp 22942 22951
imp 22952 89
= 483 22908
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
all 22958
imp 22959 89
imp 22953 22960
imp 296 1781
= 364 758
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
imp 363 22967
imp 22968 89
imp 328 22969
imp 22970 89
imp 22962 22971
imp 22972 89
+ 1386 340
= 456 22974
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
imp 22973 22981
all 22982
spec 578 127 2446
spec 22983 5 22984
spec 22961 1 22985
mp 848 22986 2446
mp 8843 22941 22987
mp 22907 22988 2446
mp 575 22900 22989
mp 845 2446 2446
intro 22991
intro 22992
mp 847 2446 22993
intro 22994
dne 22995
imp 3771 250
imp 15426 22997
spec 2889 183 2890
spec 22998 5 22999
spec 2897 17 2898
mp 8450 23001 8452
mp 15422 23000 23002
mp 2079 23003 2446
mp 328 22996 23004
mp 843 23005 21058
intro 23006
dne 23007
mp 363 22990 23008
mp 2079 23009 2446
intro 23010
gen 23011
intro 23012
intro 23013
gen 23014
gen 23015
gen 23016
mp 855 22893 23017
intro 23018
= 8789 457
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
all 23024
imp 23025 89
+ 0 474
= 483 23027
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 23034 445
spec 470 5 2446
spec 23035 17 23036
+ 17 592
= 23038 605
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 681 23045
all 23046
spec 494 5 2446
spec 23047 1 23048
spec 492 17 23049
+ 501 474
= 483 23051
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 352 23058
spec 8747 5 8748
spec 23059 1 23060
mp 375 23061 2446
mp 575 23050 23062
subst 8829 1 0 2446 23063
mp 23026 23037 23064
intro 23065
mp 819 2446 23066
= 341 0
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 280 23072
imp 23073 89
imp 301 23074
imp 23075 89
imp 1142 23076
imp 23077 89
imp 23078 89
all 23079
imp 811 89
all 23081
imp 23082 89
spec 379 0 2446
spec 23083 5 23084
imp 2149 206
+ 474 5
= 23087 0
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
imp 305 23092
imp 23093 89
imp 1248 23094
imp 23095 89
imp 23086 23096
imp 23097 89
imp 23098 206
spec 813 17 2446
spec 23099 1 23100
mp 23078 23101 2446
= 8815 23027
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
imp 23109 119
imp 119 23109
imp 23111 89
imp 23110 23112
imp 2149 1890
+ 474 127
= 23115 501
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
imp 9754 23120
imp 23121 89
imp 1248 23122
imp 23123 89
imp 23114 23124
imp 23125 89
+ 758 592
+ 0 595
= 23127 23128
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
all 23133
imp 23134 89
imp 23135 543
imp 543 23135
imp 23137 89
imp 23136 23138
imp 23139 89
imp 23098 23140
imp 23126 23141
imp 722 9816
= 733 758
imp 23144 89
all 23145
imp 23146 89
imp 23147 89
imp 732 23148
imp 23149 89
imp 728 23150
imp 23151 89
imp 23143 23152
imp 23153 89
imp 722 206
= 746 0
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
imp 536 23160
imp 23161 89
imp 728 23162
imp 23163 89
imp 23155 23164
imp 23165 89
+ 1386 759
= 23167 6993
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
imp 23174 119
imp 119 23174
imp 23176 89
imp 23175 23177
imp 23178 89
imp 23166 23179
imp 23154 23180
all 23181
imp 7958 1816
= 8506 1386
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
imp 1524 23188
imp 23189 89
imp 3641 23190
imp 23191 89
imp 23183 23192
imp 23193 89
imp 7958 358
+ 761 5
= 23196 127
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
imp 1598 23201
imp 23202 89
imp 3641 23203
imp 23204 89
imp 23195 23205
imp 23206 89
+ 1531 1604
= 23208 9060
imp 23209 89
all 23210
imp 23211 89
imp 23212 89
all 23213
imp 23214 89
imp 23215 119
imp 119 23215
imp 23217 89
imp 23216 23218
imp 23219 89
imp 23207 23220
imp 23194 23221
all 23222
all 23223
imp 8538 723
= 8544 142
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
imp 8543 23230
imp 23231 89
imp 3664 23232
imp 23233 89
imp 23225 23234
imp 23235 89
imp 8538 358
+ 1606 5
= 23238 127
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
imp 3329 23243
imp 23244 89
imp 3664 23245
imp 23246 89
imp 23237 23247
imp 23248 89
+ 501 1622
= 23250 2620
imp 23251 89
all 23252
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
imp 23257 119
imp 119 23257
imp 23259 89
imp 23258 23260
imp 23261 89
imp 23249 23262
imp 23236 23263
all 23264
all 23265
all 23266
spec 780 17 2446
spec 23267 127 23268
spec 23224 0 23269
spec 23182 5 23270
spec 23142 1 23271
mp 794 23272 2446
mp 23078 23273 2446
mp 23110 2446 2446
intro 23275
intro 23276
mp 23113 23274 23277
intro 23278
dne 23279
= 23038 23128
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 7840 23287
spec 624 17 2446
spec 23288 127 23289
mp 2217 23290 2446
mp 23109 23280 23291
subst 543 1 0 23102 23292
mp 296 2446 23293
intro 23294
gen 23295
mp 23080 23085 23296
intro 23297
dne 23298
intro 23299
mp 820 23067 23300
intro 23301
intro 23302
gen 23303
gen 23304
gen 23305
mp 827 23019 23306
intro 23307
= 0 0
imp 296 23309
+ 70 0
= 23311 0
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
imp 328 23316
imp 23317 89
imp 328 23318
imp 23319 89
imp 23310 23320
imp 23321 89
= 783 0
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
imp 666 23327
imp 23328 89
imp 301 23329
imp 23330 89
imp 297 23331
imp 23332 89
imp 23078 119
imp 23333 23334
= 2155 0
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
imp 2154 23340
imp 23341 89
imp 1248 23342
imp 23343 89
imp 20181 23344
imp 23345 89
imp 23098 119
imp 23346 23347
all 23348
all 23335
all 23350
spec 799 0 2446
spec 23351 5 23352
spec 23349 1 23353
spec 23335 0 23354
mp 811 23355 2446
intro 3127
mp 23310 2446 23357
mp 328 2446 2446
* 5 0
+ 23360 0
= 23361 0
spec 23313 0 2446
+ 13133 0
= 23364 1
= 23364 2765
mul0 5
law 23367
refl 23361
law 23369
subst 23366 23360 0 23368 23370
subst 23365 3181 0 3183 23371
mp 23362 23363 23372
intro 23373
mp 23315 23359 23374
intro 23375
intro 23376
mp 23319 23358 23377
intro 23378
mp 23322 23356 23379
intro 23380
gen 23381
gen 23382
mp 814 23308 23383
intro 23384
imp 9754 785
imp 23386 89
= 2155 501
imp 23388 89
all 23389
imp 23390 89
imp 23391 89
imp 2154 23392
imp 23393 89
imp 526 23389
imp 23395 89
imp 119 11715
+ 472 127
= 23398 501
imp 23399 89
imp 13820 23400
imp 23401 89
= 1616 758
imp 23403 89
all 23404
imp 23405 89
+ 7903 142
= 23407 758
imp 23408 89
imp 23406 23409
imp 23410 89
= 3845 758
imp 23412 89
imp 1598 23413
imp 23414 89
imp 37 11215
imp 23416 89
imp 23415 23417
imp 23411 23418
= 3339 1386
imp 23420 89
all 23421
imp 23422 89
* 758 127
+ 23424 501
= 23425 1386
imp 23426 89
imp 23423 23427
imp 23428 89
imp 542 11144
imp 23430 89
imp 20223 23431
imp 23429 23432
all 23433
= 3076 1531
imp 23435 89
imp 14225 23436
imp 23437 89
imp 6638 544
imp 23439 89
imp 20239 23440
imp 23438 23441
all 23442
all 23443
spec 20259 5 20275
spec 23444 127 23445
spec 23434 1 23446
spec 23419 17 23447
mp 23402 23448 2446
mp 23396 23449 2446
mp 23397 23450 20282
intro 23451
dne 23452
intro 23453
mp 526 2446 2446
mp 23388 23455 2446
intro 23456
mp 23396 23454 23457
mp 4459 2446 23458
intro 23459
gen 23460
mp 23390 2446 23461
intro 23462
dne 23463
intro 23464
mp 23391 2446 2446
intro 23466
intro 23467
mp 23393 2446 23468
intro 23469
dne 23470
mp 23391 23465 23471
intro 23472
mp 2154 2446 2446
intro 23474
intro 23475
mp 23393 2446 23476
intro 23477
dne 23478
mp 2154 23473 23479
intro 23480
imp 2149 1782
imp 1248 23394
imp 23483 89
imp 23482 23484
mp 23483 2446 2446
intro 23486
intro 23487
mp 23485 2446 23488
intro 23489
dne 23490
mp 1248 23491 9577
mp 23394 23481 23492
intro 23493
mp 9754 2446 2446
mp 784 23495 2446
intro 23496
mp 23387 23494 23497
mp 37 2446 23498
intro 23499
gen 23500
mp 786 2446 23501
intro 23502
dne 23503
intro 23504
mp 787 2446 2446
intro 23506
intro 23507
mp 789 2446 23508
intro 23509
dne 23510
mp 787 23505 23511
intro 23512
mp 666 2446 2446
intro 23514
intro 23515
mp 789 2446 23516
intro 23517
dne 23518
mp 666 23513 23519
intro 23520
mp 791 2446 2446
intro 23522
intro 23523
mp 793 2446 23524
intro 23525
dne 23526
mp 301 23527 8457
mp 790 23521 23528
mp 119 2446 23529
intro 23530
mp 339 2446 2446
intro 23532
intro 23533
mp 351 2446 23534
intro 23535
dne 23536
mp 295 23537 2446
subst 386 1 127 23538 6901
mp 782 2446 2446
intro 23540
intro 23541
mp 793 2446 23542
intro 23543
dne 23544
mp 295 23545 2446
subst 543 127 1 23539 23546
mp 119 2446 23547
intro 23548
mp 2204 23531 23549
intro 23550
dne 23551
intro 23552
intro 23553
gen 23554
gen 23555
gen 23556
gen 23557
mp 800 23385 23558
intro 23559
+ 142 1604
= 23561 1607
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 1598 543
imp 1990 23569
imp 23568 23570
imp 3329 119
imp 8543 23572
imp 3046 23573
all 23574
spec 671 142 2446
spec 23575 5 23576
spec 23571 1 23577
= 22926 8653
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
= 23561 9017
imp 23586 89
all 23587
imp 23588 89
imp 23589 89
all 23590
imp 23591 89
imp 9016 23568
imp 23592 23593
= 23250 3048
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
= 23250 3039
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 3046 23608
imp 23601 23609
all 23610
= 7092 1663
imp 23612 89
all 23613
imp 23614 89
imp 23615 89
all 23616
imp 23617 89
imp 12630 23618
imp 7100 23619
all 23620
all 23621
spec 693 142 2446
spec 23622 5 23623
spec 23611 127 23624
spec 23594 1 23625
imp 7958 1966
= 23196 501
imp 23628 89
all 23629
imp 23630 89
imp 23631 89
imp 1598 23632
imp 23633 89
imp 3641 23634
imp 23635 89
imp 23627 23636
imp 23637 89
imp 23638 9024
spec 22983 142 22984
spec 23639 5 23640
mp 744 23641 2446
mp 23585 23626 23642
imp 3036 9016
imp 6296 23644
+ 1386 1622
= 23646 3048
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
= 23646 3039
imp 23654 89
all 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
imp 3046 23660
imp 23653 23661
all 23662
spec 23622 127 23623
spec 23663 17 23664
spec 23645 1 23665
mp 769 23666 2446
= 8717 762
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 8872 3068
spec 3057 1 3058
spec 23675 17 23676
imp 7958 338
= 23196 142
imp 23679 89
all 23680
imp 23681 89
imp 23682 89
imp 1598 23683
imp 23684 89
imp 3641 23685
imp 23686 89
imp 23678 23687
imp 23688 89
imp 23689 3000
spec 8747 142 8748
spec 23690 1 23691
mp 757 23692 2446
mp 23674 23677 23693
mp 3028 23667 23694
mp 8858 23643 23695
mp 22933 23578 23696
mp 741 2446 2446
intro 23698
intro 23699
mp 743 2446 23700
intro 23701
dne 23702
= 0 142
imp 23704 89
= 2 501
imp 23706 89
all 23707
imp 23708 89
spec 3121 142 3122
spec 112 142 2446
mp 23709 23710 23711
subst 206 0 142 2446 3127
mp 722 2446 23713
intro 23714
mp 23705 23712 23715
mp 728 23703 23716
mp 732 2446 2446
intro 23718
intro 23719
mp 739 23717 23720
intro 23721
dne 23722
mp 732 23697 23723
mp 754 2446 2446
intro 23725
intro 23726
mp 756 2446 23727
intro 23728
dne 23729
mp 728 23730 23716
mp 752 23731 3220
intro 23732
dne 23733
mp 536 23724 23734
mp 119 2446 23735
intro 23736
mp 745 2446 2446
intro 23738
intro 23739
mp 756 2446 23740
intro 23741
dne 23742
mp 722 23743 2446
subst 386 1 17 23744 6901
+ 501 705
+ 142 48
= 23746 23747
imp 23748 89
all 23749
imp 23750 89
imp 23751 89
all 23752
imp 23753 89
imp 23754 4459
imp 4459 23754
imp 23756 89
imp 23755 23757
+ 758 705
= 23759 707
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
imp 23766 4932
imp 4932 23766
imp 23768 89
imp 23767 23769
imp 23770 89
spec 720 127 2446
spec 23771 17 23772
mp 23755 2446 2446
intro 23774
intro 23775
mp 23758 23773 23776
intro 23777
dne 23778
+ 758 69
= 23780 8984
imp 23781 89
all 23782
imp 23783 89
imp 23784 89
all 23785
imp 23786 89
subst 23787 142 0 2446 2446
mp 23754 23779 23788
subst 4932 17 1 23745 23789
mp 724 2446 2446
intro 23791
intro 23792
mp 743 2446 23793
intro 23794
dne 23795
mp 722 23796 2446
subst 543 127 1 23790 23797
mp 119 2446 23798
intro 23799
mp 7955 23737 23800
intro 23801
dne 23802
intro 23803
mp 770 2446 23804
= 22926 762
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
= 760 9052
imp 23813 89
all 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
= 6289 9060
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23568 9016
imp 23826 23827
spec 23663 5 23664
spec 23828 17 23829
= 2993 9060
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
imp 23568 23837
spec 3057 5 3058
spec 23838 127 23839
mp 23585 23840 23642
mp 23819 23830 23841
subst 3000 1 5 4503 23693
mp 23812 23842 23843
intro 23844
mp 771 23805 23845
intro 23846
intro 23847
intro 23848
gen 23849
gen 23850
gen 23851
gen 23852
gen 23853
mp 781 23560 23854
intro 23855
* 0 17
+ 142 23857
= 23858 1
= 706 1
= 706 128
refl 707
law 23862
subst 23861 48 0 21302 23863
subst 23860 6904 17 6906 23864
subst 23859 707 17 23865 2446
= 1 23858
= 23858 143
spec 49 5 2446
refl 706
law 23870
subst 23868 705 0 23869 23871
subst 23859 4100 127 4106 23872
subst 23867 706 127 23873 23871
subst 4932 706 17 23866 23874
mp 4459 2446 23875
intro 23876
gen 23877
mp 710 2446 23878
intro 23879
dne 23880
mp 37 2446 23881
intro 23882
gen 23883
mp 713 2446 23884
intro 23885
dne 23886
intro 23887
mp 715 2446 23888
+ 142 705
= 23890 707
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
+ 17 705
= 23898 707
imp 23899 89
all 23900
imp 23901 89
imp 23902 89
all 23903
imp 23904 89
spec 703 0 2446
spec 23905 5 23906
subst 23897 5 1 2446 23907
intro 23908
mp 716 23889 23909
intro 23910
gen 23911
gen 23912
mp 721 23856 23913
intro 23914
+ 5 13133
+ 5 70
= 23916 23917
imp 23918 89
all 23919
imp 23920 89
spec 700 0 2446
+ 1 23360
= 23923 23923
spec 23919 0 2446
refl 23923
law 23926
mp 23924 23925 23927
intro 23928
mp 23921 23922 23929
intro 23930
gen 23931
gen 23932
mp 704 23915 23933
intro 23934
= 23646 9069
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
all 23940
imp 23941 89
+ 1531 1660
= 23943 3420
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
* 1531 148
+ 1386 23951
= 23952 9069
imp 23953 89
all 23954
imp 23955 89
spec 23948 150 2446
* 1386 150
+ 758 23958
* 1386 25
+ 142 23960
= 23959 23961
spec 23954 25 2446
= 23952 1
+ 6314 1604
+ 1386 3883
* 1531 17
+ 23966 23967
= 23968 1
+ 501 9254
+ 23970 1604
+ 758 3085
+ 23972 23967
= 23973 1
+ 3029 9254
+ 758 23967
+ 23976 3085
= 23977 1
+ 9060 9254
+ 23250 3085
= 23980 1
+ 9233 142
+ 9116 23982
* 1531 150
+ 501 23984
= 1 23985
= 23985 1
+ 9116 9233
+ 142 23988
* 5 1531
* 127 1531
+ 23990 23991
+ 501 23992
= 23993 1
+ 142 9233
+ 9116 23995
+ 501 23991
+ 23990 23997
+ 23990 1
= 23998 23999
spec 6427 9233 6428
refl 23996
law 24002
subst 24000 23995 23982 24001 24003
+ 501 23999
+ 23990 4017
= 24005 24006
spec 13043 9116 13044
spec 24007 9233 24008
subst 23994 23996 23983 24004 24009
= 23985 4017
= 23984 1
* 1386 42
* 1531 653
= 24014 1
+ 1606 9254
+ 1622 3085
= 24017 1
+ 9116 9254
+ 23990 3085
= 24020 23999
* 1 1531
= 1624 24022
spec 66 1386 2446
spec 24023 17 24024
refl 24019
law 24026
subst 24021 9254 9233 24025 24027
+ 1 3085
= 24017 24029
spec 24023 1 24024
refl 24016
law 24032
subst 24030 1606 9116 24031 24033
subst 24018 24019 23988 24028 24034
* 1531 8
+ 1622 1624
= 24036 24037
* 1564 8
+ 1660 1662
= 24039 24040
all 24041
spec 74 1386 2446
spec 24042 1 24043
spec 24038 17 24044
subst 24015 24016 23988 24035 24045
= 23984 1624
refl 23960
law 24048
subst 24047 25 42 6802 24049
subst 24012 24013 23988 24046 24050
refl 23961
law 24052
subst 24011 23960 23988 24051 24053
subst 23987 23989 23983 24010 24054
subst 23986 23961 23983 24055 24053
+ 9116 142
+ 24057 9233
+ 23990 501
+ 24059 23991
= 24060 1
+ 24059 1
= 24062 24006
* 17 1564
+ 24064 5
+ 24065 1
+ 24064 8
= 24066 24067
all 24068
spec 23 9116 2446
spec 24069 142 24070
spec 24063 9233 24071
subst 24061 23996 23983 24004 24072
+ 24057 9254
+ 24059 3085
= 24075 24062
refl 24074
law 24077
subst 24076 9254 9233 24025 24078
= 23980 24029
= 23250 1
+ 142 9116
spec 6427 9116 6428
= 23250 4017
refl 9060
law 24085
subst 24084 1606 9116 24031 24086
subst 24081 24082 24057 24083 24087
refl 23979
law 24089
subst 24080 9060 24057 24088 24090
subst 23981 24074 24058 24079 24091
subst 23981 24058 23983 24073 24092
subst 23981 23983 23961 24056 24093
= 23977 24029
refl 23975
law 24096
subst 24095 3029 9060 2446 24097
subst 23978 23979 23961 24094 24098
+ 9233 501
+ 9124 24100
= 1 23977
+ 9124 501
+ 24103 9233
* 17 1531
+ 24105 758
+ 24106 23991
= 24107 1
+ 501 9233
+ 9124 24109
+ 758 23991
+ 24105 24111
+ 24105 1
= 24112 24113
spec 15988 9233 15989
refl 24110
law 24116
subst 24114 24109 24100 24115 24117
+ 24106 1
+ 24105 6735
= 24119 24120
* 127 1564
+ 24122 5
+ 24123 1
+ 24122 8
= 24124 24125
all 24126
spec 23 9124 2446
spec 24127 501 24128
spec 24121 9233 24129
subst 24108 24110 24101 24118 24130
+ 24103 9254
+ 24106 3085
= 24133 24119
refl 24132
law 24135
subst 24134 9254 9233 24025 24136
= 23976 1
+ 501 9124
spec 15988 9124 15989
= 23976 6735
spec 24023 5 24024
refl 3029
law 24143
subst 24141 1604 9124 24142 24144
subst 24138 24139 24103 24140 24145
subst 24095 3029 24103 24146 24097
subst 23978 24132 24104 24137 24147
subst 23978 24104 24101 24131 24148
subst 24102 23975 24101 24149 24097
+ 24100 9124
+ 23991 758
+ 24152 24105
= 24153 1
+ 9233 24103
+ 23991 24113
+ 23991 1
+ 24105 24157
= 24156 24158
* 142 1564
+ 24160 8
+ 24160 1
+ 5 24162
= 24161 24163
all 24164
spec 34 9233 2446
spec 24165 9124 24166
spec 24159 501 24167
+ 9233 24139
+ 758 24105
+ 23991 24170
= 24171 24157
refl 24169
law 24173
subst 24172 24139 24103 24140 24174
+ 24152 1
+ 23991 6735
= 24176 24177
+ 24160 5
+ 24179 1
= 24180 24161
all 24181
spec 23 9233 2446
spec 24182 501 24183
spec 24178 9124 24184
subst 24154 24169 24155 24175 24185
subst 24154 24155 24101 24168 24186
+ 24100 1604
+ 24152 23967
= 24189 24176
refl 24188
law 24191
subst 24190 1604 9124 24142 24192
+ 1 23967
= 23973 24194
= 23972 1
= 23972 6735
refl 23970
law 24198
subst 24197 9254 9233 24025 24199
subst 24196 24109 24100 24115 24200
refl 23971
law 24202
subst 24195 23970 24100 24201 24203
subst 23974 24188 24151 24193 24204
subst 23974 24151 24101 24187 24205
subst 23974 24101 23975 24150 24206
subst 23974 23975 23961 24099 24207
= 23968 24194
refl 23965
law 24210
subst 24209 6314 23970 2446 24211
subst 23969 23971 23961 24208 24212
+ 9165 758
+ 9124 24214
= 1 23968
+ 24214 9124
* 142 1531
+ 24218 1386
+ 24219 24105
= 24220 1
+ 9124 758
+ 9165 24222
+ 24218 24113
+ 24218 1
+ 24105 24225
= 24224 24226
* 501 1564
+ 24228 8
+ 24228 1
+ 5 24230
= 24229 24231
all 24232
spec 34 9165 2446
spec 24233 9124 24234
spec 24227 758 24235
+ 758 9124
+ 9165 24237
+ 1386 24105
+ 24218 24239
= 24240 24225
= 5544 5507
spec 15 758 2446
spec 24242 9124 24243
refl 24238
law 24245
subst 24241 24237 24222 24244 24246
+ 24219 1
+ 24218 5544
= 24248 24249
+ 24228 5
+ 24251 1
= 24252 24229
all 24253
spec 23 9165 2446
spec 24254 758 24255
spec 24250 9124 24256
subst 24221 24238 24223 24247 24257
subst 24221 24223 24215 24236 24258
+ 24214 1604
+ 24219 23967
= 24261 24248
refl 24260
law 24263
subst 24262 1604 9124 24142 24264
= 23966 1
+ 758 9165
spec 24242 9165 24243
= 23966 5544
spec 24023 127 24024
refl 6314
law 24271
subst 24269 6313 9165 24270 24272
subst 24266 24267 24214 24268 24273
subst 24209 6314 24214 24274 24211
subst 23969 24260 24217 24265 24275
subst 23969 24217 24215 24259 24276
subst 24216 23965 24215 24277 24211
+ 9124 9165
+ 758 24279
+ 24105 24218
+ 1386 24281
= 24282 1
+ 9124 24267
+ 1386 24218
+ 24105 24285
= 24286 24113
refl 24284
law 24288
subst 24287 24267 24214 24268 24289
+ 1386 24113
+ 24105 5544
= 24291 24292
+ 1531 8
+ 5 4982
= 24294 24295
all 24296
spec 34 758 2446
spec 24297 9124 24298
spec 24293 9165 24299
subst 24283 24284 24215 24290 24300
= 23952 5544
= 23951 1
* 1386 653
* 1531 591
= 24305 1
+ 1604 6313
+ 23967 3883
= 24308 1
+ 9124 6313
+ 24105 3883
= 24311 24113
refl 24310
law 24313
subst 24312 6313 9165 24270 24314
+ 1 3883
= 24308 24316
refl 24307
law 24318
subst 24317 1604 9124 24142 24319
subst 24309 24310 24279 24315 24320
* 1531 25
+ 23967 1624
= 24322 24323
spec 24042 5 24043
spec 24324 127 24325
subst 24306 24307 24279 24321 24326
= 23951 1624
spec 4094 5 4095
refl 23958
law 24330
subst 24328 150 653 24329 24331
subst 24303 24304 24279 24327 24332
refl 23959
law 24334
subst 24302 23958 24279 24333 24335
subst 23964 24280 24215 24301 24336
subst 23964 24215 23965 24278 24337
subst 23964 23965 23961 24213 24338
mp 23962 23963 24339
intro 24340
mp 23956 23957 24341
intro 24342
mp 23950 2446 24343
intro 24344
gen 24345
mp 9063 2446 24346
intro 24347
dne 24348
mp 23942 2446 24349
intro 24350
gen 24351
mp 9066 2446 24352
intro 24353
dne 24354
mp 23826 2446 24355
intro 24356
gen 24357
mp 608 2446 24358
intro 24359
dne 24360
mp 23819 2446 24361
intro 24362
gen 24363
mp 611 2446 24364
intro 24365
dne 24366
intro 24367
intro 24368
gen 24369
gen 24370
gen 24371
gen 24372
mp 694 23935 24373
intro 24374
+ 5 142
= 522 24376
imp 24377 89
all 24378
imp 24379 89
imp 24380 136
imp 688 24381
+ 5 501
= 184 24383
imp 24384 89
all 24385
imp 24386 89
imp 24387 123
imp 22933 24388
all 24389
spec 661 17 2446
spec 24390 5 24391
spec 24382 1 24392
mp 482 24393 2446
= 128 653
imp 24395 89
all 24396
imp 24397 89
imp 1477 5675
imp 9754 24399
spec 11851 17 11852
spec 24400 42 24401
mp 666 24402 2446
spec 24396 1 2446
mp 15236 24404 6802
intro 24405
mp 24398 24403 24406
mp 657 24394 24407
mp 123 15061 24408
= 7 594
imp 24410 89
all 24411
imp 24412 89
= 184 24376
imp 24414 89
all 24415
imp 24416 89
imp 24417 123
imp 681 24418
spec 24390 1 24391
spec 24419 5 24420
= 23038 8645
imp 24422 89
all 24423
imp 24424 89
imp 24425 89
all 24426
imp 24427 89
imp 688 24428
= 8717 9052
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
all 24434
imp 24435 89
imp 22933 24436
all 24437
spec 494 17 2446
spec 24438 5 24439
spec 24429 1 24440
mp 482 24441 2446
mp 491 24421 24442
= 128 594
imp 24444 89
all 24445
imp 24446 89
spec 8436 6814 8437
mp 280 24448 2446
= 18 6814
spec 24445 5 2446
mp 24450 24451 6820
intro 24452
mp 24447 24449 24453
mp 24413 24443 24454
mp 219 24409 24455
intro 24456
intro 24457
intro 24458
gen 24459
gen 24460
gen 24461
mp 672 24375 24462
intro 24463
+ 653 1
= 24465 17
imp 24466 89
all 24467
imp 24468 89
= 522 591
imp 24470 89
all 24471
imp 24472 89
+ 591 1
= 24474 5
imp 24475 89
all 24476
imp 24477 89
imp 24478 5675
imp 24473 24479
spec 11851 42 11852
spec 24480 5 24481
mp 657 24482 2446
imp 201 24478
imp 681 24484
+ 14178 1
= 24486 5
imp 24487 89
all 24488
imp 24489 89
imp 201 24490
imp 22933 24491
all 24492
spec 651 17 2446
spec 24493 1 24494
spec 24485 5 24495
mp 491 24496 24442
mp 215 21365 2446
mp 363 24497 24498
mp 24469 24483 24499
mp 11837 11838 24500
intro 24501
dne 24502
intro 24503
intro 24504
gen 24505
gen 24506
gen 24507
mp 662 24464 24508
intro 24509
= 128 258
imp 24511 89
all 24512
imp 24513 89
imp 5675 136
imp 24514 24515
spec 15370 6 15371
spec 24516 1 24517
mp 11876 24518 11882
mp 201 24519 2446
= 6379 17
imp 24521 89
all 24522
imp 24523 89
= 174 17
imp 24525 89
all 24526
imp 24527 89
= 6379 150
imp 24529 89
all 24530
imp 24531 89
+ 142 501
+ 24533 1
= 24534 148
imp 24535 89
all 24536
imp 24537 89
= 24534 5
imp 24539 89
all 24540
imp 24541 89
imp 6793 24542
imp 24538 24543
+ 501 758
+ 24545 1
= 24546 17
imp 24547 89
all 24548
imp 24549 89
= 24546 5
imp 24551 89
all 24552
imp 24553 89
imp 123 24554
imp 24550 24555
all 24556
spec 140 594 2446
spec 24557 25 24558
spec 24544 5 24559
= 24534 5123
imp 24561 89
all 24562
imp 24563 89
imp 5735 24564
imp 15418 24565
= 13854 1351
imp 24567 89
all 24568
imp 24569 89
imp 123 24570
imp 21009 24571
all 24572
+ 6866 1
= 24574 150
imp 24575 89
all 24576
imp 24577 89
imp 123 24578
imp 21020 24579
all 24580
all 24581
spec 159 17 2446
spec 24582 17 24583
spec 24573 127 24584
spec 24566 1 24585
mp 8326 24586 17453
imp 207 5735
imp 6691 24588
spec 589 127 2446
spec 24589 1 24590
+ 148 595
= 604 24592
imp 24593 89
all 24594
imp 24595 89
imp 24596 89
all 24597
imp 24598 89
imp 24599 7840
imp 7840 24599
imp 24601 89
imp 24600 24602
+ 6851 761
= 760 24604
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
all 24609
imp 24610 89
imp 24611 6691
imp 6691 24611
imp 24613 89
imp 24612 24614
imp 24615 89
+ 626 1606
= 8865 24617
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
all 24622
imp 24623 89
imp 24624 6701
imp 6701 24624
imp 24626 89
imp 24625 24627
imp 24628 89
all 24629
spec 641 127 2446
spec 24630 17 24631
spec 24616 1 24632
mp 24600 2446 2446
intro 24634
intro 24635
mp 24603 24633 24636
intro 24637
dne 24638
subst 8858 5 25 6813 2446
mp 24599 24639 24640
mp 7840 24591 24641
mp 207 24642 2446
mp 1477 24587 24643
mp 24532 24560 24644
= 150 1
imp 24646 6793
spec 125 25 2446
spec 24647 5 24648
mp 120 24649 2446
mp 24528 24645 24650
intro 24651
spec 10666 5 10667
mp 2079 24653 2446
= 4100 1
= 4100 128
subst 24656 0 1 6902 6908
subst 24655 25 5 2446 24657
subst 5853 6904 5 24658 6909
mp 37 24654 24659
intro 24660
mp 207 24652 24661
mp 24524 2446 24662
intro 24663
gen 24664
mp 122 24520 24665
intro 24666
dne 24667
intro 24668
intro 24669
gen 24670
gen 24671
gen 24672
mp 652 24510 24673
intro 24674
imp 23287 7840
spec 470 17 2446
spec 24676 1 24677
+ 626 472
+ 4100 474
= 24679 24680
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
+ 594 592
+ 6904 595
= 24688 24689
imp 24690 89
all 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
= 673 23128
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
all 24701
imp 24702 89
imp 24696 24703
+ 591 759
+ 594 761
= 24705 24706
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
all 24711
imp 24712 89
imp 24713 9059
all 24714
+ 591 1604
+ 594 1606
= 24716 24717
imp 24718 89
all 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
= 23561 3061
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 24724 24731
all 24732
all 24733
spec 616 17 2446
spec 24734 1 24735
spec 24715 0 24736
spec 24704 5 24737
+ 6328 592
= 24739 674
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
= 1 6904
refl 18256
law 24748
subst 24747 18256 5 18261 24749
refl 8
law 24751
spec 24429 8 24440
mp 634 24753 2446
subst 24428 8 8 24752 24754
subst 24746 5 18256 24750 24755
mp 24687 24738 24756
mp 23034 24678 24757
intro 24758
mp 635 2446 24759
= 24679 484
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
+ 6328 595
= 23038 24768
imp 24769 89
all 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
imp 24746 24775
spec 24438 8 24439
spec 24776 5 24777
+ 4102 595
= 23038 24779
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
imp 24703 24696
imp 9059 24713
all 24788
imp 24731 24724
all 24790
all 24791
spec 621 17 2446
spec 24792 1 24793
spec 24789 0 24794
spec 24787 5 24795
spec 23288 1 23289
mp 445 24797 2446
mp 23034 24796 24798
subst 24786 8 8 24752 24799
subst 24746 18256 5 18261 24800
mp 24767 24778 24801
intro 24802
mp 636 24760 24803
intro 24804
gen 24805
gen 24806
gen 24807
mp 642 24675 24808
intro 24809
= 473 23027
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
+ 17 13125
= 24818 457
imp 24819 89
all 24820
imp 24821 89
spec 24815 0 2446
= 23916 8764
spec 24820 1 2446
= 24818 1
= 163 1
+ 0 163
= 1 24828
= 24828 1
+ 0 7132
spec 3 7132 2446
= 24828 2
refl 8764
law 24834
subst 24833 70 7132 7270 24835
subst 24830 24831 7132 24832 24836
subst 24829 8764 7132 24837 24835
subst 24827 7132 8764 24838 7270
subst 7678 70 5 2446 7680
subst 543 70 8764 24839 24840
= 24818 25
refl 23916
law 24843
subst 24842 13133 0 13156 24844
subst 24826 18256 5 18261 24845
subst 24826 5 8764 24841 24846
mp 24824 24825 24847
intro 24848
mp 24822 24823 24849
intro 24850
mp 24817 2446 24851
intro 24852
gen 24853
mp 467 2446 24854
intro 24855
dne 24856
intro 24857
gen 24858
gen 24859
mp 625 24810 24860
intro 24861
+ 6409 759
+ 6369 761
= 24863 24864
imp 24865 89
all 24866
imp 24867 89
imp 24868 89
all 24869
imp 24870 89
+ 142 758
+ 24872 1604
+ 24533 1606
= 24873 24874
imp 24875 89
all 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
= 6440 24864
imp 24882 89
all 24883
imp 24884 89
spec 24879 5 2446
spec 24883 1 2446
= 6440 1
= 1 6390
= 6390 1
subst 24890 6368 6332 6389 6394
subst 24889 596 6332 24891 6393
subst 6335 6332 596 24892 6366
subst 6455 604 605 2446 6463
subst 6324 6306 596 24893 24894
= 1 6323
subst 24896 6305 6406 6465 6463
subst 24888 6408 6406 6439 6445
subst 24888 6406 6305 24897 24898
subst 24888 6305 596 24895 24899
mp 597 24887 24900
intro 24901
mp 24885 24886 24902
intro 24903
mp 24881 2446 24904
intro 24905
gen 24906
mp 608 2446 24907
intro 24908
dne 24909
mp 24871 2446 24910
intro 24911
gen 24912
mp 611 2446 24913
intro 24914
dne 24915
intro 24916
gen 24917
gen 24918
gen 24919
gen 24920
mp 622 24862 24921
intro 24922
subst 24890 6332 6306 6367 24891
subst 24888 596 6306 24924 2446
= 1 6440
subst 24926 593 6406 24898 6444
subst 6324 6406 593 24927 6465
subst 6324 593 6306 24925 24928
mp 6307 6322 24929
mp 606 6304 24930
intro 24931
mp 6302 6303 24932
intro 24933
mp 6296 2446 24934
intro 24935
gen 24936
mp 599 2446 24937
intro 24938
dne 24939
mp 769 2446 24940
intro 24941
gen 24942
mp 602 2446 24943
intro 24944
dne 24945
intro 24946
gen 24947
gen 24948
gen 24949
gen 24950
mp 617 24923 24951
intro 24952
= 1143 17
imp 24954 89
all 24955
imp 24956 89
= 128 163
imp 24958 89
all 24959
imp 24960 89
= 143 161
imp 24962 89
all 24963
imp 24964 89
= 162 5
imp 24966 89
all 24967
imp 24968 89
imp 24969 1477
imp 24965 24970
spec 14174 70 14175
spec 24971 5 24972
= 143 472
imp 24974 89
all 24975
imp 24976 89
imp 250 24977
spec 585 17 2446
spec 24978 1 24979
mp 250 24980 3131
mp 24961 24973 24981
imp 24827 24969
spec 125 70 2446
spec 24983 5 24984
mp 465 24985 2446
mp 24957 24982 24986
intro 24987
= 163 340
subst 24989 1 0 2446 7680
subst 24827 13133 0 13156 24990
subst 543 70 0 24991 24840
mp 296 2446 24992
intro 24993
mp 207 24988 24994
mp 132 2446 24995
intro 24996
gen 24997
mp 467 2446 24998
intro 24999
dne 25000
intro 25001
intro 25002
gen 25003
gen 25004
mp 590 24953 25005
intro 25006
+ 7592 1
= 25008 69
imp 25009 89
all 25010
imp 25011 89
= 25 7592
imp 25013 89
all 25014
imp 25015 89
= 128 16648
imp 25017 89
all 25018
imp 25019 89
+ 16648 1
= 25021 5
imp 25022 89
all 25023
imp 25024 89
imp 25025 136
imp 25020 25026
spec 15370 15884 15371
spec 25027 59 25028
= 5 15884
imp 543 136
spec 125 5 2446
spec 25031 15884 25032
= 1 7592
refl 15884
law 25035
subst 25034 15884 5 15906 25036
mp 25030 25033 25037
mp 25016 25029 25038
= 25021 163
imp 25040 89
all 25041
imp 25042 89
imp 250 25043
imp 8326 25044
= 162 472
imp 25046 89
all 25047
imp 25048 89
imp 123 25049
imp 15418 25050
all 25051
spec 20932 5 20933
spec 25052 51 25053
spec 25045 1 25054
mp 8322 25055 8344
mp 250 25056 2446
mp 25012 25039 25057
intro 25058
gen 25059
gen 25060
mp 586 25007 25061
intro 25062
imp 1154 89
all 25064
imp 3251 89
all 25066
imp 25067 89
imp 328 25068
imp 25069 89
imp 324 25070
imp 25071 89
imp 25072 89
all 25073
imp 25074 89
spec 336 17 2446
spec 25075 5 25076
= 473 23051
imp 25078 89
all 25079
imp 25080 89
imp 25081 89
all 25082
imp 25083 89
spec 25082 1 2446
+ 127 13133
= 23917 25086
spec 570 0 2446
= 456 1
+ 163 17
= 25090 1
+ 142 13125
= 1 25092
= 25092 1
= 25092 143
refl 25086
law 25096
subst 25095 13133 0 13156 25097
subst 25094 4100 127 4106 25098
subst 25093 25086 127 25099 25097
imp 20185 89
imp 2149 1966
= 23087 501
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
imp 305 25107
imp 25108 89
imp 1248 25109
imp 25110 89
imp 25102 25111
imp 25112 89
imp 25113 1144
imp 25101 25114
imp 722 296
= 20924 758
imp 25117 89
imp 1598 25118
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
imp 728 25123
imp 25124 89
imp 25116 25125
imp 25126 89
imp 722 1781
= 746 758
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
imp 536 25133
imp 25134 89
imp 728 25135
imp 25136 89
imp 25128 25137
imp 25138 89
imp 25139 538
imp 25127 25140
all 25141
imp 295 2651
= 341 1386
imp 25144 89
all 25145
imp 25146 89
imp 25147 89
imp 280 25148
imp 25149 89
imp 301 25150
imp 25151 89
imp 25143 25152
imp 25153 89
imp 25154 2729
imp 2589 25155
all 25156
all 25157
spec 566 127 2446
spec 25158 17 25159
spec 25142 1 25160
spec 25115 5 25161
mp 1154 25162 2446
mp 794 25163 2446
subst 25091 127 25086 25100 25164
+ 7132 5
= 1 25090
= 25090 42
refl 364
law 25169
subst 25168 70 7132 7270 25170
subst 25167 364 25166 25171 25170
+ 5 7132
spec 15236 7132 15237
= 456 25
refl 23917
law 25176
subst 25175 70 7132 7270 25177
subst 25089 25173 25166 25174 25178
subst 25089 25166 364 25172 25179
subst 25089 364 25086 25165 25180
mp 25087 25088 25181
intro 25182
mp 572 25085 25183
intro 25184
mp 25084 2446 25185
intro 25186
gen 25187
mp 25065 25077 25188
intro 25189
dne 25190
intro 25191
gen 25192
gen 25193
gen 25194
mp 579 25063 25195
intro 25196
imp 2149 295
= 20882 501
imp 25199 89
imp 536 25200
imp 25201 89
imp 25202 89
all 25203
imp 25204 89
imp 1248 25205
imp 25206 89
imp 25198 25207
imp 25208 89
imp 25113 311
imp 25209 25210
imp 1248 25211
imp 25139 541
imp 25127 25213
imp 728 25214
all 25215
imp 25154 2732
imp 2589 25217
imp 301 25218
all 25219
all 25220
spec 560 127 2446
spec 25221 17 25222
spec 25216 5 25223
spec 25212 1 25224
mp 301 25225 8457
mp 318 25226 2446
mp 352 25227 2446
mp 282 2446 2446
intro 25229
intro 25230
mp 284 25228 25231
intro 25232
dne 25233
mp 282 2446 25234
intro 25235
spec 3 1 2446
= 306 7132
subst 25238 17 0 2446 7571
subst 20946 705 0 23869 25239
subst 13169 69 0 25240 13171
subst 13162 2 1 25237 25241
subst 13162 1 127 23538 25242
mp 282 2446 25243
intro 25244
mp 2204 25236 25245
intro 25246
dne 25247
intro 25248
intro 25249
gen 25250
gen 25251
gen 25252
gen 25253
mp 567 25197 25254
intro 25255
mp 301 20173 2446
= 1321 142
imp 25258 89
imp 2154 25259
imp 25260 89
+ 8065 1
= 25262 758
imp 25263 89
imp 1598 25264
imp 25265 89
imp 5853 1873
imp 23415 23440
imp 20203 25268
spec 20228 1 20277
spec 25269 17 25270
mp 20198 25271 2446
mp 23396 25272 2446
mp 1872 2446 2446
intro 25274
intro 25275
mp 25267 25273 25276
intro 25277
dne 25278
subst 25266 5 17 25279 2446
intro 25280
mp 23396 25281 23457
mp 532 2446 25282
intro 25283
gen 25284
mp 23390 2446 25285
intro 25286
dne 25287
intro 25288
mp 23391 25289 23471
intro 25290
mp 2154 25291 23479
intro 25292
mp 1248 23491 2446
mp 23394 25293 25294
intro 25295
mp 308 25296 20313
intro 25297
mp 305 25298 20321
intro 25299
mp 311 25300 2446
mp 25261 2446 25301
intro 25302
gen 25303
mp 313 25257 25304
intro 25305
dne 25306
intro 25307
intro 25308
intro 25309
gen 25310
gen 25311
gen 25312
gen 25313
mp 561 25256 25314
intro 25315
= 501 208
imp 25317 89
all 25318
spec 251 142 2446
spec 22998 142 22999
mp 15422 25321 23002
intro 23455
intro 25323
mp 531 2446 25324
intro 25325
dne 25326
mp 526 25322 25327
mp 728 25320 25328
= 142 17
imp 542 89
imp 25330 25331
imp 25332 89
* 208 142
+ 25334 127
= 25335 758
imp 25336 89
imp 5312 25337
imp 25338 89
* 208 17
+ 25340 5
= 25341 758
imp 25342 89
imp 188 25343
imp 25344 89
imp 14068 4494
imp 6739 25346
spec 229 142 2446
spec 25347 17 25348
+ 17354 17
= 25350 1386
+ 58 142
= 25352 1386
imp 25353 1252
imp 25351 25354
imp 20753 25355
= 500 258
imp 25357 89
all 25358
imp 25359 89
+ 18505 127
= 25361 1531
+ 19012 501
= 25363 1531
imp 25364 219
imp 25362 25365
imp 25360 25366
all 25367
= 1616 499
imp 25369 89
all 25370
imp 25371 89
+ 18360 142
= 25373 1564
= 1429 1564
imp 25375 219
imp 25374 25376
imp 25372 25377
all 25378
all 25379
= 508 3466
= 511 3466
imp 25382 219
imp 25381 25383
imp 506 25384
all 25385
all 25386
all 25387
all 25388
spec 520 758 2446
spec 25389 1 25390
spec 15119 5 25391
spec 25380 127 25392
spec 25368 17 25393
spec 25356 142 25394
mp 188 25395 2446
mp 25342 25396 2446
mp 25336 25397 2446
mp 20923 25349 25398
= 1616 183
imp 25400 89
all 25401
imp 25402 89
+ 15255 142
= 25404 1386
+ 58 17
= 25406 1386
imp 25407 14068
imp 25405 25408
imp 25403 25409
= 3339 258
imp 25411 89
all 25412
imp 25413 89
+ 18505 501
= 25415 1531
+ 19012 127
= 25417 1531
imp 25418 219
imp 25416 25419
imp 25414 25420
all 25421
= 1672 499
imp 25423 89
all 25424
imp 25425 89
+ 18360 758
= 25427 1564
imp 25428 25376
imp 25426 25429
all 25430
all 25431
spec 15119 127 25391
spec 25432 5 25433
spec 25422 142 25434
spec 25410 17 25435
mp 5312 25436 2446
mp 25336 25437 2446
mp 25342 25438 2446
mp 15361 25399 25439
mp 25330 2446 25440
+ 25334 5
= 25335 25442
= 4093 42
imp 25444 25330
spec 15046 5 15047
spec 25445 25334 25446
= 25404 1
= 1386 1
= 25350 25406
subst 1781 142 17 25440 3983
refl 25341
law 25452
subst 25450 17 142 25451 25453
= 1 25350
subst 25455 25341 758 2446 25453
subst 25449 25341 25442 25454 25456
subst 25448 758 25442 25457 2446
mp 25443 25447 25458
mp 542 25441 25459
intro 25460
intro 25461
mp 25342 2446 2446
intro 25463
intro 25464
mp 25344 2446 25465
intro 25466
dne 25467
mp 25342 25462 25468
intro 25469
mp 188 2446 2446
intro 25471
intro 25472
mp 25344 2446 25473
intro 25474
dne 25475
mp 188 25470 25476
intro 25477
+ 7267 17
= 25479 1386
imp 25480 89
imp 5675 25481
imp 25482 89
subst 25483 501 208 2446 2446
mp 25345 25478 25484
intro 25485
mp 25336 2446 2446
intro 25487
intro 25488
mp 25338 2446 25489
intro 25490
dne 25491
mp 25336 25486 25492
intro 25493
mp 5312 2446 2446
intro 25495
intro 25496
mp 25338 2446 25497
intro 25498
dne 25499
mp 5312 25494 25500
intro 25501
+ 6331 142
= 25503 1386
imp 25504 89
imp 3777 25505
imp 25506 89
subst 25507 501 208 2446 2446
mp 25339 25502 25508
mp 25333 2446 25509
intro 25510
gen 25511
mp 25319 25329 25512
intro 25513
dne 25514
intro 25515
intro 25516
gen 25517
gen 25518
gen 25519
gen 25520
gen 25521
gen 25522
mp 554 25316 25523
intro 25524
s 15051
+ 25526 1
= 25527 15051
imp 25528 89
all 25529
imp 25530 89
spec 196 508 2446
+ 15062 1
= 25533 15051
imp 25534 89
all 25535
imp 25536 89
= 25527 15062
imp 25538 89
all 25539
imp 25540 89
* 1920 127
+ 25542 501
s 25543
+ 25544 1
+ 20663 142
= 25545 25546
imp 25547 89
all 25548
imp 25549 89
+ 25546 1
= 25551 5
imp 25552 89
all 25553
imp 25554 89
= 25545 5
imp 25556 89
all 25557
imp 25558 89
imp 25555 25559
imp 25550 25560
* 1655 142
+ 25562 758
s 25563
+ 25564 1
= 25565 17
imp 25566 89
all 25567
imp 25568 89
= 25565 5
imp 25570 89
all 25571
imp 25572 89
imp 123 25573
imp 25569 25574
all 25575
s 508
spec 140 25577 2446
spec 25576 511 25578
spec 25561 508 25579
+ 15050 502
+ 25581 1
= 25582 15062
imp 25583 89
all 25584
imp 25585 89
= 25527 25581
imp 25587 89
all 25588
imp 25589 89
+ 25542 1920
= 25545 25591
imp 25592 89
all 25593
imp 25594 89
+ 25591 1
= 25596 5
imp 25597 89
all 25598
imp 25599 89
imp 25600 25559
imp 25595 25601
+ 507 499
spec 25576 25603 25578
spec 25602 511 25604
+ 15050 499
+ 25606 1
= 25607 25581
imp 25608 89
all 25609
imp 25610 89
= 25527 25606
imp 25612 89
all 25613
imp 25614 89
+ 25542 502
= 25545 25616
imp 25617 89
all 25618
imp 25619 89
+ 25616 1
= 25621 5
imp 25622 89
all 25623
imp 25624 89
imp 25625 25559
imp 25620 25626
+ 507 258
spec 25576 25628 25578
spec 25627 25603 25629
= 25577 25628
= 25526 1
imp 25632 25559
spec 125 25577 2446
spec 25633 25628 25634
= 1 25606
addS 507 127
law 25637
refl 25628
law 25639
subst 25636 25628 25577 25638 25640
mp 25631 25635 25641
mp 25615 25630 25642
= 20655 15050
imp 25644 89
all 25645
imp 25646 89
+ 25542 1
= 25648 25542
imp 25649 89
all 25650
imp 25651 89
+ 25542 5
= 25621 25653
imp 25654 89
all 25655
imp 25656 89
imp 3777 25657
imp 25652 25658
+ 25562 1
= 25660 25562
imp 25661 89
all 25662
imp 25663 89
+ 25562 17
+ 25665 1
+ 25562 5
= 25666 25667
imp 25668 89
all 25669
imp 25670 89
imp 123 25671
imp 25664 25672
all 25673
* 3446 501
+ 25675 1
= 25676 127
imp 25677 89
all 25678
imp 25679 89
+ 25675 17
+ 25681 1
= 25682 150
imp 25683 89
all 25684
imp 25685 89
imp 123 25686
imp 25680 25687
all 25688
all 25689
spec 159 507 2446
spec 25690 507 25691
spec 25674 258 25692
spec 25659 499 25693
spec 107 507 2446
mp 25647 25694 25695
mp 506 25696 2446
mp 25611 25643 25697
mp 25590 25605 25698
+ 13884 1
= 25700 15062
imp 25701 89
all 25702
imp 25703 89
= 25582 13884
imp 25705 89
all 25706
imp 25707 89
= 25596 20663
imp 25709 89
all 25710
imp 25711 89
= 20664 5
imp 25713 89
all 25714
imp 25715 89
imp 25716 25600
imp 25712 25717
+ 25562 1655
+ 25719 1
= 25720 17
imp 25721 89
all 25722
imp 25723 89
= 25720 5
imp 25725 89
all 25726
imp 25727 89
imp 123 25728
imp 25724 25729
all 25730
spec 140 25603 2446
spec 25731 510 25732
spec 25718 511 25733
* 502 183
+ 25735 1
= 25736 13884
imp 25737 89
all 25738
imp 25739 89
= 25582 25735
imp 25741 89
all 25742
imp 25743 89
* 1920 258
= 25596 25745
imp 25746 89
all 25747
imp 25748 89
+ 25745 1
= 25750 5
imp 25751 89
all 25752
imp 25753 89
imp 25754 25600
imp 25749 25755
* 499 6
spec 25731 25757 25732
spec 25756 510 25758
= 25603 25757
= 25581 1
imp 25761 25600
spec 125 25603 2446
spec 25762 25757 25763
= 1 25735
mulS 499 5
law 25766
refl 25757
law 25768
subst 25765 25757 25603 25767 25769
mp 25760 25764 25770
mp 25744 25759 25771
= 1616 502
imp 25773 89
all 25774
imp 25775 89
= 25750 11968
imp 25777 89
all 25778
imp 25779 89
imp 5675 25780
imp 10600 25781
= 21758 11995
imp 25783 89
all 25784
imp 25785 89
imp 123 25786
imp 10604 25787
all 25788
* 3446 17
+ 25790 1
= 25791 163
imp 25792 89
all 25793
imp 25794 89
imp 123 25795
imp 4477 25796
all 25797
all 25798
spec 172 499 2446
spec 25799 499 25800
spec 25789 6 25801
spec 25782 1 25802
spec 107 499 2446
mp 25776 25803 25804
mp 201 25805 2446
mp 25740 25772 25806
mp 25708 25734 25807
= 511 511
spec 25702 17 2446
mp 25809 25810 15169
intro 25811
mp 25704 25808 25812
mp 25586 25699 25813
mp 25541 25580 25814
= 511 508
= 15062 1
imp 25817 25555
spec 125 511 2446
spec 25818 508 25819
= 1 15051
refl 508
law 25822
subst 25821 508 501 2446 25823
subst 25817 501 508 25824 2446
mp 25816 25820 25825
mp 25537 25815 25826
mp 25531 25532 25827
intro 25828
mp 201 25829 22051
intro 25830
dne 25831
intro 25832
intro 25833
intro 25834
gen 25835
gen 25836
gen 25837
gen 25838
gen 25839
gen 25840
mp 521 25525 25841
intro 25842
mp 219 21236 6495
spec 25031 1 25032
subst 386 1 5 2446 6901
mp 119 25845 25846
mp 123 2446 25847
intro 25848
mp 1032 25844 25849
intro 25850
gen 25851
gen 25852
mp 498 25843 25853
intro 25854
spec 8658 1 2446
= 475 473
spec 8647 5 2446
+ 142 7903
= 1 25859
refl 473
law 25861
subst 25860 473 475 2446 25862
mp 25857 25858 25863
intro 25864
mp 8649 25856 25865
intro 25866
mp 8660 2446 25867
intro 25868
gen 25869
mp 478 2446 25870
intro 25871
dne 25872
mp 8652 2446 25873
intro 25874
gen 25875
mp 481 2446 25876
intro 25877
dne 25878
intro 25879
gen 25880
gen 25881
gen 25882
mp 495 25855 25883
intro 25884
+ 127 161
= 474 25886
imp 25887 89
all 25888
imp 25889 89
= 474 161
imp 25891 89
all 25892
imp 25893 89
= 595 5123
imp 25895 89
all 25896
imp 25897 89
= 595 142
imp 25899 89
all 25900
imp 25901 89
imp 25898 25902
imp 6691 25903
= 761 18
imp 25905 89
all 25906
imp 25907 89
imp 25908 6696
imp 6701 25909
all 25910
spec 454 127 2446
spec 25911 17 25912
spec 25904 163 25913
= 163 163
spec 25892 5 2446
refl 163
law 25917
mp 25915 25916 25918
intro 25919
mp 25894 25914 25920
= 340 456
spec 25888 1 2446
= 472 1
= 1 25886
refl 456
law 25926
subst 25925 456 457 2446 25927
+ 0 472
= 1 25929
= 25929 1
+ 0 7267
spec 3 7267 2446
= 25929 2
refl 457
law 25935
subst 25934 340 7267 8195 25936
subst 25931 25932 7267 25933 25937
subst 25930 457 7267 25938 25936
subst 25924 7267 457 25939 8195
subst 25924 457 456 25928 25940
mp 25922 25923 25941
intro 25942
mp 25890 25921 25943
mp 2119 2446 25944
intro 25945
gen 25946
mp 460 2446 25947
intro 25948
dne 25949
mp 437 2446 25950
intro 25951
gen 25952
mp 463 2446 25953
intro 25954
dne 25955
intro 25956
gen 25957
gen 25958
mp 471 25885 25959
intro 25960
= 340 6814
imp 25962 89
all 25963
imp 25964 89
= 474 18
imp 25966 89
all 25967
imp 25968 89
imp 25969 7840
imp 8270 25970
= 595 18
imp 25972 89
all 25973
imp 25974 89
imp 25975 6691
imp 7846 25976
all 25977
spec 449 17 2446
spec 25978 1 25979
spec 25971 5 25980
mp 445 25981 2446
subst 7840 8 13 16079 2446
mp 25965 25982 25983
intro 25984
intro 25985
gen 25986
gen 25987
gen 25988
mp 455 25961 25989
intro 25990
= 474 626
imp 25992 89
all 25993
= 6966 142
imp 25995 89
all 25996
imp 25997 89
spec 102 142 2446
subst 6701 0 17 9593 25999
intro 26000
spec 432 17 2446
+ 0 142
= 6379 26003
imp 26004 89
all 26005
imp 26006 89
+ 0 5
= 6382 26008
imp 26009 89
all 26010
imp 26011 89
imp 26012 9535
= 4153 18
imp 26014 89
all 26015
imp 26016 89
imp 26017 14171
all 26018
spec 181 17 2446
spec 26019 0 26020
spec 26013 127 26021
= 6966 26003
imp 26023 89
all 26024
imp 26025 89
= 6379 6328
imp 26027 89
all 26028
imp 26029 89
= 24534 6934
imp 26031 89
all 26032
imp 26033 89
+ 6934 1
= 26035 5
imp 26036 89
all 26037
imp 26038 89
imp 26039 24542
imp 26034 26040
+ 0 127
spec 24557 626 24558
spec 26041 26042 26043
= 594 626
= 6369 1
imp 26046 24542
spec 125 594 2446
spec 26047 626 26048
= 1 6328
refl 626
law 26051
subst 26050 626 594 6397 26052
mp 26045 26049 26053
mp 26030 26044 26054
= 143 26003
imp 26056 89
all 26057
imp 26058 89
= 26035 501
imp 26060 89
all 26061
imp 26062 89
imp 5735 26039
imp 26063 26064
+ 758 501
+ 26066 1
= 26067 17
imp 26068 89
all 26069
imp 26070 89
= 26067 5
imp 26072 89
all 26073
imp 26074 89
imp 123 26075
imp 26071 26076
all 26077
spec 140 626 2446
spec 26078 127 26079
spec 26065 26042 26080
mp 25998 26081 2446
= 127 26042
spec 15406 26042 15407
= 1 26003
spec 3 127 2446
refl 26042
law 26087
subst 26085 26042 127 26086 26088
mp 26083 26084 26089
mp 26059 26082 26090
mp 26026 26055 26091
mp 26007 26022 26092
mp 9501 26002 26093
mp 295 26001 26094
intro 26095
= 3845 142
imp 26097 89
all 26098
imp 26099 89
= 6966 592
imp 26101 89
all 26102
imp 26103 89
= 26035 6297
imp 26105 89
all 26106
imp 26107 89
= 21021 5
imp 26109 89
all 26110
imp 26111 89
imp 26112 26039
imp 26108 26113
spec 26078 474 26079
spec 26114 127 26115
= 626 474
= 6328 1
imp 26118 26039
spec 125 626 2446
spec 26119 474 26120
= 1 592
refl 474
law 26123
subst 26122 474 626 2446 26124
mp 26117 26121 26125
mp 26104 26116 26126
= 20924 142
imp 26128 89
all 26129
imp 26130 89
= 3845 7903
imp 26132 89
all 26133
imp 26134 89
= 21021 23424
imp 26136 89
all 26137
imp 26138 89
+ 23424 1
= 26140 5
imp 26141 89
all 26142
imp 26143 89
imp 26144 26112
imp 26139 26145
+ 6313 1
= 26147 17
imp 26148 89
all 26149
imp 26150 89
= 26147 5
imp 26152 89
all 26153
imp 26154 89
imp 123 26155
imp 26151 26156
all 26157
spec 140 474 2446
spec 26158 472 26159
spec 26146 127 26160
= 6735 758
imp 26162 89
all 26163
imp 26164 89
= 21021 759
imp 26166 89
all 26167
imp 26168 89
imp 123 26169
imp 26165 26170
= 5544 1386
imp 26172 89
all 26173
imp 26174 89
+ 9254 1
= 26176 1604
imp 26177 89
all 26178
imp 26179 89
imp 123 26180
imp 26175 26181
all 26182
= 4982 127
imp 26184 89
all 26185
imp 26186 89
+ 23967 1
= 26188 163
imp 26189 89
all 26190
imp 26191 89
imp 123 26192
imp 26187 26193
all 26194
all 26195
spec 172 142 2446
spec 26196 142 26197
spec 26183 1 26198
spec 26171 5 26199
spec 107 142 2446
mp 21009 26200 26201
mp 219 26202 6495
mp 26135 26161 26203
= 472 127
= 7903 1
imp 26206 26144
spec 125 472 2446
spec 26207 127 26208
mp 26205 26209 2446
mp 26131 26204 26210
mp 26100 26127 26211
mp 25998 26096 26212
mp 8274 2446 26213
intro 26214
= 761 142
imp 26216 89
all 26217
imp 26218 89
spec 26217 1 2446
= 8645 6328
= 6395 4093
= 759 142
imp 26222 26223
+ 1 9254
= 26225 13
= 9254 5
imp 26226 26227
all 26228
spec 46 595 2446
spec 26229 127 26230
spec 26224 142 26231
= 760 1
+ 7903 595
+ 23424 759
= 26235 1
* 501 25
* 758 150
= 26238 1
= 26238 761
refl 26237
law 26241
subst 26240 25 5 2446 26242
subst 26239 592 6328 2446 26243
= 1 26238
* 758 128
+ 23424 761
= 26246 26247
* 1386 8
+ 1604 1606
= 26249 26250
all 26251
spec 74 501 2446
spec 26252 17 26253
spec 26248 1 26254
subst 26245 26237 26234 26255 26242
subst 26236 26237 6328 26244 26256
= 760 6395
= 1 23424
refl 7903
law 26260
subst 26259 7903 142 2446 26261
refl 8645
law 26263
subst 26258 142 7903 26262 26264
subst 26233 26234 6328 26257 26265
mp 26221 26232 26266
mp 8271 26220 26267
intro 26268
mp 26219 2446 26269
intro 26270
gen 26271
mp 122 2446 26272
intro 26273
dne 26274
mp 8274 2446 26275
intro 26276
mp 215 26215 26277
intro 26278
dne 26279
mp 8274 2446 26280
intro 26281
gen 26282
mp 25994 2446 26283
intro 26284
dne 26285
mp 8270 2446 26286
intro 26287
gen 26288
mp 436 2446 26289
intro 26290
dne 26291
intro 26292
intro 26293
gen 26294
gen 26295
gen 26296
mp 450 25991 26297
intro 26298
mp 431 6956 2446
mp 112 26300 3124
intro 26301
gen 26302
mp 433 26299 26303
intro 26304
spec 22695 1 2446
subst 358 5 414 2446 4502
= 22465 1
= 22468 1
+ 1 55
= 22471 8
refl 26310
law 26312
subst 26311 55 1 16386 26313
= 22468 19441
refl 3284
law 26316
subst 26315 55 1 16386 26317
subst 26309 26310 414 26314 26318
spec 3285 1 3292
subst 26308 3284 414 26319 26320
= 873 64
subst 26322 384 2744 2760 22640
subst 22560 3283 414 26321 26323
subst 22560 414 5 26307 26324
mp 419 26306 26325
intro 26326
mp 22697 2446 26327
intro 26328
gen 26329
mp 417 2446 26330
intro 26331
dne 26332
intro 26333
mp 423 2446 26334
spec 22220 1 2446
subst 22638 396 5 2446 22640
subst 543 396 414 26324 26337
mp 415 26336 26338
intro 26339
mp 22222 2446 26340
intro 26341
gen 26342
mp 421 2446 26343
intro 26344
dne 26345
intro 26346
mp 424 26335 26347
intro 26348
gen 26349
mp 428 26305 26350
intro 26351
mp 405 2446 2446
intro 26353
intro 26354
mp 407 2446 26355
intro 26356
dne 26357
spec 256 51 2446
mp 391 26358 26359
mp 395 2446 2446
intro 26361
intro 26362
mp 403 26360 26363
intro 26364
dne 26365
mp 395 3115 26366
mp 2918 3113 26367
mp 250 26368 3131
intro 26369
intro 26370
gen 26371
gen 26372
mp 413 26352 26373
intro 26374
+ 18253 1
= 26376 18251
imp 26377 89
all 26378
imp 26379 89
= 6382 18
imp 26381 89
all 26382
imp 26383 89
imp 26384 15367
all 26385
spec 181 5 2446
spec 26386 1 26387
spec 179 51 26388
= 184 18251
imp 26390 89
all 26391
imp 26392 89
= 26376 183
imp 26394 89
all 26395
imp 26396 89
+ 4092 1
= 26398 258
imp 26399 89
all 26400
imp 26401 89
= 26398 5
imp 26403 89
all 26404
imp 26405 89
imp 5675 26406
imp 26402 26407
+ 4097 1
= 26409 17
imp 26410 89
all 26411
imp 26412 89
= 26409 5
imp 26414 89
all 26415
imp 26416 89
imp 123 26417
imp 26413 26418
all 26419
spec 140 18251 2446
spec 26420 6 26421
spec 26408 4190 26422
= 18251 6
imp 18255 26406
spec 125 18251 2446
spec 26425 6 26426
refl 6
law 26428
subst 19991 6 3286 18271 26429
subst 18255 3286 6 26430 18252
mp 26424 26427 26431
mp 26397 26423 26432
= 7 18251
imp 26434 89
all 26435
imp 26436 89
spec 20755 4190 20756
mp 188 26438 2446
= 208 4190
spec 21451 4190 21452
subst 18284 4190 246 18283 18297
subst 18281 246 4190 26442 18299
mp 26440 26441 26443
mp 26437 26439 26444
mp 26393 26433 26445
mp 26380 26389 26446
intro 26447
gen 26448
gen 26449
mp 383 26375 26450
intro 26451
= 281 142
imp 26453 89
imp 280 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 250 26462
spec 293 5 2446
spec 26463 1 26464
mp 250 26465 3131
imp 352 89
all 26467
imp 26468 89
imp 25113 89
all 26470
imp 26471 89
spec 26470 1 2446
imp 311 25113
imp 541 25139
all 26475
imp 2732 25154
all 26477
all 26478
spec 356 127 2446
spec 26479 17 26480
spec 26476 5 26481
spec 26474 1 26482
mp 285 26483 2446
mp 352 26473 26484
intro 26485
mp 26472 2446 26486
intro 26487
gen 26488
mp 287 2446 26489
intro 26490
dne 26491
mp 26469 2446 26492
intro 26493
gen 26494
mp 290 26466 26495
intro 26496
dne 26497
mp 378 2446 26498
intro 26499
imp 206 11735
+ 59 17
= 26502 17
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
imp 201 26507
imp 26508 89
imp 250 26509
imp 26510 89
imp 26501 26511
imp 26512 89
spec 376 5 2446
mp 26501 2446 11742
spec 20811 1 20812
mp 250 26516 2446
mp 3118 26517 6902
intro 26518
dne 26519
intro 26520
mp 26510 26515 26521
intro 26522
mp 26513 26514 26523
intro 26524
mp 378 2446 26525
intro 26526
mp 207 26500 26527
intro 26528
dne 26529
gen 26530
gen 26531
mp 380 26452 26532
intro 26533
imp 201 250
imp 19984 26535
spec 2889 208 2890
spec 26536 17 26537
spec 2897 1 2898
mp 112 26539 3124
mp 256 26538 26540
mp 284 2446 8461
intro 26542
dne 26543
mp 280 26541 26544
mp 301 20813 26545
mp 8445 26546 9593
intro 26547
dne 26548
intro 26549
mp 339 2446 26550
mp 280 2446 26544
spec 343 5 2446
mp 284 2446 25231
intro 26554
dne 26555
mp 282 26553 26556
intro 26557
mp 345 26552 26558
intro 26559
intro 26560
mp 349 26551 26561
intro 26562
intro 26563
gen 26564
gen 26565
gen 26566
gen 26567
mp 357 26534 26568
intro 26569
imp 25065 89
imp 541 89
all 26572
imp 26573 89
imp 1248 26574
imp 26575 89
imp 23086 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
spec 26579 5 2446
imp 311 25209
imp 541 25127
all 26584
spec 2735 17 2736
spec 26585 5 26586
spec 26583 1 26587
mp 285 26588 2446
mp 318 26582 26589
intro 26590
mp 26581 2446 26591
intro 26592
gen 26593
mp 287 2446 26594
intro 26595
dne 26596
mp 26571 2446 26597
intro 26598
gen 26599
mp 290 26466 26600
intro 26601
dne 26602
mp 335 2446 26603
intro 26604
imp 206 23309
+ 23360 1
= 26607 17
imp 26608 89
imp 363 26609
imp 26610 89
imp 26611 89
all 26612
imp 26613 89
imp 250 26614
imp 26615 89
imp 26606 26616
imp 26617 89
spec 333 0 2446
mp 26606 2446 23357
mp 26615 26620 26521
intro 26621
mp 26618 26619 26622
intro 26623
mp 335 2446 26624
intro 26625
mp 207 26605 26626
intro 26627
dne 26628
gen 26629
gen 26630
mp 337 26570 26631
intro 26632
mp 297 2446 26550
spec 312 1 2446
mp 285 26635 2446
intro 26636
intro 26637
mp 315 26634 26638
intro 26639
intro 26640
gen 26641
gen 26642
gen 26643
gen 26644
mp 323 26633 26645
intro 26646
imp 1150 89
all 26648
imp 26649 89
imp 25068 89
all 26651
imp 26652 89
+ 19012 5
= 26654 142
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
imp 11762 26659
imp 26660 89
imp 26661 89
all 26662
spec 275 1 2446
spec 274 17 26664
+ 18360 1
= 26666 501
imp 26667 89
imp 1915 26668
imp 26669 89
imp 26670 89
all 26671
imp 26672 89
imp 26673 89
all 26674
imp 26675 89
+ 507 1
= 26677 758
imp 26678 89
imp 10635 26679
imp 26680 89
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
all 26685
imp 26686 89
spec 26685 1 2446
imp 1428 26656
imp 26689 89
spec 26671 5 2446
mp 26655 15213 2446
intro 26692
mp 26690 26691 26693
intro 26694
mp 26673 26688 26695
intro 26696
mp 26687 2446 26697
intro 26698
gen 26699
mp 26657 2446 26700
intro 26701
dne 26702
intro 26703
mp 26658 2446 2446
intro 26705
intro 26706
mp 26660 2446 26707
intro 26708
dne 26709
mp 26658 26704 26710
intro 26711
mp 11762 2446 2446
intro 26713
intro 26714
mp 26660 2446 26715
intro 26716
dne 26717
mp 11762 26712 26718
intro 26719
mp 26661 26720 2446
mp 26676 2446 26721
intro 26722
gen 26723
mp 26663 26665 26724
intro 26725
dne 26726
subst 26653 208 5 19028 26727
mp 26650 2446 26728
intro 26729
gen 26730
mp 211 19011 26731
intro 26732
dne 26733
intro 26734
gen 26735
gen 26736
mp 294 26647 26737
intro 26738
= 264 183
imp 26740 89
all 26741
imp 26742 89
imp 26743 89
imp 262 26744
imp 26745 89
imp 26746 89
all 26747
imp 26748 89
imp 274 26749
all 26750
= 26654 0
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
imp 11762 26756
imp 26757 89
imp 26758 89
all 26759
imp 26760 89
ind 274
+ 58 0
= 26763 0
imp 26764 89
all 26765
imp 26766 89
imp 26767 89
imp 256 26768
imp 26769 89
spec 26759 0 2446
* 208 0
+ 26772 0
= 26773 0
spec 26765 0 2446
* 6 0
+ 26776 0
= 26777 1
mul0 208
law 26779
add0 26772
law 26781
subst 26778 26772 0 26780 26782
mp 26774 26775 26783
intro 26784
mp 26767 19917 26785
intro 26786
mp 26770 26771 26787
intro 26788
mp 26761 26762 26789
+ 510 5
= 26791 258
imp 26792 89
all 26793
imp 26794 89
imp 26795 89
imp 1915 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
mp 268 2446 2446
intro 26802
intro 26803
mp 270 2446 26804
intro 26805
dne 26806
+ 15054 5
= 26808 499
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
imp 10635 26813
imp 26814 89
imp 26815 89
all 26816
imp 26817 89
= 6 258
imp 26819 89
= 21825 499
imp 26821 89
all 26822
imp 26823 89
+ 510 183
= 26825 258
imp 26826 89
all 26827
imp 26828 89
imp 26829 89
imp 26824 26830
imp 26831 89
spec 26816 6 2446
imp 18250 89
imp 26834 21920
imp 5675 26835
spec 225 6 2446
spec 26836 258 26837
mp 2355 26838 2446
mp 26820 26839 2446
mp 26824 2446 26840
+ 263 6
= 26842 183
spec 26827 1 2446
+ 507 183
= 26845 1
s 264
s 15040
= 26848 208
refl 26847
law 26850
subst 26849 264 17 2446 26851
addS 263 5
law 26853
subst 26846 26847 183 26852 26854
mp 26843 26844 26855
intro 26856
mp 26829 26841 26857
intro 26858
mp 26832 26833 26859
intro 26860
mp 26818 2446 26861
intro 26862
+ 510 0
= 26864 258
imp 26865 89
all 26866
imp 26867 89
imp 26868 89
imp 15426 26869
imp 26870 89
spec 26816 0 2446
spec 256 127 2446
mp 15426 2446 26873
* 258 208
+ 26875 0
= 26876 183
spec 26866 208 2446
+ 25757 0
= 26879 1
+ 263 258
= 25603 1
+ 64 1
+ 64 183
= 26883 26884
= 1 499
subst 19991 6 258 2446 26429
refl 258
law 26888
subst 26886 258 6 26887 26889
+ 58 6
refl 26891
law 26892
subst 26885 6 258 26890 26893
subst 26882 26842 183 26855 26894
mulS 258 1
law 26896
add0 26875
law 26898
subst 26880 26875 26881 26897 26899
subst 26880 26881 183 26895 26900
mp 26877 26878 26901
intro 26902
mp 26868 26874 26903
intro 26904
mp 26871 26872 26905
intro 26906
mp 26818 2446 26907
intro 26908
mp 26820 26863 26909
intro 26910
dne 26911
mp 26818 2446 26912
intro 26913
gen 26914
mp 267 26807 26915
intro 26916
dne 26917
intro 26918
mp 270 2446 15197
intro 26920
dne 26921
mp 262 26919 26922
mp 26801 2446 26923
intro 26924
gen 26925
mp 273 2446 26926
intro 26927
dne 26928
intro 26929
gen 26930
mp 26751 26790 26931
gen 26932
mp 276 26739 26933
intro 26934
gen 26540
mp 257 26935 26936
intro 26937
spec 213 1 2446
mp 207 26939 26519
intro 26940
gen 26941
mp 252 26938 26942
intro 26943
= 236 235
= 235 8047
imp 26946 1888
imp 1867 26947
= 8047 236
imp 26949 542
imp 15367 26950
all 26951
spec 241 5 2446
spec 26952 17 26953
spec 26948 1 26954
mp 1263 26955 20941
* 127 6
= 1 26957
refl 235
law 26959
subst 26958 235 236 2446 26960
mp 26945 26956 26961
subst 358 5 17 26962 4502
mp 37 2446 26963
intro 26964
= 8047 235
imp 26966 4459
imp 147 26967
* 142 208
= 26969 236
imp 26970 6638
imp 14171 26971
all 26972
spec 241 17 2446
spec 26973 5 26974
spec 26968 1 26975
mp 132 26976 2446
mp 237 26977 2446
mp 37 2446 26978
intro 26979
mp 20937 26965 26980
intro 26981
dne 26982
intro 26983
gen 26984
gen 26985
gen 26986
mp 245 26944 26987
intro 26988
= 19462 0
= 142 143
= 1 4102
refl 4100
law 26993
subst 26992 4100 127 4106 26994
subst 26991 0 1 6902 26995
subst 4932 128 17 2446 26996
intro 26997
= 26883 0
= 13163 0
imp 27000 206
spec 233 64 2446
spec 27001 1 27002
+ 7563 5
= 27004 1
= 1 19957
mulS 1 5
law 27007
refl 19462
law 27009
subst 27006 19462 26883 27008 27010
subst 27005 19462 0 2446 27011
mp 26999 27003 27012
mp 206 26998 27013
intro 27014
+ 26957 19462
+ 26957 0
= 27016 27017
+ 1 19957
= 27019 2765
= 19957 0
imp 27020 27021
+ 1 19962
= 27023 13
= 19962 5
imp 27024 27025
all 27026
spec 46 19462 2446
spec 27027 0 27028
spec 27022 26957 27029
* 142 183
+ 27031 19957
= 27032 1
* 128 6
* 5123 183
= 27035 1
* 17 6
* 127 183
= 27038 1
+ 27031 0
= 1 27040
add0 26957
law 27042
refl 27017
law 27044
subst 27041 27017 26957 27043 27045
= 1 27031
refl 26957
law 27048
subst 27047 26957 27037 2446 27049
subst 27039 26957 27017 27046 27050
= 27035 22405
refl 27034
law 27053
subst 27052 128 17 2446 27054
subst 27036 27037 27017 27051 27055
+ 7144 127
+ 64 27057
+ 1 27058
= 1 27035
* 4758 3286
* 24376 18236
= 27062 1
+ 1 64
+ 27064 27057
+ 18518 1
+ 5 13163
= 27066 27067
spec 22 64 15834
spec 27068 27057 27069
* 1 3286
* 127 3286
+ 27071 27072
* 5 18236
* 142 18236
+ 27074 27075
= 27076 1
+ 27064 27072
+ 18518 27075
= 27079 27066
= 27075 1
+ 127 7144
spec 4094 7144 4095
+ 16648 163
+ 7624 161
= 27085 1
+ 127 163
+ 142 161
= 27088 143
refl 27087
law 27090
subst 27089 163 7144 8095 27091
= 27085 18818
spec 53 127 2446
refl 27084
law 27095
subst 27093 16648 127 27094 27096
subst 27086 27087 27082 27092 27097
* 142 246
+ 7624 474
= 27099 27100
spec 18588 51 18589
spec 27101 5 27102
subst 27081 27084 27082 27098 27103
subst 27081 27082 27057 27083 27104
refl 27078
law 27106
subst 27080 27072 27057 27105 27107
+ 1 27075
= 27076 27109
= 27074 1
+ 52 64
+ 15884 7563
= 27113 13139
refl 27112
law 27115
subst 27114 52 1 15941 27116
spec 15948 5 15949
subst 27111 27112 27064 27117 27118
refl 27073
law 27120
subst 27110 27071 27064 27119 27121
subst 27077 27078 27065 27108 27122
* 24376 1
+ 59 474
= 27124 27125
spec 79 127 7298
spec 27126 3286 27127
subst 27063 27073 27065 27123 27128
subst 27063 27065 27059 27070 27129
* 4758 6
* 24376 183
= 27132 27124
refl 27131
law 27134
subst 27133 6 3286 18271 27135
spec 4094 1 4095
subst 27052 128 4758 27137 27054
subst 27036 27131 27061 27136 27138
subst 27036 27061 27059 27130 27139
subst 27060 27034 27059 27140 27054
+ 27057 27064
+ 2236 142
+ 27143 18518
= 27144 1
+ 64 127
+ 1 27146
+ 7144 27147
+ 7563 142
+ 5 27149
+ 2236 27150
= 27151 1
+ 7144 27146
+ 1 27153
+ 2236 27149
+ 5 27155
= 27156 8
+ 2236 13163
+ 7563 17717
= 27158 27159
spec 18710 64 18711
spec 27160 127 27161
refl 27154
law 27163
subst 27157 27153 27058 27162 27164
spec 18710 1 18711
spec 17719 27146 27166
subst 27152 27154 27059 27165 27167
+ 127 27064
+ 7144 27169
+ 142 18518
+ 2236 27171
= 27172 17717
= 27171 1
+ 127 64
+ 1 27175
+ 142 7563
+ 5 27177
= 27178 8
spec 4094 64 4095
refl 27176
law 27181
subst 27179 27175 27146 27180 27182
spec 6345 64 16270
subst 27174 27176 27147 27183 27184
refl 27170
law 27186
subst 27173 27169 27147 27185 27187
+ 27143 1
+ 2236 143
= 27189 27190
+ 7744 5
+ 27192 1
= 27193 18706
all 27194
spec 23 7144 2446
spec 27195 127 27196
spec 27191 27064 27197
subst 27145 27170 27148 27188 27198
subst 27145 27148 27059 27168 27199
+ 27057 19462
+ 27143 19957
= 27202 27189
= 19957 1
= 19957 59
subst 27205 6 3286 18271 27010
subst 27204 27071 27064 27119 27206
refl 27201
law 27208
subst 27203 19462 27064 27207 27209
= 27032 27019
= 27031 1
= 27031 474
subst 27213 6 3286 18271 27049
subst 27212 27072 27057 27105 27214
refl 27016
law 27216
subst 27211 26957 27057 27215 27217
subst 27033 27201 27142 27210 27218
subst 27033 27142 27059 27200 27219
subst 27033 27059 27034 27141 27220
subst 27033 27034 27017 27056 27221
mp 27018 27030 27222
mp 26990 27015 27223
mp 4459 2446 27224
intro 27225
gen 27226
mp 131 2446 27227
intro 27228
dne 27229
intro 27230
intro 27231
gen 27232
gen 27233
gen 27234
mp 242 26989 27235
intro 27236
+ 5 208
= 27238 0
= 208 0
imp 27239 27240
imp 232 27241
all 27242
= 2765 0
imp 27244 23309
ind 232
mp 27245 27246 23357
= 9 0
nz 8
law 27249
= 4911 1
+ 17 6
= 1 27252
addS 5 1
law 27254
refl 27238
law 27256
subst 27253 27238 9 27255 27257
subst 27251 27238 0 2446 27258
mp 27248 27250 27259
intro 27260
dne 27261
intro 27262
intro 27263
gen 27264
mp 27243 27247 27265
gen 27266
mp 234 27237 27267
intro 27268
spec 11851 1 11852
spec 6743 5 27270
spec 11430 1 11431
mp 123 27272 2446
mp 202 27273 2446
mp 201 27271 27274
mp 219 27275 2446
mp 11837 11838 27276
intro 27277
dne 27278
intro 27279
intro 27280
gen 27281
gen 27282
mp 230 27269 27283
intro 27284
mp 207 26939 2446
spec 1003 1 2446
= 3797 1
= 1 148
refl 150
law 27290
subst 27289 150 17 2446 27291
subst 338 17 150 27292 2992
= 3797 143
+ 51 4758
+ 127 208
+ 142 6
= 1 27297
= 27297 1
+ 127 246
+ 142 3286
= 27301 1
+ 51 128
+ 51 5123
= 27304 246
refl 27303
law 27306
subst 27305 128 4758 27137 27307
spec 4015 1 4022
subst 27302 27303 27295 27308 27309
= 27297 143
refl 27296
law 27312
subst 27311 208 246 18299 27313
subst 27299 27300 27295 27310 27314
subst 27298 27296 27295 27315 27313
+ 4000 1
+ 4002 5
= 27318 1
spec 4028 1 4034
subst 27319 27303 27295 27308 27320
= 3797 13
refl 522
law 27323
subst 27322 258 4000 4116 27324
subst 27288 27317 27295 27321 27325
subst 27288 27295 27296 27316 27326
subst 27294 208 5 19028 27327
subst 27288 150 17 27293 27328
mp 2076 27287 27329
intro 27330
mp 1005 2446 27331
intro 27332
gen 27333
mp 211 27286 27334
intro 27335
dne 27336
mp 2079 2446 27337
intro 27338
dne 6913
mp 2079 2446 27340
intro 27341
mp 207 27339 27342
intro 27343
dne 27344
mp 2079 2446 27345
intro 27346
gen 27347
mp 122 2446 27348
intro 27349
dne 27350
intro 27351
intro 27352
gen 27353
gen 27354
mp 226 27285 27355
intro 27356
= 8 183
imp 27358 89
all 27359
imp 27360 89
imp 913 27361
all 27362
imp 221 27363
all 27364
imp 112 89
imp 27366 431
all 27367
ind 221
mp 112 2446 3124
intro 27370
dne 27371
intro 27372
gen 27373
mp 27368 27369 27374
spec 189 17 6776
spec 20938 1 2446
imp 1477 5312
spec 190 17 2446
spec 27378 1 27379
mp 136 27380 2446
subst 3771 208 5 19028 27381
mp 2079 2446 27382
intro 27383
mp 1184 27377 27384
mp 1180 27376 27385
subst 19944 208 5 19028 27386
mp 8353 2446 27387
intro 27388
gen 27389
mp 211 27286 27390
intro 27391
dne 27392
mp 27361 2446 27393
intro 27394
spec 112 6 2446
subst 19877 0 1 6902 27396
mp 27361 2446 27397
intro 27398
mp 207 27395 27399
intro 27400
dne 27401
intro 27402
gen 27403
intro 27404
gen 27405
mp 27365 27375 27406
mp 222 27357 27407
intro 27408
imp 27240 89
= 6 208
imp 27411 89
all 27412
imp 27413 89
imp 27410 27414
imp 213 27415
all 27416
imp 23309 89
= 0 208
imp 27419 89
all 27420
imp 27421 89
imp 27418 27422
ind 213
mp 23309 2446 3127
intro 27425
dne 27426
intro 27427
mp 27423 27424 27428
= 208 208
spec 27412 1 2446
refl 208
law 27432
mp 27430 27431 27433
intro 27434
intro 27435
intro 27436
gen 27437
mp 27417 27429 27438
mp 214 27409 27439
intro 27440
mp 201 27271 2446
spec 125 1 2446
spec 124 5 27443
mp 386 27444 4503
mp 219 27442 27445
mp 11837 11838 27446
intro 27447
intro 27448
gen 27449
gen 27450
mp 205 27441 27451
intro 27452
nz 1
law 27454
= 27238 18256
+ 1 6
= 27457 2765
= 6 0
imp 27458 27459
+ 1 183
= 27461 13
= 183 5
imp 27462 27463
all 27464
spec 46 208 2446
spec 27465 0 27466
spec 27460 5 27467
= 27252 1
subst 18235 5 18256 24750 2446
+ 17 3286
= 27471 1
spec 5143 1 5149
subst 27472 4030 18232 18243 27473
= 27252 25
subst 27475 208 246 18299 27257
subst 27469 4940 18232 27474 27476
subst 27469 18232 7 18276 27477
subst 27469 7 18256 27470 27478
mp 27456 27468 27479
mp 27240 27455 27480
mp 89 2446 27481
intro 27482
gen 27483
mp 194 2446 27484
intro 27485
dne 27486
intro 27487
gen 27488
mp 197 27453 27489
intro 27490
spec 20751 1 2446
= 7407 208
+ 51 42
= 1 2070
= 2070 1
+ 42 51
+ 653 51
= 27498 1
+ 1 18236
spec 4941 17 4943
+ 1 18253
+ 5 4092
= 27503 8
refl 27502
law 27505
subst 27504 18253 18236 18653 27506
= 24465 5145
spec 22 17 15834
spec 27508 51 27509
subst 27499 27502 27500 27507 27510
subst 27499 27500 27494 27501 27511
s 42
= 1 27498
+ 42 0
s 27515
+ 653 0
s 27517
= 27518 208
add0 42
law 27520
refl 27516
law 27522
subst 27519 27515 42 27521 27523
addS 42 0
law 27525
subst 27499 27516 27513 27524 27526
refl 27497
law 27528
subst 27514 27497 27513 27527 27529
= 2070 208
refl 9457
law 27532
subst 27531 25 42 6802 27533
subst 27496 27513 27497 27530 27534
subst 27496 27497 27494 27512 27535
subst 27495 9457 27494 27536 27533
+ 4000 5
= 27538 1
+ 51 150
= 27540 246
refl 5142
law 27542
subst 27541 25 42 6802 27543
= 27317 27303
spec 4032 17 4033
spec 27545 1 27546
subst 27539 5142 27494 27544 27547
= 7407 13
refl 184
law 27550
subst 27549 183 18236 18666 27551
subst 9462 18244 27494 27548 27552
subst 9462 27494 9457 27537 27553
subst 27493 25 5 7319 27554
mp 185 27492 27555
intro 27556
mp 20753 2446 27557
intro 27558
gen 27559
mp 122 2446 27560
intro 27561
dne 27562
intro 27563
gen 27564
gen 27565
mp 191 27491 27566
intro 27567
spec 145 1 2446
+ 128 5
= 27570 18
= 6382 128
= 5123 127
imp 27572 27573
= 13854 8
= 6851 5
imp 27575 27576
all 27577
spec 40 128 2446
spec 27578 17 27579
spec 27574 5 27580
+ 5123 17
= 27582 1
+ 1 653
+ 148 5
= 1 27585
= 27585 1
+ 591 5
= 27588 1
+ 5 4758
spec 32 127 16133
+ 17 5123
= 27592 25
refl 5145
law 27594
subst 27593 128 4758 27137 27595
+ 17 143
= 24474 27597
spec 15798 127 15799
spec 27598 1 27599
subst 27589 5145 27590 27596 27600
subst 27589 27590 27584 27591 27601
= 27585 13
refl 174
law 27604
subst 27603 150 653 24329 27605
subst 27587 24465 27584 27602 27606
subst 27586 174 27584 27607 27605
+ 4758 5
+ 24376 17
= 27610 1
+ 1 150
+ 5 148
= 27613 8
refl 27612
law 27615
subst 27614 150 653 24329 27616
+ 24376 1
= 27618 6344
spec 22 127 15834
spec 27619 5 27620
subst 27611 27612 27584 27617 27621
= 27582 42
refl 27570
law 27624
subst 27623 128 4758 27137 27625
subst 27583 27609 27584 27622 27626
subst 27583 27584 174 27608 27627
subst 27583 174 18 2446 27628
mp 27571 27581 27629
mp 129 27569 27630
intro 27631
mp 147 2446 27632
intro 27633
gen 27634
mp 177 2446 27635
intro 27636
dne 27637
intro 27638
gen 27639
gen 27640
gen 27641
mp 182 27568 27642
intro 27643
= 20204 161
imp 27645 89
all 27646
imp 27647 89
= 21686 8051
imp 27649 89
all 27650
imp 27651 89
+ 7144 474
+ 8051 27653
= 27654 161
spec 27650 27653 2446
+ 2236 64
+ 21549 27657
= 27658 7267
= 1 6866
refl 1351
law 27661
subst 27660 1351 142 2446 27662
subst 1781 142 1351 27663 3983
* 6866 5
+ 2236 27665
+ 21549 27666
* 6866 1
= 27667 27668
= 1 5123
refl 128
law 27671
subst 27670 128 17 2446 27672
subst 338 17 128 27673 2992
= 27667 1
+ 7144 7744
+ 6331 27676
+ 64 27677
* 1351 128
* 6866 5123
= 1 27680
= 27680 1
* 24383 4758
+ 17 758
* 27684 24376
= 27685 1
+ 64 7144
+ 6331 7744
+ 27687 27688
+ 7563 2236
+ 6338 7754
+ 27690 27691
= 27692 1
+ 7144 27688
+ 64 27694
+ 2236 27691
+ 7563 27696
= 27697 13163
+ 2236 6339
+ 6338 17717
= 27699 27700
spec 18710 6331 18711
spec 27701 7744 27702
refl 27695
law 27704
subst 27698 27694 27677 27703 27705
+ 27690 1
= 27707 27159
spec 16595 7144 16596
spec 27708 27688 27709
subst 27693 27695 27678 27706 27710
* 5 4758
* 501 4758
+ 27712 27713
* 17 24376
* 758 24376
+ 27715 27716
= 27717 1
+ 27687 27713
+ 27690 27716
= 27720 27707
= 27716 1
+ 595 8051
+ 759 21549
= 27724 1
+ 6331 8051
+ 6338 21549
= 27727 6339
spec 6356 127 6357
refl 27726
law 27730
subst 27728 8051 7744 27729 27731
+ 1 21549
= 27724 27733
refl 27723
law 27735
subst 27734 595 6331 6358 27736
subst 27725 27726 27688 27732 27737
* 758 8
+ 759 761
= 27739 27740
spec 26252 1 26253
spec 27741 127 27742
subst 27722 27723 27688 27738 27743
refl 27719
law 27745
subst 27721 27713 27688 27744 27746
+ 1 27716
= 27717 27748
= 27715 1
+ 59 7144
+ 69 2236
= 27752 18540
refl 27751
law 27754
subst 27753 59 64 17768 27755
spec 15897 1 15898
spec 72 127 27757
subst 27750 27751 27687 27756 27758
refl 27714
law 27760
subst 27749 27712 27687 27759 27761
subst 27718 27719 27689 27747 27762
* 27684 1
+ 70 761
= 27764 27765
* 150 1
+ 340 59
= 27767 27768
all 27769
spec 80 5 2446
spec 27770 501 27771
spec 27766 4758 27772
subst 27686 27714 27689 27763 27773
subst 27686 27689 27678 27711 27774
* 24383 128
* 27684 5123
= 27777 27764
refl 27776
law 27779
subst 27778 128 4758 27137 27780
* 1 5123
= 27680 27782
spec 15988 5 15989
refl 27679
law 27785
subst 27783 1351 24383 27784 27786
subst 27682 27776 27683 27781 27787
subst 27682 27683 27678 27775 27788
subst 27681 27679 27678 27789 27786
+ 6331 7144
+ 64 27791
+ 7744 27792
+ 6338 2236
+ 7563 27794
+ 7754 27795
= 27796 1
+ 7744 27791
+ 64 27798
+ 7754 27794
+ 7563 27800
= 27801 13163
= 27800 1
+ 7744 7144
+ 6331 27804
+ 7754 2236
+ 6338 27806
= 27807 6339
+ 7754 1
+ 1 7754
= 27809 27810
spec 15 7744 2446
spec 27811 7144 27812
refl 27805
law 27814
subst 27808 27804 27676 27813 27815
+ 7754 6339
+ 6338 27809
= 27817 27818
+ 7861 8
+ 7861 1
+ 5 27821
= 27820 27822
all 27823
spec 34 7744 2446
spec 27824 6331 27825
spec 27819 7144 27826
subst 27803 27805 27677 27816 27827
refl 27799
law 27829
subst 27802 27798 27677 27828 27830
+ 7754 13163
+ 7563 27809
= 27832 27833
spec 27824 64 27825
spec 27834 27791 27835
subst 27797 27799 27678 27831 27836
* 1351 1
+ 7144 27838
+ 7744 27839
+ 7754 27666
= 27841 27809
= 27666 1
+ 64 6331
+ 7144 27844
+ 7563 6338
+ 2236 27846
= 27847 1
+ 7144 6331
+ 64 27849
+ 2236 6338
+ 7563 27851
= 27852 13163
spec 18541 6331 18542
refl 27850
law 27855
subst 27853 27849 27791 27854 27856
spec 27160 6331 27161
subst 27848 27850 27792 27857 27858
= 27666 17717
= 27665 1
* 24383 1
* 27684 5
= 27863 1
+ 59 595
+ 69 759
= 27866 1
+ 64 595
+ 7563 759
= 27869 13163
refl 27868
law 27871
subst 27870 595 6331 6358 27872
= 27866 6395
refl 27865
law 27875
subst 27874 59 64 17768 27876
subst 27867 27868 27844 27873 27877
spec 27766 1 27772
subst 27864 27865 27844 27878 27879
= 27665 64
refl 27838
law 27882
subst 27881 1351 24383 27784 27883
subst 27861 27862 27844 27880 27884
refl 27839
law 27886
subst 27860 27838 27844 27885 27887
subst 27843 27845 27792 27859 27888
refl 27840
law 27890
subst 27842 27839 27792 27889 27891
+ 1 27666
= 27667 27893
+ 8051 27839
refl 27895
law 27896
subst 27894 8051 7744 27729 27897
subst 27675 27840 27793 27892 27898
subst 27675 27793 27678 27837 27899
subst 27675 27678 27679 27790 27900
subst 27669 128 17 27674 27901
subst 27659 1351 142 27664 27902
mp 27655 27656 27903
intro 27904
mp 27652 2446 27905
intro 27906
gen 27907
mp 131 2446 27908
intro 27909
dne 27910
mp 27648 2446 27911
intro 27912
gen 27913
mp 146 2446 27914
intro 27915
dne 27916
intro 27917
intro 27918
gen 27919
gen 27920
gen 27921
gen 27922
mp 173 27644 27923
intro 27924
+ 6325 1
= 27926 148
imp 27927 89
all 27928
imp 27929 89
+ 7393 1
= 27931 6325
imp 27932 89
all 27933
imp 27934 89
+ 6325 8
= 27936 148
spec 27933 8 2446
+ 7393 18
= 27939 4758
= 27939 24574
= 27939 1
+ 5 6409
+ 1 27943
+ 1351 128
+ 6866 5123
= 1 27946
= 27946 1
+ 24383 4758
+ 27684 24376
= 27950 1
+ 1 6409
+ 5 27952
spec 32 6409 16133
+ 501 4758
+ 5 27955
+ 758 24376
+ 17 27957
= 27958 25
= 27957 1
+ 1 6325
+ 5 7393
= 27962 8
spec 15988 127 15989
refl 27961
law 27965
subst 27963 6325 6409 27964 27966
+ 1386 8
+ 5 5544
= 27968 27969
all 27970
spec 34 501 2446
spec 27971 1 27972
spec 13042 127 27973
subst 27960 27961 27952 27967 27974
refl 27956
law 27976
subst 27959 27955 27952 27975 27977
+ 27684 1
+ 17 6735
= 27979 27980
spec 15798 501 15799
spec 27981 4758 27982
subst 27951 27956 27953 27978 27983
subst 27951 27953 27944 27954 27984
+ 24383 128
+ 27684 5123
= 27987 27979
refl 27986
law 27989
subst 27988 128 4758 27137 27990
+ 1 5123
= 27946 27992
refl 27945
law 27994
subst 27993 1351 24383 27784 27995
subst 27948 27986 27949 27991 27996
subst 27948 27949 27944 27985 27997
subst 27947 27945 27944 27998 27995
+ 6409 13
+ 24872 6814
= 28001 1
+ 1 24383
+ 127 28003
+ 5 27684
+ 142 28005
= 28006 1
+ 127 24383
+ 1 28008
+ 142 27684
+ 5 28010
= 28011 8
+ 142 25
= 28013 27597
spec 4020 5 4021
spec 28014 501 28015
refl 28009
law 28017
subst 28012 28008 27943 28016 28018
spec 6345 24383 16270
subst 28007 28009 27944 28019 28020
+ 501 13
+ 127 28022
+ 758 6814
+ 142 28024
= 28025 143
= 28024 1
+ 1 1351
+ 5 6866
= 28029 8
refl 28028
law 28031
subst 28030 1351 24383 27784 28032
spec 13042 5 27973
subst 28027 28028 28003 28033 28034
refl 28023
law 28036
subst 28026 28022 28003 28035 28037
+ 24872 1
+ 142 6735
= 28039 28040
spec 4155 501 4156
spec 28041 13 28042
subst 28002 28023 28004 28038 28043
subst 28002 28004 27944 28021 28044
+ 6409 8
+ 24872 18
= 28047 28039
refl 28046
law 28049
subst 28048 8 13 16079 28050
+ 1 18
= 27939 28052
refl 27936
law 28054
subst 28053 6325 6409 27964 28055
subst 27942 28046 28000 28051 28056
subst 27942 28000 27944 28045 28057
subst 27942 27944 27945 27999 28058
subst 27941 128 17 27674 28059
subst 27940 1351 142 27664 28060
mp 27937 27938 28061
intro 28062
mp 27935 2446 28063
intro 28064
gen 28065
mp 131 2446 28066
intro 28067
dne 28068
mp 27930 2446 28069
intro 28070
gen 28071
mp 146 2446 28072
intro 28073
dne 28074
intro 28075
intro 28076
gen 28077
gen 28078
gen 28079
gen 28080
mp 160 27925 28081
intro 28082
= 6343 17
spec 20921 8 2446
+ 501 18
= 28086 1
= 28086 13
= 1 6851
subst 28089 5123 127 2446 13993
subst 1966 127 5123 28090 2776
+ 1 24376
+ 6851 5
= 1 28093
= 28093 1
+ 14178 5
= 28096 1
+ 5 4093
spec 32 142 16133
+ 17 1351
= 28100 25
spec 6427 1 6428
refl 6344
law 28103
subst 28101 143 4093 28102 28104
+ 17 4017
= 24486 28106
spec 15798 142 15799
spec 28107 1 28108
subst 28097 6344 28098 28105 28109
subst 28097 28098 28092 28099 28110
= 28093 13
spec 6427 5 6428
refl 6382
law 28114
subst 28112 5123 24376 28113 28115
subst 28095 27618 28092 28111 28116
subst 28094 6382 28092 28117 28115
+ 142 13
+ 501 6814
= 28120 1
+ 5 6851
= 28122 8
refl 27992
law 28124
subst 28123 5123 24376 28113 28125
spec 13043 1 13044
spec 4019 5 28127
subst 28121 27992 28092 28126 28128
= 28086 4017
refl 6343
law 28131
subst 28130 8 13 16079 28132
subst 28087 28119 28092 28129 28133
subst 28087 28092 6382 28118 28134
subst 28088 5123 127 28091 28135
subst 28087 128 17 27674 28136
mp 28084 28085 28137
intro 28138
mp 20923 2446 28139
intro 28140
gen 28141
mp 131 2446 28142
intro 28143
dne 28144
mp 15367 2446 28145
intro 28146
gen 28147
mp 131 2446 28148
intro 28149
dne 28150
intro 28151
intro 28152
gen 28153
gen 28154
gen 28155
mp 141 28083 28156
intro 28157
= 18256 1
spec 121 0 2446
= 6904 1
subst 28161 5 1 2446 18261
mp 28159 28160 28162
intro 28163
intro 28164
gen 28165
gen 28166
mp 126 28158 28167
intro 28168
= 4190 208
spec 115 51 2446
= 1 6
subst 28172 208 246 18299 27433
subst 18285 246 208 28173 18283
mp 28170 28171 28174
intro 28175
gen 28176
mp 118 28169 28177
intro 28178
spec 110 1 2446
mp 3 28180 25237
intro 28181
gen 28182
mp 113 28179 28183
intro 28184
= 2765 1
spec 105 0 2446
mp 28186 28187 18289
intro 28188
gen 28189
mp 108 28185 28190
intro 28191
* 1 0
= 28193 0
spec 100 0 2446
mul0 1
law 28196
mp 28194 28195 28197
intro 28198
gen 28199
mp 103 28192 28200
intro 28201
spec 95 1 2446
mp 56 28203 16386
intro 28204
gen 28205
mp 98 28202 28206
intro 28207
spec 90 51 2446
mp 53 28209 15941
intro 28210
gen 28211
mp 93 28208 28212
intro 28213
* 69 208
* 17 236
= 28215 28216
imp 84 28217
all 28218
* 59 0
* 5 28193
= 28220 28221
ind 84
* 69 0
= 28224 1
= 13133 70
= 1 23360
refl 28193
law 28228
subst 28227 28193 0 28197 28229
refl 23360
law 28231
subst 28226 0 28193 28230 28232
= 1 13133
subst 28234 23360 0 23368 28232
subst 3118 23360 28221 28233 28235
mul0 59
law 28237
subst 28225 0 28221 28236 28238
mp 28222 28223 28239
* 306 6
= 28241 1
+ 82 69
* 306 5
+ 28244 306
= 28245 1
+ 83 69
+ 18951 306
= 28248 1
+ 59 5
* 17 28250
+ 69 17
* 127 28252
= 28253 340
= 1 27037
mulS 5 1
law 28256
refl 236
law 28258
subst 28255 236 28250 28257 28259
refl 28251
law 28261
subst 28254 28250 236 28260 28262
= 1 28253
* 127 281
+ 18951 340
= 28265 28266
spec 7280 59 7281
spec 28267 5 28268
subst 28264 28251 28247 28269 28262
subst 28249 28251 28216 28263 28270
= 28245 18049
refl 28243
law 28273
subst 28272 82 83 2446 28274
subst 28246 28247 28216 28271 28275
mulS 69 1
law 28277
subst 28242 28243 28216 28276 28278
intro 28279
gen 28280
mp 28219 28240 28281
gen 28282
gen 28283
mp 87 28214 28284
intro 28285
* 626 5
= 28287 1
= 6678 1
+ 7132 64
+ 7144 7563
= 28291 1
+ 70 64
+ 163 7563
= 28294 1143
spec 66 1 2446
spec 65 5 28296
refl 28293
law 28298
subst 28295 64 59 28297 28299
= 28291 13139
spec 65 17 28296
refl 28290
law 28303
subst 28301 7132 70 28302 28304
subst 28292 28293 77 28300 28305
spec 7204 5 7206
subst 28289 28290 77 28306 28307
* 626 1
* 1 626
= 28309 28310
spec 66 18 2446
spec 28311 1 28312
subst 28288 7010 77 28308 28313
gen 28314
gen 28315
gen 28316
mp 81 28286 28317
intro 28318
* 17 27238
+ 69 235
= 28320 28321
imp 72 28322
all 28323
* 5 2765
+ 59 23360
= 28325 28326
ind 72
* 17 18256
= 28329 1
= 69 1
+ 59 0
+ 69 0
= 28333 281
refl 28332
law 28335
subst 28334 0 23360 28235 28336
= 1 28333
add0 59
law 28339
subst 28338 28332 59 28340 28336
subst 28331 28332 28326 28337 28341
= 28329 70
refl 28325
law 28344
subst 28343 2765 1 18289 28345
subst 28330 59 28326 28342 28346
mp 28327 28328 28347
* 127 27252
= 28349 1
* 17 9
* 127 4911
= 28352 1
+ 68 17
* 127 18
+ 28355 127
= 28356 1
+ 71 17
+ 306 163
+ 28359 127
= 28360 1
+ 70 17
+ 69 28362
+ 163 127
+ 306 28364
= 28365 307
mulS 17 1
law 28367
subst 26958 235 28362 28368 26960
refl 28363
law 28370
subst 28366 28362 235 28369 28371
+ 28359 1
+ 306 1143
= 28373 28374
+ 20194 1
+ 527 8
= 28376 28377
all 28378
spec 23 69 2446
spec 28379 70 28380
spec 28375 17 28381
subst 28361 28363 28321 28372 28382
= 28356 4758
refl 28354
law 28385
subst 28384 68 71 2446 28386
subst 28357 28358 28321 28383 28387
mulS 17 8
law 28389
subst 28353 28354 28321 28388 28390
= 28349 340
refl 28320
law 28393
subst 28392 27238 9 27255 28394
subst 28350 28351 28321 28391 28395
intro 28396
gen 28397
mp 28324 28348 28398
gen 28399
gen 28400
mp 75 28319 28401
intro 28402
= 236 19789
imp 65 28404
all 28405
= 28193 48
ind 65
= 23360 1
subst 21303 48 0 21302 21305
subst 28409 0 48 28410 28197
mp 28407 28408 28411
= 27037 1
= 28252 1
+ 64 5
* 6 17
= 1 28416
spec 62 1 2446
spec 61 5 28418
refl 19789
law 28420
subst 28417 19789 28415 28419 28421
= 28252 42
refl 28250
law 28424
subst 28423 59 64 2446 28425
subst 28414 28415 19789 28422 28426
subst 28413 28250 19789 28427 28257
intro 28428
gen 28429
mp 28406 28412 28430
gen 28431
mp 67 28403 28432
intro 28433
* 6 208
+ 236 208
= 28435 28436
imp 61 28437
all 28438
+ 28193 0
= 26772 28440
ind 61
= 26776 1
= 1 23361
add0 28193
law 28445
refl 28440
law 28447
subst 28444 28440 28193 28446 28448
subst 3118 28193 28440 28449 28230
subst 28443 0 28440 28450 26780
mp 28441 28442 28451
* 183 6
= 28453 1
+ 18505 183
= 28455 1
+ 60 6
+ 69 5
+ 28458 183
= 28459 1
+ 60 5
s 28461
+ 28458 17
s 28463
= 28464 1
+ 28250 1
s 28466
+ 28252 5
s 28468
= 28469 1
+ 28250 208
+ 28252 6
= 28472 27457
refl 28471
law 28474
subst 28473 28250 236 28260 28475
= 1 28472
addS 28250 1
law 28478
subst 28477 28471 28467 28479 28475
subst 28470 28471 28436 28476 28480
= 28464 208
+ 28458 1
+ 281 5
= 28483 28484
+ 1321 1
+ 307 5
= 28486 28487
all 28488
spec 29 59 2446
spec 28489 1 28490
spec 28485 5 28491
refl 28462
law 28493
subst 28482 28461 28466 28492 28494
subst 28465 28467 28436 28481 28495
addS 60 5
law 28497
subst 28460 28462 28436 28496 28498
= 28455 27461
subst 28500 58 60 2446 26893
subst 28456 28457 28436 28499 28501
mulS 6 1
law 28503
subst 28454 26891 28436 28502 28504
intro 28505
gen 28506
mp 28439 28452 28507
gen 28508
mp 63 28434 28509
intro 28510
* 51 208
= 28512 208
imp 56 28513
all 28514
* 51 0
= 28516 0
ind 56
mul0 51
law 28519
mp 28517 28518 28520
* 51 6
= 28522 1
+ 55 51
+ 4068 51
= 28525 1
+ 55 0
s 28527
+ 4068 0
s 28529
= 28530 1
subst 21456 55 1 2446 21458
= 28530 208
add0 55
law 28534
refl 28528
law 28536
subst 28533 28527 55 28535 28537
subst 28531 21447 208 28532 28538
addS 55 0
law 28540
subst 28526 28528 208 28539 28541
mulS 51 1
law 28543
subst 28523 28524 208 28542 28544
intro 28545
gen 28546
mp 28515 28521 28547
mp 57 28511 28548
intro 28549
= 15884 1
+ 28193 1
+ 23360 5
= 28553 1
= 28553 13
refl 28552
law 28556
subst 28555 28193 0 28197 28557
subst 28554 2 1 25237 28558
mulS 1 0
law 28560
subst 28551 28552 1 28559 28561
gen 28562
mp 54 28550 28563
intro 28564
* 0 208
= 28566 0
imp 49 28567
all 28568
= 899 0
ind 49
mp 28570 28571 3006
* 0 6
= 28573 1
+ 48 0
+ 705 0
= 28576 1
add0 48
law 28578
subst 28577 48 0 2446 28579
mulS 0 1
law 28581
subst 28574 28575 0 28580 28582
intro 28583
gen 28584
mp 28569 28572 28585
mp 50 28565 28586
intro 28587
= 128 25
imp 28589 4459
= 143 8
imp 28591 6638
all 28592
spec 40 17 2446
spec 28593 5 28594
spec 28590 1 28595
= 653 1
spec 14 5 18282
subst 28597 13 8 28598 2446
subst 24646 42 8 28599 6802
mp 36 28596 28600
intro 28601
gen 28602
gen 28603
gen 28604
mp 47 28588 28605
intro 28606
+ 17 208
= 28608 27238
imp 28609 37
imp 38 28610
all 28611
= 18256 2765
imp 28613 119
ind 38
subst 28161 2765 1 18289 2446
subst 543 18256 1 28616 24750
intro 28617
mp 28614 28615 28618
= 9457 9
inj 25 8
law 28621
+ 127 6
= 28623 1
subst 28624 27238 9 27255 2446
= 1 28623
addS 17 1
law 28627
refl 28608
law 28629
subst 28626 28608 9457 28628 28630
subst 27496 28608 9 28625 28631
mp 28620 28622 28632
mp 36 2446 28633
intro 28634
intro 28635
gen 28636
mp 28612 28619 28637
gen 28638
gen 28639
mp 41 28607 28640
intro 28641
+ 127 18
= 28643 1
+ 626 5
= 28645 1
+ 6814 1
= 643 16513
spec 15798 17 15799
spec 28648 1 28649
= 28645 13
refl 19
law 28652
subst 28651 18 6814 6820 28653
subst 28646 28647 31 28650 28654
= 1 28645
= 6957 16512
spec 6384 5 6385
spec 28657 1 28658
subst 28656 19 20 28659 28653
subst 28644 19 31 28655 28660
gen 28661
gen 28662
gen 28663
mp 35 28642 28664
intro 28665
+ 17 13
+ 150 17
= 1 28668
spec 6384 1 6385
spec 15797 5 28670
refl 26
law 28672
subst 28669 26 28667 28671 28673
= 28643 128
refl 20
law 28676
subst 28675 8 13 16079 28677
subst 28644 28667 26 28674 28678
subst 28646 20 26 28679 28659
gen 28680
gen 28681
gen 28682
mp 30 28666 28683
intro 28684
+ 18 208
+ 17 27238
= 28686 28687
imp 21 28688
all 28689
+ 8 0
+ 5 2765
= 28691 28692
ind 21
+ 18 0
= 28695 1
= 18 25
= 1 18256
refl 2765
law 28699
subst 28698 2765 1 18289 28700
subst 28697 1 2765 28701 24752
add0 8
law 28703
subst 28696 8 28692 28702 28704
mp 28693 28694 28705
+ 626 6
= 28707 1
s 19
s 28645
= 28710 1
s 20
s 28643
= 28713 1
+ 17 9
+ 127 4911
= 28716 128
refl 28715
law 28718
subst 28717 9 27238 27258 28719
= 1 28716
addS 17 8
law 28722
subst 28721 28715 28712 28723 28719
subst 28714 28715 28687 28720 28724
= 28710 208
refl 28709
law 28727
subst 28726 19 20 2446 28728
subst 28711 28712 28687 28725 28729
addS 18 1
law 28731
subst 28708 28709 28687 28730 28732
intro 28733
gen 28734
mp 28690 28706 28735
gen 28736
gen 28737
mp 24 28685 28738
intro 28739
= 27238 18227
imp 14 28741
all 28742
= 2765 2
ind 14
= 1 26008
refl 2
law 28747
subst 28746 2 1 25237 28748
subst 28159 1 2 28749 18289
mp 28744 28745 28750
s 13
= 1 18230
spec 11 1 2446
spec 10 5 28754
subst 28753 18227 28752 28755 18301
= 4911 208
refl 9
law 28758
subst 28757 8 13 2446 28759
subst 27251 28752 18227 28756 28760
subst 27469 9 18227 28761 27255
intro 28762
gen 28763
mp 28743 28751 28764
gen 28765
mp 16 28740 28766
intro 28767
+ 6 208
s 27238
= 28769 28770
imp 10 28771
all 28772
+ 208 0
= 28774 18286
ind 10
+ 6 0
= 28777 1
subst 27411 1 2765 28701 27433
add0 208
law 28780
subst 28778 208 18286 28779 28781
mp 28775 28776 28782
+ 183 6
= 28784 1
s 7
s 18233
= 28787 1
s 9
s 4911
= 28790 208
refl 28789
law 28792
subst 28791 9 27238 27258 28793
= 28787 208
refl 28786
law 28796
subst 28795 7 9 2446 28797
subst 28788 28789 28770 28794 28798
addS 6 1
law 28800
subst 28785 28786 28770 28799 28801
intro 28802
gen 28803
mp 28773 28783 28804
gen 28805
mp 12 28768 28806
intro 28807
+ 0 208
= 28809 208
imp 3 28810
all 28811
= 3181 0
ind 3
mp 28813 28814 3183
+ 0 6
= 28816 1
s 2
s 26008
= 28819 208
refl 28818
law 28821
subst 28820 2 1 2446 28822
addS 0 1
law 28824
subst 28817 28818 208 28823 28825
intro 28826
gen 28827
mp 28812 28815 28828
mp 4 28808 28829"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n3 * n3) + (n4 * n4)) + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, ((n3 + n5) = n1)) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((((n3 * n3) + (n4 * n4)) + (n0 * n5)) = (n2 + (n0 * n6)))))))))))))) :=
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
