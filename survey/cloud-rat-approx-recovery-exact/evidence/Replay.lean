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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
* 10 4
s 11
+ 12 2
v n3
= 13 14
imp 15 6
all 16
imp 17 6
= 4 0
v n2
= 14 20
imp 19 21
+ 20 2
v n1
+ 24 10
= 23 25
imp 26 6
all 27
imp 28 6
+ 24 2
+ 20 10
= 30 31
imp 32 6
all 33
imp 34 6
+ 4 2
= 36 14
imp 37 6
all 38
imp 39 6
s 20
+ 41 2
+ 24 14
= 42 43
imp 44 6
all 45
imp 46 6
s 24
+ 48 2
+ 20 14
= 49 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
imp 57 6
imp 40 58
imp 59 6
imp 35 60
imp 29 61
imp 22 62
imp 18 63
imp 9 64
all 65
all 66
all 67
all 68
all 69
= 49 20
imp 71 6
all 72
imp 73 6
v n6
+ 75 14
* 76 20
s 77
+ 78 2
+ 10 4
+ 80 1
* 81 20
+ 82 24
= 79 83
imp 84 6
all 85
imp 86 6
+ 76 2
= 88 81
imp 89 6
all 90
imp 91 6
imp 87 92
imp 74 93
all 94
all 95
all 96
all 97
all 98
all 99
= 3 24
imp 101 6
all 102
imp 103 6
* 20 24
+ 105 105
+ 106 2
= 107 0
imp 108 6
all 109
imp 110 6
= 24 0
imp 111 112
imp 104 113
all 114
all 115
s 14
+ 117 2
= 118 20
imp 119 6
all 120
imp 121 6
* 14 24
s 123
+ 124 2
= 125 105
imp 126 6
all 127
imp 128 6
imp 104 129
imp 122 130
all 131
all 132
all 133
= 3 14
imp 135 6
all 136
imp 137 6
* 11 4
s 139
+ 140 2
= 141 24
imp 142 6
all 143
imp 144 6
* 4 20
* 146 14
* 24 2
= 147 148
* 20 4
s 150
+ 151 2
= 152 14
imp 153 6
all 154
imp 155 6
imp 149 156
imp 145 157
imp 138 158
all 159
all 160
all 161
all 162
all 163
imp 164 6
imp 134 165
imp 166 6
imp 167 6
imp 116 168
imp 169 6
imp 170 6
imp 100 171
imp 172 6
imp 173 6
imp 70 174
imp 175 6"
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
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 108 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 104 89
= 169 5
imp 201 89
all 202
imp 203 89
imp 200 204
imp 108 205
all 206
all 207
imp 196 104
imp 108 209
all 210
all 211
+ 51 1
= 213 5
imp 214 89
all 215
imp 216 89
= 25 69
imp 218 89
all 219
imp 220 89
imp 217 221
all 222
all 223
s 127
+ 225 1
= 226 112
imp 227 89
all 228
imp 229 89
s 133
+ 231 1
= 232 135
imp 233 89
all 234
imp 235 89
imp 108 236
imp 230 237
all 238
all 239
all 240
all 241
= 213 127
imp 243 89
all 244
imp 245 89
v n5
* 247 127
s 248
+ 249 1
= 250 112
imp 251 89
all 252
imp 253 89
= 127 0
= 112 17
imp 255 256
+ 5 247
= 25 258
imp 259 89
all 260
imp 261 89
+ 17 247
= 8 263
imp 264 89
all 265
imp 266 89
+ 5 112
= 169 268
imp 269 89
all 270
imp 271 89
+ 17 112
= 7 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 272 278
imp 279 89
imp 280 89
imp 132 281
imp 282 89
imp 267 283
imp 262 284
imp 257 285
imp 254 286
imp 246 287
all 288
all 289
all 290
all 291
all 292
imp 173 108
all 294
all 295
= 7 17
imp 297 89
all 298
imp 299 89
imp 192 300
all 301
all 302
s 148
+ 304 1
= 305 69
imp 306 89
all 307
imp 308 89
s 112
+ 310 1
= 311 17
imp 312 89
all 313
imp 314 89
imp 309 315
all 316
all 317
all 318
v n6
+ 320 112
* 321 17
s 322
+ 323 1
+ 247 127
+ 325 51
* 326 17
+ 327 5
= 324 328
imp 329 89
all 330
imp 331 89
+ 321 1
= 333 326
imp 334 89
all 335
imp 336 89
imp 332 337
imp 300 338
all 339
all 340
all 341
all 342
all 343
all 344
+ 69 69
+ 346 1
= 347 0
imp 348 89
all 349
imp 350 89
= 5 0
imp 351 352
imp 217 353
all 354
all 355
= 213 17
imp 357 89
all 358
imp 359 89
s 146
+ 361 1
= 362 148
imp 363 89
all 364
imp 365 89
imp 108 366
imp 360 367
imp 230 368
all 369
all 370
all 371
all 372
imp 217 309
imp 315 374
all 375
all 376
all 377
= 213 112
imp 379 89
all 380
imp 381 89
* 248 127
s 383
+ 384 1
= 385 5
imp 386 89
all 387
imp 388 89
* 146 112
= 390 59
* 17 127
s 392
+ 393 1
= 394 112
imp 395 89
all 396
imp 397 89
imp 391 398
imp 389 399
imp 382 400
all 401
all 402
all 403
all 404
all 405
imp 406 89
imp 378 407
imp 408 89
imp 409 89
imp 356 410
imp 411 89
imp 412 89
imp 345 413
imp 414 89
hyp
= 213 247
imp 417 89
all 418
imp 419 89
* 320 247
s 421
+ 422 1
= 423 127
imp 424 89
all 425
imp 426 89
= 247 0
= 127 112
imp 428 429
+ 5 320
= 113 431
imp 432 89
all 433
imp 434 89
+ 112 320
= 8 436
imp 437 89
all 438
imp 439 89
+ 247 1
= 441 127
imp 442 89
all 443
imp 444 89
+ 5 127
= 311 446
imp 447 89
all 448
imp 449 89
+ 112 127
= 7 451
imp 452 89
all 453
imp 454 89
imp 455 89
imp 450 456
imp 457 89
imp 458 89
imp 445 459
imp 460 89
imp 440 461
imp 435 462
imp 430 463
imp 427 464
imp 420 465
= 213 320
imp 467 89
all 468
imp 469 89
v n7
* 471 320
s 472
+ 473 1
= 474 247
imp 475 89
all 476
imp 477 89
= 320 0
= 247 127
imp 479 480
+ 5 471
= 25 482
imp 483 89
all 484
imp 485 89
+ 17 471
= 8 487
imp 488 89
all 489
imp 490 89
+ 320 1
= 492 247
imp 493 89
all 494
imp 495 89
= 169 258
imp 497 89
all 498
imp 499 89
= 7 263
imp 501 89
all 502
imp 503 89
imp 504 89
imp 500 505
imp 506 89
imp 507 89
imp 496 508
imp 509 89
imp 491 510
imp 486 511
imp 481 512
imp 478 513
imp 470 514
all 515
= 213 471
imp 517 89
all 518
imp 519 89
v n8
* 521 471
s 522
+ 523 1
= 524 112
imp 525 89
all 526
imp 527 89
= 471 0
= 320 17
imp 529 530
+ 5 521
= 25 532
imp 533 89
all 534
imp 535 89
+ 17 521
= 8 537
imp 538 89
all 539
imp 540 89
+ 471 1
= 542 112
imp 543 89
all 544
imp 545 89
imp 546 281
imp 547 89
imp 541 548
imp 536 549
imp 531 550
imp 528 551
imp 520 552
all 553
all 554
v n9
* 556 127
s 557
+ 558 1
= 559 112
imp 560 89
all 561
imp 562 89
= 521 0
imp 564 256
+ 5 556
= 25 566
imp 567 89
all 568
imp 569 89
+ 17 556
= 8 571
imp 572 89
all 573
imp 574 89
imp 575 283
imp 570 576
imp 565 577
imp 563 578
imp 246 579
all 580
all 581
all 582
spec 292 127 416
spec 583 112 584
spec 555 17 585
spec 516 5 586
spec 466 1 587
mp 246 588 416
mp 254 589 416
mp 257 590 416
mp 262 591 416
mp 267 592 416
intro 593
intro 594
intro 595
intro 596
intro 597
gen 598
gen 599
gen 600
gen 601
gen 602
mp 293 416 603
= 7 112
imp 605 89
all 606
imp 607 89
+ 471 127
* 609 112
s 610
+ 611 1
+ 320 247
+ 613 51
* 614 112
+ 615 5
= 612 616
imp 617 89
all 618
imp 619 89
+ 609 1
= 621 614
imp 622 89
all 623
imp 624 89
imp 620 625
imp 608 626
+ 521 247
* 628 17
s 629
+ 630 1
+ 471 320
+ 632 51
* 633 17
+ 634 5
= 631 635
imp 636 89
all 637
imp 638 89
+ 628 1
= 640 633
imp 641 89
all 642
imp 643 89
imp 639 644
imp 300 645
all 646
+ 556 112
* 648 17
s 649
+ 650 1
+ 521 471
+ 652 51
* 653 17
+ 654 5
= 651 655
imp 656 89
all 657
imp 658 89
+ 648 1
= 660 653
imp 661 89
all 662
imp 663 89
imp 659 664
imp 300 665
all 666
all 667
v n10
+ 669 112
* 670 17
s 671
+ 672 1
+ 556 127
+ 674 51
* 675 17
+ 676 5
= 673 677
imp 678 89
all 679
imp 680 89
+ 670 1
= 682 675
imp 683 89
all 684
imp 685 89
imp 681 686
imp 300 687
all 688
all 689
all 690
v n11
+ 692 112
* 693 17
s 694
+ 695 1
= 696 328
imp 697 89
all 698
imp 699 89
+ 693 1
= 701 326
imp 702 89
all 703
imp 704 89
imp 700 705
imp 300 706
all 707
all 708
all 709
all 710
spec 344 247 416
spec 711 127 712
spec 691 112 713
spec 668 17 714
spec 647 5 715
spec 627 1 716
mp 300 717 416
mp 332 718 416
intro 719
intro 720
gen 721
gen 722
gen 723
gen 724
gen 725
gen 726
mp 345 416 727
+ 148 148
+ 729 1
= 730 0
imp 731 89
all 732
imp 733 89
= 17 0
imp 734 735
imp 217 736
spec 355 5 416
spec 737 1 738
mp 217 739 416
mp 351 740 416
intro 741
intro 742
gen 743
gen 744
mp 356 416 745
* 127 5
s 747
+ 748 1
= 749 148
imp 750 89
all 751
imp 752 89
imp 217 753
imp 230 754
s 247
+ 756 1
= 757 17
imp 758 89
all 759
imp 760 89
* 247 5
s 762
+ 763 1
= 764 69
imp 765 89
all 766
imp 767 89
imp 217 768
imp 761 769
all 770
spec 377 17 416
spec 771 5 772
spec 755 1 773
mp 315 774 416
mp 217 775 416
intro 776
intro 777
gen 778
gen 779
gen 780
mp 378 416 781
* 421 247
s 783
+ 784 1
= 785 5
imp 786 89
all 787
imp 788 89
* 247 112
* 790 127
= 791 70
* 112 247
s 793
+ 794 1
= 795 127
imp 796 89
all 797
imp 798 89
imp 792 799
imp 789 800
imp 246 801
* 472 320
s 803
+ 804 1
= 805 5
imp 806 89
all 807
imp 808 89
* 320 127
* 810 247
= 811 59
* 17 320
s 813
+ 814 1
= 815 247
imp 816 89
all 817
imp 818 89
imp 812 819
imp 809 820
imp 420 821
all 822
* 522 471
s 824
+ 825 1
= 826 5
imp 827 89
all 828
imp 829 89
* 471 17
* 831 320
= 832 59
* 17 471
s 834
+ 835 1
= 836 112
imp 837 89
all 838
imp 839 89
imp 833 840
imp 830 841
imp 382 842
all 843
all 844
* 557 127
s 846
+ 847 1
= 848 5
imp 849 89
all 850
imp 851 89
* 521 17
* 853 112
= 854 59
imp 855 398
imp 852 856
imp 382 857
all 858
all 859
all 860
spec 405 127 416
spec 861 112 862
spec 845 17 863
spec 823 5 864
spec 802 1 865
mp 382 866 416
mp 389 867 416
mp 391 868 416
intro 869
intro 870
intro 871
gen 872
gen 873
gen 874
gen 875
gen 876
mp 406 782 877
intro 878
mp 409 746 879
intro 880
mp 412 728 881
intro 882
mp 415 604 883
intro 884
intro 885
* 392 5
s 887
+ 888 1
= 889 148
imp 890 89
all 891
imp 892 89
* 793 5
s 894
+ 895 1
= 896 747
imp 897 89
all 898
imp 899 89
imp 900 799
* 127 320
* 902 5
s 903
+ 904 1
= 905 69
imp 906 89
all 907
imp 908 89
s 902
+ 910 1
= 911 17
imp 912 89
all 913
imp 914 89
imp 909 915
all 916
* 5 112
spec 318 918 416
spec 917 17 919
spec 901 1 920
* 383 112
s 922
+ 923 1
= 924 148
imp 925 89
all 926
imp 927 89
= 889 923
imp 929 89
all 930
imp 931 89
* 793 17
s 933
+ 934 1
* 783 127
s 936
= 935 937
imp 938 89
all 939
imp 940 89
+ 937 1
= 942 5
imp 943 89
all 944
imp 945 89
= 935 5
imp 947 89
all 948
imp 949 89
imp 946 950
imp 941 951
* 902 112
s 953
+ 954 1
= 955 17
imp 956 89
all 957
imp 958 89
= 955 5
imp 960 89
all 961
imp 962 89
imp 108 963
imp 959 964
all 965
* 127 112
* 967 112
* 968 17
s 969
* 918 1
s 971
spec 125 972 416
spec 966 970 973
spec 952 70 974
= 972 970
= 888 1
imp 977 950
spec 110 972 416
spec 978 970 979
= 888 185
= 887 1
* 59 112
* 69 127
= 984 1
* 390 112
* 791 127
= 987 1
* 112 127
* 112 989
* 17 990
= 1 922
= 922 1
* 990 17
* 127 247
* 127 995
* 996 112
= 997 1
* 17 989
* 112 999
* 112 995
* 127 1001
= 1002 1
* 17 112
* 1004 989
* 989 1
* 127 1
* 112 1007
= 1006 1008
* 747 1
* 127 59
= 1010 1011
all 1012
spec 86 17 416
spec 1013 112 1014
spec 1009 989 1015
* 112 17
* 1017 989
* 967 995
* 1 995
= 1019 1020
* 1 127
= 1007 1022
spec 66 112 416
spec 1023 17 1024
refl 1018
law 1026
subst 1021 1017 1004 1025 1027
= 1 1019
* 967 1
* 112 1
* 127 1031
= 1030 1032
* 762 1
* 247 59
= 1034 1035
all 1036
spec 86 112 416
spec 1037 17 1038
spec 1033 989 1039
subst 1029 1018 1000 1040 1027
subst 1003 1018 1005 1028 1041
subst 1003 1005 991 1016 1042
* 989 17
* 112 1044
* 995 112
* 127 1046
= 1047 1007
= 1046 1
* 112 392
* 127 793
= 1051 1
* 1004 127
spec 1009 127 1015
* 1017 127
* 967 247
* 1 247
= 1056 1057
refl 1055
law 1059
subst 1058 1017 1004 1025 1060
= 1 1056
spec 1033 127 1039
subst 1062 1055 1050 1063 1060
subst 1052 1055 1053 1061 1064
subst 1052 1053 999 1054 1065
* 112 146
* 127 790
= 1068 1007
* 247 1
= 1070 1057
spec 66 127 416
spec 1071 17 1072
refl 1067
law 1074
subst 1069 146 392 1073 1075
* 995 1
* 127 1070
= 1077 1078
spec 1037 127 1038
spec 1079 17 1080
subst 1049 1067 1050 1076 1081
subst 1049 1050 999 1066 1082
refl 1045
law 1084
subst 1048 1044 999 1083 1085
* 996 1
* 127 1077
= 1087 1088
spec 1037 989 1038
spec 1089 17 1090
subst 998 1045 1000 1086 1091
subst 998 1000 991 1043 1092
* 1 112
= 922 1094
= 383 1
* 989 112
* 995 127
= 1098 1
* 112 967
* 127 248
= 1101 1007
spec 1071 112 1072
refl 1100
law 1104
subst 1102 967 989 1103 1105
spec 1079 112 1080
subst 1099 1100 990 1106 1107
= 383 1022
refl 968
law 1110
subst 1109 967 989 1103 1111
subst 1096 1097 990 1108 1112
refl 969
law 1114
subst 1095 968 990 1113 1115
subst 993 994 991 1093 1116
subst 992 969 991 1117 1115
* 999 112
* 1001 127
= 1120 1
* 17 1097
* 112 1098
= 1123 1031
refl 1122
law 1125
subst 1124 1097 990 1108 1126
* 1001 1
* 112 1077
= 1128 1129
spec 1013 989 1014
spec 1130 112 1131
subst 1121 1122 991 1127 1132
= 987 1022
= 791 1
* 392 112
* 793 127
= 1137 1
* 17 967
* 112 248
= 1140 1031
refl 1139
law 1142
subst 1141 967 989 1103 1143
* 793 1
* 112 1070
= 1145 1146
spec 1013 127 1014
spec 1147 112 1148
subst 1138 1139 999 1144 1149
= 791 1022
refl 390
law 1152
subst 1151 146 392 1073 1153
subst 1135 1136 999 1150 1154
refl 986
law 1156
subst 1134 390 999 1155 1157
subst 988 1119 991 1133 1158
subst 988 991 969 1118 1159
= 984 1022
= 1 791
subst 1162 390 59 416 1153
refl 983
law 1164
subst 1161 59 390 1163 1165
subst 985 986 969 1160 1166
* 1 918
= 1 984
* 64 112
* 5 17
* 1171 1
* 5 70
= 1172 1173
spec 86 1 416
spec 85 5 1175
spec 1174 112 1176
* 1 17
= 70 1178
spec 66 5 416
spec 1179 1 1180
subst 1161 59 64 1181 1165
subst 985 1170 1168 1177 1182
subst 1169 983 1168 1183 1165
* 5 1094
* 5 127
* 17 1186
= 1187 1
* 148 1
* 112 59
= 1189 1190
all 1191
spec 86 5 416
spec 1192 1 1193
spec 84 112 1194
subst 1169 983 1185 1195 1165
subst 1188 983 1170 1182 1196
subst 1188 1170 1168 1177 1197
* 5 1031
* 17 747
= 1200 70
spec 1023 1 1024
refl 1199
law 1203
subst 1201 1031 1094 1202 1204
* 392 1
* 17 1007
= 1206 1207
spec 1192 112 1193
spec 1208 1 1209
subst 982 1199 1185 1205 1210
subst 982 1185 1168 1198 1211
subst 982 1168 983 1184 1212
subst 982 983 969 1167 1213
refl 972
law 1215
subst 981 971 969 1214 1216
mp 976 980 1217
mp 932 975 1218
+ 918 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
= 924 918
imp 1225 89
all 1226
imp 1227 89
= 942 392
imp 1229 89
all 1230
imp 1231 89
+ 392 1
= 1233 5
imp 1234 89
all 1235
imp 1236 89
imp 1237 946
imp 1232 1238
* 803 247
s 1240
+ 1241 1
= 1242 17
imp 1243 89
all 1244
imp 1245 89
= 1242 5
imp 1247 89
all 1248
imp 1249 89
imp 108 1250
imp 1246 1251
all 1252
spec 125 970 416
spec 1253 1178 1254
spec 1239 70 1255
= 113 112
imp 1257 89
all 1258
imp 1259 89
= 785 17
imp 1261 89
all 1262
imp 1263 89
= 128 5
imp 1265 89
all 1266
imp 1267 89
= 942 69
imp 1269 89
all 1270
imp 1271 89
imp 1268 1272
imp 246 1273
imp 1264 1274
= 805 112
imp 1276 89
all 1277
imp 1278 89
* 803 17
s 1280
+ 1281 1
= 1282 148
imp 1283 89
all 1284
imp 1285 89
imp 108 1286
imp 360 1287
imp 1279 1288
all 1289
= 826 112
imp 1291 89
all 1292
imp 1293 89
* 824 17
s 1295
+ 1296 1
= 1297 148
imp 1298 89
all 1299
imp 1300 89
imp 108 1301
imp 360 1302
imp 1294 1303
all 1304
all 1305
spec 372 968 416
spec 1306 1 1307
spec 1290 17 1308
spec 1275 17 1309
mp 389 1310 416
mp 382 1311 416
spec 92 17 416
mp 1260 1312 1313
mp 1228 1256 1314
= 1178 70
= 918 1
imp 1317 1237
spec 110 1178 416
spec 1318 70 1319
= 1 148
= 1031 1094
spec 66 17 416
spec 1322 1 1323
refl 70
law 1325
subst 1321 70 1178 1324 1326
mp 1316 1320 1327
mp 1224 1315 1328
mp 928 1219 1329
mp 893 921 1330
intro 1331
intro 1332
intro 1333
gen 1334
gen 1335
gen 1336
gen 1337
gen 1338
mp 406 886 1339
intro 1340
= 757 127
imp 1342 89
all 1343
imp 1344 89
* 247 17
s 1346
+ 1347 1
= 1348 747
imp 1349 89
all 1350
imp 1351 89
imp 108 1352
imp 360 1353
imp 1345 1354
all 1355
s 320
+ 1357 1
= 1358 112
imp 1359 89
all 1360
imp 1361 89
* 320 17
s 1363
+ 1364 1
= 1365 148
imp 1366 89
all 1367
imp 1368 89
imp 108 1369
imp 360 1370
imp 1362 1371
all 1372
all 1373
spec 372 17 416
spec 1374 5 1375
spec 1356 1 1376
spec 369 1 1377
mp 315 1378 416
mp 217 1379 416
spec 92 1 416
mp 92 1380 1381
intro 1382
intro 1383
gen 1384
gen 1385
gen 1386
mp 378 1341 1387
intro 1388
* 225 17
+ 1390 1
= 1391 148
imp 1392 89
all 1393
imp 1394 89
= 362 1390
imp 1396 89
all 1397
imp 1398 89
s 790
+ 1400 1
* 756 112
= 1401 1402
imp 1403 89
all 1404
imp 1405 89
+ 1402 1
= 1407 5
imp 1408 89
all 1409
imp 1410 89
= 1401 5
imp 1412 89
all 1413
imp 1414 89
imp 1411 1415
imp 1406 1416
s 810
+ 1418 1
= 1419 17
imp 1420 89
all 1421
imp 1422 89
= 1419 5
imp 1424 89
all 1425
imp 1426 89
imp 108 1427
imp 1423 1428
all 1429
* 310 5
spec 125 304 416
spec 1430 1431 1432
spec 1417 70 1433
+ 146 51
+ 1435 1
= 1436 1390
imp 1437 89
all 1438
imp 1439 89
= 362 1435
imp 1441 89
all 1442
imp 1443 89
+ 790 51
= 1401 1445
imp 1446 89
all 1447
imp 1448 89
+ 1445 1
= 1450 5
imp 1451 89
all 1452
imp 1453 89
imp 1454 1415
imp 1449 1455
+ 148 51
spec 1430 1457 1432
spec 1456 1431 1458
= 304 1457
= 361 1
imp 1461 1415
spec 110 304 416
spec 1462 1457 1463
+ 51 918
= 1 1435
= 1435 1
+ 918 51
+ 1 392
= 1233 1469
spec 15 918 416
spec 1470 51 1471
+ 1 51
= 1435 1473
spec 1023 5 1024
refl 1457
law 1476
subst 1474 148 918 1475 1477
subst 1467 1468 1465 1472 1478
subst 1466 1457 1465 1479 1477
s 918
+ 392 51
= 1 1482
= 1482 1
+ 918 0
s 1485
+ 392 0
s 1487
= 1488 185
add0 918
law 1490
refl 1486
law 1492
subst 1489 1485 918 1491 1493
addS 918 0
law 1495
subst 1484 1486 1481 1494 1496
refl 1468
law 1498
subst 1483 1468 1481 1497 1499
= 361 185
refl 304
law 1502
subst 1501 148 918 1475 1503
subst 1461 1481 1468 1500 1504
subst 1461 1468 1465 1472 1505
subst 1461 1465 1457 1480 1506
mp 1460 1464 1507
mp 1444 1459 1508
+ 146 17
+ 1510 1
= 1511 1390
imp 1512 89
all 1513
imp 1514 89
= 1436 1510
imp 1516 89
all 1517
imp 1518 89
+ 790 112
= 1450 1520
imp 1521 89
all 1522
imp 1523 89
+ 1520 1
= 1525 5
imp 1526 89
all 1527
imp 1528 89
imp 1529 1454
imp 1524 1530
+ 810 51
+ 1532 1
= 1533 17
imp 1534 89
all 1535
imp 1536 89
= 1533 5
imp 1538 89
all 1539
imp 1540 89
imp 108 1541
imp 1537 1542
all 1543
+ 148 5
spec 125 1457 416
spec 1544 1545 1546
spec 1531 1431 1547
= 147 146
imp 1549 89
all 1550
imp 1551 89
+ 790 1
= 1553 790
imp 1554 89
all 1555
imp 1556 89
+ 790 5
= 1450 1558
imp 1559 89
all 1560
imp 1561 89
imp 217 1562
imp 1557 1563
+ 810 1
= 1565 810
imp 1566 89
all 1567
imp 1568 89
+ 810 17
+ 1570 1
+ 810 5
= 1571 1572
imp 1573 89
all 1574
imp 1575 89
imp 108 1576
imp 1569 1577
all 1578
* 471 247
+ 1580 1
= 1581 112
imp 1582 89
all 1583
imp 1584 89
+ 1580 17
+ 1586 1
= 1587 135
imp 1588 89
all 1589
imp 1590 89
imp 108 1591
imp 1585 1592
all 1593
all 1594
spec 144 148 416
spec 1595 148 1596
spec 1579 51 1597
spec 1564 5 1598
spec 92 148 416
mp 1552 1599 1600
mp 360 1601 416
mp 1519 1548 1602
= 1545 1431
= 1510 1
imp 1605 1529
spec 110 1545 416
spec 1606 1431 1607
+ 5 918
= 1 1390
= 1390 1
+ 51 112
* 1612 5
+ 51 127
* 1614 17
= 1615 1
* 51 5
+ 1617 148
* 51 17
+ 1619 146
= 1620 1
+ 5 148
+ 17 146
= 1623 25
refl 1622
law 1625
subst 1624 148 918 1475 1626
+ 1 146
= 1620 1628
spec 56 5 416
refl 1618
law 1631
subst 1629 1617 5 1630 1632
subst 1621 1622 1609 1627 1633
* 1614 1
+ 55 1007
= 1635 1636
+ 51 5
* 1638 1
+ 55 59
= 1639 1640
all 1641
spec 80 51 416
spec 1642 112 1643
spec 1637 5 1644
subst 1616 1618 1609 1634 1645
= 1390 1178
= 225 1
+ 112 51
+ 1 127
= 128 1650
spec 15 112 416
spec 1651 51 1652
+ 127 51
= 1 1654
= 1654 1
+ 112 0
s 1657
+ 127 0
s 1659
= 1660 185
add0 112
law 1662
refl 1658
law 1664
subst 1661 1657 112 1663 1665
addS 112 0
law 1667
subst 1656 1658 310 1666 1668
refl 1649
law 1670
subst 1655 1649 310 1669 1671
subst 1648 1649 1612 1653 1672
refl 1431
law 1674
subst 1647 310 1612 1673 1675
subst 1611 1613 1609 1646 1676
subst 1610 1431 1609 1677 1675
+ 918 5
spec 1470 5 1471
= 1510 42
refl 1545
law 1682
subst 1681 148 918 1475 1683
subst 1605 1679 1609 1680 1684
subst 1605 1609 1431 1678 1685
mp 1604 1608 1686
mp 1515 1603 1687
mp 1440 1509 1688
mp 1399 1434 1689
= 1407 747
imp 1691 89
all 1692
imp 1693 89
imp 121 1694
imp 1345 1695
= 1358 247
imp 1697 89
all 1698
imp 1699 89
* 1357 17
+ 1701 1
= 1702 762
imp 1703 89
all 1704
imp 1705 89
imp 108 1706
imp 1700 1707
all 1708
s 471
+ 1710 1
= 1711 112
imp 1712 89
all 1713
imp 1714 89
* 1710 17
+ 1716 1
= 1717 148
imp 1718 89
all 1719
imp 1720 89
imp 108 1721
imp 1715 1722
all 1723
all 1724
spec 157 310 416
spec 1725 17 1726
spec 1709 5 1727
spec 1696 1 1728
mp 230 1729 416
mp 108 1730 416
mp 1395 1690 1731
intro 1732
intro 1733
intro 1734
gen 1735
gen 1736
gen 1737
gen 1738
mp 373 1389 1739
intro 1740
= 2 17
imp 1742 89
all 1743
imp 1744 89
= 25 0
imp 1746 89
all 1747
imp 1748 89
= 8 112
imp 1750 89
all 1751
imp 1752 89
= 17 1
imp 1753 1754
imp 121 1755
spec 211 5 416
spec 1756 0 1757
+ 69 1
= 1759 0
imp 1760 89
all 1761
imp 1762 89
= 113 1017
imp 1764 89
all 1765
imp 1766 89
+ 1017 1
= 1768 5
imp 1769 89
all 1770
imp 1771 89
imp 1772 121
imp 1767 1773
= 128 17
imp 1775 89
all 1776
imp 1777 89
imp 108 1268
imp 1778 1779
all 1780
spec 125 5 416
spec 1781 59 1782
spec 1774 0 1783
= 113 148
imp 1785 89
all 1786
imp 1787 89
imp 217 1788
spec 223 5 416
spec 1789 1 1790
mp 217 1791 416
mp 221 1784 1792
= 1759 346
imp 1794 89
all 1795
imp 1796 89
+ 1017 1017
= 1768 1798
imp 1799 89
all 1800
imp 1801 89
+ 1798 1
= 1803 5
imp 1804 89
all 1805
imp 1806 89
imp 1807 1772
imp 1802 1808
+ 967 1
= 1810 17
imp 1811 89
all 1812
imp 1813 89
= 1810 5
imp 1815 89
all 1816
imp 1817 89
imp 108 1818
imp 1814 1819
all 1820
+ 59 59
spec 125 59 416
spec 1821 1822 1823
spec 1809 0 1824
+ 69 0
+ 1826 1
= 1827 346
imp 1828 89
all 1829
imp 1830 89
= 1759 1826
imp 1832 89
all 1833
imp 1834 89
+ 1017 0
= 1768 1836
imp 1837 89
all 1838
imp 1839 89
+ 1836 1
= 1841 5
imp 1842 89
all 1843
imp 1844 89
imp 1845 1772
imp 1840 1846
+ 59 0
spec 1821 1848 1823
spec 1847 1822 1849
= 59 1848
= 69 1
imp 1852 1772
spec 110 59 416
spec 1853 1848 1854
= 1 1826
= 1826 1
+ 64 0
add0 64
law 1859
+ 1 0
= 1826 1861
refl 1848
law 1863
subst 1862 59 64 1181 1864
subst 1857 1858 64 1860 1865
subst 1856 1848 64 1866 1864
subst 1852 64 1848 1867 1181
mp 1851 1855 1868
mp 1835 1850 1869
= 347 346
imp 1871 89
all 1872
imp 1873 89
= 1841 1798
imp 1875 89
all 1876
imp 1877 89
imp 1807 1845
imp 1878 1879
+ 967 0
+ 1881 1
= 1882 17
imp 1883 89
all 1884
imp 1885 89
= 1882 5
imp 1887 89
all 1888
imp 1889 89
imp 108 1890
imp 1886 1891
all 1892
spec 125 1848 416
spec 1893 1822 1894
spec 1880 1822 1895
= 2 69
imp 1897 89
all 1898
imp 1899 89
= 1759 69
imp 1901 89
all 1902
imp 1903 89
= 1768 1017
imp 1905 89
all 1906
imp 1907 89
+ 1017 5
= 1841 1909
imp 1910 89
all 1911
imp 1912 89
imp 97 1913
imp 1908 1914
= 1810 967
imp 1916 89
all 1917
imp 1918 89
+ 967 17
+ 1920 1
+ 967 5
= 1921 1922
imp 1923 89
all 1924
imp 1925 89
imp 108 1926
imp 1919 1927
all 1928
+ 248 1
= 1930 112
imp 1931 89
all 1932
imp 1933 89
+ 248 17
+ 1935 1
= 1936 135
imp 1937 89
all 1938
imp 1939 89
imp 108 1940
imp 1934 1941
all 1942
all 1943
spec 144 59 416
spec 1944 59 1945
spec 1929 0 1946
spec 1915 59 1947
spec 92 59 416
mp 1904 1948 1949
spec 97 59 416
mp 1900 1950 1951
mp 1831 1896 1952
= 1822 1822
= 346 1
imp 1955 1807
spec 110 1822 416
spec 1956 1822 1957
refl 1822
law 1959
mp 1954 1958 1960
mp 1874 1953 1961
mp 1831 1870 1962
mp 1797 1825 1963
mp 351 1964 416
mp 1763 1793 1965
mp 1749 1758 1966
spec 97 5 416
mp 1745 1967 1968
intro 1969
intro 1970
gen 1971
gen 1972
mp 356 1741 1973
intro 1974
s 321
+ 1976 1
s 326
= 1977 1978
imp 1979 89
all 1980
imp 1981 89
s 609
+ 1983 1
= 1984 6
imp 1985 89
all 1986
imp 1987 89
= 621 5
imp 1989 89
all 1990
imp 1991 89
imp 1988 1992
+ 127 112
+ 1994 51
+ 247 17
spec 295 1996 416
spec 1993 1995 1997
* 1978 17
= 324 1999
imp 2000 89
all 2001
imp 2002 89
* 609 5
s 2004
+ 2005 1
s 614
* 2007 5
= 2006 2008
imp 2009 89
all 2010
imp 2011 89
= 1984 2007
imp 2013 89
all 2014
imp 2015 89
imp 2012 2016
* 628 5
s 2018
+ 2019 1
= 2020 69
imp 2021 89
all 2022
imp 2023 89
s 628
+ 2025 1
= 2026 17
imp 2027 89
all 2028
imp 2029 89
imp 2024 2030
all 2031
s 1995
spec 318 1996 416
spec 2032 2033 2034
spec 2017 5 2035
+ 328 1
= 2037 1999
imp 2038 89
all 2039
imp 2040 89
+ 615 17
= 612 2042
imp 2043 89
all 2044
imp 2045 89
+ 2042 1
= 2047 5
imp 2048 89
all 2049
imp 2050 89
= 612 5
imp 2052 89
all 2053
imp 2054 89
imp 2051 2055
imp 2046 2056
* 2033 5
* 628 127
s 2059
+ 2060 1
= 2061 17
imp 2062 89
all 2063
imp 2064 89
= 2061 5
imp 2066 89
all 2067
imp 2068 89
imp 108 2069
imp 2065 2070
all 2071
* 1995 5
+ 2073 1
* 1996 5
s 2075
spec 125 2076 416
spec 2072 2074 2077
spec 2057 2058 2078
mp 332 2079 416
s 328
+ 2081 1
= 2082 1999
imp 2083 89
all 2084
imp 2085 89
= 2037 2081
imp 2087 89
all 2088
imp 2089 89
s 2042
= 2047 2091
imp 2092 89
all 2093
imp 2094 89
+ 2091 1
= 2096 5
imp 2097 89
all 2098
imp 2099 89
imp 2100 2051
imp 2095 2101
* 633 127
+ 2103 112
+ 2104 1
= 2105 17
imp 2106 89
all 2107
imp 2108 89
= 2105 5
imp 2110 89
all 2111
imp 2112 89
imp 108 2113
imp 2109 2114
all 2115
s 2074
spec 125 2074 416
spec 2116 2117 2118
spec 2102 2058 2119
spec 102 2074 416
mp 2090 2120 2121
+ 5 327
s 2123
+ 2124 1
= 2125 1999
imp 2126 89
all 2127
imp 2128 89
= 2082 2124
imp 2130 89
all 2131
imp 2132 89
+ 17 615
s 2134
= 2096 2135
imp 2136 89
all 2137
imp 2138 89
+ 2135 1
= 2140 5
imp 2141 89
all 2142
imp 2143 89
imp 2144 2100
imp 2139 2145
s 2104
+ 2147 1
= 2148 17
imp 2149 89
all 2150
imp 2151 89
= 2148 5
imp 2153 89
all 2154
imp 2155 89
imp 108 2156
imp 2152 2157
all 2158
+ 1 2073
s 2160
spec 125 2117 416
spec 2159 2161 2162
spec 2146 2058 2163
= 2117 2161
= 2081 1
imp 2166 2100
spec 110 2117 416
spec 2167 2161 2168
+ 918 1186
+ 5 2170
+ 1 2171
+ 51 2172
= 1 2124
= 2124 1
+ 2172 51
* 17 247
+ 392 2177
+ 17 2178
+ 5 2179
+ 2180 51
= 2181 1
+ 51 2171
+ 1 2183
+ 5 213
+ 51 8
= 2185 2186
spec 34 1 416
spec 33 51 2188
spec 2187 2171 2189
+ 2171 51
+ 1 2191
+ 2179 51
+ 5 2193
= 2194 8
= 2193 1
+ 51 2170
+ 5 2197
+ 17 213
+ 51 25
= 2199 2200
+ 112 8
+ 5 113
= 2202 2203
all 2204
spec 34 5 416
spec 2205 51 2206
spec 2201 2170 2207
+ 2170 51
+ 5 2209
+ 2178 51
+ 17 2211
= 2212 25
= 2211 1
+ 51 1186
+ 918 2215
+ 392 213
+ 51 1233
= 2217 2218
+ 793 8
+ 793 1
+ 5 2221
= 2220 2222
all 2223
spec 34 918 416
spec 2224 51 2225
spec 2219 1186 2226
+ 1186 51
+ 918 2228
+ 2177 51
+ 392 2230
= 2231 1233
+ 2177 1
+ 1 2177
= 2233 2234
spec 15 1186 416
spec 2235 51 2236
refl 2229
law 2238
subst 2232 2228 2215 2237 2239
+ 2178 1
+ 392 2233
= 2241 2242
+ 793 5
+ 2244 1
= 2245 2220
all 2246
spec 23 918 416
spec 2247 1186 2248
spec 2243 51 2249
subst 2214 2229 2216 2240 2250
subst 2214 2216 2197 2227 2251
refl 2210
law 2253
subst 2213 2209 2197 2252 2254
+ 2179 1
+ 17 2241
= 2256 2257
= 159 2202
all 2259
spec 23 5 416
spec 2260 2170 2261
spec 2258 51 2262
subst 2196 2210 2198 2255 2263
subst 2196 2198 2183 2208 2264
refl 2192
law 2266
subst 2195 2191 2183 2265 2267
+ 2180 1
+ 5 2256
= 2269 2270
spec 23 1 416
spec 22 2171 2272
spec 2271 51 2273
subst 2182 2192 2184 2268 2274
subst 2182 2184 2173 2190 2275
s 2172
= 1 2181
+ 2172 0
s 2279
+ 2180 0
s 2281
= 2282 185
add0 2172
law 2284
refl 2280
law 2286
subst 2283 2279 2172 2285 2287
addS 2172 0
law 2289
subst 2182 2280 2277 2288 2290
refl 2176
law 2292
subst 2278 2176 2277 2291 2293
= 2124 185
= 2123 8
= 327 1
+ 51 451
* 2298 5
+ 127 247
+ 51 2300
* 2301 17
= 2302 1
* 451 5
+ 1617 2304
* 2300 17
+ 1619 2306
= 2307 1
+ 5 2304
+ 17 2306
= 2310 25
= 2306 1
+ 148 747
+ 146 1346
= 2314 1
+ 918 747
+ 392 1346
= 2317 1233
spec 1071 5 1072
refl 2316
law 2320
subst 2318 747 1186 2319 2321
+ 1 1346
= 2314 2323
refl 2313
law 2325
subst 2324 148 918 1475 2326
subst 2315 2316 2170 2322 2327
* 2300 1
+ 1007 1070
= 2329 2330
+ 247 5
* 2332 1
+ 1070 59
= 2333 2334
all 2335
spec 80 112 416
spec 2336 127 2337
spec 2331 5 2338
subst 2312 2313 2170 2328 2339
refl 2309
law 2341
subst 2311 2304 2170 2340 2342
+ 1 2306
= 2307 2344
refl 2305
law 2346
subst 2345 1617 5 1630 2347
subst 2308 2309 2171 2343 2348
* 2301 1
+ 55 2329
= 2350 2351
spec 1642 451 1643
spec 2352 5 2353
subst 2303 2305 2171 2349 2354
= 327 1178
= 326 1
+ 451 51
+ 2300 51
= 2359 1
+ 112 1614
+ 127 213
+ 51 128
= 2362 2363
+ 247 8
+ 5 441
= 2365 2366
all 2367
spec 34 112 416
spec 2368 51 2369
spec 2364 127 2370
+ 112 1654
+ 247 51
+ 127 2373
= 2374 128
+ 1 247
= 441 2376
spec 15 127 416
spec 2377 51 2378
refl 2372
law 2380
subst 2375 1654 1614 2379 2381
+ 2300 1
+ 127 441
= 2383 2384
+ 2332 1
= 2386 2365
all 2387
spec 23 112 416
spec 2388 127 2389
spec 2385 51 2390
subst 2360 2372 2361 2382 2391
subst 2360 2361 2298 2371 2392
= 326 1473
spec 2377 112 2378
refl 1995
law 2396
subst 2394 1994 451 2395 2397
subst 2357 2358 2298 2393 2398
refl 2073
law 2400
subst 2356 1995 2298 2399 2401
subst 2297 2299 2171 2355 2402
refl 2160
law 2404
subst 2296 2073 2171 2403 2405
refl 2161
law 2407
subst 2295 2160 2172 2406 2408
subst 2175 2277 2176 2294 2409
subst 2175 2176 2173 2276 2410
subst 2174 2161 2173 2411 2408
= 2081 185
= 328 1
+ 2171 1
+ 2179 5
= 2416 1
+ 1 2170
+ 5 2418
spec 2205 1 2206
spec 32 2170 2420
+ 2170 1
+ 5 2422
+ 2178 5
+ 17 2424
= 2425 25
= 2424 1
+ 1 1186
+ 918 2428
+ 392 8
+ 5 1233
= 2430 2431
spec 2224 1 2225
spec 2432 1186 2433
+ 1186 1
+ 918 2435
+ 2177 5
+ 392 2437
= 2438 1233
spec 2235 1 2236
refl 2436
law 2441
subst 2439 2435 2428 2440 2442
spec 2243 1 2249
subst 2427 2436 2429 2443 2444
subst 2427 2429 2418 2434 2445
refl 2423
law 2447
subst 2426 2422 2418 2446 2448
spec 2258 1 2262
subst 2417 2423 2419 2449 2450
subst 2417 2419 2172 2421 2451
= 328 13
refl 2074
law 2454
subst 2453 2073 2171 2403 2455
subst 2414 2415 2172 2452 2456
refl 2117
law 2458
subst 2413 2074 2172 2457 2459
subst 2166 2277 2176 2294 2460
subst 2166 2176 2173 2276 2461
subst 2166 2173 2161 2412 2462
mp 2165 2169 2463
mp 2133 2164 2464
+ 17 327
+ 2466 1
= 2467 1999
imp 2468 89
all 2469
imp 2470 89
= 2125 2466
imp 2472 89
all 2473
imp 2474 89
+ 112 615
= 2140 2476
imp 2477 89
all 2478
imp 2479 89
+ 2476 1
= 2481 5
imp 2482 89
all 2483
imp 2484 89
imp 2485 2144
imp 2480 2486
+ 112 2103
s 2488
+ 2489 1
= 2490 17
imp 2491 89
all 2492
imp 2493 89
= 2490 5
imp 2495 89
all 2496
imp 2497 89
imp 108 2498
imp 2494 2499
all 2500
+ 5 2073
spec 125 2161 416
spec 2501 2502 2503
spec 2487 2058 2504
+ 327 1
= 2506 327
imp 2507 89
all 2508
imp 2509 89
= 169 112
imp 2511 89
all 2512
imp 2513 89
+ 615 1
= 2515 5
imp 2516 89
all 2517
imp 2518 89
= 2140 135
imp 2520 89
all 2521
imp 2522 89
imp 2519 2523
imp 2514 2524
= 311 127
imp 2526 89
all 2527
imp 2528 89
+ 112 17
s 2530
+ 2531 1
+ 127 5
= 2532 2533
imp 2534 89
all 2535
imp 2536 89
imp 108 2537
imp 2529 2538
all 2539
spec 241 1 416
spec 240 5 2541
spec 2540 2073 2542
spec 2525 2073 2543
mp 300 2544 416
spec 92 2073 416
mp 2510 2545 2546
mp 2475 2505 2547
= 2502 2058
= 2466 1
imp 2550 2485
spec 110 2502 416
spec 2551 2058 2552
+ 5 2171
= 1 1999
= 1999 1
+ 51 2298
* 2557 5
+ 51 2301
* 2559 17
= 2560 1
+ 1617 2299
+ 1619 2302
= 2563 1
+ 5 2299
+ 17 2302
= 2566 25
refl 2565
law 2568
subst 2567 2299 2171 2355 2569
+ 1 2302
= 2563 2571
refl 2562
law 2573
subst 2572 1617 5 1630 2574
subst 2564 2565 2554 2570 2575
* 2559 1
+ 55 2350
= 2577 2578
spec 1642 2298 1643
spec 2579 5 2580
subst 2561 2562 2554 2576 2581
= 1999 1178
= 1978 1
+ 2298 51
+ 2301 51
= 2586 1
+ 51 2358
+ 51 2359
= 2589 213
refl 2588
law 2591
subst 2590 2358 2298 2393 2592
+ 2301 1
+ 51 2383
= 2594 2595
+ 1638 1
= 2597 2186
all 2598
spec 23 51 416
spec 2599 451 2600
spec 2596 51 2601
subst 2587 2588 2557 2593 2602
s 2298
= 1 2586
+ 2298 0
s 2606
+ 2301 0
s 2608
= 2609 185
add0 2298
law 2611
refl 2607
law 2613
subst 2610 2606 2298 2612 2614
addS 2298 0
law 2616
subst 2587 2607 2604 2615 2617
refl 2585
law 2619
subst 2605 2585 2604 2618 2620
= 1978 185
refl 2033
law 2623
subst 2622 1995 2298 2399 2624
subst 2584 2604 2585 2621 2625
subst 2584 2585 2557 2603 2626
refl 2058
law 2628
subst 2583 2033 2557 2627 2629
subst 2556 2558 2554 2582 2630
subst 2555 2058 2554 2631 2629
= 2466 25
refl 2502
law 2634
subst 2633 2073 2171 2403 2635
subst 2550 2554 2058 2632 2636
mp 2549 2553 2637
mp 2471 2548 2638
mp 2129 2465 2639
mp 2086 2122 2640
mp 2041 2080 2641
mp 2003 2036 2642
mp 1982 1998 2643
intro 2644
intro 2645
gen 2646
gen 2647
gen 2648
gen 2649
gen 2650
gen 2651
mp 345 1975 2652
intro 2653
= 25 112
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 121 89
imp 2660 608
spec 302 5 416
spec 2661 17 2662
= 305 148
imp 2664 89
all 2665
imp 2666 89
spec 181 70 416
= 1759 148
imp 2669 89
all 2670
imp 2671 89
= 362 1017
imp 2673 89
all 2674
imp 2675 89
= 362 5
imp 2677 89
all 2678
imp 2679 89
imp 1772 2680
imp 2676 2681
= 1401 17
imp 2683 89
all 2684
imp 2685 89
imp 108 1415
imp 2686 2687
all 2688
s 70
spec 125 2690 416
spec 2689 59 2691
spec 2682 70 2692
mp 309 2693 416
= 113 127
imp 2695 89
all 2696
imp 2697 89
= 1768 747
imp 2699 89
all 2700
imp 2701 89
imp 108 2702
imp 2698 2703
= 128 247
imp 2705 89
all 2706
imp 2707 89
= 147 762
imp 2709 89
all 2710
imp 2711 89
imp 108 2712
imp 2708 2713
all 2714
= 441 112
imp 2716 89
all 2717
imp 2718 89
+ 1346 1
= 2720 148
imp 2721 89
all 2722
imp 2723 89
imp 108 2724
imp 2719 2725
all 2726
all 2727
spec 157 5 416
spec 2728 17 2729
spec 2715 1 2730
spec 2704 1 2731
mp 2658 2732 416
mp 92 2733 1381
mp 2672 2694 2734
mp 2667 2668 2735
intro 2736
mp 2659 2663 2737
intro 2738
gen 2739
gen 2740
gen 2741
mp 319 2654 2742
intro 2743
= 1 5
imp 2745 89
spec 207 1 416
spec 206 5 2747
imp 2660 1753
spec 198 5 416
spec 2749 1 2750
mp 192 2751 416
mp 196 2748 2752
imp 1754 121
spec 110 5 416
spec 2754 1 2755
refl 1
law 2757
subst 2745 1 5 416 2758
mp 104 2756 2759
mp 108 416 2760
intro 2761
mp 2746 2753 2762
intro 2763
gen 2764
gen 2765
mp 303 2744 2766
intro 2767
+ 17 51
+ 2769 1
+ 5 51
= 2770 2771
imp 2772 89
all 2773
imp 2774 89
+ 2533 1
= 2776 18
imp 2777 89
all 2778
imp 2779 89
imp 2780 1778
all 2781
spec 166 5 416
spec 2782 1 2783
spec 164 51 2784
= 169 2771
imp 2786 89
all 2787
imp 2788 89
= 2770 168
imp 2790 89
all 2791
imp 2792 89
+ 1649 1
= 2794 310
imp 2795 89
all 2796
imp 2797 89
= 311 5
imp 2799 89
all 2800
imp 2801 89
= 2794 5
imp 2803 89
all 2804
imp 2805 89
imp 2802 2806
imp 2798 2807
+ 1654 1
= 2809 17
imp 2810 89
all 2811
imp 2812 89
= 2809 5
imp 2814 89
all 2815
imp 2816 89
imp 108 2817
imp 2813 2818
all 2819
spec 125 2771 416
spec 2820 6 2821
spec 2808 1473 2822
= 2771 6
= 2769 1
imp 2825 2806
spec 110 2771 416
spec 2826 6 2827
= 1 168
= 168 1
= 25 42
spec 15 5 416
spec 2831 51 2832
= 1 2769
+ 5 0
s 2835
+ 17 0
s 2837
= 2838 185
add0 5
law 2840
refl 2836
law 2842
subst 2839 2835 5 2841 2843
addS 5 0
law 2845
subst 2825 2836 6 2844 2846
refl 2771
law 2848
subst 2834 2771 6 2847 2849
subst 2830 2771 1638 2833 2850
refl 6
law 2852
subst 2829 6 1638 2851 2853
subst 2825 1638 6 2854 2833
mp 2824 2828 2855
mp 2793 2823 2856
= 7 2771
imp 2858 89
all 2859
imp 2860 89
= 311 168
imp 2862 89
all 2863
imp 2864 89
imp 204 2802
imp 2865 2866
= 226 17
imp 2868 89
all 2869
imp 2870 89
= 226 5
imp 2872 89
all 2873
imp 2874 89
imp 108 2875
imp 2871 2876
all 2877
spec 125 6 416
spec 2878 185 2879
spec 2867 1473 2880
mp 173 2881 416
= 185 1473
= 6 1
imp 2884 204
spec 110 185 416
spec 2885 1473 2886
= 1 2771
spec 15 1 416
spec 14 51 2889
refl 1473
law 2891
subst 2888 1473 213 2890 2892
= 2771 1
s 1861
= 2836 185
add0 1
law 2897
refl 2895
law 2899
subst 2896 1861 1 2898 2900
addS 1 0
law 2902
subst 2894 2895 185 2901 2903
subst 2888 1473 185 2904 2892
subst 2884 1473 213 2890 2905
subst 2884 213 1473 2893 2906
mp 2883 2887 2907
mp 2861 2882 2908
mp 2789 2857 2909
mp 2775 2785 2910
intro 2911
gen 2912
gen 2913
mp 296 2768 2914
intro 2915
imp 255 89
= 128 225
imp 2918 89
all 2919
imp 2920 89
= 441 756
imp 2922 89
all 2923
imp 2924 89
= 757 5
imp 2926 89
all 2927
imp 2928 89
= 441 5
imp 2930 89
all 2931
imp 2932 89
imp 2929 2933
imp 2925 2934
= 492 17
imp 2936 89
all 2937
imp 2938 89
= 492 5
imp 2940 89
all 2941
imp 2942 89
imp 108 2943
imp 2939 2944
all 2945
spec 125 112 416
spec 2946 310 2947
spec 2935 17 2948
spec 102 112 416
mp 2921 2949 2950
= 226 249
imp 2952 89
all 2953
imp 2954 89
= 757 422
imp 2956 89
all 2957
imp 2958 89
= 423 5
imp 2960 89
all 2961
imp 2962 89
imp 2963 2929
imp 2959 2964
= 1358 17
imp 2966 89
all 2967
imp 2968 89
= 1358 5
imp 2970 89
all 2971
imp 2972 89
imp 108 2973
imp 2969 2974
all 2975
s 967
spec 125 310 416
spec 2976 2977 2978
spec 2965 17 2979
= 128 248
imp 2981 89
all 2982
imp 2983 89
= 757 6
imp 2985 89
all 2986
imp 2987 89
imp 2933 2988
spec 175 112 416
spec 2989 967 2990
= 128 127
imp 2992 89
all 2993
imp 2994 89
= 441 247
imp 2996 89
all 2997
imp 2998 89
imp 2933 2933
imp 2999 3000
spec 2946 112 2947
spec 3001 967 3002
= 112 112
= 127 1
imp 3005 2933
spec 110 112 416
spec 3006 112 3007
refl 112
law 3009
mp 3004 3008 3010
mp 2995 3003 3011
+ 995 1
= 3013 248
imp 3014 89
all 3015
imp 3016 89
= 128 995
imp 3018 89
all 3019
imp 3020 89
* 247 320
= 441 3022
imp 3023 89
all 3024
imp 3025 89
+ 3022 1
= 3027 5
imp 3028 89
all 3029
imp 3030 89
imp 3031 2933
imp 3026 3032
spec 2946 989 2947
spec 3033 967 3034
= 441 762
imp 3036 89
all 3037
imp 3038 89
imp 217 3039
spec 223 112 416
spec 3040 127 3041
= 0 127
imp 3043 89
= 2 247
imp 3045 89
all 3046
imp 3047 89
= 0 1
imp 3049 89
imp 3050 217
imp 97 3051
spec 207 0 416
spec 3052 127 3053
spec 97 127 416
mp 3048 3054 3055
refl 0
law 3057
subst 183 0 127 416 3058
mp 255 416 3059
intro 3060
mp 3044 3056 3061
mp 420 3042 3062
mp 3021 3035 3063
= 989 967
= 995 1
imp 3066 3031
spec 110 989 416
spec 3067 967 3068
= 1 248
refl 967
law 3071
subst 3070 967 989 1103 3072
mp 3065 3069 3073
mp 3017 3064 3074
mp 2984 3012 3075
mp 2984 2991 3076
mp 2955 2980 3077
mp 254 3078 416
mp 230 2951 3079
mp 132 416 3080
intro 3081
spec 3006 17 3007
mp 255 416 416
mp 256 3083 3084
mp 132 416 3085
intro 3086
mp 2917 3082 3087
intro 3088
dne 3089
mp 132 416 3090
s 258
+ 3092 1
= 3093 268
imp 3094 89
all 3095
imp 3096 89
= 169 3092
imp 3098 89
all 3099
imp 3100 89
+ 17 320
s 3102
= 311 3103
imp 3104 89
all 3105
imp 3106 89
+ 3103 1
= 3108 5
imp 3109 89
all 3110
imp 3111 89
imp 3112 2802
imp 3107 3113
s 1650
spec 2878 3115 2879
spec 3114 42 3116
= 311 6
imp 3118 89
all 3119
imp 3120 89
imp 121 3121
spec 175 5 416
spec 3122 1650 3123
mp 262 3124 416
mp 3101 3117 3125
s 2332
+ 3127 1
= 3128 268
imp 3129 89
all 3130
imp 3131 89
= 3093 3127
imp 3133 89
all 3134
imp 3135 89
+ 320 17
s 3137
= 3108 3138
imp 3139 89
all 3140
imp 3141 89
+ 3138 1
= 3143 5
imp 3144 89
all 3145
imp 3146 89
imp 3147 3112
imp 3142 3148
+ 112 471
s 3150
+ 3151 1
= 3152 17
imp 3153 89
all 3154
imp 3155 89
= 3152 5
imp 3157 89
all 3158
imp 3159 89
imp 108 3160
imp 3156 3161
all 3162
s 128
spec 125 3115 416
spec 3163 3164 3165
spec 3149 42 3166
= 3115 3164
= 3092 1
imp 3169 3112
spec 110 3115 416
spec 3170 3164 3171
+ 51 1650
= 1 3127
= 3127 1
+ 1650 51
+ 258 51
= 3177 1
+ 1 1614
spec 2187 127 2189
+ 1 1654
+ 5 2373
= 3182 8
refl 3181
law 3184
subst 3183 1654 1614 2379 3185
+ 258 1
= 3187 2366
spec 22 127 2272
spec 3188 51 3189
subst 3178 3181 3179 3186 3190
subst 3178 3179 3173 3180 3191
= 1 3177
+ 1650 0
s 3194
+ 258 0
s 3196
= 3197 185
add0 1650
law 3199
refl 3195
law 3201
subst 3198 3194 1650 3200 3202
addS 1650 0
law 3204
subst 3178 3195 3115 3203 3205
refl 3176
law 3207
subst 3193 3176 3115 3206 3208
= 3127 185
spec 2377 1 2378
refl 3164
law 3212
subst 3210 128 1650 3211 3213
subst 3175 3115 3176 3209 3214
subst 3175 3176 3173 3192 3215
subst 3174 3164 3173 3216 3213
subst 3169 3176 3173 3192 3209
subst 3169 3173 3164 3217 3218
mp 3168 3172 3219
mp 3136 3167 3220
= 159 268
imp 3222 89
all 3223
imp 3224 89
= 3128 135
imp 3226 89
all 3227
imp 3228 89
= 3143 133
imp 3230 89
all 3231
imp 3232 89
= 134 5
imp 3234 89
all 3235
imp 3236 89
imp 3237 3147
imp 3233 3238
+ 471 112
s 3240
+ 3241 1
= 3242 17
imp 3243 89
all 3244
imp 3245 89
= 3242 5
imp 3247 89
all 3248
imp 3249 89
imp 108 3250
imp 3246 3251
all 3252
spec 125 3164 416
spec 3253 25 3254
spec 3239 42 3255
= 757 112
imp 3257 89
all 3258
imp 3259 89
= 1358 127
imp 3261 89
all 3262
imp 3263 89
= 3143 2533
imp 3265 89
all 3266
imp 3267 89
imp 108 3268
imp 3264 3269
= 1711 247
imp 3271 89
all 3272
imp 3273 89
+ 471 17
s 3275
+ 3276 1
= 3277 2332
imp 3278 89
all 3279
imp 3280 89
imp 108 3281
imp 3274 3282
all 3283
s 521
+ 3285 1
= 3286 112
imp 3287 89
all 3288
imp 3289 89
+ 521 17
s 3291
+ 3292 1
= 3293 135
imp 3294 89
all 3295
imp 3296 89
imp 108 3297
imp 3290 3298
all 3299
all 3300
spec 241 127 416
spec 3301 17 3302
spec 3284 1 3303
spec 3270 1 3304
= 757 249
imp 3306 89
all 3307
imp 3308 89
= 1358 422
imp 3310 89
all 3311
imp 3312 89
imp 2963 2973
imp 3313 3314
= 1711 17
imp 3316 89
all 3317
imp 3318 89
= 1711 5
imp 3320 89
all 3321
imp 3322 89
imp 108 3323
imp 3319 3324
all 3325
spec 125 225 416
spec 3326 2977 3327
spec 3315 17 3328
= 441 248
imp 3330 89
all 3331
imp 3332 89
= 1358 6
imp 3334 89
all 3335
imp 3336 89
imp 2943 3337
spec 175 127 416
spec 3338 967 3339
* 320 5
= 492 3341
imp 3342 89
all 3343
imp 3344 89
imp 217 3345
spec 223 127 416
spec 3346 112 3347
mp 246 3348 416
mp 3333 3340 3349
mp 3309 3329 3350
mp 254 3351 416
mp 3260 3305 3352
mp 92 3353 1381
mp 3229 3256 3354
= 135 1
imp 3356 3237
spec 110 25 416
spec 3357 42 3358
+ 1 112
= 113 3360
spec 15 17 416
spec 3361 1 3362
mp 2831 3359 3363
mp 3225 3355 3364
mp 3132 3221 3365
mp 3097 3126 3366
mp 272 416 3367
s 263
+ 3369 1
= 3370 273
imp 3371 89
all 3372
imp 3373 89
= 7 3369
imp 3375 89
all 3376
imp 3377 89
s 436
= 169 3379
imp 3380 89
all 3381
imp 3382 89
+ 3379 1
= 3384 5
imp 3385 89
all 3386
imp 3387 89
imp 3388 204
imp 3383 3389
+ 5 17
imp 108 2802
imp 315 3392
all 3393
s 446
spec 125 185 416
spec 3394 3395 3396
spec 3390 3391 3397
spec 175 1 416
spec 174 446 3399
mp 267 3400 416
mp 3378 3398 3401
s 1996
+ 3403 1
= 3404 273
imp 3405 89
all 3406
imp 3407 89
= 3370 3403
imp 3409 89
all 3410
imp 3411 89
= 3384 1976
imp 3413 89
all 3414
imp 3415 89
= 1977 5
imp 3417 89
all 3418
imp 3419 89
imp 3420 3388
imp 3416 3421
+ 127 471
s 3423
+ 3424 1
= 3425 17
imp 3426 89
all 3427
imp 3428 89
= 3425 5
imp 3430 89
all 3431
imp 3432 89
imp 108 3433
imp 3429 3434
all 3435
s 2533
spec 125 3395 416
spec 3436 3437 3438
spec 3422 3391 3439
= 3395 3437
= 3369 1
imp 3442 3388
spec 110 3395 416
spec 3443 3437 3444
+ 51 446
= 1 3403
= 3403 1
+ 446 51
+ 263 51
= 3450 1
+ 5 1614
spec 2201 127 2207
+ 5 1654
+ 17 2373
= 3455 25
refl 3454
law 3457
subst 3456 1654 1614 2379 3458
+ 263 1
+ 17 441
= 3460 3461
spec 2260 127 2261
spec 3462 51 3463
subst 3451 3454 3452 3459 3464
subst 3451 3452 3446 3453 3465
= 1 3450
+ 446 0
s 3468
+ 263 0
s 3470
= 3471 185
add0 446
law 3473
refl 3469
law 3475
subst 3472 3468 446 3474 3476
addS 446 0
law 3478
subst 3451 3469 3395 3477 3479
refl 3449
law 3481
subst 3467 3449 3395 3480 3482
= 3403 185
spec 2377 5 2378
refl 3437
law 3486
subst 3484 2533 446 3485 3487
subst 3448 3395 3449 3483 3488
subst 3448 3449 3446 3466 3489
subst 3447 3437 3446 3490 3487
subst 3442 3449 3446 3466 3483
subst 3442 3446 3437 3491 3492
mp 3441 3445 3493
mp 3412 3440 3494
+ 2530 1
= 3496 273
imp 3497 89
all 3498
imp 3499 89
= 3404 2530
imp 3501 89
all 3502
imp 3503 89
= 1977 1994
imp 3505 89
all 3506
imp 3507 89
+ 1994 1
= 3509 5
imp 3510 89
all 3511
imp 3512 89
imp 3513 3420
imp 3508 3514
= 1984 17
imp 3516 89
all 3517
imp 3518 89
= 1984 5
imp 3520 89
all 3521
imp 3522 89
imp 108 3523
imp 3519 3524
all 3525
spec 125 3437 416
spec 3526 18 3527
spec 3515 3391 3528
= 25 17
imp 3530 89
all 3531
imp 3532 89
= 1977 2533
imp 3534 89
all 3535
imp 3536 89
imp 121 3537
imp 3264 3538
spec 3284 5 3303
spec 3539 5 3540
mp 3260 3541 3352
spec 92 5 416
mp 3533 3542 3543
mp 3504 3529 3544
= 18 3391
= 2530 1
imp 3547 3513
spec 110 18 416
spec 3548 3391 3549
spec 3361 5 3362
mp 3546 3550 3551
mp 3500 3545 3552
mp 3408 3495 3553
mp 3374 3402 3554
mp 277 3368 3555
intro 3556
mp 280 3091 3557
intro 3558
intro 3559
intro 3560
intro 3561
intro 3562
intro 3563
gen 3564
gen 3565
gen 3566
gen 3567
gen 3568
mp 293 2916 3569
intro 3570
+ 225 17
+ 3572 1
= 3573 135
imp 3574 89
all 3575
imp 3576 89
= 232 3572
imp 3578 89
all 3579
imp 3580 89
+ 247 112
s 3582
+ 3583 1
+ 756 112
= 3584 3585
imp 3586 89
all 3587
imp 3588 89
+ 3585 1
= 3590 5
imp 3591 89
all 3592
imp 3593 89
= 3584 5
imp 3595 89
all 3596
imp 3597 89
imp 3594 3598
imp 3589 3599
+ 320 127
s 3601
+ 3602 1
= 3603 17
imp 3604 89
all 3605
imp 3606 89
= 3603 5
imp 3608 89
all 3609
imp 3610 89
imp 108 3611
imp 3607 3612
all 3613
+ 310 5
s 135
spec 125 3616 416
spec 3614 3615 3617
spec 3600 25 3618
= 3616 3615
= 231 1
imp 3621 3598
spec 110 3616 416
spec 3622 3615 3623
= 1 3572
= 226 3164
spec 11 112 416
spec 3626 5 3627
refl 3615
law 3629
subst 3625 3615 3616 3628 3630
mp 3620 3624 3631
mp 3581 3619 3632
= 3590 2533
imp 3634 89
all 3635
imp 3636 89
imp 121 3637
imp 1345 3638
+ 1357 17
+ 3640 1
= 3641 2332
imp 3642 89
all 3643
imp 3644 89
imp 108 3645
imp 1700 3646
all 3647
+ 1710 17
+ 3649 1
= 3650 135
imp 3651 89
all 3652
imp 3653 89
imp 108 3654
imp 1715 3655
all 3656
all 3657
spec 144 310 416
spec 3658 17 3659
spec 3648 5 3660
spec 3639 1 3661
mp 230 3662 416
mp 108 3663 416
mp 3577 3633 3664
intro 3665
intro 3666
gen 3667
gen 3668
gen 3669
gen 3670
mp 242 3571 3671
intro 3672
* 17 51
+ 3674 1
= 3675 69
imp 3676 89
all 3677
imp 3678 89
= 25 3674
imp 3680 89
all 3681
imp 3682 89
* 112 51
= 113 3684
imp 3685 89
all 3686
imp 3687 89
+ 3684 1
= 3689 5
imp 3690 89
all 3691
imp 3692 89
imp 3693 121
imp 3688 3694
* 5 51
spec 1781 3696 1782
spec 3695 59 3697
= 5 3696
spec 2754 3696 2755
= 1 3674
spec 53 5 416
refl 3696
law 3703
subst 3701 3696 5 3702 3704
mp 3699 3700 3705
mp 3683 3698 3706
= 3689 148
imp 3708 89
all 3709
imp 3710 89
imp 217 3711
imp 1260 3712
= 147 747
imp 3714 89
all 3715
imp 3716 89
imp 108 3717
imp 2995 3718
all 3719
spec 2728 5 2729
spec 3720 51 3721
spec 3713 1 3722
mp 3533 3723 3543
mp 217 3724 416
mp 3679 3707 3725
intro 3726
gen 3727
gen 3728
mp 224 3673 3729
intro 3730
= 169 17
imp 3732 89
all 3733
imp 3734 89
spec 181 5 416
spec 2878 1 2879
spec 3393 5 3737
imp 1754 89
imp 3739 2802
imp 121 3740
spec 207 5 416
spec 3741 1 3742
mp 108 3743 416
mp 200 3744 416
mp 204 3738 3745
mp 196 3746 416
mp 3735 3736 3747
intro 3748
dne 3749
intro 3750
intro 3751
gen 3752
gen 3753
mp 212 3731 3754
intro 3755
spec 190 1 416
mp 184 3757 416
spec 228 1 416
+ 225 5
= 3760 1
= 1 112
= 1 133
refl 135
law 3764
subst 3763 135 17 416 3765
refl 17
law 3767
subst 3762 17 135 3766 3768
= 3760 128
= 1 17
refl 5
law 3772
subst 3771 5 185 416 3773
+ 51 3360
+ 112 185
+ 127 6
= 1 3777
= 3777 1
+ 112 213
+ 127 1638
= 3781 1
+ 51 113
+ 51 2533
= 3784 213
spec 1651 1 1652
refl 3783
law 3787
subst 3785 113 3360 3786 3788
spec 2364 1 2370
subst 3782 3783 3775 3789 3790
= 3777 128
refl 3776
law 3793
subst 3792 185 213 2906 3794
subst 3779 3780 3775 3791 3795
subst 3778 3776 3775 3796 3794
+ 1612 1
+ 1614 5
= 3799 1
+ 1614 1
= 3801 2363
spec 2599 112 2600
spec 3802 1 3803
subst 3800 3783 3775 3789 3804
= 3760 13
refl 311
law 3807
subst 3806 310 1612 1673 3808
subst 3761 3798 3775 3805 3809
subst 3761 3775 3776 3797 3810
subst 3770 185 5 3774 3811
subst 3761 135 17 3769 3812
mp 312 3759 3813
intro 3814
mp 230 416 3815
intro 3816
gen 3817
mp 188 3758 3818
intro 3819
dne 3820
mp 315 416 3821
intro 3822
= 112 1
= 112 113
subst 2745 1 0 416 2758
= 1 1657
add0 17
law 3828
refl 2837
law 3830
subst 3827 2837 17 3829 3831
subst 3825 0 1 3826 3832
subst 3824 25 5 416 3833
mp 37 416 3834
intro 3835
dne 3836
mp 315 416 3837
intro 3838
mp 184 3823 3839
intro 3840
dne 3841
mp 315 416 3842
intro 3843
gen 3844
mp 107 416 3845
intro 3846
dne 3847
intro 3848
intro 3849
gen 3850
gen 3851
mp 208 3756 3852
intro 3853
imp 204 89
= 8 168
imp 3856 89
all 3857
imp 3858 89
imp 3855 3859
all 3860
imp 198 3861
all 3862
imp 97 89
= 8 0
imp 3865 89
all 3866
imp 3867 89
imp 3864 3868
all 3869
ind 198
spec 97 1 416
mp 97 416 3872
intro 3873
dne 3874
intro 3875
gen 3876
mp 3870 3871 3877
= 25 310
imp 3879 89
all 3880
imp 3881 89
= 8 225
imp 3883 89
all 3884
imp 3885 89
spec 174 17 3399
imp 1268 89
= 8 127
imp 3889 89
all 3890
imp 3891 89
imp 3888 3892
spec 3893 1 416
= 226 6
imp 3895 89
all 3896
imp 3897 89
imp 1268 3898
spec 175 17 416
spec 3899 1 3900
mp 121 3901 416
subst 2875 185 5 3774 3902
mp 315 416 3903
intro 3904
mp 2660 3894 3905
mp 1753 3887 3906
subst 3886 185 5 3774 3907
mp 3882 416 3908
intro 3909
gen 3910
mp 188 3758 3911
intro 3912
dne 3913
mp 3859 416 3914
intro 3915
= 8 310
imp 3917 89
all 3918
imp 3919 89
spec 97 6 416
subst 3920 0 1 3826 3921
mp 3859 416 3922
intro 3923
mp 184 3916 3924
intro 3925
dne 3926
intro 3927
gen 3928
intro 3929
gen 3930
mp 3863 3878 3931
mp 199 3854 3932
intro 3933
= 185 0
imp 3935 89
= 6 185
imp 3937 89
all 3938
imp 3939 89
imp 3936 3940
imp 190 3941
all 3942
= 0 0
imp 3944 89
= 0 185
imp 3946 89
all 3947
imp 3948 89
imp 3945 3949
ind 190
mp 3944 416 3058
intro 3952
dne 3953
intro 3954
mp 3950 3951 3955
= 185 185
spec 3938 1 416
refl 185
law 3959
mp 3957 3958 3960
intro 3961
intro 3962
intro 3963
gen 3964
mp 3943 3956 3965
mp 191 3934 3966
intro 3967
nz 1
law 3969
+ 5 185
= 3971 2835
+ 1 6
= 3973 1861
= 6 0
imp 3974 3975
+ 1 168
= 3977 13
= 168 5
imp 3978 3979
all 3980
spec 46 185 416
spec 3981 0 3982
spec 3976 5 3983
+ 17 6
= 3985 1
+ 168 5
= 3987 1
= 1 2837
refl 2835
law 3990
subst 3989 2835 5 2841 3991
subst 3988 5 2835 3992 416
+ 51 13
= 1 3987
+ 51 17
+ 3996 5
= 3997 1
+ 51 18
= 3999 213
spec 2831 1 2832
refl 2186
law 4002
subst 4000 8 13 4001 4003
+ 3996 1
= 4005 2200
spec 2599 5 2600
spec 4006 1 4007
subst 3998 2186 3994 4004 4008
= 3987 13
refl 7
law 4011
subst 4010 6 1638 2851 4012
subst 3988 2597 3994 4009 4013
subst 3995 7 3994 4014 4012
+ 17 1638
= 4016 1
spec 2201 1 2207
subst 4017 2186 3994 4004 4018
= 3985 25
refl 3971
law 4021
subst 4020 185 213 2906 4022
subst 3986 2185 3994 4019 4023
subst 3986 3994 7 4015 4024
subst 3986 7 2835 3993 4025
mp 3972 3984 4026
mp 3935 3970 4027
mp 89 416 4028
intro 4029
gen 4030
mp 179 416 4031
intro 4032
dne 4033
intro 4034
gen 4035
mp 182 3968 4036
intro 4037
spec 2863 1 416
= 3615 185
= 1 135
refl 25
law 4042
subst 4041 25 5 416 4043
subst 3771 5 25 4044 3773
= 3615 1
+ 51 42
s 25
= 1 3616
= 3616 1
+ 42 51
+ 268 51
= 4052 1
+ 1 3996
spec 2187 17 2189
+ 1 2769
+ 5 1649
= 4057 8
spec 3361 51 3362
refl 4056
law 4060
subst 4058 2769 3996 4059 4061
+ 268 1
= 4063 2203
spec 22 17 2272
spec 4064 51 4065
subst 4053 4056 4054 4062 4066
subst 4053 4054 4047 4055 4067
s 42
= 1 4052
+ 42 0
s 4071
+ 268 0
s 4073
= 4074 185
add0 42
law 4076
refl 4072
law 4078
subst 4075 4071 42 4077 4079
addS 42 0
law 4081
subst 4053 4072 4069 4080 4082
refl 4051
law 4084
subst 4070 4051 4069 4083 4085
= 3616 185
refl 4048
law 4088
subst 4087 25 42 3363 4089
subst 4050 4069 4051 4086 4090
subst 4050 4051 4047 4068 4091
subst 4049 4048 4047 4092 4089
+ 1612 5
= 4094 1
+ 51 135
= 4096 213
refl 2200
law 4098
subst 4097 25 42 3363 4099
= 3798 3783
spec 2599 17 2600
spec 4101 1 4102
subst 4095 2200 4047 4100 4103
= 3615 13
= 310 1
= 1 1649
= 1649 1
= 1658 185
refl 2838
law 4110
subst 4109 2837 17 3829 4111
addS 17 0
law 4113
subst 4108 2838 168 4112 4114
refl 2769
law 4116
subst 4107 2769 168 4115 4117
subst 4106 2769 3996 4059 4118
refl 169
law 4120
subst 4105 168 3996 4119 4121
subst 4046 4005 4047 4104 4122
subst 4046 4047 4048 4093 4123
subst 4040 25 5 4045 4124
mp 170 4039 4125
intro 4126
mp 2865 416 4127
intro 4128
gen 4129
mp 107 416 4130
intro 4131
dne 4132
intro 4133
gen 4134
gen 4135
mp 176 4038 4136
intro 4137
spec 130 1 416
+ 113 5
= 4140 18
= 2776 113
= 2533 112
imp 4142 4143
+ 1996 1
= 4145 8
= 1996 5
imp 4146 4147
all 4148
spec 40 113 416
spec 4149 17 4150
spec 4144 5 4151
+ 2533 17
= 4153 1
+ 1 268
+ 133 5
= 1 4156
= 4156 1
+ 17 127
+ 4159 5
= 4160 1
+ 5 3360
spec 32 112 2420
+ 17 2533
= 4164 25
refl 2203
law 4166
subst 4165 113 3360 3786 4167
+ 4159 1
+ 17 128
= 4169 4170
spec 2260 112 2261
spec 4171 1 4172
subst 4161 2203 4162 4168 4173
subst 4161 4162 4155 4163 4174
= 4156 13
spec 1651 5 1652
refl 159
law 4178
subst 4176 135 268 4177 4179
subst 4158 4063 4155 4175 4180
subst 4157 159 4155 4181 4179
+ 3360 5
+ 446 17
= 4184 1
+ 1 135
+ 5 133
= 4187 8
refl 4186
law 4189
subst 4188 135 268 4177 4190
+ 446 1
+ 5 128
= 4192 4193
spec 22 112 2272
spec 4194 5 4195
subst 4185 4186 4155 4191 4196
= 4153 42
refl 4140
law 4199
subst 4198 113 3360 3786 4200
subst 4154 4183 4155 4197 4201
subst 4154 4155 159 4182 4202
subst 4154 159 18 416 4203
mp 4141 4152 4204
mp 114 4139 4205
intro 4206
mp 132 416 4207
intro 4208
gen 4209
mp 162 416 4210
intro 4211
dne 4212
intro 4213
gen 4214
gen 4215
gen 4216
mp 167 4138 4217
intro 4218
= 1553 146
imp 4220 89
all 4221
imp 4222 89
= 1565 790
imp 4224 89
all 4225
imp 4226 89
+ 918 1007
+ 790 4228
= 4229 146
spec 4225 4228 416
+ 392 64
+ 810 4232
= 4233 1094
= 1 247
= 1 3137
refl 2332
law 4237
subst 4236 2332 127 416 4238
refl 127
law 4240
subst 4235 127 2332 4239 4241
* 3137 5
+ 392 4243
+ 810 4244
* 3137 1
= 4245 4246
= 1 2533
refl 113
law 4249
subst 4248 113 17 416 4250
subst 3762 17 113 4251 3768
= 4245 1
+ 918 793
+ 1057 4254
+ 64 4255
* 2332 113
* 3137 2533
= 1 4258
= 4258 1
* 258 3360
* 3102 446
= 4262 1
+ 64 918
+ 1057 793
+ 4264 4265
+ 1171 392
* 5 320
+ 4268 902
+ 4267 4269
= 4270 1
+ 918 4265
+ 64 4272
+ 392 4269
+ 1171 4274
+ 1171 1
= 4275 4276
+ 4268 1
+ 392 4278
+ 4268 1233
= 4279 4280
spec 2224 1057 2225
spec 4281 793 4282
refl 4273
law 4284
subst 4277 4272 4255 4283 4285
+ 4267 1
+ 1171 1233
= 4287 4288
+ 1004 5
+ 4290 1
+ 1004 8
= 4291 4292
all 4293
spec 23 64 416
spec 4294 918 4295
spec 4289 4265 4296
subst 4271 4273 4256 4286 4297
* 5 3360
* 247 3360
+ 4299 4300
* 17 446
* 320 446
+ 4302 4303
= 4304 1
+ 4264 4300
+ 4267 4303
= 4307 4287
= 4303 1
+ 1070 790
+ 3341 810
= 4311 1
+ 1057 790
+ 4268 810
= 4314 4278
* 320 1
* 1 320
= 4316 4317
spec 66 247 416
spec 4318 112 4319
refl 4313
law 4321
subst 4315 790 793 4320 4322
+ 1 810
= 4311 4324
spec 4318 1 4319
refl 4310
law 4327
subst 4325 1070 1057 4326 4328
subst 4312 4313 4265 4323 4329
* 320 8
+ 3341 4316
= 4331 4332
* 471 8
* 471 5
* 471 1
+ 4335 4336
= 4334 4337
all 4338
spec 74 247 416
spec 4339 1 4340
spec 4333 112 4341
subst 4309 4310 4265 4330 4342
refl 4306
law 4344
subst 4308 4300 4265 4343 4345
+ 1 4303
= 4304 4347
= 4302 1
+ 59 918
+ 69 392
= 4351 1469
refl 4350
law 4353
subst 4352 59 64 1181 4354
* 112 8
+ 148 1031
= 4356 4357
all 4358
spec 74 5 416
spec 4359 1 4360
spec 72 112 4361
subst 4349 4350 4264 4355 4362
refl 4301
law 4364
subst 4348 4299 4264 4363 4365
subst 4305 4306 4266 4346 4366
* 3102 1
+ 70 4316
= 4368 4369
* 135 1
+ 1031 59
= 4371 4372
all 4373
spec 80 5 416
spec 4374 247 4375
spec 4370 3360 4376
subst 4263 4301 4266 4367 4377
subst 4263 4266 4256 4298 4378
* 258 113
* 3102 2533
= 4381 4368
refl 4380
law 4383
subst 4382 113 3360 3786 4384
* 1 2533
= 4258 4386
+ 1 320
= 492 4388
spec 15 247 416
spec 4389 5 4390
refl 4257
law 4392
subst 4387 2332 258 4391 4393
subst 4260 4380 4261 4385 4394
subst 4260 4261 4256 4379 4395
subst 4259 4257 4256 4396 4393
+ 1057 918
+ 64 4398
+ 793 4399
+ 4268 392
+ 1171 4401
+ 902 4402
= 4403 1
+ 793 4398
+ 64 4405
+ 902 4401
+ 1171 4407
= 4408 4276
= 4407 1
+ 793 918
+ 1057 4411
+ 902 392
+ 4268 4413
= 4414 4278
+ 902 1
+ 1 902
= 4416 4417
spec 15 793 416
spec 4418 918 4419
refl 4412
law 4421
subst 4415 4411 4254 4420 4422
+ 902 4278
+ 4268 4416
= 4424 4425
* 247 471
+ 4427 8
+ 4427 1
+ 5 4429
= 4428 4430
all 4431
spec 34 793 416
spec 4432 1057 4433
spec 4426 918 4434
subst 4410 4412 4255 4423 4435
refl 4406
law 4437
subst 4409 4405 4255 4436 4438
+ 902 4276
+ 1171 4416
= 4440 4441
spec 4432 64 4433
spec 4442 4398 4443
subst 4404 4406 4256 4439 4444
+ 918 2333
+ 793 4446
+ 902 4244
= 4448 4416
= 4244 1
+ 64 1057
+ 918 4451
+ 1171 4268
+ 392 4453
= 4454 1
+ 918 1057
+ 64 4456
+ 392 4268
+ 1171 4458
= 4459 4276
spec 1470 1057 1471
refl 4457
law 4462
subst 4460 4456 4398 4461 4463
+ 392 4276
= 4465 4288
spec 2224 64 2225
spec 4466 1057 4467
subst 4455 4457 4399 4464 4468
= 4244 1233
= 4243 1
* 258 1
* 3102 5
= 4473 1
+ 59 1070
+ 69 3341
= 4476 1
+ 64 1070
+ 1171 3341
= 4479 4276
refl 4478
law 4481
subst 4480 1070 1057 4326 4482
+ 1 3341
= 4476 4484
refl 4475
law 4486
subst 4485 59 64 1181 4487
subst 4477 4478 4451 4483 4488
spec 4370 1 4376
subst 4474 4475 4451 4489 4490
= 4243 64
refl 2333
law 4493
subst 4492 2332 258 4391 4494
subst 4471 4472 4451 4491 4495
refl 4446
law 4497
subst 4470 2333 4451 4496 4498
subst 4450 4452 4399 4469 4499
refl 4447
law 4501
subst 4449 4446 4399 4500 4502
+ 1 4244
= 4245 4504
+ 790 4446
refl 4506
law 4507
subst 4505 790 793 4320 4508
subst 4253 4447 4400 4503 4509
subst 4253 4400 4256 4445 4510
subst 4253 4256 4257 4397 4511
subst 4247 113 17 4252 4512
subst 4234 2332 127 4242 4513
mp 4230 4231 4514
intro 4515
mp 4227 416 4516
intro 4517
gen 4518
mp 116 416 4519
intro 4520
dne 4521
mp 4223 416 4522
intro 4523
gen 4524
mp 131 416 4525
intro 4526
dne 4527
intro 4528
intro 4529
gen 4530
gen 4531
gen 4532
gen 4533
mp 158 4219 4534
intro 4535
+ 3582 1
= 4537 133
imp 4538 89
all 4539
imp 4540 89
+ 3601 1
= 4542 3582
imp 4543 89
all 4544
imp 4545 89
+ 3582 8
= 4547 133
spec 4544 8 416
+ 3601 18
= 4550 3360
+ 3137 1
= 4550 4552
= 4550 1
+ 112 247
+ 5 4555
+ 1 4556
+ 2332 113
+ 3137 2533
= 1 4559
= 4559 1
+ 258 3360
+ 3102 446
= 4563 1
+ 1 4555
+ 5 4565
spec 32 4555 2420
+ 247 3360
+ 5 4568
+ 320 446
+ 17 4570
= 4571 25
= 4570 1
+ 1 3582
+ 5 3601
= 4575 8
spec 4389 112 4390
refl 4574
law 4578
subst 4576 3582 4555 4577 4579
+ 320 8
+ 5 492
= 4581 4582
+ 471 8
+ 5 542
= 4584 4585
all 4586
spec 34 247 416
spec 4587 1 4588
spec 4583 112 4589
subst 4573 4574 4565 4580 4590
refl 4569
law 4592
subst 4572 4568 4565 4591 4593
+ 3102 1
+ 17 492
= 4595 4596
spec 2260 247 2261
spec 4597 3360 4598
subst 4564 4569 4566 4594 4599
subst 4564 4566 4557 4567 4600
+ 258 113
+ 3102 2533
= 4603 4595
refl 4602
law 4605
subst 4604 113 3360 3786 4606
+ 1 2533
= 4559 4608
refl 4558
law 4610
subst 4609 2332 258 4391 4611
subst 4561 4602 4562 4607 4612
subst 4561 4562 4557 4601 4613
subst 4560 4558 4557 4614 4611
+ 4555 13
+ 127 320
+ 4617 3391
= 4618 1
+ 1 258
+ 112 4620
+ 5 3102
+ 127 4622
= 4623 1
+ 112 258
+ 1 4625
+ 127 3102
+ 5 4627
= 4628 8
+ 127 25
= 4630 4170
spec 2368 5 2369
spec 4631 247 4632
refl 4626
law 4634
subst 4629 4625 4556 4633 4635
+ 127 8
= 4637 4193
spec 2368 1 2369
spec 4638 258 4639
subst 4624 4626 4557 4636 4640
+ 247 13
+ 112 4642
+ 320 3391
+ 127 4644
= 4645 128
= 4644 1
+ 1 2332
+ 5 3137
= 4649 8
refl 4648
law 4651
subst 4650 2332 258 4391 4652
spec 4583 5 4589
subst 4647 4648 4620 4653 4654
refl 4643
law 4656
subst 4646 4642 4620 4655 4657
+ 4617 1
+ 127 492
= 4659 4660
spec 2388 247 2389
spec 4661 13 4662
subst 4619 4643 4621 4658 4663
subst 4619 4621 4557 4641 4664
+ 4555 8
+ 4617 18
= 4667 4659
refl 4666
law 4669
subst 4668 8 13 4001 4670
+ 1 18
= 4550 4672
refl 4547
law 4674
subst 4673 3582 4555 4577 4675
subst 4554 4666 4616 4671 4676
subst 4554 4616 4557 4665 4677
subst 4554 4557 4558 4615 4678
subst 4553 113 17 4252 4679
subst 4551 2332 127 4242 4680
mp 4548 4549 4681
intro 4682
mp 4546 416 4683
intro 4684
gen 4685
mp 116 416 4686
intro 4687
dne 4688
mp 4541 416 4689
intro 4690
gen 4691
mp 131 416 4692
intro 4693
dne 4694
intro 4695
intro 4696
gen 4697
gen 4698
gen 4699
gen 4700
mp 145 4536 4701
intro 4702
= 4637 17
spec 2717 8 416
+ 247 18
= 4706 1
= 4706 13
= 1 127
= 1 1996
refl 2533
law 4711
subst 4710 2533 112 416 4712
subst 4709 112 2533 4713 3010
+ 1 446
+ 1996 5
= 1 4716
= 4716 1
+ 263 5
= 4719 1
+ 5 1650
spec 32 127 2420
+ 17 2332
= 4723 25
refl 4193
law 4725
subst 4724 128 1650 3211 4726
spec 3462 1 3463
subst 4720 4193 4721 4727 4728
subst 4720 4721 4715 4722 4729
= 4716 13
refl 2776
law 4732
subst 4731 2533 446 3485 4733
subst 4718 4192 4715 4730 4734
subst 4717 2776 4715 4735 4733
+ 127 13
+ 247 3391
= 4738 1
+ 5 1996
= 4740 8
refl 4608
law 4742
subst 4741 2533 446 3485 4743
all 4583
spec 34 127 416
spec 4745 1 4746
spec 2367 5 4747
subst 4739 4608 4715 4744 4748
= 4706 441
refl 4637
law 4751
subst 4750 8 13 4001 4752
subst 4707 4737 4715 4749 4753
subst 4707 4715 2776 4736 4754
subst 4708 2533 112 4714 4755
subst 4707 113 17 4252 4756
mp 4704 4705 4757
intro 4758
mp 2719 416 4759
intro 4760
gen 4761
mp 116 416 4762
intro 4763
dne 4764
mp 1778 416 4765
intro 4766
gen 4767
mp 116 416 4768
intro 4769
dne 4770
intro 4771
intro 4772
gen 4773
gen 4774
gen 4775
mp 126 4703 4776
intro 4777
= 2835 1
spec 106 0 416
= 2837 1
subst 4781 5 1 416 2841
mp 4779 4780 4782
intro 4783
intro 4784
gen 4785
gen 4786
mp 111 4778 4787
intro 4788
= 1473 185
spec 100 51 416
= 1 6
subst 4792 185 213 2906 3960
subst 2894 213 185 4793 2890
mp 4790 4791 4794
intro 4795
gen 4796
mp 103 4789 4797
intro 4798
spec 95 1 416
spec 3 1 416
mp 3 4800 4801
intro 4802
gen 4803
mp 98 4799 4804
intro 4805
= 1861 1
spec 90 0 416
mp 4807 4808 2898
intro 4809
gen 4810
mp 93 4806 4811
intro 4812
* 69 185
* 5 185
* 17 4815
= 4814 4816
imp 84 4817
all 4818
* 59 0
* 1 0
* 5 4821
= 4820 4822
ind 84
* 69 0
= 4825 1
* 5 0
* 17 0
= 4828 70
= 1 4827
mul0 1
law 4831
refl 4821
law 4833
subst 4830 4821 0 4832 4834
refl 4827
law 4836
subst 4829 0 4821 4835 4837
= 1 4828
mul0 5
law 4840
subst 4839 4827 0 4841 4837
subst 3049 4827 4822 4838 4842
mul0 59
law 4844
subst 4826 0 4822 4843 4845
mp 4823 4824 4846
* 1017 6
= 4848 1
+ 82 69
* 1017 5
+ 4851 1017
= 4852 1
+ 83 69
* 112 69
+ 4855 1017
= 4856 1
+ 59 5
* 17 4858
+ 69 17
* 112 4860
= 4861 1031
* 17 6
= 1 4863
mulS 5 1
law 4865
refl 4815
law 4867
subst 4864 4815 4858 4866 4868
refl 4859
law 4870
subst 4862 4858 4815 4869 4871
= 1 4861
* 112 1759
+ 4855 1031
= 4874 4875
* 127 8
+ 747 1007
= 4877 4878
all 4879
spec 74 17 416
spec 4880 59 4881
spec 4876 5 4882
subst 4873 4859 4854 4883 4871
subst 4857 4859 4816 4872 4884
+ 1 1017
= 4852 4886
refl 4850
law 4888
subst 4887 82 83 416 4889
subst 4853 4854 4816 4885 4890
mulS 69 1
law 4892
subst 4849 4850 4816 4891 4893
intro 4894
gen 4895
mp 4819 4847 4896
gen 4897
gen 4898
mp 87 4813 4899
intro 4900
* 2530 5
= 4902 1
* 1 18
* 5 2530
= 4905 1
+ 1178 64
+ 918 1171
= 4908 1
+ 70 64
+ 148 1171
+ 148 1
= 4911 4912
spec 66 1 416
spec 65 5 4914
refl 4910
law 4916
subst 4913 64 59 4915 4917
+ 1 1171
= 4908 4919
spec 65 17 4914
refl 4907
law 4922
subst 4920 1178 70 4921 4923
subst 4909 4910 77 4918 4924
* 5 113
+ 918 59
= 4926 4927
spec 74 1 416
spec 73 17 4929
spec 4928 5 4930
subst 4906 4907 77 4925 4931
* 2530 1
* 1 2530
= 4933 4934
spec 66 18 416
spec 4935 1 4936
subst 4903 4904 77 4932 4937
gen 4938
gen 4939
gen 4940
mp 81 4901 4941
intro 4942
* 17 3971
* 17 185
+ 69 4945
= 4944 4946
imp 72 4947
all 4948
* 5 1861
+ 59 4827
= 4950 4951
ind 72
* 17 2835
= 4954 1
= 1826 1759
subst 4956 0 4827 4842 1864
add0 59
law 4958
subst 1856 1848 59 4959 1864
subst 1852 1848 4951 4957 4960
= 4954 70
refl 4950
law 4963
subst 4962 1861 1 2898 4964
subst 4955 59 4951 4961 4965
mp 4952 4953 4966
* 112 3985
= 4968 1
* 17 9
s 18
* 112 4971
= 4972 1
+ 68 17
* 112 18
+ 4975 112
= 4976 1
+ 71 17
+ 1017 148
+ 4979 112
= 4980 1
+ 70 17
+ 69 4982
+ 148 112
+ 1017 4984
= 4985 1768
* 112 6
= 1 4987
mulS 17 1
law 4989
refl 4945
law 4991
subst 4988 4945 4982 4990 4992
refl 4983
law 4994
subst 4986 4982 4945 4993 4995
+ 4979 1
+ 1017 4912
= 4997 4998
+ 1922 1
+ 967 8
= 5000 5001
all 5002
spec 23 69 416
spec 5003 70 5004
spec 4999 17 5005
subst 4981 4983 4946 4996 5006
= 4976 3360
refl 4974
law 5009
subst 5008 68 71 416 5010
subst 4977 4978 4946 5007 5011
mulS 17 8
law 5013
subst 4973 4974 4946 5012 5014
= 4968 1031
addS 5 1
law 5017
refl 4944
law 5019
subst 5016 3971 9 5018 5020
subst 4969 4970 4946 5015 5021
intro 5022
gen 5023
mp 4949 4967 5024
gen 5025
gen 5026
mp 75 4943 5027
intro 5028
* 185 5
= 4815 5030
imp 65 5031
all 5032
= 4821 48
ind 65
= 4827 1
* 0 5
= 1 5037
spec 49 1 416
refl 48
law 5040
subst 5038 48 0 5039 5041
subst 5036 0 48 5042 4832
mp 5034 5035 5043
= 4863 1
= 4860 1
+ 64 5
* 6 17
= 1 5048
spec 62 1 416
spec 61 5 5050
refl 5030
law 5052
subst 5049 5030 5047 5051 5053
= 4860 42
refl 4858
law 5056
subst 5055 59 64 416 5057
subst 5046 5047 5030 5054 5058
subst 5045 4858 5030 5059 4866
intro 5060
gen 5061
mp 5033 5044 5062
gen 5063
mp 67 5029 5064
intro 5065
* 6 185
+ 4815 185
= 5067 5068
imp 61 5069
all 5070
* 185 0
+ 4821 0
= 5072 5073
ind 61
* 6 0
= 5076 1
+ 4827 0
= 1 5078
add0 4821
law 5080
refl 5073
law 5082
subst 5079 5073 4821 5081 5083
subst 3049 4821 5073 5084 4835
mul0 185
law 5086
subst 5077 0 5073 5085 5087
mp 5074 5075 5088
* 168 6
= 5090 1
+ 58 6
* 168 5
+ 5093 168
= 5094 1
+ 60 6
+ 69 5
+ 5097 168
= 5098 1
+ 60 5
s 5100
+ 5097 17
s 5102
= 5103 1
+ 4858 1
s 5105
+ 4860 5
s 5107
= 5108 1
+ 4858 185
+ 4860 6
= 5111 3973
refl 5110
law 5113
subst 5112 4858 4815 4869 5114
= 1 5111
addS 4858 1
law 5117
subst 5116 5110 5106 5118 5114
subst 5109 5110 5068 5115 5119
= 5103 185
+ 5097 1
+ 1759 5
= 5122 5123
+ 1909 1
+ 1768 5
= 5125 5126
all 5127
spec 29 59 416
spec 5128 1 5129
spec 5124 5 5130
refl 5101
law 5132
subst 5121 5100 5105 5131 5133
subst 5104 5106 5068 5120 5134
addS 60 5
law 5136
subst 5099 5101 5068 5135 5137
= 5094 3977
refl 5092
law 5140
subst 5139 58 60 416 5141
subst 5095 5096 5068 5138 5142
mulS 6 1
law 5144
subst 5091 5092 5068 5143 5145
intro 5146
gen 5147
mp 5071 5089 5148
gen 5149
mp 63 5066 5150
intro 5151
* 51 185
= 5153 185
imp 56 5154
all 5155
* 51 0
= 5157 0
ind 56
mul0 51
law 5160
mp 5158 5159 5161
* 51 6
= 5163 1
+ 55 51
+ 1617 51
= 5166 1
+ 55 0
s 5168
+ 1617 0
s 5170
= 5171 1
s 55
s 1617
= 5174 185
refl 5173
law 5176
subst 5175 55 1 416 5177
= 5171 185
add0 55
law 5180
refl 5169
law 5182
subst 5179 5168 55 5181 5183
subst 5172 5173 185 5178 5184
addS 55 0
law 5186
subst 5167 5169 185 5185 5187
mulS 51 1
law 5189
subst 5164 5165 185 5188 5190
intro 5191
gen 5192
mp 5156 5162 5193
mp 57 5152 5194
intro 5195
= 3696 1
+ 4821 1
+ 4827 5
= 5199 1
= 5199 13
refl 5198
law 5202
subst 5201 4821 0 4832 5203
subst 5200 2 1 4801 5204
mulS 1 0
law 5206
subst 5197 5198 1 5205 5207
gen 5208
mp 54 5196 5209
intro 5210
* 0 185
= 5212 0
imp 49 5213
all 5214
* 0 0
= 5216 0
ind 49
mul0 0
law 5219
mp 5217 5218 5220
* 0 6
= 5222 1
+ 48 0
+ 5037 0
= 5225 1
add0 48
law 5227
subst 5226 48 0 416 5228
mulS 0 1
law 5230
subst 5223 5224 0 5229 5231
intro 5232
gen 5233
mp 5215 5221 5234
mp 50 5211 5235
intro 5236
= 113 25
imp 5238 256
= 128 8
= 127 5
imp 5240 5241
all 5242
spec 40 17 416
spec 5243 5 5244
spec 5239 1 5245
= 268 1
spec 14 5 2889
subst 5247 13 8 5248 416
subst 3356 42 8 5249 3363
mp 36 5246 5250
intro 5251
gen 5252
gen 5253
gen 5254
mp 47 5237 5255
intro 5256
+ 17 185
= 5258 3971
imp 5259 37
imp 38 5260
all 5261
= 2835 1861
imp 5263 104
ind 38
subst 4781 1861 1 2898 416
subst 1754 2835 1 5266 3992
intro 5267
mp 5264 5265 5268
= 4048 9
inj 25 8
law 5271
+ 112 6
= 5273 1
subst 5274 3971 9 5018 416
= 1 5273
addS 17 1
law 5277
refl 5258
law 5279
subst 5276 5258 4048 5278 5280
subst 4050 5258 9 5275 5281
mp 5270 5272 5282
mp 36 416 5283
intro 5284
intro 5285
gen 5286
mp 5262 5269 5287
gen 5288
gen 5289
mp 41 5257 5290
intro 5291
+ 112 18
= 5293 1
+ 2530 5
= 5295 1
+ 3391 1
+ 273 1
+ 17 113
= 5298 5299
spec 2260 17 2261
spec 5300 1 5301
= 5295 13
refl 19
law 5304
subst 5303 18 3391 3551 5305
subst 5296 5297 31 5302 5306
= 1 5295
+ 112 25
= 3496 5309
= 2776 4637
all 5311
spec 23 17 416
spec 5312 5 5313
spec 5310 1 5314
subst 5308 19 20 5315 5305
subst 5294 19 31 5307 5316
gen 5317
gen 5318
gen 5319
mp 35 5292 5320
intro 5321
+ 17 13
+ 135 17
= 1 5324
spec 5312 1 5313
spec 2259 5 5326
refl 26
law 5328
subst 5325 26 5323 5327 5329
= 5293 113
refl 20
law 5332
subst 5331 8 13 4001 5333
subst 5294 5323 26 5330 5334
subst 5296 20 26 5335 5315
gen 5336
gen 5337
gen 5338
mp 30 5322 5339
intro 5340
+ 18 185
+ 17 3971
= 5342 5343
imp 21 5344
all 5345
+ 8 0
+ 5 1861
= 5347 5348
ind 21
+ 18 0
= 5351 1
= 18 25
= 1 2835
refl 1861
law 5355
subst 5354 1861 1 2898 5356
refl 8
law 5358
subst 5353 1 1861 5357 5359
add0 8
law 5361
subst 5352 8 5348 5360 5362
mp 5349 5350 5363
+ 2530 6
= 5365 1
s 19
s 5295
= 5368 1
s 20
s 5293
= 5371 1
+ 17 9
+ 112 4971
= 5374 113
= 1 3985
subst 5376 3971 9 5018 4022
refl 5373
law 5378
subst 5375 9 3971 5377 5379
= 1 5374
addS 17 8
law 5382
subst 5381 5373 5370 5383 5379
subst 5372 5373 5343 5380 5384
= 5368 185
refl 5367
law 5387
subst 5386 19 20 416 5388
subst 5369 5370 5343 5385 5389
addS 18 1
law 5391
subst 5366 5367 5343 5390 5392
intro 5393
gen 5394
mp 5346 5364 5395
gen 5396
gen 5397
mp 24 5341 5398
intro 5399
+ 185 5
= 3971 5401
imp 14 5402
all 5403
= 1861 2
ind 14
+ 0 5
= 1 5407
refl 2
law 5409
subst 5408 2 1 4801 5410
subst 4779 1 2 5411 2898
mp 5405 5406 5412
= 4971 1
s 13
+ 6 17
= 1 5416
spec 11 1 416
spec 10 5 5418
refl 5401
law 5420
subst 5417 5401 5415 5419 5421
= 4971 185
refl 9
law 5424
subst 5423 8 13 416 5425
subst 5414 5415 5401 5422 5426
subst 3986 9 5401 5427 5018
intro 5428
gen 5429
mp 5404 5413 5430
gen 5431
mp 16 5400 5432
intro 5433
+ 6 185
s 3971
= 5435 5436
imp 10 5437
all 5438
+ 185 0
= 5440 2895
ind 10
+ 6 0
= 5443 1
subst 3937 1 1861 5357 3960
add0 185
law 5446
subst 5444 185 2895 5445 5447
mp 5441 5442 5448
+ 168 6
= 5450 1
s 7
s 3987
= 5453 1
s 9
s 4971
= 5456 185
refl 5455
law 5458
subst 5457 9 3971 5377 5459
= 5453 185
refl 5452
law 5462
subst 5461 7 9 416 5463
subst 5454 5455 5436 5460 5464
addS 6 1
law 5466
subst 5451 5452 5436 5465 5467
intro 5468
gen 5469
mp 5439 5449 5470
gen 5471
mp 12 5434 5472
intro 5473
+ 0 185
= 5475 185
imp 3 5476
all 5477
+ 0 0
= 5479 0
ind 3
add0 0
law 5482
mp 5480 5481 5483
+ 0 6
= 5485 1
s 2
s 5407
= 5488 185
refl 5487
law 5490
subst 5489 2 1 416 5491
addS 0 1
law 5493
subst 5486 5487 185 5492 5494
intro 5495
gen 5496
mp 5478 5484 5497
mp 4 5474 5498"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (n0 * n1)) + n5) = n2) → False)) → False) → (((n0 = 0) → (n1 = n2)) → (((∀ n5 : Nat, (((n3 + n5) = (n4 + n0)) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = (n3 + n0)) → False)) → False) → ((((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n4 + n2)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n3 + n2)) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((n0 + n3) * n4)) + n6) = ((((n1 + n2) + (Nat.succ 0)) * n4) + n5)) → False)) → False) → ((∀ n6 : Nat, ((((n0 + n3) + n6) = ((n1 + n2) + (Nat.succ 0))) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((((n0 * n1) + (n0 * n1)) + n2) = 0) → False)) → False) → (n0 = 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n1 * n2)) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ ((n0 * n1) * n1)) + n5) = n4) → False)) → False) → ((((n0 * n2) * n1) = (n3 * n4)) → ((∀ n5 : Nat, ((((Nat.succ (n3 * n1)) + n5) = n2) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (n0 * n1)) + n5) = n2)) → (((n0 = 0) → (n1 = n2)) → ((∃ n5 : Nat, ((n3 + n5) = (n4 + n0))) → ((∃ n5 : Nat, ((n4 + n5) = (n3 + n0))) → ((∃ n5 : Nat, ((n1 + n5) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n4 + n2))) ∧ (∃ n5 : Nat, (((Nat.succ n4) + n5) = (n3 + n2))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ ((n0 + n3) * n4)) + n6) = ((((n1 + n2) + (Nat.succ 0)) * n4) + n5))) → (∃ n6 : Nat, (((n0 + n3) + n6) = ((n1 + n2) + (Nat.succ 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((((n0 * n1) + (n0 * n1)) + n2) = 0)) → (n0 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n1 * n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ ((n0 * n1) * n1)) + n5) = n4)) → ((((n0 * n2) * n1) = (n3 * n4)) → (∃ n5 : Nat, (((Nat.succ (n3 * n1)) + n5) = n2)))))))))))))) :=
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
