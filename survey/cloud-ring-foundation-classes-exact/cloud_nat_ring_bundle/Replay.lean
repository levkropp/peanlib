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
v n0
+ 0 1
s 0
= 2 3
bot
imp 4 5
all 6
imp 7 5
= 0 3
imp 9 5
v n3
+ 11 1
v n2
= 12 13
imp 14 5
all 15
imp 16 5
v n1
+ 11 18
+ 19 1
+ 13 18
= 20 21
imp 22 5
all 23
imp 24 5
imp 17 25
imp 25 17
imp 27 5
imp 26 28
imp 29 5
all 30
all 31
all 32
+ 3 1
= 34 18
imp 35 5
all 36
imp 37 5
s 11
+ 39 1
= 40 13
imp 41 5
all 42
imp 43 5
* 11 18
s 45
+ 46 1
* 13 18
= 47 48
imp 49 5
all 50
imp 51 5
imp 44 52
imp 38 53
all 54
all 55
all 56
= 1 0
imp 58 5
* 13 1
* 18 1
= 60 61
= 13 18
imp 62 63
imp 59 64
all 65
all 66
all 67
imp 68 5
imp 57 69
imp 70 5
imp 71 5
imp 33 72
imp 73 5
imp 74 5
imp 10 75
imp 76 5
imp 77 5
imp 8 78
imp 79 5"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
+ 124 1
= 148 18
imp 149 83
all 150
imp 151 83
imp 152 106
all 153
all 154
all 155
s 17
+ 157 1
= 158 6
imp 159 83
all 160
imp 161 83
imp 97 162
all 163
all 164
= 7 5
imp 166 83
all 167
imp 168 83
imp 169 83
all 170
= 158 5
imp 172 83
all 173
imp 174 83
imp 93 83
imp 175 176
all 177
all 178
= 1 0
imp 180 83
s 1
= 5 182
imp 183 83
all 184
imp 185 83
imp 181 186
all 187
imp 97 83
= 8 17
imp 190 83
all 191
imp 192 83
imp 189 193
all 194
all 195
= 8 0
imp 197 180
all 198
all 199
* 17 182
* 5 182
= 201 202
imp 203 37
imp 106 204
all 205
all 206
all 207
all 204
all 209
all 210
+ 51 1
= 212 6
imp 213 83
all 214
imp 215 83
all 216
imp 106 152
imp 153 83
imp 218 219
imp 220 83
all 221
all 222
all 223
s 116
+ 225 1
= 226 101
imp 227 83
all 228
imp 229 83
= 212 17
imp 231 83
all 232
imp 233 83
s 135
+ 235 1
= 236 137
imp 237 83
all 238
imp 239 83
imp 97 240
imp 234 241
imp 230 242
all 243
all 244
all 245
all 246
= 212 5
imp 248 83
all 249
imp 250 83
s 101
+ 252 1
= 253 17
imp 254 83
all 255
imp 256 83
s 137
+ 258 1
= 259 69
imp 260 83
all 261
imp 262 83
imp 257 263
imp 251 264
all 265
all 266
all 267
= 70 59
imp 269 37
imp 181 270
all 271
all 272
all 273
= 0 51
imp 275 83
imp 274 83
imp 268 277
imp 278 83
imp 279 83
imp 224 280
imp 281 83
imp 282 83
imp 276 283
imp 284 83
= 2 51
imp 286 83
all 287
imp 288 83
hyp
spec 91 51 290
mp 289 290 291
= 212 51
imp 293 83
all 294
imp 295 83
= 0 1
imp 297 83
imp 251 298
spec 178 0 290
spec 299 51 300
spec 216 0 290
mp 296 301 302
mp 276 290 303
+ 116 5
+ 305 1
= 306 124
imp 307 83
all 308
imp 309 83
imp 121 310
imp 310 121
imp 312 83
imp 311 313
imp 314 83
v n5
+ 316 1
= 317 17
imp 318 83
all 319
imp 320 83
+ 316 5
+ 322 1
= 323 18
imp 324 83
all 325
imp 326 83
imp 321 327
imp 327 321
imp 329 83
imp 328 330
imp 331 83
all 332
spec 223 17 290
spec 333 5 334
spec 315 1 335
gen 336
gen 337
gen 338
mp 224 290 339
* 116 5
s 341
+ 342 1
= 343 137
imp 344 83
all 345
imp 346 83
imp 230 347
imp 251 348
s 316
+ 350 1
= 351 17
imp 352 83
all 353
imp 354 83
* 316 5
s 356
+ 357 1
= 358 69
imp 359 83
all 360
imp 361 83
imp 355 362
imp 251 363
all 364
spec 267 17 290
spec 365 5 366
spec 349 1 367
mp 251 368 290
mp 257 369 290
intro 370
intro 371
gen 372
gen 373
gen 374
mp 268 290 375
* 101 1
= 377 70
= 101 17
imp 378 379
imp 181 380
* 116 1
= 382 59
= 116 5
imp 383 384
imp 181 385
all 386
spec 273 17 290
spec 387 5 388
spec 381 1 389
mp 181 390 290
mp 269 391 290
intro 392
intro 393
gen 394
gen 395
gen 396
mp 274 376 397
intro 398
mp 279 340 399
intro 400
mp 282 304 401
intro 402
mp 285 292 403
intro 404
intro 405
spec 187 1 290
mp 181 407 290
* 101 182
= 409 201
* 116 182
= 411 409
= 116 101
imp 412 413
* 316 182
= 415 202
= 316 5
imp 416 417
all 418
spec 210 101 290
spec 419 17 420
spec 414 1 421
= 382 377
subst 423 5 182 290 290
mp 410 422 424
mp 379 290 425
intro 426
gen 427
mp 185 408 428
intro 429
dne 430
intro 431
intro 432
gen 433
gen 434
gen 435
mp 274 406 436
intro 437
= 351 116
imp 439 83
all 440
imp 441 83
* 316 17
s 443
+ 444 1
= 445 341
imp 446 83
all 447
imp 448 83
imp 97 449
imp 234 450
imp 442 451
all 452
v n6
s 454
+ 455 1
= 456 101
imp 457 83
all 458
imp 459 83
* 454 17
s 461
+ 462 1
= 463 137
imp 464 83
all 465
imp 466 83
imp 97 467
imp 234 468
imp 460 469
all 470
all 471
spec 246 17 290
spec 472 5 473
spec 453 1 474
spec 243 1 475
mp 257 476 290
mp 251 477 290
spec 86 1 290
mp 86 478 479
intro 480
intro 481
gen 482
gen 483
gen 484
mp 268 438 485
intro 486
* 225 17
+ 488 1
= 489 137
imp 490 83
all 491
imp 492 83
= 236 488
imp 494 83
all 495
imp 496 83
* 316 101
s 498
+ 499 1
* 350 101
= 500 501
imp 502 83
all 503
imp 504 83
+ 501 1
= 506 5
imp 507 83
all 508
imp 509 83
= 500 5
imp 511 83
all 512
imp 513 83
imp 510 514
imp 505 515
* 454 116
s 517
+ 518 1
= 519 17
imp 520 83
all 521
imp 522 83
= 519 5
imp 524 83
all 525
imp 526 83
imp 97 527
imp 523 528
all 529
* 252 5
spec 114 258 290
spec 530 531 532
spec 516 70 533
+ 135 51
+ 535 1
= 536 488
imp 537 83
all 538
imp 539 83
= 236 535
imp 541 83
all 542
imp 543 83
+ 498 51
= 500 545
imp 546 83
all 547
imp 548 83
+ 545 1
= 550 5
imp 551 83
all 552
imp 553 83
imp 554 514
imp 549 555
+ 137 51
spec 530 557 532
spec 556 531 558
= 258 557
= 235 1
imp 561 514
spec 99 258 290
spec 562 557 563
* 5 101
+ 51 565
= 1 535
= 535 1
+ 565 51
* 17 116
+ 570 1
+ 1 570
= 571 572
spec 15 565 290
spec 573 51 574
+ 1 51
= 535 576
* 1 116
= 382 578
spec 66 101 290
spec 579 5 580
refl 557
law 582
subst 577 137 565 581 583
subst 568 569 566 575 584
subst 567 557 566 585 583
s 565
+ 570 51
= 1 588
= 588 1
+ 565 0
s 591
+ 570 0
s 593
= 594 182
add0 565
law 596
refl 592
law 598
subst 595 591 565 597 599
addS 565 0
law 601
subst 590 592 587 600 602
refl 569
law 604
subst 589 569 587 603 605
= 235 182
refl 258
law 608
subst 607 137 565 581 609
subst 561 587 569 606 610
subst 561 569 566 575 611
subst 561 566 557 586 612
mp 560 564 613
mp 544 559 614
+ 135 17
+ 616 1
= 617 488
imp 618 83
all 619
imp 620 83
= 536 616
imp 622 83
all 623
imp 624 83
+ 498 101
= 550 626
imp 627 83
all 628
imp 629 83
+ 626 1
= 631 5
imp 632 83
all 633
imp 634 83
imp 635 554
imp 630 636
+ 517 51
+ 638 1
= 639 17
imp 640 83
all 641
imp 642 83
= 639 5
imp 644 83
all 645
imp 646 83
imp 97 647
imp 643 648
all 649
+ 137 5
spec 114 557 290
spec 650 651 652
spec 637 531 653
= 136 135
imp 655 83
all 656
imp 657 83
+ 498 1
= 659 498
imp 660 83
all 661
imp 662 83
+ 498 5
= 550 664
imp 665 83
all 666
imp 667 83
imp 251 668
imp 663 669
+ 517 1
= 671 517
imp 672 83
all 673
imp 674 83
+ 517 17
+ 676 1
+ 517 5
= 677 678
imp 679 83
all 680
imp 681 83
imp 97 682
imp 675 683
all 684
v n7
* 686 316
+ 687 1
= 688 101
imp 689 83
all 690
imp 691 83
+ 687 17
+ 693 1
= 694 124
imp 695 83
all 696
imp 697 83
imp 97 698
imp 692 699
all 700
all 701
spec 133 137 290
spec 702 137 703
spec 685 51 704
spec 670 5 705
spec 86 137 290
mp 658 706 707
mp 234 708 290
mp 625 654 709
= 651 531
= 616 1
imp 712 635
spec 99 651 290
spec 713 531 714
+ 5 565
= 1 488
= 488 1
+ 51 101
* 719 5
+ 51 116
* 721 17
= 722 1
* 51 5
+ 724 137
* 51 17
+ 726 135
= 727 1
+ 5 137
+ 17 135
= 730 25
refl 729
law 732
subst 731 137 565 581 733
+ 1 135
= 727 735
spec 56 5 290
refl 725
law 738
subst 736 724 5 737 739
subst 728 729 716 734 740
* 721 1
+ 55 382
= 742 743
+ 51 5
* 745 1
+ 55 59
= 746 747
all 748
spec 80 51 290
spec 749 101 750
spec 744 5 751
subst 723 725 716 741 752
* 1 17
= 488 754
= 225 1
+ 101 51
+ 1 116
= 117 758
spec 15 101 290
spec 759 51 760
+ 116 51
= 1 762
= 762 1
+ 101 0
s 765
+ 116 0
s 767
= 768 182
add0 101
law 770
refl 766
law 772
subst 769 765 101 771 773
addS 101 0
law 775
subst 764 766 252 774 776
refl 757
law 778
subst 763 757 252 777 779
subst 756 757 719 761 780
refl 531
law 782
subst 755 252 719 781 783
subst 718 720 716 753 784
subst 717 531 716 785 783
+ 565 5
spec 573 5 574
= 616 42
refl 651
law 790
subst 789 137 565 581 791
subst 712 787 716 788 792
subst 712 716 531 786 793
mp 711 715 794
mp 621 710 795
mp 540 615 796
mp 497 534 797
= 506 341
imp 799 83
all 800
imp 801 83
imp 110 802
imp 442 803
= 456 316
imp 805 83
all 806
imp 807 83
* 455 17
+ 809 1
= 810 356
imp 811 83
all 812
imp 813 83
imp 97 814
imp 808 815
all 816
s 686
+ 818 1
= 819 101
imp 820 83
all 821
imp 822 83
* 818 17
+ 824 1
= 825 137
imp 826 83
all 827
imp 828 83
imp 97 829
imp 823 830
all 831
all 832
spec 146 252 290
spec 833 17 834
spec 817 5 835
spec 804 1 836
mp 230 837 290
mp 97 838 290
mp 493 798 839
intro 840
intro 841
intro 842
gen 843
gen 844
gen 845
gen 846
mp 247 487 847
intro 848
= 317 116
imp 850 83
all 851
imp 852 83
+ 316 17
+ 854 1
= 855 305
imp 856 83
all 857
imp 858 83
imp 97 859
imp 853 860
all 861
+ 454 1
= 863 101
imp 864 83
all 865
imp 866 83
+ 454 17
+ 868 1
= 869 124
imp 870 83
all 871
imp 872 83
imp 97 873
imp 867 874
all 875
all 876
spec 133 17 290
spec 877 5 878
spec 862 1 879
spec 130 1 880
mp 106 881 290
mp 86 882 479
intro 883
mp 218 290 884
all 329
spec 155 17 290
spec 886 5 887
spec 312 1 888
mp 152 889 290
intro 890
mp 153 885 891
intro 892
gen 893
gen 894
gen 895
mp 224 849 896
intro 897
imp 91 216
spec 164 0 290
spec 899 1 900
spec 91 1 290
mp 91 901 902
gen 903
mp 217 898 904
intro 905
imp 106 83
= 1 17
= 202 201
= 25 101
imp 910 83
all 911
imp 912 83
= 102 116
imp 914 83
all 915
imp 916 83
= 201 409
= 17 101
imp 918 919
imp 917 920
= 117 17
imp 922 83
all 923
imp 924 83
= 409 202
= 101 5
imp 926 927
imp 925 928
all 929
spec 207 5 290
spec 930 17 931
spec 921 1 932
= 117 5
imp 934 83
all 935
imp 936 83
imp 937 83
= 8 116
imp 939 83
all 940
imp 941 83
imp 938 942
spec 195 17 290
spec 943 5 944
mp 907 945 290
mp 913 933 946
* 101 6
= 1 948
refl 201
law 950
subst 949 201 202 290 951
mp 909 947 952
refl 5
law 954
subst 908 5 17 953 955
mp 37 290 956
intro 957
imp 410 379
imp 121 959
= 411 202
imp 961 384
imp 321 962
all 963
spec 207 17 290
spec 964 5 965
spec 960 1 966
mp 106 967 290
mp 203 968 290
mp 37 290 969
intro 970
mp 907 958 971
intro 972
dne 973
intro 974
gen 975
gen 976
gen 977
mp 211 906 978
intro 979
* 1 6
= 981 0
= 116 1
= 116 117
= 1 5
refl 1
law 986
subst 985 1 0 290 987
= 1 767
refl 765
law 990
subst 989 765 101 771 991
subst 984 0 1 988 992
subst 983 102 17 290 993
intro 994
+ 64 1
= 996 0
* 5 17
+ 998 1
= 999 0
imp 1000 180
spec 199 64 290
spec 1001 1 1002
+ 998 5
= 1004 1
* 5 157
= 1 1006
mulS 1 5
law 1008
refl 981
law 1010
subst 1007 981 996 1009 1011
subst 1005 981 0 290 1012
mp 997 1003 1013
mp 180 995 1014
intro 1015
+ 948 981
+ 948 0
= 1017 1018
+ 1 1006
+ 1 0
= 1020 1021
= 1006 0
imp 1022 1023
* 17 252
+ 1 1025
= 1026 13
= 1025 5
imp 1027 1028
all 1029
spec 46 981 290
spec 1030 0 1031
spec 1024 948 1032
* 116 157
+ 1034 1006
= 1035 1
* 102 6
* 305 157
= 1038 1
* 17 6
* 101 157
= 1041 1
+ 1034 0
= 1 1043
add0 948
law 1045
refl 1018
law 1047
subst 1044 1018 948 1046 1048
= 1 1034
refl 948
law 1051
subst 1050 948 1040 290 1052
subst 1042 948 1018 1049 1053
* 1 157
= 1038 1055
refl 1037
law 1057
subst 1056 102 17 290 1058
subst 1039 1040 1018 1054 1059
+ 565 101
+ 64 1061
+ 1 1062
= 1 1038
+ 1 101
* 1065 745
+ 5 116
+ 51 17
* 1067 1068
= 1069 1
+ 1 64
+ 1071 1061
+ 5 998
+ 1073 1
+ 5 999
= 1074 1075
spec 23 1 290
spec 22 64 1077
spec 1076 1061 1078
* 1 745
* 101 745
+ 1080 1081
* 5 1068
* 116 1068
+ 1083 1084
= 1085 1
+ 1071 1081
+ 1073 1084
= 1088 1074
= 1084 1
+ 101 565
spec 759 565 760
* 101 51
+ 1093 137
* 116 51
+ 1095 135
= 1096 1
+ 101 137
+ 116 135
= 1099 117
refl 1098
law 1101
subst 1100 137 565 581 1102
= 1096 735
spec 53 101 290
refl 1094
law 1106
subst 1104 1093 101 1105 1107
subst 1097 1098 1091 1103 1108
* 116 212
+ 1095 382
= 1110 1111
* 316 8
* 316 1
+ 356 1114
= 1113 1115
all 1116
spec 74 101 290
spec 1117 51 1118
spec 1112 5 1119
subst 1090 1094 1091 1109 1120
subst 1090 1091 1061 1092 1121
refl 1087
law 1123
subst 1089 1081 1061 1122 1124
+ 1 1084
= 1085 1126
= 1083 1
+ 52 64
* 5 51
+ 1130 998
+ 1 998
= 1131 1132
spec 53 1 290
refl 1129
law 1135
subst 1133 52 1 1134 1136
* 5 212
+ 1130 59
= 1138 1139
spec 74 1 290
spec 73 51 1141
spec 1140 5 1142
subst 1128 1129 1071 1137 1143
refl 1082
law 1145
subst 1127 1080 1071 1144 1146
subst 1086 1087 1072 1125 1147
* 1067 1
+ 59 382
= 1149 1150
spec 80 1 290
spec 79 101 1152
spec 1151 745 1153
subst 1070 1082 1072 1148 1154
subst 1070 1072 1063 1079 1155
* 1065 6
* 1067 157
= 1158 1149
= 157 1
+ 5 51
= 25 42
spec 15 5 290
spec 1162 51 1163
+ 17 51
= 1 1165
= 1165 1
+ 5 0
s 1168
+ 17 0
s 1170
= 1171 182
add0 5
law 1173
refl 1169
law 1175
subst 1172 1168 5 1174 1176
addS 5 0
law 1178
subst 1167 1169 6 1177 1179
refl 1161
law 1181
subst 1166 1161 6 1180 1182
subst 1160 1161 745 1164 1183
refl 1157
law 1185
subst 1159 6 745 1184 1186
spec 759 1 760
subst 1056 102 1065 1188 1058
subst 1039 1157 1066 1187 1189
subst 1039 1066 1063 1156 1190
subst 1064 1037 1063 1191 1058
+ 1061 1071
+ 570 116
+ 1194 1073
= 1195 1
+ 64 101
+ 1 1197
+ 565 1198
+ 998 116
+ 5 1200
+ 570 1201
= 1202 1
+ 565 1197
+ 1 1204
+ 570 1200
+ 5 1206
= 1207 8
+ 570 999
+ 998 571
= 1209 1210
* 101 316
+ 1212 8
+ 1212 1
+ 5 1214
= 1213 1215
all 1216
spec 34 565 290
spec 1217 64 1218
spec 1211 101 1219
refl 1205
law 1221
subst 1208 1204 1062 1220 1222
+ 570 8
+ 5 571
= 1224 1225
spec 1217 1 1218
spec 1226 1197 1227
subst 1203 1205 1063 1223 1228
+ 101 1071
+ 565 1230
+ 116 1073
+ 570 1232
= 1233 571
= 1232 1
+ 101 64
+ 1 1236
+ 116 998
+ 5 1238
= 1239 8
spec 759 64 760
refl 1237
law 1242
subst 1240 1236 1197 1241 1243
+ 116 8
+ 5 117
= 1245 1246
+ 316 8
+ 5 317
= 1248 1249
all 1250
spec 34 101 290
spec 1251 1 1252
spec 1247 64 1253
subst 1235 1237 1198 1244 1254
refl 1231
law 1256
subst 1234 1230 1198 1255 1257
+ 1194 1
+ 570 117
= 1259 1260
+ 1212 5
+ 1262 1
= 1263 1213
all 1264
spec 23 565 290
spec 1265 101 1266
spec 1261 1071 1267
subst 1196 1231 1199 1258 1268
subst 1196 1199 1063 1229 1269
+ 1061 981
+ 1194 1006
= 1272 1259
= 1006 1
= 1006 59
subst 1275 6 745 1184 1011
subst 1274 1080 1071 1144 1276
refl 1271
law 1278
subst 1273 981 1071 1277 1279
= 1035 1020
= 1034 1
= 1034 382
subst 1283 6 745 1184 1052
subst 1282 1081 1061 1122 1284
refl 1017
law 1286
subst 1281 948 1061 1285 1287
subst 1036 1271 1193 1280 1288
subst 1036 1193 1063 1270 1289
subst 1036 1063 1037 1192 1290
subst 1036 1037 1018 1060 1291
mp 1019 1033 1292
mp 982 1016 1293
mp 379 290 1294
intro 1295
gen 1296
mp 105 290 1297
intro 1298
dne 1299
intro 1300
intro 1301
gen 1302
gen 1303
gen 1304
mp 208 980 1305
intro 1306
+ 5 182
= 1308 0
= 182 0
imp 1309 1310
imp 198 1311
all 1312
= 1021 0
= 0 0
imp 1314 1315
ind 198
refl 0
law 1318
intro 1319
mp 1316 1317 1320
= 9 0
nz 8
law 1323
s 18
= 1325 1
+ 17 6
= 1 1327
addS 5 1
law 1329
refl 1308
law 1331
subst 1328 1308 9 1330 1332
subst 1326 1308 0 290 1333
mp 1322 1324 1334
intro 1335
dne 1336
intro 1337
intro 1338
gen 1339
mp 1313 1321 1340
gen 1341
mp 200 1307 1342
intro 1343
imp 175 83
= 8 157
imp 1346 83
all 1347
imp 1348 83
imp 1345 1349
all 1350
imp 195 1351
all 1352
imp 91 83
imp 197 83
all 1355
imp 1356 83
imp 1354 1357
all 1358
ind 195
mp 91 290 902
intro 1361
dne 1362
intro 1363
gen 1364
mp 1359 1360 1365
= 25 252
imp 1367 83
all 1368
imp 1369 83
= 8 225
imp 1371 83
all 1372
imp 1373 83
subst 908 5 182 290 955
= 8 101
imp 1376 83
all 1377
imp 1378 83
spec 164 1 290
spec 163 17 1380
imp 110 83
spec 943 1 290
= 226 5
imp 1384 83
all 1385
imp 1386 83
= 226 6
imp 1388 83
all 1389
imp 1390 83
imp 937 1391
spec 164 17 290
spec 1392 1 1393
mp 110 1394 290
subst 1387 182 5 1375 1395
mp 257 290 1396
intro 1397
mp 1382 1383 1398
mp 1379 1381 1399
subst 1374 182 5 1375 1400
mp 1370 290 1401
intro 1402
gen 1403
mp 185 408 1404
intro 1405
dne 1406
mp 1349 290 1407
intro 1408
= 8 252
imp 1410 83
all 1411
imp 1412 83
spec 91 6 290
subst 1413 0 1 988 1414
mp 1349 290 1415
intro 1416
mp 181 1409 1417
intro 1418
dne 1419
intro 1420
gen 1421
intro 1422
gen 1423
mp 1353 1366 1424
mp 196 1344 1425
intro 1426
imp 1310 83
= 6 182
imp 1429 83
all 1430
imp 1431 83
imp 1428 1432
imp 187 1433
all 1434
imp 1315 83
= 0 182
imp 1437 83
all 1438
imp 1439 83
imp 1436 1440
ind 187
mp 1315 290 1319
intro 1443
dne 1444
intro 1445
mp 1441 1442 1446
= 182 182
spec 1430 1 290
refl 182
law 1450
mp 1448 1449 1451
intro 1452
intro 1453
intro 1454
gen 1455
mp 1435 1447 1456
mp 188 1427 1457
intro 1458
= 158 17
imp 1460 83
all 1461
imp 1462 83
spec 170 5 290
= 253 5
imp 1465 83
all 1466
imp 1467 83
imp 97 1468
imp 257 1469
= 226 17
imp 1471 83
all 1472
imp 1473 83
imp 97 1387
imp 1474 1475
all 1476
spec 114 6 290
spec 1477 1 1478
spec 1470 5 1479
mp 175 1480 290
spec 99 1 290
spec 98 5 1482
subst 908 5 1 290 955
mp 985 1483 1484
mp 193 1481 1485
mp 1463 1464 1486
intro 1487
intro 1488
gen 1489
gen 1490
mp 179 1459 1491
intro 1492
nz 1
law 1494
= 1308 1168
+ 1 6
= 1497 1021
= 6 0
imp 1498 1499
+ 1 157
= 1501 13
= 157 5
imp 1502 1503
all 1504
spec 46 182 290
spec 1505 0 1506
spec 1500 5 1507
= 1327 1
+ 157 5
= 1510 1
= 1 1170
refl 1168
law 1513
subst 1512 1168 5 1174 1514
subst 1511 5 1168 1515 290
+ 51 13
= 1 1510
+ 745 1
+ 1068 5
= 1520 1
+ 51 8
+ 51 18
= 1523 212
spec 1162 1 1163
refl 1522
law 1526
subst 1524 8 13 1525 1527
+ 1068 1
+ 51 25
= 1529 1530
= 1519 1522
all 1532
spec 23 51 290
spec 1533 5 1534
spec 1531 1 1535
subst 1521 1522 1517 1528 1536
= 1510 13
refl 7
law 1539
subst 1538 6 745 1184 1540
subst 1511 1519 1517 1537 1541
subst 1518 7 1517 1542 1540
+ 5 212
+ 17 745
= 1545 1
+ 17 212
= 1547 1530
+ 101 8
+ 5 102
= 1549 1550
all 1551
spec 34 5 290
spec 1552 51 1553
spec 1548 1 1554
subst 1546 1522 1517 1528 1555
= 1327 25
= 6 1
spec 15 1 290
spec 14 51 1559
= 1 1161
= 1161 1
s 1021
= 1169 182
add0 1
law 1565
refl 1563
law 1567
subst 1564 1021 1 1566 1568
addS 1 0
law 1570
subst 1562 1563 182 1569 1571
refl 576
law 1573
subst 1561 576 182 1572 1574
subst 1558 576 212 1560 1575
subst 1557 182 212 1576 1332
subst 1509 1544 1517 1556 1577
subst 1509 1517 7 1543 1578
subst 1509 7 1168 1516 1579
mp 1496 1508 1580
mp 1310 1495 1581
mp 83 290 1582
intro 1583
gen 1584
mp 168 290 1585
intro 1586
dne 1587
intro 1588
gen 1589
mp 171 1493 1590
intro 1591
= 253 157
imp 1593 83
all 1594
imp 1595 83
spec 1594 1 290
+ 252 5
= 1598 182
= 1 124
refl 25
law 1601
subst 1600 25 5 290 1602
subst 908 5 25 1603 955
= 1598 1
+ 51 42
s 25
s 124
= 1 1608
= 1608 1
+ 42 51
+ 5 101
+ 1612 51
= 1613 1
+ 1 1068
= 1544 1522
spec 34 1 290
spec 33 51 1617
spec 1616 17 1618
+ 1 1165
+ 5 757
= 1621 8
= 102 1065
spec 15 17 290
spec 1623 51 1624
refl 1620
law 1626
subst 1622 1165 1068 1625 1627
+ 1612 1
= 1629 1550
spec 22 17 1077
spec 1630 51 1631
subst 1614 1620 1615 1628 1632
subst 1614 1615 1606 1619 1633
s 42
= 1 1613
+ 42 0
s 1637
+ 1612 0
s 1639
= 1640 182
add0 42
law 1642
refl 1638
law 1644
subst 1641 1637 42 1643 1645
addS 42 0
law 1647
subst 1614 1638 1635 1646 1648
refl 1611
law 1650
subst 1636 1611 1635 1649 1651
= 1608 182
spec 1623 1 1624
refl 1607
law 1655
subst 1653 25 42 1654 1656
subst 1610 1635 1611 1652 1657
subst 1610 1611 1606 1634 1658
subst 1609 1607 1606 1659 1656
+ 719 5
= 1661 1
+ 51 124
= 1663 212
refl 1530
law 1665
subst 1664 25 42 1654 1666
+ 719 1
+ 51 102
= 1668 1669
spec 1533 17 1534
spec 1670 1 1671
subst 1662 1530 1606 1667 1672
= 1598 13
= 252 1
= 1 757
= 757 1
= 766 182
add0 17
law 1679
refl 1171
law 1681
subst 1678 1170 17 1680 1682
addS 17 0
law 1684
subst 1677 1171 157 1683 1685
refl 1165
law 1687
subst 1676 1165 157 1686 1688
subst 1675 1165 1068 1625 1689
refl 158
law 1691
subst 1674 157 1068 1690 1692
subst 1605 1529 1606 1673 1693
subst 1605 1606 1607 1660 1694
subst 1599 25 5 1604 1695
mp 159 1597 1696
intro 1697
mp 1596 290 1698
intro 1699
gen 1700
mp 96 290 1701
intro 1702
dne 1703
intro 1704
gen 1705
gen 1706
mp 165 1592 1707
intro 1708
spec 119 1 290
+ 102 5
= 1711 18
= 306 102
= 305 101
imp 1713 1714
= 855 8
= 854 5
imp 1716 1717
all 1718
spec 40 102 290
spec 1719 17 1720
spec 1715 5 1721
+ 305 17
= 1723 1
+ 1 1612
+ 122 5
= 1 1726
= 1726 1
+ 17 116
+ 1729 5
= 1730 1
+ 5 1065
spec 1552 1 1553
spec 32 101 1733
+ 17 305
= 1735 25
refl 1550
law 1737
subst 1736 102 1065 1188 1738
+ 1729 1
+ 17 117
= 1740 1741
= 148 1549
all 1743
spec 23 5 290
spec 1744 101 1745
spec 1742 1 1746
subst 1731 1550 1732 1739 1747
subst 1731 1732 1725 1734 1748
= 1726 13
spec 759 5 760
refl 148
law 1752
subst 1750 124 1612 1751 1753
subst 1728 1629 1725 1749 1754
subst 1727 148 1725 1755 1753
+ 1065 5
+ 1067 17
= 1758 1
+ 1 124
+ 5 122
= 1761 8
refl 1760
law 1763
subst 1762 124 1612 1751 1764
+ 1067 1
= 1766 1246
spec 22 101 1077
spec 1767 5 1768
subst 1759 1760 1725 1765 1769
= 1723 42
refl 1711
law 1772
subst 1771 102 1065 1188 1773
subst 1724 1757 1725 1770 1774
subst 1724 1725 148 1756 1775
subst 1724 148 18 290 1776
mp 1712 1722 1777
mp 103 1710 1778
intro 1779
mp 121 290 1780
intro 1781
gen 1782
mp 151 290 1783
intro 1784
dne 1785
intro 1786
gen 1787
gen 1788
gen 1789
mp 156 1709 1790
intro 1791
= 659 135
imp 1793 83
all 1794
imp 1795 83
= 671 498
imp 1797 83
all 1798
imp 1799 83
+ 565 382
+ 498 1801
= 1802 135
spec 1798 1801 290
+ 570 64
+ 517 1805
* 1 101
= 1806 1807
= 1 316
= 1 868
refl 322
law 1811
subst 1810 322 116 290 1812
refl 116
law 1814
subst 1809 116 322 1813 1815
* 868 5
+ 570 1817
+ 517 1818
* 868 1
= 1819 1820
= 1 101
= 1 305
refl 102
law 1824
subst 1823 102 17 290 1825
refl 17
law 1827
subst 1822 17 102 1826 1828
= 1819 1
* 1 316
+ 565 1212
+ 1831 1832
+ 64 1833
* 322 102
* 868 305
= 1 1836
= 1836 1
+ 5 316
* 1839 1065
+ 17 454
* 1841 1067
= 1842 1
+ 64 565
+ 1831 1212
+ 1844 1845
+ 998 570
* 5 454
* 116 454
+ 1848 1849
+ 1847 1850
= 1851 1
+ 565 1845
+ 64 1853
+ 570 1850
+ 998 1855
= 1856 999
+ 1848 1
+ 570 1858
+ 1848 571
= 1859 1860
spec 1217 1831 1218
spec 1861 1212 1862
refl 1854
law 1864
subst 1857 1853 1833 1863 1865
+ 1847 1
= 1867 1210
* 17 101
+ 1869 5
+ 1870 1
+ 1869 8
= 1871 1872
all 1873
spec 23 64 290
spec 1874 565 1875
spec 1868 1845 1876
subst 1852 1854 1834 1866 1877
* 5 1065
* 316 1065
+ 1879 1880
* 17 1067
* 454 1067
+ 1882 1883
= 1884 1
+ 1844 1880
+ 1847 1883
= 1887 1867
= 1883 1
+ 1114 498
* 454 5
+ 1891 517
= 1892 1
+ 1831 498
+ 1848 517
= 1895 1858
* 454 1
* 1 454
= 1897 1898
spec 66 316 290
spec 1899 101 1900
refl 1894
law 1902
subst 1896 498 1212 1901 1903
+ 1 517
= 1892 1905
spec 1899 1 1900
refl 1890
law 1908
subst 1906 1114 1831 1907 1909
subst 1893 1894 1845 1904 1910
* 454 8
+ 1891 1897
= 1912 1913
* 686 8
* 686 5
* 686 1
+ 1916 1917
= 1915 1918
all 1919
spec 74 316 290
spec 1920 1 1921
spec 1914 101 1922
subst 1889 1890 1845 1911 1923
refl 1886
law 1925
subst 1888 1880 1845 1924 1926
+ 1 1883
= 1884 1928
= 1882 1
+ 59 565
+ 69 570
= 1932 572
= 70 754
spec 66 5 290
spec 1934 1 1935
refl 1931
law 1937
subst 1933 59 64 1936 1938
* 101 8
+ 137 377
= 1940 1941
all 1942
spec 74 5 290
spec 1943 1 1944
spec 72 101 1945
subst 1930 1931 1844 1939 1946
refl 1881
law 1948
subst 1929 1879 1844 1947 1949
subst 1885 1886 1846 1927 1950
* 1841 1
+ 70 1897
= 1952 1953
* 124 1
+ 377 59
= 1955 1956
all 1957
spec 80 5 290
spec 1958 316 1959
spec 1954 1065 1960
subst 1843 1881 1846 1951 1961
subst 1843 1846 1834 1878 1962
* 1839 102
* 1841 305
= 1965 1952
refl 1964
law 1967
subst 1966 102 1065 1188 1968
* 1 305
= 1836 1970
+ 1 454
= 863 1972
spec 15 316 290
spec 1973 5 1974
refl 1835
law 1976
subst 1971 322 1839 1975 1977
subst 1838 1964 1840 1969 1978
subst 1838 1840 1834 1963 1979
subst 1837 1835 1834 1980 1977
+ 1831 565
+ 64 1982
+ 1212 1983
+ 1848 570
+ 998 1985
+ 1849 1986
= 1987 1
+ 1212 1982
+ 64 1989
+ 1849 1985
+ 998 1991
= 1992 999
= 1991 1
+ 1212 565
+ 1831 1995
+ 1849 570
+ 1848 1997
= 1998 1858
+ 1849 1
+ 1 1849
= 2000 2001
spec 15 1212 290
spec 2002 565 2003
refl 1996
law 2005
subst 1999 1995 1832 2004 2006
+ 1849 1858
+ 1848 2000
= 2008 2009
* 316 686
+ 2011 8
+ 2011 1
+ 5 2013
= 2012 2014
all 2015
spec 34 1212 290
spec 2016 1831 2017
spec 2010 565 2018
subst 1994 1996 1833 2007 2019
refl 1990
law 2021
subst 1993 1989 1833 2020 2022
+ 1849 999
+ 998 2000
= 2024 2025
spec 2016 64 2017
spec 2026 1982 2027
subst 1988 1990 1834 2023 2028
* 322 1
+ 565 2030
+ 1212 2031
+ 1849 1818
= 2033 2000
= 1818 1
+ 64 1831
+ 565 2036
+ 998 1848
+ 570 2038
= 2039 1
+ 565 1831
+ 64 2041
+ 570 1848
+ 998 2043
= 2044 999
spec 573 1831 574
refl 2042
law 2047
subst 2045 2041 1982 2046 2048
spec 1211 1831 1219
subst 2040 2042 1983 2049 2050
= 1818 571
= 1817 1
* 1839 1
* 1841 5
= 2055 1
+ 59 1114
+ 69 1891
= 2058 1
+ 64 1114
+ 998 1891
= 2061 999
refl 2060
law 2063
subst 2062 1114 1831 1907 2064
+ 1 1891
= 2058 2066
refl 2057
law 2068
subst 2067 59 64 1936 2069
subst 2059 2060 2036 2065 2070
spec 1954 1 1960
subst 2056 2057 2036 2071 2072
= 1817 64
refl 2030
law 2075
subst 2074 322 1839 1975 2076
subst 2053 2054 2036 2073 2077
refl 2031
law 2079
subst 2052 2030 2036 2078 2080
subst 2035 2037 1983 2051 2081
refl 2032
law 2083
subst 2034 2031 1983 2082 2084
+ 1 1818
= 1819 2086
+ 498 2031
refl 2088
law 2089
subst 2087 498 1212 1901 2090
subst 1830 2032 1984 2085 2091
subst 1830 1984 1834 2029 2092
subst 1830 1834 1835 1981 2093
subst 1821 102 17 1829 2094
subst 1808 322 116 1816 2095
mp 1803 1804 2096
intro 2097
mp 1800 290 2098
intro 2099
gen 2100
mp 105 290 2101
intro 2102
dne 2103
mp 1796 290 2104
intro 2105
gen 2106
mp 120 290 2107
intro 2108
dne 2109
intro 2110
intro 2111
gen 2112
gen 2113
gen 2114
gen 2115
mp 147 1792 2116
intro 2117
+ 316 101
+ 2119 1
= 2120 122
imp 2121 83
all 2122
imp 2123 83
+ 454 116
+ 2125 1
= 2126 2119
imp 2127 83
all 2128
imp 2129 83
+ 2119 8
= 2131 122
spec 2128 8 290
+ 2125 18
= 2134 1065
= 2134 869
= 2134 1
+ 101 316
+ 5 2138
+ 1 2139
+ 322 102
+ 868 305
= 1 2142
= 2142 1
+ 1839 1065
+ 1841 1067
= 2146 1
+ 1 2138
+ 5 2148
spec 32 2138 1733
+ 316 1065
+ 5 2151
+ 454 1067
+ 17 2153
= 2154 25
= 2153 1
+ 1 2119
+ 5 2125
= 2158 8
spec 1973 101 1974
refl 2157
law 2161
subst 2159 2119 2138 2160 2162
+ 454 8
+ 5 863
= 2164 2165
+ 686 8
+ 686 1
+ 5 2168
= 2167 2169
all 2170
spec 34 316 290
spec 2171 1 2172
spec 2166 101 2173
subst 2156 2157 2148 2163 2174
refl 2152
law 2176
subst 2155 2151 2148 2175 2177
+ 1841 1
+ 17 863
= 2179 2180
spec 1744 316 1745
spec 2181 1065 2182
subst 2147 2152 2149 2178 2183
subst 2147 2149 2140 2150 2184
+ 1839 102
+ 1841 305
= 2187 2179
refl 2186
law 2189
subst 2188 102 1065 1188 2190
+ 1 305
= 2142 2192
refl 2141
law 2194
subst 2193 322 1839 1975 2195
subst 2144 2186 2145 2191 2196
subst 2144 2145 2140 2185 2197
subst 2143 2141 2140 2198 2195
+ 2138 13
+ 116 454
+ 5 17
+ 2201 2202
= 2203 1
+ 1 1839
+ 101 2205
+ 5 1841
+ 116 2207
= 2208 1
+ 101 1839
+ 1 2210
+ 116 1841
+ 5 2212
= 2213 8
+ 116 25
= 2215 1741
spec 1251 5 1252
spec 2216 316 2217
refl 2211
law 2219
subst 2214 2210 2139 2218 2220
spec 1247 1839 1253
subst 2209 2211 2140 2221 2222
+ 316 13
+ 101 2224
+ 454 2202
+ 116 2226
= 2227 117
= 2226 1
+ 1 322
+ 5 868
= 2231 8
refl 2230
law 2233
subst 2232 322 1839 1975 2234
spec 2166 5 2173
subst 2229 2230 2205 2235 2236
refl 2225
law 2238
subst 2228 2224 2205 2237 2239
+ 2201 1
+ 116 863
= 2241 2242
= 323 1248
all 2244
spec 23 101 290
spec 2245 316 2246
spec 2243 13 2247
subst 2204 2225 2206 2240 2248
subst 2204 2206 2140 2223 2249
+ 2138 8
+ 2201 18
= 2252 2241
refl 2251
law 2254
subst 2253 8 13 1525 2255
+ 1 18
= 2134 2257
refl 2131
law 2259
subst 2258 2119 2138 2160 2260
subst 2137 2251 2200 2256 2261
subst 2137 2200 2140 2250 2262
subst 2137 2140 2141 2199 2263
subst 2136 102 17 1829 2264
subst 2135 322 116 1816 2265
mp 2132 2133 2266
intro 2267
mp 2130 290 2268
intro 2269
gen 2270
mp 105 290 2271
intro 2272
dne 2273
mp 2124 290 2274
intro 2275
gen 2276
mp 120 290 2277
intro 2278
dne 2279
intro 2280
intro 2281
gen 2282
gen 2283
gen 2284
gen 2285
mp 134 2118 2286
intro 2287
= 317 101
imp 2289 83
all 2290
imp 2291 83
= 1245 17
spec 2290 8 290
+ 316 18
= 2295 1
= 2295 13
= 1 116
= 1 854
refl 305
law 2300
subst 2299 305 101 290 2301
refl 101
law 2303
subst 2298 101 305 2302 2304
+ 1 1067
+ 854 5
= 1 2307
= 2307 1
+ 17 316
+ 2310 5
= 2311 1
+ 5 758
spec 32 116 1733
+ 17 322
= 2315 25
+ 1 316
= 317 2317
spec 15 116 290
spec 2318 1 2319
refl 1246
law 2321
subst 2316 117 758 2320 2322
+ 2310 1
+ 17 317
= 2324 2325
spec 1744 116 1745
spec 2326 1 2327
subst 2312 1246 2313 2323 2328
subst 2312 2313 2306 2314 2329
= 2307 13
spec 2318 5 2319
refl 306
law 2333
subst 2331 305 1067 2332 2334
subst 2309 1766 2306 2330 2335
subst 2308 306 2306 2336 2334
+ 116 13
+ 316 2202
= 2339 1
+ 5 854
= 2341 8
refl 2192
law 2343
subst 2342 305 1067 2332 2344
all 2166
spec 34 116 290
spec 2346 1 2347
spec 1250 5 2348
subst 2340 2192 2306 2345 2349
= 2295 317
refl 1245
law 2352
subst 2351 8 13 1525 2353
subst 2296 2338 2306 2350 2354
subst 2296 2306 306 2337 2355
subst 2297 305 101 2305 2356
subst 2296 102 17 1829 2357
mp 2293 2294 2358
intro 2359
mp 2292 290 2360
intro 2361
gen 2362
mp 105 290 2363
intro 2364
dne 2365
mp 925 290 2366
intro 2367
gen 2368
mp 105 290 2369
intro 2370
dne 2371
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
mp 115 2288 2377
intro 2378
= 1168 1
spec 95 0 290
= 1170 1
subst 2382 5 1 290 1174
mp 2380 2381 2383
intro 2384
intro 2385
gen 2386
gen 2387
mp 100 2379 2388
intro 2389
spec 89 1 290
spec 3 1 290
mp 3 2391 2392
intro 2393
gen 2394
mp 92 2390 2395
intro 2396
= 1021 1
spec 84 0 290
mp 2398 2399 1566
intro 2400
gen 2401
mp 87 2397 2402
intro 2403
+ 101 17
* 2405 5
= 2406 1
* 1 18
* 5 2405
= 2409 1
+ 754 64
+ 565 998
= 2412 1
+ 70 64
+ 137 998
+ 137 1
= 2415 2416
spec 66 1 290
spec 65 5 2418
refl 2414
law 2420
subst 2417 64 59 2419 2421
= 2412 1132
spec 65 17 2418
refl 2411
law 2425
subst 2423 754 70 2424 2426
subst 2413 2414 77 2422 2427
* 5 102
+ 565 59
= 2429 2430
spec 73 17 1141
spec 2431 5 2432
subst 2410 2411 77 2428 2433
* 2405 1
* 1 2405
= 2435 2436
spec 66 18 290
spec 2437 1 2438
subst 2407 2408 77 2434 2439
gen 2440
gen 2441
gen 2442
mp 81 2404 2443
intro 2444
* 17 1308
+ 69 201
= 2446 2447
imp 72 2448
all 2449
* 5 1021
* 5 0
+ 59 2452
= 2451 2453
ind 72
* 17 1168
= 2456 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2460 2461
* 17 0
= 1 2463
mul0 5
law 2465
refl 2452
law 2467
subst 2464 2452 0 2466 2468
refl 2459
law 2470
subst 2462 0 2452 2469 2471
= 1 2460
add0 59
law 2474
subst 2473 2459 59 2475 2471
subst 2458 2459 2453 2472 2476
= 2456 70
refl 2451
law 2479
subst 2478 1021 1 1566 2480
subst 2457 59 2453 2477 2481
mp 2454 2455 2482
* 101 1327
= 2484 1
* 17 9
* 101 1325
= 2487 1
+ 68 17
* 101 18
+ 2490 101
= 2491 1
+ 71 17
* 101 17
+ 2494 137
+ 2495 101
= 2496 1
+ 70 17
+ 69 2498
+ 137 101
+ 2494 2500
+ 2494 1
= 2501 2502
mulS 17 1
law 2504
subst 949 201 2498 2505 951
refl 2499
law 2507
subst 2503 2498 201 2506 2508
+ 2495 1
+ 2494 2416
= 2510 2511
* 116 101
+ 2513 5
+ 2514 1
+ 2513 8
= 2515 2516
all 2517
spec 23 69 290
spec 2518 70 2519
spec 2512 17 2520
subst 2497 2499 2447 2509 2521
= 2491 1065
refl 2489
law 2524
subst 2523 68 71 290 2525
subst 2492 2493 2447 2522 2526
mulS 17 8
law 2528
subst 2488 2489 2447 2527 2529
= 2484 377
refl 2446
law 2532
subst 2531 1308 9 1330 2533
subst 2485 2486 2447 2530 2534
intro 2535
gen 2536
mp 2450 2483 2537
gen 2538
gen 2539
mp 75 2445 2540
intro 2541
* 182 5
= 202 2543
imp 65 2544
all 2545
* 1 0
= 2547 48
ind 65
= 2452 1
* 0 5
= 1 2551
spec 49 1 290
refl 48
law 2554
subst 2552 48 0 2553 2555
mul0 1
law 2557
subst 2550 0 48 2556 2558
mp 2548 2549 2559
= 1040 1
+ 59 5
+ 69 17
= 2563 1
+ 64 5
* 6 17
= 1 2566
spec 62 1 290
spec 61 5 2568
refl 2543
law 2570
subst 2567 2543 2565 2569 2571
= 2563 42
refl 2562
law 2574
subst 2573 59 64 290 2575
subst 2564 2565 2543 2572 2576
mulS 5 1
law 2578
subst 2561 2562 2543 2577 2579
intro 2580
gen 2581
mp 2546 2560 2582
gen 2583
mp 67 2542 2584
intro 2585
* 6 182
+ 202 182
= 2587 2588
imp 61 2589
all 2590
* 182 0
+ 2547 0
= 2592 2593
ind 61
* 6 0
= 2596 1
+ 2452 0
= 1 2598
add0 2547
law 2600
refl 2593
law 2602
subst 2599 2593 2547 2601 2603
= 1 2452
refl 2547
law 2606
subst 2605 2547 0 2558 2607
subst 297 2547 2593 2604 2608
mul0 182
law 2610
subst 2597 0 2593 2609 2611
mp 2594 2595 2612
* 157 6
= 2614 1
+ 58 6
* 157 5
+ 2617 157
= 2618 1
+ 60 6
+ 69 5
+ 2621 157
= 2622 1
+ 60 5
s 2624
+ 2621 17
s 2626
= 2627 1
+ 2562 1
s 2629
+ 2563 5
s 2631
= 2632 1
+ 2562 182
+ 2563 6
= 2635 1497
= 1 1040
refl 202
law 2638
subst 2637 202 2562 2579 2639
refl 2634
law 2641
subst 2636 2562 202 2640 2642
= 1 2635
addS 2562 1
law 2645
subst 2644 2634 2630 2646 2642
subst 2633 2634 2588 2643 2647
= 2627 182
+ 2621 1
+ 2461 5
= 2650 2651
+ 2494 5
+ 2653 1
+ 2502 5
= 2654 2655
all 2656
spec 29 59 290
spec 2657 1 2658
spec 2652 5 2659
refl 2625
law 2661
subst 2649 2624 2629 2660 2662
subst 2628 2630 2588 2648 2663
addS 60 5
law 2665
subst 2623 2625 2588 2664 2666
= 2618 1501
refl 2616
law 2669
subst 2668 58 60 290 2670
subst 2619 2620 2588 2667 2671
mulS 6 1
law 2673
subst 2615 2616 2588 2672 2674
intro 2675
gen 2676
mp 2591 2613 2677
gen 2678
mp 63 2586 2679
intro 2680
* 51 182
= 2682 182
imp 56 2683
all 2684
* 51 0
= 2686 0
ind 56
mul0 51
law 2689
mp 2687 2688 2690
* 51 6
= 2692 1
+ 55 51
+ 724 51
= 2695 1
+ 55 0
s 2697
+ 724 0
s 2699
= 2700 1
s 55
s 724
= 2703 182
refl 2702
law 2705
subst 2704 55 1 290 2706
= 2700 182
add0 55
law 2709
refl 2698
law 2711
subst 2708 2697 55 2710 2712
subst 2701 2702 182 2707 2713
addS 55 0
law 2715
subst 2696 2698 182 2714 2716
mulS 51 1
law 2718
subst 2693 2694 182 2717 2719
intro 2720
gen 2721
mp 2685 2691 2722
mp 57 2681 2723
intro 2724
= 1130 1
+ 2547 1
+ 2452 5
= 2728 1
= 2728 13
refl 2727
law 2731
subst 2730 2547 0 2558 2732
subst 2729 2 1 2392 2733
mulS 1 0
law 2735
subst 2726 2727 1 2734 2736
gen 2737
mp 54 2725 2738
intro 2739
* 0 182
= 2741 0
imp 49 2742
all 2743
* 0 0
= 2745 0
ind 49
mul0 0
law 2748
mp 2746 2747 2749
* 0 6
= 2751 1
+ 48 0
+ 2551 0
= 2754 1
add0 48
law 2756
subst 2755 48 0 290 2757
mulS 0 1
law 2759
subst 2752 2753 0 2758 2760
intro 2761
gen 2762
mp 2744 2750 2763
mp 50 2740 2764
intro 2765
= 102 25
imp 2767 379
= 117 8
imp 2769 384
all 2770
spec 40 17 290
spec 2771 5 2772
spec 2768 1 2773
= 124 1
= 1612 1
spec 14 5 1559
subst 2776 13 8 2777 290
subst 2775 42 8 2778 1654
mp 36 2774 2779
intro 2780
gen 2781
gen 2782
gen 2783
mp 47 2766 2784
intro 2785
+ 17 182
= 2787 1308
imp 2788 37
imp 38 2789
all 2790
= 1168 1021
imp 2792 93
ind 38
= 17 1
subst 2382 1021 1 1566 290
subst 2795 1168 1 2796 1515
intro 2797
mp 2793 2794 2798
= 1607 9
inj 25 8
law 2801
+ 101 6
= 2803 1
subst 2804 1308 9 1330 290
= 1 2803
addS 17 1
law 2807
refl 2787
law 2809
subst 2806 2787 1607 2808 2810
subst 1610 2787 9 2805 2811
mp 2800 2802 2812
mp 36 290 2813
intro 2814
intro 2815
gen 2816
mp 2791 2799 2817
gen 2818
gen 2819
mp 41 2786 2820
intro 2821
+ 101 18
= 2823 1
+ 2405 5
= 2825 1
+ 2202 1
+ 17 101
+ 2828 1
+ 17 102
= 2829 2830
spec 1744 17 1745
spec 2831 1 2832
= 2825 13
spec 1623 5 1624
refl 19
law 2836
subst 2834 18 2202 2835 2837
subst 2826 2827 31 2833 2838
= 1 2825
+ 2405 1
+ 101 25
= 2841 2842
= 306 1245
all 2844
spec 23 17 290
spec 2845 5 2846
spec 2843 1 2847
subst 2840 19 20 2848 2837
subst 2824 19 31 2839 2849
gen 2850
gen 2851
gen 2852
mp 35 2822 2853
intro 2854
+ 17 13
+ 124 17
= 1 2857
spec 2845 1 2846
spec 1743 5 2859
refl 26
law 2861
subst 2858 26 2856 2860 2862
= 2823 102
refl 20
law 2865
subst 2864 8 13 1525 2866
subst 2824 2856 26 2863 2867
subst 2826 20 26 2868 2848
gen 2869
gen 2870
gen 2871
mp 30 2855 2872
intro 2873
+ 18 182
+ 17 1308
= 2875 2876
imp 21 2877
all 2878
+ 8 0
+ 5 1021
= 2880 2881
ind 21
+ 18 0
= 2884 1
= 18 25
= 1 1168
refl 1021
law 2888
subst 2887 1021 1 1566 2889
refl 8
law 2891
subst 2886 1 1021 2890 2892
add0 8
law 2894
subst 2885 8 2881 2893 2895
mp 2882 2883 2896
+ 2405 6
= 2898 1
s 19
s 2825
= 2901 1
s 20
s 2823
= 2904 1
+ 17 9
+ 101 1325
= 2907 102
refl 2906
law 2909
subst 2908 9 1308 1333 2910
= 1 2907
addS 17 8
law 2913
subst 2912 2906 2903 2914 2910
subst 2905 2906 2876 2911 2915
= 2901 182
refl 2900
law 2918
subst 2917 19 20 290 2919
subst 2902 2903 2876 2916 2920
addS 18 1
law 2922
subst 2899 2900 2876 2921 2923
intro 2924
gen 2925
mp 2879 2897 2926
gen 2927
gen 2928
mp 24 2874 2929
intro 2930
+ 182 5
= 1308 2932
imp 14 2933
all 2934
= 1021 2
ind 14
+ 0 5
= 1 2938
refl 2
law 2940
subst 2939 2 1 2392 2941
subst 2380 1 2 2942 1566
mp 2936 2937 2943
s 13
+ 6 17
= 1 2946
spec 11 1 290
spec 10 5 2948
refl 2932
law 2950
subst 2947 2932 2945 2949 2951
= 1325 182
refl 9
law 2954
subst 2953 8 13 290 2955
subst 1326 2945 2932 2952 2956
subst 1509 9 2932 2957 1330
intro 2958
gen 2959
mp 2935 2944 2960
gen 2961
mp 16 2931 2962
intro 2963
+ 6 182
s 1308
= 2965 2966
imp 10 2967
all 2968
+ 182 0
= 2970 1563
ind 10
+ 6 0
= 2973 1
subst 1429 1 1021 2890 1451
add0 182
law 2976
subst 2974 182 1563 2975 2977
mp 2971 2972 2978
+ 157 6
= 2980 1
s 7
s 1510
= 2983 1
s 9
s 1325
= 2986 182
refl 2985
law 2988
subst 2987 9 1308 1333 2989
= 2983 182
refl 2982
law 2992
subst 2991 7 9 290 2993
subst 2984 2985 2966 2990 2994
addS 6 1
law 2996
subst 2981 2982 2966 2995 2997
intro 2998
gen 2999
mp 2969 2979 3000
gen 3001
mp 12 2964 3002
intro 3003
+ 0 182
= 3005 182
imp 3 3006
all 3007
+ 0 0
= 3009 0
ind 3
add0 0
law 3012
mp 3010 3011 3013
+ 0 6
= 3015 1
s 2
s 2938
= 3018 182
refl 3017
law 3020
subst 3019 2 1 290 3021
addS 0 1
law 3023
subst 3016 3017 182 3022 3024
intro 3025
gen 3026
mp 3008 3014 3027
mp 4 3004 3028"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (((0 + n0) = (Nat.succ 0)) → False)) → False) → (((((0 = (Nat.succ 0)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False)) → ((((∀ n3 : Nat, ((((n0 + n2) + n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n1 * n2)) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → (((n0 * n2) = (n1 * n2)) → (n0 = n1)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, ((0 + n0) = (Nat.succ 0))) ∧ (((0 = (Nat.succ 0)) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2)))) ∧ ((∃ n3 : Nat, (((n0 + n2) + n3) = (n1 + n2))) → (∃ n3 : Nat, ((n0 + n3) = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n1 * n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n2 = 0) → False) → (((n0 * n2) = (n1 * n2)) → (n0 = n1)))))))))) :=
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
