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
  peanis_table% "v n10
v n1
+ 0 1
v n0
+ 2 3
v n9
v n2
+ 5 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n7
+ 6 13
s 14
+ 15 3
v n8
+ 1 17
= 16 18
imp 19 9
all 20
imp 21 9
imp 22 9
imp 12 23
imp 24 9
v n3
v n4
v n6
* 28 1
* 13 3
+ 29 30
+ 27 31
+ 26 32
v n5
* 13 1
* 28 3
+ 35 36
+ 34 37
+ 6 38
= 33 39
imp 40 9
all 41
imp 42 9
imp 43 9
all 44
imp 45 9
imp 46 9
imp 25 47
imp 48 9
v n12
+ 50 34
+ 51 1
+ 52 3
v n11
+ 54 28
+ 55 6
= 53 56
imp 57 9
all 58
imp 59 9
+ 5 28
+ 6 61
s 62
+ 63 3
+ 0 34
+ 1 65
= 64 66
imp 67 9
all 68
imp 69 9
imp 70 9
imp 60 71
imp 72 9
* 17 1
* 5 3
+ 74 75
+ 26 76
* 5 1
* 17 3
+ 78 79
+ 6 80
= 77 81
imp 82 9
all 83
imp 84 9
imp 85 9
all 86
imp 87 9
+ 3 27
+ 26 89
+ 1 34
+ 6 91
= 90 92
imp 93 9
imp 88 94
imp 95 9
imp 96 9
imp 73 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
imp 49 105
imp 105 49
imp 107 9
imp 106 108
imp 109 9
all 110
all 111
all 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119"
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
= 8 5
bot
imp 55 56
all 57
imp 58 56
all 59
= 5 1
= 25 5
imp 62 56
all 63
imp 64 56
imp 61 65
all 66
all 67
v n3
+ 69 1
= 70 17
imp 71 56
all 72
imp 73 56
= 70 5
imp 75 56
all 76
imp 77 56
imp 65 78
imp 74 79
all 80
all 81
all 82
v n4
+ 84 1
= 85 69
imp 86 56
all 87
imp 88 56
+ 84 17
+ 90 1
+ 69 5
= 91 92
imp 93 56
all 94
imp 95 56
imp 65 96
imp 89 97
all 98
all 99
all 100
all 101
+ 92 1
= 103 18
imp 104 56
all 105
imp 106 56
imp 107 74
all 108
all 109
all 110
v n6
+ 112 17
+ 113 92
+ 114 1
v n5
+ 116 5
+ 117 90
= 115 118
imp 119 56
all 120
imp 121 56
+ 112 69
+ 123 1
+ 116 84
= 124 125
imp 126 56
all 127
imp 128 56
imp 122 129
imp 129 122
imp 131 56
imp 130 132
imp 133 56
all 134
all 135
all 136
all 137
all 138
all 139
s 92
+ 141 1
= 142 18
imp 143 56
all 144
imp 145 56
s 69
+ 147 1
= 148 17
imp 149 56
all 150
imp 151 56
imp 146 152
all 153
all 154
all 155
s 84
+ 157 1
= 158 69
imp 159 56
all 160
imp 161 56
s 90
+ 163 1
= 164 92
imp 165 56
all 166
imp 167 56
imp 65 168
imp 162 169
all 170
all 171
all 172
all 173
s 114
+ 175 1
= 176 118
imp 177 56
all 178
imp 179 56
s 123
+ 181 1
= 182 125
imp 183 56
all 184
imp 185 56
imp 180 186
imp 186 180
imp 188 56
imp 187 189
imp 190 56
all 191
all 192
all 193
all 194
all 195
all 196
= 70 18
+ 112 5
+ 199 1
+ 116 17
= 200 201
imp 202 56
all 203
imp 204 56
imp 129 205
imp 198 206
all 207
all 208
all 209
all 210
all 211
all 212
+ 5 17
+ 1 69
= 214 215
imp 198 216
all 217
all 218
all 219
all 220
+ 199 69
+ 222 1
+ 201 84
= 223 224
imp 225 56
all 226
imp 227 56
+ 112 92
+ 229 1
+ 116 90
= 230 231
imp 232 56
all 233
imp 234 56
imp 228 235
imp 235 228
imp 237 56
imp 236 238
imp 239 56
all 240
all 241
all 242
all 243
all 244
all 245
+ 84 116
s 247
+ 248 1
+ 69 112
= 249 250
imp 251 56
all 252
imp 253 56
+ 17 116
s 255
+ 256 1
+ 5 112
= 257 258
imp 259 56
all 260
imp 261 56
imp 254 262
imp 198 263
all 264
all 265
all 266
all 267
all 268
all 269
+ 84 201
s 271
+ 272 1
+ 69 199
= 273 274
imp 275 56
all 276
imp 277 56
+ 90 116
s 279
+ 280 1
+ 92 112
= 281 282
imp 283 56
all 284
imp 285 56
imp 278 286
imp 286 278
imp 288 56
imp 287 289
imp 290 56
all 291
all 292
all 293
all 294
all 295
all 296
+ 84 69
= 201 298
+ 116 1
+ 84 5
= 300 301
imp 198 302
imp 299 303
all 304
all 305
all 306
all 307
all 308
all 309
+ 116 69
+ 311 85
+ 90 117
= 312 313
imp 198 314
all 315
all 316
all 317
all 318
all 319
all 320
v n12
+ 322 116
+ 323 5
+ 324 1
v n11
+ 326 112
+ 327 17
= 325 328
imp 329 56
all 330
imp 331 56
v n9
+ 333 112
+ 17 334
s 335
+ 336 1
v n10
+ 338 116
+ 5 339
= 337 340
imp 341 56
all 342
imp 343 56
imp 344 56
imp 332 345
imp 346 56
v n8
* 348 5
* 333 1
+ 349 350
+ 69 351
* 333 5
* 348 1
+ 353 354
+ 17 355
= 352 356
imp 357 56
all 358
imp 359 56
imp 360 56
all 361
imp 362 56
+ 1 84
+ 69 364
+ 5 116
+ 17 366
= 365 367
imp 368 56
imp 363 369
imp 370 56
imp 371 56
imp 347 372
imp 373 56
imp 374 56
all 375
imp 376 56
imp 377 56
all 378
imp 379 56
+ 338 5
+ 381 1
+ 333 17
= 382 383
imp 384 56
all 385
imp 386 56
v n7
+ 17 388
s 389
+ 390 1
+ 5 348
= 391 392
imp 393 56
all 394
imp 395 56
imp 396 56
imp 387 397
imp 398 56
* 112 5
* 388 1
+ 400 401
+ 84 402
+ 69 403
* 388 5
* 112 1
+ 405 406
+ 116 407
+ 17 408
= 404 409
imp 410 56
all 411
imp 412 56
imp 413 56
all 414
imp 415 56
imp 416 56
imp 399 417
imp 418 56
imp 380 419
imp 419 380
hyp
+ 326 84
+ 423 5
+ 424 1
+ 69 84
+ 339 426
= 425 427
imp 428 56
all 429
imp 430 56
+ 348 116
+ 426 432
s 433
+ 434 1
+ 333 84
+ 5 436
= 435 437
imp 438 56
all 439
imp 440 56
imp 441 56
imp 431 442
imp 443 56
+ 405 354
+ 247 445
+ 349 401
+ 17 447
= 446 448
imp 449 56
all 450
imp 451 56
imp 452 56
all 453
imp 454 56
+ 17 215
+ 17 69
+ 457 84
+ 5 458
= 456 459
imp 460 56
imp 455 461
imp 462 56
imp 463 56
imp 444 464
imp 465 56
imp 466 56
all 467
imp 468 56
spec 378 214 422
+ 338 69
+ 5 84
+ 471 472
+ 473 1
+ 436 457
= 474 475
imp 476 56
all 477
imp 478 56
+ 388 84
+ 457 480
s 481
+ 482 1
+ 348 69
+ 472 484
= 483 485
imp 486 56
all 487
imp 488 56
imp 489 56
imp 479 490
imp 491 56
+ 426 402
+ 255 407
= 493 494
imp 495 56
all 496
imp 497 56
imp 498 56
all 499
imp 500 56
+ 215 17
+ 5 502
+ 214 69
+ 1 504
= 503 505
imp 506 56
imp 501 507
imp 508 56
imp 509 56
imp 492 510
imp 511 56
spec 467 215 422
imp 479 387
imp 387 479
imp 515 56
imp 514 516
+ 423 18
+ 518 1
+ 381 426
= 519 520
imp 521 56
all 522
imp 523 56
+ 326 17
+ 525 1
= 526 471
imp 527 56
all 528
imp 529 56
imp 524 530
imp 530 524
imp 532 56
imp 531 533
imp 534 56
+ 322 17
+ 536 92
+ 537 1
+ 326 5
+ 539 90
= 538 540
imp 541 56
all 542
imp 543 56
+ 322 69
+ 545 1
= 546 423
imp 547 56
all 548
imp 549 56
imp 544 550
imp 550 544
imp 552 56
imp 551 553
imp 554 56
all 555
v n13
+ 557 17
+ 558 92
+ 559 1
+ 322 5
+ 561 201
= 560 562
imp 563 56
all 564
imp 565 56
+ 557 69
+ 567 1
= 568 323
imp 569 56
all 570
imp 571 56
imp 566 572
imp 572 566
imp 574 56
imp 573 575
imp 576 56
all 577
all 578
v n14
+ 580 17
+ 581 92
+ 582 1
+ 557 5
+ 584 90
= 583 585
imp 586 56
all 587
imp 588 56
+ 580 69
+ 590 1
+ 557 84
= 591 592
imp 593 56
all 594
imp 595 56
imp 589 596
imp 596 589
imp 598 56
imp 597 599
imp 600 56
all 601
all 602
all 603
v n15
+ 605 17
+ 606 92
+ 607 1
= 608 118
imp 609 56
all 610
imp 611 56
+ 605 69
+ 613 1
= 614 125
imp 615 56
all 616
imp 617 56
imp 612 618
imp 618 612
imp 620 56
imp 619 621
imp 622 56
all 623
all 624
all 625
all 626
spec 139 333 422
spec 627 348 628
spec 604 5 629
spec 579 1 630
spec 556 17 631
spec 535 69 632
mp 515 422 422
intro 634
intro 635
mp 517 633 636
intro 637
dne 638
mp 387 639 422
mp 479 422 640
imp 489 396
imp 396 489
imp 643 56
imp 642 644
+ 348 5
+ 426 646
s 647
+ 648 1
+ 18 436
= 649 650
imp 651 56
all 652
imp 653 56
+ 69 348
s 655
+ 656 1
+ 17 333
= 657 658
imp 659 56
all 660
imp 661 56
imp 654 662
imp 662 654
imp 664 56
imp 663 665
imp 666 56
+ 333 5
+ 90 668
s 669
+ 670 1
+ 338 17
+ 92 672
= 671 673
imp 674 56
all 675
imp 676 56
+ 84 333
s 678
+ 679 1
+ 69 338
= 680 681
imp 682 56
all 683
imp 684 56
imp 677 685
imp 685 677
imp 687 56
imp 686 688
imp 689 56
all 690
+ 201 92
s 692
+ 693 1
+ 301 525
= 694 695
imp 696 56
all 697
imp 698 56
s 311
+ 700 1
+ 84 326
= 701 702
imp 703 56
all 704
imp 705 56
imp 699 706
imp 706 699
imp 708 56
imp 707 709
imp 710 56
all 711
all 712
+ 388 17
+ 714 92
s 715
+ 716 1
= 717 118
imp 718 56
all 719
imp 720 56
+ 388 69
s 722
+ 723 1
= 724 125
imp 725 56
all 726
imp 727 56
imp 721 728
imp 728 721
imp 730 56
imp 729 731
imp 732 56
all 733
all 734
all 735
all 736
spec 196 5 422
spec 737 1 738
spec 194 388 739
spec 713 112 740
spec 691 17 741
spec 667 69 742
mp 643 422 422
intro 744
intro 745
mp 645 743 746
intro 747
dne 748
mp 396 749 422
mp 489 641 750
intro 751
mp 492 422 752
+ 250 447
= 446 754
imp 755 56
all 756
imp 757 56
imp 758 56
all 759
imp 760 56
+ 116 112
+ 762 351
+ 84 388
+ 764 355
= 763 765
imp 766 56
all 767
imp 768 56
imp 769 56
all 770
imp 771 56
* 388 17
+ 773 354
+ 247 774
* 348 17
+ 776 401
+ 250 777
= 775 778
imp 779 56
all 780
imp 781 56
spec 770 5 422
spec 780 1 422
+ 773 349
+ 247 785
= 786 1
+ 116 785
+ 84 788
= 789 1
+ 776 405
+ 112 791
+ 69 792
= 793 1
* 1 112
* 5 388
+ 796 255
+ 795 797
+ 250 791
= 1 799
= 799 1
+ 795 796
+ 255 802
* 17 348
+ 796 804
+ 250 805
= 806 1
+ 796 116
+ 795 808
+ 17 809
+ 804 112
+ 796 811
+ 69 812
= 813 1
+ 17 808
+ 795 815
+ 69 811
+ 796 817
+ 796 1
= 818 819
+ 804 1
+ 69 821
+ 804 70
= 822 823
+ 84 8
+ 5 85
= 825 826
all 827
spec 34 17 422
spec 828 796 829
spec 824 116 830
refl 816
law 832
subst 820 815 797 831 833
+ 69 819
+ 796 70
= 835 836
spec 828 795 829
spec 837 808 838
subst 814 816 798 834 839
+ 116 802
+ 17 841
+ 112 805
+ 69 843
= 844 70
= 843 1
+ 116 796
+ 795 847
+ 112 804
+ 796 849
= 850 819
+ 112 1
+ 1 112
= 852 853
spec 15 116 422
spec 854 796 855
refl 848
law 857
subst 851 847 808 856 858
+ 112 819
+ 796 852
= 860 861
+ 388 8
+ 388 1
+ 5 864
= 863 865
all 866
spec 34 116 422
spec 867 795 868
spec 862 796 869
subst 846 848 809 859 870
refl 842
law 872
subst 845 841 809 871 873
+ 250 1
+ 69 852
= 875 876
+ 301 1
= 878 825
all 879
spec 23 17 422
spec 880 116 881
spec 877 802 882
subst 807 842 810 874 883
subst 807 810 798 840 884
= 799 875
= 791 1
+ 796 795
+ 1 804
= 821 889
spec 15 796 422
spec 890 795 891
+ 796 406
+ 804 405
= 894 821
* 1 388
= 401 896
spec 53 112 422
spec 897 1 898
refl 893
law 900
subst 895 406 795 899 901
+ 1 405
= 791 903
* 1 348
= 354 905
spec 53 388 422
spec 906 5 907
refl 407
law 909
subst 904 405 796 908 910
subst 887 893 888 902 911
subst 887 888 802 892 912
refl 494
law 914
subst 886 407 802 913 915
subst 801 803 798 885 916
subst 800 494 798 917 915
= 793 70
= 792 1
= 792 852
refl 408
law 922
subst 921 407 802 913 923
subst 920 841 809 871 924
refl 409
law 926
subst 919 408 809 925 927
subst 794 810 798 840 928
subst 794 798 494 918 929
subst 790 409 494 930 422
* 5 112
+ 932 426
+ 896 933
= 1 789
+ 932 84
+ 896 936
+ 69 937
* 5 348
* 17 388
+ 940 116
+ 939 941
+ 84 942
= 943 1
+ 69 936
+ 896 945
+ 84 941
+ 939 947
+ 939 1
= 948 949
+ 940 1
+ 84 951
+ 940 85
= 952 953
+ 116 8
+ 5 300
= 955 956
all 957
spec 34 69 422
spec 958 932 959
spec 954 84 960
refl 946
law 962
subst 950 945 933 961 963
+ 84 949
+ 939 85
= 965 966
spec 958 896 959
spec 967 936 968
subst 944 946 934 964 969
= 789 85
= 788 1
+ 896 932
+ 84 973
+ 939 940
+ 116 975
= 976 1
+ 84 932
+ 896 978
+ 116 940
+ 939 980
= 981 949
+ 1 116
= 300 983
spec 15 84 422
spec 984 932 985
refl 979
law 987
subst 982 978 936 986 988
+ 116 949
+ 939 300
= 990 991
+ 112 8
+ 5 852
= 993 994
all 995
spec 34 84 422
spec 996 896 997
spec 992 932 998
subst 977 979 937 989 999
= 788 300
= 785 1
+ 932 896
+ 1 940
= 951 1004
spec 15 932 422
spec 1005 896 1006
+ 932 401
+ 940 349
= 1009 951
spec 906 1 907
refl 1008
law 1012
subst 1010 401 896 1011 1013
+ 1 349
= 785 1015
spec 897 5 898
refl 402
law 1018
subst 1016 400 932 1017 1019
subst 1002 1008 1003 1014 1020
subst 1002 1003 973 1007 1021
refl 403
law 1023
subst 1001 402 973 1022 1024
subst 972 974 937 1000 1025
refl 404
law 1027
subst 971 403 937 1026 1028
subst 790 938 934 970 1029
subst 935 404 934 1030 1028
+ 426 973
+ 247 975
= 1033 1
+ 69 974
+ 84 976
= 1036 85
refl 1035
law 1038
subst 1037 974 937 1000 1039
+ 247 1
+ 84 300
= 1041 1042
+ 117 1
= 1044 955
all 1045
spec 23 69 422
spec 1046 84 1047
spec 1043 973 1048
subst 1034 1035 938 1040 1049
subst 1034 938 934 970 1050
= 786 1041
refl 493
law 1053
subst 1052 402 973 1022 1054
subst 787 1032 934 1051 1055
subst 787 934 404 1031 1056
subst 787 404 494 931 1057
mp 495 784 1058
intro 1059
mp 782 783 1060
intro 1061
mp 772 422 1062
intro 1063
gen 1064
mp 412 422 1065
intro 1066
dne 1067
mp 761 422 1068
intro 1069
gen 1070
mp 415 422 1071
intro 1072
dne 1073
mp 501 422 1074
+ 472 69
+ 17 1076
= 1077 1
+ 5 457
+ 1 1079
= 1 459
= 459 8
+ 457 1
+ 17 70
= 1083 1084
+ 69 8
= 103 1086
all 1087
spec 23 5 422
spec 1088 17 1089
spec 1085 69 1090
refl 505
law 1092
subst 1082 504 1079 1091 1093
subst 1081 505 1080 1094 1093
+ 1 457
+ 5 1096
+ 5 70
= 1086 1098
all 1099
spec 34 5 422
spec 1100 1 1101
spec 32 457 1102
= 1077 25
= 1076 1
+ 69 17
+ 1 1106
+ 5 298
= 1108 8
= 85 364
spec 15 69 422
spec 1110 17 1111
refl 1107
law 1113
subst 1109 1106 457 1112 1114
+ 472 1
= 1116 826
spec 23 1 422
spec 22 69 1118
spec 1117 17 1119
subst 1105 1107 1096 1115 1120
refl 503
law 1122
subst 1104 502 1096 1121 1123
subst 1078 1097 1080 1103 1124
subst 1078 1080 505 1095 1125
mp 506 1075 1126
intro 1127
mp 509 753 1128
intro 1129
mp 512 513 1130
intro 1131
mp 469 470 1132
intro 1133
intro 1134
mp 396 422 422
intro 1136
intro 1137
mp 398 422 1138
intro 1139
dne 1140
mp 396 1135 1141
intro 1142
mp 387 422 422
intro 1144
intro 1145
mp 398 422 1146
intro 1147
dne 1148
mp 387 1143 1149
intro 1150
mp 399 1151 422
intro 1152
mp 416 422 422
intro 1154
intro 1155
mp 418 422 1156
intro 1157
dne 1158
mp 416 1153 1159
intro 1160
mp 399 422 422
intro 1162
intro 1163
mp 418 422 1164
intro 1165
dne 1166
mp 399 1161 1167
intro 1168
mp 419 1169 422
intro 1170
mp 421 422 1171
imp 662 56
imp 530 1173
imp 1174 56
+ 116 445
+ 84 1176
+ 112 447
+ 69 1178
= 1177 1179
imp 1180 56
all 1181
imp 1182 56
imp 1183 56
all 1184
imp 1185 56
imp 1186 56
imp 1175 1187
imp 1188 56
imp 685 56
imp 550 1190
imp 1191 56
+ 112 351
+ 116 1193
+ 388 355
+ 84 1195
= 1194 1196
imp 1197 56
all 1198
imp 1199 56
imp 1200 56
all 1201
imp 1202 56
imp 1203 56
imp 1192 1204
imp 1205 56
+ 322 366
+ 1207 1
+ 17 112
+ 326 1209
= 1208 1210
imp 1211 56
all 1212
imp 1213 56
+ 366 17
+ 364 69
= 1215 1216
+ 1209 1
+ 366 84
= 1218 1219
+ 557 1209
+ 1221 1
+ 69 388
+ 322 1223
= 1222 1224
imp 1225 56
all 1226
imp 1227 56
+ 584 1
= 1229 323
imp 1230 56
all 1231
imp 1232 56
imp 1228 1233
imp 1220 1234
+ 1223 1
+ 1209 5
= 1236 1237
+ 580 1223
+ 1239 1
+ 84 348
+ 557 1241
= 1240 1242
imp 1243 56
all 1244
imp 1245 56
+ 580 5
+ 1247 1
= 1248 558
imp 1249 56
all 1250
imp 1251 56
imp 1246 1252
imp 1238 1253
all 1254
+ 1241 1
= 1256 18
+ 116 333
+ 580 1258
= 614 1259
imp 1260 56
all 1261
imp 1262 56
+ 605 5
+ 1264 1
= 1265 581
imp 1266 56
all 1267
imp 1268 56
imp 1263 1269
imp 1257 1270
all 1271
all 1272
v n16
+ 1274 69
+ 1275 1
+ 605 84
= 1276 1277
imp 1278 56
all 1279
imp 1280 56
+ 1274 5
+ 1282 1
= 1283 606
imp 1284 56
all 1285
imp 1286 56
imp 1281 1287
imp 198 1288
all 1289
all 1290
all 1291
v n17
+ 1293 69
+ 1294 1
= 1295 125
imp 1296 56
all 1297
imp 1298 56
+ 1293 5
+ 1300 1
= 1301 201
imp 1302 56
all 1303
imp 1304 56
imp 1299 1305
imp 198 1306
all 1307
all 1308
all 1309
all 1310
spec 212 326 422
spec 1311 338 1312
spec 1292 366 1313
spec 1273 364 1314
spec 1255 69 1315
spec 1235 17 1316
+ 69 1209
= 85 1318
+ 1209 69
= 1320 364
imp 1319 1321
= 472 983
imp 302 1323
all 1324
= 852 18
= 214 853
imp 1326 1327
all 1328
all 1329
spec 220 69 422
spec 1330 17 1331
spec 1325 366 1332
spec 1322 364 1333
mp 368 1334 422
mp 1217 1317 1335
imp 332 1214
imp 1214 332
imp 1338 56
imp 1337 1339
+ 584 17
+ 1341 1
+ 322 388
+ 1343 69
= 1342 1344
imp 1345 56
all 1346
imp 1347 56
+ 557 18
+ 1349 1
= 1350 1224
imp 1351 56
all 1352
imp 1353 56
imp 1348 1354
imp 1354 1348
imp 1356 56
imp 1355 1357
imp 1358 56
+ 1247 69
+ 1360 1
+ 558 84
= 1361 1362
imp 1363 56
all 1364
imp 1365 56
+ 580 92
+ 1367 1
+ 557 90
= 1368 1369
imp 1370 56
all 1371
imp 1372 56
imp 1366 1373
imp 1373 1366
imp 1375 56
imp 1374 1376
imp 1377 56
all 1378
+ 1264 69
+ 1380 1
+ 581 116
= 1381 1382
imp 1383 56
all 1384
imp 1385 56
+ 605 92
+ 1387 1
+ 580 201
= 1388 1389
imp 1390 56
all 1391
imp 1392 56
imp 1386 1393
imp 1393 1386
imp 1395 56
imp 1394 1396
imp 1397 56
all 1398
all 1399
+ 1282 69
+ 1401 1
+ 606 84
= 1402 1403
imp 1404 56
all 1405
imp 1406 56
+ 1274 92
+ 1408 1
+ 605 90
= 1409 1410
imp 1411 56
all 1412
imp 1413 56
imp 1407 1414
imp 1414 1407
imp 1416 56
imp 1415 1417
imp 1418 56
all 1419
all 1420
all 1421
+ 1300 69
+ 1423 1
= 1424 224
imp 1425 56
all 1426
imp 1427 56
+ 1293 92
+ 1429 1
= 1430 231
imp 1431 56
all 1432
imp 1433 56
imp 1428 1434
imp 1434 1428
imp 1436 56
imp 1435 1437
imp 1438 56
all 1439
all 1440
all 1441
all 1442
spec 245 326 422
spec 1443 338 1444
spec 1422 5 1445
spec 1400 1 1446
spec 1379 116 1447
spec 1359 84 1448
mp 1337 422 422
intro 1450
intro 1451
mp 1340 1449 1452
intro 1453
dne 1454
mp 332 1455 422
mp 1214 1336 1456
mp 550 422 1457
+ 1209 333
s 1459
+ 1460 1
+ 366 338
= 1461 1462
imp 1463 56
all 1464
imp 1465 56
+ 1223 338
s 1467
+ 1468 1
+ 1209 326
= 1469 1470
imp 1471 56
all 1472
imp 1473 56
+ 116 338
s 1475
+ 1476 1
+ 5 326
= 1477 1478
imp 1479 56
all 1480
imp 1481 56
imp 1474 1482
imp 1220 1483
+ 1241 326
s 1485
+ 1486 1
+ 1223 322
= 1487 1488
imp 1489 56
all 1490
imp 1491 56
+ 17 326
s 1493
+ 1494 1
+ 5 322
= 1495 1496
imp 1497 56
all 1498
imp 1499 56
imp 1492 1500
imp 1238 1501
all 1502
+ 1258 322
s 1504
+ 1505 1
+ 69 557
= 1506 1507
imp 1508 56
all 1509
imp 1510 56
+ 17 322
s 1512
+ 1513 1
+ 5 557
= 1514 1515
imp 1516 56
all 1517
imp 1518 56
imp 1511 1519
imp 1257 1520
all 1521
all 1522
+ 84 557
s 1524
+ 1525 1
+ 69 580
= 1526 1527
imp 1528 56
all 1529
imp 1530 56
+ 17 557
s 1532
+ 1533 1
+ 5 580
= 1534 1535
imp 1536 56
all 1537
imp 1538 56
imp 1531 1539
imp 198 1540
all 1541
all 1542
all 1543
+ 69 605
= 249 1545
imp 1546 56
all 1547
imp 1548 56
+ 5 605
= 257 1550
imp 1551 56
all 1552
imp 1553 56
imp 1549 1554
imp 198 1555
all 1556
all 1557
all 1558
all 1559
spec 269 333 422
spec 1560 348 1561
spec 1544 366 1562
spec 1523 364 1563
spec 1503 69 1564
spec 1484 17 1565
mp 1217 1566 1335
imp 344 1466
imp 1466 344
imp 1569 56
imp 1568 1570
+ 338 388
+ 69 1572
s 1573
+ 1574 1
+ 17 539
= 1575 1576
imp 1577 56
all 1578
imp 1579 56
+ 18 326
= 1469 1581
imp 1582 56
all 1583
imp 1584 56
imp 1580 1585
imp 1585 1580
imp 1587 56
imp 1586 1588
imp 1589 56
+ 84 525
s 1591
+ 1592 1
+ 69 561
= 1593 1594
imp 1595 56
all 1596
imp 1597 56
+ 90 326
s 1599
+ 1600 1
+ 92 322
= 1601 1602
imp 1603 56
all 1604
imp 1605 56
imp 1598 1606
imp 1606 1598
imp 1608 56
imp 1607 1609
imp 1610 56
all 1611
+ 116 536
s 1613
+ 1614 1
+ 69 584
= 1615 1616
imp 1617 56
all 1618
imp 1619 56
+ 201 322
s 1621
+ 1622 1
+ 92 557
= 1623 1624
imp 1625 56
all 1626
imp 1627 56
imp 1620 1628
imp 1628 1620
imp 1630 56
imp 1629 1631
imp 1632 56
all 1633
all 1634
+ 84 558
s 1636
+ 1637 1
+ 69 1247
= 1638 1639
imp 1640 56
all 1641
imp 1642 56
+ 90 557
s 1644
+ 1645 1
+ 92 580
= 1646 1647
imp 1648 56
all 1649
imp 1650 56
imp 1643 1651
imp 1651 1643
imp 1653 56
imp 1652 1654
imp 1655 56
all 1656
all 1657
all 1658
+ 69 1264
= 273 1660
imp 1661 56
all 1662
imp 1663 56
+ 92 605
= 281 1665
imp 1666 56
all 1667
imp 1668 56
imp 1664 1669
imp 1669 1664
imp 1671 56
imp 1670 1672
imp 1673 56
all 1674
all 1675
all 1676
all 1677
spec 296 333 422
spec 1678 348 1679
spec 1659 5 1680
spec 1635 1 1681
spec 1612 116 1682
spec 1590 84 1683
mp 1568 422 422
intro 1685
intro 1686
mp 1571 1684 1687
intro 1688
dne 1689
mp 344 1690 422
mp 1466 1567 1691
mp 685 1458 1692
intro 1693
mp 1192 422 1694
* 338 1
+ 353 1696
+ 388 1697
+ 112 1698
* 338 5
+ 1700 350
+ 348 1701
+ 116 1702
= 1699 1703
imp 1704 56
all 1705
imp 1706 56
imp 1707 56
all 1708
imp 1709 56
* 326 1
+ 1700 1711
+ 348 1712
+ 388 1713
* 326 5
+ 1715 1696
+ 333 1716
+ 112 1717
= 1714 1718
imp 1719 56
all 1720
imp 1721 56
imp 1722 56
all 1723
imp 1724 56
* 333 17
+ 1726 1696
+ 388 1727
+ 112 1728
* 338 17
+ 1730 350
+ 348 1731
+ 116 1732
= 1729 1733
imp 1734 56
all 1735
imp 1736 56
spec 1723 5 422
spec 1735 1 422
+ 1223 1193
+ 1209 1195
= 1740 1741
+ 116 1209
+ 84 1223
= 1743 1744
+ 112 1223
+ 116 1241
= 1746 1747
+ 1730 353
+ 348 1749
+ 1223 1750
= 1256 1751
+ 116 1750
= 852 1753
imp 1752 1754
imp 1748 1755
+ 388 1241
+ 112 1258
= 1757 1758
+ 1258 1
+ 1241 5
= 1760 1761
= 864 199
imp 1762 1763
imp 1759 1764
all 1765
+ 348 17
+ 112 338
+ 388 1768
= 1767 1769
+ 1768 1
= 1771 18
+ 348 1
+ 388 5
= 1773 1774
imp 1772 1775
imp 1770 1776
all 1777
all 1778
= 383 484
+ 333 1
= 1781 646
imp 198 1782
imp 1780 1783
all 1784
all 1785
all 1786
= 672 298
+ 338 1
= 1789 301
imp 198 1790
imp 1788 1791
all 1792
all 1793
all 1794
all 1795
spec 309 116 422
spec 1796 84 1797
spec 1787 1223 1798
spec 1779 1209 1799
spec 1766 1195 1800
spec 1756 1193 1801
mp 1745 1802 422
+ 722 1193
+ 113 1195
= 1804 1805
+ 1223 113
+ 1209 722
= 1807 1808
+ 1241 722
+ 348 84
+ 1223 1811
= 1810 1812
+ 1811 1
+ 722 1750
= 1814 1815
imp 1816 1752
imp 1813 1817
+ 1258 1811
+ 333 116
+ 1241 1820
= 1819 1821
+ 1820 1
+ 1811 5
= 1823 1824
imp 1825 1762
imp 1822 1826
all 1827
+ 1768 17
+ 338 112
+ 1258 1830
= 1829 1831
+ 1830 1
= 1833 18
+ 1258 5
= 1771 1835
imp 1834 1836
imp 1832 1837
all 1838
all 1839
+ 388 326
+ 1841 17
+ 1768 69
= 1842 1843
+ 1841 1
+ 1768 5
= 1845 1846
imp 198 1847
imp 1844 1848
all 1849
all 1850
all 1851
+ 348 322
+ 1853 17
= 1854 298
+ 1853 1
= 1856 301
imp 198 1857
imp 1855 1858
all 1859
all 1860
all 1861
all 1862
spec 309 1223 422
spec 1863 1209 1864
spec 1852 722 1865
spec 1840 113 1866
spec 1828 1195 1867
spec 1818 1193 1868
= 1810 1
+ 112 388
+ 69 1871
+ 17 1872
= 1 1812
= 1812 1
+ 1209 1223
+ 1223 1241
= 1877 1
+ 17 1746
+ 69 1757
= 1880 70
+ 388 85
+ 84 864
= 1882 1883
+ 348 8
+ 5 1773
= 1885 1886
all 1887
spec 34 112 422
spec 1888 69 1889
spec 1884 388 1890
refl 1879
law 1892
subst 1881 1746 1872 1891 1893
+ 69 864
= 1236 1895
spec 880 112 881
spec 1896 1223 1897
subst 1878 1879 1873 1894 1898
= 1812 1236
+ 1 348
= 1773 1901
spec 15 388 422
spec 1902 69 1903
refl 1808
law 1905
subst 1900 722 1223 1904 1906
subst 1875 1876 1873 1899 1907
subst 1874 1808 1873 1908 1906
+ 1223 1209
+ 1241 1223
= 1911 1
+ 17 1871
+ 69 1913
+ 84 70
+ 69 85
= 1915 1916
spec 958 17 959
spec 1917 1871 1918
+ 388 1209
+ 69 1920
+ 348 1223
+ 84 1922
= 1923 85
= 1922 1
+ 388 112
+ 17 1926
+ 348 388
+ 69 1928
= 1929 70
spec 1902 112 1903
refl 1927
law 1932
subst 1930 1926 1871 1931 1933
+ 348 70
+ 69 1773
= 1935 1936
+ 333 8
+ 5 1781
= 1938 1939
all 1940
spec 34 388 422
spec 1941 17 1942
spec 1937 112 1943
subst 1925 1927 1913 1934 1944
refl 1921
law 1946
subst 1924 1920 1913 1945 1947
+ 84 1773
= 1256 1949
spec 1046 388 1047
spec 1950 1209 1951
subst 1912 1921 1914 1948 1952
subst 1912 1914 1873 1919 1953
= 1810 1256
+ 1 388
= 864 1956
spec 15 112 422
spec 1957 17 1958
refl 1807
law 1960
subst 1955 113 1209 1959 1961
subst 1870 1910 1873 1954 1962
subst 1870 1873 1808 1909 1963
mp 1809 1869 1964
+ 69 1749
= 85 1966
+ 1811 864
= 1968 1815
imp 1967 1969
+ 1820 1773
+ 1811 668
= 1971 1972
imp 302 1973
all 1974
+ 1830 1781
+ 383 381
= 1976 1977
imp 1326 1978
all 1979
all 1980
+ 326 69
+ 1982 1789
+ 672 539
= 1983 1984
imp 198 1985
all 1986
all 1987
all 1988
+ 545 85
+ 90 561
= 1990 1991
imp 198 1992
all 1993
all 1994
all 1995
all 1996
spec 320 388 422
spec 1997 112 1998
spec 1989 69 1999
spec 1981 17 2000
spec 1975 355 2001
spec 1970 351 2002
mp 357 2003 422
mp 1806 1965 2004
mp 1742 1803 2005
mp 1197 1739 2006
intro 2007
mp 1737 1738 2008
intro 2009
mp 1725 422 2010
intro 2011
gen 2012
mp 359 422 2013
intro 2014
dne 2015
mp 1710 422 2016
intro 2017
gen 2018
mp 362 422 2019
intro 2020
dne 2021
mp 1203 1695 2022
intro 2023
intro 2024
mp 344 422 422
intro 2026
intro 2027
mp 346 422 2028
intro 2029
dne 2030
mp 344 2025 2031
intro 2032
mp 332 422 422
intro 2034
intro 2035
mp 346 422 2036
intro 2037
dne 2038
mp 332 2033 2039
intro 2040
mp 347 2041 422
intro 2042
mp 368 422 422
intro 2044
intro 2045
mp 370 422 2046
intro 2047
dne 2048
mp 368 2043 2049
intro 2050
mp 363 422 422
intro 2052
intro 2053
mp 370 422 2054
intro 2055
dne 2056
mp 363 2051 2057
intro 2058
mp 371 422 422
intro 2060
intro 2061
mp 373 422 2062
intro 2063
dne 2064
mp 371 2059 2065
intro 2066
mp 347 422 422
intro 2068
intro 2069
mp 373 422 2070
intro 2071
dne 2072
mp 347 2067 2073
intro 2074
mp 374 2075 422
mp 1206 422 2076
intro 2077
gen 2078
mp 376 422 2079
intro 2080
dne 2081
mp 1189 422 2082
intro 2083
gen 2084
mp 379 422 2085
intro 2086
dne 2087
intro 2088
mp 420 1172 2089
intro 2090
gen 2091
gen 2092
gen 2093
gen 2094
gen 2095
gen 2096
gen 2097
gen 2098
gen 2099
gen 2100
intro 2101
+ 112 84
+ 2103 117
= 2104 1
+ 125 70
+ 112 116
+ 2107 301
= 2108 1
+ 125 18
+ 2107 1106
= 2111 1
+ 17 247
+ 5 2113
+ 311 113
= 1 2115
= 2115 1
+ 17 84
+ 2118 366
+ 69 116
+ 2120 1209
= 2121 1
+ 5 247
+ 17 2123
+ 69 25
= 2125 1084
spec 828 5 829
spec 2126 247 2127
+ 84 366
+ 17 2129
+ 69 1743
= 2131 70
+ 116 25
+ 17 300
= 2133 2134
spec 996 5 997
spec 2135 116 2136
refl 2130
law 2138
subst 2132 2129 2123 2137 2139
+ 2120 1
+ 69 300
= 2141 2142
spec 880 84 881
spec 2143 366 2144
subst 2122 2130 2124 2140 2145
subst 2122 2124 2114 2128 2146
+ 2118 117
+ 2120 113
= 2149 2141
spec 854 5 855
refl 2148
law 2152
subst 2150 117 366 2151 2153
+ 1 113
= 2115 2155
spec 984 17 985
refl 313
law 2158
subst 2156 90 2118 2157 2159
subst 2117 2148 2119 2154 2160
subst 2117 2119 2114 2147 2161
subst 2116 313 2114 2162 2159
+ 247 214
+ 762 457
= 2165 1
+ 5 255
+ 84 2167
+ 17 250
+ 116 2169
= 2170 1
+ 84 255
+ 5 2172
+ 116 250
+ 17 2174
= 2175 25
+ 116 70
= 2177 2142
spec 996 17 997
spec 2178 116 2179
refl 2173
law 2181
subst 2176 2172 2113 2180 2182
spec 2135 255 2136
subst 2171 2173 2114 2183 2184
+ 116 214
+ 84 2186
+ 112 457
+ 116 2188
= 2189 300
= 2188 1
+ 5 201
+ 17 123
= 2193 25
spec 854 17 855
refl 2192
law 2196
subst 2194 201 255 2195 2197
+ 112 25
+ 17 852
= 2199 2200
spec 867 5 868
spec 2201 17 2202
subst 2191 2192 2167 2198 2203
refl 2187
law 2205
subst 2190 2186 2167 2204 2206
+ 762 1
+ 116 852
= 2208 2209
= 200 993
all 2211
spec 23 84 422
spec 2212 116 2213
spec 2210 214 2214
subst 2166 2187 2168 2207 2215
subst 2166 2168 2114 2185 2216
+ 247 18
+ 762 1106
= 2219 2208
= 70 215
spec 15 17 422
spec 2221 5 2222
refl 2218
law 2224
subst 2220 18 214 2223 2225
= 2111 1107
spec 854 84 855
refl 2110
law 2229
subst 2227 125 247 2228 2230
subst 2112 2218 2164 2226 2231
subst 2112 2164 2114 2217 2232
subst 2112 2114 313 2163 2233
+ 2107 1
= 2108 2235
refl 2106
law 2237
subst 2236 70 18 422 2238
subst 2109 2110 313 2234 2239
+ 69 247
+ 1 2241
= 1 2108
+ 247 215
+ 762 472
= 2245 1
+ 1 2120
+ 84 2247
+ 84 112
+ 5 2249
+ 116 2250
= 2251 1
+ 84 2120
+ 1 2253
+ 116 2249
+ 5 2255
= 2256 8
+ 116 85
= 2258 1042
spec 996 69 997
spec 2259 116 2260
refl 2254
law 2262
subst 2257 2253 2241 2261 2263
spec 996 1 997
spec 957 2120 2265
subst 2252 2254 2242 2264 2266
+ 116 215
+ 84 2268
+ 112 472
+ 116 2270
= 2271 300
= 2270 1
+ 1 311
+ 5 2103
= 2275 8
spec 854 69 855
refl 2274
law 2278
subst 2276 311 2120 2277 2279
spec 867 1 868
spec 995 69 2281
subst 2273 2274 2247 2280 2282
refl 2269
law 2284
subst 2272 2268 2247 2283 2285
spec 2210 215 2214
subst 2246 2269 2248 2286 2287
subst 2246 2248 2242 2267 2288
+ 247 70
+ 762 301
= 2291 2208
spec 1110 1 1111
refl 2290
law 2294
subst 2292 70 215 2293 2295
+ 1 301
= 2108 2297
subst 2298 125 247 2228 2238
subst 2109 2290 2244 2296 2299
subst 2109 2244 2242 2289 2300
subst 2243 2106 2242 2301 2238
+ 2120 364
+ 2249 366
= 2304 1
+ 1 247
+ 69 2306
spec 958 1 959
spec 827 247 2308
+ 116 364
+ 69 2310
+ 112 366
+ 84 2312
= 2313 85
= 2312 1
+ 1 125
+ 5 2107
= 2317 8
refl 2316
law 2319
subst 2318 125 247 2228 2320
spec 995 84 2281
subst 2315 2316 2306 2321 2322
refl 2311
law 2324
subst 2314 2310 2306 2323 2325
+ 2249 1
+ 84 852
= 2327 2328
spec 1046 116 1047
spec 2329 364 2330
subst 2305 2311 2307 2326 2331
subst 2305 2307 2242 2309 2332
+ 2120 85
+ 2249 117
= 2335 2327
spec 984 1 985
refl 2334
law 2338
subst 2336 85 364 2337 2339
+ 1 117
= 2104 2341
refl 312
law 2343
subst 2342 311 2120 2277 2344
subst 2105 2334 2303 2340 2345
subst 2105 2303 2242 2333 2346
subst 2105 2242 2106 2302 2347
subst 2105 2106 313 2240 2348
intro 2349
gen 2350
gen 2351
gen 2352
gen 2353
gen 2354
gen 2355
mp 321 2102 2356
intro 2357
+ 300 1106
+ 301 1106
= 2359 2360
+ 201 1
= 200 2362
= 199 201
imp 2363 2364
+ 714 1
= 2366 8
= 714 5
imp 2367 2368
all 2369
spec 40 300 422
spec 2370 301 2371
spec 2365 1106 2372
mp 2361 2373 422
intro 2374
+ 199 298
= 2376 1
+ 201 70
+ 123 301
= 2379 1
+ 298 18
+ 125 1106
= 2382 1
+ 17 426
+ 5 2384
+ 201 298
= 1 2386
= 2386 1
+ 472 457
+ 255 426
= 2390 1
+ 84 457
+ 5 2392
+ 116 426
+ 17 2394
= 2395 25
= 2394 1
+ 17 298
+ 69 125
= 2399 70
spec 984 69 985
refl 2398
law 2402
subst 2400 298 426 2401 2403
spec 2178 69 2179
subst 2397 2398 2384 2404 2405
refl 2393
law 2407
subst 2396 2392 2384 2406 2408
+ 255 1
= 2410 2134
spec 1088 84 1089
spec 2411 457 2412
subst 2391 2393 2385 2409 2413
+ 472 1106
+ 255 298
= 2416 2410
refl 2415
law 2418
subst 2417 1106 457 1112 2419
+ 1 298
= 2386 2421
spec 984 5 985
refl 2360
law 2424
subst 2422 301 472 2423 2425
subst 2388 2415 2389 2420 2426
subst 2388 2389 2385 2414 2427
subst 2387 2360 2385 2428 2425
+ 426 214
+ 247 457
= 2431 1
+ 5 2118
+ 69 2433
+ 17 2120
+ 84 2435
= 2436 1
+ 69 2118
+ 5 2438
+ 17 2253
= 2440 25
spec 1917 84 1918
refl 2439
law 2443
subst 2441 2438 2384 2442 2444
+ 84 25
+ 17 85
= 2446 2447
spec 958 5 959
spec 2448 2118 2449
subst 2437 2439 2385 2445 2450
+ 84 214
+ 69 2452
+ 116 457
+ 84 2454
= 2455 85
= 2454 1
+ 5 90
+ 17 311
= 2459 25
refl 2458
law 2461
subst 2460 90 2118 2157 2462
spec 2135 17 2136
subst 2457 2458 2433 2463 2464
refl 2453
law 2466
subst 2456 2452 2433 2465 2467
spec 1043 214 1048
subst 2432 2453 2434 2468 2469
subst 2432 2434 2385 2451 2470
+ 426 18
+ 247 1106
= 2473 1041
refl 2472
law 2475
subst 2474 18 214 2223 2476
= 2382 1107
refl 2381
law 2479
subst 2478 298 426 2401 2480
subst 2383 2472 2430 2477 2481
subst 2383 2430 2385 2471 2482
subst 2383 2385 2360 2429 2483
= 2297 2382
= 1 123
refl 201
law 2487
subst 2486 201 298 422 2488
+ 125 1
= 2490 2382
= 1 301
refl 70
law 2493
subst 2492 70 18 422 2494
subst 2491 18 70 2495 2480
subst 2485 298 201 2489 2496
subst 2380 2381 2360 2484 2497
+ 1 2435
= 1 2379
+ 255 215
+ 250 472
= 2502 1
+ 17 2247
spec 828 1 829
spec 1099 2120 2505
+ 17 2268
+ 69 2270
= 2508 70
refl 2507
law 2510
subst 2509 2268 2247 2283 2511
spec 877 215 882
subst 2503 2507 2504 2512 2513
subst 2503 2504 2499 2506 2514
+ 255 70
+ 250 301
= 2517 875
refl 2516
law 2519
subst 2518 70 215 2293 2520
= 2379 2297
refl 2378
law 2523
subst 2522 201 255 2195 2524
subst 2380 2516 2501 2521 2525
subst 2380 2501 2499 2515 2526
subst 2500 2378 2499 2527 2524
+ 983 457
+ 258 426
= 2530 1
+ 1 2454
+ 112 426
+ 5 2533
= 2534 8
= 2533 1
+ 69 2103
= 2537 70
refl 2459
law 2539
subst 2538 311 2120 2277 2540
+ 112 70
= 2542 876
spec 867 17 868
spec 2543 69 2544
subst 2536 2459 2435 2541 2545
refl 2532
law 2547
subst 2535 2454 2435 2546 2548
+ 258 1
= 2550 994
spec 22 116 1118
spec 2551 457 2552
subst 2531 2532 2499 2549 2553
+ 983 1106
+ 258 298
= 2556 2550
refl 2555
law 2558
subst 2557 1106 457 1112 2559
= 2376 2421
spec 854 1 855
refl 2359
law 2563
subst 2561 300 983 2562 2564
subst 2377 2555 2529 2560 2565
subst 2377 2529 2499 2554 2566
subst 2377 2499 2378 2528 2567
subst 2377 2378 2360 2498 2568
mp 2361 2375 2569
intro 2570
intro 2571
gen 2572
gen 2573
gen 2574
gen 2575
gen 2576
gen 2577
mp 310 2358 2578
intro 2579
= 273 282
imp 2581 56
all 2582
imp 2583 56
= 281 272
imp 2585 56
all 2586
imp 2587 56
+ 311 112
s 2589
+ 2590 1
+ 116 123
s 2592
= 2591 2593
imp 2594 56
all 2595
imp 2596 56
+ 2593 1
= 2598 5
imp 2599 56
all 2600
imp 2601 56
= 2591 5
imp 2603 56
all 2604
imp 2605 56
imp 2602 2606
imp 2597 2607
+ 25 116
+ 2103 388
s 2610
+ 2611 1
= 2612 17
imp 2613 56
all 2614
imp 2615 56
= 2612 5
imp 2617 56
all 2618
imp 2619 56
imp 65 2620
imp 2616 2621
all 2622
+ 69 301
s 2624
+ 92 84
s 2626
spec 82 2627 422
spec 2623 2625 2628
spec 2608 2609 2629
= 2627 2625
= 280 1
imp 2632 2606
spec 67 2627 422
spec 2633 2625 2634
s 0
+ 5 426
+ 2636 2637
= 1 272
= 272 1
+ 2637 2636
+ 2113 2636
= 2642 1
+ 2636 426
+ 5 2644
+ 2636 1
+ 17 2646
+ 2636 25
= 2647 2648
spec 1100 2636 1101
spec 2649 426 2650
+ 426 2636
+ 5 2652
+ 247 2636
+ 17 2654
= 2655 25
= 2654 1
+ 2636 84
+ 69 2658
+ 84 2646
+ 2636 85
= 2660 2661
spec 958 2636 959
spec 2662 84 2663
+ 84 2636
+ 69 2665
+ 116 2636
+ 84 2667
= 2668 85
spec 984 2636 985
refl 2666
law 2671
subst 2669 2665 2658 2670 2672
spec 1043 2636 1048
subst 2657 2666 2659 2673 2674
subst 2657 2659 2644 2664 2675
refl 2653
law 2677
subst 2656 2652 2644 2676 2678
+ 2113 1
+ 17 1041
= 2680 2681
spec 1088 426 1089
spec 2682 2636 2683
subst 2643 2653 2645 2679 2684
subst 2643 2645 2638 2651 2685
s 2637
= 1 2642
+ 2637 0
s 2689
+ 2113 0
s 2691
s 1
= 2692 2693
add0 2637
law 2695
refl 2690
law 2697
subst 2694 2689 2637 2696 2698
addS 2637 0
law 2700
subst 2643 2690 2687 2699 2701
refl 2641
law 2703
subst 2688 2641 2687 2702 2704
= 272 2693
= 271 1
+ 69 472
spec 2448 84 2449
= 271 85
refl 2624
law 2711
subst 2710 301 472 2423 2712
subst 2707 2708 2637 2709 2713
refl 2625
law 2715
subst 2706 2624 2637 2714 2716
subst 2640 2687 2641 2705 2717
subst 2640 2641 2638 2686 2718
subst 2639 2625 2638 2719 2716
= 280 2693
= 279 1
+ 5 69
+ 2723 84
+ 2118 1
= 2725 2447
spec 1088 69 1089
spec 2726 84 2727
= 279 983
spec 1110 5 1111
refl 2626
law 2731
subst 2729 92 2723 2730 2732
subst 2722 2724 2637 2728 2733
refl 2627
law 2735
subst 2721 2626 2637 2734 2736
subst 2632 2687 2641 2705 2737
subst 2632 2641 2638 2686 2738
subst 2632 2638 2625 2720 2739
mp 2631 2635 2740
mp 2588 2630 2741
+ 274 1
= 2743 282
imp 2744 56
all 2745
imp 2746 56
+ 84 714
= 2598 2748
imp 2749 56
all 2750
imp 2751 56
+ 2748 1
= 2753 5
imp 2754 56
all 2755
imp 2756 56
imp 2757 2602
imp 2752 2758
+ 112 480
s 2760
+ 2761 1
= 2762 17
imp 2763 56
all 2764
imp 2765 56
= 2762 5
imp 2767 56
all 2768
imp 2769 56
imp 65 2770
imp 2766 2771
all 2772
spec 82 2625 422
spec 2773 2134 2774
spec 2759 2609 2775
mp 278 2776 422
= 2134 2609
= 274 1
imp 2779 2757
spec 67 2134 422
spec 2780 2609 2781
+ 1 255
= 1 282
= 282 1
+ 1 17
+ 2786 116
+ 2723 1
= 2788 1098
spec 22 17 1118
spec 2789 116 2790
= 282 853
spec 2221 1 2222
refl 2609
law 2794
subst 2792 25 2786 2793 2795
subst 2785 2787 2783 2791 2796
subst 2784 2609 2783 2797 2795
+ 17 983
spec 1099 116 2505
= 274 70
refl 2134
law 2802
subst 2801 300 983 2562 2803
subst 2779 2799 2783 2800 2804
subst 2779 2783 2609 2798 2805
mp 2778 2782 2806
mp 2747 2777 2807
mp 2584 2742 2808
intro 2809
mp 287 422 2810
= 281 274
imp 2812 56
all 2813
imp 2814 56
= 273 280
imp 2816 56
all 2817
imp 2818 56
= 2598 2590
imp 2820 56
all 2821
imp 2822 56
imp 2606 2602
imp 2823 2824
spec 2773 2627 2774
spec 2825 2134 2826
= 2625 2627
imp 2640 2602
spec 67 2625 422
spec 2829 2627 2830
= 1 280
subst 2832 2627 2638 2739 2736
subst 2640 2638 2627 2833 2719
mp 2828 2831 2834
mp 2819 2827 2835
+ 282 1
= 2837 274
imp 2838 56
all 2839
imp 2840 56
+ 90 388
= 2591 2842
imp 2843 56
all 2844
imp 2845 56
+ 2842 1
= 2847 5
imp 2848 56
all 2849
imp 2850 56
imp 2851 2606
imp 2846 2852
spec 2623 2609 2628
spec 2853 2134 2854
mp 286 2855 422
= 2609 2134
imp 2785 2851
spec 67 2609 422
spec 2858 2134 2859
= 1 274
subst 2861 2134 2783 2805 2803
subst 2785 2783 2134 2862 2797
mp 2857 2860 2863
mp 2841 2856 2864
mp 2815 2836 2865
intro 2866
mp 288 2811 2867
intro 2868
gen 2869
gen 2870
gen 2871
gen 2872
gen 2873
gen 2874
mp 297 2580 2875
intro 2876
+ 255 69
s 2878
+ 2879 1
+ 258 69
= 2880 2881
imp 2882 56
all 2883
imp 2884 56
+ 250 5
s 2886
+ 2887 1
+ 389 5
= 2888 2889
imp 2890 56
all 2891
imp 2892 56
s 250
+ 2894 1
= 2895 389
imp 2896 56
all 2897
imp 2898 56
imp 2893 2899
+ 764 5
s 2901
+ 2902 1
= 2903 18
imp 2904 56
all 2905
imp 2906 56
s 764
+ 2908 1
= 2909 17
imp 2910 56
all 2911
imp 2912 56
imp 2907 2913
all 2914
spec 155 472 422
spec 2915 983 2916
spec 2900 17 2917
+ 247 5
s 2919
+ 2920 1
= 2921 2881
imp 2922 56
all 2923
imp 2924 56
= 2880 2920
imp 2926 56
all 2927
imp 2928 56
+ 250 84
s 2930
+ 2931 1
+ 762 17
s 2933
= 2932 2934
imp 2935 56
all 2936
imp 2937 56
+ 2934 1
= 2939 5
imp 2940 56
all 2941
imp 2942 56
= 2932 5
imp 2944 56
all 2945
imp 2946 56
imp 2943 2947
imp 2938 2948
+ 983 17
+ 764 116
s 2951
+ 2952 1
= 2953 17
imp 2954 56
all 2955
imp 2956 56
= 2953 5
imp 2958 56
all 2959
imp 2960 56
imp 65 2961
imp 2957 2962
all 2963
+ 426 1
s 2965
+ 472 17
s 2967
spec 82 2968 422
spec 2964 2966 2969
spec 2949 2950 2970
= 2968 2966
= 2879 1
imp 2973 2947
spec 67 2968 422
spec 2974 2966 2975
= 2879 2693
= 2878 1
+ 84 18
+ 116 1106
= 2980 1
+ 116 301
= 2982 1
+ 1 426
= 1 2919
= 2919 1
spec 827 84 2308
+ 84 117
= 2988 85
refl 1916
law 2990
subst 2989 85 364 2337 2991
spec 1043 1 1048
subst 2986 1916 365 2992 2993
subst 2986 365 2984 2987 2994
refl 2965
law 2996
subst 2985 2965 2984 2995 2997
+ 84 215
+ 116 472
= 3000 1
+ 5 125
= 3002 8
refl 2421
law 3004
subst 3003 298 426 2401 3005
spec 957 69 2265
subst 3001 2421 2984 3006 3007
= 2982 300
refl 1915
law 3010
subst 3009 70 215 2293 3011
subst 2983 2999 2984 3008 3012
subst 2983 2984 2965 2998 3013
= 2980 300
refl 2979
law 3016
subst 3015 18 70 2495 3017
subst 2981 1915 2965 3014 3018
= 1 2980
subst 3015 18 214 2223 3017
subst 2981 2452 2433 2465 3021
subst 3020 2979 2433 3022 3017
spec 2411 17 2412
subst 2978 2458 2433 2463 3024
subst 2978 2433 2979 3023 3025
subst 2978 2979 2965 3019 3026
refl 2968
law 3028
subst 2977 2967 2965 3027 3029
mp 2972 2976 3030
mp 2929 2971 3031
+ 2886 1
= 3033 2881
imp 3034 56
all 3035
imp 3036 56
= 2921 2886
imp 3038 56
all 3039
imp 3040 56
+ 764 17
= 2939 3042
imp 3043 56
all 3044
imp 3045 56
+ 3042 1
= 3047 5
imp 3048 56
all 3049
imp 3050 56
imp 3051 2943
imp 3046 3052
+ 1871 69
s 3054
+ 3055 1
= 3056 17
imp 3057 56
all 3058
imp 3059 56
= 3056 5
imp 3061 56
all 3062
imp 3063 56
imp 65 3064
imp 3060 3065
all 3066
spec 82 2966 422
spec 3067 2410 3068
spec 3053 2950 3069
s 762
+ 3071 1
= 3072 764
imp 3073 56
all 3074
imp 3075 56
= 2939 2901
imp 3077 56
all 3078
imp 3079 56
imp 65 3080
imp 3076 3081
s 1871
+ 3083 1
+ 116 348
= 3084 3085
imp 3086 56
all 3087
imp 3088 56
+ 1871 17
s 3090
+ 3091 1
+ 3085 5
= 3092 3093
imp 3094 56
all 3095
imp 3096 56
imp 65 3097
imp 3089 3098
all 3099
+ 388 348
s 3101
+ 3102 1
= 3103 69
imp 3104 56
all 3105
imp 3106 56
+ 3101 17
s 3108
+ 3109 1
= 3110 92
imp 3111 56
all 3112
imp 3113 56
imp 65 3114
imp 3107 3115
all 3116
all 3117
spec 173 426 422
spec 3118 255 3119
spec 3100 1 3120
spec 3082 1 3121
mp 254 3122 422
spec 59 1 422
mp 59 3123 3124
mp 3041 3070 3125
= 2410 2950
= 2886 1
imp 3128 3051
spec 67 2410 422
spec 3129 2950 3130
= 1 2881
= 2881 1
+ 1 201
+ 5 123
= 3135 8
refl 3134
law 3137
subst 3136 201 255 2195 3138
spec 2551 17 2552
subst 3133 3134 2783 3139 3140
refl 2950
law 3142
subst 3132 2950 2783 3141 3143
spec 877 1 882
subst 3128 2134 2799 2804 3145
subst 3128 2799 2783 2800 3146
subst 3128 2783 2950 3144 3147
mp 3127 3131 3148
mp 3037 3126 3149
mp 2925 3032 3150
mp 2885 2918 3151
intro 3152
intro 3153
gen 3154
gen 3155
gen 3156
gen 3157
gen 3158
gen 3159
mp 270 2877 3160
intro 3161
= 223 231
imp 3163 56
all 3164
imp 3165 56
= 230 222
imp 3167 56
all 3168
imp 3169 56
+ 388 90
+ 3171 1
+ 714 84
= 3172 3173
imp 3174 56
all 3175
imp 3176 56
+ 3173 1
= 3178 5
imp 3179 56
all 3180
imp 3181 56
= 3172 5
imp 3183 56
all 3184
imp 3185 56
imp 3182 3186
imp 3177 3187
+ 84 92
+ 348 311
+ 3190 1
= 3191 17
imp 3192 56
all 3193
imp 3194 56
= 3191 5
imp 3196 56
all 3197
imp 3198 56
imp 65 3199
imp 3195 3200
all 3201
+ 300 17
spec 82 2133 422
spec 3202 3203 3204
spec 3188 3189 3205
= 2133 3203
= 229 1
imp 3208 3186
spec 67 2133 422
spec 3209 3203 3210
= 1 222
= 222 1
= 222 215
refl 3203
law 3215
subst 3214 300 983 2562 3216
subst 3213 2950 2783 3141 3217
subst 3212 3203 2783 3218 3216
+ 116 2786
+ 112 2723
= 3221 1
spec 995 17 2281
subst 3222 3134 2783 3139 3223
= 229 852
refl 2133
law 3226
subst 3225 25 2786 2793 3227
subst 3208 3220 2783 3224 3228
subst 3208 2783 3203 3219 3229
mp 3207 3211 3230
mp 3170 3206 3231
+ 224 1
= 3233 231
imp 3234 56
all 3235
imp 3236 56
+ 123 116
= 3178 3238
imp 3239 56
all 3240
imp 3241 56
+ 3238 1
= 3243 5
imp 3244 56
all 3245
imp 3246 56
imp 3247 3182
imp 3242 3248
+ 484 116
+ 3250 1
= 3251 17
imp 3252 56
all 3253
imp 3254 56
= 3251 5
imp 3256 56
all 3257
imp 3258 56
imp 65 3259
imp 3255 3260
all 3261
+ 301 69
spec 82 3203 422
spec 3262 3263 3264
spec 3249 3189 3265
mp 228 3266 422
= 3263 3189
= 224 1
imp 3269 3247
spec 67 3263 422
spec 3270 3189 3271
= 1 231
= 231 1
+ 84 2723
+ 116 2118
= 3276 1
+ 17 125
= 3278 25
refl 1108
law 3280
subst 3279 298 426 2401 3281
spec 2135 69 2136
subst 3277 1108 2637 3282 3283
= 231 300
refl 3189
law 3286
subst 3285 92 2723 2730 3287
subst 3274 3275 2637 3284 3288
subst 3273 3189 2637 3289 3287
+ 255 84
= 3291 1
spec 2411 69 2412
subst 3292 1108 2637 3282 3293
= 224 364
refl 3263
law 3296
subst 3295 301 472 2423 3297
subst 3269 1076 2637 3294 3298
subst 3269 2637 3189 3290 3299
mp 3268 3272 3300
mp 3237 3267 3301
mp 3166 3232 3302
intro 3303
mp 236 422 3304
= 230 224
imp 3306 56
all 3307
imp 3308 56
= 223 229
imp 3310 56
all 3311
imp 3312 56
= 3178 3171
imp 3314 56
all 3315
imp 3316 56
imp 3186 3182
imp 3317 3318
spec 3262 2133 3264
spec 3319 3263 3320
= 3203 2133
imp 3213 3182
spec 67 3203 422
spec 3323 2133 3324
= 1 229
subst 3326 2133 2783 3229 3227
subst 3213 2783 2133 3327 3218
mp 3322 3325 3328
mp 3313 3321 3329
+ 231 1
= 3331 224
imp 3332 56
all 3333
imp 3334 56
+ 112 311
= 3172 3336
imp 3337 56
all 3338
imp 3339 56
+ 3336 1
= 3341 5
imp 3342 56
all 3343
imp 3344 56
imp 3345 3186
imp 3340 3346
spec 3202 3189 3204
spec 3347 3263 3348
mp 235 3349 422
= 3189 3263
imp 3274 3345
spec 67 3189 422
spec 3352 3263 3353
= 1 224
subst 3355 3263 2637 3299 3297
subst 3274 2637 3263 3356 3289
mp 3351 3354 3357
mp 3335 3350 3358
mp 3309 3330 3359
intro 3360
mp 237 3305 3361
intro 3362
gen 3363
gen 3364
gen 3365
gen 3366
gen 3367
gen 3368
mp 246 3162 3369
intro 3370
= 457 1
= 1106 1
subst 3373 70 215 2293 2495
= 1 1106
refl 18
law 3376
subst 3375 18 214 2223 3377
subst 3372 18 215 3374 3378
intro 3379
gen 3380
gen 3381
gen 3382
gen 3383
mp 221 3371 3384
intro 3385
+ 201 69
= 223 3387
imp 3388 56
all 3389
imp 3390 56
+ 714 5
+ 3392 1
+ 123 5
= 3393 3394
imp 3395 56
all 3396
imp 3397 56
= 2366 123
imp 3399 56
all 3400
imp 3401 56
imp 3398 3402
+ 484 5
+ 3404 1
= 3405 18
imp 3406 56
all 3407
imp 3408 56
+ 484 1
= 3410 17
imp 3411 56
all 3412
imp 3413 56
imp 3409 3414
all 3415
spec 110 300 422
spec 3416 301 3417
spec 3403 17 3418
+ 3394 1
= 3420 3387
imp 3421 56
all 3422
imp 3423 56
= 223 3394
imp 3425 56
all 3426
imp 3427 56
+ 480 17
= 3178 3429
imp 3430 56
all 3431
imp 3432 56
+ 3429 1
= 3434 5
imp 3435 56
all 3436
imp 3437 56
imp 3438 3182
imp 3433 3439
+ 301 17
spec 3262 2362 3264
spec 3440 3441 3442
= 3203 2362
spec 3323 2362 3324
= 1 3394
= 3394 1
= 3394 13
refl 2362
law 3449
subst 3448 201 255 2195 3450
subst 3447 2410 2783 3147 3451
subst 3446 2362 2783 3452 3450
subst 3213 2783 2362 3453 3218
mp 3444 3445 3454
mp 3428 3443 3455
+ 125 5
+ 3457 1
= 3458 3387
imp 3459 56
all 3460
imp 3461 56
= 3420 3457
imp 3463 56
all 3464
imp 3465 56
+ 2107 17
= 3434 3467
imp 3468 56
all 3469
imp 3470 56
+ 3467 1
= 3472 5
imp 3473 56
all 3474
imp 3475 56
imp 3476 3438
imp 3471 3477
+ 432 69
+ 3479 1
= 3480 17
imp 3481 56
all 3482
imp 3483 56
= 3480 5
imp 3485 56
all 3486
imp 3487 56
imp 65 3488
imp 3484 3489
all 3490
+ 298 1
spec 82 2362 422
spec 3491 3492 3493
spec 3478 3441 3494
+ 480 1
= 3496 2107
imp 3497 56
all 3498
imp 3499 56
+ 2107 5
= 3434 3501
imp 3502 56
all 3503
imp 3504 56
imp 65 3505
imp 3500 3506
+ 432 1
= 3508 1926
imp 3509 56
all 3510
imp 3511 56
+ 432 17
+ 3513 1
+ 1926 5
= 3514 3515
imp 3516 56
all 3517
imp 3518 56
imp 65 3519
imp 3512 3520
all 3521
+ 334 1
= 3523 69
imp 3524 56
all 3525
imp 3526 56
+ 334 17
+ 3528 1
= 3529 92
imp 3530 56
all 3531
imp 3532 56
imp 65 3533
imp 3527 3534
all 3535
all 3536
spec 101 201 422
spec 3537 298 3538
spec 3522 1 3539
spec 3507 1 3540
mp 129 3541 422
mp 59 3542 3124
mp 3466 3495 3543
= 3492 3441
= 3457 1
imp 3546 3476
spec 67 3492 422
spec 3547 3441 3548
= 1 3387
= 3387 1
= 3387 215
refl 3441
law 3553
subst 3552 301 472 2423 3554
subst 3551 2967 2433 3025 3555
subst 3550 3441 2433 3556 3554
subst 2981 2433 3441 3557 3022
subst 3009 70 18 422 3011
subst 2983 2979 3441 3558 3559
= 1 2982
subst 3561 1915 2984 3013 3011
= 3457 13
refl 3492
law 3564
subst 3563 298 426 2401 3565
subst 3546 2965 2984 2995 3566
subst 3546 2984 1915 3562 3567
subst 3546 1915 3441 3560 3568
mp 3545 3549 3569
mp 3462 3544 3570
mp 3424 3456 3571
mp 3391 3419 3572
intro 3573
intro 3574
gen 3575
gen 3576
gen 3577
gen 3578
gen 3579
gen 3580
mp 213 3386 3581
intro 3582
+ 123 18
s 3584
+ 3585 1
= 3586 2110
imp 3587 56
all 3588
imp 3589 56
+ 480 5
s 3591
+ 3592 1
= 3593 3501
imp 3594 56
all 3595
imp 3596 56
s 480
+ 3598 1
= 3599 2107
imp 3600 56
all 3601
imp 3602 56
imp 3597 3603
+ 432 5
s 3605
+ 3606 1
= 3607 18
imp 3608 56
all 3609
imp 3610 56
s 432
+ 3612 1
= 3613 17
imp 3614 56
all 3615
imp 3616 56
imp 3611 3617
all 3618
spec 155 201 422
spec 3619 298 3620
spec 3604 8 3621
= 176 2110
imp 3623 56
all 3624
imp 3625 56
= 3586 175
imp 3627 56
all 3628
imp 3629 56
+ 480 1106
s 3631
+ 3632 1
+ 722 90
s 3634
= 3633 3635
imp 3636 56
all 3637
imp 3638 56
+ 3635 1
= 3640 5
imp 3641 56
all 3642
imp 3643 56
= 3633 5
imp 3645 56
all 3646
imp 3647 56
imp 3644 3648
imp 3639 3649
+ 298 8
+ 432 298
s 3652
+ 3653 1
= 3654 17
imp 3655 56
all 3656
imp 3657 56
= 3654 5
imp 3659 56
all 3660
imp 3661 56
imp 65 3662
imp 3658 3663
all 3664
+ 117 25
s 3666
+ 201 8
s 3668
spec 82 3669 422
spec 3665 3667 3670
spec 3650 3651 3671
= 3669 3667
= 3585 1
imp 3674 3648
spec 67 3669 422
spec 3675 3667 3676
+ 1 2167
+ 2636 3678
= 1 175
= 175 1
+ 3678 2636
+ 5 2169
+ 3683 2636
= 3684 1
+ 2636 2167
+ 1 3686
+ 5 2646
+ 2636 8
= 3688 3689
spec 34 1 422
spec 33 2636 3691
spec 3690 2167 3692
+ 2167 2636
+ 1 3694
+ 2169 2636
+ 5 3696
= 3697 8
= 3696 1
+ 2636 255
+ 5 3700
spec 2649 255 2650
+ 255 2636
+ 5 3703
+ 250 2636
+ 17 3705
= 3706 25
= 3705 1
+ 2636 116
+ 17 3709
+ 69 2646
+ 2636 70
= 3711 3712
spec 828 2636 829
spec 3713 116 3714
+ 17 2667
+ 112 2636
+ 69 3717
= 3718 70
spec 854 2636 855
refl 3716
law 3721
subst 3719 2667 3709 3720 3722
spec 877 2636 882
subst 3708 3716 3710 3723 3724
subst 3708 3710 3700 3715 3725
refl 3704
law 3727
subst 3707 3703 3700 3726 3728
+ 2169 1
+ 17 875
= 3730 3731
spec 1088 255 1089
spec 3732 2636 3733
subst 3699 3704 3701 3729 3734
subst 3699 3701 3686 3702 3735
refl 3695
law 3737
subst 3698 3694 3686 3736 3738
+ 3683 1
+ 5 3730
= 3740 3741
spec 22 2167 1118
spec 3742 2636 3743
subst 3685 3695 3687 3739 3744
subst 3685 3687 3679 3693 3745
s 3678
= 1 3684
+ 3678 0
s 3749
+ 3683 0
s 3751
= 3752 2693
add0 3678
law 3754
refl 3750
law 3756
subst 3753 3749 3678 3755 3757
addS 3678 0
law 3759
subst 3685 3750 3747 3758 3760
refl 3682
law 3762
subst 3748 3682 3747 3761 3763
= 175 2693
= 114 1
+ 366 2786
+ 1209 2723
= 3768 1
+ 5 2783
spec 32 255 1102
+ 5 3220
+ 17 3221
= 3773 25
refl 3772
law 3775
subst 3774 3220 2783 3224 3776
= 1218 2200
spec 1088 116 1089
spec 3778 2786 3779
subst 3769 3772 3770 3777 3780
subst 3769 3770 3678 3771 3781
+ 366 25
+ 1209 92
= 3784 1218
refl 3783
law 3786
subst 3785 25 2786 2793 3787
+ 1 92
= 114 3789
refl 3666
law 3791
subst 3790 117 366 2151 3792
subst 3766 3783 3767 3788 3793
subst 3766 3767 3678 3782 3794
refl 3667
law 3796
subst 3765 3666 3678 3795 3797
subst 3681 3747 3682 3764 3798
subst 3681 3682 3679 3746 3799
subst 3680 3667 3679 3800 3797
= 3585 2693
= 3584 1
+ 255 13
+ 250 214
= 3805 1
+ 1 366
+ 17 3807
+ 5 1209
+ 69 3809
= 3810 1
+ 1 367
+ 5 1318
= 3813 8
spec 2126 116 2127
refl 3812
law 3816
subst 3814 367 2167 3815 3817
spec 1099 366 2505
subst 3811 3812 3678 3818 3819
+ 116 13
+ 17 3821
+ 112 214
+ 69 3823
= 3824 70
= 3823 1
+ 5 113
= 3827 8
refl 2341
law 3829
subst 3828 117 366 2151 3830
spec 995 5 2281
subst 3826 2341 3807 3831 3832
refl 3822
law 3834
subst 3825 3821 3807 3833 3835
spec 877 13 882
subst 3806 3822 3808 3836 3837
subst 3806 3808 3678 3820 3838
+ 255 8
+ 250 18
= 3841 875
= 25 2786
spec 15 5 422
spec 3843 1 3844
refl 3840
law 3846
subst 3842 8 13 3845 3847
+ 1 18
= 3584 3849
refl 3668
law 3851
subst 3850 201 255 2195 3852
subst 3803 3840 3804 3848 3853
subst 3803 3804 3678 3839 3854
refl 3669
law 3856
subst 3802 3668 3678 3855 3857
subst 3674 3747 3682 3764 3858
subst 3674 3682 3679 3746 3859
subst 3674 3679 3667 3801 3860
mp 3673 3677 3861
mp 3630 3672 3862
+ 118 1
= 3864 2110
imp 3865 56
all 3866
imp 3867 56
+ 113 311
= 3640 3869
imp 3870 56
all 3871
imp 3872 56
+ 3869 1
= 3874 5
imp 3875 56
all 3876
imp 3877 56
imp 3878 3644
imp 3873 3879
+ 1811 311
s 3881
+ 3882 1
= 3883 17
imp 3884 56
all 3885
imp 3886 56
= 3883 5
imp 3888 56
all 3889
imp 3890 56
imp 65 3891
imp 3887 3892
all 3893
+ 85 92
spec 82 3667 422
spec 3894 3895 3896
spec 3880 3651 3897
mp 180 3898 422
= 3895 3651
= 118 1
imp 3901 3878
spec 67 3895 422
spec 3902 3651 3903
+ 1 2637
= 1 2110
= 2110 1
+ 426 13
= 2164 1
+ 1 472
+ 69 3910
= 2168 1
+ 1 2708
= 2173 8
refl 3913
law 3915
subst 3914 2708 2637 2709 3916
spec 827 472 2308
subst 3912 3913 3905 3917 3918
+ 84 13
+ 69 3920
= 2187 85
= 2186 1
= 2192 8
refl 2297
law 3925
subst 3924 301 472 2423 3926
spec 957 5 2265
subst 3923 2297 3910 3927 3928
refl 3921
law 3930
subst 3922 3920 3910 3929 3931
spec 1043 13 1048
subst 3909 3921 3911 3932 3933
subst 3909 3911 3905 3919 3934
+ 426 8
= 2218 1041
refl 3936
law 3938
subst 3937 8 13 3845 3939
= 2110 3849
refl 3651
law 3942
subst 3941 298 426 2401 3943
subst 3907 3936 3908 3940 3944
subst 3907 3908 3905 3935 3945
subst 3906 3651 3905 3946 3943
+ 364 2723
+ 366 2118
= 3949 1
+ 1 3275
+ 5 3276
= 3952 8
refl 3951
law 3954
subst 3953 3275 2637 3284 3955
+ 366 1
= 3957 956
spec 22 84 1118
spec 3958 2723 3959
subst 3950 3951 3905 3956 3960
+ 364 92
+ 366 90
= 3963 3957
refl 3962
law 3965
subst 3964 92 2723 2730 3966
+ 1 90
= 118 3968
refl 3895
law 3970
subst 3969 85 364 2337 3971
subst 3901 3962 3948 3967 3972
subst 3901 3948 3905 3961 3973
subst 3901 3905 3651 3947 3974
mp 3900 3904 3975
mp 3868 3899 3976
mp 3626 3863 3977
mp 3590 3622 3978
intro 3979
mp 187 422 3980
= 3586 118
imp 3982 56
all 3983
imp 3984 56
= 176 3585
imp 3986 56
all 3987
imp 3988 56
= 3640 3632
imp 3990 56
all 3991
imp 3992 56
imp 3648 3644
imp 3993 3994
spec 3894 3669 3896
spec 3995 3895 3996
= 3667 3669
imp 3681 3644
spec 67 3667 422
spec 3999 3669 4000
= 1 3585
subst 4002 3669 3679 3860 3857
subst 3681 3679 3669 4003 3800
mp 3998 4001 4004
mp 3989 3997 4005
+ 2110 1
= 4007 118
imp 4008 56
all 4009
imp 4010 56
= 3633 2111
imp 4012 56
all 4013
imp 4014 56
+ 2111 1
= 4016 5
imp 4017 56
all 4018
imp 4019 56
imp 4020 3648
imp 4015 4021
spec 3665 3651 3670
spec 4022 3895 4023
= 19 18
imp 4025 56
all 4026
imp 4027 56
+ 1106 1
= 4029 5
imp 4030 56
all 4031
imp 4032 56
= 3633 3501
imp 4034 56
all 4035
imp 4036 56
imp 4033 4037
imp 3603 4038
= 3613 1926
imp 4040 56
all 4041
imp 4042 56
s 3513
+ 4044 1
= 4045 3515
imp 4046 56
all 4047
imp 4048 56
imp 65 4049
imp 4043 4050
all 4051
s 334
+ 4053 1
= 4054 69
imp 4055 56
all 4056
imp 4057 56
s 3528
+ 4059 1
= 4060 92
imp 4061 56
all 4062
imp 4063 56
imp 65 4064
imp 4058 4065
all 4066
all 4067
spec 173 201 422
spec 4068 298 4069
spec 4052 8 4070
spec 4039 8 4071
mp 186 4072 422
spec 59 8 422
mp 4028 4073 4074
mp 3590 4024 4075
= 3651 3895
imp 3907 4020
spec 67 3651 422
spec 4078 3895 4079
= 1 118
subst 4081 3895 3905 3974 3971
subst 3907 3905 3895 4082 3946
mp 4077 4080 4083
mp 4011 4076 4084
mp 3985 4006 4085
intro 4086
mp 188 3981 4087
intro 4088
gen 4089
gen 4090
gen 4091
gen 4092
gen 4093
gen 4094
mp 197 3583 4095
intro 4096
+ 157 17
+ 4098 1
= 4099 92
imp 4100 56
all 4101
imp 4102 56
= 164 4098
imp 4104 56
all 4105
imp 4106 56
s 116
+ 4108 69
= 701 4109
imp 4110 56
all 4111
imp 4112 56
+ 4109 1
= 4114 5
imp 4115 56
all 4116
imp 4117 56
= 701 5
imp 4119 56
all 4120
imp 4121 56
imp 4118 4122
imp 4113 4123
s 2103
+ 4125 1
= 4126 17
imp 4127 56
all 4128
imp 4129 56
= 4126 5
imp 4131 56
all 4132
imp 4133 56
imp 65 4134
imp 4130 4135
all 4136
+ 147 5
spec 82 141 422
spec 4137 4138 4139
spec 4124 25 4140
= 141 4138
= 163 1
imp 4143 4122
spec 67 141 422
spec 4144 4138 4145
= 1 4098
s 85
= 158 4148
spec 11 69 422
spec 4149 5 4150
refl 4138
law 4152
subst 4147 4138 141 4151 4153
mp 4142 4146 4154
mp 4107 4141 4155
+ 4108 1
= 4157 84
imp 4158 56
all 4159
imp 4160 56
= 4114 301
imp 4162 56
all 4163
imp 4164 56
imp 78 4165
imp 4161 4166
s 112
+ 4168 1
= 4169 116
imp 4170 56
all 4171
imp 4172 56
+ 4168 17
+ 4174 1
= 4175 117
imp 4176 56
all 4177
imp 4178 56
imp 65 4179
imp 4173 4180
all 4181
s 388
+ 4183 1
= 4184 69
imp 4185 56
all 4186
imp 4187 56
+ 4183 17
+ 4189 1
= 4190 92
imp 4191 56
all 4192
imp 4193 56
imp 65 4194
imp 4188 4195
all 4196
all 4197
spec 101 147 422
spec 4198 17 4199
spec 4182 5 4200
spec 4167 1 4201
mp 162 4202 422
mp 65 4203 422
mp 4103 4156 4204
intro 4205
intro 4206
gen 4207
gen 4208
gen 4209
gen 4210
mp 174 4097 4211
intro 4212
+ 4138 1
= 4214 18
imp 4215 56
all 4216
imp 4217 56
+ 157 5
+ 4219 1
= 4220 92
imp 4221 56
all 4222
imp 4223 56
imp 4224 162
+ 4108 5
+ 4226 1
= 4227 18
imp 4228 56
all 4229
imp 4230 56
= 4157 17
imp 4232 56
all 4233
imp 4234 56
imp 4231 4235
all 4236
s 17
spec 110 4238 422
spec 4237 5 4239
spec 4225 1 4240
= 4214 141
imp 4242 56
all 4243
imp 4244 56
= 4099 163
imp 4246 56
all 4247
imp 4248 56
= 164 5
imp 4250 56
all 4251
imp 4252 56
= 4099 5
imp 4254 56
all 4255
imp 4256 56
imp 4253 4257
imp 4249 4258
= 4114 17
imp 4260 56
all 4261
imp 4262 56
imp 65 4118
imp 4263 4264
all 4265
s 25
+ 4238 1
spec 82 4268 422
spec 4266 4267 4269
spec 4259 8 4270
= 4268 4267
= 4138 1
imp 4273 4257
spec 67 4268 422
spec 4274 4267 4275
s 70
= 148 4277
spec 11 17 422
spec 4278 1 4279
mp 4272 4276 4280
mp 4245 4271 4281
mp 146 4282 422
mp 4218 4241 4283
intro 4284
gen 4285
gen 4286
gen 4287
mp 156 4213 4288
intro 4289
+ 3584 1
= 4291 2110
imp 4292 56
all 4293
imp 4294 56
+ 3591 1
= 4296 3501
imp 4297 56
all 4298
imp 4299 56
imp 4300 3500
+ 3605 1
= 4302 18
imp 4303 56
all 4304
imp 4305 56
= 3508 17
imp 4307 56
all 4308
imp 4309 56
imp 4306 4310
all 4311
spec 110 201 422
spec 4312 298 4313
spec 4301 8 4314
= 115 2110
imp 4316 56
all 4317
imp 4318 56
= 4291 114
imp 4320 56
all 4321
imp 4322 56
+ 3631 1
= 4324 3634
imp 4325 56
all 4326
imp 4327 56
+ 3634 1
= 4329 5
imp 4330 56
all 4331
imp 4332 56
= 4324 5
imp 4334 56
all 4335
imp 4336 56
imp 4333 4337
imp 4328 4338
+ 3652 1
= 4340 17
imp 4341 56
all 4342
imp 4343 56
= 4340 5
imp 4345 56
all 4346
imp 4347 56
imp 65 4348
imp 4344 4349
all 4350
spec 82 3668 422
spec 4351 3666 4352
spec 4339 3651 4353
= 3668 3666
imp 3803 4337
spec 67 3668 422
spec 4356 3666 4357
= 1 114
subst 4359 3666 3678 3795 3792
subst 3803 3678 3666 4360 3855
mp 4355 4358 4361
mp 4323 4354 4362
= 4329 3869
imp 4364 56
all 4365
imp 4366 56
imp 3878 4333
imp 4367 4368
+ 3881 1
= 4370 17
imp 4371 56
all 4372
imp 4373 56
= 4370 5
imp 4375 56
all 4376
imp 4377 56
imp 65 4378
imp 4374 4379
all 4380
spec 82 3666 422
spec 4381 3895 4382
spec 4369 3651 4383
mp 122 4384 422
mp 3868 4385 3976
mp 4319 4363 4386
mp 4295 4315 4387
intro 4388
mp 130 422 4389
= 4291 118
imp 4391 56
all 4392
imp 4393 56
= 115 3584
imp 4395 56
all 4396
imp 4397 56
= 4329 3631
imp 4399 56
all 4400
imp 4401 56
imp 4337 4333
imp 4402 4403
spec 4381 3668 4382
spec 4404 3895 4405
= 3666 3668
imp 3766 4333
spec 67 3666 422
spec 4408 3668 4409
= 1 3584
subst 4411 3668 3678 3855 3852
subst 3766 3678 3668 4412 3795
mp 4407 4410 4413
mp 4398 4406 4414
= 4324 2111
imp 4416 56
all 4417
imp 4418 56
imp 4020 4337
imp 4419 4420
spec 4351 3651 4352
spec 4421 3895 4422
= 4324 3501
imp 4424 56
all 4425
imp 4426 56
imp 4033 4427
imp 3500 4428
spec 3522 8 3539
spec 4429 8 4430
mp 129 4431 422
mp 4028 4432 4074
mp 4295 4423 4433
mp 4011 4434 4084
mp 4394 4415 4435
intro 4436
mp 131 4390 4437
intro 4438
gen 4439
gen 4440
gen 4441
gen 4442
gen 4443
gen 4444
mp 140 4290 4445
intro 4446
spec 87 1 422
+ 70 5
= 4449 18
= 878 70
= 301 69
imp 4451 4452
= 2362 8
= 201 5
imp 4454 4455
all 4456
spec 40 70 422
spec 4457 17 4458
spec 4453 5 4459
= 3441 1
+ 1 2723
+ 90 5
= 1 4463
= 4463 1
+ 2118 5
= 4466 1
+ 5 215
spec 32 69 1102
+ 17 301
= 4470 25
refl 1098
law 4472
subst 4471 70 215 2293 4473
spec 2726 1 2727
subst 4467 1098 4468 4474 4475
subst 4467 4468 4462 4469 4476
= 4463 13
refl 103
law 4479
subst 4478 92 2723 2730 4480
subst 4465 2788 4462 4477 4481
subst 4464 103 4462 4482 4480
+ 215 5
= 2967 1
= 2458 8
refl 3789
law 4487
subst 4486 92 2723 2730 4488
spec 1117 5 1119
subst 4485 3789 4462 4489 4490
= 3441 2786
refl 4449
law 4493
subst 4492 70 215 2293 4494
subst 4461 4484 4462 4491 4495
subst 4461 4462 103 4483 4496
subst 4461 103 18 422 4497
mp 4450 4460 4498
mp 71 4448 4499
intro 4500
mp 89 422 4501
intro 4502
gen 4503
mp 106 422 4504
intro 4505
dne 4506
intro 4507
gen 4508
gen 4509
gen 4510
mp 111 4447 4511
intro 4512
+ 311 1
= 4514 90
imp 4515 56
all 4516
imp 4517 56
+ 2103 1
= 4519 311
imp 4520 56
all 4521
imp 4522 56
+ 311 8
= 4524 90
spec 4521 8 422
+ 2103 18
= 4527 215
= 1 116
= 1 113
refl 117
law 4531
subst 4530 117 84 422 4532
refl 84
law 4534
subst 4529 84 117 4533 4535
+ 113 1
= 4527 4537
= 1 69
subst 2492 70 17 422 2494
refl 17
law 4541
subst 4539 17 70 4540 4542
= 4527 1
+ 5 2120
+ 1 4545
+ 117 70
+ 113 301
= 1 4548
= 4548 1
+ 366 215
+ 1209 472
= 4552 1
+ 5 2247
spec 32 2120 1102
+ 5 2268
+ 17 2270
= 4557 25
refl 4556
law 4559
subst 4558 2268 2247 2283 4560
spec 3778 215 3779
subst 4553 4556 4554 4561 4562
subst 4553 4554 4546 4555 4563
+ 366 70
+ 1209 301
= 4566 1218
refl 4565
law 4568
subst 4567 70 215 2293 4569
= 4548 2297
refl 4547
law 4572
subst 4571 117 366 2151 4573
subst 4550 4565 4551 4570 4574
subst 4550 4551 4546 4564 4575
subst 4549 4547 4546 4576 4573
+ 2120 13
+ 2249 214
= 4579 1
+ 69 3807
+ 84 3809
= 4582 1
+ 69 366
+ 1 4584
+ 84 1209
+ 5 4586
= 4587 8
spec 2448 116 2449
refl 4585
law 4590
subst 4588 4584 4545 4589 4591
spec 827 366 2308
subst 4583 4585 4546 4592 4593
+ 69 3821
+ 84 3823
= 4596 85
refl 4595
law 4598
subst 4597 3821 3807 3833 4599
spec 2329 13 2330
subst 4580 4595 4581 4600 4601
subst 4580 4581 4546 4594 4602
+ 2120 8
+ 2249 18
= 4605 2327
refl 4604
law 4607
subst 4606 8 13 3845 4608
= 4527 3849
refl 4524
law 4611
subst 4610 311 2120 2277 4612
subst 4544 4604 4578 4609 4613
subst 4544 4578 4546 4603 4614
subst 4544 4546 4547 4577 4615
subst 4538 70 17 4543 4616
subst 4528 117 84 4536 4617
mp 4525 4526 4618
intro 4619
mp 4523 422 4620
intro 4621
gen 4622
mp 73 422 4623
intro 4624
dne 4625
mp 4518 422 4626
intro 4627
gen 4628
mp 88 422 4629
intro 4630
dne 4631
intro 4632
intro 4633
gen 4634
gen 4635
gen 4636
gen 4637
mp 102 4513 4638
intro 4639
= 85 17
imp 4641 56
all 4642
imp 4643 56
= 300 69
imp 4645 56
all 4646
imp 4647 56
= 825 17
spec 4646 8 422
+ 116 18
= 4651 1
= 4651 13
= 1 84
= 1 201
refl 301
law 4656
subst 4655 301 69 422 4657
refl 69
law 4659
subst 4654 69 301 4658 4660
+ 201 5
= 1 4662
= 4662 1
+ 255 5
= 4665 1
+ 5 364
spec 32 84 1102
+ 17 117
= 4669 25
refl 826
law 4671
subst 4670 85 364 2337 4672
spec 2411 1 2412
subst 4666 826 4667 4673 4674
subst 4666 4667 3910 4668 4675
= 4662 13
refl 878
law 4678
subst 4677 301 472 2423 4679
subst 4664 1116 3910 4676 4680
subst 4663 878 3910 4681 4679
= 4651 300
refl 825
law 4684
subst 4683 8 13 3845 4685
subst 4652 3920 3910 3929 4686
subst 4652 3910 878 4682 4687
subst 4653 301 69 4661 4688
subst 4652 70 17 4543 4689
mp 4649 4650 4690
intro 4691
mp 4648 422 4692
intro 4693
gen 4694
mp 73 422 4695
intro 4696
dne 4697
mp 4644 422 4698
intro 4699
gen 4700
mp 73 422 4701
intro 4702
dne 4703
intro 4704
intro 4705
gen 4706
gen 4707
gen 4708
mp 83 4640 4709
intro 4710
+ 5 0
= 4712 1
spec 63 0 422
+ 17 0
= 4715 1
add0 5
law 4717
subst 4716 5 1 422 4718
mp 4713 4714 4719
intro 4720
intro 4721
gen 4722
gen 4723
mp 68 4711 4724
intro 4725
+ 1 0
= 4727 1
spec 57 0 422
add0 1
law 4730
mp 4728 4729 4731
intro 4732
gen 4733
mp 60 4726 4734
intro 4735
* 5 2693
* 2693 5
= 4737 4738
imp 52 4739
all 4740
* 1 0
= 4742 42
ind 52
* 5 0
= 4745 1
* 0 5
= 1 4747
spec 43 1 422
refl 42
law 4750
subst 4748 42 0 4749 4751
mul0 1
law 4753
subst 4746 0 42 4752 4754
mp 4743 4744 4755
* 17 6
= 4757 1
+ 46 5
* 17 5
+ 4760 17
= 4761 1
+ 51 5
* 6 17
= 1 4764
spec 49 1 422
spec 48 5 4766
refl 4738
law 4768
subst 4765 4738 4763 4767 4769
= 4761 2786
refl 4759
law 4772
subst 4771 46 51 422 4773
subst 4762 4763 4738 4770 4774
mulS 5 1
law 4776
subst 4758 4759 4738 4775 4777
intro 4778
gen 4779
mp 4741 4756 4780
gen 4781
mp 54 4736 4782
intro 4783
* 6 2693
+ 4737 2693
= 4785 4786
imp 48 4787
all 4788
* 2693 0
+ 4742 0
= 4790 4791
ind 48
* 6 0
= 4794 1
= 0 1
+ 4745 0
= 1 4797
add0 4742
law 4799
refl 4791
law 4801
subst 4798 4791 4742 4800 4802
= 1 4745
refl 4742
law 4805
subst 4804 4742 0 4754 4806
subst 4796 4742 4791 4803 4807
mul0 2693
law 4809
subst 4795 0 4791 4808 4810
mp 4792 4793 4811
* 4238 6
= 4813 1
+ 45 6
* 4238 5
+ 4816 4238
= 4817 1
+ 47 6
+ 4760 5
+ 4820 4238
= 4821 1
+ 47 5
s 4823
+ 4820 17
s 4825
= 4826 1
+ 4759 1
s 4828
+ 4761 5
s 4830
= 4831 1
+ 4759 2693
+ 4761 6
+ 1 6
= 4834 4835
= 1 4757
refl 4737
law 4838
subst 4837 4737 4759 4777 4839
refl 4833
law 4841
subst 4836 4759 4737 4840 4842
= 1 4834
addS 4759 1
law 4845
subst 4844 4833 4829 4846 4842
subst 4832 4833 4786 4843 4847
= 4826 2693
+ 4820 1
+ 4760 1
+ 4851 5
= 4850 4852
* 69 17
+ 4854 5
+ 4855 1
+ 4854 1
+ 4857 5
= 4856 4858
all 4859
spec 29 46 422
spec 4860 1 4861
spec 4853 5 4862
refl 4824
law 4864
subst 4849 4823 4828 4863 4865
subst 4827 4829 4786 4848 4866
addS 47 5
law 4868
subst 4822 4824 4786 4867 4869
+ 1 4238
= 4817 4871
refl 4815
law 4873
subst 4872 45 47 422 4874
subst 4818 4819 4786 4870 4875
mulS 6 1
law 4877
subst 4814 4815 4786 4876 4878
intro 4879
gen 4880
mp 4789 4812 4881
gen 4882
mp 50 4784 4883
intro 4884
* 0 2693
= 4886 0
imp 43 4887
all 4888
* 0 0
= 4890 0
ind 43
mul0 0
law 4893
mp 4891 4892 4894
* 0 6
= 4896 1
+ 42 0
+ 4747 0
= 4899 1
add0 42
law 4901
subst 4900 42 0 422 4902
mulS 0 1
law 4904
subst 4897 4898 0 4903 4905
intro 4906
gen 4907
mp 4889 4895 4908
mp 44 4885 4909
intro 4910
+ 17 2693
+ 5 2693
= 4912 4913
imp 4914 37
imp 38 4915
all 4916
= 4712 4727
imp 4918 61
ind 38
= 17 1
subst 4716 4727 1 4731 422
= 1 4715
refl 4712
law 4924
subst 4923 4712 5 4718 4925
subst 4921 4712 1 4922 4926
intro 4927
mp 4919 4920 4928
= 4267 9
inj 25 8
law 4931
= 141 1
+ 69 6
= 4934 1
addS 5 1
law 4936
subst 4935 4913 9 4937 422
= 1 4934
addS 17 1
law 4940
refl 4912
law 4942
subst 4939 4912 4267 4941 4943
subst 4933 4912 9 4938 4944
mp 4930 4932 4945
mp 36 422 4946
intro 4947
intro 4948
gen 4949
mp 4917 4929 4950
gen 4951
gen 4952
mp 41 4911 4953
intro 4954
+ 69 18
= 4956 1
+ 1106 5
= 4958 1
+ 214 1
spec 1085 1 1090
= 4958 13
refl 19
law 4963
subst 4962 18 214 2223 4964
subst 4959 4960 31 4961 4965
= 1 4958
= 4029 2125
spec 880 5 881
spec 4968 1 4969
subst 4967 19 20 4970 4964
subst 4957 19 31 4966 4971
gen 4972
gen 4973
gen 4974
mp 35 4955 4975
intro 4976
+ 17 13
+ 92 17
= 1 4979
spec 880 1 881
spec 1087 5 4981
refl 26
law 4983
subst 4980 26 4978 4982 4984
= 4956 70
refl 20
law 4987
subst 4986 8 13 3845 4988
subst 4957 4978 26 4985 4989
subst 4959 20 26 4990 4970
gen 4991
gen 4992
gen 4993
mp 30 4977 4994
intro 4995
+ 18 2693
+ 17 4913
= 4997 4998
imp 21 4999
all 5000
+ 8 0
+ 5 4727
= 5002 5003
ind 21
+ 18 0
= 5006 1
= 18 25
= 1 4712
refl 4727
law 5010
subst 5009 4727 1 4731 5011
refl 8
law 5013
subst 5008 1 4727 5012 5014
add0 8
law 5016
subst 5007 8 5003 5015 5017
mp 5004 5005 5018
+ 1106 6
= 5020 1
s 19
s 4958
= 5023 1
s 20
s 4956
= 5026 1
+ 17 9
s 18
+ 69 5029
= 5030 70
+ 17 6
= 1 5032
refl 4913
law 5034
subst 5033 4913 9 4937 5035
refl 5028
law 5037
subst 5031 9 4913 5036 5038
= 1 5030
addS 17 8
law 5041
subst 5040 5028 5025 5042 5038
subst 5027 5028 4998 5039 5043
= 5023 2693
refl 5022
law 5046
subst 5045 19 20 422 5047
subst 5024 5025 4998 5044 5048
addS 18 1
law 5050
subst 5021 5022 4998 5049 5051
intro 5052
gen 5053
mp 5001 5019 5054
gen 5055
gen 5056
mp 24 4996 5057
intro 5058
+ 2693 5
= 4913 5060
imp 14 5061
all 5062
= 4727 2
ind 14
+ 0 5
= 1 5066
spec 3 1 422
refl 2
law 5069
subst 5067 2 1 5068 5070
subst 4713 1 2 5071 4731
mp 5064 5065 5072
= 5032 1
= 5029 1
s 13
+ 6 17
= 1 5077
spec 11 1 422
spec 10 5 5079
refl 5060
law 5081
subst 5078 5060 5076 5080 5082
= 5029 2693
refl 9
law 5085
subst 5084 8 13 422 5086
subst 5075 5076 5060 5083 5087
subst 5074 9 5060 5088 4937
intro 5089
gen 5090
mp 5063 5073 5091
gen 5092
mp 16 5059 5093
intro 5094
+ 6 2693
s 4913
= 5096 5097
imp 10 5098
all 5099
+ 2693 0
s 4727
= 5101 5102
ind 10
+ 6 0
= 5105 1
= 6 2693
refl 2693
law 5108
subst 5107 1 4727 5012 5109
add0 2693
law 5111
subst 5106 2693 5102 5110 5112
mp 5103 5104 5113
+ 4238 6
= 5115 1
s 7
+ 4238 5
s 5118
= 5119 1
s 9
s 5029
= 5122 2693
refl 5121
law 5124
subst 5123 9 4913 5036 5125
= 5119 2693
refl 5117
law 5128
subst 5127 7 9 422 5129
subst 5120 5121 5097 5126 5130
addS 6 1
law 5132
subst 5116 5117 5097 5131 5133
intro 5134
gen 5135
mp 5100 5114 5136
gen 5137
mp 12 5095 5138
intro 5139
+ 0 2693
= 5141 2693
imp 3 5142
all 5143
+ 0 0
= 5145 0
ind 3
add0 0
law 5148
mp 5146 5147 5149
+ 0 6
= 5151 1
s 2
s 5066
= 5154 2693
refl 5153
law 5156
subst 5155 2 1 422 5157
addS 0 1
law 5159
subst 5152 5153 2693 5158 5160
intro 5161
gen 5162
mp 5144 5150 5163
mp 4 5140 5164"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((((((∀ n10 : Nat, ((((n0 + n9) + n10) = (n1 + n8)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (n8 + n3)) + n10) = (n9 + n2)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, (((((n0 + n7) + n11) + n12) = ((n1 + n6) + n10)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (n10 + (n3 + n6))) + n12) = (n11 + (n2 + n7))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))) → False)) → False) → False)) → False) → (((n8 + (n11 + n7)) = (n9 + (n10 + n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, (((((n0 + n7) + n11) + n12) = ((n1 + n6) + n10)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (n10 + (n3 + n6))) + n12) = (n11 + (n2 + n7))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))) → False)) → False) → False)) → False) → (((n8 + (n11 + n7)) = (n9 + (n10 + n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((n0 + n9) + n10) = (n1 + n8)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (n8 + n3)) + n10) = (n9 + n2)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∃ n10 : Nat, (((n0 + n9) + n10) = (n1 + n8))) ∧ (∃ n10 : Nat, (((Nat.succ (n8 + n3)) + n10) = (n9 + n2)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11)))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, ((((n0 + n7) + n11) + n12) = ((n1 + n6) + n10))) ∧ (∃ n12 : Nat, (((Nat.succ (n10 + (n3 + n6))) + n12) = (n11 + (n2 + n7))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, ((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))))) ∧ ((n8 + (n11 + n7)) = (n9 + (n10 + n6)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, ((((n0 + n7) + n11) + n12) = ((n1 + n6) + n10))) ∧ (∃ n12 : Nat, (((Nat.succ (n10 + (n3 + n6))) + n12) = (n11 + (n2 + n7))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, ((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))))) ∧ ((n8 + (n11 + n7)) = (n9 + (n10 + n6))))))) → (((∃ n10 : Nat, (((n0 + n9) + n10) = (n1 + n8))) ∧ (∃ n10 : Nat, (((Nat.succ (n8 + n3)) + n10) = (n9 + n2)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11)))))))))))))))))))) :=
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
