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
s 2
v n0
+ 3 4
v n9
v n2
+ 6 7
= 5 8
bot
imp 9 10
all 11
imp 12 10
v n7
+ 7 14
+ 15 4
v n8
+ 1 17
= 16 18
imp 19 10
all 20
imp 21 10
imp 22 10
imp 13 23
imp 24 10
v n3
v n4
v n6
* 28 1
* 14 4
+ 29 30
+ 27 31
+ 26 32
v n5
* 14 1
* 28 4
+ 35 36
+ 34 37
+ 7 38
= 33 39
imp 40 10
all 41
imp 42 10
imp 43 10
all 44
imp 45 10
imp 46 10
imp 25 47
imp 48 10
v n12
+ 50 34
+ 51 1
s 52
+ 53 4
v n11
+ 55 28
+ 56 7
= 54 57
imp 58 10
all 59
imp 60 10
+ 6 28
+ 7 62
+ 63 4
+ 0 34
+ 1 65
= 64 66
imp 67 10
all 68
imp 69 10
imp 70 10
imp 61 71
imp 72 10
* 17 1
* 6 4
+ 74 75
+ 26 76
* 6 1
* 17 4
+ 78 79
+ 7 80
= 77 81
imp 82 10
all 83
imp 84 10
imp 85 10
all 86
imp 87 10
+ 4 27
+ 26 89
+ 1 34
+ 7 91
= 90 92
imp 93 10
imp 88 94
imp 95 10
imp 96 10
imp 73 97
imp 98 10
imp 99 10
all 100
imp 101 10
imp 102 10
all 103
imp 104 10
imp 49 105
imp 105 49
imp 107 10
imp 106 108
imp 109 10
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
s 92
+ 112 1
= 113 18
imp 114 56
all 115
imp 116 56
s 69
+ 118 1
= 119 17
imp 120 56
all 121
imp 122 56
imp 117 123
all 124
all 125
all 126
s 84
+ 128 1
= 129 69
imp 130 56
all 131
imp 132 56
s 90
+ 134 1
= 135 92
imp 136 56
all 137
imp 138 56
imp 65 139
imp 133 140
all 141
all 142
all 143
all 144
v n6
+ 146 17
+ 147 92
s 148
+ 149 1
v n5
+ 151 5
+ 152 90
= 150 153
imp 154 56
all 155
imp 156 56
+ 146 69
s 158
+ 159 1
+ 151 84
= 160 161
imp 162 56
all 163
imp 164 56
imp 157 165
imp 165 157
imp 167 56
imp 166 168
imp 169 56
all 170
all 171
all 172
all 173
all 174
all 175
+ 148 1
= 177 153
imp 178 56
all 179
imp 180 56
+ 158 1
= 182 161
imp 183 56
all 184
imp 185 56
imp 181 186
imp 186 181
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
+ 146 5
s 199
+ 200 1
+ 151 17
= 201 202
imp 203 56
all 204
imp 205 56
imp 165 206
imp 198 207
all 208
all 209
all 210
all 211
all 212
all 213
+ 5 17
+ 1 69
= 215 216
imp 198 217
all 218
all 219
all 220
all 221
+ 199 69
s 223
+ 224 1
+ 202 84
= 225 226
imp 227 56
all 228
imp 229 56
+ 146 92
s 231
+ 232 1
+ 151 90
= 233 234
imp 235 56
all 236
imp 237 56
imp 230 238
imp 238 230
imp 240 56
imp 239 241
imp 242 56
all 243
all 244
all 245
all 246
all 247
all 248
+ 84 151
+ 250 1
+ 69 146
= 251 252
imp 253 56
all 254
imp 255 56
+ 17 151
+ 257 1
+ 5 146
= 258 259
imp 260 56
all 261
imp 262 56
imp 256 263
imp 198 264
all 265
all 266
all 267
all 268
all 269
all 270
+ 84 202
+ 272 1
+ 69 199
= 273 274
imp 275 56
all 276
imp 277 56
+ 90 151
+ 279 1
+ 92 146
= 280 281
imp 282 56
all 283
imp 284 56
imp 278 285
imp 285 278
imp 287 56
imp 286 288
imp 289 56
all 290
all 291
all 292
all 293
all 294
all 295
+ 84 69
= 202 297
+ 151 1
+ 84 5
= 299 300
imp 198 301
imp 298 302
all 303
all 304
all 305
all 306
all 307
all 308
+ 151 69
+ 310 85
+ 90 152
= 311 312
imp 198 313
all 314
all 315
all 316
all 317
all 318
all 319
v n12
+ 321 151
+ 322 5
s 323
+ 324 1
v n11
+ 326 146
+ 327 17
= 325 328
imp 329 56
all 330
imp 331 56
v n9
+ 333 146
+ 17 334
+ 335 1
v n10
+ 337 151
+ 5 338
= 336 339
imp 340 56
all 341
imp 342 56
imp 343 56
imp 332 344
imp 345 56
v n8
* 347 5
* 333 1
+ 348 349
+ 69 350
* 333 5
* 347 1
+ 352 353
+ 17 354
= 351 355
imp 356 56
all 357
imp 358 56
imp 359 56
all 360
imp 361 56
+ 1 84
+ 69 363
+ 5 151
+ 17 365
= 364 366
imp 367 56
imp 362 368
imp 369 56
imp 370 56
imp 346 371
imp 372 56
imp 373 56
all 374
imp 375 56
imp 376 56
all 377
imp 378 56
+ 337 5
s 380
+ 381 1
+ 333 17
= 382 383
imp 384 56
all 385
imp 386 56
v n7
+ 17 388
+ 389 1
+ 5 347
= 390 391
imp 392 56
all 393
imp 394 56
imp 395 56
imp 387 396
imp 397 56
* 146 5
* 388 1
+ 399 400
+ 84 401
+ 69 402
* 388 5
* 146 1
+ 404 405
+ 151 406
+ 17 407
= 403 408
imp 409 56
all 410
imp 411 56
imp 412 56
all 413
imp 414 56
imp 415 56
imp 398 416
imp 417 56
imp 379 418
imp 418 379
hyp
+ 326 84
+ 422 5
s 423
+ 424 1
+ 69 84
+ 338 426
= 425 427
imp 428 56
all 429
imp 430 56
+ 347 151
+ 426 432
+ 433 1
+ 333 84
+ 5 435
= 434 436
imp 437 56
all 438
imp 439 56
imp 440 56
imp 431 441
imp 442 56
+ 404 353
+ 250 444
+ 348 400
+ 17 446
= 445 447
imp 448 56
all 449
imp 450 56
imp 451 56
all 452
imp 453 56
+ 17 216
+ 17 69
+ 456 84
+ 5 457
= 455 458
imp 459 56
imp 454 460
imp 461 56
imp 462 56
imp 443 463
imp 464 56
imp 465 56
all 466
imp 467 56
spec 377 215 421
+ 337 69
+ 5 84
+ 470 471
s 472
+ 473 1
+ 435 456
= 474 475
imp 476 56
all 477
imp 478 56
+ 388 84
+ 456 480
+ 481 1
+ 347 69
+ 471 483
= 482 484
imp 485 56
all 486
imp 487 56
imp 488 56
imp 479 489
imp 490 56
+ 426 401
+ 257 406
= 492 493
imp 494 56
all 495
imp 496 56
imp 497 56
all 498
imp 499 56
+ 216 17
+ 5 501
+ 215 69
+ 1 503
= 502 504
imp 505 56
imp 500 506
imp 507 56
imp 508 56
imp 491 509
imp 510 56
spec 466 216 421
imp 479 387
imp 387 479
imp 514 56
imp 513 515
+ 422 18
s 517
+ 518 1
+ 380 426
= 519 520
imp 521 56
all 522
imp 523 56
+ 326 17
s 525
+ 526 1
= 527 470
imp 528 56
all 529
imp 530 56
imp 524 531
imp 531 524
imp 533 56
imp 532 534
imp 535 56
+ 321 17
+ 537 92
s 538
+ 539 1
+ 326 5
+ 541 90
= 540 542
imp 543 56
all 544
imp 545 56
+ 321 69
s 547
+ 548 1
= 549 422
imp 550 56
all 551
imp 552 56
imp 546 553
imp 553 546
imp 555 56
imp 554 556
imp 557 56
all 558
v n13
+ 560 17
+ 561 92
s 562
+ 563 1
+ 321 5
+ 565 202
= 564 566
imp 567 56
all 568
imp 569 56
+ 560 69
s 571
+ 572 1
= 573 322
imp 574 56
all 575
imp 576 56
imp 570 577
imp 577 570
imp 579 56
imp 578 580
imp 581 56
all 582
all 583
v n14
+ 585 17
+ 586 92
s 587
+ 588 1
+ 560 5
+ 590 90
= 589 591
imp 592 56
all 593
imp 594 56
+ 585 69
s 596
+ 597 1
+ 560 84
= 598 599
imp 600 56
all 601
imp 602 56
imp 595 603
imp 603 595
imp 605 56
imp 604 606
imp 607 56
all 608
all 609
all 610
v n15
+ 612 17
+ 613 92
s 614
+ 615 1
= 616 153
imp 617 56
all 618
imp 619 56
+ 612 69
s 621
+ 622 1
= 623 161
imp 624 56
all 625
imp 626 56
imp 620 627
imp 627 620
imp 629 56
imp 628 630
imp 631 56
all 632
all 633
all 634
all 635
spec 175 333 421
spec 636 347 637
spec 611 5 638
spec 584 1 639
spec 559 17 640
spec 536 69 641
mp 514 421 421
intro 643
intro 644
mp 516 642 645
intro 646
dne 647
mp 387 648 421
mp 479 421 649
imp 488 395
imp 395 488
imp 652 56
imp 651 653
+ 347 5
+ 426 655
+ 656 1
+ 18 435
= 657 658
imp 659 56
all 660
imp 661 56
+ 69 347
+ 663 1
+ 17 333
= 664 665
imp 666 56
all 667
imp 668 56
imp 662 669
imp 669 662
imp 671 56
imp 670 672
imp 673 56
+ 333 5
+ 90 675
+ 676 1
+ 337 17
+ 92 678
= 677 679
imp 680 56
all 681
imp 682 56
+ 84 333
+ 684 1
+ 69 337
= 685 686
imp 687 56
all 688
imp 689 56
imp 683 690
imp 690 683
imp 692 56
imp 691 693
imp 694 56
all 695
+ 202 92
+ 697 1
+ 300 525
= 698 699
imp 700 56
all 701
imp 702 56
+ 310 1
+ 84 326
= 704 705
imp 706 56
all 707
imp 708 56
imp 703 709
imp 709 703
imp 711 56
imp 710 712
imp 713 56
all 714
all 715
+ 388 17
+ 717 92
+ 718 1
= 719 153
imp 720 56
all 721
imp 722 56
+ 388 69
+ 724 1
= 725 161
imp 726 56
all 727
imp 728 56
imp 723 729
imp 729 723
imp 731 56
imp 730 732
imp 733 56
all 734
all 735
all 736
all 737
spec 196 5 421
spec 738 1 739
spec 194 388 740
spec 716 146 741
spec 696 17 742
spec 674 69 743
mp 652 421 421
intro 745
intro 746
mp 654 744 747
intro 748
dne 749
mp 395 750 421
mp 488 650 751
intro 752
mp 491 421 753
+ 252 446
= 445 755
imp 756 56
all 757
imp 758 56
imp 759 56
all 760
imp 761 56
+ 151 146
+ 763 350
+ 84 388
+ 765 354
= 764 766
imp 767 56
all 768
imp 769 56
imp 770 56
all 771
imp 772 56
* 388 17
+ 774 353
+ 250 775
* 347 17
+ 777 400
+ 252 778
= 776 779
imp 780 56
all 781
imp 782 56
spec 771 5 421
spec 781 1 421
+ 774 348
+ 250 786
= 787 1
+ 151 786
+ 84 789
= 790 1
+ 777 404
+ 146 792
+ 69 793
= 794 1
* 1 146
* 5 388
+ 797 257
+ 796 798
+ 252 792
= 1 800
= 800 1
+ 796 797
+ 257 803
* 17 347
+ 797 805
+ 252 806
= 807 1
+ 797 151
+ 796 809
+ 17 810
+ 805 146
+ 797 812
+ 69 813
= 814 1
+ 17 809
+ 796 816
+ 69 812
+ 797 818
+ 797 1
= 819 820
+ 805 1
+ 69 822
+ 805 70
= 823 824
+ 84 8
+ 5 85
= 826 827
all 828
spec 34 17 421
spec 829 797 830
spec 825 151 831
refl 817
law 833
subst 821 816 798 832 834
+ 69 820
+ 797 70
= 836 837
spec 829 796 830
spec 838 809 839
subst 815 817 799 835 840
+ 151 803
+ 17 842
+ 146 806
+ 69 844
= 845 70
= 844 1
+ 151 797
+ 796 848
+ 146 805
+ 797 850
= 851 820
+ 146 1
+ 1 146
= 853 854
spec 15 151 421
spec 855 797 856
refl 849
law 858
subst 852 848 809 857 859
+ 146 820
+ 797 853
= 861 862
+ 388 8
+ 388 1
+ 5 865
= 864 866
all 867
spec 34 151 421
spec 868 796 869
spec 863 797 870
subst 847 849 810 860 871
refl 843
law 873
subst 846 842 810 872 874
+ 252 1
+ 69 853
= 876 877
+ 300 1
= 879 826
all 880
spec 23 17 421
spec 881 151 882
spec 878 803 883
subst 808 843 811 875 884
subst 808 811 799 841 885
= 800 876
= 792 1
+ 797 796
+ 1 805
= 822 890
spec 15 797 421
spec 891 796 892
+ 797 405
+ 805 404
= 895 822
* 1 388
= 400 897
spec 53 146 421
spec 898 1 899
refl 894
law 901
subst 896 405 796 900 902
+ 1 404
= 792 904
* 1 347
= 353 906
spec 53 388 421
spec 907 5 908
refl 406
law 910
subst 905 404 797 909 911
subst 888 894 889 903 912
subst 888 889 803 893 913
refl 493
law 915
subst 887 406 803 914 916
subst 802 804 799 886 917
subst 801 493 799 918 916
= 794 70
= 793 1
= 793 853
refl 407
law 923
subst 922 406 803 914 924
subst 921 842 810 872 925
refl 408
law 927
subst 920 407 810 926 928
subst 795 811 799 841 929
subst 795 799 493 919 930
subst 791 408 493 931 421
* 5 146
+ 933 426
+ 897 934
= 1 790
+ 933 84
+ 897 937
+ 69 938
* 5 347
* 17 388
+ 941 151
+ 940 942
+ 84 943
= 944 1
+ 69 937
+ 897 946
+ 84 942
+ 940 948
+ 940 1
= 949 950
+ 941 1
+ 84 952
+ 941 85
= 953 954
+ 151 8
+ 5 299
= 956 957
all 958
spec 34 69 421
spec 959 933 960
spec 955 84 961
refl 947
law 963
subst 951 946 934 962 964
+ 84 950
+ 940 85
= 966 967
spec 959 897 960
spec 968 937 969
subst 945 947 935 965 970
= 790 85
= 789 1
+ 897 933
+ 84 974
+ 940 941
+ 151 976
= 977 1
+ 84 933
+ 897 979
+ 151 941
+ 940 981
= 982 950
+ 1 151
= 299 984
spec 15 84 421
spec 985 933 986
refl 980
law 988
subst 983 979 937 987 989
+ 151 950
+ 940 299
= 991 992
+ 146 8
+ 5 853
= 994 995
all 996
spec 34 84 421
spec 997 897 998
spec 993 933 999
subst 978 980 938 990 1000
= 789 299
= 786 1
+ 933 897
+ 1 941
= 952 1005
spec 15 933 421
spec 1006 897 1007
+ 933 400
+ 941 348
= 1010 952
spec 907 1 908
refl 1009
law 1013
subst 1011 400 897 1012 1014
+ 1 348
= 786 1016
spec 898 5 899
refl 401
law 1019
subst 1017 399 933 1018 1020
subst 1003 1009 1004 1015 1021
subst 1003 1004 974 1008 1022
refl 402
law 1024
subst 1002 401 974 1023 1025
subst 973 975 938 1001 1026
refl 403
law 1028
subst 972 402 938 1027 1029
subst 791 939 935 971 1030
subst 936 403 935 1031 1029
+ 426 974
+ 250 976
= 1034 1
+ 69 975
+ 84 977
= 1037 85
refl 1036
law 1039
subst 1038 975 938 1001 1040
+ 84 299
= 251 1042
+ 152 1
= 1044 956
all 1045
spec 23 69 421
spec 1046 84 1047
spec 1043 974 1048
subst 1035 1036 939 1041 1049
subst 1035 939 935 971 1050
= 787 251
refl 492
law 1053
subst 1052 401 974 1023 1054
subst 788 1033 935 1051 1055
subst 788 935 403 1032 1056
subst 788 403 493 932 1057
mp 494 785 1058
intro 1059
mp 783 784 1060
intro 1061
mp 773 421 1062
intro 1063
gen 1064
mp 411 421 1065
intro 1066
dne 1067
mp 762 421 1068
intro 1069
gen 1070
mp 414 421 1071
intro 1072
dne 1073
mp 500 421 1074
+ 471 69
+ 17 1076
= 1077 1
+ 5 456
+ 1 1079
= 1 458
= 458 8
+ 456 1
+ 17 70
= 1083 1084
+ 69 8
= 103 1086
all 1087
spec 23 5 421
spec 1088 17 1089
spec 1085 69 1090
refl 504
law 1092
subst 1082 503 1079 1091 1093
subst 1081 504 1080 1094 1093
+ 1 456
+ 5 1096
+ 5 70
= 1086 1098
all 1099
spec 34 5 421
spec 1100 1 1101
spec 32 456 1102
= 1077 25
= 1076 1
+ 69 17
+ 1 1106
+ 5 297
= 1108 8
= 85 363
spec 15 69 421
spec 1110 17 1111
refl 1107
law 1113
subst 1109 1106 456 1112 1114
+ 471 1
= 1116 827
spec 23 1 421
spec 22 69 1118
spec 1117 17 1119
subst 1105 1107 1096 1115 1120
refl 502
law 1122
subst 1104 501 1096 1121 1123
subst 1078 1097 1080 1103 1124
subst 1078 1080 504 1095 1125
mp 505 1075 1126
intro 1127
mp 508 754 1128
intro 1129
mp 511 512 1130
intro 1131
mp 468 469 1132
intro 1133
intro 1134
mp 395 421 421
intro 1136
intro 1137
mp 397 421 1138
intro 1139
dne 1140
mp 395 1135 1141
intro 1142
mp 387 421 421
intro 1144
intro 1145
mp 397 421 1146
intro 1147
dne 1148
mp 387 1143 1149
intro 1150
mp 398 1151 421
intro 1152
mp 415 421 421
intro 1154
intro 1155
mp 417 421 1156
intro 1157
dne 1158
mp 415 1153 1159
intro 1160
mp 398 421 421
intro 1162
intro 1163
mp 417 421 1164
intro 1165
dne 1166
mp 398 1161 1167
intro 1168
mp 418 1169 421
intro 1170
mp 420 421 1171
imp 669 56
imp 531 1173
imp 1174 56
+ 151 444
+ 84 1176
+ 146 446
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
imp 690 56
imp 553 1190
imp 1191 56
+ 146 350
+ 151 1193
+ 388 354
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
+ 321 365
s 1207
+ 1208 1
+ 17 146
+ 326 1210
= 1209 1211
imp 1212 56
all 1213
imp 1214 56
+ 365 17
+ 363 69
= 1216 1217
+ 1210 1
+ 365 84
= 1219 1220
+ 560 1210
s 1222
+ 1223 1
+ 69 388
+ 321 1225
= 1224 1226
imp 1227 56
all 1228
imp 1229 56
s 590
+ 1231 1
= 1232 322
imp 1233 56
all 1234
imp 1235 56
imp 1230 1236
imp 1221 1237
+ 1225 1
+ 1210 5
= 1239 1240
+ 585 1225
s 1242
+ 1243 1
+ 84 347
+ 560 1245
= 1244 1246
imp 1247 56
all 1248
imp 1249 56
+ 585 5
s 1251
+ 1252 1
= 1253 561
imp 1254 56
all 1255
imp 1256 56
imp 1250 1257
imp 1241 1258
all 1259
+ 1245 1
= 1261 18
+ 151 333
+ 585 1263
= 623 1264
imp 1265 56
all 1266
imp 1267 56
+ 612 5
s 1269
+ 1270 1
= 1271 586
imp 1272 56
all 1273
imp 1274 56
imp 1268 1275
imp 1262 1276
all 1277
all 1278
v n16
+ 1280 69
s 1281
+ 1282 1
+ 612 84
= 1283 1284
imp 1285 56
all 1286
imp 1287 56
+ 1280 5
s 1289
+ 1290 1
= 1291 613
imp 1292 56
all 1293
imp 1294 56
imp 1288 1295
imp 198 1296
all 1297
all 1298
all 1299
v n17
+ 1301 69
s 1302
+ 1303 1
= 1304 161
imp 1305 56
all 1306
imp 1307 56
+ 1301 5
s 1309
+ 1310 1
= 1311 202
imp 1312 56
all 1313
imp 1314 56
imp 1308 1315
imp 198 1316
all 1317
all 1318
all 1319
all 1320
spec 213 326 421
spec 1321 337 1322
spec 1300 365 1323
spec 1279 363 1324
spec 1260 69 1325
spec 1238 17 1326
+ 69 1210
= 85 1328
+ 1210 69
= 1330 363
imp 1329 1331
= 471 984
imp 301 1333
all 1334
= 853 18
= 215 854
imp 1336 1337
all 1338
all 1339
spec 221 69 421
spec 1340 17 1341
spec 1335 365 1342
spec 1332 363 1343
mp 367 1344 421
mp 1218 1327 1345
imp 332 1215
imp 1215 332
imp 1348 56
imp 1347 1349
+ 590 17
s 1351
+ 1352 1
+ 321 388
+ 1354 69
= 1353 1355
imp 1356 56
all 1357
imp 1358 56
+ 560 18
s 1360
+ 1361 1
= 1362 1226
imp 1363 56
all 1364
imp 1365 56
imp 1359 1366
imp 1366 1359
imp 1368 56
imp 1367 1369
imp 1370 56
+ 1251 69
s 1372
+ 1373 1
+ 561 84
= 1374 1375
imp 1376 56
all 1377
imp 1378 56
+ 585 92
s 1380
+ 1381 1
+ 560 90
= 1382 1383
imp 1384 56
all 1385
imp 1386 56
imp 1379 1387
imp 1387 1379
imp 1389 56
imp 1388 1390
imp 1391 56
all 1392
+ 1269 69
s 1394
+ 1395 1
+ 586 151
= 1396 1397
imp 1398 56
all 1399
imp 1400 56
+ 612 92
s 1402
+ 1403 1
+ 585 202
= 1404 1405
imp 1406 56
all 1407
imp 1408 56
imp 1401 1409
imp 1409 1401
imp 1411 56
imp 1410 1412
imp 1413 56
all 1414
all 1415
+ 1289 69
s 1417
+ 1418 1
+ 613 84
= 1419 1420
imp 1421 56
all 1422
imp 1423 56
+ 1280 92
s 1425
+ 1426 1
+ 612 90
= 1427 1428
imp 1429 56
all 1430
imp 1431 56
imp 1424 1432
imp 1432 1424
imp 1434 56
imp 1433 1435
imp 1436 56
all 1437
all 1438
all 1439
+ 1309 69
s 1441
+ 1442 1
= 1443 226
imp 1444 56
all 1445
imp 1446 56
+ 1301 92
s 1448
+ 1449 1
= 1450 234
imp 1451 56
all 1452
imp 1453 56
imp 1447 1454
imp 1454 1447
imp 1456 56
imp 1455 1457
imp 1458 56
all 1459
all 1460
all 1461
all 1462
spec 248 326 421
spec 1463 337 1464
spec 1440 5 1465
spec 1416 1 1466
spec 1393 151 1467
spec 1371 84 1468
mp 1347 421 421
intro 1470
intro 1471
mp 1350 1469 1472
intro 1473
dne 1474
mp 332 1475 421
mp 1215 1346 1476
mp 553 421 1477
+ 1210 333
+ 1479 1
+ 365 337
= 1480 1481
imp 1482 56
all 1483
imp 1484 56
+ 1225 337
+ 1486 1
+ 1210 326
= 1487 1488
imp 1489 56
all 1490
imp 1491 56
+ 151 337
+ 1493 1
+ 5 326
= 1494 1495
imp 1496 56
all 1497
imp 1498 56
imp 1492 1499
imp 1221 1500
+ 1245 326
+ 1502 1
+ 1225 321
= 1503 1504
imp 1505 56
all 1506
imp 1507 56
+ 17 326
+ 1509 1
+ 5 321
= 1510 1511
imp 1512 56
all 1513
imp 1514 56
imp 1508 1515
imp 1241 1516
all 1517
+ 1263 321
+ 1519 1
+ 69 560
= 1520 1521
imp 1522 56
all 1523
imp 1524 56
+ 17 321
+ 1526 1
+ 5 560
= 1527 1528
imp 1529 56
all 1530
imp 1531 56
imp 1525 1532
imp 1262 1533
all 1534
all 1535
+ 84 560
+ 1537 1
+ 69 585
= 1538 1539
imp 1540 56
all 1541
imp 1542 56
+ 17 560
+ 1544 1
+ 5 585
= 1545 1546
imp 1547 56
all 1548
imp 1549 56
imp 1543 1550
imp 198 1551
all 1552
all 1553
all 1554
+ 69 612
= 251 1556
imp 1557 56
all 1558
imp 1559 56
+ 5 612
= 258 1561
imp 1562 56
all 1563
imp 1564 56
imp 1560 1565
imp 198 1566
all 1567
all 1568
all 1569
all 1570
spec 270 333 421
spec 1571 347 1572
spec 1555 365 1573
spec 1536 363 1574
spec 1518 69 1575
spec 1501 17 1576
mp 1218 1577 1345
imp 343 1485
imp 1485 343
imp 1580 56
imp 1579 1581
+ 337 388
+ 69 1583
+ 1584 1
+ 17 541
= 1585 1586
imp 1587 56
all 1588
imp 1589 56
+ 18 326
= 1487 1591
imp 1592 56
all 1593
imp 1594 56
imp 1590 1595
imp 1595 1590
imp 1597 56
imp 1596 1598
imp 1599 56
+ 84 525
+ 1601 1
+ 69 565
= 1602 1603
imp 1604 56
all 1605
imp 1606 56
+ 90 326
+ 1608 1
+ 92 321
= 1609 1610
imp 1611 56
all 1612
imp 1613 56
imp 1607 1614
imp 1614 1607
imp 1616 56
imp 1615 1617
imp 1618 56
all 1619
+ 151 537
+ 1621 1
+ 69 590
= 1622 1623
imp 1624 56
all 1625
imp 1626 56
+ 202 321
+ 1628 1
+ 92 560
= 1629 1630
imp 1631 56
all 1632
imp 1633 56
imp 1627 1634
imp 1634 1627
imp 1636 56
imp 1635 1637
imp 1638 56
all 1639
all 1640
+ 84 561
+ 1642 1
+ 69 1251
= 1643 1644
imp 1645 56
all 1646
imp 1647 56
+ 90 560
+ 1649 1
+ 92 585
= 1650 1651
imp 1652 56
all 1653
imp 1654 56
imp 1648 1655
imp 1655 1648
imp 1657 56
imp 1656 1658
imp 1659 56
all 1660
all 1661
all 1662
+ 69 1269
= 273 1664
imp 1665 56
all 1666
imp 1667 56
+ 92 612
= 280 1669
imp 1670 56
all 1671
imp 1672 56
imp 1668 1673
imp 1673 1668
imp 1675 56
imp 1674 1676
imp 1677 56
all 1678
all 1679
all 1680
all 1681
spec 295 333 421
spec 1682 347 1683
spec 1663 5 1684
spec 1641 1 1685
spec 1620 151 1686
spec 1600 84 1687
mp 1579 421 421
intro 1689
intro 1690
mp 1582 1688 1691
intro 1692
dne 1693
mp 343 1694 421
mp 1485 1578 1695
mp 690 1478 1696
intro 1697
mp 1192 421 1698
* 337 1
+ 352 1700
+ 388 1701
+ 146 1702
* 337 5
+ 1704 349
+ 347 1705
+ 151 1706
= 1703 1707
imp 1708 56
all 1709
imp 1710 56
imp 1711 56
all 1712
imp 1713 56
* 326 1
+ 1704 1715
+ 347 1716
+ 388 1717
* 326 5
+ 1719 1700
+ 333 1720
+ 146 1721
= 1718 1722
imp 1723 56
all 1724
imp 1725 56
imp 1726 56
all 1727
imp 1728 56
* 333 17
+ 1730 1700
+ 388 1731
+ 146 1732
* 337 17
+ 1734 349
+ 347 1735
+ 151 1736
= 1733 1737
imp 1738 56
all 1739
imp 1740 56
spec 1727 5 421
spec 1739 1 421
+ 1225 1193
+ 1210 1195
= 1744 1745
+ 151 1210
+ 84 1225
= 1747 1748
+ 146 1225
+ 151 1245
= 1750 1751
+ 1734 352
+ 347 1753
+ 1225 1754
= 1261 1755
+ 151 1754
= 853 1757
imp 1756 1758
imp 1752 1759
+ 388 1245
+ 146 1263
= 1761 1762
+ 1263 1
+ 1245 5
= 1764 1765
= 865 199
imp 1766 1767
imp 1763 1768
all 1769
+ 347 17
+ 146 337
+ 388 1772
= 1771 1773
+ 1772 1
= 1775 18
+ 347 1
+ 388 5
= 1777 1778
imp 1776 1779
imp 1774 1780
all 1781
all 1782
= 383 483
+ 333 1
= 1785 655
imp 198 1786
imp 1784 1787
all 1788
all 1789
all 1790
= 678 297
+ 337 1
= 1793 300
imp 198 1794
imp 1792 1795
all 1796
all 1797
all 1798
all 1799
spec 308 151 421
spec 1800 84 1801
spec 1791 1225 1802
spec 1783 1210 1803
spec 1770 1195 1804
spec 1760 1193 1805
mp 1749 1806 421
+ 724 1193
+ 147 1195
= 1808 1809
+ 1225 147
+ 1210 724
= 1811 1812
+ 1245 724
+ 347 84
+ 1225 1815
= 1814 1816
+ 1815 1
+ 724 1754
= 1818 1819
imp 1820 1756
imp 1817 1821
+ 1263 1815
+ 333 151
+ 1245 1824
= 1823 1825
+ 1824 1
+ 1815 5
= 1827 1828
imp 1829 1766
imp 1826 1830
all 1831
+ 1772 17
+ 337 146
+ 1263 1834
= 1833 1835
+ 1834 1
= 1837 18
+ 1263 5
= 1775 1839
imp 1838 1840
imp 1836 1841
all 1842
all 1843
+ 388 326
+ 1845 17
+ 1772 69
= 1846 1847
+ 1845 1
+ 1772 5
= 1849 1850
imp 198 1851
imp 1848 1852
all 1853
all 1854
all 1855
+ 347 321
+ 1857 17
= 1858 297
+ 1857 1
= 1860 300
imp 198 1861
imp 1859 1862
all 1863
all 1864
all 1865
all 1866
spec 308 1225 421
spec 1867 1210 1868
spec 1856 724 1869
spec 1844 147 1870
spec 1832 1195 1871
spec 1822 1193 1872
= 1814 1
+ 146 388
+ 69 1875
+ 17 1876
= 1 1816
= 1816 1
+ 1210 1225
+ 1225 1245
= 1881 1
+ 17 1750
+ 69 1761
= 1884 70
+ 388 85
+ 84 865
= 1886 1887
+ 347 8
+ 5 1777
= 1889 1890
all 1891
spec 34 146 421
spec 1892 69 1893
spec 1888 388 1894
refl 1883
law 1896
subst 1885 1750 1876 1895 1897
+ 69 865
= 1239 1899
spec 881 146 882
spec 1900 1225 1901
subst 1882 1883 1877 1898 1902
= 1816 1239
+ 1 347
= 1777 1905
spec 15 388 421
spec 1906 69 1907
refl 1812
law 1909
subst 1904 724 1225 1908 1910
subst 1879 1880 1877 1903 1911
subst 1878 1812 1877 1912 1910
+ 1225 1210
+ 1245 1225
= 1915 1
+ 17 1875
+ 69 1917
+ 84 70
+ 69 85
= 1919 1920
spec 959 17 960
spec 1921 1875 1922
+ 388 1210
+ 69 1924
+ 347 1225
+ 84 1926
= 1927 85
= 1926 1
+ 388 146
+ 17 1930
+ 347 388
+ 69 1932
= 1933 70
spec 1906 146 1907
refl 1931
law 1936
subst 1934 1930 1875 1935 1937
+ 347 70
+ 69 1777
= 1939 1940
+ 333 8
+ 5 1785
= 1942 1943
all 1944
spec 34 388 421
spec 1945 17 1946
spec 1941 146 1947
subst 1929 1931 1917 1938 1948
refl 1925
law 1950
subst 1928 1924 1917 1949 1951
+ 84 1777
= 1261 1953
spec 1046 388 1047
spec 1954 1210 1955
subst 1916 1925 1918 1952 1956
subst 1916 1918 1877 1923 1957
= 1814 1261
+ 1 388
= 865 1960
spec 15 146 421
spec 1961 17 1962
refl 1811
law 1964
subst 1959 147 1210 1963 1965
subst 1874 1914 1877 1958 1966
subst 1874 1877 1812 1913 1967
mp 1813 1873 1968
+ 69 1753
= 85 1970
+ 1815 865
= 1972 1819
imp 1971 1973
+ 1824 1777
+ 1815 675
= 1975 1976
imp 301 1977
all 1978
+ 1834 1785
+ 383 380
= 1980 1981
imp 1336 1982
all 1983
all 1984
+ 326 69
+ 1986 1793
+ 678 541
= 1987 1988
imp 198 1989
all 1990
all 1991
all 1992
+ 547 85
+ 90 565
= 1994 1995
imp 198 1996
all 1997
all 1998
all 1999
all 2000
spec 319 388 421
spec 2001 146 2002
spec 1993 69 2003
spec 1985 17 2004
spec 1979 354 2005
spec 1974 350 2006
mp 356 2007 421
mp 1810 1969 2008
mp 1746 1807 2009
mp 1197 1743 2010
intro 2011
mp 1741 1742 2012
intro 2013
mp 1729 421 2014
intro 2015
gen 2016
mp 358 421 2017
intro 2018
dne 2019
mp 1714 421 2020
intro 2021
gen 2022
mp 361 421 2023
intro 2024
dne 2025
mp 1203 1699 2026
intro 2027
intro 2028
mp 343 421 421
intro 2030
intro 2031
mp 345 421 2032
intro 2033
dne 2034
mp 343 2029 2035
intro 2036
mp 332 421 421
intro 2038
intro 2039
mp 345 421 2040
intro 2041
dne 2042
mp 332 2037 2043
intro 2044
mp 346 2045 421
intro 2046
mp 367 421 421
intro 2048
intro 2049
mp 369 421 2050
intro 2051
dne 2052
mp 367 2047 2053
intro 2054
mp 362 421 421
intro 2056
intro 2057
mp 369 421 2058
intro 2059
dne 2060
mp 362 2055 2061
intro 2062
mp 370 421 421
intro 2064
intro 2065
mp 372 421 2066
intro 2067
dne 2068
mp 370 2063 2069
intro 2070
mp 346 421 421
intro 2072
intro 2073
mp 372 421 2074
intro 2075
dne 2076
mp 346 2071 2077
intro 2078
mp 373 2079 421
mp 1206 421 2080
intro 2081
gen 2082
mp 375 421 2083
intro 2084
dne 2085
mp 1189 421 2086
intro 2087
gen 2088
mp 378 421 2089
intro 2090
dne 2091
intro 2092
mp 419 1172 2093
intro 2094
gen 2095
gen 2096
gen 2097
gen 2098
gen 2099
gen 2100
gen 2101
gen 2102
gen 2103
gen 2104
intro 2105
+ 146 84
+ 2107 152
= 2108 1
+ 161 70
+ 146 151
+ 2111 300
= 2112 1
+ 161 18
+ 2111 1106
= 2115 1
+ 17 250
+ 5 2117
+ 310 147
= 1 2119
= 2119 1
+ 17 84
+ 2122 365
+ 69 151
+ 2124 1210
= 2125 1
+ 5 250
+ 17 2127
+ 69 25
= 2129 1084
spec 829 5 830
spec 2130 250 2131
+ 84 365
+ 17 2133
+ 69 1747
= 2135 70
+ 151 25
+ 17 299
= 2137 2138
spec 997 5 998
spec 2139 151 2140
refl 2134
law 2142
subst 2136 2133 2127 2141 2143
+ 2124 1
+ 69 299
= 2145 2146
spec 881 84 882
spec 2147 365 2148
subst 2126 2134 2128 2144 2149
subst 2126 2128 2118 2132 2150
+ 2122 152
+ 2124 147
= 2153 2145
spec 855 5 856
refl 2152
law 2156
subst 2154 152 365 2155 2157
+ 1 147
= 2119 2159
spec 985 17 986
refl 312
law 2162
subst 2160 90 2122 2161 2163
subst 2121 2152 2123 2158 2164
subst 2121 2123 2118 2151 2165
subst 2120 312 2118 2166 2163
+ 250 215
+ 763 456
= 2169 1
+ 5 257
+ 84 2171
+ 17 252
+ 151 2173
= 2174 1
+ 84 257
+ 5 2176
+ 151 252
+ 17 2178
= 2179 25
+ 151 70
= 2181 2146
spec 997 17 998
spec 2182 151 2183
refl 2177
law 2185
subst 2180 2176 2117 2184 2186
spec 2139 257 2140
subst 2175 2177 2118 2187 2188
+ 151 215
+ 84 2190
+ 146 456
+ 151 2192
= 2193 299
= 2192 1
+ 5 202
+ 17 158
= 2197 25
spec 855 17 856
refl 2196
law 2200
subst 2198 202 257 2199 2201
+ 146 25
+ 17 853
= 2203 2204
spec 868 5 869
spec 2205 17 2206
subst 2195 2196 2171 2202 2207
refl 2191
law 2209
subst 2194 2190 2171 2208 2210
+ 763 1
+ 151 853
= 2212 2213
+ 199 1
= 2215 994
all 2216
spec 23 84 421
spec 2217 151 2218
spec 2214 215 2219
subst 2170 2191 2172 2211 2220
subst 2170 2172 2118 2189 2221
+ 250 18
+ 763 1106
= 2224 2212
= 70 216
spec 15 17 421
spec 2226 5 2227
refl 2223
law 2229
subst 2225 18 215 2228 2230
= 2115 1107
spec 855 84 856
refl 2114
law 2234
subst 2232 161 250 2233 2235
subst 2116 2223 2168 2231 2236
subst 2116 2168 2118 2222 2237
subst 2116 2118 312 2167 2238
+ 2111 1
= 2112 2240
refl 2110
law 2242
subst 2241 70 18 421 2243
subst 2113 2114 312 2239 2244
+ 69 250
+ 1 2246
= 1 2112
+ 250 216
+ 763 471
= 2250 1
+ 1 2124
+ 84 2252
+ 84 146
+ 5 2254
+ 151 2255
= 2256 1
+ 84 2124
+ 1 2258
+ 151 2254
+ 5 2260
= 2261 8
+ 151 85
= 2263 1042
spec 997 69 998
spec 2264 151 2265
refl 2259
law 2267
subst 2262 2258 2246 2266 2268
spec 997 1 998
spec 958 2124 2270
subst 2257 2259 2247 2269 2271
+ 151 216
+ 84 2273
+ 146 471
+ 151 2275
= 2276 299
= 2275 1
+ 1 310
+ 5 2107
= 2280 8
spec 855 69 856
refl 2279
law 2283
subst 2281 310 2124 2282 2284
spec 868 1 869
spec 996 69 2286
subst 2278 2279 2252 2285 2287
refl 2274
law 2289
subst 2277 2273 2252 2288 2290
spec 2214 216 2219
subst 2251 2274 2253 2291 2292
subst 2251 2253 2247 2272 2293
+ 250 70
+ 763 300
= 2296 2212
spec 1110 1 1111
refl 2295
law 2299
subst 2297 70 216 2298 2300
+ 1 300
= 2112 2302
subst 2303 161 250 2233 2243
subst 2113 2295 2249 2301 2304
subst 2113 2249 2247 2294 2305
subst 2248 2110 2247 2306 2243
+ 2124 363
+ 2254 365
= 2309 1
+ 1 250
+ 69 2311
spec 959 1 960
spec 828 250 2313
+ 151 363
+ 69 2315
+ 146 365
+ 84 2317
= 2318 85
= 2317 1
+ 1 161
+ 5 2111
= 2322 8
refl 2321
law 2324
subst 2323 161 250 2233 2325
spec 996 84 2286
subst 2320 2321 2311 2326 2327
refl 2316
law 2329
subst 2319 2315 2311 2328 2330
+ 2254 1
+ 84 853
= 2332 2333
spec 1046 151 1047
spec 2334 363 2335
subst 2310 2316 2312 2331 2336
subst 2310 2312 2247 2314 2337
+ 2124 85
+ 2254 152
= 2340 2332
spec 985 1 986
refl 2339
law 2343
subst 2341 85 363 2342 2344
+ 1 152
= 2108 2346
refl 311
law 2348
subst 2347 310 2124 2282 2349
subst 2109 2339 2308 2345 2350
subst 2109 2308 2247 2338 2351
subst 2109 2247 2110 2307 2352
subst 2109 2110 312 2245 2353
intro 2354
gen 2355
gen 2356
gen 2357
gen 2358
gen 2359
gen 2360
mp 320 2106 2361
intro 2362
+ 299 1106
+ 300 1106
= 2364 2365
+ 202 1
= 2215 2367
= 199 202
imp 2368 2369
+ 717 1
= 2371 8
= 717 5
imp 2372 2373
all 2374
spec 40 299 421
spec 2375 300 2376
spec 2370 1106 2377
mp 2366 2378 421
intro 2379
+ 199 297
= 2381 1
+ 202 70
+ 158 300
= 2384 1
+ 297 18
+ 161 1106
= 2387 1
+ 17 426
+ 5 2389
+ 202 297
= 1 2391
= 2391 1
+ 471 456
+ 257 426
= 2395 1
+ 84 456
+ 5 2397
+ 151 426
+ 17 2399
= 2400 25
= 2399 1
+ 17 297
+ 69 161
= 2404 70
spec 985 69 986
refl 2403
law 2407
subst 2405 297 426 2406 2408
spec 2182 69 2183
subst 2402 2403 2389 2409 2410
refl 2398
law 2412
subst 2401 2397 2389 2411 2413
= 258 2138
spec 1088 84 1089
spec 2415 456 2416
subst 2396 2398 2390 2414 2417
+ 471 1106
+ 257 297
= 2420 258
refl 2419
law 2422
subst 2421 1106 456 1112 2423
+ 1 297
= 2391 2425
spec 985 5 986
refl 2365
law 2428
subst 2426 300 471 2427 2429
subst 2393 2419 2394 2424 2430
subst 2393 2394 2390 2418 2431
subst 2392 2365 2390 2432 2429
+ 426 215
+ 250 456
= 2435 1
+ 5 2122
+ 69 2437
+ 17 2124
+ 84 2439
= 2440 1
+ 69 2122
+ 5 2442
+ 17 2258
= 2444 25
spec 1921 84 1922
refl 2443
law 2447
subst 2445 2442 2389 2446 2448
+ 84 25
+ 17 85
= 2450 2451
spec 959 5 960
spec 2452 2122 2453
subst 2441 2443 2390 2449 2454
+ 84 215
+ 69 2456
+ 151 456
+ 84 2458
= 2459 85
= 2458 1
+ 5 90
+ 17 310
= 2463 25
refl 2462
law 2465
subst 2464 90 2122 2161 2466
spec 2139 17 2140
subst 2461 2462 2437 2467 2468
refl 2457
law 2470
subst 2460 2456 2437 2469 2471
spec 1043 215 1048
subst 2436 2457 2438 2472 2473
subst 2436 2438 2390 2455 2474
+ 426 18
+ 250 1106
= 2477 251
refl 2476
law 2479
subst 2478 18 215 2228 2480
= 2387 1107
refl 2386
law 2483
subst 2482 297 426 2406 2484
subst 2388 2476 2434 2481 2485
subst 2388 2434 2390 2475 2486
subst 2388 2390 2365 2433 2487
= 2302 2387
= 1 158
refl 202
law 2491
subst 2490 202 297 421 2492
+ 161 1
= 2494 2387
= 1 300
refl 70
law 2497
subst 2496 70 18 421 2498
subst 2495 18 70 2499 2484
subst 2489 297 202 2493 2500
subst 2385 2386 2365 2488 2501
+ 1 2439
= 1 2384
+ 257 216
+ 252 471
= 2506 1
+ 17 2252
spec 829 1 830
spec 1099 2124 2509
+ 17 2273
+ 69 2275
= 2512 70
refl 2511
law 2514
subst 2513 2273 2252 2288 2515
spec 878 216 883
subst 2507 2511 2508 2516 2517
subst 2507 2508 2503 2510 2518
+ 257 70
+ 252 300
= 2521 876
refl 2520
law 2523
subst 2522 70 216 2298 2524
= 2384 2302
refl 2383
law 2527
subst 2526 202 257 2199 2528
subst 2385 2520 2505 2525 2529
subst 2385 2505 2503 2519 2530
subst 2504 2383 2503 2531 2528
+ 984 456
+ 259 426
= 2534 1
+ 1 2458
+ 146 426
+ 5 2537
= 2538 8
= 2537 1
+ 69 2107
= 2541 70
refl 2463
law 2543
subst 2542 310 2124 2282 2544
+ 146 70
= 2546 877
spec 868 17 869
spec 2547 69 2548
subst 2540 2463 2439 2545 2549
refl 2536
law 2551
subst 2539 2458 2439 2550 2552
+ 259 1
= 2554 995
spec 22 151 1118
spec 2555 456 2556
subst 2535 2536 2503 2553 2557
+ 984 1106
+ 259 297
= 2560 2554
refl 2559
law 2562
subst 2561 1106 456 1112 2563
= 2381 2425
spec 855 1 856
refl 2364
law 2567
subst 2565 299 984 2566 2568
subst 2382 2559 2533 2564 2569
subst 2382 2533 2503 2558 2570
subst 2382 2503 2383 2532 2571
subst 2382 2383 2365 2502 2572
mp 2366 2380 2573
intro 2574
intro 2575
gen 2576
gen 2577
gen 2578
gen 2579
gen 2580
gen 2581
mp 309 2363 2582
intro 2583
= 273 281
imp 2585 56
all 2586
imp 2587 56
= 280 272
imp 2589 56
all 2590
imp 2591 56
+ 310 146
+ 2593 1
+ 151 158
= 2594 2595
imp 2596 56
all 2597
imp 2598 56
+ 2595 1
= 2600 5
imp 2601 56
all 2602
imp 2603 56
= 2594 5
imp 2605 56
all 2606
imp 2607 56
imp 2604 2608
imp 2599 2609
+ 25 151
+ 2107 388
+ 2612 1
= 2613 17
imp 2614 56
all 2615
imp 2616 56
= 2613 5
imp 2618 56
all 2619
imp 2620 56
imp 65 2621
imp 2617 2622
all 2623
+ 69 300
+ 92 84
spec 82 2626 421
spec 2624 2625 2627
spec 2610 2611 2628
= 2626 2625
= 279 1
imp 2631 2608
spec 67 2626 421
spec 2632 2625 2633
+ 5 426
= 1 272
= 272 1
+ 69 471
spec 2452 84 2453
= 272 85
refl 2625
law 2641
subst 2640 300 471 2427 2642
subst 2637 2638 2635 2639 2643
subst 2636 2625 2635 2644 2642
+ 5 69
+ 2646 84
+ 2122 1
= 2648 2451
spec 1088 69 1089
spec 2649 84 2650
= 279 984
spec 1110 5 1111
refl 2626
law 2654
subst 2652 92 2646 2653 2655
subst 2631 2647 2635 2651 2656
subst 2631 2635 2625 2645 2657
mp 2630 2634 2658
mp 2592 2629 2659
+ 274 1
= 2661 281
imp 2662 56
all 2663
imp 2664 56
+ 84 717
= 2600 2666
imp 2667 56
all 2668
imp 2669 56
+ 2666 1
= 2671 5
imp 2672 56
all 2673
imp 2674 56
imp 2675 2604
imp 2670 2676
+ 146 480
+ 2678 1
= 2679 17
imp 2680 56
all 2681
imp 2682 56
= 2679 5
imp 2684 56
all 2685
imp 2686 56
imp 65 2687
imp 2683 2688
all 2689
spec 82 2625 421
spec 2690 2138 2691
spec 2677 2611 2692
mp 278 2693 421
= 2138 2611
= 274 1
imp 2696 2675
spec 67 2138 421
spec 2697 2611 2698
+ 1 257
= 1 281
= 281 1
+ 1 17
+ 2703 151
+ 2646 1
= 2705 1098
spec 22 17 1118
spec 2706 151 2707
= 281 854
spec 2226 1 2227
refl 2611
law 2711
subst 2709 25 2703 2710 2712
subst 2702 2704 2700 2708 2713
subst 2701 2611 2700 2714 2712
+ 17 984
spec 1099 151 2509
= 274 70
refl 2138
law 2719
subst 2718 299 984 2566 2720
subst 2696 2716 2700 2717 2721
subst 2696 2700 2611 2715 2722
mp 2695 2699 2723
mp 2665 2694 2724
mp 2588 2660 2725
intro 2726
mp 286 421 2727
= 280 274
imp 2729 56
all 2730
imp 2731 56
= 273 279
imp 2733 56
all 2734
imp 2735 56
= 2600 2593
imp 2737 56
all 2738
imp 2739 56
imp 2608 2604
imp 2740 2741
spec 2690 2626 2691
spec 2742 2138 2743
= 2625 2626
imp 2637 2604
spec 67 2625 421
spec 2746 2626 2747
= 1 279
subst 2749 2626 2635 2657 2655
subst 2637 2635 2626 2750 2644
mp 2745 2748 2751
mp 2736 2744 2752
+ 281 1
= 2754 274
imp 2755 56
all 2756
imp 2757 56
+ 90 388
= 2594 2759
imp 2760 56
all 2761
imp 2762 56
+ 2759 1
= 2764 5
imp 2765 56
all 2766
imp 2767 56
imp 2768 2608
imp 2763 2769
spec 2624 2611 2627
spec 2770 2138 2771
mp 285 2772 421
= 2611 2138
imp 2702 2768
spec 67 2611 421
spec 2775 2138 2776
= 1 274
subst 2778 2138 2700 2722 2720
subst 2702 2700 2138 2779 2714
mp 2774 2777 2780
mp 2758 2773 2781
mp 2732 2753 2782
intro 2783
mp 287 2728 2784
intro 2785
gen 2786
gen 2787
gen 2788
gen 2789
gen 2790
gen 2791
mp 296 2584 2792
intro 2793
+ 257 69
+ 2795 1
+ 259 69
= 2796 2797
imp 2798 56
all 2799
imp 2800 56
+ 252 5
+ 2802 1
+ 389 5
= 2803 2804
imp 2805 56
all 2806
imp 2807 56
= 876 389
imp 2809 56
all 2810
imp 2811 56
imp 2808 2812
+ 765 5
+ 2814 1
= 2815 18
imp 2816 56
all 2817
imp 2818 56
+ 765 1
= 2820 17
imp 2821 56
all 2822
imp 2823 56
imp 2819 2824
all 2825
spec 110 471 421
spec 2826 984 2827
spec 2813 17 2828
+ 250 5
+ 2830 1
= 2831 2797
imp 2832 56
all 2833
imp 2834 56
= 2796 2830
imp 2836 56
all 2837
imp 2838 56
+ 252 84
+ 2840 1
+ 763 17
= 2841 2842
imp 2843 56
all 2844
imp 2845 56
+ 2842 1
= 2847 5
imp 2848 56
all 2849
imp 2850 56
= 2841 5
imp 2852 56
all 2853
imp 2854 56
imp 2851 2855
imp 2846 2856
+ 984 17
+ 765 151
+ 2859 1
= 2860 17
imp 2861 56
all 2862
imp 2863 56
= 2860 5
imp 2865 56
all 2866
imp 2867 56
imp 65 2868
imp 2864 2869
all 2870
+ 426 1
+ 471 17
spec 82 2873 421
spec 2871 2872 2874
spec 2857 2858 2875
= 2873 2872
= 2795 1
imp 2878 2855
spec 67 2873 421
spec 2879 2872 2880
+ 84 18
+ 151 1106
= 2883 1
+ 151 300
= 2885 1
+ 1 426
= 1 2830
= 2830 1
spec 828 84 2313
+ 84 152
= 2891 85
refl 1920
law 2893
subst 2892 85 363 2342 2894
spec 1043 1 1048
subst 2889 1920 364 2895 2896
subst 2889 364 2887 2890 2897
refl 2872
law 2899
subst 2888 2872 2887 2898 2900
+ 84 216
+ 151 471
= 2903 1
+ 5 161
= 2905 8
refl 2425
law 2907
subst 2906 297 426 2406 2908
spec 958 69 2270
subst 2904 2425 2887 2909 2910
= 2885 299
refl 1919
law 2913
subst 2912 70 216 2298 2914
subst 2886 2902 2887 2911 2915
subst 2886 2887 2872 2901 2916
= 2883 299
refl 2882
law 2919
subst 2918 18 70 2499 2920
subst 2884 1919 2872 2917 2921
= 1 2883
subst 2918 18 215 2228 2920
subst 2884 2456 2437 2469 2924
subst 2923 2882 2437 2925 2920
spec 2415 17 2416
subst 2878 2462 2437 2467 2927
subst 2878 2437 2882 2926 2928
subst 2878 2882 2872 2922 2929
mp 2877 2881 2930
mp 2839 2876 2931
= 2803 2797
imp 2933 56
all 2934
imp 2935 56
= 2831 2802
imp 2937 56
all 2938
imp 2939 56
+ 765 17
= 2847 2941
imp 2942 56
all 2943
imp 2944 56
+ 2941 1
= 2946 5
imp 2947 56
all 2948
imp 2949 56
imp 2950 2851
imp 2945 2951
+ 1875 69
+ 2953 1
= 2954 17
imp 2955 56
all 2956
imp 2957 56
= 2954 5
imp 2959 56
all 2960
imp 2961 56
imp 65 2962
imp 2958 2963
all 2964
spec 82 2872 421
spec 2965 258 2966
spec 2952 2858 2967
= 2212 765
imp 2969 56
all 2970
imp 2971 56
= 2847 2814
imp 2973 56
all 2974
imp 2975 56
imp 65 2976
imp 2972 2977
+ 1875 1
+ 151 347
= 2979 2980
imp 2981 56
all 2982
imp 2983 56
+ 1875 17
+ 2985 1
+ 2980 5
= 2986 2987
imp 2988 56
all 2989
imp 2990 56
imp 65 2991
imp 2984 2992
all 2993
+ 388 347
+ 2995 1
= 2996 69
imp 2997 56
all 2998
imp 2999 56
+ 2995 17
+ 3001 1
= 3002 92
imp 3003 56
all 3004
imp 3005 56
imp 65 3006
imp 3000 3007
all 3008
all 3009
spec 101 426 421
spec 3010 257 3011
spec 2994 1 3012
spec 2978 1 3013
mp 256 3014 421
spec 59 1 421
mp 59 3015 3016
mp 2940 2968 3017
= 258 2858
= 2802 1
imp 3020 2950
spec 67 258 421
spec 3021 2858 3022
= 1 2797
= 2797 1
+ 1 202
+ 5 158
= 3027 8
refl 3026
law 3029
subst 3028 202 257 2199 3030
spec 2555 17 2556
subst 3025 3026 2700 3031 3032
refl 2858
law 3034
subst 3024 2858 2700 3033 3035
spec 878 1 883
subst 3020 2138 2716 2721 3037
subst 3020 2716 2700 2717 3038
subst 3020 2700 2858 3036 3039
mp 3019 3023 3040
mp 2936 3018 3041
mp 2835 2932 3042
mp 2801 2829 3043
intro 3044
intro 3045
gen 3046
gen 3047
gen 3048
gen 3049
gen 3050
gen 3051
mp 271 2794 3052
intro 3053
= 225 234
imp 3055 56
all 3056
imp 3057 56
= 233 224
imp 3059 56
all 3060
imp 3061 56
+ 388 90
s 3063
+ 3064 1
+ 717 84
s 3066
= 3065 3067
imp 3068 56
all 3069
imp 3070 56
+ 3067 1
= 3072 5
imp 3073 56
all 3074
imp 3075 56
= 3065 5
imp 3077 56
all 3078
imp 3079 56
imp 3076 3080
imp 3071 3081
+ 84 92
+ 347 310
s 3084
+ 3085 1
= 3086 17
imp 3087 56
all 3088
imp 3089 56
= 3086 5
imp 3091 56
all 3092
imp 3093 56
imp 65 3094
imp 3090 3095
all 3096
+ 299 17
s 3098
s 2137
spec 82 3100 421
spec 3097 3099 3101
spec 3082 3083 3102
= 3100 3099
= 232 1
imp 3105 3080
spec 67 3100 421
spec 3106 3099 3107
s 0
+ 3109 2700
= 1 224
= 224 1
+ 2700 3109
+ 5 252
+ 3114 3109
= 3115 1
+ 3109 257
+ 1 3117
+ 3109 1
+ 5 3119
+ 3109 8
= 3120 3121
spec 34 1 421
spec 33 3109 3123
spec 3122 257 3124
+ 257 3109
+ 1 3126
+ 252 3109
+ 5 3128
= 3129 8
= 3128 1
+ 3109 151
+ 17 3132
+ 69 3119
+ 3109 70
= 3134 3135
spec 829 3109 830
spec 3136 151 3137
+ 151 3109
+ 17 3139
+ 146 3109
+ 69 3141
= 3142 70
spec 855 3109 856
refl 3140
law 3145
subst 3143 3139 3132 3144 3146
spec 878 3109 883
subst 3131 3140 3133 3147 3148
subst 3131 3133 3117 3138 3149
refl 3127
law 3151
subst 3130 3126 3117 3150 3152
+ 3114 1
+ 5 876
= 3154 3155
spec 22 257 1118
spec 3156 3109 3157
subst 3116 3127 3118 3153 3158
subst 3116 3118 3110 3125 3159
s 2700
= 1 3115
+ 2700 0
s 3163
+ 3114 0
s 3165
s 1
= 3166 3167
add0 2700
law 3169
refl 3164
law 3171
subst 3168 3163 2700 3170 3172
addS 2700 0
law 3174
subst 3116 3164 3161 3173 3175
refl 3113
law 3177
subst 3162 3113 3161 3176 3178
= 224 3167
= 223 1
= 223 216
refl 3098
law 3183
subst 3182 299 984 2566 3184
subst 3181 2858 2700 3033 3185
refl 3099
law 3187
subst 3180 3098 2700 3186 3188
subst 3112 3161 3113 3179 3189
subst 3112 3113 3110 3160 3190
subst 3111 3099 3110 3191 3188
= 232 3167
= 231 1
+ 151 2703
+ 146 2646
= 3196 1
spec 996 17 2286
subst 3197 3026 2700 3031 3198
= 231 853
refl 2137
law 3201
subst 3200 25 2703 2710 3202
subst 3194 3195 2700 3199 3203
refl 3100
law 3205
subst 3193 2137 2700 3204 3206
subst 3105 3161 3113 3179 3207
subst 3105 3113 3110 3160 3208
subst 3105 3110 3099 3192 3209
mp 3104 3108 3210
mp 3062 3103 3211
+ 226 1
= 3213 234
imp 3214 56
all 3215
imp 3216 56
+ 158 151
= 3072 3218
imp 3219 56
all 3220
imp 3221 56
+ 3218 1
= 3223 5
imp 3224 56
all 3225
imp 3226 56
imp 3227 3076
imp 3222 3228
+ 483 151
s 3230
+ 3231 1
= 3232 17
imp 3233 56
all 3234
imp 3235 56
= 3232 5
imp 3237 56
all 3238
imp 3239 56
imp 65 3240
imp 3236 3241
all 3242
+ 300 69
spec 82 3099 421
spec 3243 3244 3245
spec 3229 3083 3246
mp 230 3247 421
= 3244 3083
= 226 1
imp 3250 3227
spec 67 3244 421
spec 3251 3083 3252
= 1 234
= 234 1
+ 84 2646
+ 151 2122
= 3257 1
+ 17 161
= 3259 25
refl 1108
law 3261
subst 3260 297 426 2406 3262
spec 2139 69 2140
subst 3258 1108 2635 3263 3264
= 234 299
refl 3083
law 3267
subst 3266 92 2646 2653 3268
subst 3255 3256 2635 3265 3269
subst 3254 3083 2635 3270 3268
+ 257 84
= 3272 1
spec 2415 69 2416
subst 3273 1108 2635 3263 3274
= 226 363
refl 3244
law 3277
subst 3276 300 471 2427 3278
subst 3250 1076 2635 3275 3279
subst 3250 2635 3083 3271 3280
mp 3249 3253 3281
mp 3217 3248 3282
mp 3058 3212 3283
intro 3284
mp 239 421 3285
= 233 226
imp 3287 56
all 3288
imp 3289 56
= 225 232
imp 3291 56
all 3292
imp 3293 56
= 3072 3064
imp 3295 56
all 3296
imp 3297 56
imp 3080 3076
imp 3298 3299
spec 3243 3100 3245
spec 3300 3244 3301
= 3099 3100
imp 3112 3076
spec 67 3099 421
spec 3304 3100 3305
= 1 232
subst 3307 3100 3110 3209 3206
subst 3112 3110 3100 3308 3191
mp 3303 3306 3309
mp 3294 3302 3310
+ 234 1
= 3312 226
imp 3313 56
all 3314
imp 3315 56
+ 146 310
= 3065 3317
imp 3318 56
all 3319
imp 3320 56
+ 3317 1
= 3322 5
imp 3323 56
all 3324
imp 3325 56
imp 3326 3080
imp 3321 3327
spec 3097 3083 3101
spec 3328 3244 3329
mp 238 3330 421
= 3083 3244
imp 3255 3326
spec 67 3083 421
spec 3333 3244 3334
= 1 226
subst 3336 3244 2635 3280 3278
subst 3255 2635 3244 3337 3270
mp 3332 3335 3338
mp 3316 3331 3339
mp 3290 3311 3340
intro 3341
mp 240 3286 3342
intro 3343
gen 3344
gen 3345
gen 3346
gen 3347
gen 3348
gen 3349
mp 249 3054 3350
intro 3351
= 456 1
= 1106 1
subst 3354 70 216 2298 2499
= 1 1106
refl 18
law 3357
subst 3356 18 215 2228 3358
subst 3353 18 216 3355 3359
intro 3360
gen 3361
gen 3362
gen 3363
gen 3364
mp 222 3352 3365
intro 3366
+ 202 69
= 225 3368
imp 3369 56
all 3370
imp 3371 56
+ 717 5
s 3373
+ 3374 1
+ 158 5
= 3375 3376
imp 3377 56
all 3378
imp 3379 56
s 717
+ 3381 1
= 3382 158
imp 3383 56
all 3384
imp 3385 56
imp 3380 3386
+ 483 5
s 3388
+ 3389 1
= 3390 18
imp 3391 56
all 3392
imp 3393 56
s 483
+ 3395 1
= 3396 17
imp 3397 56
all 3398
imp 3399 56
imp 3394 3400
all 3401
spec 126 299 421
spec 3402 300 3403
spec 3387 17 3404
s 3376
+ 3406 1
= 3407 3368
imp 3408 56
all 3409
imp 3410 56
= 225 3406
imp 3412 56
all 3413
imp 3414 56
+ 480 17
s 3416
= 3072 3417
imp 3418 56
all 3419
imp 3420 56
+ 3417 1
= 3422 5
imp 3423 56
all 3424
imp 3425 56
imp 3426 3076
imp 3421 3427
+ 300 17
s 2367
spec 3243 3430 3245
spec 3428 3429 3431
= 3099 3430
spec 3304 3430 3305
= 1 3406
= 3406 1
= 3406 3167
= 3376 1
= 3376 13
refl 2367
law 3440
subst 3439 202 257 2199 3441
subst 3438 258 2700 3039 3442
refl 3430
law 3444
subst 3437 2367 2700 3443 3445
subst 3436 3161 3113 3179 3446
subst 3436 3113 3110 3160 3447
subst 3435 3430 3110 3448 3445
subst 3112 3110 3430 3449 3191
mp 3433 3434 3450
mp 3415 3432 3451
+ 161 5
+ 3453 1
= 3454 3368
imp 3455 56
all 3456
imp 3457 56
= 3407 3453
imp 3459 56
all 3460
imp 3461 56
+ 2111 17
= 3422 3463
imp 3464 56
all 3465
imp 3466 56
+ 3463 1
= 3468 5
imp 3469 56
all 3470
imp 3471 56
imp 3472 3426
imp 3467 3473
+ 432 69
s 3475
+ 3476 1
= 3477 17
imp 3478 56
all 3479
imp 3480 56
= 3477 5
imp 3482 56
all 3483
imp 3484 56
imp 65 3485
imp 3481 3486
all 3487
+ 297 1
spec 82 3430 421
spec 3488 3489 3490
spec 3474 3429 3491
s 480
+ 3493 1
= 3494 2111
imp 3495 56
all 3496
imp 3497 56
+ 2111 5
= 3422 3499
imp 3500 56
all 3501
imp 3502 56
imp 65 3503
imp 3498 3504
s 432
+ 3506 1
= 3507 1930
imp 3508 56
all 3509
imp 3510 56
+ 432 17
s 3512
+ 3513 1
+ 1930 5
= 3514 3515
imp 3516 56
all 3517
imp 3518 56
imp 65 3519
imp 3511 3520
all 3521
s 334
+ 3523 1
= 3524 69
imp 3525 56
all 3526
imp 3527 56
+ 334 17
s 3529
+ 3530 1
= 3531 92
imp 3532 56
all 3533
imp 3534 56
imp 65 3535
imp 3528 3536
all 3537
all 3538
spec 144 202 421
spec 3539 297 3540
spec 3522 1 3541
spec 3505 1 3542
mp 165 3543 421
mp 59 3544 3016
mp 3462 3492 3545
= 3489 3429
= 3453 1
imp 3548 3472
spec 67 3489 421
spec 3549 3429 3550
= 1 3368
= 3368 1
= 3368 216
refl 3429
law 3555
subst 3554 300 471 2427 3556
subst 3553 2873 2437 2928 3557
subst 3552 3429 2437 3558 3556
subst 2884 2437 3429 3559 2925
subst 2912 70 18 421 2914
subst 2886 2882 3429 3560 3561
= 1 2885
subst 3563 1919 2887 2916 2914
= 3453 13
refl 3489
law 3566
subst 3565 297 426 2406 3567
subst 3548 2872 2887 2898 3568
subst 3548 2887 1919 3564 3569
subst 3548 1919 3429 3562 3570
mp 3547 3551 3571
mp 3458 3546 3572
mp 3411 3452 3573
mp 3372 3405 3574
intro 3575
intro 3576
gen 3577
gen 3578
gen 3579
gen 3580
gen 3581
gen 3582
mp 214 3367 3583
intro 3584
+ 158 18
+ 3586 1
= 3587 2114
imp 3588 56
all 3589
imp 3590 56
+ 480 5
+ 3592 1
= 3593 3499
imp 3594 56
all 3595
imp 3596 56
+ 480 1
= 3598 2111
imp 3599 56
all 3600
imp 3601 56
imp 3597 3602
+ 432 5
+ 3604 1
= 3605 18
imp 3606 56
all 3607
imp 3608 56
+ 432 1
= 3610 17
imp 3611 56
all 3612
imp 3613 56
imp 3609 3614
all 3615
spec 110 202 421
spec 3616 297 3617
spec 3603 8 3618
= 177 2114
imp 3620 56
all 3621
imp 3622 56
= 3587 148
imp 3624 56
all 3625
imp 3626 56
+ 480 1106
+ 3628 1
+ 724 90
= 3629 3630
imp 3631 56
all 3632
imp 3633 56
+ 3630 1
= 3635 5
imp 3636 56
all 3637
imp 3638 56
= 3629 5
imp 3640 56
all 3641
imp 3642 56
imp 3639 3643
imp 3634 3644
+ 297 8
+ 432 297
+ 3647 1
= 3648 17
imp 3649 56
all 3650
imp 3651 56
= 3648 5
imp 3653 56
all 3654
imp 3655 56
imp 65 3656
imp 3652 3657
all 3658
+ 152 25
+ 202 8
spec 82 3661 421
spec 3659 3660 3662
spec 3645 3646 3663
= 3661 3660
= 3586 1
imp 3666 3643
spec 67 3661 421
spec 3667 3660 3668
+ 1 2171
= 1 148
= 148 1
+ 365 2703
+ 1210 2646
= 3674 1
+ 5 2700
spec 32 257 1102
+ 5 3195
+ 17 3196
= 3679 25
refl 3678
law 3681
subst 3680 3195 2700 3199 3682
= 1219 2204
spec 1088 151 1089
spec 3684 2703 3685
subst 3675 3678 3676 3683 3686
subst 3675 3676 3670 3677 3687
+ 365 25
+ 1210 92
= 3690 1219
refl 3689
law 3692
subst 3691 25 2703 2710 3693
+ 1 92
= 148 3695
refl 3660
law 3697
subst 3696 152 365 2155 3698
subst 3672 3689 3673 3694 3699
subst 3672 3673 3670 3688 3700
subst 3671 3660 3670 3701 3698
+ 257 13
+ 252 215
= 3704 1
+ 1 365
+ 17 3706
+ 5 1210
+ 69 3708
= 3709 1
+ 1 366
+ 5 1328
= 3712 8
spec 2130 151 2131
refl 3711
law 3715
subst 3713 366 2171 3714 3716
spec 1099 365 2509
subst 3710 3711 3670 3717 3718
+ 151 13
+ 17 3720
+ 146 215
+ 69 3722
= 3723 70
= 3722 1
+ 5 147
= 3726 8
refl 2346
law 3728
subst 3727 152 365 2155 3729
spec 996 5 2286
subst 3725 2346 3706 3730 3731
refl 3721
law 3733
subst 3724 3720 3706 3732 3734
spec 878 13 883
subst 3705 3721 3707 3735 3736
subst 3705 3707 3670 3719 3737
+ 257 8
+ 252 18
= 3740 876
= 25 2703
spec 15 5 421
spec 3742 1 3743
refl 3739
law 3745
subst 3741 8 13 3744 3746
+ 1 18
= 3586 3748
refl 3661
law 3750
subst 3749 202 257 2199 3751
subst 3666 3739 3703 3747 3752
subst 3666 3703 3670 3738 3753
subst 3666 3670 3660 3702 3754
mp 3665 3669 3755
mp 3627 3664 3756
+ 153 1
= 3758 2114
imp 3759 56
all 3760
imp 3761 56
+ 147 310
= 3635 3763
imp 3764 56
all 3765
imp 3766 56
+ 3763 1
= 3768 5
imp 3769 56
all 3770
imp 3771 56
imp 3772 3639
imp 3767 3773
+ 1815 310
+ 3775 1
= 3776 17
imp 3777 56
all 3778
imp 3779 56
= 3776 5
imp 3781 56
all 3782
imp 3783 56
imp 65 3784
imp 3780 3785
all 3786
+ 85 92
spec 82 3660 421
spec 3787 3788 3789
spec 3774 3646 3790
mp 181 3791 421
= 3788 3646
= 153 1
imp 3794 3772
spec 67 3788 421
spec 3795 3646 3796
+ 1 2635
= 1 2114
= 2114 1
+ 426 13
= 2168 1
+ 1 471
+ 69 3803
= 2172 1
+ 1 2638
= 2177 8
refl 3806
law 3808
subst 3807 2638 2635 2639 3809
spec 828 471 2313
subst 3805 3806 3798 3810 3811
+ 84 13
+ 69 3813
= 2191 85
= 2190 1
= 2196 8
refl 2302
law 3818
subst 3817 300 471 2427 3819
spec 958 5 2270
subst 3816 2302 3803 3820 3821
refl 3814
law 3823
subst 3815 3813 3803 3822 3824
spec 1043 13 1048
subst 3802 3814 3804 3825 3826
subst 3802 3804 3798 3812 3827
+ 426 8
= 2223 251
refl 3829
law 3831
subst 3830 8 13 3744 3832
= 2114 3748
refl 3646
law 3835
subst 3834 297 426 2406 3836
subst 3800 3829 3801 3833 3837
subst 3800 3801 3798 3828 3838
subst 3799 3646 3798 3839 3836
+ 363 2646
+ 365 2122
= 3842 1
+ 1 3256
+ 5 3257
= 3845 8
refl 3844
law 3847
subst 3846 3256 2635 3265 3848
+ 365 1
= 3850 957
spec 22 84 1118
spec 3851 2646 3852
subst 3843 3844 3798 3849 3853
+ 363 92
+ 365 90
= 3856 3850
refl 3855
law 3858
subst 3857 92 2646 2653 3859
+ 1 90
= 153 3861
refl 3788
law 3863
subst 3862 85 363 2342 3864
subst 3794 3855 3841 3860 3865
subst 3794 3841 3798 3854 3866
subst 3794 3798 3646 3840 3867
mp 3793 3797 3868
mp 3762 3792 3869
mp 3623 3757 3870
mp 3591 3619 3871
intro 3872
mp 187 421 3873
= 3587 153
imp 3875 56
all 3876
imp 3877 56
= 177 3586
imp 3879 56
all 3880
imp 3881 56
= 3635 3628
imp 3883 56
all 3884
imp 3885 56
imp 3643 3639
imp 3886 3887
spec 3787 3661 3789
spec 3888 3788 3889
= 3660 3661
imp 3672 3639
spec 67 3660 421
spec 3892 3661 3893
= 1 3586
subst 3895 3661 3670 3754 3751
subst 3672 3670 3661 3896 3701
mp 3891 3894 3897
mp 3882 3890 3898
+ 2114 1
= 3900 153
imp 3901 56
all 3902
imp 3903 56
= 3629 2115
imp 3905 56
all 3906
imp 3907 56
+ 2115 1
= 3909 5
imp 3910 56
all 3911
imp 3912 56
imp 3913 3643
imp 3908 3914
spec 3659 3646 3662
spec 3915 3788 3916
= 19 18
imp 3918 56
all 3919
imp 3920 56
+ 1106 1
= 3922 5
imp 3923 56
all 3924
imp 3925 56
= 3629 3499
imp 3927 56
all 3928
imp 3929 56
imp 3926 3930
imp 3602 3931
= 3610 1930
imp 3933 56
all 3934
imp 3935 56
+ 3512 1
= 3937 3515
imp 3938 56
all 3939
imp 3940 56
imp 65 3941
imp 3936 3942
all 3943
+ 334 1
= 3945 69
imp 3946 56
all 3947
imp 3948 56
+ 3529 1
= 3950 92
imp 3951 56
all 3952
imp 3953 56
imp 65 3954
imp 3949 3955
all 3956
all 3957
spec 101 202 421
spec 3958 297 3959
spec 3944 8 3960
spec 3932 8 3961
mp 186 3962 421
spec 59 8 421
mp 3921 3963 3964
mp 3591 3917 3965
= 3646 3788
imp 3800 3913
spec 67 3646 421
spec 3968 3788 3969
= 1 153
subst 3971 3788 3798 3867 3864
subst 3800 3798 3788 3972 3839
mp 3967 3970 3973
mp 3904 3966 3974
mp 3878 3899 3975
intro 3976
mp 188 3874 3977
intro 3978
gen 3979
gen 3980
gen 3981
gen 3982
gen 3983
gen 3984
mp 197 3585 3985
intro 3986
s 3586
+ 3988 1
= 3989 2114
imp 3990 56
all 3991
imp 3992 56
s 3592
+ 3994 1
= 3995 3499
imp 3996 56
all 3997
imp 3998 56
imp 3999 3498
s 3604
+ 4001 1
= 4002 18
imp 4003 56
all 4004
imp 4005 56
= 3507 17
imp 4007 56
all 4008
imp 4009 56
imp 4006 4010
all 4011
spec 126 202 421
spec 4012 297 4013
spec 4000 8 4014
= 150 2114
imp 4016 56
all 4017
imp 4018 56
= 3989 149
imp 4020 56
all 4021
imp 4022 56
s 3628
+ 4024 1
s 3630
= 4025 4026
imp 4027 56
all 4028
imp 4029 56
+ 4026 1
= 4031 5
imp 4032 56
all 4033
imp 4034 56
= 4025 5
imp 4036 56
all 4037
imp 4038 56
imp 4035 4039
imp 4030 4040
s 3647
+ 4042 1
= 4043 17
imp 4044 56
all 4045
imp 4046 56
= 4043 5
imp 4048 56
all 4049
imp 4050 56
imp 65 4051
imp 4047 4052
all 4053
s 3660
s 3661
spec 82 4056 421
spec 4054 4055 4057
spec 4041 3646 4058
= 4056 4055
= 3988 1
imp 4061 4039
spec 67 4056 421
spec 4062 4055 4063
+ 3109 3670
= 1 149
= 149 1
+ 3670 3109
+ 5 2173
+ 4069 3109
= 4070 1
+ 3109 2171
+ 1 4072
spec 3122 2171 3124
+ 2171 3109
+ 1 4075
+ 2173 3109
+ 5 4077
= 4078 8
= 4077 1
+ 5 3117
+ 17 3119
+ 3109 25
= 4082 4083
spec 1100 3109 1101
spec 4084 257 4085
+ 5 3126
+ 17 3128
= 4088 25
refl 4087
law 4090
subst 4089 3126 3117 3150 4091
+ 2173 1
+ 17 876
= 4093 4094
spec 1088 257 1089
spec 4095 3109 4096
subst 4080 4087 4081 4092 4097
subst 4080 4081 4072 4086 4098
refl 4076
law 4100
subst 4079 4075 4072 4099 4101
+ 4069 1
+ 5 4093
= 4103 4104
spec 22 2171 1118
spec 4105 3109 4106
subst 4071 4076 4073 4102 4107
subst 4071 4073 4065 4074 4108
s 3670
= 1 4070
+ 3670 0
s 4112
+ 4069 0
s 4114
= 4115 3167
add0 3670
law 4117
refl 4113
law 4119
subst 4116 4112 3670 4118 4120
addS 3670 0
law 4122
subst 4071 4113 4110 4121 4123
refl 4068
law 4125
subst 4111 4068 4110 4124 4126
= 149 3167
refl 4055
law 4129
subst 4128 3660 3670 3701 4130
subst 4067 4110 4068 4127 4131
subst 4067 4068 4065 4109 4132
subst 4066 4055 4065 4133 4130
= 3988 3167
refl 4056
law 4136
subst 4135 3661 3670 3754 4137
subst 4061 4110 4068 4127 4138
subst 4061 4068 4065 4109 4139
subst 4061 4065 4055 4134 4140
mp 4060 4064 4141
mp 4023 4059 4142
= 4031 3763
imp 4144 56
all 4145
imp 4146 56
imp 3772 4035
imp 4147 4148
s 3775
+ 4150 1
= 4151 17
imp 4152 56
all 4153
imp 4154 56
= 4151 5
imp 4156 56
all 4157
imp 4158 56
imp 65 4159
imp 4155 4160
all 4161
spec 82 4055 421
spec 4162 3788 4163
spec 4149 3646 4164
mp 157 4165 421
mp 3762 4166 3869
mp 4019 4143 4167
mp 3993 4015 4168
intro 4169
mp 166 421 4170
= 3989 153
imp 4172 56
all 4173
imp 4174 56
= 150 3988
imp 4176 56
all 4177
imp 4178 56
= 4031 4024
imp 4180 56
all 4181
imp 4182 56
imp 4039 4035
imp 4183 4184
spec 4162 4056 4163
spec 4185 3788 4186
= 4055 4056
imp 4067 4035
spec 67 4055 421
spec 4189 4056 4190
= 1 3988
subst 4192 4056 4065 4140 4137
subst 4067 4065 4056 4193 4133
mp 4188 4191 4194
mp 4179 4187 4195
= 4025 2115
imp 4197 56
all 4198
imp 4199 56
imp 3913 4039
imp 4200 4201
spec 4054 3646 4057
spec 4202 3788 4203
= 4025 3499
imp 4205 56
all 4206
imp 4207 56
imp 3926 4208
imp 3498 4209
spec 3522 8 3541
spec 4210 8 4211
mp 165 4212 421
mp 3921 4213 3964
mp 3993 4204 4214
mp 3904 4215 3974
mp 4175 4196 4216
intro 4217
mp 167 4171 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
gen 4224
gen 4225
mp 176 3987 4226
intro 4227
+ 128 17
+ 4229 1
= 4230 92
imp 4231 56
all 4232
imp 4233 56
= 135 4229
imp 4235 56
all 4236
imp 4237 56
s 310
+ 4239 1
s 151
+ 4241 69
= 4240 4242
imp 4243 56
all 4244
imp 4245 56
+ 4242 1
= 4247 5
imp 4248 56
all 4249
imp 4250 56
= 4240 5
imp 4252 56
all 4253
imp 4254 56
imp 4251 4255
imp 4246 4256
s 2107
+ 4258 1
= 4259 17
imp 4260 56
all 4261
imp 4262 56
= 4259 5
imp 4264 56
all 4265
imp 4266 56
imp 65 4267
imp 4263 4268
all 4269
+ 118 5
spec 82 112 421
spec 4270 4271 4272
spec 4257 25 4273
= 112 4271
= 134 1
imp 4276 4255
spec 67 112 421
spec 4277 4271 4278
= 1 4229
s 85
= 129 4281
spec 11 69 421
spec 4282 5 4283
refl 4271
law 4285
subst 4280 4271 112 4284 4286
mp 4275 4279 4287
mp 4238 4274 4288
+ 4241 1
= 4290 84
imp 4291 56
all 4292
imp 4293 56
= 4247 300
imp 4295 56
all 4296
imp 4297 56
imp 78 4298
imp 4294 4299
s 146
+ 4301 1
= 4302 151
imp 4303 56
all 4304
imp 4305 56
+ 4301 17
+ 4307 1
= 4308 152
imp 4309 56
all 4310
imp 4311 56
imp 65 4312
imp 4306 4313
all 4314
s 388
+ 4316 1
= 4317 69
imp 4318 56
all 4319
imp 4320 56
+ 4316 17
+ 4322 1
= 4323 92
imp 4324 56
all 4325
imp 4326 56
imp 65 4327
imp 4321 4328
all 4329
all 4330
spec 101 118 421
spec 4331 17 4332
spec 4315 5 4333
spec 4300 1 4334
mp 133 4335 421
mp 65 4336 421
mp 4234 4289 4337
intro 4338
intro 4339
gen 4340
gen 4341
gen 4342
gen 4343
mp 145 4228 4344
intro 4345
+ 4271 1
= 4347 18
imp 4348 56
all 4349
imp 4350 56
+ 128 5
+ 4352 1
= 4353 92
imp 4354 56
all 4355
imp 4356 56
imp 4357 133
+ 4241 5
+ 4359 1
= 4360 18
imp 4361 56
all 4362
imp 4363 56
= 4290 17
imp 4365 56
all 4366
imp 4367 56
imp 4364 4368
all 4369
s 17
spec 110 4371 421
spec 4370 5 4372
spec 4358 1 4373
= 4347 112
imp 4375 56
all 4376
imp 4377 56
= 4230 134
imp 4379 56
all 4380
imp 4381 56
= 135 5
imp 4383 56
all 4384
imp 4385 56
= 4230 5
imp 4387 56
all 4388
imp 4389 56
imp 4386 4390
imp 4382 4391
= 4247 17
imp 4393 56
all 4394
imp 4395 56
imp 65 4251
imp 4396 4397
all 4398
s 25
+ 4371 1
spec 82 4401 421
spec 4399 4400 4402
spec 4392 8 4403
= 4401 4400
= 4271 1
imp 4406 4390
spec 67 4401 421
spec 4407 4400 4408
s 70
= 119 4410
spec 11 17 421
spec 4411 1 4412
mp 4405 4409 4413
mp 4378 4404 4414
mp 117 4415 421
mp 4351 4374 4416
intro 4417
gen 4418
gen 4419
gen 4420
mp 127 4346 4421
intro 4422
spec 87 1 421
+ 70 5
= 4425 18
= 879 70
= 300 69
imp 4427 4428
= 2367 8
= 202 5
imp 4430 4431
all 4432
spec 40 70 421
spec 4433 17 4434
spec 4429 5 4435
= 3429 1
+ 1 2646
+ 90 5
= 1 4439
= 4439 1
+ 2122 5
= 4442 1
+ 5 216
spec 32 69 1102
+ 17 300
= 4446 25
refl 1098
law 4448
subst 4447 70 216 2298 4449
spec 2649 1 2650
subst 4443 1098 4444 4450 4451
subst 4443 4444 4438 4445 4452
= 4439 13
refl 103
law 4455
subst 4454 92 2646 2653 4456
subst 4441 2705 4438 4453 4457
subst 4440 103 4438 4458 4456
+ 216 5
= 2873 1
= 2462 8
refl 3695
law 4463
subst 4462 92 2646 2653 4464
spec 1117 5 1119
subst 4461 3695 4438 4465 4466
= 3429 2703
refl 4425
law 4469
subst 4468 70 216 2298 4470
subst 4437 4460 4438 4467 4471
subst 4437 4438 103 4459 4472
subst 4437 103 18 421 4473
mp 4426 4436 4474
mp 71 4424 4475
intro 4476
mp 89 421 4477
intro 4478
gen 4479
mp 106 421 4480
intro 4481
dne 4482
intro 4483
gen 4484
gen 4485
gen 4486
mp 111 4423 4487
intro 4488
= 704 90
imp 4490 56
all 4491
imp 4492 56
+ 2107 1
= 4494 310
imp 4495 56
all 4496
imp 4497 56
+ 310 8
= 4499 90
spec 4496 8 421
+ 2107 18
= 4502 216
= 1 151
= 1 147
refl 152
law 4506
subst 4505 152 84 421 4507
refl 84
law 4509
subst 4504 84 152 4508 4510
+ 147 1
= 4502 4512
= 1 69
subst 2496 70 17 421 2498
refl 17
law 4516
subst 4514 17 70 4515 4517
= 4502 1
+ 5 2124
+ 1 4520
+ 152 70
+ 147 300
= 1 4523
= 4523 1
+ 365 216
+ 1210 471
= 4527 1
+ 5 2252
spec 32 2124 1102
+ 5 2273
+ 17 2275
= 4532 25
refl 4531
law 4534
subst 4533 2273 2252 2288 4535
spec 3684 216 3685
subst 4528 4531 4529 4536 4537
subst 4528 4529 4521 4530 4538
+ 365 70
+ 1210 300
= 4541 1219
refl 4540
law 4543
subst 4542 70 216 2298 4544
= 4523 2302
refl 4522
law 4547
subst 4546 152 365 2155 4548
subst 4525 4540 4526 4545 4549
subst 4525 4526 4521 4539 4550
subst 4524 4522 4521 4551 4548
+ 2124 13
+ 2254 215
= 4554 1
+ 69 3706
+ 84 3708
= 4557 1
+ 69 365
+ 1 4559
+ 84 1210
+ 5 4561
= 4562 8
spec 2452 151 2453
refl 4560
law 4565
subst 4563 4559 4520 4564 4566
spec 828 365 2313
subst 4558 4560 4521 4567 4568
+ 69 3720
+ 84 3722
= 4571 85
refl 4570
law 4573
subst 4572 3720 3706 3732 4574
spec 2334 13 2335
subst 4555 4570 4556 4575 4576
subst 4555 4556 4521 4569 4577
+ 2124 8
+ 2254 18
= 4580 2332
refl 4579
law 4582
subst 4581 8 13 3744 4583
= 4502 3748
refl 4499
law 4586
subst 4585 310 2124 2282 4587
subst 4519 4579 4553 4584 4588
subst 4519 4553 4521 4578 4589
subst 4519 4521 4522 4552 4590
subst 4513 70 17 4518 4591
subst 4503 152 84 4511 4592
mp 4500 4501 4593
intro 4594
mp 4498 421 4595
intro 4596
gen 4597
mp 73 421 4598
intro 4599
dne 4600
mp 4493 421 4601
intro 4602
gen 4603
mp 88 421 4604
intro 4605
dne 4606
intro 4607
intro 4608
gen 4609
gen 4610
gen 4611
gen 4612
mp 102 4489 4613
intro 4614
= 85 17
imp 4616 56
all 4617
imp 4618 56
= 299 69
imp 4620 56
all 4621
imp 4622 56
= 826 17
spec 4621 8 421
+ 151 18
= 4626 1
= 4626 13
= 1 84
= 1 202
refl 300
law 4631
subst 4630 300 69 421 4632
refl 69
law 4634
subst 4629 69 300 4633 4635
+ 202 5
= 1 4637
= 4637 1
+ 257 5
= 4640 1
+ 5 363
spec 32 84 1102
+ 17 152
= 4644 25
refl 827
law 4646
subst 4645 85 363 2342 4647
spec 2415 1 2416
subst 4641 827 4642 4648 4649
subst 4641 4642 3803 4643 4650
= 4637 13
refl 879
law 4653
subst 4652 300 471 2427 4654
subst 4639 1116 3803 4651 4655
subst 4638 879 3803 4656 4654
= 4626 299
refl 826
law 4659
subst 4658 8 13 3744 4660
subst 4627 3813 3803 3822 4661
subst 4627 3803 879 4657 4662
subst 4628 300 69 4636 4663
subst 4627 70 17 4518 4664
mp 4624 4625 4665
intro 4666
mp 4623 421 4667
intro 4668
gen 4669
mp 73 421 4670
intro 4671
dne 4672
mp 4619 421 4673
intro 4674
gen 4675
mp 73 421 4676
intro 4677
dne 4678
intro 4679
intro 4680
gen 4681
gen 4682
gen 4683
mp 83 4615 4684
intro 4685
+ 5 0
= 4687 1
spec 63 0 421
+ 17 0
= 4690 1
add0 5
law 4692
subst 4691 5 1 421 4693
mp 4688 4689 4694
intro 4695
intro 4696
gen 4697
gen 4698
mp 68 4686 4699
intro 4700
+ 1 0
= 4702 1
spec 57 0 421
add0 1
law 4705
mp 4703 4704 4706
intro 4707
gen 4708
mp 60 4701 4709
intro 4710
* 5 3167
* 3167 5
= 4712 4713
imp 52 4714
all 4715
* 1 0
= 4717 42
ind 52
* 5 0
= 4720 1
* 0 5
= 1 4722
spec 43 1 421
refl 42
law 4725
subst 4723 42 0 4724 4726
mul0 1
law 4728
subst 4721 0 42 4727 4729
mp 4718 4719 4730
* 17 6
= 4732 1
+ 46 5
* 17 5
+ 4735 17
= 4736 1
+ 51 5
* 6 17
= 1 4739
spec 49 1 421
spec 48 5 4741
refl 4713
law 4743
subst 4740 4713 4738 4742 4744
= 4736 2703
refl 4734
law 4747
subst 4746 46 51 421 4748
subst 4737 4738 4713 4745 4749
mulS 5 1
law 4751
subst 4733 4734 4713 4750 4752
intro 4753
gen 4754
mp 4716 4731 4755
gen 4756
mp 54 4711 4757
intro 4758
* 6 3167
+ 4712 3167
= 4760 4761
imp 48 4762
all 4763
* 3167 0
+ 4717 0
= 4765 4766
ind 48
* 6 0
= 4769 1
= 0 1
+ 4720 0
= 1 4772
add0 4717
law 4774
refl 4766
law 4776
subst 4773 4766 4717 4775 4777
= 1 4720
refl 4717
law 4780
subst 4779 4717 0 4729 4781
subst 4771 4717 4766 4778 4782
mul0 3167
law 4784
subst 4770 0 4766 4783 4785
mp 4767 4768 4786
* 4371 6
= 4788 1
+ 45 6
* 4371 5
+ 4791 4371
= 4792 1
+ 47 6
+ 4735 5
+ 4795 4371
= 4796 1
+ 47 5
s 4798
+ 4795 17
s 4800
= 4801 1
+ 4734 1
s 4803
+ 4736 5
s 4805
= 4806 1
+ 4734 3167
+ 4736 6
+ 1 6
= 4809 4810
= 1 4732
refl 4712
law 4813
subst 4812 4712 4734 4752 4814
refl 4808
law 4816
subst 4811 4734 4712 4815 4817
= 1 4809
addS 4734 1
law 4820
subst 4819 4808 4804 4821 4817
subst 4807 4808 4761 4818 4822
= 4801 3167
+ 4795 1
+ 4735 1
+ 4826 5
= 4825 4827
* 69 17
+ 4829 5
+ 4830 1
+ 4829 1
+ 4832 5
= 4831 4833
all 4834
spec 29 46 421
spec 4835 1 4836
spec 4828 5 4837
refl 4799
law 4839
subst 4824 4798 4803 4838 4840
subst 4802 4804 4761 4823 4841
addS 47 5
law 4843
subst 4797 4799 4761 4842 4844
+ 1 4371
= 4792 4846
refl 4790
law 4848
subst 4847 45 47 421 4849
subst 4793 4794 4761 4845 4850
mulS 6 1
law 4852
subst 4789 4790 4761 4851 4853
intro 4854
gen 4855
mp 4764 4787 4856
gen 4857
mp 50 4759 4858
intro 4859
* 0 3167
= 4861 0
imp 43 4862
all 4863
* 0 0
= 4865 0
ind 43
mul0 0
law 4868
mp 4866 4867 4869
* 0 6
= 4871 1
+ 42 0
+ 4722 0
= 4874 1
add0 42
law 4876
subst 4875 42 0 421 4877
mulS 0 1
law 4879
subst 4872 4873 0 4878 4880
intro 4881
gen 4882
mp 4864 4870 4883
mp 44 4860 4884
intro 4885
+ 17 3167
+ 5 3167
= 4887 4888
imp 4889 37
imp 38 4890
all 4891
= 4687 4702
imp 4893 61
ind 38
= 17 1
subst 4691 4702 1 4706 421
= 1 4690
refl 4687
law 4899
subst 4898 4687 5 4693 4900
subst 4896 4687 1 4897 4901
intro 4902
mp 4894 4895 4903
= 4400 9
inj 25 8
law 4906
= 112 1
+ 69 6
= 4909 1
addS 5 1
law 4911
subst 4910 4888 9 4912 421
= 1 4909
addS 17 1
law 4915
refl 4887
law 4917
subst 4914 4887 4400 4916 4918
subst 4908 4887 9 4913 4919
mp 4905 4907 4920
mp 36 421 4921
intro 4922
intro 4923
gen 4924
mp 4892 4904 4925
gen 4926
gen 4927
mp 41 4886 4928
intro 4929
+ 69 18
= 4931 1
+ 1106 5
= 4933 1
+ 215 1
spec 1085 1 1090
= 4933 13
refl 19
law 4938
subst 4937 18 215 2228 4939
subst 4934 4935 31 4936 4940
= 1 4933
= 3922 2129
spec 881 5 882
spec 4943 1 4944
subst 4942 19 20 4945 4939
subst 4932 19 31 4941 4946
gen 4947
gen 4948
gen 4949
mp 35 4930 4950
intro 4951
+ 17 13
+ 92 17
= 1 4954
spec 881 1 882
spec 1087 5 4956
refl 26
law 4958
subst 4955 26 4953 4957 4959
= 4931 70
refl 20
law 4962
subst 4961 8 13 3744 4963
subst 4932 4953 26 4960 4964
subst 4934 20 26 4965 4945
gen 4966
gen 4967
gen 4968
mp 30 4952 4969
intro 4970
+ 18 3167
+ 17 4888
= 4972 4973
imp 21 4974
all 4975
+ 8 0
+ 5 4702
= 4977 4978
ind 21
+ 18 0
= 4981 1
= 18 25
= 1 4687
refl 4702
law 4985
subst 4984 4702 1 4706 4986
refl 8
law 4988
subst 4983 1 4702 4987 4989
add0 8
law 4991
subst 4982 8 4978 4990 4992
mp 4979 4980 4993
+ 1106 6
= 4995 1
s 19
s 4933
= 4998 1
s 20
s 4931
= 5001 1
+ 17 9
s 18
+ 69 5004
= 5005 70
+ 17 6
= 1 5007
refl 4888
law 5009
subst 5008 4888 9 4912 5010
refl 5003
law 5012
subst 5006 9 4888 5011 5013
= 1 5005
addS 17 8
law 5016
subst 5015 5003 5000 5017 5013
subst 5002 5003 4973 5014 5018
= 4998 3167
refl 4997
law 5021
subst 5020 19 20 421 5022
subst 4999 5000 4973 5019 5023
addS 18 1
law 5025
subst 4996 4997 4973 5024 5026
intro 5027
gen 5028
mp 4976 4994 5029
gen 5030
gen 5031
mp 24 4971 5032
intro 5033
+ 3167 5
= 4888 5035
imp 14 5036
all 5037
= 4702 2
ind 14
+ 0 5
= 1 5041
spec 3 1 421
refl 2
law 5044
subst 5042 2 1 5043 5045
subst 4688 1 2 5046 4706
mp 5039 5040 5047
= 5007 1
= 5004 1
s 13
+ 6 17
= 1 5052
spec 11 1 421
spec 10 5 5054
refl 5035
law 5056
subst 5053 5035 5051 5055 5057
= 5004 3167
refl 9
law 5060
subst 5059 8 13 421 5061
subst 5050 5051 5035 5058 5062
subst 5049 9 5035 5063 4912
intro 5064
gen 5065
mp 5038 5048 5066
gen 5067
mp 16 5034 5068
intro 5069
+ 6 3167
s 4888
= 5071 5072
imp 10 5073
all 5074
+ 3167 0
s 4702
= 5076 5077
ind 10
+ 6 0
= 5080 1
= 6 3167
refl 3167
law 5083
subst 5082 1 4702 4987 5084
add0 3167
law 5086
subst 5081 3167 5077 5085 5087
mp 5078 5079 5088
+ 4371 6
= 5090 1
s 7
+ 4371 5
s 5093
= 5094 1
s 9
s 5004
= 5097 3167
refl 5096
law 5099
subst 5098 9 4888 5011 5100
= 5094 3167
refl 5092
law 5103
subst 5102 7 9 421 5104
subst 5095 5096 5072 5101 5105
addS 6 1
law 5107
subst 5091 5092 5072 5106 5108
intro 5109
gen 5110
mp 5075 5089 5111
gen 5112
mp 12 5070 5113
intro 5114
+ 0 3167
= 5116 3167
imp 3 5117
all 5118
+ 0 0
= 5120 0
ind 3
add0 0
law 5123
mp 5121 5122 5124
+ 0 6
= 5126 1
s 2
s 5041
= 5129 3167
refl 5128
law 5131
subst 5130 2 1 421 5132
addS 0 1
law 5134
subst 5127 5128 3167 5133 5135
intro 5136
gen 5137
mp 5119 5125 5138
mp 4 5115 5139"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((((((∀ n10 : Nat, ((((Nat.succ (n0 + n9)) + n10) = (n1 + n8)) → False)) → False) → (((∀ n10 : Nat, ((((n8 + n3) + n10) = (n9 + n2)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ ((n0 + n7) + n11)) + n12) = ((n1 + n6) + n10)) → False)) → False) → (((∀ n12 : Nat, ((((n10 + (n3 + n6)) + n12) = (n11 + (n2 + n7))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))) → False)) → False) → False)) → False) → (((n8 + (n11 + n7)) = (n9 + (n10 + n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ ((n0 + n7) + n11)) + n12) = ((n1 + n6) + n10)) → False)) → False) → (((∀ n12 : Nat, ((((n10 + (n3 + n6)) + n12) = (n11 + (n2 + n7))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))) → False)) → False) → False)) → False) → (((n8 + (n11 + n7)) = (n9 + (n10 + n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ (n0 + n9)) + n10) = (n1 + n8)) → False)) → False) → (((∀ n10 : Nat, ((((n8 + n3) + n10) = (n9 + n2)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11))))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∃ n10 : Nat, (((Nat.succ (n0 + n9)) + n10) = (n1 + n8))) ∧ (∃ n10 : Nat, (((n8 + n3) + n10) = (n9 + n2)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11)))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ ((n0 + n7) + n11)) + n12) = ((n1 + n6) + n10))) ∧ (∃ n12 : Nat, (((n10 + (n3 + n6)) + n12) = (n11 + (n2 + n7))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, ((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))))) ∧ ((n8 + (n11 + n7)) = (n9 + (n10 + n6)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ ((n0 + n7) + n11)) + n12) = ((n1 + n6) + n10))) ∧ (∃ n12 : Nat, (((n10 + (n3 + n6)) + n12) = (n11 + (n2 + n7))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, ((n10 + ((n5 * n12) + (n4 * n13))) = (n11 + ((n4 * n12) + (n5 * n13)))))) ∧ ((n8 + (n11 + n7)) = (n9 + (n10 + n6))))))) → (((∃ n10 : Nat, (((Nat.succ (n0 + n9)) + n10) = (n1 + n8))) ∧ (∃ n10 : Nat, (((n8 + n3) + n10) = (n9 + n2)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n7 + ((n5 * n10) + (n4 * n11)))) = (n9 + (n6 + ((n4 * n10) + (n5 * n11)))))))))))))))))))) :=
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
