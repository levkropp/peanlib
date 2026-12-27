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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
v n6
= 10 11
imp 12 6
all 13
imp 14 6
imp 15 6
imp 9 16
imp 17 6
v n2
* 11 4
+ 19 20
v n5
* 11 2
+ 22 23
= 21 24
imp 25 6
all 26
imp 27 6
imp 28 6
all 29
imp 30 6
z
+ 19 32
= 33 10
imp 34 6
imp 31 35
imp 36 6
imp 37 6
imp 18 38
imp 39 6
imp 40 6
all 41
imp 42 6
+ 11 4
s 44
+ 45 2
+ 32 19
= 46 47
imp 48 6
all 49
imp 50 6
+ 33 2
+ 4 22
= 52 53
imp 54 6
all 55
imp 56 6
imp 57 6
imp 51 58
imp 59 6
v n3
* 32 4
* 22 2
+ 62 63
+ 32 64
+ 61 65
v n4
* 22 4
* 32 2
+ 68 69
+ 67 70
+ 19 71
= 66 72
imp 73 6
all 74
imp 75 6
imp 76 6
all 77
imp 78 6
imp 79 6
imp 60 80
imp 81 6
imp 43 82
imp 82 43
imp 84 6
imp 83 85
imp 86 6
all 87
all 88
all 89
all 90
all 91
all 92"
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
= 2 5
imp 61 56
all 62
imp 63 56
all 64
= 8 6
imp 66 56
all 67
imp 68 56
all 69
= 5 1
= 25 5
imp 72 56
all 73
imp 74 56
imp 71 75
all 76
all 77
v n3
+ 79 1
= 80 17
imp 81 56
all 82
imp 83 56
= 80 5
imp 85 56
all 86
imp 87 56
imp 75 88
imp 84 89
all 90
all 91
all 92
v n4
+ 94 1
= 95 79
imp 96 56
all 97
imp 98 56
+ 94 17
+ 100 1
+ 79 5
= 101 102
imp 103 56
all 104
imp 105 56
imp 75 106
imp 99 107
all 108
all 109
all 110
all 111
+ 102 1
= 113 18
imp 114 56
all 115
imp 116 56
imp 117 84
all 118
all 119
all 120
s 102
+ 122 1
= 123 18
imp 124 56
all 125
imp 126 56
s 79
+ 128 1
= 129 17
imp 130 56
all 131
imp 132 56
imp 127 133
all 134
all 135
all 136
s 94
+ 138 1
= 139 79
imp 140 56
all 141
imp 142 56
s 100
+ 144 1
= 145 102
imp 146 56
all 147
imp 148 56
imp 75 149
imp 143 150
all 151
all 152
all 153
all 154
= 80 18
v n6
+ 157 79
s 158
+ 159 1
v n5
+ 161 94
= 160 162
imp 163 56
all 164
imp 165 56
+ 157 5
s 167
+ 168 1
+ 161 17
= 169 170
imp 171 56
all 172
imp 173 56
imp 166 174
imp 156 175
all 176
all 177
all 178
all 179
all 180
all 181
+ 5 17
+ 1 79
= 183 184
imp 156 185
all 186
all 187
all 188
all 189
+ 94 161
+ 191 1
+ 79 157
= 192 193
imp 194 56
all 195
imp 196 56
+ 17 161
+ 198 1
+ 5 157
= 199 200
imp 201 56
all 202
imp 203 56
imp 197 204
imp 156 205
all 206
all 207
all 208
all 209
all 210
all 211
+ 94 79
= 170 213
+ 161 1
+ 94 5
= 215 216
imp 156 217
imp 214 218
all 219
all 220
all 221
all 222
all 223
all 224
+ 0 17
= 169 226
imp 227 56
all 228
imp 229 56
+ 17 0
+ 231 1
+ 5 161
= 232 233
imp 234 56
all 235
imp 236 56
imp 237 56
imp 230 238
imp 239 56
* 0 5
* 161 1
+ 241 242
+ 0 243
+ 79 244
* 161 5
+ 246 42
+ 94 247
+ 17 248
= 245 249
imp 250 56
all 251
imp 252 56
imp 253 56
all 254
imp 255 56
imp 256 56
imp 240 257
imp 258 56
v n7
s 260
+ 261 1
= 262 5
imp 263 56
all 264
imp 265 56
= 8 157
imp 267 56
all 268
imp 269 56
imp 270 56
imp 266 271
imp 272 56
* 157 5
+ 17 274
* 157 1
+ 161 276
= 275 277
imp 278 56
all 279
imp 280 56
imp 281 56
all 282
imp 283 56
= 231 8
imp 285 56
imp 284 286
imp 287 56
imp 288 56
imp 273 289
imp 290 56
imp 291 56
all 292
imp 293 56
imp 259 294
imp 294 259
hyp
+ 260 17
s 298
+ 299 1
+ 0 79
= 300 301
imp 302 56
all 303
imp 304 56
+ 79 0
+ 306 1
+ 17 157
= 307 308
imp 309 56
all 310
imp 311 56
imp 312 56
imp 305 313
imp 314 56
+ 241 276
+ 0 316
+ 94 317
+ 274 42
+ 161 319
+ 79 320
= 318 321
imp 322 56
all 323
imp 324 56
imp 325 56
all 326
imp 327 56
imp 328 56
imp 315 329
imp 330 56
+ 260 0
s 332
+ 333 1
+ 0 5
= 334 335
imp 336 56
all 337
imp 338 56
= 13 226
= 8 301
v n8
+ 342 0
s 343
+ 344 1
= 345 226
imp 346 56
all 347
imp 348 56
+ 342 5
s 350
+ 351 1
+ 0 94
= 352 353
imp 354 56
all 355
imp 356 56
imp 349 357
imp 341 358
= 25 335
v n9
+ 361 0
s 362
+ 363 1
= 364 301
imp 365 56
all 366
imp 367 56
+ 361 5
s 369
+ 370 1
= 371 226
imp 372 56
all 373
imp 374 56
imp 368 375
imp 360 376
all 377
v n10
+ 379 79
s 380
+ 381 1
= 382 353
imp 383 56
all 384
imp 385 56
+ 379 5
s 387
+ 388 1
= 389 226
imp 390 56
all 391
imp 392 56
imp 386 393
imp 156 394
all 395
all 396
v n11
+ 398 79
s 399
+ 400 1
= 401 353
imp 402 56
all 403
imp 404 56
+ 398 5
s 406
+ 407 1
= 408 226
imp 409 56
all 410
imp 411 56
imp 405 412
imp 156 413
all 414
all 415
all 416
v n12
+ 418 79
s 419
+ 420 1
= 421 162
imp 422 56
all 423
imp 424 56
+ 418 5
s 426
+ 427 1
= 428 170
imp 429 56
all 430
imp 431 56
imp 425 432
imp 156 433
all 434
all 435
all 436
all 437
spec 181 157 297
spec 438 0 439
spec 417 1 440
spec 397 0 441
spec 378 17 442
spec 359 5 443
= 95 102
+ 5 79
+ 1 94
= 446 447
imp 445 448
all 449
= 215 18
+ 1 161
= 183 452
imp 451 453
all 454
all 455
spec 189 17 297
spec 456 5 457
spec 450 1 458
spec 186 0 459
mp 285 460 297
mp 340 444 461
= 262 335
imp 463 56
all 464
imp 465 56
= 334 261
imp 467 56
all 468
imp 469 56
s 342
= 345 471
imp 472 56
all 473
imp 474 56
+ 471 1
= 476 5
imp 477 56
all 478
imp 479 56
= 345 5
imp 481 56
all 482
imp 483 56
imp 480 484
imp 475 485
= 364 17
imp 487 56
all 488
imp 489 56
= 364 5
imp 491 56
all 492
imp 493 56
imp 75 494
imp 490 495
all 496
s 157
+ 157 0
s 499
spec 92 500 297
spec 497 498 501
spec 486 2 502
= 500 498
= 333 1
imp 505 484
spec 77 500 297
spec 506 498 507
s 0
+ 509 157
= 1 261
= 261 1
+ 157 509
+ 260 1
+ 1 260
= 514 515
spec 15 157 297
spec 516 509 517
+ 260 509
= 1 519
= 519 1
s 1
= 333 522
add0 157
law 524
refl 500
law 526
subst 523 499 157 525 527
addS 157 0
law 529
subst 521 500 498 528 530
refl 513
law 532
subst 520 513 498 531 533
subst 512 513 510 518 534
refl 498
law 536
subst 511 498 510 535 537
subst 505 498 513 534 528
subst 505 513 510 518 539
subst 505 510 498 538 540
mp 504 508 541
mp 470 503 542
= 8 335
imp 544 56
all 545
imp 546 56
= 476 17
imp 548 56
all 549
imp 550 56
imp 75 480
imp 551 552
s 361
+ 554 1
= 555 17
imp 556 56
all 557
imp 558 56
= 555 5
imp 560 56
all 561
imp 562 56
imp 75 563
imp 559 564
all 565
spec 92 498 297
spec 566 1 567
spec 553 2 568
mp 266 569 297
= 1 2
spec 77 1 297
spec 76 2 572
= 1 335
spec 3 1 297
refl 2
law 576
subst 574 2 1 575 577
mp 571 573 578
mp 547 570 579
mp 466 543 580
mp 339 462 581
mp 305 297 582
+ 5 0
+ 584 1
+ 0 157
= 585 586
imp 587 56
all 588
imp 589 56
+ 0 260
= 232 591
imp 592 56
all 593
imp 594 56
+ 94 0
+ 596 1
+ 5 260
= 597 598
imp 599 56
all 600
imp 601 56
imp 595 602
imp 341 603
+ 0 342
= 307 605
imp 606 56
all 607
imp 608 56
+ 5 342
= 232 610
imp 611 56
all 612
imp 613 56
imp 609 614
imp 360 615
all 616
+ 79 361
= 597 618
imp 619 56
all 620
imp 621 56
+ 5 361
= 232 623
imp 624 56
all 625
imp 626 56
imp 622 627
imp 156 628
all 629
all 630
+ 79 379
= 597 632
imp 633 56
all 634
imp 635 56
+ 5 379
= 232 637
imp 638 56
all 639
imp 640 56
imp 636 641
imp 156 642
all 643
all 644
all 645
+ 79 398
= 192 647
imp 648 56
all 649
imp 650 56
+ 5 398
= 199 652
imp 653 56
all 654
imp 655 56
imp 651 656
imp 156 657
all 658
all 659
all 660
all 661
spec 211 161 297
spec 662 0 663
spec 646 1 664
spec 631 0 665
spec 617 17 666
spec 604 5 667
mp 340 668 461
= 8 586
imp 670 56
all 671
imp 672 56
= 585 5
imp 674 56
all 675
imp 676 56
= 232 17
imp 678 56
all 679
imp 680 56
= 232 5
imp 682 56
all 683
imp 684 56
imp 75 685
imp 681 686
+ 0 161
= 307 17
imp 689 56
all 690
imp 691 56
= 307 5
imp 693 56
all 694
imp 695 56
imp 75 696
imp 692 697
all 698
+ 1 0
spec 92 700 297
spec 699 1 701
spec 687 688 702
= 700 1
= 584 1
imp 705 685
spec 77 700 297
spec 706 1 707
add0 1
law 709
mp 704 708 710
mp 677 703 711
+ 157 1
= 713 586
imp 714 56
all 715
imp 716 56
= 25 260
imp 718 56
all 719
imp 720 56
= 514 5
imp 722 56
all 723
imp 724 56
imp 725 75
imp 721 726
spec 92 1 297
spec 91 161 728
spec 727 688 729
mp 270 730 297
= 161 688
= 157 1
imp 733 725
spec 77 161 297
spec 734 688 735
= 1 586
spec 3 161 297
refl 688
law 739
subst 737 688 161 738 740
mp 732 736 741
mp 717 731 742
mp 673 712 743
mp 590 669 744
mp 312 583 745
intro 746
mp 315 297 747
+ 17 317
+ 0 320
= 749 750
imp 751 56
all 752
imp 753 56
imp 754 56
all 755
* 260 1
+ 241 757
+ 0 758
+ 79 759
* 260 5
+ 761 42
+ 157 762
+ 0 763
= 760 764
imp 765 56
all 766
imp 767 56
imp 768 56
all 769
imp 770 56
* 342 1
+ 241 772
+ 0 773
+ 94 774
* 342 5
+ 776 42
+ 260 777
+ 0 778
= 775 779
imp 780 56
all 781
imp 782 56
imp 783 56
all 784
imp 785 56
spec 784 1 297
+ 42 274
+ 0 788
+ 17 789
+ 276 241
+ 161 791
+ 0 792
= 790 793
spec 766 5 297
* 260 17
+ 241 796
+ 0 797
+ 79 798
= 799 1
+ 79 796
= 801 1
+ 157 761
= 803 1
* 1 157
+ 805 161
* 0 17
+ 761 807
+ 157 808
+ 0 809
= 1 810
= 810 1
+ 0 806
spec 3 806 297
= 810 2
= 809 1
+ 161 805
+ 1 157
= 713 818
spec 15 161 297
spec 819 805 820
= 809 713
= 808 1
+ 805 0
add0 805
law 825
+ 805 241
* 5 260
+ 828 807
+ 828 1
= 829 830
spec 43 5 297
refl 827
law 833
subst 831 241 0 832 834
+ 1 807
= 808 836
* 1 260
= 757 838
spec 53 157 297
spec 839 1 840
refl 791
law 842
subst 837 276 805 841 843
subst 823 827 824 835 844
subst 823 824 805 826 845
refl 792
law 847
subst 822 791 805 846 848
subst 816 817 806 821 849
refl 793
law 851
subst 815 792 806 850 852
subst 812 813 806 814 853
subst 811 793 806 854 852
= 803 713
refl 277
law 857
subst 856 276 805 841 858
subst 804 817 806 821 859
subst 804 806 793 855 860
subst 802 277 793 861 297
* 5 157
+ 863 17
= 1 801
+ 17 863
= 80 184
spec 15 17 297
spec 867 863 868
= 801 80
spec 839 5 840
refl 275
law 872
subst 870 274 863 871 873
subst 802 866 864 869 874
subst 865 275 864 875 873
= 799 80
= 798 1
+ 0 863
spec 3 863 297
= 798 2
= 797 1
+ 0 274
+ 0 796
= 884 2
refl 883
law 886
subst 885 274 863 871 887
+ 1 796
= 797 889
spec 43 1 297
refl 788
law 892
subst 890 42 0 891 893
subst 882 883 879 888 894
subst 882 879 863 880 895
refl 789
law 897
subst 881 788 863 896 898
subst 878 879 863 880 899
refl 790
law 901
subst 877 789 863 900 902
subst 800 866 864 869 903
subst 800 864 275 876 904
subst 800 275 793 862 905
mp 794 795 906
intro 907
mp 768 787 908
intro 909
mp 786 297 910
intro 911
gen 912
mp 280 297 913
intro 914
dne 915
mp 771 297 916
intro 917
gen 918
mp 283 297 919
intro 920
dne 921
+ 161 759
+ 94 763
= 923 924
imp 925 56
all 926
imp 927 56
imp 928 56
all 929
imp 930 56
+ 157 774
+ 161 778
= 932 933
imp 934 56
all 935
imp 936 56
imp 937 56
all 938
imp 939 56
+ 807 757
+ 0 941
+ 161 942
+ 796 42
+ 157 944
+ 94 945
= 943 946
imp 947 56
all 948
imp 949 56
spec 938 5 297
spec 948 1 297
+ 79 17
= 596 953
+ 161 0
= 955 213
+ 796 241
+ 157 957
+ 0 958
= 80 959
+ 94 958
= 215 961
imp 960 962
imp 956 963
= 499 162
= 95 335
+ 161 5
= 713 967
imp 966 968
imp 965 969
all 970
+ 157 161
= 298 972
= 514 167
imp 451 974
imp 973 975
all 976
all 977
+ 342 17
+ 260 79
= 979 980
+ 342 1
+ 260 5
= 982 983
imp 156 984
imp 981 985
all 986
all 987
all 988
+ 361 17
= 990 213
+ 361 1
= 992 216
imp 156 993
imp 991 994
all 995
all 996
all 997
all 998
spec 224 94 297
spec 999 79 1000
spec 989 17 1001
spec 978 0 1002
spec 971 320 1003
spec 964 317 1004
mp 954 1005 297
mp 751 1006 297
mp 322 952 1007
intro 1008
mp 950 951 1009
intro 1010
mp 940 297 1011
intro 1012
gen 1013
mp 753 297 1014
intro 1015
dne 1016
mp 931 297 1017
intro 1018
gen 1019
mp 756 922 1020
intro 1021
dne 1022
mp 328 748 1023
intro 1024
intro 1025
mp 270 297 297
intro 1027
intro 1028
mp 272 297 1029
intro 1030
dne 1031
mp 270 1026 1032
intro 1033
mp 266 297 297
intro 1035
intro 1036
mp 272 297 1037
intro 1038
dne 1039
mp 266 1034 1040
intro 1041
mp 273 1042 297
intro 1043
mp 285 297 297
intro 1045
intro 1046
mp 287 297 1047
intro 1048
dne 1049
mp 285 1044 1050
intro 1051
mp 284 297 297
intro 1053
intro 1054
mp 287 297 1055
intro 1056
dne 1057
mp 284 1052 1058
intro 1059
mp 288 297 297
intro 1061
intro 1062
mp 290 297 1063
intro 1064
dne 1065
mp 288 1060 1066
intro 1067
mp 273 297 297
intro 1069
intro 1070
mp 290 297 1071
intro 1072
dne 1073
mp 273 1068 1074
intro 1075
mp 291 1076 297
mp 331 297 1077
intro 1078
gen 1079
mp 293 297 1080
intro 1081
dne 1082
intro 1083
mp 296 297 1084
= 8 17
imp 1086 56
all 1087
+ 167 1
= 1089 17
imp 1090 56
all 1091
imp 1092 56
= 8 167
imp 1094 56
all 1095
imp 1096 56
= 25 298
imp 1098 56
all 1099
imp 1100 56
+ 298 1
= 1102 5
imp 1103 56
all 1104
imp 1105 56
imp 1106 75
imp 1101 1107
spec 91 215 728
spec 1108 5 1109
+ 335 1
= 1111 167
imp 1112 56
all 1113
imp 1114 56
= 25 226
imp 1116 56
all 1117
imp 1118 56
+ 226 1
= 1120 5
imp 1121 56
all 1122
imp 1123 56
imp 1124 75
imp 1119 1125
spec 91 2 728
spec 1126 215 1127
mp 547 1128 579
= 1089 167
imp 1130 56
all 1131
imp 1132 56
= 1120 298
imp 1134 56
all 1135
imp 1136 56
imp 1106 1124
imp 1137 1138
+ 301 1
= 1140 17
imp 1141 56
all 1142
imp 1143 56
= 1140 5
imp 1145 56
all 1146
imp 1147 56
imp 75 1148
imp 1144 1149
all 1150
spec 92 2 297
spec 1151 215 1152
spec 1139 215 1153
= 2 157
imp 1155 56
all 1156
imp 1157 56
= 2 260
imp 1159 56
all 1160
imp 1161 56
= 1120 983
imp 1163 56
all 1164
imp 1165 56
imp 75 1166
imp 1162 1167
= 2 342
imp 1169 56
all 1170
imp 1171 56
= 1120 350
imp 1173 56
all 1174
imp 1175 56
imp 75 1176
imp 1172 1177
all 1178
= 2 79
imp 1180 56
all 1181
imp 1182 56
= 1120 102
imp 1184 56
all 1185
imp 1186 56
imp 75 1187
imp 1183 1188
all 1189
all 1190
spec 111 0 297
spec 1191 161 1192
spec 1179 1 1193
spec 1168 1 1194
spec 64 161 297
mp 1158 1195 1196
spec 59 1 297
mp 59 1197 1198
mp 1115 1154 1199
= 215 215
= 167 1
imp 1202 1106
spec 77 215 297
spec 1203 215 1204
refl 215
law 1206
mp 1201 1205 1207
mp 1133 1200 1208
mp 1115 1129 1209
mp 1097 1110 1210
= 1102 298
imp 1212 56
all 1213
imp 1214 56
imp 1106 1106
imp 1215 1216
+ 342 79
+ 1218 1
= 1219 17
imp 1220 56
all 1221
imp 1222 56
= 1219 5
imp 1224 56
all 1225
imp 1226 56
imp 75 1227
imp 1223 1228
all 1229
spec 92 215 297
spec 1230 215 1231
spec 1217 5 1232
mp 1133 1233 1208
= 1120 17
imp 1235 56
all 1236
imp 1237 56
= 1089 226
imp 1239 56
all 1240
imp 1241 56
= 1102 301
imp 1243 56
all 1244
imp 1245 56
imp 1148 1106
imp 1246 1247
spec 1230 335 1231
spec 1248 5 1249
= 1089 168
imp 1251 56
all 1252
imp 1253 56
= 1102 299
imp 1255 56
all 1256
imp 1257 56
= 300 5
imp 1259 56
all 1260
imp 1261 56
imp 1262 1106
imp 1258 1263
s 215
spec 1230 1265 1231
spec 1264 335 1266
spec 69 215 297
mp 1254 1267 1268
mp 230 1269 297
mp 1242 1250 1270
= 335 5
= 226 1
imp 1273 1148
spec 77 335 297
spec 1274 5 1275
spec 3 5 297
mp 1272 1276 1277
mp 1238 1271 1278
mp 1093 1234 1279
mp 1093 1211 1280
= 8 260
imp 1282 56
all 1283
imp 1284 56
imp 1285 56
imp 480 1286
imp 1287 56
+ 17 761
+ 157 757
= 1289 1290
imp 1291 56
all 1292
imp 1293 56
imp 1294 56
all 1295
imp 1296 56
= 306 25
imp 1298 56
imp 1297 1299
imp 1300 56
imp 1301 56
imp 1288 1302
imp 1303 56
imp 1304 56
all 1305
imp 1306 56
spec 1305 1 297
= 334 5
imp 1309 56
all 1310
imp 1311 56
= 262 333
imp 1313 56
all 1314
imp 1315 56
= 476 344
imp 1317 56
all 1318
imp 1319 56
imp 484 480
imp 1320 1321
spec 566 500 567
spec 1322 1 1323
= 498 500
imp 512 480
spec 77 498 297
spec 1326 500 1327
= 1 333
subst 1329 500 510 540 527
subst 512 510 500 1330 535
mp 1325 1328 1331
mp 1316 1324 1332
= 1111 5
imp 1334 56
all 1335
imp 1336 56
imp 1124 484
imp 349 1338
spec 497 2 501
spec 1339 1 1340
s 1218
+ 1342 1
= 1343 353
imp 1344 56
all 1345
imp 1346 56
= 352 226
imp 1348 56
all 1349
imp 1350 56
imp 1347 1351
imp 156 1352
+ 361 94
s 1354
+ 1355 1
= 1356 688
imp 1357 56
all 1358
imp 1359 56
imp 1360 375
imp 445 1361
all 1362
= 382 586
imp 1364 56
all 1365
imp 1366 56
imp 1367 393
imp 451 1368
all 1369
all 1370
spec 417 17 440
spec 1371 5 1372
spec 1363 1 1373
spec 1353 0 1374
mp 285 1375 297
mp 305 1376 297
mp 339 1341 1377
= 335 1
imp 1379 1124
spec 77 2 297
spec 1380 1 1381
mp 3 1382 575
mp 1337 1378 1383
mp 1312 1333 1384
mp 266 297 1385
= 585 157
imp 1387 56
all 1388
imp 1389 56
= 8 584
imp 1391 56
all 1392
imp 1393 56
= 25 231
imp 1395 56
all 1396
imp 1397 56
imp 685 75
imp 1398 1399
spec 91 700 728
spec 1400 161 1401
= 1 700
spec 76 700 572
= 1 584
refl 700
law 1406
subst 1405 700 1 710 1407
mp 1403 1404 1408
mp 1394 1402 1409
+ 586 1
= 1411 157
imp 1412 56
all 1413
imp 1414 56
+ 591 1
= 1416 5
imp 1417 56
all 1418
imp 1419 56
imp 1420 685
imp 595 1421
spec 699 688 701
spec 1422 161 1423
+ 79 260
= 597 1425
imp 1426 56
all 1427
imp 1428 56
= 232 598
imp 1430 56
all 1431
imp 1432 56
imp 1429 1433
imp 156 1434
+ 955 1
+ 94 342
= 1436 1437
imp 1438 56
all 1439
imp 1440 56
imp 1441 614
imp 445 1442
all 1443
+ 499 1
= 1445 618
imp 1446 56
all 1447
imp 1448 56
imp 1449 627
imp 451 1450
all 1451
all 1452
spec 646 17 664
spec 1453 5 1454
spec 1444 1 1455
spec 1435 0 1456
mp 285 1457 297
mp 312 1458 297
mp 590 1424 1459
= 688 161
= 586 1
imp 1462 1420
spec 77 688 297
spec 1463 161 1464
mp 1461 1465 738
mp 1415 1460 1466
mp 1390 1410 1467
mp 270 1386 1468
intro 1469
mp 273 297 1470
+ 79 761
= 1472 1290
imp 1473 56
all 1474
imp 1475 56
imp 1476 56
all 1477
imp 1478 56
+ 94 776
+ 260 772
= 1480 1481
imp 1482 56
all 1483
imp 1484 56
imp 1485 56
all 1486
imp 1487 56
spec 1486 1 297
+ 17 276
+ 161 274
= 1490 1491
spec 1474 5 297
= 1472 1
+ 791 0
+ 17 1495
+ 808 0
+ 79 1497
= 1498 1
+ 807 761
+ 0 1500
+ 79 1501
= 1502 1
= 959 1
+ 863 161
+ 157 796
= 1 1506
= 1506 1
+ 161 863
spec 819 863 820
= 1506 713
refl 1491
law 1512
subst 1511 274 863 871 1513
subst 1508 1509 1505 1510 1514
subst 1507 1491 1505 1515 1513
+ 0 1505
spec 3 1505 297
= 959 2
= 958 1
= 958 713
= 957 1
+ 863 0
add0 863
law 1524
+ 863 42
* 17 260
+ 1527 241
+ 1527 1
= 1528 1529
refl 1526
law 1531
subst 1530 42 0 891 1532
+ 1 241
= 957 1534
refl 319
law 1536
subst 1535 274 863 871 1537
subst 1522 1526 1523 1533 1538
subst 1522 1523 863 1525 1539
refl 320
law 1541
subst 1521 319 863 1540 1542
subst 1520 1509 1505 1510 1543
refl 750
law 1545
subst 1519 320 1505 1544 1546
subst 1504 1517 1505 1518 1547
subst 1504 1505 1491 1516 1548
subst 1503 750 1491 1549 297
+ 805 17
= 1 1502
+ 17 805
spec 867 805 868
= 1502 80
= 1501 1
+ 0 805
spec 3 805 297
= 1501 2
= 1500 1
+ 0 276
+ 0 761
= 1562 2
refl 1561
law 1564
subst 1563 276 805 841 1565
+ 1 761
= 1500 1567
refl 316
law 1569
subst 1568 241 0 832 1570
subst 1560 1561 1557 1566 1571
subst 1560 1557 805 1558 1572
refl 317
law 1574
subst 1559 316 805 1573 1575
subst 1556 1557 805 1558 1576
refl 749
law 1578
subst 1555 317 805 1577 1579
subst 1503 1553 1551 1554 1580
subst 1552 749 1551 1581 1579
= 1498 80
= 1497 1
= 1497 700
refl 1495
law 1586
subst 1585 791 805 846 1587
subst 1584 824 805 826 1588
refl 1496
law 1590
subst 1583 1495 805 1589 1591
subst 1499 1553 1551 1554 1592
subst 1499 1551 749 1582 1593
subst 1499 749 1491 1550 1594
= 1 1498
subst 1596 1496 1551 1593 1591
= 1472 80
refl 1490
law 1599
subst 1598 276 805 841 1600
subst 1494 1553 1551 1554 1601
subst 1494 1551 1496 1597 1602
subst 1494 1496 1491 1595 1603
mp 1492 1493 1604
intro 1605
mp 1476 1489 1606
intro 1607
intro 1608
+ 17 79
= 1610 353
+ 79 94
= 1612 688
imp 962 960
imp 1613 1614
= 191 586
imp 968 966
imp 1616 1617
all 1618
= 170 591
= 514 18
= 215 335
imp 1621 1622
imp 1620 1623
all 1624
all 1625
+ 157 17
= 1627 301
= 713 335
imp 156 1629
imp 1628 1630
all 1631
all 1632
all 1633
= 298 213
= 514 216
imp 156 1636
imp 1635 1637
all 1638
all 1639
all 1640
all 1641
spec 224 17 297
spec 1642 0 1643
spec 1634 94 1644
spec 1626 79 1645
spec 1619 320 1646
spec 1615 317 1647
= 215 213
= 1612 452
imp 1649 1650
= 233 818
imp 968 1652
all 1653
= 183 515
imp 1621 1655
all 1656
all 1657
spec 189 94 297
spec 1658 79 1659
spec 1654 17 1660
spec 1651 0 1661
mp 954 1662 297
mp 1611 1648 1663
mp 322 1664 297
mp 751 1609 1665
mp 1488 297 1666
intro 1667
gen 1668
mp 324 297 1669
intro 1670
dne 1671
mp 1479 297 1672
intro 1673
gen 1674
mp 327 297 1675
intro 1676
dne 1677
mp 284 297 1678
mp 285 1679 297
intro 1680
mp 288 1471 1681
intro 1682
mp 291 1308 1683
intro 1684
intro 1685
= 306 1
= 79 1
refl 8
law 1689
= 1 18
subst 1691 8 17 297 1690
subst 1688 8 8 1690 1692
add0 17
law 1694
subst 1687 17 8 1693 1695
mp 285 1686 1696
mp 1307 297 1697
intro 1698
gen 1699
mp 1088 1281 1700
intro 1701
dne 1702
intro 1703
mp 237 297 297
intro 1705
intro 1706
mp 239 297 1707
intro 1708
dne 1709
mp 237 1704 1710
intro 1711
mp 230 297 297
intro 1713
intro 1714
mp 239 297 1715
intro 1716
dne 1717
mp 230 1712 1718
intro 1719
mp 240 1720 297
intro 1721
mp 256 297 297
intro 1723
intro 1724
mp 258 297 1725
intro 1726
dne 1727
mp 256 1722 1728
intro 1729
mp 240 297 297
intro 1731
intro 1732
mp 258 297 1733
intro 1734
dne 1735
mp 240 1730 1736
intro 1737
mp 259 1738 297
intro 1739
mp 295 1085 1740
intro 1741
gen 1742
gen 1743
gen 1744
gen 1745
gen 1746
gen 1747
intro 1748
+ 215 953
+ 216 953
= 1750 1751
+ 170 1
= 1089 1753
= 167 170
imp 1754 1755
= 1102 8
= 298 5
imp 1757 1758
all 1759
spec 40 215 297
spec 1760 216 1761
spec 1756 953 1762
mp 1752 1763 297
intro 1764
+ 167 213
= 1766 1
+ 170 80
+ 158 216
= 1769 1
+ 213 18
+ 162 953
= 1772 1
+ 17 1612
+ 5 1774
+ 170 213
= 1 1776
= 1776 1
+ 5 94
+ 1779 1610
+ 198 1612
= 1781 1
+ 94 1610
+ 5 1783
+ 161 1612
+ 17 1785
= 1786 25
= 1785 1
+ 17 213
+ 79 162
= 1790 80
= 215 452
spec 15 94 297
spec 1792 79 1793
refl 1789
law 1795
subst 1791 213 1612 1794 1796
+ 161 80
+ 79 215
= 1798 1799
+ 157 8
+ 5 713
= 1801 1802
all 1803
spec 34 94 297
spec 1804 17 1805
spec 1800 79 1806
subst 1788 1789 1774 1797 1807
refl 1784
law 1809
subst 1787 1783 1774 1808 1810
+ 17 215
= 199 1812
+ 79 8
= 113 1814
all 1815
spec 23 5 297
spec 1816 94 1817
spec 1813 1610 1818
subst 1782 1784 1775 1811 1819
+ 1779 953
+ 198 213
= 1822 199
= 95 447
spec 15 79 297
spec 1824 17 1825
refl 1821
law 1827
subst 1823 953 1610 1826 1828
+ 1 213
= 1776 1830
spec 1792 5 1793
refl 1751
law 1833
subst 1831 216 1779 1832 1834
subst 1778 1821 1780 1829 1835
subst 1778 1780 1775 1820 1836
subst 1777 1751 1775 1837 1834
+ 1612 183
+ 191 1610
= 1840 1
+ 17 94
+ 5 1842
+ 79 1843
+ 79 161
+ 17 1845
+ 94 1846
= 1847 1
+ 79 1842
+ 5 1849
+ 94 1845
+ 17 1851
= 1852 25
+ 94 80
+ 79 95
= 1854 1855
+ 161 8
+ 5 215
= 1857 1858
all 1859
spec 34 79 297
spec 1860 17 1861
spec 1856 94 1862
refl 1850
law 1864
subst 1853 1849 1774 1863 1865
+ 94 25
+ 17 95
= 1867 1868
spec 1860 5 1861
spec 1869 1842 1870
subst 1848 1850 1775 1866 1871
+ 94 183
+ 79 1873
+ 161 1610
+ 94 1875
= 1876 95
= 1875 1
+ 5 100
+ 161 79
+ 17 1880
= 1881 25
spec 1792 17 1793
refl 1879
law 1884
subst 1882 100 1842 1883 1885
+ 161 25
= 1887 1812
spec 1804 5 1805
spec 1888 17 1889
subst 1878 1879 1843 1886 1890
refl 1874
law 1892
subst 1877 1873 1843 1891 1893
+ 94 215
= 192 1895
+ 967 1
= 1897 1857
all 1898
spec 23 79 297
spec 1899 94 1900
spec 1896 183 1901
subst 1841 1874 1844 1894 1902
subst 1841 1844 1775 1872 1903
+ 1612 18
+ 191 953
= 1906 192
spec 867 5 868
refl 1905
law 1909
subst 1907 18 183 1908 1910
+ 1 953
= 1772 1912
refl 1771
law 1914
subst 1913 213 1612 1794 1915
subst 1773 1905 1839 1911 1916
subst 1773 1839 1775 1904 1917
subst 1773 1775 1751 1838 1918
+ 1 216
= 1920 1772
= 1 158
refl 170
law 1923
subst 1922 170 213 297 1924
+ 162 1
= 1926 1772
= 1 216
refl 80
law 1929
subst 1928 80 18 297 1930
subst 1927 18 80 1931 1915
subst 1921 213 170 1925 1932
subst 1770 1771 1751 1919 1933
+ 1 1846
= 1 1769
+ 198 184
+ 193 1779
= 1938 1
+ 1 1845
+ 17 1940
+ 5 80
= 1814 1942
+ 94 8
+ 5 95
= 1944 1945
all 1946
spec 34 17 297
spec 1947 1 1948
spec 1943 1845 1949
+ 161 184
+ 17 1951
+ 157 1779
+ 79 1953
= 1954 80
= 1953 1
+ 1 1880
+ 157 94
+ 5 1958
= 1959 8
spec 819 79 820
refl 1957
law 1962
subst 1960 1880 1845 1961 1963
+ 260 8
+ 5 514
= 1965 1966
all 1967
spec 34 161 297
spec 1968 1 1969
spec 1803 79 1970
subst 1956 1957 1940 1964 1971
refl 1952
law 1973
subst 1955 1951 1940 1972 1974
+ 193 1
+ 79 713
= 1976 1977
+ 216 1
= 1979 1944
all 1980
spec 23 17 297
spec 1981 161 1982
spec 1978 184 1983
subst 1939 1952 1941 1975 1984
subst 1939 1941 1935 1950 1985
+ 198 80
+ 193 216
= 1988 1976
spec 1824 1 1825
refl 1987
law 1991
subst 1989 80 184 1990 1992
= 1769 1920
spec 819 17 820
refl 1768
law 1996
subst 1994 170 198 1995 1997
subst 1770 1987 1937 1993 1998
subst 1770 1937 1935 1986 1999
subst 1936 1768 1935 2000 1997
+ 452 1610
+ 200 1612
= 2003 1
+ 1 1875
+ 157 1612
+ 5 2006
= 2007 8
= 2006 1
+ 79 1958
= 2010 80
refl 1881
law 2012
subst 2011 1880 1845 1961 2013
+ 157 80
= 2015 1977
spec 1968 17 1969
spec 2016 79 2017
subst 2009 1881 1846 2014 2018
refl 2005
law 2020
subst 2008 1875 1846 2019 2021
+ 200 1
= 2023 1802
spec 23 1 297
spec 22 161 2025
spec 2024 1610 2026
subst 2004 2005 1935 2022 2027
+ 452 953
+ 200 213
= 2030 2023
refl 2029
law 2032
subst 2031 953 1610 1826 2033
= 1766 1830
spec 819 1 820
refl 1750
law 2037
subst 2035 215 452 2036 2038
subst 1767 2029 2002 2034 2039
subst 1767 2002 1935 2028 2040
subst 1767 1935 1768 2001 2041
subst 1767 1768 1751 1934 2042
mp 1752 1765 2043
intro 2044
intro 2045
gen 2046
gen 2047
gen 2048
gen 2049
gen 2050
gen 2051
mp 225 1749 2052
intro 2053
+ 198 79
+ 2055 1
+ 200 79
= 2056 2057
imp 2058 56
all 2059
imp 2060 56
+ 193 5
+ 2062 1
+ 17 260
+ 2064 5
= 2063 2065
imp 2066 56
all 2067
imp 2068 56
= 1976 2064
imp 2070 56
all 2071
imp 2072 56
imp 2069 2073
+ 94 260
+ 2075 5
+ 2076 1
= 2077 18
imp 2078 56
all 2079
imp 2080 56
+ 2075 1
= 2082 17
imp 2083 56
all 2084
imp 2085 56
imp 2081 2086
all 2087
spec 120 1779 297
spec 2088 452 2089
spec 2074 17 2090
+ 191 5
+ 2092 1
= 2093 2057
imp 2094 56
all 2095
imp 2096 56
= 2056 2092
imp 2098 56
all 2099
imp 2100 56
+ 193 94
+ 2102 1
+ 161 157
+ 2104 17
= 2103 2105
imp 2106 56
all 2107
imp 2108 56
+ 2105 1
= 2110 5
imp 2111 56
all 2112
imp 2113 56
= 2103 5
imp 2115 56
all 2116
imp 2117 56
imp 2114 2118
imp 2109 2119
+ 452 17
+ 2075 161
+ 2122 1
= 2123 17
imp 2124 56
all 2125
imp 2126 56
= 2123 5
imp 2128 56
all 2129
imp 2130 56
imp 75 2131
imp 2127 2132
all 2133
+ 1612 1
+ 1779 17
spec 92 2136 297
spec 2134 2135 2137
spec 2120 2121 2138
= 2136 2135
= 2055 1
imp 2141 2118
spec 77 2136 297
spec 2142 2135 2143
+ 94 18
+ 161 953
= 2146 1
+ 161 216
= 2148 1
+ 1 1612
= 1 2092
= 2092 1
+ 79 447
spec 1860 1 1861
spec 1946 94 2154
+ 94 967
= 2156 95
spec 1792 1 1793
refl 1855
law 2159
subst 2157 95 447 2158 2160
spec 1896 1 1901
subst 2152 1855 2153 2161 2162
subst 2152 2153 2150 2155 2163
refl 2135
law 2165
subst 2151 2135 2150 2164 2166
+ 94 184
+ 161 1779
= 2169 1
+ 5 162
= 2171 8
refl 1830
law 2173
subst 2172 213 1612 1794 2174
spec 1804 1 1805
spec 1859 79 2176
subst 2170 1830 2150 2175 2177
= 2148 215
refl 1854
law 2180
subst 2179 80 184 1990 2181
subst 2149 2168 2150 2178 2182
subst 2149 2150 2135 2167 2183
= 2146 215
refl 2145
law 2186
subst 2185 18 80 1931 2187
subst 2147 1854 2135 2184 2188
= 1 2146
subst 2185 18 183 1908 2187
subst 2147 1873 1843 1891 2191
subst 2190 2145 1843 2192 2187
spec 1813 17 1818
subst 2141 1879 1843 1886 2194
subst 2141 1843 2145 2193 2195
subst 2141 2145 2135 2189 2196
mp 2140 2144 2197
mp 2101 2139 2198
= 2063 2057
imp 2200 56
all 2201
imp 2202 56
= 2093 2062
imp 2204 56
all 2205
imp 2206 56
+ 2075 17
= 2110 2208
imp 2209 56
all 2210
imp 2211 56
+ 2208 1
= 2213 5
imp 2214 56
all 2215
imp 2216 56
imp 2217 2114
imp 2212 2218
+ 157 260
+ 2220 79
+ 2221 1
= 2222 17
imp 2223 56
all 2224
imp 2225 56
= 2222 5
imp 2227 56
all 2228
imp 2229 56
imp 75 2230
imp 2226 2231
all 2232
spec 92 2135 297
spec 2233 199 2234
spec 2219 2121 2235
+ 2104 1
= 2237 2075
imp 2238 56
all 2239
imp 2240 56
= 2110 2076
imp 2242 56
all 2243
imp 2244 56
imp 75 2245
imp 2241 2246
+ 2220 1
+ 161 342
= 2248 2249
imp 2250 56
all 2251
imp 2252 56
+ 2220 17
+ 2254 1
+ 2249 5
= 2255 2256
imp 2257 56
all 2258
imp 2259 56
imp 75 2260
imp 2253 2261
all 2262
+ 260 342
+ 2264 1
= 2265 79
imp 2266 56
all 2267
imp 2268 56
+ 2264 17
+ 2270 1
= 2271 102
imp 2272 56
all 2273
imp 2274 56
imp 75 2275
imp 2269 2276
all 2277
all 2278
spec 111 1612 297
spec 2279 198 2280
spec 2263 1 2281
spec 2247 1 2282
mp 197 2283 297
mp 59 2284 1198
mp 2207 2236 2285
= 199 2121
= 2062 1
imp 2288 2217
spec 77 199 297
spec 2289 2121 2290
+ 1 198
= 1 2057
= 2057 1
+ 1 170
+ 5 158
= 2296 8
refl 2295
law 2298
subst 2297 170 198 1995 2299
spec 2024 17 2026
subst 2294 2295 2292 2300 2301
refl 2121
law 2303
subst 2293 2121 2292 2302 2304
+ 17 452
spec 1943 161 1949
+ 79 167
= 2308 80
refl 1812
law 2310
subst 2309 215 452 2036 2311
spec 1978 1 1983
subst 2288 1812 2306 2312 2313
subst 2288 2306 2292 2307 2314
subst 2288 2292 2121 2305 2315
mp 2287 2291 2316
mp 2203 2286 2317
mp 2097 2199 2318
mp 2061 2091 2319
intro 2320
intro 2321
gen 2322
gen 2323
gen 2324
gen 2325
gen 2326
gen 2327
mp 212 2054 2328
intro 2329
= 1610 1
= 953 1
subst 2332 80 184 1990 1931
= 1 953
refl 18
law 2335
subst 2334 18 183 1908 2336
subst 2331 18 184 2333 2337
intro 2338
gen 2339
gen 2340
gen 2341
gen 2342
mp 190 2330 2343
intro 2344
+ 167 79
s 2346
+ 2347 1
+ 170 79
= 2348 2349
imp 2350 56
all 2351
imp 2352 56
+ 298 5
s 2354
+ 2355 1
+ 158 5
= 2356 2357
imp 2358 56
all 2359
imp 2360 56
= 300 158
imp 2362 56
all 2363
imp 2364 56
imp 2361 2365
+ 1218 5
s 2367
+ 2368 1
= 2369 18
imp 2370 56
all 2371
imp 2372 56
= 1343 17
imp 2374 56
all 2375
imp 2376 56
imp 2373 2377
all 2378
spec 136 215 297
spec 2379 216 2380
spec 2366 17 2381
s 2357
+ 2383 1
= 2384 2349
imp 2385 56
all 2386
imp 2387 56
= 2348 2383
imp 2389 56
all 2390
imp 2391 56
+ 298 94
s 2393
+ 2394 1
+ 260 94
+ 2396 17
s 2397
= 2395 2398
imp 2399 56
all 2400
imp 2401 56
+ 2398 1
= 2403 5
imp 2404 56
all 2405
imp 2406 56
= 2395 5
imp 2408 56
all 2409
imp 2410 56
imp 2407 2411
imp 2402 2412
+ 216 17
+ 1218 161
s 2415
+ 2416 1
= 2417 17
imp 2418 56
all 2419
imp 2420 56
= 2417 5
imp 2422 56
all 2423
imp 2424 56
imp 75 2425
imp 2421 2426
all 2427
s 1753
+ 215 17
s 2430
spec 92 2431 297
spec 2428 2429 2432
spec 2413 2414 2433
= 2431 2429
= 2347 1
imp 2436 2411
spec 77 2431 297
spec 2437 2429 2438
+ 509 2292
= 1 2383
= 2383 1
+ 2292 509
+ 5 193
+ 2444 509
= 2445 1
+ 509 198
+ 1 2447
+ 509 1
+ 5 2449
+ 509 8
= 2450 2451
spec 34 1 297
spec 33 509 2453
spec 2452 198 2454
+ 198 509
+ 1 2456
+ 193 509
+ 5 2458
= 2459 8
= 2458 1
+ 509 161
+ 17 2462
+ 79 2449
+ 509 80
= 2464 2465
spec 1947 509 1948
spec 2466 161 2467
+ 161 509
+ 17 2469
+ 79 513
= 2471 80
spec 819 509 820
refl 2470
law 2474
subst 2472 2469 2462 2473 2475
spec 1978 509 1983
subst 2461 2470 2463 2476 2477
subst 2461 2463 2447 2468 2478
refl 2457
law 2480
subst 2460 2456 2447 2479 2481
+ 2444 1
+ 5 1976
= 2483 2484
spec 22 198 2025
spec 2485 509 2486
subst 2446 2457 2448 2482 2487
subst 2446 2448 2440 2455 2488
s 2292
= 1 2445
+ 2292 0
s 2492
+ 2444 0
s 2494
= 2495 522
add0 2292
law 2497
refl 2493
law 2499
subst 2496 2492 2292 2498 2500
addS 2292 0
law 2502
subst 2446 2493 2490 2501 2503
refl 2443
law 2505
subst 2491 2443 2490 2504 2506
= 2383 522
= 2357 1
= 2357 13
refl 1753
law 2511
subst 2510 170 198 1995 2512
subst 2509 199 2292 2315 2513
refl 2429
law 2515
subst 2508 1753 2292 2514 2516
subst 2442 2490 2443 2507 2517
subst 2442 2443 2440 2489 2518
subst 2441 2429 2440 2519 2516
= 2347 522
= 2346 1
= 2346 184
refl 2430
law 2524
subst 2523 215 452 2036 2525
subst 2522 2121 2292 2302 2526
refl 2431
law 2528
subst 2521 2430 2292 2527 2529
subst 2436 2490 2443 2507 2530
subst 2436 2443 2440 2489 2531
subst 2436 2440 2429 2520 2532
mp 2435 2439 2533
mp 2392 2434 2534
+ 162 5
+ 2536 1
= 2537 2349
imp 2538 56
all 2539
imp 2540 56
= 2384 2536
imp 2542 56
all 2543
imp 2544 56
+ 972 17
= 2403 2546
imp 2547 56
all 2548
imp 2549 56
+ 2546 1
= 2551 5
imp 2552 56
all 2553
imp 2554 56
imp 2555 2407
imp 2550 2556
+ 342 161
+ 2558 79
s 2559
+ 2560 1
= 2561 17
imp 2562 56
all 2563
imp 2564 56
= 2561 5
imp 2566 56
all 2567
imp 2568 56
imp 75 2569
imp 2565 2570
all 2571
+ 213 1
spec 92 2429 297
spec 2572 2573 2574
spec 2557 2414 2575
s 2396
+ 2577 1
= 2578 972
imp 2579 56
all 2580
imp 2581 56
+ 972 5
= 2403 2583
imp 2584 56
all 2585
imp 2586 56
imp 75 2587
imp 2582 2588
s 2558
+ 2590 1
+ 260 157
= 2591 2592
imp 2593 56
all 2594
imp 2595 56
+ 2558 17
s 2597
+ 2598 1
+ 2592 5
= 2599 2600
imp 2601 56
all 2602
imp 2603 56
imp 75 2604
imp 2596 2605
all 2606
+ 361 157
s 2608
+ 2609 1
= 2610 79
imp 2611 56
all 2612
imp 2613 56
+ 2608 17
s 2615
+ 2616 1
= 2617 102
imp 2618 56
all 2619
imp 2620 56
imp 75 2621
imp 2614 2622
all 2623
all 2624
spec 154 170 297
spec 2625 213 2626
spec 2607 1 2627
spec 2589 1 2628
mp 166 2629 297
mp 59 2630 1198
mp 2545 2576 2631
= 2573 2414
= 2536 1
imp 2634 2555
spec 77 2573 297
spec 2635 2414 2636
= 1 2349
= 2349 1
= 2349 184
refl 2414
law 2641
subst 2640 216 1779 1832 2642
subst 2639 2136 1843 2195 2643
subst 2638 2414 1843 2644 2642
subst 2147 1843 2414 2645 2192
subst 2179 80 18 297 2181
subst 2149 2145 2414 2646 2647
= 1 2148
subst 2649 1854 2150 2183 2181
= 2536 13
refl 2573
law 2652
subst 2651 213 1612 1794 2653
subst 2634 2135 2150 2164 2654
subst 2634 2150 1854 2650 2655
subst 2634 1854 2414 2648 2656
mp 2633 2637 2657
mp 2541 2632 2658
mp 2388 2535 2659
mp 2353 2382 2660
intro 2661
intro 2662
gen 2663
gen 2664
gen 2665
gen 2666
gen 2667
gen 2668
mp 182 2345 2669
intro 2670
+ 138 17
+ 2672 1
= 2673 102
imp 2674 56
all 2675
imp 2676 56
= 145 2672
imp 2678 56
all 2679
imp 2680 56
s 1880
+ 2682 1
s 161
+ 2684 79
= 2683 2685
imp 2686 56
all 2687
imp 2688 56
+ 2685 1
= 2690 5
imp 2691 56
all 2692
imp 2693 56
= 2683 5
imp 2695 56
all 2696
imp 2697 56
imp 2694 2698
imp 2689 2699
s 1958
+ 2701 1
= 2702 17
imp 2703 56
all 2704
imp 2705 56
= 2702 5
imp 2707 56
all 2708
imp 2709 56
imp 75 2710
imp 2706 2711
all 2712
+ 128 5
spec 92 122 297
spec 2713 2714 2715
spec 2700 25 2716
= 122 2714
= 144 1
imp 2719 2698
spec 77 122 297
spec 2720 2714 2721
= 1 2672
s 95
= 139 2724
spec 11 79 297
spec 2725 5 2726
refl 2714
law 2728
subst 2723 2714 122 2727 2729
mp 2718 2722 2730
mp 2681 2717 2731
+ 2684 1
= 2733 94
imp 2734 56
all 2735
imp 2736 56
= 2690 216
imp 2738 56
all 2739
imp 2740 56
imp 88 2741
imp 2737 2742
+ 498 1
= 2744 161
imp 2745 56
all 2746
imp 2747 56
+ 498 17
+ 2749 1
= 2750 967
imp 2751 56
all 2752
imp 2753 56
imp 75 2754
imp 2748 2755
all 2756
= 262 79
imp 2758 56
all 2759
imp 2760 56
+ 261 17
+ 2762 1
= 2763 102
imp 2764 56
all 2765
imp 2766 56
imp 75 2767
imp 2761 2768
all 2769
all 2770
spec 111 128 297
spec 2771 17 2772
spec 2757 5 2773
spec 2743 1 2774
mp 143 2775 297
mp 75 2776 297
mp 2677 2732 2777
intro 2778
intro 2779
gen 2780
gen 2781
gen 2782
gen 2783
mp 155 2671 2784
intro 2785
+ 2714 1
= 2787 18
imp 2788 56
all 2789
imp 2790 56
+ 138 5
+ 2792 1
= 2793 102
imp 2794 56
all 2795
imp 2796 56
imp 2797 143
+ 2684 5
+ 2799 1
= 2800 18
imp 2801 56
all 2802
imp 2803 56
= 2733 17
imp 2805 56
all 2806
imp 2807 56
imp 2804 2808
all 2809
s 17
spec 120 2811 297
spec 2810 5 2812
spec 2798 1 2813
= 2787 122
imp 2815 56
all 2816
imp 2817 56
= 2673 144
imp 2819 56
all 2820
imp 2821 56
= 145 5
imp 2823 56
all 2824
imp 2825 56
= 2673 5
imp 2827 56
all 2828
imp 2829 56
imp 2826 2830
imp 2822 2831
= 2690 17
imp 2833 56
all 2834
imp 2835 56
imp 75 2694
imp 2836 2837
all 2838
s 25
+ 2811 1
spec 92 2841 297
spec 2839 2840 2842
spec 2832 8 2843
= 2841 2840
= 2714 1
imp 2846 2830
spec 77 2841 297
spec 2847 2840 2848
s 80
= 129 2850
spec 11 17 297
spec 2851 1 2852
mp 2845 2849 2853
mp 2818 2844 2854
mp 127 2855 297
mp 2791 2814 2856
intro 2857
gen 2858
gen 2859
gen 2860
mp 137 2786 2861
intro 2862
spec 97 1 297
+ 80 5
= 2865 18
= 1979 80
= 216 79
imp 2867 2868
= 1753 8
= 170 5
imp 2870 2871
all 2872
spec 40 80 297
spec 2873 17 2874
spec 2869 5 2875
= 2414 1
+ 1 446
+ 100 5
= 1 2879
= 2879 1
+ 446 1
+ 1842 5
= 2883 1
+ 5 184
all 1943
spec 34 5 297
spec 2886 1 2887
spec 32 79 2888
+ 17 216
= 2890 25
refl 1942
law 2892
subst 2891 80 184 1990 2893
+ 1842 1
= 2895 1868
spec 1816 79 1817
spec 2896 1 2897
subst 2884 1942 2885 2894 2898
subst 2884 2885 2878 2889 2899
= 2879 13
spec 1824 5 1825
refl 113
law 2903
subst 2901 102 446 2902 2904
subst 2881 2882 2878 2900 2905
subst 2880 113 2878 2906 2904
+ 184 5
= 2136 1
+ 1 102
= 1879 8
refl 2910
law 2912
subst 2911 102 446 2902 2913
+ 1779 1
= 2915 1945
spec 22 79 2025
spec 2916 5 2917
subst 2909 2910 2878 2914 2918
+ 1 17
= 2414 2920
refl 2865
law 2922
subst 2921 80 184 1990 2923
subst 2877 2908 2878 2919 2924
subst 2877 2878 113 2907 2925
subst 2877 113 18 297 2926
mp 2866 2876 2927
mp 81 2864 2928
intro 2929
mp 99 297 2930
intro 2931
gen 2932
mp 116 297 2933
intro 2934
dne 2935
intro 2936
gen 2937
gen 2938
gen 2939
mp 121 2863 2940
intro 2941
+ 1880 1
= 2943 100
imp 2944 56
all 2945
imp 2946 56
+ 1958 1
= 2948 1880
imp 2949 56
all 2950
imp 2951 56
+ 1880 8
= 2953 100
spec 2950 8 297
+ 1958 18
= 2956 184
= 1 161
= 1 1627
refl 967
law 2960
subst 2959 967 94 297 2961
refl 94
law 2963
subst 2958 94 967 2962 2964
+ 1627 1
= 2956 2966
= 1 79
subst 1928 80 17 297 1930
refl 17
law 2970
subst 2968 17 80 2969 2971
= 2956 1
+ 5 1845
+ 1 2974
+ 967 80
+ 1627 216
= 1 2977
= 2977 1
+ 233 184
+ 308 1779
= 2981 1
+ 5 1940
spec 32 1845 2888
+ 5 1951
+ 17 1953
= 2986 25
refl 2985
law 2988
subst 2987 1951 1940 1972 2989
+ 308 1
+ 17 713
= 2991 2992
spec 1816 161 1817
spec 2993 184 2994
subst 2982 2985 2983 2990 2995
subst 2982 2983 2975 2984 2996
+ 233 80
+ 308 216
= 2999 2991
refl 2998
law 3001
subst 3000 80 184 1990 3002
= 2977 1920
spec 819 5 820
refl 2976
law 3006
subst 3004 967 233 3005 3007
subst 2979 2998 2980 3003 3008
subst 2979 2980 2975 2997 3009
subst 2978 2976 2975 3010 3007
+ 1845 13
+ 94 157
+ 3013 183
= 3014 1
+ 1 233
+ 79 3016
+ 5 308
+ 94 3018
= 3019 1
+ 79 233
+ 1 3021
+ 94 308
+ 5 3023
= 3024 8
spec 1869 161 1870
refl 3022
law 3027
subst 3025 3021 2974 3026 3028
spec 1946 233 2154
subst 3020 3022 2975 3029 3030
+ 161 13
+ 79 3032
+ 157 183
+ 94 3034
= 3035 95
= 3034 1
+ 1 967
+ 5 1627
= 3039 8
refl 3038
law 3041
subst 3040 967 233 3005 3042
spec 1803 5 1970
subst 3037 3038 3016 3043 3044
refl 3033
law 3046
subst 3036 3032 3016 3045 3047
+ 3013 1
+ 94 713
= 3049 3050
spec 1899 161 1900
spec 3051 13 3052
subst 3015 3033 3017 3048 3053
subst 3015 3017 2975 3031 3054
+ 1845 8
+ 3013 18
= 3057 3049
= 25 2920
spec 15 5 297
spec 3059 1 3060
refl 3056
law 3062
subst 3058 8 13 3061 3063
+ 1 18
= 2956 3065
refl 2953
law 3067
subst 3066 1880 1845 1961 3068
subst 2973 3056 3012 3064 3069
subst 2973 3012 2975 3055 3070
subst 2973 2975 2976 3011 3071
subst 2967 80 17 2972 3072
subst 2957 967 94 2965 3073
mp 2954 2955 3074
intro 3075
mp 2952 297 3076
intro 3077
gen 3078
mp 83 297 3079
intro 3080
dne 3081
mp 2947 297 3082
intro 3083
gen 3084
mp 98 297 3085
intro 3086
dne 3087
intro 3088
intro 3089
gen 3090
gen 3091
gen 3092
gen 3093
mp 112 2942 3094
intro 3095
= 95 17
imp 3097 56
all 3098
imp 3099 56
= 215 79
imp 3101 56
all 3102
imp 3103 56
= 1944 17
spec 3102 8 297
+ 161 18
= 3107 1
= 3107 13
= 1 94
= 1 170
refl 216
law 3112
subst 3111 216 79 297 3113
refl 79
law 3115
subst 3110 79 216 3114 3116
+ 1 1779
+ 170 5
= 1 3119
= 3119 1
+ 198 5
= 3122 1
+ 5 447
spec 32 94 2888
+ 17 967
= 3126 25
refl 1945
law 3128
subst 3127 95 447 2158 3129
spec 1813 1 1818
subst 3123 1945 3124 3130 3131
subst 3123 3124 3118 3125 3132
= 3119 13
refl 1979
law 3135
subst 3134 216 1779 1832 3136
subst 3121 2915 3118 3133 3137
subst 3120 1979 3118 3138 3136
+ 94 13
+ 161 183
= 3141 1
+ 5 170
= 3143 8
refl 1920
law 3145
subst 3144 216 1779 1832 3146
spec 1859 5 2176
subst 3142 1920 3118 3147 3148
= 3107 215
refl 1944
law 3151
subst 3150 8 13 3061 3152
subst 3108 3140 3118 3149 3153
subst 3108 3118 1979 3139 3154
subst 3109 216 79 3117 3155
subst 3108 80 17 2972 3156
mp 3105 3106 3157
intro 3158
mp 3104 297 3159
intro 3160
gen 3161
mp 83 297 3162
intro 3163
dne 3164
mp 3100 297 3165
intro 3166
gen 3167
mp 83 297 3168
intro 3169
dne 3170
intro 3171
intro 3172
gen 3173
gen 3174
gen 3175
mp 93 3096 3176
intro 3177
spec 73 0 297
= 231 1
add0 5
law 3181
subst 3180 5 1 297 3182
mp 705 3179 3183
intro 3184
intro 3185
gen 3186
gen 3187
mp 78 3178 3188
intro 3189
+ 1 509
= 3191 522
spec 67 509 297
+ 5 509
= 3194 1
= 1 6
= 6 1
spec 15 1 297
spec 14 509 3198
= 1 3194
s 700
s 584
= 3202 522
refl 3201
law 3204
subst 3203 700 1 710 3205
addS 1 0
law 3207
subst 3195 3201 522 3206 3208
refl 3191
law 3210
subst 3200 3191 522 3209 3211
subst 3197 3191 2449 3199 3212
refl 522
law 3214
subst 3196 522 2449 3213 3215
subst 3195 2449 522 3216 3199
mp 3192 3193 3217
intro 3218
gen 3219
mp 70 3190 3220
intro 3221
spec 62 1 297
mp 3 3223 575
intro 3224
gen 3225
mp 65 3222 3226
intro 3227
spec 57 0 297
mp 704 3229 710
intro 3230
gen 3231
mp 60 3228 3232
intro 3233
* 5 522
* 522 5
= 3235 3236
imp 52 3237
all 3238
* 1 0
= 3240 42
ind 52
* 5 0
= 3243 1
= 1 241
refl 42
law 3246
subst 3245 42 0 891 3247
mul0 1
law 3249
subst 3244 0 42 3248 3250
mp 3241 3242 3251
* 17 6
= 3253 1
+ 46 5
* 17 5
+ 3256 17
= 3257 1
+ 51 5
* 6 17
= 1 3260
spec 49 1 297
spec 48 5 3262
refl 3236
law 3264
subst 3261 3236 3259 3263 3265
= 3257 2920
refl 3255
law 3268
subst 3267 46 51 297 3269
subst 3258 3259 3236 3266 3270
mulS 5 1
law 3272
subst 3254 3255 3236 3271 3273
intro 3274
gen 3275
mp 3239 3252 3276
gen 3277
mp 54 3234 3278
intro 3279
* 6 522
+ 3235 522
= 3281 3282
imp 48 3283
all 3284
* 522 0
+ 3240 0
= 3286 3287
ind 48
* 6 0
= 3290 1
= 0 1
+ 3243 0
= 1 3293
add0 3240
law 3295
refl 3287
law 3297
subst 3294 3287 3240 3296 3298
= 1 3243
refl 3240
law 3301
subst 3300 3240 0 3250 3302
subst 3292 3240 3287 3299 3303
mul0 522
law 3305
subst 3291 0 3287 3304 3306
mp 3288 3289 3307
* 2811 6
= 3309 1
+ 45 6
* 2811 5
+ 3312 2811
= 3313 1
+ 47 6
+ 3256 5
+ 3316 2811
= 3317 1
+ 47 5
s 3319
+ 3316 17
s 3321
= 3322 1
+ 3255 1
s 3324
+ 3257 5
s 3326
= 3327 1
+ 3255 522
+ 3257 6
+ 1 6
= 3330 3331
= 1 3253
refl 3235
law 3334
subst 3333 3235 3255 3273 3335
refl 3329
law 3337
subst 3332 3255 3235 3336 3338
= 1 3330
addS 3255 1
law 3341
subst 3340 3329 3325 3342 3338
subst 3328 3329 3282 3339 3343
= 3322 522
+ 3316 1
+ 3256 1
+ 3347 5
= 3346 3348
* 79 17
+ 3350 5
+ 3351 1
+ 3350 1
+ 3353 5
= 3352 3354
all 3355
spec 29 46 297
spec 3356 1 3357
spec 3349 5 3358
refl 3320
law 3360
subst 3345 3319 3324 3359 3361
subst 3323 3325 3282 3344 3362
addS 47 5
law 3364
subst 3318 3320 3282 3363 3365
+ 1 2811
= 3313 3367
refl 3311
law 3369
subst 3368 45 47 297 3370
subst 3314 3315 3282 3366 3371
mulS 6 1
law 3373
subst 3310 3311 3282 3372 3374
intro 3375
gen 3376
mp 3285 3308 3377
gen 3378
mp 50 3280 3379
intro 3380
* 0 522
= 3382 0
imp 43 3383
all 3384
* 0 0
= 3386 0
ind 43
mul0 0
law 3389
mp 3387 3388 3390
* 0 6
= 3392 1
+ 42 0
+ 241 0
= 3395 1
add0 42
law 3397
subst 3396 42 0 297 3398
mulS 0 1
law 3400
subst 3393 3394 0 3399 3401
intro 3402
gen 3403
mp 3385 3391 3404
mp 44 3381 3405
intro 3406
+ 17 522
+ 5 522
= 3408 3409
imp 3410 37
imp 38 3411
all 3412
= 584 700
imp 3414 71
ind 38
= 17 1
subst 3180 700 1 710 297
= 1 231
refl 584
law 3420
subst 3419 584 5 3182 3421
subst 3417 584 1 3418 3422
intro 3423
mp 3415 3416 3424
= 2840 9
inj 25 8
law 3427
= 122 1
+ 79 6
= 3430 1
addS 5 1
law 3432
subst 3431 3409 9 3433 297
= 1 3430
addS 17 1
law 3436
refl 3408
law 3438
subst 3435 3408 2840 3437 3439
subst 3429 3408 9 3434 3440
mp 3426 3428 3441
mp 36 297 3442
intro 3443
intro 3444
gen 3445
mp 3413 3425 3446
gen 3447
gen 3448
mp 41 3407 3449
intro 3450
+ 79 18
= 3452 1
+ 953 5
= 3454 1
+ 183 1
+ 1610 1
+ 17 80
= 3457 3458
spec 1816 17 1817
spec 3459 1 3460
= 3454 13
refl 19
law 3463
subst 3462 18 183 1908 3464
subst 3455 3456 31 3461 3465
= 1 3454
+ 953 1
+ 79 25
= 3468 3469
spec 1981 5 1982
spec 3470 1 3471
subst 3467 19 20 3472 3464
subst 3453 19 31 3466 3473
gen 3474
gen 3475
gen 3476
mp 35 3451 3477
intro 3478
+ 17 13
+ 102 17
= 1 3481
spec 1981 1 1982
spec 1815 5 3483
refl 26
law 3485
subst 3482 26 3480 3484 3486
= 3452 80
refl 20
law 3489
subst 3488 8 13 3061 3490
subst 3453 3480 26 3487 3491
subst 3455 20 26 3492 3472
gen 3493
gen 3494
gen 3495
mp 30 3479 3496
intro 3497
+ 18 522
+ 17 3409
= 3499 3500
imp 21 3501
all 3502
+ 8 0
+ 5 700
= 3504 3505
ind 21
+ 18 0
= 3508 1
= 18 25
subst 3510 1 700 1408 1690
add0 8
law 3512
subst 3509 8 3505 3511 3513
mp 3506 3507 3514
+ 953 6
= 3516 1
s 19
s 3454
= 3519 1
s 20
s 3452
= 3522 1
+ 17 9
s 18
+ 79 3525
= 3526 80
+ 17 6
= 1 3528
refl 3409
law 3530
subst 3529 3409 9 3433 3531
refl 3524
law 3533
subst 3527 9 3409 3532 3534
= 1 3526
addS 17 8
law 3537
subst 3536 3524 3521 3538 3534
subst 3523 3524 3500 3535 3539
= 3519 522
refl 3518
law 3542
subst 3541 19 20 297 3543
subst 3520 3521 3500 3540 3544
addS 18 1
law 3546
subst 3517 3518 3500 3545 3547
intro 3548
gen 3549
mp 3503 3515 3550
gen 3551
gen 3552
mp 24 3498 3553
intro 3554
+ 522 5
= 3409 3556
imp 14 3557
all 3558
= 700 2
ind 14
subst 705 1 2 578 710
mp 3560 3561 3562
= 3528 1
= 3525 1
s 13
+ 6 17
= 1 3567
spec 11 1 297
spec 10 5 3569
refl 3556
law 3571
subst 3568 3556 3566 3570 3572
= 3525 522
refl 9
law 3575
subst 3574 8 13 297 3576
subst 3565 3566 3556 3573 3577
subst 3564 9 3556 3578 3433
intro 3579
gen 3580
mp 3559 3563 3581
gen 3582
mp 16 3555 3583
intro 3584
+ 6 522
s 3409
= 3586 3587
imp 10 3588
all 3589
+ 522 0
= 3591 3201
ind 10
+ 6 0
= 3594 1
= 6 522
subst 3596 1 700 1408 3215
add0 522
law 3598
subst 3595 522 3201 3597 3599
mp 3592 3593 3600
+ 2811 6
= 3602 1
s 7
+ 2811 5
s 3605
= 3606 1
s 9
s 3525
= 3609 522
refl 3608
law 3611
subst 3610 9 3409 3532 3612
= 3606 522
refl 3604
law 3615
subst 3614 7 9 297 3616
subst 3607 3608 3587 3613 3617
addS 6 1
law 3619
subst 3603 3604 3587 3618 3620
intro 3621
gen 3622
mp 3590 3601 3623
gen 3624
mp 12 3585 3625
intro 3626
+ 0 522
= 3628 522
imp 3 3629
all 3630
+ 0 0
= 3632 0
ind 3
add0 0
law 3635
mp 3633 3634 3636
+ 0 6
= 3638 1
s 2
s 335
= 3641 522
refl 3640
law 3643
subst 3642 2 1 297 3644
addS 0 1
law 3646
subst 3639 3640 522 3645 3647
intro 3648
gen 3649
mp 3631 3637 3650
mp 4 3627 3651"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n2 * n7)) = (n3 + (n2 * n8))) → False)) → False) → False)) → False) → (((n4 + 0) = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n5)) + n6) = (0 + n4)) → False)) → False) → (((∀ n6 : Nat, ((((n4 + 0) + n6) = (n5 + n1)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7))))) → False)) → False) → False)) → False) → False)) → False)) → ((((((((∀ n6 : Nat, ((((Nat.succ (n0 + n5)) + n6) = (0 + n4)) → False)) → False) → (((∀ n6 : Nat, ((((n4 + 0) + n6) = (n5 + n1)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n2 * n7)) = (n3 + (n2 * n8))) → False)) → False) → False)) → False) → (((n4 + 0) = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n0) + n7) = n6)) ∧ (∃ n7 : Nat, ((n6 + n7) = n1))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n2 * n7)) = (n3 + (n2 * n8))))) ∧ ((n4 + 0) = (n5 + n6))))) → (((∃ n6 : Nat, (((Nat.succ (n0 + n5)) + n6) = (0 + n4))) ∧ (∃ n6 : Nat, (((n4 + 0) + n6) = (n5 + n1)))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7))))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (n0 + n5)) + n6) = (0 + n4))) ∧ (∃ n6 : Nat, (((n4 + 0) + n6) = (n5 + n1)))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((0 * n6) + (n2 * n7)))) = (n5 + (n3 + ((n2 * n6) + (0 * n7)))))))) → (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n0) + n7) = n6)) ∧ (∃ n7 : Nat, ((n6 + n7) = n1))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n2 * n7)) = (n3 + (n2 * n8))))) ∧ ((n4 + 0) = (n5 + n6))))))))))))) :=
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
