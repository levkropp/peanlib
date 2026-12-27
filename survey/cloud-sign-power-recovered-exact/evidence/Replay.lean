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
+ 4 2
z
s 83
s 84
= 82 85
imp 86 10
all 87
imp 88 10
= 0 84
imp 90 10
+ 6 6
= 14 92
s 85
+ 94 2
* 84 6
s 96
= 95 97
imp 98 10
all 99
imp 100 10
* 2 97
+ 102 85
= 14 103
imp 104 10
all 105
imp 106 10
imp 107 10
imp 101 108
imp 109 10
= 3 40
imp 111 10
all 112
imp 113 10
* 1 4
s 115
= 25 116
imp 117 10
all 118
imp 119 10
v n5
* 2 116
+ 122 14
= 121 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 120 128
imp 129 10
s 1
* 131 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 121 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 40 83
+ 6 2
= 148 85
imp 147 149
= 40 84
= 2 84
imp 151 152
= 40 85
= 2 6
imp 154 155
imp 156 10
imp 153 157
imp 158 10
imp 159 10
imp 150 160
imp 161 10
imp 146 162
imp 130 163
imp 114 164
all 165
all 166
all 167
s 121
* 169 6
s 170
= 3 171
imp 172 10
all 173
imp 174 10
* 2 171
+ 176 0
= 14 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 175 182
imp 183 10
imp 184 10
imp 168 185
imp 186 10
imp 187 10
imp 110 188
imp 189 10
imp 190 10
all 191
imp 192 10
imp 193 10
all 194
imp 195 10
= 2 85
imp 196 197
imp 93 198
imp 91 199
imp 89 200
all 201
all 202
all 203
all 204
s 92
= 14 206
= 2 0
imp 196 208
imp 207 209
imp 89 210
all 211
all 212
all 213
all 214
imp 215 10
imp 205 216
imp 217 10
imp 218 10
imp 81 219
imp 220 10"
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
= 128 717
imp 718 89
all 719
imp 720 89
= 112 51
imp 722 89
= 112 0
= 18 717
imp 724 725
= 5 51
imp 722 727
= 112 717
= 5 17
imp 729 730
imp 731 89
imp 728 732
imp 733 89
imp 734 89
imp 726 735
imp 736 89
= 8 717
imp 724 738
= 1 51
imp 722 740
= 1 5
imp 729 742
imp 743 89
imp 741 744
imp 745 89
imp 746 89
imp 739 747
imp 748 89
= 1 17
imp 749 750
imp 737 751
imp 723 752
imp 721 753
all 754
all 755
all 756
all 757
s 717
+ 759 1
* 51 17
s 761
= 760 762
imp 763 89
all 764
imp 765 89
* 1 762
+ 767 717
= 112 768
imp 769 89
all 770
imp 771 89
imp 772 89
imp 766 773
imp 774 89
= 665 127
imp 776 89
all 777
imp 778 89
= 169 384
imp 780 89
all 781
imp 782 89
* 1 384
+ 784 17
= 512 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
s 283
* 793 364
s 794
= 7 795
imp 796 89
all 797
imp 798 89
* 1 795
+ 800 5
= 512 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 799 806
imp 807 89
= 512 0
imp 809 738
= 512 51
imp 811 740
= 512 717
imp 813 742
imp 814 89
imp 812 815
imp 816 89
imp 817 89
imp 810 818
imp 819 89
imp 808 820
imp 792 821
imp 779 822
all 823
all 824
all 825
+ 17 17
+ 827 1
= 828 112
imp 829 89
all 830
imp 831 89
s 827
* 833 127
s 834
= 7 835
imp 836 89
all 837
imp 838 89
* 1 835
+ 840 5
= 364 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 839 846
imp 847 89
= 1 717
imp 848 849
imp 832 850
all 851
all 852
imp 826 853
imp 775 854
imp 723 855
imp 721 856
all 857
all 858
all 859
all 860
+ 5 5
= 17 862
* 51 5
s 864
= 760 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 717
= 17 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
= 665 690
imp 879 89
all 880
imp 881 89
* 793 127
s 883
= 7 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 5
= 364 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
= 690 0
imp 898 738
= 690 51
imp 900 740
= 690 717
imp 902 742
imp 903 89
imp 901 904
imp 905 89
imp 906 89
imp 899 907
imp 908 89
imp 897 909
imp 469 910
imp 882 911
all 912
all 913
all 914
* 563 5
s 916
= 665 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 112
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 89
imp 915 931
imp 932 89
imp 933 89
imp 878 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 849
imp 863 943
imp 723 944
imp 721 945
all 946
all 947
all 948
all 949
= 25 717
imp 951 89
all 952
imp 953 89
= 5 0
+ 717 1
= 956 717
imp 955 957
imp 727 740
= 5 717
imp 960 849
imp 961 89
imp 959 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
imp 967 742
imp 954 968
all 969
all 970
= 17 112
= 1 112
imp 749 973
imp 737 974
imp 972 975
imp 721 976
all 977
all 978
all 979
all 980
+ 833 1
= 982 112
imp 983 89
all 984
imp 985 89
s 833
* 987 127
s 988
= 7 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 5
= 364 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
= 1 364
imp 1002 1003
imp 986 1004
all 1005
all 1006
imp 826 1007
imp 775 1008
imp 721 1009
all 1010
all 1011
all 1012
all 1013
s 862
= 17 1015
imp 942 973
imp 1016 1017
imp 721 1018
all 1019
all 1020
all 1021
all 1022
imp 1023 89
imp 950 1024
imp 1025 89
hyp
mp 716 1027 1027
mp 950 1027 1027
mp 1023 1029 1027
intro 1030
mp 1026 1028 1031
intro 1032
intro 1033
= 5 127
= 17 364
+ 127 127
s 1037
s 1038
* 1039 5
s 1040
= 665 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 112
= 17 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
+ 1038 1
= 1055 364
imp 1056 89
all 1057
imp 1058 89
+ 364 364
s 1060
+ 1061 1
= 1062 512
imp 1063 89
all 1064
imp 1065 89
s 1061
* 1067 17
s 1068
= 7 1069
imp 1070 89
all 1071
imp 1072 89
* 1 1069
+ 1074 5
= 112 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1073 1080
imp 1081 89
= 1 512
imp 1082 1083
imp 1066 1084
= 982 519
imp 1086 89
all 1087
imp 1088 89
* 987 112
s 1090
= 7 1091
imp 1092 89
all 1093
imp 1094 89
* 1 1091
+ 1096 5
= 127 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1095 1102
imp 1103 89
= 1 519
imp 1104 1105
imp 1089 1106
all 1107
+ 512 1
= 1109 717
imp 1110 89
all 1111
imp 1112 89
+ 519 1
= 1114 717
imp 1115 89
all 1116
imp 1117 89
v n9
= 1119 0
imp 1120 738
= 1119 51
imp 1122 740
= 1119 717
imp 1124 742
imp 1125 89
imp 1123 1126
imp 1127 89
imp 1128 89
imp 1121 1129
imp 1130 89
imp 808 1131
imp 792 1132
imp 779 1133
all 1134
all 1135
all 1136
= 1 690
imp 1002 1138
imp 986 1139
all 1140
all 1141
imp 1137 1142
imp 775 1143
imp 1118 1144
+ 690 1
= 1146 717
imp 1147 89
all 1148
imp 1149 89
= 127 768
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 766 1155
imp 1156 89
= 519 785
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 783 1162
imp 1163 89
= 519 801
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 799 1169
imp 1170 89
v n10
= 1172 0
imp 1173 738
= 1172 51
imp 1175 740
= 1172 717
imp 1177 742
imp 1178 89
imp 1176 1179
imp 1180 89
imp 1181 89
imp 1174 1182
imp 1183 89
imp 1171 1184
imp 1164 1185
imp 779 1186
all 1187
all 1188
all 1189
= 512 995
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 993 1195
imp 1196 89
= 1 1119
imp 1197 1198
imp 986 1199
all 1200
all 1201
imp 1190 1202
imp 1157 1203
imp 1150 1204
all 1205
+ 1119 1
= 1207 717
imp 1208 89
all 1209
imp 1210 89
v n11
= 1212 0
imp 1213 738
= 1212 51
imp 1215 740
= 1212 717
imp 1217 742
imp 1218 89
imp 1216 1219
imp 1220 89
imp 1221 89
imp 1214 1222
imp 1223 89
imp 808 1224
imp 792 1225
imp 779 1226
all 1227
all 1228
all 1229
= 1 1172
imp 1002 1231
imp 986 1232
all 1233
all 1234
imp 1230 1235
imp 775 1236
imp 1211 1237
all 1238
all 1239
spec 1013 364 1027
spec 1240 5 1241
spec 1206 1 1242
spec 1145 127 1243
mp 1113 1244 1027
mp 878 1245 1027
mp 915 1246 1027
spec 1108 112 1247
spec 1085 17 1248
= 8 512
imp 1250 89
all 1251
imp 1252 89
+ 112 112
s 1254
spec 92 127 1027
subst 1253 127 1255 1027 1256
mp 1059 1249 1257
* 6 17
s 1259
= 562 1260
imp 1261 89
all 1262
imp 1263 89
* 1 1260
+ 1265 127
= 112 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1264 1271
imp 1272 89
subst 1273 127 1255 1027 1027
mp 1054 1258 1274
intro 1275
mp 930 1027 1027
intro 1277
intro 1278
mp 932 1027 1279
intro 1280
dne 1281
mp 930 1276 1282
intro 1283
mp 915 1027 1027
intro 1285
intro 1286
mp 932 1027 1287
intro 1288
dne 1289
mp 915 1284 1290
intro 1291
mp 933 1027 1027
intro 1293
intro 1294
mp 935 1027 1295
intro 1296
dne 1297
mp 933 1292 1298
intro 1299
mp 878 1027 1027
intro 1301
intro 1302
mp 935 1027 1303
intro 1304
dne 1305
mp 878 1300 1306
intro 1307
mp 936 1308 1027
mp 1036 1027 1309
intro 1310
gen 1311
mp 938 1027 1312
intro 1313
dne 1314
mp 1035 1027 1315
intro 1316
gen 1317
mp 941 1027 1318
intro 1319
dne 1320
intro 1321
intro 1322
intro 1323
gen 1324
gen 1325
gen 1326
gen 1327
mp 1023 1034 1328
intro 1329
+ 168 168
s 1331
+ 1332 1
= 1333 112
imp 1334 89
all 1335
imp 1336 89
s 1332
* 1338 127
s 1339
= 7 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 5
= 364 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
imp 1353 1003
imp 1337 1354
all 1355
imp 1006 1356
all 1357
+ 0 0
s 1359
+ 1360 1
= 1361 17
imp 1362 89
all 1363
imp 1364 89
s 1360
* 1366 112
s 1367
= 7 1368
imp 1369 89
all 1370
imp 1371 89
* 1 1368
+ 1373 5
= 127 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1372 1379
imp 1380 89
= 1 127
imp 1381 1382
imp 1365 1383
all 1384
ind 1006
= 127 0
imp 1387 957
= 127 51
imp 1389 740
= 127 717
imp 1391 849
imp 1392 89
imp 1390 1393
imp 1394 89
imp 1395 89
imp 1388 1396
imp 1397 89
+ 364 1
= 1399 717
imp 1400 89
all 1401
imp 1402 89
= 364 0
imp 1404 957
= 364 51
imp 1406 740
= 364 717
imp 1408 849
imp 1409 89
imp 1407 1410
imp 1411 89
imp 1412 89
imp 1405 1413
imp 1414 89
imp 1415 1003
imp 1113 1416
spec 970 127 1027
spec 1417 1 1418
mp 1403 1419 1027
* 717 112
s 1421
= 7 1422
imp 1423 89
all 1424
imp 1425 89
* 1 1422
+ 1427 5
= 127 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1426 1433
imp 1434 89
* 51 112
s 1436
= 760 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 717
= 127 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
* 51 127
s 1451
= 760 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 717
= 364 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
* 717 127
s 1466
= 7 1467
imp 1468 89
all 1469
imp 1470 89
* 1 1467
+ 1472 5
= 364 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1471 1478
imp 1479 89
imp 1480 1415
imp 1465 1481
imp 493 1482
* 51 364
s 1484
= 169 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 17
= 512 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
* 717 364
s 1499
= 7 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 5
= 512 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 820
imp 1498 1514
imp 359 1515
all 1516
= 665 364
imp 1518 89
all 1519
imp 1520 89
* 283 512
s 1522
= 169 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 17
= 519 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
* 793 512
s 1537
= 7 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 5
= 519 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
= 519 0
imp 1552 738
= 519 51
imp 1554 740
= 519 717
imp 1556 742
imp 1557 89
imp 1555 1558
imp 1559 89
imp 1560 89
imp 1553 1561
imp 1562 89
imp 1551 1563
imp 1536 1564
imp 1521 1565
all 1566
all 1567
spec 1568 0 1027
spec 1517 717 1569
spec 1483 1 1570
= 1360 193
add0 0
law 1573
refl 1360
law 1575
subst 1572 1359 0 1574 1576
subst 264 1360 51 1577 1027
mp 225 1571 1578
mp 1450 1579 1027
= 169 425
imp 1581 89
all 1582
imp 1583 89
* 1 425
+ 1585 17
= 364 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
subst 1593 1360 51 1577 1027
mp 1435 1580 1594
mp 1398 1420 1595
intro 1596
intro 1597
gen 1598
mp 1385 1386 1599
s 987
+ 1601 1
= 1602 112
imp 1603 89
all 1604
imp 1605 89
s 1601
* 1607 127
s 1608
= 7 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 5
= 364 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
s 1255
* 1623 364
s 1624
= 7 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 5
= 512 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
imp 1638 89
all 1639
imp 528 89
all 1641
imp 1642 89
= 690 318
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 307 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
all 1653
spec 335 127 1027
spec 1654 112 1655
spec 1643 1015 1656
= 5 512
s 1039
* 1659 512
s 1660
= 7 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 5
= 519 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
all 1675
imp 699 89
all 1677
imp 1678 89
= 1119 318
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 307 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
all 1689
spec 335 364 1027
spec 1690 127 1691
spec 1679 987 1692
= 17 519
= 5 519
= 42 717
imp 1552 1696
= 17 51
imp 1554 1698
= 17 1
imp 1556 1700
imp 1701 89
imp 1699 1702
imp 1703 89
imp 1704 89
imp 1697 1705
imp 1706 89
= 17 690
imp 898 725
imp 900 727
imp 902 730
imp 1711 89
imp 1710 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 909 1138
imp 1717 1718
imp 1708 1719
imp 1211 1720
+ 1172 1
= 1722 717
imp 1723 89
all 1724
imp 1725 89
= 112 1119
= 135 717
imp 1120 1728
imp 1122 727
= 5 112
imp 1124 1731
imp 1732 89
imp 1730 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
imp 1131 1198
imp 1738 1739
imp 1727 1740
imp 1726 1741
all 1742
+ 1212 1
= 1744 717
imp 1745 89
all 1746
imp 1747 89
= 17 1172
imp 1173 725
imp 1175 727
imp 1177 730
imp 1752 89
imp 1751 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
imp 1184 1231
imp 1758 1759
imp 1749 1760
imp 1748 1761
all 1762
all 1763
spec 980 519 1027
spec 1764 5 1765
spec 1743 1 1766
spec 1721 17 1767
mp 1150 1768 1027
mp 1695 1769 1027
mp 1563 1770 1027
mp 1707 1771 1027
intro 1772
s 1659
* 1774 512
s 1775
= 665 1776
imp 1777 89
all 1778
imp 1779 89
* 1 1776
+ 1781 112
= 519 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1780 1787
imp 1788 89
+ 1659 1
= 1790 364
imp 1791 89
all 1792
imp 1793 89
s 1067
+ 1795 1
= 1796 512
imp 1797 89
all 1798
imp 1799 89
* 1795 519
s 1801
= 169 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 17
= 690 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
s 1795
* 1816 519
s 1817
= 7 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 5
= 690 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
imp 1831 909
imp 1815 1832
imp 1800 1833
+ 512 512
s 1835
s 1836
s 1837
+ 1838 1
= 1839 519
imp 1840 89
all 1841
imp 1842 89
* 1838 690
s 1844
= 169 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 17
= 1119 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
s 1838
* 1859 690
s 1860
= 7 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 5
= 1119 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
imp 1874 1131
imp 1858 1875
imp 1843 1876
all 1877
* 283 1119
s 1879
= 169 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 17
= 1172 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
* 793 1119
s 1894
= 7 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 5
= 1172 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 1184
imp 1893 1909
imp 882 1910
all 1911
all 1912
spec 1913 1623 1027
spec 1878 1 1914
spec 1834 17 1915
mp 1794 1916 1027
mp 1674 1917 1027
mp 1789 1918 1027
mp 1707 1773 1919
intro 1920
* 1039 512
s 1922
= 169 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 17
= 519 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
+ 1039 1
= 1937 364
imp 1938 89
all 1939
imp 1940 89
+ 1067 1
= 1942 512
imp 1943 89
all 1944
imp 1945 89
* 1067 519
s 1947
= 665 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 112
= 690 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
= 7 1802
imp 1962 89
all 1963
imp 1964 89
+ 1807 5
= 690 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 898 951
imp 902 750
imp 1975 89
imp 901 1976
imp 1977 89
imp 1978 89
imp 1974 1979
imp 1980 89
imp 1973 1981
imp 1961 1982
imp 1946 1983
+ 1837 1
= 1985 519
imp 1986 89
all 1987
imp 1988 89
* 1837 690
s 1990
= 169 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 17
= 1119 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
= 7 1845
imp 2005 89
all 2006
imp 2007 89
+ 1850 5
= 1119 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
imp 2016 1131
imp 2004 2017
imp 1989 2018
all 2019
spec 1913 1255 1027
spec 2020 5 2021
spec 1984 1 2022
= 1937 1659
imp 2024 89
all 2025
imp 2026 89
= 1942 1795
imp 2028 89
all 2029
imp 2030 89
= 1796 5
imp 2032 89
all 2033
imp 2034 89
= 1942 5
imp 2036 89
all 2037
imp 2038 89
imp 2035 2039
imp 2031 2040
= 1985 17
imp 2042 89
all 2043
imp 2044 89
= 1985 5
imp 2046 89
all 2047
imp 2048 89
imp 108 2049
imp 2045 2050
all 2051
s 1623
spec 125 1623 1027
spec 2052 2053 2054
spec 2041 127 2055
spec 102 1623 1027
mp 2027 2056 2057
mp 1794 2058 1027
mp 1941 2023 2059
mp 1936 2060 1027
mp 1674 2061 1027
mp 1563 1921 2062
intro 2063
= 7 1948
imp 2065 89
all 2066
imp 2067 89
+ 1953 5
= 690 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2068 2074
imp 2075 89
imp 2076 1138
imp 1066 2077
spec 2078 5 1027
= 1055 1039
imp 2080 89
all 2081
imp 2082 89
= 1062 1067
imp 2084 89
all 2085
imp 2086 89
= 1062 5
imp 2088 89
all 2089
imp 2090 89
imp 2039 2091
imp 2087 2092
+ 1836 1
= 2094 17
imp 2095 89
all 2096
imp 2097 89
= 2094 5
imp 2099 89
all 2100
imp 2101 89
imp 108 2102
imp 2098 2103
all 2104
spec 125 1255 1027
spec 2105 1623 2106
spec 2093 127 2107
spec 102 1255 1027
mp 2083 2108 2109
mp 1941 2110 2059
mp 1059 2079 2111
mp 1936 2112 1027
mp 1695 2064 2113
mp 1694 1027 2114
intro 2115
gen 2116
mp 1676 1693 2117
intro 2118
dne 2119
mp 1658 1027 2120
intro 2121
gen 2122
mp 1640 1657 2123
intro 2124
dne 2125
intro 2126
* 6 364
s 2128
= 169 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 17
= 512 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
+ 6 6
s 2143
s 1015
s 2145
= 1332 1
+ 51 862
+ 51 2148
+ 51 2149
= 1 1601
= 1601 1
+ 2149 51
+ 51 827
+ 51 2154
+ 2155 51
= 2156 1
+ 2148 51
+ 51 2158
+ 2154 51
+ 51 2160
= 2161 216
= 2160 1
+ 862 51
+ 51 2164
+ 827 51
+ 51 2166
= 2167 216
= 2166 1
+ 51 5
+ 5 2170
+ 17 216
+ 51 25
= 2172 2173
+ 112 8
+ 5 113
= 2175 2176
all 2177
spec 34 5 1027
spec 2178 51 2179
spec 2174 5 2180
+ 5 51
+ 5 2182
+ 17 51
+ 17 2184
= 2185 25
= 25 42
spec 15 5 1027
spec 2187 51 2188
refl 2183
law 2190
subst 2186 2182 2170 2189 2191
+ 17 25
= 828 2193
= 159 2175
all 2195
spec 23 5 1027
spec 2196 5 2197
spec 2194 51 2198
subst 2169 2183 2171 2192 2199
subst 2169 2171 2148 2181 2200
refl 2165
law 2202
subst 2168 2164 2148 2201 2203
+ 2154 1
+ 51 828
= 2205 2206
+ 2170 1
+ 51 8
= 2208 2209
all 2210
spec 23 51 1027
spec 2211 862 2212
spec 2207 51 2213
subst 2163 2165 2149 2204 2214
refl 2159
law 2216
subst 2162 2158 2149 2215 2217
+ 2155 1
+ 51 2205
= 2219 2220
spec 2211 2148 2212
spec 2221 51 2222
subst 2157 2159 2150 2218 2223
s 2149
= 1 2156
+ 2149 0
s 2227
+ 2155 0
s 2229
= 2230 193
add0 2149
law 2232
refl 2228
law 2234
subst 2231 2227 2149 2233 2235
addS 2149 0
law 2237
subst 2157 2228 2225 2236 2238
refl 2153
law 2240
subst 2226 2153 2225 2239 2241
= 1601 193
= 987 1
s 2148
= 1 2160
+ 2148 0
s 2247
+ 2154 0
s 2249
= 2250 193
add0 2148
law 2252
refl 2248
law 2254
subst 2251 2247 2148 2253 2255
addS 2148 0
law 2257
subst 2163 2248 2245 2256 2258
refl 2158
law 2260
subst 2246 2158 2245 2259 2261
= 987 193
= 833 1
= 1 2166
+ 862 0
s 2266
+ 827 0
s 2268
= 2269 193
add0 862
law 2271
refl 2267
law 2273
subst 2270 2266 862 2272 2274
addS 862 0
law 2276
subst 2169 2267 1015 2275 2277
refl 2164
law 2279
subst 2265 2164 1015 2278 2280
subst 2264 2164 2148 2201 2281
refl 2145
law 2283
subst 2263 1015 2148 2282 2284
subst 2244 2245 2158 2262 2285
subst 2244 2158 2149 2215 2286
refl 2146
law 2288
subst 2243 2145 2149 2287 2289
subst 2152 2225 2153 2242 2290
subst 2152 2153 2150 2224 2291
subst 2151 2146 2150 2292 2289
= 1332 193
= 1331 1
+ 2170 2170
+ 51 17
+ 2297 2297
= 2298 1
+ 51 2171
+ 17 2297
+ 51 2301
= 2302 216
refl 2300
law 2304
subst 2303 2171 2148 2181 2305
+ 2297 1
= 2307 2173
spec 2211 5 2212
spec 2308 2170 2309
subst 2299 2300 2149 2306 2310
+ 2170 6
+ 2297 168
= 2313 2307
= 168 1
= 1 2184
= 2184 1
+ 5 0
s 2318
+ 17 0
s 2320
= 2321 193
add0 5
law 2323
refl 2319
law 2325
subst 2322 2318 5 2324 2326
addS 5 0
law 2328
subst 2317 2319 6 2327 2329
refl 2182
law 2331
subst 2316 2182 6 2330 2332
subst 2315 2182 2170 2189 2333
refl 2312
law 2335
subst 2314 6 2170 2334 2336
+ 1 168
= 1331 2338
refl 2143
law 2340
subst 2339 6 2170 2334 2341
subst 2295 2312 2296 2337 2342
subst 2295 2296 2149 2311 2343
refl 2144
law 2345
subst 2294 2143 2149 2344 2346
subst 2147 2225 2153 2242 2347
subst 2147 2153 2150 2224 2348
subst 2147 2150 2146 2293 2349
subst 2142 2144 2146 2350 1027
mp 1622 2127 2351
intro 2352
subst 363 2144 2146 2350 1027
mp 1606 2353 2354
intro 2355
intro 2356
gen 2357
intro 2358
gen 2359
mp 1358 1600 2360
intro 2361
intro 2362
intro 2363
gen 2364
gen 2365
gen 2366
gen 2367
mp 1014 1330 2368
intro 2369
imp 724 89
imp 729 89
= 2 127
imp 2373 89
all 2374
imp 2375 89
= 128 0
imp 2377 89
all 2378
imp 2379 89
= 1399 5
imp 2381 89
all 2382
imp 2383 89
= 8 364
imp 2385 89
all 2386
imp 2387 89
= 127 1
imp 2388 2389
imp 2384 2390
spec 214 112 1027
spec 2391 0 2392
= 562 51
imp 2394 89
all 2395
imp 2396 89
+ 563 1
= 2398 6
imp 2399 89
all 2400
imp 2401 89
imp 2402 2384
spec 252 112 1027
spec 2403 0 2404
= 128 51
imp 2406 89
all 2407
imp 2408 89
imp 2389 89
= 2398 5
imp 2411 89
all 2412
imp 2413 89
imp 2410 2414
imp 2384 2415
spec 210 112 1027
spec 2416 51 2417
= 562 717
imp 2419 89
all 2420
imp 2421 89
spec 2403 51 2404
spec 2416 717 2417
mp 721 2424 1027
mp 2372 2425 1027
mp 2422 2423 2426
mp 2409 2418 2427
mp 723 2428 1027
mp 2397 2405 2429
mp 2380 2393 2430
spec 97 112 1027
mp 2376 2431 2432
mp 724 1027 2433
intro 2434
dne 2435
mp 973 1027 2436
intro 2437
mp 734 1027 1027
intro 2439
intro 2440
mp 736 1027 2441
intro 2442
dne 2443
mp 731 1027 1027
intro 2445
intro 2446
mp 733 2444 2447
intro 2448
dne 2449
mp 729 2450 1027
mp 746 1027 1027
intro 2452
intro 2453
mp 748 1027 2454
intro 2455
dne 2456
mp 743 1027 1027
intro 2458
intro 2459
mp 745 2457 2460
intro 2461
dne 2462
mp 729 2463 1027
subst 104 5 17 2451 2464
subst 104 17 112 1027 2465
mp 973 1027 2466
intro 2467
mp 2372 2438 2468
intro 2469
dne 2470
mp 973 1027 2471
intro 2472
refl 112
law 2474
subst 1382 112 51 1027 2475
mp 741 1027 1027
intro 2477
intro 2478
mp 745 2457 2479
intro 2480
dne 2481
mp 722 2482 1027
subst 104 51 112 2476 2483
mp 973 1027 2484
intro 2485
mp 723 2473 2486
intro 2487
dne 2488
mp 973 1027 2489
intro 2490
+ 5 17
= 8 2492
+ 1 112
= 13 2494
imp 2495 1731
spec 46 1 1027
spec 45 17 2497
spec 2496 5 2498
= 18 1
= 717 1
= 113 2494
spec 15 17 1027
spec 2502 5 2503
+ 112 17
= 1 2505
mp 726 1027 1027
intro 2507
intro 2508
mp 736 1027 2509
intro 2510
dne 2511
mp 724 2512 1027
refl 18
law 2514
subst 2506 18 717 2513 2515
subst 2501 18 2492 2504 2516
mp 739 1027 1027
intro 2518
intro 2519
mp 748 1027 2520
intro 2521
dne 2522
mp 724 2523 1027
subst 2500 717 2492 2517 2524
mp 2493 2499 2525
subst 104 17 112 1027 2526
mp 973 1027 2527
intro 2528
mp 2371 2491 2529
intro 2530
dne 2531
intro 2532
intro 2533
intro 2534
intro 2535
gen 2536
gen 2537
gen 2538
gen 2539
mp 981 2370 2540
intro 2541
imp 955 89
imp 727 89
imp 960 89
= 2 17
imp 2546 89
all 2547
imp 2548 89
= 25 0
imp 2550 89
all 2551
imp 2552 89
imp 264 1700
imp 121 2554
spec 214 5 1027
spec 2555 0 2556
= 169 51
imp 2558 89
all 2559
imp 2560 89
= 665 6
imp 2562 89
all 2563
imp 2564 89
imp 2565 121
spec 252 5 1027
spec 2566 0 2567
= 25 51
imp 2569 89
all 2570
imp 2571 89
imp 1700 89
= 665 5
imp 2574 89
all 2575
imp 2576 89
imp 2573 2577
imp 121 2578
spec 210 5 1027
spec 2579 51 2580
= 169 717
imp 2582 89
all 2583
imp 2584 89
spec 2566 51 2567
spec 2579 717 2580
mp 954 2587 1027
mp 2545 2588 1027
mp 2585 2586 2589
mp 2572 2581 2590
mp 2544 2591 1027
mp 2561 2568 2592
mp 2553 2557 2593
spec 97 5 1027
mp 2549 2594 2595
mp 955 1027 2596
intro 2597
dne 2598
mp 742 1027 2599
intro 2600
refl 5
law 2602
subst 750 5 717 1027 2603
mp 964 1027 1027
intro 2605
intro 2606
mp 966 1027 2607
intro 2608
dne 2609
mp 961 1027 1027
intro 2611
intro 2612
mp 963 2610 2613
intro 2614
dne 2615
mp 960 2616 1027
subst 104 717 5 2604 2617
mp 742 1027 2618
intro 2619
mp 2545 2601 2620
intro 2621
dne 2622
mp 742 1027 2623
intro 2624
subst 750 5 51 1027 2603
mp 959 1027 1027
intro 2627
intro 2628
mp 963 2610 2629
intro 2630
dne 2631
mp 727 2632 1027
subst 104 51 5 2626 2633
mp 742 1027 2634
intro 2635
mp 2544 2625 2636
intro 2637
dne 2638
mp 742 1027 2639
intro 2640
subst 750 5 0 1027 2603
+ 717 0
= 956 2643
+ 1 0
= 13 2645
imp 2646 955
spec 45 0 2497
spec 2647 717 2648
+ 717 5
= 2650 1
+ 51 51
= 1 2643
= 2643 1
+ 2652 0
add0 2652
law 2656
= 2643 2645
= 1 2652
= 2652 1
+ 51 0
s 2661
= 2662 193
add0 51
law 2664
refl 2662
law 2666
subst 2663 2661 51 2665 2667
addS 51 0
law 2669
subst 2660 2662 717 2668 2670
refl 2652
law 2672
subst 2659 2652 717 2671 2673
refl 2643
law 2675
subst 2658 717 2652 2674 2676
subst 2654 2655 2652 2657 2677
subst 2653 2643 2652 2678 2676
subst 2501 2652 2643 2679 2674
mp 958 1027 1027
intro 2681
intro 2682
mp 966 1027 2683
intro 2684
dne 2685
mp 955 2686 1027
subst 2651 717 2643 2680 2687
mp 2644 2649 2688
subst 104 0 5 2642 2689
mp 742 1027 2690
intro 2691
mp 2543 2641 2692
intro 2693
dne 2694
intro 2695
intro 2696
gen 2697
gen 2698
mp 971 2542 2699
intro 2700
= 17 717
* 1038 5
s 2703
= 665 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 112
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
+ 1037 1
= 2718 364
imp 2719 89
all 2720
imp 2721 89
+ 1060 1
= 2723 512
imp 2724 89
all 2725
imp 2726 89
* 1061 17
s 2728
= 7 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 5
= 112 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
imp 2742 849
imp 2727 2743
= 828 519
imp 2745 89
all 2746
imp 2747 89
* 833 112
s 2749
= 7 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 5
= 127 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 849
imp 2748 2764
all 2765
imp 1406 89
imp 811 89
imp 1137 853
imp 775 2769
imp 2768 2770
imp 1118 2771
imp 1554 89
= 512 841
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 839 2778
imp 2779 89
imp 2780 849
imp 832 2781
all 2782
all 2783
imp 1190 2784
imp 1157 2785
imp 2773 2786
imp 1150 2787
all 2788
imp 900 89
imp 1230 853
imp 775 2791
imp 2790 2792
imp 1211 2793
all 2794
all 2795
spec 860 364 1027
spec 2796 5 2797
spec 2789 1 2798
spec 2772 127 2799
mp 1113 2800 1027
mp 2767 2801 1027
mp 878 2802 1027
mp 915 2803 1027
spec 2766 112 2804
spec 2744 17 2805
subst 1253 127 1254 1027 1256
mp 2722 2806 2807
subst 1273 127 1254 1027 1027
mp 2717 2808 2809
intro 2810
mp 930 2811 1282
intro 2812
mp 915 2813 1290
intro 2814
mp 933 2815 1298
intro 2816
mp 878 2817 1306
intro 2818
mp 936 2819 1027
mp 2702 1027 2820
intro 2821
gen 2822
mp 938 1027 2823
intro 2824
dne 2825
mp 960 1027 2826
intro 2827
gen 2828
mp 941 1027 2829
intro 2830
dne 2831
intro 2832
intro 2833
intro 2834
intro 2835
gen 2836
gen 2837
gen 2838
gen 2839
mp 950 2701 2840
intro 2841
+ 1331 1
= 2843 112
imp 2844 89
all 2845
imp 2846 89
* 1332 127
s 2848
= 7 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 5
= 364 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
imp 2862 849
imp 2847 2863
all 2864
imp 852 2865
all 2866
+ 1359 1
= 2868 17
imp 2869 89
all 2870
imp 2871 89
* 1360 112
s 2873
= 7 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 5
= 127 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 849
imp 2872 2888
all 2889
ind 852
= 7 1437
imp 2892 89
all 2893
imp 2894 89
+ 1442 5
= 127 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
= 169 1452
imp 2904 89
all 2905
imp 2906 89
+ 1457 17
= 364 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
= 7 1452
imp 2916 89
all 2917
imp 2918 89
+ 1457 5
= 364 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2919 2925
imp 2926 89
imp 2927 104
imp 2915 2928
= 7 1485
imp 2930 89
all 2931
imp 2932 89
+ 1490 5
= 512 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 2941 104
imp 1498 2942
all 2943
= 7 1523
imp 2945 89
all 2946
imp 2947 89
+ 1528 5
= 519 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2948 2954
imp 2955 89
imp 2956 104
imp 1536 2957
all 2958
all 2959
= 690 462
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 460 2965
imp 2966 89
= 690 617
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 616 2972
imp 2973 89
imp 2974 104
imp 2967 2975
all 2976
all 2977
all 2978
spec 630 112 1027
spec 2979 17 2980
spec 2960 0 2981
spec 2944 1 2982
spec 2929 717 2983
subst 1593 1359 0 1574 1027
mp 2903 2984 2985
mp 1450 2986 1027
intro 2987
intro 2988
gen 2989
mp 2890 2891 2990
+ 987 1
= 2992 112
imp 2993 89
all 2994
imp 2995 89
* 1601 127
s 2997
= 7 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 5
= 364 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
* 1255 364
s 3012
= 7 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 5
= 512 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 89
all 3027
spec 1643 862 1656
= 7 1923
imp 3030 89
all 3031
imp 3032 89
+ 1928 5
= 519 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
all 3042
spec 1679 833 1692
= 112 1
imp 909 750
imp 1717 3046
imp 2790 3047
imp 1211 3048
imp 1122 89
imp 1131 973
imp 1738 3051
imp 3050 3052
imp 1726 3053
all 3054
imp 1175 89
imp 1184 750
imp 1758 3057
imp 3056 3058
imp 1748 3059
all 3060
all 3061
spec 757 519 1027
spec 3062 5 3063
spec 3055 1 3064
spec 3049 17 3065
mp 1150 3066 1027
mp 2773 3067 1027
mp 1563 3068 1027
mp 1707 3069 1027
subst 3045 5 717 1027 3070
intro 3071
= 665 1661
imp 3073 89
all 3074
imp 3075 89
+ 1666 112
= 519 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3076 3082
imp 3083 89
= 169 1948
imp 3085 89
all 3086
imp 3087 89
+ 1953 17
= 690 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
imp 1973 909
imp 3096 3097
imp 1946 3098
spec 2020 1 2021
spec 3099 17 3100
mp 1941 3101 1027
mp 3041 3102 1027
mp 3084 3103 1027
mp 1707 3072 3104
intro 3105
* 1038 512
s 3107
= 169 3108
imp 3109 89
all 3110
imp 3111 89
* 1 3108
+ 3113 17
= 519 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3112 3119
imp 3120 89
* 1061 519
s 3122
= 665 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 112
= 690 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
imp 2076 1981
imp 3136 3137
imp 1066 3138
= 2094 519
imp 3140 89
all 3141
imp 3142 89
* 1836 690
s 3144
= 169 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 17
= 1119 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
= 7 1991
imp 3159 89
all 3160
imp 3161 89
+ 1996 5
= 1119 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 1131
imp 3158 3171
imp 3143 3172
all 3173
spec 1913 1254 1027
spec 3174 5 3175
spec 3139 1 3176
mp 1941 2110 1027
mp 1059 3177 3178
mp 3121 3179 1027
mp 3041 3180 1027
mp 1563 3106 3181
intro 3182
= 7 3123
imp 3184 89
all 3185
imp 3186 89
+ 3128 5
= 690 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
imp 3195 849
imp 2727 3196
spec 3197 5 1027
= 2718 1038
imp 3199 89
all 3200
imp 3201 89
= 2723 1061
imp 3203 89
all 3204
imp 3205 89
= 2723 5
imp 3207 89
all 3208
imp 3209 89
imp 2091 3210
imp 3206 3211
+ 1835 1
= 3213 17
imp 3214 89
all 3215
imp 3216 89
= 3213 5
imp 3218 89
all 3219
imp 3220 89
imp 108 3221
imp 3217 3222
all 3223
spec 125 1254 1027
spec 3224 1255 3225
spec 3212 127 3226
spec 102 1254 1027
mp 3202 3227 3228
mp 1059 3229 3178
mp 2722 3198 3230
mp 3121 3231 1027
mp 960 3183 3232
mp 2702 1027 3233
intro 3234
gen 3235
mp 3043 3044 3236
intro 3237
dne 3238
mp 960 1027 3239
intro 3240
gen 3241
mp 3028 3029 3242
intro 3243
dne 3244
intro 3245
= 1 987
subst 3247 2145 2149 2287 2284
subst 2295 2149 2145 3248 2344
subst 2142 2143 2145 3249 1027
mp 3011 3246 3250
intro 3251
subst 363 2143 2145 3249 1027
mp 2996 3252 3253
intro 3254
intro 3255
gen 3256
intro 3257
gen 3258
mp 2867 2991 3259
intro 3260
intro 3261
intro 3262
intro 3263
gen 3264
gen 3265
gen 3266
gen 3267
mp 861 2842 3268
intro 3269
mp 750 1027 2436
intro 3271
mp 750 1027 2465
intro 3273
mp 2372 3272 3274
intro 3275
dne 3276
mp 750 1027 3277
intro 3278
mp 722 1027 1027
intro 3280
dne 3281
mp 750 1027 3282
intro 3283
mp 723 3279 3284
intro 3285
dne 3286
mp 750 1027 3287
intro 3288
mp 750 1027 2526
intro 3290
mp 2371 3289 3291
intro 3292
dne 3293
intro 3294
intro 3295
intro 3296
intro 3297
gen 3298
gen 3299
gen 3300
gen 3301
mp 758 3270 3302
intro 3303
imp 363 268
imp 229 3305
all 3306
+ 364 17
+ 3308 1
= 3309 5
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
imp 3316 89
imp 229 3317
imp 3318 89
imp 3319 89
all 3320
+ 512 112
+ 3322 1
= 3323 5
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 271 3328
imp 3329 89
imp 3330 89
imp 229 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
spec 281 113 1027
spec 3336 5 3337
= 562 917
imp 3339 89
all 3340
imp 3341 89
+ 922 127
= 17 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3342 3348
imp 3349 89
= 169 519
imp 3351 89
all 3352
imp 3353 89
* 168 690
s 3355
= 7 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 5
= 1119 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
imp 3369 325
imp 3354 3370
all 3371
all 3372
imp 3373 89
imp 3350 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 699 650
imp 683 3383
all 3384
all 3385
imp 3386 89
all 3387
imp 2388 268
imp 229 3389
all 3390
= 1109 5
imp 3392 89
all 3393
imp 3394 89
imp 3369 650
imp 3354 3396
all 3397
all 3398
imp 3399 89
all 3400
imp 3401 89
imp 3395 3402
imp 3391 3403
imp 229 3404
= 1114 5
imp 3406 89
all 3407
imp 3408 89
* 168 1119
s 3410
= 7 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 5
= 1172 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
imp 3424 650
imp 511 3425
all 3426
all 3427
imp 3428 89
all 3429
imp 3430 89
imp 3409 3431
imp 271 3432
imp 229 3433
all 3434
= 1146 5
imp 3436 89
all 3437
imp 3438 89
= 1212 521
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 518 3444
imp 3445 89
imp 3446 650
imp 511 3447
all 3448
all 3449
imp 3450 89
all 3451
imp 3452 89
imp 3439 3453
imp 271 3454
imp 229 3455
all 3456
all 3457
spec 663 127 1027
spec 3458 112 3459
spec 3435 17 3460
spec 3405 1 3461
mp 229 3462 1027
mp 3307 3463 1027
= 1399 3308
imp 3465 89
all 3466
imp 3467 89
= 1109 3322
imp 3469 89
all 3470
imp 3471 89
imp 3327 3395
imp 3472 3473
= 1114 17
imp 3475 89
all 3476
imp 3477 89
imp 108 3409
imp 3478 3479
all 3480
+ 127 5
spec 125 127 1027
spec 3481 3482 3483
spec 3474 1 3484
= 3482 3482
spec 3466 5 1027
refl 3482
law 3488
mp 3486 3487 3489
intro 3490
mp 3468 3485 3491
mp 3313 3492 1027
mp 2384 3464 3493
s 512
* 3495 5
s 3496
= 2398 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 364
= 17 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
= 169 690
imp 3511 89
all 3512
imp 3513 89
imp 3424 325
imp 3514 3515
all 3516
all 3517
imp 3518 89
imp 3510 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
* 563 112
s 3528
= 562 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 127
= 5 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
= 7 381
imp 3543 89
all 3544
imp 3545 89
* 1 381
+ 3547 5
= 127 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
= 112 3548
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3546 3560
imp 3561 89
imp 3555 3562
imp 3354 3563
all 3564
all 3565
imp 3566 89
imp 3542 3567
imp 3568 89
imp 3569 89
all 3570
imp 2388 416
imp 229 3572
all 3573
imp 1253 497
imp 229 3575
all 3576
* 3495 127
s 3578
= 169 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 17
= 5 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
= 364 521
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 518 3597
imp 3598 89
imp 3599 535
imp 3514 3600
all 3601
all 3602
imp 3603 89
imp 3592 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 264 3609
imp 3577 3610
imp 493 3611
imp 264 368
imp 229 3613
all 3614
= 5 785
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 783 3620
imp 3621 89
= 512 692
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 689 3627
imp 3628 89
= 112 692
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 689 3634
imp 3635 89
imp 3629 3636
imp 511 3637
all 3638
all 3639
imp 3640 89
imp 3622 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 363 3646
imp 3615 3647
imp 359 3648
all 3649
spec 551 1 1027
spec 550 5 3651
spec 3650 112 3652
spec 3612 17 3653
mp 225 3654 1027
mp 3574 3655 1027
= 3323 17
imp 3657 89
all 3658
imp 3659 89
= 113 3322
imp 3661 89
all 3662
imp 3663 89
+ 519 127
= 128 3665
imp 3666 89
all 3667
imp 3668 89
+ 3665 1
= 3670 5
imp 3671 89
all 3672
imp 3673 89
imp 3674 635
imp 3669 3675
= 1399 17
imp 3677 89
all 3678
imp 3679 89
imp 108 2384
imp 3680 3681
all 3682
spec 125 17 1027
spec 3683 3308 3684
spec 3676 5 3685
+ 17 364
= 3687 3308
spec 3662 364 1027
spec 2502 364 2503
mp 3688 3689 3690
intro 3691
mp 3664 3686 3692
mp 3660 3693 1027
mp 117 3656 3694
+ 3495 1
s 519
* 3697 5
s 3698
= 3696 3699
imp 3700 89
all 3701
imp 3702 89
* 1 3699
+ 3704 512
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3703 3710
imp 3711 89
= 169 1119
imp 3713 89
all 3714
imp 3715 89
* 168 1172
s 3717
= 7 3718
imp 3719 89
all 3720
imp 3721 89
* 1 3718
+ 3723 5
= 1212 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3722 3729
imp 3730 89
imp 3731 325
imp 3716 3732
all 3733
all 3734
imp 3735 89
imp 3712 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
spec 3742 1 1027
imp 3369 3562
imp 3354 3746
all 3747
all 3748
imp 3749 89
imp 3542 3750
imp 3751 89
spec 3522 17 1027
mp 3542 1027 1027
= 364 2949
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 2948 3759
imp 3760 89
= 127 2949
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 2948 3766
imp 3767 89
imp 3761 3768
imp 882 3769
= 364 692
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 689 3775
imp 3776 89
imp 3629 3777
imp 3716 3778
all 3779
spec 3780 5 1027
spec 3770 1 3781
mp 3354 3782 1027
= 7 1880
imp 3784 89
all 3785
imp 3786 89
+ 1885 5
= 1172 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3787 3793
imp 3794 89
imp 3795 3761
imp 882 3796
imp 3731 3629
imp 3716 3798
all 3799
spec 3800 5 1027
spec 3797 1 3801
mp 3354 3802 1027
mp 3369 3803 1027
mp 3555 3783 3804
intro 3805
intro 3806
gen 3807
gen 3808
mp 3749 3754 3809
intro 3810
mp 3752 3753 3811
intro 3812
mp 3524 3745 3813
intro 3814
intro 3815
mp 3566 1027 1027
intro 3817
intro 3818
mp 3568 1027 3819
intro 3820
dne 3821
mp 3566 3816 3822
intro 3823
intro 3754
intro 3825
mp 3568 1027 3826
intro 3827
dne 3828
mp 3542 3824 3829
intro 3830
mp 3569 3831 1027
mp 3744 1027 3832
intro 3833
gen 3834
mp 3571 3695 3835
intro 3836
dne 3837
mp 3527 1027 3838
intro 3839
gen 3840
mp 3388 3494 3841
intro 3842
dne 3843
intro 3844
mp 3313 1027 1027
intro 3846
intro 3847
mp 3315 1027 3848
intro 3849
dne 3850
mp 3313 3845 3851
intro 3852
mp 3307 1027 1027
intro 3854
intro 3855
mp 3315 1027 3856
intro 3857
dne 3858
mp 3307 3853 3859
intro 3860
mp 3316 1027 1027
intro 3862
intro 3863
mp 3318 1027 3864
intro 3865
dne 3866
mp 3316 3861 3867
intro 3868
mp 229 1027 1027
intro 3870
intro 3871
mp 3318 1027 3872
intro 3873
dne 3874
mp 229 3869 3875
intro 3876
mp 3319 3877 1027
mp 3382 1027 3878
intro 3879
gen 3880
mp 3321 3338 3881
intro 3882
dne 3883
gen 3884
gen 3885
gen 3886
gen 3887
mp 716 3304 3888
intro 3889
= 169 127
imp 3891 89
all 3892
imp 3893 89
imp 699 3562
imp 3894 3895
all 3896
all 3897
imp 3898 89
all 3899
imp 3900 89
imp 264 3901
all 3902
= 25 17
imp 3904 89
all 3905
imp 3906 89
spec 3902 5 1027
spec 92 5 1027
mp 3907 3908 3909
intro 3910
= 169 561
imp 3912 89
all 3913
imp 3914 89
imp 3915 3895
all 3916
all 3917
imp 3918 89
all 3919
imp 3920 89
imp 423 3921
imp 3902 3922
all 3923
= 169 0
imp 3925 89
all 3926
imp 3927 89
imp 3928 651
all 3929
all 3930
imp 3931 89
all 3932
imp 3933 89
imp 2549 3934
ind 3902
= 512 3548
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3546 3941
imp 3942 89
= 0 318
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 307 3948
imp 3949 89
imp 3943 3950
imp 3928 3951
all 3952
all 3953
spec 3932 0 1027
= 169 17
imp 3956 89
all 3957
imp 3958 89
spec 181 5 1027
= 665 0
imp 3961 89
all 3962
imp 3963 89
imp 97 2577
imp 3964 3965
= 562 17
imp 3967 89
all 3968
imp 3969 89
= 562 5
imp 3971 89
all 3972
imp 3973 89
imp 108 3974
imp 3970 3975
all 3976
spec 125 6 1027
spec 3977 0 3978
spec 3966 5 3979
mp 3928 3980 1027
mp 2549 3981 2595
mp 3959 3960 3982
intro 3983
dne 3984
intro 3985
intro 3986
gen 3987
gen 3988
mp 3954 3955 3989
intro 3990
intro 3991
mp 3935 3936 3992
mp 264 1027 1027
= 169 563
imp 3995 89
all 3996
imp 3997 89
imp 3369 535
imp 3998 3999
all 4000
all 4001
imp 4002 89
all 4003
imp 4004 89
imp 2956 89
all 4006
spec 1679 5 1692
= 169 3495
imp 4009 89
all 4010
imp 4011 89
imp 3424 3636
imp 4012 4013
all 4014
all 4015
imp 4016 89
all 4017
imp 4018 89
* 561 364
s 4020
= 169 4021
imp 4022 89
all 4023
imp 4024 89
* 1 4021
+ 4026 17
= 5 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
imp 3777 3636
imp 683 4035
all 4036
all 4037
imp 4038 89
imp 4034 4039
imp 4040 89
imp 4041 89
all 4042
= 216 364
imp 4044 89
all 4045
imp 4046 89
= 59 512
imp 4048 89
all 4049
imp 4050 89
imp 2388 4051
imp 229 4052
all 4053
* 563 512
s 4055
= 169 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 17
= 5 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
= 512 3362
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 3360 4074
imp 4075 89
= 112 3362
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 3360 4081
imp 4082 89
imp 4076 4083
imp 3354 4084
all 4085
all 4086
imp 4087 89
imp 4069 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 2388 4093
imp 4054 4094
imp 4047 4095
= 216 512
imp 4097 89
all 4098
imp 4099 89
= 59 519
imp 4101 89
all 4102
imp 4103 89
imp 264 4104
imp 229 4105
all 4106
* 283 519
s 4108
= 169 4109
imp 4110 89
all 4111
imp 4112 89
* 1 4109
+ 4114 17
= 5 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4113 4120
imp 4121 89
= 519 3417
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 3415 4127
imp 4128 89
= 112 3417
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 3415 4134
imp 4135 89
imp 4129 4136
imp 511 4137
all 4138
all 4139
imp 4140 89
imp 4122 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 1253 4146
imp 4107 4147
imp 4100 4148
all 4149
= 690 521
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 518 4155
imp 4156 89
imp 4157 535
imp 511 4158
all 4159
all 4160
imp 4161 89
imp 507 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 264 4167
imp 500 4168
imp 493 4169
all 4170
all 4171
spec 551 5 1027
spec 4172 112 4173
spec 4150 17 4174
spec 4096 1 4175
mp 359 4176 1027
= 8 519
imp 4178 89
all 4179
imp 4180 89
imp 4181 4051
imp 229 4182
spec 4183 1 1027
mp 229 4184 1027
= 128 512
imp 4186 89
all 4187
imp 4188 89
= 25 364
imp 4190 89
all 4191
imp 4192 89
imp 2384 108
imp 4193 4194
spec 125 1 1027
spec 124 112 4196
spec 4195 364 4197
mp 363 4198 1027
mp 4189 4199 1027
mp 1253 4185 4200
intro 4201
intro 4202
gen 4203
mp 371 4177 4204
= 1114 127
imp 4206 89
all 4207
imp 4208 89
= 25 690
imp 4210 89
all 4211
imp 4212 89
imp 3439 108
imp 4213 4214
spec 124 512 4196
spec 4215 112 4216
* 561 519
s 4218
= 7 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 5
= 690 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
= 8 690
imp 4233 89
all 4234
imp 4235 89
imp 4232 4236
= 8 1119
imp 4238 89
all 4239
imp 4240 89
imp 3369 4241
all 4242
= 1172 318
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 307 4248
imp 4249 89
= 8 1172
imp 4251 89
all 4252
imp 4253 89
imp 4250 4254
all 4255
all 4256
spec 556 512 1027
spec 4257 364 4258
spec 4243 17 4259
spec 4237 1 4260
mp 2956 4261 1027
mp 4181 4217 4262
mp 4209 4263 1027
mp 363 4205 4264
= 169 3697
imp 4266 89
all 4267
imp 4268 89
imp 3731 4083
imp 4269 4270
all 4271
all 4272
imp 4273 89
all 4274
imp 4275 89
spec 4274 1 1027
= 5 364
imp 4278 89
= 665 519
imp 4280 89
all 4281
imp 4282 89
* 283 690
s 4284
= 7 4285
imp 4286 89
all 4287
imp 4288 89
* 1 4285
+ 4290 5
= 512 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4289 4296
imp 4297 89
= 127 4291
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4289 4303
imp 4304 89
imp 4298 4305
imp 4283 4306
= 364 3417
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 3415 4312
imp 4313 89
imp 4129 4314
imp 3514 4315
all 4316
spec 4317 5 1027
spec 4307 1 4318
mp 683 4319 1027
* 283 1172
s 4321
= 7 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 5
= 1212 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4335 4298
imp 4283 4336
* 168 1212
s 4338
= 7 4339
imp 4340 89
all 4341
imp 4342 89
v n12
* 1 4339
+ 4345 5
= 4344 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4343 4351
imp 4352 89
imp 4353 4129
imp 3514 4354
all 4355
spec 4356 5 1027
spec 4337 1 4357
mp 683 4358 1027
mp 3424 4359 1027
mp 3777 4320 4360
intro 4361
= 25 512
imp 4363 89
all 4364
imp 4365 89
spec 2579 364 2580
spec 2566 364 2567
mp 4012 4368 1027
mp 4366 4367 4369
mp 4279 4370 1027
mp 683 4362 4371
mp 3636 1027 4372
intro 4373
* 6 690
s 4375
= 169 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 17
= 127 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
subst 750 5 364 1027 2603
* 3495 1119
s 4391
= 7 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 5
= 1172 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
* 3697 690
s 4406
= 7 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 5
= 127 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
= 562 4392
imp 4421 89
all 4422
imp 4423 89
+ 4397 127
= 1172 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
* 3697 1172
s 4433
= 2398 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 364
= 1212 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
= 7 4434
imp 4448 89
all 4449
imp 4450 89
+ 4439 5
= 1212 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 2389
imp 4447 4460
s 690
* 4462 1212
s 4463
= 169 4464
imp 4465 89
all 4466
imp 4467 89
* 1 4464
+ 4469 17
= 4344 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4468 4475
imp 4476 89
= 7 4464
imp 4478 89
all 4479
imp 4480 89
+ 4469 5
= 4344 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4481 4487
imp 4488 89
imp 4489 104
imp 4477 4490
all 4491
* 283 4344
s 4493
= 169 4494
imp 4495 89
all 4496
imp 4497 89
v n13
* 1 4494
+ 4500 17
= 4499 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4498 4506
imp 4507 89
= 7 4494
imp 4509 89
all 4510
imp 4511 89
+ 4500 5
= 4499 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
imp 4520 104
imp 4508 4521
all 4522
all 4523
v n14
= 4525 462
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 460 4530
imp 4531 89
= 4525 617
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 616 4537
imp 4538 89
imp 4539 104
imp 4532 4540
all 4541
all 4542
all 4543
spec 630 1119 1027
spec 4544 690 4545
spec 4524 364 4546
spec 4492 112 4547
spec 4461 1 4548
mp 4432 4549 1027
mp 4405 4550 1027
subst 4420 112 1 4551 1027
intro 4552
* 6 1172
s 4554
= 169 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 17
= 1212 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
refl 364
law 4569
subst 1083 364 5 4390 4570
subst 4568 5 364 4571 1027
mp 4405 4553 4572
subst 4389 364 5 4390 4573
mp 3636 1027 4574
intro 4575
mp 4279 4374 4576
intro 4577
dne 4578
intro 4579
intro 4580
gen 4581
gen 4582
mp 4016 4277 4583
intro 4584
intro 4585
mp 4038 1027 1027
intro 4587
intro 4588
mp 4040 1027 4589
intro 4590
dne 4591
mp 4038 4586 4592
intro 4593
mp 4034 1027 1027
intro 4595
intro 4596
mp 4040 1027 4597
intro 4598
dne 4599
mp 4034 4594 4600
intro 4601
mp 4041 4602 1027
mp 4276 1027 4603
intro 4604
gen 4605
mp 4043 4265 4606
intro 4607
dne 4608
mp 4019 1027 4609
intro 4610
gen 4611
mp 4007 4008 4612
intro 4613
dne 4614
mp 4005 1027 4615
intro 4616
gen 4617
mp 3900 3994 4618
intro 4619
dne 4620
intro 4621
= 25 168
imp 4623 89
all 4624
imp 4625 89
imp 186 108
imp 4626 4627
spec 124 193 4196
spec 4628 17 4629
spec 102 1 1027
mp 102 4630 4631
mp 423 4632 1027
mp 264 4622 4633
intro 4634
intro 4635
gen 4636
mp 3924 3993 4637
mp 3903 3911 4638
intro 4639
intro 4640
intro 4641
gen 4642
gen 4643
gen 4644
gen 4645
mp 664 3890 4646
intro 4647
+ 470 5
= 4649 364
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 616 4654
imp 4655 89
+ 470 17
= 4657 364
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 460 4662
imp 4663 89
= 665 4021
imp 4665 89
all 4666
imp 4667 89
* 4021 1
+ 4669 112
= 4670 512
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 7 4021
imp 4678 89
all 4679
imp 4680 89
+ 4669 5
= 4682 512
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 1700
imp 4677 4690
* 4056 1
+ 4692 17
= 4693 519
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4060 4698
imp 4699 89
= 7 4056
imp 4701 89
all 4702
imp 4703 89
+ 4692 5
= 4705 519
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 104
imp 4700 4713
all 4714
= 587 690
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 586 4720
imp 4721 89
= 289 690
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 287 4727
imp 4728 89
imp 4729 104
imp 4722 4730
all 4731
all 4732
spec 606 127 1027
spec 4733 302 4734
spec 4715 5 4735
spec 4691 1 4736
+ 4026 5
= 512 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4681 4743
imp 4744 89
imp 4745 4689
* 514 1
+ 4747 5
= 4748 519
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 518 4753
imp 4754 89
imp 528 4755
all 4756
= 309 690
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 307 4762
imp 4763 89
imp 1650 4764
all 4765
all 4766
spec 611 127 1027
spec 4767 112 4768
spec 4757 17 4769
spec 4746 5 4770
mp 469 4771 1027
mp 4664 4737 4772
spec 4746 1 4770
mp 624 4774 1027
mp 4656 4773 4775
intro 4776
intro 4777
gen 4778
gen 4779
gen 4780
gen 4781
gen 4782
mp 631 4648 4783
intro 4784
mp 307 1027 1027
intro 4786
intro 4787
mp 324 1027 4788
intro 4789
dne 4790
mp 307 1027 4791
mp 322 1027 1027
intro 4793
intro 4794
mp 324 1027 4795
intro 4796
dne 4797
spec 4659 1 1027
* 428 5
+ 4800 17
= 4801 1
refl 127
law 4803
subst 1003 127 318 1027 4804
= 4801 42
= 470 461
spec 66 303 1027
spec 4807 1 4808
refl 309
law 4810
subst 4806 308 317 4809 4811
subst 4802 318 127 4805 4812
mp 310 4799 4813
intro 4814
mp 4661 1027 4815
intro 4816
gen 4817
mp 321 4798 4818
intro 4819
dne 4820
mp 313 4792 4821
intro 4822
intro 4823
gen 4824
gen 4825
gen 4826
gen 4827
mp 612 4785 4828
intro 4829
imp 573 89
all 4831
= 112 17
+ 568 17
= 569 4834
+ 1 127
= 4836 2494
= 127 112
imp 4837 4838
+ 1 364
= 4840 13
= 364 5
imp 4841 4842
all 4843
spec 46 112 1027
spec 4844 17 4845
spec 4839 568 4846
* 563 17
+ 4848 127
= 4849 1
= 512 1
* 563 1
+ 4852 112
+ 4848 112
= 4853 4854
spec 2555 1 2556
= 665 563
imp 4857 89
all 4858
imp 4859 89
= 562 3495
imp 4861 89
all 4862
imp 4863 89
+ 916 112
= 4865 512
+ 4852 127
= 4867 512
imp 4868 204
imp 4866 4869
imp 4864 4870
= 2398 3697
imp 4872 89
all 4873
imp 4874 89
+ 3496 127
= 4876 519
* 3495 1
+ 4878 364
= 4879 519
imp 4880 204
imp 4877 4881
imp 4875 4882
all 4883
= 3696 4462
imp 4885 89
all 4886
imp 4887 89
+ 3698 364
= 4889 690
* 3697 1
+ 4891 17
= 4892 690
imp 4893 204
imp 4890 4894
imp 4888 4895
all 4896
all 4897
s 1119
= 562 4899
imp 4900 89
all 4901
imp 4902 89
* 4462 5
+ 4904 112
= 4905 1119
* 4462 1
+ 4907 17
= 4908 1119
imp 4909 204
imp 4906 4910
imp 4903 4911
all 4912
all 4913
all 4914
= 569 1172
= 572 1172
imp 4917 204
imp 4916 4918
imp 567 4919
all 4920
all 4921
all 4922
all 4923
spec 581 364 1027
spec 4924 127 4925
spec 4915 17 4926
spec 4898 112 4927
spec 4884 1 4928
spec 4871 5 4929
mp 4860 4930 1027
mp 573 4931 1027
mp 570 4932 1027
mp 108 4856 4933
= 2398 3495
imp 4935 89
all 4936
imp 4937 89
= 4849 512
= 4853 512
imp 4940 264
imp 4939 4941
imp 4938 4942
= 3696 3697
imp 4944 89
all 4945
imp 4946 89
+ 3496 364
= 4948 519
+ 4878 127
= 4950 519
imp 4951 204
imp 4949 4952
imp 4947 4953
all 4954
+ 3697 1
= 4956 4462
imp 4957 89
all 4958
imp 4959 89
+ 3698 512
= 4961 690
imp 4962 4894
imp 4960 4963
all 4964
all 4965
spec 4915 112 4926
spec 4966 17 4967
spec 4955 5 4968
spec 4943 1 4969
mp 567 4970 1027
mp 570 4971 1027
mp 573 4972 1027
mp 204 4934 4973
subst 750 5 1 4974 2603
refl 1
law 4976
subst 742 1 5 4975 4977
refl 4834
law 4979
subst 4855 5 1 4978 4980
= 1 4865
refl 572
law 4983
subst 4982 572 364 1027 4984
subst 4851 572 4834 4981 4985
subst 4850 364 4834 4986 1027
mp 4835 4847 4987
mp 4833 1027 4988
intro 4989
gen 4990
mp 4832 1027 4991
intro 4992
dne 4993
mp 37 1027 4994
intro 4995
gen 4996
mp 590 1027 4997
intro 4998
dne 4999
intro 5000
mp 598 1027 1027
intro 5002
intro 5003
mp 600 1027 5004
intro 5005
dne 5006
mp 598 5001 5007
intro 5008
mp 287 1027 1027
intro 5010
intro 5011
mp 600 1027 5012
intro 5013
dne 5014
mp 287 5009 5015
intro 5016
mp 601 5017 1027
intro 5018
mp 591 1027 1027
intro 5020
intro 5021
mp 593 1027 5022
intro 5023
dne 5024
mp 591 5019 5025
intro 5026
mp 586 1027 1027
intro 5028
intro 5029
mp 593 1027 5030
intro 5031
dne 5032
mp 586 5027 5033
intro 5034
mp 594 5035 1027
intro 5036
intro 5037
gen 5038
gen 5039
gen 5040
gen 5041
mp 607 4830 5042
intro 5043
s 4849
+ 5045 1
= 5046 4849
imp 5047 89
all 5048
imp 5049 89
spec 181 569 1027
+ 4865 1
= 5052 4849
imp 5053 89
all 5054
imp 5055 89
= 5046 4865
imp 5057 89
all 5058
imp 5059 89
* 3495 112
+ 5061 364
s 5062
+ 5063 1
* 3495 17
+ 5065 127
= 5064 5066
imp 5067 89
all 5068
imp 5069 89
+ 5066 1
= 5071 5
imp 5072 89
all 5073
imp 5074 89
= 5064 5
imp 5076 89
all 5077
imp 5078 89
imp 5075 5079
imp 5070 5080
* 3697 127
+ 5082 512
s 5083
+ 5084 1
= 5085 17
imp 5086 89
all 5087
imp 5088 89
= 5085 5
imp 5090 89
all 5091
imp 5092 89
imp 108 5093
imp 5089 5094
all 5095
s 569
spec 125 5097 1027
spec 5096 572 5098
spec 5081 569 5099
+ 4848 563
+ 5101 1
= 5102 4865
imp 5103 89
all 5104
imp 5105 89
= 5046 5101
imp 5107 89
all 5108
imp 5109 89
+ 5061 3495
= 5064 5111
imp 5112 89
all 5113
imp 5114 89
+ 5111 1
= 5116 5
imp 5117 89
all 5118
imp 5119 89
imp 5120 5079
imp 5115 5121
+ 568 561
spec 5096 5123 5098
spec 5122 572 5124
+ 4848 561
+ 5126 1
= 5127 5101
imp 5128 89
all 5129
imp 5130 89
= 5046 5126
imp 5132 89
all 5133
imp 5134 89
+ 5061 563
= 5064 5136
imp 5137 89
all 5138
imp 5139 89
+ 5136 1
= 5141 5
imp 5142 89
all 5143
imp 5144 89
imp 5145 5079
imp 5140 5146
+ 568 283
spec 5096 5148 5098
spec 5147 5123 5149
= 5097 5148
= 5045 1
imp 5152 5079
spec 110 5097 1027
spec 5153 5148 5154
= 1 5126
addS 568 112
law 5157
refl 5148
law 5159
subst 5156 5148 5097 5158 5160
mp 5151 5155 5161
mp 5135 5150 5162
+ 4848 1
= 5164 4848
imp 5165 89
all 5166
imp 5167 89
+ 5061 1
= 5169 5061
imp 5170 89
all 5171
imp 5172 89
+ 5061 5
= 5141 5174
imp 5175 89
all 5176
imp 5177 89
imp 2414 5178
imp 5173 5179
+ 5082 1
= 5181 5082
imp 5182 89
all 5183
imp 5184 89
+ 5082 17
+ 5186 1
+ 5082 5
= 5187 5188
imp 5189 89
all 5190
imp 5191 89
imp 108 5192
imp 5185 5193
all 5194
* 4462 364
+ 5196 1
= 5197 112
imp 5198 89
all 5199
imp 5200 89
+ 5196 17
+ 5202 1
= 5203 135
imp 5204 89
all 5205
imp 5206 89
imp 108 5207
imp 5201 5208
all 5209
all 5210
spec 144 568 1027
spec 5211 568 5212
spec 5195 283 5213
spec 5180 561 5214
spec 92 568 1027
mp 5168 5215 5216
mp 567 5217 1027
mp 5131 5163 5218
mp 5110 5125 5219
+ 916 1
= 5221 4865
imp 5222 89
all 5223
imp 5224 89
= 5102 916
imp 5226 89
all 5227
imp 5228 89
= 5116 5065
imp 5230 89
all 5231
imp 5232 89
+ 5065 1
= 5234 5
imp 5235 89
all 5236
imp 5237 89
imp 5238 5120
imp 5233 5239
+ 5082 3697
+ 5241 1
= 5242 17
imp 5243 89
all 5244
imp 5245 89
= 5242 5
imp 5247 89
all 5248
imp 5249 89
imp 108 5250
imp 5246 5251
all 5252
spec 125 5123 1027
spec 5253 571 5254
spec 5240 572 5255
* 563 168
+ 5257 1
= 5258 916
imp 5259 89
all 5260
imp 5261 89
= 5102 5257
imp 5263 89
all 5264
imp 5265 89
* 3495 283
= 5116 5267
imp 5268 89
all 5269
imp 5270 89
+ 5267 1
= 5272 5
imp 5273 89
all 5274
imp 5275 89
imp 5276 5120
imp 5271 5277
* 561 6
spec 5253 5279 5254
spec 5278 571 5280
= 5123 5279
= 5101 1
imp 5283 5120
spec 110 5123 1027
spec 5284 5279 5285
= 1 5257
mulS 561 5
law 5288
refl 5279
law 5290
subst 5287 5279 5123 5289 5291
mp 5282 5286 5292
mp 5266 5281 5293
= 2398 563
imp 5295 89
all 5296
imp 5297 89
= 3696 3495
imp 5299 89
all 5300
imp 5301 89
= 5272 3496
imp 5303 89
all 5304
imp 5305 89
imp 2577 5306
imp 5302 5307
= 4956 3697
imp 5309 89
all 5310
imp 5311 89
* 3697 17
+ 5313 1
= 5314 3698
imp 5315 89
all 5316
imp 5317 89
imp 108 5318
imp 5312 5319
all 5320
+ 4462 1
= 5322 112
imp 5323 89
all 5324
imp 5325 89
* 4462 17
+ 5327 1
= 5328 148
imp 5329 89
all 5330
imp 5331 89
imp 108 5332
imp 5326 5333
all 5334
all 5335
spec 157 561 1027
spec 5336 561 5337
spec 5321 6 5338
spec 5308 1 5339
spec 92 561 1027
mp 5298 5340 5341
mp 186 5342 1027
mp 5262 5294 5343
mp 5229 5256 5344
= 572 572
spec 5223 17 1027
mp 5346 5347 4984
intro 5348
mp 5225 5345 5349
mp 5106 5220 5350
mp 5060 5100 5351
= 572 569
= 4865 1
imp 5354 5075
spec 110 572 1027
spec 5355 569 5356
= 1 4849
refl 569
law 5359
subst 5358 569 364 1027 5360
subst 5354 364 569 5361 1027
mp 5353 5357 5362
mp 5056 5352 5363
mp 5050 5051 5364
intro 5365
imp 204 89
spec 559 1 1027
spec 558 5 5368
mp 5367 5369 1027
mp 186 5366 5370
intro 5371
dne 5372
intro 5373
intro 5374
intro 5375
gen 5376
gen 5377
gen 5378
gen 5379
gen 5380
gen 5381
mp 582 5044 5382
intro 5383
imp 742 89
spec 210 1 1027
spec 209 5 5386
imp 272 264
spec 206 5 1027
spec 5388 1 5389
mp 200 5390 1027
mp 204 5387 5391
imp 1700 121
spec 110 5 1027
spec 5393 1 5394
subst 742 1 5 1027 4977
mp 104 5395 5396
mp 108 1027 5397
intro 5398
mp 5385 5392 5399
intro 5400
gen 5401
gen 5402
mp 560 5384 5403
intro 5404
+ 5 317
= 5406 127
spec 4191 317 1027
* 5 428
+ 17 5409
= 5410 1
spec 2187 317 2188
subst 5411 318 127 4805 5412
mp 5407 5408 5413
intro 5414
mp 4193 1027 5415
intro 5416
gen 5417
mp 321 4798 5418
intro 5419
dne 5420
intro 5421
gen 5422
gen 5423
gen 5424
gen 5425
mp 557 5405 5426
intro 5427
= 7 127
imp 5429 89
all 5430
imp 5431 89
* 2129 1
* 4021 17
s 5434
= 5433 5435
imp 5436 89
all 5437
imp 5438 89
imp 5432 5439
all 5440
imp 5441 89
all 5442
imp 204 368
imp 229 5444
all 5445
* 6 512
s 5447
* 5448 1
* 1523 17
s 5450
= 5449 5451
imp 5452 89
all 5453
imp 5454 89
imp 423 5455
all 5456
imp 5457 89
all 5458
imp 5459 89
imp 5446 5460
imp 359 5461
spec 442 17 1027
spec 5462 5 5463
mp 493 5464 1027
mp 500 5465 1027
+ 4026 112
= 5 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 4668 5472
imp 5473 89
imp 699 3636
imp 683 5475
all 5476
all 5477
imp 5478 89
imp 5474 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
s 4800
* 427 364
+ 5486 17
* 5485 5487
+ 364 5488
= 5489 462
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 460 5494
imp 5495 89
* 4056 112
s 5497
* 4055 519
+ 5499 127
* 5498 5500
+ 519 5501
= 5502 521
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 518 5507
imp 5508 89
imp 528 5509
imp 511 5510
all 5511
all 5512
imp 5513 89
imp 5496 5514
imp 5515 89
s 308
* 302 127
+ 5518 5
* 5517 5519
+ 127 5520
spec 5482 5521 1027
= 25 427
imp 5523 89
all 5524
imp 5525 89
imp 121 2565
spec 175 5 1027
spec 5527 302 5528
= 128 427
imp 5530 89
all 5531
imp 5532 89
= 25 127
imp 5534 89
all 5535
imp 5536 89
= 113 364
imp 5538 89
all 5539
imp 5540 89
imp 2384 121
imp 5541 5542
= 128 17
imp 5544 89
all 5545
imp 5546 89
imp 108 635
imp 5547 5548
all 5549
spec 125 5 1027
spec 5550 112 5551
spec 5543 302 5552
mp 5537 5553 1027
+ 1451 1
= 5555 427
imp 5556 89
all 5557
imp 5558 89
= 128 1451
imp 5560 89
all 5561
imp 5562 89
= 1399 1484
imp 5564 89
all 5565
imp 5566 89
+ 1484 1
= 5568 5
imp 5569 89
all 5570
imp 5571 89
imp 5572 2384
imp 5567 5573
= 1109 17
imp 5575 89
all 5576
imp 5577 89
imp 108 3395
imp 5578 5579
all 5580
spec 125 112 1027
spec 5581 1436 5582
spec 5574 302 5583
= 112 1436
imp 2389 2384
spec 110 112 1027
spec 5586 1436 5587
= 1 1451
spec 56 112 1027
refl 1436
law 5591
subst 5589 1436 112 5590 5592
mp 5585 5588 5593
mp 5563 5584 5594
= 128 127
imp 5596 89
all 5597
imp 5598 89
= 216 283
imp 5600 89
all 5601
imp 5602 89
= 216 561
imp 5604 89
all 5605
imp 5606 89
= 5568 568
imp 5608 89
all 5609
imp 5610 89
imp 2384 5611
imp 5607 5612
= 216 563
imp 5614 89
all 5615
imp 5616 89
+ 761 1
= 5618 916
imp 5619 89
all 5620
imp 5621 89
imp 108 5622
imp 5617 5623
all 5624
= 5618 148
imp 5626 89
all 5627
imp 5628 89
imp 108 5629
imp 493 5630
all 5631
all 5632
spec 157 51 1027
spec 5633 168 5634
spec 5625 112 5635
spec 5613 112 5636
spec 220 17 1027
mp 5603 5637 5638
spec 92 112 1027
mp 5599 5639 5640
mp 5559 5595 5641
mp 5533 5554 5642
mp 5526 5529 5643
mp 460 1027 5644
* 1 5519
+ 5646 127
* 5647 303
+ 5648 5
= 5521 5649
spec 5491 5647 1027
s 470
* 5652 5487
+ 364 5653
* 1 5487
+ 5655 364
* 5656 428
+ 5657 17
= 5654 5658
s 4669
* 4020 512
+ 5661 5
* 5660 5662
+ 512 5663
* 1 5662
+ 5665 512
* 5666 4021
+ 5667 5
= 5664 5668
all 5669
s 4692
* 4055 17
+ 5672 5
* 5671 5673
+ 17 5674
* 1 5673
+ 5676 17
* 5677 4056
+ 5678 5
= 5675 5679
all 5680
all 5681
spec 455 302 1027
spec 5682 127 5683
spec 5670 5 5684
spec 5659 1 5685
mp 5650 5651 5686
intro 5687
mp 5493 5645 5688
intro 5689
mp 5496 1027 5690
= 4747 5501
imp 5692 89
all 5693
imp 5694 89
= 690 4115
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 4113 5700
imp 5701 89
* 4109 1
= 5703 5
imp 5704 89
all 5705
imp 5706 89
+ 690 5
= 5708 4115
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 4113 5713
imp 5714 89
imp 5707 5715
imp 5702 5716
+ 5661 112
* 5435 5718
* 561 690
s 5720
= 169 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 17
= 1119 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
* 5721 1
= 5735 5
imp 5736 89
all 5737
imp 5738 89
+ 1119 5
= 5740 5727
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5725 5745
imp 5746 89
imp 5739 5747
imp 5734 5748
all 5749
* 1880 1
= 5751 5
imp 5752 89
all 5753
imp 5754 89
+ 1172 5
= 5756 1886
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 1884 5761
imp 5762 89
imp 5755 5763
imp 1893 5764
all 5765
all 5766
= 1212 462
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 460 5772
imp 5773 89
+ 1212 5
= 5775 462
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 460 5780
imp 5781 89
imp 474 5782
imp 5774 5783
all 5784
all 5785
all 5786
spec 488 512 1027
spec 5787 364 5788
spec 5767 5 5789
spec 5750 1 5790
spec 5717 5719 5791
mp 528 5792 1027
= 4747 5498
imp 5794 89
all 5795
imp 5796 89
* 3495 519
s 5798
* 5799 127
s 5800
= 5703 5801
imp 5802 89
all 5803
imp 5804 89
* 5801 5
= 5703 5806
imp 5807 89
all 5808
imp 5809 89
imp 5805 5810
= 5735 17
imp 5812 89
all 5813
imp 5814 89
= 5735 69
imp 5816 89
all 5817
imp 5818 89
imp 5815 5819
all 5820
spec 249 2129 1027
spec 5821 5435 5822
spec 5811 5718 5823
= 7 512
imp 5825 89
all 5826
imp 5827 89
* 6 519
s 5829
* 5830 1
= 5831 5801
imp 5832 89
all 5833
imp 5834 89
imp 5828 5835
spec 5836 5 1027
mp 511 5837 1027
mp 5797 5824 5838
mp 5695 5793 5839
intro 5840
intro 5841
gen 5842
gen 5843
mp 5513 5691 5844
intro 5845
mp 5516 5522 5846
intro 5847
mp 5484 1027 5848
intro 5849
gen 5850
mp 5443 5466 5851
intro 5852
dne 5853
intro 5854
intro 5855
intro 5856
gen 5857
gen 5858
gen 5859
gen 5860
mp 552 5428 5861
intro 5862
mp 460 1027 1027
intro 5864
intro 5865
mp 468 1027 5866
intro 5867
dne 5868
mp 460 1027 5869
mp 466 1027 1027
intro 5871
intro 5872
mp 468 1027 5873
intro 5874
dne 5875
+ 512 17
= 5877 5467
imp 5878 89
all 5879
imp 5880 89
= 4669 17
imp 5882 89
all 5883
+ 519 112
+ 4061 127
= 5885 5886
imp 5887 89
all 5888
imp 5889 89
* 8 4021
+ 5891 112
= 5877 5892
spec 5888 8 1027
* 18 4056
+ 5895 127
= 2494 5896
* 5 4021
+ 5898 112
refl 512
law 5900
subst 1105 512 5899 1027 5901
* 17 4056
+ 5903 127
+ 5904 1
= 5905 5896
* 4056 5
= 1 5907
refl 4669
law 5909
subst 5908 4669 17 1027 5910
refl 17
law 5912
subst 973 17 4669 5911 5913
+ 5904 5907
= 5915 1
* 127 364
* 1 5917
* 1 364
* 5 5917
* 5 364
+ 5921 112
+ 5920 5922
+ 5 5923
+ 5919 5924
+ 5918 5925
+ 1 5926
= 1 5896
= 5896 1
+ 5920 5921
+ 5 5930
+ 5919 5931
+ 5918 5932
+ 1 5933
+ 5934 112
* 364 512
* 5 5936
* 5 512
* 17 5936
* 17 512
+ 5939 5940
+ 17 5941
+ 5938 5942
+ 5937 5943
+ 5 5944
+ 5945 127
= 5946 1
+ 5933 112
+ 1 5948
+ 5944 127
+ 5 5950
= 5951 8
= 5950 1
+ 5932 112
+ 5918 5954
+ 5943 127
+ 5937 5956
+ 5937 1
= 5957 5958
= 5956 1
+ 5931 112
+ 5919 5961
+ 5942 127
+ 5938 5963
+ 5938 1
= 5964 5965
= 5963 1
+ 5930 112
+ 5 5968
+ 5941 127
+ 17 5970
= 5971 25
+ 5941 1
+ 5940 1
+ 5939 5974
= 5973 5975
* 512 519
* 112 5977
+ 5978 5
+ 5979 1
+ 5978 8
= 5980 5981
all 5982
spec 23 5920 1027
spec 5983 5921 5984
spec 5976 112 5985
refl 5969
law 5987
subst 5972 5968 5923 5986 5988
+ 5942 1
+ 17 5973
= 5990 5991
spec 2196 5930 2197
spec 5992 112 5993
subst 5967 5969 5924 5989 5994
refl 5962
law 5996
subst 5966 5961 5924 5995 5997
+ 5943 1
+ 5938 5990
= 5999 6000
* 17 519
+ 6002 5
+ 6003 1
+ 6002 8
= 6004 6005
all 6006
spec 23 5919 1027
spec 6007 5931 6008
spec 6001 112 6009
subst 5960 5962 5925 5998 6010
refl 5955
law 6012
subst 5959 5954 5925 6011 6013
+ 5944 1
+ 5937 5999
= 6015 6016
* 17 5977
+ 6018 5
+ 6019 1
+ 6018 8
= 6020 6021
all 6022
spec 23 5918 1027
spec 6023 5932 6024
spec 6017 112 6025
subst 5953 5955 5926 6014 6026
refl 5949
law 6028
subst 5952 5948 5926 6027 6029
+ 5945 1
+ 5 6015
= 6031 6032
spec 23 1 1027
spec 22 5933 6034
spec 6033 112 6035
subst 5947 5949 5927 6030 6036
= 5896 4836
= 5895 1
+ 5917 364
+ 51 6040
* 13 6041
+ 5936 512
+ 51 6043
* 2492 6044
= 6045 1
+ 5918 5919
+ 1 6047
+ 6048 5931
+ 5937 5938
+ 5 6050
+ 6051 5942
= 6052 1
+ 6047 5931
+ 1 6054
+ 6050 5942
+ 5 6056
= 6057 8
+ 6050 1
+ 5937 5965
= 6059 6060
spec 6023 5919 6024
spec 6061 5931 6062
refl 6055
law 6064
subst 6058 6054 5933 6063 6065
+ 6051 1
+ 5 6059
= 6067 6068
spec 22 6047 6034
spec 6069 5931 6070
subst 6053 6055 5934 6066 6071
* 1 6041
* 5 6041
+ 6073 6074
* 5 6044
* 17 6044
+ 6076 6077
= 6078 1
+ 6048 6074
+ 6051 6077
= 6081 6067
= 6077 1
* 5 51
* 5 6040
+ 6084 6085
* 17 51
* 17 6043
+ 6087 6088
= 6089 1
+ 5 6085
+ 17 6088
= 6092 25
+ 5936 1
* 17 6094
+ 5939 70
= 6095 6096
* 112 8
+ 148 238
= 6098 6099
all 6100
spec 74 5 1027
spec 6101 5917 6102
spec 6097 364 6103
refl 6091
law 6105
subst 6093 6085 5930 6104 6106
+ 1 6088
= 6089 6108
spec 53 5 1027
refl 6086
law 6111
subst 6109 6084 5 6110 6112
subst 6090 6091 5931 6107 6113
* 17 216
+ 6087 70
= 6115 6116
spec 6101 51 6102
spec 6117 6040 6118
subst 6083 6086 5931 6114 6119
refl 6080
law 6121
subst 6082 6074 5931 6120 6122
+ 1 6077
= 6078 6124
= 6076 1
* 1 6040
+ 52 6127
* 5 6043
+ 6084 6129
= 6130 1
+ 1 6127
+ 5 6129
= 6133 8
* 5 6094
+ 5937 59
= 6135 6136
spec 74 1 1027
spec 73 5917 6138
spec 6137 364 6139
refl 6132
law 6141
subst 6134 6127 6047 6140 6142
+ 1 6129
= 6130 6144
spec 53 1 1027
refl 6128
law 6147
subst 6145 52 1 6146 6148
subst 6131 6132 6048 6143 6149
* 5 216
+ 6084 59
= 6151 6152
spec 73 51 6138
spec 6153 6040 6154
subst 6126 6128 6048 6150 6155
refl 6075
law 6157
subst 6125 6073 6048 6156 6158
subst 6079 6080 6049 6123 6159
* 2492 1
+ 59 70
= 6161 6162
spec 80 1 1027
spec 79 5 6164
spec 6163 6041 6165
subst 6046 6075 6049 6160 6166
subst 6046 6049 5934 6072 6167
* 13 4021
* 2492 4056
= 6170 6161
= 4056 1
+ 6040 51
+ 6043 51
= 6174 1
+ 51 364
+ 5917 6176
+ 5936 216
+ 51 6094
= 6178 6179
+ 5977 8
+ 5977 1
+ 5 6182
= 6181 6183
all 6184
spec 34 5917 1027
spec 6185 51 6186
spec 6180 364 6187
+ 364 51
+ 5917 6189
+ 512 51
+ 5936 6191
= 6192 6094
+ 1 512
= 1109 6194
spec 15 364 1027
spec 6195 51 6196
refl 6190
law 6198
subst 6193 6189 6176 6197 6199
+ 6043 1
+ 5936 1109
= 6201 6202
+ 5977 5
+ 6204 1
= 6205 6181
all 6206
spec 23 5917 1027
spec 6207 364 6208
spec 6203 51 6209
subst 6175 6190 6177 6200 6210
subst 6175 6177 6041 6188 6211
s 6040
= 1 6174
+ 6040 0
s 6215
+ 6043 0
s 6217
= 6218 193
add0 6040
law 6220
refl 6216
law 6222
subst 6219 6215 6040 6221 6223
addS 6040 0
law 6225
subst 6175 6216 6213 6224 6226
refl 6173
law 6228
subst 6214 6173 6213 6227 6229
= 4056 193
= 4055 1
+ 51 127
* 6233 364
* 6176 512
= 6235 1
+ 364 5917
spec 6195 5917 6196
+ 1484 5917
* 51 512
+ 6240 5936
+ 1 5936
= 6241 6242
spec 56 364 1027
refl 6239
law 6245
subst 6243 1484 364 6244 6246
* 6176 1
* 364 1
+ 55 6249
= 6248 6250
* 2170 1
+ 55 59
= 6252 6253
all 6254
spec 80 51 1027
spec 6255 127 6256
spec 6251 364 6257
subst 6236 6239 6237 6247 6258
subst 6236 6237 6040 6238 6259
* 1 512
= 4055 6261
= 563 1
+ 127 51
= 1399 4840
spec 15 127 1027
spec 6265 51 6266
= 1 6189
= 6189 1
+ 127 0
s 6270
+ 364 0
s 6272
= 6273 193
add0 127
law 6275
refl 6271
law 6277
subst 6274 6270 127 6276 6278
addS 127 0
law 6280
subst 6269 6271 561 6279 6281
refl 6264
law 6283
subst 6268 6264 561 6282 6284
subst 6263 6264 6233 6267 6285
refl 4020
law 6287
subst 6262 561 6233 6286 6288
subst 6232 6234 6040 6260 6289
refl 4021
law 6291
subst 6231 4020 6040 6290 6292
subst 6172 6213 6173 6230 6293
subst 6172 6173 6041 6212 6294
refl 6169
law 6296
subst 6171 4021 6041 6295 6297
= 5895 4061
spec 2187 1 2188
refl 5891
law 6301
subst 6299 8 13 6300 6302
subst 6039 6169 6042 6298 6303
subst 6039 6042 5934 6168 6304
refl 5892
law 6306
subst 6038 5891 5934 6305 6307
subst 5929 5935 5927 6037 6308
subst 5928 5892 5927 6309 6307
+ 5924 6048
+ 5940 127
+ 5939 6312
+ 17 6313
+ 6314 6051
= 6315 1
+ 5919 5923
+ 5918 6317
+ 1 6318
+ 5 6319
+ 5938 6313
+ 5937 6321
+ 5 6322
+ 17 6323
= 6324 1
+ 5 6318
+ 1 6326
+ 17 6322
+ 5 6328
= 6329 8
= 6328 1
+ 5 6317
+ 5918 6332
+ 17 6321
+ 5937 6334
= 6335 5958
+ 17 5965
+ 5938 25
= 6337 6338
spec 2178 5919 2179
spec 6339 5923 6340
refl 6333
law 6342
subst 6336 6332 5925 6341 6343
+ 17 5958
+ 5937 25
= 6345 6346
spec 2178 5918 2179
spec 6347 6317 6348
subst 6331 6333 5926 6344 6349
refl 6327
law 6351
subst 6330 6326 5926 6350 6352
spec 2178 1 2179
spec 32 6318 6354
subst 6325 6327 5927 6353 6355
+ 5923 6048
+ 5 6357
+ 6313 6051
+ 17 6359
= 6360 25
= 6359 1
+ 5919 5922
+ 5918 6363
+ 1 6364
+ 5920 6365
+ 5938 6312
+ 5937 6367
+ 5 6368
+ 5939 6369
= 6370 1
+ 5920 6364
+ 1 6372
+ 5939 6368
+ 5 6374
= 6375 8
= 6374 1
+ 5920 6363
+ 5918 6378
+ 5939 6367
+ 5937 6380
= 6381 5958
+ 5939 5965
+ 5939 1
+ 5938 6384
= 6383 6385
+ 5978 1
+ 5 6387
= 5981 6388
all 6389
spec 34 5920 1027
spec 6390 5919 6391
spec 6386 5922 6392
refl 6379
law 6394
subst 6382 6378 6317 6393 6395
+ 5939 5958
+ 5937 6384
= 6397 6398
spec 6390 5918 6391
spec 6399 6363 6400
subst 6377 6379 6318 6396 6401
refl 6373
law 6403
subst 6376 6372 6318 6402 6404
+ 5939 8
+ 5 6384
= 6406 6407
spec 6390 1 6391
spec 6408 6364 6409
subst 6371 6373 6319 6405 6410
+ 5922 6048
+ 5920 6412
+ 6312 6051
+ 5939 6414
= 6415 6384
= 6414 1
+ 5919 112
+ 5918 6418
+ 1 6419
+ 5921 6420
+ 5938 127
+ 5937 6422
+ 5 6423
+ 5940 6424
= 6425 1
+ 5921 6419
+ 1 6427
+ 5940 6423
+ 5 6429
= 6430 8
= 6429 1
+ 5921 6418
+ 5918 6433
+ 5940 6422
+ 5937 6435
= 6436 5958
+ 5940 5965
+ 5938 5974
= 6438 6439
* 112 519
+ 6441 8
+ 6441 1
+ 5 6443
= 6442 6444
all 6445
spec 34 5921 1027
spec 6446 5919 6447
spec 6440 112 6448
refl 6434
law 6450
subst 6437 6433 6363 6449 6451
+ 5940 5958
+ 5937 5974
= 6453 6454
spec 6446 5918 6447
spec 6455 6418 6456
subst 6432 6434 6364 6452 6457
refl 6428
law 6459
subst 6431 6427 6364 6458 6460
+ 5940 8
+ 5 5974
= 6462 6463
spec 6446 1 6447
spec 6464 6419 6465
subst 6426 6428 6365 6461 6466
+ 112 6048
+ 5921 6468
+ 127 6051
+ 5940 6470
= 6471 5974
= 6470 1
+ 112 6047
+ 1 6474
+ 127 6050
+ 5 6476
= 6477 8
= 6476 1
+ 112 5919
+ 5918 6480
+ 127 5938
+ 5937 6482
= 6483 5958
= 128 4836
spec 15 112 1027
spec 6485 5919 6486
refl 6481
law 6488
subst 6484 6480 6418 6487 6489
+ 127 5958
+ 5937 128
= 6491 6492
+ 364 8
+ 5 1399
= 6494 6495
all 6496
spec 34 112 1027
spec 6497 5918 6498
spec 6493 5919 6499
subst 6479 6481 6419 6490 6500
refl 6475
law 6502
subst 6478 6474 6419 6501 6503
+ 127 8
+ 5 128
= 6505 6506
spec 6497 1 6498
spec 6507 6047 6508
subst 6473 6475 6420 6504 6509
refl 6469
law 6511
subst 6472 6468 6420 6510 6512
+ 6312 1
+ 5940 128
= 6514 6515
+ 6441 5
+ 6517 1
= 6518 6442
all 6519
spec 23 5921 1027
spec 6520 112 6521
spec 6516 6048 6522
subst 6417 6469 6421 6513 6523
subst 6417 6421 6365 6467 6524
refl 6413
law 6526
subst 6416 6412 6365 6525 6527
+ 6313 1
+ 5939 6514
= 6529 6530
spec 5983 5922 5984
spec 6531 6048 6532
subst 6362 6413 6366 6528 6533
subst 6362 6366 6319 6411 6534
refl 6358
law 6536
subst 6361 6357 6319 6535 6537
+ 6314 1
+ 17 6529
= 6539 6540
spec 2196 5923 2197
spec 6541 6048 6542
subst 6316 6358 6320 6538 6543
subst 6316 6320 5927 6356 6544
+ 5924 4669
+ 6314 5907
= 6547 6539
= 5907 1
* 6041 1
* 6044 5
= 6551 1
* 6040 1
+ 55 6553
* 6043 5
+ 864 6555
= 6556 1
+ 1 6553
+ 5 6555
= 6559 8
= 6555 1
* 5917 1
+ 6562 6249
* 5936 5
* 512 5
+ 6564 6565
= 6566 1
+ 5918 6249
+ 5937 6565
= 6569 5958
* 512 1
= 6571 6261
spec 66 364 1027
spec 6572 1 6573
refl 6568
law 6575
subst 6570 6249 5919 6574 6576
+ 1 6565
= 6566 6578
= 6564 1
* 127 5919
* 364 5938
= 6582 1
* 1 127
* 6584 364
* 5921 1
* 5 6249
= 6586 6587
spec 86 1 1027
spec 85 127 6589
spec 6588 364 6590
* 127 1
* 6592 364
* 364 5
* 6594 512
= 6595 6261
= 6249 5919
spec 66 127 1027
spec 6597 1 6598
refl 6593
law 6600
subst 6596 6592 6584 6599 6601
= 1 6595
* 6594 1
* 364 59
= 6604 6605
* 6565 1
* 512 59
= 6607 6608
all 6609
spec 86 127 1027
spec 6610 1 6611
spec 6606 364 6612
subst 6603 6593 6581 6613 6601
subst 6583 6593 6585 6602 6614
subst 6583 6585 5918 6591 6615
* 127 6249
* 364 6565
= 6618 6249
refl 6617
law 6620
subst 6619 6249 5919 6574 6621
* 5936 1
* 364 6571
= 6623 6624
spec 6610 364 6611
spec 6625 1 6626
subst 6580 6617 6581 6622 6627
subst 6580 6581 5918 6616 6628
refl 6563
law 6630
subst 6579 6562 5918 6629 6631
subst 6567 6568 6047 6577 6632
* 6043 1
+ 6623 6571
= 6634 6635
* 6204 1
* 5977 1
+ 6638 59
= 6637 6639
all 6640
spec 80 5917 1027
spec 6641 364 6642
spec 6636 1 6643
subst 6561 6563 6047 6633 6644
refl 6558
law 6646
subst 6560 6553 6047 6645 6647
+ 1 6555
= 6556 6649
spec 56 1 1027
refl 6554
law 6652
subst 6650 55 1 6651 6653
subst 6557 6558 6048 6648 6654
* 6044 1
+ 55 6634
= 6656 6657
spec 6255 6040 6256
spec 6658 1 6659
subst 6552 6554 6048 6655 6660
= 5907 64
subst 6662 4021 6041 6295 5910
subst 6549 6550 6048 6661 6663
refl 6546
law 6665
subst 6548 4669 6048 6664 6666
+ 1 5907
= 5915 6668
= 5904 1
= 5904 4836
= 5903 1
= 5903 70
refl 5898
law 6674
subst 6673 4021 6041 6295 6675
subst 6672 6074 5931 6120 6676
refl 5899
law 6678
subst 6671 5898 5931 6677 6679
subst 6670 5961 5924 5995 6680
+ 5899 4669
refl 6682
law 6683
subst 6669 5899 5924 6681 6684
subst 5916 6546 6311 6667 6685
subst 5916 6311 5927 6545 6686
subst 5916 5927 5892 6310 6687
subst 5906 4669 17 5914 6688
subst 5897 5899 512 5902 6689
mp 5893 5894 6690
intro 6691
mp 5890 1027 6692
intro 6693
gen 6694
mp 5884 1027 6695
intro 6696
dne 6697
mp 5881 1027 6698
intro 6699
gen 6700
mp 465 5876 6701
intro 6702
dne 6703
mp 479 5870 6704
intro 6705
intro 6706
intro 6707
gen 6708
gen 6709
gen 6710
gen 6711
gen 6712
mp 489 5863 6713
intro 6714
* 127 112
+ 6716 17
* 666 6717
+ 112 6718
= 6719 1
* 5 112
* 1 6721
* 17 112
* 1 6723
* 112 112
* 17 6725
* 1 6726
+ 17 6723
+ 5 6728
+ 6727 6729
+ 6724 6730
+ 6722 6731
+ 64 6732
* 5 6717
+ 6734 112
* 6735 561
+ 6736 17
= 1 6737
= 6737 1
+ 6727 6728
+ 6724 6740
+ 6722 6741
+ 64 6742
+ 6743 5
* 5 17
* 17 127
* 5 6746
* 112 127
* 5 6748
* 127 127
* 112 6750
* 5 6751
+ 112 6748
+ 6752 6753
+ 6749 6754
+ 6747 6755
+ 6745 6756
+ 6757 17
= 6758 1
+ 6742 5
+ 64 6760
+ 6756 17
+ 6745 6762
+ 6745 1
= 6763 6764
= 6762 1
+ 6741 5
+ 6722 6767
+ 6755 17
+ 6747 6769
+ 6747 1
= 6770 6771
= 6769 1
+ 6740 5
+ 6724 6774
+ 6754 17
+ 6749 6776
+ 6749 1
= 6777 6778
= 6776 1
+ 6728 5
+ 6727 6781
+ 6753 17
+ 6752 6783
+ 6752 1
= 6784 6785
= 6783 1
+ 5 6723
+ 17 6788
+ 112 25
+ 17 113
= 6790 6791
all 6507
spec 34 17 1027
spec 6793 5 6794
spec 6792 6723 6795
+ 6723 5
+ 17 6797
+ 6748 17
+ 112 6799
= 6800 113
+ 6748 1
+ 1 6748
= 6802 6803
spec 15 6723 1027
spec 6804 5 6805
refl 6798
law 6807
subst 6801 6797 6788 6806 6808
+ 6753 1
+ 112 6802
= 6810 6811
+ 3482 1
= 6813 6505
all 6814
spec 23 17 1027
spec 6815 6723 6816
spec 6812 5 6817
subst 6787 6798 6789 6809 6818
subst 6787 6789 6729 6796 6819
refl 6782
law 6821
subst 6786 6781 6729 6820 6822
+ 6754 1
+ 6752 6810
= 6824 6825
* 364 364
* 127 6827
* 17 6828
+ 6829 5
+ 6830 1
+ 6829 8
= 6831 6832
all 6833
spec 23 6727 1027
spec 6834 6728 6835
spec 6826 5 6836
subst 6780 6782 6730 6823 6837
refl 6775
law 6839
subst 6779 6774 6730 6838 6840
+ 6755 1
+ 6749 6824
= 6842 6843
* 17 5917
+ 6845 5
+ 6846 1
+ 6845 8
= 6847 6848
all 6849
spec 23 6724 1027
spec 6850 6740 6851
spec 6844 5 6852
subst 6773 6775 6731 6841 6853
refl 6768
law 6855
subst 6772 6767 6731 6854 6856
+ 6756 1
+ 6747 6842
= 6858 6859
* 112 364
* 17 6861
+ 6862 5
+ 6863 1
+ 6862 8
= 6864 6865
all 6866
spec 23 6722 1027
spec 6867 6741 6868
spec 6860 5 6869
subst 6766 6768 6732 6857 6870
refl 6761
law 6872
subst 6765 6760 6732 6871 6873
+ 6757 1
+ 6745 6858
= 6875 6876
+ 6797 1
+ 6723 8
= 6878 6879
all 6880
spec 23 64 1027
spec 6881 6742 6882
spec 6877 5 6883
subst 6759 6761 6733 6874 6884
= 6737 42
= 6736 1
+ 6724 17
+ 64 6888
+ 51 112
* 6889 6890
+ 6749 112
+ 6745 6892
* 6893 6233
= 6894 1
+ 64 6722
+ 6896 6741
+ 6745 6747
+ 6898 1
+ 6745 6771
= 6899 6900
spec 6881 6722 6882
spec 6901 6741 6902
* 64 6890
* 6888 6890
+ 6904 6905
* 6745 6233
* 6892 6233
+ 6907 6908
= 6909 1
+ 6896 6905
+ 6898 6908
= 6912 6899
= 6908 1
+ 6724 6727
+ 6915 6728
+ 6749 6752
+ 6917 1
+ 6749 6785
= 6918 6919
spec 6850 6727 6851
spec 6920 6728 6921
* 6724 6890
* 17 6890
+ 6923 6924
* 6749 6233
* 112 6233
+ 6926 6927
= 6928 1
+ 6915 6924
+ 6917 6927
= 6931 6918
= 6927 1
+ 6087 6723
* 112 51
+ 6935 6748
= 6936 6803
spec 53 17 1027
refl 6934
law 6939
subst 6937 6087 17 6938 6940
* 112 216
+ 6935 238
= 6942 6943
* 127 8
* 127 5
+ 6946 6592
= 6945 6947
all 6948
spec 74 17 1027
spec 6949 51 6950
spec 6944 112 6951
subst 6933 6934 6728 6941 6952
refl 6930
law 6954
subst 6932 6924 6728 6953 6955
+ 1 6927
= 6928 6957
= 6926 1
* 6724 51
* 6724 112
+ 6960 6961
* 6749 51
* 6749 127
+ 6963 6964
= 6965 1
+ 6724 6961
+ 6749 6964
= 6968 6778
= 6964 1
* 6723 112
* 1 6971
* 6748 127
* 5 6973
= 6974 59
* 6748 1
* 112 6592
= 6976 6977
* 6946 1
* 127 59
= 6979 6980
all 6981
spec 86 17 1027
spec 6982 112 6983
spec 6978 112 6984
refl 6972
law 6986
subst 6975 6971 6726 6985 6987
* 6749 1
* 5 6976
= 6989 6990
spec 85 6723 6589
spec 6991 112 6992
subst 6970 6972 6727 6988 6993
refl 6967
law 6995
subst 6969 6961 6727 6994 6996
+ 1 6964
= 6965 6998
spec 53 6724 1027
refl 6962
law 7001
subst 6999 6960 6724 7000 7002
subst 6966 6967 6915 6997 7003
* 6749 216
+ 6963 6989
= 7005 7006
* 6845 8
* 6845 5
* 6845 1
+ 7009 7010
= 7008 7011
all 7012
spec 74 6724 1027
spec 7013 51 7014
spec 7007 112 7015
subst 6959 6962 6915 7004 7016
refl 6925
law 7018
subst 6958 6923 6915 7017 7019
subst 6929 6930 6916 6956 7020
* 6892 1
+ 6989 238
= 7022 7023
* 6846 1
+ 7010 59
= 7025 7026
all 7027
spec 80 6724 1027
spec 7028 17 7029
spec 7024 6890 7030
subst 6914 6925 6916 7021 7031
subst 6914 6916 6741 6922 7032
refl 6911
law 7034
subst 6913 6905 6741 7033 7035
+ 1 6908
= 6909 7037
= 6907 1
* 64 51
* 64 112
+ 7040 7041
* 6745 51
* 6745 127
+ 7043 7044
= 7045 1
+ 64 7041
+ 6745 7044
= 7048 6764
* 6745 1
* 5 70
= 7050 7051
spec 85 5 6589
spec 7052 112 7053
refl 7047
law 7055
subst 7049 7041 6722 7054 7056
+ 1 7044
= 7045 7058
spec 53 64 1027
refl 7042
law 7061
subst 7059 7040 64 7060 7062
subst 7046 7047 6896 7057 7063
* 6745 216
+ 7043 7050
= 7065 7066
* 6723 8
* 6723 5
* 6723 1
+ 7069 7070
= 7068 7071
all 7072
spec 74 64 1027
spec 7073 51 7074
spec 7067 112 7075
subst 7039 7042 6896 7064 7076
refl 6906
law 7078
subst 7038 6904 6896 7077 7079
subst 6910 6911 6897 7036 7080
* 6893 1
+ 7050 7022
= 7082 7083
* 6797 1
+ 7070 59
= 7085 7086
all 7087
spec 80 64 1027
spec 7088 6888 7089
spec 7084 6890 7090
subst 6895 6906 6897 7081 7091
subst 6895 6897 6743 6903 7092
* 6889 283
* 6893 561
= 7095 7082
= 561 1
+ 112 51
spec 6485 51 6486
= 1 6264
= 6264 1
+ 112 0
s 7102
= 6271 193
add0 112
law 7105
refl 7103
law 7107
subst 7104 7102 112 7106 7108
addS 112 0
law 7110
subst 7101 7103 283 7109 7111
refl 7098
law 7113
subst 7100 7098 283 7112 7114
subst 7097 7098 6890 7099 7115
refl 7094
law 7117
subst 7096 283 6890 7116 7118
* 1 561
= 6736 7120
= 6735 1
+ 64 6724
+ 7123 17
+ 6745 6749
+ 7125 1
+ 6745 6778
= 7126 7127
spec 6881 6724 6882
spec 7128 17 7129
= 6735 2494
= 6734 1
* 1 6788
* 5 25
+ 6745 59
= 7134 7135
spec 73 5 6138
spec 7136 6723 7137
= 6734 59
= 6717 1
= 6717 42
= 6592 6584
spec 66 112 1027
spec 7142 17 7143
refl 445
law 7145
subst 7141 348 6723 7144 7146
subst 7140 6797 6788 6806 7147
refl 448
law 7149
subst 7139 445 6788 7148 7150
subst 7132 7133 7123 7138 7151
refl 449
law 7153
subst 7131 448 7123 7152 7154
subst 7122 7124 6889 7130 7155
refl 450
law 7157
subst 7121 449 6889 7156 7158
subst 6887 7094 6891 7119 7159
subst 6887 6891 6743 7093 7160
refl 451
law 7162
subst 6886 450 6743 7161 7163
subst 6739 6744 6733 6885 7164
subst 6738 451 6733 7165 7163
+ 6727 6788
+ 6724 7167
+ 6722 7168
+ 64 7169
+ 17 7170
+ 17 6748
+ 6752 7172
+ 6749 7173
+ 6747 7174
+ 6745 7175
+ 112 7176
= 7177 1
+ 17 7169
+ 64 7179
+ 112 7175
+ 6745 7181
= 7182 6764
= 7181 1
+ 17 7168
+ 6722 7185
+ 112 7174
+ 6747 7187
= 7188 6771
= 7187 1
+ 17 7167
+ 6724 7191
+ 112 7173
+ 6749 7193
= 7194 6778
= 7193 1
+ 6727 6789
+ 112 7172
+ 6752 7198
= 7199 6785
refl 7197
law 7201
subst 7200 6789 6729 6796 7202
+ 112 6785
+ 6752 113
= 7204 7205
spec 6793 6727 6794
spec 7206 6788 7207
subst 7196 7197 6730 7203 7208
refl 7192
law 7210
subst 7195 7191 6730 7209 7211
+ 112 6778
+ 6749 113
= 7213 7214
spec 6793 6724 6794
spec 7215 7167 7216
subst 7190 7192 6731 7212 7217
refl 7186
law 7219
subst 7189 7185 6731 7218 7220
+ 112 6771
+ 6747 113
= 7222 7223
spec 6793 6722 6794
spec 7224 7168 7225
subst 7184 7186 6732 7221 7226
refl 7180
law 7228
subst 7183 7179 6732 7227 7229
+ 112 6764
+ 6745 113
= 7231 7232
spec 6793 64 6794
spec 7233 7169 7234
subst 7178 7180 6733 7230 7235
= 6719 113
= 6718 1
* 1 112
+ 1 7239
+ 51 7240
* 7241 6788
* 5 127
+ 5 7243
+ 51 7244
* 7245 7172
= 7246 1
+ 6722 6915
+ 64 7248
+ 6788 7249
+ 6747 6917
+ 6745 7251
+ 7172 7252
= 7253 1
+ 6727 6723
+ 6724 7255
+ 6722 7256
+ 64 7257
+ 5 7258
+ 6752 6748
+ 6749 7260
+ 6747 7261
+ 6745 7262
+ 17 7263
= 7264 1
+ 5 7257
+ 64 7266
+ 17 7262
+ 6745 7268
= 7269 6764
= 7268 1
+ 5 7256
+ 6722 7272
+ 17 7261
+ 6747 7274
= 7275 6771
= 7274 1
+ 5 7255
+ 6724 7278
+ 17 7260
+ 6749 7280
= 7281 6778
+ 17 6785
+ 6752 25
= 7283 7284
spec 2178 6727 2179
spec 7285 6723 7286
refl 7279
law 7288
subst 7282 7278 7167 7287 7289
+ 17 6778
+ 6749 25
= 7291 7292
spec 2178 6724 2179
spec 7293 7255 7294
subst 7277 7279 7168 7290 7295
refl 7273
law 7297
subst 7276 7272 7168 7296 7298
+ 17 6771
+ 6747 25
= 7300 7301
spec 2178 6722 2179
spec 7302 7256 7303
subst 7271 7273 7169 7299 7304
refl 7267
law 7306
subst 7270 7266 7169 7305 7307
+ 17 6764
+ 6745 25
= 7309 7310
spec 2178 64 2179
spec 7311 7257 7312
subst 7265 7267 7170 7308 7313
+ 6723 7249
+ 5 7315
+ 6748 7252
+ 17 7317
= 7318 25
= 7317 1
+ 6723 7248
+ 64 7321
+ 6748 7251
+ 6745 7323
= 7324 6764
= 7323 1
+ 6723 6915
+ 6722 7327
+ 6748 6917
+ 6747 7329
= 7330 6771
= 7329 1
+ 6723 6727
+ 6724 7333
+ 6748 6752
+ 6749 7335
= 7336 6778
spec 6804 6727 6805
refl 7334
law 7339
subst 7337 7333 7255 7338 7340
+ 6748 6778
+ 6749 6802
= 7342 7343
+ 5917 8
+ 5917 1
+ 5 7346
= 7345 7347
all 7348
spec 34 6723 1027
spec 7349 6724 7350
spec 7344 6727 7351
subst 7332 7334 7256 7341 7352
refl 7328
law 7354
subst 7331 7327 7256 7353 7355
+ 6748 6771
+ 6747 6802
= 7357 7358
spec 7349 6722 7350
spec 7359 6915 7360
subst 7326 7328 7257 7356 7361
refl 7322
law 7363
subst 7325 7321 7257 7362 7364
+ 6748 6764
+ 6745 6802
= 7366 7367
spec 7349 64 7350
spec 7368 7248 7369
subst 7320 7322 7258 7365 7370
refl 7316
law 7372
subst 7319 7315 7258 7371 7373
+ 7172 1
+ 17 6802
= 7375 7376
spec 2196 6723 2197
spec 7377 7249 7378
subst 7254 7316 7259 7374 7379
subst 7254 7259 7170 7314 7380
* 51 6788
* 7240 6788
+ 7382 7383
* 51 7172
* 7244 7172
+ 7385 7386
= 7387 1
+ 6788 7383
+ 7172 7386
= 7390 7375
= 7386 1
+ 6722 6727
+ 7123 7393
+ 6747 6752
+ 7125 7395
= 7396 1
+ 6724 7393
+ 64 7398
+ 6749 7395
+ 6745 7400
= 7401 6764
+ 6749 6771
+ 6747 6778
= 7403 7404
+ 6845 1
+ 5 7406
= 6848 7407
all 7408
spec 34 6724 1027
spec 7409 6722 7410
spec 7405 6727 7411
refl 7399
law 7413
subst 7402 7398 7248 7412 7414
spec 7128 7393 7129
subst 7397 7399 7249 7415 7416
* 7239 6788
+ 7133 7418
* 5 7172
* 7243 7172
+ 7420 7421
= 7422 1
+ 7123 7418
+ 7125 7421
= 7425 7126
= 7421 1
* 7239 5
* 7239 6723
+ 7428 7429
* 7243 17
* 7243 6748
+ 7431 7432
= 7433 1
+ 6722 7429
+ 6747 7432
= 7436 6771
= 7432 1
* 112 6723
* 1 7439
* 127 6748
* 5 7441
= 7442 59
= 7441 1
* 348 112
* 6716 127
= 7446 6584
refl 7445
law 7448
subst 7447 348 6723 7144 7449
= 1 7446
* 6716 1
* 127 238
= 7452 7453
all 6606
spec 86 112 1027
spec 7455 17 7456
spec 7454 112 7457
subst 7451 7445 7439 7458 7449
subst 7444 7445 6971 7450 7459
subst 7444 6971 6726 6985 7460
refl 7440
law 7462
subst 7443 7439 6726 7461 7463
* 7243 1
* 5 6592
= 7465 7466
spec 85 112 6589
spec 7467 6723 7468
subst 7438 7440 6727 7464 7469
refl 7435
law 7471
subst 7437 7429 6727 7470 7472
+ 1 7432
= 7433 7474
= 7431 1
* 1 148
* 5 146
= 7478 59
spec 7142 5 7143
refl 7477
law 7481
subst 7479 148 6721 7480 7482
spec 7467 5 7468
subst 7476 7477 6722 7483 7484
refl 7430
law 7486
subst 7475 7428 6722 7485 7487
subst 7434 7435 7393 7473 7488
* 7243 25
+ 7431 7465
= 7490 7491
* 17 364
* 7493 8
* 7493 5
* 7493 1
+ 7495 7496
= 7494 7497
all 7498
spec 74 7239 1027
spec 7499 5 7500
spec 7492 6723 7501
subst 7427 7430 7393 7489 7502
refl 7424
law 7504
subst 7426 7418 7393 7503 7505
+ 1 7421
= 7422 7507
refl 7419
law 7509
subst 7508 7133 7123 7138 7510
subst 7423 7424 7394 7506 7511
* 7244 1
+ 59 7465
= 7513 7514
spec 79 7239 6164
spec 7515 6788 7516
subst 7392 7419 7394 7512 7517
subst 7392 7394 7249 7417 7518
refl 7389
law 7520
subst 7391 7383 7249 7519 7521
+ 1 7386
= 7387 7523
= 7385 1
* 51 6723
+ 864 7526
* 51 6748
+ 761 7528
= 7529 1
+ 5 7526
+ 17 7528
= 7532 25
spec 56 6723 1027
refl 7531
law 7535
subst 7533 7526 6723 7534 7536
+ 1 7528
= 7529 7538
spec 56 5 1027
refl 7527
law 7541
subst 7539 864 5 7540 7542
subst 7530 7531 6788 7537 7543
* 51 25
+ 761 55
= 7545 7546
* 51 8
+ 864 55
= 7548 7549
all 7550
spec 74 51 1027
spec 7551 5 7552
spec 7547 6723 7553
subst 7525 7527 6788 7544 7554
refl 7384
law 7556
subst 7524 7382 6788 7555 7557
subst 7388 7389 7250 7522 7558
* 7245 1
+ 55 7513
= 7560 7561
spec 6255 7240 6256
spec 7562 6788 7563
subst 7247 7384 7250 7559 7564
subst 7247 7250 7170 7381 7565
* 7241 445
* 7245 6717
= 7568 7560
refl 7567
law 7570
subst 7569 445 6788 7148 7571
* 1 6717
= 6718 7573
= 666 1
+ 7240 51
+ 7244 51
= 7577 1
+ 51 7239
+ 1 7579
+ 5 216
= 7581 2209
spec 34 1 1027
spec 33 51 7583
spec 7582 7239 7584
+ 7239 51
+ 1 7586
+ 7243 51
+ 5 7588
= 7589 8
+ 7243 1
+ 1 7243
= 7591 7592
spec 15 7239 1027
spec 7593 51 7594
refl 7587
law 7596
subst 7590 7586 7579 7595 7597
+ 7244 1
+ 5 7591
= 7599 7600
spec 22 7239 6034
spec 7601 51 7602
subst 7578 7587 7580 7598 7603
subst 7578 7580 7241 7585 7604
s 7240
= 1 7577
+ 7240 0
s 7608
+ 7244 0
s 7610
= 7611 193
add0 7240
law 7613
refl 7609
law 7615
subst 7612 7608 7240 7614 7616
addS 7240 0
law 7618
subst 7578 7609 7606 7617 7619
refl 7576
law 7621
subst 7607 7576 7606 7620 7622
= 666 193
= 568 1
* 6890 1
* 6233 5
= 7627 1
+ 55 238
+ 864 6946
= 7630 1
+ 1 238
+ 5 6946
= 7633 8
spec 7142 1 7143
refl 7632
law 7636
subst 7634 238 7239 7635 7637
+ 1 6946
= 7630 7639
refl 7629
law 7641
subst 7640 55 1 6651 7642
subst 7631 7632 7240 7638 7643
* 6233 1
+ 55 6592
= 7645 7646
spec 6255 112 6256
spec 7647 1 7648
subst 7628 7629 7240 7644 7649
= 568 64
refl 288
law 7652
subst 7651 283 6890 7116 7653
subst 7625 7626 7240 7650 7654
refl 444
law 7656
subst 7624 288 7240 7655 7657
subst 7575 7606 7576 7623 7658
subst 7575 7576 7241 7605 7659
refl 446
law 7661
subst 7574 444 7241 7660 7662
subst 7238 7567 7242 7572 7663
subst 7238 7242 7170 7566 7664
refl 447
law 7666
subst 7237 446 7170 7665 7667
subst 6720 7171 6733 7236 7668
subst 6720 6733 451 7166 7669
gen 7670
gen 7671
gen 7672
gen 7673
mp 456 6715 7674
intro 7675
imp 423 5439
all 7677
imp 7678 89
all 7679
imp 7680 89
imp 204 7681
all 7682
spec 7682 1 1027
spec 92 1 1027
mp 92 7684 7685
intro 7686
imp 287 5439
all 7688
imp 7689 89
all 7690
imp 7691 89
imp 379 7692
imp 7682 7693
all 7694
= 7 0
imp 7696 89
all 7697
imp 7698 89
imp 7699 434
all 7700
imp 7701 89
all 7702
imp 7703 89
imp 97 7704
ind 7682
* 6 112
s 7707
* 7708 1
* 303 0
s 7710
= 7709 7711
imp 7712 89
all 7713
imp 7714 89
imp 7699 7715
all 7716
spec 7702 0 1027
spec 181 1 1027
imp 97 186
imp 3928 7720
= 665 17
imp 7722 89
all 7723
imp 7724 89
imp 108 2577
imp 7725 7726
all 7727
spec 125 193 1027
spec 7728 0 7729
spec 7721 1 7730
mp 7699 7731 1027
spec 97 1 1027
mp 97 7732 7733
mp 180 7719 7734
intro 7735
dne 7736
intro 7737
gen 7738
mp 7717 7718 7739
intro 7740
intro 7741
mp 7705 7706 7742
spec 4628 5 4629
mp 102 7744 4631
mp 379 7745 1027
mp 204 1027 7746
= 7 561
imp 7748 89
all 7749
imp 7750 89
* 4056 17
s 7752
= 5449 7753
imp 7754 89
all 7755
imp 7756 89
imp 7751 7757
all 7758
imp 7759 89
all 7760
imp 7761 89
* 384 5
= 7763 5660
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
= 169 112
imp 7770 89
all 7771
imp 7772 89
= 113 112
imp 7774 89
all 7775
imp 7776 89
* 514 5
= 7778 5671
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 5432 7785
imp 5599 7786
imp 4054 7787
imp 4047 7788
imp 1253 4104
imp 229 7790
all 7791
* 685 5
s 5703
= 7793 7794
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 379 7801
imp 4193 7802
imp 7792 7803
imp 4100 7804
all 7805
= 216 519
imp 7807 89
all 7808
imp 7809 89
= 59 690
imp 7811 89
all 7812
imp 7813 89
imp 363 7814
imp 229 7815
all 7816
* 3356 5
* 4285 1
s 7819
= 7818 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 379 7827
imp 375 7828
imp 7817 7829
imp 7810 7830
all 7831
all 7832
spec 400 112 1027
spec 7833 17 7834
spec 7806 17 7835
spec 7789 5 7836
mp 359 7837 1027
mp 371 7838 1027
spec 92 17 1027
mp 7777 7839 7840
mp 7773 7841 1027
= 7 563
imp 7843 89
all 7844
imp 7845 89
* 5799 17
s 7847
= 5831 7848
imp 7849 89
all 7850
imp 7851 89
imp 7846 7852
all 7853
imp 7854 89
all 7855
imp 7856 89
= 7 3495
imp 7858 89
all 7859
imp 7860 89
* 4376 1
* 4407 17
s 7863
= 7862 7864
imp 7865 89
all 7866
imp 7867 89
imp 7861 7868
all 7869
imp 7870 89
all 7871
imp 7872 89
* 127 7848
+ 7874 17
* 5799 7875
s 7876
= 5831 7877
imp 7878 89
all 7879
imp 7880 89
imp 7846 7881
all 7882
* 17 5660
+ 7884 1
spec 7871 7885 1027
* 3356 1
= 7887 5
imp 7888 89
all 7889
imp 7890 89
s 5907
* 5498 7892
* 112 7892
+ 7894 5
* 4056 7895
s 7896
= 1 7877
* 5799 1
s 7899
* 127 7900
+ 7901 1
* 5799 7902
s 7903
* 5801 7900
= 7904 7905
* 4407 1
s 7907
* 5 7908
+ 7909 1
* 4407 7910
s 7911
* 4407 5
s 7913
* 7914 7908
= 7912 7915
all 7916
spec 411 4056 1027
spec 7917 112 7918
spec 7906 5 7919
refl 7897
law 7921
subst 7898 7897 7893 7920 7922
imp 1382 89
* 5801 7848
= 5831 7925
imp 7926 89
all 7927
imp 7928 89
* 4407 364
s 7930
= 7887 7931
imp 7932 89
all 7933
imp 7934 89
* 7931 5
= 7887 7936
imp 7937 89
all 7938
imp 7939 89
imp 7935 7940
= 5751 17
imp 7942 89
all 7943
imp 7944 89
= 5751 69
imp 7946 89
all 7947
imp 7948 89
imp 7945 7949
all 7950
* 193 512
s 7952
spec 249 7953 1027
spec 7951 5498 7954
spec 7941 7892 7955
= 7 364
imp 7957 89
all 7958
imp 7959 89
= 7862 7931
imp 7961 89
all 7962
imp 7963 89
imp 5828 7964
spec 7965 1 1027
spec 209 127 5386
spec 252 1 1027
spec 251 127 7968
mp 7846 7969 1027
mp 2388 7967 7970
mp 7924 7971 1027
mp 7960 7966 7972
mp 5835 7956 7973
mp 7929 1027 7974
intro 7975
* 4407 112
s 7977
* 7931 7978
= 7862 7979
imp 7980 89
all 7981
imp 7982 89
subst 742 1 127 1027 4977
* 3495 690
s 7985
* 7986 1
= 7987 5
imp 7988 89
all 7989
imp 7990 89
* 7892 5498
= 1 7925
* 5801 1
* 1 5801
= 7994 7995
spec 66 5498 1027
spec 7996 7892 7997
refl 7893
law 7999
subst 7993 7893 7992 7998 8000
* 563 519
s 8002
* 8003 1
= 8004 7848
imp 8005 89
all 8006
imp 8007 89
= 7987 7978
imp 8009 89
all 8010
imp 8011 89
* 7978 5
= 7987 8013
imp 8014 89
all 8015
imp 8016 89
imp 8012 8017
* 3697 1119
s 8019
* 8020 1
= 8021 17
imp 8022 89
all 8023
imp 8024 89
= 8021 69
imp 8026 89
all 8027
imp 8028 89
imp 8025 8029
all 8030
* 561 512
s 8032
spec 249 8033 1027
spec 8031 7892 8034
spec 8018 5498 8035
* 8033 17
= 8037 7892
spec 8006 17 1027
mp 8038 8039 1027
intro 8040
mp 8008 8036 8041
subst 7991 7992 7893 8001 8042
subst 7983 127 1 7984 8043
mp 7929 1027 8044
intro 8045
mp 7924 7976 8046
intro 8047
dne 8048
subst 7891 7893 7897 7923 8049
intro 8050
gen 8051
mp 7883 7886 8052
intro 8053
mp 7873 1027 8054
intro 8055
gen 8056
mp 7766 1027 8057
intro 8058
dne 8059
mp 7857 1027 8060
intro 8061
gen 8062
mp 7769 7842 8063
intro 8064
dne 8065
mp 7762 1027 8066
intro 8067
gen 8068
mp 7680 7747 8069
intro 8070
dne 8071
intro 8072
intro 8073
gen 8074
mp 7695 7743 8075
mp 7683 7687 8076
intro 8077
intro 8078
gen 8079
gen 8080
mp 443 7676 8081
intro 8082
s 148
* 17 8084
+ 8085 5
* 112 8086
s 8087
= 8088 1
* 17 17
* 5 8090
* 1 8091
* 1 17
+ 8093 6745
+ 8092 8094
+ 51 8095
s 348
* 8097 8084
= 1 8098
= 8098 1
+ 51 6745
+ 51 8093
* 8101 8102
+ 51 6723
+ 51 6721
* 8104 8105
= 8106 1
+ 8092 6745
+ 8102 8108
* 5 6726
+ 8110 6723
+ 8105 8111
= 8112 1
+ 8093 8108
+ 51 8114
+ 6721 8111
+ 51 8116
= 8117 216
+ 8110 1
+ 6721 8119
+ 6721 1
+ 8110 8121
= 8120 8122
+ 6746 8
+ 6746 1
+ 5 8125
= 8124 8126
all 8127
spec 34 8093 1027
spec 8128 8092 8129
spec 8123 6745 8130
refl 8115
law 8132
subst 8118 8114 8095 8131 8133
+ 8105 1
+ 51 8121
= 8135 8136
spec 2211 8093 2212
spec 8137 8108 8138
subst 8113 8115 8096 8134 8139
* 51 8102
* 6745 8102
+ 8141 8142
* 51 8105
* 6723 8105
+ 8144 8145
= 8146 1
+ 8102 8142
+ 8105 8145
= 8149 8135
= 8145 1
+ 6745 8092
+ 6723 1
+ 1 6723
= 8153 8154
spec 15 6745 1027
spec 8155 8092 8156
* 6745 8093
+ 7043 8158
* 6723 51
* 6723 6721
+ 8160 8161
= 8162 1
+ 6745 8158
+ 6723 8161
= 8165 8153
= 8161 1
* 1 8090
* 5 8168
* 5 6725
* 17 8170
= 8171 1
* 64 8090
spec 7052 8090 7053
* 59 8090
* 69 6725
* 1 6725
= 8176 8177
= 70 8093
spec 66 5 1027
spec 8179 1 8180
refl 8175
law 8182
subst 8178 59 64 8181 8183
= 1 8176
* 148 1
* 112 59
= 8186 8187
all 8188
spec 86 5 1027
spec 8189 1 8190
spec 84 8090 8191
subst 8185 8175 8169 8192 8183
subst 8172 8175 8173 8184 8193
subst 8172 8173 8092 8174 8194
* 17 8093
* 5 8196
* 112 6721
* 17 8198
= 8199 70
= 8198 1
* 8093 17
* 6721 1
* 5 238
= 8203 8204
spec 85 17 6589
spec 8205 17 8206
* 70 17
* 148 112
= 8209 7239
= 238 7239
spec 66 17 1027
spec 8211 1 8212
refl 8208
law 8214
subst 8210 70 8093 8213 8215
= 1 8209
spec 6982 1 6983
spec 8188 17 8218
subst 8217 8208 8196 8219 8215
subst 8201 8208 8202 8216 8220
subst 8201 8202 8168 8207 8221
refl 8197
law 8223
subst 8200 8196 8168 8222 8224
* 17 238
= 7070 8226
spec 8189 17 8190
spec 8227 8093 8228
subst 8167 8197 8169 8225 8229
subst 8167 8169 8092 8195 8230
refl 8164
law 8232
subst 8166 8158 8092 8231 8233
+ 1 8161
= 8162 8235
spec 53 6745 1027
refl 8159
law 8238
subst 8236 7043 6745 8237 8239
subst 8163 8164 8152 8234 8240
* 6723 216
+ 8160 7070
= 8242 8243
* 6748 8
* 6748 5
+ 8246 6976
= 8245 8247
all 8248
spec 74 6745 1027
spec 8249 51 8250
spec 8244 8093 8251
subst 8151 8159 8152 8241 8252
subst 8151 8152 8108 8157 8253
refl 8148
law 8255
subst 8150 8142 8108 8254 8256
+ 1 8145
= 8146 8258
= 8144 1
* 51 51
* 51 8093
+ 8261 8262
* 51 6721
+ 8261 8264
= 8265 1
+ 51 8262
+ 51 8264
= 8268 216
spec 56 8093 1027
refl 8267
law 8271
subst 8269 8262 8093 8270 8272
+ 1 8264
= 8265 8274
spec 56 51 1027
refl 8263
law 8277
subst 8275 8261 51 8276 8278
subst 8266 8267 8102 8273 8279
* 51 216
+ 8261 55
= 8281 8282
spec 7551 51 7552
spec 8283 8093 8284
subst 8260 8263 8102 8280 8285
refl 8143
law 8287
subst 8259 8141 8102 8286 8288
subst 8147 8148 8109 8257 8289
* 8104 1
+ 55 7070
= 8291 8292
spec 6255 6745 6256
spec 8293 8102 8294
subst 8107 8143 8109 8290 8295
subst 8107 8109 8096 8140 8296
* 8101 402
* 8104 8084
= 8299 8291
= 8084 1
+ 8093 51
+ 1 6721
= 8121 8303
spec 15 8093 1027
spec 8304 51 8305
s 8093
+ 6721 51
= 1 8308
= 8308 1
+ 8093 0
s 8311
+ 6721 0
s 8313
= 8314 193
add0 8093
law 8316
refl 8312
law 8318
subst 8315 8311 8093 8317 8319
addS 8093 0
law 8321
subst 8310 8312 8307 8320 8322
refl 8302
law 8324
subst 8309 8302 8307 8323 8325
= 8084 193
refl 402
law 8328
subst 8327 70 8093 8213 8329
subst 8301 8307 8302 8326 8330
subst 8301 8302 8102 8306 8331
refl 8298
law 8333
subst 8300 402 8102 8332 8334
* 1 8084
= 8098 8336
= 8097 1
+ 6745 51
spec 8155 51 8156
s 6745
+ 6723 51
= 1 8342
= 8342 1
+ 6745 0
s 8345
+ 6723 0
s 8347
= 8348 193
add0 6745
law 8350
refl 8346
law 8352
subst 8349 8345 6745 8351 8353
addS 6745 0
law 8355
subst 8344 8346 8341 8354 8356
refl 8339
law 8358
subst 8343 8339 8341 8357 8359
= 8097 193
spec 8211 5 8212
refl 407
law 8363
subst 8361 69 6745 8362 8364
subst 8338 8341 8339 8360 8365
subst 8338 8339 8101 8340 8366
refl 408
law 8368
subst 8337 407 8101 8367 8369
subst 8100 8298 8103 8335 8370
subst 8100 8103 8096 8297 8371
subst 8099 408 8096 8372 8369
+ 8095 51
+ 6721 6723
+ 8110 8375
+ 8376 51
= 8377 1
+ 51 8094
+ 8092 8379
+ 8110 216
+ 51 8119
= 8381 8382
* 17 6751
+ 8384 8
+ 8384 1
+ 5 8386
= 8385 8387
all 8388
spec 34 8092 1027
spec 8389 51 8390
spec 8383 8094 8391
+ 8094 51
+ 8092 8393
+ 8375 51
+ 8110 8395
= 8396 8119
= 8395 1
+ 8093 8101
+ 6721 216
= 8400 8136
spec 8128 51 8129
spec 8401 6745 8402
+ 8093 8339
+ 6721 8342
= 8405 8121
refl 8404
law 8407
subst 8406 8339 8101 8340 8408
+ 8375 1
+ 6721 8153
= 8410 8411
+ 6746 5
+ 8413 1
= 8414 8124
all 8415
spec 23 8093 1027
spec 8416 6745 8417
spec 8412 51 8418
subst 8398 8404 8399 8409 8419
subst 8398 8399 8379 8403 8420
refl 8394
law 8422
subst 8397 8393 8379 8421 8423
+ 8376 1
+ 8110 8410
= 8425 8426
+ 8384 5
+ 8428 1
= 8429 8385
all 8430
spec 23 8092 1027
spec 8431 8094 8432
spec 8427 51 8433
subst 8378 8394 8380 8424 8434
subst 8378 8380 8096 8392 8435
s 8095
= 1 8377
+ 8095 0
s 8439
+ 8376 0
s 8441
= 8442 193
add0 8095
law 8444
refl 8440
law 8446
subst 8443 8439 8095 8445 8447
addS 8095 0
law 8449
subst 8378 8440 8437 8448 8450
refl 8374
law 8452
subst 8438 8374 8437 8451 8453
= 8088 193
= 8087 1
* 1 6745
+ 8457 5
+ 1 8458
* 17 8459
* 5 6723
+ 8461 17
+ 5 8462
* 112 8463
= 8464 1
* 17 8458
+ 70 8466
* 112 8462
+ 148 8468
= 8469 1
+ 8093 8466
+ 6721 8468
= 8472 8121
= 8468 1
* 17 8457
+ 8475 69
* 112 8461
+ 8477 348
= 8478 1
+ 8092 69
+ 8110 348
= 8481 8119
refl 8480
law 8483
subst 8482 69 6745 8362 8484
+ 1 348
= 8478 8486
= 8477 1
* 17 6745
* 1 8489
* 5 7439
= 8491 59
= 7439 1
* 6745 17
spec 8227 17 8228
* 69 17
= 7445 7239
refl 8496
law 8498
subst 8497 69 6745 8362 8499
= 1 7445
* 348 1
* 112 70
= 8502 8503
spec 6982 5 6983
spec 8504 17 8505
subst 8501 8496 8489 8506 8499
subst 8493 8496 8494 8500 8507
subst 8493 8494 8091 8495 8508
refl 8490
law 8510
subst 8492 8489 8091 8509 8511
* 8093 6745
spec 8205 6745 8206
* 70 6745
* 148 6723
= 8516 6724
refl 8515
law 8518
subst 8517 70 8093 8213 8519
= 1 8516
spec 8188 6745 8218
subst 8521 8515 8475 8522 8519
subst 8488 8515 8513 8520 8523
subst 8488 8513 8490 8514 8524
subst 8488 8490 8092 8512 8525
refl 8476
law 8527
subst 8487 8475 8092 8526 8528
subst 8479 8480 8108 8485 8529
+ 8461 1
* 112 8531
+ 8477 238
= 8532 8533
spec 6949 8457 6950
spec 8534 5 8535
subst 8474 8476 8108 8530 8536
refl 8471
law 8538
subst 8473 8466 8108 8537 8539
+ 1 8468
= 8469 8541
refl 8467
law 8543
subst 8542 70 8093 8213 8544
subst 8470 8471 8114 8540 8545
spec 6949 1 6950
spec 6100 8458 8547
subst 8465 8467 8114 8546 8548
subst 8465 8114 8095 8131 8549
= 8087 238
= 8086 1
+ 8458 1
+ 8462 5
= 8554 1
+ 8457 13
+ 8461 8
+ 5 8531
= 8557 8558
* 17 6748
+ 8560 8
+ 8560 1
+ 5 8562
= 8561 8563
all 8564
spec 34 8457 1027
spec 8565 1 8566
spec 8559 5 8567
+ 8457 8
+ 8461 18
= 8570 8531
refl 8569
law 8572
subst 8571 8 13 6300 8573
+ 8462 1
+ 8461 25
= 8575 8576
+ 8560 5
+ 8578 1
= 8579 8561
all 8580
spec 23 8457 1027
spec 8581 5 8582
spec 8577 1 8583
subst 8555 8569 8556 8574 8584
subst 8555 8556 8459 8568 8585
= 8086 13
= 8085 1
* 5 8102
* 17 8105
= 8590 1
+ 5 8457
spec 2187 8457 2188
* 5 8093
+ 6084 8594
* 17 6721
+ 6087 8596
= 8597 1
+ 5 8594
+ 17 8596
= 8600 25
= 8596 1
* 64 17
spec 7052 17 7053
* 59 17
* 69 112
= 8606 7239
refl 8605
law 8608
subst 8607 59 64 8181 8609
= 1 8606
spec 84 17 8191
subst 8611 8605 8594 8612 8609
subst 8602 8605 8603 8610 8613
subst 8602 8603 8457 8604 8614
refl 8599
law 8616
subst 8601 8594 8457 8615 8617
+ 1 8596
= 8597 8619
refl 8595
law 8621
subst 8620 6084 5 6110 8622
subst 8598 8599 8592 8618 8623
spec 6117 8093 6118
subst 8591 8595 8592 8624 8625
subst 8591 8592 8458 8593 8626
= 8085 70
refl 403
law 8629
subst 8628 402 8102 8332 8630
subst 8588 8589 8458 8627 8631
refl 404
law 8633
subst 8587 403 8458 8632 8634
subst 8552 8553 8459 8586 8635
refl 405
law 8637
subst 8551 404 8459 8636 8638
subst 8456 8460 8095 8550 8639
refl 406
law 8641
subst 8455 405 8095 8640 8642
subst 8089 8437 8374 8454 8643
subst 8089 8374 8096 8436 8644
subst 8089 8096 408 8373 8645
gen 8646
gen 8647
gen 8648
mp 412 8083 8649
intro 8650
* 1523 5
* 8033 1
s 8653
= 8652 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
= 58 364
imp 8662 89
all 8663
spec 4053 193 1027
spec 220 1 1027
mp 220 8665 8666
= 113 127
imp 8668 89
all 8669
imp 8670 89
imp 635 186
imp 3894 8672
spec 7728 17 7729
spec 8673 112 8674
+ 193 5
= 8676 17
spec 421 5 1027
+ 6 17
= 8679 1
+ 51 13
+ 168 5
= 1 8682
= 8682 1
+ 2297 5
= 8685 1
+ 51 18
= 8687 216
refl 2209
law 8689
subst 8688 8 13 6300 8690
spec 2308 1 2309
subst 8686 2209 8681 8691 8692
= 8682 13
refl 7
law 8695
subst 8694 6 2170 2334 8696
subst 8684 2208 8681 8693 8697
subst 8683 7 8681 8698 8696
+ 216 5
spec 2211 1 2212
spec 2210 5 8701
= 8679 42
= 6 1
+ 1 51
spec 15 1 1027
spec 14 51 8706
= 1 2182
= 2182 1
s 2645
= 2319 193
add0 1
law 8712
refl 8710
law 8714
subst 8711 2645 1 8713 8715
addS 1 0
law 8717
subst 8709 8710 193 8716 8718
refl 8705
law 8720
subst 8708 8705 193 8719 8721
subst 8704 8705 216 8707 8722
refl 8676
law 8724
subst 8703 193 216 8723 8725
subst 8680 8700 8681 8702 8726
subst 8680 8681 7 8699 8727
subst 8680 7 17 1027 8728
mp 8677 8678 8729
intro 8730
mp 423 8675 8731
mp 8671 8732 1027
mp 5432 8667 8733
* 4219 5
s 8004
= 8735 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
* 1523 1
* 1522 1522
* 1522 8745
s 8746
= 8744 8747
imp 8748 89
all 8749
= 216 1522
imp 8751 89
all 8752
imp 8753 89
spec 346 380 1027
= 216 568
imp 8756 89
all 8757
imp 8758 89
imp 229 8759
imp 5607 8760
spec 236 168 1027
spec 8761 364 8762
mp 5603 8763 5638
mp 4100 8764 1027
mp 8754 8755 8765
* 563 690
s 8767
* 8768 5
s 7987
= 8769 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
* 561 17
* 561 4218
* 8778 8779
+ 8780 5
* 4219 8781
= 8782 8736
imp 8783 89
all 8784
imp 8785 89
* 283 5
* 283 1522
* 8787 8788
+ 8789 1
spec 8775 8790 1027
* 1523 8790
* 8033 8789
s 8793
= 8792 8794
spec 8784 8789 1027
= 8782 1
* 1523 8789
+ 8798 8744
* 4219 8780
+ 8800 8735
= 8801 1
+ 8798 8747
* 4218 4218
* 4218 8804
s 8805
+ 8800 8806
= 8807 1
* 513 8789
s 8809
+ 8798 8810
* 4108 8780
s 8812
+ 8800 8813
= 8814 1
+ 1523 513
* 8816 8789
s 8817
+ 4219 4108
* 8819 8780
s 8820
* 1 8780
s 8822
= 8821 8823
= 1 8003
= 8003 1
+ 283 168
* 8827 512
s 8828
+ 561 283
* 8830 519
s 8831
= 8832 1
+ 1522 513
s 8834
= 1 8819
+ 4219 1
+ 4218 1
s 8838
= 8837 8839
spec 11 1522 1027
spec 8840 513 8841
refl 8816
law 8843
subst 8836 8816 8835 8842 8844
= 8832 193
* 8830 1
+ 571 288
= 8847 8848
+ 563 5
* 8850 1
+ 4852 59
= 8851 8852
all 8853
spec 80 283 1027
spec 8854 168 8855
spec 8849 512 8856
refl 8829
law 8858
subst 8846 8828 8834 8857 8859
subst 8833 8835 8816 8845 8860
* 1 519
s 8862
= 8003 8863
+ 283 17
s 8865
= 1 8830
addS 283 17
law 8868
refl 8827
law 8870
subst 8867 8827 8866 8869 8871
= 563 193
+ 561 112
= 1 8874
refl 8865
law 8876
subst 8875 8865 127 1027 8877
refl 561
law 8879
subst 8873 127 8865 8878 8880
subst 6263 8866 8827 8872 8881
refl 8033
law 8883
subst 8864 561 8827 8882 8884
subst 8826 8829 8816 8861 8885
subst 8825 8033 8816 8886 8884
refl 8818
law 8888
subst 8824 8816 8033 8887 8889
+ 8798 8809
s 8891
+ 8800 8812
s 8893
= 8894 193
= 1 8820
* 8819 1
* 4219 1
* 4108 1
+ 8898 8899
= 8897 8900
+ 8768 5
* 8902 1
* 8768 1
+ 8904 59
= 8903 8905
all 8906
spec 80 1523 1027
spec 8907 513 8908
spec 8901 8789 8909
refl 8817
law 8911
subst 8896 8817 8891 8910 8912
refl 8892
law 8914
subst 8895 8891 8817 8913 8915
addS 8798 8809
law 8917
subst 8815 8892 8818 8916 8918
subst 8815 8818 8794 8890 8919
+ 8800 193
= 8807 8921
= 1 8812
= 8812 1
* 168 8787
* 512 8788
* 8925 8926
* 519 8779
* 1 8928
= 8929 8805
* 283 8778
= 1 8931
= 8931 1
* 168 5
* 283 8934
* 283 17
* 561 8936
= 8937 571
refl 8935
law 8939
subst 8938 8934 512 1027 8940
+ 8461 6721
+ 6745 8942
+ 5 8943
= 1 8937
= 8937 1
+ 5 6745
* 6890 8947
* 6233 6728
= 8949 1
+ 8947 8942
+ 6728 1
+ 17 8153
= 8952 8953
spec 2196 6745 2197
spec 8954 8942 8955
* 51 8947
* 112 8947
+ 8957 8958
* 51 6728
* 127 6728
+ 8960 8961
= 8962 1
+ 8947 8958
+ 6728 8961
= 8965 8952
= 8961 1
+ 6721 8461
+ 1 6746
= 8125 8969
spec 15 6721 1027
spec 8970 8461 8971
* 112 6745
+ 148 8973
* 127 6723
+ 146 8975
= 8976 1
+ 6721 8973
+ 6746 8975
= 8979 8125
= 8975 1
* 5 348
* 17 6716
= 8983 70
refl 8982
law 8985
subst 8984 348 6723 7144 8986
* 6721 17
* 6746 1
* 17 6592
= 8989 8990
spec 8189 112 8190
spec 8991 17 8992
* 148 17
* 146 112
= 8995 7239
refl 8994
law 8997
subst 8996 148 6721 7480 8998
= 1 8995
* 146 1
* 127 70
= 9001 9002
spec 7455 5 7456
spec 9003 17 9004
subst 9000 8994 8973 9005 8998
subst 8981 8994 8988 8999 9006
subst 8981 8988 8982 8993 9007
subst 8981 8982 8461 8987 9008
refl 8978
law 9010
subst 8980 8973 8461 9009 9011
+ 1 8975
= 8976 9013
refl 8974
law 9015
subst 9014 148 6721 7480 9016
subst 8977 8978 8968 9012 9017
* 127 25
+ 146 6592
= 9019 9020
* 364 8
+ 6594 6249
= 9022 9023
all 9024
spec 74 112 1027
spec 9025 5 9026
spec 9021 6745 9027
subst 8967 8974 8968 9018 9028
subst 8967 8968 8942 8972 9029
refl 8964
law 9031
subst 8966 8958 8942 9030 9032
+ 1 8961
= 8962 9034
= 8960 1
* 51 6745
+ 864 9037
+ 761 7526
= 9039 1
+ 5 9037
+ 17 7526
= 9042 25
spec 56 6745 1027
refl 9041
law 9045
subst 9043 9037 6745 9044 9046
+ 1 7526
= 9039 9048
refl 9038
law 9050
subst 9049 864 5 7540 9051
subst 9040 9041 8947 9047 9052
spec 7547 6745 7553
subst 9036 9038 8947 9053 9054
refl 8959
law 9056
subst 9035 8957 8947 9055 9057
subst 8963 8964 8951 9033 9058
spec 7647 8947 7648
subst 8950 8959 8951 9059 9060
subst 8950 8951 8944 8956 9061
* 6890 8934
* 6233 8936
= 9064 7645
= 8936 1
* 2297 5
* 6890 17
= 9068 1
+ 864 69
+ 761 348
= 9071 1
+ 5 69
+ 17 348
= 9074 25
refl 9073
law 9076
subst 9075 69 6745 8362 9077
= 9071 8486
refl 9070
law 9080
subst 9079 864 5 7540 9081
subst 9072 9073 8947 9078 9082
= 7626 7629
spec 6255 17 6256
spec 9084 5 9085
subst 9069 9070 8947 9083 9086
= 8936 8093
= 283 1
spec 2502 51 2503
= 1 7098
= 7098 1
= 7103 193
add0 17
law 9094
refl 2321
law 9096
subst 9093 2320 17 9095 9097
addS 17 0
law 9099
subst 9092 2321 168 9098 9100
refl 2184
law 9102
subst 9091 2184 168 9101 9103
subst 9089 2184 2297 9090 9104
refl 8934
law 9106
subst 9088 168 2297 9105 9107
subst 9066 9067 8947 9087 9108
refl 9063
law 9110
subst 9065 8934 8947 9109 9111
* 1 8936
= 8937 9113
subst 9114 283 6890 7116 8940
subst 8946 9063 8948 9112 9115
subst 8946 8948 8944 9062 9116
subst 8945 8935 8944 9117 8940
+ 5 6721
* 2297 9119
+ 17 6746
* 6890 9121
= 9122 1
+ 6745 8461
+ 9119 9124
+ 6723 8560
+ 9121 9126
= 9127 1
+ 6721 9124
+ 5 9129
+ 6746 9126
+ 17 9131
= 9132 25
= 9131 1
+ 6745 8968
+ 6746 8560
+ 6723 9136
= 9137 8153
refl 9135
law 9139
subst 9138 8968 8942 8972 9140
+ 6746 8153
+ 6723 8125
= 9142 9143
+ 6861 8
+ 6861 1
+ 5 9146
= 9145 9147
all 9148
spec 34 6721 1027
spec 9149 6745 9150
spec 9144 8461 9151
subst 9134 9135 8943 9141 9152
refl 9130
law 9154
subst 9133 9129 8943 9153 9155
+ 9121 1
+ 17 8125
= 9157 9158
spec 2196 6721 2197
spec 9159 9124 9160
subst 9128 9130 8944 9156 9161
* 51 9119
* 17 9119
+ 9163 9164
* 51 9121
* 112 9121
+ 9166 9167
= 9168 1
+ 9119 9164
+ 9121 9167
= 9171 9157
= 9167 1
+ 69 8596
* 112 6746
+ 348 9175
= 9176 1
+ 6745 8596
+ 6723 9175
= 9179 8153
= 9175 1
* 6745 112
spec 8227 112 8228
* 348 127
= 9184 6584
refl 8606
law 9186
subst 9185 69 6745 8362 9187
= 1 9184
spec 8504 112 8505
subst 9189 8606 8596 9190 9187
subst 9181 8606 9182 9188 9191
subst 9181 9182 8461 9183 9192
refl 9178
law 9194
subst 9180 8596 8461 9193 9195
+ 1 9175
= 9176 9197
refl 9174
law 9199
subst 9198 69 6745 8362 9200
subst 9177 9178 9124 9196 9201
* 112 25
+ 348 238
= 9203 9204
spec 6949 5 6950
spec 9205 6721 9206
subst 9173 9174 9124 9202 9207
refl 9170
law 9209
subst 9172 9164 9124 9208 9210
+ 1 9167
= 9168 9212
= 9166 1
+ 864 8264
* 51 6746
+ 761 9216
= 9217 1
+ 5 8264
+ 17 9216
= 9220 25
spec 56 6721 1027
refl 9219
law 9223
subst 9221 8264 6721 9222 9224
+ 1 9216
= 9217 9226
refl 9215
law 9228
subst 9227 864 5 7540 9229
subst 9218 9219 9119 9225 9230
spec 7547 6721 7553
subst 9214 9215 9119 9231 9232
refl 9165
law 9234
subst 9213 9163 9119 9233 9235
subst 9169 9170 9125 9211 9236
spec 9084 9119 9085
subst 9123 9165 9125 9237 9238
subst 9123 9125 8944 9162 9239
* 2297 8787
* 6890 8778
= 9242 7626
= 8778 1
* 6890 5
* 6233 17
= 9246 1
+ 864 148
+ 761 146
= 9249 1
+ 5 148
+ 17 146
= 9252 25
refl 9251
law 9254
subst 9253 148 6721 7480 9255
+ 1 146
= 9249 9257
refl 9248
law 9259
subst 9258 864 5 7540 9260
subst 9250 9251 9119 9256 9261
spec 7647 5 7648
subst 9247 9248 9119 9262 9263
= 8778 8093
refl 8787
law 9266
subst 9265 283 6890 7116 9267
subst 9244 9245 9119 9264 9268
refl 9241
law 9270
subst 9243 8787 9119 9269 9271
* 1 8778
= 8931 9273
refl 8925
law 9275
subst 9274 168 2297 9105 9276
subst 8933 9241 9120 9272 9277
subst 8933 9120 8944 9240 9278
subst 8933 8944 8935 9118 9279
subst 8933 8935 1522 8941 9280
subst 8932 8925 1522 9281 9276
* 4218 1
= 9283 8805
= 1 8928
= 8928 1
* 512 283
* 9287 1522
* 519 561
* 9289 4218
* 1 4218
= 9290 9291
* 519 1
= 9293 8862
spec 66 512 1027
spec 9294 283 9295
refl 9288
law 9297
subst 9292 9287 1522 9296 9298
= 1 9290
* 9289 1
* 519 571
= 9301 9302
* 690 5
* 9304 1
* 690 59
= 9305 9306
all 9307
spec 86 512 1027
spec 9308 283 9309
spec 9303 1522 9310
subst 9300 9288 8926 9311 9298
subst 9286 9288 8745 9299 9312
refl 8926
law 9314
subst 9285 8926 8745 9313 9315
refl 8746
law 9317
subst 9284 8745 8926 9316 9318
subst 8930 1522 8925 9282 9319
* 8778 1
* 4108 9321
* 8931 9293
= 9322 9323
* 5720 59
* 690 1
* 568 9326
= 9325 9327
all 9328
* 4848 59
* 916 70
= 9330 9331
all 9332
all 9333
spec 354 168 1027
spec 9334 512 9335
spec 9329 8787 9336
spec 9324 8788 9337
subst 8924 8927 8746 9320 9338
refl 8809
law 9340
subst 8923 8809 8746 9339 9341
refl 8803
law 9343
subst 8922 8746 8809 9342 9344
subst 8808 8811 8794 8920 9345
+ 8800 1
= 8801 9347
refl 8799
law 9349
subst 9348 8744 8747 1027 9350
subst 8802 8803 8794 9346 9351
+ 8780 1
* 4219 9353
+ 8800 8898
= 9354 9355
* 8768 8
+ 8769 8904
= 9357 9358
all 9359
spec 74 1523 1027
spec 9360 8789 9361
spec 9356 1 9362
subst 8797 8799 8794 9352 9363
mp 8795 8796 9364
intro 9365
mp 8786 8791 9366
intro 9367
mp 8777 1027 9368
intro 9369
gen 9370
mp 8750 8766 9371
intro 9372
dne 9373
mp 8743 1027 9374
intro 9375
gen 9376
mp 8664 8734 9377
intro 9378
dne 9379
mp 8661 1027 9380
intro 9381
gen 9382
mp 378 1027 9383
intro 9384
dne 9385
intro 9386
intro 9387
intro 9388
intro 9389
gen 9390
gen 9391
gen 9392
gen 9393
mp 401 8651 9394
intro 9395
* 6716 69
= 9397 1
* 112 83
* 112 69
* 127 9400
= 9401 1
* 112 7051
* 146 148
= 1 9404
spec 9003 70 9004
refl 350
law 9407
subst 9405 350 9403 9406 9408
= 9401 6592
= 9400 1
* 17 148
= 1 9412
= 9412 1
= 9412 70
refl 7051
law 9416
subst 9415 70 8093 8213 9417
subst 9414 8594 8457 8615 9418
subst 9413 7051 8457 9419 9417
* 17 64
= 8973 1
* 1 69
= 8982 59
refl 9423
law 9425
subst 9424 69 6745 8362 9426
* 8093 5
spec 8205 5 8206
* 70 5
= 8994 8093
refl 9430
law 9432
subst 9431 70 8093 8213 9433
= 1 8994
spec 8188 5 8218
subst 9435 9430 9421 9436 9433
subst 9422 9430 9428 9434 9437
subst 9422 9428 9423 9429 9438
subst 9422 9423 8457 9427 9439
= 9400 238
refl 83
law 9442
subst 9441 59 64 8181 9443
subst 9411 9421 8457 9440 9444
subst 9411 8457 7051 9420 9445
refl 9399
law 9447
subst 9410 83 7051 9446 9448
subst 9402 9403 350 9409 9449
spec 7454 59 7457
subst 9398 9399 350 9450 9451
gen 9452
gen 9453
gen 9454
gen 9455
mp 355 9396 9456
intro 9457
spec 337 1 1027
mp 229 9459 1027
* 168 1
* 17 8090
s 9462
= 9461 9463
imp 9464 89
all 9465
imp 9466 89
s 59
* 6 9468
= 9469 341
spec 9465 9468 1027
s 64
* 193 9472
* 1 1
* 1 9474
s 9475
= 9473 9476
subst 750 5 193 1027 2603
s 6
* 6 5
s 9480
* 9479 9481
= 9482 1
+ 9474 9475
+ 9474 9484
+ 9474 9485
+ 1 9486
+ 1 9487
+ 1 9488
+ 51 9489
+ 51 9490
* 193 193
* 193 9492
s 9493
* 6 6
* 6 9495
s 9496
= 1 9497
= 9497 1
+ 9490 51
+ 339 340
+ 339 9501
+ 339 9502
+ 5 9503
+ 5 9504
+ 5 9505
+ 51 9506
+ 9507 51
= 9508 1
+ 9489 51
+ 51 9510
+ 9506 51
+ 51 9512
= 9513 216
= 9512 1
+ 51 9488
+ 1 9516
spec 7582 9488 7584
+ 9488 51
+ 1 9519
+ 9505 51
+ 5 9521
= 9522 8
= 9521 1
+ 51 9487
+ 1 9525
spec 7582 9487 7584
+ 9487 51
+ 1 9528
+ 9504 51
+ 5 9530
= 9531 8
= 9530 1
+ 51 9486
+ 1 9534
spec 7582 9486 7584
+ 9486 51
+ 1 9537
+ 9503 51
+ 5 9539
= 9540 8
= 9539 1
+ 51 9485
+ 9474 9543
+ 339 216
+ 339 1
+ 51 9546
= 9545 9547
+ 8090 8
+ 8090 1
+ 5 9550
= 9549 9551
all 9552
spec 34 9474 1027
spec 9553 51 9554
spec 9548 9485 9555
+ 9485 51
+ 9474 9557
+ 9502 51
+ 339 9559
= 9560 9546
= 9559 1
+ 51 9484
+ 9474 9563
spec 9548 9484 9555
+ 9484 51
+ 9474 9566
+ 9501 51
+ 339 9568
= 9569 9546
= 9568 1
+ 51 9475
+ 9474 9572
spec 9548 9475 9555
+ 9475 51
+ 9474 9575
+ 340 51
+ 339 9577
= 9578 9546
+ 340 1
+ 1 340
= 9580 9581
spec 15 9475 1027
spec 9582 51 9583
refl 9576
law 9585
subst 9579 9575 9572 9584 9586
+ 9501 1
+ 339 9580
= 9588 9589
+ 8090 5
+ 9591 1
= 9592 9549
all 9593
spec 23 9474 1027
spec 9594 9475 9595
spec 9590 51 9596
subst 9571 9576 9573 9587 9597
subst 9571 9573 9563 9574 9598
refl 9567
law 9600
subst 9570 9566 9563 9599 9601
+ 9502 1
+ 339 9588
= 9603 9604
spec 9594 9484 9595
spec 9605 51 9606
subst 9562 9567 9564 9602 9607
subst 9562 9564 9543 9565 9608
refl 9558
law 9610
subst 9561 9557 9543 9609 9611
+ 9503 1
+ 339 9603
= 9613 9614
spec 9594 9485 9595
spec 9615 51 9616
subst 9542 9558 9544 9612 9617
subst 9542 9544 9534 9556 9618
refl 9538
law 9620
subst 9541 9537 9534 9619 9621
+ 9504 1
+ 5 9613
= 9623 9624
spec 22 9486 6034
spec 9625 51 9626
subst 9533 9538 9535 9622 9627
subst 9533 9535 9525 9536 9628
refl 9529
law 9630
subst 9532 9528 9525 9629 9631
+ 9505 1
+ 5 9623
= 9633 9634
spec 22 9487 6034
spec 9635 51 9636
subst 9524 9529 9526 9632 9637
subst 9524 9526 9516 9527 9638
refl 9520
law 9640
subst 9523 9519 9516 9639 9641
+ 9506 1
+ 5 9633
= 9643 9644
spec 22 9488 6034
spec 9645 51 9646
subst 9515 9520 9517 9642 9647
subst 9515 9517 9490 9518 9648
refl 9511
law 9650
subst 9514 9510 9490 9649 9651
+ 9507 1
+ 51 9643
= 9653 9654
spec 2211 9489 2212
spec 9655 51 9656
subst 9509 9511 9491 9652 9657
s 9490
= 1 9508
+ 9490 0
s 9661
+ 9507 0
s 9663
= 9664 193
add0 9490
law 9666
refl 9662
law 9668
subst 9665 9661 9490 9667 9669
addS 9490 0
law 9671
subst 9509 9662 9659 9670 9672
refl 9500
law 9674
subst 9660 9500 9659 9673 9675
= 9497 193
= 9496 1
+ 1 9474
+ 1 9679
+ 51 9680
* 216 9681
+ 5 339
+ 5 9683
+ 51 9684
* 2170 9685
= 9686 1
+ 1 9485
+ 9681 9688
+ 5 9502
+ 9685 9690
= 9691 1
+ 9680 9688
+ 51 9693
+ 9684 9690
+ 51 9695
= 9696 216
= 9695 1
+ 9679 9688
+ 1 9699
+ 9683 9690
+ 5 9701
= 9702 8
= 9701 1
+ 9474 9688
+ 1 9705
+ 339 9690
+ 5 9707
= 9708 8
+ 339 8
+ 5 9546
= 9710 9711
spec 9553 1 9554
spec 9712 9485 9713
refl 9706
law 9715
subst 9709 9705 9487 9714 9716
+ 9683 1
= 9718 9711
spec 22 9474 6034
spec 9719 9688 9720
subst 9704 9706 9488 9717 9721
refl 9700
law 9723
subst 9703 9699 9488 9722 9724
+ 9684 1
+ 5 9718
= 9726 9727
spec 22 9679 6034
spec 9728 9688 9729
subst 9698 9700 9489 9725 9730
refl 9694
law 9732
subst 9697 9693 9489 9731 9733
+ 9685 1
+ 51 9726
= 9735 9736
spec 2211 9680 2212
spec 9737 9688 9738
subst 9692 9694 9490 9734 9739
* 51 9681
* 1 9681
+ 9741 9742
* 51 9685
* 5 9685
+ 9744 9745
= 9746 1
+ 9681 9742
+ 9685 9745
= 9749 9735
= 9745 1
* 1 9680
+ 52 9752
* 5 9684
+ 6084 9754
= 9755 1
+ 1 9752
+ 5 9754
= 9758 8
= 9754 1
* 1 9679
+ 9474 9761
* 5 9683
+ 339 9763
= 9764 9546
* 5 8
+ 339 59
= 9766 9767
spec 73 1 6138
spec 9768 9474 9769
refl 9762
law 9771
subst 9765 9761 9484 9770 9772
spec 9768 9679 9769
subst 9760 9762 9485 9773 9774
refl 9757
law 9776
subst 9759 9752 9485 9775 9777
+ 1 9754
= 9755 9779
refl 9753
law 9781
subst 9780 52 1 6146 9782
subst 9756 9757 9688 9778 9783
spec 6153 9680 6154
subst 9751 9753 9688 9784 9785
refl 9748
law 9787
subst 9750 9742 9688 9786 9788
+ 1 9745
= 9746 9790
= 9744 1
* 51 9680
+ 8261 9793
* 51 9684
+ 8261 9795
= 9796 1
+ 51 9793
+ 51 9795
= 9799 216
= 9795 1
* 51 9679
+ 55 9802
* 51 9683
+ 864 9804
= 9805 1
+ 1 9802
+ 5 9804
= 9808 8
= 9804 1
* 51 9474
+ 55 9811
* 51 339
+ 864 9813
= 9814 1
+ 1 9811
+ 5 9813
= 9817 8
spec 56 9474 1027
refl 9816
law 9820
subst 9818 9811 9474 9819 9821
+ 1 9813
= 9814 9823
refl 9812
law 9825
subst 9824 55 1 6651 9826
subst 9815 9816 9679 9822 9827
spec 7551 1 7552
spec 7550 9474 9829
subst 9810 9812 9679 9828 9830
refl 9807
law 9832
subst 9809 9802 9679 9831 9833
+ 1 9804
= 9805 9835
refl 9803
law 9837
subst 9836 55 1 6651 9838
subst 9806 9807 9680 9834 9839
spec 7550 9679 9829
subst 9801 9803 9680 9840 9841
refl 9798
law 9843
subst 9800 9793 9680 9842 9844
+ 1 9795
= 9796 9846
refl 9794
law 9848
subst 9847 8261 51 8276 9849
subst 9797 9798 9681 9845 9850
spec 8283 9680 8284
subst 9792 9794 9681 9851 9852
refl 9743
law 9854
subst 9791 9741 9681 9853 9855
subst 9747 9748 9689 9789 9856
spec 6255 1 6256
spec 6254 9681 9858
subst 9687 9743 9689 9857 9859
subst 9687 9689 9490 9740 9860
* 216 9492
* 2170 9495
= 9863 6252
= 9495 1
* 216 216
* 2170 2170
= 9867 1
+ 216 9679
spec 2210 9679 8701
* 1 216
+ 8281 9871
* 51 2170
* 5 2170
+ 9873 9874
= 9875 1
+ 216 9871
+ 2170 9874
= 9878 2208
= 9874 1
+ 52 9474
+ 6084 339
+ 1 339
= 9882 9883
refl 9881
law 9885
subst 9884 52 1 6146 9886
spec 6153 1 6154
subst 9880 9881 9679 9887 9888
refl 9877
law 9890
subst 9879 9871 9679 9889 9891
+ 1 9874
= 9875 9893
= 9873 1
+ 8261 864
= 9896 1
+ 51 55
+ 51 864
= 9899 216
refl 9898
law 9901
subst 9900 55 1 6651 9902
+ 1 864
= 9896 9904
refl 8282
law 9906
subst 9905 8261 51 8276 9907
subst 9897 9898 216 9903 9908
spec 8283 1 8284
subst 9895 8282 216 9909 9910
refl 9872
law 9912
subst 9894 8281 216 9911 9913
subst 9876 9877 9869 9892 9914
spec 6254 216 9858
subst 9868 9872 9869 9915 9916
subst 9868 9869 9681 9870 9917
* 216 193
* 2170 6
= 9920 6252
refl 9919
law 9922
subst 9921 193 216 8723 9923
* 1 6
= 9495 9925
refl 9492
law 9927
subst 9926 193 216 8723 9928
subst 9865 9919 9866 9924 9929
subst 9865 9866 9681 9918 9930
refl 9862
law 9932
subst 9864 9492 9681 9931 9933
* 1 9495
= 9496 9935
refl 9493
law 9937
subst 9936 193 216 8723 9938
subst 9678 9862 9682 9934 9939
subst 9678 9682 9490 9861 9940
refl 9494
law 9942
subst 9677 9493 9490 9941 9943
subst 9499 9659 9500 9676 9944
subst 9499 9500 9491 9658 9945
subst 9498 9494 9491 9946 9943
+ 51 216
+ 51 9679
* 9948 9949
+ 51 2170
+ 51 9683
* 9951 9952
= 9953 1
+ 1 9688
+ 51 9955
+ 9949 9956
+ 5 9690
+ 51 9958
+ 9952 9959
= 9960 1
+ 9679 9956
+ 51 9962
+ 9683 9959
+ 51 9964
= 9965 216
= 9964 1
+ 9474 9956
+ 1 9968
+ 339 9959
+ 5 9970
= 9971 8
= 9970 1
+ 9474 9955
+ 51 9974
+ 339 9958
+ 51 9976
= 9977 216
= 9976 1
spec 9712 9688 9713
subst 9979 9706 9488 9717 9980
refl 9975
law 9982
subst 9978 9974 9488 9981 9983
spec 9548 9955 9555
subst 9973 9975 9516 9984 9985
refl 9969
law 9987
subst 9972 9968 9516 9986 9988
spec 9719 9956 9720
subst 9967 9969 9517 9989 9990
subst 9967 9517 9490 9518 9991
refl 9963
law 9993
subst 9966 9962 9490 9992 9994
+ 9952 1
+ 51 9718
= 9996 9997
spec 2211 9679 2212
spec 9998 9956 9999
subst 9961 9963 9491 9995 10000
* 51 9949
* 216 9949
+ 10002 10003
* 51 9952
* 2170 9952
+ 10005 10006
= 10007 1
+ 9949 10003
+ 9952 10006
= 10010 9996
= 10006 1
+ 1 9484
+ 9949 10013
+ 5 9501
+ 9952 10015
= 10016 1
+ 9679 10013
+ 51 10018
+ 9683 10015
+ 51 10020
= 10021 216
= 10020 1
+ 9474 10013
+ 1 10024
+ 339 10015
+ 5 10026
= 10027 8
spec 9712 9484 9713
refl 10025
law 10030
subst 10028 10024 9688 10029 10031
spec 9719 10013 9720
subst 10023 10025 9955 10032 10033
refl 10019
law 10035
subst 10022 10018 9955 10034 10036
spec 9998 10013 9999
subst 10017 10019 9956 10037 10038
* 1 9949
+ 10002 10040
* 5 9952
+ 10005 10042
= 10043 1
+ 9949 10040
+ 9952 10042
= 10046 9996
= 10042 1
+ 52 9761
+ 6084 9763
= 10050 1
+ 1 9761
+ 5 9763
= 10053 8
refl 10052
law 10055
subst 10054 9761 9484 9770 10056
+ 1 9763
= 10050 10058
refl 10049
law 10060
subst 10059 52 1 6146 10061
subst 10051 10052 10013 10057 10062
spec 6153 9679 6154
subst 10048 10049 10013 10063 10064
refl 10045
law 10066
subst 10047 10040 10013 10065 10067
+ 1 10042
= 10043 10069
= 10005 1
+ 8261 9802
+ 8261 9804
= 10073 1
+ 51 9802
+ 51 9804
= 10076 216
refl 10075
law 10078
subst 10077 9802 9679 9831 10079
= 10073 9835
refl 10072
law 10082
subst 10081 8261 51 8276 10083
subst 10074 10075 9949 10080 10084
spec 8283 9679 8284
subst 10071 10072 9949 10085 10086
refl 10041
law 10088
subst 10070 10002 9949 10087 10089
subst 10044 10045 10014 10068 10090
spec 6254 9949 9858
subst 10012 10041 10014 10091 10092
subst 10012 10014 9956 10039 10093
refl 10009
law 10095
subst 10011 10003 9956 10094 10096
+ 1 10006
= 10007 10098
refl 10004
law 10100
subst 10099 10002 9949 10087 10101
subst 10008 10009 9957 10097 10102
* 9951 1
+ 55 6252
= 10104 10105
spec 6255 216 6256
spec 10106 9949 10107
subst 9954 10004 9957 10103 10108
subst 9954 9957 9491 10001 10109
* 193 1
s 10111
* 9948 10112
* 9951 9481
= 10114 10104
= 9481 1
+ 9679 51
+ 9683 51
= 10118 1
+ 51 9474
+ 1 10120
spec 7582 9474 7584
+ 9474 51
+ 1 10123
+ 339 51
+ 5 10125
= 10126 8
= 9546 9883
spec 15 9474 1027
spec 10128 51 10129
refl 10124
law 10131
subst 10127 10123 10120 10130 10132
spec 9719 51 9720
subst 10119 10124 10121 10133 10134
subst 10119 10121 9949 10122 10135
s 9679
= 1 10118
+ 9679 0
s 10139
+ 9683 0
s 10141
= 10142 193
add0 9679
law 10144
refl 10140
law 10146
subst 10143 10139 9679 10145 10147
addS 9679 0
law 10149
subst 10119 10140 10137 10148 10150
refl 10117
law 10152
subst 10138 10117 10137 10151 10153
= 9481 193
= 9480 1
* 216 1
* 2170 5
= 10158 1
+ 55 9474
+ 864 339
= 10161 9883
refl 10160
law 10163
subst 10162 55 1 6651 10164
spec 6254 1 9858
subst 10159 10160 9679 10165 10166
= 9480 64
refl 10111
law 10169
subst 10168 193 216 8723 10170
subst 10156 10157 9679 10167 10171
refl 10112
law 10173
subst 10155 10111 9679 10172 10174
subst 10116 10137 10117 10154 10175
subst 10116 10117 9949 10136 10176
refl 10113
law 10178
subst 10115 10112 9949 10177 10179
* 1 9481
= 9482 10181
s 193
= 9479 1
+ 216 51
+ 2170 51
= 10186 1
+ 51 8705
+ 51 2182
= 10189 216
refl 10188
law 10191
subst 10190 8705 216 8707 10192
spec 2210 51 8701
subst 10187 10188 9948 10193 10194
s 216
= 1 10186
+ 216 0
s 10198
+ 2170 0
s 10200
= 10201 193
add0 216
law 10203
refl 10199
law 10205
subst 10202 10198 216 10204 10206
addS 216 0
law 10208
subst 10187 10199 10196 10207 10209
refl 10185
law 10211
subst 10197 10185 10196 10210 10212
= 9479 193
refl 10183
law 10215
subst 10214 193 216 8723 10216
subst 10184 10196 10185 10213 10217
subst 10184 10185 9948 10195 10218
* 10183 10112
refl 10220
law 10221
subst 10182 10183 9948 10219 10222
subst 9483 10113 9950 10180 10223
subst 9483 9950 9491 10110 10224
subst 9483 9491 9494 9947 10225
subst 9477 193 5 9478 10226
mp 9470 9471 10227
intro 10228
mp 9467 1027 10229
intro 10230
gen 10231
mp 196 9460 10232
intro 10233
dne 10234
intro 10235
gen 10236
mp 347 9458 10237
intro 10238
spec 198 1 1027
= 0 1
imp 10241 89
imp 229 10242
spec 189 0 1027
spec 10243 1 10244
mp 229 10245 1027
subst 742 1 0 1027 4977
mp 10241 10246 10247
intro 10248
mp 192 10240 10249
intro 10250
gen 10251
mp 338 10239 10252
intro 10253
imp 316 89
all 10255
= 4649 17
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 616 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
* 193 5
spec 300 10267 1027
spec 10266 17 10268
imp 624 89
all 10270
imp 10271 89
spec 10270 1 1027
imp 4656 624
* 381 1
+ 10275 5
= 10276 512
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 3546 10281
imp 10282 89
imp 10283 3943
all 10284
= 309 519
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 307 10290
imp 10291 89
= 519 318
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 307 10297
imp 10298 89
imp 10292 10299
all 10300
all 10301
spec 329 112 1027
spec 10302 17 10303
spec 10285 5 10304
spec 10274 1 10305
mp 316 10306 1027
mp 325 10273 10307
intro 10308
mp 10272 1027 10309
intro 10310
gen 10311
mp 10256 10269 10312
intro 10313
dne 10314
gen 10315
gen 10316
gen 10317
mp 336 10254 10318
intro 10319
mp 315 1027 4788
intro 10321
dne 10322
mp 307 1027 10323
mp 313 1027 1027
intro 10325
intro 10326
mp 315 1027 10327
intro 10328
dne 10329
spec 464 1 1027
= 364 1
= 1 4801
subst 10333 309 127 1027 4811
subst 10332 309 318 4812 10334
mp 319 10331 10335
intro 10336
mp 466 1027 10337
intro 10338
gen 10339
mp 312 10330 10340
intro 10341
dne 10342
mp 322 10324 10343
intro 10344
intro 10345
gen 10346
gen 10347
gen 10348
gen 10349
mp 330 10320 10350
intro 10351
= 289 168
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 287 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 299 10362
all 10363
= 7 168
imp 10365 89
all 10366
imp 10367 89
+ 9461 5
= 10369 0
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10368 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
ind 299
+ 58 0
= 10381 0
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 220 10386
imp 10387 89
spec 10377 0 1027
mp 220 1027 8666
* 193 0
+ 10391 0
= 10392 0
spec 10383 0 1027
* 6 0
+ 10395 0
= 10396 1
mul0 193
law 10398
add0 10391
law 10400
subst 10397 10391 0 10399 10401
mp 10393 10394 10402
intro 10403
mp 10385 10390 10404
intro 10405
mp 10388 10389 10406
intro 10407
mp 10379 10380 10408
+ 571 5
= 10410 283
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 7751 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
mp 293 1027 1027
intro 10421
intro 10422
mp 295 1027 10423
intro 10424
dne 10425
+ 4852 5
= 10427 561
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 7846 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
= 6 283
imp 10438 89
s 168
+ 10440 1
= 10441 561
imp 10442 89
all 10443
imp 10444 89
+ 571 168
= 10446 283
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10445 10451
imp 10452 89
spec 10435 6 1027
imp 2315 89
+ 793 1
= 10456 5
imp 10457 89
all 10458
imp 10459 89
imp 10455 10460
imp 2577 10461
spec 210 6 1027
spec 10462 283 10463
mp 3915 10464 1027
mp 10439 10465 1027
mp 10445 1027 10466
+ 288 6
= 10468 168
spec 10448 1 1027
+ 568 168
= 10471 1
s 289
s 4834
= 10474 193
refl 10473
law 10476
subst 10475 289 17 1027 10477
addS 288 5
law 10479
subst 10472 10473 168 10478 10480
mp 10469 10470 10481
intro 10482
mp 10450 10467 10483
intro 10484
mp 10453 10454 10485
intro 10486
mp 10437 1027 10487
intro 10488
+ 571 0
= 10490 283
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 5607 10495
imp 10496 89
spec 10435 0 1027
spec 220 112 1027
mp 5607 1027 10499
* 283 193
+ 10501 0
= 10502 168
spec 10492 193 1027
+ 5279 0
= 10505 1
+ 288 283
= 5123 1
+ 64 1
+ 64 168
= 10509 10510
= 1 561
= 1 168
refl 6
law 10514
subst 10513 6 283 1027 10515
refl 283
law 10517
subst 10512 283 6 10516 10518
+ 58 6
refl 10520
law 10521
subst 10511 6 283 10519 10522
subst 10508 10468 168 10481 10523
mulS 283 1
law 10525
add0 10501
law 10527
subst 10506 10501 10507 10526 10528
subst 10506 10507 168 10524 10529
mp 10503 10504 10530
intro 10531
mp 10494 10500 10532
intro 10533
mp 10497 10498 10534
intro 10535
mp 10437 1027 10536
intro 10537
mp 10439 10489 10538
intro 10539
dne 10540
mp 10437 1027 10541
intro 10542
gen 10543
mp 292 10426 10544
intro 10545
dne 10546
intro 10547
mp 295 1027 5012
intro 10549
dne 10550
mp 287 10548 10551
mp 10420 1027 10552
intro 10553
gen 10554
mp 298 1027 10555
intro 10556
dne 10557
intro 10558
gen 10559
mp 10364 10409 10560
gen 10561
mp 301 10352 10562
intro 10563
= 8 283
imp 10565 89
all 10566
imp 10567 89
imp 10568 268
imp 229 10569
all 10570
imp 10571 272
imp 10572 89
imp 10573 89
imp 229 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 280 10579
all 10580
= 8 0
imp 10582 89
all 10583
imp 10584 89
imp 10585 268
imp 229 10586
all 10587
imp 10588 200
imp 10589 89
imp 10590 89
imp 229 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
ind 280
= 59 168
imp 10598 89
all 10599
imp 10600 89
imp 10585 10601
imp 229 10602
all 10603
imp 102 89
imp 10604 10605
imp 10606 89
imp 10607 89
imp 220 10608
imp 10609 89
spec 10594 193 1027
= 216 0
imp 10612 89
all 10613
imp 10614 89
spec 181 0 1027
imp 108 229
imp 225 10617
all 10618
spec 125 51 1027
spec 10619 1 10620
spec 10618 0 10621
mp 229 10622 1027
mp 10585 10623 1027
mp 10615 10616 10624
intro 10625
dne 10626
intro 10627
intro 10628
gen 10629
mp 10604 1027 10630
mp 102 10631 4631
intro 10632
mp 10607 10390 10633
intro 10634
mp 10610 10611 10635
intro 10636
mp 10596 10597 10637
= 8 561
imp 10639 89
all 10640
imp 10641 89
imp 10642 268
imp 229 10643
all 10644
imp 635 89
imp 10645 10646
imp 10647 89
imp 10648 89
imp 229 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
* 5 168
= 216 10655
imp 10656 89
all 10657
imp 10658 89
* 17 283
= 59 10660
imp 10661 89
all 10662
imp 10663 89
imp 10568 10664
imp 229 10665
all 10666
= 113 10655
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 10667 10672
imp 10673 89
imp 10674 89
imp 10659 10675
imp 10676 89
spec 10652 9925 1027
= 216 168
imp 10679 89
all 10680
imp 10681 89
spec 236 1 1027
spec 235 6 10683
mp 229 10684 1027
spec 220 5 1027
mp 10682 10685 10686
mp 10659 1027 10687
imp 10513 89
= 70 112
imp 10690 89
all 10691
imp 10692 89
= 70 148
imp 10694 89
all 10695
imp 10696 89
imp 10693 10697
spec 249 1 1027
spec 248 5 10699
spec 10698 168 10700
imp 363 416
imp 229 10702
spec 10703 1 1027
mp 229 10704 1027
spec 251 17 7968
spec 209 168 5386
mp 10568 10707 1027
mp 10689 10708 1027
mp 287 10706 10709
mp 264 10705 10710
mp 268 10701 10711
mp 10664 1027 10712
intro 10713
= 64 10655
spec 10662 5 1027
= 8093 10660
subst 742 1 168 1027 4977
* 1 283
= 288 10719
spec 66 168 1027
spec 10720 5 10721
subst 10717 168 1 10718 10722
mp 10715 10716 10723
intro 10724
mp 10664 1027 10725
intro 10726
mp 10689 10714 10727
intro 10728
dne 10729
intro 10730
intro 10731
gen 10732
mp 10667 1027 10733
= 8 10655
imp 10735 89
all 10736
imp 10737 89
spec 3683 1 3684
spec 5549 9925 10739
mp 121 10740 1027
spec 259 1 1027
spec 258 6 10742
mp 10682 10743 10686
mp 10738 10741 10744
mp 10671 10734 10745
intro 10746
mp 10674 10688 10747
intro 10748
mp 10677 10678 10749
intro 10750
intro 10751
mp 121 1027 1027
intro 10753
intro 10754
mp 273 1027 10755
intro 10756
dne 10757
mp 121 10752 10758
intro 10759
mp 271 1027 1027
intro 10761
intro 10762
mp 273 1027 10763
intro 10764
dne 10765
mp 271 10760 10766
intro 10767
mp 274 1027 1027
intro 10769
intro 10770
mp 276 1027 10771
intro 10772
dne 10773
mp 274 10768 10774
intro 10775
mp 276 1027 3872
intro 10777
dne 10778
mp 229 10776 10779
intro 10780
mp 277 10781 1027
mp 10654 1027 10782
intro 10783
gen 10784
mp 279 1027 10785
intro 10786
dne 10787
intro 10788
gen 10789
mp 10581 10638 10790
gen 10791
mp 282 10564 10792
intro 10793
+ 6087 1
= 10795 69
imp 10796 89
all 10797
imp 10798 89
= 25 6087
imp 10800 89
all 10801
imp 10802 89
= 113 6935
imp 10804 89
all 10805
imp 10806 89
+ 6935 1
= 10808 5
imp 10809 89
all 10810
imp 10811 89
imp 10812 121
imp 10807 10813
spec 5550 6084 5551
spec 10814 59 10815
= 5 6084
spec 5393 6084 5394
= 1 6087
refl 6084
law 10820
subst 10819 6084 5 6110 10821
mp 10817 10818 10822
mp 10803 10816 10823
= 10808 148
imp 10825 89
all 10826
imp 10827 89
imp 229 10828
imp 7777 10829
= 147 6946
imp 10831 89
all 10832
imp 10833 89
imp 108 10834
imp 5599 10835
all 10836
= 1399 112
imp 10838 89
all 10839
imp 10840 89
* 364 17
+ 10842 1
= 10843 148
imp 10844 89
all 10845
imp 10846 89
imp 108 10847
imp 10841 10848
all 10849
all 10850
spec 157 5 1027
spec 10851 5 10852
spec 10837 51 10853
spec 10830 1 10854
mp 3907 10855 3909
mp 229 10856 1027
mp 10799 10824 10857
intro 10858
gen 10859
gen 10860
mp 260 10794 10861
intro 10862
+ 2184 1
= 10864 2182
imp 10865 89
all 10866
imp 10867 89
= 6813 18
imp 10869 89
all 10870
imp 10871 89
imp 10872 5547
all 10873
spec 166 5 1027
spec 10874 1 10875
spec 164 51 10876
= 169 2182
imp 10878 89
all 10879
imp 10880 89
= 10864 168
imp 10882 89
all 10883
imp 10884 89
+ 7098 1
= 10886 283
imp 10887 89
all 10888
imp 10889 89
= 10886 5
imp 10891 89
all 10892
imp 10893 89
imp 2577 10894
imp 10890 10895
+ 6264 1
= 10897 17
imp 10898 89
all 10899
imp 10900 89
= 10897 5
imp 10902 89
all 10903
imp 10904 89
imp 108 10905
imp 10901 10906
all 10907
spec 125 2182 1027
spec 10908 6 10909
spec 10896 8705 10910
= 2182 6
imp 2317 10894
spec 110 2182 1027
spec 10913 6 10914
subst 10513 6 2170 2334 10515
subst 2317 2170 6 10916 2189
mp 10912 10915 10917
mp 10885 10911 10918
= 7 2182
imp 10920 89
all 10921
imp 10922 89
= 665 168
imp 10924 89
all 10925
imp 10926 89
imp 186 2577
imp 10927 10928
spec 3977 193 3978
spec 10929 8705 10930
mp 173 10931 1027
= 193 8705
imp 8704 186
spec 110 193 1027
spec 10934 8705 10935
subst 8708 8705 216 8707 8721
subst 8704 216 8705 10937 8723
mp 10933 10936 10938
mp 10923 10932 10939
mp 10881 10919 10940
mp 10868 10877 10941
intro 10942
gen 10943
gen 10944
mp 253 10863 10945
intro 10946
= 6592 348
imp 10948 89
all 10949
imp 10950 89
* 112 64
= 10952 69
spec 10949 64 1027
* 127 6745
= 10955 1
* 238 5
* 6946 17
= 10958 8093
refl 10957
law 10960
subst 10959 238 17 1027 10961
= 1 10958
spec 7455 1 7456
spec 6981 5 10964
subst 10963 10957 10952 10965 10961
subst 10956 10957 69 10962 10966
mp 10953 10954 10967
intro 10968
mp 10951 1027 10969
intro 10970
gen 10971
mp 241 1027 10972
intro 10973
dne 10974
intro 10975
gen 10976
gen 10977
gen 10978
mp 250 10947 10979
intro 10980
+ 8261 1
= 10982 69
imp 10983 89
all 10984
imp 10985 89
= 216 8261
imp 10987 89
all 10988
imp 10989 89
= 10982 5
imp 10991 89
all 10992
imp 10993 89
imp 10994 229
imp 10990 10995
spec 10619 8261 10620
spec 10996 59 10997
= 51 8261
= 51 1
imp 11000 229
spec 110 51 1027
spec 11001 8261 11002
= 1 8261
refl 8261
law 11005
subst 11004 8261 51 8276 11006
mp 10999 11003 11007
mp 10990 10998 11008
= 10982 148
imp 11010 89
all 11011
imp 11012 89
imp 229 11013
imp 493 11014
= 5618 6946
imp 11016 89
all 11017
imp 11018 89
imp 108 11019
imp 359 11020
all 11021
spec 5633 5 5634
spec 11022 51 11023
spec 11015 1 11024
mp 225 11025 1027
mp 229 11026 1027
mp 10986 11009 11027
intro 11028
intro 11029
gen 11030
gen 11031
mp 237 10981 11032
intro 11033
imp 97 220
spec 175 0 1027
spec 11035 1 11036
mp 97 11037 7733
gen 11038
mp 221 11034 11039
intro 11040
spec 3977 1 3978
spec 7727 5 11042
spec 2579 1 2580
mp 108 11044 1027
mp 187 11045 1027
mp 186 11043 11046
mp 204 11047 1027
mp 3959 3960 11048
intro 11049
dne 11050
intro 11051
intro 11052
gen 11053
gen 11054
mp 215 11041 11055
intro 11056
mp 192 10240 1027
= 562 112
imp 11059 89
all 11060
imp 11061 89
spec 11060 1 1027
+ 561 5
= 11064 1
= 1 133
refl 135
law 11067
subst 11066 135 17 1027 11068
subst 973 17 135 11069 5913
= 11064 128
+ 51 2494
+ 112 193
+ 127 6
= 1 11074
= 11074 1
+ 112 216
+ 127 2170
= 11078 1
+ 51 113
+ 51 3482
= 11081 216
spec 6485 1 6486
refl 11080
law 11084
subst 11082 113 2494 11083 11085
+ 127 216
+ 51 128
= 11087 11088
spec 6497 51 6498
spec 11089 1 11090
subst 11079 11080 11072 11086 11091
= 11074 128
refl 11073
law 11094
subst 11093 193 216 8723 11095
subst 11076 11077 11072 11092 11096
subst 11075 11073 11072 11097 11095
+ 6890 1
+ 6233 5
= 11100 1
+ 6233 1
= 11102 11088
spec 2211 112 2212
spec 11103 1 11104
subst 11101 11080 11072 11086 11105
= 11064 13
refl 665
law 11108
subst 11107 283 6890 7116 11109
subst 11065 11099 11072 11106 11110
subst 11065 11072 11073 11098 11111
subst 11071 193 5 9478 11112
subst 11065 135 17 11070 11113
mp 7722 11063 11114
intro 11115
mp 11062 1027 11116
intro 11117
gen 11118
mp 196 11058 11119
intro 11120
dne 11121
mp 7725 1027 11122
intro 11123
= 112 113
= 1 7102
refl 2320
law 11127
subst 11126 2320 17 9095 11128
subst 11125 0 1 10247 11129
subst 3045 25 5 1027 11130
mp 37 1027 11131
intro 11132
dne 11133
mp 7725 1027 11134
intro 11135
mp 192 11124 11136
intro 11137
dne 11138
mp 7725 1027 11139
intro 11140
gen 11141
mp 107 1027 11142
intro 11143
dne 11144
intro 11145
intro 11146
gen 11147
gen 11148
mp 211 11057 11149
intro 11150
imp 186 89
= 8 168
imp 11153 89
all 11154
imp 11155 89
imp 11152 11156
all 11157
imp 206 11158
all 11159
imp 97 89
imp 11161 10585
all 11162
ind 206
mp 97 1027 7733
intro 11165
dne 11166
intro 11167
gen 11168
mp 11163 11164 11169
= 25 283
imp 11171 89
all 11172
imp 11173 89
spec 175 1 1027
spec 174 17 11175
imp 10646 363
spec 11177 1 1027
= 562 6
imp 11179 89
all 11180
imp 11181 89
imp 635 11182
spec 175 17 1027
spec 11183 1 11184
mp 121 11185 1027
subst 3974 193 5 9478 11186
mp 7725 1027 11187
intro 11188
mp 272 11178 11189
mp 264 11176 11190
subst 10642 193 5 9478 11191
mp 11174 1027 11192
intro 11193
gen 11194
mp 196 11058 11195
intro 11196
dne 11197
mp 11156 1027 11198
intro 11199
spec 97 6 1027
subst 10568 0 1 10247 11201
mp 11156 1027 11202
intro 11203
mp 192 11200 11204
intro 11205
dne 11206
intro 11207
gen 11208
intro 11209
gen 11210
mp 11160 11170 11211
mp 207 11151 11212
intro 11213
= 193 0
imp 11215 89
= 6 193
imp 11217 89
all 11218
imp 11219 89
imp 11216 11220
imp 198 11221
all 11222
= 0 0
imp 11224 89
= 0 193
imp 11226 89
all 11227
imp 11228 89
imp 11225 11229
ind 198
refl 0
law 11232
mp 11224 1027 11233
intro 11234
dne 11235
intro 11236
mp 11230 11231 11237
= 193 193
spec 11218 1 1027
refl 193
law 11241
mp 11239 11240 11242
intro 11243
intro 11244
intro 11245
gen 11246
mp 11223 11238 11247
mp 199 11214 11248
intro 11249
mp 186 11043 1027
spec 110 1 1027
spec 109 5 11252
subst 750 5 1 1027 2603
mp 742 11253 11254
mp 204 11251 11255
mp 3959 3960 11256
intro 11257
intro 11258
gen 11259
gen 11260
mp 190 11250 11261
intro 11262
nz 1
law 11264
+ 5 193
= 11266 2318
+ 1 6
= 11268 2645
= 6 0
imp 11269 11270
= 2338 13
= 168 5
imp 11272 11273
all 11274
spec 46 193 1027
spec 11275 0 11276
spec 11271 5 11277
+ 17 6
= 11279 1
= 1 2320
refl 2318
law 11282
subst 11281 2318 5 2324 11283
subst 8684 5 2318 11284 1027
+ 17 2170
= 11286 1
spec 2174 1 2180
subst 11287 2209 8681 8691 11288
= 11279 25
refl 11266
law 11291
subst 11290 193 216 8723 11292
subst 11280 7581 8681 11289 11293
subst 11280 8681 7 8699 11294
subst 11280 7 2318 11285 11295
mp 11267 11278 11296
mp 11215 11265 11297
mp 89 1027 11298
intro 11299
gen 11300
mp 179 1027 11301
intro 11302
dne 11303
intro 11304
gen 11305
mp 182 11263 11306
intro 11307
spec 10925 1 1027
+ 283 5
= 11310 193
= 1 135
refl 25
law 11313
subst 11312 25 5 1027 11314
subst 750 5 25 11315 2603
= 11310 1
+ 51 42
s 25
s 135
= 1 11320
= 11320 1
+ 42 51
+ 5 112
+ 11324 51
= 11325 1
+ 1 2297
spec 7582 17 7584
+ 1 2184
+ 5 7098
= 11330 8
refl 11329
law 11332
subst 11331 2184 2297 9090 11333
+ 11324 1
= 11335 2176
spec 22 17 6034
spec 11336 51 11337
subst 11326 11329 11327 11334 11338
subst 11326 11327 11318 11328 11339
s 42
= 1 11325
+ 42 0
s 11343
+ 11324 0
s 11345
= 11346 193
add0 42
law 11348
refl 11344
law 11350
subst 11347 11343 42 11349 11351
addS 42 0
law 11353
subst 11326 11344 11341 11352 11354
refl 11323
law 11356
subst 11342 11323 11341 11355 11357
= 11320 193
spec 2502 1 2503
refl 11319
law 11361
subst 11359 25 42 11360 11362
subst 11322 11341 11323 11358 11363
subst 11322 11323 11318 11340 11364
subst 11321 11319 11318 11365 11362
+ 6890 5
= 11367 1
+ 51 135
= 11369 216
refl 2173
law 11371
subst 11370 25 42 11360 11372
= 11099 11080
spec 2211 17 2212
spec 11374 1 11375
subst 11368 2173 11318 11373 11376
= 11310 13
refl 169
law 11379
subst 11378 168 2297 9105 11380
subst 11317 2307 11318 11377 11381
subst 11317 11318 11319 11366 11382
subst 11311 25 5 11316 11383
mp 170 11309 11384
intro 11385
mp 10927 1027 11386
intro 11387
gen 11388
mp 107 1027 11389
intro 11390
dne 11391
intro 11392
gen 11393
gen 11394
mp 176 11308 11395
intro 11396
spec 130 1 1027
+ 113 5
= 11399 18
= 6813 113
= 3482 112
imp 11401 11402
= 3309 8
= 3308 5
imp 11404 11405
all 11406
spec 40 113 1027
spec 11407 17 11408
spec 11403 5 11409
+ 3482 17
= 11411 1
+ 1 11324
+ 133 5
= 1 11414
= 11414 1
+ 17 127
+ 11417 5
= 11418 1
+ 5 2494
spec 32 112 6354
+ 17 3482
= 11422 25
refl 2176
law 11424
subst 11423 113 2494 11083 11425
+ 11417 1
+ 17 128
= 11427 11428
spec 2196 112 2197
spec 11429 1 11430
subst 11419 2176 11420 11426 11431
subst 11419 11420 11413 11421 11432
= 11414 13
spec 6485 5 6486
refl 159
law 11436
subst 11434 135 11324 11435 11437
subst 11416 11335 11413 11433 11438
subst 11415 159 11413 11439 11437
+ 2494 5
+ 5 127
+ 11442 17
= 11443 1
+ 1 135
+ 5 133
= 11446 8
refl 11445
law 11448
subst 11447 135 11324 11435 11449
+ 11442 1
= 11451 6506
spec 22 112 6034
spec 11452 5 11453
subst 11444 11445 11413 11450 11454
= 11411 42
refl 11399
law 11457
subst 11456 113 2494 11083 11458
subst 11412 11441 11413 11455 11459
subst 11412 11413 159 11440 11460
subst 11412 159 18 1027 11461
mp 11400 11410 11462
mp 114 11398 11463
intro 11464
mp 132 1027 11465
intro 11466
gen 11467
mp 162 1027 11468
intro 11469
dne 11470
intro 11471
gen 11472
gen 11473
gen 11474
mp 167 11397 11475
intro 11476
* 364 112
+ 11478 1
= 11479 146
imp 11480 89
all 11481
imp 11482 89
* 512 127
+ 11484 1
= 11485 11478
imp 11486 89
all 11487
imp 11488 89
+ 6721 6592
+ 11478 11490
= 11491 146
spec 11487 11490 1027
+ 6746 64
+ 11484 11494
= 11495 7239
= 1 5877
refl 475
law 11498
subst 11497 475 127 1027 11499
subst 1003 127 475 11500 4804
* 5877 5
+ 6746 11502
+ 11484 11503
* 5877 1
= 11504 11505
= 1 3482
refl 113
law 11508
subst 11507 113 17 1027 11509
subst 973 17 113 11510 5913
= 11504 1
+ 6721 6861
+ 5919 11513
+ 64 11514
* 475 113
* 5877 3482
= 1 11517
= 11517 1
+ 5 364
* 11520 2494
+ 17 512
* 11522 11442
= 11523 1
+ 64 6721
+ 5919 6861
+ 11525 11526
+ 6745 6746
* 127 512
+ 5938 11529
+ 11528 11530
= 11531 1
+ 6721 11526
+ 64 11533
+ 6746 11530
+ 6745 11535
= 11536 6764
+ 6746 5965
+ 5938 8125
= 11538 11539
spec 9149 5919 9150
spec 11540 6861 11541
refl 11534
law 11543
subst 11537 11533 11514 11542 11544
+ 11528 1
+ 6745 8125
= 11546 11547
spec 6881 6721 6882
spec 11548 11526 11549
subst 11532 11534 11515 11545 11550
* 5 2494
* 364 2494
+ 11552 11553
* 17 11442
* 512 11442
+ 11555 11556
= 11557 1
+ 11525 11553
+ 11528 11556
= 11560 11546
= 11556 1
+ 6249 11478
+ 6565 11484
= 11564 1
+ 5919 11478
+ 5938 11484
= 11567 5965
spec 6572 112 6573
refl 11566
law 11570
subst 11568 11478 6861 11569 11571
+ 1 11484
= 11564 11573
refl 11563
law 11575
subst 11574 6249 5919 6574 11576
subst 11565 11566 11526 11572 11577
* 512 8
+ 6565 6571
= 11579 11580
* 519 8
* 519 5
+ 11583 9293
= 11582 11584
all 11585
spec 74 364 1027
spec 11586 1 11587
spec 11581 112 11588
subst 11562 11563 11526 11578 11589
refl 11559
law 11591
subst 11561 11553 11526 11590 11592
+ 1 11556
= 11557 11594
= 11555 1
+ 59 6721
+ 69 6746
= 11598 8969
refl 11597
law 11600
subst 11599 59 64 8181 11601
spec 6101 1 6102
spec 72 112 11603
subst 11596 11597 11525 11602 11604
refl 11554
law 11606
subst 11595 11552 11525 11605 11607
subst 11558 11559 11527 11593 11608
* 11522 1
+ 70 6571
= 11610 11611
* 135 1
+ 238 59
= 11613 11614
all 11615
spec 80 5 1027
spec 11616 364 11617
spec 11612 2494 11618
subst 11524 11554 11527 11609 11619
subst 11524 11527 11515 11551 11620
* 11520 113
* 11522 3482
= 11623 11610
refl 11622
law 11625
subst 11624 113 2494 11083 11626
* 1 3482
= 11517 11628
spec 6195 5 6196
refl 11516
law 11631
subst 11629 475 11520 11630 11632
subst 11519 11622 11521 11627 11633
subst 11519 11521 11515 11621 11634
subst 11518 11516 11515 11635 11632
+ 5919 6721
+ 64 11637
+ 6861 11638
+ 5938 6746
+ 6745 11640
+ 11529 11641
= 11642 1
+ 6861 11637
+ 64 11644
+ 11529 11640
+ 6745 11646
= 11647 6764
= 11646 1
+ 6861 6721
+ 5919 11650
+ 11529 6746
+ 5938 11652
= 11653 5965
+ 11529 1
+ 1 11529
= 11655 11656
spec 15 6861 1027
spec 11657 6721 11658
refl 11651
law 11660
subst 11654 11650 11513 11659 11661
+ 11529 5965
+ 5938 11655
= 11663 11664
* 364 519
+ 11666 8
+ 11666 1
+ 5 11668
= 11667 11669
all 11670
spec 34 6861 1027
spec 11671 5919 11672
spec 11665 6721 11673
subst 11649 11651 11514 11662 11674
refl 11645
law 11676
subst 11648 11644 11514 11675 11677
+ 11529 6764
+ 6745 11655
= 11679 11680
spec 11671 64 11672
spec 11681 11637 11682
subst 11643 11645 11515 11678 11683
* 475 1
+ 6721 11685
+ 6861 11686
+ 11529 11503
= 11688 11655
= 11503 1
+ 64 5919
+ 6721 11691
+ 6745 5938
+ 6746 11693
= 11694 1
+ 6721 5919
+ 64 11696
+ 6746 5938
+ 6745 11698
= 11699 6764
spec 8970 5919 8971
refl 11697
law 11702
subst 11700 11696 11637 11701 11703
+ 6746 6764
= 11705 11547
spec 9149 64 9150
spec 11706 5919 11707
subst 11695 11697 11638 11704 11708
= 11503 8125
= 11502 1
* 11520 1
* 11522 5
= 11713 1
+ 59 6249
+ 69 6565
= 11716 1
+ 64 6249
+ 6745 6565
= 11719 6764
refl 11718
law 11721
subst 11720 6249 5919 6574 11722
= 11716 6578
refl 11715
law 11725
subst 11724 59 64 8181 11726
subst 11717 11718 11691 11723 11727
spec 11612 1 11618
subst 11714 11715 11691 11728 11729
= 11502 64
refl 11685
law 11732
subst 11731 475 11520 11630 11733
subst 11711 11712 11691 11730 11734
refl 11686
law 11736
subst 11710 11685 11691 11735 11737
subst 11690 11692 11638 11709 11738
refl 11687
law 11740
subst 11689 11686 11638 11739 11741
+ 1 11503
= 11504 11743
+ 11478 11686
refl 11745
law 11746
subst 11744 11478 6861 11569 11747
subst 11512 11687 11639 11742 11748
subst 11512 11639 11515 11684 11749
subst 11512 11515 11516 11636 11750
subst 11506 113 17 11511 11751
subst 11496 475 127 11501 11752
mp 11492 11493 11753
intro 11754
mp 11489 1027 11755
intro 11756
gen 11757
mp 116 1027 11758
intro 11759
dne 11760
mp 11483 1027 11761
intro 11762
gen 11763
mp 131 1027 11764
intro 11765
dne 11766
intro 11767
intro 11768
gen 11769
gen 11770
gen 11771
gen 11772
mp 158 11477 11773
intro 11774
+ 364 112
+ 11776 1
= 11777 133
imp 11778 89
all 11779
imp 11780 89
+ 512 127
+ 11782 1
= 11783 11776
imp 11784 89
all 11785
imp 11786 89
+ 11776 8
= 11788 133
spec 11785 8 1027
+ 11782 18
= 11791 2494
+ 5877 1
= 11791 11793
= 11791 1
+ 112 364
+ 5 11796
+ 1 11797
+ 475 113
+ 5877 3482
= 1 11800
= 11800 1
+ 11520 2494
+ 11522 11442
= 11804 1
+ 1 11796
+ 5 11806
spec 32 11796 6354
+ 364 2494
+ 5 11809
+ 512 11442
+ 17 11811
= 11812 25
= 11811 1
+ 1 11776
+ 5 11782
= 11816 8
spec 6195 112 6196
refl 11815
law 11819
subst 11817 11776 11796 11818 11820
+ 512 8
+ 5 1109
= 11822 11823
+ 519 8
+ 5 1114
= 11825 11826
all 11827
spec 34 364 1027
spec 11828 1 11829
spec 11824 112 11830
subst 11814 11815 11806 11821 11831
refl 11810
law 11833
subst 11813 11809 11806 11832 11834
+ 11522 1
+ 17 1109
= 11836 11837
spec 2196 364 2197
spec 11838 2494 11839
subst 11805 11810 11807 11835 11840
subst 11805 11807 11798 11808 11841
+ 11520 113
+ 11522 3482
= 11844 11836
refl 11843
law 11846
subst 11845 113 2494 11083 11847
+ 1 3482
= 11800 11849
refl 11799
law 11851
subst 11850 475 11520 11630 11852
subst 11802 11843 11803 11848 11853
subst 11802 11803 11798 11842 11854
subst 11801 11799 11798 11855 11852
+ 11796 13
+ 127 512
+ 11858 2492
= 11859 1
+ 1 11520
+ 112 11861
+ 5 11522
+ 127 11863
= 11864 1
+ 112 11520
+ 1 11866
+ 127 11522
+ 5 11868
= 11869 8
+ 127 25
= 11871 11428
spec 6497 5 6498
spec 11872 364 11873
refl 11867
law 11875
subst 11870 11866 11797 11874 11876
spec 6507 11520 6508
subst 11865 11867 11798 11877 11878
+ 364 13
+ 112 11880
+ 512 2492
+ 127 11882
= 11883 128
= 11882 1
+ 1 475
+ 5 5877
= 11887 8
refl 11886
law 11889
subst 11888 475 11520 11630 11890
spec 11824 5 11830
subst 11885 11886 11861 11891 11892
refl 11881
law 11894
subst 11884 11880 11861 11893 11895
+ 11858 1
+ 127 1109
= 11897 11898
+ 475 1
= 11900 6494
all 11901
spec 23 112 1027
spec 11902 364 11903
spec 11899 13 11904
subst 11860 11881 11862 11896 11905
subst 11860 11862 11798 11879 11906
+ 11796 8
+ 11858 18
= 11909 11897
refl 11908
law 11911
subst 11910 8 13 6300 11912
+ 1 18
= 11791 11914
refl 11788
law 11916
subst 11915 11776 11796 11818 11917
subst 11795 11908 11857 11913 11918
subst 11795 11857 11798 11907 11919
subst 11795 11798 11799 11856 11920
subst 11794 113 17 11511 11921
subst 11792 475 127 11501 11922
mp 11789 11790 11923
intro 11924
mp 11787 1027 11925
intro 11926
gen 11927
mp 116 1027 11928
intro 11929
dne 11930
mp 11781 1027 11931
intro 11932
gen 11933
mp 131 1027 11934
intro 11935
dne 11936
intro 11937
intro 11938
gen 11939
gen 11940
gen 11941
gen 11942
mp 145 11775 11943
intro 11944
= 6505 17
spec 10839 8 1027
+ 364 18
= 11948 1
= 11948 13
= 1 3308
subst 11951 3482 112 1027 3489
subst 1382 112 3482 11952 2475
+ 1 11442
+ 3308 5
= 1 11955
= 11955 1
+ 3687 5
= 11958 1
+ 5 4836
spec 32 127 6354
+ 17 475
= 11962 25
spec 6265 1 6266
refl 6506
law 11965
subst 11963 128 4836 11964 11966
+ 3687 1
+ 17 1399
= 11968 11969
spec 2196 127 2197
spec 11970 1 11971
subst 11959 6506 11960 11967 11972
subst 11959 11960 11954 11961 11973
= 11955 13
spec 6265 5 6266
refl 6813
law 11977
subst 11975 3482 11442 11976 11978
subst 11957 11451 11954 11974 11979
subst 11956 6813 11954 11980 11978
+ 127 13
+ 364 2492
= 11983 1
+ 5 3308
= 11985 8
refl 11849
law 11987
subst 11986 3482 11442 11976 11988
all 11824
spec 34 127 1027
spec 11990 1 11991
spec 6496 5 11992
subst 11984 11849 11954 11989 11993
= 11948 1399
refl 6505
law 11996
subst 11995 8 13 6300 11997
subst 11949 11982 11954 11994 11998
subst 11949 11954 6813 11981 11999
subst 11950 3482 112 11953 12000
subst 11949 113 17 11511 12001
mp 11946 11947 12002
intro 12003
mp 10841 1027 12004
intro 12005
gen 12006
mp 116 1027 12007
intro 12008
dne 12009
mp 5547 1027 12010
intro 12011
gen 12012
mp 116 1027 12013
intro 12014
dne 12015
intro 12016
intro 12017
gen 12018
gen 12019
gen 12020
mp 126 11945 12021
intro 12022
= 2318 1
spec 106 0 1027
= 2320 1
subst 12026 5 1 1027 2324
mp 12024 12025 12027
intro 12028
intro 12029
gen 12030
gen 12031
mp 111 12023 12032
intro 12033
= 8705 193
spec 100 51 1027
= 1 6
subst 12037 193 216 8723 11242
subst 8709 216 193 12038 8707
mp 12035 12036 12039
intro 12040
gen 12041
mp 103 12034 12042
intro 12043
spec 95 1 1027
spec 3 1 1027
mp 3 12045 12046
intro 12047
gen 12048
mp 98 12044 12049
intro 12050
= 2645 1
spec 90 0 1027
mp 12052 12053 8713
intro 12054
gen 12055
mp 93 12051 12056
intro 12057
* 69 193
* 5 193
* 17 12060
= 12059 12061
imp 84 12062
all 12063
* 59 0
* 1 0
* 5 12066
= 12065 12067
ind 84
* 69 0
= 12070 1
* 5 0
* 17 0
= 12073 70
= 1 12072
mul0 1
law 12076
refl 12066
law 12078
subst 12075 12066 0 12077 12079
refl 12072
law 12081
subst 12074 0 12066 12080 12082
= 1 12073
mul0 5
law 12085
subst 12084 12072 0 12086 12082
subst 10241 12072 12067 12083 12087
mul0 59
law 12089
subst 12071 0 12067 12088 12090
mp 12068 12069 12091
* 348 6
= 12093 1
+ 82 69
* 348 5
+ 12096 348
= 12097 1
+ 83 69
+ 9400 348
= 12100 1
+ 59 5
* 17 12102
+ 69 17
* 112 12104
= 12105 238
* 17 6
= 1 12107
mulS 5 1
law 12109
refl 12060
law 12111
subst 12108 12060 12102 12110 12112
refl 12103
law 12114
subst 12106 12102 12060 12113 12115
= 1 12105
+ 69 1
* 112 12118
+ 9400 238
= 12119 12120
spec 6949 59 6950
spec 12121 5 12122
subst 12117 12103 12099 12123 12115
subst 12101 12103 12061 12116 12124
= 12097 8486
refl 12095
law 12127
subst 12126 82 83 1027 12128
subst 12098 12099 12061 12125 12129
mulS 69 1
law 12131
subst 12094 12095 12061 12130 12132
intro 12133
gen 12134
mp 12064 12092 12135
gen 12136
gen 12137
mp 87 12058 12138
intro 12139
* 2505 5
= 12141 1
* 1 18
* 5 2505
= 12144 1
+ 8093 64
+ 6721 6745
= 12147 1
+ 70 64
+ 148 6745
+ 148 1
= 12150 12151
spec 66 1 1027
spec 65 5 12153
refl 12149
law 12155
subst 12152 64 59 12154 12156
+ 1 6745
= 12147 12158
spec 65 17 12153
refl 12146
law 12161
subst 12159 8093 70 12160 12162
subst 12148 12149 77 12157 12163
* 5 113
+ 6721 59
= 12165 12166
spec 73 17 6138
spec 12167 5 12168
subst 12145 12146 77 12164 12169
* 2505 1
* 1 2505
= 12171 12172
spec 66 18 1027
spec 12173 1 12174
subst 12142 12143 77 12170 12175
gen 12176
gen 12177
gen 12178
mp 81 12140 12179
intro 12180
* 17 11266
* 17 193
+ 69 12183
= 12182 12184
imp 72 12185
all 12186
* 5 2645
+ 59 12072
= 12188 12189
ind 72
* 17 2318
= 12192 1
= 69 1
+ 59 0
+ 69 0
= 12196 12118
refl 12195
law 12198
subst 12197 0 12072 12087 12199
= 1 12196
add0 59
law 12202
subst 12201 12195 59 12203 12199
subst 12194 12195 12189 12200 12204
= 12192 70
refl 12188
law 12207
subst 12206 2645 1 8713 12208
subst 12193 59 12189 12205 12209
mp 12190 12191 12210
* 112 11279
= 12212 1
* 17 9
s 18
* 112 12215
= 12216 1
+ 68 17
* 112 18
+ 12219 112
= 12220 1
+ 71 17
+ 348 148
+ 12223 112
= 12224 1
+ 70 17
+ 69 12226
+ 148 112
+ 348 12228
+ 348 1
= 12229 12230
* 112 6
= 1 12232
mulS 17 1
law 12234
refl 12183
law 12236
subst 12233 12183 12226 12235 12237
refl 12227
law 12239
subst 12231 12226 12183 12238 12240
+ 12223 1
+ 348 12151
= 12242 12243
+ 6716 5
+ 12245 1
+ 6716 8
= 12246 12247
all 12248
spec 23 69 1027
spec 12249 70 12250
spec 12244 17 12251
subst 12225 12227 12184 12241 12252
= 12220 2494
refl 12218
law 12255
subst 12254 68 71 1027 12256
subst 12221 12222 12184 12253 12257
mulS 17 8
law 12259
subst 12217 12218 12184 12258 12260
= 12212 238
addS 5 1
law 12263
refl 12182
law 12265
subst 12262 11266 9 12264 12266
subst 12213 12214 12184 12261 12267
intro 12268
gen 12269
mp 12187 12211 12270
gen 12271
gen 12272
mp 75 12181 12273
intro 12274
= 12060 10267
imp 65 12276
all 12277
= 12066 48
ind 65
= 12072 1
* 0 5
= 1 12282
spec 49 1 1027
refl 48
law 12285
subst 12283 48 0 12284 12286
subst 12281 0 48 12287 12077
mp 12279 12280 12288
= 12107 1
= 12104 1
+ 64 5
= 1 1259
spec 62 1 1027
spec 61 5 12294
refl 10267
law 12296
subst 12293 10267 12292 12295 12297
= 12104 42
refl 12102
law 12300
subst 12299 59 64 1027 12301
subst 12291 12292 10267 12298 12302
subst 12290 12102 10267 12303 12110
intro 12304
gen 12305
mp 12278 12289 12306
gen 12307
mp 67 12275 12308
intro 12309
* 6 193
+ 12060 193
= 12311 12312
imp 61 12313
all 12314
+ 12066 0
= 10391 12316
ind 61
= 10395 1
+ 12072 0
= 1 12320
add0 12066
law 12322
refl 12316
law 12324
subst 12321 12316 12066 12323 12325
subst 10241 12066 12316 12326 12080
subst 12319 0 12316 12327 10399
mp 12317 12318 12328
* 168 6
= 12330 1
+ 8934 168
= 12332 1
+ 60 6
+ 69 5
+ 12335 168
= 12336 1
+ 60 5
s 12338
+ 12335 17
s 12340
= 12341 1
+ 12102 1
s 12343
+ 12104 5
s 12345
= 12346 1
+ 12102 193
+ 12104 6
= 12349 11268
refl 12348
law 12351
subst 12350 12102 12060 12113 12352
= 1 12349
addS 12102 1
law 12355
subst 12354 12348 12344 12356 12352
subst 12347 12348 12312 12353 12357
= 12341 193
+ 12335 1
+ 12118 5
= 12360 12361
+ 445 1
+ 12230 5
= 12363 12364
all 12365
spec 29 59 1027
spec 12366 1 12367
spec 12362 5 12368
refl 12339
law 12370
subst 12359 12338 12343 12369 12371
subst 12342 12344 12312 12358 12372
addS 60 5
law 12374
subst 12337 12339 12312 12373 12375
= 12332 2338
subst 12377 58 60 1027 10522
subst 12333 12334 12312 12376 12378
mulS 6 1
law 12380
subst 12331 10520 12312 12379 12381
intro 12382
gen 12383
mp 12315 12329 12384
gen 12385
mp 63 12310 12386
intro 12387
* 51 193
= 12389 193
imp 56 12390
all 12391
* 51 0
= 12393 0
ind 56
mul0 51
law 12396
mp 12394 12395 12397
* 51 6
= 12399 1
+ 55 51
+ 864 51
= 12402 1
+ 55 0
s 12404
+ 864 0
s 12406
= 12407 1
s 55
= 865 193
refl 12409
law 12411
subst 12410 55 1 1027 12412
= 12407 193
add0 55
law 12415
refl 12405
law 12417
subst 12414 12404 55 12416 12418
subst 12408 12409 193 12413 12419
addS 55 0
law 12421
subst 12403 12405 193 12420 12422
mulS 51 1
law 12424
subst 12400 12401 193 12423 12425
intro 12426
gen 12427
mp 12392 12398 12428
mp 57 12388 12429
intro 12430
= 6084 1
+ 12066 1
+ 12072 5
= 12434 1
= 12434 13
refl 12433
law 12437
subst 12436 12066 0 12077 12438
subst 12435 2 1 12046 12439
mulS 1 0
law 12441
subst 12432 12433 1 12440 12442
gen 12443
mp 54 12431 12444
intro 12445
* 0 193
= 12447 0
imp 49 12448
all 12449
* 0 0
= 12451 0
ind 49
mul0 0
law 12454
mp 12452 12453 12455
* 0 6
= 12457 1
+ 48 0
+ 12282 0
= 12460 1
add0 48
law 12462
subst 12461 48 0 1027 12463
mulS 0 1
law 12465
subst 12458 12459 0 12464 12466
intro 12467
gen 12468
mp 12450 12456 12469
mp 50 12446 12470
intro 12471
= 113 25
imp 12473 4833
= 128 8
= 127 5
imp 12475 12476
all 12477
spec 40 17 1027
spec 12478 5 12479
spec 12474 1 12480
= 135 1
= 11324 1
spec 14 5 8706
subst 12483 13 8 12484 1027
subst 12482 42 8 12485 11360
mp 36 12481 12486
intro 12487
gen 12488
gen 12489
gen 12490
mp 47 12472 12491
intro 12492
+ 17 193
= 12494 11266
imp 12495 37
imp 38 12496
all 12497
= 2318 2645
imp 12499 104
ind 38
subst 12026 2645 1 8713 1027
subst 1700 2318 1 12502 11284
intro 12503
mp 12500 12501 12504
= 11319 9
inj 25 8
law 12507
+ 112 6
= 12509 1
subst 12510 11266 9 12264 1027
= 1 12509
addS 17 1
law 12513
refl 12494
law 12515
subst 12512 12494 11319 12514 12516
subst 11322 12494 9 12511 12517
mp 12506 12508 12518
mp 36 1027 12519
intro 12520
intro 12521
gen 12522
mp 12498 12505 12523
gen 12524
gen 12525
mp 41 12493 12526
intro 12527
+ 112 18
= 12529 1
+ 2505 5
= 12531 1
+ 2492 1
+ 17 112
+ 12534 1
= 12535 6791
spec 2196 17 2197
spec 12536 1 12537
= 12531 13
refl 19
law 12540
subst 12539 18 2492 2504 12541
subst 12532 12533 31 12538 12542
= 1 12531
+ 2505 1
= 12545 6790
spec 6815 5 6816
spec 12546 1 12547
subst 12544 19 20 12548 12541
subst 12530 19 31 12543 12549
gen 12550
gen 12551
gen 12552
mp 35 12528 12553
intro 12554
+ 17 13
+ 135 17
= 1 12557
spec 6815 1 6816
spec 2195 5 12559
refl 26
law 12561
subst 12558 26 12556 12560 12562
= 12529 113
refl 20
law 12565
subst 12564 8 13 6300 12566
subst 12530 12556 26 12563 12567
subst 12532 20 26 12568 12548
gen 12569
gen 12570
gen 12571
mp 30 12555 12572
intro 12573
+ 18 193
+ 17 11266
= 12575 12576
imp 21 12577
all 12578
+ 8 0
+ 5 2645
= 12580 12581
ind 21
+ 18 0
= 12584 1
= 18 25
= 1 2318
refl 2645
law 12588
subst 12587 2645 1 8713 12589
refl 8
law 12591
subst 12586 1 2645 12590 12592
add0 8
law 12594
subst 12585 8 12581 12593 12595
mp 12582 12583 12596
+ 2505 6
= 12598 1
s 19
s 12531
= 12601 1
s 20
s 12529
= 12604 1
+ 17 9
+ 112 12215
= 12607 113
= 1 11279
subst 12609 11266 9 12264 11292
refl 12606
law 12611
subst 12608 9 11266 12610 12612
= 1 12607
addS 17 8
law 12615
subst 12614 12606 12603 12616 12612
subst 12605 12606 12576 12613 12617
= 12601 193
refl 12600
law 12620
subst 12619 19 20 1027 12621
subst 12602 12603 12576 12618 12622
addS 18 1
law 12624
subst 12599 12600 12576 12623 12625
intro 12626
gen 12627
mp 12579 12597 12628
gen 12629
gen 12630
mp 24 12574 12631
intro 12632
= 11266 8676
imp 14 12634
all 12635
= 2645 2
ind 14
+ 0 5
= 1 12639
refl 2
law 12641
subst 12640 2 1 12046 12642
subst 12024 1 2 12643 8713
mp 12637 12638 12644
= 12215 1
s 13
= 1 8679
spec 11 1 1027
spec 10 5 12649
subst 12648 8676 12647 12650 8725
= 12215 193
refl 9
law 12653
subst 12652 8 13 1027 12654
subst 12646 12647 8676 12651 12655
subst 11280 9 8676 12656 12264
intro 12657
gen 12658
mp 12636 12645 12659
gen 12660
mp 16 12633 12661
intro 12662
+ 6 193
s 11266
= 12664 12665
imp 10 12666
all 12667
+ 193 0
= 12669 8710
ind 10
+ 6 0
= 12672 1
subst 11217 1 2645 12590 11242
add0 193
law 12675
subst 12673 193 8710 12674 12676
mp 12670 12671 12677
+ 168 6
= 12679 1
s 7
s 8682
= 12682 1
s 9
s 12215
= 12685 193
refl 12684
law 12687
subst 12686 9 11266 12610 12688
= 12682 193
refl 12681
law 12691
subst 12690 7 9 1027 12692
subst 12683 12684 12665 12689 12693
addS 6 1
law 12695
subst 12680 12681 12665 12694 12696
intro 12697
gen 12698
mp 12668 12678 12699
gen 12700
mp 12 12663 12701
intro 12702
+ 0 193
= 12704 193
imp 3 12705
all 12706
= 1359 0
ind 3
mp 12708 12709 1574
+ 0 6
= 12711 1
s 2
s 12639
= 12714 193
refl 12713
law 12716
subst 12715 2 1 1027 12717
addS 0 1
law 12719
subst 12712 12713 193 12718 12720
intro 12721
gen 12722
mp 12707 12710 12723
mp 4 12703 12724"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → ((n1 = (n2 + n2)) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((n0 = 0) → ((n7 + n8) = (Nat.succ (Nat.succ 0)))) → (((((n0 = (Nat.succ 0)) → (n8 = (Nat.succ 0))) → (((n0 = (Nat.succ (Nat.succ 0))) → (n8 = n7)) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (Nat.succ (Nat.succ 0))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((n1 = (Nat.succ (n2 + n2))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((n0 = 0) → ((n7 + n8) = (Nat.succ (Nat.succ 0)))) → (((((n0 = (Nat.succ 0)) → (n8 = (Nat.succ 0))) → (((n0 = (Nat.succ (Nat.succ 0))) → (n8 = n7)) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n0)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → ((n1 = (n2 + n2)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ (Nat.succ 0)))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((n0 = 0) → ((n7 + n8) = (Nat.succ (Nat.succ 0)))) ∧ (((n0 = (Nat.succ 0)) → (n8 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ (Nat.succ 0))) → (n8 = n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n3 = (Nat.succ (Nat.succ 0))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ (Nat.succ 0)))) → ((n1 = (Nat.succ (n2 + n2))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ (Nat.succ 0)))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((n0 = 0) → ((n7 + n8) = (Nat.succ (Nat.succ 0)))) ∧ (((n0 = (Nat.succ 0)) → (n8 = (Nat.succ 0))) ∧ ((n0 = (Nat.succ (Nat.succ 0))) → (n8 = n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n3 = n0)))))))))) :=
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
