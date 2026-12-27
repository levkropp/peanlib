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
  peanis_table% "v n2
z
= 0 1
bot
imp 2 3
v n0
* 0 5
v n4
= 6 7
imp 8 3
all 9
imp 10 3
v n3
= 6 12
imp 13 3
all 14
imp 15 3
v n1
* 17 5
v n5
= 18 19
imp 20 3
all 21
imp 22 3
= 18 7
imp 24 3
all 25
imp 26 3
= 18 12
imp 28 3
all 29
imp 30 3
imp 27 31
imp 23 32
all 33
imp 34 3
imp 16 35
imp 36 3
imp 37 3
imp 11 38
imp 39 3
= 17 1
= 5 1
imp 41 42
s 1
+ 44 5
= 45 0
imp 46 3
all 47
imp 48 3
s 17
+ 50 5
= 51 12
imp 52 3
all 53
imp 54 3
* 0 17
+ 56 5
= 57 7
imp 58 3
imp 55 59
imp 60 3
imp 61 3
all 62
imp 63 3
imp 49 64
imp 65 3
imp 43 66
imp 67 3
* 19 5
* 17 7
= 69 70
imp 71 3
all 72
imp 73 3
= 6 17
imp 75 3
all 76
imp 77 3
imp 74 78
imp 78 74
imp 80 3
imp 79 81
imp 82 3
all 83
imp 68 84
imp 40 85
imp 4 86
all 87
all 88
all 89
all 90"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
= 17 0
imp 233 86
* 114 17
* 235 1
= 236 150
imp 237 86
all 238
imp 239 86
= 67 5
imp 241 86
all 242
imp 243 86
imp 240 244
imp 234 245
all 246
all 247
all 248
+ 51 1
= 250 5
imp 251 86
all 252
imp 253 86
imp 254 199
all 255
= 7 17
imp 257 86
all 258
imp 259 86
imp 202 260
all 261
all 262
s 129
+ 264 1
v n5
s 266
= 265 267
imp 268 86
all 269
imp 270 86
* 264 5
+ 272 114
= 273 266
* 264 1
+ 275 17
= 276 266
imp 277 206
imp 274 278
imp 271 279
all 280
all 281
all 282
all 283
all 284
all 285
s 114
+ 287 1
= 288 266
imp 289 86
all 290
imp 291 86
* 129 114
+ 293 17
= 294 266
imp 295 86
imp 292 296
imp 297 86
= 7 266
imp 299 86
all 300
imp 301 86
* 129 5
+ 303 1
= 304 266
imp 305 86
imp 302 306
imp 307 86
= 114 5
= 17 1
imp 310 86
imp 309 311
imp 312 86
imp 308 313
imp 298 314
all 315
all 316
all 317
all 318
all 319
all 320
= 5 0
imp 233 322
= 250 114
imp 324 86
all 325
imp 326 86
= 7 129
imp 328 86
all 329
imp 330 86
+ 235 1
= 332 129
imp 333 86
imp 331 334
imp 335 86
imp 336 86
all 337
imp 338 86
imp 327 339
imp 340 86
imp 323 341
imp 342 86
imp 233 193
+ 150 1
= 345 129
imp 346 86
imp 331 347
imp 348 86
imp 349 86
all 350
imp 351 86
imp 327 352
imp 353 86
imp 344 354
imp 355 86
imp 356 106
imp 343 357
all 358
all 359
all 360
all 361
= 7 114
imp 363 86
all 364
imp 365 86
+ 66 1
= 367 114
imp 368 86
imp 366 369
imp 370 86
imp 371 343
all 372
all 373
all 374
all 375
* 114 1
= 377 17
imp 378 86
all 379
imp 380 86
= 345 17
imp 382 86
imp 331 383
imp 384 86
imp 385 86
all 386
imp 387 86
imp 327 388
imp 389 86
imp 344 390
imp 391 86
imp 392 241
imp 381 393
all 394
all 395
all 396
imp 218 86
all 398
imp 399 86
imp 400 193
all 401
= 56 17
imp 403 86
all 404
imp 405 86
imp 406 406
imp 94 407
all 408
imp 409 86
imp 89 410
imp 411 86
imp 412 86
imp 94 413
imp 414 86
all 415
= 250 6
imp 417 86
all 418
imp 419 86
all 420
= 7 287
imp 422 86
all 423
imp 424 86
* 287 1
+ 426 5
= 427 17
imp 428 86
all 429
imp 430 86
imp 431 86
imp 425 432
imp 433 86
imp 434 86
all 435
imp 436 86
all 437
all 438
imp 371 86
all 440
imp 441 86
imp 442 86
all 443
imp 444 86
imp 254 445
all 446
all 447
= 1 114
imp 233 449
+ 377 5
= 451 129
imp 452 86
all 453
imp 454 86
imp 455 86
imp 366 456
imp 457 86
imp 327 458
imp 459 86
imp 450 460
imp 461 86
imp 371 462
all 463
all 464
all 465
all 466
= 1 17
imp 322 468
= 250 17
imp 470 86
all 471
imp 472 86
+ 67 5
= 474 114
imp 475 86
all 476
imp 477 86
imp 478 86
imp 260 479
imp 480 86
imp 473 481
imp 482 86
imp 469 483
imp 484 86
imp 485 86
all 486
imp 487 86
all 488
all 489
imp 175 110
all 491
all 492
= 56 114
imp 494 86
all 495
imp 496 86
= 56 129
imp 498 86
all 499
imp 500 86
imp 497 406
imp 501 502
all 503
imp 504 86
imp 406 505
imp 506 86
imp 507 86
imp 497 508
imp 509 86
imp 501 406
imp 497 511
all 512
imp 513 86
imp 497 514
imp 515 86
imp 516 86
imp 406 517
imp 518 86
imp 510 519
all 520
all 521
all 522
= 377 18
imp 524 86
all 525
imp 526 86
= 377 5
imp 528 86
all 529
imp 530 86
imp 527 531
imp 381 532
all 533
all 534
all 535
imp 527 381
imp 531 537
all 538
all 539
all 540
+ 17 150
+ 0 377
= 542 543
imp 544 86
all 545
imp 546 86
imp 547 86
all 548
imp 549 86
imp 550 244
all 551
all 552
* 266 5
+ 129 554
* 266 1
+ 114 556
= 555 557
imp 558 86
all 559
imp 560 86
imp 561 86
all 562
imp 563 86
+ 114 554
+ 17 556
= 565 566
imp 567 86
all 568
imp 569 86
imp 570 86
all 571
imp 572 86
= 555 566
imp 574 86
all 575
imp 576 86
imp 577 86
all 578
imp 579 86
imp 573 580
imp 564 581
all 582
all 583
all 584
all 585
+ 114 303
* 129 1
+ 17 588
= 587 589
imp 590 86
all 591
imp 592 86
imp 593 86
all 594
imp 595 86
+ 17 303
+ 114 588
= 597 598
imp 599 86
all 600
imp 601 86
imp 602 86
all 603
imp 604 86
imp 596 605
all 606
all 607
all 608
= 588 114
imp 610 86
all 611
imp 612 86
imp 596 573
imp 613 614
all 615
all 616
all 617
all 618
imp 244 550
all 620
all 621
= 56 266
imp 623 86
all 624
imp 625 86
imp 626 406
imp 501 627
all 628
imp 629 86
imp 501 630
imp 631 86
imp 632 86
imp 497 633
imp 634 86
imp 497 627
all 636
imp 637 86
imp 501 638
imp 639 86
imp 640 86
imp 406 641
imp 642 86
imp 635 643
imp 564 644
all 645
all 646
all 647
all 648
imp 322 193
imp 473 442
imp 651 86
imp 650 652
imp 653 86
imp 654 86
all 655
imp 656 86
all 657
all 658
imp 462 371
imp 343 660
imp 327 661
all 662
all 663
all 664
all 665
imp 462 368
imp 343 667
all 668
all 669
all 670
all 671
+ 129 377
= 542 673
imp 674 86
all 675
imp 676 86
imp 677 86
all 678
imp 679 86
imp 485 680
all 681
all 682
all 683
= 114 0
= 5 17
imp 685 686
= 250 129
imp 688 86
all 689
imp 690 86
= 171 129
imp 692 86
all 693
imp 694 86
+ 588 17
= 696 114
imp 697 86
all 698
imp 699 86
imp 700 86
imp 695 701
imp 702 86
imp 691 703
imp 704 86
imp 687 705
imp 706 86
imp 626 511
all 708
imp 709 86
imp 497 710
imp 711 86
imp 712 86
imp 501 713
imp 714 86
imp 643 715
imp 707 716
all 717
all 718
all 719
all 720
= 25 114
imp 722 86
all 723
imp 724 86
imp 510 86
all 726
imp 727 86
imp 725 728
all 729
all 730
all 731
all 728
all 733
imp 244 531
imp 381 735
all 736
all 737
all 738
imp 244 240
all 740
all 741
all 742
= 377 266
imp 744 86
all 745
imp 746 86
= 377 129
imp 748 86
all 749
imp 750 86
v n6
= 56 752
imp 753 86
all 754
imp 755 86
imp 626 501
imp 756 757
all 758
imp 759 86
imp 751 760
imp 761 86
imp 762 86
imp 747 763
imp 764 86
* 17 266
= 56 766
imp 767 86
all 768
imp 769 86
* 17 129
= 56 771
imp 772 86
all 773
imp 774 86
* 17 114
= 56 776
imp 777 86
all 778
imp 779 86
imp 775 780
imp 770 781
imp 765 782
all 783
all 784
all 785
all 786
all 787
= 332 266
imp 789 86
imp 331 790
imp 791 86
imp 792 86
all 793
imp 794 86
imp 327 795
imp 796 86
imp 323 797
imp 798 86
* 5 129
= 556 800
imp 801 86
all 802
imp 803 86
imp 804 244
imp 244 804
imp 806 86
imp 805 807
imp 808 86
imp 234 809
imp 799 810
imp 765 811
all 812
all 813
all 814
all 815
all 816
= 48 5
imp 818 86
all 819
imp 820 86
imp 821 193
all 822
= 588 752
imp 824 86
all 825
imp 826 86
= 588 266
imp 828 86
all 829
imp 830 86
v n7
= 56 832
imp 833 86
all 834
imp 835 86
imp 756 626
imp 836 837
all 838
imp 839 86
imp 831 840
imp 841 86
imp 842 86
imp 827 843
imp 844 86
imp 685 233
+ 293 1
= 847 752
imp 848 86
imp 302 849
imp 850 86
imp 851 86
all 852
imp 853 86
imp 691 854
imp 855 86
imp 846 856
imp 857 86
imp 685 86
* 752 1
* 5 266
= 860 861
imp 862 86
all 863
imp 864 86
imp 865 531
imp 531 865
imp 867 86
imp 866 868
imp 869 86
imp 859 870
imp 858 871
imp 845 872
= 556 832
imp 874 86
all 875
imp 876 86
= 556 752
imp 878 86
all 879
imp 880 86
v n8
= 56 882
imp 883 86
all 884
imp 885 86
imp 836 756
imp 886 887
all 888
imp 889 86
imp 881 890
imp 891 86
imp 892 86
imp 877 893
imp 894 86
= 129 0
imp 896 322
= 250 266
imp 898 86
all 899
imp 900 86
= 7 752
imp 902 86
all 903
imp 904 86
* 266 17
+ 906 1
= 907 832
imp 908 86
imp 905 909
imp 910 86
imp 911 86
all 912
imp 913 86
imp 901 914
imp 915 86
imp 897 916
imp 917 86
imp 896 86
* 832 1
* 5 752
= 920 921
imp 922 86
all 923
imp 924 86
imp 925 244
imp 244 925
imp 927 86
imp 926 928
imp 929 86
imp 919 930
imp 918 931
imp 895 932
all 933
= 377 882
imp 935 86
all 936
imp 937 86
= 377 832
imp 939 86
all 940
imp 941 86
v n9
= 56 943
imp 944 86
all 945
imp 946 86
imp 886 501
imp 947 948
all 949
imp 950 86
imp 942 951
imp 952 86
imp 953 86
imp 938 954
imp 955 86
= 332 882
imp 957 86
imp 331 958
imp 959 86
imp 960 86
all 961
imp 962 86
imp 327 963
imp 964 86
imp 323 965
imp 966 86
* 882 1
* 5 832
= 968 969
imp 970 86
all 971
imp 972 86
imp 973 244
imp 244 973
imp 975 86
imp 974 976
imp 977 86
imp 234 978
imp 967 979
imp 956 980
all 981
all 982
= 377 943
imp 984 86
all 985
imp 986 86
v n10
= 56 988
imp 989 86
all 990
imp 991 86
imp 992 757
all 993
imp 994 86
imp 751 995
imp 996 86
imp 997 86
imp 987 998
imp 999 86
= 332 943
imp 1001 86
imp 331 1002
imp 1003 86
imp 1004 86
all 1005
imp 1006 86
imp 327 1007
imp 1008 86
imp 323 1009
imp 1010 86
* 943 1
= 1012 800
imp 1013 86
all 1014
imp 1015 86
imp 1016 244
imp 244 1016
imp 1018 86
imp 1017 1019
imp 1020 86
imp 234 1021
imp 1011 1022
imp 1000 1023
all 1024
all 1025
all 1026
hyp
spec 816 129 1028
spec 1027 114 1029
spec 983 17 1030
spec 934 5 1031
spec 873 1 1032
mp 765 1033 1028
mp 799 1034 1028
= 48 129
imp 1036 86
all 1037
imp 1038 86
spec 822 114 1028
mp 762 1028 1028
intro 1041
intro 1042
mp 764 1028 1043
intro 1044
dne 1045
mp 751 1028 1028
intro 1047
intro 1048
mp 761 1046 1049
intro 1050
dne 1051
subst 626 17 0 1028 1052
mp 1039 1040 1053
mp 685 1028 1054
intro 1055
mp 234 1035 1056
gen 1057
intro 1058
intro 1059
intro 1060
gen 1061
gen 1062
gen 1063
gen 1064
intro 1065
spec 49 1 1028
* 0 5
= 1 1068
refl 48
law 1070
subst 1069 48 5 1028 1071
subst 310 48 0 1067 1072
mp 322 1028 1073
intro 1074
gen 1075
mp 820 1028 1076
intro 1077
dne 1078
intro 1079
gen 1080
mp 823 1066 1081
intro 1082
* 293 1
= 1084 303
imp 1085 86
all 1086
imp 1087 86
imp 1088 531
imp 859 1089
* 906 1
= 1091 554
imp 1092 86
all 1093
imp 1094 86
imp 1095 244
imp 919 1096
all 1097
spec 248 17 1028
spec 1098 5 1099
spec 1090 1 1100
mp 234 1101 1028
= 56 148
imp 1103 86
all 1104
imp 1105 86
= 1 235
imp 685 193
= 304 752
imp 1109 86
imp 302 1110
imp 1111 86
imp 1112 86
all 1113
imp 1114 86
imp 691 1115
imp 1116 86
imp 1108 1117
imp 1118 86
imp 1119 744
imp 827 1120
= 556 17
imp 1122 86
all 1123
imp 1124 86
imp 896 193
+ 554 1
= 1127 17
imp 1128 86
imp 905 1129
imp 1130 86
imp 1131 86
all 1132
imp 1133 86
imp 901 1134
imp 1135 86
imp 1126 1136
imp 1137 86
= 588 5
imp 1138 1139
imp 1125 1140
all 1141
spec 396 17 1028
spec 1142 129 1143
spec 1121 5 1144
mp 747 1028 1028
intro 1146
intro 1147
mp 764 1028 1148
intro 1149
dne 1150
mp 747 1145 1151
mp 799 1152 1028
refl 66
law 1154
subst 1107 66 129 1153 1155
= 860 5
imp 1157 86
all 1158
imp 1159 86
* 1 17
= 1 150
* 1 114
= 377 1163
spec 63 17 1028
spec 1164 1 1165
refl 67
law 1167
subst 1162 67 1161 1166 1168
= 556 861
imp 1170 86
all 1171
imp 1172 86
* 17 752
= 56 1174
imp 1175 86
all 1176
imp 1177 86
imp 770 775
imp 1178 1179
imp 845 1180
* 17 832
= 56 1182
imp 1183 86
all 1184
imp 1185 86
imp 1178 770
imp 1186 1187
imp 895 1188
all 1189
* 17 882
= 56 1191
imp 1192 86
all 1193
imp 1194 86
imp 1186 780
imp 1195 1196
imp 956 1197
all 1198
all 1199
* 17 943
= 56 1201
imp 1202 86
all 1203
imp 1204 86
imp 1205 781
imp 1000 1206
all 1207
all 1208
all 1209
spec 787 129 1028
spec 1210 114 1211
spec 1200 17 1212
spec 1190 1 1213
spec 1181 129 1214
mp 765 1215 1028
* 1 129
= 588 1217
spec 1171 1 1028
* 1 266
= 556 1220
spec 63 129 1028
spec 1221 1 1222
mp 1218 1219 1223
intro 1224
mp 1173 1216 1225
mp 804 1226 1028
subst 1160 1161 67 1169 1227
subst 1106 129 66 1156 1228
mp 240 1102 1229
intro 1230
mp 805 1028 1231
= 860 766
imp 1233 86
all 1234
imp 1235 86
mp 842 1028 1028
intro 1237
intro 1238
mp 844 1028 1239
intro 1240
dne 1241
mp 831 1028 1028
intro 1243
intro 1244
mp 841 1242 1245
intro 1246
dne 1247
* 114 752
= 920 1249
imp 1250 86
all 1251
imp 1252 86
* 752 56
= 1254 766
spec 1251 56 1028
* 832 66
= 1257 1
* 293 56
* 266 129
* 1260 66
= 1261 1
* 150 588
* 148 554
= 1264 1
* 17 588
* 114 554
= 1267 377
refl 1266
law 1269
subst 1268 588 266 1028 1270
* 1 554
= 1264 1272
refl 1263
law 1274
subst 1273 150 17 1028 1275
subst 1265 1266 766 1271 1276
* 114 129
* 5 1278
* 1 1279
= 1 1264
* 5 114
* 1282 1217
* 771 861
= 1284 1
* 1 1278
* 5 1286
* 129 266
* 5 1288
* 17 1289
= 1290 1
* 61 1278
* 5 17
* 1293 1
* 5 67
= 1294 1295
spec 83 1 1028
spec 82 5 1297
spec 1296 1278 1298
* 56 1278
* 66 1288
* 1 1288
= 1301 1302
= 67 1161
spec 63 5 1028
spec 1304 1 1305
refl 1300
law 1307
subst 1303 56 61 1306 1308
= 1 1301
* 150 1
* 114 56
= 1311 1312
all 1313
spec 83 5 1028
spec 1314 1 1315
spec 81 1278 1316
subst 1310 1300 1287 1317 1308
subst 1291 1300 1292 1309 1318
subst 1291 1292 1280 1299 1319
* 114 1217
* 5 1321
* 129 861
* 17 1323
= 1324 67
= 1323 1
* 1163 129
* 800 1
* 5 588
= 1328 1329
spec 82 114 1297
spec 1330 129 1331
* 377 129
* 303 266
= 1334 1220
spec 63 114 1028
spec 1218 1 1336
refl 1333
law 1338
subst 1335 377 1163 1337 1339
= 1 1334
* 303 1
* 129 56
= 1342 1343
* 554 1
* 266 56
= 1345 1346
all 1347
spec 83 114 1028
spec 1348 1 1349
spec 1344 129 1350
subst 1341 1333 1321 1351 1339
subst 1326 1333 1327 1340 1352
subst 1326 1327 1286 1332 1353
refl 1322
law 1355
subst 1325 1321 1286 1354 1356
* 771 1
= 1358 1266
spec 1314 114 1315
spec 1359 1217 1360
subst 1285 1322 1287 1357 1361
subst 1285 1287 1280 1320 1362
* 1282 588
* 771 554
= 1365 1358
refl 1364
law 1367
subst 1366 588 1217 1223 1368
spec 1218 5 1336
subst 1273 150 1282 1370 1275
subst 1265 1364 1283 1369 1371
subst 1265 1283 1280 1363 1372
subst 1281 1263 1280 1373 1275
* 1278 61
* 1288 1293
= 1376 1
* 1 800
* 114 1378
* 5 766
* 129 1380
= 1381 1
* 114 800
* 1 1383
* 129 766
* 5 1385
= 1386 56
= 1385 1
* 1282 129
spec 1359 129 1360
* 150 129
* 148 266
= 1392 1220
refl 1391
law 1394
subst 1393 150 1282 1370 1395
= 1 1392
* 148 1
* 129 67
= 1398 1399
spec 1348 5 1349
spec 1400 129 1401
subst 1397 1391 1383 1402 1395
subst 1388 1391 1389 1396 1403
subst 1388 1389 1279 1390 1404
refl 1384
law 1406
subst 1387 1383 1279 1405 1407
* 1163 800
spec 1330 800 1331
* 377 800
* 303 766
* 1 766
= 1412 1413
refl 1411
law 1415
subst 1414 377 1163 1337 1416
= 1 1412
spec 1344 800 1350
subst 1418 1411 1379 1419 1416
subst 1382 1411 1409 1417 1420
subst 1382 1409 1384 1410 1421
subst 1382 1384 1280 1408 1422
* 129 61
* 114 1424
* 266 1293
* 129 1426
= 1427 588
= 1426 1
* 1 303
* 5 906
= 1431 56
spec 1221 5 1222
refl 1430
law 1434
subst 1432 303 800 1433 1435
* 1217 5
* 861 1
* 5 556
= 1438 1439
spec 82 129 1297
spec 1440 5 1441
* 588 5
* 554 17
= 1444 1161
refl 1443
law 1446
subst 1445 588 1217 1223 1447
= 1 1444
* 752 5
* 1450 1
= 1451 1254
all 1452
spec 83 129 1028
spec 1453 1 1454
spec 1347 5 1455
subst 1449 1443 1424 1456 1447
subst 1429 1443 1437 1448 1457
subst 1429 1437 1430 1442 1458
subst 1429 1430 1378 1436 1459
refl 1425
law 1461
subst 1428 1424 1378 1460 1462
* 1288 1
* 129 556
= 1464 1465
spec 1348 129 1349
spec 1466 61 1467
subst 1377 1425 1379 1463 1468
subst 1377 1379 1280 1423 1469
* 1278 56
* 1288 66
= 1472 1464
refl 1471
law 1474
subst 1473 56 61 1306 1475
* 1 66
= 1261 1477
spec 1221 114 1222
refl 1259
law 1480
subst 1478 293 1278 1479 1481
subst 1262 1471 1375 1476 1482
subst 1262 1375 1280 1470 1483
subst 1262 1280 1263 1374 1484
subst 1262 1263 766 1277 1485
= 1257 1477
= 1 1260
imp 896 685
+ 1260 1
= 1490 832
imp 1491 86
imp 905 1492
imp 1493 86
imp 1494 86
all 1495
imp 1496 86
imp 901 1497
imp 1498 86
imp 1489 1499
imp 1500 86
= 860 882
imp 1502 86
all 1503
imp 1504 86
= 266 0
imp 1506 193
= 250 752
imp 1508 86
all 1509
imp 1510 86
= 7 832
imp 1512 86
all 1513
imp 1514 86
+ 1450 1
= 1516 882
imp 1517 86
imp 1515 1518
imp 1519 86
imp 1520 86
all 1521
imp 1522 86
imp 1511 1523
imp 1524 86
imp 1507 1525
imp 1526 86
imp 1527 874
imp 1505 1528
= 920 17
imp 1530 86
all 1531
imp 1532 86
= 752 0
imp 1534 193
= 250 832
imp 1536 86
all 1537
imp 1538 86
= 7 882
imp 1540 86
all 1541
imp 1542 86
* 832 5
+ 1544 1
= 1545 17
imp 1546 86
imp 1543 1547
imp 1548 86
imp 1549 86
all 1550
imp 1551 86
imp 1539 1552
imp 1553 86
imp 1535 1554
imp 1555 86
imp 1556 1157
imp 1533 1557
all 1558
spec 396 129 1028
spec 1559 752 1560
spec 1529 114 1561
mp 877 1028 1028
intro 1563
intro 1564
mp 894 1028 1565
intro 1566
dne 1567
mp 877 1562 1568
mp 1501 1569 1028
refl 293
law 1571
subst 1488 293 752 1570 1572
refl 1254
law 1574
subst 1487 752 293 1573 1575
subst 1258 1259 766 1486 1576
mp 1255 1256 1577
intro 1578
mp 1253 1028 1579
intro 1580
gen 1581
mp 830 1248 1582
intro 1583
dne 1584
mp 1236 1028 1585
intro 1586
gen 1587
mp 243 1028 1588
intro 1589
dne 1590
intro 1591
mp 806 1232 1592
intro 1593
intro 1594
intro 1595
intro 1596
gen 1597
gen 1598
gen 1599
gen 1600
gen 1601
mp 817 1083 1602
intro 1603
imp 322 86
= 56 1249
imp 1606 86
all 1607
imp 1608 86
* 114 266
= 56 1610
imp 1611 86
all 1612
imp 1613 86
* 129 832
= 56 1615
imp 1616 86
all 1617
imp 1618 86
* 129 752
= 56 1620
imp 1621 86
all 1622
imp 1623 86
imp 1624 406
imp 1619 1625
all 1626
imp 1627 86
imp 1614 1628
imp 1629 86
imp 1630 86
imp 1609 1631
imp 1632 86
imp 1633 86
all 1634
* 266 882
= 56 1636
imp 1637 86
all 1638
imp 1639 86
imp 1640 502
all 1641
imp 1642 86
imp 406 1643
imp 1644 86
imp 1645 86
imp 1619 1646
imp 1647 86
imp 1648 86
all 1649
imp 1650 86
spec 733 800 1028
spec 1651 1282 1652
= 67 1278
imp 1654 86
all 1655
imp 1656 86
= 377 1610
imp 1658 86
all 1659
imp 1660 86
= 377 1249
imp 1662 86
all 1663
imp 1664 86
mp 1630 1028 1028
intro 1666
intro 1667
mp 1632 1028 1668
intro 1669
dne 1670
mp 1627 1028 1028
intro 1672
intro 1673
mp 1629 1671 1674
intro 1675
dne 1676
spec 1626 17 1677
= 766 766
spec 1663 266 1028
refl 766
law 1681
mp 1679 1680 1682
intro 1683
mp 1665 1678 1684
= 771 771
spec 1659 129 1028
refl 771
law 1688
mp 1686 1687 1689
intro 1690
mp 1661 1685 1691
= 377 1288
imp 1693 86
all 1694
imp 1695 86
= 67 1288
imp 1697 86
all 1698
imp 1699 86
imp 1139 86
all 1701
imp 1702 86
imp 531 1703
imp 613 1704
= 556 5
imp 1706 86
all 1707
imp 1708 86
imp 244 1709
imp 1125 1710
all 1711
spec 738 17 1028
spec 1712 5 1713
spec 1705 1278 1714
= 377 1620
imp 1716 86
all 1717
imp 1718 86
= 377 1615
imp 1720 86
all 1721
imp 1722 86
* 266 832
= 56 1724
imp 1725 86
all 1726
imp 1727 86
imp 1728 497
imp 1640 1729
= 67 1620
imp 1731 86
all 1732
imp 1733 86
all 1730
imp 1735 86
imp 1734 1736
= 67 1615
imp 1738 86
all 1739
imp 1740 86
imp 1737 86
imp 1742 86
imp 1741 1743
mp 1742 1028 1028
intro 1745
intro 1746
mp 1744 1028 1747
intro 1748
dne 1749
mp 1735 1028 1028
intro 1751
intro 1752
mp 1737 1750 1753
intro 1754
dne 1755
spec 1730 17 1756
mp 1723 1757 1028
mp 1719 1758 1028
mp 381 1715 1759
* 266 752
= 56 1761
imp 1762 86
all 1763
imp 1764 86
imp 244 1095
* 752 17
* 1767 1
= 1768 1450
imp 1769 86
all 1770
imp 1771 86
imp 244 1772
all 1773
spec 742 114 1028
spec 1774 1 1775
spec 1766 129 1776
mp 892 1028 1028
intro 1778
intro 1779
mp 894 1028 1780
intro 1781
dne 1782
mp 889 1028 1028
intro 1784
intro 1785
mp 891 1783 1786
intro 1787
dne 1788
spec 888 1 1789
= 1342 1615
imp 1791 86
all 1792
imp 1793 86
imp 1506 86
imp 1772 244
imp 1795 1796
all 1797
spec 248 114 1028
spec 1798 1 1799
spec 1097 752 1800
mp 859 1801 1028
= 1 303
refl 377
law 1804
subst 1803 377 5 1028 1805
mp 1741 1028 1028
intro 1807
intro 1808
mp 1744 1028 1809
intro 1810
dne 1811
subst 1640 5 377 1806 1812
mp 1794 1802 1813
mp 836 1790 1814
= 1342 1620
imp 1816 86
all 1817
imp 1818 86
spec 1097 266 1800
mp 859 1820 1028
mp 1734 1028 1028
intro 1822
intro 1823
mp 1737 1750 1824
intro 1825
dne 1826
subst 1728 5 377 1806 1827
mp 1819 1821 1828
mp 756 1815 1829
mp 626 1777 1830
subst 1765 377 5 1028 1831
mp 1700 1760 1832
mp 1696 1028 1833
intro 1834
gen 1835
mp 530 1692 1836
intro 1837
dne 1838
mp 1657 1028 1839
intro 1840
gen 1841
mp 1635 1653 1842
intro 1843
dne 1844
mp 780 1028 1845
intro 1846
= 1 776
= 1163 0
refl 5
law 1850
subst 468 5 0 1028 1851
spec 49 17 1028
subst 1849 0 5 1852 1853
refl 1293
law 1855
subst 1848 1293 0 1854 1856
spec 94 1 1028
subst 244 0 1293 1857 1858
mp 780 1028 1859
intro 1860
mp 1605 1847 1861
intro 1862
dne 1863
intro 1864
intro 1865
intro 1866
gen 1867
gen 1868
gen 1869
gen 1870
gen 1871
mp 788 1604 1872
intro 1873
= 1084 148
imp 1875 86
all 1876
imp 1877 86
spec 1876 1 1028
* 293 5
= 1880 1
* 114 67
* 129 150
= 1883 588
refl 1882
law 1885
subst 1884 67 5 1028 1886
* 1 776
= 1 1883
= 1883 1
* 114 1161
* 129 1282
= 1892 1
* 1 235
* 5 293
= 1895 56
spec 1218 17 1336
refl 1894
law 1898
subst 1896 235 776 1897 1899
* 1163 17
spec 1330 17 1331
* 377 17
* 303 114
= 1904 1163
refl 1903
law 1906
subst 1905 377 1163 1337 1907
= 1 1904
spec 1344 17 1350
subst 1909 1903 1891 1910 1907
subst 1893 1903 1901 1908 1911
subst 1893 1901 1894 1902 1912
subst 1893 1894 1888 1900 1913
subst 1884 67 1161 1166 1886
subst 1890 1891 1888 1914 1915
subst 1889 1882 1888 1916 1886
* 776 1
* 1278 5
= 1919 1
* 17 1163
= 1383 1
* 1161 114
* 1282 1
* 5 377
= 1924 1925
spec 82 17 1297
spec 1926 114 1927
* 67 114
= 1391 1217
refl 1929
law 1931
subst 1930 67 1161 1166 1932
= 1 1391
all 1344
spec 83 17 1028
spec 1935 1 1936
spec 1313 114 1937
subst 1934 1929 1921 1938 1932
subst 1922 1929 1923 1933 1939
subst 1922 1923 1888 1928 1940
* 17 377
* 114 303
= 1943 377
refl 1942
law 1945
subst 1944 377 1163 1337 1946
* 1278 1
* 114 588
= 1948 1949
spec 1935 114 1936
spec 1950 1 1951
subst 1920 1942 1921 1947 1952
subst 1920 1921 1888 1941 1953
= 1880 61
refl 236
law 1956
subst 1955 235 776 1897 1957
subst 1881 1918 1888 1954 1958
subst 1881 1888 1882 1917 1959
subst 1881 1882 150 1887 1960
mp 237 1879 1961
intro 1962
mp 1878 1028 1963
intro 1964
gen 1965
mp 243 1028 1966
intro 1967
dne 1968
intro 1969
gen 1970
gen 1971
gen 1972
mp 743 1874 1973
intro 1974
= 588 17
imp 1976 86
all 1977
imp 1978 86
= 556 114
imp 1980 86
all 1981
imp 1982 86
= 1343 17
spec 1981 56 1028
* 266 66
= 1986 1
* 906 5
= 1988 1
= 1988 61
refl 1342
law 1991
subst 1990 303 114 1028 1992
subst 1989 377 17 1028 1993
= 1 1988
* 266 67
= 1091 1996
spec 1453 5 1454
spec 1997 1 1998
subst 1995 1342 1343 1999 1992
subst 1987 1342 17 1994 2000
mp 1984 1985 2001
intro 2002
mp 1983 1028 2003
intro 2004
gen 2005
mp 380 1028 2006
intro 2007
dne 2008
mp 1979 1028 2009
intro 2010
gen 2011
mp 380 1028 2012
intro 2013
dne 2014
intro 2015
intro 2016
gen 2017
gen 2018
gen 2019
mp 739 1975 2020
intro 2021
= 25 17
imp 2023 86
all 2024
imp 2025 86
= 115 114
imp 2027 86
all 2028
imp 2029 86
imp 626 502
all 2031
imp 2032 86
imp 406 2033
imp 2034 86
imp 2035 86
imp 501 2036
imp 2037 86
imp 2038 86
all 2039
imp 2040 86
imp 2030 2041
= 25 129
imp 2043 86
all 2044
imp 2045 86
imp 2046 728
all 2047
spec 731 5 1028
spec 2048 5 2049
spec 2042 1 2050
spec 99 5 1028
mp 2026 2051 2052
gen 2053
gen 2054
mp 734 2022 2055
intro 2056
= 25 287
imp 2058 86
all 2059
imp 2060 86
imp 2061 728
all 2062
all 2063
imp 731 2064
all 2065
= 25 0
imp 2067 86
all 2068
imp 2069 86
imp 2070 728
all 2071
all 2072
ind 731
imp 497 407
all 2075
imp 2076 86
imp 89 2077
imp 2078 86
imp 2079 86
imp 406 2080
imp 2081 86
spec 726 1 1028
= 67 17
imp 2084 86
all 2085
imp 2086 86
imp 497 497
imp 406 2088
all 2089
imp 2090 86
imp 2087 2091
imp 2092 86
imp 2093 86
imp 244 2094
imp 2095 86
spec 401 5 1028
mp 2070 2097 1028
subst 468 5 0 2098 1851
spec 415 1 1028
subst 2096 0 5 2099 2100
mp 2082 2083 2101
intro 2102
intro 2103
gen 2104
gen 2105
mp 2073 2074 2106
= 1 5
imp 233 2108
= 451 17
imp 2110 86
all 2111
imp 2112 86
imp 2113 86
imp 366 2114
imp 2115 86
imp 327 2116
imp 2117 86
imp 2109 2118
imp 2119 86
imp 2120 86
all 2121
spec 489 1 1028
spec 488 5 2123
imp 715 86
all 2125
imp 2126 86
imp 643 86
all 2128
= 8 129
imp 2130 86
all 2131
imp 2132 86
= 25 266
imp 2134 86
all 2135
imp 2136 86
imp 2137 728
= 25 752
imp 2139 86
all 2140
imp 2141 86
imp 2142 728
all 2143
spec 2144 1 1028
spec 2138 17 2145
= 7 264
imp 2147 86
all 2148
imp 2149 86
spec 492 1 1028
spec 491 114 2151
= 115 264
imp 2153 86
all 2154
imp 2155 86
= 130 5
imp 2157 86
all 2158
imp 2159 86
imp 2160 188
imp 695 2161
= 288 17
imp 2163 86
all 2164
imp 2165 86
= 288 5
imp 2167 86
all 2168
imp 2169 86
imp 110 2170
imp 2166 2171
all 2172
spec 127 195 1028
spec 2173 17 2174
spec 2162 287 2175
mp 2117 1028 1028
intro 2177
intro 2178
mp 2119 1028 2179
intro 2180
dne 2181
= 0 17
imp 2183 86
= 2 114
imp 2185 86
all 2186
imp 2187 86
= 0 1
imp 2189 86
imp 2190 254
imp 104 2191
spec 212 0 1028
spec 2192 17 2193
spec 104 17 1028
mp 2188 2194 2195
refl 0
law 2197
subst 193 0 17 1028 2198
mp 233 1028 2199
intro 2200
mp 2184 2196 2201
mp 327 2182 2202
mp 366 1028 1028
intro 2204
intro 2205
mp 2115 2203 2206
intro 2207
dne 2208
mp 366 2176 2209
mp 2156 2210 1028
mp 2150 2152 2211
mp 2133 2146 2212
imp 756 627
all 2214
imp 2215 86
imp 501 2216
imp 2217 86
imp 2218 86
imp 626 2219
imp 2220 86
imp 2221 86
all 2222
imp 2223 86
spec 2222 1 1028
= 17 114
imp 896 2226
+ 556 114
= 2228 129
imp 2229 86
all 2230
imp 2231 86
imp 2232 86
imp 292 2233
imp 2234 86
imp 901 2235
imp 2236 86
imp 2227 2237
imp 2238 86
imp 756 406
imp 501 2240
all 2241
imp 2242 86
imp 626 2243
imp 2244 86
imp 2245 86
imp 497 2246
imp 2247 86
imp 2248 2221
imp 2239 2249
= 5 129
imp 1506 2251
= 171 752
imp 2253 86
all 2254
imp 2255 86
+ 860 17
= 2257 266
imp 2258 86
all 2259
imp 2260 86
imp 2261 86
imp 2256 2262
imp 2263 86
imp 1511 2264
imp 2265 86
imp 2252 2266
imp 2267 86
imp 836 406
imp 497 2269
all 2270
imp 2271 86
imp 756 2272
imp 2273 86
imp 2274 86
imp 406 2275
imp 2276 86
imp 836 2240
all 2278
imp 2279 86
imp 626 2280
imp 2281 86
imp 2282 86
imp 756 2283
imp 2284 86
imp 2277 2285
imp 2268 2286
all 2287
imp 1534 686
= 171 832
imp 2290 86
all 2291
imp 2292 86
+ 920 17
= 2294 114
imp 2295 86
all 2296
imp 2297 86
imp 2298 86
imp 2293 2299
imp 2300 86
imp 1539 2301
imp 2302 86
imp 2289 2303
imp 2304 86
imp 886 406
imp 497 2306
all 2307
imp 2308 86
imp 836 2309
imp 2310 86
imp 2311 86
imp 406 2312
imp 2313 86
imp 886 511
all 2315
imp 2316 86
imp 497 2317
imp 2318 86
imp 2319 86
imp 836 2320
imp 2321 86
imp 2314 2322
imp 2305 2323
all 2324
all 2325
spec 720 114 1028
spec 2326 17 2327
spec 2288 5 2328
spec 2250 1 2329
mp 707 2330 1028
mp 643 2331 1028
mp 715 2225 2332
intro 2333
mp 2224 1028 2334
intro 2335
gen 2336
mp 2129 2213 2337
intro 2338
dne 2339
mp 2127 1028 2340
intro 2341
gen 2342
mp 2122 2124 2343
intro 2344
dne 2345
mp 728 1028 2346
intro 2347
subst 2096 0 5 1852 2100
mp 2082 2083 2349
intro 2350
mp 728 1028 2351
intro 2352
mp 1605 2348 2353
intro 2354
dne 2355
intro 2356
gen 2357
gen 2358
intro 2359
gen 2360
mp 2066 2107 2361
mp 732 2057 2362
intro 2363
imp 626 2240
all 2365
imp 2366 86
imp 626 2367
imp 2368 86
imp 2369 86
imp 501 2370
imp 2371 86
imp 2372 2221
imp 756 502
all 2374
imp 2375 86
imp 406 2376
imp 2377 86
imp 2378 86
imp 626 2379
imp 2380 86
imp 497 2240
all 2382
imp 2383 86
imp 626 2384
imp 2385 86
imp 2386 86
imp 406 2387
imp 2388 86
imp 2381 2389
all 2390
spec 522 17 1028
spec 2391 114 2392
spec 2373 1 2393
+ 129 556
= 565 2395
imp 2396 86
all 2397
imp 2398 86
imp 2399 86
all 2400
imp 2401 86
+ 129 1450
+ 266 860
= 2403 2404
imp 2405 86
all 2406
imp 2407 86
imp 2408 86
all 2409
imp 2410 86
imp 2248 2372
imp 2411 2412
+ 266 1544
+ 114 920
= 2414 2415
imp 2416 86
all 2417
imp 2418 86
imp 2419 86
all 2420
imp 2421 86
imp 626 2269
all 2423
imp 2424 86
imp 756 2425
imp 2426 86
imp 2427 86
imp 501 2428
imp 2429 86
imp 2430 2277
imp 2422 2431
all 2432
* 882 5
+ 129 2434
+ 114 968
= 2435 2436
imp 2437 86
all 2438
imp 2439 86
imp 2440 86
all 2441
imp 2442 86
imp 501 2306
all 2444
imp 2445 86
imp 836 2446
imp 2447 86
imp 2448 86
imp 497 2449
imp 2450 86
imp 2451 2314
imp 2443 2452
all 2453
all 2454
spec 648 114 1028
spec 2455 5 2456
spec 2433 17 2457
spec 2413 1 2458
imp 896 449
+ 556 5
= 2461 129
imp 2462 86
all 2463
imp 2464 86
imp 2465 86
imp 302 2466
imp 2467 86
imp 901 2468
imp 2469 86
imp 2460 2470
imp 2471 86
+ 17 1450
= 2473 2404
imp 2474 86
all 2475
imp 2476 86
imp 2477 86
all 2478
imp 2479 86
imp 2472 2480
= 1 129
imp 322 2482
= 474 266
imp 2484 86
all 2485
imp 2486 86
imp 2487 86
imp 260 2488
imp 2489 86
imp 473 2490
imp 2491 86
imp 2483 2492
imp 2493 86
+ 752 377
= 542 2495
imp 2496 86
all 2497
imp 2498 86
imp 2499 86
all 2500
imp 2501 86
imp 2494 2502
all 2503
spec 683 17 1028
spec 2504 114 2505
spec 2481 5 2506
mp 707 2507 1028
mp 2402 2459 2508
mp 643 2509 1028
mp 635 2394 2510
intro 2511
intro 2512
gen 2513
gen 2514
gen 2515
gen 2516
mp 721 2364 2517
intro 2518
imp 356 86
all 2520
= 367 266
imp 2522 86
imp 366 2523
imp 2524 86
imp 2525 86
all 2526
imp 2527 86
imp 473 2528
imp 2529 86
imp 650 2530
imp 2531 86
imp 2532 86
all 2533
imp 2534 86
spec 658 17 1028
spec 2535 5 2536
+ 266 588
= 587 2538
imp 2539 86
all 2540
imp 2541 86
imp 2542 86
all 2543
imp 2544 86
spec 2543 1 1028
+ 5 67
* 17 0
+ 114 2548
= 2547 2549
spec 675 0 1028
= 542 1
+ 150 17
= 2553 1
* 114 0
+ 129 2555
= 1 2556
= 2556 1
+ 114 0
add0 114
law 2560
= 2556 130
mul0 17
law 2563
refl 2549
law 2565
subst 2562 2548 0 2564 2566
subst 2558 2559 114 2561 2567
subst 2557 2549 114 2568 2566
= 5 114
imp 233 2570
= 171 114
imp 2572 86
all 2573
imp 2574 86
+ 377 17
= 2576 129
imp 2577 86
all 2578
imp 2579 86
imp 2580 86
imp 2575 2581
imp 2582 86
imp 327 2583
imp 2584 86
imp 2571 2585
imp 2586 86
imp 685 322
= 149 266
imp 2589 86
imp 302 2590
imp 2591 86
imp 2592 86
all 2593
imp 2594 86
imp 691 2595
imp 2596 86
imp 2588 2597
imp 2598 86
imp 685 2482
+ 588 5
= 2601 266
imp 2602 86
all 2603
imp 2604 86
imp 2605 86
imp 331 2606
imp 2607 86
imp 691 2608
imp 2609 86
imp 2600 2610
imp 2611 86
imp 2612 346
imp 2599 2613
= 907 752
imp 2615 86
imp 905 2616
imp 2617 86
imp 2618 86
all 2619
imp 2620 86
imp 901 2621
imp 2622 86
imp 897 2623
imp 2624 86
= 1 266
imp 896 2626
= 2461 752
imp 2628 86
all 2629
imp 2630 86
imp 2631 86
imp 302 2632
imp 2633 86
imp 901 2634
imp 2635 86
imp 2627 2636
imp 2637 86
imp 2638 305
imp 2625 2639
all 2640
= 332 832
imp 2642 86
imp 331 2643
imp 2644 86
imp 2645 86
all 2646
imp 2647 86
imp 327 2648
imp 2649 86
imp 323 2650
imp 2651 86
= 1 752
imp 233 2653
= 451 832
imp 2655 86
all 2656
imp 2657 86
imp 2658 86
imp 366 2659
imp 2660 86
imp 327 2661
imp 2662 86
imp 2654 2663
imp 2664 86
= 367 752
imp 2665 2666
imp 2652 2667
all 2668
all 2669
spec 671 114 1028
spec 2670 17 2671
spec 2641 1 2672
spec 2614 5 2673
mp 356 2674 1028
mp 2587 2675 1028
subst 2554 114 2549 2569 2676
+ 1161 5
= 1 2553
= 2553 42
refl 474
law 2681
subst 2680 67 1161 1166 2682
subst 2679 474 2678 2683 2682
+ 5 1161
= 25 42
spec 15 5 1028
spec 2686 1161 2687
= 542 25
refl 2547
law 2690
subst 2689 67 1161 1166 2691
subst 2552 2685 2678 2688 2692
subst 2552 2678 474 2684 2693
subst 2552 474 2549 2677 2694
mp 2550 2551 2695
intro 2696
mp 677 2546 2697
intro 2698
mp 2545 1028 2699
intro 2700
gen 2701
mp 2521 2537 2702
intro 2703
dne 2704
intro 2705
gen 2706
gen 2707
gen 2708
mp 684 2519 2709
intro 2710
= 847 266
imp 2712 86
imp 302 2713
imp 2714 86
imp 2715 86
all 2716
imp 2717 86
imp 691 2718
imp 2719 86
imp 846 2720
imp 2721 86
imp 2612 336
imp 2722 2723
imp 691 2724
imp 2638 308
imp 2625 2726
imp 901 2727
all 2728
imp 2666 86
imp 366 2730
imp 2731 86
imp 2665 2732
imp 2652 2733
imp 327 2734
all 2735
all 2736
spec 665 114 1028
spec 2737 17 2738
spec 2729 5 2739
spec 2725 1 2740
mp 327 2741 2202
mp 343 2742 1028
mp 462 2743 1028
mp 368 1028 1028
intro 2745
intro 2746
mp 370 2744 2747
intro 2748
dne 2749
mp 368 1028 2750
intro 2751
+ 235 5
= 2753 1
mp 450 1028 1028
intro 2755
intro 2756
mp 461 1028 2757
intro 2758
dne 2759
mp 233 2760 1028
spec 3 1 1028
= 2753 13
= 235 1
spec 49 5 1028
= 235 1161
subst 2766 17 0 1028 1155
subst 2764 1068 0 2765 2767
refl 367
law 2769
subst 2763 66 0 2768 2770
subst 2754 2 1 2762 2771
subst 2754 1 114 2761 2772
mp 368 1028 2773
intro 2774
mp 234 2752 2775
intro 2776
dne 2777
intro 2778
intro 2779
gen 2780
gen 2781
gen 2782
gen 2783
mp 672 2711 2784
intro 2785
mp 340 1028 1028
intro 2787
intro 2788
mp 342 1028 2789
intro 2790
dne 2791
mp 327 2792 1028
= 2753 129
imp 2794 86
imp 695 2795
imp 2796 86
= 696 266
imp 2798 86
all 2799
imp 2800 86
imp 2801 86
imp 695 2802
imp 2803 86
imp 292 2799
imp 2805 86
= 1490 752
imp 2807 86
imp 905 2808
imp 2809 86
= 114 1
imp 686 86
imp 2811 2812
= 171 266
imp 2814 86
all 2815
imp 2816 86
+ 293 5
= 2818 266
imp 2819 86
imp 2817 2820
imp 2821 86
= 288 752
imp 2823 86
all 2824
imp 2825 86
+ 1260 17
= 2827 752
imp 2828 86
imp 2826 2829
imp 2830 86
= 1127 752
imp 2832 86
imp 905 2833
imp 2834 86
= 129 5
imp 2836 311
imp 2837 86
imp 2835 2838
imp 2831 2839
= 265 832
imp 2841 86
all 2842
imp 2843 86
* 752 266
+ 2845 114
= 2846 832
imp 2847 86
imp 2844 2848
imp 2849 86
= 1516 832
imp 2851 86
imp 1515 2852
imp 2853 86
= 266 5
imp 2811 86
imp 2855 2856
imp 2857 86
imp 2854 2858
imp 2850 2859
all 2860
= 288 882
imp 2862 86
all 2863
imp 2864 86
* 832 752
+ 2866 17
= 2867 882
imp 2868 86
imp 2865 2869
imp 2870 86
= 1545 882
imp 2872 86
imp 1543 2873
imp 2874 86
= 752 5
imp 2876 311
imp 2877 86
imp 2875 2878
imp 2871 2879
all 2880
all 2881
= 288 943
imp 2883 86
all 2884
imp 2885 86
* 882 114
+ 2887 17
= 2888 943
imp 2889 86
imp 2886 2890
imp 2891 86
= 7 943
imp 2893 86
all 2894
imp 2895 86
+ 2434 1
= 2897 943
imp 2898 86
imp 2896 2899
imp 2900 86
imp 2901 313
imp 2892 2902
all 2903
all 2904
all 2905
= 294 988
imp 2907 86
imp 292 2908
imp 2909 86
= 304 988
imp 2911 86
imp 302 2912
imp 2913 86
imp 2914 313
imp 2910 2915
all 2916
all 2917
all 2918
all 2919
spec 320 266 1028
spec 2920 129 2921
spec 2906 114 2922
spec 2882 5 2923
spec 2861 1 2924
spec 2840 17 2925
mp 2822 2926 1028
mp 2806 2927 1028
mp 686 1028 1028
intro 2929
intro 2930
mp 2813 2928 2931
intro 2932
dne 2933
subst 2810 5 17 2934 1028
intro 2935
mp 292 1028 1028
mp 2798 2937 1028
intro 2938
mp 2806 2936 2939
mp 298 1028 2940
intro 2941
gen 2942
mp 2800 1028 2943
intro 2944
dne 2945
intro 2946
mp 2801 1028 1028
intro 2948
intro 2949
mp 2803 1028 2950
intro 2951
dne 2952
mp 2801 2947 2953
intro 2954
mp 695 1028 1028
intro 2956
intro 2957
mp 2803 1028 2958
intro 2959
dne 2960
mp 695 2955 2961
intro 2962
imp 685 2251
imp 691 2804
imp 2965 86
imp 2964 2966
mp 2965 1028 1028
intro 2968
intro 2969
mp 2967 1028 2970
intro 2971
dne 2972
mp 691 2973 1028
mp 2804 2963 2974
intro 2975
mp 333 1028 1028
intro 2977
intro 2978
mp 335 1028 2979
intro 2980
dne 2981
mp 333 2976 2982
intro 2983
mp 331 1028 1028
intro 2985
intro 2986
mp 335 1028 2987
intro 2988
dne 2989
mp 331 2984 2990
intro 2991
mp 336 2992 1028
mp 2797 1028 2993
intro 2994
gen 2995
mp 338 2793 2996
intro 2997
dne 2998
intro 2999
intro 3000
intro 3001
gen 3002
gen 3003
gen 3004
gen 3005
mp 666 2786 3006
intro 3007
= 367 129
imp 3009 86
imp 366 3010
imp 3011 86
imp 3012 86
all 3013
imp 3014 86
imp 3015 86
all 3016
imp 3017 86
imp 254 3018
spec 447 5 1028
spec 3019 1 3020
spec 2192 1 2193
spec 104 1 1028
mp 104 3022 3023
subst 193 0 1 1028 2198
mp 193 1028 3025
intro 3026
mp 2190 3024 3027
mp 254 3021 3028
imp 2521 86
imp 308 86
all 3031
imp 3032 86
imp 691 3033
imp 3034 86
imp 1108 3035
imp 3036 86
imp 3037 86
all 3038
imp 3039 86
spec 3038 5 1028
imp 336 2722
imp 308 2625
all 3043
imp 2732 2652
all 3045
all 3046
spec 375 114 1028
spec 3047 17 3048
spec 3044 5 3049
spec 3042 1 3050
mp 371 3051 1028
mp 343 3041 3052
intro 3053
mp 3040 1028 3054
intro 3055
gen 3056
mp 441 1028 3057
intro 3058
dne 3059
mp 3030 1028 3060
intro 3061
gen 3062
mp 444 3029 3063
intro 3064
dne 3065
mp 657 1028 3066
intro 3067
= 0 0
imp 193 3069
* 5 0
+ 3071 1
= 3072 17
imp 3073 86
imp 260 3074
imp 3075 86
imp 3076 86
all 3077
imp 3078 86
imp 254 3079
imp 3080 86
imp 3070 3081
imp 3082 86
spec 655 0 1028
intro 2198
mp 3070 1028 3085
imp 254 2190
spec 191 0 1028
spec 3087 1 3088
mp 254 3089 1028
refl 1
law 3091
subst 2108 1 0 1028 3092
mp 2189 3090 3093
intro 3094
dne 3095
intro 3096
mp 3080 3086 3097
intro 3098
mp 3083 3084 3099
intro 3100
mp 657 1028 3101
intro 3102
mp 194 3068 3103
intro 3104
dne 3105
gen 3106
gen 3107
mp 659 3008 3108
intro 3109
+ 114 66
+ 0 67
= 3111 3112
imp 3113 86
all 3114
imp 3115 86
imp 3116 86
all 3117
imp 3118 86
spec 552 1 1028
spec 551 5 3120
+ 129 66
= 3122 3112
imp 3123 86
all 3124
imp 3125 86
imp 3126 86
all 3127
imp 3128 86
+ 129 67
= 3111 3130
imp 3131 86
all 3132
imp 3133 86
imp 3134 86
all 3135
imp 3136 86
+ 129 150
+ 266 377
= 3138 3139
imp 3140 86
all 3141
imp 3142 86
imp 3143 86
all 3144
imp 3145 86
+ 266 150
+ 17 377
= 3147 3148
imp 3149 86
all 3150
imp 3151 86
imp 3152 86
all 3153
imp 3154 86
= 3138 3148
imp 3156 86
all 3157
imp 3158 86
imp 3159 86
all 3160
imp 3161 86
imp 3155 3162
imp 3146 3163
+ 266 303
= 3165 598
imp 3166 86
all 3167
imp 3168 86
imp 3169 86
all 3170
imp 3171 86
= 3165 589
imp 3173 86
all 3174
imp 3175 86
imp 3176 86
all 3177
imp 3178 86
imp 596 3179
imp 3172 3180
all 3181
spec 585 1 1028
spec 584 5 3183
spec 3182 17 3184
spec 3164 0 3185
+ 114 67
= 3122 3187
imp 3188 86
all 3189
imp 3190 86
imp 3191 86
all 3192
imp 3193 86
= 542 3139
imp 3195 86
all 3196
imp 3197 86
imp 3198 86
all 3199
imp 3200 86
imp 3155 3201
spec 608 1 1028
spec 607 17 3203
spec 3202 5 3204
= 67 266
imp 3206 86
all 3207
imp 3208 86
+ 266 1450
+ 17 860
= 3210 3211
imp 3212 86
all 3213
imp 3214 86
imp 3215 86
all 3216
imp 3217 86
imp 3218 3155
imp 3209 3219
= 377 752
imp 3221 86
all 3222
imp 3223 86
+ 114 1544
+ 17 920
= 3225 3226
imp 3227 86
all 3228
imp 3229 86
imp 3230 86
all 3231
imp 3232 86
imp 3233 596
imp 3224 3234
all 3235
spec 618 1 1028
spec 617 114 3237
spec 3236 17 3238
spec 3220 5 3239
mp 632 1028 1028
intro 3241
intro 3242
mp 634 1028 3243
intro 3244
dne 3245
mp 501 1028 1028
intro 3247
intro 3248
mp 631 3246 3249
intro 3250
dne 3251
mp 501 3240 3252
mp 564 3253 1028
mp 3194 3205 3254
mp 3137 3186 3255
spec 621 1 1028
spec 620 17 3257
mp 497 1028 1028
intro 3259
intro 3260
mp 634 1028 3261
intro 3262
dne 3263
mp 497 3258 3264
mp 3129 3256 3265
mp 3119 3121 3266
mp 406 1028 3267
mp 501 1028 3252
imp 756 497
imp 626 3270
all 3271
imp 3272 86
imp 3209 3273
= 67 129
imp 3275 86
all 3276
imp 3277 86
imp 3274 86
imp 3279 86
imp 3278 3280
mp 3279 1028 1028
intro 3282
intro 3283
mp 3281 1028 3284
intro 3285
dne 3286
mp 3272 1028 1028
intro 3288
intro 3289
mp 3274 3287 3290
intro 3291
dne 3292
spec 3271 1 3293
+ 266 66
= 3295 3112
imp 3296 86
all 3297
imp 3298 86
imp 3299 86
all 3300
imp 3301 86
spec 551 114 3120
= 3295 3130
imp 3304 86
all 3305
imp 3306 86
imp 3307 86
all 3308
imp 3309 86
+ 752 150
= 3311 3139
imp 3312 86
all 3313
imp 3314 86
imp 3315 86
all 3316
imp 3317 86
= 3311 3148
imp 3319 86
all 3320
imp 3321 86
imp 3322 86
all 3323
imp 3324 86
imp 3155 3325
imp 3318 3326
+ 832 303
= 3328 598
imp 3329 86
all 3330
imp 3331 86
imp 3332 86
all 3333
imp 3334 86
= 3328 589
imp 3336 86
all 3337
imp 3338 86
imp 3339 86
all 3340
imp 3341 86
imp 596 3342
imp 3335 3343
all 3344
spec 584 114 3183
spec 3345 17 3346
spec 3327 0 3347
+ 266 67
= 3122 3349
imp 3350 86
all 3351
imp 3352 86
imp 3353 86
all 3354
imp 3355 86
spec 3202 114 3204
= 67 752
imp 3358 86
all 3359
imp 3360 86
= 2414 3226
imp 3362 86
all 3363
imp 3364 86
imp 3365 86
all 3366
imp 3367 86
imp 3368 3155
imp 3361 3369
+ 114 2434
+ 17 968
= 3371 3372
imp 3373 86
all 3374
imp 3375 86
imp 3376 86
all 3377
imp 3378 86
imp 3379 596
imp 942 3380
all 3381
spec 617 129 3237
spec 3382 17 3383
spec 3370 114 3384
mp 626 3385 1028
+ 129 860
= 3210 3387
imp 3388 86
all 3389
imp 3390 86
imp 3391 86
all 3392
imp 3393 86
+ 752 1544
= 3395 3226
imp 3396 86
all 3397
imp 3398 86
imp 3399 86
all 3400
imp 3401 86
+ 17 1544
+ 752 920
= 3403 3404
imp 3405 86
all 3406
imp 3407 86
imp 3408 86
all 3409
imp 3410 86
imp 3402 3411
+ 17 2434
= 3413 2436
imp 3414 86
all 3415
imp 3416 86
imp 3417 86
all 3418
imp 3419 86
imp 3379 3420
all 3421
spec 608 129 1028
spec 3422 114 3423
spec 3412 17 3424
mp 3394 3425 1028
mp 2411 3386 3426
mp 3356 3357 3427
mp 3310 3348 3428
mp 497 3258 1028
mp 3129 3429 3430
mp 3302 3303 3431
mp 501 3294 3432
mp 626 3433 1028
intro 3434
intro 3435
gen 3436
mp 637 3269 3437
intro 3438
mp 640 3268 3439
intro 3440
intro 3441
intro 3442
gen 3443
gen 3444
gen 3445
gen 3446
mp 649 3110 3447
intro 3448
+ 0 588
= 587 3450
imp 3451 86
all 3452
imp 3453 86
imp 3454 86
all 3455
imp 3456 86
+ 17 2555
= 3458 543
imp 3459 86
all 3460
imp 3461 86
spec 3455 0 1028
+ 5 2548
= 3464 3112
spec 3460 1 1028
= 3458 1
= 150 1
+ 0 150
= 1 3469
= 3469 1
+ 0 1161
spec 3 1161 1028
= 3469 2
refl 3112
law 3475
subst 3474 67 1161 1166 3476
subst 3471 3472 1161 3473 3477
subst 3470 3112 1161 3478 3476
subst 3468 1161 3112 3479 1166
subst 1162 67 5 1028 1168
subst 310 67 3112 3480 3481
+ 5 0
add0 5
law 3484
= 3458 25
refl 3464
law 3487
subst 3486 2548 0 2564 3488
subst 3467 3483 5 3485 3489
subst 3467 5 3112 3482 3490
mp 3465 3466 3491
intro 3492
mp 3462 3463 3493
intro 3494
mp 3457 1028 3495
intro 3496
gen 3497
mp 243 1028 3498
intro 3499
dne 3500
intro 3501
gen 3502
gen 3503
mp 622 3449 3504
intro 3505
+ 114 860
= 2403 3507
imp 3508 86
all 3509
imp 3510 86
imp 3511 86
all 3512
imp 3513 86
+ 129 920
= 2414 3515
imp 3516 86
all 3517
imp 3518 86
imp 3519 86
all 3520
imp 3521 86
+ 752 2434
+ 266 968
= 3523 3524
imp 3525 86
all 3526
imp 3527 86
imp 3528 86
all 3529
imp 3530 86
* 832 235
+ 266 3532
= 3533 3515
imp 3534 86
all 3535
imp 3536 86
spec 3529 66 1028
* 752 66
+ 129 3539
* 752 67
+ 114 3541
= 3540 3542
spec 3535 67 1028
= 3533 1
* 1767 5
+ 129 3546
* 832 114
* 3548 17
+ 266 3549
= 3550 1
+ 266 1767
= 3552 1
= 2403 1
+ 114 1768
* 3548 5
+ 129 3556
= 3557 1
* 1 1174
+ 3559 114
* 832 150
+ 129 3561
= 1 3562
= 3562 1
+ 114 3559
+ 1 129
= 130 3566
spec 15 114 1028
spec 3567 3559 3568
= 3562 130
= 3561 1
* 752 1161
* 832 1282
= 3573 1
* 1 1767
* 5 3548
= 3576 56
* 1 832
= 920 3578
spec 63 752 1028
spec 3579 17 3580
refl 3575
law 3582
subst 3577 1767 1174 3581 3583
* 1 752
* 3585 17
* 969 1
* 5 920
= 3587 3588
spec 82 752 1297
spec 3589 17 3590
* 860 17
* 1544 114
= 3593 1163
spec 3579 1 3580
refl 3592
law 3596
subst 3594 860 3585 3595 3597
= 1 3593
* 1544 1
* 832 56
= 3600 3601
* 2434 1
* 882 56
= 3603 3604
all 3605
spec 83 752 1028
spec 3606 1 3607
spec 3602 17 3608
subst 3599 3592 3572 3609 3597
subst 3574 3592 3586 3598 3610
subst 3574 3586 3575 3591 3611
subst 3574 3575 3559 3584 3612
= 3561 920
refl 3541
law 3615
subst 3614 67 1161 1166 3616
subst 3571 3572 3559 3613 3617
refl 3542
law 3619
subst 3570 3541 3559 3618 3620
subst 3564 3565 3560 3569 3621
subst 3563 3542 3560 3622 3620
= 3557 130
= 3556 1
* 1174 1
* 114 832
* 3627 5
= 3628 1
* 17 3585
* 114 969
= 3631 1
* 1161 752
spec 1926 752 1927
* 67 752
* 150 832
= 3636 3578
refl 3635
law 3638
subst 3637 67 1161 1166 3639
= 1 3636
spec 1313 752 1937
subst 3641 3635 3630 3642 3639
subst 3632 3635 3633 3640 3643
subst 3632 3633 3559 3634 3644
* 17 860
* 114 1544
= 3647 377
refl 3646
law 3649
subst 3648 860 3585 3595 3650
* 3627 1
* 114 920
= 3652 3653
spec 1935 752 1936
spec 3654 1 3655
subst 3629 3646 3630 3651 3656
subst 3629 3630 3559 3645 3657
= 3556 61
refl 1768
law 3660
subst 3659 1767 1174 3581 3661
subst 3625 3626 3559 3658 3662
refl 3555
law 3664
subst 3624 1768 3559 3663 3665
subst 3558 3565 3560 3569 3666
subst 3558 3560 3542 3623 3667
+ 129 61
= 2403 3669
= 1 3548
refl 1767
law 3672
subst 3671 1767 266 1028 3673
refl 557
law 3675
subst 3670 266 1767 3674 3676
subst 3554 3555 3542 3668 3677
subst 3553 557 3542 3678 1028
+ 266 1161
= 3550 3680
refl 3547
law 3682
subst 3681 1767 266 1028 3683
subst 3551 555 3542 3679 3684
* 5 1174
+ 3686 129
= 1 3550
+ 129 3686
+ 266 1
+ 1 266
= 3690 3691
spec 15 129 1028
spec 3692 3686 3693
= 3550 3690
= 3549 1
* 1174 5
* 3627 17
= 3698 1
* 17 921
* 114 1182
= 3701 1
* 1293 752
= 1918 1942
spec 1314 17 1315
spec 3704 752 3705
* 66 752
* 235 832
= 3708 3578
spec 1164 5 1165
refl 3707
law 3711
subst 3709 66 1293 3710 3712
= 1 3708
= 236 1882
spec 1935 5 1936
spec 3715 752 3716
subst 3714 3707 3700 3717 3712
subst 3702 3707 3703 3713 3718
subst 3702 3703 3686 3706 3719
* 17 1450
* 832 17
* 114 3722
= 3723 377
spec 3579 5 3580
refl 3721
law 3726
subst 3724 1450 921 3725 3727
spec 3654 5 3655
subst 3699 3721 3700 3728 3729
subst 3699 3700 3686 3720 3730
= 3549 1161
refl 3546
law 3733
subst 3732 1767 1174 3581 3734
subst 3696 3697 3686 3731 3735
subst 3695 3546 3686 3736 3683
subst 3551 3689 3687 3694 3737
subst 3688 3547 3687 3738 3683
= 3533 3690
= 3532 1
* 752 1293
* 832 776
= 3743 1
* 5 1767
* 17 3548
= 3746 67
refl 3745
law 3748
subst 3747 1767 1174 3581 3749
* 921 17
* 1182 1
* 17 920
= 3752 3753
spec 1314 752 1315
spec 3754 17 3755
* 1450 17
* 3722 114
= 3758 1163
refl 3757
law 3760
subst 3759 1450 921 3725 3761
= 1 3758
* 3722 1
* 832 67
= 3764 3765
spec 3606 5 3607
spec 3766 17 3767
subst 3763 3757 3742 3768 3761
subst 3744 3757 3751 3762 3769
subst 3744 3751 3745 3756 3770
subst 3744 3745 3686 3750 3771
= 3532 920
refl 3539
law 3774
subst 3773 66 1293 3710 3775
subst 3741 3742 3686 3772 3776
refl 3540
law 3778
subst 3740 3539 3686 3777 3779
subst 3545 3689 3687 3694 3780
subst 3545 3687 3547 3739 3781
subst 3545 3547 3542 3685 3782
mp 3543 3544 3783
intro 3784
mp 3537 3538 3785
intro 3786
mp 3531 1028 3787
intro 3788
gen 3789
mp 560 1028 3790
intro 3791
dne 3792
mp 3522 1028 3793
intro 3794
gen 3795
mp 563 1028 3796
intro 3797
dne 3798
mp 3514 1028 3799
intro 3800
gen 3801
mp 612 1028 3802
intro 3803
dne 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
gen 3810
mp 619 3506 3811
intro 3812
spec 2409 1 1028
= 589 587
spec 2397 5 1028
+ 129 906
= 1 3817
refl 587
law 3819
subst 3818 587 589 1028 3820
mp 3815 3816 3821
intro 3822
mp 2399 3814 3823
intro 3824
mp 2411 1028 3825
intro 3826
gen 3827
mp 592 1028 3828
intro 3829
dne 3830
mp 2402 1028 3831
intro 3832
gen 3833
mp 595 1028 3834
intro 3835
dne 3836
intro 3837
gen 3838
gen 3839
gen 3840
mp 609 3813 3841
intro 3842
= 3210 3507
imp 3844 86
all 3845
imp 3846 86
imp 3847 86
all 3848
imp 3849 86
= 3395 3515
imp 3851 86
all 3852
imp 3853 86
imp 3854 86
all 3855
imp 3856 86
+ 832 2434
= 3858 3524
imp 3859 86
all 3860
imp 3861 86
imp 3862 86
all 3863
imp 3864 86
* 943 5
+ 882 3866
+ 752 1012
= 3867 3868
imp 3869 86
all 3870
imp 3871 86
imp 3872 86
all 3873
imp 3874 86
* 882 135
+ 832 3876
= 3877 3524
imp 3878 86
all 3879
imp 3880 86
spec 3873 137 1028
* 832 137
+ 752 3883
* 832 25
+ 129 3885
= 3884 3886
spec 3879 25 1028
= 3877 1
+ 752 3548
+ 3890 1544
* 882 129
+ 832 3892
* 882 17
+ 3893 3894
= 3895 1
+ 266 3722
+ 3897 1544
+ 752 2887
+ 3899 3894
= 3900 1
+ 2414 3722
+ 752 3894
+ 3903 2887
= 3904 1
+ 3515 3722
+ 266 2434
+ 3907 2887
= 3908 1
+ 1182 129
+ 3578 3910
* 882 137
+ 266 3912
= 1 3913
= 3913 1
+ 3578 1182
+ 129 3916
* 5 882
* 114 882
+ 3918 3919
+ 266 3920
= 3921 1
+ 129 1182
+ 3578 3923
+ 266 3919
+ 3918 3925
+ 3918 1
= 3926 3927
spec 3692 1182 3693
refl 3924
law 3930
subst 3928 3923 3910 3929 3931
+ 266 3927
+ 3918 3690
= 3933 3934
+ 752 8
+ 752 1
+ 5 3937
= 3936 3938
all 3939
spec 34 129 1028
spec 3940 3578 3941
spec 3935 1182 3942
subst 3922 3924 3911 3932 3943
= 3913 3690
= 3912 1
* 832 42
+ 5 114
* 882 3948
= 3949 1
+ 920 3722
+ 2434 2887
= 3952 1
+ 3578 3722
+ 3918 2887
= 3955 3927
* 1 882
= 968 3957
spec 63 832 1028
spec 3958 17 3959
refl 3954
law 3961
subst 3956 3722 1182 3960 3962
+ 1 2887
= 3952 3964
spec 3958 1 3959
refl 3951
law 3967
subst 3965 920 3578 3966 3968
subst 3953 3954 3916 3963 3969
* 882 8
+ 2434 968
= 3971 3972
* 943 8
+ 3866 1012
= 3974 3975
all 3976
spec 71 832 1028
spec 3977 1 3978
spec 3973 17 3979
subst 3950 3951 3916 3970 3980
= 3912 968
+ 1 114
= 115 3983
spec 15 17 1028
spec 3984 1 3985
refl 3885
law 3987
subst 3982 25 42 3986 3988
subst 3946 3947 3916 3981 3989
refl 3886
law 3991
subst 3945 3885 3916 3990 3992
subst 3915 3917 3911 3944 3993
subst 3914 3886 3911 3994 3992
+ 3578 129
+ 3996 1182
+ 3918 266
+ 3998 3919
= 3999 1
+ 3998 1
= 4001 3934
+ 1201 5
+ 4003 1
+ 1201 8
= 4004 4005
all 4006
spec 23 3578 1028
spec 4007 129 4008
spec 4002 1182 4009
subst 4000 3924 3911 3932 4010
+ 3996 3722
+ 3998 2887
= 4013 4001
refl 4012
law 4015
subst 4014 3722 1182 3960 4016
= 3908 3964
= 3907 1
+ 129 3578
spec 3692 3578 3693
= 3907 3690
refl 3515
law 4023
subst 4022 920 3578 3966 4024
subst 4019 4020 3996 4021 4025
refl 3906
law 4027
subst 4018 3515 3996 4026 4028
subst 3909 4012 3997 4017 4029
subst 3909 3997 3911 4011 4030
subst 3909 3911 3886 3995 4031
= 3904 3964
refl 3902
law 4034
subst 4033 2414 3515 1028 4035
subst 3905 3906 3886 4032 4036
+ 1182 266
+ 969 4038
= 1 3904
+ 969 266
+ 4041 1182
+ 1191 752
+ 4043 3919
= 4044 1
+ 266 1182
+ 969 4046
+ 752 3919
+ 1191 4048
+ 1191 1
= 4049 4050
+ 1 752
= 3937 4052
spec 15 266 1028
spec 4053 1182 4054
refl 4047
law 4056
subst 4051 4046 4038 4055 4057
+ 4043 1
+ 1191 3937
= 4059 4060
* 114 943
+ 4062 5
+ 4063 1
+ 4062 8
= 4064 4065
all 4066
spec 23 969 1028
spec 4067 266 4068
spec 4061 1182 4069
subst 4045 4047 4039 4058 4070
+ 4041 3722
+ 4043 2887
= 4073 4059
refl 4072
law 4075
subst 4074 3722 1182 3960 4076
= 3903 1
+ 266 969
spec 4053 969 4054
= 3903 3937
spec 3958 5 3959
refl 2414
law 4083
subst 4081 1544 969 4082 4084
subst 4078 4079 4041 4080 4085
subst 4033 2414 4041 4086 4035
subst 3905 4072 4042 4077 4087
subst 3905 4042 4039 4071 4088
subst 4040 3902 4039 4089 4035
+ 4038 969
+ 3919 752
+ 4092 1191
= 4093 1
+ 1182 4041
+ 3919 4050
+ 3919 1
+ 1191 4097
= 4096 4098
* 129 943
+ 4100 8
+ 4100 1
+ 5 4102
= 4101 4103
all 4104
spec 34 1182 1028
spec 4105 969 4106
spec 4099 266 4107
+ 1182 4079
+ 752 1191
+ 3919 4110
= 4111 4097
refl 4109
law 4113
subst 4112 4079 4041 4080 4114
+ 4092 1
+ 3919 3937
= 4116 4117
+ 4100 5
+ 4119 1
= 4120 4101
all 4121
spec 23 1182 1028
spec 4122 266 4123
spec 4118 969 4124
subst 4094 4109 4095 4115 4125
subst 4094 4095 4039 4108 4126
+ 4038 1544
+ 4092 3894
= 4129 4116
refl 4128
law 4131
subst 4130 1544 969 4082 4132
+ 1 3894
= 3900 4134
= 3899 1
= 3899 3937
refl 3897
law 4138
subst 4137 3722 1182 3960 4139
subst 4136 4046 4038 4055 4140
refl 3898
law 4142
subst 4135 3897 4038 4141 4143
subst 3901 4128 4091 4133 4144
subst 3901 4091 4039 4127 4145
subst 3901 4039 3902 4090 4146
subst 3901 3902 3886 4037 4147
= 3895 4134
refl 3891
law 4150
subst 4149 3890 3897 1028 4151
subst 3896 3898 3886 4148 4152
+ 3627 752
+ 969 4154
= 1 3895
+ 4154 969
* 129 882
+ 4158 832
+ 4159 1191
= 4160 1
+ 969 752
+ 3627 4162
+ 4158 4050
+ 4158 1
+ 1191 4165
= 4164 4166
* 266 943
+ 4168 8
+ 4168 1
+ 5 4170
= 4169 4171
all 4172
spec 34 3627 1028
spec 4173 969 4174
spec 4167 752 4175
+ 752 969
+ 3627 4177
+ 832 1191
+ 4158 4179
= 4180 4165
+ 832 1
+ 1 832
= 4182 4183
spec 15 752 1028
spec 4184 969 4185
refl 4178
law 4187
subst 4181 4177 4162 4186 4188
+ 4159 1
+ 4158 4182
= 4190 4191
+ 4168 5
+ 4193 1
= 4194 4169
all 4195
spec 23 3627 1028
spec 4196 752 4197
spec 4192 969 4198
subst 4161 4178 4163 4189 4199
subst 4161 4163 4155 4176 4200
+ 4154 1544
+ 4159 3894
= 4203 4190
refl 4202
law 4205
subst 4204 1544 969 4082 4206
= 3893 1
+ 752 3627
spec 4184 3627 4185
= 3893 4182
spec 3958 114 3959
refl 3890
law 4213
subst 4211 3548 3627 4212 4214
subst 4208 4209 4154 4210 4215
subst 4149 3890 4154 4216 4151
subst 3896 4202 4157 4207 4217
subst 3896 4157 4155 4201 4218
subst 4156 3891 4155 4219 4151
+ 969 3627
+ 752 4221
+ 1191 4158
+ 832 4223
= 4224 1
+ 969 4209
+ 832 4158
+ 1191 4227
= 4228 4050
refl 4226
law 4230
subst 4229 4209 4154 4210 4231
+ 832 4050
+ 1191 4182
= 4233 4234
+ 882 8
+ 882 1
+ 5 4237
= 4236 4238
all 4239
spec 34 752 1028
spec 4240 969 4241
spec 4235 3627 4242
subst 4225 4226 4155 4232 4243
= 3877 4182
= 3876 1
* 832 3948
+ 17 129
* 882 4248
= 4249 1
+ 1544 3548
+ 3894 3892
= 4252 1
+ 969 3548
+ 1191 3892
= 4255 4050
refl 4254
law 4257
subst 4256 3548 3627 4212 4258
+ 1 3892
= 4252 4260
refl 4251
law 4262
subst 4261 1544 969 4082 4263
subst 4253 4254 4221 4259 4264
* 882 25
+ 3894 968
= 4266 4267
spec 3977 5 3978
spec 4268 114 4269
subst 4250 4251 4221 4265 4270
= 3876 968
spec 3567 5 3568
refl 3883
law 4274
subst 4272 137 3948 4273 4275
subst 4246 4247 4221 4271 4276
refl 3884
law 4278
subst 4245 3883 4221 4277 4279
subst 3889 4222 4155 4244 4280
subst 3889 4155 3891 4220 4281
subst 3889 3891 3886 4153 4282
mp 3887 3888 4283
intro 4284
mp 3881 3882 4285
intro 4286
mp 3875 1028 4287
intro 4288
gen 4289
mp 3518 1028 4290
intro 4291
dne 4292
mp 3865 1028 4293
intro 4294
gen 4295
mp 3521 1028 4296
intro 4297
dne 4298
mp 3857 1028 4299
intro 4300
gen 4301
mp 560 1028 4302
intro 4303
dne 4304
mp 3850 1028 4305
intro 4306
gen 4307
mp 563 1028 4308
intro 4309
dne 4310
intro 4311
intro 4312
gen 4313
gen 4314
gen 4315
gen 4316
mp 586 3843 4317
intro 4318
+ 114 148
= 588 4320
imp 4321 86
all 4322
imp 4323 86
= 588 148
imp 4325 86
all 4326
imp 4327 86
+ 129 5
= 556 4329
imp 4330 86
all 4331
imp 4332 86
= 556 129
imp 4334 86
all 4335
imp 4336 86
imp 4333 4337
imp 1709 4338
= 860 18
imp 4340 86
all 4341
imp 4342 86
= 860 17
imp 4344 86
all 4345
imp 4346 86
imp 4343 4347
imp 1160 4348
all 4349
spec 540 114 1028
spec 4350 17 4351
spec 4339 150 4352
= 150 150
spec 4326 5 1028
refl 150
law 4356
mp 4354 4355 4357
intro 4358
mp 4328 4353 4359
= 377 542
spec 4322 1 1028
= 303 1
= 1 4320
refl 542
law 4365
subst 4364 542 543 1028 4366
+ 0 303
= 1 4368
= 4368 1
+ 0 1163
spec 3 1163 1028
= 4368 2
refl 543
law 4374
subst 4373 377 1163 1337 4375
subst 4370 4371 1163 4372 4376
subst 4369 543 1163 4377 4375
subst 4363 1163 543 4378 1337
subst 4363 543 542 4367 4379
mp 4361 4362 4380
intro 4381
mp 4324 4360 4382
mp 613 1028 4383
intro 4384
gen 4385
mp 546 1028 4386
intro 4387
dne 4388
mp 381 1028 4389
intro 4390
gen 4391
mp 549 1028 4392
intro 4393
dne 4394
intro 4395
gen 4396
gen 4397
mp 553 4319 4398
intro 4399
+ 5 17
= 377 4401
imp 4402 86
all 4403
imp 4404 86
= 588 18
imp 4406 86
all 4407
imp 4408 86
imp 4409 1703
imp 1979 4410
= 556 18
imp 4412 86
all 4413
imp 4414 86
imp 4415 1709
imp 1125 4416
all 4417
spec 535 17 1028
spec 4418 1 4419
spec 4411 5 4420
mp 531 4421 1028
spec 2686 1 2687
subst 1703 8 13 4423 1028
mp 4405 4422 4424
intro 4425
intro 4426
gen 4427
gen 4428
gen 4429
mp 541 4400 4430
intro 4431
+ 114 17
= 588 4433
imp 4434 86
all 4435
+ 129 114
+ 4437 1
= 4438 129
imp 4439 86
all 4440
imp 4441 86
refl 17
law 4443
subst 449 17 0 1028 4444
spec 94 129 1028
subst 1160 0 17 4445 4446
intro 4447
= 115 0
imp 4449 86
all 4450
imp 4451 86
spec 401 17 1028
+ 114 129
+ 4454 1
+ 0 129
= 4455 4456
imp 4457 86
all 4458
imp 4459 86
+ 4329 1
+ 0 5
= 4461 4462
imp 4463 86
all 4464
imp 4465 86
= 130 0
imp 4467 86
all 4468
imp 4469 86
imp 4466 4470
+ 266 5
+ 4472 1
= 4473 18
imp 4474 86
all 4475
imp 4476 86
= 3690 17
imp 4478 86
all 4479
imp 4480 86
imp 4477 4481
all 4482
spec 168 17 1028
spec 4483 0 4484
spec 4471 114 4485
= 4438 4456
imp 4487 86
all 4488
imp 4489 86
= 4455 4437
imp 4491 86
all 4492
imp 4493 86
+ 129 266
+ 4495 1
+ 266 129
= 4496 4497
imp 4498 86
all 4499
imp 4500 86
+ 4497 1
= 4502 5
imp 4503 86
all 4504
imp 4505 86
= 4496 5
imp 4507 86
all 4508
imp 4509 86
imp 4506 4510
imp 4501 4511
+ 0 114
+ 266 752
+ 4514 1
= 4515 17
imp 4516 86
all 4517
imp 4518 86
= 4515 5
imp 4520 86
all 4521
imp 4522 86
imp 110 4523
imp 4519 4524
all 4525
+ 17 114
spec 127 4527 1028
spec 4526 4433 4528
spec 4512 4513 4529
= 4527 4433
= 4454 1
imp 4532 4510
spec 112 4527 1028
spec 4533 4433 4534
= 1 4437
spec 3567 17 3568
refl 4433
law 4538
subst 4536 4433 4527 4537 4539
mp 4531 4535 4540
mp 4494 4530 4541
= 130 4456
imp 4543 86
all 4544
imp 4545 86
= 4502 266
imp 4547 86
all 4548
imp 4549 86
= 3690 5
imp 4551 86
all 4552
imp 4553 86
imp 4554 4506
imp 4550 4555
+ 752 266
+ 4557 1
= 4558 17
imp 4559 86
all 4560
imp 4561 86
= 4558 5
imp 4563 86
all 4564
imp 4565 86
imp 110 4566
imp 4562 4567
all 4568
spec 127 4433 1028
spec 4569 114 4570
spec 4556 4513 4571
mp 4442 4572 1028
= 114 4513
= 129 1
imp 4575 4554
spec 112 114 1028
spec 4576 4513 4577
= 1 4456
spec 3 114 1028
refl 4513
law 4581
subst 4579 4513 114 4580 4582
mp 4574 4578 4583
mp 4546 4573 4584
mp 4490 4542 4585
mp 4460 4486 4586
mp 4452 4453 4587
mp 233 4448 4588
intro 4589
= 1127 129
imp 4591 86
all 4592
imp 4593 86
= 4438 554
imp 4595 86
all 4596
imp 4597 86
= 4502 1767
imp 4599 86
all 4600
imp 4601 86
+ 1767 1
= 4603 5
imp 4604 86
all 4605
imp 4606 86
imp 4607 4506
imp 4602 4608
spec 4569 588 4570
spec 4609 114 4610
= 4433 588
= 4437 1
imp 4613 4506
spec 112 4433 1028
spec 4614 588 4615
= 1 554
refl 588
law 4618
subst 4617 588 4433 1028 4619
mp 4612 4616 4620
mp 4598 4611 4621
= 907 129
imp 4623 86
all 4624
imp 4625 86
= 1127 906
imp 4627 86
all 4628
imp 4629 86
* 752 114
= 4603 4631
imp 4632 86
all 4633
imp 4634 86
+ 4631 1
= 4636 5
imp 4637 86
all 4638
imp 4639 86
imp 4640 4607
imp 4635 4641
+ 3548 1
= 4643 17
imp 4644 86
all 4645
imp 4646 86
= 4643 5
imp 4648 86
all 4649
imp 4650 86
imp 110 4651
imp 4647 4652
all 4653
spec 127 588 1028
spec 4654 303 4655
spec 4642 114 4656
= 3690 266
imp 4658 86
all 4659
imp 4660 86
= 3937 752
imp 4662 86
all 4663
imp 4664 86
= 4603 1450
imp 4666 86
all 4667
imp 4668 86
imp 110 4669
imp 4665 4670
= 4182 832
imp 4672 86
all 4673
imp 4674 86
+ 3722 1
= 4676 1544
imp 4677 86
all 4678
imp 4679 86
imp 110 4680
imp 4675 4681
all 4682
= 4237 114
imp 4684 86
all 4685
imp 4686 86
+ 3894 1
= 4688 150
imp 4689 86
all 4690
imp 4691 86
imp 110 4692
imp 4687 4693
all 4694
all 4695
spec 159 129 1028
spec 4696 129 4697
spec 4683 1 4698
spec 4671 5 4699
spec 99 129 1028
mp 4661 4700 4701
imp 123 86
= 8 114
imp 4704 86
all 4705
imp 4706 86
imp 4703 4707
spec 208 5 1028
spec 4708 1 4709
mp 202 4710 1028
mp 206 4702 4711
mp 4630 4657 4712
= 303 114
= 906 1
imp 4715 4640
spec 112 303 1028
spec 4716 114 4717
mp 4714 4718 1028
mp 4626 4713 4719
mp 4594 4622 4720
mp 4442 4590 4721
mp 1983 1028 4722
intro 4723
= 860 129
imp 4725 86
all 4726
imp 4727 86
spec 4726 1 1028
= 2395 4437
+ 1 1450
= 4731 3566
= 1450 129
imp 4732 4733
+ 1 3722
= 4735 13
= 3722 5
imp 4736 4737
all 4738
spec 46 556 1028
spec 4739 114 4740
spec 4734 129 4741
= 3210 1
+ 906 556
+ 4631 1450
= 4745 1
* 266 25
* 752 137
= 4748 1
= 4748 860
refl 4747
law 4751
subst 4750 25 5 1028 4752
subst 4749 554 4437 1028 4753
= 1 4748
* 752 115
+ 4631 860
= 4756 4757
* 832 8
+ 1544 920
= 4759 4760
all 4761
spec 71 266 1028
spec 4762 17 4763
spec 4758 1 4764
subst 4755 4747 4744 4765 4752
subst 4746 4747 4437 4754 4766
= 3210 4731
= 1 4631
refl 906
law 4770
subst 4769 906 129 1028 4771
refl 2395
law 4773
subst 4768 129 906 4772 4774
subst 4743 4744 4437 4767 4775
mp 4730 4742 4776
mp 1980 4729 4777
intro 4778
mp 4728 1028 4779
intro 4780
gen 4781
mp 109 1028 4782
intro 4783
dne 4784
mp 1983 1028 4785
intro 4786
mp 202 4724 4787
intro 4788
dne 4789
mp 1983 1028 4790
intro 4791
gen 4792
mp 4436 1028 4793
intro 4794
dne 4795
mp 1979 1028 4796
intro 4797
gen 4798
mp 380 1028 4799
intro 4800
dne 4801
intro 4802
intro 4803
gen 4804
gen 4805
gen 4806
mp 536 4432 4807
intro 4808
mp 507 1028 1028
intro 4810
intro 4811
mp 509 1028 4812
intro 4813
dne 4814
mp 406 1028 1028
intro 4816
intro 4817
mp 506 4815 4818
intro 4819
dne 4820
mp 406 1028 4821
mp 509 1028 3261
intro 4823
dne 4824
mp 497 1028 4825
imp 501 497
imp 626 4827
= 67 114
imp 4829 86
all 4830
imp 4831 86
all 4828
imp 4833 86
imp 4832 4834
imp 4835 86
imp 4836 86
imp 3278 4837
mp 4836 1028 1028
intro 4839
intro 4840
mp 4838 1028 4841
intro 4842
dne 4843
mp 4833 1028 1028
intro 4845
intro 4846
mp 4835 4844 4847
intro 4848
dne 4849
spec 4828 1 4850
mp 501 4851 1028
mp 497 4852 1028
intro 4853
intro 4854
gen 4855
mp 513 4826 4856
intro 4857
mp 516 4822 4858
intro 4859
intro 4860
gen 4861
gen 4862
gen 4863
mp 523 4809 4864
intro 4865
+ 17 51
+ 4867 1
+ 5 51
= 4868 4869
imp 4870 86
all 4871
imp 4872 86
= 4461 18
imp 4874 86
all 4875
imp 4876 86
= 130 17
imp 4878 86
all 4879
imp 4880 86
imp 4877 4881
all 4882
spec 168 5 1028
spec 4883 1 4884
spec 166 51 4885
= 171 4869
imp 4887 86
all 4888
imp 4889 86
= 4868 170
imp 4891 86
all 4892
imp 4893 86
+ 114 51
+ 4895 1
= 4896 287
imp 4897 86
all 4898
imp 4899 86
= 4896 5
imp 4901 86
all 4902
imp 4903 86
imp 2170 4904
imp 4900 4905
+ 1 51
+ 129 51
+ 4908 1
= 4909 17
imp 4910 86
all 4911
imp 4912 86
= 4909 5
imp 4914 86
all 4915
imp 4916 86
imp 110 4917
imp 4913 4918
all 4919
spec 127 4869 1028
spec 4920 6 4921
spec 4906 4907 4922
= 4869 6
= 4867 1
imp 4925 4904
spec 112 4869 1028
spec 4926 6 4927
+ 51 5
= 1 170
= 170 1
spec 2686 51 2687
= 1 4867
s 3483
+ 17 0
s 4935
= 4936 195
refl 4934
law 4938
subst 4937 3483 5 3485 4939
addS 5 0
law 4941
subst 4925 4934 6 4940 4942
refl 4869
law 4944
subst 4933 4869 6 4943 4945
subst 4931 4869 4929 4932 4946
refl 6
law 4948
subst 4930 6 4929 4947 4949
subst 4925 4929 6 4950 4932
mp 4924 4928 4951
mp 4894 4923 4952
= 7 4869
imp 4954 86
all 4955
imp 4956 86
= 288 170
imp 4958 86
all 4959
imp 4960 86
imp 188 2170
imp 4961 4962
= 265 17
imp 4964 86
all 4965
imp 4966 86
= 265 5
imp 4968 86
all 4969
imp 4970 86
imp 110 4971
imp 4967 4972
all 4973
spec 127 6 1028
spec 4974 195 4975
spec 4963 4907 4976
mp 175 4977 1028
= 195 4907
= 6 1
imp 4980 188
spec 112 195 1028
spec 4981 4907 4982
= 1 4869
spec 15 1 1028
spec 14 51 4985
refl 4907
law 4987
subst 4984 4907 250 4986 4988
= 4869 1
+ 1 0
s 4991
= 4934 195
add0 1
law 4994
refl 4992
law 4996
subst 4993 4991 1 4995 4997
addS 1 0
law 4999
subst 4990 4992 195 4998 5000
subst 4984 4907 195 5001 4988
subst 4980 4907 250 4986 5002
subst 4980 250 4907 4989 5003
mp 4979 4983 5004
mp 4957 4978 5005
mp 4890 4953 5006
mp 4873 4886 5007
intro 5008
gen 5009
gen 5010
mp 493 4866 5011
intro 5012
imp 462 86
all 5014
imp 5015 86
imp 2612 86
all 5017
imp 5018 86
spec 5017 1 1028
imp 336 2612
imp 308 2638
all 5022
imp 2732 2665
all 5024
all 5025
spec 466 114 1028
spec 5026 17 5027
spec 5023 5 5028
spec 5021 1 5029
mp 371 5030 1028
mp 462 5020 5031
intro 5032
mp 5019 1028 5033
intro 5034
gen 5035
mp 441 1028 5036
intro 5037
dne 5038
mp 5016 1028 5039
intro 5040
gen 5041
mp 444 3029 5042
intro 5043
dne 5044
mp 488 1028 5045
intro 5046
= 5 5
imp 193 5048
+ 56 17
= 5050 17
imp 5051 86
all 5052
imp 5053 86
imp 5054 86
imp 188 5055
imp 5056 86
imp 254 5057
imp 5058 86
imp 5049 5059
imp 5060 86
spec 486 5 1028
intro 1851
mp 5049 1028 5063
mp 5058 5064 3097
intro 5065
mp 5061 5062 5066
intro 5067
mp 488 1028 5068
intro 5069
mp 194 5047 5070
intro 5071
dne 5072
gen 5073
gen 5074
mp 490 5013 5075
intro 5076
spec 3087 17 3088
= 250 170
imp 5079 86
all 5080
imp 5081 86
imp 188 254
imp 5082 5083
imp 110 254
imp 473 5085
all 5086
spec 127 51 1028
spec 5087 195 5088
spec 5084 17 5089
imp 104 420
spec 177 0 1028
spec 5091 1 5092
mp 104 5093 3023
mp 420 5090 5094
mp 370 1028 2206
intro 5096
dne 5097
mp 366 5095 5098
mp 327 5078 5099
mp 2183 5100 4445
intro 5101
dne 5102
intro 5103
mp 450 1028 5104
mp 366 1028 5098
spec 453 5 1028
mp 370 1028 2747
intro 5108
dne 5109
mp 368 5107 5110
intro 5111
mp 455 5106 5112
intro 5113
intro 5114
mp 459 5105 5115
intro 5116
intro 5117
gen 5118
gen 5119
gen 5120
gen 5121
mp 467 5077 5122
intro 5123
spec 255 1 1028
mp 254 5125 1028
imp 352 86
all 5127
imp 5128 86
imp 2528 86
all 5130
imp 5131 86
subst 468 5 195 1028 1851
= 7 170
imp 5134 86
all 5135
imp 5136 86
* 170 1
+ 5138 5
= 5139 129
imp 5140 86
all 5141
imp 5142 86
imp 5143 86
imp 5137 5144
imp 5145 86
imp 5146 86
all 5147
spec 438 1 1028
spec 437 17 5149
* 287 5
+ 5151 1
= 5152 266
imp 5153 86
imp 2150 5154
imp 5155 86
imp 5156 86
all 5157
imp 5158 86
imp 5159 86
all 5160
imp 5161 86
= 7 267
imp 5163 86
all 5164
imp 5165 86
+ 272 1
= 5167 752
imp 5168 86
imp 5166 5169
imp 5170 86
imp 5171 86
all 5172
imp 5173 86
imp 5174 86
all 5175
imp 5176 86
spec 5175 1 1028
= 171 287
imp 5179 86
all 5180
imp 5181 86
imp 5182 5141
imp 5183 86
spec 5157 5 1028
mp 5182 1028 1028
mp 5140 5186 1028
intro 5187
mp 5184 5185 5188
intro 5189
mp 5159 5178 5190
intro 5191
mp 5177 1028 5192
intro 5193
gen 5194
mp 5142 1028 5195
intro 5196
dne 5197
intro 5198
mp 5143 1028 1028
intro 5200
intro 5201
mp 5145 1028 5202
intro 5203
dne 5204
mp 5143 5199 5205
intro 5206
mp 5137 1028 1028
intro 5208
intro 5209
mp 5145 1028 5210
intro 5211
dne 5212
mp 5137 5207 5213
intro 5214
mp 5146 5215 1028
mp 5162 1028 5216
intro 5217
gen 5218
mp 5148 5150 5219
intro 5220
dne 5221
subst 5132 195 5 5133 5222
mp 5129 1028 5223
intro 5224
gen 5225
mp 198 5126 5226
intro 5227
dne 5228
intro 5229
gen 5230
gen 5231
mp 448 5124 5232
intro 5233
= 427 170
imp 5235 86
all 5236
imp 5237 86
imp 5238 86
imp 425 5239
imp 5240 86
imp 5241 86
all 5242
imp 5243 86
imp 437 5244
all 5245
= 5139 0
imp 5247 86
all 5248
imp 5249 86
imp 5250 86
imp 5137 5251
imp 5252 86
imp 5253 86
all 5254
imp 5255 86
ind 437
+ 55 0
= 5258 0
imp 5259 86
all 5260
imp 5261 86
imp 5262 86
imp 420 5263
imp 5264 86
spec 5254 0 1028
spec 420 1 1028
mp 420 1028 5267
* 195 0
+ 5269 0
= 5270 0
spec 5260 0 1028
* 6 0
+ 5273 0
= 5274 1
mul0 195
law 5276
add0 5269
law 5278
subst 5275 5269 0 5277 5279
mp 5271 5272 5280
intro 5281
mp 5262 5268 5282
intro 5283
mp 5265 5266 5284
intro 5285
mp 5256 5257 5286
+ 275 5
= 5288 287
imp 5289 86
all 5290
imp 5291 86
imp 5292 86
imp 2150 5293
imp 5294 86
imp 5295 86
all 5296
imp 5297 86
mp 431 1028 1028
intro 5299
intro 5300
mp 433 1028 5301
intro 5302
dne 5303
* 267 1
+ 5305 5
= 5306 264
imp 5307 86
all 5308
imp 5309 86
imp 5310 86
imp 5166 5311
imp 5312 86
imp 5313 86
all 5314
imp 5315 86
= 6 287
imp 5317 86
s 170
+ 5319 1
= 5320 264
imp 5321 86
all 5322
imp 5323 86
+ 275 170
= 5325 287
imp 5326 86
all 5327
imp 5328 86
imp 5329 86
imp 5324 5330
imp 5331 86
spec 5314 6 1028
= 171 264
imp 5334 86
all 5335
imp 5336 86
imp 4931 86
s 287
+ 5339 1
= 5340 5
imp 5341 86
all 5342
imp 5343 86
imp 5338 5344
imp 2170 5345
spec 212 6 1028
spec 5346 287 5347
mp 5337 5348 1028
mp 5318 5349 1028
mp 5324 1028 5350
+ 426 6
= 5352 170
spec 5327 1 1028
+ 272 170
= 5355 1
s 427
+ 272 17
s 5358
= 5359 195
refl 5357
law 5361
subst 5360 427 17 1028 5362
addS 426 5
law 5364
subst 5356 5357 170 5363 5365
mp 5353 5354 5366
intro 5367
mp 5329 5351 5368
intro 5369
mp 5332 5333 5370
intro 5371
mp 5316 1028 5372
intro 5373
= 250 264
imp 5375 86
all 5376
imp 5377 86
+ 275 0
= 5379 287
imp 5380 86
all 5381
imp 5382 86
imp 5383 86
imp 5378 5384
imp 5385 86
spec 5314 0 1028
spec 420 114 1028
mp 5378 1028 5388
* 287 195
+ 5390 0
= 5391 170
spec 5381 195 1028
* 264 6
+ 5394 0
= 5395 1
+ 426 287
+ 272 264
= 5398 1
+ 61 1
+ 61 170
= 5400 5401
= 1 264
subst 4930 6 287 1028 4949
refl 287
law 5405
subst 5403 287 6 5404 5406
+ 55 6
refl 5408
law 5409
subst 5402 6 287 5407 5410
subst 5399 5352 170 5366 5411
mulS 287 1
law 5413
add0 5390
law 5415
subst 5396 5390 5397 5414 5416
subst 5396 5397 170 5412 5417
mp 5392 5393 5418
intro 5419
mp 5383 5389 5420
intro 5421
mp 5386 5387 5422
intro 5423
mp 5316 1028 5424
intro 5425
mp 5318 5374 5426
intro 5427
dne 5428
mp 5316 1028 5429
intro 5430
gen 5431
mp 430 5304 5432
intro 5433
dne 5434
intro 5435
mp 425 1028 1028
intro 5437
intro 5438
mp 433 1028 5439
intro 5440
dne 5441
mp 425 5436 5442
mp 5298 1028 5443
intro 5444
gen 5445
mp 436 1028 5446
intro 5447
dne 5448
intro 5449
gen 5450
mp 5246 5287 5451
gen 5452
mp 439 5234 5453
intro 5454
gen 5094
mp 421 5455 5456
intro 5457
mp 94 1028 1858
spec 89 1 1028
mp 89 1028 5460
intro 1028
intro 5462
gen 5463
mp 409 5461 5464
intro 5465
mp 412 5459 5466
intro 5467
gen 5468
mp 416 5458 5469
intro 5470
spec 216 1 1028
spec 215 0 5472
mp 400 5473 1028
mp 104 5474 3023
intro 5475
gen 5476
mp 402 5471 5477
intro 5478
= 150 17
= 148 1
= 148 588
= 304 114
imp 5483 86
imp 302 5484
imp 5485 86
imp 5486 86
all 5487
imp 5488 86
imp 691 5489
imp 5490 86
imp 1108 5491
imp 5492 86
= 149 114
imp 5494 86
imp 302 5495
imp 5496 86
imp 5497 86
all 5498
imp 5499 86
imp 691 5500
imp 5501 86
imp 2588 5502
imp 5503 86
imp 896 233
* 266 114
+ 5506 1
= 5507 129
imp 5508 86
imp 905 5509
imp 5510 86
imp 5511 86
all 5512
imp 5513 86
imp 901 5514
imp 5515 86
imp 5505 5516
imp 5517 86
imp 905 4592
imp 5519 86
imp 5520 86
all 5521
imp 5522 86
imp 901 5523
imp 5524 86
imp 1126 5525
imp 5526 86
imp 5527 310
imp 5518 5528
imp 1506 322
= 4603 266
imp 5531 86
imp 1515 5532
imp 5533 86
imp 5534 86
all 5535
imp 5536 86
imp 1511 5537
imp 5538 86
imp 5530 5539
imp 5540 86
= 1516 266
imp 5542 86
imp 1515 5543
imp 5544 86
imp 5545 86
all 5546
imp 5547 86
imp 1511 5548
imp 5549 86
imp 1507 5550
imp 5551 86
imp 5552 106
imp 5541 5553
all 5554
= 332 752
imp 5556 86
imp 331 5557
imp 5558 86
imp 5559 86
all 5560
imp 5561 86
imp 327 5562
imp 5563 86
imp 323 5564
imp 5565 86
= 345 752
imp 5567 86
imp 331 5568
imp 5569 86
imp 5570 86
all 5571
imp 5572 86
imp 327 5573
imp 5574 86
imp 344 5575
imp 5576 86
imp 5577 106
imp 5566 5578
all 5579
all 5580
spec 361 17 1028
spec 5581 114 5582
spec 5555 5 5583
spec 5529 1 5584
mp 5504 5585 1028
+ 377 0
= 5587 17
imp 5588 86
imp 691 5589
imp 5590 86
imp 905 4624
imp 5592 86
imp 5593 86
all 5594
imp 5595 86
imp 901 5596
imp 5597 86
imp 897 5598
imp 5599 86
imp 5486 5600
imp 5520 5541
all 5602
imp 2525 5566
all 5604
all 5605
spec 375 17 1028
spec 5606 114 5607
spec 5603 1 5608
spec 5601 0 5609
= 0 114
imp 5611 86
= 2 129
imp 5613 86
all 5614
imp 5615 86
spec 2192 114 2193
spec 104 114 1028
mp 5616 5617 5618
subst 193 0 114 1028 2198
mp 685 1028 5620
intro 5621
mp 5612 5619 5622
mp 691 1028 5623
+ 303 0
= 5625 1
subst 1803 377 1163 1337 1805
+ 1163 0
add0 1163
law 5629
= 5625 4991
refl 5587
law 5632
subst 5631 377 1163 1337 5633
subst 5626 5628 1163 5630 5634
subst 5626 1163 377 5627 5635
subst 5626 377 17 1028 5636
mp 5588 5624 5637
intro 5638
mp 5591 5610 5639
mp 5493 5586 5640
subst 5482 5 1 5641 4357
subst 5481 377 17 1028 5642
mp 5480 1028 5643
intro 5644
* 0 17
= 5646 1
= 1068 1
= 1068 61
refl 114
law 5650
subst 2482 114 0 1028 5651
subst 5649 0 114 5652 1071
subst 5648 377 17 1028 5653
subst 1069 48 0 1067 1071
subst 5647 0 48 5655 2765
subst 5647 48 17 5654 5656
= 148 1161
subst 5658 114 0 1028 4357
subst 5481 1068 17 5657 5659
mp 5480 1028 5660
intro 5661
mp 859 5645 5662
intro 5663
dne 5664
mp 5480 1028 5665
intro 5666
gen 5667
mp 380 1028 5668
intro 5669
dne 5670
intro 5671
intro 5672
gen 5673
gen 5674
gen 5675
mp 397 5479 5676
intro 5677
mp 323 1028 5104
spec 337 1 1028
mp 371 5680 1028
intro 5681
intro 5682
mp 340 5679 5683
intro 5684
intro 5685
gen 5686
gen 5687
gen 5688
gen 5689
mp 376 5678 5690
intro 5691
mp 327 2792 2202
mp 2596 1028 1028
intro 5694
intro 5695
mp 2598 1028 5696
intro 5697
dne 5698
mp 691 5699 5623
= 114 17
imp 5701 189
= 5507 752
imp 5703 86
imp 905 5704
imp 5705 86
= 129 114
imp 5707 311
imp 5708 86
imp 5706 5709
imp 2831 5710
spec 2861 17 2924
spec 5711 1 5712
mp 2822 5713 1028
mp 2592 5714 1028
mp 5701 1028 1028
intro 5716
intro 5717
mp 5702 5715 5718
intro 5719
dne 5720
intro 5721
mp 2589 1028 1028
intro 5723
intro 5724
mp 2591 1028 5725
intro 5726
dne 5727
mp 2589 5722 5728
intro 5729
mp 302 1028 1028
intro 5731
intro 5732
mp 2591 1028 5733
intro 5734
dne 5735
mp 302 5730 5736
intro 5737
mp 2592 5738 1028
mp 5701 1028 5739
intro 5740
gen 5741
mp 2594 5700 5742
intro 5743
dne 5744
intro 5745
mp 333 5746 2982
intro 5747
mp 331 5748 2990
intro 5749
mp 336 5750 1028
mp 37 1028 5751
intro 5752
gen 5753
mp 338 5693 5754
intro 5755
dne 5756
mp 106 1028 5757
intro 5758
mp 344 1028 1028
intro 5760
intro 5761
mp 355 1028 5762
intro 5763
dne 5764
mp 233 5765 1028
subst 2108 1 0 5766 3092
mp 323 1028 1028
intro 5768
intro 5769
mp 342 1028 5770
intro 5771
dne 5772
mp 233 5773 1028
subst 310 0 1 5767 5774
mp 106 1028 5775
intro 5776
mp 234 5759 5777
intro 5778
dne 5779
intro 5780
intro 5781
gen 5782
gen 5783
gen 5784
gen 5785
mp 362 5692 5786
intro 5787
= 266 195
imp 5789 86
all 5790
spec 255 129 1028
= 250 287
imp 5793 86
all 5794
imp 5795 86
imp 4971 254
imp 5378 5797
spec 5087 170 5088
spec 5798 129 5799
spec 5091 17 5092
mp 2188 5801 2195
mp 5796 5800 5802
intro 2937
intro 5804
mp 297 1028 5805
intro 5806
dne 5807
mp 292 5803 5808
mp 901 5792 5809
= 129 17
imp 309 86
imp 5811 5812
imp 5813 86
= 265 6
imp 5815 86
all 5816
imp 5817 86
* 195 129
+ 5819 114
= 5820 752
imp 5821 86
imp 5818 5822
imp 5823 86
* 195 17
+ 5825 5
= 5826 752
imp 5827 86
imp 175 5828
imp 5829 86
= 115 266
imp 5831 86
all 5832
imp 5833 86
= 3690 114
imp 5835 86
all 5836
imp 5837 86
= 3937 5
imp 5839 86
all 5840
imp 5841 86
= 8 752
imp 5843 86
all 5844
imp 5845 86
= 266 1
imp 5846 5847
imp 5842 5848
spec 216 129 1028
spec 5849 17 5850
* 6 114
+ 5852 17
= 5853 832
+ 55 129
= 5855 832
imp 5856 2133
imp 5854 5857
imp 4961 5858
= 265 287
imp 5860 86
all 5861
imp 5862 86
* 170 5
+ 5864 114
= 5865 882
+ 5138 266
= 5867 882
imp 5868 206
imp 5866 5869
imp 5863 5870
all 5871
+ 267 1
= 5873 264
imp 5874 86
all 5875
imp 5876 86
+ 5151 129
= 5878 943
+ 426 17
= 5880 943
imp 5881 206
imp 5879 5882
imp 5877 5883
all 5884
all 5885
= 273 988
= 276 988
imp 5888 206
imp 5887 5889
imp 271 5890
all 5891
all 5892
all 5893
v n11
= 273 5895
= 276 5895
imp 5897 206
imp 5896 5898
imp 271 5899
all 5900
all 5901
all 5902
all 5903
spec 285 752 1028
spec 5904 1 5905
spec 5894 5 5906
spec 5886 114 5907
spec 5872 17 5908
spec 5859 129 5909
mp 175 5910 1028
mp 5827 5911 1028
mp 5821 5912 1028
mp 5838 5851 5913
= 5873 170
imp 5915 86
all 5916
imp 5917 86
* 6 266
+ 5919 129
= 5920 832
+ 55 17
= 5922 832
imp 5923 5846
imp 5921 5924
imp 5918 5925
s 752
+ 5927 1
= 5928 287
imp 5929 86
all 5930
imp 5931 86
+ 5864 266
= 5933 882
+ 5138 114
= 5935 882
imp 5936 206
imp 5934 5937
imp 5932 5938
all 5939
s 832
+ 5941 1
= 5942 264
imp 5943 86
all 5944
imp 5945 86
+ 5151 752
= 5947 943
imp 5948 5882
imp 5946 5949
all 5950
all 5951
spec 5894 114 5906
spec 5952 5 5953
spec 5940 129 5954
spec 5926 17 5955
mp 5818 5956 1028
mp 5821 5957 1028
mp 5827 5958 1028
mp 5834 5914 5959
mp 5811 1028 5960
+ 5819 5
= 5820 5962
= 3566 42
imp 5964 5811
= 3691 13
imp 5966 2855
all 5967
spec 46 114 1028
spec 5968 5 5969
spec 5965 5819 5970
= 5920 1
= 832 1
= 5853 5922
refl 129
law 5975
subst 2626 129 17 5960 5976
refl 5826
law 5978
subst 5974 17 129 5977 5979
= 1 5853
subst 5981 5826 752 1028 5979
subst 5973 5826 5962 5980 5982
subst 5972 752 5962 5983 1028
mp 5963 5971 5984
mp 309 5961 5985
intro 5986
intro 5987
mp 5827 1028 1028
intro 5989
intro 5990
mp 5829 1028 5991
intro 5992
dne 5993
mp 5827 5988 5994
intro 5995
mp 175 1028 1028
intro 5997
intro 5998
mp 5829 1028 5999
intro 6000
dne 6001
mp 175 5996 6002
intro 6003
+ 1163 17
= 6005 832
imp 6006 86
imp 2170 6007
imp 6008 86
subst 6009 266 195 1028 1028
mp 5830 6004 6010
intro 6011
mp 5821 1028 1028
intro 6013
intro 6014
mp 5823 1028 6015
intro 6016
dne 6017
mp 5821 6012 6018
intro 6019
mp 5818 1028 1028
intro 6021
intro 6022
mp 5823 1028 6023
intro 6024
dne 6025
mp 5818 6020 6026
intro 6027
= 5873 5
imp 6029 86
all 6030
imp 6031 86
+ 1220 129
= 6033 832
imp 6034 86
imp 6032 6035
imp 6036 86
subst 6037 266 195 1028 1028
mp 5824 6028 6038
mp 5814 1028 6039
intro 6040
gen 6041
mp 5791 5810 6042
intro 6043
dne 6044
intro 6045
intro 6046
gen 6047
gen 6048
gen 6049
gen 6050
gen 6051
gen 6052
mp 321 5788 6053
intro 6054
* 267 17
+ 6056 129
s 6057
+ 6058 1
= 6059 6057
imp 6060 86
all 6061
imp 6062 86
spec 183 273 1028
* 267 5
+ 6065 114
+ 6066 1
= 6067 6057
imp 6068 86
all 6069
imp 6070 86
= 6059 6066
imp 6072 86
all 6073
imp 6074 86
* 5927 114
+ 6076 266
s 6077
+ 6078 1
* 5927 17
+ 6080 129
= 6079 6081
imp 6082 86
all 6083
imp 6084 86
+ 6081 1
= 6086 5
imp 6087 86
all 6088
imp 6089 86
= 6079 5
imp 6091 86
all 6092
imp 6093 86
imp 6090 6094
imp 6085 6095
* 5941 129
+ 6097 752
s 6098
+ 6099 1
= 6100 17
imp 6101 86
all 6102
imp 6103 86
= 6100 5
imp 6105 86
all 6106
imp 6107 86
imp 110 6108
imp 6104 6109
all 6110
s 273
spec 127 6112 1028
spec 6111 276 6113
spec 6096 273 6114
+ 6056 267
+ 6116 1
= 6117 6066
imp 6118 86
all 6119
imp 6120 86
= 6059 6116
imp 6122 86
all 6123
imp 6124 86
+ 6076 5927
= 6079 6126
imp 6127 86
all 6128
imp 6129 86
+ 6126 1
= 6131 5
imp 6132 86
all 6133
imp 6134 86
imp 6135 6094
imp 6130 6136
spec 6111 5398 6113
spec 6137 276 6138
+ 6056 264
+ 6140 1
= 6141 6116
imp 6142 86
all 6143
imp 6144 86
= 6059 6140
imp 6146 86
all 6147
imp 6148 86
+ 6076 267
= 6079 6150
imp 6151 86
all 6152
imp 6153 86
+ 6150 1
= 6155 5
imp 6156 86
all 6157
imp 6158 86
imp 6159 6094
imp 6154 6160
+ 272 287
spec 6111 6162 6113
spec 6161 5398 6163
= 6112 6162
= 6058 1
imp 6166 6094
spec 112 6112 1028
spec 6167 6162 6168
= 1 6140
addS 272 114
law 6171
refl 6162
law 6173
subst 6170 6162 6112 6172 6174
mp 6165 6169 6175
mp 6149 6164 6176
+ 6056 1
= 6178 6056
imp 6179 86
all 6180
imp 6181 86
+ 6076 1
= 6183 6076
imp 6184 86
all 6185
imp 6186 86
+ 6076 5
= 6155 6188
imp 6189 86
all 6190
imp 6191 86
imp 6032 6192
imp 6187 6193
+ 6097 1
= 6195 6097
imp 6196 86
all 6197
imp 6198 86
+ 6097 17
+ 6200 1
+ 6097 5
= 6201 6202
imp 6203 86
all 6204
imp 6205 86
imp 110 6206
imp 6199 6207
all 6208
s 882
* 6210 266
+ 6211 1
= 6212 114
imp 6213 86
all 6214
imp 6215 86
+ 6211 17
+ 6217 1
= 6218 137
imp 6219 86
all 6220
imp 6221 86
imp 110 6222
imp 6216 6223
all 6224
all 6225
spec 146 272 1028
spec 6226 272 6227
spec 6209 287 6228
spec 6194 264 6229
spec 99 272 1028
mp 6182 6230 6231
mp 271 6232 1028
mp 6145 6177 6233
mp 6125 6139 6234
+ 6065 1
= 6236 6066
imp 6237 86
all 6238
imp 6239 86
= 6117 6065
imp 6241 86
all 6242
imp 6243 86
= 6131 6080
imp 6245 86
all 6246
imp 6247 86
+ 6080 1
= 6249 5
imp 6250 86
all 6251
imp 6252 86
imp 6253 6135
imp 6248 6254
+ 6097 5941
+ 6256 1
= 6257 17
imp 6258 86
all 6259
imp 6260 86
= 6257 5
imp 6262 86
all 6263
imp 6264 86
imp 110 6265
imp 6261 6266
all 6267
spec 127 5398 1028
spec 6268 275 6269
spec 6255 276 6270
* 267 170
+ 6272 1
= 6273 6065
imp 6274 86
all 6275
imp 6276 86
= 6117 6272
imp 6278 86
all 6279
imp 6280 86
* 5927 287
= 6131 6282
imp 6283 86
all 6284
imp 6285 86
+ 6282 1
= 6287 5
imp 6288 86
all 6289
imp 6290 86
imp 6291 6135
imp 6286 6292
spec 6268 5394 6269
spec 6293 275 6294
= 5398 5394
= 6116 1
imp 6297 6135
spec 112 5398 1028
spec 6298 5394 6299
= 1 6272
mulS 264 5
law 6302
refl 5394
law 6304
subst 6301 5394 5398 6303 6305
mp 6296 6300 6306
mp 6281 6295 6307
= 5873 267
imp 6309 86
all 6310
imp 6311 86
= 5928 5927
imp 6313 86
all 6314
imp 6315 86
* 5927 5
= 6287 6317
imp 6318 86
all 6319
imp 6320 86
imp 2170 6321
imp 6316 6322
= 5942 5941
imp 6324 86
all 6325
imp 6326 86
* 5941 17
+ 6328 1
* 5941 5
= 6329 6330
imp 6331 86
all 6332
imp 6333 86
imp 110 6334
imp 6327 6335
all 6336
+ 6210 1
= 6338 114
imp 6339 86
all 6340
imp 6341 86
* 6210 17
+ 6343 1
= 6344 150
imp 6345 86
all 6346
imp 6347 86
imp 110 6348
imp 6342 6349
all 6350
all 6351
spec 159 264 1028
spec 6352 264 6353
spec 6337 6 6354
spec 6323 1 6355
spec 99 264 1028
mp 6312 6356 6357
mp 188 6358 1028
mp 6277 6308 6359
mp 6244 6271 6360
= 276 276
spec 6238 17 1028
refl 276
law 6364
mp 6362 6363 6365
intro 6366
mp 6240 6361 6367
mp 6121 6235 6368
mp 6075 6115 6369
= 276 273
= 6066 1
imp 6372 6090
spec 112 276 1028
spec 6373 273 6374
= 1 6057
refl 273
law 6377
subst 6376 273 266 1028 6378
subst 6372 266 273 6379 1028
mp 6371 6375 6380
mp 6071 6370 6381
mp 6063 6064 6382
intro 6383
imp 206 86
spec 262 1 1028
spec 261 5 6386
mp 6385 6387 1028
mp 188 6384 6388
intro 6389
dne 6390
intro 6391
intro 6392
intro 6393
gen 6394
gen 6395
gen 6396
gen 6397
gen 6398
gen 6399
mp 286 6055 6400
intro 6401
imp 2108 86
spec 212 1 1028
spec 211 5 6404
mp 206 6405 4711
imp 310 123
spec 112 5 1028
spec 6407 1 6408
subst 2108 1 5 1028 3092
mp 106 6409 6410
mp 110 1028 6411
intro 6412
mp 6403 6406 6413
intro 6414
gen 6415
gen 6416
mp 263 6402 6417
intro 6418
spec 200 1 1028
mp 194 6420 3095
intro 6421
gen 6422
mp 256 6419 6423
intro 6424
spec 379 1 1028
= 129 195
imp 6427 86
all 6428
spec 200 114 1028
mp 859 6430 1028
* 150 195
= 6432 222
* 148 195
* 114 195
= 6434 6435
= 148 114
imp 6436 6437
* 5506 195
= 6439 223
= 5506 5
imp 6440 6441
all 6442
spec 231 150 1028
spec 6443 17 6444
spec 6438 1 6445
= 1398 377
= 1392 1
* 1260 17
= 6449 1
spec 1221 17 1222
subst 6450 148 771 6451 1028
= 1 6449
* 1288 17
= 6454 1
* 129 906
= 6456 588
refl 1943
law 6458
subst 6457 303 800 1433 6459
spec 1466 5 1467
subst 6455 1943 1383 6460 6461
subst 6455 1383 1279 1405 6462
= 6449 1161
refl 1880
law 6465
subst 6464 293 1278 1479 6466
subst 6450 1919 1279 6463 6467
subst 6453 1880 1279 6468 6466
subst 6448 1389 1279 1390 1396
subst 6448 1279 1880 6469 6470
subst 6448 1880 771 6452 6471
subst 6447 129 195 1028 6472
mp 6433 6446 6473
mp 5480 1028 6474
intro 6475
gen 6476
mp 6429 6431 6477
intro 6478
dne 6479
mp 241 6426 6480
intro 6481
mp 381 1028 6482
intro 6483
gen 6484
mp 239 1028 6485
intro 6486
dne 6487
intro 6488
intro 6489
gen 6490
gen 6491
gen 6492
mp 249 6425 6493
intro 6494
imp 119 86
= 223 222
= 115 129
imp 6498 86
all 6499
imp 6500 86
= 222 6435
imp 6502 2226
imp 6501 6503
= 6435 223
imp 6505 309
imp 4881 6506
all 6507
spec 228 5 1028
spec 6508 17 6509
spec 6504 1 6510
imp 2160 86
imp 6512 2133
spec 208 17 1028
spec 6513 5 6514
mp 6496 6515 1028
mp 725 6511 6516
* 114 6
= 1 6518
refl 222
law 6520
subst 6519 222 223 1028 6521
mp 6497 6517 6522
subst 468 5 17 6523 1851
mp 37 1028 6524
intro 6525
= 6435 222
imp 6527 5701
imp 134 6528
* 129 195
= 6530 223
imp 6531 2836
imp 4481 6532
all 6533
spec 228 17 1028
spec 6534 5 6535
spec 6529 1 6536
mp 119 6537 1028
mp 224 6538 1028
mp 37 1028 6539
intro 6540
mp 6496 6526 6541
intro 6542
dne 6543
intro 6544
gen 6545
gen 6546
gen 6547
mp 232 6495 6548
intro 6549
* 1 6
= 6551 0
= 129 130
+ 129 0
= 1 6554
refl 2559
law 6556
subst 6555 2559 114 2561 6557
subst 6553 0 1 3093 6558
subst 4575 115 17 1028 6559
intro 6560
= 5400 0
+ 1293 1
= 6563 0
imp 6564 193
spec 220 61 1028
spec 6565 1 6566
+ 1293 5
= 6568 1
* 5 170
= 1 6570
mulS 1 5
law 6572
refl 6551
law 6574
subst 6571 6551 5400 6573 6575
subst 6569 6551 0 1028 6576
mp 6562 6567 6577
mp 193 6561 6578
intro 6579
+ 6518 6551
+ 6518 0
= 6581 6582
+ 1 6570
= 6584 4991
= 6570 0
imp 6585 6586
* 17 287
+ 1 6588
= 6589 13
= 6588 5
imp 6590 6591
all 6592
spec 46 6551 1028
spec 6593 0 6594
spec 6587 6518 6595
* 129 170
+ 6597 6570
= 6598 1
* 115 6
* 4329 170
= 6601 1
* 17 6
* 114 170
= 6604 1
+ 6597 0
= 1 6606
add0 6518
law 6608
refl 6582
law 6610
subst 6607 6582 6518 6609 6611
= 1 6597
refl 6518
law 6614
subst 6613 6518 6603 1028 6615
subst 6605 6518 6582 6612 6616
* 1 170
= 6601 6618
refl 6600
law 6620
subst 6619 115 17 1028 6621
subst 6602 6603 6582 6617 6622
+ 1282 114
+ 61 6624
+ 1 6625
= 1 6601
* 3983 4929
+ 5 129
+ 51 17
* 6629 6630
= 6631 1
+ 1 61
+ 6633 6624
+ 5 1293
+ 6635 1
+ 5 6563
= 6636 6637
spec 23 1 1028
spec 22 61 6639
spec 6638 6624 6640
* 1 4929
* 114 4929
+ 6642 6643
* 5 6630
* 129 6630
+ 6645 6646
= 6647 1
+ 6633 6643
+ 6635 6646
= 6650 6636
= 6646 1
+ 114 1282
spec 3567 1282 3568
* 114 51
+ 6655 150
* 129 51
+ 6657 148
= 6658 1
+ 114 150
+ 129 148
= 6661 130
refl 6660
law 6663
subst 6662 150 1282 1370 6664
+ 1 148
= 6658 6666
spec 53 114 1028
refl 6656
law 6669
subst 6667 6655 114 6668 6670
subst 6659 6660 6653 6665 6671
* 129 250
+ 6657 588
= 6673 6674
* 266 8
+ 554 556
= 6676 6677
all 6678
spec 71 114 1028
spec 6679 51 6680
spec 6675 5 6681
subst 6652 6656 6653 6672 6682
subst 6652 6653 6624 6654 6683
refl 6649
law 6685
subst 6651 6643 6624 6684 6686
+ 1 6646
= 6647 6688
= 6645 1
+ 52 61
* 5 51
+ 6692 1293
+ 1 1293
= 6693 6694
spec 53 1 1028
refl 6691
law 6697
subst 6695 52 1 6696 6698
* 5 250
+ 6692 56
= 6700 6701
spec 71 1 1028
spec 70 51 6703
spec 6702 5 6704
subst 6690 6691 6633 6699 6705
refl 6644
law 6707
subst 6689 6642 6633 6706 6708
subst 6648 6649 6634 6687 6709
* 6629 1
+ 56 588
= 6711 6712
spec 77 1 1028
spec 76 114 6714
spec 6713 4929 6715
subst 6632 6644 6634 6710 6716
subst 6632 6634 6626 6641 6717
* 3983 6
* 6629 170
= 6720 6711
refl 6719
law 6722
subst 6721 6 4929 4947 6723
spec 3567 1 3568
subst 6619 115 3983 6725 6621
subst 6602 6719 6628 6724 6726
subst 6602 6628 6626 6718 6727
subst 6627 6600 6626 6728 6621
+ 6624 6633
+ 771 129
+ 6731 6635
= 6732 1
+ 61 114
+ 1 6734
+ 1282 6735
+ 1293 129
+ 5 6737
+ 771 6738
= 6739 1
+ 1282 6734
+ 1 6741
+ 771 6737
+ 5 6743
= 6744 8
+ 771 6563
+ 771 1
+ 1293 6747
= 6746 6748
+ 1610 8
+ 1610 1
+ 5 6751
= 6750 6752
all 6753
spec 34 1282 1028
spec 6754 61 6755
spec 6749 114 6756
refl 6742
law 6758
subst 6745 6741 6625 6757 6759
+ 771 8
+ 5 6747
= 6761 6762
spec 6754 1 6755
spec 6763 6734 6764
subst 6740 6742 6626 6760 6765
+ 114 6633
+ 1282 6767
+ 129 6635
+ 771 6769
= 6770 6747
= 6769 1
+ 114 61
+ 1 6773
+ 129 1293
+ 5 6775
= 6776 8
spec 3567 61 3568
refl 6774
law 6779
subst 6777 6773 6734 6778 6780
+ 129 8
+ 5 130
= 6782 6783
+ 266 8
+ 5 3690
= 6785 6786
all 6787
spec 34 114 1028
spec 6788 1 6789
spec 6784 61 6790
subst 6772 6774 6735 6781 6791
refl 6768
law 6793
subst 6771 6767 6735 6792 6794
+ 6731 1
+ 771 130
= 6796 6797
+ 1610 5
+ 6799 1
= 6800 6750
all 6801
spec 23 1282 1028
spec 6802 114 6803
spec 6798 6633 6804
subst 6733 6768 6736 6795 6805
subst 6733 6736 6626 6766 6806
+ 6624 6551
+ 6731 6570
= 6809 6796
= 6570 1
= 6570 56
subst 6812 6 4929 4947 6575
subst 6811 6642 6633 6706 6813
refl 6808
law 6815
subst 6810 6551 6633 6814 6816
= 6598 6584
= 6597 1
= 6597 588
subst 6820 6 4929 4947 6615
subst 6819 6643 6624 6684 6821
refl 6581
law 6823
subst 6818 6518 6624 6822 6824
subst 6599 6808 6730 6817 6825
subst 6599 6730 6626 6807 6826
subst 6599 6626 6600 6729 6827
subst 6599 6600 6582 6623 6828
mp 6583 6596 6829
mp 6552 6580 6830
mp 5701 1028 6831
intro 6832
gen 6833
mp 118 1028 6834
intro 6835
dne 6836
intro 6837
intro 6838
gen 6839
gen 6840
gen 6841
mp 229 6550 6842
intro 6843
+ 5 195
= 6845 0
= 195 0
imp 6846 6847
imp 219 6848
all 6849
= 4991 0
imp 6851 3069
ind 219
mp 6852 6853 3085
= 9 0
nz 8
law 6856
s 18
= 6858 1
+ 17 6
= 1 6860
addS 5 1
law 6862
refl 6845
law 6864
subst 6861 6845 9 6863 6865
subst 6859 6845 0 1028 6866
mp 6855 6857 6867
intro 6868
dne 6869
intro 6870
intro 6871
gen 6872
mp 6850 6854 6873
gen 6874
mp 221 6844 6875
intro 6876
= 171 17
imp 6878 86
all 6879
imp 6880 86
spec 183 5 1028
spec 4974 1 4975
spec 2172 5 6883
imp 311 2170
imp 123 6885
spec 212 5 1028
spec 6886 1 6887
mp 110 6888 1028
mp 189 6889 1028
mp 188 6884 6890
mp 206 6891 1028
mp 6881 6882 6892
intro 6893
dne 6894
intro 6895
intro 6896
gen 6897
gen 6898
mp 217 6877 6899
intro 6900
mp 194 6420 1028
= 265 114
imp 6903 86
all 6904
imp 6905 86
spec 6904 1 1028
+ 264 5
= 6908 1
= 1 135
refl 137
law 6911
subst 6910 137 17 1028 6912
subst 449 17 137 6913 4444
= 6908 130
+ 51 3983
+ 114 195
+ 129 6
= 1 6918
= 6918 1
+ 114 250
+ 129 4929
= 6922 1
+ 51 115
+ 51 4329
= 6925 250
refl 6924
law 6927
subst 6926 115 3983 6725 6928
+ 129 250
+ 51 130
= 6930 6931
spec 6788 51 6789
spec 6932 1 6933
subst 6923 6924 6916 6929 6934
= 6918 130
refl 6917
law 6937
subst 6936 195 250 5003 6938
subst 6920 6921 6916 6935 6939
subst 6919 6917 6916 6940 6938
+ 51 114
+ 6942 1
+ 51 129
+ 6944 5
= 6945 1
+ 6944 1
= 6947 6931
+ 4929 1
+ 51 8
= 6949 6950
all 6951
spec 23 51 1028
spec 6952 114 6953
spec 6948 1 6954
subst 6946 6924 6916 6929 6955
= 6908 13
= 264 1
spec 3567 51 3568
= 1 4908
= 4908 1
s 2559
s 6554
= 6963 195
refl 6962
law 6965
subst 6964 2559 114 2561 6966
addS 114 0
law 6968
subst 6961 6962 287 6967 6969
refl 4895
law 6971
subst 6960 4895 287 6970 6972
subst 6958 4895 6942 6959 6973
refl 288
law 6975
subst 6957 287 6942 6974 6976
subst 6909 6943 6916 6956 6977
subst 6909 6916 6917 6941 6978
subst 6915 195 5 5133 6979
subst 6909 137 17 6914 6980
mp 2163 6907 6981
intro 6982
mp 6906 1028 6983
intro 6984
gen 6985
mp 198 6902 6986
intro 6987
dne 6988
mp 2166 1028 6989
intro 6990
= 114 115
= 1 2559
add0 17
law 6994
refl 4935
law 6996
subst 6993 4935 17 6995 6997
subst 6992 0 1 3093 6998
subst 2811 25 5 1028 6999
mp 37 1028 7000
intro 7001
dne 7002
mp 2166 1028 7003
intro 7004
mp 194 6991 7005
intro 7006
dne 7007
mp 2166 1028 7008
intro 7009
gen 7010
mp 109 1028 7011
intro 7012
dne 7013
intro 7014
intro 7015
gen 7016
gen 7017
mp 213 6901 7018
intro 7019
imp 188 86
= 8 170
imp 7022 86
all 7023
imp 7024 86
imp 7021 7025
all 7026
imp 208 7027
all 7028
imp 104 86
imp 7030 400
all 7031
ind 208
mp 104 1028 3023
intro 7034
dne 7035
intro 7036
gen 7037
mp 7032 7033 7038
= 8 264
imp 7040 86
all 7041
imp 7042 86
spec 177 1 1028
spec 176 17 7044
spec 6513 1 1028
imp 2160 5818
spec 177 17 1028
spec 7047 1 7048
mp 123 7049 1028
subst 4971 195 5 5133 7050
mp 2166 1028 7051
intro 7052
mp 4703 7046 7053
mp 4707 7045 7054
subst 7043 195 5 5133 7055
mp 2061 1028 7056
intro 7057
gen 7058
mp 198 6902 7059
intro 7060
dne 7061
mp 7025 1028 7062
intro 7063
= 8 287
imp 7065 86
all 7066
imp 7067 86
spec 104 6 1028
subst 7068 0 1 3093 7069
mp 7025 1028 7070
intro 7071
mp 194 7064 7072
intro 7073
dne 7074
intro 7075
gen 7076
intro 7077
gen 7078
mp 7029 7039 7079
mp 209 7020 7080
intro 7081
imp 6847 86
= 6 195
imp 7084 86
all 7085
imp 7086 86
imp 7083 7087
imp 200 7088
all 7089
imp 3069 86
= 0 195
imp 7092 86
all 7093
imp 7094 86
imp 7091 7095
ind 200
mp 3069 1028 2198
intro 7098
dne 7099
intro 7100
mp 7096 7097 7101
= 195 195
spec 7085 1 1028
refl 195
law 7105
mp 7103 7104 7106
intro 7107
intro 7108
intro 7109
gen 7110
mp 7090 7102 7111
mp 201 7082 7112
intro 7113
mp 188 6884 1028
spec 112 1 1028
spec 111 5 7116
subst 468 5 1 1028 1851
mp 2108 7117 7118
mp 206 7115 7119
mp 6881 6882 7120
intro 7121
intro 7122
gen 7123
gen 7124
mp 192 7114 7125
intro 7126
nz 1
law 7128
= 6845 3483
+ 1 6
= 7131 4991
= 6 0
imp 7132 7133
+ 1 170
= 7135 13
= 170 5
imp 7136 7137
all 7138
spec 46 195 1028
spec 7139 0 7140
spec 7134 5 7141
= 6860 1
+ 170 5
= 7144 1
= 1 4935
refl 3483
law 7147
subst 7146 3483 5 3485 7148
subst 7145 5 3483 7149 1028
+ 51 13
= 1 7144
+ 6630 5
= 7153 1
+ 51 18
= 7155 250
refl 6950
law 7157
subst 7156 8 13 4423 7158
+ 6630 1
+ 51 25
= 7160 7161
spec 6952 5 6953
spec 7162 1 7163
subst 7154 6950 7151 7159 7164
= 7144 13
refl 7
law 7167
subst 7166 6 4929 4947 7168
subst 7145 6949 7151 7165 7169
subst 7152 7 7151 7170 7168
+ 5 250
+ 17 4929
= 7173 1
+ 17 250
= 7175 7161
+ 114 8
+ 5 115
= 7177 7178
all 7179
spec 34 5 1028
spec 7180 51 7181
spec 7176 1 7182
subst 7174 6950 7151 7159 7183
= 6860 25
subst 7185 195 250 5003 6865
subst 7143 7172 7151 7184 7186
subst 7143 7151 7 7171 7187
subst 7143 7 3483 7150 7188
mp 7130 7142 7189
mp 6847 7129 7190
mp 86 1028 7191
intro 7192
gen 7193
mp 181 1028 7194
intro 7195
dne 7196
intro 7197
gen 7198
mp 184 7127 7199
intro 7200
spec 4959 1 1028
+ 287 5
= 7203 195
= 1 137
refl 25
law 7206
subst 7205 25 5 1028 7207
subst 468 5 25 7208 1851
= 7203 1
+ 51 42
s 25
s 137
= 1 7213
= 7213 1
+ 42 51
+ 3948 51
= 7217 1
+ 1 6630
= 7172 6950
spec 34 1 1028
spec 33 51 7221
spec 7220 17 7222
+ 1 4867
+ 5 4895
= 7225 8
spec 3984 51 3985
refl 7224
law 7228
subst 7226 4867 6630 7227 7229
+ 3948 1
= 7231 7178
spec 22 17 6639
spec 7232 51 7233
subst 7218 7224 7219 7230 7234
subst 7218 7219 7211 7223 7235
s 42
= 1 7217
+ 42 0
s 7239
+ 3948 0
s 7241
= 7242 195
add0 42
law 7244
refl 7240
law 7246
subst 7243 7239 42 7245 7247
addS 42 0
law 7249
subst 7218 7240 7237 7248 7250
refl 7216
law 7252
subst 7238 7216 7237 7251 7253
= 7213 195
refl 7212
law 7256
subst 7255 25 42 3986 7257
subst 7215 7237 7216 7254 7258
subst 7215 7216 7211 7236 7259
subst 7214 7212 7211 7260 7257
+ 6942 5
= 7262 1
+ 51 137
= 7264 250
refl 7161
law 7266
subst 7265 25 42 3986 7267
= 6943 6924
spec 6952 17 6953
spec 7269 1 7270
subst 7263 7161 7211 7268 7271
= 7203 13
= 287 1
= 1 4895
= 4895 1
= 6962 195
refl 4936
law 7278
subst 7277 4935 17 6995 7279
addS 17 0
law 7281
subst 7276 4936 170 7280 7282
refl 4867
law 7284
subst 7275 4867 170 7283 7285
subst 7274 4867 6630 7227 7286
refl 171
law 7288
subst 7273 170 6630 7287 7289
subst 7210 7160 7211 7272 7290
subst 7210 7211 7212 7261 7291
subst 7204 25 5 7209 7292
mp 172 7202 7293
intro 7294
mp 4961 1028 7295
intro 7296
gen 7297
mp 109 1028 7298
intro 7299
dne 7300
intro 7301
gen 7302
gen 7303
mp 178 7201 7304
intro 7305
spec 132 1 1028
+ 115 5
= 7308 18
= 4461 115
= 4329 114
imp 7310 7311
+ 266 17
+ 7313 1
= 7314 8
= 7313 5
imp 7315 7316
all 7317
spec 40 115 1028
spec 7318 17 7319
spec 7312 5 7320
+ 4329 17
= 7322 1
+ 1 3948
+ 135 5
= 1 7325
= 7325 1
+ 4248 5
= 7328 1
+ 5 3983
spec 7180 1 7181
spec 32 114 7331
+ 17 4329
= 7333 25
refl 7178
law 7335
subst 7334 115 3983 6725 7336
+ 4248 1
+ 17 130
= 7338 7339
= 161 7177
all 7341
spec 23 5 1028
spec 7342 114 7343
spec 7340 1 7344
subst 7329 7178 7330 7337 7345
subst 7329 7330 7324 7332 7346
= 7325 13
refl 161
law 7349
subst 7348 137 3948 4273 7350
subst 7327 7231 7324 7347 7351
subst 7326 161 7324 7352 7350
+ 3983 5
+ 6629 17
= 7355 1
+ 1 137
+ 5 135
= 7358 8
refl 7357
law 7360
subst 7359 137 3948 4273 7361
+ 6629 1
= 7363 6783
spec 22 114 6639
spec 7364 5 7365
subst 7356 7357 7324 7362 7366
= 7322 42
refl 7308
law 7369
subst 7368 115 3983 6725 7370
subst 7323 7354 7324 7367 7371
subst 7323 7324 161 7353 7372
subst 7323 161 18 1028 7373
mp 7309 7321 7374
mp 116 7307 7375
intro 7376
mp 134 1028 7377
intro 7378
gen 7379
mp 164 1028 7380
intro 7381
dne 7382
intro 7383
gen 7384
gen 7385
gen 7386
mp 169 7306 7387
intro 7388
= 5507 148
imp 7390 86
all 7391
imp 7392 86
* 752 129
+ 7394 1
= 7395 5506
imp 7396 86
all 7397
imp 7398 86
+ 1282 588
+ 5506 7400
= 7401 148
spec 7397 7400 1028
+ 771 61
+ 7394 7404
= 7405 1163
+ 752 17
= 1 7407
refl 4472
law 7409
subst 7408 4472 129 1028 7410
subst 2626 129 4472 7411 5976
* 7407 5
+ 771 7413
+ 7394 7414
* 7407 1
= 7415 7416
= 1 4329
refl 115
law 7419
subst 7418 115 17 1028 7420
subst 449 17 115 7421 4444
= 7415 1
+ 1282 1610
+ 1220 7424
+ 61 7425
* 4472 115
* 7407 4329
= 1 7428
= 7428 1
+ 5 266
* 7431 3983
+ 17 752
* 7433 6629
= 7434 1
+ 61 1282
+ 1220 1610
+ 7436 7437
+ 1293 771
+ 921 1620
+ 7439 7440
= 7441 1
+ 1282 7437
+ 61 7443
+ 771 7440
+ 1293 7445
= 7446 6563
+ 921 1
+ 771 7448
+ 921 6747
= 7449 7450
spec 6754 1220 6755
spec 7451 1610 7452
refl 7444
law 7454
subst 7447 7443 7425 7453 7455
+ 7439 1
= 7457 6748
+ 776 5
+ 7459 1
+ 776 8
= 7460 7461
all 7462
spec 23 61 1028
spec 7463 1282 7464
spec 7458 7437 7465
subst 7442 7444 7426 7456 7466
* 5 3983
* 266 3983
+ 7468 7469
* 17 6629
* 752 6629
+ 7471 7472
= 7473 1
+ 7436 7469
+ 7439 7472
= 7476 7457
= 7472 1
+ 556 5506
+ 1450 7394
= 7480 1
+ 1220 5506
+ 921 7394
= 7483 7448
= 860 3585
spec 63 266 1028
spec 7485 114 7486
refl 7482
law 7488
subst 7484 5506 1610 7487 7489
+ 1 7394
= 7480 7491
spec 7485 1 7486
refl 7479
law 7494
subst 7492 556 1220 7493 7495
subst 7481 7482 7437 7490 7496
* 752 8
+ 1450 860
= 7498 7499
spec 4762 1 4763
spec 7500 114 7501
subst 7478 7479 7437 7497 7502
refl 7475
law 7504
subst 7477 7469 7437 7503 7505
+ 1 7472
= 7473 7507
= 7471 1
+ 56 1282
+ 66 771
+ 1 771
= 7511 7512
refl 7510
law 7514
subst 7513 56 61 1306 7515
* 114 8
+ 150 377
= 7517 7518
all 7519
spec 71 5 1028
spec 7520 1 7521
spec 69 114 7522
subst 7509 7510 7436 7516 7523
refl 7470
law 7525
subst 7508 7468 7436 7524 7526
subst 7474 7475 7438 7506 7527
* 7433 1
+ 67 860
= 7529 7530
* 137 1
+ 377 56
= 7532 7533
all 7534
spec 77 5 1028
spec 7535 266 7536
spec 7531 3983 7537
subst 7435 7470 7438 7528 7538
subst 7435 7438 7426 7467 7539
* 7431 115
* 7433 4329
= 7542 7529
refl 7541
law 7544
subst 7543 115 3983 6725 7545
* 1 4329
= 7428 7547
spec 4053 5 4054
refl 7427
law 7550
subst 7548 4472 7431 7549 7551
subst 7430 7541 7432 7546 7552
subst 7430 7432 7426 7540 7553
subst 7429 7427 7426 7554 7551
+ 1220 1282
+ 61 7556
+ 1610 7557
+ 921 771
+ 1293 7559
+ 1620 7560
= 7561 1
+ 1610 7556
+ 61 7563
+ 1620 7559
+ 1293 7565
= 7566 6563
= 7565 1
+ 1610 1282
+ 1220 7569
+ 1620 771
+ 921 7571
= 7572 7448
+ 1620 1
+ 1 1620
= 7574 7575
spec 15 1610 1028
spec 7576 1282 7577
refl 7570
law 7579
subst 7573 7569 7424 7578 7580
+ 1620 7448
+ 921 7574
= 7582 7583
+ 1724 8
+ 1724 1
+ 5 7586
= 7585 7587
all 7588
spec 34 1610 1028
spec 7589 1220 7590
spec 7584 1282 7591
subst 7568 7570 7425 7581 7592
refl 7564
law 7594
subst 7567 7563 7425 7593 7595
+ 1620 6563
+ 1293 7574
= 7597 7598
spec 7589 61 7590
spec 7599 7556 7600
subst 7562 7564 7426 7596 7601
* 4472 1
+ 1282 7603
+ 1610 7604
+ 1620 7414
= 7606 7574
= 7414 1
+ 61 1220
+ 1282 7609
+ 1293 921
+ 771 7611
= 7612 1
+ 1282 1220
+ 61 7614
+ 771 921
+ 1293 7616
= 7617 6563
= 6747 7512
spec 15 1282 1028
spec 7619 1220 7620
refl 7615
law 7622
subst 7618 7614 7556 7621 7623
spec 6749 1220 6756
subst 7613 7615 7557 7624 7625
= 7414 6747
= 7413 1
* 7431 1
* 7433 5
= 7630 1
+ 56 556
+ 66 1450
= 7633 1
+ 61 556
+ 1293 1450
= 7636 6563
refl 7635
law 7638
subst 7637 556 1220 7493 7639
= 7633 4731
refl 7632
law 7642
subst 7641 56 61 1306 7643
subst 7634 7635 7609 7640 7644
spec 7531 1 7537
subst 7631 7632 7609 7645 7646
= 7413 61
refl 7603
law 7649
subst 7648 4472 7431 7549 7650
subst 7628 7629 7609 7647 7651
refl 7604
law 7653
subst 7627 7603 7609 7652 7654
subst 7608 7610 7557 7626 7655
refl 7605
law 7657
subst 7607 7604 7557 7656 7658
+ 1 7414
= 7415 7660
+ 5506 7604
refl 7662
law 7663
subst 7661 5506 1610 7487 7664
subst 7423 7605 7558 7659 7665
subst 7423 7558 7426 7602 7666
subst 7423 7426 7427 7555 7667
subst 7417 115 17 7422 7668
subst 7406 4472 129 7412 7669
mp 7402 7403 7670
intro 7671
mp 7399 1028 7672
intro 7673
gen 7674
mp 118 1028 7675
intro 7676
dne 7677
mp 7393 1028 7678
intro 7679
gen 7680
mp 133 1028 7681
intro 7682
dne 7683
intro 7684
intro 7685
gen 7686
gen 7687
gen 7688
gen 7689
mp 160 7389 7690
intro 7691
+ 266 114
+ 7693 1
= 7694 135
imp 7695 86
all 7696
imp 7697 86
+ 752 129
+ 7699 1
= 7700 7693
imp 7701 86
all 7702
imp 7703 86
+ 7693 8
= 7705 135
spec 7702 8 1028
+ 7699 18
= 7708 3983
+ 7407 1
= 7708 7710
= 7708 1
+ 114 266
+ 5 7713
+ 1 7714
+ 4472 115
+ 7407 4329
= 1 7717
= 7717 1
+ 7431 3983
+ 7433 6629
= 7721 1
+ 1 7713
+ 5 7723
spec 32 7713 7331
+ 266 3983
+ 5 7726
+ 752 6629
+ 17 7728
= 7729 25
= 7728 1
+ 1 7693
+ 5 7699
= 7733 8
spec 4053 114 4054
refl 7732
law 7736
subst 7734 7693 7713 7735 7737
+ 832 8
+ 5 4182
= 7739 7740
all 7741
spec 34 266 1028
spec 7742 1 7743
spec 3939 114 7744
subst 7731 7732 7723 7738 7745
refl 7727
law 7747
subst 7730 7726 7723 7746 7748
+ 7433 1
+ 17 3937
= 7750 7751
spec 7342 266 7343
spec 7752 3983 7753
subst 7722 7727 7724 7749 7754
subst 7722 7724 7715 7725 7755
+ 7431 115
+ 7433 4329
= 7758 7750
refl 7757
law 7760
subst 7759 115 3983 6725 7761
+ 1 4329
= 7717 7763
refl 7716
law 7765
subst 7764 4472 7431 7549 7766
subst 7719 7757 7720 7762 7767
subst 7719 7720 7715 7756 7768
subst 7718 7716 7715 7769 7766
+ 7713 13
+ 129 752
+ 7772 4401
= 7773 1
+ 1 7431
+ 114 7775
+ 5 7433
+ 129 7777
= 7778 1
+ 114 7431
+ 1 7780
+ 129 7433
+ 5 7782
= 7783 8
+ 129 25
= 7785 7339
spec 6788 5 6789
spec 7786 266 7787
refl 7781
law 7789
subst 7784 7780 7714 7788 7790
spec 6784 7431 6790
subst 7779 7781 7715 7791 7792
+ 266 13
+ 114 7794
+ 752 4401
+ 129 7796
= 7797 130
= 7796 1
+ 1 4472
+ 5 7407
= 7801 8
refl 7800
law 7803
subst 7802 4472 7431 7549 7804
spec 3939 5 7744
subst 7799 7800 7775 7805 7806
refl 7795
law 7808
subst 7798 7794 7775 7807 7809
+ 7772 1
+ 129 3937
= 7811 7812
= 4473 6785
all 7814
spec 23 114 1028
spec 7815 266 7816
spec 7813 13 7817
subst 7774 7795 7776 7810 7818
subst 7774 7776 7715 7793 7819
+ 7713 8
+ 7772 18
= 7822 7811
refl 7821
law 7824
subst 7823 8 13 4423 7825
+ 1 18
= 7708 7827
refl 7705
law 7829
subst 7828 7693 7713 7735 7830
subst 7712 7821 7771 7826 7831
subst 7712 7771 7715 7820 7832
subst 7712 7715 7716 7770 7833
subst 7711 115 17 7422 7834
subst 7709 4472 129 7412 7835
mp 7706 7707 7836
intro 7837
mp 7704 1028 7838
intro 7839
gen 7840
mp 118 1028 7841
intro 7842
dne 7843
mp 7698 1028 7844
intro 7845
gen 7846
mp 133 1028 7847
intro 7848
dne 7849
intro 7850
intro 7851
gen 7852
gen 7853
gen 7854
gen 7855
mp 147 7692 7856
intro 7857
= 6782 17
spec 5836 8 1028
+ 266 18
= 7861 1
= 7861 13
= 1 7313
refl 4329
law 7865
subst 7864 4329 114 1028 7866
subst 2482 114 4329 7867 5651
+ 1 6629
+ 7313 5
= 1 7870
= 7870 1
+ 17 266
+ 7873 5
= 7874 1
+ 5 3566
spec 32 129 7331
+ 17 4472
= 7878 25
spec 3692 1 3693
refl 6783
law 7881
subst 7879 130 3566 7880 7882
+ 7873 1
+ 17 3690
= 7884 7885
spec 7342 129 7343
spec 7886 1 7887
subst 7875 6783 7876 7883 7888
subst 7875 7876 7869 7877 7889
= 7870 13
spec 3692 5 3693
refl 4461
law 7893
subst 7891 4329 6629 7892 7894
subst 7872 7363 7869 7890 7895
subst 7871 4461 7869 7896 7894
+ 129 13
+ 266 4401
= 7899 1
+ 5 7313
= 7901 8
refl 7763
law 7903
subst 7902 4329 6629 7892 7904
spec 3940 1 3941
spec 6787 5 7906
subst 7900 7763 7869 7905 7907
= 7861 3690
refl 6782
law 7910
subst 7909 8 13 4423 7911
subst 7862 7898 7869 7908 7912
subst 7862 7869 4461 7897 7913
subst 7863 4329 114 7868 7914
subst 7862 115 17 7422 7915
mp 7859 7860 7916
intro 7917
mp 5838 1028 7918
intro 7919
gen 7920
mp 118 1028 7921
intro 7922
dne 7923
mp 4881 1028 7924
intro 7925
gen 7926
mp 118 1028 7927
intro 7928
dne 7929
intro 7930
intro 7931
gen 7932
gen 7933
gen 7934
mp 128 7858 7935
intro 7936
= 3483 1
spec 108 0 1028
= 4935 1
subst 7940 5 1 1028 3485
mp 7938 7939 7941
intro 7942
intro 7943
gen 7944
gen 7945
mp 113 7937 7946
intro 7947
spec 102 1 1028
mp 3 7949 2762
intro 7950
gen 7951
mp 105 7948 7952
intro 7953
= 4991 1
spec 97 0 1028
mp 7955 7956 4995
intro 7957
gen 7958
mp 100 7954 7959
intro 7960
* 1 0
= 7962 0
spec 92 0 1028
mul0 1
law 7965
mp 7963 7964 7966
intro 7967
gen 7968
mp 95 7961 7969
intro 7970
spec 87 51 1028
mp 53 7972 6696
intro 7973
gen 7974
mp 90 7971 7975
intro 7976
* 66 195
* 17 223
= 7978 7979
imp 81 7980
all 7981
* 56 0
* 5 7962
= 7983 7984
ind 81
* 66 0
= 7987 1
= 2548 67
= 1 3071
refl 7962
law 7991
subst 7990 7962 0 7966 7992
refl 3071
law 7994
subst 7989 0 7962 7993 7995
= 1 2548
mul0 5
law 7998
subst 7997 3071 0 7999 7995
subst 2189 3071 7984 7996 8000
mul0 56
law 8002
subst 7988 0 7984 8001 8003
mp 7985 7986 8004
* 235 6
= 8006 1
+ 79 66
* 235 5
+ 8009 235
= 8010 1
+ 80 66
* 114 66
+ 8013 235
= 8014 1
+ 56 5
* 17 8016
+ 66 17
* 114 8018
= 8019 377
= 1 6603
mulS 5 1
law 8022
refl 223
law 8024
subst 8021 223 8016 8023 8025
refl 8017
law 8027
subst 8020 8016 223 8026 8028
= 1 8019
* 114 367
+ 8013 377
= 8031 8032
* 129 8
+ 303 588
= 8034 8035
all 8036
spec 71 17 1028
spec 8037 56 8038
spec 8033 5 8039
subst 8030 8017 8012 8040 8028
subst 8015 8017 7979 8029 8041
+ 1 235
= 8010 8043
refl 8008
law 8045
subst 8044 79 80 1028 8046
subst 8011 8012 7979 8042 8047
mulS 66 1
law 8049
subst 8007 8008 7979 8048 8050
intro 8051
gen 8052
mp 7982 8005 8053
gen 8054
gen 8055
mp 84 7977 8056
intro 8057
* 4433 5
= 8059 1
* 1 18
* 5 4433
= 8062 1
+ 1161 61
+ 1282 1293
= 8065 1
+ 67 61
+ 150 1293
= 8068 345
spec 63 1 1028
spec 62 5 8070
refl 8067
law 8072
subst 8069 61 56 8071 8073
= 8065 6694
spec 62 17 8070
refl 8064
law 8077
subst 8075 1161 67 8076 8078
subst 8066 8067 74 8074 8079
* 5 115
+ 1282 56
= 8081 8082
spec 70 17 6703
spec 8083 5 8084
subst 8063 8064 74 8080 8085
* 4433 1
* 1 4433
= 8087 8088
spec 63 18 1028
spec 8089 1 8090
subst 8060 8061 74 8086 8091
gen 8092
gen 8093
gen 8094
mp 78 8058 8095
intro 8096
* 17 6845
+ 66 222
= 8098 8099
imp 69 8100
all 8101
* 5 4991
+ 56 3071
= 8103 8104
ind 69
* 17 3483
= 8107 1
= 66 1
+ 56 0
+ 66 0
= 8111 367
refl 8110
law 8113
subst 8112 0 3071 8000 8114
= 1 8111
add0 56
law 8117
subst 8116 8110 56 8118 8114
subst 8109 8110 8104 8115 8119
= 8107 67
refl 8103
law 8122
subst 8121 4991 1 4995 8123
subst 8108 56 8104 8120 8124
mp 8105 8106 8125
* 114 6860
= 8127 1
* 17 9
* 114 6858
= 8130 1
+ 65 17
* 114 18
+ 8133 114
= 8134 1
+ 68 17
+ 235 150
+ 8137 114
= 8138 1
+ 67 17
+ 66 8140
+ 150 114
+ 235 8142
= 8143 332
mulS 17 1
law 8145
subst 6519 222 8140 8146 6521
refl 8141
law 8148
subst 8144 8140 222 8147 8149
+ 8137 1
+ 235 345
= 8151 8152
+ 2818 1
+ 293 8
= 8154 8155
all 8156
spec 23 66 1028
spec 8157 67 8158
spec 8153 17 8159
subst 8139 8141 8099 8150 8160
= 8134 3983
refl 8132
law 8163
subst 8162 65 68 1028 8164
subst 8135 8136 8099 8161 8165
mulS 17 8
law 8167
subst 8131 8132 8099 8166 8168
= 8127 377
refl 8098
law 8171
subst 8170 6845 9 6863 8172
subst 8128 8129 8099 8169 8173
intro 8174
gen 8175
mp 8102 8126 8176
gen 8177
gen 8178
mp 72 8097 8179
intro 8180
* 195 5
= 223 8182
imp 62 8183
all 8184
= 7962 48
ind 62
= 3071 1
subst 8188 0 48 5655 7966
mp 8186 8187 8189
= 6603 1
= 8018 1
+ 61 5
* 6 17
= 1 8194
spec 59 1 1028
spec 58 5 8196
refl 8182
law 8198
subst 8195 8182 8193 8197 8199
= 8018 42
refl 8016
law 8202
subst 8201 56 61 1028 8203
subst 8192 8193 8182 8200 8204
subst 8191 8016 8182 8205 8023
intro 8206
gen 8207
mp 8185 8190 8208
gen 8209
mp 64 8181 8210
intro 8211
* 6 195
+ 223 195
= 8213 8214
imp 58 8215
all 8216
+ 7962 0
= 5269 8218
ind 58
= 5273 1
+ 3071 0
= 1 8222
add0 7962
law 8224
refl 8218
law 8226
subst 8223 8218 7962 8225 8227
subst 2189 7962 8218 8228 7993
subst 8221 0 8218 8229 5277
mp 8219 8220 8230
* 170 6
= 8232 1
+ 5864 170
= 8234 1
+ 57 6
+ 66 5
+ 8237 170
= 8238 1
+ 57 5
s 8240
+ 8237 17
s 8242
= 8243 1
+ 8016 1
s 8245
+ 8018 5
s 8247
= 8248 1
+ 8016 195
+ 8018 6
= 8251 7131
refl 8250
law 8253
subst 8252 8016 223 8026 8254
= 1 8251
addS 8016 1
law 8257
subst 8256 8250 8246 8258 8254
subst 8249 8250 8214 8255 8259
= 8243 195
+ 8237 1
+ 367 5
= 8262 8263
+ 2753 1
+ 332 5
= 8265 8266
all 8267
spec 29 56 1028
spec 8268 1 8269
spec 8264 5 8270
refl 8241
law 8272
subst 8261 8240 8245 8271 8273
subst 8244 8246 8214 8260 8274
addS 57 5
law 8276
subst 8239 8241 8214 8275 8277
= 8234 7135
subst 8279 55 57 1028 5410
subst 8235 8236 8214 8278 8280
mulS 6 1
law 8282
subst 8233 5408 8214 8281 8283
intro 8284
gen 8285
mp 8217 8231 8286
gen 8287
mp 60 8212 8288
intro 8289
= 6692 1
+ 7962 1
+ 3071 5
= 8293 1
= 8293 13
refl 8292
law 8296
subst 8295 7962 0 7966 8297
subst 8294 2 1 2762 8298
mulS 1 0
law 8300
subst 8291 8292 1 8299 8301
gen 8302
mp 54 8290 8303
intro 8304
* 0 195
= 8306 0
imp 49 8307
all 8308
* 0 0
= 8310 0
ind 49
mul0 0
law 8313
mp 8311 8312 8314
* 0 6
= 8316 1
+ 48 0
+ 1068 0
= 8319 1
add0 48
law 8321
subst 8320 48 0 1028 8322
mulS 0 1
law 8324
subst 8317 8318 0 8323 8325
intro 8326
gen 8327
mp 8309 8315 8328
mp 50 8305 8329
intro 8330
= 115 25
imp 8332 5701
= 130 8
imp 8334 2836
all 8335
spec 40 17 1028
spec 8336 5 8337
spec 8333 1 8338
= 137 1
= 3948 1
spec 14 5 4985
subst 8341 13 8 8342 1028
subst 8340 42 8 8343 3986
mp 36 8339 8344
intro 8345
gen 8346
gen 8347
gen 8348
mp 47 8331 8349
intro 8350
+ 17 195
= 8352 6845
imp 8353 37
imp 38 8354
all 8355
= 3483 4991
imp 8357 106
ind 38
subst 7940 4991 1 4995 1028
subst 310 3483 1 8360 7149
intro 8361
mp 8358 8359 8362
= 7212 9
inj 25 8
law 8365
+ 114 6
= 8367 1
subst 8368 6845 9 6863 1028
= 1 8367
addS 17 1
law 8371
refl 8352
law 8373
subst 8370 8352 7212 8372 8374
subst 7215 8352 9 8369 8375
mp 8364 8366 8376
mp 36 1028 8377
intro 8378
intro 8379
gen 8380
mp 8356 8363 8381
gen 8382
gen 8383
mp 41 8351 8384
intro 8385
+ 114 18
= 8387 1
+ 4433 5
= 8389 1
+ 4401 1
+ 4527 1
+ 17 115
= 8392 8393
spec 7342 17 7343
spec 8394 1 8395
= 8389 13
spec 3984 5 3985
refl 19
law 8399
subst 8397 18 4401 8398 8400
subst 8390 8391 31 8396 8401
= 1 8389
+ 4433 1
+ 114 25
= 8404 8405
= 4461 6782
all 8407
spec 23 17 1028
spec 8408 5 8409
spec 8406 1 8410
subst 8403 19 20 8411 8400
subst 8388 19 31 8402 8412
gen 8413
gen 8414
gen 8415
mp 35 8386 8416
intro 8417
+ 17 13
+ 137 17
= 1 8420
spec 8408 1 8409
spec 7341 5 8422
refl 26
law 8424
subst 8421 26 8419 8423 8425
= 8387 115
refl 20
law 8428
subst 8427 8 13 4423 8429
subst 8388 8419 26 8426 8430
subst 8390 20 26 8431 8411
gen 8432
gen 8433
gen 8434
mp 30 8418 8435
intro 8436
+ 18 195
+ 17 6845
= 8438 8439
imp 21 8440
all 8441
+ 8 0
+ 5 4991
= 8443 8444
ind 21
+ 18 0
= 8447 1
= 18 25
= 1 3483
refl 4991
law 8451
subst 8450 4991 1 4995 8452
refl 8
law 8454
subst 8449 1 4991 8453 8455
add0 8
law 8457
subst 8448 8 8444 8456 8458
mp 8445 8446 8459
+ 4433 6
= 8461 1
s 19
s 8389
= 8464 1
s 20
s 8387
= 8467 1
+ 17 9
+ 114 6858
= 8470 115
refl 8469
law 8472
subst 8471 9 6845 6866 8473
= 1 8470
addS 17 8
law 8476
subst 8475 8469 8466 8477 8473
subst 8468 8469 8439 8474 8478
= 8464 195
refl 8463
law 8481
subst 8480 19 20 1028 8482
subst 8465 8466 8439 8479 8483
addS 18 1
law 8485
subst 8462 8463 8439 8484 8486
intro 8487
gen 8488
mp 8442 8460 8489
gen 8490
gen 8491
mp 24 8437 8492
intro 8493
+ 195 5
= 6845 8495
imp 14 8496
all 8497
= 4991 2
ind 14
= 1 4462
refl 2
law 8502
subst 8501 2 1 2762 8503
subst 7938 1 2 8504 4995
mp 8499 8500 8505
s 13
+ 6 17
= 1 8508
spec 11 1 1028
spec 10 5 8510
refl 8495
law 8512
subst 8509 8495 8507 8511 8513
= 6858 195
refl 9
law 8516
subst 8515 8 13 1028 8517
subst 6859 8507 8495 8514 8518
subst 7143 9 8495 8519 6863
intro 8520
gen 8521
mp 8498 8506 8522
gen 8523
mp 16 8494 8524
intro 8525
+ 6 195
s 6845
= 8527 8528
imp 10 8529
all 8530
+ 195 0
= 8532 4992
ind 10
+ 6 0
= 8535 1
subst 7084 1 4991 8453 7106
add0 195
law 8538
subst 8536 195 4992 8537 8539
mp 8533 8534 8540
+ 170 6
= 8542 1
s 7
s 7144
= 8545 1
s 9
s 6858
= 8548 195
refl 8547
law 8550
subst 8549 9 6845 6866 8551
= 8545 195
refl 8544
law 8554
subst 8553 7 9 1028 8555
subst 8546 8547 8528 8552 8556
addS 6 1
law 8558
subst 8543 8544 8528 8557 8559
intro 8560
gen 8561
mp 8531 8541 8562
gen 8563
mp 12 8526 8564
intro 8565
+ 0 195
= 8567 195
imp 3 8568
all 8569
+ 0 0
= 8571 0
ind 3
add0 0
law 8574
mp 8572 8573 8575
+ 0 6
= 8577 1
s 2
s 4462
= 8580 195
refl 8579
law 8582
subst 8581 2 1 1028 8583
addS 0 1
law 8585
subst 8578 8579 195 8584 8586
intro 8587
gen 8588
mp 8570 8576 8589
mp 4 8566 8590"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = 0) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (∀ n4 : Nat, (((((∀ n5 : Nat, (((n0 * n5) = (n4 * n1)) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n0 * n5) = (n4 * n1)) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 = 0) → False) → (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n0))))) → (∀ n4 : Nat, (((∃ n5 : Nat, ((n0 * n5) = (n4 * n1))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((n0 * n5) = (n4 * n1))))))))))))) :=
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
