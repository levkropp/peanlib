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
v n2
v n4
= 6 7
bot
imp 8 9
imp 5 10
imp 11 9
imp 2 12
s 1
v n0
+ 14 15
v n7
= 16 17
imp 18 9
all 19
imp 20 9
= 6 1
= 7 1
imp 2 5
s 7
+ 25 15
= 26 17
imp 27 9
all 28
imp 29 9
* 17 15
+ 31 7
= 32 0
imp 33 9
all 34
imp 35 9
imp 36 9
imp 30 37
imp 38 9
imp 21 39
imp 40 9
imp 24 41
imp 42 9
imp 23 43
imp 23 9
v n8
= 46 1
v n1
= 48 0
imp 47 49
v n9
= 16 51
imp 52 9
all 53
imp 54 9
s 6
+ 56 15
= 57 51
imp 58 9
all 59
imp 60 9
* 51 15
+ 62 6
= 63 17
imp 64 9
all 65
imp 66 9
imp 67 9
imp 61 68
imp 69 9
imp 55 70
imp 71 9
imp 50 72
imp 73 9
+ 6 15
= 75 51
imp 76 9
all 77
imp 78 9
+ 48 15
= 80 46
imp 79 81
+ 51 15
= 83 6
imp 84 9
all 85
imp 86 9
= 15 1
imp 87 88
imp 89 9
imp 82 90
imp 91 9
= 4 15
imp 47 93
s 0
+ 95 15
= 96 51
imp 97 9
all 98
imp 99 9
+ 62 0
= 101 48
imp 102 9
all 103
imp 104 9
imp 105 9
imp 100 106
imp 107 9
imp 55 108
imp 109 9
imp 94 110
imp 111 9
imp 92 112
imp 74 113
all 114
all 115
imp 45 116
imp 117 9
imp 44 118
imp 119 9
imp 120 9
imp 22 121
imp 122 9
imp 21 123
imp 124 9
imp 13 125
imp 126 9
= 48 4
= 15 7
imp 129 9
imp 128 130
imp 131 9
imp 2 132
imp 2 128
= 57 17
imp 135 9
all 136
imp 137 9
+ 31 6
= 139 0
imp 140 9
all 141
imp 142 9
imp 143 9
imp 138 144
imp 145 9
imp 21 146
imp 147 9
imp 134 148
imp 149 9
imp 23 150
= 3 15
imp 47 152
= 26 51
imp 154 9
all 155
imp 156 9
+ 62 7
= 158 48
imp 159 9
all 160
imp 161 9
imp 162 9
imp 157 163
imp 164 9
imp 55 165
imp 166 9
imp 153 167
imp 168 9
imp 92 169
imp 74 170
all 171
all 172
imp 45 173
imp 174 9
imp 151 175
imp 176 9
imp 177 9
imp 88 178
imp 179 9
imp 21 180
imp 181 9
imp 133 182
imp 183 9
= 3 48
= 6 15
imp 186 9
imp 185 187
imp 188 9
imp 184 189
imp 127 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 202 6
imp 209 89
all 210
imp 211 89
all 212
s 107
= 7 214
imp 215 89
all 216
imp 217 89
* 214 1
+ 219 5
= 220 17
imp 221 89
all 222
imp 223 89
imp 224 89
imp 218 225
imp 226 89
imp 227 89
all 228
imp 229 89
all 230
all 231
= 7 107
imp 233 89
all 234
imp 235 89
+ 69 1
= 237 107
imp 238 89
imp 236 239
imp 240 89
imp 241 89
all 242
imp 243 89
imp 244 89
all 245
imp 246 89
imp 206 247
all 248
all 249
= 17 0
= 1 107
imp 251 252
= 202 107
imp 254 89
all 255
imp 256 89
* 107 1
+ 258 5
= 259 122
imp 260 89
all 261
imp 262 89
imp 263 89
imp 236 264
imp 265 89
imp 257 266
imp 267 89
imp 253 268
imp 269 89
imp 241 270
all 271
all 272
all 273
all 274
= 5 0
= 1 17
imp 276 277
= 202 17
imp 279 89
all 280
imp 281 89
= 7 17
imp 283 89
all 284
imp 285 89
+ 70 5
= 287 107
imp 288 89
all 289
imp 290 89
imp 291 89
imp 286 292
imp 293 89
imp 282 294
imp 295 89
imp 278 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
all 302
= 25 107
imp 304 89
all 305
imp 306 89
imp 307 187
imp 112 177
imp 309 89
imp 308 310
imp 311 89
imp 312 89
all 313
imp 314 89
all 315
all 316
imp 186 286
all 318
all 319
s 122
+ 321 1
v n5
s 323
= 322 324
imp 325 89
all 326
imp 327 89
* 321 5
+ 329 107
= 330 323
* 321 1
+ 332 17
= 333 323
imp 334 190
imp 331 335
imp 328 336
all 337
all 338
all 339
all 340
all 341
all 342
+ 214 1
= 344 323
imp 345 89
all 346
imp 347 89
* 122 107
+ 349 17
= 350 323
imp 351 89
imp 348 352
imp 353 89
= 7 323
imp 355 89
all 356
imp 357 89
* 122 5
+ 359 1
= 360 323
imp 361 89
imp 358 362
imp 363 89
= 107 5
= 17 1
imp 366 89
imp 365 367
imp 368 89
imp 364 369
imp 354 370
all 371
all 372
all 373
all 374
all 375
all 376
= 5 107
imp 251 378
= 155 107
imp 380 89
all 381
imp 382 89
+ 258 17
= 384 122
imp 385 89
all 386
imp 387 89
imp 388 89
imp 383 389
imp 390 89
imp 257 391
imp 392 89
imp 379 393
imp 394 89
imp 270 99
imp 395 396
all 397
all 398
all 399
all 400
v n6
= 402 0
imp 403 89
hyp
= 122 0
= 107 323
imp 403 407
v n7
= 202 409
imp 410 89
all 411
imp 412 89
= 322 409
imp 414 89
all 415
imp 416 89
* 409 1
+ 418 122
= 419 402
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 413 426
imp 427 89
imp 408 428
imp 429 89
imp 406 430
imp 406 89
v n8
= 433 0
= 5 402
imp 434 435
v n9
= 202 437
imp 438 89
all 439
imp 440 89
= 155 437
imp 442 89
all 443
imp 444 89
* 437 1
+ 446 17
= 447 409
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
imp 441 454
imp 455 89
imp 436 456
imp 457 89
= 25 437
imp 459 89
all 460
imp 461 89
= 8 433
imp 462 463
+ 437 1
= 465 17
imp 466 89
all 467
imp 468 89
imp 469 177
imp 470 89
imp 464 471
imp 472 89
= 323 1
imp 434 474
s 402
+ 476 1
= 477 437
imp 478 89
all 479
imp 480 89
+ 446 402
= 482 5
imp 483 89
all 484
imp 485 89
imp 486 89
imp 481 487
imp 488 89
imp 441 489
imp 490 89
imp 475 491
imp 492 89
imp 473 493
imp 458 494
all 495
all 496
imp 432 497
imp 498 89
imp 431 499
imp 500 89
imp 501 89
imp 251 502
imp 503 89
= 5 323
imp 403 505
= 155 409
imp 507 89
all 508
imp 509 89
+ 418 17
= 511 402
imp 512 89
all 513
imp 514 89
imp 515 89
imp 510 516
imp 517 89
imp 413 518
imp 519 89
imp 506 520
imp 521 89
imp 406 522
= 107 1
imp 434 524
= 322 437
imp 526 89
all 527
imp 528 89
+ 446 122
= 530 5
imp 531 89
all 532
imp 533 89
imp 534 89
imp 529 535
imp 536 89
imp 441 537
imp 538 89
imp 525 539
imp 540 89
imp 473 541
imp 458 542
all 543
all 544
imp 432 545
imp 546 89
imp 523 547
imp 548 89
imp 549 89
imp 177 550
imp 551 89
= 409 0
= 1 323
imp 553 554
= 202 433
imp 556 89
all 557
imp 558 89
= 7 433
imp 560 89
all 561
imp 562 89
* 433 1
+ 564 5
= 565 402
imp 566 89
all 567
imp 568 89
imp 569 89
imp 563 570
imp 571 89
imp 559 572
imp 573 89
imp 555 574
imp 575 89
imp 576 89
all 577
= 1 402
imp 276 579
= 287 409
imp 581 89
all 582
imp 583 89
imp 584 89
imp 286 585
imp 586 89
imp 282 587
imp 588 89
imp 580 589
imp 590 89
imp 591 89
all 592
imp 593 89
spec 302 122 405
spec 594 402 595
= 122 17
imp 473 89
all 598
v n10
= 25 600
imp 601 89
all 602
imp 603 89
= 8 437
imp 604 605
+ 600 1
= 607 17
imp 608 89
all 609
imp 610 89
imp 611 177
imp 612 89
imp 606 613
imp 614 89
imp 615 89
all 616
imp 617 89
spec 316 409 405
spec 618 1 619
= 323 107
= 437 0
= 402 5
imp 622 623
= 202 600
imp 625 89
all 626
imp 627 89
s 409
+ 629 1
= 630 600
imp 631 89
all 632
imp 633 89
* 600 1
+ 635 409
= 636 17
imp 637 89
all 638
imp 639 89
imp 640 89
imp 634 641
imp 642 89
imp 628 643
imp 644 89
imp 624 645
imp 646 89
= 1 5
imp 622 648
= 7 600
imp 650 89
all 651
imp 652 89
+ 635 5
= 654 17
imp 655 89
all 656
imp 657 89
imp 658 89
imp 653 659
imp 660 89
imp 628 661
imp 662 89
imp 649 663
imp 664 89
= 402 1
imp 665 666
imp 647 667
= 600 0
= 5 17
imp 669 670
v n11
= 202 672
imp 673 89
all 674
imp 675 89
= 155 672
imp 677 89
all 678
imp 679 89
* 672 1
+ 681 17
= 682 107
imp 683 89
all 684
imp 685 89
imp 686 89
imp 680 687
imp 688 89
imp 676 689
imp 690 89
imp 671 691
imp 692 89
imp 669 277
= 7 672
imp 695 89
all 696
imp 697 89
+ 681 5
= 699 107
imp 700 89
all 701
imp 702 89
imp 703 89
imp 698 704
imp 705 89
imp 676 706
imp 707 89
imp 694 708
imp 709 89
imp 710 99
imp 693 711
all 712
spec 400 1 405
spec 399 433 714
spec 713 323 715
spec 668 107 716
= 17 409
imp 622 718
= 344 600
imp 720 89
all 721
imp 722 89
+ 635 107
= 724 433
imp 725 89
all 726
imp 727 89
imp 728 89
imp 723 729
imp 730 89
imp 628 731
imp 732 89
imp 719 733
imp 734 89
= 108 600
imp 736 89
all 737
imp 738 89
imp 739 459
= 607 107
imp 741 89
all 742
imp 743 89
imp 744 177
imp 745 89
imp 740 746
imp 747 89
imp 622 666
= 636 5
imp 750 89
all 751
imp 752 89
imp 753 89
imp 634 754
imp 755 89
imp 628 756
imp 757 89
imp 749 758
imp 759 89
imp 748 760
imp 735 761
= 5 433
imp 669 763
= 682 437
imp 765 89
all 766
imp 767 89
imp 768 89
imp 680 769
imp 770 89
imp 676 771
imp 772 89
imp 764 773
imp 774 89
= 25 672
imp 776 89
all 777
imp 778 89
= 8 600
imp 779 780
+ 672 1
= 782 17
imp 783 89
all 784
imp 785 89
imp 786 177
imp 787 89
imp 781 788
imp 789 89
= 409 1
imp 669 791
s 433
+ 793 1
= 794 672
imp 795 89
all 796
imp 797 89
+ 681 433
= 799 5
imp 800 89
all 801
imp 802 89
imp 803 89
imp 798 804
imp 805 89
imp 676 806
imp 807 89
imp 792 808
imp 809 89
imp 790 810
imp 775 811
all 812
= 323 409
imp 434 814
= 482 433
imp 816 89
all 817
imp 818 89
imp 819 89
imp 481 820
imp 821 89
imp 441 822
imp 823 89
imp 815 824
imp 825 89
imp 403 826
all 813
imp 404 828
imp 829 89
imp 827 830
imp 831 89
imp 832 89
imp 406 833
mp 832 405 405
intro 835
intro 836
mp 834 405 837
intro 838
dne 839
mp 829 405 405
intro 841
intro 842
mp 831 840 843
intro 844
dne 845
mp 404 846 405
spec 813 5 847
spec 762 1 848
mp 458 849 405
mp 473 850 405
mp 493 717 851
= 122 1
imp 622 853
+ 324 1
= 855 600
imp 856 89
all 857
imp 858 89
+ 635 323
= 860 5
imp 861 89
all 862
imp 863 89
imp 864 89
imp 859 865
imp 866 89
imp 628 867
imp 868 89
imp 854 869
imp 870 89
imp 748 871
imp 735 872
imp 669 474
= 477 672
imp 875 89
all 876
imp 877 89
+ 681 402
= 879 5
imp 880 89
all 881
imp 882 89
imp 883 89
imp 878 884
imp 885 89
imp 676 886
imp 887 89
imp 874 888
imp 889 89
imp 790 890
imp 775 891
all 892
= 107 409
imp 434 894
= 530 433
imp 896 89
all 897
imp 898 89
imp 899 89
imp 529 900
imp 901 89
imp 441 902
imp 903 89
imp 895 904
imp 905 89
imp 403 906
all 893
imp 404 908
imp 909 89
imp 907 910
imp 911 89
imp 912 89
imp 251 913
mp 912 405 405
intro 915
intro 916
mp 914 405 917
intro 918
dne 919
mp 909 405 405
intro 921
intro 922
mp 911 920 923
intro 924
dne 925
mp 404 926 405
spec 893 5 927
spec 873 1 928
mp 458 929 405
mp 473 930 405
mp 541 852 931
mp 621 405 932
intro 933
gen 934
mp 599 620 935
intro 936
dne 937
mp 597 405 938
intro 939
gen 940
mp 578 596 941
intro 942
dne 943
mp 365 405 944
intro 945
= 122 402
imp 553 947
= 855 433
imp 949 89
all 950
imp 951 89
+ 564 323
= 953 409
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 559 960
imp 961 89
imp 948 962
imp 963 89
imp 553 579
= 565 409
imp 966 89
all 967
imp 968 89
imp 969 89
imp 563 970
imp 971 89
imp 559 972
imp 973 89
imp 965 974
imp 975 89
imp 976 853
imp 964 977
= 5 409
imp 434 979
= 447 433
imp 981 89
all 982
imp 983 89
imp 984 89
imp 445 985
imp 986 89
imp 441 987
imp 988 89
imp 980 989
imp 990 89
= 1 409
imp 434 992
= 7 437
imp 994 89
all 995
imp 996 89
+ 446 5
= 998 433
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 441 1005
imp 1006 89
imp 993 1007
imp 1008 89
imp 1009 99
imp 991 1010
all 1011
imp 251 763
= 384 437
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 383 1018
imp 1019 89
imp 257 1020
imp 1021 89
imp 1013 1022
imp 1023 89
= 1 433
imp 251 1025
= 259 437
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 236 1031
imp 1032 89
imp 257 1033
imp 1034 89
imp 1026 1035
imp 1036 89
imp 1037 99
imp 1024 1038
all 1039
all 1040
spec 400 323 405
spec 1041 402 1042
spec 1012 107 1043
spec 978 5 1044
mp 501 405 405
intro 1046
intro 1047
mp 503 405 1048
intro 1049
dne 1050
mp 431 405 405
intro 1052
intro 1053
mp 500 1051 1054
intro 1055
dne 1056
mp 406 1057 405
mp 430 1045 1058
mp 549 405 405
intro 1060
intro 1061
mp 551 405 1062
intro 1063
dne 1064
mp 523 405 405
intro 1066
intro 1067
mp 548 1065 1068
intro 1069
dne 1070
mp 406 1071 405
mp 522 1059 1072
mp 365 405 1073
intro 1074
mp 432 946 1075
intro 1076
dne 1077
mp 365 405 1078
mp 177 405 405
intro 1080
intro 1081
mp 551 405 1082
intro 1083
dne 1084
refl 1
law 1086
subst 648 1 0 1085 1087
mp 251 405 405
intro 1089
intro 1090
mp 503 405 1091
intro 1092
dne 1093
subst 524 0 1 1088 1094
mp 366 1079 1095
intro 1096
intro 1097
= 1 122
imp 1099 89
imp 505 1100
imp 1101 89
imp 403 1102
imp 413 552
imp 1104 89
imp 1103 1105
mp 1104 405 405
intro 1107
intro 1108
mp 1106 405 1109
intro 1110
dne 1111
= 0 402
imp 1113 89
= 2 409
imp 1115 89
all 1116
imp 1117 89
= 0 1
imp 1119 89
imp 1120 206
imp 97 1121
spec 196 0 405
spec 1122 402 1123
spec 97 402 405
mp 1118 1124 1125
refl 0
law 1127
subst 177 0 402 405 1128
mp 403 405 1129
intro 1130
mp 1114 1126 1131
mp 413 1112 1132
mp 552 1098 1133
intro 1134
= 17 122
imp 1136 89
imp 407 1137
imp 1138 89
imp 403 1139
imp 413 504
imp 1141 89
imp 1140 1142
mp 1141 405 405
intro 1144
intro 1145
mp 1143 405 1146
intro 1147
dne 1148
mp 413 1149 1132
mp 504 1135 1150
mp 369 405 1151
intro 1152
mp 505 405 405
intro 1154
intro 1155
mp 1101 405 1156
intro 1157
dne 1158
refl 5
law 1160
subst 277 5 323 1159 1161
mp 407 405 405
intro 1163
intro 1164
mp 1138 405 1165
intro 1166
dne 1167
subst 853 323 5 1162 1168
mp 365 405 1169
mp 1099 405 405
intro 1171
intro 1172
mp 1101 405 1173
intro 1174
dne 1175
subst 648 1 122 1176 1087
mp 1136 405 405
intro 1178
intro 1179
mp 1138 405 1180
intro 1181
dne 1182
subst 524 122 1 1177 1183
mp 366 1170 1184
intro 1185
intro 1186
mp 1103 405 405
intro 1188
intro 1189
mp 1106 405 1190
intro 1191
dne 1192
mp 403 1193 405
mp 1102 1187 1194
intro 1195
mp 1140 405 405
intro 1197
intro 1198
mp 1143 405 1199
intro 1200
dne 1201
mp 403 1202 405
mp 1139 1196 1203
mp 369 405 1204
intro 1205
mp 404 1153 1206
intro 1207
dne 1208
intro 1209
intro 1210
gen 1211
gen 1212
gen 1213
gen 1214
gen 1215
gen 1216
gen 1217
intro 1218
imp 251 89
= 344 122
imp 1221 89
all 1222
imp 1223 89
imp 1224 386
imp 1225 89
= 155 122
imp 1227 89
all 1228
imp 1229 89
* 122 1
+ 1231 17
= 1232 323
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
= 107 17
imp 348 1234
imp 1241 89
imp 1240 89
imp 99 1243
= 322 323
imp 1245 89
all 1246
imp 1247 89
+ 359 107
= 1249 323
imp 1250 89
imp 1248 1251
imp 1252 89
= 855 402
imp 1254 89
all 1255
imp 1256 89
* 323 17
+ 1258 122
= 1259 402
imp 1260 89
imp 1257 1261
imp 1262 89
= 7 402
imp 1264 89
all 1265
imp 1266 89
* 323 5
+ 1268 1
= 1269 402
imp 1270 89
imp 1267 1271
imp 1272 89
imp 853 89
imp 37 1274
imp 1275 89
imp 1273 1276
imp 1263 1277
= 477 409
imp 1279 89
all 1280
imp 1281 89
* 402 107
+ 1283 323
= 1284 409
imp 1285 89
imp 1282 1286
imp 1287 89
= 7 409
imp 1289 89
all 1290
imp 1291 89
* 402 5
+ 1293 1
= 1294 409
imp 1295 89
imp 1292 1296
imp 1297 89
imp 474 89
imp 365 1299
imp 1300 89
imp 1298 1301
imp 1288 1302
all 1303
= 344 433
imp 1305 89
all 1306
imp 1307 89
* 409 122
+ 1309 17
= 1310 433
imp 1311 89
imp 1308 1312
imp 1313 89
* 409 5
+ 1315 1
= 1316 433
imp 1317 89
imp 563 1318
imp 1319 89
= 122 5
imp 1321 367
imp 1322 89
imp 1320 1323
imp 1314 1324
all 1325
all 1326
= 344 437
imp 1328 89
all 1329
imp 1330 89
* 433 107
+ 1332 17
= 1333 437
imp 1334 89
imp 1331 1335
imp 1336 89
* 433 5
+ 1338 1
= 1339 437
imp 1340 89
imp 997 1341
imp 1342 89
imp 1343 369
imp 1337 1344
all 1345
all 1346
all 1347
= 350 600
imp 1349 89
imp 348 1350
imp 1351 89
= 360 600
imp 1353 89
imp 358 1354
imp 1355 89
imp 1356 369
imp 1352 1357
all 1358
all 1359
all 1360
all 1361
spec 376 323 405
spec 1362 122 1363
spec 1348 5 1364
spec 1327 107 1365
spec 1304 1 1366
spec 1278 17 1367
mp 1253 1368 405
mp 1242 1369 405
mp 1240 405 405
intro 1371
intro 1372
mp 1244 1370 1373
intro 1374
dne 1375
intro 1376
mp 348 405 405
mp 1233 1378 405
intro 1379
mp 1242 1377 1380
mp 1240 405 1381
intro 1382
gen 1383
mp 1235 405 1384
intro 1385
dne 1386
intro 1387
mp 1236 405 405
intro 1389
intro 1390
mp 1238 405 1391
intro 1392
dne 1393
mp 1236 1388 1394
intro 1395
mp 1230 405 405
intro 1397
intro 1398
mp 1238 405 1399
intro 1400
dne 1401
mp 1230 1396 1402
intro 1403
= 202 122
imp 1405 89
all 1406
imp 1407 89
= 107 0
= 5 122
imp 1409 1410
imp 1408 1239
imp 1412 89
imp 1411 1413
mp 1412 405 405
intro 1415
intro 1416
mp 1414 405 1417
intro 1418
dne 1419
= 0 107
imp 1421 89
= 2 122
imp 1423 89
all 1424
imp 1425 89
spec 1122 107 1123
spec 97 107 405
mp 1426 1427 1428
subst 177 0 107 405 1128
mp 1409 405 1430
intro 1431
mp 1422 1429 1432
mp 1408 1420 1433
mp 1239 1404 1434
intro 1435
mp 1224 405 405
mp 385 1437 405
intro 1438
mp 1226 1436 1439
mp 37 405 1440
intro 1441
gen 1442
mp 387 405 1443
intro 1444
dne 1445
intro 1446
mp 388 405 405
intro 1448
intro 1449
mp 390 405 1450
intro 1451
dne 1452
mp 388 1447 1453
intro 1454
mp 383 405 405
intro 1456
intro 1457
mp 390 405 1458
intro 1459
dne 1460
mp 383 1455 1461
intro 1462
mp 392 405 405
intro 1464
intro 1465
mp 394 405 1466
intro 1467
dne 1468
= 0 17
imp 1470 89
= 2 107
imp 1472 89
all 1473
imp 1474 89
spec 1122 17 1123
spec 97 17 405
mp 1475 1476 1477
subst 177 0 17 405 1128
mp 251 405 1479
intro 1480
mp 1471 1478 1481
mp 257 1469 1482
mp 391 1463 1483
mp 99 405 1484
intro 1485
mp 253 405 405
intro 1487
intro 1488
mp 269 405 1489
intro 1490
dne 1491
mp 251 1492 405
subst 648 1 107 1493 1087
mp 379 405 405
intro 1495
intro 1496
mp 394 405 1497
intro 1498
dne 1499
mp 251 1500 405
subst 366 107 1 1494 1501
mp 99 405 1502
intro 1503
mp 1220 1486 1504
intro 1505
dne 1506
intro 1507
intro 1508
gen 1509
gen 1510
gen 1511
gen 1512
mp 401 1219 1513
intro 1514
= 323 179
imp 1516 89
all 1517
= 202 323
imp 1519 89
all 1520
imp 1521 89
spec 207 122 405
= 202 214
imp 1524 89
all 1525
imp 1526 89
= 202 321
imp 1528 89
all 1529
imp 1530 89
= 322 5
imp 1532 89
all 1533
imp 1534 89
imp 1535 206
imp 1531 1536
imp 103 206
imp 282 1538
all 1539
spec 120 51 405
spec 1540 154 1541
spec 1537 122 1542
imp 97 212
spec 161 0 405
spec 1544 17 1545
mp 1475 1546 1477
mp 1527 1543 1547
intro 1378
intro 1549
mp 353 405 1550
intro 1551
dne 1552
mp 348 1548 1553
mp 1522 1523 1554
imp 365 89
imp 597 1556
imp 1557 89
= 322 6
imp 1559 89
all 1560
imp 1561 89
* 179 122
+ 1563 107
= 1564 402
imp 1565 89
imp 1562 1566
imp 1567 89
* 179 17
+ 1569 5
= 1570 402
imp 1571 89
imp 159 1572
imp 1573 89
= 108 323
imp 1575 89
all 1576
imp 1577 89
+ 323 1
= 1579 107
imp 1580 89
all 1581
imp 1582 89
+ 402 1
= 1584 5
imp 1585 89
all 1586
imp 1587 89
= 8 402
imp 1589 89
all 1590
imp 1591 89
imp 1592 474
imp 1588 1593
spec 200 122 405
spec 1594 17 1595
= 344 154
imp 1597 89
all 1598
imp 1599 89
* 6 107
+ 1601 17
= 1602 409
+ 58 122
= 1604 409
= 8 122
imp 1606 89
all 1607
imp 1608 89
imp 1605 1609
imp 1603 1610
imp 1600 1611
= 322 214
imp 1613 89
all 1614
imp 1615 89
* 154 5
+ 1617 107
= 1618 433
* 154 1
+ 1620 323
= 1621 433
imp 1622 190
imp 1619 1623
imp 1616 1624
all 1625
= 855 321
imp 1627 89
all 1628
imp 1629 89
* 214 5
+ 1631 122
= 1632 437
+ 219 17
= 1634 437
imp 1635 190
imp 1633 1636
imp 1630 1637
all 1638
all 1639
= 330 600
= 333 600
imp 1642 190
imp 1641 1643
imp 328 1644
all 1645
all 1646
all 1647
= 330 672
= 333 672
imp 1650 190
imp 1649 1651
imp 328 1652
all 1653
all 1654
all 1655
all 1656
spec 342 402 405
spec 1657 1 1658
spec 1648 5 1659
spec 1640 107 1660
spec 1626 17 1661
spec 1612 122 1662
mp 159 1663 405
mp 1571 1664 405
mp 1565 1665 405
mp 1583 1596 1666
= 855 154
imp 1668 89
all 1669
imp 1670 89
* 6 323
+ 1672 122
= 1673 409
+ 58 17
= 1675 409
imp 1676 1592
imp 1674 1677
imp 1671 1678
= 477 214
imp 1680 89
all 1681
imp 1682 89
+ 1617 323
= 1684 433
+ 1620 107
= 1686 433
imp 1687 190
imp 1685 1688
imp 1683 1689
all 1690
= 630 321
imp 1692 89
all 1693
imp 1694 89
+ 1631 402
= 1696 437
imp 1697 1636
imp 1695 1698
all 1699
all 1700
spec 1648 107 1659
spec 1701 5 1702
spec 1691 122 1703
spec 1679 17 1704
mp 1562 1705 405
mp 1565 1706 405
mp 1571 1707 405
mp 1578 1667 1708
mp 597 405 1709
+ 1563 5
= 1564 1711
+ 1 122
= 1713 42
imp 1714 597
+ 1 323
= 1716 13
= 323 5
imp 1717 1718
all 1719
spec 46 107 405
spec 1720 5 1721
spec 1715 1563 1722
= 1673 1
= 1602 1675
refl 122
law 1726
subst 554 122 17 1709 1727
refl 1570
law 1729
subst 1725 17 122 1728 1730
= 1 1602
subst 1732 1570 402 405 1730
subst 791 1570 1711 1731 1733
subst 1724 402 1711 1734 405
mp 1712 1723 1735
mp 365 1710 1736
intro 1737
intro 1738
mp 1571 405 405
intro 1740
intro 1741
mp 1573 405 1742
intro 1743
dne 1744
mp 1571 1739 1745
intro 1746
mp 159 405 405
intro 1748
intro 1749
mp 1573 405 1750
intro 1751
dne 1752
mp 159 1747 1753
intro 1754
= 344 5
imp 1756 89
all 1757
imp 1758 89
* 1 107
+ 1760 17
= 1761 409
imp 1762 89
imp 1759 1763
imp 1764 89
subst 1765 323 179 405 405
mp 1574 1755 1766
intro 1767
mp 1565 405 405
intro 1769
intro 1770
mp 1567 405 1771
intro 1772
dne 1773
mp 1565 1768 1774
intro 1775
mp 1562 405 405
intro 1777
intro 1778
mp 1567 405 1779
intro 1780
dne 1781
mp 1562 1776 1782
intro 1783
= 855 5
imp 1785 89
all 1786
imp 1787 89
* 1 323
+ 1789 122
= 1790 409
imp 1791 89
imp 1788 1792
imp 1793 89
subst 1794 323 179 405 405
mp 1568 1784 1795
mp 1558 405 1796
intro 1797
gen 1798
mp 1518 1555 1799
intro 1800
dne 1801
intro 1802
intro 1803
gen 1804
gen 1805
gen 1806
gen 1807
gen 1808
gen 1809
mp 377 1515 1810
intro 1811
* 324 17
+ 1813 122
s 1814
+ 1815 1
= 1816 1814
imp 1817 89
all 1818
imp 1819 89
spec 167 330 405
* 324 5
+ 1822 107
+ 1823 1
= 1824 1814
imp 1825 89
all 1826
imp 1827 89
= 1816 1823
imp 1829 89
all 1830
imp 1831 89
* 476 107
+ 1833 323
s 1834
+ 1835 1
* 476 17
+ 1837 122
= 1836 1838
imp 1839 89
all 1840
imp 1841 89
+ 1838 1
= 1843 5
imp 1844 89
all 1845
imp 1846 89
= 1836 5
imp 1848 89
all 1849
imp 1850 89
imp 1847 1851
imp 1842 1852
* 629 122
+ 1854 402
s 1855
+ 1856 1
= 1857 17
imp 1858 89
all 1859
imp 1860 89
= 1857 5
imp 1862 89
all 1863
imp 1864 89
imp 103 1865
imp 1861 1866
all 1867
s 330
spec 120 1869 405
spec 1868 333 1870
spec 1853 330 1871
+ 1813 324
+ 1873 1
= 1874 1823
imp 1875 89
all 1876
imp 1877 89
= 1816 1873
imp 1879 89
all 1880
imp 1881 89
+ 1833 476
= 1836 1883
imp 1884 89
all 1885
imp 1886 89
+ 1883 1
= 1888 5
imp 1889 89
all 1890
imp 1891 89
imp 1892 1851
imp 1887 1893
+ 329 321
spec 1868 1895 1870
spec 1894 333 1896
+ 1813 321
+ 1898 1
= 1899 1873
imp 1900 89
all 1901
imp 1902 89
= 1816 1898
imp 1904 89
all 1905
imp 1906 89
+ 1833 324
= 1836 1908
imp 1909 89
all 1910
imp 1911 89
+ 1908 1
= 1913 5
imp 1914 89
all 1915
imp 1916 89
imp 1917 1851
imp 1912 1918
+ 329 214
spec 1868 1920 1870
spec 1919 1895 1921
= 1869 1920
= 1815 1
imp 1924 1851
spec 105 1869 405
spec 1925 1920 1926
= 1 1898
addS 329 107
law 1929
refl 1920
law 1931
subst 1928 1920 1869 1930 1932
mp 1923 1927 1933
mp 1907 1922 1934
+ 1813 1
= 1936 1813
imp 1937 89
all 1938
imp 1939 89
+ 1833 1
= 1941 1833
imp 1942 89
all 1943
imp 1944 89
+ 1833 5
= 1913 1946
imp 1947 89
all 1948
imp 1949 89
imp 1788 1950
imp 1945 1951
+ 1854 1
= 1953 1854
imp 1954 89
all 1955
imp 1956 89
+ 1854 17
+ 1958 1
+ 1854 5
= 1959 1960
imp 1961 89
all 1962
imp 1963 89
imp 103 1964
imp 1957 1965
all 1966
* 793 323
+ 1968 1
= 1969 107
imp 1970 89
all 1971
imp 1972 89
+ 1968 17
+ 1974 1
= 1975 130
imp 1976 89
all 1977
imp 1978 89
imp 103 1979
imp 1973 1980
all 1981
all 1982
spec 139 329 405
spec 1983 329 1984
spec 1967 214 1985
spec 1952 321 1986
spec 92 329 405
mp 1940 1987 1988
mp 328 1989 405
mp 1903 1935 1990
mp 1882 1897 1991
+ 1822 1
= 1993 1823
imp 1994 89
all 1995
imp 1996 89
= 1874 1822
imp 1998 89
all 1999
imp 2000 89
= 1888 1837
imp 2002 89
all 2003
imp 2004 89
+ 1837 1
= 2006 5
imp 2007 89
all 2008
imp 2009 89
imp 2010 1892
imp 2005 2011
+ 1854 629
+ 2013 1
= 2014 17
imp 2015 89
all 2016
imp 2017 89
= 2014 5
imp 2019 89
all 2020
imp 2021 89
imp 103 2022
imp 2018 2023
all 2024
spec 120 1895 405
spec 2025 332 2026
spec 2012 333 2027
* 324 154
+ 2029 1
= 2030 1822
imp 2031 89
all 2032
imp 2033 89
= 1874 2029
imp 2035 89
all 2036
imp 2037 89
* 476 214
= 1888 2039
imp 2040 89
all 2041
imp 2042 89
+ 2039 1
= 2044 5
imp 2045 89
all 2046
imp 2047 89
imp 2048 1892
imp 2043 2049
* 321 6
spec 2025 2051 2026
spec 2050 332 2052
= 1895 2051
= 1873 1
imp 2055 1892
spec 105 1895 405
spec 2056 2051 2057
= 1 2029
mulS 321 5
law 2060
refl 2051
law 2062
subst 2059 2051 1895 2061 2063
mp 2054 2058 2064
mp 2038 2053 2065
= 855 324
imp 2067 89
all 2068
imp 2069 89
= 477 476
imp 2071 89
all 2072
imp 2073 89
* 476 5
= 2044 2075
imp 2076 89
all 2077
imp 2078 89
imp 1759 2079
imp 2074 2080
= 630 629
imp 2082 89
all 2083
imp 2084 89
* 629 17
+ 2086 1
* 629 5
= 2087 2088
imp 2089 89
all 2090
imp 2091 89
imp 103 2092
imp 2085 2093
all 2094
= 794 107
imp 2096 89
all 2097
imp 2098 89
* 793 17
+ 2100 1
= 2101 143
imp 2102 89
all 2103
imp 2104 89
imp 103 2105
imp 2099 2106
all 2107
all 2108
spec 152 321 405
spec 2109 321 2110
spec 2095 6 2111
spec 2081 1 2112
spec 92 321 405
mp 2070 2113 2114
mp 172 2115 405
mp 2034 2066 2116
mp 2001 2028 2117
= 333 333
spec 1995 17 405
refl 333
law 2121
mp 2119 2120 2122
intro 2123
mp 1997 2118 2124
mp 1878 1992 2125
mp 1832 1872 2126
= 333 330
= 1823 1
imp 2129 1847
spec 105 333 405
spec 2130 330 2131
= 1 1814
refl 330
law 2134
subst 2133 330 323 405 2135
subst 2129 323 330 2136 405
mp 2128 2132 2137
mp 1828 2127 2138
mp 1820 1821 2139
intro 2140
imp 190 89
spec 319 1 405
spec 318 5 2143
mp 2142 2144 405
mp 172 2141 2145
intro 2146
dne 2147
intro 2148
intro 2149
intro 2150
gen 2151
gen 2152
gen 2153
gen 2154
gen 2155
gen 2156
mp 343 1812 2157
intro 2158
imp 648 89
spec 196 1 405
spec 195 5 2161
imp 116 89
= 8 107
imp 2164 89
all 2165
imp 2166 89
imp 2163 2167
spec 192 5 405
spec 2168 1 2169
mp 186 2170 405
mp 190 2162 2171
imp 366 116
spec 105 5 405
spec 2173 1 2174
subst 648 1 5 405 1087
mp 99 2175 2176
mp 103 405 2177
intro 2178
mp 2160 2172 2179
intro 2180
gen 2181
gen 2182
mp 320 2159 2183
intro 2184
= 108 122
imp 2186 89
all 2187
imp 2188 89
imp 2189 304
imp 127 177
imp 2191 89
imp 2190 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
spec 2195 1 405
intro 405
mp 308 405 2199
mp 112 405 405
intro 2201
dne 2202
intro 2203
mp 309 2200 2204
intro 2205
mp 312 2198 2206
intro 2207
mp 2197 405 2208
intro 2209
gen 2210
mp 189 2171 2211
intro 2212
dne 2213
mp 315 405 2214
intro 2215
+ 1 0
= 2217 5
imp 190 2218
= 0 0
imp 103 2220
imp 2221 89
imp 2219 2222
imp 2223 89
spec 313 0 405
+ 5 0
= 2226 1
spec 200 1 405
spec 199 5 2228
mp 190 2229 405
mp 103 2230 405
add0 1
law 2232
subst 2227 1 5 2231 2233
intro 2234
mp 2219 405 2235
intro 1128
mp 2221 2236 2237
intro 2238
mp 2224 2225 2239
intro 2240
mp 315 405 2241
intro 2242
mp 186 2216 2243
intro 2244
dne 2245
gen 2246
gen 2247
mp 317 2185 2248
intro 2249
= 237 122
imp 2251 89
imp 236 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 206 2260
spec 249 5 405
spec 2261 1 2262
spec 1122 1 1123
spec 97 1 405
mp 97 2264 2265
subst 177 0 1 405 1128
mp 177 405 2267
intro 2268
mp 1120 2266 2269
mp 206 2263 2270
imp 270 89
all 2272
imp 2273 89
imp 1409 1099
= 7 122
imp 2276 89
all 2277
imp 2278 89
+ 1231 5
= 2280 323
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
imp 1408 2287
imp 2288 89
imp 2275 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
spec 2292 1 405
* 107 17
+ 2296 1
= 2297 122
imp 2298 89
imp 2279 2299
imp 2300 89
imp 2301 2291
imp 406 554
* 323 1
+ 2304 5
= 2305 402
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 358 2310
imp 2311 89
imp 1522 2312
imp 2313 89
imp 2303 2314
imp 2315 89
imp 364 2316
all 2317
= 237 402
imp 2319 89
imp 236 2320
imp 2321 89
imp 251 579
= 259 409
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 236 2328
imp 2329 89
imp 257 2330
imp 2331 89
imp 2323 2332
imp 2333 89
imp 2322 2334
all 2335
all 2336
spec 274 107 405
spec 2337 17 2338
spec 2318 5 2339
spec 2302 1 2340
mp 241 2341 405
mp 270 2295 2342
intro 2343
mp 2294 405 2344
intro 2345
gen 2346
mp 243 405 2347
intro 2348
dne 2349
mp 2274 405 2350
intro 2351
gen 2352
mp 246 2271 2353
intro 2354
dne 2355
mp 301 405 2356
intro 2357
= 5 5
imp 177 2359
+ 59 17
= 2361 17
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 172 2366
imp 2367 89
imp 206 2368
imp 2369 89
imp 2360 2370
imp 2371 89
spec 299 5 405
intro 1161
mp 2360 405 2374
imp 206 1120
spec 175 0 405
spec 2376 1 2377
mp 206 2378 405
subst 648 1 0 405 1087
mp 1119 2379 2380
intro 2381
dne 2382
intro 2383
mp 2369 2375 2384
intro 2385
mp 2372 2373 2386
intro 2387
mp 301 405 2388
intro 2389
mp 178 2358 2390
intro 2391
dne 2392
gen 2393
gen 2394
mp 303 2250 2395
intro 2396
spec 2376 17 2377
= 202 154
imp 2399 89
all 2400
imp 2401 89
imp 172 206
imp 2402 2403
spec 1540 179 1541
spec 2404 17 2405
spec 1544 1 1545
mp 97 2407 2265
mp 212 2406 2408
mp 236 405 405
intro 2410
intro 2411
mp 240 405 2412
intro 2413
dne 2414
mp 236 2409 2415
mp 257 2398 2416
refl 17
law 2418
subst 252 17 0 405 2419
mp 1470 2417 2420
intro 2421
dne 2422
intro 2423
mp 253 405 2424
mp 236 405 2415
spec 261 5 405
mp 238 405 405
intro 2428
intro 2429
mp 240 405 2430
intro 2431
dne 2432
mp 238 2427 2433
intro 2434
mp 263 2426 2435
intro 2436
intro 2437
mp 267 2425 2438
intro 2439
intro 2440
gen 2441
gen 2442
gen 2443
gen 2444
mp 275 2397 2445
intro 2446
spec 207 1 405
mp 206 2448 405
+ 143 1
= 2450 122
imp 2451 89
imp 2279 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
= 237 323
imp 2461 89
imp 236 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
subst 277 5 179 405 1161
= 7 154
imp 2472 89
all 2473
imp 2474 89
+ 1620 5
= 2476 122
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 89
all 2484
spec 231 1 405
spec 230 17 2486
= 7 321
imp 2488 89
all 2489
imp 2490 89
+ 1631 1
= 2492 323
imp 2493 89
imp 2491 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
= 7 324
imp 2503 89
all 2504
imp 2505 89
+ 329 1
= 2507 402
imp 2508 89
imp 2506 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
spec 2515 1 405
= 155 214
imp 2519 89
all 2520
imp 2521 89
imp 2522 2478
imp 2523 89
spec 2497 5 405
mp 2522 405 405
mp 2477 2526 405
intro 2527
mp 2524 2525 2528
intro 2529
mp 2499 2518 2530
intro 2531
mp 2517 405 2532
intro 2533
gen 2534
mp 2479 405 2535
intro 2536
dne 2537
intro 2538
mp 2480 405 405
intro 2540
intro 2541
mp 2482 405 2542
intro 2543
dne 2544
mp 2480 2539 2545
intro 2546
mp 2475 405 405
intro 2548
intro 2549
mp 2482 405 2550
intro 2551
dne 2552
mp 2475 2547 2553
intro 2554
mp 2483 2555 405
mp 2502 405 2556
intro 2557
gen 2558
mp 2485 2487 2559
intro 2560
dne 2561
subst 2470 179 5 2471 2562
mp 2460 405 2563
intro 2564
gen 2565
mp 182 2449 2566
intro 2567
dne 2568
intro 2569
gen 2570
gen 2571
mp 250 2447 2572
intro 2573
= 220 154
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 218 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 230 2584
all 2585
= 2476 0
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2475 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
ind 230
+ 58 0
= 2598 0
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 212 2603
imp 2604 89
spec 2594 0 405
spec 212 1 405
mp 212 405 2607
* 179 0
+ 2609 0
= 2610 0
spec 2600 0 405
* 6 0
+ 2613 0
= 2614 1
mul0 179
law 2616
add0 2609
law 2618
subst 2615 2609 0 2617 2619
mp 2611 2612 2620
intro 2621
mp 2602 2608 2622
intro 2623
mp 2605 2606 2624
intro 2625
mp 2596 2597 2626
+ 332 5
= 2628 214
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2491 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
mp 224 405 405
intro 2639
intro 2640
mp 226 405 2641
intro 2642
dne 2643
* 324 1
+ 2645 5
= 2646 321
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2506 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
= 6 214
imp 2657 89
s 154
+ 2659 1
= 2660 321
imp 2661 89
all 2662
imp 2663 89
+ 332 154
= 2665 214
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2664 2670
imp 2671 89
spec 2654 6 405
= 155 321
imp 2674 89
all 2675
imp 2676 89
= 154 1
imp 2678 89
s 214
+ 2680 1
= 2681 5
imp 2682 89
all 2683
imp 2684 89
imp 2679 2685
imp 1759 2686
spec 196 6 405
spec 2687 214 2688
mp 2677 2689 405
mp 2658 2690 405
mp 2664 405 2691
+ 219 6
= 2693 154
spec 2667 1 405
+ 329 154
= 2696 1
s 220
+ 329 17
s 2699
= 2700 179
refl 2698
law 2702
subst 2701 220 17 405 2703
addS 219 5
law 2705
subst 2697 2698 154 2704 2706
mp 2694 2695 2707
intro 2708
mp 2669 2692 2709
intro 2710
mp 2672 2673 2711
intro 2712
mp 2656 405 2713
intro 2714
+ 332 0
= 2716 214
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 1531 2721
imp 2722 89
spec 2654 0 405
spec 212 107 405
mp 1531 405 2725
* 214 179
+ 2727 0
= 2728 154
spec 2718 179 405
+ 2051 0
= 2731 1
+ 219 214
= 1895 1
+ 64 1
+ 64 154
= 2735 2736
= 1 321
= 1 154
refl 6
law 2740
subst 2739 6 214 405 2741
refl 214
law 2743
subst 2738 214 6 2742 2744
+ 58 6
refl 2746
law 2747
subst 2737 6 214 2745 2748
subst 2734 2693 154 2707 2749
mulS 214 1
law 2751
add0 2727
law 2753
subst 2732 2727 2733 2752 2754
subst 2732 2733 154 2750 2755
mp 2729 2730 2756
intro 2757
mp 2720 2726 2758
intro 2759
mp 2723 2724 2760
intro 2761
mp 2656 405 2762
intro 2763
mp 2658 2715 2764
intro 2765
dne 2766
mp 2656 405 2767
intro 2768
gen 2769
mp 223 2644 2770
intro 2771
dne 2772
intro 2773
mp 218 405 405
intro 2775
intro 2776
mp 226 405 2777
intro 2778
dne 2779
mp 218 2774 2780
mp 2638 405 2781
intro 2782
gen 2783
mp 229 405 2784
intro 2785
dne 2786
intro 2787
gen 2788
mp 2586 2627 2789
gen 2790
mp 232 2574 2791
intro 2792
gen 2408
mp 213 2793 2794
intro 2795
spec 184 1 405
mp 178 2797 2382
intro 2798
gen 2799
mp 208 2796 2800
intro 2801
= 155 17
imp 2803 89
all 2804
imp 2805 89
spec 167 5 405
= 344 17
imp 2808 89
all 2809
imp 2810 89
imp 103 1759
imp 2811 2812
= 322 17
imp 2814 89
all 2815
imp 2816 89
imp 103 1535
imp 2817 2818
all 2819
spec 120 6 405
spec 2820 1 2821
spec 2813 5 2822
imp 367 1759
imp 116 2824
spec 196 5 405
spec 2825 1 2826
mp 103 2827 405
mp 173 2828 405
mp 172 2823 2829
mp 190 2830 405
mp 2806 2807 2831
intro 2832
dne 2833
intro 2834
intro 2835
gen 2836
gen 2837
mp 201 2802 2838
intro 2839
mp 178 2797 405
= 322 107
imp 2842 89
all 2843
imp 2844 89
spec 2843 1 405
+ 321 5
= 2847 1
= 1 128
refl 130
law 2850
subst 2849 130 17 405 2851
subst 252 17 130 2852 2419
= 2847 123
+ 1 107
+ 51 2855
+ 107 179
+ 122 6
= 1 2858
= 2858 1
+ 107 202
+ 51 5
+ 122 2862
= 2863 1
+ 51 108
+ 122 5
+ 51 2866
= 2867 202
= 123 1713
spec 15 107 405
spec 2869 1 2870
refl 2865
law 2872
subst 2868 108 2855 2871 2873
+ 122 202
+ 51 123
= 2875 2876
+ 323 8
+ 5 1579
= 2878 2879
all 2880
spec 34 107 405
spec 2881 51 2882
spec 2877 1 2883
subst 2864 2865 2856 2874 2884
= 2858 123
= 6 1
+ 1 51
spec 15 1 405
spec 14 51 2889
+ 5 51
= 1 2891
= 2891 1
s 2217
s 2226
= 2895 179
refl 2894
law 2897
subst 2896 2217 1 2233 2898
addS 1 0
law 2900
subst 2893 2894 179 2899 2901
refl 2888
law 2903
subst 2892 2888 179 2902 2904
subst 2887 2888 202 2890 2905
refl 2857
law 2907
subst 2886 179 202 2906 2908
subst 2860 2861 2856 2885 2909
subst 2859 2857 2856 2910 2908
+ 51 107
+ 2912 1
+ 51 122
+ 2914 5
= 2915 1
+ 2914 1
= 2917 2876
+ 2862 1
+ 51 8
= 2919 2920
all 2921
spec 23 51 405
spec 2922 107 2923
spec 2918 1 2924
subst 2916 2865 2856 2874 2925
= 2847 13
= 321 1
+ 107 51
spec 2869 51 2870
+ 122 51
= 1 2931
= 2931 1
+ 107 0
s 2934
+ 122 0
s 2936
= 2937 179
add0 107
law 2939
refl 2935
law 2941
subst 2938 2934 107 2940 2942
addS 107 0
law 2944
subst 2933 2935 214 2943 2945
refl 2929
law 2947
subst 2932 2929 214 2946 2948
subst 2928 2929 2912 2930 2949
refl 344
law 2951
subst 2927 214 2912 2950 2952
subst 2848 2913 2856 2926 2953
subst 2848 2856 2857 2911 2954
subst 2854 179 5 2471 2955
subst 2848 130 17 2853 2956
mp 2808 2846 2957
intro 2958
mp 2845 405 2959
intro 2960
gen 2961
mp 182 2841 2962
intro 2963
dne 2964
mp 2811 405 2965
intro 2966
= 107 108
= 1 2934
+ 17 0
add0 17
law 2971
refl 2970
law 2973
subst 2969 2970 17 2972 2974
subst 2968 0 1 2380 2975
subst 524 25 5 405 2976
mp 37 405 2977
intro 2978
dne 2979
mp 2811 405 2980
intro 2981
mp 178 2967 2982
intro 2983
dne 2984
mp 2811 405 2985
intro 2986
gen 2987
mp 102 405 2988
intro 2989
dne 2990
intro 2991
intro 2992
gen 2993
gen 2994
mp 197 2840 2995
intro 2996
imp 172 89
= 8 154
imp 2999 89
all 3000
imp 3001 89
imp 2998 3002
all 3003
imp 192 3004
all 3005
imp 97 89
= 8 0
imp 3008 89
all 3009
imp 3010 89
imp 3007 3011
all 3012
ind 192
mp 97 405 2265
intro 3015
dne 3016
intro 3017
gen 3018
mp 3013 3014 3019
= 25 214
imp 3021 89
all 3022
imp 3023 89
= 8 321
imp 3025 89
all 3026
imp 3027 89
spec 161 1 405
spec 160 17 3029
= 123 5
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3035 1609
spec 3036 1 405
imp 3034 1562
spec 161 17 405
spec 3038 1 3039
mp 116 3040 405
subst 1535 179 5 2471 3041
mp 2811 405 3042
intro 3043
mp 2163 3037 3044
mp 2167 3030 3045
subst 3028 179 5 2471 3046
mp 3024 405 3047
intro 3048
gen 3049
mp 182 2841 3050
intro 3051
dne 3052
mp 3002 405 3053
intro 3054
= 8 214
imp 3056 89
all 3057
imp 3058 89
spec 97 6 405
subst 3059 0 1 2380 3060
mp 3002 405 3061
intro 3062
mp 178 3055 3063
intro 3064
dne 3065
intro 3066
gen 3067
intro 3068
gen 3069
mp 3006 3020 3070
mp 193 2997 3071
intro 3072
= 179 0
imp 3074 89
= 6 179
imp 3076 89
all 3077
imp 3078 89
imp 3075 3079
imp 184 3080
all 3081
imp 2220 89
= 0 179
imp 3084 89
all 3085
imp 3086 89
imp 3083 3087
ind 184
mp 2220 405 1128
intro 3090
dne 3091
intro 3092
mp 3088 3089 3093
= 179 179
spec 3077 1 405
refl 179
law 3097
mp 3095 3096 3098
intro 3099
intro 3100
intro 3101
gen 3102
mp 3082 3094 3103
mp 185 3073 3104
intro 3105
mp 172 2823 405
spec 105 1 405
spec 104 5 3108
subst 277 5 1 405 1161
mp 648 3109 3110
mp 190 3107 3111
mp 2806 2807 3112
intro 3113
intro 3114
gen 3115
gen 3116
mp 176 3106 3117
intro 3118
nz 1
law 3120
+ 5 179
= 3122 2226
+ 1 6
= 3124 2217
= 6 0
imp 3125 3126
+ 1 154
= 3128 13
= 154 5
imp 3129 3130
all 3131
spec 46 179 405
spec 3132 0 3133
spec 3127 5 3134
+ 17 6
= 3136 1
+ 154 5
= 3138 1
= 1 2970
add0 5
law 3141
refl 2226
law 3143
subst 3140 2226 5 3142 3144
subst 3139 5 2226 3145 405
+ 51 13
= 1 3138
+ 51 17
+ 3149 5
= 3150 1
+ 51 18
= 3152 202
= 25 42
spec 15 5 405
spec 3154 1 3155
refl 2920
law 3157
subst 3153 8 13 3156 3158
+ 3149 1
+ 51 25
= 3160 3161
spec 2922 5 2923
spec 3162 1 3163
subst 3151 2920 3147 3159 3164
= 3138 13
spec 3154 51 3155
+ 17 51
= 1 3168
= 3168 1
s 2970
= 3171 179
refl 2895
law 3173
subst 3172 2226 5 3142 3174
addS 5 0
law 3176
subst 3170 2895 6 3175 3177
refl 2891
law 3179
subst 3169 2891 6 3178 3180
subst 2678 2891 2862 3167 3181
refl 7
law 3183
subst 3166 6 2862 3182 3184
subst 3139 2919 3147 3165 3185
subst 3148 7 3147 3186 3184
+ 5 202
+ 17 2862
= 3189 1
+ 17 202
= 3191 3161
+ 107 8
+ 5 108
= 3193 3194
all 3195
spec 34 5 405
spec 3196 51 3197
spec 3192 1 3198
subst 3190 2920 3147 3159 3199
= 3136 25
refl 3122
law 3202
subst 3201 179 202 2906 3203
subst 3137 3188 3147 3200 3204
subst 3137 3147 7 3187 3205
subst 3137 7 2226 3146 3206
mp 3123 3135 3207
mp 3074 3121 3208
mp 89 405 3209
intro 3210
gen 3211
mp 165 405 3212
intro 3213
dne 3214
intro 3215
gen 3216
mp 168 3119 3217
intro 3218
spec 1598 1 405
+ 214 5
= 3221 179
= 1 130
refl 25
law 3224
subst 3223 25 5 405 3225
subst 277 5 25 3226 1161
= 3221 1
+ 51 42
s 25
s 130
= 1 3231
= 3231 1
+ 42 51
+ 5 107
+ 3235 51
= 3236 1
+ 1 3149
= 3188 2920
spec 34 1 405
spec 33 51 3240
spec 3239 17 3241
+ 1 3168
+ 5 2929
= 3244 8
= 108 2855
spec 15 17 405
spec 3246 51 3247
refl 3243
law 3249
subst 3245 3168 3149 3248 3250
+ 3235 1
= 3252 3194
spec 23 1 405
spec 22 17 3254
spec 3253 51 3255
subst 3237 3243 3238 3251 3256
subst 3237 3238 3229 3242 3257
s 42
= 1 3236
+ 42 0
s 3261
+ 3235 0
s 3263
= 3264 179
add0 42
law 3266
refl 3262
law 3268
subst 3265 3261 42 3267 3269
addS 42 0
law 3271
subst 3237 3262 3259 3270 3272
refl 3234
law 3274
subst 3260 3234 3259 3273 3275
= 3231 179
spec 3246 1 3247
refl 3230
law 3279
subst 3277 25 42 3278 3280
subst 3233 3259 3234 3276 3281
subst 3233 3234 3229 3258 3282
subst 3232 3230 3229 3283 3280
+ 2912 5
= 3285 1
+ 51 130
= 3287 202
refl 3161
law 3289
subst 3288 25 42 3278 3290
= 2913 2865
spec 2922 17 2923
spec 3292 1 3293
subst 3286 3161 3229 3291 3294
= 3221 13
= 214 1
= 1 2929
= 2929 1
= 2935 179
refl 3171
law 3301
subst 3300 2970 17 2972 3302
addS 17 0
law 3304
subst 3299 3171 154 3303 3305
refl 3168
law 3307
subst 3298 3168 154 3306 3308
subst 3297 3168 3149 3248 3309
refl 155
law 3311
subst 3296 154 3149 3310 3312
subst 3228 3160 3229 3295 3313
subst 3228 3229 3230 3284 3314
subst 3222 25 5 3227 3315
mp 156 3220 3316
intro 3317
mp 1600 405 3318
intro 3319
gen 3320
mp 102 405 3321
intro 3322
dne 3323
intro 3324
gen 3325
gen 3326
mp 162 3219 3327
intro 3328
* 323 107
+ 3330 1
= 3331 141
imp 3332 89
all 3333
imp 3334 89
* 402 122
+ 3336 1
= 3337 3330
imp 3338 89
all 3339
imp 3340 89
* 5 107
+ 3342 1231
+ 3330 3343
= 3344 141
spec 3339 3343 405
* 17 122
+ 3347 64
+ 3336 3348
= 3349 1760
+ 323 5
+ 402 17
= 1 3352
refl 3351
law 3354
subst 3353 3351 122 405 3355
subst 554 122 3351 3356 1727
* 3352 5
+ 3347 3358
+ 3336 3359
* 3352 1
= 3360 3361
= 1 2866
refl 108
law 3364
subst 3363 108 17 405 3365
subst 252 17 108 3366 2419
= 3360 1
* 107 323
+ 3342 3369
+ 1789 3370
+ 64 3371
* 3351 108
* 3352 2866
= 1 3374
= 3374 1
+ 5 323
* 3377 2855
+ 17 402
+ 5 122
* 3379 3380
= 3381 1
+ 64 3342
+ 1789 3369
+ 3383 3384
* 5 17
+ 3386 3347
* 5 402
* 122 402
+ 3388 3389
+ 3387 3390
= 3391 1
+ 3342 3384
+ 64 3393
+ 3347 3390
+ 3386 3395
+ 3386 1
= 3396 3397
+ 3388 1
+ 3347 3399
+ 3347 1
+ 3388 3401
= 3400 3402
+ 3369 8
+ 3369 1
+ 5 3405
= 3404 3406
all 3407
spec 34 3342 405
spec 3408 1789 3409
spec 3403 3369 3410
refl 3394
law 3412
subst 3398 3393 3371 3411 3413
+ 3387 1
+ 3386 3401
= 3415 3416
* 17 107
+ 3418 5
+ 3419 1
+ 3418 8
= 3420 3421
all 3422
spec 23 64 405
spec 3423 3342 3424
spec 3417 3384 3425
subst 3392 3394 3372 3414 3426
* 5 2855
* 323 2855
+ 3428 3429
* 17 3380
* 402 3380
+ 3431 3432
= 3433 1
+ 3383 3429
+ 3387 3432
= 3436 3415
= 3432 1
+ 2304 3330
+ 1293 3336
= 3440 1
+ 1789 3330
+ 3388 3336
= 3443 3399
* 402 1
* 1 402
= 3445 3446
spec 66 323 405
spec 3447 107 3448
refl 3442
law 3450
subst 3444 3330 3369 3449 3451
+ 1 3336
= 3440 3453
spec 3447 1 3448
refl 3439
law 3456
subst 3454 2304 1789 3455 3457
subst 3441 3442 3384 3452 3458
* 402 8
+ 1293 3445
= 3460 3461
* 409 8
+ 1315 418
= 3463 3464
all 3465
spec 74 323 405
spec 3466 1 3467
spec 3462 107 3468
subst 3438 3439 3384 3459 3469
refl 3435
law 3471
subst 3437 3429 3384 3470 3472
+ 1 3432
= 3433 3474
= 3431 1
+ 59 3342
+ 69 3347
+ 1 3347
= 3478 3479
* 1 17
= 70 3481
spec 66 5 405
spec 3482 1 3483
refl 3477
law 3485
subst 3480 59 64 3484 3486
* 107 8
+ 143 258
= 3488 3489
all 3490
spec 74 5 405
spec 3491 1 3492
spec 72 107 3493
subst 3476 3477 3383 3487 3494
refl 3430
law 3496
subst 3475 3428 3383 3495 3497
subst 3434 3435 3385 3473 3498
* 3379 1
+ 70 3445
= 3500 3501
* 130 1
+ 258 59
= 3503 3504
all 3505
spec 80 5 405
spec 3506 323 3507
spec 3502 2855 3508
subst 3382 3430 3385 3499 3509
subst 3382 3385 3372 3427 3510
* 3377 108
* 3379 2866
= 3513 3500
refl 3512
law 3515
subst 3514 108 2855 2871 3516
* 1 2866
= 3374 3518
+ 1 402
= 1584 3520
spec 15 323 405
spec 3521 5 3522
refl 3373
law 3524
subst 3519 3351 3377 3523 3525
subst 3376 3512 3378 3517 3526
subst 3376 3378 3372 3511 3527
subst 3375 3373 3372 3528 3525
+ 1789 3342
+ 64 3530
+ 3369 3531
+ 3388 3347
+ 3386 3533
+ 3389 3534
= 3535 1
+ 3369 3530
+ 64 3537
+ 3389 3533
+ 3386 3539
= 3540 3397
= 3539 1
+ 3369 3342
+ 1789 3543
+ 3389 3347
+ 3388 3545
= 3546 3399
+ 3389 1
+ 1 3389
= 3548 3549
spec 15 3369 405
spec 3550 3342 3551
refl 3544
law 3553
subst 3547 3543 3370 3552 3554
+ 3389 3399
+ 3388 3548
= 3556 3557
* 323 409
+ 3559 8
+ 3559 1
+ 5 3561
= 3560 3562
all 3563
spec 34 3369 405
spec 3564 1789 3565
spec 3558 3342 3566
subst 3542 3544 3371 3555 3567
refl 3538
law 3569
subst 3541 3537 3371 3568 3570
+ 3389 3397
+ 3386 3548
= 3572 3573
spec 3564 64 3565
spec 3574 3530 3575
subst 3536 3538 3372 3571 3576
* 3351 1
+ 3342 3578
+ 3369 3579
+ 3389 3359
= 3581 3548
= 3359 1
+ 64 1789
+ 3342 3584
+ 3386 3388
+ 3347 3586
= 3587 1
+ 3342 1789
+ 64 3589
+ 3347 3388
+ 3386 3591
= 3592 3397
= 3401 3479
spec 15 3342 405
spec 3594 1789 3595
refl 3590
law 3597
subst 3593 3589 3530 3596 3598
+ 3347 3397
= 3600 3416
spec 3408 64 3409
spec 3601 1789 3602
subst 3588 3590 3531 3599 3603
= 3359 3401
= 3358 1
* 3377 1
* 3379 5
= 3608 1
+ 59 2304
+ 69 1293
= 3611 1
+ 64 2304
+ 3386 1293
= 3614 3397
refl 3613
law 3616
subst 3615 2304 1789 3455 3617
+ 1 1293
= 3611 3619
refl 3610
law 3621
subst 3620 59 64 3484 3622
subst 3612 3613 3584 3618 3623
spec 3502 1 3508
subst 3609 3610 3584 3624 3625
= 3358 64
refl 3578
law 3628
subst 3627 3351 3377 3523 3629
subst 3606 3607 3584 3626 3630
refl 3579
law 3632
subst 3605 3578 3584 3631 3633
subst 3583 3585 3531 3604 3634
refl 3580
law 3636
subst 3582 3579 3531 3635 3637
+ 1 3359
= 3360 3639
+ 3330 3579
refl 3641
law 3642
subst 3640 3330 3369 3449 3643
subst 3368 3580 3532 3638 3644
subst 3368 3532 3372 3577 3645
subst 3368 3372 3373 3529 3646
subst 3362 108 17 3367 3647
subst 3350 3351 122 3357 3648
mp 3345 3346 3649
intro 3650
mp 3341 405 3651
intro 3652
gen 3653
mp 111 405 3654
intro 3655
dne 3656
mp 3335 405 3657
intro 3658
gen 3659
mp 126 405 3660
intro 3661
dne 3662
intro 3663
intro 3664
gen 3665
gen 3666
gen 3667
gen 3668
mp 153 3329 3669
intro 3670
+ 323 107
+ 3672 1
= 3673 128
imp 3674 89
all 3675
imp 3676 89
+ 402 122
+ 3678 1
= 3679 3672
imp 3680 89
all 3681
imp 3682 89
+ 3672 8
= 3684 128
spec 3681 8 405
+ 3678 18
= 3687 2855
+ 3352 1
= 3687 3689
= 3687 1
+ 107 323
+ 5 3692
+ 1 3693
+ 3351 108
+ 3352 2866
= 1 3696
= 3696 1
+ 3377 2855
+ 3379 3380
= 3700 1
+ 1 3692
+ 5 3702
spec 3196 1 3197
spec 32 3692 3704
+ 323 2855
+ 5 3706
+ 402 3380
+ 17 3708
= 3709 25
= 3708 1
+ 1 3672
+ 5 3678
= 3713 8
spec 3521 107 3522
refl 3712
law 3716
subst 3714 3672 3692 3715 3717
+ 402 8
+ 5 1584
= 3719 3720
+ 409 8
+ 409 1
+ 5 3723
= 3722 3724
all 3725
spec 34 323 405
spec 3726 1 3727
spec 3721 107 3728
subst 3711 3712 3702 3718 3729
refl 3707
law 3731
subst 3710 3706 3702 3730 3732
+ 3379 1
+ 17 1584
= 3734 3735
+ 130 1
= 3737 3193
all 3738
spec 23 5 405
spec 3739 323 3740
spec 3736 2855 3741
subst 3701 3707 3703 3733 3742
subst 3701 3703 3694 3705 3743
+ 3377 108
+ 3379 2866
= 3746 3734
refl 3745
law 3748
subst 3747 108 2855 2871 3749
+ 1 2866
= 3696 3751
refl 3695
law 3753
subst 3752 3351 3377 3523 3754
subst 3698 3745 3699 3750 3755
subst 3698 3699 3694 3744 3756
subst 3697 3695 3694 3757 3754
+ 3692 13
+ 122 402
+ 5 17
+ 3760 3761
= 3762 1
+ 1 3377
+ 107 3764
+ 5 3379
+ 122 3766
= 3767 1
+ 107 3377
+ 1 3769
+ 122 3379
+ 5 3771
= 3772 8
+ 122 25
+ 17 123
= 3774 3775
spec 2881 5 2882
spec 3776 323 3777
refl 3770
law 3779
subst 3773 3769 3693 3778 3780
+ 122 8
+ 5 123
= 3782 3783
spec 2881 1 2882
spec 3784 3377 3785
subst 3768 3770 3694 3781 3786
+ 323 13
+ 107 3788
+ 402 3761
+ 122 3790
= 3791 123
= 3790 1
+ 1 3351
+ 5 3352
= 3795 8
refl 3794
law 3797
subst 3796 3351 3377 3523 3798
spec 3721 5 3728
subst 3793 3794 3764 3799 3800
refl 3789
law 3802
subst 3792 3788 3764 3801 3803
+ 3760 1
+ 122 1584
= 3805 3806
+ 3351 1
= 3808 2878
all 3809
spec 23 107 405
spec 3810 323 3811
spec 3807 13 3812
subst 3763 3789 3765 3804 3813
subst 3763 3765 3694 3787 3814
+ 3692 8
+ 3760 18
= 3817 3805
refl 3816
law 3819
subst 3818 8 13 3156 3820
+ 1 18
= 3687 3822
refl 3684
law 3824
subst 3823 3672 3692 3715 3825
subst 3691 3816 3759 3821 3826
subst 3691 3759 3694 3815 3827
subst 3691 3694 3695 3758 3828
subst 3690 108 17 3367 3829
subst 3688 3351 122 3357 3830
mp 3685 3686 3831
intro 3832
mp 3683 405 3833
intro 3834
gen 3835
mp 111 405 3836
intro 3837
dne 3838
mp 3677 405 3839
intro 3840
gen 3841
mp 126 405 3842
intro 3843
dne 3844
intro 3845
intro 3846
gen 3847
gen 3848
gen 3849
gen 3850
mp 140 3671 3851
intro 3852
= 123 17
imp 3854 89
all 3855
imp 3856 89
= 3782 17
spec 1581 8 405
+ 323 18
= 3860 1
= 3860 13
+ 323 17
= 1 3863
refl 2866
law 3865
subst 3864 2866 107 405 3866
refl 107
law 3868
subst 1099 107 2866 3867 3869
+ 1 3380
+ 2866 1
+ 3863 5
= 1 3873
= 3873 1
+ 3380 1
+ 17 323
+ 3877 5
= 3878 1
+ 5 1713
spec 32 122 3704
+ 17 3351
= 3882 25
= 1579 1716
spec 15 122 405
spec 3884 1 3885
refl 3783
law 3887
subst 3883 123 1713 3886 3888
+ 3877 1
+ 17 1579
= 3890 3891
spec 3739 122 3740
spec 3892 1 3893
subst 3879 3783 3880 3889 3894
subst 3879 3880 3871 3881 3895
= 3873 13
spec 3884 5 3885
refl 3872
law 3899
subst 3897 2866 3380 3898 3900
subst 3875 3876 3871 3896 3901
subst 3874 3872 3871 3902 3900
+ 122 13
+ 323 3761
= 3905 1
+ 5 3863
= 3907 8
refl 3751
law 3909
subst 3908 2866 3380 3898 3910
all 3721
spec 34 122 405
spec 3912 1 3913
spec 2880 5 3914
subst 3906 3751 3871 3911 3915
= 3860 1579
refl 3782
law 3918
subst 3917 8 13 3156 3919
subst 3861 3904 3871 3916 3920
subst 3861 3871 3872 3903 3921
subst 3862 2866 107 3870 3922
subst 3861 108 17 3367 3923
mp 3858 3859 3924
intro 3925
mp 1583 405 3926
intro 3927
gen 3928
mp 111 405 3929
intro 3930
dne 3931
mp 3857 405 3932
intro 3933
gen 3934
mp 111 405 3935
intro 3936
dne 3937
intro 3938
intro 3939
gen 3940
gen 3941
gen 3942
mp 121 3853 3943
intro 3944
spec 101 0 405
= 2970 1
subst 3947 5 1 405 3142
mp 2227 3946 3948
intro 3949
intro 3950
gen 3951
gen 3952
mp 106 3945 3953
intro 3954
spec 95 1 405
spec 3 1 405
mp 3 3956 3957
intro 3958
gen 3959
mp 98 3955 3960
intro 3961
= 2217 1
spec 90 0 405
mp 3963 3964 2233
intro 3965
gen 3966
mp 93 3962 3967
intro 3968
* 69 179
* 5 179
* 17 3971
= 3970 3972
imp 84 3973
all 3974
* 59 0
* 1 0
* 5 3977
= 3976 3978
ind 84
* 69 0
= 3981 1
* 5 0
* 17 0
= 3984 70
= 1 3983
mul0 1
law 3987
refl 3977
law 3989
subst 3986 3977 0 3988 3990
refl 3983
law 3992
subst 3985 0 3977 3991 3993
= 1 3984
mul0 5
law 3996
subst 3995 3983 0 3997 3993
subst 1119 3983 3978 3994 3998
mul0 59
law 4000
subst 3982 0 3978 3999 4001
mp 3979 3980 4002
* 2296 6
= 4004 1
+ 82 69
* 2296 5
+ 4007 2296
= 4008 1
+ 83 69
* 107 69
+ 4011 2296
= 4012 1
+ 59 5
* 17 4014
+ 69 17
* 107 4016
= 4017 258
* 17 6
= 1 4019
mulS 5 1
law 4021
refl 3971
law 4023
subst 4020 3971 4014 4022 4024
refl 4015
law 4026
subst 4018 4014 3971 4025 4027
= 1 4017
* 107 237
+ 4011 258
= 4030 4031
* 122 8
+ 359 1231
= 4033 4034
all 4035
spec 74 17 405
spec 4036 59 4037
spec 4032 5 4038
subst 4029 4015 4010 4039 4027
subst 4013 4015 3972 4028 4040
+ 1 2296
= 4008 4042
refl 4006
law 4044
subst 4043 82 83 405 4045
subst 4009 4010 3972 4041 4046
mulS 69 1
law 4048
subst 4005 4006 3972 4047 4049
intro 4050
gen 4051
mp 3975 4003 4052
gen 4053
gen 4054
mp 87 3969 4055
intro 4056
+ 107 17
* 4058 5
= 4059 1
* 1 18
* 5 4058
= 4062 1
+ 3481 64
+ 3342 3386
= 4065 1
+ 70 64
+ 143 3386
= 4068 2450
spec 66 1 405
spec 65 5 4070
refl 4067
law 4072
subst 4069 64 59 4071 4073
+ 1 3386
= 4065 4075
spec 65 17 4070
refl 4064
law 4078
subst 4076 3481 70 4077 4079
subst 4066 4067 77 4074 4080
* 5 108
+ 3342 59
= 4082 4083
spec 74 1 405
spec 73 17 4085
spec 4084 5 4086
subst 4063 4064 77 4081 4087
* 4058 1
* 1 4058
= 4089 4090
spec 66 18 405
spec 4091 1 4092
subst 4060 4061 77 4088 4093
gen 4094
gen 4095
gen 4096
mp 81 4057 4097
intro 4098
* 17 3122
* 17 179
+ 69 4101
= 4100 4102
imp 72 4103
all 4104
* 5 2217
+ 59 3983
= 4106 4107
ind 72
* 17 2226
= 4110 1
= 69 1
+ 59 0
+ 69 0
= 4114 237
refl 4113
law 4116
subst 4115 0 3983 3998 4117
= 1 4114
add0 59
law 4120
subst 4119 4113 59 4121 4117
subst 4112 4113 4107 4118 4122
= 4110 70
refl 4106
law 4125
subst 4124 2217 1 2233 4126
subst 4111 59 4107 4123 4127
mp 4108 4109 4128
* 107 3136
= 4130 1
* 17 9
s 18
* 107 4133
= 4134 1
+ 68 17
* 107 18
+ 4137 107
= 4138 1
+ 71 17
+ 2296 143
+ 4141 107
= 4142 1
+ 70 17
+ 69 4144
+ 143 107
+ 2296 4146
= 4147 2297
* 107 6
= 1 4149
mulS 17 1
law 4151
refl 4101
law 4153
subst 4150 4101 4144 4152 4154
refl 4145
law 4156
subst 4148 4144 4101 4155 4157
+ 4141 1
+ 2296 2450
= 4159 4160
+ 349 5
+ 4162 1
+ 349 8
= 4163 4164
all 4165
spec 23 69 405
spec 4166 70 4167
spec 4161 17 4168
subst 4143 4145 4102 4158 4169
= 4138 2855
refl 4136
law 4172
subst 4171 68 71 405 4173
subst 4139 4140 4102 4170 4174
mulS 17 8
law 4176
subst 4135 4136 4102 4175 4177
= 4130 258
addS 5 1
law 4180
refl 4100
law 4182
subst 4179 3122 9 4181 4183
subst 4131 4132 4102 4178 4184
intro 4185
gen 4186
mp 4105 4129 4187
gen 4188
gen 4189
mp 75 4099 4190
intro 4191
* 179 5
= 3971 4193
imp 65 4194
all 4195
= 3977 48
ind 65
= 3983 1
* 0 5
= 1 4200
spec 49 1 405
refl 48
law 4203
subst 4201 48 0 4202 4204
subst 4199 0 48 4205 3988
mp 4197 4198 4206
= 4019 1
= 4016 1
+ 64 5
* 6 17
= 1 4211
spec 62 1 405
spec 61 5 4213
refl 4193
law 4215
subst 4212 4193 4210 4214 4216
= 4016 42
refl 4014
law 4219
subst 4218 59 64 405 4220
subst 4209 4210 4193 4217 4221
subst 4208 4014 4193 4222 4022
intro 4223
gen 4224
mp 4196 4207 4225
gen 4226
mp 67 4192 4227
intro 4228
* 6 179
+ 3971 179
= 4230 4231
imp 61 4232
all 4233
+ 3977 0
= 2609 4235
ind 61
= 2613 1
+ 3983 0
= 1 4239
add0 3977
law 4241
refl 4235
law 4243
subst 4240 4235 3977 4242 4244
subst 1119 3977 4235 4245 3991
subst 4238 0 4235 4246 2617
mp 4236 4237 4247
* 154 6
= 4249 1
+ 1617 154
= 4251 1
+ 60 6
+ 69 5
+ 4254 154
= 4255 1
+ 60 5
s 4257
+ 4254 17
s 4259
= 4260 1
+ 4014 1
s 4262
+ 4016 5
s 4264
= 4265 1
+ 4014 179
+ 4016 6
= 4268 3124
refl 4267
law 4270
subst 4269 4014 3971 4025 4271
= 1 4268
addS 4014 1
law 4274
subst 4273 4267 4263 4275 4271
subst 4266 4267 4231 4272 4276
= 4260 179
+ 4254 1
+ 237 5
= 4279 4280
+ 2296 5
+ 4282 1
+ 2297 5
= 4283 4284
all 4285
spec 29 59 405
spec 4286 1 4287
spec 4281 5 4288
refl 4258
law 4290
subst 4278 4257 4262 4289 4291
subst 4261 4263 4231 4277 4292
addS 60 5
law 4294
subst 4256 4258 4231 4293 4295
= 4251 3128
subst 4297 58 60 405 2748
subst 4252 4253 4231 4296 4298
mulS 6 1
law 4300
subst 4250 2746 4231 4299 4301
intro 4302
gen 4303
mp 4234 4248 4304
gen 4305
mp 63 4229 4306
intro 4307
* 51 179
= 4309 179
imp 56 4310
all 4311
* 51 0
= 4313 0
ind 56
mul0 51
law 4316
mp 4314 4315 4317
* 51 6
= 4319 1
+ 55 51
* 51 5
+ 4322 51
= 4323 1
+ 55 0
s 4325
+ 4322 0
s 4327
= 4328 1
s 55
s 4322
= 4331 179
refl 4330
law 4333
subst 4332 55 1 405 4334
= 4328 179
add0 55
law 4337
refl 4326
law 4339
subst 4336 4325 55 4338 4340
subst 4329 4330 179 4335 4341
addS 55 0
law 4343
subst 4324 4326 179 4342 4344
mulS 51 1
law 4346
subst 4320 4321 179 4345 4347
intro 4348
gen 4349
mp 4312 4318 4350
mp 57 4308 4351
intro 4352
* 5 51
= 4354 1
+ 3977 1
+ 3983 5
= 4357 1
= 4357 13
refl 4356
law 4360
subst 4359 3977 0 3988 4361
subst 4358 2 1 3957 4362
mulS 1 0
law 4364
subst 4355 4356 1 4363 4365
gen 4366
mp 54 4353 4367
intro 4368
* 0 179
= 4370 0
imp 49 4371
all 4372
* 0 0
= 4374 0
ind 49
mul0 0
law 4377
mp 4375 4376 4378
* 0 6
= 4380 1
+ 48 0
+ 4200 0
= 4383 1
add0 48
law 4385
subst 4384 48 0 405 4386
mulS 0 1
law 4388
subst 4381 4382 0 4387 4389
intro 4390
gen 4391
mp 4373 4379 4392
mp 50 4369 4393
intro 4394
= 108 25
imp 4396 1240
= 123 8
imp 4398 1321
all 4399
spec 40 17 405
spec 4400 5 4401
spec 4397 1 4402
= 130 1
= 3235 1
spec 14 5 2889
subst 4405 13 8 4406 405
subst 4404 42 8 4407 3278
mp 36 4403 4408
intro 4409
gen 4410
gen 4411
gen 4412
mp 47 4395 4413
intro 4414
+ 17 179
= 4416 3122
imp 4417 37
imp 38 4418
all 4419
= 2226 2217
imp 4421 99
ind 38
subst 3947 2217 1 2233 405
subst 366 2226 1 4424 3145
intro 4425
mp 4422 4423 4426
= 3230 9
inj 25 8
law 4429
+ 107 6
= 4431 1
subst 4432 3122 9 4181 405
= 1 4431
addS 17 1
law 4435
refl 4416
law 4437
subst 4434 4416 3230 4436 4438
subst 3233 4416 9 4433 4439
mp 4428 4430 4440
mp 36 405 4441
intro 4442
intro 4443
gen 4444
mp 4420 4427 4445
gen 4446
gen 4447
mp 41 4415 4448
intro 4449
+ 107 18
= 4451 1
+ 4058 5
= 4453 1
+ 3761 1
+ 17 107
+ 4456 1
+ 17 108
= 4457 4458
spec 3739 17 3740
spec 4459 1 4460
= 4453 13
spec 3246 5 3247
refl 19
law 4464
subst 4462 18 3761 4463 4465
subst 4454 4455 31 4461 4466
= 1 4453
+ 4058 1
+ 107 25
= 4469 4470
= 3872 3782
all 4472
spec 23 17 405
spec 4473 5 4474
spec 4471 1 4475
subst 4468 19 20 4476 4465
subst 4452 19 31 4467 4477
gen 4478
gen 4479
gen 4480
mp 35 4450 4481
intro 4482
+ 17 13
+ 130 17
= 1 4485
spec 4473 1 4474
spec 3738 5 4487
refl 26
law 4489
subst 4486 26 4484 4488 4490
= 4451 108
refl 20
law 4493
subst 4492 8 13 3156 4494
subst 4452 4484 26 4491 4495
subst 4454 20 26 4496 4476
gen 4497
gen 4498
gen 4499
mp 30 4483 4500
intro 4501
+ 18 179
+ 17 3122
= 4503 4504
imp 21 4505
all 4506
+ 8 0
+ 5 2217
= 4508 4509
ind 21
+ 18 0
= 4512 1
= 18 25
= 1 2226
refl 2217
law 4516
subst 4515 2217 1 2233 4517
refl 8
law 4519
subst 4514 1 2217 4518 4520
add0 8
law 4522
subst 4513 8 4509 4521 4523
mp 4510 4511 4524
+ 4058 6
= 4526 1
s 19
s 4453
= 4529 1
s 20
s 4451
= 4532 1
+ 17 9
+ 107 4133
= 4535 108
= 1 3136
subst 4537 3122 9 4181 3203
refl 4534
law 4539
subst 4536 9 3122 4538 4540
= 1 4535
addS 17 8
law 4543
subst 4542 4534 4531 4544 4540
subst 4533 4534 4504 4541 4545
= 4529 179
refl 4528
law 4548
subst 4547 19 20 405 4549
subst 4530 4531 4504 4546 4550
addS 18 1
law 4552
subst 4527 4528 4504 4551 4553
intro 4554
gen 4555
mp 4507 4525 4556
gen 4557
gen 4558
mp 24 4502 4559
intro 4560
+ 179 5
= 3122 4562
imp 14 4563
all 4564
= 2217 2
ind 14
+ 0 5
= 1 4568
refl 2
law 4570
subst 4569 2 1 3957 4571
subst 2227 1 2 4572 2233
mp 4566 4567 4573
= 4133 1
s 13
+ 6 17
= 1 4577
spec 11 1 405
spec 10 5 4579
refl 4562
law 4581
subst 4578 4562 4576 4580 4582
= 4133 179
refl 9
law 4585
subst 4584 8 13 405 4586
subst 4575 4576 4562 4583 4587
subst 3137 9 4562 4588 4181
intro 4589
gen 4590
mp 4565 4574 4591
gen 4592
mp 16 4561 4593
intro 4594
+ 6 179
s 3122
= 4596 4597
imp 10 4598
all 4599
+ 179 0
= 4601 2894
ind 10
+ 6 0
= 4604 1
subst 3076 1 2217 4518 3098
add0 179
law 4607
subst 4605 179 2894 4606 4608
mp 4602 4603 4609
+ 154 6
= 4611 1
s 7
s 3138
= 4614 1
s 9
s 4133
= 4617 179
refl 4616
law 4619
subst 4618 9 3122 4538 4620
= 4614 179
refl 4613
law 4623
subst 4622 7 9 405 4624
subst 4615 4616 4597 4621 4625
addS 6 1
law 4627
subst 4612 4613 4597 4626 4628
intro 4629
gen 4630
mp 4600 4610 4631
gen 4632
mp 12 4595 4633
intro 4634
+ 0 179
= 4636 179
imp 3 4637
all 4638
+ 0 0
= 4640 0
ind 3
add0 0
law 4643
mp 4641 4642 4644
+ 0 6
= 4646 1
s 2
s 4568
= 4649 179
refl 4648
law 4651
subst 4650 2 1 405 4652
addS 0 1
law 4654
subst 4647 4648 179 4653 4655
intro 4656
gen 4657
mp 4639 4645 4658
mp 4 4635 4659"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (((n3 = n1) → ((n4 = n2) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((n4 = 0) → (((((n2 = 0) → ((((n0 = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False)) → ((((n2 = 0) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 = 0) → (n7 = n2)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n7 + n9) = n0) → False)) → False) → ((n7 + n8) = n0)) → ((((∀ n9 : Nat, (((n0 + n9) = n7) → False)) → False) → (n8 = 0)) → False)) → False) → ((((n0 = 0) → (n3 = n8)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n3) = n8) → False)) → False) → False)) → False)) → False)) → False)))))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (((n5 = n1) → ((n6 = n2) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((n6 = 0) → (((((n2 = 0) → ((((n0 = 0) → (n5 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False)) → ((((n2 = 0) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 = 0) → (n7 = n2)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n7 + n9) = n0) → False)) → False) → ((n7 + n8) = n0)) → ((((∀ n9 : Nat, (((n0 + n9) = n7) → False)) → False) → (n8 = 0)) → False)) → False) → ((((n0 = 0) → (n5 = n8)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n5) = n8) → False)) → False) → False)) → False)) → False)) → False)))))) → False)) → False) → False)) → False)) → False)) → False) → (((n3 = n5) → ((n4 = n6) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → ((n3 = n1) ∧ (n4 = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((n4 = 0) ∧ (((n2 = 0) → (((n0 = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1)))))) ∧ (((n2 = 0) → False) → (∀ n7 : Nat, (∀ n8 : Nat, ((((n0 = 0) → (n7 = n2)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n7) = n2))))) → ((((∃ n9 : Nat, ((n7 + n9) = n0)) → ((n7 + n8) = n0)) ∧ ((∃ n9 : Nat, ((n0 + n9) = n7)) → (n8 = 0))) → (((n0 = 0) → (n3 = n8)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n3) = n8)))))))))))))) → ((((n0 = 0) → ((n5 = n1) ∧ (n6 = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((n6 = 0) ∧ (((n2 = 0) → (((n0 = 0) → (n5 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = n1)))))) ∧ (((n2 = 0) → False) → (∀ n7 : Nat, (∀ n8 : Nat, ((((n0 = 0) → (n7 = n2)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n7) = n2))))) → ((((∃ n9 : Nat, ((n7 + n9) = n0)) → ((n7 + n8) = n0)) ∧ ((∃ n9 : Nat, ((n0 + n9) = n7)) → (n8 = 0))) → (((n0 = 0) → (n5 = n8)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n5) = n8)))))))))))))) → ((n3 = n5) ∧ (n4 = n6))))))))))) :=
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
