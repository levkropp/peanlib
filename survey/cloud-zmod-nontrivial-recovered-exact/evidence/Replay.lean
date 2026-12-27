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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
= 11 5
imp 12 7
all 13
imp 14 7
= 0 1
imp 16 7
imp 17 7
imp 10 18
imp 19 7
imp 20 7
imp 15 21
imp 22 7
imp 10 23
all 24
= 3 0
imp 26 7
imp 27 15
all 28
imp 29 7
imp 17 30
imp 31 7
imp 32 7
imp 25 33
imp 34 7"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 136 135
imp 98 149
all 150
all 151
+ 51 1
= 153 6
imp 154 89
all 155
imp 156 89
all 157
s 51
+ 159 1
= 160 5
imp 161 89
all 162
imp 163 89
= 153 5
imp 165 89
all 166
imp 167 89
= 0 51
imp 169 89
imp 170 89
imp 164 171
imp 172 89
imp 173 89
imp 168 174
imp 175 89
imp 164 176
all 177
imp 141 168
all 179
imp 180 89
imp 170 181
imp 182 89
hyp
mp 178 184 184
mp 170 184 184
mp 180 186 184
intro 187
mp 183 185 188
intro 189
intro 190
= 0 1
imp 192 89
imp 193 168
imp 92 194
spec 151 0 184
spec 195 1 196
spec 92 1 184
mp 92 197 198
refl 0
law 200
subst 140 0 1 184 201
mp 140 184 202
intro 203
mp 193 199 204
intro 205
gen 206
mp 180 191 207
intro 208
= 153 51
imp 210 89
all 211
imp 212 89
imp 168 193
spec 138 0 184
spec 214 51 215
spec 157 0 184
mp 213 216 217
mp 170 209 218
intro 219
= 153 159
imp 221 89
all 222
imp 223 89
imp 164 168
imp 224 225
= 153 17
imp 227 89
all 228
imp 229 89
imp 98 168
imp 230 231
all 232
spec 115 51 184
spec 233 159 234
spec 226 1 235
= 2 51
imp 237 89
all 238
imp 239 89
imp 92 157
spec 124 0 184
spec 241 51 242
spec 92 51 184
mp 240 243 244
mp 224 236 245
mp 164 246 184
mp 168 184 247
mp 164 184 184
mp 170 249 218
intro 250
mp 173 248 251
intro 252
intro 253
gen 254
mp 178 220 255
intro 256
spec 241 1 242
mp 92 258 198
gen 259
mp 158 257 260
intro 261
s 102
+ 263 1
= 264 17
imp 265 89
all 266
imp 267 89
spec 147 1 184
mp 141 269 184
v n4
s 271
+ 272 1
= 273 102
imp 274 89
all 275
imp 276 89
spec 275 1 184
+ 272 5
= 279 1
+ 102 5
= 1 102
+ 271 17
= 1 283
refl 281
law 285
subst 284 281 17 184 286
refl 17
law 288
subst 282 17 281 287 289
+ 271 1
= 279 291
= 1 17
refl 5
law 294
subst 293 5 142 184 295
+ 1 102
+ 51 297
+ 102 142
+ 271 6
= 1 300
= 300 1
+ 102 153
+ 51 5
+ 271 304
= 305 1
+ 51 103
+ 271 5
+ 51 308
= 309 153
+ 1 271
= 291 311
spec 15 102 184
spec 312 1 313
refl 307
law 315
subst 310 103 297 314 316
+ 271 153
+ 51 291
= 318 319
v n5
+ 321 8
+ 321 1
+ 5 323
= 322 324
all 325
spec 34 102 184
spec 326 51 327
spec 320 1 328
subst 306 307 298 317 329
= 300 291
= 6 1
+ 1 51
spec 15 1 184
spec 14 51 334
+ 5 51
= 1 336
= 336 1
+ 1 0
s 339
+ 5 0
s 341
= 342 142
add0 1
law 344
refl 340
law 346
subst 343 339 1 345 347
addS 1 0
law 349
subst 338 340 142 348 350
refl 333
law 352
subst 337 333 142 351 353
subst 332 333 153 335 354
refl 299
law 356
subst 331 142 153 355 357
subst 302 303 298 330 358
subst 301 299 298 359 357
+ 51 102
+ 361 1
+ 51 271
+ 363 5
= 364 1
+ 363 1
= 366 319
+ 304 1
+ 51 8
= 368 369
all 370
spec 23 51 184
spec 371 102 372
spec 367 1 373
subst 365 307 298 317 374
= 279 13
= 272 1
+ 102 51
spec 312 51 313
+ 271 51
= 1 380
= 380 1
+ 102 0
s 383
+ 271 0
s 385
= 386 142
add0 102
law 388
refl 384
law 390
subst 387 383 102 389 391
addS 102 0
law 393
subst 382 384 263 392 394
refl 378
law 396
subst 381 378 263 395 397
subst 377 378 361 379 398
refl 264
law 400
subst 376 263 361 399 401
subst 280 362 298 375 402
subst 280 298 299 360 403
subst 292 142 5 296 404
subst 280 281 17 290 405
mp 265 278 406
intro 407
mp 277 184 408
intro 409
gen 410
mp 145 270 411
intro 412
dne 413
mp 268 184 414
intro 415
= 102 1
= 102 103
= 1 5
refl 1
law 420
subst 419 1 0 184 421
= 1 383
+ 17 0
add0 17
law 425
refl 424
law 427
subst 423 424 17 426 428
subst 418 0 1 422 429
subst 417 25 5 184 430
mp 37 184 431
intro 432
dne 433
mp 268 184 434
intro 435
mp 141 416 436
intro 437
dne 438
mp 268 184 439
intro 440
gen 441
mp 97 184 442
intro 443
dne 444
intro 445
intro 446
gen 447
gen 448
mp 152 262 449
intro 450
= 142 0
imp 452 89
= 6 142
imp 454 89
all 455
imp 456 89
imp 453 457
imp 147 458
all 459
= 0 0
imp 461 89
= 0 142
imp 463 89
all 464
imp 465 89
imp 462 466
ind 147
mp 461 184 201
intro 469
dne 470
intro 471
mp 467 468 472
= 142 142
spec 455 1 184
refl 142
law 476
mp 474 475 477
intro 478
intro 479
intro 480
gen 481
mp 460 473 482
mp 148 451 483
intro 484
= 118 17
imp 486 89
all 487
imp 488 89
spec 130 5 184
= 8 17
imp 491 89
all 492
imp 493 89
= 264 5
imp 495 89
all 496
imp 497 89
imp 98 498
imp 268 499
= 273 17
imp 501 89
all 502
imp 503 89
= 273 5
imp 505 89
all 506
imp 507 89
imp 98 508
imp 504 509
all 510
spec 115 6 184
spec 511 1 512
spec 500 5 513
mp 135 514 184
spec 100 1 184
spec 99 5 516
subst 293 5 1 184 295
mp 419 517 518
mp 494 515 519
mp 489 490 520
intro 521
intro 522
gen 523
gen 524
mp 139 485 525
intro 526
nz 1
law 528
+ 5 142
= 530 341
+ 1 6
= 532 339
= 6 0
imp 533 534
+ 1 117
= 536 13
= 117 5
imp 537 538
all 539
spec 46 142 184
spec 540 0 541
spec 535 5 542
+ 17 6
= 544 1
+ 117 5
= 546 1
= 1 424
add0 5
law 549
refl 341
law 551
subst 548 341 5 550 552
subst 547 5 341 553 184
+ 51 13
= 1 546
+ 51 17
+ 557 5
= 558 1
+ 51 18
= 560 153
= 25 42
spec 15 5 184
spec 562 1 563
refl 369
law 565
subst 561 8 13 564 566
+ 557 1
+ 51 25
= 568 569
spec 371 5 372
spec 570 1 571
subst 559 369 555 567 572
= 546 13
= 117 1
spec 562 51 563
+ 17 51
= 1 577
= 577 1
s 424
= 580 142
refl 342
law 582
subst 581 341 5 550 583
addS 5 0
law 585
subst 579 342 6 584 586
refl 336
law 588
subst 578 336 6 587 589
subst 575 336 304 576 590
refl 7
law 592
subst 574 6 304 591 593
subst 547 368 555 573 594
subst 556 7 555 595 593
+ 5 153
+ 17 304
= 598 1
+ 17 153
= 600 569
+ 102 8
+ 5 103
= 602 603
all 604
spec 34 5 184
spec 605 51 606
spec 601 1 607
subst 599 369 555 567 608
= 544 25
refl 530
law 611
subst 610 142 153 355 612
subst 545 597 555 609 613
subst 545 555 7 596 614
subst 545 7 341 554 615
mp 531 543 616
mp 452 529 617
mp 89 184 618
intro 619
gen 620
mp 128 184 621
intro 622
dne 623
intro 624
gen 625
mp 131 527 626
intro 627
= 264 117
imp 629 89
all 630
imp 631 89
spec 630 1 184
+ 263 5
= 634 142
= 1 281
refl 25
law 637
subst 636 25 5 184 638
subst 293 5 25 639 295
= 634 1
+ 51 42
s 25
s 281
= 1 644
= 644 1
+ 42 51
+ 5 102
+ 648 51
= 649 1
+ 1 557
= 597 369
spec 34 1 184
spec 33 51 653
spec 652 17 654
+ 1 577
+ 5 378
= 657 8
= 103 297
spec 15 17 184
spec 659 51 660
refl 656
law 662
subst 658 577 557 661 663
+ 648 1
= 665 603
spec 23 1 184
spec 22 17 667
spec 666 51 668
subst 650 656 651 664 669
subst 650 651 642 655 670
s 42
= 1 649
+ 42 0
s 674
+ 648 0
s 676
= 677 142
add0 42
law 679
refl 675
law 681
subst 678 674 42 680 682
addS 42 0
law 684
subst 650 675 672 683 685
refl 647
law 687
subst 673 647 672 686 688
= 644 142
spec 659 1 660
refl 643
law 692
subst 690 25 42 691 693
subst 646 672 647 689 694
subst 646 647 642 671 695
subst 645 643 642 696 693
+ 361 5
= 698 1
+ 51 281
= 700 153
refl 569
law 702
subst 701 25 42 691 703
= 362 307
spec 371 17 372
spec 705 1 706
subst 699 569 642 704 707
= 634 13
= 263 1
= 1 378
= 378 1
= 384 142
refl 580
law 714
subst 713 424 17 426 715
addS 17 0
law 717
subst 712 580 117 716 718
refl 577
law 720
subst 711 577 117 719 721
subst 710 577 557 661 722
refl 118
law 724
subst 709 117 557 723 725
subst 641 568 642 708 726
subst 641 642 643 697 727
subst 635 25 5 640 728
mp 119 633 729
intro 730
mp 632 184 731
intro 732
gen 733
mp 97 184 734
intro 735
dne 736
intro 737
gen 738
gen 739
mp 125 628 740
intro 741
= 291 17
imp 743 89
all 744
imp 745 89
= 323 102
imp 747 89
all 748
imp 749 89
+ 271 8
= 751 17
spec 748 8 184
+ 321 18
= 754 1
= 1 308
refl 103
law 757
subst 756 103 17 184 758
subst 282 17 103 759 289
= 754 13
= 1 271
+ 321 17
= 1 763
refl 308
law 765
subst 764 308 102 184 766
refl 102
law 768
subst 762 102 308 767 769
+ 5 271
+ 1 771
+ 308 1
+ 763 5
= 1 774
= 774 1
+ 771 1
+ 17 321
+ 778 5
= 779 1
+ 5 311
spec 605 1 606
spec 32 271 782
+ 5 291
+ 321 5
+ 17 785
= 786 25
+ 1 321
= 323 788
spec 15 271 184
spec 789 1 790
refl 784
law 792
subst 787 291 311 791 793
+ 778 1
+ 17 323
= 795 796
+ 281 1
= 798 602
all 799
spec 23 5 184
spec 800 271 801
spec 797 1 802
subst 780 784 781 794 803
subst 780 781 772 783 804
= 774 13
spec 789 5 790
refl 773
law 808
subst 806 308 771 807 809
subst 776 777 772 805 810
subst 775 773 772 811 809
+ 271 13
+ 5 17
+ 321 814
= 815 1
+ 1 308
+ 5 763
= 818 8
refl 817
law 820
subst 819 308 771 807 821
v n6
+ 823 8
+ 823 1
+ 5 825
= 824 826
all 827
spec 34 271 184
spec 828 1 829
spec 325 5 830
subst 816 817 772 822 831
= 754 323
refl 751
law 834
subst 833 8 13 564 835
subst 755 813 772 832 836
subst 755 772 773 812 837
subst 761 308 102 770 838
subst 755 103 17 760 839
mp 752 753 840
intro 841
mp 750 184 842
intro 843
gen 844
mp 106 184 845
intro 846
dne 847
mp 746 184 848
intro 849
gen 850
mp 106 184 851
intro 852
dne 853
intro 854
intro 855
gen 856
gen 857
gen 858
mp 116 742 859
intro 860
= 341 1
spec 96 0 184
= 424 1
subst 864 5 1 184 550
mp 862 863 865
intro 866
intro 867
gen 868
gen 869
mp 101 861 870
intro 871
spec 90 1 184
spec 3 1 184
mp 3 873 874
intro 875
gen 876
mp 93 872 877
intro 878
* 69 142
* 5 142
* 17 881
= 880 882
imp 84 883
all 884
* 59 0
* 1 0
* 5 887
= 886 888
ind 84
* 69 0
= 891 1
* 5 0
* 17 0
= 894 70
= 1 893
mul0 1
law 897
refl 887
law 899
subst 896 887 0 898 900
refl 893
law 902
subst 895 0 887 901 903
= 1 894
mul0 5
law 906
subst 905 893 0 907 903
subst 192 893 888 904 908
mul0 59
law 910
subst 892 0 888 909 911
mp 889 890 912
* 102 17
* 914 6
= 915 1
+ 82 69
* 914 5
+ 918 914
= 919 1
+ 83 69
* 102 69
+ 922 914
= 923 1
+ 59 5
* 17 925
+ 69 17
* 102 927
* 102 1
= 928 929
* 17 6
= 1 931
mulS 5 1
law 933
refl 881
law 935
subst 932 881 925 934 936
refl 926
law 938
subst 930 925 881 937 939
= 1 928
+ 69 1
* 102 942
+ 922 929
= 943 944
* 271 8
* 271 5
* 271 1
+ 947 948
= 946 949
all 950
spec 74 17 184
spec 951 59 952
spec 945 5 953
subst 941 926 921 954 939
subst 924 926 882 940 955
+ 1 914
= 919 957
refl 917
law 959
subst 958 82 83 184 960
subst 920 921 882 956 961
mulS 69 1
law 963
subst 916 917 882 962 964
intro 965
gen 966
mp 885 913 967
gen 968
gen 969
mp 87 879 970
intro 971
+ 102 17
* 973 5
= 974 1
* 1 18
* 5 973
= 977 1
* 1 17
+ 979 64
* 5 102
* 5 17
+ 981 982
= 983 1
+ 70 64
* 102 5
+ 986 982
+ 986 1
= 987 988
spec 66 1 184
spec 65 5 990
refl 985
law 992
subst 989 64 59 991 993
+ 1 982
= 983 995
spec 65 17 990
refl 980
law 998
subst 996 979 70 997 999
subst 984 985 77 994 1000
* 5 103
+ 981 59
= 1002 1003
spec 74 1 184
spec 73 17 1005
spec 1004 5 1006
subst 978 980 77 1001 1007
* 973 1
* 1 973
= 1009 1010
spec 66 18 184
spec 1011 1 1012
subst 975 976 77 1008 1013
gen 1014
gen 1015
gen 1016
mp 81 972 1017
intro 1018
* 17 530
* 17 142
+ 69 1021
= 1020 1022
imp 72 1023
all 1024
* 5 339
+ 59 893
= 1026 1027
ind 72
* 17 341
= 1030 1
= 69 1
+ 59 0
+ 69 0
= 1034 942
refl 1033
law 1036
subst 1035 0 893 908 1037
= 1 1034
add0 59
law 1040
subst 1039 1033 59 1041 1037
subst 1032 1033 1027 1038 1042
= 1030 70
refl 1026
law 1045
subst 1044 339 1 345 1046
subst 1031 59 1027 1043 1047
mp 1028 1029 1048
* 102 544
= 1050 1
* 17 9
s 18
* 102 1053
= 1054 1
+ 68 17
* 102 18
+ 1057 102
= 1058 1
+ 71 17
+ 914 986
+ 1061 102
= 1062 1
+ 70 17
+ 69 1064
+ 986 102
+ 914 1066
+ 914 1
= 1067 1068
* 102 6
= 1 1070
mulS 17 1
law 1072
refl 1021
law 1074
subst 1071 1021 1064 1073 1075
refl 1065
law 1077
subst 1069 1064 1021 1076 1078
+ 1061 1
+ 914 988
= 1080 1081
* 271 102
+ 1083 5
+ 1084 1
+ 1083 8
= 1085 1086
all 1087
spec 23 69 184
spec 1088 70 1089
spec 1082 17 1090
subst 1063 1065 1022 1079 1091
= 1058 297
refl 1056
law 1094
subst 1093 68 71 184 1095
subst 1059 1060 1022 1092 1096
mulS 17 8
law 1098
subst 1055 1056 1022 1097 1099
= 1050 929
addS 5 1
law 1102
refl 1020
law 1104
subst 1101 530 9 1103 1105
subst 1051 1052 1022 1100 1106
intro 1107
gen 1108
mp 1025 1049 1109
gen 1110
gen 1111
mp 75 1019 1112
intro 1113
* 142 5
= 881 1115
imp 65 1116
all 1117
= 887 48
ind 65
= 893 1
* 0 5
= 1 1122
spec 49 1 184
refl 48
law 1125
subst 1123 48 0 1124 1126
subst 1121 0 48 1127 898
mp 1119 1120 1128
= 931 1
= 927 1
+ 64 5
* 6 17
= 1 1133
spec 62 1 184
spec 61 5 1135
refl 1115
law 1137
subst 1134 1115 1132 1136 1138
= 927 42
refl 925
law 1141
subst 1140 59 64 184 1142
subst 1131 1132 1115 1139 1143
subst 1130 925 1115 1144 934
intro 1145
gen 1146
mp 1118 1129 1147
gen 1148
mp 67 1114 1149
intro 1150
* 6 142
+ 881 142
= 1152 1153
imp 61 1154
all 1155
* 142 0
+ 887 0
= 1157 1158
ind 61
* 6 0
= 1161 1
+ 893 0
= 1 1163
add0 887
law 1165
refl 1158
law 1167
subst 1164 1158 887 1166 1168
subst 192 887 1158 1169 901
mul0 142
law 1171
subst 1162 0 1158 1170 1172
mp 1159 1160 1173
* 117 6
= 1175 1
+ 58 6
* 117 5
+ 1178 117
= 1179 1
+ 60 6
+ 69 5
+ 1182 117
= 1183 1
+ 60 5
s 1185
+ 1182 17
s 1187
= 1188 1
+ 925 1
s 1190
+ 927 5
s 1192
= 1193 1
+ 925 142
+ 927 6
= 1196 532
refl 1195
law 1198
subst 1197 925 881 937 1199
= 1 1196
addS 925 1
law 1202
subst 1201 1195 1191 1203 1199
subst 1194 1195 1153 1200 1204
= 1188 142
+ 1182 1
+ 942 5
= 1207 1208
+ 914 5
+ 1210 1
+ 1068 5
= 1211 1212
all 1213
spec 29 59 184
spec 1214 1 1215
spec 1209 5 1216
refl 1186
law 1218
subst 1206 1185 1190 1217 1219
subst 1189 1191 1153 1205 1220
addS 60 5
law 1222
subst 1184 1186 1153 1221 1223
= 1179 536
refl 1177
law 1226
subst 1225 58 60 184 1227
subst 1180 1181 1153 1224 1228
mulS 6 1
law 1230
subst 1176 1177 1153 1229 1231
intro 1232
gen 1233
mp 1156 1174 1234
gen 1235
mp 63 1151 1236
intro 1237
* 51 142
= 1239 142
imp 56 1240
all 1241
* 51 0
= 1243 0
ind 56
mul0 51
law 1246
mp 1244 1245 1247
* 51 6
= 1249 1
+ 55 51
* 51 5
+ 1252 51
= 1253 1
+ 55 0
s 1255
+ 1252 0
s 1257
= 1258 1
s 55
s 1252
= 1261 142
refl 1260
law 1263
subst 1262 55 1 184 1264
= 1258 142
add0 55
law 1267
refl 1256
law 1269
subst 1266 1255 55 1268 1270
subst 1259 1260 142 1265 1271
addS 55 0
law 1273
subst 1254 1256 142 1272 1274
mulS 51 1
law 1276
subst 1250 1251 142 1275 1277
intro 1278
gen 1279
mp 1242 1248 1280
mp 57 1238 1281
intro 1282
* 5 51
= 1284 1
+ 887 1
+ 893 5
= 1287 1
= 1287 13
refl 1286
law 1290
subst 1289 887 0 898 1291
subst 1288 2 1 874 1292
mulS 1 0
law 1294
subst 1285 1286 1 1293 1295
gen 1296
mp 54 1283 1297
intro 1298
* 0 142
= 1300 0
imp 49 1301
all 1302
* 0 0
= 1304 0
ind 49
mul0 0
law 1307
mp 1305 1306 1308
* 0 6
= 1310 1
+ 48 0
+ 1122 0
= 1313 1
add0 48
law 1315
subst 1314 48 0 184 1316
mulS 0 1
law 1318
subst 1311 1312 0 1317 1319
intro 1320
gen 1321
mp 1303 1309 1322
mp 50 1299 1323
intro 1324
= 103 25
= 102 17
imp 1326 1327
= 291 8
= 271 5
imp 1329 1330
all 1331
spec 40 17 184
spec 1332 5 1333
spec 1328 1 1334
= 281 1
= 648 1
spec 14 5 334
subst 1337 13 8 1338 184
subst 1336 42 8 1339 691
mp 36 1335 1340
intro 1341
gen 1342
gen 1343
gen 1344
mp 47 1325 1345
intro 1346
+ 17 142
= 1348 530
imp 1349 37
imp 38 1350
all 1351
= 341 339
imp 1353 94
ind 38
= 17 1
subst 864 339 1 345 184
subst 1356 341 1 1357 553
intro 1358
mp 1354 1355 1359
= 643 9
inj 25 8
law 1362
+ 102 6
= 1364 1
subst 1365 530 9 1103 184
= 1 1364
addS 17 1
law 1368
refl 1348
law 1370
subst 1367 1348 643 1369 1371
subst 646 1348 9 1366 1372
mp 1361 1363 1373
mp 36 184 1374
intro 1375
intro 1376
gen 1377
mp 1352 1360 1378
gen 1379
gen 1380
mp 41 1347 1381
intro 1382
+ 102 18
= 1384 1
+ 973 5
= 1386 1
+ 814 1
+ 17 102
+ 1389 1
+ 17 103
= 1390 1391
spec 800 17 801
spec 1392 1 1393
= 1386 13
spec 659 5 660
refl 19
law 1397
subst 1395 18 814 1396 1398
subst 1387 1388 31 1394 1399
= 1 1386
+ 973 1
+ 102 25
= 1402 1403
= 773 751
all 1405
spec 23 17 184
spec 1406 5 1407
spec 1404 1 1408
subst 1401 19 20 1409 1398
subst 1385 19 31 1400 1410
gen 1411
gen 1412
gen 1413
mp 35 1383 1414
intro 1415
+ 17 13
+ 281 17
= 1 1418
spec 1406 1 1407
spec 799 5 1420
refl 26
law 1422
subst 1419 26 1417 1421 1423
= 1384 103
refl 20
law 1426
subst 1425 8 13 564 1427
subst 1385 1417 26 1424 1428
subst 1387 20 26 1429 1409
gen 1430
gen 1431
gen 1432
mp 30 1416 1433
intro 1434
+ 18 142
+ 17 530
= 1436 1437
imp 21 1438
all 1439
+ 8 0
+ 5 339
= 1441 1442
ind 21
+ 18 0
= 1445 1
= 18 25
= 1 341
refl 339
law 1449
subst 1448 339 1 345 1450
refl 8
law 1452
subst 1447 1 339 1451 1453
add0 8
law 1455
subst 1446 8 1442 1454 1456
mp 1443 1444 1457
+ 973 6
= 1459 1
s 19
s 1386
= 1462 1
s 20
s 1384
= 1465 1
+ 17 9
+ 102 1053
= 1468 103
= 1 544
subst 1470 530 9 1103 612
refl 1467
law 1472
subst 1469 9 530 1471 1473
= 1 1468
addS 17 8
law 1476
subst 1475 1467 1464 1477 1473
subst 1466 1467 1437 1474 1478
= 1462 142
refl 1461
law 1481
subst 1480 19 20 184 1482
subst 1463 1464 1437 1479 1483
addS 18 1
law 1485
subst 1460 1461 1437 1484 1486
intro 1487
gen 1488
mp 1440 1458 1489
gen 1490
gen 1491
mp 24 1435 1492
intro 1493
+ 142 5
= 530 1495
imp 14 1496
all 1497
= 339 2
ind 14
+ 0 5
= 1 1501
refl 2
law 1503
subst 1502 2 1 874 1504
subst 862 1 2 1505 345
mp 1499 1500 1506
= 1053 1
s 13
+ 6 17
= 1 1510
spec 11 1 184
spec 10 5 1512
refl 1495
law 1514
subst 1511 1495 1509 1513 1515
= 1053 142
refl 9
law 1518
subst 1517 8 13 184 1519
subst 1508 1509 1495 1516 1520
subst 545 9 1495 1521 1103
intro 1522
gen 1523
mp 1498 1507 1524
gen 1525
mp 16 1494 1526
intro 1527
+ 6 142
s 530
= 1529 1530
imp 10 1531
all 1532
+ 142 0
= 1534 340
ind 10
+ 6 0
= 1537 1
subst 454 1 339 1451 477
add0 142
law 1540
subst 1538 142 340 1539 1541
mp 1535 1536 1542
+ 117 6
= 1544 1
s 7
s 546
= 1547 1
s 9
s 1053
= 1550 142
refl 1549
law 1552
subst 1551 9 530 1471 1553
= 1547 142
refl 1546
law 1556
subst 1555 7 9 184 1557
subst 1548 1549 1530 1554 1558
addS 6 1
law 1560
subst 1545 1546 1530 1559 1561
intro 1562
gen 1563
mp 1533 1543 1564
gen 1565
mp 12 1528 1566
intro 1567
+ 0 142
= 1569 142
imp 3 1570
all 1571
+ 0 0
= 1573 0
ind 3
add0 0
law 1576
mp 1574 1575 1577
+ 0 6
= 1579 1
s 2
s 1501
= 1582 142
refl 1581
law 1584
subst 1583 2 1 184 1585
addS 0 1
law 1587
subst 1580 1581 142 1586 1588
intro 1589
gen 1590
mp 1572 1578 1591
mp 4 1568 1592"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((0 = (Nat.succ 0)) → False) → False)) → False) → False)) → False))) → (((((0 = (Nat.succ 0)) → False) → ((∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ ((0 = (Nat.succ 0)) → False))))) ∧ (((0 = (Nat.succ 0)) → False) ∧ (∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))))) :=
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
