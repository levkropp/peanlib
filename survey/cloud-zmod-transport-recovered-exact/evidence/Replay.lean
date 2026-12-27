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
  peanis_table% "v n5
v n4
= 0 1
v n3
v n2
* 3 4
z
= 5 6
v n1
v n0
* 8 9
= 10 6
+ 3 9
+ 4 8
= 12 13
+ 3 4
+ 8 9
= 15 16
imp 14 17
imp 11 18
imp 7 19
imp 2 20
all 21
all 22
all 23
all 24
all 25
all 26
v n10
v n9
= 28 29
v n8
= 29 31
v n7
v n6
* 33 34
= 35 6
* 0 1
= 37 6
+ 33 1
+ 34 0
= 39 40
+ 0 4
+ 1 3
= 42 43
+ 33 9
+ 34 8
= 45 46
= 3 8
= 4 9
bot
imp 49 50
imp 48 51
imp 52 50
imp 47 53
imp 44 54
imp 41 55
imp 11 56
imp 7 57
imp 38 58
imp 36 59
imp 32 60
imp 30 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69
all 70
all 71
all 72
imp 73 50
imp 27 74
imp 75 50"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 28 8
imp 88 83
all 89
imp 90 83
s 20
+ 92 0
= 93 9
imp 94 83
all 95
imp 96 83
imp 91 97
all 98
all 99
= 0 1
imp 101 83
s 0
= 8 103
imp 104 83
all 105
imp 106 83
imp 102 107
all 108
imp 91 83
= 11 20
imp 111 83
all 112
imp 113 83
imp 110 114
all 115
all 116
= 11 1
imp 118 101
all 119
all 120
v n3
+ 122 0
= 123 20
imp 124 83
all 125
imp 126 83
* 20 103
* 8 103
= 128 129
imp 130 40
imp 127 131
all 132
all 133
all 134
all 131
all 136
all 137
= 59 1
= 8 1
imp 102 140
imp 139 141
all 142
all 143
* 122 20
= 145 1
= 123 21
= 122 8
= 20 0
imp 149 83
imp 148 150
imp 151 83
imp 147 152
imp 139 153
imp 146 154
all 155
all 156
all 157
all 158
v n5
v n4
= 160 161
+ 122 20
= 163 11
imp 147 164
imp 139 165
imp 146 166
imp 162 167
all 168
all 169
all 170
all 171
all 172
all 173
+ 8 20
+ 0 122
= 175 176
imp 147 177
all 178
all 179
all 180
all 181
+ 160 20
+ 161 122
= 183 184
+ 160 0
+ 161 8
= 186 187
imp 147 188
imp 185 189
all 190
all 191
all 192
all 193
all 194
all 195
imp 188 152
imp 185 197
imp 139 198
imp 146 199
all 200
all 201
all 202
all 203
all 204
all 205
v n10
v n9
= 207 208
v n8
= 208 210
v n7
v n6
* 212 213
= 214 1
* 160 161
= 216 1
+ 212 161
+ 213 160
= 218 219
+ 212 0
+ 213 8
= 221 222
imp 223 152
imp 185 224
imp 220 225
imp 139 226
imp 146 227
imp 217 228
imp 215 229
imp 211 230
imp 209 231
all 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
all 241
all 242
hyp
mp 174 244 244
mp 243 245 244
intro 246
intro 247
+ 212 20
+ 213 122
= 249 250
* 161 122
= 252 1
= 70 1
+ 210 122
= 255 218
+ 210 0
= 257 249
= 161 20
= 122 0
imp 260 83
imp 259 261
imp 262 83
imp 258 263
imp 256 264
imp 254 265
imp 253 266
+ 208 161
+ 210 160
= 268 269
+ 208 0
+ 210 8
= 271 272
= 160 8
= 161 0
imp 275 83
imp 274 276
imp 277 83
imp 273 278
imp 270 279
imp 139 280
imp 217 281
all 282
* 213 20
= 284 1
+ 207 20
+ 208 213
= 286 287
+ 207 0
+ 208 8
= 289 290
= 213 8
imp 292 150
imp 293 83
imp 291 294
imp 288 295
imp 139 296
imp 285 297
all 298
all 299
v n11
+ 301 20
+ 207 122
= 302 303
+ 301 0
+ 207 8
= 305 306
imp 307 152
imp 304 308
imp 139 309
imp 146 310
all 311
all 312
all 313
v n12
+ 315 20
= 316 184
+ 315 0
= 318 187
imp 319 152
imp 317 320
imp 139 321
imp 146 322
all 323
all 324
all 325
all 326
spec 205 212 244
spec 327 213 328
spec 314 122 329
spec 300 20 330
spec 283 8 331
spec 267 0 332
mp 146 333 244
mp 139 334 244
+ 212 213
= 269 336
+ 213 0
+ 160 161
= 338 339
= 257 218
imp 340 341
imp 337 342
+ 210 212
= 287 344
imp 223 273
imp 345 346
all 347
+ 208 210
= 286 349
= 257 21
imp 351 291
imp 350 352
all 353
all 354
imp 147 307
imp 304 356
all 357
all 358
all 359
imp 147 319
imp 317 361
all 362
all 363
all 364
all 365
spec 195 212 244
spec 366 213 367
spec 360 160 368
spec 355 161 369
spec 348 122 370
spec 343 20 371
mp 220 372 244
mp 185 373 244
mp 251 335 374
mp 223 375 244
intro 376
intro 377
intro 378
intro 379
intro 380
intro 381
intro 382
intro 383
intro 384
gen 385
gen 386
gen 387
gen 388
gen 389
gen 390
gen 391
gen 392
gen 393
gen 394
gen 395
mp 243 248 396
intro 397
+ 122 161
+ 20 160
= 399 400
+ 161 0
= 402 163
imp 403 263
imp 254 404
imp 253 405
imp 188 278
imp 139 407
imp 217 408
all 409
= 338 21
imp 411 294
imp 139 412
imp 285 413
all 414
all 415
spec 158 122 244
spec 416 20 417
spec 410 8 418
spec 406 0 419
mp 146 420 244
mp 139 421 244
mp 147 422 244
intro 423
+ 161 160
+ 122 213
= 425 426
= 338 183
imp 428 403
imp 427 429
+ 160 213
+ 161 212
= 431 432
imp 223 188
imp 433 434
all 435
+ 213 20
+ 160 210
= 437 438
+ 160 8
= 338 440
imp 351 441
imp 439 442
all 443
all 444
imp 147 223
imp 251 446
all 447
all 448
all 449
+ 210 20
= 451 184
= 257 187
imp 147 453
imp 452 454
all 455
all 456
all 457
all 458
spec 195 122 244
spec 459 20 460
spec 450 160 461
spec 445 161 462
spec 436 8 463
spec 430 0 464
mp 401 465 244
mp 188 466 244
mp 147 424 467
intro 468
+ 0 213
= 425 470
imp 340 471
+ 8 213
+ 0 212
= 473 474
imp 223 475
all 476
+ 0 210
= 175 478
imp 351 479
all 480
all 481
spec 181 160 244
spec 482 161 483
spec 477 122 484
spec 472 20 485
mp 185 486 244
mp 401 469 487
intro 488
intro 489
intro 490
intro 491
gen 492
gen 493
gen 494
gen 495
gen 496
gen 497
mp 206 398 498
intro 499
+ 186 163
+ 187 163
= 501 502
+ 222 0
+ 183 0
= 504 505
= 222 183
imp 506 507
+ 249 0
= 509 11
= 249 8
imp 510 511
all 512
spec 43 186 244
spec 513 187 514
spec 508 163 515
mp 503 516 244
intro 517
+ 222 184
= 519 0
+ 183 123
+ 250 187
= 522 0
+ 184 21
+ 339 163
= 525 0
+ 20 399
+ 8 527
+ 183 184
= 0 529
= 529 0
+ 8 161
+ 20 122
+ 532 533
+ 400 399
= 535 0
+ 161 533
+ 8 537
+ 160 399
+ 20 539
= 540 28
= 539 0
+ 20 184
+ 122 339
= 544 123
+ 0 160
= 186 546
spec 18 161 244
spec 547 122 548
refl 543
law 550
subst 545 184 399 549 551
+ 160 123
+ 122 186
= 553 554
+ 213 11
+ 8 338
= 556 557
all 558
spec 37 161 244
spec 559 20 560
spec 555 122 561
subst 542 543 527 552 562
refl 538
law 564
subst 541 537 527 563 565
+ 400 0
+ 20 186
= 567 568
+ 122 8
+ 570 0
+ 122 11
= 571 572
all 573
spec 26 8 244
spec 574 161 575
spec 569 533 576
subst 536 538 528 566 577
+ 532 163
+ 400 184
= 580 567
+ 0 161
= 402 582
spec 18 122 244
spec 583 20 584
refl 579
law 586
subst 581 163 533 585 587
+ 0 184
= 529 589
spec 547 8 548
refl 502
law 592
subst 590 187 532 591 593
subst 531 579 534 588 594
subst 531 534 528 578 595
subst 530 502 528 596 593
+ 399 175
+ 425 533
= 599 0
+ 20 161
+ 8 601
+ 122 602
+ 122 160
+ 20 604
+ 161 605
= 606 0
+ 122 601
+ 8 608
+ 161 604
+ 20 610
= 611 28
+ 161 123
+ 122 402
= 613 614
+ 160 11
+ 8 186
= 616 617
all 618
spec 37 122 244
spec 619 20 620
spec 615 161 621
refl 609
law 623
subst 612 608 527 622 624
+ 161 28
+ 20 402
= 626 627
spec 619 8 620
spec 628 601 629
subst 607 609 528 625 630
+ 161 175
+ 122 632
+ 160 533
+ 161 634
= 635 402
= 634 0
+ 161 20
+ 8 638
+ 160 122
+ 20 640
= 641 28
spec 547 20 548
refl 639
law 644
subst 642 638 601 643 645
+ 160 28
= 647 568
spec 559 8 560
spec 648 20 649
subst 637 639 602 646 650
refl 633
law 652
subst 636 632 602 651 653
+ 425 0
+ 161 186
= 655 656
+ 440 0
= 658 616
all 659
spec 26 122 244
spec 660 161 661
spec 657 175 662
subst 600 633 603 654 663
subst 600 603 528 631 664
+ 399 21
+ 425 163
= 667 655
= 123 176
spec 18 20 244
spec 669 8 670
refl 666
law 672
subst 668 21 175 671 673
+ 0 163
= 525 675
refl 524
law 677
subst 676 184 399 549 678
subst 526 666 598 674 679
subst 526 598 528 665 680
subst 526 528 502 597 681
+ 0 187
= 683 525
= 0 250
refl 183
law 686
subst 685 183 184 244 687
+ 339 0
= 689 525
= 0 187
refl 123
law 692
subst 691 123 21 244 693
subst 690 21 123 694 678
subst 684 184 183 688 695
subst 523 524 502 682 696
+ 0 605
= 0 522
+ 400 176
+ 426 532
= 701 0
+ 0 604
+ 20 703
+ 8 123
= 572 705
+ 161 11
+ 8 402
= 707 708
all 709
spec 37 20 244
spec 710 0 711
spec 706 604 712
+ 160 176
+ 20 714
+ 213 532
+ 122 716
= 717 123
= 716 0
+ 0 640
+ 213 161
+ 8 721
= 722 11
= 338 470
spec 18 160 244
spec 724 122 725
refl 720
law 727
subst 723 640 604 726 728
+ 212 11
+ 8 221
= 730 731
all 732
spec 37 160 244
spec 733 0 734
spec 558 122 735
subst 719 720 703 729 736
refl 715
law 738
subst 718 714 703 737 739
+ 426 0
+ 122 338
= 741 742
+ 187 0
= 744 707
all 745
spec 26 20 244
spec 746 160 747
spec 743 176 748
subst 702 715 704 740 749
subst 702 704 698 713 750
+ 400 123
+ 426 187
= 753 741
spec 583 0 584
refl 752
law 756
subst 754 123 176 755 757
= 522 683
spec 724 20 725
refl 521
law 761
subst 759 183 400 760 762
subst 523 752 700 758 763
subst 523 700 698 751 764
subst 699 521 698 765 762
+ 546 533
+ 473 399
= 768 0
+ 0 634
+ 213 399
+ 8 771
= 772 11
= 771 0
+ 122 721
= 775 123
refl 641
law 777
subst 776 640 604 726 778
+ 213 123
= 780 742
spec 733 20 734
spec 781 122 782
subst 774 641 605 779 783
refl 770
law 785
subst 773 634 605 784 786
+ 473 0
= 788 557
spec 26 0 244
spec 25 160 790
spec 789 533 791
subst 769 770 698 787 792
+ 546 163
+ 473 184
= 795 788
refl 794
law 797
subst 796 163 533 585 798
= 519 589
spec 724 0 725
refl 501
law 802
subst 800 186 546 801 803
subst 520 794 767 799 804
subst 520 767 698 793 805
subst 520 698 521 766 806
subst 520 521 502 697 807
mp 503 518 808
intro 809
intro 810
gen 811
gen 812
gen 813
gen 814
gen 815
gen 816
mp 196 500 817
intro 818
= 533 0
= 163 0
subst 821 123 176 755 694
= 0 163
refl 21
law 824
subst 823 21 175 671 825
subst 820 21 176 822 826
intro 827
gen 828
gen 829
gen 830
gen 831
mp 182 819 832
intro 833
= 184 0
= 533 28
mp 149 244 244
intro 837
intro 838
mp 151 244 839
intro 840
dne 841
refl 175
law 843
subst 836 20 0 842 844
= 184 176
mp 148 244 244
intro 847
intro 848
mp 151 244 849
intro 850
dne 851
refl 163
law 853
subst 846 122 8 852 854
subst 835 175 11 845 855
intro 856
mp 152 857 423
intro 858
intro 859
intro 860
intro 861
gen 862
gen 863
gen 864
gen 865
gen 866
gen 867
mp 174 834 868
intro 869
= 122 1
imp 871 83
imp 140 83
= 20 1
= 187 0
= 45 20
= 0 122
refl 20
law 878
subst 877 20 1 244 879
spec 6 8 244
subst 876 1 20 880 881
subst 875 21 8 882 244
= 161 402
= 0 8
refl 0
law 886
subst 885 0 1 244 887
+ 161 1
= 0 889
+ 122 1
spec 3 122 244
refl 891
law 893
subst 890 891 122 892 894
subst 884 1 0 888 895
subst 275 123 8 883 896
mp 148 244 897
subst 260 1 0 888 244
mp 149 898 899
intro 900
intro 901
= 64 1
spec 143 0 244
spec 142 8 904
mp 903 905 244
mp 873 906 244
intro 907
* 8 20
= 909 0
spec 66 0 244
spec 65 8 911
subst 910 59 1 244 912
mp 903 908 913
mp 101 902 914
intro 915
* 20 122
= 917 1
* 122 0
= 919 1
imp 102 871
imp 920 921
spec 143 20 244
spec 922 122 923
mp 918 924 244
mp 872 925 244
intro 926
* 122 161
= 928 0
* 0 122
= 919 930
spec 66 20 244
spec 931 122 932
subst 929 145 1 244 933
mp 918 927 934
mp 874 916 935
mp 152 244 936
intro 937
= 176 1
spec 120 0 244
spec 119 122 940
mp 939 941 244
mp 871 244 942
intro 943
dne 944
intro 945
= 532 0
= 45 1
= 5 1
= 0 20
refl 8
law 951
subst 950 8 1 244 952
spec 3 1 244
subst 949 1 8 953 954
subst 948 1 20 880 955
subst 875 21 1 956 244
spec 18 0 244
spec 17 122 958
subst 947 123 1 957 959
mp 939 946 960
intro 961
mp 874 962 935
mp 152 244 963
intro 964
mp 873 938 965
intro 966
dne 967
mp 152 244 968
intro 969
= 21 1
= 123 1
imp 972 101
spec 120 20 244
spec 973 8 974
mp 971 975 244
mp 140 244 976
intro 977
dne 978
intro 979
= 16 1
= 0 161
refl 122
law 983
subst 982 122 1 244 984
subst 949 1 0 888 954
subst 981 1 122 985 986
subst 821 123 1 987 694
mp 971 980 988
intro 989
mp 101 990 914
mp 152 244 991
intro 992
subst 275 1 8 953 244
mp 148 244 994
= 16 8
spec 6 0 244
subst 996 1 122 985 997
subst 821 123 0 998 694
= 122 123
= 0 891
+ 20 1
spec 3 20 244
refl 1002
law 1004
subst 1001 1002 20 1003 1005
subst 1000 1 8 953 1006
subst 260 21 0 999 1007
mp 149 995 1008
intro 1009
mp 152 244 1010
intro 1011
mp 873 993 1012
intro 1013
dne 1014
mp 152 244 1015
intro 1016
mp 872 970 1017
intro 1018
dne 1019
intro 1020
intro 1021
intro 1022
gen 1023
gen 1024
gen 1025
gen 1026
mp 159 870 1027
intro 1028
spec 108 0 244
mp 102 1030 244
* 1 103
= 128 1032
* 122 103
= 1034 1032
imp 1035 871
* 161 103
= 1037 129
= 161 8
imp 1038 1039
all 1040
spec 137 20 244
spec 1041 1 1042
spec 1036 0 1043
mp 1033 1044 244
intro 1045
* 122 9
= 1047 0
= 145 0
* 1 9
= 0 1050
spec 52 103 244
refl 1032
law 1053
subst 1051 1032 1 1052 1054
subst 1049 1 1032 1055 244
= 1047 919
subst 950 8 103 244 952
refl 128
law 1059
subst 1057 103 8 1058 1060
subst 1048 69 1032 1056 1061
mp 1033 1046 1062
mp 874 244 1063
intro 1064
gen 1065
mp 106 1031 1066
intro 1067
dne 1068
intro 1069
intro 1070
gen 1071
gen 1072
mp 144 1029 1073
intro 1074
imp 127 83
= 129 128
= 28 122
imp 1078 83
all 1079
imp 1080 83
= 123 161
imp 1082 83
all 1083
imp 1084 83
= 128 1034
= 20 122
imp 1086 1087
imp 1085 1088
= 402 20
imp 1090 83
all 1091
imp 1092 83
= 1034 129
imp 1094 148
imp 1093 1095
all 1096
spec 134 8 244
spec 1097 20 1098
spec 1089 0 1099
= 402 8
imp 1101 83
all 1102
imp 1103 83
imp 1104 83
= 11 161
imp 1106 83
all 1107
imp 1108 83
imp 1105 1109
spec 116 20 244
spec 1110 8 1111
mp 1076 1112 244
mp 1081 1100 1113
= 0 1047
subst 1115 128 129 244 1060
mp 1077 1114 1116
subst 950 8 20 1117 952
mp 40 244 1118
intro 1119
= 402 122
imp 1121 83
all 1122
imp 1123 83
= 1034 128
= 122 20
imp 1125 1126
imp 1124 1127
= 186 20
imp 1129 83
all 1130
imp 1131 83
imp 1132 1040
all 1133
spec 134 20 244
spec 1134 8 1135
spec 1128 0 1136
mp 127 1137 244
mp 130 1138 244
mp 40 244 1139
intro 1140
mp 1076 1120 1141
intro 1142
dne 1143
intro 1144
gen 1145
gen 1146
gen 1147
mp 138 1075 1148
intro 1149
* 0 9
= 1151 1
add0 122
law 1153
subst 890 891 122 1154 894
subst 884 1 0 888 1155
subst 275 123 20 244 1156
intro 1157
+ 64 0
= 1159 1
+ 909 0
= 1161 1
imp 1162 101
spec 120 64 244
spec 1163 0 1164
+ 909 8
= 1166 0
* 8 92
= 0 1168
mulS 0 8
law 1170
refl 1151
law 1172
subst 1169 1151 1159 1171 1173
subst 1167 1151 1 244 1174
mp 1160 1165 1175
mp 101 1158 1176
intro 1177
+ 1047 1151
+ 1047 1
= 1179 1180
+ 0 1168
= 1182 2
= 1168 1
imp 1183 1184
s 122
* 20 1186
+ 0 1187
= 1188 16
= 1187 8
imp 1189 1190
all 1191
spec 49 1151 244
spec 1192 1 1193
spec 1185 1047 1194
* 161 92
+ 1196 1168
= 1197 0
* 123 9
* 187 92
= 1200 0
* 20 9
* 122 92
= 1203 0
+ 1196 1
= 0 1205
add0 1047
law 1207
refl 1180
law 1209
subst 1206 1180 1047 1208 1210
= 0 1196
refl 1047
law 1213
subst 1212 1047 1202 244 1214
subst 1204 1047 1180 1211 1215
* 0 92
= 1200 1217
refl 1199
law 1219
subst 1218 123 20 244 1220
subst 1201 1202 1180 1216 1221
* 8 122
+ 1223 122
+ 64 1224
+ 0 1225
= 0 1200
+ 54 8
* 176 1228
+ 54 20
* 532 1230
= 1231 0
+ 0 64
+ 1233 1224
+ 8 909
+ 1235 0
+ 8 1161
= 1236 1237
spec 25 64 790
spec 1238 1224 1239
* 0 1228
* 122 1228
+ 1241 1242
* 8 1230
* 161 1230
+ 1244 1245
= 1246 0
+ 1233 1242
+ 1235 1245
= 1249 1236
= 1245 0
+ 122 1223
spec 583 1223 584
* 122 54
* 122 8
+ 1254 1255
* 161 54
* 161 20
+ 1257 1258
= 1259 0
+ 122 1255
+ 161 1258
= 1262 402
* 161 0
* 0 161
= 1264 1265
spec 66 122 244
spec 1266 8 1267
refl 1261
law 1269
subst 1263 1255 1223 1268 1270
+ 0 1258
= 1259 1272
spec 56 122 244
refl 1256
law 1275
subst 1273 1254 122 1274 1276
subst 1260 1261 1252 1271 1277
+ 54 0
* 161 1279
+ 1257 1264
= 1280 1281
* 160 11
* 160 8
* 160 0
+ 1284 1285
= 1283 1286
all 1287
spec 74 122 244
spec 1288 54 1289
spec 1282 8 1290
subst 1251 1256 1252 1278 1291
subst 1251 1252 1224 1253 1292
refl 1248
law 1294
subst 1250 1242 1224 1293 1295
+ 0 1245
= 1246 1297
= 1244 0
+ 55 64
* 8 54
+ 1301 909
+ 0 909
= 1302 1303
spec 56 0 244
refl 1300
law 1306
subst 1304 55 0 1305 1307
* 8 1279
+ 1301 59
= 1309 1310
spec 74 0 244
spec 73 54 1312
spec 1311 8 1313
subst 1299 1300 1233 1308 1314
refl 1243
law 1316
subst 1298 1241 1233 1315 1317
subst 1247 1248 1234 1296 1318
* 532 0
+ 59 1264
= 1320 1321
spec 80 0 244
spec 79 122 1323
spec 1322 1228 1324
subst 1232 1243 1234 1319 1325
subst 1232 1234 1226 1240 1326
* 176 9
* 532 92
= 1329 1320
= 92 0
+ 8 54
= 28 45
spec 18 8 244
spec 1333 54 1334
+ 20 54
= 0 1336
= 1336 0
+ 8 1
s 1339
s 1002
= 1341 103
add0 8
law 1343
refl 1340
law 1345
subst 1342 1339 8 1344 1346
addS 8 1
law 1348
subst 1338 1340 9 1347 1349
refl 1332
law 1351
subst 1337 1332 9 1350 1352
subst 1331 1332 1228 1335 1353
refl 1328
law 1355
subst 1330 9 1228 1354 1356
subst 1218 123 176 755 1220
subst 1201 1328 1229 1357 1358
subst 1201 1229 1226 1327 1359
subst 1227 1199 1226 1360 1220
+ 1224 1233
* 20 161
+ 1363 161
+ 1364 1235
= 1365 0
+ 64 122
+ 0 1367
+ 1223 1368
+ 909 161
+ 8 1370
+ 1363 1371
= 1372 0
+ 1223 1367
+ 0 1374
+ 1363 1370
+ 8 1376
= 1377 11
+ 1363 1161
+ 1363 0
+ 909 1380
= 1379 1381
* 122 160
+ 1383 11
+ 1383 0
+ 8 1385
= 1384 1386
all 1387
spec 37 1223 244
spec 1388 64 1389
spec 1382 122 1390
refl 1375
law 1392
subst 1378 1374 1225 1391 1393
+ 1363 11
+ 8 1380
= 1395 1396
spec 1388 0 1389
spec 1397 1367 1398
subst 1373 1375 1226 1394 1399
+ 122 1233
+ 1223 1401
+ 161 1235
+ 1363 1403
= 1404 1380
= 1403 0
+ 122 64
+ 0 1407
+ 161 909
+ 8 1409
= 1410 11
spec 583 64 584
refl 1408
law 1413
subst 1411 1407 1367 1412 1414
spec 619 0 620
spec 709 64 1416
subst 1406 1408 1368 1415 1417
refl 1402
law 1419
subst 1405 1401 1368 1418 1420
+ 1364 0
+ 1363 402
= 1422 1423
+ 1383 8
+ 1425 0
= 1426 1384
all 1427
spec 26 1223 244
spec 1428 122 1429
spec 1424 1233 1430
subst 1366 1402 1369 1421 1431
subst 1366 1369 1226 1400 1432
+ 1224 1151
+ 1364 1168
= 1435 1422
= 1168 0
= 1168 59
subst 1438 9 1228 1354 1173
subst 1437 1241 1233 1315 1439
refl 1434
law 1441
subst 1436 1151 1233 1440 1442
= 1197 1182
= 1196 0
= 1196 1264
subst 1446 9 1228 1354 1214
subst 1445 1242 1224 1293 1447
refl 1179
law 1449
subst 1444 1047 1224 1448 1450
subst 1198 1434 1362 1443 1451
subst 1198 1362 1226 1433 1452
subst 1198 1226 1199 1361 1453
subst 1198 1199 1180 1222 1454
mp 1181 1195 1455
mp 1152 1178 1456
mp 1126 244 1457
intro 1458
gen 1459
mp 126 244 1460
intro 1461
dne 1462
intro 1463
intro 1464
gen 1465
gen 1466
gen 1467
mp 135 1150 1468
intro 1469
+ 8 103
= 1471 1
= 103 1
imp 1472 1473
imp 119 1474
all 1475
= 2 1
= 1 1
imp 1477 1478
ind 119
refl 1
law 1481
intro 1482
mp 1479 1480 1483
= 12 1
nz 11
law 1486
s 21
= 1488 0
+ 20 9
= 0 1490
addS 8 0
law 1492
refl 1471
law 1494
subst 1491 1471 12 1493 1495
subst 1489 1471 1 244 1496
mp 1485 1487 1497
intro 1498
dne 1499
intro 1500
intro 1501
gen 1502
mp 1476 1484 1503
gen 1504
mp 121 1470 1505
intro 1506
= 93 8
imp 1508 83
all 1509
imp 1510 83
imp 1511 83
= 11 92
imp 1513 83
all 1514
imp 1515 83
imp 1512 1516
all 1517
imp 116 1518
all 1519
imp 86 83
imp 118 83
all 1522
imp 1523 83
imp 1521 1524
all 1525
ind 116
spec 86 0 244
mp 86 244 1528
intro 1529
dne 1530
intro 1531
gen 1532
mp 1526 1527 1533
= 28 1186
imp 1535 83
all 1536
imp 1537 83
s 161
= 11 1539
imp 1540 83
all 1541
imp 1542 83
= 11 122
imp 1544 83
all 1545
imp 1546 83
spec 99 0 244
spec 98 20 1548
= 123 8
imp 1550 83
all 1551
imp 1552 83
imp 1553 83
spec 1110 0 244
+ 1186 0
= 1556 20
imp 1557 83
all 1558
imp 1559 83
+ 1539 0
= 1561 8
imp 1562 83
all 1563
imp 1564 83
= 1561 9
imp 1566 83
all 1567
imp 1568 83
imp 1104 1569
spec 99 20 244
spec 1570 0 1571
mp 1553 1572 244
subst 1565 103 8 1058 1573
mp 1560 244 1574
intro 1575
mp 1554 1555 1576
mp 1547 1549 1577
subst 1543 103 8 1058 1578
mp 1538 244 1579
intro 1580
gen 1581
mp 106 1031 1582
intro 1583
dne 1584
mp 1516 244 1585
intro 1586
= 11 1186
imp 1588 83
all 1589
imp 1590 83
spec 86 9 244
subst 1591 1 0 888 1592
mp 1516 244 1593
intro 1594
mp 102 1587 1595
intro 1596
dne 1597
intro 1598
gen 1599
intro 1600
gen 1601
mp 1520 1534 1602
mp 117 1507 1603
intro 1604
imp 1473 83
= 9 103
imp 1607 83
all 1608
imp 1609 83
imp 1606 1610
imp 108 1611
all 1612
imp 1478 83
= 1 103
imp 1615 83
all 1616
imp 1617 83
imp 1614 1618
ind 108
mp 1478 244 1482
intro 1621
dne 1622
intro 1623
mp 1619 1620 1624
= 103 103
spec 1608 0 244
refl 103
law 1628
mp 1626 1627 1629
intro 1630
intro 1631
intro 1632
gen 1633
mp 1613 1625 1634
mp 109 1605 1635
intro 1636
= 1556 92
imp 1638 83
all 1639
imp 1640 83
spec 1639 0 244
+ 1186 8
= 1643 103
= 0 570
refl 28
law 1646
subst 1645 28 8 244 1647
subst 950 8 28 1648 952
= 1643 0
+ 54 45
s 28
s 570
= 0 1653
= 1653 0
+ 45 54
+ 8 122
+ 1657 54
= 1658 0
+ 0 1230
+ 8 1279
+ 54 11
= 1661 1662
spec 37 0 244
spec 36 54 1664
spec 1663 20 1665
+ 0 1336
+ 122 54
+ 8 1668
= 1669 11
spec 669 54 670
refl 1667
law 1672
subst 1670 1336 1230 1671 1673
+ 1657 0
= 1675 705
spec 25 20 790
spec 1676 54 1677
subst 1659 1667 1660 1674 1678
subst 1659 1660 1651 1666 1679
s 45
= 0 1658
+ 45 1
s 1683
+ 1657 1
s 1685
= 1686 103
add0 45
law 1688
refl 1684
law 1690
subst 1687 1683 45 1689 1691
addS 45 1
law 1693
subst 1659 1684 1681 1692 1694
refl 1656
law 1696
subst 1682 1656 1681 1695 1697
= 1653 103
spec 669 0 670
refl 1652
law 1701
subst 1699 28 45 1700 1702
subst 1655 1681 1656 1698 1703
subst 1655 1656 1651 1680 1704
subst 1654 1652 1651 1705 1702
+ 1230 0
+ 54 122
+ 1708 8
= 1709 0
+ 54 28
+ 54 570
= 1712 1279
refl 1711
law 1714
subst 1713 28 45 1700 1715
+ 1708 0
+ 54 123
= 1717 1718
+ 1228 0
= 1720 1662
all 1721
spec 26 54 244
spec 1722 20 1723
spec 1719 0 1724
subst 1710 1711 1651 1716 1725
= 1643 16
= 1186 0
= 0 1668
= 1668 0
s 891
= 1731 103
add0 20
law 1733
refl 1341
law 1735
subst 1732 1002 20 1734 1736
addS 20 1
law 1738
subst 1730 1341 92 1737 1739
refl 1336
law 1741
subst 1729 1336 92 1740 1742
subst 1728 1336 1230 1671 1743
refl 93
law 1745
subst 1727 92 1230 1744 1746
subst 1650 1707 1651 1726 1747
subst 1650 1651 1652 1706 1748
subst 1644 28 8 1649 1749
mp 94 1642 1750
intro 1751
mp 1641 244 1752
intro 1753
gen 1754
mp 90 244 1755
intro 1756
dne 1757
intro 1758
gen 1759
gen 1760
mp 100 1637 1761
intro 1762
spec 84 0 244
mp 6 1764 997
intro 1765
gen 1766
mp 87 1763 1767
intro 1768
* 163 8
= 1770 0
* 0 21
* 8 163
= 1773 0
* 0 20
+ 1775 64
+ 1223 909
= 1777 0
+ 70 64
+ 1255 909
+ 1255 0
= 1780 1781
refl 1779
law 1783
subst 1782 64 59 912 1784
= 1777 1303
spec 65 20 911
refl 1776
law 1788
subst 1786 1775 70 1787 1789
subst 1778 1779 77 1785 1790
* 8 123
+ 1223 59
= 1792 1793
spec 73 20 1312
spec 1794 8 1795
subst 1774 1776 77 1791 1796
* 163 0
* 0 163
= 1798 1799
spec 66 21 244
spec 1800 0 1801
subst 1771 1772 77 1797 1802
gen 1803
gen 1804
gen 1805
mp 81 1769 1806
intro 1807
* 20 1471
+ 69 128
= 1809 1810
imp 72 1811
all 1812
* 8 2
* 8 1
+ 59 1815
= 1814 1816
ind 72
* 20 1339
= 1819 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1823 1824
* 20 1
= 0 1826
mul0 8
law 1828
refl 1815
law 1830
subst 1827 1815 1 1829 1831
refl 1822
law 1833
subst 1825 1 1815 1832 1834
= 0 1823
add0 59
law 1837
subst 1836 1822 59 1838 1834
subst 1821 1822 1816 1835 1839
= 1819 70
add0 0
law 1842
refl 1814
law 1844
subst 1841 2 0 1843 1845
subst 1820 59 1816 1840 1846
mp 1817 1818 1847
* 122 1490
= 1849 0
* 20 12
* 122 1488
= 1852 0
+ 68 20
* 122 21
+ 1855 122
= 1856 0
+ 71 20
+ 145 1255
+ 1859 122
= 1860 0
+ 70 20
+ 69 1862
+ 1255 122
+ 145 1864
+ 145 0
= 1865 1866
mulS 20 0
law 1868
subst 1115 128 1862 1869 1060
refl 1863
law 1871
subst 1867 1862 128 1870 1872
+ 1859 0
+ 145 1781
= 1874 1875
+ 252 8
+ 1877 0
+ 252 11
= 1878 1879
all 1880
spec 26 69 244
spec 1881 70 1882
spec 1876 20 1883
subst 1861 1863 1810 1873 1884
= 1856 176
refl 1854
law 1887
subst 1886 68 71 244 1888
subst 1857 1858 1810 1885 1889
mulS 20 11
law 1891
subst 1853 1854 1810 1890 1892
= 1849 919
refl 1809
law 1895
subst 1894 1471 12 1493 1896
subst 1850 1851 1810 1893 1897
intro 1898
gen 1899
mp 1813 1848 1900
gen 1901
gen 1902
mp 75 1808 1903
intro 1904
* 103 8
= 129 1906
imp 65 1907
all 1908
* 0 1
= 1910 51
ind 65
= 1815 0
* 1 8
= 0 1914
spec 52 0 244
refl 51
law 1917
subst 1915 51 1 1916 1918
mul0 0
law 1920
subst 1913 1 51 1919 1921
mp 1911 1912 1922
= 1202 0
+ 59 8
+ 69 20
= 1926 0
+ 64 8
* 9 20
= 0 1929
spec 62 0 244
spec 61 8 1931
refl 1906
law 1933
subst 1930 1906 1928 1932 1934
= 1926 45
refl 1925
law 1937
subst 1936 59 64 244 1938
subst 1927 1928 1906 1935 1939
mulS 8 0
law 1941
subst 1924 1925 1906 1940 1942
intro 1943
gen 1944
mp 1909 1923 1945
gen 1946
mp 67 1905 1947
intro 1948
* 9 103
+ 129 103
= 1950 1951
imp 61 1952
all 1953
* 103 1
+ 1910 1
= 1955 1956
ind 61
* 9 1
= 1959 0
= 1 0
+ 1815 1
= 0 1962
add0 1910
law 1964
refl 1956
law 1966
subst 1963 1956 1910 1965 1967
= 0 1815
refl 1910
law 1970
subst 1969 1910 1 1921 1971
subst 1961 1910 1956 1968 1972
mul0 103
law 1974
subst 1960 1 1956 1973 1975
mp 1957 1958 1976
* 92 9
= 1978 0
+ 58 9
* 92 8
+ 1981 92
= 1982 0
+ 60 9
+ 69 8
+ 1985 92
= 1986 0
+ 60 8
s 1988
+ 1985 20
s 1990
= 1991 0
+ 1925 0
s 1993
+ 1926 8
s 1995
= 1996 0
+ 1925 103
+ 1926 9
+ 0 9
= 1999 2000
= 0 1202
refl 129
law 2003
subst 2002 129 1925 1942 2004
refl 1998
law 2006
subst 2001 1925 129 2005 2007
= 0 1999
addS 1925 0
law 2010
subst 2009 1998 1994 2011 2007
subst 1997 1998 1951 2008 2012
= 1991 103
+ 1985 0
+ 1824 8
= 2015 2016
+ 145 8
+ 2018 0
+ 1866 8
= 2019 2020
all 2021
spec 32 59 244
spec 2022 0 2023
spec 2017 8 2024
refl 1989
law 2026
subst 2014 1988 1993 2025 2027
subst 1992 1994 1951 2013 2028
addS 60 8
law 2030
subst 1987 1989 1951 2029 2031
+ 0 92
= 1982 2033
refl 1980
law 2035
subst 2034 58 60 244 2036
subst 1983 1984 1951 2032 2037
mulS 9 0
law 2039
subst 1979 1980 1951 2038 2040
intro 2041
gen 2042
mp 1954 1977 2043
gen 2044
mp 63 1949 2045
intro 2046
= 1301 0
+ 1910 0
+ 1815 8
= 2050 0
= 2050 16
refl 2049
law 2053
subst 2052 1910 1 1921 2054
subst 2051 5 0 997 2055
mulS 0 1
law 2057
subst 2048 2049 0 2056 2058
gen 2059
mp 57 2047 2060
intro 2061
= 1032 1
imp 52 2063
all 2064
* 1 1
= 2066 1
ind 52
mul0 1
law 2069
mp 2067 2068 2070
= 1050 0
+ 51 1
+ 1914 1
= 2074 0
add0 51
law 2076
subst 2075 51 1 244 2077
mulS 1 0
law 2079
subst 2072 2073 1 2078 2080
intro 2081
gen 2082
mp 2065 2071 2083
mp 53 2062 2084
intro 2085
= 123 28
imp 2087 1126
= 402 11
imp 2089 1039
all 2090
spec 43 20 244
spec 2091 8 2092
spec 2088 0 2093
= 570 0
= 1657 0
spec 17 8 958
subst 2096 16 11 2097 244
subst 2095 45 11 2098 1700
mp 39 2094 2099
intro 2100
gen 2101
gen 2102
gen 2103
mp 50 2086 2104
intro 2105
+ 20 103
= 2107 1471
imp 2108 40
imp 41 2109
all 2110
= 1339 2
= 8 0
imp 2112 2113
ind 41
= 1002 0
subst 2116 2 0 1843 244
= 0 1002
refl 1339
law 2119
subst 2118 1339 8 1344 2120
subst 149 1339 0 2117 2121
intro 2122
mp 2114 2115 2123
= 1652 12
inj 28 11
law 2126
+ 122 9
= 2128 0
subst 2129 1471 12 1493 244
= 0 2128
addS 20 0
law 2132
refl 2107
law 2134
subst 2131 2107 1652 2133 2135
subst 1655 2107 12 2130 2136
mp 2125 2127 2137
mp 39 244 2138
intro 2139
intro 2140
gen 2141
mp 2111 2124 2142
gen 2143
gen 2144
mp 44 2106 2145
intro 2146
+ 122 21
= 2148 0
+ 163 8
= 2150 0
+ 175 0
+ 533 0
+ 20 123
= 2153 2154
spec 574 20 575
spec 2155 0 2156
= 2150 16
refl 22
law 2159
subst 2158 21 175 671 2160
subst 2151 2152 34 2157 2161
= 0 2150
+ 163 0
+ 122 28
= 2164 2165
spec 746 8 747
spec 2166 0 2167
subst 2163 22 23 2168 2160
subst 2149 22 34 2162 2169
gen 2170
gen 2171
gen 2172
mp 38 2147 2173
intro 2174
+ 20 16
+ 570 20
= 0 2177
spec 746 0 747
spec 573 8 2179
refl 29
law 2181
subst 2178 29 2176 2180 2182
= 2148 123
spec 1333 0 1334
refl 23
law 2186
subst 2184 11 16 2185 2187
subst 2149 2176 29 2183 2188
subst 2151 23 29 2189 2168
gen 2190
gen 2191
gen 2192
mp 33 2175 2193
intro 2194
+ 21 103
+ 20 1471
= 2196 2197
imp 24 2198
all 2199
+ 11 1
+ 8 2
= 2201 2202
ind 24
+ 21 1
= 2205 0
= 21 28
= 0 1339
refl 2
law 2209
subst 2208 2 0 1843 2210
refl 11
law 2212
subst 2207 0 2 2211 2213
add0 11
law 2215
subst 2206 11 2202 2214 2216
mp 2203 2204 2217
+ 163 9
= 2219 0
s 22
s 2150
= 2222 0
s 23
s 2148
= 2225 0
+ 20 12
+ 122 1488
= 2228 123
refl 2227
law 2230
subst 2229 12 1471 1496 2231
= 0 2228
addS 20 11
law 2234
subst 2233 2227 2224 2235 2231
subst 2226 2227 2197 2232 2236
= 2222 103
refl 2221
law 2239
subst 2238 22 23 244 2240
subst 2223 2224 2197 2237 2241
addS 21 0
law 2243
subst 2220 2221 2197 2242 2244
intro 2245
gen 2246
mp 2200 2218 2247
gen 2248
gen 2249
mp 27 2195 2250
intro 2251
+ 103 8
= 1471 2253
imp 17 2254
all 2255
= 2 5
ind 17
= 1339 0
+ 1 8
= 0 2260
refl 5
law 2262
subst 2261 5 0 997 2263
subst 2259 0 5 2264 1843
mp 2257 2258 2265
= 1490 0
s 16
+ 9 20
= 0 2269
spec 14 0 244
spec 13 8 2271
refl 2253
law 2273
subst 2270 2253 2268 2272 2274
= 1488 103
refl 12
law 2277
subst 2276 11 16 244 2278
subst 1489 2268 2253 2275 2279
subst 2267 12 2253 2280 1493
intro 2281
gen 2282
mp 2256 2266 2283
gen 2284
mp 19 2252 2285
intro 2286
+ 9 103
s 1471
= 2288 2289
imp 13 2290
all 2291
+ 103 1
s 2
= 2293 2294
ind 13
+ 9 1
= 2297 0
subst 1607 0 2 2211 1629
add0 103
law 2300
subst 2298 103 2294 2299 2301
mp 2295 2296 2302
+ 92 9
= 2304 0
s 10
+ 92 8
s 2307
= 2308 0
s 12
s 1488
= 2311 103
refl 2310
law 2313
subst 2312 12 1471 1496 2314
= 2308 103
refl 2306
law 2317
subst 2316 10 12 244 2318
subst 2309 2310 2289 2315 2319
addS 9 0
law 2321
subst 2305 2306 2289 2320 2322
intro 2323
gen 2324
mp 2292 2303 2325
gen 2326
mp 15 2287 2327
intro 2328
+ 1 103
= 2330 103
imp 6 2331
all 2332
+ 1 1
= 2334 1
ind 6
add0 1
law 2337
mp 2335 2336 2338
+ 1 9
= 2340 0
s 5
s 2260
= 2343 103
refl 2342
law 2345
subst 2344 5 0 244 2346
addS 1 0
law 2348
subst 2341 2342 103 2347 2349
intro 2350
gen 2351
mp 2333 2339 2352
mp 7 2329 2353
intro 2354
gen 1843
mp 4 2355 2356"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 = n1) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n2 + n5) = (n3 + n4)) → ((n2 + n3) = (n4 + n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((n0 = n1) → ((n1 = n2) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((n9 * n10) = 0) → (((n3 + n6) = (n4 + n5)) → (((n5 + n8) = (n6 + n7)) → (((n3 + n10) = (n4 + n9)) → (((n7 = n9) → ((n8 = n10) → False)) → False))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 = n1) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n2 + n5) = (n3 + n4)) → ((n2 + n3) = (n4 + n5)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((n0 = n1) → ((n1 = n2) → (((n3 * n4) = 0) → (((n5 * n6) = 0) → (((n7 * n8) = 0) → (((n9 * n10) = 0) → (((n3 + n6) = (n4 + n5)) → (((n5 + n8) = (n6 + n7)) → (((n3 + n10) = (n4 + n9)) → ((n7 = n9) ∧ (n8 = n10))))))))))))))))))))))) :=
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
