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
v n3
+ 0 1
v n1
+ 2 3
v n4
v n2
v n0
+ 6 7
+ 5 8
+ 4 9
+ 5 6
+ 11 7
+ 1 3
+ 0 13
+ 12 14
= 10 15
all 16
all 17
all 18
all 19
all 20
all 21
+ 7 6
+ 13 23
+ 3 1
+ 8 25
= 24 26
all 27
all 28
all 29
all 30
z
+ 32 3
+ 33 7
+ 32 7
+ 35 3
= 34 36
all 37
all 38
+ 7 3
+ 40 32
+ 3 7
+ 42 32
= 41 43
all 44
all 45
= 43 41
all 47
all 48
+ 3 32
+ 50 7
+ 7 32
+ 52 3
= 51 53
all 54
all 55
+ 0 6
+ 1 7
+ 57 58
+ 5 3
+ 59 60
+ 5 1
+ 6 3
+ 62 63
+ 0 7
+ 64 65
= 61 66
all 67
all 68
all 69
all 70
all 71
all 72
+ 7 1
+ 63 74
+ 3 6
+ 58 76
= 75 77
all 78
all 79
all 80
all 81
+ 58 3
+ 83 6
+ 63 7
+ 85 1
= 84 86
all 87
all 88
all 89
all 90
bot
imp 91 92
imp 82 93
imp 94 92
imp 95 92
imp 73 96
imp 97 92
imp 98 92
imp 56 99
imp 100 92
imp 101 92
imp 49 102
imp 103 92
imp 104 92
imp 46 105
imp 106 92
imp 107 92
imp 39 108
imp 109 92
imp 110 92
imp 31 111
imp 112 92
imp 113 92
imp 22 114
imp 115 92"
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
+ 5 25
= 20 26
all 27
all 28
all 29
v n5
v n3
+ 31 32
+ 33 5
v n4
+ 35 25
+ 34 36
+ 35 17
+ 38 1
+ 32 5
+ 31 40
+ 39 41
= 37 42
all 43
all 44
all 45
all 46
all 47
all 48
+ 1 17
+ 40 50
+ 5 32
+ 25 52
= 51 53
all 54
all 55
all 56
all 57
+ 0 5
+ 59 1
+ 2 5
= 60 61
all 62
all 63
+ 13 0
+ 8 0
= 65 66
all 67
all 68
= 66 65
all 70
all 71
+ 5 0
+ 73 1
+ 1 0
+ 75 5
= 74 76
all 77
all 78
+ 31 17
+ 32 1
+ 80 81
+ 35 5
+ 82 83
+ 35 32
+ 85 18
+ 31 1
+ 86 87
= 84 88
all 89
all 90
all 91
all 92
all 93
all 94
+ 1 32
+ 18 96
+ 5 17
+ 81 98
= 97 99
all 100
all 101
all 102
all 103
+ 81 5
+ 105 17
+ 19 32
= 106 107
all 108
all 109
all 110
all 111
bot
imp 112 113
imp 104 114
imp 115 113
imp 116 113
imp 95 117
imp 118 113
imp 119 113
imp 79 120
imp 121 113
imp 122 113
imp 72 123
imp 124 113
imp 125 113
imp 69 126
imp 127 113
imp 128 113
imp 64 129
imp 130 113
imp 131 113
imp 58 132
imp 133 113
hyp
v n6
+ 136 35
+ 137 17
+ 31 81
+ 138 139
+ 33 1
+ 136 38
+ 141 142
= 140 143
v n7
+ 145 31
+ 146 5
+ 35 1
+ 136 148
+ 147 149
+ 137 1
+ 31 5
+ 145 152
+ 151 153
= 150 154
all 155
v n8
+ 157 136
+ 158 5
+ 145 25
+ 159 160
+ 145 17
+ 162 1
+ 136 5
+ 157 164
+ 163 165
= 161 166
all 167
all 168
v n9
+ 170 32
+ 171 5
+ 157 25
+ 172 173
+ 157 17
+ 175 1
+ 170 40
+ 176 177
= 174 178
all 179
all 180
all 181
v n10
+ 183 32
+ 184 5
+ 185 36
+ 183 40
+ 39 187
= 186 188
all 189
all 190
all 191
all 192
spec 48 31 135
spec 193 35 194
spec 182 32 195
spec 169 17 196
spec 156 5 197
spec 144 1 198
gen 199
gen 200
gen 201
gen 202
gen 203
gen 204
mp 49 135 205
+ 38 96
+ 17 35
+ 81 208
= 207 209
+ 1 35
+ 152 211
+ 5 31
+ 148 213
= 212 214
all 215
+ 164 50
+ 5 136
+ 25 218
= 217 219
all 220
all 221
spec 57 32 135
spec 222 17 223
spec 216 5 224
spec 210 1 225
gen 226
gen 227
gen 228
gen 229
mp 58 135 230
+ 0 17
+ 232 1
+ 2 17
= 233 234
spec 63 5 135
spec 235 1 236
gen 237
gen 238
mp 64 135 239
+ 50 0
+ 25 0
= 241 242
spec 68 5 135
spec 243 1 244
gen 245
gen 246
mp 69 135 247
= 242 241
spec 71 5 135
spec 249 1 250
gen 251
gen 252
mp 72 135 253
+ 17 0
+ 255 1
+ 75 17
= 256 257
spec 78 5 135
spec 258 1 259
gen 260
gen 261
mp 79 135 262
+ 136 32
+ 264 148
+ 265 80
+ 31 35
+ 32 17
+ 267 268
+ 136 1
+ 269 270
= 266 271
+ 145 35
+ 273 87
+ 274 164
+ 136 31
+ 276 83
+ 145 1
+ 277 278
= 275 279
all 280
+ 175 270
+ 145 5
+ 282 283
+ 145 136
+ 285 18
+ 157 1
+ 286 287
= 284 288
all 289
all 290
+ 170 17
+ 292 81
+ 157 5
+ 293 294
+ 157 32
+ 296 18
+ 170 1
+ 297 298
= 295 299
all 300
all 301
all 302
+ 183 17
+ 304 81
+ 305 83
+ 183 1
+ 86 307
= 306 308
all 309
all 310
all 311
all 312
spec 94 31 135
spec 313 35 314
spec 303 32 315
spec 291 17 316
spec 281 5 317
spec 272 1 318
gen 319
gen 320
gen 321
gen 322
gen 323
gen 324
mp 95 135 325
+ 268 211
+ 17 32
+ 148 328
= 327 329
+ 1 31
+ 83 331
+ 5 35
+ 87 333
= 332 334
all 335
+ 1 136
+ 18 337
+ 270 98
= 338 339
all 340
all 341
spec 103 32 135
spec 342 17 343
spec 336 5 344
spec 330 1 345
gen 346
gen 347
gen 348
gen 349
mp 104 135 350
+ 148 17
+ 352 32
+ 268 1
+ 354 35
= 353 355
+ 87 5
+ 357 35
+ 83 1
+ 359 31
= 358 360
all 361
+ 270 5
+ 363 17
+ 19 136
= 364 365
all 366
all 367
spec 111 32 135
spec 368 17 369
spec 362 5 370
spec 356 1 371
gen 372
gen 373
gen 374
gen 375
mp 112 351 376
intro 377
mp 116 326 378
intro 379
mp 119 263 380
intro 381
mp 122 254 382
intro 383
mp 125 248 384
intro 385
mp 128 240 386
intro 387
mp 131 231 388
intro 389
mp 134 206 390
intro 391
intro 392
+ 83 17
+ 394 32
= 395 1
+ 5 328
+ 1 397
+ 268 5
+ 399 35
= 1 400
= 400 1
+ 1 98
+ 403 32
+ 397 35
= 405 1
+ 98 32
+ 1 407
+ 328 35
+ 5 409
= 410 8
+ 328 1
+ 17 81
= 412 413
+ 40 1
+ 32 8
= 415 416
all 417
spec 23 5 135
spec 418 17 419
spec 414 32 420
refl 408
law 422
subst 411 407 397 421 423
+ 397 1
+ 5 412
= 425 426
spec 23 1 135
spec 22 98 428
spec 427 32 429
subst 406 408 398 424 430
= 400 211
= 399 1
+ 98 1
+ 328 5
= 435 1
+ 5 50
+ 5 81
= 416 438
all 439
spec 29 5 135
spec 440 1 441
spec 27 17 442
+ 17 40
= 444 25
= 81 96
spec 15 17 135
spec 446 1 447
refl 26
law 449
subst 445 25 50 448 450
spec 414 1 420
subst 436 26 437 451 452
subst 436 437 403 443 453
= 399 13
spec 446 5 447
refl 19
law 457
subst 455 18 98 456 458
subst 433 434 403 454 459
refl 107
law 461
subst 432 19 403 460 462
subst 402 404 398 431 463
subst 401 107 398 464 462
+ 1 52
+ 466 17
+ 5 208
+ 468 32
= 469 1
+ 52 17
+ 1 471
+ 208 32
+ 5 473
= 474 8
= 473 1
+ 5 268
+ 17 85
= 478 25
= 148 211
spec 15 32 135
spec 480 17 481
refl 477
law 483
subst 479 268 328 482 484
+ 208 1
+ 17 148
= 486 487
spec 418 32 419
spec 488 17 489
subst 476 477 397 485 490
refl 472
law 492
subst 475 471 397 491 493
+ 468 1
+ 5 486
= 495 496
spec 22 52 428
spec 497 17 498
subst 470 472 398 494 499
= 395 96
= 394 1
+ 96 5
+ 333 17
= 504 1
+ 1 40
+ 5 38
= 507 8
spec 480 5 481
refl 506
law 510
subst 508 40 52 509 511
+ 333 1
+ 5 148
= 513 514
spec 22 32 428
spec 515 5 516
subst 505 506 466 512 517
= 394 50
spec 480 1 481
refl 105
law 521
subst 519 81 96 520 522
subst 502 503 466 518 523
refl 106
law 525
subst 501 105 466 524 526
subst 396 467 398 500 527
subst 396 398 107 465 528
gen 529
gen 530
gen 531
gen 532
mp 112 393 533
intro 534
+ 268 333
= 536 1
+ 83 328
= 1 538
= 538 1
+ 96 98
+ 333 328
= 542 1
+ 32 98
+ 1 544
+ 35 328
+ 5 546
= 547 8
= 546 1
= 36 487
+ 31 8
+ 5 87
= 551 552
all 553
spec 29 32 135
spec 554 5 555
spec 550 17 556
subst 549 477 397 485 557
refl 545
law 559
subst 548 544 397 558 560
spec 515 98 516
subst 543 545 398 561 562
+ 1 328
= 538 564
refl 99
law 566
subst 565 81 96 520 567
subst 540 541 398 563 568
subst 539 99 398 569 567
+ 98 96
+ 328 333
= 572 1
+ 5 564
spec 27 328 442
+ 17 96
+ 5 576
+ 32 333
+ 17 578
= 579 25
+ 35 8
= 581 514
all 582
spec 29 17 135
spec 583 1 584
spec 439 32 585
refl 577
law 587
subst 580 576 564 586 588
spec 414 96 420
subst 573 577 574 589 590
subst 573 574 398 575 591
+ 1 333
= 536 593
refl 97
law 595
subst 594 18 98 456 596
subst 537 571 398 592 597
subst 537 398 99 570 598
gen 599
gen 600
gen 601
gen 602
mp 104 535 603
intro 604
+ 264 83
+ 606 80
= 607 1
+ 35 31
+ 32 609
+ 17 610
+ 5 611
+ 1 612
+ 269 164
= 1 614
= 614 1
+ 32 35
+ 17 617
+ 5 618
+ 619 331
+ 611 218
= 621 1
+ 1 611
+ 5 623
spec 27 611 442
+ 618 331
+ 5 626
+ 610 218
+ 17 628
= 629 25
= 628 1
+ 1 610
+ 17 632
spec 439 610 585
+ 617 331
+ 17 635
+ 609 218
+ 32 637
= 638 81
= 637 1
+ 1 609
+ 32 641
spec 554 1 555
spec 582 609 643
+ 35 331
+ 32 645
+ 31 218
+ 35 647
= 648 148
+ 136 8
+ 5 270
= 650 651
all 652
spec 29 35 135
spec 653 1 654
spec 553 31 655
refl 646
law 657
subst 649 645 641 656 658
+ 609 1
+ 35 87
= 660 661
+ 152 1
= 663 551
all 664
spec 23 32 135
spec 665 35 666
spec 662 331 667
subst 640 646 642 659 668
subst 640 642 632 644 669
refl 636
law 671
subst 639 635 632 670 672
+ 610 1
+ 32 660
= 674 675
= 359 581
all 677
spec 23 17 135
spec 678 617 679
spec 676 331 680
subst 631 636 633 673 681
subst 631 633 623 634 682
refl 627
law 684
subst 630 626 623 683 685
+ 611 1
+ 17 674
= 687 688
spec 418 618 419
spec 689 331 690
subst 622 627 624 686 691
subst 622 624 613 625 692
+ 619 87
+ 611 164
= 695 687
= 270 337
spec 15 31 135
spec 697 1 698
refl 694
law 700
subst 696 87 331 699 701
+ 1 164
= 614 703
= 269 1
+ 617 98
+ 609 328
= 707 1
+ 32 468
+ 32 31
+ 17 710
+ 35 711
= 712 1
+ 32 208
+ 5 714
+ 35 710
+ 17 716
= 717 25
+ 35 81
+ 32 148
= 719 720
spec 554 17 555
spec 721 35 722
refl 715
law 724
subst 718 714 618 723 725
spec 550 208 556
subst 713 715 619 726 727
+ 35 98
+ 32 729
+ 31 328
+ 35 731
= 732 148
= 731 1
+ 17 33
= 735 25
= 87 331
spec 15 35 135
spec 737 17 738
refl 507
law 740
subst 736 38 208 739 741
+ 31 25
+ 17 87
= 743 744
spec 653 5 654
spec 745 17 746
subst 734 507 468 742 747
refl 730
law 749
subst 733 729 468 748 750
spec 662 98 667
subst 708 730 709 751 752
subst 708 709 619 728 753
+ 617 18
+ 609 268
= 756 660
refl 755
law 758
subst 757 18 98 456 759
+ 1 268
= 269 761
spec 737 32 738
refl 86
law 764
subst 762 85 617 763 765
subst 705 755 706 760 766
subst 705 706 619 754 767
refl 88
law 769
subst 704 86 619 768 770
subst 616 694 620 702 771
subst 616 620 613 693 772
subst 615 88 613 773 770
+ 1 711
+ 775 333
+ 35 136
+ 32 777
+ 5 778
+ 17 31
+ 779 780
= 781 1
+ 711 333
+ 1 783
+ 778 780
+ 5 785
= 786 8
= 785 1
+ 5 610
+ 17 789
+ 32 25
= 791 413
spec 583 5 584
spec 792 610 793
+ 710 333
+ 17 795
+ 777 780
+ 32 797
= 798 81
= 797 1
+ 5 609
+ 32 801
spec 550 609 556
+ 31 333
+ 32 804
+ 136 780
+ 35 806
= 807 148
= 806 1
+ 5 267
+ 17 276
= 811 25
spec 697 35 698
refl 810
law 814
subst 812 267 609 813 815
+ 136 25
+ 17 270
= 817 818
+ 145 8
+ 5 278
= 820 821
all 822
spec 29 31 135
spec 823 5 824
spec 819 35 825
subst 809 810 801 816 826
refl 805
law 828
subst 808 804 801 827 829
+ 777 1
+ 35 270
= 831 832
spec 665 31 666
spec 833 333 834
subst 800 805 802 830 835
subst 800 802 789 803 836
refl 796
law 838
subst 799 795 789 837 839
+ 778 1
+ 32 831
= 841 842
spec 678 710 679
spec 843 333 844
subst 788 796 790 840 845
subst 788 790 612 794 846
refl 784
law 848
subst 787 783 612 847 849
+ 779 1
+ 5 841
= 851 852
spec 22 711 428
spec 853 333 854
subst 782 784 613 850 855
+ 775 83
+ 779 80
= 858 851
spec 737 5 738
refl 857
law 861
subst 859 83 333 860 862
+ 1 80
= 607 864
= 606 1
+ 780 96
+ 32 136
+ 868 333
= 869 1
+ 1 710
+ 17 871
spec 439 710 585
+ 31 96
+ 17 874
+ 136 333
+ 32 876
= 877 81
= 876 1
+ 1 33
+ 5 137
= 881 8
spec 697 32 698
refl 880
law 884
subst 882 33 710 883 885
spec 823 1 824
spec 652 32 887
subst 879 880 871 886 888
refl 875
law 890
subst 878 874 871 889 891
+ 868 1
+ 32 270
= 893 894
spec 678 31 679
spec 895 96 896
subst 870 875 872 892 897
subst 870 872 775 873 898
+ 780 81
+ 868 83
= 901 893
refl 900
law 903
subst 902 81 96 520 904
+ 1 83
= 606 906
spec 697 17 698
refl 82
law 909
subst 907 80 780 908 910
subst 866 900 867 905 911
subst 866 867 775 899 912
refl 84
law 914
subst 865 82 775 913 915
subst 608 857 776 863 916
subst 608 776 613 856 917
subst 608 613 88 774 918
gen 919
gen 920
gen 921
gen 922
gen 923
gen 924
mp 95 605 925
intro 926
+ 255 5
= 928 1
+ 73 17
= 1 930
= 930 50
add0 1
law 933
refl 76
law 935
subst 932 75 1 934 936
subst 931 76 13 937 936
= 25 50
spec 15 5 135
spec 939 1 940
= 928 13
add0 5
law 943
refl 74
law 945
subst 942 73 5 944 946
subst 929 8 13 941 947
subst 929 13 76 938 948
gen 949
gen 950
mp 79 927 951
intro 952
+ 18 0
= 954 1
+ 98 0
= 1 956
add0 13
law 958
refl 65
law 960
subst 957 65 13 959 961
= 954 75
refl 66
law 964
subst 963 8 13 941 965
subst 955 65 13 959 966
subst 955 13 65 962 967
gen 968
gen 969
mp 72 953 970
intro 971
= 956 1
= 1 954
subst 974 66 13 967 965
subst 973 13 66 975 959
gen 976
gen 977
mp 69 972 978
intro 979
+ 232 5
= 981 1
+ 59 17
= 1 983
= 983 50
spec 3 1 135
refl 61
law 987
subst 985 2 1 986 988
subst 984 61 13 989 988
= 981 13
spec 3 5 135
refl 60
law 993
subst 991 59 5 992 994
subst 982 8 13 941 995
subst 982 13 61 990 996
gen 997
gen 998
mp 64 980 999
intro 1000
+ 38 52
= 1002 1
+ 40 208
= 1 1004
= 1004 1
+ 50 52
+ 52 208
= 1008 1
+ 17 52
+ 1 1010
= 715 8
spec 792 32 793
refl 1011
law 1014
subst 1012 1010 397 1013 1015
+ 52 1
= 1017 438
spec 22 17 428
spec 1018 52 1019
subst 1009 1011 398 1016 1020
+ 1 208
= 1004 1022
refl 53
law 1024
subst 1023 25 50 448 1025
subst 1006 1007 398 1021 1026
subst 1005 53 398 1027 1025
+ 52 50
+ 208 52
= 1030 1
+ 32 50
+ 5 1032
+ 35 52
+ 17 1034
= 1035 25
= 1034 1
+ 5 85
= 1038 8
refl 761
law 1040
subst 1039 268 328 482 1041
spec 582 17 643
subst 1037 761 564 1042 1043
refl 1033
law 1045
subst 1036 1032 564 1044 1046
spec 488 50 489
subst 1031 1033 574 1047 1048
subst 1031 574 398 575 1049
= 1002 466
refl 51
law 1052
subst 1051 40 52 509 1053
subst 1003 1029 398 1050 1054
subst 1003 398 53 1028 1055
gen 1056
gen 1057
gen 1058
gen 1059
mp 58 1001 1060
intro 1061
+ 138 41
= 1063 1
+ 34 142
= 1 1065
= 1065 1
+ 5 710
+ 1022 1068
+ 17 777
+ 1068 1070
= 1071 1
+ 208 1068
+ 1 1073
+ 710 1070
+ 5 1075
= 1076 8
= 1075 1
+ 35 1068
+ 17 1079
+ 31 1070
+ 32 1081
= 1082 81
= 1081 1
+ 5 716
+ 31 777
+ 17 1086
= 1087 25
+ 31 148
= 1089 661
spec 653 32 654
spec 1090 31 1091
refl 1085
law 1093
subst 1088 716 610 1092 1094
spec 745 710 746
subst 1084 1085 789 1095 1096
refl 1080
law 1098
subst 1083 1079 789 1097 1099
+ 710 1
+ 32 87
= 1101 1102
spec 678 35 679
spec 1103 1068 1104
subst 1078 1080 790 1100 1105
subst 1078 790 612 794 1106
refl 1074
law 1108
subst 1077 1073 612 1107 1109
+ 1068 1
+ 5 1101
= 1111 1112
spec 22 208 428
spec 1113 1068 1114
subst 1072 1074 613 1110 1115
+ 1022 41
+ 1068 142
= 1118 1111
= 142 1
+ 31 52
+ 136 208
= 1122 1
+ 5 33
+ 17 137
= 1125 25
refl 1124
law 1127
subst 1126 33 710 883 1128
spec 819 32 825
subst 1123 1124 1068 1129 1130
= 142 270
refl 41
law 1133
subst 1132 40 52 509 1134
subst 1120 1121 1068 1131 1135
refl 1117
law 1137
subst 1119 41 1068 1136 1138
+ 1 142
= 1065 1140
= 34 1
+ 710 5
= 1143 1
+ 17 211
spec 439 35 585
+ 32 152
= 1147 81
spec 737 1 738
refl 487
law 1150
subst 1148 148 211 1149 1151
spec 1103 1 1104
subst 1144 487 1145 1152 1153
subst 1144 1145 1022 1146 1154
= 34 13
refl 39
law 1157
subst 1156 38 208 739 1158
subst 1142 486 1022 1155 1159
refl 42
law 1161
subst 1141 39 1022 1160 1162
subst 1067 1117 1069 1139 1163
subst 1067 1069 613 1116 1164
subst 1066 42 613 1165 1162
+ 1068 1022
+ 1070 1068
= 1168 1
+ 710 1022
+ 5 1170
+ 777 1068
+ 17 1172
= 1173 25
= 1172 1
+ 17 609
+ 1 1176
+ 32 1177
+ 31 136
+ 32 1179
+ 5 1180
+ 35 1181
= 1182 1
+ 32 1176
+ 1 1184
+ 35 1180
+ 5 1186
= 1187 8
spec 721 609 722
refl 1185
law 1190
subst 1188 1184 611 1189 1191
spec 582 1176 643
subst 1183 1185 623 1192 1193
+ 31 1022
+ 32 1195
+ 136 1068
+ 35 1197
= 1198 148
= 1197 1
+ 31 208
+ 1 1201
+ 136 710
+ 5 1203
= 1204 8
= 1203 1
+ 17 267
+ 32 276
= 1208 81
refl 1207
law 1210
subst 1209 267 609 813 1211
+ 136 81
= 1213 894
spec 823 17 824
spec 1214 35 1215
subst 1206 1207 1176 1212 1216
refl 1202
law 1218
subst 1205 1201 1176 1217 1219
spec 652 208 887
subst 1200 1202 1177 1220 1221
refl 1196
law 1223
subst 1199 1195 1177 1222 1224
spec 833 1022 834
subst 1175 1196 1178 1225 1226
subst 1175 1178 623 1194 1227
refl 1171
law 1229
subst 1174 1170 623 1228 1230
+ 1070 1
+ 17 831
= 1232 1233
spec 418 710 419
spec 1234 1022 1235
subst 1169 1171 624 1231 1236
subst 1169 624 613 625 1237
+ 1068 36
+ 1070 41
= 1240 1232
= 41 1
+ 35 50
= 1121 1
+ 1 38
= 1124 8
refl 1245
law 1247
subst 1246 38 208 739 1248
spec 553 17 655
subst 1244 1245 1022 1249 1250
= 41 87
refl 36
law 1253
subst 1252 25 50 448 1254
subst 1242 1243 1022 1251 1255
refl 1239
law 1257
subst 1241 36 1022 1256 1258
+ 1 41
= 1063 1260
= 138 1
+ 777 17
= 1263 1
+ 32 213
spec 550 31 556
+ 136 17
+ 35 1267
= 1268 148
spec 697 5 698
refl 1147
law 1271
subst 1269 152 213 1270 1272
spec 833 5 834
subst 1264 1147 1265 1273 1274
subst 1264 1265 1068 1266 1275
= 138 50
refl 34
law 1278
subst 1277 33 710 883 1279
subst 1262 1143 1068 1276 1280
refl 37
law 1282
subst 1261 34 1068 1281 1283
subst 1064 1239 1167 1259 1284
subst 1064 1167 613 1238 1285
subst 1064 613 42 1166 1286
gen 1287
gen 1288
gen 1289
gen 1290
gen 1291
gen 1292
mp 49 1062 1293
intro 1294
+ 32 18
= 1296 1
subst 433 434 26 452 459
= 1 399
= 354 791
spec 678 5 679
spec 1300 1 1301
subst 1299 19 20 1302 458
subst 1297 19 26 1298 1303
gen 1304
gen 1305
gen 1306
mp 30 1295 1307
intro 1308
s 1
+ 18 1310
+ 5 1310
+ 17 1312
= 1311 1313
imp 21 1314
all 1315
+ 5 75
= 66 1317
ind 21
= 18 25
= 1 73
refl 75
law 1322
subst 1321 75 1 934 1323
refl 8
law 1325
subst 1320 1 75 1324 1326
add0 8
law 1328
subst 955 8 1317 1327 1329
mp 1318 1319 1330
+ 268 6
= 1332 1
s 19
s 399
= 1335 1
s 20
s 1296
= 1338 1
+ 17 9
s 18
+ 32 1341
= 1342 81
+ 17 6
= 1 1344
addS 5 1
law 1346
refl 1312
law 1348
subst 1345 1312 9 1347 1349
refl 1340
law 1351
subst 1343 9 1312 1350 1352
= 1 1342
addS 17 8
law 1355
subst 1354 1340 1337 1356 1352
subst 1339 1340 1313 1353 1357
= 1335 1310
refl 1334
law 1360
subst 1359 19 20 135 1361
subst 1336 1337 1313 1358 1362
addS 18 1
law 1364
subst 1333 1334 1313 1363 1365
intro 1366
gen 1367
mp 1316 1331 1368
gen 1369
gen 1370
mp 24 1309 1371
intro 1372
+ 1310 5
= 1312 1374
imp 14 1375
all 1376
= 75 2
ind 14
= 73 1
= 1 59
refl 2
law 1382
subst 1381 2 1 986 1383
subst 1380 1 2 1384 934
mp 1378 1379 1385
= 1344 1
= 1341 1
s 13
+ 6 17
= 1 1390
spec 11 1 135
spec 10 5 1392
refl 1374
law 1394
subst 1391 1374 1389 1393 1395
= 1341 1310
refl 9
law 1398
subst 1397 8 13 135 1399
subst 1388 1389 1374 1396 1400
subst 1387 9 1374 1401 1347
intro 1402
gen 1403
mp 1377 1386 1404
gen 1405
mp 16 1373 1406
intro 1407
+ 6 1310
s 1312
= 1409 1410
imp 10 1411
all 1412
+ 1310 0
s 75
= 1414 1415
ind 10
+ 6 0
= 1418 1
= 6 1310
refl 1310
law 1421
subst 1420 1 75 1324 1422
add0 1310
law 1424
subst 1419 1310 1415 1423 1425
mp 1416 1417 1426
s 17
+ 1428 6
= 1429 1
s 7
+ 1428 5
s 1432
= 1433 1
s 9
s 1341
= 1436 1310
refl 1435
law 1438
subst 1437 9 1312 1350 1439
= 1433 1310
refl 1431
law 1442
subst 1441 7 9 135 1443
subst 1434 1435 1410 1440 1444
addS 6 1
law 1446
subst 1430 1431 1410 1445 1447
intro 1448
gen 1449
mp 1413 1427 1450
gen 1451
mp 12 1408 1452
intro 1453
+ 0 1310
= 1455 1310
imp 3 1456
all 1457
+ 0 0
= 1459 0
ind 3
add0 0
law 1462
mp 1460 1461 1463
+ 0 6
= 1465 1
s 2
s 59
= 1468 1310
refl 1467
law 1470
subst 1469 2 1 135 1471
addS 0 1
law 1473
subst 1466 1467 1310 1472 1474
intro 1475
gen 1476
mp 1458 1464 1477
mp 4 1454 1478"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 + n2) + n4) + (n1 + (n3 + n5))) = (((n1 + n3) + n5) + (n0 + (n2 + n4)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n3 + n1)) = ((n1 + n3) + (n2 + n0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((0 + n0) + n1) = ((0 + n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n1 + n0) + 0) = ((n0 + n1) + 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) + 0) = ((n1 + n0) + 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) + n1) = ((n1 + 0) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 + n3) + (n2 + n5)) + (n1 + n4)) = (((n1 + n2) + (n3 + n4)) + (n0 + n5))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) + (n3 + n0)) = ((n0 + n3) + (n2 + n1))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 + n3) + n2) + n1) = (((n1 + n2) + n3) + n0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 + n2) + n4) + (n1 + (n3 + n5))) = (((n1 + n3) + n5) + (n0 + (n2 + n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n3 + n1)) = ((n1 + n3) + (n2 + n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((0 + n0) + n1) = ((0 + n1) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 + n0) + 0) = ((n0 + n1) + 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) + 0) = ((n1 + n0) + 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) + n1) = ((n1 + 0) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 + n3) + (n2 + n5)) + (n1 + n4)) = (((n1 + n2) + (n3 + n4)) + (n0 + n5))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) + (n3 + n0)) = ((n0 + n3) + (n2 + n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 + n3) + n2) + n1) = (((n1 + n2) + n3) + n0)))))))))))))) :=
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
