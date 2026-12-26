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
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
bot
imp 8 9
imp 4 10
imp 11 9
v n4
* 13 13
* 0 0
+ 14 15
* 13 5
+ 2 17
+ 16 18
* 1 1
* 5 5
+ 20 21
+ 19 22
+ 23 3
* 0 13
* 13 0
+ 25 26
* 13 1
* 0 5
+ 28 29
+ 27 30
* 5 1
* 1 5
+ 32 33
+ 31 34
+ 35 6
= 24 36
imp 37 9
all 38
imp 39 9
imp 12 40
all 41
all 42
all 43
all 44
v n6
v n5
* 46 47
= 48 3
= 26 3
imp 50 9
imp 49 51
imp 52 9
= 33 3
+ 46 0
+ 55 5
+ 47 13
+ 57 1
= 56 58
* 46 46
* 47 47
+ 60 61
* 47 13
* 46 0
+ 63 64
+ 62 65
+ 66 16
+ 67 3
* 47 46
+ 69 48
* 46 13
* 47 0
+ 71 72
+ 70 73
+ 74 27
+ 75 6
= 68 76
s 3
s 78
* 79 6
+ 46 47
* 81 81
+ 13 0
* 83 83
+ 82 84
+ 1 5
* 86 86
+ 85 87
= 80 88
imp 77 89
imp 59 90
imp 54 91
imp 53 92
all 93
all 94
all 95
all 96
all 97
all 98
all 99
+ 15 20
* 0 6
+ 33 102
+ 101 103
* 6 6
+ 21 105
+ 104 106
+ 107 3
* 1 0
+ 109 2
* 1 6
+ 29 111
+ 110 112
* 6 5
+ 114 7
+ 113 115
+ 116 3
= 108 117
+ 0 3
+ 1 3
= 119 120
+ 5 3
+ 6 3
= 122 123
imp 124 9
imp 121 125
imp 126 9
imp 118 127
imp 12 128
all 129
all 130
all 131
all 132
imp 127 118
all 134
all 135
all 136
all 137
+ 61 14
* 47 1
+ 26 140
+ 139 141
+ 142 101
+ 143 3
* 13 47
+ 145 63
+ 72 28
+ 146 147
+ 148 110
+ 149 5
= 144 150
+ 149 6
= 144 152
= 5 6
imp 153 154
imp 151 155
all 156
all 157
all 158
all 159
all 160
all 161
imp 54 9
imp 50 163
imp 164 9
+ 13 3
= 166 119
= 120 122
imp 168 9
imp 167 169
imp 170 9
imp 171 9
+ 78 6
= 173 5
imp 174 9
all 175
imp 176 9
imp 172 177
imp 37 178
imp 165 179
all 180
all 181
all 182
all 183
all 184
imp 185 9
imp 162 186
imp 187 9
imp 188 9
imp 138 189
imp 190 9
imp 191 9
imp 133 192
imp 193 9
imp 194 9
imp 100 195
imp 196 9
imp 197 9
imp 45 198
imp 199 9"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
= 11 8
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 8
imp 94 89
all 95
imp 96 89
all 97
= 8 0
= 28 8
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 0
= 108 20
imp 109 89
all 110
imp 111 89
= 108 8
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 0
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 20
+ 128 0
+ 107 8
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
* 122 20
+ 141 0
* 107 8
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
s 20
+ 154 0
= 155 9
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 10 8
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 8
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 0 1
imp 177 89
s 0
= 8 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 11 20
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
= 65 1
= 108 21
imp 203 89
imp 202 204
imp 205 89
imp 206 89
all 207
imp 208 89
imp 209 89
all 210
imp 211 89
all 212
all 213
v n5
+ 215 20
+ 122 107
= 216 217
+ 215 0
+ 122 8
= 219 220
imp 203 221
imp 218 222
all 223
all 224
all 225
all 226
all 227
all 228
s 57
* 107 107
* 20 20
+ 231 232
* 107 0
+ 75 234
+ 233 235
* 8 8
* 0 0
+ 237 238
+ 236 239
* 230 240
* 20 107
* 107 20
+ 242 243
+ 143 76
+ 244 245
+ 70 65
+ 246 247
* 1 248
+ 241 249
+ 244 247
* 21 108
* 108 21
+ 252 253
+ 251 254
+ 250 255
* 1 240
* 230 248
+ 257 258
+ 233 239
* 108 108
* 21 21
+ 261 262
+ 260 263
+ 259 264
= 256 265
all 266
all 267
all 268
all 269
v n7
+ 271 122
v n6
+ 273 215
= 272 274
+ 271 107
+ 276 123
+ 273 20
+ 215 8
+ 278 279
= 277 280
imp 203 281
imp 275 282
all 283
all 284
all 285
all 286
all 287
all 288
all 289
all 290
+ 239 1
* 11 11
+ 247 293
= 292 294
imp 202 295
all 296
all 297
* 215 8
* 122 0
+ 299 300
+ 301 235
* 122 8
* 215 0
+ 303 304
+ 305 245
= 302 306
imp 218 307
all 308
all 309
all 310
all 311
all 312
all 313
* 271 107
* 273 20
+ 315 316
+ 317 305
* 273 107
* 271 20
+ 319 320
+ 321 301
= 318 322
imp 203 323
imp 275 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
* 215 122
= 334 1
= 243 1
+ 216 0
+ 217 8
= 337 338
* 215 215
* 122 122
+ 340 341
* 122 107
* 215 20
+ 343 344
+ 342 345
+ 346 233
* 230 347
* 122 215
+ 349 334
* 215 107
+ 351 141
+ 350 352
+ 353 244
* 230 354
+ 215 122
* 356 356
+ 107 20
* 358 358
+ 357 359
+ 360 293
+ 355 361
= 348 362
imp 339 363
imp 202 364
imp 336 365
imp 335 366
all 367
all 368
all 369
all 370
all 371
all 372
= 10 20
imp 374 89
all 375
imp 376 89
imp 186 377
all 378
all 379
imp 172 89
imp 381 190
all 382
all 383
s 122
+ 385 0
= 386 107
imp 387 89
all 388
imp 389 89
+ 57 0
= 391 20
imp 392 89
all 393
imp 394 89
s 141
+ 396 0
= 397 143
imp 398 89
all 399
imp 400 89
imp 103 401
imp 395 402
imp 390 403
all 404
all 405
all 406
all 407
imp 202 89
imp 336 409
imp 410 89
+ 341 231
+ 243 303
+ 412 413
+ 232 237
+ 414 415
+ 416 1
* 107 122
+ 418 343
+ 141 143
+ 419 420
* 8 20
+ 422 75
+ 421 423
+ 424 0
= 417 425
imp 426 89
all 427
imp 428 89
imp 411 429
all 430
all 431
all 432
all 433
* 273 215
= 435 1
= 343 1
imp 437 89
imp 436 438
imp 439 89
= 75 1
+ 273 107
+ 442 8
+ 356 20
= 443 444
* 273 273
+ 446 340
+ 334 319
+ 447 448
+ 449 412
+ 450 1
* 215 273
+ 452 435
* 273 122
+ 454 351
+ 453 455
+ 456 419
+ 457 0
= 451 458
* 230 0
* 274 274
* 217 217
+ 461 462
+ 463 262
= 460 464
imp 459 465
imp 445 466
imp 441 467
imp 440 468
all 469
all 470
all 471
all 472
all 473
all 474
all 475
= 11 1
= 8 1
imp 478 178
imp 479 89
imp 477 480
all 481
all 482
= 358 1
imp 477 89
imp 484 485
imp 486 89
+ 107 1
+ 20 1
= 488 489
+ 8 1
= 491 2
imp 492 89
imp 490 493
imp 494 89
imp 487 495
all 496
all 497
all 498
all 499
= 391 8
imp 501 89
all 502
imp 503 89
= 391 75
imp 505 89
all 506
imp 507 89
imp 504 508
imp 395 509
all 510
all 511
= 238 1
imp 513 177
all 514
+ 240 1
+ 248 1
= 516 517
imp 518 495
imp 411 519
all 520
all 521
all 522
all 523
= 21 108
imp 203 525
all 526
all 527
all 528
all 529
+ 271 20
= 531 442
imp 221 89
imp 532 533
imp 534 89
* 271 271
+ 536 446
* 271 122
+ 435 538
+ 537 539
+ 540 342
+ 541 248
* 273 271
* 271 273
+ 543 544
* 271 215
+ 546 454
+ 545 547
+ 548 350
+ 549 240
= 542 550
imp 535 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
imp 495 518
all 561
all 562
all 563
all 564
+ 8 20
+ 0 107
= 566 567
imp 203 568
all 569
all 570
all 571
all 572
+ 347 1
+ 354 8
= 574 575
+ 354 0
= 574 577
imp 578 99
imp 576 579
all 580
all 581
all 582
all 583
all 584
all 585
imp 441 89
imp 437 587
imp 588 89
+ 122 1
= 590 488
= 489 491
imp 592 89
imp 591 593
imp 594 89
imp 595 89
imp 596 504
imp 426 597
imp 589 598
all 599
all 600
all 601
all 602
all 603
imp 604 89
imp 586 605
imp 606 89
imp 607 89
imp 565 608
imp 609 89
imp 610 89
imp 524 611
imp 612 89
imp 613 89
imp 476 614
imp 615 89
hyp
mp 434 617 617
mp 476 617 617
mp 524 617 617
mp 565 617 617
mp 586 617 617
mp 604 622 617
intro 623
mp 607 621 624
intro 625
mp 610 620 626
intro 627
mp 613 619 628
intro 629
mp 616 618 630
intro 631
intro 632
= 1 0
imp 634 89
imp 635 504
imp 97 636
spec 196 1 617
spec 637 0 638
spec 97 0 617
mp 97 639 640
+ 424 1
= 417 642
= 234 1
imp 644 89
imp 335 645
imp 646 89
+ 343 304
+ 342 648
+ 231 238
+ 649 650
+ 651 1
+ 351 300
+ 350 653
* 0 107
+ 655 234
+ 654 656
+ 657 1
= 652 658
+ 215 1
= 660 590
= 488 2
imp 662 89
imp 661 663
imp 664 89
imp 659 665
imp 647 666
imp 436 409
imp 668 89
* 273 0
+ 299 670
+ 447 671
+ 672 239
+ 673 1
* 273 8
+ 675 304
+ 453 676
+ 677 247
+ 678 1
= 674 679
+ 273 1
= 681 660
imp 682 493
imp 683 89
imp 680 684
imp 669 685
all 686
= 320 1
imp 688 409
imp 689 89
+ 536 232
* 271 0
+ 75 692
+ 691 693
+ 694 239
+ 695 1
* 20 271
+ 697 320
* 271 8
+ 699 76
+ 698 700
+ 701 247
+ 702 1
= 696 703
+ 271 1
= 705 489
imp 706 493
imp 707 89
imp 704 708
imp 690 709
all 710
all 711
spec 523 122 617
spec 712 107 713
spec 687 20 714
spec 667 8 715
mp 589 716 617
subst 578 0 1 617 617
mp 643 717 718
mp 595 617 719
intro 720
refl 1
law 722
subst 177 1 0 617 723
mp 177 721 724
intro 725
mp 635 641 726
intro 727
intro 728
intro 729
gen 730
gen 731
gen 732
gen 733
gen 734
mp 604 633 735
intro 736
= 20 0
= 489 0
spec 6 0 617
+ 8 354
+ 1 347
= 741 742
+ 20 457
+ 1 450
= 744 745
+ 450 0
+ 457 8
= 747 748
+ 1 8
= 28 750
imp 749 751
imp 746 752
+ 107 549
+ 1 541
= 754 755
+ 541 0
+ 549 8
= 757 758
= 108 750
imp 759 760
imp 756 761
all 762
v n8
* 764 764
+ 765 536
* 764 215
+ 544 767
+ 766 768
+ 769 447
+ 1 770
= 128 771
+ 770 0
= 773 21
= 123 750
imp 774 775
imp 772 776
all 777
all 778
+ 1 107
= 216 780
= 219 750
imp 203 782
imp 781 783
all 784
all 785
all 786
= 278 217
+ 273 0
= 789 220
imp 203 790
imp 788 791
all 792
all 793
all 794
all 795
spec 228 8 617
spec 796 1 797
spec 787 347 798
spec 779 354 799
spec 763 0 800
spec 753 1 801
+ 457 20
= 747 803
+ 0 450
= 744 805
imp 804 806
+ 8 549
+ 0 541
= 808 809
imp 759 810
all 811
+ 0 770
= 566 813
imp 774 814
all 815
all 816
spec 572 347 617
spec 817 354 818
spec 812 8 819
spec 807 1 820
mp 576 821 617
mp 743 802 822
mp 578 823 617
subst 739 5 0 740 824
= 0 489
add0 8
law 827
refl 491
law 829
subst 826 491 8 828 830
subst 738 491 0 825 831
intro 832
intro 833
gen 834
gen 835
gen 836
gen 837
gen 838
gen 839
mp 586 737 840
intro 841
+ 20 107
= 843 0
= 358 0
+ 0 122
= 123 846
spec 18 107 617
spec 847 0 848
= 0 220
refl 108
law 851
subst 850 108 21 617 852
subst 845 108 567 849 853
= 0 358
= 108 567
spec 18 20 617
spec 856 8 857
refl 21
law 859
subst 855 21 566 858 860
subst 844 21 567 854 861
intro 862
gen 863
gen 864
gen 865
gen 866
mp 573 842 867
intro 868
* 1 1
+ 870 870
+ 871 871
+ 872 871
+ 873 1
= 874 874
+ 240 873
+ 248 873
= 876 877
+ 416 873
+ 424 873
= 879 880
+ 873 0
= 882 874
+ 416 0
= 884 642
imp 883 885
imp 881 886
+ 347 873
+ 354 873
= 888 889
+ 873 8
= 882 891
+ 347 0
= 893 575
imp 892 894
imp 890 895
all 896
+ 450 20
+ 457 873
= 898 899
= 882 21
imp 901 749
imp 900 902
all 903
all 904
+ 541 20
+ 549 107
= 906 907
imp 203 759
imp 908 909
all 910
all 911
all 912
+ 770 20
= 914 217
= 773 220
imp 203 916
imp 915 917
all 918
all 919
all 920
all 921
spec 228 240 617
spec 922 248 923
spec 913 873 924
spec 905 873 925
spec 897 1 926
spec 887 1 927
= 28 491
imp 929 89
imp 591 930
imp 931 89
+ 870 54
+ 871 933
+ 51 54
+ 934 935
+ 416 936
+ 870 238
+ 934 938
+ 424 939
= 937 940
imp 932 941
imp 661 204
imp 943 89
* 1 8
+ 945 54
+ 871 946
+ 947 247
+ 347 948
+ 947 239
+ 354 950
= 949 951
imp 944 952
all 953
= 278 660
= 123 130
imp 956 89
imp 955 957
imp 958 89
* 20 1
* 1 20
+ 960 961
+ 945 76
+ 962 963
+ 964 247
+ 450 965
+ 870 232
+ 75 54
+ 967 968
+ 969 239
+ 457 970
= 966 971
imp 959 972
all 973
all 974
+ 764 20
= 976 276
imp 790 89
imp 977 978
imp 979 89
* 764 122
+ 544 981
+ 766 982
+ 446 341
+ 983 984
+ 985 248
* 271 764
* 764 271
+ 987 988
* 764 273
+ 990 538
+ 989 991
* 122 273
+ 993 454
+ 992 994
+ 995 240
= 986 996
imp 980 997
all 998
all 999
all 1000
all 1001
v n9
+ 1003 20
+ 764 107
= 1004 1005
imp 1006 533
imp 1007 89
* 1003 1003
+ 1009 765
* 1003 122
+ 767 1011
+ 1010 1012
+ 1013 342
+ 1014 248
* 764 1003
* 1003 764
+ 1016 1017
* 1003 215
+ 1019 981
+ 1018 1020
+ 1021 350
+ 1022 240
= 1015 1023
imp 1008 1024
all 1025
all 1026
all 1027
all 1028
all 1029
v n10
+ 1031 20
= 1032 442
imp 1033 533
imp 1034 89
* 1031 1031
+ 1036 446
* 1031 122
+ 435 1038
+ 1037 1039
+ 1040 342
+ 1041 248
* 273 1031
* 1031 273
+ 1043 1044
* 1031 215
+ 1046 454
+ 1045 1047
+ 1048 350
+ 1049 240
= 1042 1050
imp 1035 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
spec 559 107 617
spec 1058 20 1059
spec 1030 8 1060
spec 1002 0 1061
spec 555 1 1062
spec 975 1 1063
spec 954 1 1064
spec 942 1 1065
mp 495 1066 617
mp 878 928 1067
refl 874
law 1069
mp 875 1068 1070
intro 1071
gen 1072
gen 1073
gen 1074
gen 1075
mp 565 869 1076
intro 1077
+ 342 247
+ 350 239
= 1079 1080
+ 540 246
+ 548 236
= 1082 1083
+ 769 421
+ 990 546
+ 989 1086
+ 1087 414
= 1085 1088
+ 447 0
+ 453 415
= 1090 1091
+ 421 0
+ 770 1093
+ 1087 453
+ 1095 416
= 1094 1096
imp 1092 1097
imp 1089 1098
* 1003 273
+ 988 1100
+ 1010 1101
+ 1102 353
* 1003 271
+ 1104 990
+ 1018 1105
+ 1106 346
= 1103 1107
+ 537 0
+ 545 8
= 1109 1110
+ 1102 537
+ 353 0
+ 1112 1113
+ 1106 545
+ 346 8
+ 1115 1116
= 1114 1117
imp 1111 1118
imp 1108 1119
all 1120
+ 1036 1009
* 1031 271
+ 1017 1123
+ 1122 1124
+ 1125 456
* 1003 1031
* 1031 1003
+ 1127 1128
* 1031 764
+ 1130 1104
+ 1129 1131
+ 1132 449
= 1126 1133
+ 766 0
= 1135 21
+ 1125 766
+ 456 0
+ 1137 1138
+ 1132 20
+ 449 8
+ 1140 1141
= 1139 1142
imp 1136 1143
imp 1134 1144
all 1145
all 1146
v n11
* 1148 1148
+ 1149 1036
* 1148 764
+ 1128 1151
+ 1150 1152
+ 1153 548
* 1031 1148
* 1148 1031
+ 1155 1156
* 1148 1003
+ 1158 1130
+ 1157 1159
+ 1160 540
= 1154 1161
+ 1153 107
+ 548 0
+ 1163 1164
+ 1160 20
+ 540 8
+ 1166 1167
= 1165 1168
imp 203 1169
imp 1162 1170
all 1171
all 1172
all 1173
v n12
* 1175 1175
+ 1176 1149
* 1175 1003
+ 1156 1178
+ 1177 1179
+ 1180 122
* 1148 1175
* 1175 1148
+ 1182 1183
* 1175 1031
+ 1185 1158
+ 1184 1186
+ 1187 769
= 1181 1188
+ 1180 107
+ 1190 123
+ 1187 20
+ 769 8
+ 1192 1193
= 1191 1194
imp 203 1195
imp 1189 1196
all 1197
all 1198
all 1199
all 1200
v n13
* 1202 1202
+ 1203 1176
* 1202 1031
+ 1183 1205
+ 1204 1206
+ 1207 122
* 1175 1202
* 1202 1175
+ 1209 1210
* 1202 1148
+ 1212 1185
+ 1211 1213
+ 1214 215
= 1208 1215
+ 1207 107
+ 1217 123
+ 1214 20
+ 1219 279
= 1218 1220
imp 203 1221
imp 1216 1222
all 1223
all 1224
all 1225
all 1226
all 1227
v n14
* 1229 1229
+ 1230 1203
* 1229 1148
+ 1210 1232
+ 1231 1233
+ 1234 122
= 1235 274
+ 1234 107
+ 1237 123
= 1238 280
imp 203 1239
imp 1236 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
spec 290 540 617
spec 1247 548 1248
spec 1228 236 1249
spec 1201 246 1250
spec 1174 342 1251
spec 1147 350 1252
spec 1121 239 1253
spec 1099 247 1254
+ 539 245
+ 547 235
= 1256 1257
+ 537 244
+ 545 233
= 1259 1260
+ 766 419
+ 989 412
= 1262 1263
+ 768 0
+ 1086 413
= 1265 1266
+ 419 0
+ 769 1268
= 1269 1088
imp 1267 1270
imp 1264 1271
+ 1010 350
+ 1018 342
= 1273 1274
+ 1101 0
+ 1105 8
= 1276 1277
+ 350 0
+ 1102 1279
+ 342 8
+ 1106 1281
= 1280 1282
imp 1278 1283
imp 1275 1284
all 1285
+ 1122 453
+ 1129 447
= 1287 1288
+ 1124 0
= 1290 21
+ 453 0
+ 1125 1292
+ 1129 20
+ 447 8
+ 1294 1295
= 1293 1296
imp 1291 1297
imp 1289 1298
all 1299
all 1300
+ 1150 545
+ 1157 537
= 1302 1303
+ 1150 107
+ 545 0
+ 1305 1306
+ 1157 20
+ 537 8
+ 1308 1309
= 1307 1310
imp 203 1311
imp 1304 1312
all 1313
all 1314
all 1315
+ 1177 122
+ 1184 766
= 1317 1318
+ 1177 107
+ 1320 123
+ 1184 20
+ 766 8
+ 1322 1323
= 1321 1324
imp 203 1325
imp 1319 1326
all 1327
all 1328
all 1329
all 1330
+ 1204 122
+ 1211 215
= 1332 1333
+ 1204 107
+ 1335 123
+ 1211 20
+ 1337 279
= 1336 1338
imp 203 1339
imp 1334 1340
all 1341
all 1342
all 1343
all 1344
all 1345
+ 1231 122
= 1347 274
+ 1231 107
+ 1349 123
= 1350 280
imp 203 1351
imp 1348 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
spec 290 537 617
spec 1359 545 1360
spec 1346 233 1361
spec 1331 244 1362
spec 1316 539 1363
spec 1301 547 1364
spec 1286 235 1365
spec 1272 245 1366
= 1005 272
+ 764 0
= 1369 272
+ 418 300
+ 766 1371
+ 341 234
+ 989 1373
= 1372 1374
imp 1370 1375
imp 1368 1376
+ 1003 122
+ 764 215
= 1378 1379
+ 1003 0
+ 764 8
= 1381 1382
+ 1010 305
+ 1018 301
= 1384 1385
imp 1383 1386
imp 1380 1387
all 1388
+ 1031 215
+ 1003 273
= 1390 1391
+ 1031 0
= 1393 21
* 1003 20
+ 1036 1395
+ 1396 671
* 1031 20
+ 1127 1398
+ 1399 676
= 1397 1400
imp 1394 1401
imp 1392 1402
all 1403
all 1404
+ 1148 273
+ 1031 271
= 1406 1407
* 1148 107
+ 1409 1398
+ 675 692
+ 1410 1411
* 1031 107
* 1148 20
+ 1413 1414
+ 699 670
+ 1415 1416
= 1412 1417
imp 203 1418
imp 1408 1419
all 1420
all 1421
all 1422
+ 1175 122
+ 1148 764
= 1424 1425
* 1175 107
+ 1427 1414
* 764 0
+ 303 1429
+ 1428 1430
* 1175 20
+ 1409 1432
* 764 8
+ 1434 300
+ 1433 1435
= 1431 1436
imp 203 1437
imp 1426 1438
all 1439
all 1440
all 1441
all 1442
+ 1202 122
+ 1175 215
= 1444 1445
* 1202 107
+ 1447 1432
+ 1448 305
* 1202 20
+ 1427 1450
+ 1451 301
= 1449 1452
imp 203 1453
imp 1446 1454
all 1455
all 1456
all 1457
all 1458
all 1459
+ 1229 122
= 1461 274
* 1229 107
+ 1463 316
+ 1464 305
* 1229 20
+ 319 1466
+ 1467 301
= 1465 1468
imp 203 1469
imp 1462 1470
all 1471
all 1472
all 1473
all 1474
all 1475
all 1476
spec 332 271 617
spec 1477 273 1478
spec 1460 107 1479
spec 1443 20 1480
spec 1423 271 1481
spec 1405 273 1482
spec 1389 107 1483
spec 1377 20 1484
mp 532 1485 617
mp 532 1486 617
mp 1261 1367 1487
= 1257 1256
+ 1086 0
+ 768 420
= 1490 1491
= 1491 1490
imp 1492 1493
+ 1105 0
+ 1101 8
= 1495 1496
= 1496 1495
imp 1497 1498
all 1499
+ 1131 0
= 1501 21
= 21 1501
imp 1502 1503
all 1504
all 1505
spec 529 547 617
spec 1506 539 1507
spec 1500 245 1508
spec 1494 235 1509
= 789 216
+ 243 300
+ 1086 1512
+ 141 234
+ 768 1514
= 1513 1515
imp 1511 1516
imp 1368 1517
+ 271 0
+ 273 8
= 1519 1520
+ 1105 305
+ 1101 301
= 1522 1523
imp 1521 1524
imp 1380 1525
all 1526
= 1369 21
+ 1130 1395
+ 1529 671
+ 1017 1398
+ 1531 676
= 1530 1532
imp 1528 1533
imp 1392 1534
all 1535
all 1536
spec 1423 215 1481
spec 1537 122 1538
spec 1527 8 1539
spec 1518 0 1540
mp 532 1541 617
mp 221 1542 617
mp 1489 1510 1543
mp 1258 1488 1544
mp 1084 1255 1545
= 1520 216
+ 422 76
+ 447 1548
+ 232 65
+ 453 1550
= 1549 1551
imp 1511 1552
imp 1547 1553
+ 537 235
+ 545 245
= 1555 1556
imp 1521 1557
imp 532 1558
all 1559
+ 765 320
+ 143 300
+ 1561 1562
* 764 20
+ 987 1564
+ 303 234
+ 1565 1566
= 1563 1567
imp 1528 1568
imp 1368 1569
all 1570
all 1571
* 1003 107
+ 1573 1564
+ 1574 305
* 764 107
+ 1576 1395
+ 1577 301
= 1575 1578
imp 203 1579
imp 1380 1580
all 1581
all 1582
all 1583
+ 1031 122
= 1585 1391
+ 1413 1395
+ 303 670
+ 1587 1588
+ 1573 1398
+ 675 300
+ 1590 1591
= 1589 1592
imp 203 1593
imp 1586 1594
all 1595
all 1596
all 1597
all 1598
+ 1148 122
= 1600 1390
+ 1410 305
+ 1415 301
= 1602 1603
imp 203 1604
imp 1601 1605
all 1606
all 1607
all 1608
all 1609
all 1610
= 1424 274
+ 1427 316
+ 1613 305
+ 319 1432
+ 1615 301
= 1614 1616
imp 203 1617
imp 1612 1618
all 1619
all 1620
all 1621
all 1622
all 1623
all 1624
spec 332 215 617
spec 1625 122 1626
spec 1611 8 1627
spec 1599 0 1628
spec 1584 215 1629
spec 1572 122 1630
spec 1560 8 1631
spec 1554 0 1632
mp 221 1633 617
mp 221 1634 617
mp 1081 1546 1635
intro 1636
mp 221 617 617
intro 1638
intro 1639
mp 534 617 1640
intro 1641
dne 1642
mp 221 1637 1643
intro 1644
mp 532 617 617
intro 1646
intro 1647
mp 534 617 1648
intro 1649
dne 1650
mp 532 1645 1651
intro 1652
mp 535 1653 617
intro 1654
gen 1655
gen 1656
gen 1657
gen 1658
gen 1659
gen 1660
gen 1661
gen 1662
mp 560 1078 1663
intro 1664
subst 845 108 108 852 853
subst 845 21 108 1666 860
intro 1667
gen 1668
gen 1669
gen 1670
gen 1671
mp 530 1665 1672
intro 1673
imp 339 89
imp 202 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
+ 442 0
= 1683 21
imp 1684 89
imp 202 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
spec 213 108 617
spec 1693 21 1694
imp 490 89
imp 661 1696
imp 1697 89
= 361 1
= 360 1
= 293 1
imp 1701 89
imp 1700 1702
imp 1703 89
= 357 1
= 359 1
imp 1706 89
imp 1705 1707
imp 1708 89
= 356 1
imp 484 89
imp 1710 1711
imp 1712 89
= 274 1
= 123 1
imp 1715 89
imp 1714 1716
imp 1717 89
= 590 2
imp 1719 89
imp 682 1720
imp 1721 89
imp 1718 1722
+ 271 273
= 1724 1
imp 1725 485
imp 1726 89
= 705 681
imp 1728 493
imp 1729 89
imp 1727 1730
all 1731
= 976 1
imp 1733 485
imp 1734 89
+ 764 1
= 1736 489
imp 1737 493
imp 1738 89
imp 1735 1739
all 1740
all 1741
spec 499 215 617
spec 1742 122 1743
spec 1732 107 1744
spec 1723 20 1745
spec 514 356 617
mp 1705 1747 617
mp 1710 617 1748
spec 514 358 617
mp 1706 1750 617
mp 484 1749 1751
intro 1752
mp 1713 1746 1753
intro 1754
mp 1706 617 617
intro 1756
intro 1757
mp 1708 617 1758
intro 1759
dne 1760
mp 1706 1755 1761
intro 1762
mp 1705 617 617
intro 1764
intro 1765
mp 1708 617 1766
intro 1767
dne 1768
mp 1705 1763 1769
intro 1770
+ 461 0
= 1772 1
= 461 1
imp 1774 178
imp 1775 89
imp 1773 1776
spec 482 357 617
spec 1777 359 1778
mp 1700 1779 617
mp 1709 1771 1780
intro 1781
mp 1701 617 617
intro 1783
intro 1784
mp 1703 617 1785
intro 1786
dne 1787
mp 1701 1782 1788
intro 1789
mp 1700 617 617
intro 1791
intro 1792
mp 1703 617 1793
intro 1794
dne 1795
mp 1700 1790 1796
intro 1797
+ 463 0
= 1799 1
= 463 1
imp 1801 178
imp 1802 89
imp 1800 1803
spec 482 360 617
spec 1804 293 1805
mp 1699 1806 617
mp 1704 1798 1807
intro 1808
= 464 0
* 230 1
= 1811 0
+ 57 57
* 1813 1
mul0 1813
law 1815
= 1811 51
= 0 1813
= 1813 0
+ 57 1
s 1820
= 1821 179
add0 57
law 1823
refl 1821
law 1825
subst 1822 1820 57 1824 1826
addS 57 1
law 1828
subst 1819 1821 230 1827 1829
refl 1813
law 1831
subst 1818 1813 230 1830 1832
refl 1811
law 1834
subst 1817 230 1813 1833 1835
subst 1812 1814 1 1816 1836
= 0 1811
+ 354 1
= 574 1839
imp 336 89
imp 335 1841
imp 1842 89
= 544 1
imp 335 89
imp 1844 1845
imp 1846 89
= 143 1
+ 272 8
+ 274 107
= 1849 1850
+ 541 1
+ 549 0
= 1852 1853
* 1724 1724
+ 1855 357
* 130 130
+ 1856 1857
= 460 1858
imp 1854 1859
imp 1851 1860
imp 1848 1861
imp 1847 1862
all 1863
= 988 1
imp 436 89
imp 1865 1866
imp 1867 89
+ 1379 8
+ 1724 20
= 1869 1870
+ 770 1
+ 1095 0
= 1872 1873
+ 764 271
* 1875 1875
+ 1876 461
+ 1877 262
= 460 1878
imp 1874 1879
imp 1871 1880
imp 441 1881
imp 1868 1882
all 1883
all 1884
= 1017 1
= 315 1
imp 1887 89
imp 1886 1888
imp 1889 89
+ 1003 107
+ 1891 8
+ 1875 20
= 1892 1893
+ 988 1573
+ 1010 1895
+ 536 231
+ 1896 1897
+ 1898 1
+ 1104 1576
+ 1018 1900
* 107 271
+ 1902 315
+ 1901 1903
+ 1904 0
= 1899 1905
+ 1003 764
* 1907 1907
* 276 276
+ 1908 1909
+ 1910 262
= 460 1911
imp 1906 1912
imp 1894 1913
imp 441 1914
imp 1890 1915
all 1916
all 1917
all 1918
= 1128 1
imp 1920 438
imp 1921 89
+ 1031 107
+ 1923 8
+ 1378 20
= 1924 1925
+ 1011 1413
+ 1122 1927
+ 1928 412
+ 1929 1
+ 1038 1573
+ 1129 1931
+ 1932 419
+ 1933 0
= 1930 1934
+ 1031 1003
* 1936 1936
+ 1937 462
+ 1938 262
= 460 1939
imp 1935 1940
imp 1926 1941
imp 441 1942
imp 1922 1943
all 1944
all 1945
all 1946
all 1947
* 1148 215
= 1949 1
imp 1950 438
imp 1951 89
+ 1148 107
+ 1953 8
= 1954 444
+ 1149 340
+ 334 1409
+ 1956 1957
+ 1958 412
+ 1959 1
* 215 1148
+ 1961 1949
* 1148 122
+ 1963 351
+ 1962 1964
+ 1965 419
+ 1966 0
= 1960 1967
+ 1148 215
* 1969 1969
+ 1970 462
+ 1971 262
= 460 1972
imp 1968 1973
imp 1955 1974
imp 441 1975
imp 1952 1976
all 1977
all 1978
all 1979
all 1980
all 1981
spec 475 215 617
spec 1982 122 1983
spec 1948 107 1984
spec 1919 20 1985
spec 1885 8 1986
spec 1864 0 1987
spec 469 1 1988
mp 1843 1989 617
mp 202 1990 617
mp 339 1991 617
mp 1840 1992 617
subst 1838 1811 361 1993 1835
subst 1810 1811 1 1837 1994
mp 1699 1809 1995
intro 1996
mp 339 617 617
intro 1998
intro 1999
mp 1676 617 2000
intro 2001
dne 2002
mp 339 1997 2003
intro 2004
mp 202 617 617
intro 2006
intro 2007
mp 1676 617 2008
intro 2009
dne 2010
mp 202 2005 2011
intro 2012
mp 1677 2013 617
mp 1698 617 2014
intro 2015
gen 2016
mp 1679 617 2017
intro 2018
dne 2019
mp 595 617 2020
intro 2021
gen 2022
mp 1682 1695 2023
intro 2024
dne 2025
intro 2026
intro 2027
gen 2028
gen 2029
gen 2030
gen 2031
mp 524 1674 2032
intro 2033
= 1 238
= 391 237
imp 2036 89
all 2037
imp 2038 89
imp 504 635
spec 175 1 617
spec 2040 238 2041
spec 511 0 617
spec 510 0 2043
mp 177 617 724
intro 2045
mp 635 641 2046
mp 504 2044 2047
mp 504 2048 2047
mp 2039 2042 2049
= 0 237
refl 238
law 2052
subst 2051 238 1 617 2053
mp 2035 2050 2054
intro 2055
dne 2056
intro 2057
gen 2058
mp 515 2034 2059
intro 2060
* 57 57
+ 2062 0
= 2063 75
imp 2064 89
all 2065
imp 2066 89
= 391 2062
imp 2068 89
all 2069
imp 2070 89
= 2063 8
imp 2072 89
all 2073
imp 2074 89
imp 2075 504
imp 2071 2076
imp 103 504
imp 395 2078
all 2079
spec 120 57 617
spec 2080 2062 2081
spec 2077 65 2082
= 57 2062
= 57 0
imp 2085 504
spec 105 57 617
spec 2086 2062 2087
= 0 2062
spec 62 57 617
refl 2062
law 2091
subst 2089 2062 57 2090 2092
mp 2084 2088 2093
mp 2071 2083 2094
= 391 107
imp 2096 89
all 2097
imp 2098 89
= 2063 143
imp 2100 89
all 2101
imp 2102 89
imp 504 2103
imp 2099 2104
= 391 122
imp 2106 89
all 2107
imp 2108 89
* 57 20
+ 2110 0
= 2111 303
imp 2112 89
all 2113
imp 2114 89
imp 103 2115
imp 2109 2116
all 2117
= 2111 143
imp 2119 89
all 2120
imp 2121 89
imp 103 2122
imp 2099 2123
all 2124
all 2125
spec 152 57 617
spec 2126 8 2127
spec 2118 57 2128
spec 2105 0 2129
mp 395 2130 617
mp 504 2131 617
mp 2067 2095 2132
intro 2133
intro 2134
gen 2135
gen 2136
mp 512 2061 2137
intro 2138
= 107 1
= 20 1
imp 2141 89
imp 2140 2142
imp 2143 89
= 2 488
= 0 122
refl 107
law 2147
subst 2146 107 1 617 2148
+ 1 1
= 2150 2
= 0 107
refl 20
law 2153
subst 2152 20 1 617 2154
refl 2150
law 2156
subst 2151 1 20 2155 2157
subst 2145 1 107 2149 2158
mp 490 617 2159
= 2 491
= 0 20
refl 8
law 2163
subst 2162 8 1 617 2164
= 0 8
refl 0
law 2167
subst 2166 0 1 617 2168
subst 2151 1 0 2169 2157
subst 2161 1 8 2165 2170
mp 492 2160 2171
intro 2172
intro 2173
mp 177 617 617
intro 2175
intro 2176
mp 479 617 2177
intro 2178
dne 2179
mp 177 2174 2180
intro 2181
mp 478 617 617
intro 2183
intro 2184
mp 479 617 2185
intro 2186
dne 2187
mp 478 2182 2188
intro 2189
= 28 1
imp 2141 178
imp 2192 89
imp 2191 2193
spec 482 8 617
spec 2194 0 2195
mp 477 2196 617
mp 480 2190 2197
intro 2198
mp 2141 617 617
intro 2200
intro 2201
mp 2143 617 2202
intro 2203
dne 2204
mp 2141 2199 2205
intro 2206
mp 2140 617 617
intro 2208
intro 2209
mp 2143 617 2210
intro 2211
dne 2212
mp 2140 2207 2213
intro 2214
= 122 1
imp 2216 178
imp 2217 89
imp 1715 2218
spec 482 107 617
spec 2219 20 2220
mp 484 2221 617
mp 2144 2215 2222
intro 2223
mp 477 617 617
intro 2225
intro 2226
mp 486 617 2227
intro 2228
dne 2229
mp 477 2224 2230
intro 2231
mp 484 617 617
intro 2233
intro 2234
mp 486 617 2235
intro 2236
dne 2237
mp 484 2232 2238
intro 2239
mp 487 2240 617
intro 2241
gen 2242
gen 2243
gen 2244
gen 2245
mp 500 2139 2246
intro 2247
= 5 20
imp 2249 89
all 2250
imp 2251 89
imp 2191 89
all 2253
imp 2254 89
= 11 107
imp 2256 89
all 2257
imp 2258 89
imp 2259 738
imp 116 2260
spec 200 8 617
spec 2261 1 2262
+ 489 0
= 2264 1
imp 2265 89
all 2266
imp 2267 89
= 28 489
imp 2269 89
all 2270
imp 2271 89
= 108 488
imp 2273 89
all 2274
imp 2275 89
+ 488 0
= 2277 8
imp 2278 89
all 2279
imp 2280 89
imp 2281 116
imp 2276 2282
= 123 20
imp 2284 89
all 2285
imp 2286 89
= 123 8
imp 2288 89
all 2289
imp 2290 89
imp 103 2291
imp 2287 2292
all 2293
spec 120 8 617
spec 2294 491 2295
spec 2283 1 2296
= 8 491
imp 738 116
spec 105 8 617
spec 2299 491 2300
mp 2298 2301 831
mp 2272 2297 2302
= 22 1
imp 2304 89
all 2305
imp 2306 89
= 2264 21
imp 2308 89
all 2309
imp 2310 89
= 2277 358
imp 2312 89
all 2313
imp 2314 89
+ 358 0
= 2316 8
imp 2317 89
all 2318
imp 2319 89
imp 2320 2281
imp 2315 2321
+ 590 0
= 2323 20
imp 2324 89
all 2325
imp 2326 89
= 2323 8
imp 2328 89
all 2329
imp 2330 89
imp 103 2331
imp 2327 2332
all 2333
spec 120 491 617
spec 2334 11 2335
spec 2322 1 2336
= 28 20
imp 2338 89
all 2339
imp 2340 89
= 108 107
imp 2342 89
all 2343
imp 2344 89
= 2277 130
imp 2346 89
all 2347
imp 2348 89
imp 97 2349
imp 2345 2350
= 123 122
imp 2352 89
all 2353
imp 2354 89
= 129 220
imp 2356 89
all 2357
imp 2358 89
imp 103 2359
imp 2355 2360
all 2361
= 219 107
imp 2363 89
all 2364
imp 2365 89
= 337 130
imp 2367 89
all 2368
imp 2369 89
imp 103 2370
imp 2366 2371
all 2372
all 2373
spec 139 8 617
spec 2374 8 2375
spec 2362 1 2376
spec 2351 0 2377
spec 92 8 617
mp 2341 2378 2379
mp 97 2380 640
mp 2311 2337 2381
= 21 0
imp 2383 2320
spec 105 11 617
spec 2384 1 2385
mp 477 2386 617
mp 2307 2382 2387
mp 2268 2303 2388
mp 2255 2263 2389
spec 97 8 617
mp 2252 2390 2391
mp 478 617 2392
all 485
imp 2394 89
spec 200 0 617
spec 199 1 2396
+ 750 0
= 2398 1
imp 2399 89
all 2400
imp 2401 89
= 11 750
imp 2403 89
all 2404
imp 2405 89
+ 1 20
= 28 2407
imp 2408 89
all 2409
imp 2410 89
+ 2407 0
= 2412 8
imp 2413 89
all 2414
imp 2415 89
imp 2416 103
imp 2411 2417
spec 120 0 617
spec 119 5 2419
spec 2418 1 2420
= 0 5
spec 105 0 617
spec 104 5 2423
= 0 750
refl 5
law 2426
subst 2425 5 0 740 2427
mp 2422 2424 2428
mp 2406 2421 2429
= 2398 21
imp 2431 89
all 2432
imp 2433 89
= 2412 358
imp 2435 89
all 2436
imp 2437 89
imp 2320 2416
imp 2438 2439
+ 780 0
= 2441 20
imp 2442 89
all 2443
imp 2444 89
= 2441 8
imp 2446 89
all 2447
imp 2448 89
imp 103 2449
imp 2445 2450
all 2451
spec 120 5 617
spec 2452 11 2453
spec 2440 1 2454
= 5 107
imp 2456 89
all 2457
imp 2458 89
= 2412 130
imp 2460 89
all 2461
imp 2462 89
imp 103 2463
imp 2459 2464
= 5 122
imp 2466 89
all 2467
imp 2468 89
= 2412 220
imp 2470 89
all 2471
imp 2472 89
imp 103 2473
imp 2469 2474
all 2475
all 2465
all 2477
spec 139 1 617
spec 2478 8 2479
spec 2476 0 2480
spec 2465 0 2481
mp 2252 2482 2391
spec 92 0 617
mp 92 2483 2484
mp 2434 2455 2485
mp 2307 2486 2387
mp 2402 2430 2487
mp 2395 2397 2488
mp 97 2489 640
mp 177 2393 2490
intro 2491
intro 2492
gen 2493
gen 2494
mp 483 2248 2495
intro 2496
* 230 450
* 230 457
+ 2499 464
= 2498 2500
= 450 458
+ 460 2499
+ 464 2499
= 2503 2504
* 230 8
+ 2506 0
+ 1856 359
+ 2508 0
= 2507 2509
= 2506 2508
imp 2510 2511
* 230 20
+ 2513 0
= 2514 11
= 2513 8
imp 2515 2516
all 2517
spec 43 460 617
spec 2518 464 2519
spec 2512 2499 2520
* 230 549
+ 2506 2522
= 2523 0
* 230 458
* 230 758
= 2526 0
* 230 541
= 2528 0
+ 2522 2508
= 2530 0
* 107 215
+ 452 446
+ 452 2533
+ 452 2534
+ 452 2535
+ 452 2536
+ 452 2537
+ 340 2538
+ 993 2539
+ 993 2540
+ 341 2541
+ 2532 2542
+ 2532 2543
+ 418 2544
+ 418 2545
+ 418 2546
+ 418 2547
+ 418 2548
+ 418 2549
+ 231 2550
+ 232 2551
+ 422 2552
+ 422 2553
+ 237 2554
+ 2508 2522
= 0 2556
= 2556 0
+ 340 2534
+ 341 2559
+ 418 2560
+ 418 2561
+ 231 2562
+ 232 2563
+ 422 2564
+ 422 2565
+ 237 2566
+ 452 452
+ 452 2568
+ 452 2569
+ 993 2570
+ 993 2571
+ 2532 2572
+ 2532 2573
+ 418 2574
+ 418 2575
+ 418 2576
+ 418 2577
+ 2567 2578
+ 543 536
+ 543 2580
+ 446 2581
+ 340 2582
+ 349 2583
+ 349 2584
+ 341 2585
+ 231 2586
+ 242 2587
+ 242 2588
+ 232 2589
* 215 271
+ 543 543
+ 543 2592
+ 543 2593
+ 2591 2594
+ 2591 2595
+ 993 2596
+ 993 2597
+ 349 2598
+ 349 2599
+ 349 2600
+ 349 2601
+ 2590 2602
= 2603 0
+ 2566 2578
+ 237 2605
+ 2589 2602
+ 232 2607
+ 232 0
= 2608 2609
= 2607 0
+ 2565 2578
+ 422 2612
+ 2588 2602
+ 242 2614
+ 242 0
= 2615 2616
= 2614 0
+ 2564 2578
+ 422 2619
+ 2587 2602
+ 242 2621
= 2622 2616
= 2621 0
+ 2563 2578
+ 232 2625
+ 2586 2602
+ 231 2627
+ 231 0
= 2628 2629
= 2627 0
+ 2562 2578
+ 231 2632
+ 2585 2602
+ 341 2634
+ 341 0
= 2635 2636
= 2634 0
+ 2561 2578
+ 418 2639
+ 2584 2602
+ 349 2641
+ 349 0
= 2642 2643
= 2641 0
+ 2560 2578
+ 418 2646
+ 2583 2602
+ 349 2648
= 2649 2643
= 2648 0
+ 2532 2541
+ 2532 2652
+ 418 2653
+ 418 2654
+ 418 2655
+ 418 2656
+ 341 2657
+ 543 2581
+ 543 2659
+ 543 2660
+ 543 2661
+ 446 2662
+ 2591 2663
+ 2591 2664
+ 993 2665
+ 993 2666
+ 349 2667
+ 349 2668
+ 349 2669
+ 349 2670
+ 340 2671
= 2672 0
+ 341 2656
+ 418 2674
+ 340 2670
+ 349 2676
= 2677 2643
= 2676 0
+ 341 2655
+ 418 2680
+ 340 2669
+ 349 2682
= 2683 2643
= 2682 0
+ 341 2654
+ 418 2686
+ 340 2668
+ 349 2688
= 2689 2643
= 2688 0
+ 341 2653
+ 418 2692
+ 340 2667
+ 349 2694
= 2695 2643
= 2694 0
+ 341 2652
+ 2532 2698
+ 340 2666
+ 993 2700
+ 993 0
= 2701 2702
+ 340 2702
+ 340 0
+ 993 2705
= 2704 2706
+ 446 11
+ 446 0
+ 8 2709
= 2708 2710
all 2711
spec 37 341 617
spec 2712 2532 2713
spec 2707 2541 2714
refl 2699
law 2716
subst 2703 2698 2543 2715 2717
spec 2707 2652 2714
subst 2697 2699 2544 2718 2719
refl 2693
law 2721
subst 2696 2692 2544 2720 2722
+ 340 2643
+ 349 2705
= 2724 2725
spec 2712 418 2713
spec 2726 2653 2727
subst 2691 2693 2545 2723 2728
refl 2687
law 2730
subst 2690 2686 2545 2729 2731
spec 2726 2654 2727
subst 2685 2687 2546 2732 2733
refl 2681
law 2735
subst 2684 2680 2546 2734 2736
spec 2726 2655 2727
subst 2679 2681 2547 2737 2738
refl 2675
law 2740
subst 2678 2674 2547 2739 2741
spec 2726 2656 2727
subst 2673 2675 2548 2742 2743
+ 2559 2578
+ 341 2745
+ 2582 2602
+ 340 2747
= 2748 2705
= 2747 0
+ 993 2538
+ 993 2751
+ 2532 2752
+ 2532 2753
+ 418 2754
+ 418 2755
+ 418 2756
+ 418 2757
+ 340 2758
+ 2591 2662
+ 2591 2760
+ 993 2761
+ 993 2762
+ 349 2763
+ 349 2764
+ 349 2765
+ 349 2766
+ 446 2767
= 2768 0
+ 340 2757
+ 418 2770
+ 446 2766
+ 349 2772
= 2773 2643
= 2772 0
+ 340 2756
+ 418 2776
+ 446 2765
+ 349 2778
= 2779 2643
= 2778 0
+ 340 2755
+ 418 2782
+ 446 2764
+ 349 2784
= 2785 2643
= 2784 0
+ 340 2754
+ 418 2788
+ 446 2763
+ 349 2790
= 2791 2643
= 2790 0
+ 340 2753
+ 2532 2794
+ 446 2762
+ 993 2796
= 2797 2702
= 2796 0
+ 340 2752
+ 2532 2800
+ 446 2761
+ 993 2802
= 2803 2702
= 2802 0
+ 340 2751
+ 993 2806
+ 446 2760
+ 2591 2808
+ 2591 0
= 2809 2810
+ 446 2810
+ 2591 2709
= 2812 2813
+ 536 11
+ 536 0
+ 8 2816
= 2815 2817
all 2818
spec 37 340 617
spec 2819 993 2820
spec 2814 2538 2821
refl 2807
law 2823
subst 2811 2806 2540 2822 2824
spec 2814 2751 2821
subst 2805 2807 2541 2825 2826
refl 2801
law 2828
subst 2804 2800 2541 2827 2829
+ 446 2702
+ 993 2709
= 2831 2832
spec 2819 2532 2820
spec 2833 2752 2834
subst 2799 2801 2652 2830 2835
refl 2795
law 2837
subst 2798 2794 2652 2836 2838
spec 2833 2753 2834
subst 2793 2795 2653 2839 2840
refl 2789
law 2842
subst 2792 2788 2653 2841 2843
+ 446 2643
+ 349 2709
= 2845 2846
spec 2819 418 2820
spec 2847 2754 2848
subst 2787 2789 2654 2844 2849
refl 2783
law 2851
subst 2786 2782 2654 2850 2852
spec 2847 2755 2848
subst 2781 2783 2655 2853 2854
refl 2777
law 2856
subst 2780 2776 2655 2855 2857
spec 2847 2756 2848
subst 2775 2777 2656 2858 2859
refl 2771
law 2861
subst 2774 2770 2656 2860 2862
spec 2847 2757 2848
subst 2769 2771 2657 2863 2864
+ 2534 2578
+ 340 2866
+ 2581 2602
+ 446 2868
= 2869 2709
= 2868 0
+ 993 2537
+ 993 2872
+ 2532 2873
+ 2532 2874
+ 418 2875
+ 418 2876
+ 418 2877
+ 418 2878
+ 452 2879
+ 2591 2661
+ 2591 2881
+ 993 2882
+ 993 2883
+ 349 2884
+ 349 2885
+ 349 2886
+ 349 2887
+ 543 2888
= 2889 0
+ 452 2878
+ 418 2891
+ 543 2887
+ 349 2893
= 2894 2643
= 2893 0
+ 452 2877
+ 418 2897
+ 543 2886
+ 349 2899
= 2900 2643
= 2899 0
+ 452 2876
+ 418 2903
+ 543 2885
+ 349 2905
= 2906 2643
= 2905 0
+ 452 2875
+ 418 2909
+ 543 2884
+ 349 2911
= 2912 2643
= 2911 0
+ 452 2874
+ 2532 2915
+ 543 2883
+ 993 2917
= 2918 2702
= 2917 0
+ 452 2873
+ 2532 2921
+ 543 2882
+ 993 2923
= 2924 2702
= 2923 0
+ 452 2872
+ 993 2927
+ 543 2881
+ 2591 2929
= 2930 2810
+ 543 2810
+ 543 0
+ 2591 2933
= 2932 2934
+ 987 11
+ 987 0
+ 8 2937
= 2936 2938
all 2939
spec 37 452 617
spec 2940 993 2941
spec 2935 2537 2942
refl 2928
law 2944
subst 2931 2927 2751 2943 2945
spec 2935 2872 2942
subst 2926 2928 2752 2946 2947
refl 2922
law 2949
subst 2925 2921 2752 2948 2950
+ 543 2702
+ 993 2933
= 2952 2953
spec 2940 2532 2941
spec 2954 2873 2955
subst 2920 2922 2753 2951 2956
refl 2916
law 2958
subst 2919 2915 2753 2957 2959
spec 2954 2874 2955
subst 2914 2916 2754 2960 2961
refl 2910
law 2963
subst 2913 2909 2754 2962 2964
+ 543 2643
+ 349 2933
= 2966 2967
spec 2940 418 2941
spec 2968 2875 2969
subst 2908 2910 2755 2965 2970
refl 2904
law 2972
subst 2907 2903 2755 2971 2973
spec 2968 2876 2969
subst 2902 2904 2756 2974 2975
refl 2898
law 2977
subst 2901 2897 2756 2976 2978
spec 2968 2877 2969
subst 2896 2898 2757 2979 2980
refl 2892
law 2982
subst 2895 2891 2757 2981 2983
spec 2968 2878 2969
subst 2890 2892 2758 2984 2985
+ 2533 2578
+ 452 2987
+ 2580 2602
+ 543 2989
= 2990 2933
= 2989 0
+ 993 2536
+ 993 2993
+ 2532 2994
+ 2532 2995
+ 418 2996
+ 418 2997
+ 418 2998
+ 418 2999
+ 452 3000
+ 2591 2660
+ 2591 3002
+ 993 3003
+ 993 3004
+ 349 3005
+ 349 3006
+ 349 3007
+ 349 3008
+ 543 3009
= 3010 0
+ 452 2999
+ 418 3012
+ 543 3008
+ 349 3014
= 3015 2643
= 3014 0
+ 452 2998
+ 418 3018
+ 543 3007
+ 349 3020
= 3021 2643
= 3020 0
+ 452 2997
+ 418 3024
+ 543 3006
+ 349 3026
= 3027 2643
= 3026 0
+ 452 2996
+ 418 3030
+ 543 3005
+ 349 3032
= 3033 2643
= 3032 0
+ 452 2995
+ 2532 3036
+ 543 3004
+ 993 3038
= 3039 2702
= 3038 0
+ 452 2994
+ 2532 3042
+ 543 3003
+ 993 3044
= 3045 2702
= 3044 0
+ 452 2993
+ 993 3048
+ 543 3002
+ 2591 3050
= 3051 2810
spec 2935 2536 2942
refl 3049
law 3054
subst 3052 3048 2872 3053 3055
spec 2935 2993 2942
subst 3047 3049 2873 3056 3057
refl 3043
law 3059
subst 3046 3042 2873 3058 3060
spec 2954 2994 2955
subst 3041 3043 2874 3061 3062
refl 3037
law 3064
subst 3040 3036 2874 3063 3065
spec 2954 2995 2955
subst 3035 3037 2875 3066 3067
refl 3031
law 3069
subst 3034 3030 2875 3068 3070
spec 2968 2996 2969
subst 3029 3031 2876 3071 3072
refl 3025
law 3074
subst 3028 3024 2876 3073 3075
spec 2968 2997 2969
subst 3023 3025 2877 3076 3077
refl 3019
law 3079
subst 3022 3018 2877 3078 3080
spec 2968 2998 2969
subst 3017 3019 2878 3081 3082
refl 3013
law 3084
subst 3016 3012 2878 3083 3085
spec 2968 2999 2969
subst 3011 3013 2879 3086 3087
+ 446 2578
+ 452 3089
+ 536 2602
+ 543 3091
= 3092 2933
= 3091 0
+ 446 2577
+ 418 3095
+ 536 2601
+ 349 3097
= 3098 2643
= 3097 0
+ 446 2576
+ 418 3101
+ 536 2600
+ 349 3103
= 3104 2643
= 3103 0
+ 446 2575
+ 418 3107
+ 536 2599
+ 349 3109
= 3110 2643
= 3109 0
+ 446 2574
+ 418 3113
+ 536 2598
+ 349 3115
= 3116 2643
= 3115 0
+ 446 2573
+ 2532 3119
+ 536 2597
+ 993 3121
= 3122 2702
= 3121 0
+ 446 2572
+ 2532 3125
+ 536 2596
+ 993 3127
= 3128 2702
= 3127 0
+ 446 2571
+ 993 3131
+ 536 2595
+ 2591 3133
= 3134 2810
= 3133 0
+ 446 2570
+ 993 3137
+ 536 2594
+ 2591 3139
= 3140 2810
= 3139 0
+ 446 2569
+ 452 3143
+ 536 2593
+ 543 3145
= 3146 2933
= 3145 0
+ 446 2568
+ 452 3149
+ 536 2592
+ 543 3151
= 3152 2933
= 3151 0
+ 446 452
+ 452 3155
+ 536 543
+ 543 3157
= 3158 2933
+ 0 536
= 2816 3160
spec 18 446 617
spec 3161 452 3162
refl 3156
law 3164
subst 3159 3155 2533 3163 3165
+ 536 2933
+ 543 2816
= 3167 3168
+ 765 11
+ 765 0
+ 8 3171
= 3170 3172
all 3173
spec 37 446 617
spec 3174 452 3175
spec 3169 452 3176
subst 3154 3156 2534 3166 3177
refl 3150
law 3179
subst 3153 3149 2534 3178 3180
spec 3169 2568 3176
subst 3148 3150 2535 3181 3182
refl 3144
law 3184
subst 3147 3143 2535 3183 3185
spec 3169 2569 3176
subst 3142 3144 2536 3186 3187
refl 3138
law 3189
subst 3141 3137 2536 3188 3190
+ 536 2810
+ 2591 2816
= 3192 3193
spec 3174 993 3175
spec 3194 2570 3195
subst 3136 3138 2993 3191 3196
refl 3132
law 3198
subst 3135 3131 2993 3197 3199
spec 3194 2571 3195
subst 3130 3132 2994 3200 3201
refl 3126
law 3203
subst 3129 3125 2994 3202 3204
+ 536 2702
+ 993 2816
= 3206 3207
spec 3174 2532 3175
spec 3208 2572 3209
subst 3124 3126 2995 3205 3210
refl 3120
law 3212
subst 3123 3119 2995 3211 3213
spec 3208 2573 3209
subst 3118 3120 2996 3214 3215
refl 3114
law 3217
subst 3117 3113 2996 3216 3218
+ 536 2643
+ 349 2816
= 3220 3221
spec 3174 418 3175
spec 3222 2574 3223
subst 3112 3114 2997 3219 3224
refl 3108
law 3226
subst 3111 3107 2997 3225 3227
spec 3222 2575 3223
subst 3106 3108 2998 3228 3229
refl 3102
law 3231
subst 3105 3101 2998 3230 3232
spec 3222 2576 3223
subst 3100 3102 2999 3233 3234
refl 3096
law 3236
subst 3099 3095 2999 3235 3237
spec 3222 2577 3223
subst 3094 3096 3000 3238 3239
refl 3090
law 3241
subst 3093 3089 3000 3240 3242
+ 2580 0
= 3244 3168
+ 987 8
+ 3246 0
= 3247 2936
all 3248
spec 26 452 617
spec 3249 446 3250
spec 3245 2578 3251
subst 2992 3090 3001 3243 3252
subst 2992 3001 2879 3088 3253
refl 2988
law 3255
subst 2991 2987 2879 3254 3256
+ 2581 0
+ 543 3244
= 3258 3259
spec 3249 2533 3250
spec 3260 2578 3261
subst 2871 2988 2880 3257 3262
subst 2871 2880 2758 2986 3263
refl 2867
law 3265
subst 2870 2866 2758 3264 3266
+ 2582 0
+ 446 3258
= 3268 3269
+ 536 8
+ 3271 0
= 3272 2815
all 3273
spec 26 340 617
spec 3274 2534 3275
spec 3270 2578 3276
subst 2750 2867 2759 3267 3277
subst 2750 2759 2657 2865 3278
refl 2746
law 3280
subst 2749 2745 2657 3279 3281
+ 2583 0
+ 340 3268
= 3283 3284
+ 446 8
+ 3286 0
= 3287 2708
all 3288
spec 26 341 617
spec 3289 2559 3290
spec 3285 2578 3291
subst 2651 2746 2658 3282 3292
subst 2651 2658 2548 2744 3293
refl 2647
law 3295
subst 2650 2646 2548 3294 3296
+ 2584 0
+ 349 3283
= 3298 3299
+ 452 8
+ 3301 0
+ 452 11
= 3302 3303
all 3304
spec 26 418 617
spec 3305 2560 3306
spec 3300 2578 3307
subst 2645 2647 2549 3297 3308
refl 2640
law 3310
subst 2644 2639 2549 3309 3311
+ 2585 0
+ 349 3298
= 3313 3314
spec 3305 2561 3306
spec 3315 2578 3316
subst 2638 2640 2550 3312 3317
refl 2633
law 3319
subst 2637 2632 2550 3318 3320
+ 2586 0
+ 341 3313
= 3322 3323
+ 340 8
+ 3325 0
+ 340 11
= 3326 3327
all 3328
spec 26 231 617
spec 3329 2562 3330
spec 3324 2578 3331
subst 2631 2633 2551 3321 3332
refl 2626
law 3334
subst 2630 2625 2551 3333 3335
+ 2587 0
+ 231 3322
= 3337 3338
+ 341 8
+ 3340 0
+ 341 11
= 3341 3342
all 3343
spec 26 232 617
spec 3344 2563 3345
spec 3339 2578 3346
subst 2624 2626 2552 3336 3347
refl 2620
law 3349
subst 2623 2619 2552 3348 3350
+ 2588 0
+ 242 3337
= 3352 3353
+ 418 8
+ 3355 0
+ 418 11
= 3356 3357
all 3358
spec 26 422 617
spec 3359 2564 3360
spec 3354 2578 3361
subst 2618 2620 2553 3351 3362
refl 2613
law 3364
subst 2617 2612 2553 3363 3365
+ 2589 0
+ 242 3352
= 3367 3368
spec 3359 2565 3360
spec 3369 2578 3370
subst 2611 2613 2554 3366 3371
refl 2606
law 3373
subst 2610 2605 2554 3372 3374
+ 2590 0
+ 232 3367
= 3376 3377
+ 231 8
+ 3379 0
+ 231 11
= 3380 3381
all 3382
spec 26 237 617
spec 3383 2566 3384
spec 3378 2578 3385
subst 2604 2606 2555 3375 3386
+ 2567 2499
+ 2590 2522
= 3389 3376
= 2522 0
+ 993 2568
+ 2532 3392
+ 418 3393
+ 418 3394
* 1813 3395
+ 2591 2592
+ 993 3397
+ 349 3398
+ 349 3399
* 1813 3400
= 3401 0
+ 3395 3395
+ 3400 3400
= 3404 0
+ 3394 3395
+ 418 3406
+ 3399 3400
+ 349 3408
= 3409 2643
= 3408 0
+ 3393 3395
+ 418 3412
+ 3398 3400
+ 349 3414
= 3415 2643
= 3414 0
+ 418 2573
+ 418 3418
+ 2532 3419
+ 349 2597
+ 349 3421
+ 993 3422
= 3423 0
+ 2532 3418
+ 418 3425
+ 993 3421
+ 349 3427
= 3428 2643
+ 993 2643
+ 349 2702
= 3430 3431
+ 2591 11
+ 8 2810
= 3433 3434
all 3435
spec 37 2532 617
spec 3436 418 3437
spec 3432 2573 3438
refl 3426
law 3440
subst 3429 3425 2575 3439 3441
spec 3432 3418 3438
subst 3424 3426 2576 3442 3443
+ 3392 3395
+ 2532 3445
+ 3397 3400
+ 993 3447
= 3448 2702
= 3447 0
+ 2532 2571
+ 418 3451
+ 418 3452
+ 993 3453
+ 993 2595
+ 349 3455
+ 349 3456
+ 2591 3457
= 3458 0
+ 993 3452
+ 418 3460
+ 2591 3456
+ 349 3462
= 3463 2643
= 3462 0
+ 993 3451
+ 418 3466
+ 2591 3455
+ 349 3468
= 3469 2643
+ 2591 2702
+ 993 2810
= 3471 3472
* 273 764
+ 3474 11
+ 3474 0
+ 8 3476
= 3475 3477
all 3478
spec 37 993 617
spec 3479 2532 3480
spec 3473 2571 3481
refl 3467
law 3483
subst 3470 3466 2573 3482 3484
+ 2591 2643
+ 349 2810
= 3486 3487
spec 3479 418 3480
spec 3488 3451 3489
subst 3465 3467 3418 3485 3490
refl 3461
law 3492
subst 3464 3460 3418 3491 3493
spec 3488 3452 3489
subst 3459 3461 3419 3494 3495
+ 2568 3395
+ 993 3497
+ 2592 3400
+ 2591 3499
= 3500 2810
= 3499 0
+ 993 2569
+ 2532 3503
+ 418 3504
+ 418 3505
+ 452 3506
+ 2591 2593
+ 993 3508
+ 349 3509
+ 349 3510
+ 543 3511
= 3512 0
+ 452 3505
+ 418 3514
+ 543 3510
+ 349 3516
= 3517 2643
= 3516 0
+ 452 3504
+ 418 3520
+ 543 3509
+ 349 3522
= 3523 2643
= 3522 0
+ 452 3503
+ 2532 3526
+ 543 3508
+ 993 3528
= 3529 2702
spec 2935 2569 2942
refl 3527
law 3532
subst 3530 3526 2571 3531 3533
spec 2954 3503 2955
subst 3525 3527 3451 3534 3535
refl 3521
law 3537
subst 3524 3520 3451 3536 3538
spec 2968 3504 2969
subst 3519 3521 3452 3539 3540
refl 3515
law 3542
subst 3518 3514 3452 3541 3543
spec 2968 3505 2969
subst 3513 3515 3453 3544 3545
+ 452 3395
+ 452 3547
+ 543 3400
+ 543 3549
= 3550 2933
= 3549 0
+ 452 3394
+ 418 3553
+ 543 3399
+ 349 3555
= 3556 2643
= 3555 0
+ 452 3393
+ 418 3559
+ 543 3398
+ 349 3561
= 3562 2643
= 3561 0
+ 452 3392
+ 2532 3565
+ 543 3397
+ 993 3567
= 3568 2702
spec 2935 2568 2942
refl 3566
law 3571
subst 3569 3565 3503 3570 3572
spec 2954 3392 2955
subst 3564 3566 3504 3573 3574
refl 3560
law 3576
subst 3563 3559 3504 3575 3577
spec 2968 3393 2969
subst 3558 3560 3505 3578 3579
refl 3554
law 3581
subst 3557 3553 3505 3580 3582
spec 2968 3394 2969
subst 3552 3554 3506 3583 3584
refl 3548
law 3586
subst 3551 3547 3506 3585 3587
+ 2592 0
+ 543 2933
= 3589 3590
spec 3249 452 3250
spec 3591 3395 3592
subst 3502 3548 3507 3588 3593
subst 3502 3507 3453 3546 3594
refl 3498
law 3596
subst 3501 3497 3453 3595 3597
+ 3397 0
+ 2591 3589
= 3599 3600
+ 3474 8
+ 3602 0
= 3603 3475
all 3604
spec 26 993 617
spec 3605 2568 3606
spec 3601 3395 3607
subst 3450 3498 3454 3598 3608
subst 3450 3454 3419 3496 3609
refl 3446
law 3611
subst 3449 3445 3419 3610 3612
+ 3398 0
+ 993 3599
= 3614 3615
+ 2591 8
+ 3617 0
= 3618 3433
all 3619
spec 26 2532 617
spec 3620 3392 3621
spec 3616 3395 3622
subst 3417 3446 3420 3613 3623
subst 3417 3420 2576 3444 3624
refl 3413
law 3626
subst 3416 3412 2576 3625 3627
+ 3399 0
+ 349 3614
= 3629 3630
spec 3305 3393 3306
spec 3631 3395 3632
subst 3411 3413 2577 3628 3633
refl 3407
law 3635
subst 3410 3406 2577 3634 3636
+ 3400 0
+ 349 3629
= 3638 3639
spec 3305 3394 3306
spec 3640 3395 3641
subst 3405 3407 2578 3637 3642
* 57 3395
+ 3644 3644
* 57 3400
+ 3646 3646
= 3647 0
+ 3395 3644
+ 3400 3646
= 3650 3638
= 3646 0
* 57 418
* 57 3394
+ 3653 3654
* 57 349
* 57 3399
+ 3656 3657
= 3658 0
+ 418 3654
+ 349 3657
= 3661 2643
= 3657 0
* 57 3393
+ 3653 3664
* 57 3398
+ 3656 3666
= 3667 0
+ 418 3664
+ 349 3666
= 3670 2643
= 3666 0
* 57 2532
* 57 3392
+ 3673 3674
* 57 993
* 57 3397
+ 3676 3677
= 3678 0
+ 2532 3674
+ 993 3677
= 3681 2702
= 3677 0
* 57 2568
+ 3676 3684
* 57 2591
* 57 2592
+ 3686 3687
= 3688 0
+ 993 3684
+ 2591 3687
= 3691 2810
= 3687 0
* 57 452
+ 3694 3694
* 57 543
+ 3696 3696
= 3697 0
+ 452 3694
+ 543 3696
= 3700 2933
spec 62 452 617
refl 3699
law 3703
subst 3701 3694 452 3702 3704
+ 0 3696
= 3697 3706
refl 3695
law 3708
subst 3707 3694 452 3702 3709
subst 3698 3699 2568 3705 3710
* 57 2933
+ 3696 61
= 3712 3713
* 57 11
* 57 8
+ 3716 61
= 3715 3717
all 3718
spec 80 57 617
spec 3719 452 3720
spec 3714 452 3721
subst 3693 3695 2568 3711 3722
refl 3690
law 3724
subst 3692 3684 2568 3723 3725
+ 0 3687
= 3688 3727
spec 62 993 617
refl 3685
law 3730
subst 3728 3676 993 3729 3731
subst 3689 3690 3392 3726 3732
* 57 2810
+ 3686 61
= 3734 3735
spec 3719 993 3720
spec 3736 2568 3737
subst 3683 3685 3392 3733 3738
refl 3680
law 3740
subst 3682 3674 3392 3739 3741
+ 0 3677
= 3678 3743
spec 62 2532 617
refl 3675
law 3746
subst 3744 3673 2532 3745 3747
subst 3679 3680 3393 3742 3748
* 57 2702
+ 3676 61
= 3750 3751
spec 3719 2532 3720
spec 3752 3392 3753
subst 3672 3675 3393 3749 3754
refl 3669
law 3756
subst 3671 3664 3393 3755 3757
+ 0 3666
= 3667 3759
spec 62 418 617
refl 3665
law 3762
subst 3760 3653 418 3761 3763
subst 3668 3669 3394 3758 3764
* 57 2643
+ 3656 61
= 3766 3767
spec 3719 418 3720
spec 3768 3393 3769
subst 3663 3665 3394 3765 3770
refl 3660
law 3772
subst 3662 3654 3394 3771 3773
+ 0 3657
= 3658 3775
refl 3655
law 3777
subst 3776 3653 418 3761 3778
subst 3659 3660 3395 3774 3779
spec 3768 3394 3769
subst 3652 3655 3395 3780 3781
refl 3649
law 3783
subst 3651 3644 3395 3782 3784
+ 0 3646
= 3647 3786
refl 3645
law 3788
subst 3787 3644 3395 3782 3789
subst 3648 3649 3403 3785 3790
* 1813 0
+ 61 61
= 3792 3793
+ 57 8
* 3795 0
+ 61 65
= 3796 3797
all 3798
spec 86 57 617
spec 3799 57 3800
spec 3794 3395 3801
subst 3402 3645 3403 3791 3802
subst 3402 3403 2578 3643 3803
* 1813 457
* 1813 549
= 3806 3792
= 549 0
+ 418 418
+ 3393 3809
+ 349 349
+ 3398 3811
= 3812 0
+ 418 3392
+ 418 3814
+ 2532 3815
+ 349 3397
+ 349 3817
+ 993 3818
= 3819 0
+ 2532 3814
+ 418 3821
+ 993 3817
+ 349 3823
= 3824 2643
spec 3432 3392 3438
refl 3822
law 3827
subst 3825 3821 3394 3826 3828
spec 3432 3814 3438
subst 3820 3822 3395 3829 3830
+ 3392 3809
+ 2532 3832
+ 3397 3811
+ 993 3834
= 3835 2702
= 3834 0
+ 418 2568
+ 418 3838
+ 993 3839
+ 349 2592
+ 349 3841
+ 2591 3842
= 3843 0
+ 993 3838
+ 418 3845
+ 2591 3841
+ 349 3847
= 3848 2643
spec 3488 2568 3489
refl 3846
law 3851
subst 3849 3845 3814 3850 3852
spec 3488 3838 3489
subst 3844 3846 3815 3853 3854
+ 2568 3809
+ 993 3856
+ 2592 3811
+ 2591 3858
= 3859 2810
= 3858 0
+ 418 452
+ 418 3862
+ 452 3863
+ 349 543
+ 349 3865
+ 543 3866
= 3867 0
+ 452 3862
+ 418 3869
+ 543 3865
+ 349 3871
= 3872 2643
spec 2968 452 2969
refl 3870
law 3875
subst 3873 3869 3838 3874 3876
spec 2968 3862 2969
subst 3868 3870 3839 3877 3878
+ 452 3809
+ 452 3880
+ 543 3811
+ 543 3882
= 3883 2933
= 3882 0
+ 452 418
+ 418 3886
+ 543 349
+ 349 3888
= 3889 2643
+ 0 543
= 2933 3891
spec 18 452 617
spec 3892 418 3893
refl 3887
law 3895
subst 3890 3886 3862 3894 3896
spec 2968 418 2969
subst 3885 3887 3863 3897 3898
refl 3881
law 3900
subst 3884 3880 3863 3899 3901
spec 3591 3809 3592
subst 3861 3881 3864 3902 3903
subst 3861 3864 3839 3879 3904
refl 3857
law 3906
subst 3860 3856 3839 3905 3907
spec 3601 3809 3607
subst 3837 3857 3840 3908 3909
subst 3837 3840 3815 3855 3910
refl 3833
law 3912
subst 3836 3832 3815 3911 3913
spec 3616 3809 3622
subst 3813 3833 3816 3914 3915
subst 3813 3816 3395 3831 3916
+ 3393 419
+ 3398 350
= 3919 3614
= 350 2643
* 0 215
= 304 3922
spec 72 122 617
spec 3923 107 3924
refl 419
law 3926
subst 3921 343 418 3925 3927
refl 3918
law 3929
subst 3920 419 3809 3928 3930
+ 0 350
= 549 3932
= 548 0
+ 2532 993
+ 2568 3935
+ 993 2591
+ 2592 3937
= 3938 0
+ 993 452
+ 2532 3940
+ 452 3941
+ 2591 543
+ 993 3943
+ 543 3944
= 3945 0
+ 452 3940
+ 2532 3947
+ 543 3943
+ 993 3949
= 3950 2702
spec 2935 452 2942
refl 3948
law 3953
subst 3951 3947 3392 3952 3954
spec 2954 3940 2955
subst 3946 3948 3393 3955 3956
+ 452 3935
+ 452 3958
+ 543 3937
+ 543 3960
= 3961 2933
= 3960 0
+ 452 993
+ 2532 3964
+ 543 2591
+ 993 3966
= 3967 2702
spec 3892 993 3893
refl 3965
law 3970
subst 3968 3964 3940 3969 3971
spec 2954 993 2955
subst 3963 3965 3941 3972 3973
refl 3959
law 3975
subst 3962 3958 3941 3974 3976
spec 3591 3935 3592
subst 3939 3959 3942 3977 3978
subst 3939 3942 3393 3957 3979
+ 2568 455
+ 2592 547
= 3982 3589
= 547 0
+ 993 2532
+ 0 2591
= 2810 3986
spec 18 993 617
spec 3987 2532 3988
+ 993 351
+ 2591 454
= 3991 2810
* 0 273
= 670 3993
spec 72 215 617
spec 3994 107 3995
refl 3990
law 3997
subst 3992 351 2532 3996 3998
+ 0 454
= 547 4000
* 0 271
= 692 4002
spec 72 273 617
spec 4003 122 4004
refl 455
law 4006
subst 4001 454 993 4005 4007
subst 3984 3990 3985 3999 4008
subst 3984 3985 3935 3989 4009
refl 3981
law 4011
subst 3983 455 3935 4010 4012
+ 0 547
= 548 4014
= 545 2933
spec 4003 215 4004
refl 453
law 4018
subst 4016 435 452 4017 4019
refl 456
law 4021
subst 4015 453 2568 4020 4022
subst 3934 3981 3936 4013 4023
subst 3934 3936 3393 3980 4024
refl 457
law 4026
subst 3933 456 3393 4025 4027
subst 3808 3918 3810 3931 4028
subst 3808 3810 3395 3917 4029
refl 3805
law 4031
subst 3807 457 3395 4030 4032
* 0 549
= 2522 4034
refl 2499
law 4036
subst 4035 230 1813 1833 4037
subst 3391 3805 3396 4033 4038
subst 3391 3396 2578 3804 4039
refl 3388
law 4041
subst 3390 2499 2578 4040 4042
+ 0 2522
= 2556 4044
= 2508 0
+ 422 232
+ 422 4047
+ 237 4048
+ 2563 4049
+ 242 231
+ 242 4051
+ 232 4052
+ 2586 4053
= 4054 0
+ 232 2562
+ 422 4056
+ 422 4057
+ 237 4058
+ 231 4059
+ 231 2585
+ 242 4061
+ 242 4062
+ 232 4063
+ 341 4064
= 4065 0
+ 231 4058
+ 237 4067
+ 341 4063
+ 232 4069
= 4070 2609
= 4069 0
+ 231 4057
+ 422 4073
+ 341 4062
+ 242 4075
= 4076 2616
= 4075 0
+ 231 4056
+ 422 4079
+ 341 4061
+ 242 4081
= 4082 2616
+ 341 2629
+ 231 2636
= 4084 4085
+ 8 2705
= 3327 4087
all 4088
spec 37 231 617
spec 4089 232 4090
spec 4086 2562 4091
refl 4080
law 4093
subst 4083 4079 2564 4092 4094
+ 341 2616
+ 242 2636
= 4096 4097
spec 4089 422 4090
spec 4098 4056 4099
subst 4078 4080 2565 4095 4100
refl 4074
law 4102
subst 4077 4073 2565 4101 4103
spec 4098 4057 4099
subst 4072 4074 2566 4104 4105
refl 4068
law 4107
subst 4071 4067 2566 4106 4108
+ 341 2609
+ 232 2636
= 4110 4111
spec 4089 237 4090
spec 4112 4058 4113
subst 4066 4068 2567 4109 4114
+ 2562 4049
+ 231 4116
+ 2585 4053
+ 341 4118
= 4119 2636
= 4118 0
+ 232 2561
+ 422 4122
+ 422 4123
+ 237 4124
+ 418 4125
+ 231 2584
+ 242 4127
+ 242 4128
+ 232 4129
+ 349 4130
= 4131 0
+ 418 4124
+ 237 4133
+ 349 4129
+ 232 4135
= 4136 2609
= 4135 0
+ 418 4123
+ 422 4139
+ 349 4128
+ 242 4141
= 4142 2616
= 4141 0
+ 418 4122
+ 422 4145
+ 349 4127
+ 242 4147
= 4148 2616
+ 349 2629
+ 231 2643
= 4150 4151
+ 452 0
+ 8 4153
= 3303 4154
all 4155
spec 37 418 617
spec 4156 232 4157
spec 4152 2561 4158
refl 4146
law 4160
subst 4149 4145 4056 4159 4161
+ 349 2616
+ 242 2643
= 4163 4164
spec 4156 422 4157
spec 4165 4122 4166
subst 4144 4146 4057 4162 4167
refl 4140
law 4169
subst 4143 4139 4057 4168 4170
spec 4165 4123 4166
subst 4138 4140 4058 4171 4172
refl 4134
law 4174
subst 4137 4133 4058 4173 4175
+ 349 2609
+ 232 2643
= 4177 4178
spec 4156 237 4157
spec 4179 4124 4180
subst 4132 4134 4059 4176 4181
+ 2561 4049
+ 418 4183
+ 2584 4053
+ 349 4185
= 4186 2643
= 4185 0
+ 232 2560
+ 422 4189
+ 422 4190
+ 237 4191
+ 418 4192
+ 231 2583
+ 242 4194
+ 242 4195
+ 232 4196
+ 349 4197
= 4198 0
+ 418 4191
+ 237 4200
+ 349 4196
+ 232 4202
= 4203 2609
= 4202 0
+ 418 4190
+ 422 4206
+ 349 4195
+ 242 4208
= 4209 2616
= 4208 0
+ 418 4189
+ 422 4212
+ 349 4194
+ 242 4214
= 4215 2616
spec 4152 2560 4158
refl 4213
law 4218
subst 4216 4212 4122 4217 4219
spec 4165 4189 4166
subst 4211 4213 4123 4220 4221
refl 4207
law 4223
subst 4210 4206 4123 4222 4224
spec 4165 4190 4166
subst 4205 4207 4124 4225 4226
refl 4201
law 4228
subst 4204 4200 4124 4227 4229
spec 4179 4191 4180
subst 4199 4201 4125 4230 4231
+ 2560 4049
+ 418 4233
+ 2583 4053
+ 349 4235
= 4236 2643
= 4235 0
+ 232 2559
+ 422 4239
+ 422 4240
+ 237 4241
+ 341 4242
+ 231 2582
+ 242 4244
+ 242 4245
+ 232 4246
+ 340 4247
= 4248 0
+ 341 4241
+ 237 4250
+ 340 4246
+ 232 4252
= 4253 2609
= 4252 0
+ 341 4240
+ 422 4256
+ 340 4245
+ 242 4258
= 4259 2616
= 4258 0
+ 341 4239
+ 422 4262
+ 340 4244
+ 242 4264
= 4265 2616
+ 340 2629
+ 231 2705
= 4267 4268
spec 2712 232 2713
spec 4269 2559 4270
refl 4263
law 4272
subst 4266 4262 4189 4271 4273
+ 340 2616
+ 242 2705
= 4275 4276
spec 2712 422 2713
spec 4277 4239 4278
subst 4261 4263 4190 4274 4279
refl 4257
law 4281
subst 4260 4256 4190 4280 4282
spec 4277 4240 4278
subst 4255 4257 4191 4283 4284
refl 4251
law 4286
subst 4254 4250 4191 4285 4287
+ 340 2609
+ 232 2705
= 4289 4290
spec 2712 237 2713
spec 4291 4241 4292
subst 4249 4251 4192 4288 4293
+ 2559 4049
+ 341 4295
+ 2582 4053
+ 340 4297
= 4298 2705
= 4297 0
+ 232 2534
+ 422 4301
+ 422 4302
+ 237 4303
+ 340 4304
+ 231 2581
+ 242 4306
+ 242 4307
+ 232 4308
+ 446 4309
= 4310 0
+ 340 4303
+ 237 4312
+ 446 4308
+ 232 4314
= 4315 2609
= 4314 0
+ 340 4302
+ 422 4318
+ 446 4307
+ 242 4320
= 4321 2616
= 4320 0
+ 340 4301
+ 422 4324
+ 446 4306
+ 242 4326
= 4327 2616
+ 446 2629
+ 231 2709
= 4329 4330
spec 2819 232 2820
spec 4331 2534 4332
refl 4325
law 4334
subst 4328 4324 4239 4333 4335
+ 446 2616
+ 242 2709
= 4337 4338
spec 2819 422 2820
spec 4339 4301 4340
subst 4323 4325 4240 4336 4341
refl 4319
law 4343
subst 4322 4318 4240 4342 4344
spec 4339 4302 4340
subst 4317 4319 4241 4345 4346
refl 4313
law 4348
subst 4316 4312 4241 4347 4349
+ 446 2609
+ 232 2709
= 4351 4352
spec 2819 237 2820
spec 4353 4303 4354
subst 4311 4313 4242 4350 4355
+ 2534 4049
+ 340 4357
+ 2581 4053
+ 446 4359
= 4360 2709
= 4359 0
+ 232 2533
+ 422 4363
+ 422 4364
+ 237 4365
+ 452 4366
+ 231 2580
+ 242 4368
+ 242 4369
+ 232 4370
+ 543 4371
= 4372 0
+ 452 4365
+ 237 4374
+ 543 4370
+ 232 4376
= 4377 2609
= 4376 0
+ 452 4364
+ 422 4380
+ 543 4369
+ 242 4382
= 4383 2616
= 4382 0
+ 452 4363
+ 422 4386
+ 543 4368
+ 242 4388
= 4389 2616
+ 543 2629
+ 231 2933
= 4391 4392
spec 2940 232 2941
spec 4393 2533 4394
refl 4387
law 4396
subst 4390 4386 4301 4395 4397
+ 543 2616
+ 242 2933
= 4399 4400
spec 2940 422 2941
spec 4401 4363 4402
subst 4385 4387 4302 4398 4403
refl 4381
law 4405
subst 4384 4380 4302 4404 4406
spec 4401 4364 4402
subst 4379 4381 4303 4407 4408
refl 4375
law 4410
subst 4378 4374 4303 4409 4411
+ 543 2609
+ 232 2933
= 4413 4414
spec 2940 237 2941
spec 4415 4365 4416
subst 4373 4375 4304 4412 4417
+ 2533 4049
+ 452 4419
+ 2580 4053
+ 543 4421
= 4422 2933
= 4421 0
+ 232 446
+ 422 4425
+ 422 4426
+ 237 4427
+ 452 4428
+ 231 536
+ 242 4430
+ 242 4431
+ 232 4432
+ 543 4433
= 4434 0
+ 452 4427
+ 237 4436
+ 543 4432
+ 232 4438
= 4439 2609
= 4438 0
+ 452 4426
+ 422 4442
+ 543 4431
+ 242 4444
= 4445 2616
= 4444 0
+ 452 4425
+ 422 4448
+ 543 4430
+ 242 4450
= 4451 2616
spec 4393 446 4394
refl 4449
law 4454
subst 4452 4448 4363 4453 4455
spec 4401 4425 4402
subst 4447 4449 4364 4456 4457
refl 4443
law 4459
subst 4446 4442 4364 4458 4460
spec 4401 4426 4402
subst 4441 4443 4365 4461 4462
refl 4437
law 4464
subst 4440 4436 4365 4463 4465
spec 4415 4427 4416
subst 4435 4437 4366 4466 4467
+ 446 4049
+ 452 4469
+ 536 4053
+ 543 4471
= 4472 2933
= 4471 0
+ 446 4048
+ 237 4475
+ 536 4052
+ 232 4477
= 4478 2609
= 4477 0
+ 446 4047
+ 422 4481
+ 536 4051
+ 242 4483
= 4484 2616
= 4483 0
+ 446 232
+ 422 4487
+ 242 1897
= 4489 2616
spec 3161 232 3162
refl 4488
law 4492
subst 4490 4487 4425 4491 4493
+ 536 2616
+ 242 2816
= 4495 4496
spec 3174 422 3175
spec 4497 232 4498
subst 4486 4488 4426 4494 4499
refl 4482
law 4501
subst 4485 4481 4426 4500 4502
spec 4497 4047 4498
subst 4480 4482 4427 4503 4504
refl 4476
law 4506
subst 4479 4475 4427 4505 4507
+ 536 2609
+ 232 2816
= 4509 4510
spec 3174 237 3175
spec 4511 4048 4512
subst 4474 4476 4428 4508 4513
refl 4470
law 4515
subst 4473 4469 4428 4514 4516
spec 3245 4049 3251
subst 4424 4470 4429 4517 4518
subst 4424 4429 4366 4468 4519
refl 4420
law 4521
subst 4423 4419 4366 4520 4522
spec 3260 4049 3261
subst 4362 4420 4367 4523 4524
subst 4362 4367 4304 4418 4525
refl 4358
law 4527
subst 4361 4357 4304 4526 4528
spec 3270 4049 3276
subst 4300 4358 4305 4529 4530
subst 4300 4305 4242 4356 4531
refl 4296
law 4533
subst 4299 4295 4242 4532 4534
spec 3285 4049 3291
subst 4238 4296 4243 4535 4536
subst 4238 4243 4192 4294 4537
refl 4234
law 4539
subst 4237 4233 4192 4538 4540
spec 3300 4049 3307
subst 4188 4234 4193 4541 4542
subst 4188 4193 4125 4232 4543
refl 4184
law 4545
subst 4187 4183 4125 4544 4546
spec 3315 4049 3316
subst 4121 4184 4126 4547 4548
subst 4121 4126 4059 4182 4549
refl 4117
law 4551
subst 4120 4116 4059 4550 4552
spec 3324 4049 3331
subst 4055 4117 4060 4553 4554
subst 4055 4060 2567 4115 4555
+ 2563 262
+ 2586 359
= 4558 3322
= 359 0
* 566 566
* 843 843
= 4562 0
+ 237 422
+ 4564 4047
+ 232 242
+ 4566 0
+ 232 2616
= 4567 4568
spec 3383 422 3384
spec 4569 4047 4570
* 8 566
* 20 566
+ 4572 4573
* 20 843
* 107 843
+ 4575 4576
= 4577 0
+ 4564 4573
+ 4566 4576
= 4580 4567
= 4576 0
+ 75 232
+ 243 231
+ 0 231
= 4584 4585
= 234 655
spec 72 20 617
spec 4587 8 4588
refl 4583
law 4590
subst 4586 75 422 4589 4591
* 107 28
+ 243 234
= 4593 4594
* 122 11
+ 303 300
= 4596 4597
all 4598
spec 80 20 617
spec 4599 8 4600
spec 4595 20 4601
subst 4582 4583 4047 4592 4602
refl 4579
law 4604
subst 4581 4573 4047 4603 4605
+ 0 4576
= 4577 4607
* 20 28
+ 232 76
= 4609 4610
* 107 11
+ 143 234
= 4612 4613
all 4614
spec 80 8 617
spec 4615 8 4616
spec 4611 20 4617
refl 4574
law 4619
subst 4608 4572 4564 4618 4620
subst 4578 4579 4565 4606 4621
* 843 0
+ 76 234
= 4623 4624
* 130 0
+ 234 65
= 4626 4627
all 4628
spec 86 8 617
spec 4629 20 4630
spec 4625 566 4631
subst 4563 4574 4565 4622 4632
subst 4563 4565 4049 4571 4633
* 566 21
* 843 358
= 4636 4623
refl 4635
law 4638
subst 4637 21 566 858 4639
* 0 358
= 359 4641
refl 262
law 4643
subst 4642 21 566 858 4644
subst 4560 4635 4561 4640 4645
subst 4560 4561 4049 4634 4646
refl 4557
law 4648
subst 4559 262 4049 4647 4649
+ 0 359
= 2508 4651
= 1856 0
+ 418 341
+ 418 4654
+ 231 4655
+ 2559 4656
+ 349 340
+ 349 4658
+ 341 4659
+ 2582 4660
= 4661 0
+ 341 2534
+ 418 4663
+ 418 4664
+ 231 4665
+ 340 4666
+ 340 2581
+ 349 4668
+ 349 4669
+ 341 4670
+ 446 4671
= 4672 0
+ 340 4665
+ 231 4674
+ 446 4670
+ 341 4676
= 4677 2636
= 4676 0
+ 340 4664
+ 418 4680
+ 446 4669
+ 349 4682
= 4683 2643
= 4682 0
+ 340 4663
+ 418 4686
+ 446 4668
+ 349 4688
= 4689 2643
+ 446 2705
+ 340 2709
= 4691 4692
spec 2819 341 2820
spec 4693 2534 4694
refl 4687
law 4696
subst 4690 4686 2560 4695 4697
spec 2847 4663 2848
subst 4685 4687 2561 4698 4699
refl 4681
law 4701
subst 4684 4680 2561 4700 4702
spec 2847 4664 2848
subst 4679 4681 2562 4703 4704
refl 4675
law 4706
subst 4678 4674 2562 4705 4707
+ 446 2636
+ 341 2709
= 4709 4710
spec 2819 231 2820
spec 4711 4665 4712
subst 4673 4675 2563 4708 4713
+ 2534 4656
+ 340 4715
+ 2581 4660
+ 446 4717
= 4718 2709
= 4717 0
+ 341 2533
+ 418 4721
+ 418 4722
+ 231 4723
+ 452 4724
+ 340 2580
+ 349 4726
+ 349 4727
+ 341 4728
+ 543 4729
= 4730 0
+ 452 4723
+ 231 4732
+ 543 4728
+ 341 4734
= 4735 2636
= 4734 0
+ 452 4722
+ 418 4738
+ 543 4727
+ 349 4740
= 4741 2643
= 4740 0
+ 452 4721
+ 418 4744
+ 543 4726
+ 349 4746
= 4747 2643
+ 543 2705
+ 340 2933
= 4749 4750
spec 2940 341 2941
spec 4751 2533 4752
refl 4745
law 4754
subst 4748 4744 4663 4753 4755
spec 2968 4721 2969
subst 4743 4745 4664 4756 4757
refl 4739
law 4759
subst 4742 4738 4664 4758 4760
spec 2968 4722 2969
subst 4737 4739 4665 4761 4762
refl 4733
law 4764
subst 4736 4732 4665 4763 4765
+ 543 2636
+ 341 2933
= 4767 4768
spec 2940 231 2941
spec 4769 4723 4770
subst 4731 4733 4666 4766 4771
+ 2533 4656
+ 452 4773
+ 2580 4660
+ 543 4775
= 4776 2933
= 4775 0
+ 341 446
+ 418 4779
+ 418 4780
+ 231 4781
+ 452 4782
+ 340 536
+ 349 4784
+ 349 4785
+ 341 4786
+ 543 4787
= 4788 0
+ 452 4781
+ 231 4790
+ 543 4786
+ 341 4792
= 4793 2636
= 4792 0
+ 452 4780
+ 418 4796
+ 543 4785
+ 349 4798
= 4799 2643
= 4798 0
+ 452 4779
+ 418 4802
+ 543 4784
+ 349 4804
= 4805 2643
spec 4751 446 4752
refl 4803
law 4808
subst 4806 4802 4721 4807 4809
spec 2968 4779 2969
subst 4801 4803 4722 4810 4811
refl 4797
law 4813
subst 4800 4796 4722 4812 4814
spec 2968 4780 2969
subst 4795 4797 4723 4815 4816
refl 4791
law 4818
subst 4794 4790 4723 4817 4819
spec 4769 4781 4770
subst 4789 4791 4724 4820 4821
+ 446 4656
+ 452 4823
+ 536 4660
+ 543 4825
= 4826 2933
= 4825 0
+ 446 4655
+ 231 4829
+ 536 4659
+ 341 4831
= 4832 2636
= 4831 0
+ 446 4654
+ 418 4835
+ 536 4658
+ 349 4837
= 4838 2643
= 4837 0
+ 418 984
+ 536 340
+ 349 4842
= 4843 2643
spec 3161 341 3162
refl 4841
law 4846
subst 4844 984 4779 4845 4847
spec 3222 341 3223
subst 4840 4841 4780 4848 4849
refl 4836
law 4851
subst 4839 4835 4780 4850 4852
spec 3222 4654 3223
subst 4834 4836 4781 4853 4854
refl 4830
law 4856
subst 4833 4829 4781 4855 4857
+ 536 2636
+ 341 2816
= 4859 4860
spec 3174 231 3175
spec 4861 4655 4862
subst 4828 4830 4782 4858 4863
refl 4824
law 4865
subst 4827 4823 4782 4864 4866
spec 3245 4656 3251
subst 4778 4824 4783 4867 4868
subst 4778 4783 4724 4822 4869
refl 4774
law 4871
subst 4777 4773 4724 4870 4872
spec 3260 4656 3261
subst 4720 4774 4725 4873 4874
subst 4720 4725 4666 4772 4875
refl 4716
law 4877
subst 4719 4715 4666 4876 4878
spec 3270 4656 3276
subst 4662 4716 4667 4879 4880
subst 4662 4667 2563 4714 4881
+ 2559 462
+ 2582 357
= 4884 3268
= 357 0
+ 107 122
* 4887 4887
+ 122 215
* 4889 4889
= 4890 0
+ 231 418
+ 4892 4654
+ 341 349
+ 4894 0
+ 341 2643
= 4895 4896
spec 3329 418 3330
spec 4897 4654 4898
* 107 4887
* 122 4887
+ 4900 4901
* 122 4889
* 215 4889
+ 4903 4904
= 4905 0
+ 4892 4901
+ 4894 4904
= 4908 4895
= 4904 0
+ 343 341
+ 334 340
+ 0 340
= 4912 4913
refl 4911
law 4915
subst 4914 343 418 3925 4916
* 215 123
+ 334 304
= 4918 4919
* 273 11
+ 675 670
= 4921 4922
all 4923
spec 80 122 617
spec 4924 107 4925
spec 4920 122 4926
subst 4910 4911 4654 4917 4927
refl 4907
law 4929
subst 4909 4901 4654 4928 4930
+ 0 4904
= 4905 4932
* 122 123
+ 341 300
= 4934 4935
* 215 11
+ 299 304
= 4937 4938
all 4939
spec 80 107 617
spec 4940 107 4941
spec 4936 122 4942
refl 4902
law 4944
subst 4933 4900 4892 4943 4945
subst 4906 4907 4893 4931 4946
* 4889 0
+ 300 304
= 4948 4949
* 279 0
+ 304 65
= 4951 4952
all 4953
spec 86 107 617
spec 4954 122 4955
spec 4950 4887 4956
subst 4891 4902 4893 4947 4957
subst 4891 4893 4656 4899 4958
* 4887 217
* 4889 356
= 4961 4948
+ 0 215
= 219 4963
spec 18 122 617
spec 4964 107 4965
refl 4960
law 4967
subst 4962 217 4887 4966 4968
* 0 356
= 357 4970
refl 462
law 4972
subst 4971 217 4887 4966 4973
subst 4886 4960 4888 4969 4974
subst 4886 4888 4656 4959 4975
refl 4883
law 4977
subst 4885 462 4656 4976 4978
+ 0 357
= 1856 4980
= 1855 0
+ 215 273
* 4983 4983
+ 273 271
* 4985 4985
= 4986 0
+ 340 452
+ 4988 2533
+ 446 543
+ 4990 0
+ 446 2933
= 4991 4992
spec 3274 452 3275
spec 4993 2533 4994
* 215 4983
* 273 4983
+ 4996 4997
* 273 4985
* 271 4985
+ 4999 5000
= 5001 0
+ 4988 4997
+ 4990 5000
= 5004 4991
= 5000 0
+ 435 446
+ 544 536
= 5008 3160
refl 5007
law 5010
subst 5009 435 452 4017 5011
* 271 789
+ 544 692
= 5013 5014
* 764 11
+ 1434 1429
= 5016 5017
all 5018
spec 80 273 617
spec 5019 215 5020
spec 5015 273 5021
subst 5006 5007 2533 5012 5022
refl 5003
law 5024
subst 5005 4997 2533 5023 5025
+ 0 5000
= 5001 5027
* 273 789
+ 446 670
= 5029 5030
* 271 11
+ 699 692
= 5032 5033
all 5034
spec 80 215 617
spec 5035 215 5036
spec 5031 273 5037
refl 4998
law 5039
subst 5028 4996 4988 5038 5040
subst 5002 5003 4989 5026 5041
* 4985 0
+ 670 692
= 5043 5044
+ 271 8
* 5046 0
+ 692 65
= 5047 5048
all 5049
spec 86 215 617
spec 5050 273 5051
spec 5045 4983 5052
subst 4987 4998 4989 5042 5053
subst 4987 4989 2559 4995 5054
* 4983 274
* 4985 1724
= 5057 5043
+ 0 271
= 1519 5059
spec 18 273 617
spec 5060 215 5061
refl 5056
law 5063
subst 5058 274 4983 5062 5064
* 0 1724
= 1855 5066
refl 461
law 5068
subst 5067 274 4983 5062 5069
subst 4982 5056 4984 5065 5070
subst 4982 4984 2559 5055 5071
refl 463
law 5073
subst 4981 461 2559 5072 5074
subst 4653 4883 4657 4979 5075
subst 4653 4657 2563 4882 5076
refl 464
law 5078
subst 4652 463 2563 5077 5079
subst 4046 4557 4050 4650 5080
subst 4046 4050 2567 4556 5081
refl 2504
law 5083
subst 4045 464 2567 5082 5084
subst 2558 3388 2579 4043 5085
subst 2558 2579 2555 3387 5086
subst 2557 2504 2555 5087 5084
+ 2578 2567
+ 2602 2590
= 5090 0
+ 231 2549
+ 232 5092
+ 422 5093
+ 422 5094
+ 237 5095
+ 418 5096
+ 340 2665
+ 993 5098
+ 993 5099
+ 349 5100
+ 349 5101
+ 349 5102
+ 349 5103
+ 349 5104
+ 341 5105
+ 231 5106
+ 242 5107
+ 242 5108
+ 232 5109
+ 349 5110
= 5111 0
+ 418 5095
+ 237 5113
+ 349 5109
+ 232 5115
= 5116 2609
= 5115 0
+ 418 5094
+ 422 5119
+ 349 5108
+ 242 5121
= 5122 2616
= 5121 0
+ 418 5093
+ 422 5125
+ 349 5107
+ 242 5127
= 5128 2616
= 5127 0
+ 418 5092
+ 232 5131
+ 349 5106
+ 231 5133
= 5134 2629
+ 349 2636
= 5136 4896
spec 4156 231 4157
spec 5137 2549 5138
refl 5132
law 5140
subst 5135 5131 2551 5139 5141
spec 4152 5092 4158
subst 5130 5132 2552 5142 5143
refl 5126
law 5145
subst 5129 5125 2552 5144 5146
spec 4165 5093 4166
subst 5124 5126 2553 5147 5148
refl 5120
law 5150
subst 5123 5119 2553 5149 5151
spec 4165 5094 4166
subst 5118 5120 2554 5152 5153
refl 5114
law 5155
subst 5117 5113 2554 5154 5156
spec 4179 5095 4180
subst 5112 5114 2555 5157 5158
+ 2577 2567
+ 418 5160
+ 2601 2590
+ 349 5162
= 5163 2643
= 5162 0
+ 231 2548
+ 232 5166
+ 422 5167
+ 422 5168
+ 237 5169
+ 418 5170
+ 341 5104
+ 231 5172
+ 242 5173
+ 242 5174
+ 232 5175
+ 349 5176
= 5177 0
+ 418 5169
+ 237 5179
+ 349 5175
+ 232 5181
= 5182 2609
= 5181 0
+ 418 5168
+ 422 5185
+ 349 5174
+ 242 5187
= 5188 2616
= 5187 0
+ 418 5167
+ 422 5191
+ 349 5173
+ 242 5193
= 5194 2616
= 5193 0
+ 418 5166
+ 232 5197
+ 349 5172
+ 231 5199
= 5200 2629
spec 5137 2548 5138
refl 5198
law 5203
subst 5201 5197 5092 5202 5204
spec 4152 5166 4158
subst 5196 5198 5093 5205 5206
refl 5192
law 5208
subst 5195 5191 5093 5207 5209
spec 4165 5167 4166
subst 5190 5192 5094 5210 5211
refl 5186
law 5213
subst 5189 5185 5094 5212 5214
spec 4165 5168 4166
subst 5184 5186 5095 5215 5216
refl 5180
law 5218
subst 5183 5179 5095 5217 5219
spec 4179 5169 4180
subst 5178 5180 5096 5220 5221
+ 2576 2567
+ 418 5223
+ 2600 2590
+ 349 5225
= 5226 2643
= 5225 0
+ 231 2547
+ 232 5229
+ 422 5230
+ 422 5231
+ 237 5232
+ 418 5233
+ 341 5103
+ 231 5235
+ 242 5236
+ 242 5237
+ 232 5238
+ 349 5239
= 5240 0
+ 418 5232
+ 237 5242
+ 349 5238
+ 232 5244
= 5245 2609
= 5244 0
+ 418 5231
+ 422 5248
+ 349 5237
+ 242 5250
= 5251 2616
= 5250 0
+ 418 5230
+ 422 5254
+ 349 5236
+ 242 5256
= 5257 2616
= 5256 0
+ 418 5229
+ 232 5260
+ 349 5235
+ 231 5262
= 5263 2629
spec 5137 2547 5138
refl 5261
law 5266
subst 5264 5260 5166 5265 5267
spec 4152 5229 4158
subst 5259 5261 5167 5268 5269
refl 5255
law 5271
subst 5258 5254 5167 5270 5272
spec 4165 5230 4166
subst 5253 5255 5168 5273 5274
refl 5249
law 5276
subst 5252 5248 5168 5275 5277
spec 4165 5231 4166
subst 5247 5249 5169 5278 5279
refl 5243
law 5281
subst 5246 5242 5169 5280 5282
spec 4179 5232 4180
subst 5241 5243 5170 5283 5284
+ 2575 2567
+ 418 5286
+ 2599 2590
+ 349 5288
= 5289 2643
= 5288 0
+ 231 2546
+ 232 5292
+ 422 5293
+ 422 5294
+ 237 5295
+ 418 5296
+ 341 5102
+ 231 5298
+ 242 5299
+ 242 5300
+ 232 5301
+ 349 5302
= 5303 0
+ 418 5295
+ 237 5305
+ 349 5301
+ 232 5307
= 5308 2609
= 5307 0
+ 418 5294
+ 422 5311
+ 349 5300
+ 242 5313
= 5314 2616
= 5313 0
+ 418 5293
+ 422 5317
+ 349 5299
+ 242 5319
= 5320 2616
= 5319 0
+ 418 5292
+ 232 5323
+ 349 5298
+ 231 5325
= 5326 2629
spec 5137 2546 5138
refl 5324
law 5329
subst 5327 5323 5229 5328 5330
spec 4152 5292 4158
subst 5322 5324 5230 5331 5332
refl 5318
law 5334
subst 5321 5317 5230 5333 5335
spec 4165 5293 4166
subst 5316 5318 5231 5336 5337
refl 5312
law 5339
subst 5315 5311 5231 5338 5340
spec 4165 5294 4166
subst 5310 5312 5232 5341 5342
refl 5306
law 5344
subst 5309 5305 5232 5343 5345
spec 4179 5295 4180
subst 5304 5306 5233 5346 5347
+ 2574 2567
+ 418 5349
+ 2598 2590
+ 349 5351
= 5352 2643
= 5351 0
+ 418 2543
+ 418 5355
+ 231 5356
+ 232 5357
+ 422 5358
+ 422 5359
+ 237 5360
+ 2532 5361
+ 349 5099
+ 349 5363
+ 341 5364
+ 231 5365
+ 242 5366
+ 242 5367
+ 232 5368
+ 993 5369
= 5370 0
+ 2532 5360
+ 237 5372
+ 993 5368
+ 232 5374
= 5375 2609
= 5374 0
+ 2532 5359
+ 422 5378
+ 993 5367
+ 242 5380
= 5381 2616
= 5380 0
+ 2532 5358
+ 422 5384
+ 993 5366
+ 242 5386
= 5387 2616
= 5386 0
+ 2532 5357
+ 232 5390
+ 993 5365
+ 231 5392
= 5393 2629
= 5392 0
+ 2532 5356
+ 231 5396
+ 993 5364
+ 341 5398
= 5399 2636
= 5398 0
+ 2532 5355
+ 418 5402
+ 993 5363
+ 349 5404
= 5405 2643
spec 3432 2543 3438
refl 5403
law 5408
subst 5406 5402 2545 5407 5409
spec 3432 5355 3438
subst 5401 5403 2546 5410 5411
refl 5397
law 5413
subst 5400 5396 2546 5412 5414
+ 993 2636
+ 341 2702
= 5416 5417
spec 3436 231 3437
spec 5418 5356 5419
subst 5395 5397 5292 5415 5420
refl 5391
law 5422
subst 5394 5390 5292 5421 5423
+ 993 2629
+ 231 2702
= 5425 5426
spec 3436 232 3437
spec 5427 5357 5428
subst 5389 5391 5293 5424 5429
refl 5385
law 5431
subst 5388 5384 5293 5430 5432
+ 993 2616
+ 242 2702
= 5434 5435
spec 3436 422 3437
spec 5436 5358 5437
subst 5383 5385 5294 5433 5438
refl 5379
law 5440
subst 5382 5378 5294 5439 5441
spec 5436 5359 5437
subst 5377 5379 5295 5442 5443
refl 5373
law 5445
subst 5376 5372 5295 5444 5446
+ 993 2609
+ 232 2702
= 5448 5449
spec 3436 237 3437
spec 5450 5360 5451
subst 5371 5373 5296 5447 5452
+ 2573 2567
+ 2532 5454
+ 2597 2590
+ 993 5456
= 5457 2702
= 5456 0
+ 418 2542
+ 418 5460
+ 231 5461
+ 232 5462
+ 422 5463
+ 422 5464
+ 237 5465
+ 2532 5466
+ 349 5098
+ 349 5468
+ 341 5469
+ 231 5470
+ 242 5471
+ 242 5472
+ 232 5473
+ 993 5474
= 5475 0
+ 2532 5465
+ 237 5477
+ 993 5473
+ 232 5479
= 5480 2609
= 5479 0
+ 2532 5464
+ 422 5483
+ 993 5472
+ 242 5485
= 5486 2616
= 5485 0
+ 2532 5463
+ 422 5489
+ 993 5471
+ 242 5491
= 5492 2616
= 5491 0
+ 2532 5462
+ 232 5495
+ 993 5470
+ 231 5497
= 5498 2629
= 5497 0
+ 2532 5461
+ 231 5501
+ 993 5469
+ 341 5503
= 5504 2636
= 5503 0
+ 2532 5460
+ 418 5507
+ 993 5468
+ 349 5509
= 5510 2643
spec 3432 2542 3438
refl 5508
law 5513
subst 5511 5507 5355 5512 5514
spec 3432 5460 3438
subst 5506 5508 5356 5515 5516
refl 5502
law 5518
subst 5505 5501 5356 5517 5519
spec 5418 5461 5419
subst 5500 5502 5357 5520 5521
refl 5496
law 5523
subst 5499 5495 5357 5522 5524
spec 5427 5462 5428
subst 5494 5496 5358 5525 5526
refl 5490
law 5528
subst 5493 5489 5358 5527 5529
spec 5436 5463 5437
subst 5488 5490 5359 5530 5531
refl 5484
law 5533
subst 5487 5483 5359 5532 5534
spec 5436 5464 5437
subst 5482 5484 5360 5535 5536
refl 5478
law 5538
subst 5481 5477 5360 5537 5539
spec 5450 5465 5451
subst 5476 5478 5361 5540 5541
+ 2572 2567
+ 2532 5543
+ 2596 2590
+ 993 5545
= 5546 2702
= 5545 0
+ 341 2540
+ 418 5549
+ 418 5550
+ 231 5551
+ 232 5552
+ 422 5553
+ 422 5554
+ 237 5555
+ 993 5556
+ 340 2664
+ 349 5558
+ 349 5559
+ 341 5560
+ 231 5561
+ 242 5562
+ 242 5563
+ 232 5564
+ 2591 5565
= 5566 0
+ 993 5555
+ 237 5568
+ 2591 5564
+ 232 5570
= 5571 2609
= 5570 0
+ 993 5554
+ 422 5574
+ 2591 5563
+ 242 5576
= 5577 2616
= 5576 0
+ 993 5553
+ 422 5580
+ 2591 5562
+ 242 5582
= 5583 2616
= 5582 0
+ 993 5552
+ 232 5586
+ 2591 5561
+ 231 5588
= 5589 2629
= 5588 0
+ 993 5551
+ 231 5592
+ 2591 5560
+ 341 5594
= 5595 2636
= 5594 0
+ 993 5550
+ 418 5598
+ 2591 5559
+ 349 5600
= 5601 2643
= 5600 0
+ 993 5549
+ 418 5604
+ 2591 5558
+ 349 5606
= 5607 2643
+ 2591 2705
+ 340 2810
= 5609 5610
spec 3479 341 3480
spec 5611 2540 5612
refl 5605
law 5614
subst 5608 5604 2542 5613 5615
spec 3488 5549 3489
subst 5603 5605 5460 5616 5617
refl 5599
law 5619
subst 5602 5598 5460 5618 5620
spec 3488 5550 3489
subst 5597 5599 5461 5621 5622
refl 5593
law 5624
subst 5596 5592 5461 5623 5625
+ 2591 2636
+ 341 2810
= 5627 5628
spec 3479 231 3480
spec 5629 5551 5630
subst 5591 5593 5462 5626 5631
refl 5587
law 5633
subst 5590 5586 5462 5632 5634
+ 2591 2629
+ 231 2810
= 5636 5637
spec 3479 232 3480
spec 5638 5552 5639
subst 5585 5587 5463 5635 5640
refl 5581
law 5642
subst 5584 5580 5463 5641 5643
+ 2591 2616
+ 242 2810
= 5645 5646
spec 3479 422 3480
spec 5647 5553 5648
subst 5579 5581 5464 5644 5649
refl 5575
law 5651
subst 5578 5574 5464 5650 5652
spec 5647 5554 5648
subst 5573 5575 5465 5653 5654
refl 5569
law 5656
subst 5572 5568 5465 5655 5657
+ 2591 2609
+ 232 2810
= 5659 5660
spec 3479 237 3480
spec 5661 5555 5662
subst 5567 5569 5466 5658 5663
+ 2571 2567
+ 993 5665
+ 2595 2590
+ 2591 5667
= 5668 2810
= 5667 0
+ 341 2539
+ 418 5671
+ 418 5672
+ 231 5673
+ 232 5674
+ 422 5675
+ 422 5676
+ 237 5677
+ 993 5678
+ 340 2663
+ 349 5680
+ 349 5681
+ 341 5682
+ 231 5683
+ 242 5684
+ 242 5685
+ 232 5686
+ 2591 5687
= 5688 0
+ 993 5677
+ 237 5690
+ 2591 5686
+ 232 5692
= 5693 2609
= 5692 0
+ 993 5676
+ 422 5696
+ 2591 5685
+ 242 5698
= 5699 2616
= 5698 0
+ 993 5675
+ 422 5702
+ 2591 5684
+ 242 5704
= 5705 2616
= 5704 0
+ 993 5674
+ 232 5708
+ 2591 5683
+ 231 5710
= 5711 2629
= 5710 0
+ 993 5673
+ 231 5714
+ 2591 5682
+ 341 5716
= 5717 2636
= 5716 0
+ 993 5672
+ 418 5720
+ 2591 5681
+ 349 5722
= 5723 2643
= 5722 0
+ 993 5671
+ 418 5726
+ 2591 5680
+ 349 5728
= 5729 2643
spec 5611 2539 5612
refl 5727
law 5732
subst 5730 5726 5549 5731 5733
spec 3488 5671 3489
subst 5725 5727 5550 5734 5735
refl 5721
law 5737
subst 5724 5720 5550 5736 5738
spec 3488 5672 3489
subst 5719 5721 5551 5739 5740
refl 5715
law 5742
subst 5718 5714 5551 5741 5743
spec 5629 5673 5630
subst 5713 5715 5552 5744 5745
refl 5709
law 5747
subst 5712 5708 5552 5746 5748
spec 5638 5674 5639
subst 5707 5709 5553 5749 5750
refl 5703
law 5752
subst 5706 5702 5553 5751 5753
spec 5647 5675 5648
subst 5701 5703 5554 5754 5755
refl 5697
law 5757
subst 5700 5696 5554 5756 5758
spec 5647 5676 5648
subst 5695 5697 5555 5759 5760
refl 5691
law 5762
subst 5694 5690 5555 5761 5763
spec 5661 5677 5662
subst 5689 5691 5556 5764 5765
+ 2570 2567
+ 993 5767
+ 2594 2590
+ 2591 5769
= 5770 2810
= 5769 0
+ 340 2537
+ 341 5773
+ 418 5774
+ 418 5775
+ 231 5776
+ 232 5777
+ 422 5778
+ 422 5779
+ 237 5780
+ 452 5781
+ 446 2661
+ 340 5783
+ 349 5784
+ 349 5785
+ 341 5786
+ 231 5787
+ 242 5788
+ 242 5789
+ 232 5790
+ 543 5791
= 5792 0
+ 452 5780
+ 237 5794
+ 543 5790
+ 232 5796
= 5797 2609
= 5796 0
+ 452 5779
+ 422 5800
+ 543 5789
+ 242 5802
= 5803 2616
= 5802 0
+ 452 5778
+ 422 5806
+ 543 5788
+ 242 5808
= 5809 2616
= 5808 0
+ 452 5777
+ 232 5812
+ 543 5787
+ 231 5814
= 5815 2629
= 5814 0
+ 452 5776
+ 231 5818
+ 543 5786
+ 341 5820
= 5821 2636
= 5820 0
+ 452 5775
+ 418 5824
+ 543 5785
+ 349 5826
= 5827 2643
= 5826 0
+ 452 5774
+ 418 5830
+ 543 5784
+ 349 5832
= 5833 2643
= 5832 0
+ 452 5773
+ 341 5836
+ 543 5783
+ 340 5838
= 5839 2705
+ 543 2709
= 5841 4992
spec 2940 340 2941
spec 5842 2537 5843
refl 5837
law 5845
subst 5840 5836 2539 5844 5846
spec 4751 5773 4752
subst 5835 5837 5671 5847 5848
refl 5831
law 5850
subst 5834 5830 5671 5849 5851
spec 2968 5774 2969
subst 5829 5831 5672 5852 5853
refl 5825
law 5855
subst 5828 5824 5672 5854 5856
spec 2968 5775 2969
subst 5823 5825 5673 5857 5858
refl 5819
law 5860
subst 5822 5818 5673 5859 5861
spec 4769 5776 4770
subst 5817 5819 5674 5862 5863
refl 5813
law 5865
subst 5816 5812 5674 5864 5866
spec 4393 5777 4394
subst 5811 5813 5675 5867 5868
refl 5807
law 5870
subst 5810 5806 5675 5869 5871
spec 4401 5778 4402
subst 5805 5807 5676 5872 5873
refl 5801
law 5875
subst 5804 5800 5676 5874 5876
spec 4401 5779 4402
subst 5799 5801 5677 5877 5878
refl 5795
law 5880
subst 5798 5794 5677 5879 5881
spec 4415 5780 4416
subst 5793 5795 5678 5882 5883
+ 2569 2567
+ 452 5885
+ 2593 2590
+ 543 5887
= 5888 2933
= 5887 0
+ 340 2536
+ 341 5891
+ 418 5892
+ 418 5893
+ 231 5894
+ 232 5895
+ 422 5896
+ 422 5897
+ 237 5898
+ 452 5899
+ 446 2660
+ 340 5901
+ 349 5902
+ 349 5903
+ 341 5904
+ 231 5905
+ 242 5906
+ 242 5907
+ 232 5908
+ 543 5909
= 5910 0
+ 452 5898
+ 237 5912
+ 543 5908
+ 232 5914
= 5915 2609
= 5914 0
+ 452 5897
+ 422 5918
+ 543 5907
+ 242 5920
= 5921 2616
= 5920 0
+ 452 5896
+ 422 5924
+ 543 5906
+ 242 5926
= 5927 2616
= 5926 0
+ 452 5895
+ 232 5930
+ 543 5905
+ 231 5932
= 5933 2629
= 5932 0
+ 452 5894
+ 231 5936
+ 543 5904
+ 341 5938
= 5939 2636
= 5938 0
+ 452 5893
+ 418 5942
+ 543 5903
+ 349 5944
= 5945 2643
= 5944 0
+ 452 5892
+ 418 5948
+ 543 5902
+ 349 5950
= 5951 2643
= 5950 0
+ 452 5891
+ 341 5954
+ 543 5901
+ 340 5956
= 5957 2705
spec 5842 2536 5843
refl 5955
law 5960
subst 5958 5954 5773 5959 5961
spec 4751 5891 4752
subst 5953 5955 5774 5962 5963
refl 5949
law 5965
subst 5952 5948 5774 5964 5966
spec 2968 5892 2969
subst 5947 5949 5775 5967 5968
refl 5943
law 5970
subst 5946 5942 5775 5969 5971
spec 2968 5893 2969
subst 5941 5943 5776 5972 5973
refl 5937
law 5975
subst 5940 5936 5776 5974 5976
spec 4769 5894 4770
subst 5935 5937 5777 5977 5978
refl 5931
law 5980
subst 5934 5930 5777 5979 5981
spec 4393 5895 4394
subst 5929 5931 5778 5982 5983
refl 5925
law 5985
subst 5928 5924 5778 5984 5986
spec 4401 5896 4402
subst 5923 5925 5779 5987 5988
refl 5919
law 5990
subst 5922 5918 5779 5989 5991
spec 4401 5897 4402
subst 5917 5919 5780 5992 5993
refl 5913
law 5995
subst 5916 5912 5780 5994 5996
spec 4415 5898 4416
subst 5911 5913 5781 5997 5998
+ 2568 2567
+ 452 6000
+ 2592 2590
+ 543 6002
= 6003 2933
= 6002 0
+ 340 2535
+ 341 6006
+ 418 6007
+ 418 6008
+ 231 6009
+ 232 6010
+ 422 6011
+ 422 6012
+ 237 6013
+ 452 6014
+ 446 2659
+ 340 6016
+ 349 6017
+ 349 6018
+ 341 6019
+ 231 6020
+ 242 6021
+ 242 6022
+ 232 6023
+ 543 6024
= 6025 0
+ 452 6013
+ 237 6027
+ 543 6023
+ 232 6029
= 6030 2609
= 6029 0
+ 452 6012
+ 422 6033
+ 543 6022
+ 242 6035
= 6036 2616
= 6035 0
+ 452 6011
+ 422 6039
+ 543 6021
+ 242 6041
= 6042 2616
= 6041 0
+ 452 6010
+ 232 6045
+ 543 6020
+ 231 6047
= 6048 2629
= 6047 0
+ 452 6009
+ 231 6051
+ 543 6019
+ 341 6053
= 6054 2636
= 6053 0
+ 452 6008
+ 418 6057
+ 543 6018
+ 349 6059
= 6060 2643
= 6059 0
+ 452 6007
+ 418 6063
+ 543 6017
+ 349 6065
= 6066 2643
= 6065 0
+ 452 6006
+ 341 6069
+ 543 6016
+ 340 6071
= 6072 2705
spec 5842 2535 5843
refl 6070
law 6075
subst 6073 6069 5891 6074 6076
spec 4751 6006 4752
subst 6068 6070 5892 6077 6078
refl 6064
law 6080
subst 6067 6063 5892 6079 6081
spec 2968 6007 2969
subst 6062 6064 5893 6082 6083
refl 6058
law 6085
subst 6061 6057 5893 6084 6086
spec 2968 6008 2969
subst 6056 6058 5894 6087 6088
refl 6052
law 6090
subst 6055 6051 5894 6089 6091
spec 4769 6009 4770
subst 6050 6052 5895 6092 6093
refl 6046
law 6095
subst 6049 6045 5895 6094 6096
spec 4393 6010 4394
subst 6044 6046 5896 6097 6098
refl 6040
law 6100
subst 6043 6039 5896 6099 6101
spec 4401 6011 4402
subst 6038 6040 5897 6102 6103
refl 6034
law 6105
subst 6037 6033 5897 6104 6106
spec 4401 6012 4402
subst 6032 6034 5898 6107 6108
refl 6028
law 6110
subst 6031 6027 5898 6109 6111
spec 4415 6013 4416
subst 6026 6028 5899 6112 6113
+ 452 2567
+ 452 6115
+ 543 2590
+ 543 6117
= 6118 2933
= 6117 0
+ 452 2566
+ 237 6121
+ 543 2589
+ 232 6123
= 6124 2609
= 6123 0
+ 452 2565
+ 422 6127
+ 543 2588
+ 242 6129
= 6130 2616
= 6129 0
+ 452 2564
+ 422 6133
+ 543 2587
+ 242 6135
= 6136 2616
= 6135 0
+ 452 2563
+ 232 6139
+ 543 2586
+ 231 6141
= 6142 2629
= 6141 0
+ 452 2562
+ 231 6145
+ 543 2585
+ 341 6147
= 6148 2636
= 6147 0
+ 452 2561
+ 418 6151
+ 543 2584
+ 349 6153
= 6154 2643
= 6153 0
+ 452 2560
+ 418 6157
+ 543 2583
+ 349 6159
= 6160 2643
= 6159 0
+ 452 2559
+ 341 6163
+ 543 2582
+ 340 6165
= 6166 2705
spec 5842 2534 5843
refl 6164
law 6169
subst 6167 6163 6006 6168 6170
spec 4751 2559 4752
subst 6162 6164 6007 6171 6172
refl 6158
law 6174
subst 6161 6157 6007 6173 6175
spec 2968 2560 2969
subst 6156 6158 6008 6176 6177
refl 6152
law 6179
subst 6155 6151 6008 6178 6180
spec 2968 2561 2969
subst 6150 6152 6009 6181 6182
refl 6146
law 6184
subst 6149 6145 6009 6183 6185
spec 4769 2562 4770
subst 6144 6146 6010 6186 6187
refl 6140
law 6189
subst 6143 6139 6010 6188 6190
spec 4393 2563 4394
subst 6138 6140 6011 6191 6192
refl 6134
law 6194
subst 6137 6133 6011 6193 6195
spec 4401 2564 4402
subst 6132 6134 6012 6196 6197
refl 6128
law 6199
subst 6131 6127 6012 6198 6200
spec 4401 2565 4402
subst 6126 6128 6013 6201 6202
refl 6122
law 6204
subst 6125 6121 6013 6203 6205
spec 4415 2566 4416
subst 6120 6122 6014 6206 6207
refl 6116
law 6209
subst 6119 6115 6014 6208 6210
spec 3591 2567 3592
subst 6005 6116 6015 6211 6212
subst 6005 6015 5899 6114 6213
refl 6001
law 6215
subst 6004 6000 5899 6214 6216
+ 2593 0
+ 543 3589
= 6218 6219
spec 3249 2568 3250
spec 6220 2567 6221
subst 5890 6001 5900 6217 6222
subst 5890 5900 5781 5999 6223
refl 5886
law 6225
subst 5889 5885 5781 6224 6226
+ 2594 0
+ 543 6218
= 6228 6229
spec 3249 2569 3250
spec 6230 2567 6231
subst 5772 5886 5782 6227 6232
subst 5772 5782 5678 5884 6233
refl 5768
law 6235
subst 5771 5767 5678 6234 6236
+ 2595 0
+ 2591 6228
= 6238 6239
spec 3605 2570 3606
spec 6240 2567 6241
subst 5670 5768 5679 6237 6242
subst 5670 5679 5556 5766 6243
refl 5666
law 6245
subst 5669 5665 5556 6244 6246
+ 2596 0
+ 2591 6238
= 6248 6249
spec 3605 2571 3606
spec 6250 2567 6251
subst 5548 5666 5557 6247 6252
subst 5548 5557 5466 5664 6253
refl 5544
law 6255
subst 5547 5543 5466 6254 6256
+ 2597 0
+ 993 6248
= 6258 6259
spec 3620 2572 3621
spec 6260 2567 6261
subst 5459 5544 5467 6257 6262
subst 5459 5467 5361 5542 6263
refl 5455
law 6265
subst 5458 5454 5361 6264 6266
+ 2598 0
+ 993 6258
= 6268 6269
spec 3620 2573 3621
spec 6270 2567 6271
subst 5354 5455 5362 6267 6272
subst 5354 5362 5296 5453 6273
refl 5350
law 6275
subst 5353 5349 5296 6274 6276
+ 2599 0
+ 349 6268
= 6278 6279
spec 3305 2574 3306
spec 6280 2567 6281
subst 5291 5350 5297 6277 6282
subst 5291 5297 5233 5348 6283
refl 5287
law 6285
subst 5290 5286 5233 6284 6286
+ 2600 0
+ 349 6278
= 6288 6289
spec 3305 2575 3306
spec 6290 2567 6291
subst 5228 5287 5234 6287 6292
subst 5228 5234 5170 5285 6293
refl 5224
law 6295
subst 5227 5223 5170 6294 6296
+ 2601 0
+ 349 6288
= 6298 6299
spec 3305 2576 3306
spec 6300 2567 6301
subst 5165 5224 5171 6297 6302
subst 5165 5171 5096 5222 6303
refl 5161
law 6305
subst 5164 5160 5096 6304 6306
+ 2602 0
+ 349 6298
= 6308 6309
spec 3305 2577 3306
spec 6310 2567 6311
subst 5091 5161 5097 6307 6312
subst 5091 5097 2555 5159 6313
+ 2578 464
+ 2602 2508
= 6316 6308
refl 6315
law 6318
subst 6317 464 2567 5082 6319
+ 0 2508
= 2530 6321
refl 2500
law 6323
subst 6322 2499 2578 4040 6324
subst 2531 6315 5089 6320 6325
subst 2531 5089 2555 6314 6326
subst 2531 2555 2504 5088 6327
subst 2529 2500 2504 6328 617
= 2526 460
= 0 541
refl 450
law 6332
subst 6331 450 458 617 6333
refl 2525
law 6335
subst 6330 458 450 6334 6336
subst 2527 2498 2504 6329 6337
+ 0 2578
+ 0 6339
= 0 2526
+ 0 3395
* 1813 6342
+ 8 3400
* 1813 6344
= 6345 0
+ 6342 6342
+ 6344 6344
= 6348 0
+ 3395 6342
+ 0 6350
+ 3400 6344
+ 8 6352
= 6353 11
= 6352 0
+ 0 2577
+ 418 6356
+ 349 11
+ 8 2643
= 6358 6359
spec 4156 0 4157
spec 6360 2577 6361
+ 3394 6342
+ 418 6363
+ 3399 6344
+ 349 6365
= 6366 2643
= 6365 0
+ 0 2576
+ 418 6369
spec 6360 2576 6361
+ 3393 6342
+ 418 6372
+ 3398 6344
+ 349 6374
= 6375 2643
= 6374 0
+ 0 3419
+ 2532 6378
+ 8 3422
+ 993 6380
= 6381 0
+ 0 3420
+ 8 3423
= 6384 11
refl 6383
law 6386
subst 6385 3420 2576 3444 6387
+ 993 11
+ 8 2702
= 6389 6390
spec 3436 0 3437
spec 6391 3419 6392
subst 6382 6383 6369 6388 6393
+ 3392 6342
+ 2532 6395
+ 3397 6344
+ 993 6397
= 6398 2702
= 6397 0
+ 0 3453
+ 993 6401
+ 8 3457
+ 2591 6403
= 6404 0
+ 0 3454
+ 8 3458
= 6407 11
refl 6406
law 6409
subst 6408 3454 3419 3496 6410
spec 3479 0 3480
spec 3435 3453 6412
subst 6405 6406 6378 6411 6413
+ 2568 6342
+ 993 6415
+ 2592 6344
+ 2591 6417
= 6418 2810
= 6417 0
+ 0 3506
+ 452 6421
+ 8 3511
+ 543 6423
= 6424 0
+ 0 3507
+ 8 3512
= 6427 11
refl 6426
law 6429
subst 6428 3507 3453 3546 6430
+ 543 11
+ 8 2933
= 6432 6433
spec 2940 0 2941
spec 6434 3506 6435
subst 6425 6426 6401 6431 6436
+ 452 6342
+ 452 6438
+ 543 6344
+ 543 6440
= 6441 2933
= 6440 0
+ 0 3547
+ 8 3549
= 6445 11
refl 6444
law 6447
subst 6446 3547 3506 3585 6448
spec 6434 3395 6435
subst 6443 6444 6421 6449 6450
refl 6439
law 6452
subst 6442 6438 6421 6451 6453
spec 3591 6342 3592
subst 6420 6439 6422 6454 6455
subst 6420 6422 6401 6437 6456
refl 6416
law 6458
subst 6419 6415 6401 6457 6459
spec 3601 6342 3607
subst 6400 6416 6402 6460 6461
subst 6400 6402 6378 6414 6462
refl 6396
law 6464
subst 6399 6395 6378 6463 6465
spec 3616 6342 3622
subst 6377 6396 6379 6466 6467
subst 6377 6379 6369 6394 6468
refl 6373
law 6470
subst 6376 6372 6369 6469 6471
spec 3631 6342 3632
subst 6368 6373 6370 6472 6473
subst 6368 6370 6356 6371 6474
refl 6364
law 6476
subst 6367 6363 6356 6475 6477
spec 3640 6342 3641
subst 6355 6364 6357 6478 6479
subst 6355 6357 6339 6362 6480
refl 6351
law 6482
subst 6354 6350 6339 6481 6483
+ 6344 0
+ 8 3638
= 6485 6486
spec 26 0 617
spec 25 3395 6488
spec 6487 6342 6489
subst 6349 6351 6340 6484 6490
* 57 6342
+ 6492 6492
* 57 6344
+ 6494 6494
= 6495 0
+ 6342 6492
+ 6344 6494
= 6498 6485
= 6494 0
+ 61 3644
+ 3716 3646
= 6502 0
+ 0 3644
+ 8 3646
= 6505 11
refl 6504
law 6507
subst 6506 3644 3395 3782 6508
= 6502 3786
spec 62 0 617
refl 6501
law 6512
subst 6510 61 0 6511 6513
subst 6503 6504 6342 6509 6514
spec 3719 0 3720
spec 3718 3395 6516
subst 6500 6501 6342 6515 6517
refl 6497
law 6519
subst 6499 6492 6342 6518 6520
+ 0 6494
= 6495 6522
refl 6493
law 6524
subst 6523 6492 6342 6518 6525
subst 6496 6497 6347 6521 6526
spec 3794 6342 3801
subst 6346 6493 6347 6527 6528
subst 6346 6347 6340 6491 6529
* 1813 458
* 1813 758
= 6532 3792
= 758 0
+ 3395 0
+ 3400 8
= 6536 0
+ 0 3394
+ 418 6538
spec 6360 3394 6361
+ 3394 0
+ 418 6541
+ 3399 8
+ 349 6543
= 6544 2643
= 6543 0
+ 0 3393
+ 418 6547
spec 6360 3393 6361
+ 3393 0
+ 418 6550
+ 3398 8
+ 349 6552
= 6553 2643
= 6552 0
+ 0 3392
+ 2532 6556
spec 6391 3392 6392
+ 3392 0
+ 2532 6559
+ 3397 8
+ 993 6561
= 6562 2702
= 6561 0
+ 0 2568
+ 993 6565
spec 3435 2568 6412
+ 2568 0
+ 993 6568
+ 2592 8
+ 2591 6570
= 6571 2810
= 6570 0
+ 0 452
+ 452 6574
spec 6434 452 6435
+ 452 4153
+ 543 8
+ 543 6578
= 6579 2933
spec 3892 0 3893
refl 6577
law 6582
subst 6580 4153 6574 6581 6583
spec 3591 0 3592
subst 6573 6577 6575 6584 6585
subst 6573 6575 6565 6576 6586
refl 6569
law 6588
subst 6572 6568 6565 6587 6589
spec 3601 0 3607
subst 6564 6569 6566 6590 6591
subst 6564 6566 6556 6567 6592
refl 6560
law 6594
subst 6563 6559 6556 6593 6595
spec 3616 0 3622
subst 6555 6560 6557 6596 6597
subst 6555 6557 6547 6558 6598
refl 6551
law 6600
subst 6554 6550 6547 6599 6601
spec 3631 0 3632
subst 6546 6551 6548 6602 6603
subst 6546 6548 6538 6549 6604
refl 6542
law 6606
subst 6545 6541 6538 6605 6607
spec 3640 0 3641
subst 6537 6542 6539 6608 6609
subst 6537 6539 6342 6540 6610
= 758 16
refl 458
law 6613
subst 6612 457 3395 4030 6614
subst 6534 6535 6342 6611 6615
refl 6531
law 6617
subst 6533 458 6342 6616 6618
* 0 758
= 2526 6620
subst 6621 230 1813 1833 6336
subst 2527 6531 6343 6619 6622
subst 2527 6343 6340 6530 6623
subst 6341 2525 6340 6624 6336
+ 0 0
+ 6626 2578
+ 8 8
+ 6628 0
+ 8 11
= 6629 6630
spec 25 0 6488
spec 6631 2578 6632
+ 6626 2499
+ 6628 2522
= 6635 6629
refl 6634
law 6637
subst 6636 2499 2578 4040 6638
= 2523 4044
= 2506 0
* 1813 8
= 6642 0
+ 3716 3716
= 6644 0
+ 0 61
+ 8 3716
= 6647 11
refl 6646
law 6649
subst 6648 61 0 6511 6650
+ 0 3716
= 6644 6652
refl 3793
law 6654
subst 6653 61 0 6511 6655
subst 6645 6646 6626 6651 6656
spec 3794 0 3801
subst 6643 3793 6626 6657 6658
= 2506 70
refl 460
law 6661
subst 6660 230 1813 1833 6662
subst 6641 3792 6626 6659 6663
refl 2503
law 6665
subst 6640 460 6626 6664 6666
subst 2524 6634 6627 6639 6667
subst 2524 6627 6340 6633 6668
subst 2524 6340 2525 6625 6669
subst 2524 2525 2504 6338 6670
mp 2505 2521 6671
intro 6672
= 541 0
* 107 273
+ 340 446
+ 349 6676
+ 341 6677
+ 6675 6678
+ 231 6679
= 0 1852
= 1852 0
+ 6680 1
add0 6680
law 6684
= 1852 2
+ 6675 6677
+ 231 341
+ 6687 6688
* 122 271
+ 446 536
+ 452 6691
+ 6690 6692
+ 341 340
+ 6693 6694
= 6695 0
+ 231 6678
+ 6675 6697
+ 6690 2636
+ 6690 0
+ 341 6700
= 6699 6701
* 215 764
+ 6703 11
+ 6703 0
+ 8 6705
= 6704 6706
all 6707
spec 37 6675 617
spec 6708 231 6709
spec 6702 6678 6710
+ 6677 6688
+ 6675 6712
+ 6692 6694
+ 6690 6714
= 6715 6700
= 6714 0
+ 341 6676
+ 231 6718
+ 349 6719
+ 340 6691
+ 341 6721
+ 452 6722
= 6723 0
+ 349 6718
+ 231 6725
+ 452 6721
+ 341 6727
= 6728 2636
+ 452 2705
+ 340 4153
= 6730 6731
all 6434
spec 37 349 617
spec 6733 341 6734
spec 6732 6676 6735
refl 6726
law 6737
subst 6729 6725 6678 6736 6738
+ 452 2636
+ 341 4153
= 6740 6741
spec 6733 231 6734
spec 6742 6718 6743
subst 6724 6726 6697 6739 6744
+ 6676 6688
+ 349 6746
+ 6691 6694
+ 452 6748
= 6749 4153
= 6748 0
+ 231 4779
+ 340 6752
+ 341 4784
+ 446 6754
= 6755 0
+ 340 4779
+ 231 6757
+ 446 4784
+ 341 6759
= 6760 2636
spec 4693 446 4694
refl 6758
law 6763
subst 6761 6757 6718 6762 6764
spec 4711 4779 4712
subst 6756 6758 6719 6765 6766
+ 446 6688
+ 340 6768
+ 536 6694
+ 446 6770
= 6771 2709
= 6770 0
+ 231 984
+ 341 4842
= 6775 2636
refl 6774
law 6777
subst 6776 984 4779 4845 6778
spec 4861 341 4862
subst 6773 6774 6752 6779 6780
refl 6769
law 6782
subst 6772 6768 6752 6781 6783
+ 6691 0
+ 446 2816
= 6785 6786
spec 3274 446 3275
spec 6787 6688 6788
subst 6751 6769 6753 6784 6789
subst 6751 6753 6719 6767 6790
refl 6747
law 6792
subst 6750 6746 6719 6791 6793
+ 6692 0
+ 452 6785
= 6795 6796
+ 6578 0
= 6798 6432
all 6799
spec 26 349 617
spec 6800 6676 6801
spec 6797 6688 6802
subst 6717 6747 6720 6794 6803
subst 6717 6720 6697 6745 6804
refl 6713
law 6806
subst 6716 6712 6697 6805 6807
+ 6693 0
+ 6690 6795
= 6809 6810
+ 6703 8
+ 6812 0
= 6813 6704
all 6814
spec 26 6675 617
spec 6815 6677 6816
spec 6811 6688 6817
subst 6696 6713 6698 6808 6818
subst 6696 6698 6680 6711 6819
+ 6687 412
+ 6693 342
= 6822 6809
= 2705 4913
spec 18 341 617
spec 6824 231 6825
refl 6821
law 6827
subst 6823 412 6688 6826 6828
+ 0 342
= 541 6830
= 540 0
+ 6675 349
+ 6676 6833
+ 6690 452
+ 6691 6835
= 6836 0
+ 349 446
+ 6675 6838
+ 340 6839
+ 452 536
+ 6690 6841
+ 446 6842
= 6843 0
+ 340 6838
+ 6675 6845
+ 446 6841
+ 6690 6847
= 6848 6700
+ 446 4153
+ 452 2709
= 6850 6851
spec 2819 349 2820
spec 6852 446 6853
refl 6846
law 6855
subst 6849 6845 6677 6854 6856
+ 446 6700
+ 6690 2709
= 6858 6859
spec 2819 6675 2820
spec 6860 6838 6861
subst 6844 6846 6687 6857 6862
+ 446 6833
+ 340 6864
+ 536 6835
+ 446 6866
= 6867 2709
= 6866 0
+ 446 349
+ 6675 6870
+ 536 452
+ 6690 6872
= 6873 6700
spec 3161 349 3162
refl 6871
law 6876
subst 6874 6870 6838 6875 6877
+ 536 6700
+ 6690 2816
= 6879 6880
spec 3174 6675 3175
spec 6881 349 6882
subst 6869 6871 6839 6878 6883
refl 6865
law 6885
subst 6868 6864 6839 6884 6886
spec 6787 6833 6788
subst 6837 6865 6840 6887 6888
subst 6837 6840 6687 6863 6889
+ 6676 448
+ 6691 539
= 6892 6785
= 539 0
+ 349 6675
= 4153 6574
spec 18 349 617
spec 6896 6675 6897
+ 349 319
+ 452 538
= 6900 4153
spec 4003 107 4004
refl 6899
law 6903
subst 6901 319 6675 6902 6904
+ 0 538
= 539 6906
spec 3994 122 3995
refl 448
law 6909
subst 6907 334 349 6908 6910
subst 6894 6899 6895 6905 6911
subst 6894 6895 6833 6898 6912
refl 6891
law 6914
subst 6893 448 6833 6913 6915
+ 0 539
= 540 6917
spec 3161 340 3162
refl 449
law 6920
subst 6918 447 6676 6919 6921
subst 6832 6891 6834 6916 6922
subst 6832 6834 6687 6890 6923
subst 6831 449 6687 6924 6333
subst 6674 6821 6689 6829 6925
subst 6674 6689 6680 6820 6926
refl 451
law 6928
subst 6686 450 6680 6927 6929
subst 6682 6683 6680 6685 6930
subst 6681 451 6680 6931 6929
subst 6674 6680 451 6932 6927
subst 6674 451 458 617 6933
mp 2502 6673 6934
intro 6935
+ 272 0
= 6937 1850
+ 1856 261
+ 2522 6939
= 2528 6940
imp 6938 6941
imp 644 6942
imp 335 6943
imp 1844 6944
+ 1379 0
+ 1724 8
= 6946 6947
* 230 770
* 230 1095
+ 1877 293
+ 6950 6951
= 6949 6952
imp 6948 6953
imp 202 6954
imp 436 6955
imp 1865 6956
all 6957
+ 1004 0
+ 1875 8
= 6959 6960
+ 988 1395
+ 1010 6962
+ 6963 691
* 230 6964
+ 1104 1564
+ 1018 6966
+ 6967 698
* 230 6968
* 531 531
+ 1908 6970
+ 6971 293
+ 6969 6972
= 6965 6973
imp 6961 6974
imp 202 6975
imp 688 6976
imp 1886 6977
all 6978
all 6979
+ 1032 0
= 6981 1892
+ 1122 1590
+ 6983 233
* 230 6984
+ 1129 1587
+ 6986 244
* 230 6987
+ 1937 359
+ 6989 293
+ 6988 6990
= 6985 6991
imp 6982 6992
imp 202 6993
imp 336 6994
imp 1920 6995
all 6996
all 6997
all 6998
= 1963 1
+ 1148 20
+ 7001 0
= 7002 338
+ 1149 341
+ 343 1414
+ 7004 7005
+ 7006 233
* 230 7007
* 122 1148
+ 7009 1963
+ 1409 141
+ 7010 7011
+ 7012 244
* 230 7013
* 1600 1600
+ 7015 359
+ 7016 293
+ 7014 7017
= 7008 7018
imp 7003 7019
imp 202 7020
imp 336 7021
imp 7000 7022
all 7023
all 7024
all 7025
all 7026
spec 372 273 617
spec 7027 215 7028
spec 6999 122 7029
spec 6980 107 7030
spec 6958 20 7031
spec 6945 8 7032
mp 436 7033 617
mp 437 7034 617
mp 441 7035 617
mp 445 7036 617
mp 2501 6936 7037
intro 7038
mp 437 617 617
intro 7040
intro 7041
mp 439 617 7042
intro 7043
dne 7044
mp 437 7039 7045
intro 7046
mp 436 617 617
intro 7048
intro 7049
mp 439 617 7050
intro 7051
dne 7052
mp 436 7047 7053
intro 7054
mp 440 7055 617
intro 7056
intro 7057
intro 7058
intro 7059
gen 7060
gen 7061
gen 7062
gen 7063
gen 7064
gen 7065
gen 7066
mp 476 2497 7067
intro 7068
imp 578 89
all 7070
imp 7071 89
imp 459 89
all 7073
imp 7074 89
= 458 450
imp 7076 89
all 7077
s 450
+ 7079 0
= 7080 457
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
s 541
+ 7086 0
= 7087 8
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
= 11 541
imp 7093 89
all 7094
imp 7095 89
imp 7092 7096
spec 383 347 617
spec 7097 354 7098
s 2498
+ 7100 0
= 7101 2498
imp 7102 89
all 7103
imp 7104 89
spec 167 348 617
+ 2499 0
= 7107 2498
imp 7108 89
all 7109
imp 7110 89
= 7101 2499
imp 7112 89
all 7113
imp 7114 89
s 2528
+ 7116 0
= 7117 2522
imp 7118 89
all 7119
imp 7120 89
+ 2522 0
= 7122 8
imp 7123 89
all 7124
imp 7125 89
= 7117 8
imp 7127 89
all 7128
imp 7129 89
imp 7126 7130
imp 7121 7131
s 6949
+ 7133 0
= 7134 20
imp 7135 89
all 7136
imp 7137 89
= 7134 8
imp 7139 89
all 7140
imp 7141 89
imp 103 7142
imp 7138 7143
all 7144
s 348
spec 120 7146 617
spec 7145 355 7147
spec 7132 348 7148
* 450 230
s 7150
+ 7151 0
= 7152 2499
imp 7153 89
all 7154
imp 7155 89
= 7101 7151
imp 7157 89
all 7158
imp 7159 89
* 541 230
s 7161
= 7117 7162
imp 7163 89
all 7164
imp 7165 89
+ 7162 0
= 7167 8
imp 7168 89
all 7169
imp 7170 89
imp 7171 7130
imp 7166 7172
* 347 230
s 7174
spec 7145 7175 7147
spec 7173 355 7176
= 7146 7175
= 7100 0
imp 7179 7130
spec 105 7146 617
spec 7180 7175 7181
* 20 215
+ 340 340
+ 341 7184
+ 341 7185
+ 418 7186
+ 418 7187
+ 231 7188
+ 231 7189
+ 7183 7190
+ 7183 7191
+ 232 7192
+ 232 7193
+ 57 7194
= 0 7151
= 7151 0
+ 7194 57
+ 446 446
+ 340 7199
+ 340 7200
+ 349 7201
+ 349 7202
+ 341 7203
+ 341 7204
+ 6675 7205
+ 6675 7206
+ 231 7207
+ 231 7208
+ 7209 57
= 7210 0
+ 57 7193
+ 232 7212
+ 231 391
+ 57 2629
= 7214 7215
+ 8 2636
= 3342 7217
all 7218
spec 37 232 617
spec 7219 57 7220
spec 7216 7193 7221
+ 7193 57
+ 232 7223
+ 7208 57
+ 231 7225
= 7226 2629
= 7225 0
+ 57 7192
+ 232 7229
spec 7216 7192 7221
+ 7192 57
+ 232 7232
+ 7207 57
+ 231 7234
= 7235 2629
= 7234 0
+ 57 7191
+ 7183 7238
+ 6675 391
+ 6675 0
+ 57 7241
= 7240 7242
+ 6690 11
+ 8 6700
= 7244 7245
all 7246
spec 37 7183 617
spec 7247 57 7248
spec 7243 7191 7249
+ 7191 57
+ 7183 7251
+ 7206 57
+ 6675 7253
= 7254 7241
= 7253 0
+ 57 7190
+ 7183 7257
spec 7243 7190 7249
+ 7190 57
+ 7183 7260
+ 7205 57
+ 6675 7262
= 7263 7241
= 7262 0
+ 57 7189
+ 231 7266
+ 341 391
+ 57 2636
= 7268 7269
spec 4089 57 4090
spec 7270 7189 7271
+ 7189 57
+ 231 7273
+ 7204 57
+ 341 7275
= 7276 2636
= 7275 0
+ 57 7188
+ 231 7279
spec 7270 7188 7271
+ 7188 57
+ 231 7282
+ 7203 57
+ 341 7284
= 7285 2636
= 7284 0
+ 57 7187
+ 418 7288
+ 349 391
+ 57 2643
= 7290 7291
spec 4156 57 4157
spec 7292 7187 7293
+ 7187 57
+ 418 7295
+ 7202 57
+ 349 7297
= 7298 2643
= 7297 0
+ 57 7186
+ 418 7301
spec 7292 7186 7293
+ 7186 57
+ 418 7304
+ 7201 57
+ 349 7306
= 7307 2643
= 7306 0
+ 57 7185
+ 341 7310
+ 340 391
+ 57 2705
= 7312 7313
spec 2712 57 2713
spec 7314 7185 7315
+ 7185 57
+ 341 7317
+ 7200 57
+ 340 7319
= 7320 2705
= 7319 0
+ 57 7184
+ 341 7323
spec 7314 7184 7315
+ 7184 57
+ 341 7326
+ 7199 57
+ 340 7328
= 7329 2705
= 7328 0
+ 57 340
+ 340 7332
+ 446 391
+ 57 2709
= 7334 7335
spec 2819 57 2820
spec 7336 340 7337
+ 340 57
+ 340 7339
+ 446 57
+ 446 7341
= 7342 2709
+ 0 446
= 2709 7344
spec 18 340 617
spec 7345 57 7346
refl 7340
law 7348
subst 7343 7339 7332 7347 7349
+ 7199 0
+ 446 2709
= 7351 7352
spec 3274 340 3275
spec 7353 57 7354
subst 7331 7340 7333 7350 7355
subst 7331 7333 7323 7338 7356
refl 7327
law 7358
subst 7330 7326 7323 7357 7359
+ 7200 0
+ 340 7351
= 7361 7362
spec 3289 7184 3290
spec 7363 57 7364
subst 7322 7327 7324 7360 7365
subst 7322 7324 7310 7325 7366
refl 7318
law 7368
subst 7321 7317 7310 7367 7369
+ 7201 0
+ 340 7361
= 7371 7372
spec 3289 7185 3290
spec 7373 57 7374
subst 7309 7318 7311 7370 7375
subst 7309 7311 7301 7316 7376
refl 7305
law 7378
subst 7308 7304 7301 7377 7379
+ 7202 0
+ 349 7371
= 7381 7382
spec 3305 7186 3306
spec 7383 57 7384
subst 7300 7305 7302 7380 7385
subst 7300 7302 7288 7303 7386
refl 7296
law 7388
subst 7299 7295 7288 7387 7389
+ 7203 0
+ 349 7381
= 7391 7392
spec 3305 7187 3306
spec 7393 57 7394
subst 7287 7296 7289 7390 7395
subst 7287 7289 7279 7294 7396
refl 7283
law 7398
subst 7286 7282 7279 7397 7399
+ 7204 0
+ 341 7391
= 7401 7402
spec 3329 7188 3330
spec 7403 57 7404
subst 7278 7283 7280 7400 7405
subst 7278 7280 7266 7281 7406
refl 7274
law 7408
subst 7277 7273 7266 7407 7409
+ 7205 0
+ 341 7401
= 7411 7412
spec 3329 7189 3330
spec 7413 57 7414
subst 7265 7274 7267 7410 7415
subst 7265 7267 7257 7272 7416
refl 7261
law 7418
subst 7264 7260 7257 7417 7419
+ 7206 0
+ 6675 7411
= 7421 7422
+ 6690 8
+ 7424 0
= 7425 7244
all 7426
spec 26 7183 617
spec 7427 7190 7428
spec 7423 57 7429
subst 7256 7261 7258 7420 7430
subst 7256 7258 7238 7259 7431
refl 7252
law 7433
subst 7255 7251 7238 7432 7434
+ 7207 0
+ 6675 7421
= 7436 7437
spec 7427 7191 7428
spec 7438 57 7439
subst 7237 7252 7239 7435 7440
subst 7237 7239 7229 7250 7441
refl 7233
law 7443
subst 7236 7232 7229 7442 7444
+ 7208 0
+ 231 7436
= 7446 7447
spec 3344 7192 3345
spec 7448 57 7449
subst 7228 7233 7230 7445 7450
subst 7228 7230 7212 7231 7451
refl 7224
law 7453
subst 7227 7223 7212 7452 7454
+ 7209 0
+ 231 7446
= 7456 7457
spec 3344 7193 3345
spec 7458 57 7459
subst 7211 7224 7213 7455 7460
subst 7211 7213 7195 7222 7461
s 7194
= 0 7210
+ 7194 1
s 7465
+ 7209 1
s 7467
= 7468 179
add0 7194
law 7470
refl 7466
law 7472
subst 7469 7465 7194 7471 7473
addS 7194 1
law 7475
subst 7211 7466 7463 7474 7476
refl 7198
law 7478
subst 7464 7198 7463 7477 7479
= 7151 179
= 7150 0
+ 418 6694
+ 231 7483
+ 7183 7484
+ 232 7485
* 7486 1813
* 6680 1813
= 7488 0
+ 232 232
+ 7490 7192
+ 231 231
+ 7492 0
+ 231 2629
= 7493 7494
spec 3344 232 3345
spec 7495 7192 7496
* 232 1813
* 7485 1813
+ 7498 7499
* 231 1813
* 6679 1813
+ 7501 7502
= 7503 0
+ 7490 7499
+ 7492 7502
= 7506 7493
= 7502 0
+ 7183 7183
+ 7509 7190
+ 6675 6675
+ 7511 0
+ 6675 7241
= 7512 7513
spec 7427 7183 7428
spec 7514 7190 7515
* 7183 1813
* 7484 1813
+ 7517 7518
* 6675 1813
* 6678 1813
+ 7520 7521
= 7522 0
+ 7509 7518
+ 7511 7521
= 7525 7512
= 7521 0
+ 7492 7188
+ 341 341
+ 7529 0
+ 341 2636
= 7530 7531
spec 3329 231 3330
spec 7532 7188 7533
* 7483 1813
+ 7501 7535
* 341 1813
* 6677 1813
+ 7537 7538
= 7539 0
+ 7492 7535
+ 7529 7538
= 7542 7530
= 7538 0
+ 3809 7186
+ 3811 0
+ 349 2643
= 7546 7547
spec 3305 418 3306
spec 7548 7186 7549
* 418 1813
* 6694 1813
+ 7551 7552
* 349 1813
* 6676 1813
+ 7554 7555
= 7556 0
+ 3809 7552
+ 3811 7555
= 7559 7546
= 7555 0
+ 7529 7184
+ 7184 0
+ 340 2705
= 7563 7564
spec 3289 341 3290
spec 7565 7184 7566
* 340 1813
+ 7537 7568
* 446 1813
+ 7568 7570
= 7571 0
+ 7529 7568
+ 7184 7570
= 7574 7563
= 7570 0
* 340 57
+ 7577 7577
* 446 57
+ 7579 7579
= 7580 0
+ 340 7577
+ 446 7579
= 7583 2709
spec 59 340 617
refl 7582
law 7586
subst 7584 7577 340 7585 7587
+ 0 7579
= 7580 7589
refl 7578
law 7591
subst 7590 7577 340 7585 7592
subst 7581 7582 7184 7588 7593
* 446 391
* 446 0
+ 7579 7596
= 7595 7597
* 536 11
* 536 8
* 536 0
+ 7600 7601
= 7599 7602
all 7603
spec 80 340 617
spec 7604 57 7605
spec 7598 57 7606
subst 7576 7578 7184 7594 7607
refl 7573
law 7609
subst 7575 7568 7184 7608 7610
+ 0 7570
= 7571 7612
= 7568 0
* 341 57
+ 7615 7615
= 7578 0
+ 341 7615
= 7582 2705
spec 59 341 617
refl 7618
law 7621
subst 7619 7615 341 7620 7622
+ 0 7577
= 7578 7624
refl 7616
law 7626
subst 7625 7615 341 7620 7627
subst 7617 7618 7529 7623 7628
* 340 391
* 340 0
+ 7577 7631
= 7630 7632
* 446 11
* 446 8
+ 7635 7596
= 7634 7636
all 7637
spec 80 341 617
spec 7638 57 7639
spec 7633 57 7640
subst 7614 7616 7529 7629 7641
refl 7569
law 7643
subst 7613 7537 7529 7642 7644
subst 7572 7573 7562 7611 7645
* 6676 0
+ 7631 7596
= 7647 7648
* 3286 0
+ 7596 65
= 7650 7651
all 7652
spec 86 341 617
spec 7653 340 7654
spec 7649 1813 7655
subst 7561 7569 7562 7646 7656
subst 7561 7562 7186 7567 7657
refl 7558
law 7659
subst 7560 7552 7186 7658 7660
+ 0 7555
= 7556 7662
= 7554 0
* 418 57
+ 7665 7665
* 349 57
+ 7667 7667
= 7668 0
+ 418 7665
+ 349 7667
= 7671 2643
spec 59 418 617
refl 7670
law 7674
subst 7672 7665 418 7673 7675
+ 0 7667
= 7668 7677
refl 7666
law 7679
subst 7678 7665 418 7673 7680
subst 7669 7670 3809 7676 7681
* 349 391
* 349 0
+ 7667 7684
= 7683 7685
* 452 11
* 452 8
* 452 0
+ 7688 7689
= 7687 7690
all 7691
spec 80 418 617
spec 7692 57 7693
spec 7686 57 7694
subst 7664 7666 3809 7682 7695
refl 7553
law 7697
subst 7663 7551 3809 7696 7698
subst 7557 7558 7545 7661 7699
* 6677 0
+ 7684 7647
= 7701 7702
* 3301 0
+ 7689 65
= 7704 7705
all 7706
spec 86 418 617
spec 7707 6694 7708
spec 7703 1813 7709
subst 7544 7553 7545 7700 7710
subst 7544 7545 7188 7550 7711
refl 7541
law 7713
subst 7543 7535 7188 7712 7714
+ 0 7538
= 7539 7716
= 7537 0
* 231 57
+ 7719 7719
= 7616 0
+ 231 7719
= 7618 2636
spec 59 231 617
refl 7722
law 7725
subst 7723 7719 231 7724 7726
+ 0 7615
= 7616 7728
refl 7720
law 7730
subst 7729 7719 231 7724 7731
subst 7721 7722 7492 7727 7732
* 341 391
* 341 0
+ 7615 7735
= 7734 7736
* 340 11
* 340 8
+ 7739 7631
= 7738 7740
all 7741
spec 80 231 617
spec 7742 57 7743
spec 7737 57 7744
subst 7718 7720 7492 7733 7745
refl 7536
law 7747
subst 7717 7501 7492 7746 7748
subst 7540 7541 7528 7715 7749
* 6678 0
+ 7735 7701
= 7751 7752
* 3325 0
+ 7631 65
= 7754 7755
all 7756
spec 86 231 617
spec 7757 7483 7758
spec 7753 1813 7759
subst 7527 7536 7528 7750 7760
subst 7527 7528 7190 7534 7761
refl 7524
law 7763
subst 7526 7518 7190 7762 7764
+ 0 7521
= 7522 7766
= 7520 0
* 7183 57
+ 7769 7769
* 6675 57
+ 7771 7771
= 7772 0
+ 7183 7769
+ 6675 7771
= 7775 7241
spec 59 7183 617
refl 7774
law 7778
subst 7776 7769 7183 7777 7779
+ 0 7771
= 7772 7781
refl 7770
law 7783
subst 7782 7769 7183 7777 7784
subst 7773 7774 7509 7780 7785
* 6675 391
* 6675 0
+ 7771 7788
= 7787 7789
* 6690 11
* 6690 8
* 6690 0
+ 7792 7793
= 7791 7794
all 7795
spec 80 7183 617
spec 7796 57 7797
spec 7790 57 7798
subst 7768 7770 7509 7786 7799
refl 7519
law 7801
subst 7767 7517 7509 7800 7802
subst 7523 7524 7510 7765 7803
* 6679 0
+ 7788 7751
= 7805 7806
* 7424 0
+ 7793 65
= 7808 7809
all 7810
spec 86 7183 617
spec 7811 7484 7812
spec 7807 1813 7813
subst 7508 7519 7510 7804 7814
subst 7508 7510 7192 7516 7815
refl 7505
law 7817
subst 7507 7499 7192 7816 7818
+ 0 7502
= 7503 7820
= 7501 0
* 232 57
+ 7823 7823
= 7720 0
+ 232 7823
= 7722 2629
spec 59 232 617
refl 7826
law 7829
subst 7827 7823 232 7828 7830
+ 0 7719
= 7720 7832
refl 7824
law 7834
subst 7833 7823 232 7828 7835
subst 7825 7826 7490 7831 7836
* 231 391
* 231 0
+ 7719 7839
= 7838 7840
* 341 11
* 341 8
+ 7843 7735
= 7842 7844
all 7845
spec 80 232 617
spec 7846 57 7847
spec 7841 57 7848
subst 7822 7824 7490 7837 7849
refl 7500
law 7851
subst 7821 7498 7490 7850 7852
subst 7504 7505 7491 7819 7853
* 6680 0
+ 7839 7805
= 7855 7856
* 3340 0
+ 7735 65
= 7858 7859
all 7860
spec 86 232 617
spec 7861 7485 7862
spec 7857 1813 7863
subst 7489 7500 7491 7854 7864
subst 7489 7491 7194 7497 7865
* 7486 230
* 6680 230
= 7868 7855
refl 7867
law 7870
subst 7869 230 1813 1833 7871
* 0 230
= 7150 7873
= 450 0
+ 7183 7483
+ 232 231
+ 7876 7877
= 6689 0
+ 232 7484
+ 7183 7880
+ 6675 2629
+ 231 7241
= 7882 7883
spec 7247 232 7248
spec 7884 7484 7885
+ 7483 7877
+ 7183 7887
= 6713 7241
= 6712 0
+ 231 6694
+ 232 7891
+ 418 7892
= 6720 0
+ 418 7891
+ 232 7895
= 6726 2629
spec 5137 6694 5138
refl 7896
law 7899
subst 7897 7895 7484 7898 7900
spec 4152 7891 4158
subst 7894 7896 7880 7901 7902
+ 6694 7877
+ 418 7904
= 6747 2643
= 6746 0
+ 231 340
+ 232 7908
+ 341 7909
= 6753 0
+ 341 7908
+ 232 7912
= 6758 2629
+ 340 2636
+ 341 2705
= 7915 7916
spec 2712 231 2713
spec 7917 340 7918
refl 7913
law 7920
subst 7914 7912 7891 7919 7921
spec 4269 7908 4270
subst 7911 7913 7892 7922 7923
+ 340 7877
+ 341 7925
= 6769 2705
= 6768 0
+ 340 231
+ 232 7929
= 6774 2629
spec 7345 231 7346
refl 7930
law 7933
subst 7931 7929 7908 7932 7934
spec 4331 231 4332
subst 7928 7930 7909 7935 7936
refl 7926
law 7938
subst 7927 7925 7909 7937 7939
+ 6676 0
= 7941 4692
spec 3289 340 3290
spec 7942 7877 7943
subst 7907 7926 7910 7940 7944
subst 7907 7910 7892 7924 7945
refl 7905
law 7947
subst 7906 7904 7892 7946 7948
+ 6677 0
+ 349 7941
= 7950 7951
spec 3305 6694 3306
spec 7952 7877 7953
subst 7890 7905 7893 7949 7954
subst 7890 7893 7880 7903 7955
refl 7888
law 7957
subst 7889 7887 7880 7956 7958
+ 6687 0
+ 6675 7950
= 7960 7961
spec 7427 7483 7428
spec 7962 7877 7963
subst 7879 7888 7881 7959 7964
subst 7879 7881 7486 7886 7965
+ 7876 233
= 6821 7960
+ 0 341
= 2636 7969
spec 18 231 617
spec 7970 232 7971
refl 7967
law 7973
subst 7968 233 7877 7972 7974
+ 0 412
= 450 7976
= 449 0
+ 7183 418
+ 6694 7979
= 6834 0
+ 418 340
+ 7183 7982
+ 341 7983
= 6840 0
+ 341 7982
+ 7183 7986
= 6846 7241
spec 2726 340 2727
refl 7987
law 7990
subst 7988 7986 7483 7989 7991
+ 340 7241
+ 6675 2705
= 7993 7994
spec 2712 7183 2713
spec 7995 7982 7996
subst 7985 7987 7876 7992 7997
+ 340 7979
+ 341 7999
= 6865 2705
= 6864 0
+ 340 418
+ 7183 8003
= 6871 7241
spec 7345 418 7346
refl 8004
law 8007
subst 8005 8003 7982 8006 8008
+ 446 7241
+ 6675 2709
= 8010 8011
spec 2819 7183 2820
spec 8012 418 8013
subst 8002 8004 7983 8009 8014
refl 8000
law 8016
subst 8001 7999 7983 8015 8017
spec 7942 7979 7943
subst 7981 8000 7984 8018 8019
subst 7981 7984 7876 7998 8020
+ 6694 345
= 6891 7941
= 448 0
+ 418 7183
+ 0 349
= 2643 8026
spec 18 418 617
spec 8027 7183 8028
+ 418 344
= 6899 2643
spec 3994 20 3995
refl 8030
law 8033
subst 8031 344 7183 8032 8034
+ 0 319
= 448 8036
refl 345
law 8038
subst 8037 343 418 3925 8039
subst 8024 8030 8025 8035 8040
subst 8024 8025 7979 8029 8041
refl 8022
law 8043
subst 8023 345 7979 8042 8044
+ 0 448
= 449 8046
spec 7345 341 7346
refl 346
law 8049
subst 8047 342 6694 8048 8050
subst 7978 8022 7980 8045 8051
subst 7978 7980 7876 8021 8052
refl 347
law 8054
subst 7977 346 7876 8053 8055
subst 7875 7967 7878 7975 8056
subst 7875 7878 7486 7966 8057
refl 7174
law 8059
subst 7874 347 7486 8058 8060
subst 7482 7867 7487 7872 8061
subst 7482 7487 7194 7866 8062
refl 7175
law 8064
subst 7481 7174 7194 8063 8065
subst 7197 7463 7198 7480 8066
subst 7197 7198 7195 7462 8067
subst 7196 7175 7195 8068 8065
= 7100 179
= 2498 0
* 1813 7486
* 1813 6680
= 8073 0
+ 7486 7486
+ 6680 6680
= 8076 0
+ 7485 7486
+ 232 8078
+ 6679 6680
+ 231 8080
= 8081 2629
= 8080 0
+ 232 7191
+ 7183 8084
spec 7884 7191 7885
+ 7484 7486
+ 7183 8087
+ 6678 6680
+ 6675 8089
= 8090 7241
= 8089 0
+ 7183 7189
+ 232 8093
+ 231 8094
+ 6675 7204
+ 231 8096
+ 341 8097
= 8098 0
+ 231 8093
+ 232 8100
+ 341 8096
+ 231 8102
= 8103 2629
+ 341 7241
+ 6675 2636
= 8105 8106
spec 4089 7183 4090
spec 8107 7189 8108
refl 8101
law 8110
subst 8104 8100 7191 8109 8111
spec 4086 8093 4091
subst 8099 8101 8084 8112 8113
+ 7483 7486
+ 231 8115
+ 6677 6680
+ 341 8117
= 8118 2636
= 8117 0
+ 231 7187
+ 7183 8121
+ 232 8122
+ 418 8123
+ 341 7202
+ 6675 8125
+ 231 8126
+ 349 8127
= 8128 0
+ 418 8122
+ 232 8130
+ 349 8126
+ 231 8132
= 8133 2629
= 8132 0
+ 418 8121
+ 7183 8136
+ 349 8125
+ 6675 8138
= 8139 7241
spec 5137 7187 5138
refl 8137
law 8142
subst 8140 8136 7189 8141 8143
+ 349 7241
+ 6675 2643
= 8145 8146
spec 4156 7183 4157
spec 8147 8121 8148
subst 8135 8137 8093 8144 8149
refl 8131
law 8151
subst 8134 8130 8093 8150 8152
spec 4152 8122 4158
subst 8129 8131 8094 8153 8154
+ 6694 7486
+ 418 8156
+ 6676 6680
+ 349 8158
= 8159 2643
= 8158 0
+ 418 7185
+ 231 8162
+ 7183 8163
+ 232 8164
+ 341 8165
+ 349 7200
+ 341 8167
+ 6675 8168
+ 231 8169
+ 340 8170
= 8171 0
+ 341 8164
+ 232 8173
+ 340 8169
+ 231 8175
= 8176 2629
= 8175 0
+ 341 8163
+ 7183 8179
+ 340 8168
+ 6675 8181
= 8182 7241
= 8181 0
+ 341 8162
+ 231 8185
+ 340 8167
+ 341 8187
= 8188 2636
spec 2726 7185 2727
refl 8186
law 8191
subst 8189 8185 7187 8190 8192
spec 7917 8162 7918
subst 8184 8186 8121 8193 8194
refl 8180
law 8196
subst 8183 8179 8121 8195 8197
spec 7995 8163 7996
subst 8178 8180 8122 8198 8199
refl 8174
law 8201
subst 8177 8173 8122 8200 8202
spec 4269 8164 4270
subst 8172 8174 8123 8203 8204
+ 340 7486
+ 341 8206
+ 446 6680
+ 340 8208
= 8209 2705
= 8208 0
+ 340 7485
+ 232 8212
+ 446 6679
+ 231 8214
= 8215 2629
= 8214 0
+ 340 7484
+ 7183 8218
+ 446 6678
+ 6675 8220
= 8221 7241
= 8220 0
+ 340 7483
+ 231 8224
+ 446 6677
+ 341 8226
= 8227 2636
= 8226 0
+ 340 6694
+ 418 8230
+ 446 6676
+ 349 8232
= 8233 2643
spec 4693 340 4694
refl 8231
law 8236
subst 8234 8230 7185 8235 8237
spec 2847 6694 2848
subst 8229 8231 8162 8238 8239
refl 8225
law 8241
subst 8228 8224 8162 8240 8242
spec 4711 7483 4712
subst 8223 8225 8163 8243 8244
refl 8219
law 8246
subst 8222 8218 8163 8245 8247
spec 8012 7484 8013
subst 8217 8219 8164 8248 8249
refl 8213
law 8251
subst 8216 8212 8164 8250 8252
spec 4331 7485 4332
subst 8211 8213 8165 8253 8254
refl 8207
law 8256
subst 8210 8206 8165 8255 8257
spec 7942 7486 7943
subst 8161 8207 8166 8258 8259
subst 8161 8166 8123 8205 8260
refl 8157
law 8262
subst 8160 8156 8123 8261 8263
spec 7952 7486 7953
subst 8120 8157 8124 8264 8265
subst 8120 8124 8094 8155 8266
refl 8116
law 8268
subst 8119 8115 8094 8267 8269
+ 6678 0
+ 341 7950
= 8271 8272
spec 3329 7483 3330
spec 8273 7486 8274
subst 8092 8116 8095 8270 8275
subst 8092 8095 8084 8114 8276
refl 8088
law 8278
subst 8091 8087 8084 8277 8279
+ 6679 0
+ 6675 8271
= 8281 8282
spec 7427 7484 7428
spec 8283 7486 8284
subst 8083 8088 8085 8280 8285
subst 8083 8085 7193 8086 8286
refl 8079
law 8288
subst 8082 8078 7193 8287 8289
+ 6680 0
+ 231 8281
= 8291 8292
spec 3344 7485 3345
spec 8293 7486 8294
subst 8077 8079 7194 8290 8295
* 57 7486
+ 8297 8297
* 57 6680
+ 8299 8299
= 8300 0
+ 7486 8297
+ 6680 8299
= 8303 8291
= 8299 0
* 57 232
* 57 7485
+ 8306 8307
* 57 231
* 57 6679
+ 8309 8310
= 8311 0
+ 232 8307
+ 231 8310
= 8314 2629
= 8310 0
* 57 7183
* 57 7484
+ 8317 8318
* 57 6675
* 57 6678
+ 8320 8321
= 8322 0
+ 7183 8318
+ 6675 8321
= 8325 7241
= 8321 0
* 57 7483
+ 8309 8328
* 57 341
* 57 6677
+ 8330 8331
= 8332 0
+ 231 8328
+ 341 8331
= 8335 2636
= 8331 0
* 57 6694
+ 3653 8338
* 57 6676
+ 3656 8340
= 8341 0
+ 418 8338
+ 349 8340
= 8344 2643
= 8340 0
* 57 340
+ 8330 8347
* 57 446
+ 8347 8349
= 8350 0
+ 341 8347
+ 340 8349
= 8353 2705
spec 62 340 617
refl 8352
law 8356
subst 8354 8347 340 8355 8357
+ 0 8349
= 8350 8359
spec 62 341 617
refl 8348
law 8362
subst 8360 8330 341 8361 8363
subst 8351 8352 6694 8358 8364
* 57 2705
+ 8347 61
= 8366 8367
spec 3719 341 3720
spec 8368 340 8369
subst 8346 8348 6694 8365 8370
refl 8343
law 8372
subst 8345 8338 6694 8371 8373
+ 0 8340
= 8341 8375
refl 8339
law 8377
subst 8376 3653 418 3761 8378
subst 8342 8343 7483 8374 8379
spec 3768 6694 3769
subst 8337 8339 7483 8380 8381
refl 8334
law 8383
subst 8336 8328 7483 8382 8384
+ 0 8331
= 8332 8386
spec 62 231 617
refl 8329
law 8389
subst 8387 8309 231 8388 8390
subst 8333 8334 7484 8385 8391
* 57 2636
+ 8330 61
= 8393 8394
spec 3719 231 3720
spec 8395 7483 8396
subst 8327 8329 7484 8392 8397
refl 8324
law 8399
subst 8326 8318 7484 8398 8400
+ 0 8321
= 8322 8402
spec 62 7183 617
refl 8319
law 8405
subst 8403 8317 7183 8404 8406
subst 8323 8324 7485 8401 8407
* 57 7241
+ 8320 61
= 8409 8410
spec 3719 7183 3720
spec 8411 7484 8412
subst 8316 8319 7485 8408 8413
refl 8313
law 8415
subst 8315 8307 7485 8414 8416
+ 0 8310
= 8311 8418
spec 62 232 617
refl 8308
law 8421
subst 8419 8306 232 8420 8422
subst 8312 8313 7486 8417 8423
* 57 2629
+ 8309 61
= 8425 8426
spec 3719 232 3720
spec 8427 7485 8428
subst 8305 8308 7486 8424 8429
refl 8302
law 8431
subst 8304 8297 7486 8430 8432
+ 0 8299
= 8300 8434
refl 8298
law 8436
subst 8435 8297 7486 8430 8437
subst 8301 8302 8075 8433 8438
spec 3794 7486 3801
subst 8074 8298 8075 8439 8440
subst 8074 8075 7194 8296 8441
* 1813 347
* 1813 450
= 8444 3792
refl 8443
law 8446
subst 8445 347 7486 8058 8447
* 0 450
= 2498 8449
refl 348
law 8451
subst 8450 230 1813 1833 8452
subst 8071 8443 8072 8448 8453
subst 8071 8072 7194 8442 8454
refl 7146
law 8456
subst 8070 348 7194 8455 8457
subst 7179 7463 7198 7480 8458
subst 7179 7198 7195 7462 8459
subst 7179 7195 7175 8069 8460
mp 7178 7182 8461
mp 7160 7177 8462
* 457 230
+ 8464 0
= 8465 2499
imp 8466 89
all 8467
imp 8468 89
= 7152 8464
imp 8470 89
all 8471
imp 8472 89
* 549 230
= 7167 8474
imp 8475 89
all 8476
imp 8477 89
+ 8474 0
= 8479 8
imp 8480 89
all 8481
imp 8482 89
imp 8483 7171
imp 8478 8484
* 770 230
s 8486
+ 8487 0
= 8488 20
imp 8489 89
all 8490
imp 8491 89
= 8488 8
imp 8493 89
all 8494
imp 8495 89
imp 103 8496
imp 8492 8497
all 8498
* 354 230
spec 120 7175 617
spec 8499 8500 8501
spec 8485 355 8502
+ 230 0
= 8504 230
imp 8505 89
all 8506
imp 8507 89
= 391 230
imp 8509 89
all 8510
imp 8511 89
= 7087 549
imp 8513 89
all 8514
imp 8515 89
= 8504 8
imp 8517 89
all 8518
imp 8519 89
* 549 8
= 7167 8521
imp 8522 89
all 8523
imp 8524 89
imp 8520 8525
imp 8512 8526
imp 8516 8527
s 770
+ 8529 0
= 8530 1095
imp 8531 89
all 8532
imp 8533 89
* 770 20
s 8535
+ 8536 0
* 1095 8
= 8537 8538
imp 8539 89
all 8540
imp 8541 89
imp 103 8542
imp 395 8543
imp 8534 8544
all 8545
s 1112
+ 8547 0
= 8548 107
imp 8549 89
all 8550
imp 8551 89
* 1112 20
s 8553
+ 8554 0
= 8555 143
imp 8556 89
all 8557
imp 8558 89
imp 103 8559
imp 395 8560
imp 8552 8561
all 8562
all 8563
spec 407 347 617
spec 8564 354 8565
spec 8546 230 8566
spec 8528 230 8567
mp 7084 8568 617
= 1813 230
spec 8510 57 617
= 0 230
refl 230
law 8573
subst 8572 230 1813 1833 8574
mp 8570 8571 8575
intro 8576
mp 8512 8569 8577
spec 92 230 617
mp 8508 8578 8579
mp 8473 8503 8580
= 8500 355
= 8464 0
imp 8583 8483
spec 105 8500 617
spec 8584 355 8585
* 20 122
+ 349 3811
+ 349 8588
+ 2532 8589
+ 2532 8590
+ 8587 8591
+ 8587 8592
+ 242 8593
+ 242 8594
+ 242 8595
+ 242 8596
= 0 2499
= 2499 0
+ 2532 3811
+ 8587 8600
+ 242 8601
+ 242 8602
* 1813 8603
= 3396 0
+ 8603 8603
= 3403 0
+ 8602 8603
+ 242 8608
+ 418 0
= 3407 8610
= 3406 0
+ 8601 8603
+ 242 8613
= 3413 8610
= 3412 0
+ 242 8592
+ 242 8617
+ 8587 8618
= 3420 0
+ 8587 8617
+ 242 8621
= 3426 8610
+ 2532 8610
+ 2532 0
+ 418 8625
= 8624 8626
all 6391
spec 37 8587 617
spec 8628 242 8629
spec 8627 8592 8630
refl 8622
law 8632
subst 8623 8621 8594 8631 8633
spec 8627 8617 8630
subst 8620 8622 8595 8634 8635
+ 8600 8603
+ 8587 8637
= 3446 8625
= 3445 0
+ 8587 8590
+ 242 8641
+ 242 8642
+ 2532 8643
= 3454 0
+ 2532 8642
+ 242 8646
= 3461 8610
= 3460 0
+ 2532 8641
+ 242 8650
= 3467 8610
+ 993 8625
+ 2532 2702
= 8653 8654
spec 3436 8587 3437
spec 8655 8590 8656
refl 8651
law 8658
subst 8652 8650 8592 8657 8659
+ 993 8610
+ 418 2702
= 8661 8662
spec 3436 242 3437
spec 8663 8641 8664
subst 8649 8651 8617 8660 8665
refl 8647
law 8667
subst 8648 8646 8617 8666 8668
spec 8663 8642 8664
subst 8645 8647 8618 8669 8670
+ 3811 8603
+ 2532 8672
= 3498 2702
= 3497 0
+ 2532 8588
+ 8587 8676
+ 242 8677
+ 242 8678
+ 349 8679
= 3507 0
+ 349 8678
+ 242 8682
= 3515 8610
= 3514 0
+ 349 8677
+ 242 8686
= 3521 8610
= 3520 0
+ 349 8676
+ 8587 8690
= 3527 8625
+ 452 2702
+ 993 4153
= 8693 8694
spec 6733 2532 6734
spec 8695 8588 8696
refl 8691
law 8698
subst 8692 8690 8590 8697 8699
+ 452 8625
+ 2532 4153
= 8701 8702
spec 6733 8587 6734
spec 8703 8676 8704
subst 8689 8691 8641 8700 8705
refl 8687
law 8707
subst 8688 8686 8641 8706 8708
+ 452 8610
+ 418 4153
= 8710 8711
spec 6733 242 6734
spec 8712 8677 8713
subst 8685 8687 8642 8709 8714
refl 8683
law 8716
subst 8684 8682 8642 8715 8717
spec 8712 8678 8713
subst 8681 8683 8643 8718 8719
+ 349 8603
+ 349 8721
= 3548 4153
= 3547 0
+ 349 8602
+ 242 8725
= 3554 8610
= 3553 0
+ 349 8601
+ 242 8729
= 3560 8610
= 3559 0
+ 349 8600
+ 8587 8733
= 3566 8625
spec 8695 3811 8696
refl 8734
law 8737
subst 8735 8733 8676 8736 8738
spec 8703 8600 8704
subst 8732 8734 8677 8739 8740
refl 8730
law 8742
subst 8731 8729 8677 8741 8743
spec 8712 8601 8713
subst 8728 8730 8678 8744 8745
refl 8726
law 8747
subst 8727 8725 8678 8746 8748
spec 8712 8602 8713
subst 8724 8726 8679 8749 8750
refl 8722
law 8752
subst 8723 8721 8679 8751 8753
= 6568 6577
spec 6800 349 6801
spec 8755 8603 8756
subst 8675 8722 8680 8754 8757
subst 8675 8680 8643 8720 8758
refl 8673
law 8760
subst 8674 8672 8643 8759 8761
= 6559 6569
spec 3620 3811 3621
spec 8763 8603 8764
subst 8640 8673 8644 8762 8765
subst 8640 8644 8618 8671 8766
refl 8638
law 8768
subst 8639 8637 8618 8767 8769
= 6550 6560
+ 993 8
+ 8772 0
= 8773 6389
all 8774
spec 26 8587 617
spec 8775 8600 8776
spec 8771 8603 8777
subst 8616 8638 8619 8770 8778
subst 8616 8619 8595 8636 8779
refl 8614
law 8781
subst 8615 8613 8595 8780 8782
= 6541 6551
+ 349 8
+ 8785 0
= 8786 6358
all 8787
spec 26 242 617
spec 8788 8601 8789
spec 8784 8603 8790
subst 8612 8614 8596 8783 8791
refl 8609
law 8793
subst 8611 8608 8596 8792 8794
= 6535 6542
spec 8788 8602 8789
spec 8796 8603 8797
subst 8607 8609 8597 8795 8798
* 57 8603
+ 8800 8800
= 3645 0
+ 8603 8800
= 3649 6535
= 3644 0
* 57 242
* 57 8602
+ 8806 8807
= 3655 0
+ 242 8807
= 3660 8610
= 3654 0
* 57 8601
+ 8806 8813
= 3665 0
+ 242 8813
= 3669 8610
= 3664 0
* 57 8587
* 57 8600
+ 8819 8820
= 3675 0
+ 8587 8820
= 3680 8625
= 3674 0
* 57 3811
+ 3673 8826
= 3685 0
+ 2532 8826
= 3690 2702
= 3684 0
+ 3656 3656
= 3695 0
+ 349 3656
= 3699 4153
spec 62 349 617
refl 8834
law 8837
subst 8835 3656 349 8836 8838
+ 0 3694
= 3695 8840
refl 8832
law 8842
subst 8841 3656 349 8836 8843
subst 8833 8834 3811 8839 8844
* 57 4153
+ 3694 61
= 8846 8847
spec 3719 349 3720
spec 8848 349 8849
subst 8831 8832 3811 8845 8850
refl 8829
law 8852
subst 8830 8826 3811 8851 8853
+ 0 3684
= 3685 8855
refl 8827
law 8857
subst 8856 3673 2532 3745 8858
subst 8828 8829 8600 8854 8859
spec 3752 3811 3753
subst 8825 8827 8600 8860 8861
refl 8823
law 8863
subst 8824 8820 8600 8862 8864
+ 0 3674
= 3675 8866
spec 62 8587 617
refl 8821
law 8869
subst 8867 8819 8587 8868 8870
subst 8822 8823 8601 8865 8871
* 57 8625
+ 3673 61
= 8873 8874
spec 3719 8587 3720
spec 8875 8600 8876
subst 8818 8821 8601 8872 8877
refl 8816
law 8879
subst 8817 8813 8601 8878 8880
+ 0 3664
= 3665 8882
spec 62 242 617
refl 8814
law 8885
subst 8883 8806 242 8884 8886
subst 8815 8816 8602 8881 8887
* 57 8610
+ 3653 61
= 8889 8890
spec 3719 242 3720
spec 8891 8601 8892
subst 8812 8814 8602 8888 8893
refl 8810
law 8895
subst 8811 8807 8602 8894 8896
+ 0 3654
= 3655 8898
refl 8808
law 8900
subst 8899 8806 242 8884 8901
subst 8809 8810 8603 8897 8902
spec 8891 8602 8892
subst 8805 8808 8603 8903 8904
refl 8803
law 8906
subst 8804 8800 8603 8905 8907
= 3645 6504
refl 8801
law 8910
subst 8909 8800 8603 8905 8911
subst 8802 8803 8606 8908 8912
spec 3794 8603 3801
subst 8605 8801 8606 8913 8914
subst 8605 8606 8597 8799 8915
* 1813 354
= 3805 3792
= 457 0
+ 242 242
+ 8601 8920
= 3810 0
+ 242 8600
+ 242 8923
+ 8587 8924
= 3816 0
+ 8587 8923
+ 242 8927
= 3822 8610
spec 8627 8600 8630
refl 8928
law 8931
subst 8929 8927 8602 8930 8932
spec 8627 8923 8630
subst 8926 8928 8603 8933 8934
+ 8600 8920
+ 8587 8936
= 3833 8625
= 3832 0
+ 242 3811
+ 242 8940
+ 2532 8941
= 3840 0
+ 2532 8940
+ 242 8944
= 3846 8610
spec 8663 3811 8664
refl 8945
law 8948
subst 8946 8944 8923 8947 8949
spec 8663 8940 8664
subst 8943 8945 8924 8950 8951
+ 3811 8920
+ 2532 8953
= 3857 2702
= 3856 0
+ 242 349
+ 242 8957
+ 349 8958
= 3864 0
+ 349 8957
+ 242 8961
= 3870 8610
spec 8712 349 8713
refl 8962
law 8965
subst 8963 8961 8940 8964 8966
spec 8712 8957 8713
subst 8960 8962 8941 8967 8968
+ 349 8920
+ 349 8970
= 3881 4153
= 3880 0
+ 349 242
+ 242 8974
= 3887 8610
spec 6896 242 6897
refl 8975
law 8978
subst 8976 8974 8957 8977 8979
spec 8712 242 8713
subst 8973 8975 8958 8980 8981
refl 8971
law 8983
subst 8972 8970 8958 8982 8984
spec 8755 8920 8756
subst 8956 8971 8959 8985 8986
subst 8956 8959 8941 8969 8987
refl 8954
law 8989
subst 8955 8953 8941 8988 8990
spec 8763 8920 8764
subst 8939 8954 8942 8991 8992
subst 8939 8942 8924 8952 8993
refl 8937
law 8995
subst 8938 8936 8924 8994 8996
spec 8771 8920 8777
subst 8922 8937 8925 8997 8998
subst 8922 8925 8603 8935 8999
+ 8601 244
= 3918 6550
= 419 8610
* 0 122
= 300 9004
spec 72 107 617
spec 9005 20 9006
refl 244
law 9008
subst 9003 243 242 9007 9009
refl 9001
law 9011
subst 9002 244 8920 9010 9012
+ 0 419
= 457 9014
= 456 0
+ 8587 2532
+ 3811 9017
= 3936 0
+ 2532 349
+ 8587 9020
+ 349 9021
= 3942 0
+ 349 9020
+ 8587 9024
= 3948 8625
spec 8695 349 8696
refl 9025
law 9028
subst 9026 9024 8600 9027 9029
spec 8703 9020 8704
subst 9023 9025 8601 9030 9031
+ 349 9017
+ 349 9033
= 3959 4153
= 3958 0
+ 349 2532
+ 8587 9037
= 3965 8625
spec 6896 2532 6897
refl 9038
law 9041
subst 9039 9037 9020 9040 9042
spec 8703 2532 8704
subst 9036 9038 9021 9043 9044
refl 9034
law 9046
subst 9035 9033 9021 9045 9047
spec 8755 9017 8756
subst 9019 9034 9022 9048 9049
subst 9019 9022 8601 9032 9050
+ 3811 352
= 3981 6568
= 455 0
+ 2532 8587
+ 0 993
= 2702 9056
spec 18 2532 617
spec 9057 8587 9058
+ 2532 141
= 3990 2702
spec 3923 20 3924
refl 9060
law 9063
subst 9061 141 8587 9062 9064
+ 0 351
= 455 9066
refl 352
law 9068
subst 9067 351 2532 3996 9069
subst 9054 9060 9055 9065 9070
subst 9054 9055 9017 9059 9071
refl 9052
law 9073
subst 9053 352 9017 9072 9074
+ 0 455
= 456 9076
= 453 4153
refl 350
law 9079
subst 9078 334 349 6908 9080
refl 353
law 9082
subst 9077 350 3811 9081 9083
subst 9016 9052 9018 9075 9084
subst 9016 9018 8601 9051 9085
refl 354
law 9087
subst 9015 353 8601 9086 9088
subst 8919 9001 8921 9013 9089
subst 8919 8921 8603 9000 9090
refl 8917
law 9092
subst 8918 354 8603 9091 9093
* 0 457
= 2499 9095
refl 355
law 9097
subst 9096 230 1813 1833 9098
subst 8599 8917 8604 9094 9099
subst 8599 8604 8597 8916 9100
subst 8598 355 8597 9101 9098
* 8603 1813
* 3395 1813
= 9104 0
+ 8920 8595
+ 3809 0
+ 418 8610
= 9107 9108
spec 8788 242 8789
spec 9109 8595 9110
* 242 1813
* 8602 1813
+ 9112 9113
* 3394 1813
+ 7551 9115
= 9116 0
+ 8920 9113
+ 3809 9115
= 9119 9107
= 9115 0
+ 8920 8593
spec 9109 8593 9110
* 8601 1813
+ 9112 9124
* 3393 1813
+ 7551 9126
= 9127 0
+ 8920 9124
+ 3809 9126
= 9130 9107
= 9126 0
+ 8587 8587
+ 9133 8591
+ 2532 2532
+ 9135 0
+ 2532 8625
= 9136 9137
spec 8775 8587 8776
spec 9138 8591 9139
* 8587 1813
* 8600 1813
+ 9141 9142
* 2532 1813
* 3392 1813
+ 9144 9145
= 9146 0
+ 9133 9142
+ 9135 9145
= 9149 9136
= 9145 0
+ 9135 8589
+ 993 993
+ 9153 0
+ 993 2702
= 9154 9155
spec 3620 2532 3621
spec 9156 8589 9157
* 3811 1813
+ 9144 9159
* 993 1813
* 2568 1813
+ 9161 9162
= 9163 0
+ 9135 9159
+ 9153 9162
= 9166 9154
= 9162 0
+ 3811 3811
spec 8755 3811 8756
+ 7554 7554
* 452 1813
+ 9172 9172
= 9173 0
+ 3811 7554
+ 2568 9172
= 9176 6568
= 9172 0
* 452 57
+ 9179 9179
= 9180 0
+ 452 9179
= 9182 4153
spec 59 349 617
refl 7671
law 9185
subst 9183 7667 349 9184 9186
+ 0 9179
= 9180 9188
refl 7668
law 9190
subst 9189 7667 349 9184 9191
subst 9181 7671 3811 9187 9192
* 452 391
+ 9179 7689
= 9194 9195
* 543 11
* 543 8
* 543 0
+ 9198 9199
= 9197 9200
all 9201
spec 80 349 617
spec 9202 57 9203
spec 9196 57 9204
subst 9178 7668 3811 9193 9205
refl 9175
law 9207
subst 9177 7554 3811 9206 9208
+ 0 9172
= 9173 9210
refl 9171
law 9212
subst 9211 7554 3811 9206 9213
subst 9174 9175 9169 9209 9214
* 2568 0
+ 7689 7689
= 9216 9217
* 6578 0
+ 9199 65
= 9219 9220
all 9221
spec 86 349 617
spec 9222 349 9223
spec 9218 1813 9224
subst 9168 9171 9169 9215 9225
subst 9168 9169 8589 9170 9226
refl 9165
law 9228
subst 9167 9159 8589 9227 9229
+ 0 9162
= 9163 9231
= 9161 0
* 2532 57
+ 9234 9234
* 993 57
+ 9236 9236
= 9237 0
+ 2532 9234
+ 993 9236
= 9240 2702
spec 59 2532 617
refl 9239
law 9243
subst 9241 9234 2532 9242 9244
+ 0 9236
= 9237 9246
refl 9235
law 9248
subst 9247 9234 2532 9242 9249
subst 9238 9239 9135 9245 9250
* 993 391
* 993 0
+ 9236 9253
= 9252 9254
* 2591 11
* 2591 8
* 2591 0
+ 9257 9258
= 9256 9259
all 9260
spec 80 2532 617
spec 9261 57 9262
spec 9255 57 9263
subst 9233 9235 9135 9251 9264
refl 9160
law 9266
subst 9232 9144 9135 9265 9267
subst 9164 9165 9152 9230 9268
* 3392 0
+ 9253 9216
= 9270 9271
* 3617 0
+ 9258 65
= 9273 9274
all 9275
spec 86 2532 617
spec 9276 3811 9277
spec 9272 1813 9278
subst 9151 9160 9152 9269 9279
subst 9151 9152 8591 9158 9280
refl 9148
law 9282
subst 9150 9142 8591 9281 9283
+ 0 9145
= 9146 9285
= 9144 0
* 8587 57
+ 9288 9288
= 9235 0
+ 8587 9288
= 9239 8625
spec 59 8587 617
refl 9291
law 9294
subst 9292 9288 8587 9293 9295
+ 0 9234
= 9235 9297
refl 9289
law 9299
subst 9298 9288 8587 9293 9300
subst 9290 9291 9133 9296 9301
* 2532 391
* 2532 0
+ 9234 9304
= 9303 9305
* 993 11
* 993 8
+ 9308 9253
= 9307 9309
all 9310
spec 80 8587 617
spec 9311 57 9312
spec 9306 57 9313
subst 9287 9289 9133 9302 9314
refl 9143
law 9316
subst 9286 9141 9133 9315 9317
subst 9147 9148 9134 9284 9318
* 3393 0
+ 9304 9270
= 9320 9321
* 8772 0
+ 9253 65
= 9323 9324
all 9325
spec 86 8587 617
spec 9326 8600 9327
spec 9322 1813 9328
subst 9132 9143 9134 9319 9329
subst 9132 9134 8593 9140 9330
refl 9129
law 9332
subst 9131 9124 8593 9331 9333
+ 0 9126
= 9127 9335
= 7551 0
* 242 57
+ 9338 9338
= 7666 0
+ 242 9338
= 7670 8610
spec 59 242 617
refl 9341
law 9344
subst 9342 9338 242 9343 9345
+ 0 7665
= 7666 9347
refl 9339
law 9349
subst 9348 9338 242 9343 9350
subst 9340 9341 8920 9346 9351
* 418 391
* 418 0
+ 7665 9354
= 9353 9355
* 349 11
* 349 8
+ 9358 7684
= 9357 9359
all 9360
spec 80 242 617
spec 9361 57 9362
spec 9356 57 9363
subst 9337 9339 8920 9352 9364
refl 9125
law 9366
subst 9336 9112 8920 9365 9367
subst 9128 9129 9122 9334 9368
* 3394 0
+ 9354 9320
= 9370 9371
* 8785 0
+ 7684 65
= 9373 9374
all 9375
spec 86 242 617
spec 9376 8601 9377
spec 9372 1813 9378
subst 9121 9125 9122 9369 9379
subst 9121 9122 8595 9123 9380
refl 9118
law 9382
subst 9120 9113 8595 9381 9383
+ 0 9115
= 9116 9385
refl 9114
law 9387
subst 9386 9112 8920 9365 9388
subst 9117 9118 9106 9384 9389
* 3395 0
+ 9354 9370
= 9391 9392
spec 9376 8602 9377
spec 9393 1813 9394
subst 9105 9114 9106 9390 9395
subst 9105 9106 8597 9111 9396
* 8603 230
* 3395 230
= 9399 9391
refl 9398
law 9401
subst 9400 230 1813 1833 9402
= 8464 7873
refl 8500
law 9405
subst 9404 354 8603 9091 9406
subst 8583 9398 9103 9403 9407
subst 8583 9103 8597 9397 9408
subst 8583 8597 355 9102 9409
mp 8582 8586 9410
mp 8469 8581 9411
mp 7156 8463 9412
mp 7115 7149 9413
+ 2499 1
+ 9415 0
= 9416 2498
imp 9417 89
all 9418
imp 9419 89
= 7107 9415
imp 9421 89
all 9422
imp 9423 89
+ 2522 1
= 7122 9425
imp 9426 89
all 9427
imp 9428 89
+ 9425 0
= 9430 8
imp 9431 89
all 9432
imp 9433 89
imp 9434 7126
imp 9429 9435
+ 6950 0
= 9437 20
imp 9438 89
all 9439
imp 9440 89
= 9437 8
imp 9442 89
all 9443
imp 9444 89
imp 103 9445
imp 9441 9446
all 9447
+ 355 1
spec 120 355 617
spec 9448 9449 9450
spec 9436 348 9451
= 355 9449
imp 8599 7126
spec 105 355 617
spec 9454 9449 9455
= 0 9415
= 9415 0
+ 8597 1
add0 8597
law 9460
= 9415 2
refl 9449
law 9463
subst 9462 355 8597 9101 9464
subst 9458 9459 8597 9461 9465
subst 9457 9449 8597 9466 9464
subst 8599 8597 9449 9467 9101
mp 9453 9456 9468
mp 9424 9452 9469
+ 2500 0
= 9471 2498
imp 9472 89
all 9473
imp 9474 89
= 9416 2500
imp 9476 89
all 9477
imp 9478 89
= 9430 2530
imp 9480 89
all 9481
imp 9482 89
+ 2530 0
= 9484 8
imp 9485 89
all 9486
imp 9487 89
imp 9488 9434
imp 9483 9489
+ 6950 1
+ 9491 0
= 9492 20
imp 9493 89
all 9494
imp 9495 89
= 9492 8
imp 9497 89
all 9498
imp 9499 89
imp 103 9500
imp 9496 9501
all 9502
spec 120 9449 617
spec 9503 362 9504
spec 9490 348 9505
= 5 464
imp 9507 89
all 9508
imp 9509 89
= 7107 2499
imp 9511 89
all 9512
imp 9513 89
= 7122 2522
imp 9515 89
all 9516
imp 9517 89
+ 2522 8
= 9430 9519
imp 9520 89
all 9521
imp 9522 89
imp 97 9523
imp 9518 9524
= 9437 6950
imp 9526 89
all 9527
imp 9528 89
+ 6950 20
+ 9530 0
+ 6950 8
= 9531 9532
imp 9533 89
all 9534
imp 9535 89
imp 103 9536
imp 9529 9537
all 9538
* 230 1115
+ 9540 0
= 9541 107
imp 9542 89
all 9543
imp 9544 89
+ 9540 20
+ 9546 0
= 9547 130
imp 9548 89
all 9549
imp 9550 89
imp 103 9551
imp 9545 9552
all 9553
all 9554
spec 139 355 617
spec 9555 355 9556
spec 9539 1 9557
spec 9525 361 9558
spec 92 355 617
mp 9514 9559 9560
spec 97 361 617
mp 9510 9561 9562
mp 9479 9506 9563
= 362 348
= 2500 0
imp 9566 9488
spec 105 362 617
spec 9567 348 9568
= 0 2498
subst 9570 348 362 617 8452
mp 9565 9569 9571
mp 9475 9564 9572
mp 9420 9470 9573
mp 7111 9414 9574
mp 7105 7106 9575
intro 9576
mp 7085 7099 9577
imp 1854 89
all 9579
imp 9580 89
spec 9579 0 617
= 0 758
subst 9583 458 450 617 6614
subst 6331 450 6680 6927 6333
subst 6682 6680 450 9585 6931
subst 6682 450 458 9584 9586
mp 459 9582 9587
intro 9588
mp 9581 617 9589
intro 9590
gen 9591
mp 7078 9578 9592
intro 9593
dne 9594
intro 9595
= 76 1
= 1683 444
* 28 28
+ 463 9599
+ 2499 9600
= 2498 9601
imp 9598 9602
imp 9597 9603
imp 437 9604
imp 436 9605
+ 274 8
= 6937 9607
+ 1856 293
+ 2522 9609
= 2528 9610
imp 9608 9611
imp 202 9612
imp 335 9613
imp 1844 9614
all 9615
= 316 1
+ 976 0
= 9618 6947
+ 544 1564
+ 766 9620
+ 9621 4487
* 230 9622
+ 990 320
+ 989 9624
* 20 273
+ 9626 316
+ 9625 9627
* 230 9628
* 278 278
+ 1876 9630
+ 9631 293
+ 9629 9632
= 9623 9633
imp 9619 9634
imp 202 9635
imp 9617 9636
imp 1865 9637
all 9638
all 9639
+ 1005 8
= 6959 9641
+ 1010 1577
+ 9643 233
* 230 9644
+ 1018 1574
+ 9646 244
* 230 9647
+ 1908 359
+ 9649 293
+ 9648 9650
= 9645 9651
imp 9642 9652
imp 202 9653
imp 336 9654
imp 1886 9655
all 9656
all 9657
all 9658
= 1038 1
= 6981 338
+ 1036 341
+ 343 1398
+ 9662 9663
+ 9664 233
* 230 9665
* 122 1031
+ 9667 1038
+ 1413 141
+ 9668 9669
+ 9670 244
* 230 9671
* 1585 1585
+ 9673 359
+ 9674 293
+ 9672 9675
= 9666 9676
imp 9661 9677
imp 202 9678
imp 336 9679
imp 9660 9680
all 9681
all 9682
all 9683
all 9684
spec 372 215 617
spec 9685 122 9686
spec 9659 107 9687
spec 9640 20 9688
spec 9616 8 9689
spec 9606 0 9690
mp 335 9691 617
mp 336 9692 617
mp 202 9693 617
mp 339 9694 617
mp 363 9596 9695
intro 9696
mp 339 9697 2003
intro 9698
mp 202 9699 2011
intro 9700
mp 1677 9701 617
mp 7075 617 9702
intro 9703
gen 9704
mp 1679 617 9705
intro 9706
dne 9707
mp 7072 617 9708
intro 9709
gen 9710
mp 1682 1695 9711
intro 9712
dne 9713
intro 9714
mp 410 617 2008
intro 9716
dne 9717
mp 202 9715 9718
intro 9719
mp 336 617 617
intro 9721
intro 9722
mp 410 617 9723
intro 9724
dne 9725
mp 336 9720 9726
intro 9727
mp 411 9728 617
intro 9729
gen 9730
gen 9731
gen 9732
gen 9733
mp 434 7069 9734
intro 9735
* 385 20
+ 9737 0
= 9738 143
imp 9739 89
all 9740
imp 9741 89
= 397 9737
imp 9743 89
all 9744
imp 9745 89
s 351
+ 9747 0
s 215
* 9749 107
= 9748 9750
imp 9751 89
all 9752
imp 9753 89
+ 9750 0
= 9755 8
imp 9756 89
all 9757
imp 9758 89
= 9748 8
imp 9760 89
all 9761
imp 9762 89
imp 9759 9763
imp 9754 9764
s 454
+ 9766 0
= 9767 20
imp 9768 89
all 9769
imp 9770 89
= 9767 8
imp 9772 89
all 9773
imp 9774 89
imp 103 9775
imp 9771 9776
all 9777
s 107
* 9779 8
s 143
spec 120 9781 617
spec 9778 9780 9782
spec 9765 76 9783
+ 141 57
+ 9785 0
= 9786 9737
imp 9787 89
all 9788
imp 9789 89
= 397 9785
imp 9791 89
all 9792
imp 9793 89
+ 351 57
= 9748 9795
imp 9796 89
all 9797
imp 9798 89
+ 9795 0
= 9800 8
imp 9801 89
all 9802
imp 9803 89
imp 9804 9763
imp 9799 9805
+ 143 57
spec 9778 9807 9782
spec 9806 9780 9808
= 9781 9807
= 396 0
imp 9811 9763
spec 105 9781 617
spec 9812 9807 9813
* 8 107
+ 57 9815
= 0 9785
= 9785 0
+ 9815 57
+ 8587 0
+ 0 8587
= 9820 9821
spec 18 9815 617
spec 9822 57 9823
+ 0 57
= 9785 9825
spec 9005 8 9006
refl 9807
law 9828
subst 9826 143 9815 9827 9829
subst 9818 9819 9816 9824 9830
subst 9817 9807 9816 9831 9829
s 9815
+ 8587 57
= 0 9834
= 9834 0
+ 9815 1
s 9837
+ 8587 1
s 9839
= 9840 179
add0 9815
law 9842
refl 9838
law 9844
subst 9841 9837 9815 9843 9845
addS 9815 1
law 9847
subst 9836 9838 9833 9846 9848
refl 9819
law 9850
subst 9835 9819 9833 9849 9851
= 396 179
refl 9781
law 9854
subst 9853 143 9815 9827 9855
subst 9811 9833 9819 9852 9856
subst 9811 9819 9816 9824 9857
subst 9811 9816 9807 9832 9858
mp 9810 9814 9859
mp 9794 9809 9860
+ 141 20
+ 9862 0
= 9863 9737
imp 9864 89
all 9865
imp 9866 89
= 9786 9862
imp 9868 89
all 9869
imp 9870 89
+ 351 107
= 9800 9872
imp 9873 89
all 9874
imp 9875 89
+ 9872 0
= 9877 8
imp 9878 89
all 9879
imp 9880 89
imp 9881 9804
imp 9876 9882
+ 454 57
+ 9884 0
= 9885 20
imp 9886 89
all 9887
imp 9888 89
= 9885 8
imp 9890 89
all 9891
imp 9892 89
imp 103 9893
imp 9889 9894
all 9895
+ 143 8
spec 120 9807 617
spec 9896 9897 9898
spec 9883 9780 9899
= 142 141
imp 9901 89
all 9902
imp 9903 89
+ 351 0
= 9905 351
imp 9906 89
all 9907
imp 9908 89
+ 351 8
= 9800 9910
imp 9911 89
all 9912
imp 9913 89
imp 504 9914
imp 9909 9915
+ 454 0
= 9917 454
imp 9918 89
all 9919
imp 9920 89
+ 454 20
+ 9922 0
+ 454 8
= 9923 9924
imp 9925 89
all 9926
imp 9927 89
imp 103 9928
imp 9921 9929
all 9930
+ 546 0
= 9932 107
imp 9933 89
all 9934
imp 9935 89
+ 546 20
+ 9937 0
= 9938 130
imp 9939 89
all 9940
imp 9941 89
imp 103 9942
imp 9936 9943
all 9944
all 9945
spec 139 143 617
spec 9946 143 9947
spec 9931 57 9948
spec 9916 8 9949
spec 92 143 617
mp 9904 9950 9951
mp 395 9952 617
mp 9871 9900 9953
= 9897 9780
= 9862 0
imp 9956 9881
spec 105 9897 617
spec 9957 9780 9958
+ 8 9815
= 0 9737
= 9737 0
+ 57 107
* 9963 8
+ 57 122
* 9965 20
= 9966 0
+ 3716 143
+ 2110 141
= 9969 0
+ 8 143
+ 20 141
= 9972 28
refl 9971
law 9974
subst 9973 143 9815 9827 9975
+ 0 141
= 9969 9977
spec 62 8 617
refl 9968
law 9980
subst 9978 3716 8 9979 9981
subst 9970 9971 9960 9976 9982
* 9965 0
+ 61 300
= 9984 9985
spec 3799 107 3800
spec 9986 8 9987
subst 9967 9968 9960 9983 9988
* 0 20
= 9737 9990
= 385 0
+ 107 57
spec 847 57 848
+ 122 57
= 0 9995
= 9995 0
s 488
s 590
= 9999 179
add0 107
law 10001
refl 9998
law 10003
subst 10000 488 107 10002 10004
addS 107 1
law 10006
subst 9997 9998 9779 10005 10007
refl 9993
law 10009
subst 9996 9993 9779 10008 10010
subst 9992 9993 9963 9994 10011
refl 9780
law 10013
subst 9991 9779 9963 10012 10014
subst 9962 9964 9960 9989 10015
subst 9961 9780 9960 10016 10014
+ 9815 8
spec 9822 8 9823
= 9862 45
refl 9897
law 10021
subst 10020 143 9815 9827 10022
subst 9956 10018 9960 10019 10023
subst 9956 9960 9780 10017 10024
mp 9955 9959 10025
mp 9867 9954 10026
mp 9790 9861 10027
mp 9746 9784 10028
+ 9749 0
= 10030 122
imp 10031 89
all 10032
imp 10033 89
= 9755 303
imp 10035 89
all 10036
imp 10037 89
imp 116 10038
imp 10034 10039
s 273
+ 10041 0
= 10042 215
imp 10043 89
all 10044
imp 10045 89
* 10041 20
+ 10047 0
= 10048 299
imp 10049 89
all 10050
imp 10051 89
imp 103 10052
imp 10046 10053
all 10054
s 271
+ 10056 0
= 10057 107
imp 10058 89
all 10059
imp 10060 89
* 10056 20
+ 10062 0
= 10063 143
imp 10064 89
all 10065
imp 10066 89
imp 103 10067
imp 10061 10068
all 10069
all 10070
spec 152 9779 617
spec 10071 20 10072
spec 10055 8 10073
spec 10040 0 10074
mp 390 10075 617
mp 103 10076 617
mp 9742 10029 10077
intro 10078
intro 10079
intro 10080
gen 10081
gen 10082
gen 10083
gen 10084
mp 408 9736 10085
intro 10086
imp 190 89
spec 379 0 617
spec 378 8 10089
mp 10088 10090 617
mp 172 617 10091
intro 10092
dne 10093
intro 10094
gen 10095
gen 10096
mp 384 10087 10097
intro 10098
imp 2166 89
spec 196 0 617
spec 195 8 10101
imp 116 89
imp 10103 2259
spec 192 8 617
spec 10104 0 10105
mp 186 10106 617
mp 190 10102 10107
spec 2299 0 2300
subst 2166 0 8 617 2168
mp 99 10109 10110
mp 103 617 10111
intro 10112
mp 10100 10108 10113
intro 10114
gen 10115
gen 10116
mp 380 10099 10117
intro 10118
* 1 354
+ 348 10120
+ 10121 1
* 1 457
+ 2498 10123
+ 10124 1
= 10125 0
* 1 347
+ 10127 355
+ 10128 361
* 1 450
+ 10130 2499
+ 10131 464
= 10132 0
+ 349 4659
+ 349 10134
+ 349 10135
+ 349 10136
+ 341 10137
+ 2532 10138
+ 2532 10139
+ 231 10140
+ 8587 10141
+ 8587 10142
+ 242 10143
+ 242 10144
+ 242 10145
+ 242 10146
+ 242 10147
+ 242 10148
+ 232 10149
+ 237 10150
+ 70 10151
+ 70 10152
+ 238 10153
= 0 2500
+ 231 4660
+ 242 10156
+ 242 10157
+ 232 10158
+ 237 10159
+ 70 10160
+ 70 10161
+ 238 10162
+ 8597 10163
= 5089 0
+ 232 10148
+ 237 10166
+ 70 10167
+ 70 10168
+ 238 10169
+ 242 10170
= 5097 0
+ 242 10169
+ 238 10173
+ 237 0
= 5114 10175
= 5113 0
+ 242 10168
+ 70 10178
+ 422 0
= 5120 10180
= 5119 0
+ 242 10167
+ 70 10183
= 5126 10180
= 5125 0
+ 242 10166
+ 237 10187
= 5132 2609
+ 418 2629
+ 231 8610
= 10190 10191
all 6360
spec 37 242 617
spec 10193 232 10194
spec 10192 10148 10195
refl 10188
law 10197
subst 10189 10187 10150 10196 10198
+ 418 2609
+ 232 8610
= 10200 10201
spec 10193 237 10194
spec 10202 10166 10203
subst 10186 10188 10151 10199 10204
refl 10184
law 10206
subst 10185 10183 10151 10205 10207
+ 418 10180
+ 422 8610
= 10209 10210
spec 10193 70 10194
spec 10211 10167 10212
subst 10182 10184 10152 10208 10213
refl 10179
law 10215
subst 10181 10178 10152 10214 10216
spec 10211 10168 10212
subst 10177 10179 10153 10217 10218
refl 10174
law 10220
subst 10176 10173 10153 10219 10221
+ 418 10175
+ 237 8610
= 10223 10224
spec 10193 238 10194
spec 10225 10169 10226
subst 10172 10174 10154 10222 10227
+ 8596 10163
+ 242 10229
= 5161 8610
= 5160 0
+ 232 10147
+ 237 10233
+ 70 10234
+ 70 10235
+ 238 10236
+ 242 10237
= 5171 0
+ 242 10236
+ 238 10240
= 5180 10175
= 5179 0
+ 242 10235
+ 70 10244
= 5186 10180
= 5185 0
+ 242 10234
+ 70 10248
= 5192 10180
= 5191 0
+ 242 10233
+ 237 10252
= 5198 2609
spec 10192 10147 10195
refl 10253
law 10256
subst 10254 10252 10166 10255 10257
spec 10202 10233 10203
subst 10251 10253 10167 10258 10259
refl 10249
law 10261
subst 10250 10248 10167 10260 10262
spec 10211 10234 10212
subst 10247 10249 10168 10263 10264
refl 10245
law 10266
subst 10246 10244 10168 10265 10267
spec 10211 10235 10212
subst 10243 10245 10169 10268 10269
refl 10241
law 10271
subst 10242 10240 10169 10270 10272
spec 10225 10236 10226
subst 10239 10241 10170 10273 10274
+ 8595 10163
+ 242 10276
= 5224 8610
= 5223 0
+ 232 10146
+ 237 10280
+ 70 10281
+ 70 10282
+ 238 10283
+ 242 10284
= 5234 0
+ 242 10283
+ 238 10287
= 5243 10175
= 5242 0
+ 242 10282
+ 70 10291
= 5249 10180
= 5248 0
+ 242 10281
+ 70 10295
= 5255 10180
= 5254 0
+ 242 10280
+ 237 10299
= 5261 2609
spec 10192 10146 10195
refl 10300
law 10303
subst 10301 10299 10233 10302 10304
spec 10202 10280 10203
subst 10298 10300 10234 10305 10306
refl 10296
law 10308
subst 10297 10295 10234 10307 10309
spec 10211 10281 10212
subst 10294 10296 10235 10310 10311
refl 10292
law 10313
subst 10293 10291 10235 10312 10314
spec 10211 10282 10212
subst 10290 10292 10236 10315 10316
refl 10288
law 10318
subst 10289 10287 10236 10317 10319
spec 10225 10283 10226
subst 10286 10288 10237 10320 10321
+ 8594 10163
+ 242 10323
= 5287 8610
= 5286 0
+ 232 10145
+ 237 10327
+ 70 10328
+ 70 10329
+ 238 10330
+ 242 10331
= 5297 0
+ 242 10330
+ 238 10334
= 5306 10175
= 5305 0
+ 242 10329
+ 70 10338
= 5312 10180
= 5311 0
+ 242 10328
+ 70 10342
= 5318 10180
= 5317 0
+ 242 10327
+ 237 10346
= 5324 2609
spec 10192 10145 10195
refl 10347
law 10350
subst 10348 10346 10280 10349 10351
spec 10202 10327 10203
subst 10345 10347 10281 10352 10353
refl 10343
law 10355
subst 10344 10342 10281 10354 10356
spec 10211 10328 10212
subst 10341 10343 10282 10357 10358
refl 10339
law 10360
subst 10340 10338 10282 10359 10361
spec 10211 10329 10212
subst 10337 10339 10283 10362 10363
refl 10335
law 10365
subst 10336 10334 10283 10364 10366
spec 10225 10330 10226
subst 10333 10335 10284 10367 10368
+ 8593 10163
+ 242 10370
= 5350 8610
= 5349 0
+ 242 10142
+ 242 10374
+ 232 10375
+ 237 10376
+ 70 10377
+ 70 10378
+ 238 10379
+ 8587 10380
= 5362 0
+ 8587 10379
+ 238 10383
= 5373 10175
= 5372 0
+ 8587 10378
+ 70 10387
= 5379 10180
= 5378 0
+ 8587 10377
+ 70 10391
= 5385 10180
= 5384 0
+ 8587 10376
+ 237 10395
= 5391 2609
= 5390 0
+ 8587 10375
+ 232 10399
= 5397 2629
= 5396 0
+ 8587 10374
+ 242 10403
= 5403 8610
spec 8627 10142 8630
refl 10404
law 10407
subst 10405 10403 10144 10406 10408
spec 8627 10374 8630
subst 10402 10404 10145 10409 10410
refl 10400
law 10412
subst 10401 10399 10145 10411 10413
+ 2532 2629
+ 231 8625
= 10415 10416
spec 8628 232 8629
spec 10417 10375 10418
subst 10398 10400 10327 10414 10419
refl 10396
law 10421
subst 10397 10395 10327 10420 10422
+ 2532 2609
+ 232 8625
= 10424 10425
spec 8628 237 8629
spec 10426 10376 10427
subst 10394 10396 10328 10423 10428
refl 10392
law 10430
subst 10393 10391 10328 10429 10431
+ 2532 10180
+ 422 8625
= 10433 10434
spec 8628 70 8629
spec 10435 10377 10436
subst 10390 10392 10329 10432 10437
refl 10388
law 10439
subst 10389 10387 10329 10438 10440
spec 10435 10378 10436
subst 10386 10388 10330 10441 10442
refl 10384
law 10444
subst 10385 10383 10330 10443 10445
+ 2532 10175
+ 237 8625
= 10447 10448
spec 8628 238 8629
spec 10449 10379 10450
subst 10382 10384 10331 10446 10451
+ 8592 10163
+ 8587 10453
= 5455 8625
= 5454 0
+ 242 10141
+ 242 10457
+ 232 10458
+ 237 10459
+ 70 10460
+ 70 10461
+ 238 10462
+ 8587 10463
= 5467 0
+ 8587 10462
+ 238 10466
= 5478 10175
= 5477 0
+ 8587 10461
+ 70 10470
= 5484 10180
= 5483 0
+ 8587 10460
+ 70 10474
= 5490 10180
= 5489 0
+ 8587 10459
+ 237 10478
= 5496 2609
= 5495 0
+ 8587 10458
+ 232 10482
= 5502 2629
= 5501 0
+ 8587 10457
+ 242 10486
= 5508 8610
spec 8627 10141 8630
refl 10487
law 10490
subst 10488 10486 10374 10489 10491
spec 8627 10457 8630
subst 10485 10487 10375 10492 10493
refl 10483
law 10495
subst 10484 10482 10375 10494 10496
spec 10417 10458 10418
subst 10481 10483 10376 10497 10498
refl 10479
law 10500
subst 10480 10478 10376 10499 10501
spec 10426 10459 10427
subst 10477 10479 10377 10502 10503
refl 10475
law 10505
subst 10476 10474 10377 10504 10506
spec 10435 10460 10436
subst 10473 10475 10378 10507 10508
refl 10471
law 10510
subst 10472 10470 10378 10509 10511
spec 10435 10461 10436
subst 10469 10471 10379 10512 10513
refl 10467
law 10515
subst 10468 10466 10379 10514 10516
spec 10449 10462 10450
subst 10465 10467 10380 10517 10518
+ 8591 10163
+ 8587 10520
= 5544 8625
= 5543 0
+ 231 10139
+ 242 10524
+ 242 10525
+ 232 10526
+ 237 10527
+ 70 10528
+ 70 10529
+ 238 10530
+ 2532 10531
= 5557 0
+ 2532 10530
+ 238 10534
= 5569 10175
= 5568 0
+ 2532 10529
+ 70 10538
= 5575 10180
= 5574 0
+ 2532 10528
+ 70 10542
= 5581 10180
= 5580 0
+ 2532 10527
+ 237 10546
= 5587 2609
= 5586 0
+ 2532 10526
+ 232 10550
= 5593 2629
= 5592 0
+ 2532 10525
+ 242 10554
= 5599 8610
= 5598 0
+ 2532 10524
+ 242 10558
= 5605 8610
spec 5418 10139 5419
refl 10559
law 10562
subst 10560 10558 10141 10561 10563
spec 8663 10524 8664
subst 10557 10559 10457 10564 10565
refl 10555
law 10567
subst 10556 10554 10457 10566 10568
spec 8663 10525 8664
subst 10553 10555 10458 10569 10570
refl 10551
law 10572
subst 10552 10550 10458 10571 10573
spec 5427 10526 5428
subst 10549 10551 10459 10574 10575
refl 10547
law 10577
subst 10548 10546 10459 10576 10578
spec 5450 10527 5451
subst 10545 10547 10460 10579 10580
refl 10543
law 10582
subst 10544 10542 10460 10581 10583
+ 993 10180
+ 422 2702
= 10585 10586
spec 3436 70 3437
spec 10587 10528 10588
subst 10541 10543 10461 10584 10589
refl 10539
law 10591
subst 10540 10538 10461 10590 10592
spec 10587 10529 10588
subst 10537 10539 10462 10593 10594
refl 10535
law 10596
subst 10536 10534 10462 10595 10597
+ 993 10175
+ 237 2702
= 10599 10600
spec 3436 238 3437
spec 10601 10530 10602
subst 10533 10535 10463 10598 10603
+ 8590 10163
+ 2532 10605
= 5666 2702
= 5665 0
+ 231 10138
+ 242 10609
+ 242 10610
+ 232 10611
+ 237 10612
+ 70 10613
+ 70 10614
+ 238 10615
+ 2532 10616
= 5679 0
+ 2532 10615
+ 238 10619
= 5691 10175
= 5690 0
+ 2532 10614
+ 70 10623
= 5697 10180
= 5696 0
+ 2532 10613
+ 70 10627
= 5703 10180
= 5702 0
+ 2532 10612
+ 237 10631
= 5709 2609
= 5708 0
+ 2532 10611
+ 232 10635
= 5715 2629
= 5714 0
+ 2532 10610
+ 242 10639
= 5721 8610
= 5720 0
+ 2532 10609
+ 242 10643
= 5727 8610
spec 5418 10138 5419
refl 10644
law 10647
subst 10645 10643 10524 10646 10648
spec 8663 10609 8664
subst 10642 10644 10525 10649 10650
refl 10640
law 10652
subst 10641 10639 10525 10651 10653
spec 8663 10610 8664
subst 10638 10640 10526 10654 10655
refl 10636
law 10657
subst 10637 10635 10526 10656 10658
spec 5427 10611 5428
subst 10634 10636 10527 10659 10660
refl 10632
law 10662
subst 10633 10631 10527 10661 10663
spec 5450 10612 5451
subst 10630 10632 10528 10664 10665
refl 10628
law 10667
subst 10629 10627 10528 10666 10668
spec 10587 10613 10588
subst 10626 10628 10529 10669 10670
refl 10624
law 10672
subst 10625 10623 10529 10671 10673
spec 10587 10614 10588
subst 10622 10624 10530 10674 10675
refl 10620
law 10677
subst 10621 10619 10530 10676 10678
spec 10601 10615 10602
subst 10618 10620 10531 10679 10680
+ 8589 10163
+ 2532 10682
= 5768 2702
= 5767 0
+ 341 10136
+ 231 10686
+ 242 10687
+ 242 10688
+ 232 10689
+ 237 10690
+ 70 10691
+ 70 10692
+ 238 10693
+ 349 10694
= 5782 0
+ 349 10693
+ 238 10697
= 5795 10175
= 5794 0
+ 349 10692
+ 70 10701
= 5801 10180
= 5800 0
+ 349 10691
+ 70 10705
= 5807 10180
= 5806 0
+ 349 10690
+ 237 10709
= 5813 2609
= 5812 0
+ 349 10689
+ 232 10713
= 5819 2629
= 5818 0
+ 349 10688
+ 242 10717
= 5825 8610
= 5824 0
+ 349 10687
+ 242 10721
= 5831 8610
= 5830 0
+ 349 10686
+ 231 10725
= 5837 2636
spec 6732 10136 6735
refl 10726
law 10729
subst 10727 10725 10138 10728 10730
spec 6742 10686 6743
subst 10724 10726 10609 10731 10732
refl 10722
law 10734
subst 10723 10721 10609 10733 10735
spec 8712 10687 8713
subst 10720 10722 10610 10736 10737
refl 10718
law 10739
subst 10719 10717 10610 10738 10740
spec 8712 10688 8713
subst 10716 10718 10611 10741 10742
refl 10714
law 10744
subst 10715 10713 10611 10743 10745
+ 452 2629
+ 231 4153
= 10747 10748
spec 6733 232 6734
spec 10749 10689 10750
subst 10712 10714 10612 10746 10751
refl 10710
law 10753
subst 10711 10709 10612 10752 10754
+ 452 2609
+ 232 4153
= 10756 10757
spec 6733 237 6734
spec 10758 10690 10759
subst 10708 10710 10613 10755 10760
refl 10706
law 10762
subst 10707 10705 10613 10761 10763
+ 452 10180
+ 422 4153
= 10765 10766
spec 6733 70 6734
spec 10767 10691 10768
subst 10704 10706 10614 10764 10769
refl 10702
law 10771
subst 10703 10701 10614 10770 10772
spec 10767 10692 10768
subst 10700 10702 10615 10773 10774
refl 10698
law 10776
subst 10699 10697 10615 10775 10777
+ 452 10175
+ 237 4153
= 10779 10780
spec 6733 238 6734
spec 10781 10693 10782
subst 10696 10698 10616 10778 10783
+ 8588 10163
+ 349 10785
= 5886 4153
= 5885 0
+ 341 10135
+ 231 10789
+ 242 10790
+ 242 10791
+ 232 10792
+ 237 10793
+ 70 10794
+ 70 10795
+ 238 10796
+ 349 10797
= 5900 0
+ 349 10796
+ 238 10800
= 5913 10175
= 5912 0
+ 349 10795
+ 70 10804
= 5919 10180
= 5918 0
+ 349 10794
+ 70 10808
= 5925 10180
= 5924 0
+ 349 10793
+ 237 10812
= 5931 2609
= 5930 0
+ 349 10792
+ 232 10816
= 5937 2629
= 5936 0
+ 349 10791
+ 242 10820
= 5943 8610
= 5942 0
+ 349 10790
+ 242 10824
= 5949 8610
= 5948 0
+ 349 10789
+ 231 10828
= 5955 2636
spec 6732 10135 6735
refl 10829
law 10832
subst 10830 10828 10686 10831 10833
spec 6742 10789 6743
subst 10827 10829 10687 10834 10835
refl 10825
law 10837
subst 10826 10824 10687 10836 10838
spec 8712 10790 8713
subst 10823 10825 10688 10839 10840
refl 10821
law 10842
subst 10822 10820 10688 10841 10843
spec 8712 10791 8713
subst 10819 10821 10689 10844 10845
refl 10817
law 10847
subst 10818 10816 10689 10846 10848
spec 10749 10792 10750
subst 10815 10817 10690 10849 10850
refl 10813
law 10852
subst 10814 10812 10690 10851 10853
spec 10758 10793 10759
subst 10811 10813 10691 10854 10855
refl 10809
law 10857
subst 10810 10808 10691 10856 10858
spec 10767 10794 10768
subst 10807 10809 10692 10859 10860
refl 10805
law 10862
subst 10806 10804 10692 10861 10863
spec 10767 10795 10768
subst 10803 10805 10693 10864 10865
refl 10801
law 10867
subst 10802 10800 10693 10866 10868
spec 10781 10796 10782
subst 10799 10801 10694 10869 10870
+ 3811 10163
+ 349 10872
= 6001 4153
= 6000 0
+ 341 10134
+ 231 10876
+ 242 10877
+ 242 10878
+ 232 10879
+ 237 10880
+ 70 10881
+ 70 10882
+ 238 10883
+ 349 10884
= 6015 0
+ 349 10883
+ 238 10887
= 6028 10175
= 6027 0
+ 349 10882
+ 70 10891
= 6034 10180
= 6033 0
+ 349 10881
+ 70 10895
= 6040 10180
= 6039 0
+ 349 10880
+ 237 10899
= 6046 2609
= 6045 0
+ 349 10879
+ 232 10903
= 6052 2629
= 6051 0
+ 349 10878
+ 242 10907
= 6058 8610
= 6057 0
+ 349 10877
+ 242 10911
= 6064 8610
= 6063 0
+ 349 10876
+ 231 10915
= 6070 2636
spec 6732 10134 6735
refl 10916
law 10919
subst 10917 10915 10789 10918 10920
spec 6742 10876 6743
subst 10914 10916 10790 10921 10922
refl 10912
law 10924
subst 10913 10911 10790 10923 10925
spec 8712 10877 8713
subst 10910 10912 10791 10926 10927
refl 10908
law 10929
subst 10909 10907 10791 10928 10930
spec 8712 10878 8713
subst 10906 10908 10792 10931 10932
refl 10904
law 10934
subst 10905 10903 10792 10933 10935
spec 10749 10879 10750
subst 10902 10904 10793 10936 10937
refl 10900
law 10939
subst 10901 10899 10793 10938 10940
spec 10758 10880 10759
subst 10898 10900 10794 10941 10942
refl 10896
law 10944
subst 10897 10895 10794 10943 10945
spec 10767 10881 10768
subst 10894 10896 10795 10946 10947
refl 10892
law 10949
subst 10893 10891 10795 10948 10950
spec 10767 10882 10768
subst 10890 10892 10796 10951 10952
refl 10888
law 10954
subst 10889 10887 10796 10953 10955
spec 10781 10883 10782
subst 10886 10888 10797 10956 10957
+ 349 10163
+ 349 10959
= 6116 4153
= 6115 0
+ 349 10162
+ 238 10963
= 6122 10175
= 6121 0
+ 349 10161
+ 70 10967
= 6128 10180
= 6127 0
+ 349 10160
+ 70 10971
= 6134 10180
= 6133 0
+ 349 10159
+ 237 10975
= 6140 2609
= 6139 0
+ 349 10158
+ 232 10979
= 6146 2629
= 6145 0
+ 349 10157
+ 242 10983
= 6152 8610
= 6151 0
+ 349 10156
+ 242 10987
= 6158 8610
= 6157 0
+ 349 4660
+ 231 10991
= 6164 2636
spec 6732 4659 6735
refl 10992
law 10995
subst 10993 10991 10876 10994 10996
spec 6742 4660 6743
subst 10990 10992 10877 10997 10998
refl 10988
law 11000
subst 10989 10987 10877 10999 11001
spec 8712 10156 8713
subst 10986 10988 10878 11002 11003
refl 10984
law 11005
subst 10985 10983 10878 11004 11006
spec 8712 10157 8713
subst 10982 10984 10879 11007 11008
refl 10980
law 11010
subst 10981 10979 10879 11009 11011
spec 10749 10158 10750
subst 10978 10980 10880 11012 11013
refl 10976
law 11015
subst 10977 10975 10880 11014 11016
spec 10758 10159 10759
subst 10974 10976 10881 11017 11018
refl 10972
law 11020
subst 10973 10971 10881 11019 11021
spec 10767 10160 10768
subst 10970 10972 10882 11022 11023
refl 10968
law 11025
subst 10969 10967 10882 11024 11026
spec 10767 10161 10768
subst 10966 10968 10883 11027 11028
refl 10964
law 11030
subst 10965 10963 10883 11029 11031
spec 10781 10162 10782
subst 10962 10964 10884 11032 11033
refl 10960
law 11035
subst 10961 10959 10884 11034 11036
spec 8755 10163 8756
subst 10875 10960 10885 11037 11038
subst 10875 10885 10797 10958 11039
refl 10873
law 11041
subst 10874 10872 10797 11040 11042
+ 2569 0
+ 452 6568
= 11044 11045
spec 6800 3811 6801
spec 11046 10163 11047
subst 10788 10873 10798 11043 11048
subst 10788 10798 10694 10871 11049
refl 10786
law 11051
subst 10787 10785 10694 11050 11052
+ 2570 0
+ 452 11044
= 11054 11055
spec 6800 8588 6801
spec 11056 10163 11057
subst 10685 10786 10695 11053 11058
subst 10685 10695 10616 10784 11059
refl 10683
law 11061
subst 10684 10682 10616 11060 11062
+ 2571 0
+ 993 11054
= 11064 11065
spec 3620 8589 3621
spec 11066 10163 11067
subst 10608 10683 10617 11063 11068
subst 10608 10617 10531 10681 11069
refl 10606
law 11071
subst 10607 10605 10531 11070 11072
+ 2572 0
+ 993 11064
= 11074 11075
spec 3620 8590 3621
spec 11076 10163 11077
subst 10523 10606 10532 11073 11078
subst 10523 10532 10463 10604 11079
refl 10521
law 11081
subst 10522 10520 10463 11080 11082
+ 2573 0
+ 2532 11074
= 11084 11085
spec 8775 8591 8776
spec 11086 10163 11087
subst 10456 10521 10464 11083 11088
subst 10456 10464 10380 10519 11089
refl 10454
law 11091
subst 10455 10453 10380 11090 11092
+ 2574 0
+ 2532 11084
= 11094 11095
spec 8775 8592 8776
spec 11096 10163 11097
subst 10373 10454 10381 11093 11098
subst 10373 10381 10331 10452 11099
refl 10371
law 11101
subst 10372 10370 10331 11100 11102
+ 2575 0
+ 418 11094
= 11104 11105
spec 8788 8593 8789
spec 11106 10163 11107
subst 10326 10371 10332 11103 11108
subst 10326 10332 10284 10369 11109
refl 10324
law 11111
subst 10325 10323 10284 11110 11112
+ 2576 0
+ 418 11104
= 11114 11115
spec 8788 8594 8789
spec 11116 10163 11117
subst 10279 10324 10285 11113 11118
subst 10279 10285 10237 10322 11119
refl 10277
law 11121
subst 10278 10276 10237 11120 11122
+ 2577 0
+ 418 11114
= 11124 11125
spec 8788 8595 8789
spec 11126 10163 11127
subst 10232 10277 10238 11123 11128
subst 10232 10238 10170 10275 11129
refl 10230
law 11131
subst 10231 10229 10170 11130 11132
+ 2578 0
+ 418 11124
= 11134 11135
spec 8788 8596 8789
spec 11136 10163 11137
subst 10165 10230 10171 11133 11138
subst 10165 10171 10154 10228 11139
+ 8597 361
= 6315 11134
+ 70 237
+ 70 11143
+ 238 11144
+ 10159 11145
= 4050 0
+ 237 10158
+ 70 11148
+ 70 11149
+ 238 11150
+ 232 11151
= 4060 0
+ 232 11150
+ 238 11154
= 4068 10175
= 4067 0
+ 232 11149
+ 70 11158
= 4074 10180
= 4073 0
+ 232 11148
+ 70 11162
= 4080 10180
+ 231 2609
+ 232 2629
= 11165 11166
spec 7219 237 7220
spec 11167 10158 11168
refl 11163
law 11170
subst 11164 11162 10160 11169 11171
+ 231 10180
+ 422 2629
= 11173 11174
spec 7219 70 7220
spec 11175 11148 11176
subst 11161 11163 10161 11172 11177
refl 11159
law 11179
subst 11160 11158 10161 11178 11180
spec 11175 11149 11176
subst 11157 11159 10162 11181 11182
refl 11155
law 11184
subst 11156 11154 10162 11183 11185
+ 231 10175
+ 237 2629
= 11187 11188
spec 7219 238 7220
spec 11189 11150 11190
subst 11153 11155 10163 11186 11191
+ 10158 11145
+ 232 11193
= 4117 2629
= 4116 0
+ 237 10157
+ 70 11197
+ 70 11198
+ 238 11199
+ 242 11200
= 4126 0
+ 242 11199
+ 238 11203
= 4134 10175
= 4133 0
+ 242 11198
+ 70 11207
= 4140 10180
= 4139 0
+ 242 11197
+ 70 11211
= 4146 10180
spec 10202 10157 10203
refl 11212
law 11215
subst 11213 11211 11148 11214 11216
spec 10211 11197 10212
subst 11210 11212 11149 11217 11218
refl 11208
law 11220
subst 11209 11207 11149 11219 11221
spec 10211 11198 10212
subst 11206 11208 11150 11222 11223
refl 11204
law 11225
subst 11205 11203 11150 11224 11226
spec 10225 11199 10226
subst 11202 11204 11151 11227 11228
+ 10157 11145
+ 242 11230
= 4184 8610
= 4183 0
+ 237 10156
+ 70 11234
+ 70 11235
+ 238 11236
+ 242 11237
= 4193 0
+ 242 11236
+ 238 11240
= 4201 10175
= 4200 0
+ 242 11235
+ 70 11244
= 4207 10180
= 4206 0
+ 242 11234
+ 70 11248
= 4213 10180
spec 10202 10156 10203
refl 11249
law 11252
subst 11250 11248 11197 11251 11253
spec 10211 11234 10212
subst 11247 11249 11198 11254 11255
refl 11245
law 11257
subst 11246 11244 11198 11256 11258
spec 10211 11235 10212
subst 11243 11245 11199 11259 11260
refl 11241
law 11262
subst 11242 11240 11199 11261 11263
spec 10225 11236 10226
subst 11239 11241 11200 11264 11265
+ 10156 11145
+ 242 11267
= 4234 8610
= 4233 0
+ 237 4660
+ 70 11271
+ 70 11272
+ 238 11273
+ 231 11274
= 4243 0
+ 231 11273
+ 238 11277
= 4251 10175
= 4250 0
+ 231 11272
+ 70 11281
= 4257 10180
= 4256 0
+ 231 11271
+ 70 11285
= 4263 10180
spec 4112 4660 4113
refl 11286
law 11289
subst 11287 11285 11234 11288 11290
+ 341 10180
+ 422 2636
= 11292 11293
spec 4089 70 4090
spec 11294 11271 11295
subst 11284 11286 11235 11291 11296
refl 11282
law 11298
subst 11283 11281 11235 11297 11299
spec 11294 11272 11295
subst 11280 11282 11236 11300 11301
refl 11278
law 11303
subst 11279 11277 11236 11302 11304
+ 341 10175
+ 237 2636
= 11306 11307
spec 4089 238 4090
spec 11308 11273 11309
subst 11276 11278 11237 11305 11310
+ 4660 11145
+ 231 11312
= 4296 2636
= 4295 0
+ 237 4659
+ 70 11316
+ 70 11317
+ 238 11318
+ 341 11319
= 4305 0
+ 341 11318
+ 238 11322
= 4313 10175
= 4312 0
+ 341 11317
+ 70 11326
= 4319 10180
= 4318 0
+ 341 11316
+ 70 11330
= 4325 10180
spec 4291 4659 4292
refl 11331
law 11334
subst 11332 11330 11271 11333 11335
+ 340 10180
+ 422 2705
= 11337 11338
spec 2712 70 2713
spec 11339 11316 11340
subst 11329 11331 11272 11336 11341
refl 11327
law 11343
subst 11328 11326 11272 11342 11344
spec 11339 11317 11340
subst 11325 11327 11273 11345 11346
refl 11323
law 11348
subst 11324 11322 11273 11347 11349
+ 340 10175
+ 237 2705
= 11351 11352
spec 2712 238 2713
spec 11353 11318 11354
subst 11321 11323 11274 11350 11355
+ 4659 11145
+ 341 11357
= 4358 2705
= 4357 0
+ 237 4658
+ 70 11361
+ 70 11362
+ 238 11363
+ 349 11364
= 4367 0
+ 349 11363
+ 238 11367
= 4375 10175
= 4374 0
+ 349 11362
+ 70 11371
= 4381 10180
= 4380 0
+ 349 11361
+ 70 11375
= 4387 10180
spec 10758 4658 10759
refl 11376
law 11379
subst 11377 11375 11316 11378 11380
spec 10767 11361 10768
subst 11374 11376 11317 11381 11382
refl 11372
law 11384
subst 11373 11371 11317 11383 11385
spec 10767 11362 10768
subst 11370 11372 11318 11386 11387
refl 11368
law 11389
subst 11369 11367 11318 11388 11390
spec 10781 11363 10782
subst 11366 11368 11319 11391 11392
+ 4658 11145
+ 349 11394
= 4420 4153
= 4419 0
+ 237 340
+ 70 11398
+ 70 11399
+ 238 11400
+ 349 11401
= 4429 0
+ 349 11400
+ 238 11404
= 4437 10175
= 4436 0
+ 349 11399
+ 70 11408
= 4443 10180
= 4442 0
+ 349 11398
+ 70 11412
= 4449 10180
spec 10758 340 10759
refl 11413
law 11416
subst 11414 11412 11361 11415 11417
spec 10767 11398 10768
subst 11411 11413 11362 11418 11419
refl 11409
law 11421
subst 11410 11408 11362 11420 11422
spec 10767 11399 10768
subst 11407 11409 11363 11423 11424
refl 11405
law 11426
subst 11406 11404 11363 11425 11427
spec 10781 11400 10782
subst 11403 11405 11364 11428 11429
+ 340 11145
+ 349 11431
= 4470 4153
= 4469 0
+ 340 11144
+ 238 11435
= 4476 10175
= 4475 0
+ 340 11143
+ 70 11439
= 4482 10180
= 4481 0
+ 340 237
+ 70 11443
= 4488 10180
spec 7345 237 7346
refl 11444
law 11447
subst 11445 11443 11398 11446 11448
+ 446 10180
+ 422 2709
= 11450 11451
spec 2819 70 2820
spec 11452 237 11453
subst 11442 11444 11399 11449 11454
refl 11440
law 11456
subst 11441 11439 11399 11455 11457
spec 11452 11143 11453
subst 11438 11440 11400 11458 11459
refl 11436
law 11461
subst 11437 11435 11400 11460 11462
+ 446 10175
+ 237 2709
= 11464 11465
spec 2819 238 2820
spec 11466 11144 11467
subst 11434 11436 11401 11463 11468
refl 11432
law 11470
subst 11433 11431 11401 11469 11471
+ 2533 0
= 11473 6851
spec 6800 340 6801
spec 11474 11145 11475
subst 11397 11432 11402 11472 11476
subst 11397 11402 11364 11430 11477
refl 11395
law 11479
subst 11396 11394 11364 11478 11480
+ 2534 0
+ 452 11473
= 11482 11483
spec 6800 4658 6801
spec 11484 11145 11485
subst 11360 11395 11365 11481 11486
subst 11360 11365 11319 11393 11487
refl 11358
law 11489
subst 11359 11357 11319 11488 11490
+ 2559 0
+ 340 11482
= 11492 11493
spec 3289 4659 3290
spec 11494 11145 11495
subst 11315 11358 11320 11491 11496
subst 11315 11320 11274 11356 11497
refl 11313
law 11499
subst 11314 11312 11274 11498 11500
+ 2560 0
+ 341 11492
= 11502 11503
spec 3329 4660 3330
spec 11504 11145 11505
subst 11270 11313 11275 11501 11506
subst 11270 11275 11237 11311 11507
refl 11268
law 11509
subst 11269 11267 11237 11508 11510
+ 2561 0
+ 418 11502
= 11512 11513
spec 8788 10156 8789
spec 11514 11145 11515
subst 11233 11268 11238 11511 11516
subst 11233 11238 11200 11266 11517
refl 11231
law 11519
subst 11232 11230 11200 11518 11520
+ 2562 0
+ 418 11512
= 11522 11523
spec 8788 10157 8789
spec 11524 11145 11525
subst 11196 11231 11201 11521 11526
subst 11196 11201 11151 11229 11527
refl 11194
law 11529
subst 11195 11193 11151 11528 11530
+ 2563 0
+ 231 11522
= 11532 11533
spec 3344 10158 3345
spec 11534 11145 11535
subst 11147 11194 11152 11531 11536
subst 11147 11152 10163 11192 11537
+ 10159 293
= 4557 11532
= 262 0
* 16 16
= 4561 0
+ 238 70
+ 11544 11143
+ 4564 0
+ 237 10180
= 11546 11547
+ 232 8
+ 11549 0
+ 232 11
= 11550 11551
all 11552
spec 26 238 617
spec 11553 70 11554
spec 11548 11143 11555
* 0 16
* 8 16
+ 11557 11558
= 4574 0
+ 11544 11558
= 4579 11546
= 4573 0
+ 65 237
+ 0 232
= 4583 11565
= 76 9990
spec 72 8 617
spec 11567 0 11568
refl 11564
law 11570
subst 11566 65 70 11569 11571
spec 4615 0 4616
spec 78 8 11573
subst 11563 11564 11143 11572 11574
refl 11561
law 11576
subst 11562 11558 11143 11575 11577
+ 0 4573
= 4574 11579
* 8 11
+ 237 65
= 11581 11582
spec 80 0 617
spec 79 0 11584
spec 11583 8 11585
refl 11559
law 11587
subst 11580 11557 11544 11586 11588
subst 11560 11561 11545 11578 11589
* 566 0
+ 65 76
= 11591 11592
spec 86 0 617
spec 85 8 11594
spec 11593 16 11595
subst 11543 11559 11545 11590 11596
subst 11543 11545 11145 11556 11597
* 16 11
= 4635 11591
= 28 45
spec 18 8 617
spec 11601 0 11602
refl 11599
law 11604
subst 11600 11 16 11603 11605
* 0 21
= 262 11607
refl 293
law 11609
subst 11608 11 16 11603 11610
subst 11541 11599 11542 11606 11611
subst 11541 11542 11145 11598 11612
refl 11539
law 11614
subst 11540 293 11145 11613 11615
+ 0 262
= 464 11617
= 463 0
+ 4660 4053
= 4657 0
+ 231 4659
+ 242 11622
+ 242 11623
+ 232 11624
+ 341 11625
= 4667 0
+ 341 11624
+ 232 11628
= 4675 2629
= 4674 0
+ 341 11623
+ 242 11632
= 4681 8610
= 4680 0
+ 341 11622
+ 242 11636
= 4687 8610
spec 7917 4659 7918
refl 11637
law 11640
subst 11638 11636 10156 11639 11641
+ 340 8610
+ 418 2705
= 11643 11644
spec 2712 242 2713
spec 11645 11622 11646
subst 11635 11637 10157 11642 11647
refl 11633
law 11649
subst 11634 11632 10157 11648 11650
spec 11645 11623 11646
subst 11631 11633 10158 11651 11652
refl 11629
law 11654
subst 11630 11628 10158 11653 11655
spec 4269 11624 4270
subst 11627 11629 10159 11656 11657
+ 4659 4053
+ 341 11659
= 4716 2705
= 4715 0
+ 231 4658
+ 242 11663
+ 242 11664
+ 232 11665
+ 349 11666
= 4725 0
+ 349 11665
+ 232 11669
= 4733 2629
= 4732 0
+ 349 11664
+ 242 11673
= 4739 8610
= 4738 0
+ 349 11663
+ 242 11677
= 4745 8610
spec 6742 4658 6743
refl 11678
law 11681
subst 11679 11677 11622 11680 11682
spec 8712 11663 8713
subst 11676 11678 11623 11683 11684
refl 11674
law 11686
subst 11675 11673 11623 11685 11687
spec 8712 11664 8713
subst 11672 11674 11624 11688 11689
refl 11670
law 11691
subst 11671 11669 11624 11690 11692
spec 10749 11665 10750
subst 11668 11670 11625 11693 11694
+ 4658 4053
+ 349 11696
= 4774 4153
= 4773 0
+ 242 7908
+ 242 11700
+ 232 11701
+ 349 11702
= 4783 0
+ 349 11701
+ 232 11705
= 4791 2629
= 4790 0
+ 349 11700
+ 242 11709
= 4797 8610
= 4796 0
+ 349 7908
+ 242 11713
= 4803 8610
spec 6742 340 6743
refl 11714
law 11717
subst 11715 11713 11663 11716 11718
spec 8712 7908 8713
subst 11712 11714 11664 11719 11720
refl 11710
law 11722
subst 11711 11709 11664 11721 11723
spec 8712 11700 8713
subst 11708 11710 11665 11724 11725
refl 11706
law 11727
subst 11707 11705 11665 11726 11728
spec 10749 11701 10750
subst 11704 11706 11666 11729 11730
+ 340 4053
+ 349 11732
= 4824 4153
= 4823 0
+ 340 4052
+ 232 11736
= 4830 2629
= 4829 0
+ 340 4051
+ 242 11740
= 4836 8610
= 4835 0
+ 242 7929
= 4841 8610
refl 11744
law 11746
subst 11745 7929 7908 7932 11747
+ 446 8610
+ 418 2709
= 11749 11750
spec 2819 242 2820
spec 11751 231 11752
subst 11743 11744 11700 11748 11753
refl 11741
law 11755
subst 11742 11740 11700 11754 11756
spec 11751 4051 11752
subst 11739 11741 11701 11757 11758
refl 11737
law 11760
subst 11738 11736 11701 11759 11761
spec 4331 4052 4332
subst 11735 11737 11702 11762 11763
refl 11733
law 11765
subst 11734 11732 11702 11764 11766
spec 11474 4053 11475
subst 11699 11733 11703 11767 11768
subst 11699 11703 11666 11731 11769
refl 11697
law 11771
subst 11698 11696 11666 11770 11772
spec 11484 4053 11485
subst 11662 11697 11667 11773 11774
subst 11662 11667 11625 11695 11775
refl 11660
law 11777
subst 11661 11659 11625 11776 11778
spec 11494 4053 11495
subst 11621 11660 11626 11779 11780
subst 11621 11626 10159 11658 11781
+ 4660 359
= 4883 11492
= 462 0
= 4888 0
+ 4566 4051
+ 4892 0
= 11788 10191
spec 3344 242 3345
spec 11789 4051 11790
= 4902 0
= 4907 11788
= 4901 0
= 4911 7969
refl 4584
law 11796
subst 11795 243 242 9007 11797
* 122 108
+ 343 300
= 11799 11800
spec 4940 20 4941
spec 11801 107 11802
subst 11794 4584 4051 11798 11803
refl 4580
law 11805
subst 11793 4576 4051 11804 11806
+ 0 4901
= 4902 11808
* 107 108
+ 231 234
= 11810 11811
spec 4599 20 4600
spec 11812 107 11813
refl 4577
law 11815
subst 11809 4575 4566 11814 11816
subst 11792 4580 11787 11807 11817
* 4887 0
+ 234 300
= 11819 11820
* 220 0
+ 300 65
= 11822 11823
all 11824
spec 86 20 617
spec 11825 107 11826
spec 11821 843 11827
subst 11786 4577 11787 11818 11828
subst 11786 11787 4053 11791 11829
= 4960 11819
spec 847 20 848
refl 4636
law 11833
subst 11831 358 843 11832 11834
* 0 217
= 462 11836
refl 359
law 11838
subst 11837 358 843 11832 11839
subst 11785 4636 4562 11835 11840
subst 11785 4562 4053 11830 11841
refl 11783
law 11843
subst 11784 359 4053 11842 11844
+ 0 462
= 463 11846
= 461 0
= 4984 0
+ 4894 4658
+ 4988 0
= 11851 6731
spec 3289 349 3290
spec 11852 4658 11853
= 4998 0
= 5003 11851
= 4997 0
= 5007 7344
refl 4912
law 11859
subst 11858 334 349 6908 11860
* 273 219
+ 435 670
= 11862 11863
spec 5035 122 5036
spec 11864 215 11865
subst 11857 4912 4658 11861 11866
refl 4908
law 11868
subst 11856 4904 4658 11867 11869
+ 0 4997
= 4998 11871
* 215 219
+ 340 304
= 11873 11874
spec 4924 122 4925
spec 11875 215 11876
refl 4905
law 11878
subst 11872 4903 4894 11877 11879
subst 11855 4908 11850 11870 11880
* 4983 0
+ 304 670
= 11882 11883
* 1520 0
+ 670 65
= 11885 11886
all 11887
spec 86 122 617
spec 11888 215 11889
spec 11884 4889 11890
subst 11849 4905 11850 11881 11891
subst 11849 11850 4660 11854 11892
= 5056 11882
+ 0 273
= 789 11895
spec 18 215 617
spec 11896 122 11897
refl 4961
law 11899
subst 11894 356 4889 11898 11900
* 0 274
= 461 11902
refl 357
law 11904
subst 11903 356 4889 11898 11905
subst 11848 4961 4890 11901 11906
subst 11848 4890 4660 11893 11907
refl 360
law 11909
subst 11847 357 4660 11908 11910
subst 11619 11783 11620 11845 11911
subst 11619 11620 10159 11782 11912
refl 361
law 11914
subst 11618 360 10159 11913 11915
subst 1810 11539 11146 11616 11916
subst 1810 11146 10163 11538 11917
refl 11141
law 11919
subst 11142 361 10163 11918 11920
+ 0 464
= 2500 11922
refl 362
law 11924
subst 11923 355 8597 9101 11925
subst 9566 11141 10164 11921 11926
subst 9566 10164 10154 11140 11927
subst 10155 362 10154 11928 11925
= 10132 11922
= 10131 0
+ 1 8597
spec 6 8597 617
+ 1 355
+ 1 2499
= 11935 5
refl 11934
law 11937
subst 11936 355 8597 9101 11938
+ 0 2499
= 10131 11940
= 10130 0
* 1 7486
spec 55 7486 617
= 10130 54
refl 10127
law 11946
subst 11945 347 7486 8058 11947
subst 11942 11943 1 11944 11948
refl 10128
law 11950
subst 11941 10127 1 11949 11951
subst 11931 11934 11932 11939 11952
subst 11931 11932 8597 11933 11953
refl 10129
law 11955
subst 11930 10128 8597 11954 11956
subst 10133 11141 10164 11921 11957
subst 10133 10164 10154 11140 11958
subst 10133 10154 362 11929 11959
+ 342 233
* 216 216
+ 11962 462
+ 11961 11963
+ 11964 1
+ 350 244
* 217 216
* 216 217
+ 11967 11968
+ 11966 11969
+ 11970 361
= 11965 11971
+ 10121 11970
+ 10128 11964
= 11973 11974
+ 453 419
* 356 442
* 442 356
+ 11977 11978
+ 11976 11979
+ 10124 11980
+ 447 412
* 442 442
+ 11983 357
+ 11982 11984
+ 10131 11985
= 11981 11986
+ 11985 0
+ 11980 464
= 11988 11989
+ 10124 0
= 11991 10132
imp 11990 11992
imp 11987 11993
* 1 549
+ 2528 11995
+ 545 350
* 274 272
* 272 274
+ 11998 11999
+ 11997 12000
+ 11996 12001
* 1 541
+ 12003 2522
+ 537 342
* 272 272
+ 12006 461
+ 12005 12007
+ 12004 12008
= 12002 12009
+ 12008 0
+ 12001 8
= 12011 12012
+ 11996 0
+ 12004 8
= 12014 12015
imp 12013 12016
imp 12010 12017
all 12018
* 1 1095
+ 6949 12020
+ 12021 20
* 1 770
+ 12023 6950
+ 766 447
* 1379 1379
+ 12026 1855
+ 12025 12027
+ 12024 12028
= 12022 12029
+ 12028 0
= 12031 21
+ 12021 0
+ 12024 8
= 12033 12034
imp 12032 12035
imp 12030 12036
all 12037
all 12038
* 230 1112
* 1 1115
+ 12040 12041
+ 12042 20
* 1 1112
+ 12044 9540
+ 12045 107
= 12043 12046
+ 12042 0
+ 12045 8
= 12048 12049
imp 203 12050
imp 12047 12051
all 12052
all 12053
all 12054
* 230 1137
+ 1132 989
* 1 12057
+ 12056 12058
+ 12059 20
= 12060 217
+ 12059 0
= 12062 220
imp 203 12063
imp 12061 12064
all 12065
all 12066
all 12067
all 12068
spec 228 10121 617
spec 12069 10128 12070
spec 12055 11964 12071
spec 12039 11970 12072
spec 12019 361 12073
spec 11994 1 12074
+ 334 670
+ 447 12076
+ 341 238
+ 12077 12078
* 230 12079
+ 454 304
+ 453 12081
+ 9004 300
+ 12082 12083
* 1 12084
+ 12080 12085
+ 453 12083
* 356 789
* 789 356
+ 12088 12089
+ 12087 12090
+ 12086 12091
* 1 12079
* 230 12084
+ 12093 12094
+ 447 12078
* 789 789
+ 12097 357
+ 12096 12098
+ 12095 12099
= 12092 12100
+ 537 1411
+ 12102 239
* 230 12103
+ 545 1416
+ 12105 247
* 1 12106
+ 12104 12107
+ 545 247
* 1520 1519
* 1519 1520
+ 12110 12111
+ 12109 12112
+ 12108 12113
* 1 12103
* 230 12106
+ 12115 12116
+ 537 239
* 1519 1519
* 1520 1520
+ 12119 12120
+ 12118 12121
+ 12117 12122
= 12114 12123
all 12124
+ 765 232
+ 75 1429
+ 12126 12127
+ 12128 239
* 230 12129
* 20 764
+ 12131 1564
+ 1434 76
+ 12132 12133
+ 12134 247
* 1 12135
+ 12130 12136
+ 12132 247
* 21 1369
* 1369 21
+ 12139 12140
+ 12138 12141
+ 12137 12142
* 1 12129
* 230 12135
+ 12144 12145
+ 12126 239
* 1369 1369
+ 12148 262
+ 12147 12149
+ 12146 12150
= 12143 12151
all 12152
all 12153
spec 269 215 617
spec 12154 122 12155
spec 12125 107 12156
spec 12101 20 12157
mp 11975 12075 12158
+ 361 1
+ 2150 1
+ 12161 361
= 12160 12162
+ 11964 12161
= 12164 11971
+ 11985 12161
= 12166 11989
+ 464 0
+ 12161 464
= 12168 12169
imp 12170 11990
imp 12167 12171
+ 12008 12161
+ 12001 2508
= 12173 12174
+ 12161 8
= 2509 12176
imp 12177 12013
imp 12175 12178
all 12179
+ 12028 20
+ 989 453
* 1724 1379
* 1379 1724
+ 12183 12184
+ 12182 12185
+ 1877 462
+ 12186 12187
= 12181 12188
+ 12187 0
= 12190 21
+ 12186 8
= 12031 12192
imp 12191 12193
imp 12189 12194
all 12195
all 12196
+ 1010 537
* 1391 1391
+ 12199 1876
+ 12198 12200
+ 12201 20
+ 1018 545
* 1875 1391
* 1391 1875
+ 12204 12205
+ 12203 12206
+ 12207 107
= 12202 12208
+ 12201 0
+ 12207 8
= 12210 12211
imp 203 12212
imp 12209 12213
all 12214
all 12215
all 12216
+ 1122 766
* 1407 1407
+ 12219 1908
+ 12218 12220
+ 12221 20
= 12222 217
+ 12221 0
= 12224 220
imp 203 12225
imp 12223 12226
all 12227
all 12228
all 12229
all 12230
spec 228 11964 617
spec 12231 11970 12232
spec 12217 361 12233
spec 12197 12161 12234
spec 12180 361 12235
spec 12172 1 12236
+ 11963 1
+ 11969 293
= 12238 12239
+ 11961 2150
+ 11966 360
= 12241 12242
+ 11982 2150
+ 11976 463
= 12244 12245
+ 11984 0
+ 11979 262
= 12247 12248
+ 2150 0
+ 11985 12250
= 12251 11989
imp 12249 12252
imp 12246 12253
+ 12005 2150
+ 11997 1856
= 12255 12256
+ 12007 0
+ 12000 8
= 12258 12259
+ 12008 12250
+ 1856 8
+ 12001 12262
= 12261 12263
imp 12260 12264
imp 12257 12265
all 12266
+ 12025 2150
+ 12182 1877
= 12268 12269
+ 12027 0
= 12271 21
+ 12028 12250
+ 12182 20
+ 1877 8
+ 12274 12275
= 12273 12276
imp 12272 12277
imp 12270 12278
all 12279
all 12280
+ 12198 2150
+ 1908 1855
+ 12203 12283
= 12282 12284
+ 12198 107
+ 12286 12250
+ 12203 20
+ 12283 8
+ 12288 12289
= 12287 12290
imp 203 12291
imp 12285 12292
all 12293
all 12294
all 12295
+ 12218 122
+ 1129 989
+ 1937 1876
+ 12298 12299
= 12297 12300
+ 12218 107
+ 12302 123
+ 12298 20
+ 12299 8
+ 12304 12305
= 12303 12306
imp 203 12307
imp 12301 12308
all 12309
all 12310
all 12311
all 12312
+ 1150 1010
+ 12314 122
+ 1157 1018
+ 12316 215
= 12315 12317
+ 12314 107
+ 12319 123
+ 12316 20
+ 12321 279
= 12320 12322
imp 203 12323
imp 12318 12324
all 12325
all 12326
all 12327
all 12328
all 12329
+ 1177 1122
+ 12331 122
= 12332 274
+ 12331 107
+ 12334 123
= 12335 280
imp 203 12336
imp 12333 12337
all 12338
all 12339
all 12340
all 12341
all 12342
all 12343
spec 290 11961 617
spec 12344 11966 12345
spec 12330 360 12346
spec 12313 2150 12347
spec 12296 11963 12348
spec 12281 11969 12349
spec 12267 293 12350
spec 12254 1 12351
+ 233 1
+ 244 359
= 12353 12354
+ 342 1
+ 350 357
= 12356 12357
+ 447 1
+ 453 461
= 12359 12360
+ 412 0
+ 419 462
= 12362 12363
+ 11982 5
= 12365 12245
imp 12364 12366
imp 12361 12367
+ 537 1
+ 545 1855
= 12369 12370
+ 342 0
+ 350 8
= 12372 12373
+ 12005 5
+ 1855 8
+ 11997 12376
= 12375 12377
imp 12374 12378
imp 12371 12379
all 12380
+ 766 1
+ 989 1876
= 12382 12383
= 1090 21
+ 12025 5
+ 989 20
+ 1876 8
+ 12387 12388
= 12386 12389
imp 12385 12390
imp 12384 12391
all 12392
all 12393
+ 1010 1
+ 1018 1908
= 12395 12396
+ 1010 107
+ 12398 5
+ 1018 20
+ 1908 8
+ 12400 12401
= 12399 12402
imp 203 12403
imp 12397 12404
all 12405
all 12406
all 12407
+ 1122 122
+ 1129 1937
= 12409 12410
+ 1122 107
+ 12412 123
+ 1937 8
+ 1294 12414
= 12413 12415
imp 203 12416
imp 12411 12417
all 12418
all 12419
all 12420
all 12421
+ 1150 122
+ 1157 215
= 12423 12424
+ 1305 123
+ 1308 279
= 12426 12427
imp 203 12428
imp 12425 12429
all 12430
all 12431
all 12432
all 12433
all 12434
= 1317 274
= 1321 280
imp 203 12437
imp 12436 12438
all 12439
all 12440
all 12441
all 12442
all 12443
all 12444
spec 290 342 617
spec 12445 350 12446
spec 12435 357 12447
spec 12422 1 12448
spec 12408 233 12449
spec 12394 244 12450
spec 12381 359 12451
spec 12368 1 12452
= 670 1
+ 446 238
+ 12455 1
+ 3993 670
+ 12457 12097
= 12456 12458
imp 12454 12459
spec 297 215 617
spec 12460 122 12461
mp 335 12462 617
mp 12358 12453 12463
= 300 1
+ 12078 1
* 123 123
+ 12083 12467
= 12466 12468
imp 12465 12469
spec 297 107 617
spec 12470 20 12471
mp 336 12472 617
mp 12355 12464 12473
mp 12243 12352 12474
+ 11963 247
+ 11969 239
= 12476 12477
+ 11984 423
+ 11979 415
= 12479 12480
+ 415 0
+ 423 262
= 12482 12483
imp 12484 12249
imp 12481 12485
+ 12007 244
+ 12000 233
= 12487 12488
+ 233 0
+ 244 8
= 12490 12491
imp 12492 12260
imp 12489 12493
all 12494
+ 12027 20
+ 12185 412
= 12496 12497
= 12362 21
+ 12185 8
= 12271 12500
imp 12499 12501
imp 12498 12502
all 12503
all 12504
+ 12200 20
+ 12206 107
= 12506 12507
+ 12200 0
+ 12206 8
= 12509 12510
imp 203 12511
imp 12508 12512
all 12513
all 12514
all 12515
+ 12220 20
= 12517 217
+ 12220 0
= 12519 220
imp 203 12520
imp 12518 12521
all 12522
all 12523
all 12524
all 12525
spec 228 11963 617
spec 12526 11969 12527
spec 12516 239 12528
spec 12505 247 12529
spec 12495 293 12530
spec 12486 1 12531
+ 11984 1548
+ 11979 1550
= 12533 12534
imp 9598 12535
imp 445 12536
+ 272 20
= 12538 1850
+ 12007 235
+ 12000 245
= 12540 12541
imp 9608 12542
imp 12539 12543
all 12544
+ 1379 107
+ 1724 122
= 12546 12547
= 6946 21
* 1724 20
+ 12026 12550
+ 12551 1562
* 1379 20
+ 12183 12553
+ 12554 1566
= 12552 12555
imp 12549 12556
imp 12548 12557
all 12558
all 12559
+ 1391 122
+ 1875 215
= 12561 12562
* 1391 107
* 1875 20
+ 12564 12565
+ 12566 305
* 1875 107
* 1391 20
+ 12568 12569
+ 12570 301
= 12567 12571
imp 203 12572
imp 12563 12573
all 12574
all 12575
all 12576
+ 1407 122
+ 1907 273
= 12578 12579
* 1407 107
* 1907 20
+ 12581 12582
+ 12583 1588
* 1907 107
* 1407 20
+ 12585 12586
+ 12587 1591
= 12584 12588
imp 203 12589
imp 12580 12590
all 12591
all 12592
all 12593
all 12594
+ 1425 122
+ 1936 215
= 12596 12597
* 1425 107
* 1936 20
+ 12599 12600
+ 12601 305
* 1936 107
* 1425 20
+ 12603 12604
+ 12605 301
= 12602 12606
imp 203 12607
imp 12598 12608
all 12609
all 12610
all 12611
all 12612
all 12613
+ 1175 1003
+ 12615 122
= 12616 274
* 12615 107
+ 12618 316
+ 12619 305
* 12615 20
+ 319 12621
+ 12622 301
= 12620 12623
imp 203 12624
imp 12617 12625
all 12626
all 12627
all 12628
all 12629
all 12630
all 12631
spec 332 216 617
spec 12632 217 12633
spec 12614 8 12634
spec 12595 0 12635
spec 12577 216 12636
spec 12560 217 12637
spec 12545 8 12638
spec 12537 0 12639
mp 339 12640 617
mp 339 12641 617
mp 12478 12532 12642
+ 232 238
+ 12644 1
+ 9990 76
+ 12646 9599
= 12645 12647
imp 9597 12648
spec 297 8 617
spec 12649 0 12650
mp 202 12651 617
mp 295 12643 12652
mp 12240 12475 12653
mp 12165 12237 12654
+ 464 1
= 12656 0
= 0 12169
= 12169 0
+ 1 10163
spec 6 10163 617
+ 1 361
+ 1 464
= 12663 5
refl 12662
law 12665
subst 12664 361 10163 11918 12666
= 12169 11922
= 12161 0
add0 1
law 12670
= 12161 2
refl 12161
law 12673
subst 12672 2150 1 12671 12674
subst 12669 2150 1 12671 12675
refl 12162
law 12677
subst 12668 12161 1 12676 12678
subst 12659 12662 12660 12667 12679
subst 12659 12660 10163 12661 12680
subst 12658 12162 10163 12681 12678
+ 10163 1
add0 10163
law 12684
= 12656 2
refl 12160
law 12687
subst 12686 361 10163 11918 12688
subst 12657 12683 10163 12685 12689
subst 12657 10163 12162 12682 12690
mp 12163 12655 12691
mp 11972 12159 12692
subst 10126 10129 362 11960 12693
= 0 10125
= 10125 2
= 10124 0
+ 7194 10120
+ 7209 10123
= 12699 7456
= 10123 0
* 1 8603
spec 55 8603 617
= 10123 54
refl 10120
law 12705
subst 12704 354 8603 9091 12706
subst 12701 12702 1 12703 12707
refl 12698
law 12709
subst 12700 10120 1 12708 12710
+ 0 10123
= 10124 12712
refl 10121
law 12714
subst 12713 348 7194 8455 12715
subst 12697 12698 7465 12711 12716
subst 12697 7465 7194 7471 12717
refl 10122
law 12719
subst 12696 10121 7194 12718 12720
subst 10126 7465 7194 7471 12721
subst 12695 10122 7194 12722 12720
subst 8071 7194 10122 12723 8455
subst 8071 10122 362 12694 12724
intro 12725
intro 12726
intro 12727
intro 12728
gen 12729
gen 12730
gen 12731
gen 12732
gen 12733
gen 12734
mp 373 10119 12735
intro 12736
+ 352 305
+ 345 301
= 12738 12739
+ 317 345
+ 321 352
= 12741 12742
+ 981 315
+ 12744 448
+ 538 1576
+ 12746 455
= 12745 12747
+ 455 0
+ 316 299
+ 448 12750
= 12749 12751
+ 12744 0
+ 12746 12750
= 12753 12754
imp 12752 12755
imp 12748 12756
+ 1020 539
+ 1012 547
= 12758 12759
+ 547 0
+ 539 8
= 12761 12762
+ 1020 0
+ 1012 8
= 12764 12765
imp 12763 12766
imp 12760 12767
all 12768
+ 1044 1019
+ 12770 20
+ 1100 1046
+ 12772 1086
= 12771 12773
= 1490 21
+ 12770 0
+ 12772 8
= 12776 12777
imp 12775 12778
imp 12774 12779
all 12780
all 12781
* 1148 271
+ 12783 1044
+ 12784 20
* 1148 273
+ 1123 12786
+ 12787 107
= 12785 12788
+ 12784 0
+ 12787 8
= 12790 12791
imp 203 12792
imp 12789 12793
all 12794
all 12795
all 12796
* 1175 764
+ 12798 12783
+ 12799 20
= 12800 217
+ 12799 0
= 12802 220
imp 203 12803
imp 12801 12804
all 12805
all 12806
all 12807
all 12808
spec 228 317 617
spec 12809 321 12810
spec 12797 352 12811
spec 12782 345 12812
spec 12769 301 12813
spec 12757 305 12814
= 1379 1724
+ 981 692
+ 12817 12076
+ 538 1429
+ 12819 12081
= 12818 12820
imp 12816 12821
= 1391 1875
* 1003 8
+ 12824 1429
+ 12825 1411
* 1003 0
+ 1434 12827
+ 12828 1416
= 12826 12829
imp 12823 12830
all 12831
= 1032 1907
* 1031 8
+ 12834 12827
+ 12835 12127
* 1031 0
+ 12824 12837
+ 12838 12133
= 12836 12839
imp 12833 12840
all 12841
all 12842
= 7001 1923
* 1148 8
+ 12845 12837
+ 12846 235
* 1148 0
+ 12834 12848
+ 12849 245
= 12847 12850
imp 12844 12851
all 12852
all 12853
all 12854
+ 1175 20
= 12856 217
* 1175 8
+ 12858 300
+ 12859 235
* 1175 0
+ 303 12861
+ 12862 245
= 12860 12863
imp 12857 12864
all 12865
all 12866
all 12867
all 12868
spec 313 271 617
spec 12869 273 12870
spec 12855 215 12871
spec 12843 122 12872
spec 12832 107 12873
spec 12822 20 12874
mp 275 12875 617
mp 12743 12815 12876
+ 9055 305
+ 7979 301
= 12878 12879
+ 352 7979
+ 345 9055
= 12881 12882
+ 455 6833
+ 448 3985
= 12884 12885
+ 3985 0
+ 6833 12750
= 12887 12888
imp 12889 12752
imp 12886 12890
+ 547 6835
+ 2591 993
+ 539 12893
= 12892 12894
+ 12893 0
+ 6835 8
= 12896 12897
imp 12898 12763
imp 12895 12899
all 12900
+ 1086 20
+ 3474 2591
+ 768 12903
= 12902 12904
+ 12903 0
= 12906 21
+ 768 8
= 1490 12908
imp 12907 12909
imp 12905 12910
all 12911
all 12912
+ 1105 20
+ 1101 107
= 12914 12915
imp 203 1497
imp 12916 12917
all 12918
all 12919
all 12920
+ 1131 20
= 12922 217
= 1501 220
imp 203 12924
imp 12923 12925
all 12926
all 12927
all 12928
all 12929
spec 228 352 617
spec 12930 345 12931
spec 12921 9055 12932
spec 12913 7979 12933
spec 12901 301 12934
spec 12891 305 12935
= 12884 0
+ 418 2532
+ 7183 12938
+ 8587 12939
= 0 12885
= 12885 0
+ 7979 9017
+ 6833 3935
= 12944 0
+ 8587 12938
+ 7183 12946
+ 6675 8625
+ 2532 7241
= 12948 12949
spec 7247 8587 7248
spec 12950 12938 12951
+ 418 9017
+ 7183 12953
+ 349 3935
+ 6675 12955
= 12956 7241
+ 349 8625
+ 2532 2643
= 12958 12959
spec 4156 8587 4157
spec 12960 2532 12961
refl 12954
law 12963
subst 12957 12953 12946 12962 12964
+ 6833 0
= 12966 8146
spec 7427 418 7428
spec 12967 9017 12968
subst 12945 12954 12947 12965 12969
subst 12945 12947 12940 12952 12970
+ 7979 9055
+ 6833 3985
= 12973 12966
refl 12972
law 12975
subst 12974 9055 9017 9059 12976
+ 0 3985
= 12885 12978
refl 12882
law 12980
subst 12979 345 7979 8042 12981
subst 12942 12972 12943 12977 12982
subst 12942 12943 12940 12971 12983
subst 12941 12882 12940 12984 12981
+ 9017 7979
+ 3935 6833
= 12987 0
+ 2532 7979
+ 8587 12989
+ 993 6833
+ 2532 12991
= 12992 8625
= 12991 0
+ 2532 418
+ 7183 12995
+ 993 349
+ 6675 12997
= 12998 7241
spec 9057 418 9058
refl 12996
law 13001
subst 12999 12995 12938 13000 13002
+ 993 7241
+ 6675 2702
= 13004 13005
spec 3436 7183 3437
spec 13006 418 13007
subst 12994 12996 12939 13003 13008
refl 12990
law 13010
subst 12993 12989 12939 13009 13011
+ 3935 0
= 13013 8654
spec 8775 2532 8776
spec 13014 7979 13015
subst 12988 12990 12940 13012 13016
+ 0 6833
= 12884 13018
refl 12881
law 13020
subst 13019 352 9017 9072 13021
subst 12937 12986 12940 13017 13022
subst 12937 12940 12882 12985 13023
mp 12883 12936 13024
* 8 215
+ 13026 9004
+ 13027 305
* 8 122
+ 3922 13029
+ 13030 301
= 13028 13031
+ 9055 13030
+ 7979 13027
= 13033 13034
* 8 273
+ 13036 7183
+ 3985 13037
+ 9626 13026
+ 6833 13039
= 13038 13040
+ 13039 0
+ 13037 12750
= 13042 13043
imp 13044 12889
imp 13041 13045
+ 697 6675
+ 12893 13047
+ 1902 9626
+ 6835 13049
= 13048 13050
+ 13049 0
+ 13047 8
= 13052 13053
imp 13054 12898
imp 13051 13055
all 13056
+ 12903 20
+ 6703 543
* 122 764
+ 13060 1902
+ 13059 13061
= 13058 13062
+ 13061 0
= 13064 21
+ 13059 8
= 12906 13066
imp 13065 13067
imp 13063 13068
all 13069
all 13070
* 271 1003
+ 13072 3474
+ 13073 20
* 273 1003
+ 13075 987
+ 13076 107
= 13074 13077
+ 13073 0
+ 13076 8
= 13079 13080
imp 203 13081
imp 13078 13082
all 13083
all 13084
all 13085
* 764 1031
+ 13087 13072
+ 13088 20
= 13089 217
+ 13088 0
= 13091 220
imp 203 13092
imp 13090 13093
all 13094
all 13095
all 13096
all 13097
spec 228 9055 617
spec 13098 7979 13099
spec 13086 13027 13100
spec 13071 13030 13101
spec 13057 301 13102
spec 13046 305 13103
= 220 358
+ 993 234
+ 13036 76
+ 13106 13107
+ 6675 300
+ 9626 65
+ 13109 13110
= 13108 13111
imp 13105 13112
= 278 356
+ 75 300
+ 676 13115
+ 303 76
+ 671 13117
= 13116 13118
imp 13114 13119
all 13120
all 13121
+ 1416 235
+ 1411 245
= 13123 13124
imp 532 13125
all 13126
all 13127
all 13128
= 976 217
+ 1435 235
+ 1430 245
= 13131 13132
imp 13130 13133
all 13134
all 13135
all 13136
all 13137
spec 313 107 617
spec 13138 20 13139
spec 13129 8 13140
spec 13122 0 13141
spec 309 215 13142
spec 13113 122 13143
mp 203 13144 617
mp 13035 13104 13145
+ 344 675
+ 13039 13147
= 13148 0
+ 13029 13026
+ 3922 13150
+ 9004 13151
= 0 13043
= 13043 0
+ 9004 13026
+ 13030 13155
+ 13026 9626
+ 13037 13157
= 13158 0
+ 9004 13150
+ 3922 13160
+ 13026 0
+ 13036 13162
+ 13036 0
+ 13026 13164
= 13163 13165
+ 697 11
+ 697 0
+ 8 13168
= 13167 13169
all 13170
spec 37 3922 617
spec 13171 9004 13172
spec 13166 13150 13173
+ 13029 13155
+ 3922 13175
+ 7183 13157
+ 13036 13177
= 13178 13164
+ 7183 13162
+ 7183 0
+ 13026 13181
= 13180 13182
+ 6675 11
+ 8 7241
= 13184 13185
all 13186
spec 37 13029 617
spec 13187 9004 13188
spec 13183 13026 13189
refl 13176
law 13191
subst 13179 13175 13160 13190 13192
+ 13037 0
+ 13036 13181
= 13194 13195
+ 697 8
+ 13197 0
= 13198 13167
all 13199
spec 26 3922 617
spec 13200 13029 13201
spec 13196 13155 13202
subst 13159 13176 13161 13193 13203
subst 13159 13161 13152 13174 13204
= 13043 13194
= 12750 0
+ 9626 0
+ 0 9626
= 13208 13209
spec 18 13026 617
spec 13210 9004 13211
+ 13026 300
+ 9626 299
= 13214 13208
spec 3923 0 3924
refl 13213
law 13217
subst 13215 300 9004 13216 13218
+ 0 299
= 12750 13220
spec 3994 8 3995
refl 301
law 13223
subst 13221 299 13026 13222 13224
subst 13207 13213 13027 13219 13225
subst 13207 13027 13155 13212 13226
refl 13031
law 13228
subst 13206 301 13155 13227 13229
subst 13154 13156 13152 13205 13230
subst 13153 13031 13152 13231 13229
+ 13155 13030
+ 13157 13037
= 13234 0
+ 13026 13030
+ 9004 13236
+ 9626 13037
+ 13026 13238
= 13239 13162
= 13238 0
+ 13026 13029
+ 3922 13242
+ 9626 7183
+ 13036 13244
= 13245 13164
spec 13210 13029 13211
refl 13243
law 13248
subst 13246 13242 13150 13247 13249
+ 9626 13164
+ 13036 13208
= 13251 13252
+ 1902 11
+ 1902 0
+ 8 13255
= 13254 13256
all 13257
spec 37 13026 617
spec 13258 3922 13259
spec 13253 13029 13260
subst 13241 13243 13151 13250 13261
refl 13237
law 13263
subst 13240 13236 13151 13262 13264
+ 13157 0
+ 13026 13208
= 13266 13267
+ 9626 8
+ 13269 0
+ 9626 11
= 13270 13271
all 13272
spec 26 9004 617
spec 13273 13026 13274
spec 13268 13030 13275
subst 13235 13237 13152 13265 13276
+ 13155 305
+ 13157 13147
= 13279 13266
= 13147 0
+ 13029 3922
+ 0 7183
= 13181 13283
spec 18 13029 617
spec 13284 3922 13285
+ 13029 304
+ 7183 675
= 13288 13181
spec 3994 0 3995
refl 13287
law 13291
subst 13289 304 3922 13290 13292
+ 0 675
= 13147 13294
spec 3923 8 3924
refl 305
law 13297
subst 13295 303 13029 13296 13298
subst 13281 13287 13282 13293 13299
subst 13281 13282 13030 13286 13300
refl 13278
law 13302
subst 13280 305 13030 13301 13303
+ 0 13147
= 13148 13305
refl 13028
law 13307
subst 13306 13027 13155 13212 13308
subst 13149 13278 13233 13304 13309
subst 13149 13233 13152 13277 13310
subst 13149 13152 13031 13232 13311
mp 13032 13146 13312
mp 12880 13025 13313
mp 12740 12877 13314
intro 13315
intro 13316
gen 13317
gen 13318
gen 13319
gen 13320
gen 13321
gen 13322
gen 13323
gen 13324
mp 333 12737 13325
intro 13326
+ 12750 413
= 13328 0
* 216 8
* 217 0
+ 13330 13331
* 442 20
* 356 8
+ 13333 13334
= 13335 0
* 217 8
+ 13337 13331
* 356 20
+ 13339 13334
= 13340 0
* 216 0
+ 13337 13342
* 442 8
+ 13339 13344
= 13345 0
+ 9815 13029
+ 3922 13347
+ 9990 13348
+ 13147 420
= 0 13350
= 13350 0
+ 9990 9815
+ 13030 13353
+ 9815 8587
+ 13037 13355
= 13356 0
+ 9990 13347
+ 3922 13358
+ 9815 0
+ 13036 13360
+ 9815 13164
= 13361 13362
spec 13171 9990 13172
spec 13363 13347 13364
+ 13029 13353
+ 3922 13366
+ 7183 13355
+ 13036 13368
= 13369 13164
= 13368 0
+ 13029 9815
+ 9990 13372
+ 7183 8587
+ 9815 13374
= 13375 13360
spec 13284 9815 13285
refl 13373
law 13378
subst 13376 13372 13347 13377 13379
+ 7183 13360
+ 9815 13181
= 13381 13382
spec 13187 9990 13188
spec 13383 9815 13384
subst 13371 13373 13358 13380 13385
refl 13367
law 13387
subst 13370 13366 13358 13386 13388
spec 13196 13353 13202
subst 13357 13367 13359 13389 13390
subst 13357 13359 13349 13365 13391
+ 13030 245
+ 13037 420
= 13394 13194
= 420 0
+ 9815 9990
spec 9822 9990 9823
+ 9815 76
+ 8587 143
= 13400 9820
spec 4587 0 4588
refl 13399
law 13403
subst 13401 76 9990 13402 13404
+ 0 143
= 420 13406
refl 245
law 13408
subst 13407 143 9815 9827 13409
subst 13396 13399 13397 13405 13410
subst 13396 13397 13353 13398 13411
refl 13393
law 13413
subst 13395 245 13353 13412 13414
+ 0 420
= 13350 13416
refl 306
law 13418
subst 13417 305 13030 13301 13419
subst 13352 13393 13354 13415 13420
subst 13352 13354 13349 13392 13421
subst 13351 306 13349 13422 13419
+ 9990 3922
+ 13347 13424
+ 8587 7183
+ 9815 13036
+ 13426 13427
= 13428 0
+ 9990 13030
+ 9815 13430
+ 9815 13037
+ 8587 13432
= 13433 0
+ 9815 13030
+ 9990 13435
+ 8587 13037
+ 9815 13437
= 13438 13360
+ 8587 13164
+ 13036 9820
= 13440 13441
+ 2532 11
+ 8 8625
= 13443 13444
all 13445
spec 37 9815 617
spec 13446 3922 13447
spec 13442 13029 13448
refl 13436
law 13450
subst 13439 13435 13348 13449 13451
+ 8587 13360
+ 9815 9820
= 13453 13454
spec 13446 9990 13447
spec 13455 13030 13456
subst 13434 13436 13349 13452 13457
+ 13029 13424
+ 9815 13459
+ 7183 13427
+ 8587 13461
= 13462 9820
= 13461 0
+ 9990 13282
+ 7183 13036
+ 9815 13466
= 13467 13360
refl 13465
law 13469
subst 13468 13282 13030 13286 13470
spec 13383 3922 13384
subst 13464 13465 13430 13471 13472
refl 13460
law 13474
subst 13463 13459 13430 13473 13475
+ 13426 0
+ 8587 13181
= 13477 13478
+ 2532 8
+ 13480 0
= 13481 13443
all 13482
spec 26 9815 617
spec 13483 13029 13484
spec 13479 13424 13485
subst 13429 13460 13431 13476 13486
subst 13429 13431 13349 13458 13487
+ 13347 13342
+ 13426 13344
= 13490 13477
= 13344 0
+ 20 215
* 13493 0
+ 107 273
* 13495 8
= 13496 0
+ 76 304
+ 143 675
= 13499 0
+ 9990 304
+ 9815 675
= 13502 13360
refl 13501
law 13504
subst 13503 304 3922 13290 13505
= 13499 13294
refl 13498
law 13508
subst 13507 76 9990 13402 13509
subst 13500 13501 13424 13506 13510
* 13495 0
+ 234 670
= 13512 13513
spec 11825 215 11826
spec 13514 0 13515
subst 13497 13498 13424 13511 13516
= 13344 70
spec 11896 20 11897
refl 13342
law 13520
subst 13518 216 13493 13519 13521
subst 13492 13494 13424 13517 13522
refl 13489
law 13524
subst 13491 13342 13424 13523 13525
+ 0 13344
= 13345 13527
= 13339 0
* 4887 8
* 4889 20
= 13531 0
+ 143 303
+ 141 344
= 13534 0
+ 9815 303
+ 8587 344
= 13537 9820
refl 13536
law 13539
subst 13538 303 13029 13296 13540
+ 0 344
= 13534 13542
refl 13533
law 13544
subst 13543 143 9815 9827 13545
subst 13535 13536 13347 13541 13546
spec 4950 8 4956
subst 13532 13533 13347 13547 13548
= 13339 9990
refl 13337
law 13551
subst 13550 217 4887 4966 13552
subst 13529 13530 13347 13549 13553
refl 13343
law 13555
subst 13528 13337 13347 13554 13556
subst 13346 13489 13425 13526 13557
subst 13346 13425 13349 13488 13558
subst 13346 13349 306 13423 13559
+ 13339 70
= 13340 13561
= 0 442
refl 216
law 13564
subst 13563 216 217 617 13565
refl 13338
law 13567
subst 13562 217 216 13566 13568
subst 13341 13343 306 13560 13569
+ 9990 13334
= 13335 13571
refl 13332
law 13573
subst 13572 216 217 617 13574
subst 13336 13338 306 13570 13575
+ 422 13026
+ 9004 13577
+ 655 13578
= 0 13335
+ 655 9004
+ 13577 13581
+ 242 9626
+ 13583 13150
= 13584 0
+ 655 13155
+ 422 13586
+ 13029 13157
+ 242 13588
= 13589 0
+ 422 13155
+ 655 13591
+ 242 13157
+ 13029 13593
+ 13029 0
= 13594 13595
+ 242 13162
+ 13026 2616
= 13597 13598
+ 8 8610
= 3357 13600
all 13601
spec 37 422 617
spec 13602 9004 13603
spec 13599 13026 13604
refl 13592
law 13606
subst 13596 13591 13578 13605 13607
+ 242 13595
+ 13029 2616
= 13609 13610
spec 13602 655 13603
spec 13611 13155 13612
subst 13590 13592 13579 13608 13613
+ 13026 13581
+ 422 13615
+ 9626 13150
+ 242 13617
= 13618 2616
= 13617 0
+ 655 13027
+ 13029 13039
= 13622 13595
refl 13621
law 13624
subst 13623 13027 13155 13212 13625
+ 9626 13595
+ 13029 13208
= 13627 13628
spec 13258 655 13259
spec 13629 9004 13630
subst 13620 13621 13586 13626 13631
refl 13616
law 13633
subst 13619 13615 13586 13632 13634
+ 13583 0
+ 242 13208
= 13636 13637
spec 3359 13026 3360
spec 13638 13581 13639
subst 13585 13616 13587 13635 13640
subst 13585 13587 13579 13614 13641
+ 13577 13331
+ 13583 13334
= 13644 13636
= 13334 0
* 4889 8
= 13647 0
+ 303 299
= 13649 0
+ 655 300
+ 13029 299
= 13652 13595
refl 13651
law 13654
subst 13653 300 9004 13216 13655
= 13649 13220
spec 9005 0 9006
refl 11820
law 13659
subst 13657 234 655 13658 13660
subst 13650 13651 13581 13656 13661
spec 4950 0 4956
subst 13648 11820 13581 13662 13663
= 13334 70
refl 13331
law 13666
subst 13665 217 4887 4966 13667
subst 13646 11819 13581 13664 13668
refl 13643
law 13670
subst 13645 13331 13581 13669 13671
+ 0 13334
= 13335 13673
= 13333 0
* 13493 8
* 13495 20
= 13677 0
+ 75 299
+ 243 316
= 13680 0
+ 422 299
+ 242 316
= 13683 2616
refl 13682
law 13685
subst 13684 299 13026 13222 13686
+ 0 316
= 13680 13688
refl 13679
law 13690
subst 13689 75 422 4589 13691
subst 13681 13682 13577 13687 13692
spec 13514 8 13515
subst 13678 13679 13577 13693 13694
= 13333 9990
refl 13330
law 13697
subst 13696 216 13493 13519 13698
subst 13675 13676 13577 13695 13699
subst 13674 13330 13577 13700 13574
subst 13336 13643 13582 13672 13701
subst 13336 13582 13579 13642 13702
subst 13580 13332 13579 13703 13574
+ 655 422
+ 13155 13705
+ 13029 242
+ 13157 13707
= 13708 0
+ 655 13577
+ 9004 13710
+ 13026 13595
+ 13029 13162
= 13712 13713
+ 8 13208
= 13271 13715
all 13716
spec 37 9004 617
spec 13717 655 13718
spec 13714 13577 13719
+ 13026 13705
+ 9004 13721
+ 9626 13707
+ 13026 13723
= 13724 13162
= 13723 0
+ 13026 422
+ 655 13727
+ 9626 242
+ 13029 13729
= 13730 13595
spec 13210 422 13211
refl 13728
law 13733
subst 13731 13727 13577 13732 13734
spec 13629 422 13630
subst 13726 13728 13710 13735 13736
refl 13722
law 13738
subst 13725 13721 13710 13737 13739
spec 13268 13705 13275
subst 13709 13722 13711 13740 13741
subst 13709 13711 13579 13720 13742
+ 13155 235
+ 13157 413
= 13745 13266
= 413 0
+ 422 655
+ 0 242
= 2616 13749
spec 18 422 617
spec 13750 655 13751
+ 422 234
+ 242 303
= 13754 2616
refl 13753
law 13756
subst 13755 234 655 13658 13757
+ 0 303
= 413 13759
refl 235
law 13761
subst 13760 75 422 4589 13762
subst 13747 13753 13748 13758 13763
subst 13747 13748 13705 13752 13764
refl 13744
law 13766
subst 13746 235 13705 13765 13767
+ 0 413
= 13328 13769
refl 302
law 13771
subst 13770 301 13155 13227 13772
subst 13329 13744 13706 13768 13773
subst 13329 13706 13579 13743 13774
subst 13329 13579 13332 13704 13775
subst 13329 13332 306 13576 13776
intro 13777
gen 13778
gen 13779
gen 13780
gen 13781
gen 13782
gen 13783
mp 314 13327 13784
intro 13785
+ 415 1
= 13787 0
= 415 0
s 230
s 13790
* 13791 65
+ 239 13792
* 13791 75
+ 415 13794
= 13795 0
+ 70 11144
+ 70 13797
+ 238 13798
= 0 12483
= 12483 0
+ 70 70
+ 13802 11145
+ 422 422
+ 13804 4049
= 13805 0
+ 238 13797
+ 70 13807
+ 422 10175
= 13809 11547
+ 242 11
+ 8 2616
= 13811 13812
all 13813
spec 37 70 617
spec 13814 238 13815
spec 13810 13797 13816
+ 70 11145
+ 70 13818
+ 422 4049
+ 422 13820
= 13821 10180
spec 13810 11144 13816
refl 13819
law 13824
subst 13822 13818 13807 13823 13825
+ 13804 0
+ 422 10180
= 13827 13828
+ 242 8
+ 13830 0
= 13831 13811
all 13832
spec 26 70 617
spec 13833 70 13834
spec 13829 11145 13835
subst 13806 13819 13808 13826 13836
subst 13806 13808 13799 13817 13837
+ 13802 293
+ 13804 262
= 13840 13827
refl 13839
law 13842
subst 13841 293 11145 11613 13843
= 12483 11617
= 423 10180
refl 247
law 13847
subst 13846 65 70 11569 13848
refl 294
law 13850
subst 13845 247 13802 13849 13851
subst 13801 13839 13803 13844 13852
subst 13801 13803 13799 13838 13853
subst 13800 294 13799 13854 13851
+ 238 237
+ 70 13802
+ 70 13857
+ 13856 13858
+ 237 232
+ 422 13804
+ 422 13861
+ 13860 13862
= 13863 0
+ 237 13858
+ 238 13865
+ 232 13862
+ 237 13867
= 13868 10175
= 13867 0
+ 237 13857
+ 70 13871
+ 232 13861
+ 422 13873
= 13874 10180
= 13873 0
+ 237 13802
+ 70 13877
+ 232 13804
+ 422 13879
= 13880 10180
= 13879 0
+ 237 70
+ 70 13883
+ 232 422
+ 422 13885
= 13886 10180
= 2609 11565
spec 18 237 617
spec 13888 70 13889
refl 13884
law 13891
subst 13887 13883 11143 13890 13892
+ 232 10180
+ 422 2609
= 13894 13895
+ 8 2629
= 3381 13897
all 13898
spec 37 237 617
spec 13899 70 13900
spec 13896 70 13901
subst 13882 13884 11144 13893 13902
refl 13878
law 13904
subst 13881 13877 11144 13903 13905
spec 13896 13802 13901
subst 13876 13878 13797 13906 13907
refl 13872
law 13909
subst 13875 13871 13797 13908 13910
spec 13896 13857 13901
subst 13870 13872 13798 13911 13912
refl 13866
law 13914
subst 13869 13865 13798 13913 13915
+ 13860 0
+ 237 2609
= 13917 13918
spec 11553 237 11554
spec 13919 13858 13920
subst 13864 13866 13799 13916 13921
+ 13856 13792
+ 13860 13794
= 13924 13917
= 13794 0
+ 57 1813
+ 57 13927
* 13928 70
* 13928 422
= 13930 0
* 57 70
* 13927 70
+ 13932 13933
* 57 422
* 13927 422
+ 13935 13936
= 13937 0
+ 70 13933
+ 422 13936
= 13940 10180
= 13936 0
* 1813 70
+ 13932 13943
* 1813 422
+ 13935 13945
= 13946 0
+ 70 13943
+ 422 13945
= 13949 10180
= 13945 0
+ 13932 13932
+ 13935 13935
= 13953 0
+ 70 13932
+ 422 13935
= 13956 10180
spec 62 70 617
refl 13955
law 13959
subst 13957 13932 70 13958 13960
+ 0 13935
= 13953 13962
refl 13952
law 13964
subst 13963 13932 70 13958 13965
subst 13954 13955 13802 13961 13966
spec 3794 70 3801
subst 13951 13952 13802 13967 13968
refl 13948
law 13970
subst 13950 13943 13802 13969 13971
+ 0 13945
= 13946 13973
refl 13944
law 13975
subst 13974 13932 70 13958 13976
subst 13947 13948 13857 13972 13977
* 13927 0
+ 61 3792
= 13979 13980
spec 3799 1813 3800
spec 13981 70 13982
subst 13942 13944 13857 13978 13983
refl 13939
law 13985
subst 13941 13933 13857 13984 13986
+ 0 13936
= 13937 13988
refl 13934
law 13990
subst 13989 13932 70 13958 13991
subst 13938 13939 13858 13987 13992
* 13928 0
+ 61 13979
= 13994 13995
spec 3799 13927 3800
spec 13996 70 13997
subst 13931 13934 13858 13993 13998
* 13928 65
* 13928 75
= 14001 13994
refl 14000
law 14003
subst 14002 65 70 11569 14004
* 0 75
= 13794 14006
= 13791 0
+ 13927 57
= 14009 0
+ 1813 57
+ 57 14011
= 14012 391
+ 1813 0
+ 57 391
= 14014 14015
+ 3795 0
+ 57 11
= 14017 14018
all 14019
spec 26 57 617
spec 14020 57 14021
spec 14016 57 14022
refl 14012
law 14024
subst 14013 14011 13927 14023 14025
+ 13927 0
+ 57 14014
= 14027 14028
spec 14020 1813 14021
spec 14029 57 14030
subst 14010 14012 13928 14026 14031
s 13927
= 0 14009
+ 13927 1
s 14035
= 14036 179
add0 13927
law 14038
refl 14036
law 14040
subst 14037 14035 13927 14039 14041
addS 13927 1
law 14043
subst 14010 14036 14033 14042 14044
refl 14009
law 14046
subst 14034 14009 14033 14045 14047
= 13791 179
= 13790 0
s 1813
= 0 14011
= 14011 0
+ 1813 1
s 14054
= 14055 179
add0 1813
law 14057
refl 14055
law 14059
subst 14056 14054 1813 14058 14060
addS 1813 1
law 14062
subst 14053 14055 14051 14061 14063
refl 14011
law 14065
subst 14052 14011 14051 14064 14066
= 13790 179
refl 13790
law 14069
subst 14068 230 1813 1833 14070
subst 14050 14051 14011 14067 14071
subst 14050 14011 13927 14023 14072
refl 13791
law 14074
subst 14049 13790 13927 14073 14075
subst 14008 14033 14009 14048 14076
subst 14008 14009 13928 14032 14077
refl 13792
law 14079
subst 14007 13791 13928 14078 14080
subst 13926 14000 13929 14005 14081
subst 13926 13929 13858 13999 14082
refl 13923
law 14084
subst 13925 13792 13858 14083 14085
+ 0 13794
= 13795 14087
spec 13888 238 13889
refl 13793
law 14090
subst 14088 239 13856 14089 14091
subst 13796 13923 13859 14086 14092
subst 13796 13859 13799 13922 14093
subst 13796 13799 294 13855 14094
* 13791 0
+ 415 14096
= 415 14097
= 0 75
refl 65
law 14100
subst 14099 65 1 617 14101
* 13791 1
+ 239 14103
+ 415 14103
= 0 14105
= 14105 0
+ 13856 1
add0 13856
law 14109
+ 13856 14103
+ 13860 14103
= 14112 13917
= 14103 0
* 13928 1
mul0 13928
law 14116
= 14103 51
refl 14103
law 14119
subst 14118 13791 13928 14078 14120
subst 14114 14115 1 14117 14121
refl 14111
law 14123
subst 14113 14103 1 14122 14124
+ 0 14103
= 14105 14126
refl 14104
law 14128
subst 14127 239 13856 14089 14129
subst 14107 14111 14108 14125 14130
subst 14107 14108 13856 14110 14131
subst 14106 14104 13856 14132 14129
subst 13789 13856 14104 14133 14089
subst 14098 1 65 14102 14134
subst 13789 13793 294 14095 14135
= 0 415
refl 239
law 14138
subst 14137 239 13856 14089 14139
= 13787 2
refl 292
law 14142
subst 14141 239 13856 14089 14143
subst 13788 14108 13856 14110 14144
subst 13788 13856 239 14140 14145
subst 13788 239 294 14136 14146
intro 14147
gen 14148
gen 14149
mp 298 13786 14150
intro 14151
+ 764 122
+ 14153 279
= 14154 0
+ 272 108
+ 1379 220
= 14157 0
+ 274 108
+ 1724 220
= 14160 0
+ 274 21
+ 1724 358
= 14163 0
+ 20 4983
+ 8 14165
+ 276 278
= 0 14167
= 14167 0
+ 20 273
+ 8 215
+ 14170 14171
+ 107 271
+ 14173 14170
= 14174 0
+ 8 4983
+ 20 14176
+ 107 28
+ 20 108
= 14178 14179
+ 122 11
+ 8 123
= 14181 14182
all 14183
spec 37 20 617
spec 14184 8 14185
spec 14180 4983 14186
+ 273 14171
+ 20 14188
+ 271 14170
+ 107 14190
= 14191 108
= 14190 0
+ 8 274
+ 20 1724
= 14195 28
refl 14194
law 14197
subst 14196 274 4983 5062 14198
+ 271 28
+ 20 1519
= 14200 14201
+ 764 11
+ 8 1369
= 14203 14204
all 14205
spec 37 273 617
spec 14206 8 14207
spec 14202 215 14208
subst 14193 14194 14176 14199 14209
refl 14189
law 14211
subst 14192 14188 14176 14210 14212
+ 14173 0
+ 107 1519
= 14214 14215
+ 220 0
= 14217 14181
all 14218
spec 26 20 617
spec 14219 273 14220
spec 14216 14171 14221
subst 14175 14189 14177 14213 14222
subst 14175 14177 14166 14187 14223
+ 14170 279
+ 14173 278
= 14226 14214
spec 11896 8 11897
refl 14225
law 14229
subst 14227 279 14171 14228 14230
+ 0 278
= 14167 14232
spec 5060 20 5061
refl 280
law 14235
subst 14233 278 14170 14234 14236
subst 14169 14225 14172 14231 14237
subst 14169 14172 14166 14224 14238
subst 14168 280 14166 14239 14236
+ 4983 566
+ 4985 843
= 14242 0
+ 8 14170
+ 215 14244
+ 20 14173
+ 273 14246
= 14247 0
+ 215 14170
+ 8 14249
+ 273 14173
+ 20 14251
= 14252 28
+ 273 108
+ 107 789
= 14254 14255
+ 271 11
+ 8 1519
= 14257 14258
all 14259
spec 37 215 617
spec 14260 20 14261
spec 14256 273 14262
refl 14250
law 14264
subst 14253 14249 14165 14263 14265
+ 273 28
+ 20 789
= 14267 14268
spec 14260 8 14261
spec 14269 14170 14270
subst 14248 14250 14166 14266 14271
+ 273 566
+ 215 14273
+ 271 843
+ 273 14275
= 14276 789
= 14275 0
+ 8 278
+ 20 276
= 14280 28
refl 14279
law 14282
subst 14281 278 14170 14234 14283
spec 14202 20 14208
subst 14278 14279 14244 14284 14285
refl 14274
law 14287
subst 14277 14273 14244 14286 14288
+ 4985 0
+ 273 1519
= 14290 14291
+ 5046 0
= 14293 14257
all 14294
spec 26 215 617
spec 14295 273 14296
spec 14292 566 14297
subst 14243 14274 14245 14289 14298
subst 14243 14245 14166 14272 14299
+ 4983 21
+ 4985 358
= 14302 14290
refl 14301
law 14304
subst 14303 21 566 858 14305
+ 0 358
= 14163 14307
refl 14162
law 14309
subst 14308 274 4983 5062 14310
subst 14164 14301 14241 14306 14311
subst 14164 14241 14166 14300 14312
subst 14164 14166 280 14240 14313
+ 1724 0
= 14315 14163
subst 14316 21 108 853 14310
subst 14161 14162 280 14314 14317
+ 0 220
= 14319 14160
= 0 1379
refl 272
law 14322
subst 14321 272 274 617 14323
refl 14159
law 14325
subst 14320 274 272 14324 14326
subst 14158 14159 280 14318 14327
+ 122 271
+ 107 14329
+ 0 14330
= 0 14157
+ 14329 567
+ 215 764
+ 8 122
+ 14334 14335
= 14336 0
+ 0 14173
+ 122 14338
+ 122 764
+ 8 14340
+ 215 14341
= 14342 0
+ 122 14173
+ 0 14344
+ 215 14340
+ 8 14346
= 14347 11
+ 215 123
+ 122 219
= 14349 14350
+ 273 11
+ 8 789
= 14352 14353
all 14354
spec 37 122 617
spec 14355 107 14356
spec 14351 271 14357
refl 14345
law 14359
subst 14348 14344 14330 14358 14360
+ 215 11
+ 8 219
= 14362 14363
spec 14355 0 14356
spec 14364 14173 14365
subst 14343 14345 14331 14361 14366
+ 271 567
+ 122 14368
+ 764 14335
+ 215 14370
= 14371 219
= 14370 0
+ 0 276
+ 8 14153
= 14375 11
+ 0 764
= 1369 14377
spec 18 271 617
spec 14378 107 14379
refl 14374
law 14381
subst 14376 276 14173 14380 14382
+ 1003 11
+ 8 1381
= 14384 14385
all 14386
spec 37 271 617
spec 14387 0 14388
spec 14205 107 14389
subst 14373 14374 14338 14383 14390
refl 14369
law 14392
subst 14372 14368 14338 14391 14393
+ 14334 0
+ 215 1369
= 14395 14396
+ 1520 0
= 14398 14352
all 14399
spec 26 122 617
spec 14400 271 14401
spec 14397 567 14402
subst 14337 14369 14339 14394 14403
subst 14337 14339 14331 14367 14404
+ 14329 108
+ 14334 220
= 14407 14395
refl 14406
law 14409
subst 14408 108 567 849 14410
= 14157 14319
spec 14378 122 14379
refl 14156
law 14414
subst 14412 272 14329 14413 14415
subst 14158 14406 14333 14411 14416
subst 14158 14333 14331 14405 14417
subst 14332 14156 14331 14418 14415
+ 14173 846
+ 14340 14171
= 14421 0
+ 0 14329
+ 107 14423
all 14364
spec 37 107 617
spec 14425 0 14426
spec 14183 14329 14427
+ 271 846
+ 107 14429
+ 764 14171
+ 122 14431
= 14432 123
= 14431 0
+ 0 272
+ 8 1379
= 14436 11
refl 14435
law 14438
subst 14437 272 14329 14413 14439
spec 14205 122 14389
subst 14434 14435 14423 14440 14441
refl 14430
law 14443
subst 14433 14429 14423 14442 14444
+ 14340 0
+ 122 1369
= 14446 14447
+ 279 0
= 14449 14362
all 14450
spec 26 107 617
spec 14451 271 14452
spec 14448 846 14453
subst 14422 14430 14424 14445 14454
subst 14422 14424 14331 14428 14455
+ 14173 123
+ 14340 279
= 14458 14446
spec 4964 0 4965
refl 14457
law 14461
subst 14459 123 846 14460 14462
+ 0 279
= 14154 14464
refl 277
law 14466
subst 14465 276 14173 14380 14467
subst 14155 14457 14420 14463 14468
subst 14155 14420 14331 14456 14469
subst 14155 14331 14156 14419 14470
subst 14155 14156 280 14328 14471
intro 14472
intro 14473
gen 14474
gen 14475
gen 14476
gen 14477
gen 14478
gen 14479
gen 14480
gen 14481
mp 291 14152 14482
intro 14483
* 230 416
* 1 424
+ 14485 14486
+ 419 423
* 358 220
* 220 358
+ 14489 14490
+ 14488 14491
+ 14487 14492
= 14493 0
+ 242 7492
+ 242 14495
+ 242 14496
+ 242 14497
+ 232 14498
+ 232 14499
+ 9815 14500
+ 9815 14501
+ 422 14502
+ 422 14503
+ 237 14504
+ 237 14505
+ 655 14506
+ 655 14507
+ 9990 14508
+ 9990 14509
+ 70 14510
+ 70 14511
+ 70 14512
+ 70 14513
+ 238 14514
+ 238 14515
* 1 416
* 230 424
+ 14517 14518
+ 412 415
* 220 220
+ 14521 359
+ 14520 14522
+ 14519 14523
= 0 14524
= 14524 0
+ 242 8920
+ 242 14527
+ 9815 14528
+ 9815 14529
+ 9990 14530
+ 9990 14531
+ 70 14532
+ 70 14533
+ 70 14534
+ 70 14535
+ 232 7492
+ 232 14537
+ 422 14538
+ 422 14539
+ 237 14540
+ 237 14541
+ 655 14542
+ 655 14543
+ 238 14544
+ 238 14545
+ 14536 14546
+ 418 3809
+ 418 14548
+ 8587 14549
+ 8587 14550
+ 9815 14551
+ 9815 14552
+ 422 14553
+ 422 14554
+ 422 14555
+ 422 14556
+ 231 7529
+ 231 14558
+ 242 14559
+ 242 14560
+ 232 14561
+ 232 14562
+ 13029 14563
+ 13029 14564
+ 237 14565
+ 237 14566
+ 14557 14567
= 14568 0
+ 238 14513
+ 238 14570
+ 70 14571
+ 418 7529
+ 418 14573
+ 418 14574
+ 418 14575
+ 231 14576
+ 231 14577
+ 8587 14578
+ 8587 14579
+ 242 14580
+ 242 14581
+ 232 14582
+ 232 14583
+ 13029 14584
+ 13029 14585
+ 9815 14586
+ 9815 14587
+ 422 14588
+ 422 14589
+ 422 14590
+ 237 14591
+ 237 14592
+ 422 14593
= 14594 0
+ 70 14570
+ 238 14596
+ 422 14592
+ 237 14598
= 14599 10175
spec 13810 14513 13816
refl 14597
law 14602
subst 14600 14596 14515 14601 14603
spec 13810 14570 13816
subst 14595 14597 14516 14604 14605
+ 14535 14546
+ 70 14607
+ 14556 14567
+ 422 14609
= 14610 10180
= 14609 0
+ 238 14512
+ 238 14613
+ 70 14614
+ 237 14590
+ 237 14616
+ 422 14617
= 14618 0
+ 70 14613
+ 238 14620
+ 422 14616
+ 237 14622
= 14623 10175
spec 13810 14512 13816
refl 14621
law 14626
subst 14624 14620 14570 14625 14627
spec 13810 14613 13816
subst 14619 14621 14571 14628 14629
+ 14534 14546
+ 70 14631
+ 14555 14567
+ 422 14633
= 14634 10180
= 14633 0
+ 238 14511
+ 238 14637
+ 70 14638
+ 237 14589
+ 237 14640
+ 422 14641
= 14642 0
+ 70 14637
+ 238 14644
+ 422 14640
+ 237 14646
= 14647 10175
spec 13810 14511 13816
refl 14645
law 14650
subst 14648 14644 14613 14649 14651
spec 13810 14637 13816
subst 14643 14645 14614 14652 14653
+ 14533 14546
+ 70 14655
+ 14554 14567
+ 422 14657
= 14658 10180
= 14657 0
+ 238 14510
+ 238 14661
+ 70 14662
+ 237 14588
+ 237 14664
+ 422 14665
= 14666 0
+ 70 14661
+ 238 14668
+ 422 14664
+ 237 14670
= 14671 10175
spec 13810 14510 13816
refl 14669
law 14674
subst 14672 14668 14637 14673 14675
spec 13810 14661 13816
subst 14667 14669 14638 14676 14677
+ 14532 14546
+ 70 14679
+ 14553 14567
+ 422 14681
= 14682 10180
= 14681 0
+ 238 14509
+ 238 14685
+ 9990 14686
+ 237 14587
+ 237 14688
+ 9815 14689
= 14690 0
+ 9990 14685
+ 238 14692
+ 9815 14688
+ 237 14694
= 14695 10175
+ 9815 10175
+ 237 13360
= 14697 14698
+ 8587 11
+ 8 9820
= 14700 14701
all 14702
spec 37 9990 617
spec 14703 238 14704
spec 14699 14509 14705
refl 14693
law 14707
subst 14696 14692 14661 14706 14708
spec 14699 14685 14705
subst 14691 14693 14662 14709 14710
+ 14531 14546
+ 9990 14712
+ 14552 14567
+ 9815 14714
= 14715 13360
= 14714 0
+ 238 14508
+ 238 14718
+ 9990 14719
+ 237 14586
+ 237 14721
+ 9815 14722
= 14723 0
+ 9990 14718
+ 238 14725
+ 9815 14721
+ 237 14727
= 14728 10175
spec 14699 14508 14705
refl 14726
law 14731
subst 14729 14725 14685 14730 14732
spec 14699 14718 14705
subst 14724 14726 14686 14733 14734
+ 14530 14546
+ 9990 14736
+ 14551 14567
+ 9815 14738
= 14739 13360
= 14738 0
+ 422 14501
+ 422 14742
+ 237 14743
+ 237 14744
+ 655 14745
+ 655 14746
+ 238 14747
+ 238 14748
+ 9815 14749
+ 242 14579
+ 242 14751
+ 232 14752
+ 232 14753
+ 13029 14754
+ 13029 14755
+ 237 14756
+ 237 14757
+ 8587 14758
= 14759 0
+ 9815 14748
+ 238 14761
+ 8587 14757
+ 237 14763
= 14764 10175
= 14763 0
+ 9815 14747
+ 238 14767
+ 8587 14756
+ 237 14769
= 14770 10175
= 14769 0
+ 9815 14746
+ 655 14773
+ 8587 14755
+ 13029 14775
= 14776 13595
= 14775 0
+ 9815 14745
+ 655 14779
+ 8587 14754
+ 13029 14781
= 14782 13595
= 14781 0
+ 9815 14744
+ 237 14785
+ 8587 14753
+ 232 14787
= 14788 2609
= 14787 0
+ 9815 14743
+ 237 14791
+ 8587 14752
+ 232 14793
= 14794 2609
= 14793 0
+ 9815 14742
+ 422 14797
+ 8587 14751
+ 242 14799
= 14800 2616
+ 8587 2616
+ 242 9820
= 14802 14803
spec 13446 422 13447
spec 14804 14501 14805
refl 14798
law 14807
subst 14801 14797 14503 14806 14808
spec 14804 14742 14805
subst 14796 14798 14504 14809 14810
refl 14792
law 14812
subst 14795 14791 14504 14811 14813
+ 8587 2609
+ 232 9820
= 14815 14816
spec 13446 237 13447
spec 14817 14743 14818
subst 14790 14792 14505 14814 14819
refl 14786
law 14821
subst 14789 14785 14505 14820 14822
spec 14817 14744 14818
subst 14784 14786 14506 14823 14824
refl 14780
law 14826
subst 14783 14779 14506 14825 14827
+ 8587 13595
+ 13029 9820
= 14829 14830
spec 13446 655 13447
spec 14831 14745 14832
subst 14778 14780 14507 14828 14833
refl 14774
law 14835
subst 14777 14773 14507 14834 14836
spec 14831 14746 14832
subst 14772 14774 14508 14837 14838
refl 14768
law 14840
subst 14771 14767 14508 14839 14841
+ 8587 10175
+ 237 9820
= 14843 14844
spec 13446 238 13447
spec 14845 14747 14846
subst 14766 14768 14718 14842 14847
refl 14762
law 14849
subst 14765 14761 14718 14848 14850
spec 14845 14748 14846
subst 14760 14762 14719 14851 14852
+ 14529 14546
+ 9815 14854
+ 14550 14567
+ 8587 14856
= 14857 9820
= 14856 0
+ 422 14500
+ 422 14860
+ 237 14861
+ 237 14862
+ 655 14863
+ 655 14864
+ 238 14865
+ 238 14866
+ 9815 14867
+ 242 14578
+ 242 14869
+ 232 14870
+ 232 14871
+ 13029 14872
+ 13029 14873
+ 237 14874
+ 237 14875
+ 8587 14876
= 14877 0
+ 9815 14866
+ 238 14879
+ 8587 14875
+ 237 14881
= 14882 10175
= 14881 0
+ 9815 14865
+ 238 14885
+ 8587 14874
+ 237 14887
= 14888 10175
= 14887 0
+ 9815 14864
+ 655 14891
+ 8587 14873
+ 13029 14893
= 14894 13595
= 14893 0
+ 9815 14863
+ 655 14897
+ 8587 14872
+ 13029 14899
= 14900 13595
= 14899 0
+ 9815 14862
+ 237 14903
+ 8587 14871
+ 232 14905
= 14906 2609
= 14905 0
+ 9815 14861
+ 237 14909
+ 8587 14870
+ 232 14911
= 14912 2609
= 14911 0
+ 9815 14860
+ 422 14915
+ 8587 14869
+ 242 14917
= 14918 2616
spec 14804 14500 14805
refl 14916
law 14921
subst 14919 14915 14742 14920 14922
spec 14804 14860 14805
subst 14914 14916 14743 14923 14924
refl 14910
law 14926
subst 14913 14909 14743 14925 14927
spec 14817 14861 14818
subst 14908 14910 14744 14928 14929
refl 14904
law 14931
subst 14907 14903 14744 14930 14932
spec 14817 14862 14818
subst 14902 14904 14745 14933 14934
refl 14898
law 14936
subst 14901 14897 14745 14935 14937
spec 14831 14863 14832
subst 14896 14898 14746 14938 14939
refl 14892
law 14941
subst 14895 14891 14746 14940 14942
spec 14831 14864 14832
subst 14890 14892 14747 14943 14944
refl 14886
law 14946
subst 14889 14885 14747 14945 14947
spec 14845 14865 14846
subst 14884 14886 14748 14948 14949
refl 14880
law 14951
subst 14883 14879 14748 14950 14952
spec 14845 14866 14846
subst 14878 14880 14749 14953 14954
+ 14528 14546
+ 9815 14956
+ 14549 14567
+ 8587 14958
= 14959 9820
= 14958 0
+ 232 14497
+ 232 14962
+ 422 14963
+ 422 14964
+ 237 14965
+ 237 14966
+ 655 14967
+ 655 14968
+ 238 14969
+ 238 14970
+ 242 14971
+ 231 14575
+ 231 14973
+ 242 14974
+ 242 14975
+ 232 14976
+ 232 14977
+ 13029 14978
+ 13029 14979
+ 237 14980
+ 237 14981
+ 418 14982
= 14983 0
+ 242 14970
+ 238 14985
+ 418 14981
+ 237 14987
= 14988 10175
= 14987 0
+ 242 14969
+ 238 14991
+ 418 14980
+ 237 14993
= 14994 10175
= 14993 0
+ 242 14968
+ 655 14997
+ 418 14979
+ 13029 14999
= 15000 13595
= 14999 0
+ 242 14967
+ 655 15003
+ 418 14978
+ 13029 15005
= 15006 13595
= 15005 0
+ 242 14966
+ 237 15009
+ 418 14977
+ 232 15011
= 15012 2609
= 15011 0
+ 242 14965
+ 237 15015
+ 418 14976
+ 232 15017
= 15018 2609
= 15017 0
+ 242 14964
+ 422 15021
+ 418 14975
+ 242 15023
= 15024 2616
= 15023 0
+ 242 14963
+ 422 15027
+ 418 14974
+ 242 15029
= 15030 2616
= 15029 0
+ 242 14962
+ 232 15033
+ 418 14973
+ 231 15035
= 15036 2629
spec 10192 14497 10195
refl 15034
law 15039
subst 15037 15033 14499 15038 15040
spec 10192 14962 10195
subst 15032 15034 14500 15041 15042
refl 15028
law 15044
subst 15031 15027 14500 15043 15045
+ 418 2616
+ 242 8610
= 15047 15048
spec 10193 422 10194
spec 15049 14963 15050
subst 15026 15028 14860 15046 15051
refl 15022
law 15053
subst 15025 15021 14860 15052 15054
spec 15049 14964 15050
subst 15020 15022 14861 15055 15056
refl 15016
law 15058
subst 15019 15015 14861 15057 15059
spec 10202 14965 10203
subst 15014 15016 14862 15060 15061
refl 15010
law 15063
subst 15013 15009 14862 15062 15064
spec 10202 14966 10203
subst 15008 15010 14863 15065 15066
refl 15004
law 15068
subst 15007 15003 14863 15067 15069
+ 418 13595
+ 13029 8610
= 15071 15072
spec 10193 655 10194
spec 15073 14967 15074
subst 15002 15004 14864 15070 15075
refl 14998
law 15077
subst 15001 14997 14864 15076 15078
spec 15073 14968 15074
subst 14996 14998 14865 15079 15080
refl 14992
law 15082
subst 14995 14991 14865 15081 15083
spec 10225 14969 10226
subst 14990 14992 14866 15084 15085
refl 14986
law 15087
subst 14989 14985 14866 15086 15088
spec 10225 14970 10226
subst 14984 14986 14867 15089 15090
+ 14527 14546
+ 242 15092
+ 14548 14567
+ 418 15094
= 15095 8610
= 15094 0
+ 232 14496
+ 232 15098
+ 422 15099
+ 422 15100
+ 237 15101
+ 237 15102
+ 655 15103
+ 655 15104
+ 238 15105
+ 238 15106
+ 242 15107
+ 231 14574
+ 231 15109
+ 242 15110
+ 242 15111
+ 232 15112
+ 232 15113
+ 13029 15114
+ 13029 15115
+ 237 15116
+ 237 15117
+ 418 15118
= 15119 0
+ 242 15106
+ 238 15121
+ 418 15117
+ 237 15123
= 15124 10175
= 15123 0
+ 242 15105
+ 238 15127
+ 418 15116
+ 237 15129
= 15130 10175
= 15129 0
+ 242 15104
+ 655 15133
+ 418 15115
+ 13029 15135
= 15136 13595
= 15135 0
+ 242 15103
+ 655 15139
+ 418 15114
+ 13029 15141
= 15142 13595
= 15141 0
+ 242 15102
+ 237 15145
+ 418 15113
+ 232 15147
= 15148 2609
= 15147 0
+ 242 15101
+ 237 15151
+ 418 15112
+ 232 15153
= 15154 2609
= 15153 0
+ 242 15100
+ 422 15157
+ 418 15111
+ 242 15159
= 15160 2616
= 15159 0
+ 242 15099
+ 422 15163
+ 418 15110
+ 242 15165
= 15166 2616
= 15165 0
+ 242 15098
+ 232 15169
+ 418 15109
+ 231 15171
= 15172 2629
spec 10192 14496 10195
refl 15170
law 15175
subst 15173 15169 14962 15174 15176
spec 10192 15098 10195
subst 15168 15170 14963 15177 15178
refl 15164
law 15180
subst 15167 15163 14963 15179 15181
spec 15049 15099 15050
subst 15162 15164 14964 15182 15183
refl 15158
law 15185
subst 15161 15157 14964 15184 15186
spec 15049 15100 15050
subst 15156 15158 14965 15187 15188
refl 15152
law 15190
subst 15155 15151 14965 15189 15191
spec 10202 15101 10203
subst 15150 15152 14966 15192 15193
refl 15146
law 15195
subst 15149 15145 14966 15194 15196
spec 10202 15102 10203
subst 15144 15146 14967 15197 15198
refl 15140
law 15200
subst 15143 15139 14967 15199 15201
spec 15073 15103 15074
subst 15138 15140 14968 15202 15203
refl 15134
law 15205
subst 15137 15133 14968 15204 15206
spec 15073 15104 15074
subst 15132 15134 14969 15207 15208
refl 15128
law 15210
subst 15131 15127 14969 15209 15211
spec 10225 15105 10226
subst 15126 15128 14970 15212 15213
refl 15122
law 15215
subst 15125 15121 14970 15214 15216
spec 10225 15106 10226
subst 15120 15122 14971 15217 15218
+ 8920 14546
+ 242 15220
+ 3809 14567
+ 418 15222
= 15223 8610
= 15222 0
+ 232 14495
+ 232 15226
+ 422 15227
+ 422 15228
+ 237 15229
+ 237 15230
+ 655 15231
+ 655 15232
+ 238 15233
+ 238 15234
+ 242 15235
+ 231 14573
+ 231 15237
+ 242 15238
+ 242 15239
+ 232 15240
+ 232 15241
+ 13029 15242
+ 13029 15243
+ 237 15244
+ 237 15245
+ 418 15246
= 15247 0
+ 242 15234
+ 238 15249
+ 418 15245
+ 237 15251
= 15252 10175
= 15251 0
+ 242 15233
+ 238 15255
+ 418 15244
+ 237 15257
= 15258 10175
= 15257 0
+ 242 15232
+ 655 15261
+ 418 15243
+ 13029 15263
= 15264 13595
= 15263 0
+ 242 15231
+ 655 15267
+ 418 15242
+ 13029 15269
= 15270 13595
= 15269 0
+ 242 15230
+ 237 15273
+ 418 15241
+ 232 15275
= 15276 2609
= 15275 0
+ 242 15229
+ 237 15279
+ 418 15240
+ 232 15281
= 15282 2609
= 15281 0
+ 242 15228
+ 422 15285
+ 418 15239
+ 242 15287
= 15288 2616
= 15287 0
+ 242 15227
+ 422 15291
+ 418 15238
+ 242 15293
= 15294 2616
= 15293 0
+ 242 15226
+ 232 15297
+ 418 15237
+ 231 15299
= 15300 2629
spec 10192 14495 10195
refl 15298
law 15303
subst 15301 15297 15098 15302 15304
spec 10192 15226 10195
subst 15296 15298 15099 15305 15306
refl 15292
law 15308
subst 15295 15291 15099 15307 15309
spec 15049 15227 15050
subst 15290 15292 15100 15310 15311
refl 15286
law 15313
subst 15289 15285 15100 15312 15314
spec 15049 15228 15050
subst 15284 15286 15101 15315 15316
refl 15280
law 15318
subst 15283 15279 15101 15317 15319
spec 10202 15229 10203
subst 15278 15280 15102 15320 15321
refl 15274
law 15323
subst 15277 15273 15102 15322 15324
spec 10202 15230 10203
subst 15272 15274 15103 15325 15326
refl 15268
law 15328
subst 15271 15267 15103 15327 15329
spec 15073 15231 15074
subst 15266 15268 15104 15330 15331
refl 15262
law 15333
subst 15265 15261 15104 15332 15334
spec 15073 15232 15074
subst 15260 15262 15105 15335 15336
refl 15256
law 15338
subst 15259 15255 15105 15337 15339
spec 10225 15233 10226
subst 15254 15256 15106 15340 15341
refl 15250
law 15343
subst 15253 15249 15106 15342 15344
spec 10225 15234 10226
subst 15248 15250 15107 15345 15346
+ 242 14546
+ 242 15348
+ 418 14567
+ 418 15350
= 15351 8610
= 15350 0
+ 242 14545
+ 238 15354
+ 418 14566
+ 237 15356
= 15357 10175
= 15356 0
+ 242 14544
+ 238 15360
+ 418 14565
+ 237 15362
= 15363 10175
= 15362 0
+ 242 14543
+ 655 15366
+ 418 14564
+ 13029 15368
= 15369 13595
= 15368 0
+ 242 14542
+ 655 15372
+ 418 14563
+ 13029 15374
= 15375 13595
= 15374 0
+ 242 14541
+ 237 15378
+ 418 14562
+ 232 15380
= 15381 2609
= 15380 0
+ 242 14540
+ 237 15384
+ 418 14561
+ 232 15386
= 15387 2609
= 15386 0
+ 242 14539
+ 422 15390
+ 418 14560
+ 242 15392
= 15393 2616
= 15392 0
+ 242 14538
+ 422 15396
+ 418 14559
+ 242 15398
= 15399 2616
= 15398 0
+ 242 14537
+ 232 15402
+ 418 14558
+ 231 15404
= 15405 2629
spec 10192 7492 10195
refl 15403
law 15408
subst 15406 15402 15226 15407 15409
spec 10192 14537 10195
subst 15401 15403 15227 15410 15411
refl 15397
law 15413
subst 15400 15396 15227 15412 15414
spec 15049 14538 15050
subst 15395 15397 15228 15415 15416
refl 15391
law 15418
subst 15394 15390 15228 15417 15419
spec 15049 14539 15050
subst 15389 15391 15229 15420 15421
refl 15385
law 15423
subst 15388 15384 15229 15422 15424
spec 10202 14540 10203
subst 15383 15385 15230 15425 15426
refl 15379
law 15428
subst 15382 15378 15230 15427 15429
spec 10202 14541 10203
subst 15377 15379 15231 15430 15431
refl 15373
law 15433
subst 15376 15372 15231 15432 15434
spec 15073 14542 15074
subst 15371 15373 15232 15435 15436
refl 15367
law 15438
subst 15370 15366 15232 15437 15439
spec 15073 14543 15074
subst 15365 15367 15233 15440 15441
refl 15361
law 15443
subst 15364 15360 15233 15442 15444
spec 10225 14544 10226
subst 15359 15361 15234 15445 15446
refl 15355
law 15448
subst 15358 15354 15234 15447 15449
spec 10225 14545 10226
subst 15353 15355 15235 15450 15451
refl 15349
law 15453
subst 15352 15348 15235 15452 15454
spec 9109 14546 9110
subst 15225 15349 15236 15455 15456
subst 15225 15236 15107 15347 15457
refl 15221
law 15459
subst 15224 15220 15107 15458 15460
+ 14548 0
+ 418 9107
= 15462 15463
spec 8788 8920 8789
spec 15464 14546 15465
subst 15097 15221 15108 15461 15466
subst 15097 15108 14971 15219 15467
refl 15093
law 15469
subst 15096 15092 14971 15468 15470
+ 14549 0
+ 418 15462
= 15472 15473
spec 8788 14527 8789
spec 15474 14546 15475
subst 14961 15093 14972 15471 15476
subst 14961 14972 14867 15091 15477
refl 14957
law 15479
subst 14960 14956 14867 15478 15480
+ 14550 0
+ 8587 15472
= 15482 15483
spec 13483 14528 13484
spec 15484 14546 15485
subst 14859 14957 14868 15481 15486
subst 14859 14868 14749 14955 15487
refl 14855
law 15489
subst 14858 14854 14749 15488 15490
+ 14551 0
+ 8587 15482
= 15492 15493
spec 13483 14529 13484
spec 15494 14546 15495
subst 14741 14855 14750 15491 15496
subst 14741 14750 14719 14853 15497
refl 14737
law 15499
subst 14740 14736 14719 15498 15500
+ 14552 0
+ 9815 15492
= 15502 15503
+ 8587 8
+ 15505 0
= 15506 14700
all 15507
spec 26 9990 617
spec 15508 14530 15509
spec 15504 14546 15510
subst 14717 14737 14720 15501 15511
subst 14717 14720 14686 14735 15512
refl 14713
law 15514
subst 14716 14712 14686 15513 15515
+ 14553 0
+ 9815 15502
= 15517 15518
spec 15508 14531 15509
spec 15519 14546 15520
subst 14684 14713 14687 15516 15521
subst 14684 14687 14662 14711 15522
refl 14680
law 15524
subst 14683 14679 14662 15523 15525
+ 14554 0
+ 422 15517
= 15527 15528
spec 13833 14532 13834
spec 15529 14546 15530
subst 14660 14680 14663 15526 15531
subst 14660 14663 14638 14678 15532
refl 14656
law 15534
subst 14659 14655 14638 15533 15535
+ 14555 0
+ 422 15527
= 15537 15538
spec 13833 14533 13834
spec 15539 14546 15540
subst 14636 14656 14639 15536 15541
subst 14636 14639 14614 14654 15542
refl 14632
law 15544
subst 14635 14631 14614 15543 15545
+ 14556 0
+ 422 15537
= 15547 15548
spec 13833 14534 13834
spec 15549 14546 15550
subst 14612 14632 14615 15546 15551
subst 14612 14615 14571 14630 15552
refl 14608
law 15554
subst 14611 14607 14571 15553 15555
+ 14557 0
+ 422 15547
= 15557 15558
spec 13833 14535 13834
spec 15559 14546 15560
subst 14569 14608 14572 15556 15561
subst 14569 14572 14516 14606 15562
+ 14536 264
+ 14557 14523
= 15565 15557
= 14523 0
+ 237 7877
+ 238 15568
+ 422 7877
+ 422 15570
+ 237 15571
+ 655 15572
+ 655 15573
+ 238 15574
+ 15569 15575
+ 232 6688
+ 237 15577
+ 242 6688
+ 242 15579
+ 232 15580
+ 13029 15581
+ 13029 15582
+ 237 15583
+ 15578 15584
= 15585 0
+ 15568 15575
+ 238 15587
+ 15577 15584
+ 237 15589
= 15590 10175
= 15589 0
+ 655 14541
+ 655 15593
+ 238 15594
+ 237 15595
+ 13029 14562
+ 13029 15597
+ 237 15598
+ 232 15599
= 15600 0
+ 237 15594
+ 238 15602
+ 232 15598
+ 237 15604
= 15605 10175
= 15604 0
+ 237 15593
+ 655 15608
+ 232 15597
+ 13029 15610
= 15611 13595
+ 232 13595
+ 13029 2609
= 15613 15614
spec 13899 655 13900
spec 15615 14541 15616
refl 15609
law 15618
subst 15612 15608 14543 15617 15619
spec 15615 15593 15616
subst 15607 15609 14544 15620 15621
refl 15603
law 15623
subst 15606 15602 14544 15622 15624
+ 232 10175
= 15626 13918
spec 13899 238 13900
spec 15627 15594 15628
subst 15601 15603 14545 15625 15629
+ 7877 15575
+ 237 15631
+ 6688 15584
+ 232 15633
= 15634 2609
= 15633 0
+ 422 14537
+ 422 15637
+ 237 15638
+ 655 15639
+ 655 15640
+ 238 15641
+ 232 15642
+ 242 14558
+ 242 15644
+ 232 15645
+ 13029 15646
+ 13029 15647
+ 237 15648
+ 231 15649
= 15650 0
+ 232 15641
+ 238 15652
+ 231 15648
+ 237 15654
= 15655 10175
= 15654 0
+ 232 15640
+ 655 15658
+ 231 15647
+ 13029 15660
= 15661 13595
= 15660 0
+ 232 15639
+ 655 15664
+ 231 15646
+ 13029 15666
= 15667 13595
= 15666 0
+ 232 15638
+ 237 15670
+ 231 15645
+ 232 15672
= 15673 2609
= 15672 0
+ 232 15637
+ 422 15676
+ 231 15644
+ 242 15678
= 15679 2616
+ 231 2616
+ 242 2629
= 15681 15682
spec 7219 422 7220
spec 15683 14537 15684
refl 15677
law 15686
subst 15680 15676 14539 15685 15687
spec 15683 15637 15684
subst 15675 15677 14540 15688 15689
refl 15671
law 15691
subst 15674 15670 14540 15690 15692
spec 11167 15638 11168
subst 15669 15671 14541 15693 15694
refl 15665
law 15696
subst 15668 15664 14541 15695 15697
+ 231 13595
+ 13029 2629
= 15699 15700
spec 7219 655 7220
spec 15701 15639 15702
subst 15663 15665 15593 15698 15703
refl 15659
law 15705
subst 15662 15658 15593 15704 15706
spec 15701 15640 15702
subst 15657 15659 15594 15707 15708
refl 15653
law 15710
subst 15656 15652 15594 15709 15711
spec 11189 15641 11190
subst 15651 15653 15595 15712 15713
+ 231 15575
+ 232 15715
+ 341 15584
+ 231 15717
= 15718 2629
= 15717 0
+ 231 15574
+ 238 15721
+ 341 15583
+ 237 15723
= 15724 10175
= 15723 0
+ 231 15573
+ 655 15727
+ 341 15582
+ 13029 15729
= 15730 13595
= 15729 0
+ 231 15572
+ 655 15733
+ 341 15581
+ 13029 15735
= 15736 13595
= 15735 0
+ 231 15571
+ 237 15739
+ 341 15580
+ 232 15741
= 15742 2609
= 15741 0
+ 231 15570
+ 422 15745
+ 341 15579
+ 242 15747
= 15748 2616
= 15747 0
+ 231 7877
+ 422 15751
+ 341 6688
+ 242 15753
= 15754 2616
spec 4086 231 4091
refl 15752
law 15757
subst 15755 15751 14537 15756 15758
spec 4098 7877 4099
subst 15750 15752 15637 15759 15760
refl 15746
law 15762
subst 15749 15745 15637 15761 15763
spec 4098 15570 4099
subst 15744 15746 15638 15764 15765
refl 15740
law 15767
subst 15743 15739 15638 15766 15768
spec 4112 15571 4113
subst 15738 15740 15639 15769 15770
refl 15734
law 15772
subst 15737 15733 15639 15771 15773
+ 341 13595
+ 13029 2636
= 15775 15776
spec 4089 655 4090
spec 15777 15572 15778
subst 15732 15734 15640 15774 15779
refl 15728
law 15781
subst 15731 15727 15640 15780 15782
spec 15777 15573 15778
subst 15726 15728 15641 15783 15784
refl 15722
law 15786
subst 15725 15721 15641 15785 15787
spec 11308 15574 11309
subst 15720 15722 15642 15788 15789
refl 15716
law 15791
subst 15719 15715 15642 15790 15792
+ 6688 0
= 15794 4085
spec 3344 231 3345
spec 15795 15575 15796
subst 15636 15716 15643 15793 15797
subst 15636 15643 15595 15714 15798
refl 15632
law 15800
subst 15635 15631 15595 15799 15801
+ 15577 0
+ 232 15794
= 15803 15804
spec 3383 7877 3384
spec 15805 15575 15806
subst 15592 15632 15596 15802 15807
subst 15592 15596 14545 15630 15808
refl 15588
law 15810
subst 15591 15587 14545 15809 15811
+ 15578 0
+ 237 15803
= 15813 15814
spec 11553 15568 11554
spec 15815 15575 15816
subst 15586 15588 14546 15812 15817
+ 15569 263
+ 15578 14522
= 15820 15813
= 14522 0
+ 655 231
+ 655 15823
+ 238 15824
+ 15825 4049
+ 13029 341
+ 13029 15827
+ 237 15828
+ 15829 4053
= 15830 0
+ 15824 4049
+ 238 15832
+ 15828 4053
+ 237 15834
= 15835 10175
= 15834 0
+ 15823 4049
+ 655 15838
+ 15827 4053
+ 13029 15840
= 15841 13595
= 15840 0
+ 231 4049
+ 655 15844
+ 341 4053
+ 13029 15846
= 15847 13595
= 15846 0
+ 231 4048
+ 237 15850
+ 341 4052
+ 232 15852
= 15853 2609
= 15852 0
+ 231 4047
+ 422 15856
+ 341 4051
+ 242 15858
= 15859 2616
= 15858 0
+ 422 233
+ 242 412
= 15863 2616
refl 15862
law 15865
subst 15864 233 7877 7972 15866
spec 4098 232 4099
subst 15861 15862 15570 15867 15868
refl 15857
law 15870
subst 15860 15856 15570 15869 15871
spec 4098 4047 4099
subst 15855 15857 15571 15872 15873
refl 15851
law 15875
subst 15854 15850 15571 15874 15876
spec 4112 4048 4113
subst 15849 15851 15572 15877 15878
refl 15845
law 15880
subst 15848 15844 15572 15879 15881
+ 15827 0
= 15883 15776
+ 7183 8
+ 15885 0
+ 7183 11
= 15886 15887
all 15888
spec 26 655 617
spec 15889 231 15890
spec 15884 4049 15891
subst 15843 15845 15573 15882 15892
refl 15839
law 15894
subst 15842 15838 15573 15893 15895
+ 15828 0
+ 13029 15883
= 15897 15898
spec 15889 15823 15890
spec 15899 4049 15900
subst 15837 15839 15574 15896 15901
refl 15833
law 15903
subst 15836 15832 15574 15902 15904
+ 15829 0
+ 237 15897
= 15906 15907
spec 11553 15824 11554
spec 15908 4049 15909
subst 15831 15833 15575 15905 15910
+ 15825 262
+ 15829 359
= 15913 15906
refl 15912
law 15915
subst 15914 262 4049 4647 15916
= 14522 4651
= 14521 0
* 567 567
* 14335 14335
= 15921 0
+ 238 655
+ 15923 15823
+ 237 13029
+ 15925 0
+ 237 13595
= 15926 15927
spec 11553 655 11554
spec 15928 15823 15929
* 0 567
* 107 567
+ 15931 15932
* 8 14335
* 122 14335
+ 15934 15935
= 15936 0
+ 15923 15932
+ 15925 15935
= 15939 15926
= 15935 0
+ 234 231
+ 303 341
= 15943 7969
refl 15942
law 15945
subst 15944 234 655 13658 15946
spec 4940 0 4941
spec 4598 107 15948
subst 15941 15942 15823 15947 15949
refl 15938
law 15951
subst 15940 15932 15823 15950 15952
+ 0 15935
= 15936 15954
spec 11583 107 11585
refl 15933
law 15957
subst 15955 15931 15923 15956 15958
subst 15937 15938 15924 15953 15959
* 14335 0
+ 65 300
= 15961 15962
spec 85 107 11594
spec 15963 567 15964
subst 15922 15933 15924 15960 15965
subst 15922 15924 15825 15930 15966
* 567 108
* 14335 220
= 15969 15961
refl 15968
law 15971
subst 15970 108 567 849 15972
* 0 220
= 14521 15974
refl 261
law 15976
subst 15975 108 567 849 15977
subst 15919 15968 15920 15973 15978
subst 15919 15920 15825 15967 15979
refl 263
law 15981
subst 15918 261 15825 15980 15982
subst 15822 15912 15826 15917 15983
subst 15822 15826 15575 15911 15984
refl 15819
law 15986
subst 15821 263 15575 15985 15987
+ 0 14522
= 14523 15989
= 14520 0
+ 7877 13856
+ 6688 13860
= 15993 0
+ 237 231
+ 238 15995
+ 232 15996
+ 232 341
+ 237 15998
+ 231 15999
= 16000 0
+ 232 15995
+ 238 16002
+ 231 15998
+ 237 16004
= 16005 10175
spec 11167 231 11168
refl 16003
law 16008
subst 16006 16002 15568 16007 16009
spec 11189 15995 11190
subst 16001 16003 15569 16010 16011
+ 231 13856
+ 232 16013
+ 341 13860
+ 231 16015
= 16016 2629
= 16015 0
+ 231 237
+ 238 16019
+ 341 232
+ 237 16021
= 16022 10175
spec 7970 237 7971
refl 16020
law 16025
subst 16023 16019 15995 16024 16026
spec 11308 237 11309
subst 16018 16020 15996 16027 16028
refl 16014
law 16030
subst 16017 16013 15996 16029 16031
spec 15795 13856 15796
subst 15994 16014 15997 16032 16033
subst 15994 15997 15569 16012 16034
+ 7877 239
+ 6688 415
= 16037 15794
refl 16036
law 16039
subst 16038 239 13856 14089 16040
+ 0 415
= 14520 16042
refl 260
law 16044
subst 16043 233 7877 7972 16045
subst 15991 16036 15992 16041 16046
subst 15991 15992 15569 16035 16047
refl 264
law 16049
subst 15990 260 15569 16048 16050
subst 15567 15819 15576 15988 16051
subst 15567 15576 14546 15818 16052
refl 15564
law 16054
subst 15566 264 14546 16053 16055
+ 0 14523
= 14524 16057
= 14519 0
+ 1 14536
spec 6 14536 617
+ 1 258
+ 1 14518
= 16063 5
= 14518 0
+ 9815 8920
+ 9990 16066
+ 70 16067
+ 70 16068
* 1813 16069
+ 8587 3809
+ 9815 16071
+ 422 16072
+ 422 16073
* 1813 16074
= 16075 0
+ 16069 16069
+ 16074 16074
= 16078 0
+ 16068 16069
+ 70 16080
+ 16073 16074
+ 422 16082
= 16083 10180
= 16082 0
+ 16067 16069
+ 70 16086
+ 16072 16074
+ 422 16088
= 16089 10180
= 16088 0
+ 70 14531
+ 70 16092
+ 9990 16093
+ 422 14552
+ 422 16095
+ 9815 16096
= 16097 0
+ 9990 16092
+ 70 16099
+ 9815 16095
+ 422 16101
= 16102 10180
+ 9815 10180
+ 422 13360
= 16104 16105
spec 14703 70 14704
spec 16106 14531 16107
refl 16100
law 16109
subst 16103 16099 14533 16108 16110
spec 16106 16092 16107
subst 16098 16100 14534 16111 16112
+ 16066 16069
+ 9990 16114
+ 16071 16074
+ 9815 16116
= 16117 13360
= 16116 0
+ 9990 14529
+ 70 16120
+ 70 16121
+ 9815 16122
+ 9815 14550
+ 422 16124
+ 422 16125
+ 8587 16126
= 16127 0
+ 9815 16121
+ 70 16129
+ 8587 16125
+ 422 16131
= 16132 10180
= 16131 0
+ 9815 16120
+ 70 16135
+ 8587 16124
+ 422 16137
= 16138 10180
spec 13455 14529 13456
refl 16136
law 16141
subst 16139 16135 14531 16140 16142
+ 8587 10180
+ 422 9820
= 16144 16145
spec 13446 70 13447
spec 16146 16120 16147
subst 16134 16136 16092 16143 16148
refl 16130
law 16150
subst 16133 16129 16092 16149 16151
spec 16146 16121 16147
subst 16128 16130 16093 16152 16153
+ 8920 16069
+ 9815 16155
+ 3809 16074
+ 8587 16157
= 16158 9820
= 16157 0
+ 9815 14527
+ 9990 16161
+ 70 16162
+ 70 16163
+ 242 16164
+ 8587 14548
+ 9815 16166
+ 422 16167
+ 422 16168
+ 418 16169
= 16170 0
+ 242 16163
+ 70 16172
+ 418 16168
+ 422 16174
= 16175 10180
= 16174 0
+ 242 16162
+ 70 16178
+ 418 16167
+ 422 16180
= 16181 10180
= 16180 0
+ 242 16161
+ 9990 16184
+ 418 16166
+ 9815 16186
= 16187 13360
+ 418 9820
+ 8587 8610
= 16189 16190
spec 10193 9815 10194
spec 16191 14527 16192
refl 16185
law 16194
subst 16188 16184 14529 16193 16195
+ 418 13360
+ 9815 8610
= 16197 16198
spec 10193 9990 10194
spec 16199 16161 16200
subst 16183 16185 16120 16196 16201
refl 16179
law 16203
subst 16182 16178 16120 16202 16204
spec 10211 16162 10212
subst 16177 16179 16121 16205 16206
refl 16173
law 16208
subst 16176 16172 16121 16207 16209
spec 10211 16163 10212
subst 16171 16173 16122 16210 16211
+ 242 16069
+ 242 16213
+ 418 16074
+ 418 16215
= 16216 8610
= 16215 0
+ 242 16068
+ 70 16219
+ 418 16073
+ 422 16221
= 16222 10180
= 16221 0
+ 242 16067
+ 70 16225
+ 418 16072
+ 422 16227
= 16228 10180
= 16227 0
+ 242 16066
+ 9990 16231
+ 418 16071
+ 9815 16233
= 16234 13360
spec 16191 8920 16192
refl 16232
law 16237
subst 16235 16231 16161 16236 16238
spec 16199 16066 16200
subst 16230 16232 16162 16239 16240
refl 16226
law 16242
subst 16229 16225 16162 16241 16243
spec 10211 16067 10212
subst 16224 16226 16163 16244 16245
refl 16220
law 16247
subst 16223 16219 16163 16246 16248
spec 10211 16068 10212
subst 16218 16220 16164 16249 16250
refl 16214
law 16252
subst 16217 16213 16164 16251 16253
spec 9109 16069 9110
subst 16160 16214 16165 16254 16255
subst 16160 16165 16122 16212 16256
refl 16156
law 16258
subst 16159 16155 16122 16257 16259
+ 16071 0
+ 8587 9107
= 16261 16262
spec 13483 8920 13484
spec 16263 16069 16264
subst 16119 16156 16123 16260 16265
subst 16119 16123 16093 16154 16266
refl 16115
law 16268
subst 16118 16114 16093 16267 16269
+ 16072 0
+ 9815 16261
= 16271 16272
spec 15508 16066 15509
spec 16273 16069 16274
subst 16091 16115 16094 16270 16275
subst 16091 16094 14534 16113 16276
refl 16087
law 16278
subst 16090 16086 14534 16277 16279
+ 16073 0
+ 422 16271
= 16281 16282
spec 13833 16067 13834
spec 16283 16069 16284
subst 16085 16087 14535 16280 16285
refl 16081
law 16287
subst 16084 16080 14535 16286 16288
+ 16074 0
+ 422 16281
= 16290 16291
spec 13833 16068 13834
spec 16292 16069 16293
subst 16079 16081 14536 16289 16294
* 57 16069
+ 16296 16296
* 57 16074
+ 16298 16298
= 16299 0
+ 16069 16296
+ 16074 16298
= 16302 16290
= 16298 0
* 57 16068
+ 13932 16305
* 57 16073
+ 13935 16307
= 16308 0
+ 70 16305
+ 422 16307
= 16311 10180
= 16307 0
* 57 16067
+ 13932 16314
* 57 16072
+ 13935 16316
= 16317 0
+ 70 16314
+ 422 16316
= 16320 10180
= 16316 0
* 57 9990
* 57 16066
+ 16323 16324
* 57 9815
* 57 16071
+ 16326 16327
= 16328 0
+ 9990 16324
+ 9815 16327
= 16331 13360
= 16327 0
* 57 8920
+ 16326 16334
* 57 3809
+ 8819 16336
= 16337 0
+ 9815 16334
+ 8587 16336
= 16340 9820
= 16336 0
+ 8806 8806
+ 3653 3653
= 16344 0
+ 242 8806
+ 418 3653
= 16347 8610
refl 16346
law 16349
subst 16348 8806 242 8884 16350
+ 0 3653
= 16344 16352
refl 16343
law 16354
subst 16353 8806 242 8884 16355
subst 16345 16346 8920 16351 16356
spec 8891 242 8892
subst 16342 16343 8920 16357 16358
refl 16339
law 16360
subst 16341 16334 8920 16359 16361
+ 0 16336
= 16337 16363
spec 62 9815 617
refl 16335
law 16366
subst 16364 16326 9815 16365 16367
subst 16338 16339 16066 16362 16368
* 57 9820
+ 8819 61
= 16370 16371
spec 3719 9815 3720
spec 16372 8920 16373
subst 16333 16335 16066 16369 16374
refl 16330
law 16376
subst 16332 16324 16066 16375 16377
+ 0 16327
= 16328 16379
spec 62 9990 617
refl 16325
law 16382
subst 16380 16323 9990 16381 16383
subst 16329 16330 16067 16378 16384
* 57 13360
+ 16326 61
= 16386 16387
spec 3719 9990 3720
spec 16388 16066 16389
subst 16322 16325 16067 16385 16390
refl 16319
law 16392
subst 16321 16314 16067 16391 16393
+ 0 16316
= 16317 16395
refl 16315
law 16397
subst 16396 13932 70 13958 16398
subst 16318 16319 16068 16394 16399
* 57 10180
+ 13935 61
= 16401 16402
spec 3719 70 3720
spec 16403 16067 16404
subst 16313 16315 16068 16400 16405
refl 16310
law 16407
subst 16312 16305 16068 16406 16408
+ 0 16307
= 16308 16410
refl 16306
law 16412
subst 16411 13932 70 13958 16413
subst 16309 16310 16069 16409 16414
spec 16403 16068 16404
subst 16304 16306 16069 16415 16416
refl 16301
law 16418
subst 16303 16296 16069 16417 16419
+ 0 16298
= 16299 16421
refl 16297
law 16423
subst 16422 16296 16069 16417 16424
subst 16300 16301 16077 16420 16425
spec 3794 16069 3801
subst 16076 16297 16077 16426 16427
subst 16076 16077 14536 16295 16428
* 1813 248
* 1813 424
= 16431 3792
= 424 0
+ 16067 13802
+ 16072 13804
= 16435 0
+ 70 16066
+ 70 16437
+ 9990 16438
+ 422 16071
+ 422 16440
+ 9815 16441
= 16442 0
+ 9990 16437
+ 70 16444
+ 9815 16440
+ 422 16446
= 16447 10180
spec 16106 16066 16107
refl 16445
law 16450
subst 16448 16444 16068 16449 16451
spec 16106 16437 16107
subst 16443 16445 16069 16452 16453
+ 16066 13802
+ 9990 16455
+ 16071 13804
+ 9815 16457
= 16458 13360
= 16457 0
+ 70 8920
+ 70 16461
+ 9815 16462
+ 422 3809
+ 422 16464
+ 8587 16465
= 16466 0
+ 9815 16461
+ 70 16468
+ 8587 16464
+ 422 16470
= 16471 10180
spec 16146 8920 16147
refl 16469
law 16474
subst 16472 16468 16437 16473 16475
spec 16146 16461 16147
subst 16467 16469 16438 16476 16477
+ 8920 13802
+ 9815 16479
+ 3809 13804
+ 8587 16481
= 16482 9820
= 16481 0
+ 70 242
+ 70 16485
+ 242 16486
+ 422 418
+ 422 16488
+ 418 16489
= 16490 0
+ 242 16485
+ 70 16492
+ 418 16488
+ 422 16494
= 16495 10180
spec 10211 242 10212
refl 16493
law 16498
subst 16496 16492 16461 16497 16499
spec 10211 16485 10212
subst 16491 16493 16462 16500 16501
+ 242 13802
+ 242 16503
+ 418 13804
+ 418 16505
= 16506 8610
= 16505 0
+ 242 70
+ 70 16509
+ 418 422
+ 422 16511
= 16512 10180
+ 0 418
= 8610 16514
spec 18 242 617
spec 16515 70 16516
refl 16510
law 16518
subst 16513 16509 16485 16517 16519
spec 10211 70 10212
subst 16508 16510 16486 16520 16521
refl 16504
law 16523
subst 16507 16503 16486 16522 16524
spec 9109 13802 9110
subst 16484 16504 16487 16525 16526
subst 16484 16487 16462 16502 16527
refl 16480
law 16529
subst 16483 16479 16462 16528 16530
spec 16263 13802 16264
subst 16460 16480 16463 16531 16532
subst 16460 16463 16438 16478 16533
refl 16456
law 16535
subst 16459 16455 16438 16534 16536
spec 16273 13802 16274
subst 16436 16456 16439 16537 16538
subst 16436 16439 16069 16454 16539
+ 16067 247
+ 16072 423
= 16542 16271
refl 16541
law 16544
subst 16543 247 13802 13849 16545
+ 0 423
= 424 16547
= 421 0
+ 8920 13353
+ 3809 13355
= 16551 0
+ 9815 242
+ 9990 16553
+ 242 16554
+ 8587 418
+ 9815 16556
+ 418 16557
= 16558 0
+ 242 16553
+ 9990 16560
+ 418 16556
+ 9815 16562
= 16563 13360
spec 16191 242 16192
refl 16561
law 16566
subst 16564 16560 16066 16565 16567
spec 16199 16553 16200
subst 16559 16561 16067 16568 16569
+ 242 13353
+ 242 16571
+ 418 13355
+ 418 16573
= 16574 8610
= 16573 0
+ 242 9815
+ 9990 16577
+ 418 8587
+ 9815 16579
= 16580 13360
spec 16515 9815 16516
refl 16578
law 16583
subst 16581 16577 16553 16582 16584
spec 16199 9815 16200
subst 16576 16578 16554 16585 16586
refl 16572
law 16588
subst 16575 16571 16554 16587 16589
spec 9109 13353 9110
subst 16552 16572 16555 16590 16591
subst 16552 16555 16067 16570 16592
+ 8920 245
+ 3809 420
= 16595 9107
refl 16594
law 16597
subst 16596 245 13353 13412 16598
= 421 13416
refl 246
law 16601
subst 16600 244 8920 9010 16602
subst 16549 16594 16550 16599 16603
subst 16549 16550 16067 16593 16604
refl 248
law 16606
subst 16548 246 16067 16605 16607
subst 16433 16541 16434 16546 16608
subst 16433 16434 16069 16540 16609
refl 16430
law 16611
subst 16432 248 16069 16610 16612
* 0 424
= 14518 16614
refl 258
law 16616
subst 16615 230 1813 1833 16617
subst 16065 16430 16070 16613 16618
subst 16065 16070 14536 16429 16619
refl 16062
law 16621
subst 16064 258 14536 16620 16622
+ 0 14518
= 14519 16624
= 14517 0
+ 237 15570
+ 655 16627
+ 238 16628
* 1 16629
spec 55 16629 617
= 14517 54
= 416 0
+ 655 15570
+ 16634 13856
+ 13029 15579
+ 16636 13860
= 16637 0
+ 238 16627
+ 655 16639
+ 13029 10175
= 16641 15927
+ 8 13181
= 15887 16643
all 16644
spec 37 655 617
spec 16645 238 16646
spec 16642 16627 16647
+ 15570 13856
+ 655 16649
+ 15579 13860
+ 13029 16651
= 16652 13595
= 16651 0
+ 422 15569
+ 242 15578
= 16656 0
+ 422 15568
+ 238 16658
+ 242 15577
+ 237 16660
= 16661 10175
+ 242 2609
= 16663 4568
spec 13602 237 13603
spec 16664 7877 16665
refl 16659
law 16667
subst 16662 16658 16627 16666 16668
+ 242 10175
+ 237 2616
= 16670 16671
spec 13602 238 13603
spec 16672 15568 16673
subst 16657 16659 16639 16669 16674
+ 422 15992
+ 242 15993
= 16677 2616
refl 16676
law 16679
subst 16678 15992 15569 16035 16680
+ 15579 0
+ 242 15794
= 16682 16683
spec 3359 7877 3360
spec 16684 13856 16685
subst 16654 16676 16655 16681 16686
subst 16654 16655 16639 16675 16687
refl 16650
law 16689
subst 16653 16649 16639 16688 16690
+ 16636 0
+ 13029 16682
= 16692 16693
spec 15889 15570 15890
spec 16694 13856 16695
subst 16638 16650 16640 16691 16696
subst 16638 16640 16629 16648 16697
+ 16634 239
+ 16636 415
= 16700 16692
refl 16699
law 16702
subst 16701 239 13856 14089 16703
= 416 16042
= 414 0
+ 7877 13705
+ 6688 13707
= 16708 0
+ 422 231
+ 655 16710
+ 232 16711
+ 242 341
+ 13029 16713
+ 231 16714
= 16715 0
+ 232 16710
+ 655 16717
+ 231 16713
+ 13029 16719
= 16720 13595
spec 15683 231 15684
refl 16718
law 16723
subst 16721 16717 15570 16722 16724
spec 15701 16710 15702
subst 16716 16718 16634 16725 16726
+ 231 13705
+ 232 16728
+ 341 13707
+ 231 16730
= 16731 2629
= 16730 0
+ 231 422
+ 655 16734
+ 341 242
+ 13029 16736
= 16737 13595
spec 7970 422 7971
refl 16735
law 16740
subst 16738 16734 16710 16739 16741
spec 15777 422 15778
subst 16733 16735 16711 16742 16743
refl 16729
law 16745
subst 16732 16728 16711 16744 16746
spec 15795 13705 15796
subst 16709 16729 16712 16747 16748
subst 16709 16712 16634 16727 16749
+ 7877 235
+ 6688 413
= 16752 15794
refl 16751
law 16754
subst 16753 235 13705 13765 16755
= 414 13769
refl 236
law 16758
subst 16757 233 7877 7972 16759
subst 16706 16751 16707 16756 16760
subst 16706 16707 16634 16750 16761
refl 240
law 16763
subst 16705 236 16634 16762 16764
subst 16633 16699 16635 16704 16765
subst 16633 16635 16629 16698 16766
refl 257
law 16768
subst 16632 240 16629 16767 16769
subst 16626 16630 1 16631 16770
refl 259
law 16772
subst 16625 257 1 16771 16773
subst 16059 16062 16060 16623 16774
subst 16059 16060 14536 16061 16775
refl 265
law 16777
subst 16058 259 14536 16776 16778
subst 14526 15564 14547 16056 16779
subst 14526 14547 14516 15563 16780
subst 14525 265 14516 16781 16778
+ 14546 14536
+ 14567 14557
= 16784 0
+ 14545 14536
+ 238 16786
+ 14566 14557
+ 237 16788
= 16789 10175
= 16788 0
+ 14544 14536
+ 238 16792
+ 14565 14557
+ 237 16794
= 16795 10175
= 16794 0
+ 9990 14507
+ 9990 16798
+ 70 16799
+ 70 16800
+ 70 16801
+ 70 16802
+ 655 16803
+ 9815 14585
+ 9815 16805
+ 422 16806
+ 422 16807
+ 422 16808
+ 422 16809
+ 13029 16810
= 16811 0
+ 655 16802
+ 70 16813
+ 13029 16809
+ 422 16815
= 16816 10180
= 16815 0
+ 655 16801
+ 70 16819
+ 13029 16808
+ 422 16821
= 16822 10180
= 16821 0
+ 655 16800
+ 70 16825
+ 13029 16807
+ 422 16827
= 16828 10180
= 16827 0
+ 655 16799
+ 70 16831
+ 13029 16806
+ 422 16833
= 16834 10180
= 16833 0
+ 655 16798
+ 9990 16837
+ 13029 16805
+ 9815 16839
= 16840 13360
+ 13029 13360
+ 9815 13595
= 16842 16843
spec 16645 9990 16646
spec 16844 14507 16845
refl 16838
law 16847
subst 16841 16837 14509 16846 16848
spec 16844 16798 16845
subst 16836 16838 14510 16849 16850
refl 16832
law 16852
subst 16835 16831 14510 16851 16853
+ 13029 10180
+ 422 13595
= 16855 16856
spec 16645 70 16646
spec 16857 16799 16858
subst 16830 16832 14511 16854 16859
refl 16826
law 16861
subst 16829 16825 14511 16860 16862
spec 16857 16800 16858
subst 16824 16826 14512 16863 16864
refl 16820
law 16866
subst 16823 16819 14512 16865 16867
spec 16857 16801 16858
subst 16818 16820 14513 16868 16869
refl 16814
law 16871
subst 16817 16813 14513 16870 16872
spec 16857 16802 16858
subst 16812 16814 14514 16873 16874
+ 14543 14536
+ 655 16876
+ 14564 14557
+ 13029 16878
= 16879 13595
= 16878 0
+ 9990 14506
+ 9990 16882
+ 70 16883
+ 70 16884
+ 70 16885
+ 70 16886
+ 655 16887
+ 9815 14584
+ 9815 16889
+ 422 16890
+ 422 16891
+ 422 16892
+ 422 16893
+ 13029 16894
= 16895 0
+ 655 16886
+ 70 16897
+ 13029 16893
+ 422 16899
= 16900 10180
= 16899 0
+ 655 16885
+ 70 16903
+ 13029 16892
+ 422 16905
= 16906 10180
= 16905 0
+ 655 16884
+ 70 16909
+ 13029 16891
+ 422 16911
= 16912 10180
= 16911 0
+ 655 16883
+ 70 16915
+ 13029 16890
+ 422 16917
= 16918 10180
= 16917 0
+ 655 16882
+ 9990 16921
+ 13029 16889
+ 9815 16923
= 16924 13360
spec 16844 14506 16845
refl 16922
law 16927
subst 16925 16921 16798 16926 16928
spec 16844 16882 16845
subst 16920 16922 16799 16929 16930
refl 16916
law 16932
subst 16919 16915 16799 16931 16933
spec 16857 16883 16858
subst 16914 16916 16800 16934 16935
refl 16910
law 16937
subst 16913 16909 16800 16936 16938
spec 16857 16884 16858
subst 16908 16910 16801 16939 16940
refl 16904
law 16942
subst 16907 16903 16801 16941 16943
spec 16857 16885 16858
subst 16902 16904 16802 16944 16945
refl 16898
law 16947
subst 16901 16897 16802 16946 16948
spec 16857 16886 16858
subst 16896 16898 16803 16949 16950
+ 14542 14536
+ 655 16952
+ 14563 14557
+ 13029 16954
= 16955 13595
= 16954 0
+ 9990 14505
+ 9990 16958
+ 70 16959
+ 70 16960
+ 70 16961
+ 70 16962
+ 237 16963
+ 9815 14583
+ 9815 16965
+ 422 16966
+ 422 16967
+ 422 16968
+ 422 16969
+ 232 16970
= 16971 0
+ 237 16962
+ 70 16973
+ 232 16969
+ 422 16975
= 16976 10180
= 16975 0
+ 237 16961
+ 70 16979
+ 232 16968
+ 422 16981
= 16982 10180
= 16981 0
+ 237 16960
+ 70 16985
+ 232 16967
+ 422 16987
= 16988 10180
= 16987 0
+ 237 16959
+ 70 16991
+ 232 16966
+ 422 16993
= 16994 10180
= 16993 0
+ 237 16958
+ 9990 16997
+ 232 16965
+ 9815 16999
= 17000 13360
+ 232 13360
+ 9815 2609
= 17002 17003
spec 13899 9990 13900
spec 17004 14505 17005
refl 16998
law 17007
subst 17001 16997 16882 17006 17008
spec 17004 16958 17005
subst 16996 16998 16883 17009 17010
refl 16992
law 17012
subst 16995 16991 16883 17011 17013
spec 13896 16959 13901
subst 16990 16992 16884 17014 17015
refl 16986
law 17017
subst 16989 16985 16884 17016 17018
spec 13896 16960 13901
subst 16984 16986 16885 17019 17020
refl 16980
law 17022
subst 16983 16979 16885 17021 17023
spec 13896 16961 13901
subst 16978 16980 16886 17024 17025
refl 16974
law 17027
subst 16977 16973 16886 17026 17028
spec 13896 16962 13901
subst 16972 16974 16887 17029 17030
+ 14541 14536
+ 237 17032
+ 14562 14557
+ 232 17034
= 17035 2609
= 17034 0
+ 9990 14504
+ 9990 17038
+ 70 17039
+ 70 17040
+ 70 17041
+ 70 17042
+ 237 17043
+ 9815 14582
+ 9815 17045
+ 422 17046
+ 422 17047
+ 422 17048
+ 422 17049
+ 232 17050
= 17051 0
+ 237 17042
+ 70 17053
+ 232 17049
+ 422 17055
= 17056 10180
= 17055 0
+ 237 17041
+ 70 17059
+ 232 17048
+ 422 17061
= 17062 10180
= 17061 0
+ 237 17040
+ 70 17065
+ 232 17047
+ 422 17067
= 17068 10180
= 17067 0
+ 237 17039
+ 70 17071
+ 232 17046
+ 422 17073
= 17074 10180
= 17073 0
+ 237 17038
+ 9990 17077
+ 232 17045
+ 9815 17079
= 17080 13360
spec 17004 14504 17005
refl 17078
law 17083
subst 17081 17077 16958 17082 17084
spec 17004 17038 17005
subst 17076 17078 16959 17085 17086
refl 17072
law 17088
subst 17075 17071 16959 17087 17089
spec 13896 17039 13901
subst 17070 17072 16960 17090 17091
refl 17066
law 17093
subst 17069 17065 16960 17092 17094
spec 13896 17040 13901
subst 17064 17066 16961 17095 17096
refl 17060
law 17098
subst 17063 17059 16961 17097 17099
spec 13896 17041 13901
subst 17058 17060 16962 17100 17101
refl 17054
law 17103
subst 17057 17053 16962 17102 17104
spec 13896 17042 13901
subst 17052 17054 16963 17105 17106
+ 14540 14536
+ 237 17108
+ 14561 14557
+ 232 17110
= 17111 2609
= 17110 0
+ 9990 14503
+ 9990 17114
+ 70 17115
+ 70 17116
+ 70 17117
+ 70 17118
+ 422 17119
+ 9815 14581
+ 9815 17121
+ 422 17122
+ 422 17123
+ 422 17124
+ 422 17125
+ 242 17126
= 17127 0
+ 422 17118
+ 70 17129
+ 242 17125
+ 422 17131
= 17132 10180
= 17131 0
+ 422 17117
+ 70 17135
+ 242 17124
+ 422 17137
= 17138 10180
= 17137 0
+ 422 17116
+ 70 17141
+ 242 17123
+ 422 17143
= 17144 10180
= 17143 0
+ 422 17115
+ 70 17147
+ 242 17122
+ 422 17149
= 17150 10180
= 17149 0
+ 422 17114
+ 9990 17153
+ 242 17121
+ 9815 17155
= 17156 13360
+ 242 13360
+ 9815 2616
= 17158 17159
spec 13602 9990 13603
spec 17160 14503 17161
refl 17154
law 17163
subst 17157 17153 17038 17162 17164
spec 17160 17114 17161
subst 17152 17154 17039 17165 17166
refl 17148
law 17168
subst 17151 17147 17039 17167 17169
+ 242 10180
+ 422 2616
= 17171 17172
spec 13602 70 13603
spec 17173 17115 17174
subst 17146 17148 17040 17170 17175
refl 17142
law 17177
subst 17145 17141 17040 17176 17178
spec 17173 17116 17174
subst 17140 17142 17041 17179 17180
refl 17136
law 17182
subst 17139 17135 17041 17181 17183
spec 17173 17117 17174
subst 17134 17136 17042 17184 17185
refl 17130
law 17187
subst 17133 17129 17042 17186 17188
spec 17173 17118 17174
subst 17128 17130 17043 17189 17190
+ 14539 14536
+ 422 17192
+ 14560 14557
+ 242 17194
= 17195 2616
= 17194 0
+ 9990 14502
+ 9990 17198
+ 70 17199
+ 70 17200
+ 70 17201
+ 70 17202
+ 422 17203
+ 9815 14580
+ 9815 17205
+ 422 17206
+ 422 17207
+ 422 17208
+ 422 17209
+ 242 17210
= 17211 0
+ 422 17202
+ 70 17213
+ 242 17209
+ 422 17215
= 17216 10180
= 17215 0
+ 422 17201
+ 70 17219
+ 242 17208
+ 422 17221
= 17222 10180
= 17221 0
+ 422 17200
+ 70 17225
+ 242 17207
+ 422 17227
= 17228 10180
= 17227 0
+ 422 17199
+ 70 17231
+ 242 17206
+ 422 17233
= 17234 10180
= 17233 0
+ 422 17198
+ 9990 17237
+ 242 17205
+ 9815 17239
= 17240 13360
spec 17160 14502 17161
refl 17238
law 17243
subst 17241 17237 17114 17242 17244
spec 17160 17198 17161
subst 17236 17238 17115 17245 17246
refl 17232
law 17248
subst 17235 17231 17115 17247 17249
spec 17173 17199 17174
subst 17230 17232 17116 17250 17251
refl 17226
law 17253
subst 17229 17225 17116 17252 17254
spec 17173 17200 17174
subst 17224 17226 17117 17255 17256
refl 17220
law 17258
subst 17223 17219 17117 17257 17259
spec 17173 17201 17174
subst 17218 17220 17118 17260 17261
refl 17214
law 17263
subst 17217 17213 17118 17262 17264
spec 17173 17202 17174
subst 17212 17214 17119 17265 17266
+ 14538 14536
+ 422 17268
+ 14559 14557
+ 242 17270
= 17271 2616
= 17270 0
+ 9815 14499
+ 9815 17274
+ 9990 17275
+ 9990 17276
+ 70 17277
+ 70 17278
+ 70 17279
+ 70 17280
+ 232 17281
+ 8587 14577
+ 8587 17283
+ 9815 17284
+ 9815 17285
+ 422 17286
+ 422 17287
+ 422 17288
+ 422 17289
+ 231 17290
= 17291 0
+ 232 17280
+ 70 17293
+ 231 17289
+ 422 17295
= 17296 10180
= 17295 0
+ 232 17279
+ 70 17299
+ 231 17288
+ 422 17301
= 17302 10180
= 17301 0
+ 232 17278
+ 70 17305
+ 231 17287
+ 422 17307
= 17308 10180
= 17307 0
+ 232 17277
+ 70 17311
+ 231 17286
+ 422 17313
= 17314 10180
= 17313 0
+ 232 17276
+ 9990 17317
+ 231 17285
+ 9815 17319
= 17320 13360
= 17319 0
+ 232 17275
+ 9990 17323
+ 231 17284
+ 9815 17325
= 17326 13360
= 17325 0
+ 232 17274
+ 9815 17329
+ 231 17283
+ 8587 17331
= 17332 9820
+ 231 9820
+ 8587 2629
= 17334 17335
spec 7219 9815 7220
spec 17336 14499 17337
refl 17330
law 17339
subst 17333 17329 14501 17338 17340
spec 17336 17274 17337
subst 17328 17330 14502 17341 17342
refl 17324
law 17344
subst 17327 17323 14502 17343 17345
+ 231 13360
+ 9815 2629
= 17347 17348
spec 7219 9990 7220
spec 17349 17275 17350
subst 17322 17324 17198 17346 17351
refl 17318
law 17353
subst 17321 17317 17198 17352 17354
spec 17349 17276 17350
subst 17316 17318 17199 17355 17356
refl 17312
law 17358
subst 17315 17311 17199 17357 17359
spec 11175 17277 11176
subst 17310 17312 17200 17360 17361
refl 17306
law 17363
subst 17309 17305 17200 17362 17364
spec 11175 17278 11176
subst 17304 17306 17201 17365 17366
refl 17300
law 17368
subst 17303 17299 17201 17367 17369
spec 11175 17279 11176
subst 17298 17300 17202 17370 17371
refl 17294
law 17373
subst 17297 17293 17202 17372 17374
spec 11175 17280 11176
subst 17292 17294 17203 17375 17376
+ 14537 14536
+ 232 17378
+ 14558 14557
+ 231 17380
= 17381 2629
= 17380 0
+ 9815 14498
+ 9815 17384
+ 9990 17385
+ 9990 17386
+ 70 17387
+ 70 17388
+ 70 17389
+ 70 17390
+ 232 17391
+ 8587 14576
+ 8587 17393
+ 9815 17394
+ 9815 17395
+ 422 17396
+ 422 17397
+ 422 17398
+ 422 17399
+ 231 17400
= 17401 0
+ 232 17390
+ 70 17403
+ 231 17399
+ 422 17405
= 17406 10180
= 17405 0
+ 232 17389
+ 70 17409
+ 231 17398
+ 422 17411
= 17412 10180
= 17411 0
+ 232 17388
+ 70 17415
+ 231 17397
+ 422 17417
= 17418 10180
= 17417 0
+ 232 17387
+ 70 17421
+ 231 17396
+ 422 17423
= 17424 10180
= 17423 0
+ 232 17386
+ 9990 17427
+ 231 17395
+ 9815 17429
= 17430 13360
= 17429 0
+ 232 17385
+ 9990 17433
+ 231 17394
+ 9815 17435
= 17436 13360
= 17435 0
+ 232 17384
+ 9815 17439
+ 231 17393
+ 8587 17441
= 17442 9820
spec 17336 14498 17337
refl 17440
law 17445
subst 17443 17439 17274 17444 17446
spec 17336 17384 17337
subst 17438 17440 17275 17447 17448
refl 17434
law 17450
subst 17437 17433 17275 17449 17451
spec 17349 17385 17350
subst 17432 17434 17276 17452 17453
refl 17428
law 17455
subst 17431 17427 17276 17454 17456
spec 17349 17386 17350
subst 17426 17428 17277 17457 17458
refl 17422
law 17460
subst 17425 17421 17277 17459 17461
spec 11175 17387 11176
subst 17420 17422 17278 17462 17463
refl 17416
law 17465
subst 17419 17415 17278 17464 17466
spec 11175 17388 11176
subst 17414 17416 17279 17467 17468
refl 17410
law 17470
subst 17413 17409 17279 17469 17471
spec 11175 17389 11176
subst 17408 17410 17280 17472 17473
refl 17404
law 17475
subst 17407 17403 17280 17474 17476
spec 11175 17390 11176
subst 17402 17404 17281 17477 17478
+ 7492 14536
+ 232 17480
+ 7529 14557
+ 231 17482
= 17483 2629
= 17482 0
+ 242 4052
+ 242 17486
+ 9815 17487
+ 9815 17488
+ 9990 17489
+ 9990 17490
+ 70 17491
+ 70 17492
+ 70 17493
+ 70 17494
+ 231 17495
+ 418 4655
+ 418 17497
+ 8587 17498
+ 8587 17499
+ 9815 17500
+ 9815 17501
+ 422 17502
+ 422 17503
+ 422 17504
+ 422 17505
+ 341 17506
= 17507 0
+ 231 17494
+ 70 17509
+ 341 17505
+ 422 17511
= 17512 10180
= 17511 0
+ 231 17493
+ 70 17515
+ 341 17504
+ 422 17517
= 17518 10180
= 17517 0
+ 231 17492
+ 70 17521
+ 341 17503
+ 422 17523
= 17524 10180
= 17523 0
+ 231 17491
+ 70 17527
+ 341 17502
+ 422 17529
= 17530 10180
= 17529 0
+ 231 17490
+ 9990 17533
+ 341 17501
+ 9815 17535
= 17536 13360
= 17535 0
+ 231 17489
+ 9990 17539
+ 341 17500
+ 9815 17541
= 17542 13360
= 17541 0
+ 231 17488
+ 9815 17545
+ 341 17499
+ 8587 17547
= 17548 9820
= 17547 0
+ 231 17487
+ 9815 17551
+ 341 17498
+ 8587 17553
= 17554 9820
= 17553 0
+ 231 17486
+ 242 17557
+ 341 17497
+ 418 17559
= 17560 8610
= 17559 0
+ 231 4052
+ 242 17563
+ 341 4655
+ 418 17565
= 17566 8610
= 17565 0
+ 231 4051
+ 242 17569
+ 341 4654
+ 418 17571
= 17572 8610
+ 341 8610
+ 418 2636
= 17574 17575
spec 4089 242 4090
spec 17576 231 17577
refl 17570
law 17579
subst 17573 17569 14495 17578 17580
spec 17576 4051 17577
subst 17568 17570 14496 17581 17582
refl 17564
law 17584
subst 17567 17563 14496 17583 17585
spec 17576 4052 17577
subst 17562 17564 14497 17586 17587
refl 17558
law 17589
subst 17561 17557 14497 17588 17590
spec 17576 17486 17577
subst 17556 17558 14498 17591 17592
refl 17552
law 17594
subst 17555 17551 14498 17593 17595
+ 341 9820
+ 8587 2636
= 17597 17598
spec 4089 9815 4090
spec 17599 17487 17600
subst 17550 17552 17384 17596 17601
refl 17546
law 17603
subst 17549 17545 17384 17602 17604
spec 17599 17488 17600
subst 17544 17546 17385 17605 17606
refl 17540
law 17608
subst 17543 17539 17385 17607 17609
+ 341 13360
+ 9815 2636
= 17611 17612
spec 4089 9990 4090
spec 17613 17489 17614
subst 17538 17540 17386 17610 17615
refl 17534
law 17617
subst 17537 17533 17386 17616 17618
spec 17613 17490 17614
subst 17532 17534 17387 17619 17620
refl 17528
law 17622
subst 17531 17527 17387 17621 17623
spec 11294 17491 11295
subst 17526 17528 17388 17624 17625
refl 17522
law 17627
subst 17525 17521 17388 17626 17628
spec 11294 17492 11295
subst 17520 17522 17389 17629 17630
refl 17516
law 17632
subst 17519 17515 17389 17631 17633
spec 11294 17493 11295
subst 17514 17516 17390 17634 17635
refl 17510
law 17637
subst 17513 17509 17390 17636 17638
spec 11294 17494 11295
subst 17508 17510 17391 17639 17640
+ 231 14536
+ 231 17642
+ 341 14557
+ 341 17644
= 17645 2636
= 17644 0
+ 231 14535
+ 70 17648
+ 341 14556
+ 422 17650
= 17651 10180
= 17650 0
+ 231 14534
+ 70 17654
+ 341 14555
+ 422 17656
= 17657 10180
= 17656 0
+ 231 14533
+ 70 17660
+ 341 14554
+ 422 17662
= 17663 10180
= 17662 0
+ 231 14532
+ 70 17666
+ 341 14553
+ 422 17668
= 17669 10180
= 17668 0
+ 231 14531
+ 9990 17672
+ 341 14552
+ 9815 17674
= 17675 13360
= 17674 0
+ 231 14530
+ 9990 17678
+ 341 14551
+ 9815 17680
= 17681 13360
= 17680 0
+ 231 14529
+ 9815 17684
+ 341 14550
+ 8587 17686
= 17687 9820
= 17686 0
+ 231 14528
+ 9815 17690
+ 341 14549
+ 8587 17692
= 17693 9820
= 17692 0
+ 231 14527
+ 242 17696
+ 341 14548
+ 418 17698
= 17699 8610
= 17698 0
+ 231 8920
+ 242 17702
+ 341 3809
+ 418 17704
= 17705 8610
= 17704 0
+ 231 242
+ 242 17708
+ 341 418
+ 418 17710
= 17711 8610
spec 7970 242 7971
refl 17709
law 17714
subst 17712 17708 4051 17713 17715
spec 17576 242 17577
subst 17707 17709 4052 17716 17717
refl 17703
law 17719
subst 17706 17702 4052 17718 17720
spec 17576 8920 17577
subst 17701 17703 17486 17721 17722
refl 17697
law 17724
subst 17700 17696 17486 17723 17725
spec 17576 14527 17577
subst 17695 17697 17487 17726 17727
refl 17691
law 17729
subst 17694 17690 17487 17728 17730
spec 17599 14528 17600
subst 17689 17691 17488 17731 17732
refl 17685
law 17734
subst 17688 17684 17488 17733 17735
spec 17599 14529 17600
subst 17683 17685 17489 17736 17737
refl 17679
law 17739
subst 17682 17678 17489 17738 17740
spec 17613 14530 17614
subst 17677 17679 17490 17741 17742
refl 17673
law 17744
subst 17676 17672 17490 17743 17745
spec 17613 14531 17614
subst 17671 17673 17491 17746 17747
refl 17667
law 17749
subst 17670 17666 17491 17748 17750
spec 11294 14532 11295
subst 17665 17667 17492 17751 17752
refl 17661
law 17754
subst 17664 17660 17492 17753 17755
spec 11294 14533 11295
subst 17659 17661 17493 17756 17757
refl 17655
law 17759
subst 17658 17654 17493 17758 17760
spec 11294 14534 11295
subst 17653 17655 17494 17761 17762
refl 17649
law 17764
subst 17652 17648 17494 17763 17765
spec 11294 14535 11295
subst 17647 17649 17495 17766 17767
refl 17643
law 17769
subst 17646 17642 17495 17768 17770
spec 7532 14536 7533
subst 17485 17643 17496 17771 17772
subst 17485 17496 17391 17641 17773
refl 17481
law 17775
subst 17484 17480 17391 17774 17776
+ 14558 0
+ 231 7530
= 17778 17779
spec 3344 7492 3345
spec 17780 14536 17781
subst 17383 17481 17392 17777 17782
subst 17383 17392 17281 17479 17783
refl 17379
law 17785
subst 17382 17378 17281 17784 17786
+ 14559 0
+ 231 17778
= 17788 17789
spec 3344 14537 3345
spec 17790 14536 17791
subst 17273 17379 17282 17787 17792
subst 17273 17282 17203 17377 17793
refl 17269
law 17795
subst 17272 17268 17203 17794 17796
+ 14560 0
+ 242 17788
= 17798 17799
spec 3359 14538 3360
spec 17800 14536 17801
subst 17197 17269 17204 17797 17802
subst 17197 17204 17119 17267 17803
refl 17193
law 17805
subst 17196 17192 17119 17804 17806
+ 14561 0
+ 242 17798
= 17808 17809
spec 3359 14539 3360
spec 17810 14536 17811
subst 17113 17193 17120 17807 17812
subst 17113 17120 17043 17191 17813
refl 17109
law 17815
subst 17112 17108 17043 17814 17816
+ 14562 0
+ 232 17808
= 17818 17819
spec 3383 14540 3384
spec 17820 14536 17821
subst 17037 17109 17044 17817 17822
subst 17037 17044 16963 17107 17823
refl 17033
law 17825
subst 17036 17032 16963 17824 17826
+ 14563 0
+ 232 17818
= 17828 17829
spec 3383 14541 3384
spec 17830 14536 17831
subst 16957 17033 16964 17827 17832
subst 16957 16964 16887 17031 17833
refl 16953
law 17835
subst 16956 16952 16887 17834 17836
+ 14564 0
+ 13029 17828
= 17838 17839
spec 15889 14542 15890
spec 17840 14536 17841
subst 16881 16953 16888 17837 17842
subst 16881 16888 16803 16951 17843
refl 16877
law 17845
subst 16880 16876 16803 17844 17846
+ 14565 0
+ 13029 17838
= 17848 17849
spec 15889 14543 15890
spec 17850 14536 17851
subst 16797 16877 16804 17847 17852
subst 16797 16804 14514 16875 17853
refl 16793
law 17855
subst 16796 16792 14514 17854 17856
+ 14566 0
+ 237 17848
= 17858 17859
spec 11553 14544 11554
spec 17860 14536 17861
subst 16791 16793 14515 17857 17862
refl 16787
law 17864
subst 16790 16786 14515 17863 17865
+ 14567 0
+ 237 17858
= 17867 17868
spec 11553 14545 11554
spec 17869 14536 17870
subst 16785 16787 14516 17866 17871
+ 14546 255
+ 14567 14492
= 17874 17867
= 14492 0
+ 9815 16066
+ 9990 17877
+ 9990 17878
+ 70 17879
+ 70 17880
+ 16462 17881
+ 8587 16071
+ 9815 17883
+ 9815 17884
+ 422 17885
+ 422 17886
+ 16465 17887
= 17888 0
+ 16461 17881
+ 70 17890
+ 16464 17887
+ 422 17892
= 17893 10180
= 17892 0
+ 8920 17881
+ 70 17896
+ 3809 17887
+ 422 17898
= 17899 10180
= 17898 0
+ 9815 16161
+ 9990 17902
+ 9990 17903
+ 70 17904
+ 70 17905
+ 242 17906
+ 8587 16166
+ 9815 17908
+ 9815 17909
+ 422 17910
+ 422 17911
+ 418 17912
= 17913 0
+ 242 17905
+ 70 17915
+ 418 17911
+ 422 17917
= 17918 10180
= 17917 0
+ 242 17904
+ 70 17921
+ 418 17910
+ 422 17923
= 17924 10180
= 17923 0
+ 242 17903
+ 9990 17927
+ 418 17909
+ 9815 17929
= 17930 13360
= 17929 0
+ 242 17902
+ 9990 17933
+ 418 17908
+ 9815 17935
= 17936 13360
= 17935 0
+ 9815 16184
+ 8587 16186
= 17940 9820
refl 17939
law 17942
subst 17941 16184 14529 16193 17943
spec 16191 16161 16192
subst 17938 17939 14530 17944 17945
refl 17934
law 17947
subst 17937 17933 14530 17946 17948
spec 16199 17902 16200
subst 17932 17934 14531 17949 17950
refl 17928
law 17952
subst 17931 17927 14531 17951 17953
spec 16199 17903 16200
subst 17926 17928 14532 17954 17955
refl 17922
law 17957
subst 17925 17921 14532 17956 17958
spec 10211 17904 10212
subst 17920 17922 14533 17959 17960
refl 17916
law 17962
subst 17919 17915 14533 17961 17963
spec 10211 17905 10212
subst 17914 17916 14534 17964 17965
+ 242 17881
+ 242 17967
+ 418 17887
+ 418 17969
= 17970 8610
= 17969 0
+ 242 17880
+ 70 17973
+ 418 17886
+ 422 17975
= 17976 10180
= 17975 0
+ 242 17879
+ 70 17979
+ 418 17885
+ 422 17981
= 17982 10180
= 17981 0
+ 242 17878
+ 9990 17985
+ 418 17884
+ 9815 17987
= 17988 13360
= 17987 0
+ 242 17877
+ 9990 17991
+ 418 17883
+ 9815 17993
= 17994 13360
= 17993 0
+ 9815 16231
+ 8587 16233
= 17998 9820
refl 17997
law 18000
subst 17999 16231 16161 16236 18001
spec 16191 16066 16192
subst 17996 17997 17902 18002 18003
refl 17992
law 18005
subst 17995 17991 17902 18004 18006
spec 16199 17877 16200
subst 17990 17992 17903 18007 18008
refl 17986
law 18010
subst 17989 17985 17903 18009 18011
spec 16199 17878 16200
subst 17984 17986 17904 18012 18013
refl 17980
law 18015
subst 17983 17979 17904 18014 18016
spec 10211 17879 10212
subst 17978 17980 17905 18017 18018
refl 17974
law 18020
subst 17977 17973 17905 18019 18021
spec 10211 17880 10212
subst 17972 17974 17906 18022 18023
refl 17968
law 18025
subst 17971 17967 17906 18024 18026
spec 9109 17881 9110
subst 17901 17968 17907 18027 18028
subst 17901 17907 14534 17966 18029
refl 17897
law 18031
subst 17900 17896 14534 18030 18032
+ 16464 0
+ 422 9107
= 18034 18035
spec 13833 8920 13834
spec 18036 17881 18037
subst 17895 17897 14535 18033 18038
refl 17891
law 18040
subst 17894 17890 14535 18039 18041
+ 16465 0
+ 422 18034
= 18043 18044
spec 13833 16461 13834
spec 18045 17881 18046
subst 17889 17891 14536 18042 18047
+ 16462 254
+ 16465 14491
= 18050 18043
= 14491 0
+ 70 16554
+ 18053 18053
+ 422 16557
+ 18055 18055
= 18056 0
+ 16554 18053
+ 70 18058
+ 16557 18055
+ 422 18060
= 18061 10180
= 18060 0
+ 70 17878
+ 9990 18064
spec 16106 17878 16107
+ 16553 18053
+ 9990 18067
+ 16556 18055
+ 9815 18069
= 18070 13360
= 18069 0
+ 9815 16068
+ 8587 16073
= 18074 0
+ 9815 16067
+ 70 18076
+ 8587 16072
+ 422 18078
= 18079 10180
spec 13455 16066 13456
refl 18077
law 18082
subst 18080 18076 17878 18081 18083
spec 16146 16067 16147
subst 18075 18077 18064 18084 18085
+ 242 18053
+ 9815 18087
+ 418 18055
+ 8587 18089
= 18090 9820
= 18089 0
+ 70 16555
+ 422 16558
= 18094 10180
refl 18093
law 18096
subst 18095 16555 16067 16570 18097
spec 10211 16554 10212
subst 18092 18093 16068 18098 18099
refl 18088
law 18101
subst 18091 18087 16068 18100 18102
+ 16556 0
= 18104 16190
spec 13483 242 13484
spec 18105 18053 18106
subst 18072 18088 18073 18103 18107
subst 18072 18073 18064 18086 18108
refl 18068
law 18110
subst 18071 18067 18064 18109 18111
+ 16557 0
+ 9815 18104
= 18113 18114
spec 15508 16553 15509
spec 18115 18053 18116
subst 18063 18068 18065 18112 18117
subst 18063 18065 17880 18066 18118
refl 18059
law 18120
subst 18062 18058 17880 18119 18121
+ 18055 0
+ 422 18113
= 18123 18124
spec 13833 16554 13834
spec 18125 18053 18126
subst 18057 18059 17881 18122 18127
+ 18053 253
+ 18055 14490
= 18130 18123
= 14490 0
* 567 566
* 14335 843
= 18134 0
+ 70 9990
+ 18136 16553
+ 422 9815
+ 18138 0
= 18139 16105
spec 13833 9990 13834
spec 18140 16553 18141
* 0 566
* 107 566
+ 18143 18144
* 8 843
* 122 843
+ 18146 18147
= 18148 0
+ 18136 18144
+ 18138 18147
= 18151 18139
= 18147 0
+ 143 243
+ 141 343
= 18155 0
+ 9815 243
+ 8587 343
= 18158 9820
refl 18157
law 18160
subst 18159 243 242 9007 18161
+ 0 343
= 18155 18163
refl 18154
law 18165
subst 18164 143 9815 9827 18166
subst 18156 18157 16553 18162 18167
* 122 28
+ 141 300
= 18169 18170
spec 4940 8 4941
spec 18171 20 18172
subst 18153 18154 16553 18168 18173
refl 18150
law 18175
subst 18152 18144 16553 18174 18176
+ 0 18147
= 18148 18178
* 8 28
+ 422 65
= 18180 18181
spec 79 8 11584
spec 18182 20 18183
refl 18145
law 18185
subst 18179 18143 18136 18184 18186
subst 18149 18150 18137 18177 18187
spec 15963 566 15964
subst 18135 18145 18137 18188 18189
subst 18135 18137 18053 18142 18190
* 567 21
* 14335 358
= 18193 15961
refl 18192
law 18195
subst 18194 21 566 858 18196
= 14490 4641
refl 253
law 18199
subst 18198 108 567 849 18200
subst 18132 18192 18133 18197 18201
subst 18132 18133 18053 18191 18202
refl 18129
law 18204
subst 18131 253 18053 18203 18205
+ 0 14490
= 14491 18207
= 14489 0
* 566 567
* 843 14335
= 18211 0
+ 70 9815
+ 9990 242
+ 18213 18214
+ 422 8587
+ 9815 418
+ 18216 18217
= 18218 0
+ 9815 18214
+ 70 18220
+ 8587 18217
+ 422 18222
= 18223 10180
spec 13455 242 13456
refl 18221
law 18226
subst 18224 18220 16554 18225 18227
+ 18216 0
= 18229 16145
spec 13833 9815 13834
spec 18230 18214 18231
subst 18219 18221 18053 18228 18232
* 8 567
* 20 567
+ 18234 18235
* 20 14335
* 107 14335
+ 18237 18238
= 18239 0
+ 18213 18235
+ 18216 18238
= 18242 18229
= 18238 0
+ 76 242
+ 143 418
= 18246 16514
refl 18245
law 18248
subst 18247 76 9990 13402 18249
spec 4599 0 4600
spec 4614 107 18251
subst 18244 18245 18214 18250 18252
refl 18241
law 18254
subst 18243 18235 18214 18253 18255
+ 0 18238
= 18239 18257
= 18237 0
+ 65 9815
+ 75 8587
= 18261 9821
refl 18260
law 18263
subst 18262 65 70 11569 18264
spec 78 107 11573
subst 18259 18260 18213 18265 18266
refl 18236
law 18268
subst 18258 18234 18213 18267 18269
subst 18240 18241 18215 18256 18270
spec 4625 567 4631
subst 18212 18236 18215 18271 18272
subst 18212 18215 18053 18233 18273
* 566 108
* 843 220
= 18276 4623
refl 18275
law 18278
subst 18277 108 567 849 18279
= 14489 15974
refl 252
law 18282
subst 18281 21 566 858 18283
subst 18209 18275 18210 18280 18284
subst 18209 18210 18053 18274 18285
refl 254
law 18287
subst 18208 252 18053 18286 18288
subst 18052 18129 18054 18206 18289
subst 18052 18054 17881 18128 18290
refl 18049
law 18292
subst 18051 254 17881 18291 18293
+ 0 14491
= 14492 18295
= 14488 0
+ 8920 247
+ 3809 423
= 18299 9107
refl 18298
law 18301
subst 18300 247 13802 13849 18302
= 14488 16547
refl 251
law 18305
subst 18304 244 8920 9010 18306
subst 18297 18298 16479 18303 18307
subst 18297 16479 16462 16528 18308
refl 255
law 18310
subst 18296 251 16462 18309 18311
subst 17876 18049 17882 18294 18312
subst 17876 17882 14536 18048 18313
refl 17873
law 18315
subst 17875 255 14536 18314 18316
+ 0 14492
= 14493 18318
= 14487 0
+ 14546 1
add0 14546
law 18322
+ 14546 249
+ 14567 14486
= 18325 17867
= 14486 0
* 1 16069
spec 55 16069 617
= 14486 54
refl 249
law 18331
subst 18330 248 16069 16610 18332
subst 18327 18328 1 18329 18333
refl 18324
law 18335
subst 18326 249 1 18334 18336
+ 0 14486
= 14487 18338
= 14485 0
* 1813 16629
+ 232 15579
+ 13029 18342
+ 237 18343
* 1813 18344
= 18345 0
+ 16629 16629
+ 18344 18344
= 18348 0
+ 16628 16629
+ 238 18350
+ 18343 18344
+ 237 18352
= 18353 10175
= 18352 0
+ 238 14543
+ 655 18356
spec 16642 14543 16647
+ 16627 16629
+ 655 18359
+ 18342 18344
+ 13029 18361
= 18362 13595
= 18361 0
+ 238 15593
+ 237 18365
+ 237 15597
+ 232 18367
= 18368 0
+ 238 15608
+ 237 15610
= 18371 10175
refl 18370
law 18373
subst 18372 15608 14543 15617 18374
spec 15627 15593 15628
subst 18369 18370 18356 18375 18376
+ 15570 16629
+ 237 18378
+ 15579 18344
+ 232 18380
= 18381 2609
= 18380 0
+ 237 14539
+ 655 18384
+ 238 18385
+ 422 18386
+ 232 14560
+ 13029 18388
+ 237 18389
+ 242 18390
= 18391 0
+ 422 18385
+ 238 18393
+ 242 18389
+ 237 18395
= 18396 10175
= 18395 0
+ 422 18384
+ 655 18399
+ 242 18388
+ 13029 18401
= 18402 13595
spec 16664 14539 16665
refl 18400
law 18405
subst 18403 18399 14541 18404 18406
spec 13611 18384 13612
subst 18398 18400 15593 18407 18408
refl 18394
law 18410
subst 18397 18393 15593 18409 18411
spec 16672 18385 16673
subst 18392 18394 18365 18412 18413
+ 7877 16629
+ 422 18415
+ 6688 18344
+ 242 18417
= 18418 2616
= 18417 0
+ 237 15637
+ 655 18421
+ 238 18422
+ 232 18423
+ 232 15644
+ 13029 18425
+ 237 18426
+ 231 18427
= 18428 0
+ 232 18422
+ 238 18430
+ 231 18426
+ 237 18432
= 18433 10175
= 18432 0
+ 232 18421
+ 655 18436
+ 231 18425
+ 13029 18438
= 18439 13595
= 18438 0
+ 237 15676
+ 232 15678
= 18443 2609
refl 18442
law 18445
subst 18444 15676 14539 15685 18446
spec 11167 15637 11168
subst 18441 18442 18384 18447 18448
refl 18437
law 18450
subst 18440 18436 18384 18449 18451
spec 15701 18421 15702
subst 18435 18437 18385 18452 18453
refl 18431
law 18455
subst 18434 18430 18385 18454 18456
spec 11189 18422 11190
subst 18429 18431 18386 18457 18458
+ 231 16629
+ 232 18460
+ 341 18344
+ 231 18462
= 18463 2629
= 18462 0
+ 231 16628
+ 238 18466
+ 341 18343
+ 237 18468
= 18469 10175
= 18468 0
+ 231 16627
+ 655 18472
+ 341 18342
+ 13029 18474
= 18475 13595
= 18474 0
+ 237 15745
+ 232 15747
= 18479 2609
refl 18478
law 18481
subst 18480 15745 15637 15761 18482
spec 4112 15570 4113
subst 18477 18478 18421 18483 18484
refl 18473
law 18486
subst 18476 18472 18421 18485 18487
spec 15777 16627 15778
subst 18471 18473 18422 18488 18489
refl 18467
law 18491
subst 18470 18466 18422 18490 18492
spec 11308 16628 11309
subst 18465 18467 18423 18493 18494
refl 18461
law 18496
subst 18464 18460 18423 18495 18497
spec 15795 16629 15796
subst 18420 18461 18424 18498 18499
subst 18420 18424 18386 18459 18500
refl 18416
law 18502
subst 18419 18415 18386 18501 18503
spec 16684 16629 16685
subst 18383 18416 18387 18504 18505
subst 18383 18387 18365 18414 18506
refl 18379
law 18508
subst 18382 18378 18365 18507 18509
+ 18342 0
+ 232 16682
= 18511 18512
spec 3383 15570 3384
spec 18513 16629 18514
subst 18364 18379 18366 18510 18515
subst 18364 18366 18356 18377 18516
refl 18360
law 18518
subst 18363 18359 18356 18517 18519
+ 18343 0
+ 13029 18511
= 18521 18522
spec 15889 16627 15890
spec 18523 16629 18524
subst 18355 18360 18357 18520 18525
subst 18355 18357 14545 18358 18526
refl 18351
law 18528
subst 18354 18350 14545 18527 18529
+ 18344 0
+ 237 18521
= 18531 18532
spec 11553 16628 11554
spec 18533 16629 18534
subst 18349 18351 14546 18530 18535
* 57 16629
+ 18537 18537
* 57 18344
+ 18539 18539
= 18540 0
+ 16629 18537
+ 18344 18539
= 18543 18531
= 18539 0
* 57 238
* 57 16628
+ 18546 18547
* 57 237
* 57 18343
+ 18549 18550
= 18551 0
+ 238 18547
+ 237 18550
= 18554 10175
= 18550 0
* 57 655
* 57 16627
+ 18557 18558
* 57 13029
* 57 18342
+ 18560 18561
= 18562 0
+ 655 18558
+ 13029 18561
= 18565 13595
= 18561 0
* 57 15570
+ 18549 18568
* 57 15579
+ 8306 18570
= 18571 0
+ 237 18568
+ 232 18570
= 18574 2609
= 18570 0
* 57 7877
+ 13935 18577
* 57 6688
+ 8806 18579
= 18580 0
+ 422 18577
+ 242 18579
= 18583 2616
= 18579 0
+ 8306 8309
+ 8309 8330
= 18587 0
+ 232 8309
+ 231 8330
= 18590 2629
refl 18589
law 18592
subst 18591 8309 231 8388 18593
+ 0 8330
= 18587 18595
refl 18586
law 18597
subst 18596 8306 232 8420 18598
subst 18588 18589 7877 18594 18599
spec 8427 231 8428
subst 18585 18586 7877 18600 18601
refl 18582
law 18603
subst 18584 18577 7877 18602 18604
+ 0 18579
= 18580 18606
spec 62 422 617
refl 18578
law 18609
subst 18607 13935 422 18608 18610
subst 18581 18582 15570 18605 18611
* 57 2616
+ 8806 61
= 18613 18614
spec 3719 422 3720
spec 18615 7877 18616
subst 18576 18578 15570 18612 18617
refl 18573
law 18619
subst 18575 18568 15570 18618 18620
+ 0 18570
= 18571 18622
spec 62 237 617
refl 18569
law 18625
subst 18623 18549 237 18624 18626
subst 18572 18573 16627 18621 18627
* 57 2609
+ 8306 61
= 18629 18630
spec 3719 237 3720
spec 18631 15570 18632
subst 18567 18569 16627 18628 18633
refl 18564
law 18635
subst 18566 18558 16627 18634 18636
+ 0 18561
= 18562 18638
spec 62 655 617
refl 18559
law 18641
subst 18639 18557 655 18640 18642
subst 18563 18564 16628 18637 18643
* 57 13595
+ 18560 61
= 18645 18646
spec 3719 655 3720
spec 18647 16627 18648
subst 18556 18559 16628 18644 18649
refl 18553
law 18651
subst 18555 18547 16628 18650 18652
+ 0 18550
= 18551 18654
spec 62 238 617
refl 18548
law 18657
subst 18655 18546 238 18656 18658
subst 18552 18553 16629 18653 18659
* 57 10175
+ 18549 61
= 18661 18662
spec 3719 238 3720
spec 18663 16628 18664
subst 18545 18548 16629 18660 18665
refl 18542
law 18667
subst 18544 18537 16629 18666 18668
+ 0 18539
= 18540 18670
refl 18538
law 18672
subst 18671 18537 16629 18666 18673
subst 18541 18542 18347 18669 18674
spec 3794 16629 3801
subst 18346 18538 18347 18675 18676
subst 18346 18347 14546 18536 18677
* 1813 240
* 1813 416
= 18680 3792
refl 18679
law 18682
subst 18681 240 16629 16767 18683
* 0 416
= 14485 18685
refl 241
law 18687
subst 18686 230 1813 1833 18688
subst 18340 18679 18341 18684 18689
subst 18340 18341 14546 18678 18690
refl 250
law 18692
subst 18339 241 14546 18691 18693
subst 18320 18324 18321 18337 18694
subst 18320 18321 14546 18323 18695
refl 256
law 18697
subst 18319 250 14546 18696 18698
subst 14494 17873 16783 18317 18699
subst 14494 16783 14516 17872 18700
subst 14494 14516 265 16782 18701
gen 18702
gen 18703
gen 18704
gen 18705
mp 270 14484 18706
intro 18707
+ 219 358
+ 220 358
= 18709 18710
= 14398 337
imp 18712 1547
+ 531 0
= 18714 11
= 531 8
imp 18715 18716
all 18717
spec 43 219 617
spec 18718 220 18719
spec 18713 358 18720
mp 18711 18721 617
intro 18722
+ 1520 217
= 18724 0
+ 216 108
+ 442 220
= 18727 0
+ 217 21
+ 356 358
= 18730 0
+ 20 4887
+ 8 18732
+ 216 217
= 0 18734
= 18734 0
+ 14335 843
+ 13493 4887
= 18738 0
+ 122 843
+ 8 18740
+ 215 4887
+ 20 18742
= 18743 28
= 18742 0
+ 20 217
+ 107 356
= 18747 108
refl 18746
law 18749
subst 18748 217 4887 4966 18750
+ 215 108
+ 107 219
= 18752 18753
spec 14355 20 14356
spec 18754 107 18755
subst 18745 18746 18732 18751 18756
refl 18741
law 18758
subst 18744 18740 18732 18757 18759
+ 13493 0
+ 20 219
= 18761 18762
+ 130 0
+ 107 11
= 18764 18765
all 18766
spec 26 8 617
spec 18767 122 18768
spec 18763 843 18769
subst 18739 18741 18733 18760 18770
+ 14335 358
+ 13493 217
= 18773 18761
refl 18772
law 18775
subst 18774 358 843 11832 18776
+ 0 217
= 18734 18778
spec 4964 8 4965
refl 18710
law 18781
subst 18779 220 14335 18780 18782
subst 18736 18772 18737 18777 18783
subst 18736 18737 18733 18771 18784
subst 18735 18710 18733 18785 18782
+ 4887 566
+ 4889 843
= 18788 0
+ 20 122
+ 8 18790
+ 107 18791
+ 107 215
+ 20 18793
+ 122 18794
= 18795 0
+ 107 18790
+ 8 18797
+ 122 18793
+ 20 18799
= 18800 28
+ 122 108
+ 107 123
= 18802 18803
spec 14425 20 14426
spec 18804 122 18805
refl 18798
law 18807
subst 18801 18797 18732 18806 18808
+ 122 28
+ 20 123
= 18810 18811
spec 14425 8 14426
spec 18812 18790 18813
subst 18796 18798 18733 18809 18814
+ 122 566
+ 107 18816
+ 215 843
+ 122 18818
= 18819 123
= 18818 0
+ 8 128
+ 215 107
+ 20 18823
= 18824 28
spec 4964 20 4965
refl 18822
law 18827
subst 18825 128 18790 18826 18828
+ 215 28
= 18830 18762
spec 14355 8 14356
spec 18831 20 18832
subst 18821 18822 18791 18829 18833
refl 18817
law 18835
subst 18820 18816 18791 18834 18836
+ 4889 0
= 18838 14350
spec 14451 122 14452
spec 18839 566 18840
subst 18789 18817 18792 18837 18841
subst 18789 18792 18733 18815 18842
+ 4887 21
+ 4889 358
= 18845 18838
refl 18844
law 18847
subst 18846 21 566 858 18848
= 18730 14307
refl 18729
law 18851
subst 18850 217 4887 4966 18852
subst 18731 18844 18787 18849 18853
subst 18731 18787 18733 18843 18854
subst 18731 18733 18710 18786 18855
= 14319 18730
+ 356 0
= 18858 18730
subst 18859 21 108 853 18852
subst 18857 217 216 13566 18860
subst 18728 18729 18710 18856 18861
+ 0 18794
= 0 18727
+ 13493 567
+ 13495 14335
= 18866 0
+ 0 18793
+ 20 18868
+ 8 108
= 18765 18870
spec 14184 0 14185
spec 18871 18793 18872
+ 215 567
+ 20 18874
+ 273 14335
+ 107 18876
= 18877 108
= 18876 0
+ 0 18823
+ 273 122
+ 8 18881
= 18882 11
spec 11896 107 11897
refl 18880
law 18885
subst 18883 18823 18793 18884 18886
spec 14260 0 14261
spec 14354 107 18888
subst 18879 18880 18868 18887 18889
refl 18875
law 18891
subst 18878 18874 18868 18890 18892
+ 13495 0
= 18894 14255
spec 14219 215 14220
spec 18895 567 18896
subst 18867 18875 18869 18893 18897
subst 18867 18869 18863 18873 18898
+ 13493 108
+ 13495 220
= 18901 18894
refl 18900
law 18903
subst 18902 108 567 849 18904
= 18727 14319
refl 18726
law 18907
subst 18906 216 13493 13519 18908
subst 18728 18900 18865 18905 18909
subst 18728 18865 18863 18899 18910
subst 18864 18726 18863 18911 18908
+ 4963 843
+ 8 273
+ 18914 4887
= 18915 0
+ 0 18818
+ 273 4887
+ 8 18918
= 18919 11
= 18918 0
+ 107 18881
= 18922 108
refl 18824
law 18924
subst 18923 18823 18793 18884 18925
spec 14256 107 14262
subst 18921 18824 18794 18926 18927
refl 18917
law 18929
subst 18920 18818 18794 18928 18930
+ 18914 0
= 18932 14353
spec 25 215 6488
spec 18933 843 18934
subst 18916 18917 18863 18931 18935
+ 4963 358
+ 18914 217
= 18938 18932
refl 18937
law 18940
subst 18939 358 843 11832 18941
= 18724 18778
spec 11896 0 11897
refl 18709
law 18945
subst 18943 219 4963 18944 18946
subst 18725 18937 18913 18942 18947
subst 18725 18913 18863 18936 18948
subst 18725 18863 18726 18912 18949
subst 18725 18726 18710 18862 18950
mp 18711 18723 18951
intro 18952
intro 18953
gen 18954
gen 18955
gen 18956
gen 18957
gen 18958
gen 18959
mp 229 18708 18960
intro 18961
imp 202 957
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
= 108 489
imp 18971 89
imp 55 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
spec 18968 1 617
imp 55 930
imp 18979 89
spec 18975 0 617
spec 55 0 617
mp 55 617 18982
= 130 0
spec 3 8 617
subst 826 491 8 18985 830
subst 18984 8 491 18986 617
mp 929 18983 18987
intro 18988
mp 18980 18981 18989
intro 18990
mp 18977 18978 18991
intro 18992
mp 18970 617 18993
mp 89 617 18994
intro 18995
gen 18996
mp 102 617 18997
intro 18998
dne 18999
intro 19000
spec 192 0 617
spec 191 8 19002
mp 10088 19003 617
mp 103 19001 19004
intro 19005
spec 18968 0 617
= 489 11
imp 19008 89
imp 52 19009
imp 19010 89
spec 207 1 617
spec 52 0 617
mp 52 617 19013
= 488 0
= 0 21
refl 11
law 19017
subst 19016 11 20 617 19018
spec 3 20 617
subst 19015 20 11 19019 19020
mp 19008 19014 19021
intro 19022
mp 19011 19012 19023
intro 19024
mp 209 19007 19025
intro 19026
mp 18970 617 19027
mp 89 617 19028
intro 19029
gen 19030
mp 189 617 19031
intro 19032
dne 19033
intro 19034
mp 10088 19006 19035
intro 19036
dne 19037
gen 19038
gen 19039
mp 214 18962 19040
intro 19041
= 155 20
imp 19043 89
all 19044
imp 19045 89
spec 167 8 617
+ 9779 0
= 19048 20
imp 19049 89
all 19050
imp 19051 89
= 19048 8
imp 19053 89
all 19054
imp 19055 89
imp 103 19056
imp 19052 19057
= 386 20
imp 19059 89
all 19060
imp 19061 89
= 386 8
imp 19063 89
all 19064
imp 19065 89
imp 103 19066
imp 19062 19067
all 19068
spec 120 9 617
spec 19069 0 19070
spec 19058 8 19071
imp 738 89
imp 19073 19056
imp 116 19074
spec 196 8 617
spec 19075 0 19076
mp 103 19077 617
mp 173 19078 617
mp 172 19072 19079
mp 190 19080 617
mp 19046 19047 19081
intro 19082
dne 19083
intro 19084
intro 19085
gen 19086
gen 19087
mp 201 19042 19088
intro 19089
spec 184 0 617
mp 178 19091 617
spec 388 0 617
+ 385 8
= 19094 0
= 0 128
refl 130
law 19097
subst 19096 130 20 617 19098
subst 2152 20 130 19099 2154
= 19094 123
subst 2162 8 179 617 2164
+ 57 567
+ 107 179
+ 122 9
= 0 19105
= 19105 0
+ 107 391
+ 122 3795
= 19109 0
+ 57 108
+ 57 220
= 19112 391
refl 19111
law 19114
subst 19113 108 567 849 19115
+ 122 391
+ 57 123
= 19117 19118
spec 14425 57 14426
spec 19119 0 19120
subst 19110 19111 19103 19116 19121
= 19105 123
= 9 0
spec 18 0 617
spec 17 57 19125
+ 8 57
= 0 19127
= 19127 0
s 2
s 491
= 19131 179
add0 0
law 19133
refl 19130
law 19135
subst 19132 2 0 19134 19136
addS 0 1
law 19138
subst 19129 19130 179 19137 19139
refl 9825
law 19141
subst 19128 9825 179 19140 19142
subst 19124 9825 391 19126 19143
refl 19104
law 19145
subst 19123 179 391 19144 19146
subst 19107 19108 19103 19122 19147
subst 19106 19104 19103 19148 19146
+ 9963 0
+ 9965 8
= 19151 0
+ 9965 0
= 19153 19118
spec 14020 107 14021
spec 19154 0 19155
subst 19152 19111 19103 19116 19156
= 19094 16
refl 19048
law 19159
subst 19158 9779 9963 10012 19160
subst 19095 19150 19103 19157 19161
subst 19095 19103 19104 19149 19162
subst 19101 179 8 19102 19163
subst 19095 130 20 19100 19164
mp 19049 19093 19165
intro 19166
mp 390 617 19167
intro 19168
gen 19169
mp 182 19092 19170
intro 19171
dne 19172
mp 19052 617 19173
intro 19174
= 107 0
= 107 108
= 0 488
add0 20
law 19179
refl 489
law 19181
subst 19178 489 20 19180 19182
subst 19177 1 0 2169 19183
subst 19176 28 8 617 19184
mp 40 617 19185
intro 19186
dne 19187
mp 19052 617 19188
intro 19189
mp 178 19175 19190
intro 19191
dne 19192
mp 19052 617 19193
intro 19194
gen 19195
mp 102 617 19196
intro 19197
dne 19198
intro 19199
intro 19200
gen 19201
gen 19202
mp 197 19090 19203
intro 19204
= 11 154
imp 19206 89
all 19207
imp 19208 89
imp 381 19209
all 19210
imp 192 19211
all 19212
imp 97 89
imp 19214 2395
all 19215
ind 192
mp 97 617 640
intro 19218
dne 19219
intro 19220
gen 19221
mp 19216 19217 19222
= 28 9779
imp 19224 89
all 19225
imp 19226 89
= 11 385
imp 19228 89
all 19229
imp 19230 89
spec 161 0 617
spec 160 20 19232
imp 2291 89
= 11 122
imp 19235 89
all 19236
imp 19237 89
imp 19234 19238
spec 19239 0 617
= 386 9
imp 19241 89
all 19242
imp 19243 89
imp 2291 19244
spec 161 20 617
spec 19245 0 19246
mp 116 19247 617
subst 19066 179 8 19102 19248
mp 19052 617 19249
intro 19250
mp 10103 19240 19251
mp 2259 19233 19252
subst 19231 179 8 19102 19253
mp 19227 617 19254
intro 19255
gen 19256
mp 182 19092 19257
intro 19258
dne 19259
mp 19209 617 19260
intro 19261
= 11 9779
imp 19263 89
all 19264
imp 19265 89
spec 97 9 617
subst 19266 1 0 2169 19267
mp 19209 617 19268
intro 19269
mp 178 19262 19270
intro 19271
dne 19272
intro 19273
gen 19274
intro 19275
gen 19276
mp 19213 19223 19277
mp 193 19205 19278
intro 19279
= 179 1
imp 19281 89
= 9 179
imp 19283 89
all 19284
imp 19285 89
imp 19282 19286
imp 184 19287
all 19288
= 1 1
imp 19290 89
= 1 179
imp 19292 89
all 19293
imp 19294 89
imp 19291 19295
ind 184
mp 19290 617 723
intro 19298
dne 19299
intro 19300
mp 19296 19297 19301
= 179 179
spec 19284 0 617
refl 179
law 19305
mp 19303 19304 19306
intro 19307
intro 19308
intro 19309
gen 19310
mp 19289 19302 19311
mp 185 19280 19312
intro 19313
mp 172 19072 617
spec 104 8 2423
subst 2162 8 0 617 2164
mp 2166 19316 19317
mp 190 19315 19318
mp 19046 19047 19319
intro 19320
intro 19321
gen 19322
gen 19323
mp 176 19314 19324
intro 19325
nz 0
law 19327
+ 8 179
= 19329 491
+ 0 9
= 19331 2
= 9 1
imp 19332 19333
+ 0 154
= 19335 16
= 154 8
imp 19336 19337
all 19338
spec 49 179 617
spec 19339 1 19340
spec 19334 8 19341
+ 20 9
= 19343 0
+ 154 8
= 19345 0
subst 19346 8 491 831 617
+ 57 16
= 0 19345
+ 57 20
+ 19350 8
= 19351 0
+ 57 21
= 19353 391
refl 14018
law 19355
subst 19354 11 16 11603 19356
+ 19350 0
+ 57 28
= 19358 19359
spec 14020 8 14021
spec 19360 0 19361
subst 19352 14018 19348 19357 19362
= 19345 16
= 154 0
spec 11601 57 11602
+ 20 57
= 0 19367
= 19367 0
s 489
= 19370 179
refl 19131
law 19372
subst 19371 491 8 828 19373
addS 8 1
law 19375
subst 19369 19131 9 19374 19376
refl 19127
law 19378
subst 19368 19127 9 19377 19379
subst 19365 19127 3795 19366 19380
refl 10
law 19382
subst 19364 9 3795 19381 19383
subst 19346 14017 19348 19363 19384
subst 19349 10 19348 19385 19383
+ 8 391
+ 20 3795
= 19388 0
+ 20 391
= 19390 19359
all 18871
spec 37 8 617
spec 19392 57 19393
spec 19391 0 19394
subst 19389 14018 19348 19357 19395
= 19343 28
refl 19329
law 19398
subst 19397 179 391 19144 19399
subst 19344 19387 19348 19396 19400
subst 19344 19348 10 19386 19401
subst 19344 10 491 19347 19402
mp 19330 19342 19403
mp 19281 19328 19404
mp 89 617 19405
intro 19406
gen 19407
mp 165 617 19408
intro 19409
dne 19410
intro 19411
gen 19412
mp 168 19326 19413
intro 19414
= 19048 154
imp 19416 89
all 19417
imp 19418 89
spec 19417 0 617
+ 9779 8
= 19421 179
= 0 130
refl 28
law 19424
subst 19423 28 8 617 19425
subst 2162 8 28 19426 2164
= 19421 0
+ 57 45
s 28
s 130
= 0 19431
= 19431 0
+ 45 57
+ 8 107
+ 19435 57
= 19436 0
+ 0 19350
= 19387 14018
spec 37 0 617
spec 36 57 19440
spec 19439 20 19441
+ 0 19367
+ 8 9993
= 19444 11
spec 856 57 857
refl 19443
law 19447
subst 19445 19367 19350 19446 19448
+ 19435 0
= 19450 18870
spec 25 20 6488
spec 19451 57 19452
subst 19437 19443 19438 19449 19453
subst 19437 19438 19429 19442 19454
s 45
= 0 19436
+ 45 1
s 19458
+ 19435 1
s 19460
= 19461 179
add0 45
law 19463
refl 19459
law 19465
subst 19462 19458 45 19464 19466
addS 45 1
law 19468
subst 19437 19459 19456 19467 19469
refl 19434
law 19471
subst 19457 19434 19456 19470 19472
= 19431 179
spec 856 0 857
refl 19430
law 19476
subst 19474 28 45 19475 19477
subst 19433 19456 19434 19473 19478
subst 19433 19434 19429 19455 19479
subst 19432 19430 19429 19480 19477
+ 9963 8
= 19482 0
+ 57 130
= 19484 391
refl 19359
law 19486
subst 19485 28 45 19475 19487
= 19150 19111
spec 14020 20 14021
spec 19489 0 19490
subst 19483 19359 19429 19488 19491
= 19421 16
= 9779 0
= 0 9993
= 9993 0
= 9998 179
refl 19370
law 19498
subst 19497 489 20 19180 19499
addS 20 1
law 19501
subst 19496 19370 154 19500 19502
refl 19367
law 19504
subst 19495 19367 154 19503 19505
subst 19494 19367 19350 19446 19506
refl 155
law 19508
subst 19493 154 19350 19507 19509
subst 19428 19358 19429 19492 19510
subst 19428 19429 19430 19481 19511
subst 19422 28 8 19427 19512
mp 156 19420 19513
intro 19514
mp 19419 617 19515
intro 19516
gen 19517
mp 102 617 19518
intro 19519
dne 19520
intro 19521
gen 19522
gen 19523
mp 162 19415 19524
intro 19525
= 9905 141
imp 19527 89
all 19528
imp 19529 89
= 9917 351
imp 19531 89
all 19532
imp 19533 89
+ 9815 300
+ 351 19535
= 19536 141
spec 19532 19535 617
+ 8587 70
+ 454 19539
= 19540 655
= 0 215
= 0 278
refl 279
law 19544
subst 19543 279 122 617 19545
refl 122
law 19547
subst 19542 122 279 19546 19548
* 278 8
+ 8587 19550
+ 454 19551
* 278 0
= 19552 19553
subst 850 108 20 617 852
subst 2152 20 108 19555 2154
= 19552 0
+ 9815 2532
+ 3922 19558
+ 70 19559
* 279 108
* 278 220
= 0 19562
= 19562 0
* 14171 567
* 14170 14335
= 19566 0
+ 3922 2532
+ 18213 19568
+ 13036 993
+ 18216 19570
= 19571 0
+ 9815 19568
+ 70 19573
+ 8587 19570
+ 422 19575
= 19576 10180
spec 13442 2532 13448
refl 19574
law 19579
subst 19577 19573 19559 19578 19580
spec 18230 19568 18231
subst 19572 19574 19560 19581 19582
* 215 567
+ 18234 19584
* 273 14335
+ 18237 19586
= 19587 0
+ 18213 19584
+ 18216 19586
= 19590 18229
= 19586 0
+ 304 351
+ 675 454
= 19594 0
+ 3922 351
+ 13036 454
= 19597 13164
refl 19596
law 19599
subst 19598 351 2532 3996 19600
= 19594 4000
refl 19593
law 19603
subst 19602 304 3922 13290 19604
subst 19595 19596 19568 19601 19605
spec 5035 0 5036
spec 4923 107 19607
subst 19592 19593 19568 19606 19608
refl 19589
law 19610
subst 19591 19584 19568 19609 19611
+ 0 19586
= 19587 19613
refl 19585
law 19615
subst 19614 18234 18213 18267 19616
subst 19588 19589 19569 19612 19617
* 14170 0
+ 76 670
= 19619 19620
spec 4629 215 4630
spec 19621 567 19622
subst 19567 19585 19569 19618 19623
subst 19567 19569 19560 19583 19624
* 14171 108
* 14170 220
= 19627 19619
refl 19626
law 19629
subst 19628 108 567 849 19630
= 19562 15974
refl 19561
law 19633
subst 19632 279 14171 14228 19634
subst 19564 19626 19565 19631 19635
subst 19564 19565 19560 19625 19636
subst 19563 19561 19560 19637 19634
+ 3922 9815
+ 70 19639
+ 2532 19640
+ 13036 8587
+ 422 19642
+ 993 19643
= 19644 0
+ 2532 19639
+ 70 19646
+ 993 19642
+ 422 19648
= 19649 10180
= 19648 0
+ 2532 9815
+ 3922 19652
+ 993 8587
+ 13036 19654
= 19655 13164
spec 9057 9815 9058
refl 19653
law 19658
subst 19656 19652 19558 19657 19659
+ 993 13164
+ 13036 2702
= 19661 19662
spec 3436 3922 3437
spec 19663 9815 19664
subst 19651 19653 19559 19660 19665
refl 19647
law 19667
subst 19650 19646 19559 19666 19668
spec 10587 19639 10588
subst 19645 19647 19560 19669 19670
+ 9815 4951
+ 2532 19672
+ 993 19551
= 19674 2702
= 19551 0
+ 70 3922
+ 9815 19677
+ 422 13036
+ 8587 19679
= 19680 0
+ 9815 3922
+ 70 19682
+ 8587 13036
+ 422 19684
= 19685 10180
spec 9822 3922 9823
refl 19683
law 19688
subst 19686 19682 19639 19687 19689
spec 16146 3922 16147
subst 19681 19683 19640 19690 19691
= 19551 9820
= 19550 0
* 14171 0
* 14170 8
= 19696 0
+ 65 304
+ 75 675
= 19699 0
+ 70 304
+ 422 675
= 19702 10180
refl 19701
law 19704
subst 19703 304 3922 13290 19705
= 19699 13294
refl 19698
law 19708
subst 19707 65 70 11569 19709
subst 19700 19701 19677 19706 19710
spec 19621 0 19622
subst 19697 19698 19677 19711 19712
= 19550 70
refl 4951
law 19715
subst 19714 279 14171 14228 19716
subst 19694 19695 19677 19713 19717
refl 19672
law 19719
subst 19693 4951 19677 19718 19720
subst 19676 19678 19640 19692 19721
refl 19673
law 19723
subst 19675 19672 19640 19722 19724
+ 0 19551
= 19552 19726
+ 351 19672
refl 19728
law 19729
subst 19727 351 2532 3996 19730
subst 19557 19673 19641 19725 19731
subst 19557 19641 19560 19671 19732
subst 19557 19560 19561 19638 19733
subst 19554 108 20 19556 19734
subst 19541 279 122 19549 19735
mp 19537 19538 19736
intro 19737
mp 19534 617 19738
intro 19739
gen 19740
mp 111 617 19741
intro 19742
dne 19743
mp 19530 617 19744
intro 19745
gen 19746
mp 126 617 19747
intro 19748
dne 19749
intro 19750
intro 19751
gen 19752
gen 19753
gen 19754
gen 19755
mp 153 19526 19756
intro 19757
+ 18823 0
= 19759 128
imp 19760 89
all 19761
imp 19762 89
+ 18881 0
= 19764 18823
imp 19765 89
all 19766
imp 19767 89
+ 18823 11
= 19769 128
spec 19766 11 617
+ 18881 21
= 19772 567
+ 278 0
= 19772 19774
= 19772 0
+ 8 18793
+ 0 19777
+ 279 108
+ 278 220
= 0 19780
= 19780 0
+ 14171 567
+ 14170 14335
= 19784 0
+ 8 18868
spec 19392 0 19393
spec 35 18793 19787
+ 8 18874
+ 20 18876
= 19790 28
refl 19789
law 19792
subst 19791 18874 18868 18890 19793
+ 14170 0
= 19795 14268
spec 18767 215 18768
spec 19796 567 19797
subst 19785 19789 19786 19794 19798
subst 19785 19786 19778 19788 19799
+ 14171 108
+ 14170 220
= 19802 19795
refl 19801
law 19804
subst 19803 108 567 849 19805
= 19780 14319
refl 19779
law 19808
subst 19807 279 14171 14228 19809
subst 19782 19801 19783 19806 19810
subst 19782 19783 19778 19800 19811
subst 19781 19779 19778 19812 19809
+ 18793 16
+ 122 273
+ 19815 566
= 19816 0
+ 0 14171
+ 107 19818
+ 122 14244
= 19820 0
+ 107 14171
+ 0 19822
+ 122 14170
+ 8 19824
= 19825 11
spec 18812 215 18813
refl 19823
law 19828
subst 19826 19822 19777 19827 19829
spec 14183 14171 14427
subst 19821 19823 19778 19830 19831
+ 215 16
+ 107 19833
+ 122 14273
= 19835 123
= 14273 0
= 14279 11
refl 14464
law 19839
subst 19838 279 14171 14228 19840
spec 14354 8 18888
subst 19837 14464 19818 19841 19842
refl 19834
law 19844
subst 19836 19833 19818 19843 19845
+ 19815 0
+ 122 789
= 19847 19848
spec 14451 215 14452
spec 19849 16 19850
subst 19817 19834 19819 19846 19851
subst 19817 19819 19778 19832 19852
+ 18793 11
+ 19815 21
= 19855 19847
refl 19854
law 19857
subst 19856 11 16 11603 19858
+ 0 21
= 19772 19860
refl 19769
law 19862
subst 19861 18823 18793 18884 19863
subst 19776 19854 19814 19859 19864
subst 19776 19814 19778 19853 19865
subst 19776 19778 19779 19813 19866
subst 19775 108 20 19556 19867
subst 19773 279 122 19549 19868
mp 19770 19771 19869
intro 19870
mp 19768 617 19871
intro 19872
gen 19873
mp 111 617 19874
intro 19875
dne 19876
mp 19763 617 19877
intro 19878
gen 19879
mp 126 617 19880
intro 19881
dne 19882
intro 19883
intro 19884
gen 19885
gen 19886
gen 19887
gen 19888
mp 140 19758 19889
intro 19890
= 14181 20
spec 2364 11 617
+ 215 21
= 19894 0
= 19894 16
= 0 216
refl 220
law 19898
subst 19897 220 107 617 19899
subst 2146 107 220 19900 2148
+ 0 14335
+ 216 8
= 0 19903
= 19903 0
+ 14335 0
+ 13493 8
= 19907 0
+ 8 846
spec 35 122 19787
+ 20 279
= 19911 28
refl 14182
law 19913
subst 19912 123 846 14460 19914
spec 18763 0 18769
subst 19908 14182 19909 19915 19916
subst 19908 19909 19902 19910 19917
= 19903 16
refl 14217
law 19920
subst 19919 220 14335 18780 19921
subst 19905 19906 19902 19918 19922
subst 19904 14217 19902 19923 19921
+ 122 16
+ 215 566
= 19926 0
+ 8 216
= 19928 11
refl 14319
law 19930
subst 19929 220 14335 18780 19931
spec 14364 8 14365
subst 19927 14319 19902 19932 19933
= 19894 219
refl 14181
law 19936
subst 19935 11 16 11603 19937
subst 19895 19925 19902 19934 19938
subst 19895 19902 14217 19924 19939
subst 19896 220 107 19901 19940
subst 19895 108 20 19556 19941
mp 19892 19893 19942
intro 19943
mp 2366 617 19944
intro 19945
gen 19946
mp 111 617 19947
intro 19948
dne 19949
mp 2287 617 19950
intro 19951
gen 19952
mp 111 617 19953
intro 19954
dne 19955
intro 19956
intro 19957
gen 19958
gen 19959
gen 19960
mp 121 19891 19961
intro 19962
= 491 0
spec 101 1 617
subst 739 8 0 617 828
mp 19964 19965 19966
intro 19967
intro 19968
gen 19969
gen 19970
mp 106 19963 19971
intro 19972
spec 95 0 617
mp 6 19974 740
intro 19975
gen 19976
mp 98 19973 19977
intro 19978
spec 90 1 617
mp 3 19980 19134
intro 19981
gen 19982
mp 93 19979 19983
intro 19984
* 358 8
= 19986 0
* 8 358
= 19988 0
+ 9990 70
+ 9815 422
= 19991 0
+ 76 70
+ 143 422
+ 143 0
= 19994 19995
spec 72 0 617
spec 71 8 19997
refl 19993
law 19999
subst 19996 70 65 19998 20000
+ 0 422
= 19991 20002
spec 71 20 19997
refl 19990
law 20005
subst 20003 9990 76 20004 20006
subst 19992 19993 83 20001 20007
* 8 108
+ 9815 65
= 20009 20010
spec 79 20 11584
spec 20011 8 20012
subst 19989 19990 83 20008 20013
* 358 0
= 20015 4641
spec 72 21 617
spec 20016 0 20017
subst 19987 11607 83 20014 20018
gen 20019
gen 20020
gen 20021
mp 87 19985 20022
intro 20023
* 20 19329
* 20 179
+ 75 20026
= 20025 20027
imp 78 20028
all 20029
* 8 2
* 8 1
+ 65 20032
= 20031 20033
ind 78
* 20 491
= 20036 0
= 75 0
+ 65 1
+ 75 1
+ 75 0
= 20040 20041
= 0 960
mul0 8
law 20044
refl 20032
law 20046
subst 20043 20032 1 20045 20047
refl 20039
law 20049
subst 20042 1 20032 20048 20050
= 0 20040
add0 65
law 20053
subst 20052 20039 65 20054 20050
subst 20038 20039 20033 20051 20055
= 20036 76
refl 20031
law 20058
subst 20057 2 0 19134 20059
subst 20037 65 20033 20056 20060
mp 20034 20035 20061
* 107 19343
= 20063 0
* 20 12
s 21
* 107 20066
= 20067 0
+ 74 20
* 107 21
+ 20070 107
= 20071 0
+ 77 20
+ 243 143
+ 20074 107
= 20075 0
+ 76 20
+ 75 20077
+ 143 107
+ 243 20079
+ 243 0
= 20080 20081
* 107 9
= 0 20083
mulS 20 0
law 20085
refl 20026
law 20087
subst 20084 20026 20077 20086 20088
refl 20078
law 20090
subst 20082 20077 20026 20089 20091
+ 20074 0
+ 243 19995
= 20093 20094
+ 343 8
+ 20096 0
+ 343 11
= 20097 20098
all 20099
spec 26 75 617
spec 20100 76 20101
spec 20095 20 20102
subst 20076 20078 20027 20092 20103
= 20071 567
refl 20069
law 20106
subst 20105 74 77 617 20107
subst 20072 20073 20027 20104 20108
mulS 20 11
law 20110
subst 20068 20069 20027 20109 20111
= 20063 234
addS 8 0
law 20114
refl 20025
law 20116
subst 20113 19329 12 20115 20117
subst 20064 20065 20027 20112 20118
intro 20119
gen 20120
mp 20030 20062 20121
gen 20122
gen 20123
mp 81 20024 20124
intro 20125
* 8 179
* 179 8
= 20127 20128
imp 71 20129
all 20130
= 51 54
ind 71
= 20032 0
= 0 945
refl 54
law 20136
subst 20135 54 1 18982 20137
mul0 0
law 20139
subst 20134 1 54 20138 20140
mp 20132 20133 20141
* 20 9
= 20143 0
+ 65 8
+ 75 20
= 20146 0
+ 70 8
* 9 20
= 0 20149
spec 68 0 617
spec 67 8 20151
refl 20128
law 20153
subst 20150 20128 20148 20152 20154
= 20146 45
refl 20145
law 20157
subst 20156 65 70 617 20158
subst 20147 20148 20128 20155 20159
mulS 8 0
law 20161
subst 20144 20145 20128 20160 20162
intro 20163
gen 20164
mp 20131 20142 20165
gen 20166
mp 73 20126 20167
intro 20168
* 9 179
+ 20127 179
= 20170 20171
imp 67 20172
all 20173
* 179 1
+ 51 1
= 20175 20176
ind 67
* 9 1
= 20179 0
+ 20032 1
= 0 20181
add0 51
law 20183
refl 20176
law 20185
subst 20182 20176 51 20184 20186
= 0 20032
refl 51
law 20189
subst 20188 51 1 20140 20190
subst 634 51 20176 20187 20191
mul0 179
law 20193
subst 20180 1 20176 20192 20194
mp 20177 20178 20195
* 154 9
= 20197 0
+ 64 9
* 154 8
+ 20200 154
= 20201 0
+ 66 9
+ 75 8
+ 20204 154
= 20205 0
+ 66 8
s 20207
+ 20204 20
s 20209
= 20210 0
+ 20145 0
s 20212
+ 20146 8
s 20214
= 20215 0
+ 20145 179
+ 20146 9
= 20218 19331
= 0 20143
refl 20127
law 20221
subst 20220 20127 20145 20162 20222
refl 20217
law 20224
subst 20219 20145 20127 20223 20225
= 0 20218
addS 20145 0
law 20228
subst 20227 20217 20213 20229 20225
subst 20216 20217 20171 20226 20230
= 20210 179
+ 20204 0
+ 20041 8
= 20233 20234
+ 243 8
+ 20236 0
+ 20081 8
= 20237 20238
all 20239
spec 32 65 617
spec 20240 0 20241
spec 20235 8 20242
refl 20208
law 20244
subst 20232 20207 20212 20243 20245
subst 20211 20213 20171 20231 20246
addS 66 8
law 20248
subst 20206 20208 20171 20247 20249
= 20201 19335
refl 20199
law 20252
subst 20251 64 66 617 20253
subst 20202 20203 20171 20250 20254
mulS 9 0
law 20256
subst 20198 20199 20171 20255 20257
intro 20258
gen 20259
mp 20174 20196 20260
gen 20261
mp 69 20169 20262
intro 20263
* 57 179
= 20265 179
imp 62 20266
all 20267
* 57 1
= 20269 1
ind 62
mul0 57
law 20272
mp 20270 20271 20273
* 57 9
= 20275 0
+ 61 57
+ 3716 57
= 20278 0
+ 61 1
s 20280
+ 3716 1
s 20282
= 20283 0
s 61
s 3716
= 20286 179
refl 20285
law 20288
subst 20287 61 0 617 20289
= 20283 179
add0 61
law 20292
refl 20281
law 20294
subst 20291 20280 61 20293 20295
subst 20284 20285 179 20290 20296
addS 61 1
law 20298
subst 20279 20281 179 20297 20299
mulS 57 0
law 20301
subst 20276 20277 179 20300 20302
intro 20303
gen 20304
mp 20268 20274 20305
mp 63 20264 20306
intro 20307
* 8 57
= 20309 0
+ 51 0
+ 20032 8
= 20312 0
= 20312 16
refl 20311
law 20315
subst 20314 51 1 20140 20316
subst 20313 5 0 740 20317
mulS 0 1
law 20319
subst 20310 20311 0 20318 20320
gen 20321
mp 60 20308 20322
intro 20323
* 1 179
= 20325 1
imp 55 20326
all 20327
= 870 1
ind 55
mul0 1
law 20331
mp 20329 20330 20332
* 1 9
= 20334 0
+ 54 1
+ 945 1
= 20337 0
add0 54
law 20339
subst 20338 54 1 617 20340
mulS 1 0
law 20342
subst 20335 20336 1 20341 20343
intro 20344
gen 20345
mp 20328 20333 20346
mp 56 20324 20347
intro 20348
gen 20140
mp 53 20349 20350
intro 20351
= 108 28
= 107 20
imp 20353 20354
= 123 11
= 122 8
imp 20356 20357
all 20358
spec 43 20 617
spec 20359 8 20360
spec 20355 0 20361
= 19435 0
spec 17 8 19125
subst 20363 16 11 20364 617
subst 18984 45 11 20365 19475
mp 39 20362 20366
intro 20367
gen 20368
gen 20369
gen 20370
mp 50 20352 20371
intro 20372
+ 20 179
= 20374 19329
imp 20375 40
imp 41 20376
all 20377
imp 492 99
ind 41
subst 739 2 0 19134 617
subst 738 491 0 20381 831
intro 20382
mp 20379 20380 20383
= 19430 12
inj 28 11
law 20386
+ 107 9
= 20388 0
subst 20389 19329 12 20115 617
= 0 20388
addS 20 0
law 20392
refl 20374
law 20394
subst 20391 20374 19430 20393 20395
subst 19433 20374 12 20390 20396
mp 20385 20387 20397
mp 39 617 20398
intro 20399
intro 20400
gen 20401
mp 20378 20384 20402
gen 20403
gen 20404
mp 44 20373 20405
intro 20406
+ 107 21
= 20408 0
+ 358 8
= 20410 0
+ 566 0
+ 843 0
= 20413 14179
spec 18767 20 18768
spec 20414 0 20415
= 20410 16
refl 22
law 20418
subst 20417 21 566 858 20419
subst 20411 20412 34 20416 20420
= 0 20410
= 2316 14178
spec 14219 8 14220
spec 20423 0 20424
subst 20422 22 23 20425 20419
subst 20409 22 34 20421 20426
gen 20427
gen 20428
gen 20429
mp 38 20407 20430
intro 20431
+ 20 16
+ 130 20
= 0 20434
spec 14219 0 14220
spec 18766 8 20436
refl 29
law 20438
subst 20435 29 20433 20437 20439
= 20408 108
refl 23
law 20442
subst 20441 11 16 11603 20443
subst 20409 20433 29 20440 20444
subst 20411 23 29 20445 20425
gen 20446
gen 20447
gen 20448
mp 33 20432 20449
intro 20450
+ 21 179
+ 20 19329
= 20452 20453
imp 24 20454
all 20455
+ 11 1
+ 8 2
= 20457 20458
ind 24
+ 21 1
= 20461 0
= 21 28
= 0 491
refl 2
law 20465
subst 20464 2 0 19134 20466
subst 20463 0 2 20467 19018
add0 11
law 20469
subst 20462 11 20458 20468 20470
mp 20459 20460 20471
+ 358 9
= 20473 0
s 22
s 20410
= 20476 0
s 23
s 20408
= 20479 0
+ 20 12
+ 107 20066
= 20482 108
= 0 19343
subst 20484 19329 12 20115 19399
refl 20481
law 20486
subst 20483 12 19329 20485 20487
= 0 20482
addS 20 11
law 20490
subst 20489 20481 20478 20491 20487
subst 20480 20481 20453 20488 20492
= 20476 179
refl 20475
law 20495
subst 20494 22 23 617 20496
subst 20477 20478 20453 20493 20497
addS 21 0
law 20499
subst 20474 20475 20453 20498 20500
intro 20501
gen 20502
mp 20456 20472 20503
gen 20504
gen 20505
mp 27 20451 20506
intro 20507
+ 179 8
= 19329 20509
imp 17 20510
all 20511
= 2 5
ind 17
subst 19964 0 5 2428 19134
mp 20513 20514 20515
= 20066 0
s 16
+ 9 20
= 0 20519
spec 14 0 617
spec 13 8 20521
refl 20509
law 20523
subst 20520 20509 20518 20522 20524
= 20066 179
refl 12
law 20527
subst 20526 11 16 617 20528
subst 20517 20518 20509 20525 20529
subst 19344 12 20509 20530 20115
intro 20531
gen 20532
mp 20512 20516 20533
gen 20534
mp 19 20508 20535
intro 20536
+ 9 179
s 19329
= 20538 20539
imp 13 20540
all 20541
+ 179 1
= 20543 19130
ind 13
+ 9 1
= 20546 0
subst 19283 0 2 20467 19306
add0 179
law 20549
subst 20547 179 19130 20548 20550
mp 20544 20545 20551
+ 154 9
= 20553 0
s 10
s 19345
= 20556 0
s 12
s 20066
= 20559 179
refl 20558
law 20561
subst 20560 12 19329 20485 20562
= 20556 179
refl 20555
law 20565
subst 20564 10 12 617 20566
subst 20557 20558 20539 20563 20567
addS 9 0
law 20569
subst 20554 20555 20539 20568 20570
intro 20571
gen 20572
mp 20542 20552 20573
gen 20574
mp 15 20537 20575
intro 20576
+ 1 179
= 20578 179
imp 6 20579
all 20580
= 2150 1
ind 6
mp 20582 20583 12671
+ 1 9
= 20585 0
s 5
s 750
= 20588 179
refl 20587
law 20590
subst 20589 5 0 617 20591
addS 1 0
law 20593
subst 20586 20587 179 20592 20594
intro 20595
gen 20596
mp 20581 20584 20597
mp 7 20577 20598
intro 20599
gen 19134
mp 4 20600 20601"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n1) = 0) → (((n2 * n3) = 0) → False)) → False) → ((∀ n4 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n4)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 * n1) = 0) → (((n2 * n3) = 0) → False)) → False) → (((n4 * n5) = 0) → ((((n0 + n3) + n5) = ((n1 + n2) + n4)) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n6)) → (((Nat.succ (Nat.succ 0)) * n6) = ((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) + ((n4 + n5) * (n4 + n5))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n1) = 0) → (((n2 * n3) = 0) → False)) → False) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + 0)) → ((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → ((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n4)) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n5)) → (n4 = n5))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 * n1) = 0) → (((n2 * n3) = 0) → False)) → False) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n4)) → ((((((n0 + 0) = (n1 + 0)) → (((n2 + 0) = (n3 + 0)) → False)) → False) → False) → ((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n1) = 0) ∧ ((n2 * n3) = 0)) → (∃ n4 : Nat, ((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n4)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 * n1) = 0) ∧ ((n2 * n3) = 0)) → (((n4 * n5) = 0) → ((((n0 + n3) + n5) = ((n1 + n2) + n4)) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n6)) → (((Nat.succ (Nat.succ 0)) * n6) = ((((n0 + n1) * (n0 + n1)) + ((n2 + n3) * (n2 + n3))) + ((n4 + n5) * (n4 + n5))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n1) = 0) ∧ ((n2 * n3) = 0)) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + 0)) → (((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → ((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n4)) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n5)) → (n4 = n5))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n1) = 0) ∧ ((n2 * n3) = 0)) → (((((((n0 * n0) + (n1 * n1)) + ((n1 * n2) + (n0 * n3))) + ((n2 * n2) + (n3 * n3))) + 0) = (((((n1 * n0) + (n0 * n1)) + ((n0 * n2) + (n1 * n3))) + ((n3 * n2) + (n2 * n3))) + n4)) → (((((n0 + 0) = (n1 + 0)) ∧ ((n2 + 0) = (n3 + 0))) → False) → (∃ n5 : Nat, (((Nat.succ 0) + n5) = n4))))))))))))))) :=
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
