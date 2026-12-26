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
s 1
= 0 2
z
s 4
v n0
+ 5 6
v n1
* 5 8
s 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
* 6 10
+ 16 4
= 1 17
imp 18 12
all 19
imp 20 12
imp 21 12
imp 15 22
imp 23 12
v n4
s 25
+ 26 6
v n5
s 28
* 29 8
s 30
= 27 31
imp 32 12
all 33
imp 34 12
* 6 31
+ 36 25
= 1 37
imp 38 12
all 39
imp 40 12
imp 41 12
imp 35 42
imp 43 12
s 0
+ 45 6
v n8
= 46 47
imp 48 12
all 49
imp 50 12
+ 2 6
* 45 25
s 53
= 52 54
imp 55 12
all 56
imp 57 12
* 6 54
+ 59 1
= 28 60
imp 61 12
all 62
imp 63 12
imp 64 12
imp 58 65
imp 66 12
s 8
+ 68 6
s 45
* 70 25
s 71
= 69 72
imp 73 12
all 74
imp 75 12
* 6 72
+ 77 8
= 28 78
imp 79 12
all 80
imp 81 12
imp 82 12
imp 76 83
imp 84 12
* 45 6
v n9
= 86 87
imp 88 12
all 89
imp 90 12
+ 8 2
= 6 92
imp 91 93
imp 91 12
= 6 8
imp 95 96
imp 97 12
imp 94 98
imp 99 12
imp 85 100
imp 67 101
imp 51 102
all 103
all 104
all 105
imp 106 12
imp 44 107
imp 108 12
imp 109 12
imp 24 110
imp 111 12
imp 112 12
all 113
imp 114 12
imp 115 12
all 116
imp 117 12
v n6
s 119
* 120 8
s 121
= 46 122
imp 123 12
all 124
imp 125 12
* 6 122
+ 127 0
= 1 128
imp 129 12
all 130
imp 131 12
imp 132 12
imp 126 133
imp 134 12
= 46 87
imp 136 12
all 137
imp 138 12
imp 139 102
all 140
all 141
all 142
imp 143 12
imp 135 144
imp 145 12
imp 146 12
imp 24 147
imp 148 12
imp 149 12
all 150
imp 151 12
imp 152 12
all 153
imp 154 12
+ 8 0
= 6 156
imp 155 157
imp 118 158
imp 3 159
all 160
all 161
all 162
all 163
s 5
+ 165 6
= 166 1
imp 167 12
all 168
imp 169 12
= 52 25
imp 171 12
all 172
imp 173 12
* 1 6
= 175 25
imp 176 12
all 177
imp 178 12
= 46 31
imp 180 12
all 181
imp 182 12
+ 36 0
= 1 184
imp 185 12
all 186
imp 187 12
imp 188 12
imp 183 189
imp 190 12
imp 191 107
imp 192 12
imp 193 12
imp 24 194
imp 195 12
imp 196 12
all 197
imp 198 12
imp 199 12
all 200
imp 201 12
= 52 8
imp 203 12
all 204
imp 205 12
imp 202 206
imp 179 207
imp 174 208
imp 170 209
imp 3 210
all 211
all 212
all 213
all 214
= 166 0
imp 216 12
all 217
imp 218 12
= 1 68
* 26 8
s 221
= 46 222
imp 223 12
all 224
imp 225 12
* 6 222
+ 227 0
= 1 228
imp 229 12
all 230
imp 231 12
imp 232 12
imp 226 233
imp 234 12
v n7
= 46 236
imp 237 12
all 238
imp 239 12
= 86 47
imp 241 12
all 242
imp 243 12
imp 244 93
imp 244 12
imp 246 96
imp 247 12
imp 245 248
imp 249 12
imp 85 250
imp 67 251
imp 240 252
all 253
all 254
all 255
imp 256 12
imp 235 257
imp 258 12
imp 259 12
imp 24 260
imp 261 12
imp 262 12
all 263
imp 264 12
imp 265 12
all 266
imp 267 12
= 6 5
* 8 6
= 270 25
imp 271 12
all 272
imp 273 12
imp 269 12
= 6 0
imp 275 276
imp 274 277
all 278
imp 279 12
imp 219 280
imp 281 12
imp 269 282
imp 268 283
imp 220 284
imp 219 285
all 286
all 287
all 288
= 270 0
imp 290 12
all 291
imp 292 12
= 6 1
imp 275 294
imp 293 295
imp 268 296
imp 220 297
imp 219 298
all 299
all 300
all 301
imp 268 269
imp 220 303
imp 282 304
all 305
all 306
all 307
all 296
imp 309 12
imp 170 310
imp 311 12
= 86 236
imp 313 12
all 314
imp 315 12
imp 316 93
imp 316 12
imp 318 96
imp 319 12
imp 317 320
imp 321 12
imp 85 322
imp 67 323
imp 240 324
all 325
all 326
all 327
imp 328 12
imp 235 329
imp 330 12
imp 331 12
imp 24 332
imp 333 12
imp 334 12
all 335
imp 336 12
imp 337 12
all 338
imp 339 12
+ 5 8
= 6 341
imp 340 342
imp 312 343
all 344
all 345
imp 346 12
imp 308 347
imp 348 12
imp 349 12
imp 302 350
imp 351 12
imp 352 12
imp 289 353
imp 354 12
imp 355 12
imp 215 356
imp 357 12
imp 358 12
imp 164 359
imp 360 12"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 7 17
imp 226 89
all 227
imp 228 89
imp 210 229
all 230
all 231
s 137
+ 233 1
v n5
s 235
= 234 236
imp 237 89
all 238
imp 239 89
* 233 5
+ 241 122
= 242 235
* 233 1
+ 244 17
= 245 235
imp 246 214
imp 243 247
imp 240 248
all 249
all 250
all 251
all 252
all 253
all 254
s 122
= 179 256
imp 257 89
all 258
imp 259 89
* 256 1
+ 261 17
= 262 137
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
= 7 256
imp 270 89
all 271
imp 272 89
+ 261 5
= 274 137
imp 275 89
all 276
imp 277 89
imp 278 89
imp 273 279
imp 280 89
imp 281 114
imp 269 282
all 283
all 284
all 285
all 286
* 178 122
s 288
= 7 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 5
= 137 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
* 289 1
+ 303 5
= 304 137
imp 305 89
all 306
imp 307 89
imp 308 89
imp 293 309
imp 310 89
imp 302 311
all 312
all 313
all 314
all 315
* 256 137
s 317
= 179 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 17
= 235 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
= 7 318
imp 332 89
all 333
imp 334 89
+ 323 5
= 235 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 335 341
imp 342 89
imp 343 114
imp 331 344
all 345
all 346
all 347
all 348
all 349
+ 51 1
= 351 6
imp 352 89
all 353
imp 354 89
all 355
= 274 17
imp 357 89
all 358
imp 359 89
imp 360 89
imp 273 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
imp 311 302
all 369
all 370
all 371
all 372
imp 302 89
all 374
imp 375 89
all 376
all 377
all 378
* 51 5
s 380
= 351 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 0
= 17 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
* 236 5
s 395
= 234 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 137
= 17 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
+ 256 1
v n8
= 410 411
imp 412 89
all 413
imp 414 89
s 256
* 416 137
s 417
= 7 418
imp 419 89
all 420
imp 421 89
* 1 418
+ 423 5
= 235 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 422 429
imp 430 89
v n9
= 261 432
imp 433 89
all 434
imp 435 89
+ 5 178
= 1 437
imp 436 438
imp 436 89
= 1 5
imp 440 441
imp 442 89
imp 439 443
imp 444 89
imp 431 445
imp 331 446
imp 415 447
all 448
all 449
all 450
imp 451 89
imp 409 452
imp 453 89
imp 454 89
imp 394 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
= 410 396
imp 464 89
all 465
imp 466 89
+ 401 122
= 17 468
imp 469 89
all 470
imp 471 89
imp 472 89
imp 467 473
imp 474 89
imp 475 452
imp 476 89
imp 477 89
imp 394 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 114
imp 463 487
all 488
all 489
all 490
all 491
= 351 17
imp 493 89
all 494
imp 495 89
= 351 5
imp 497 89
all 498
imp 499 89
= 351 69
imp 501 89
all 502
imp 503 89
imp 500 504
imp 496 505
all 506
all 507
* 122 1
= 509 17
imp 510 89
all 511
imp 512 89
= 509 69
imp 514 89
all 515
imp 516 89
imp 513 517
all 518
all 519
all 520
imp 183 118
all 522
all 523
= 25 69
imp 525 89
all 526
imp 527 89
imp 500 528
all 529
all 530
= 8 122
imp 532 89
all 533
imp 534 89
= 59 17
imp 536 89
all 537
imp 538 89
imp 535 539
imp 500 540
all 541
imp 131 89
imp 542 543
imp 544 89
imp 545 89
imp 500 546
imp 547 89
imp 548 89
all 549
imp 550 89
all 551
all 552
imp 500 207
all 554
* 5 5
* 5 556
s 557
= 58 558
imp 559 89
all 560
imp 561 89
imp 500 562
all 563
* 122 17
* 565 59
* 158 70
= 566 567
all 568
all 569
all 570
all 571
= 351 137
imp 573 89
all 574
imp 575 89
= 8 137
imp 577 89
all 578
imp 579 89
= 59 235
imp 581 89
all 582
imp 583 89
imp 580 584
imp 500 585
all 586
= 25 122
imp 588 89
all 589
imp 590 89
* 178 235
s 592
* 593 5
* 256 235
s 595
* 596 1
s 597
= 594 598
imp 599 89
all 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 229 605
imp 591 606
imp 587 607
imp 576 608
all 609
all 610
all 611
all 612
s 70
* 5 614
+ 615 1
* 17 616
s 617
s 69
* 619 614
= 618 620
all 621
all 622
all 623
= 59 122
imp 625 89
all 626
imp 627 89
imp 214 628
imp 500 629
all 630
= 7 122
imp 632 89
all 633
imp 634 89
* 6 137
s 636
* 637 1
* 318 17
s 639
= 638 640
imp 641 89
all 642
imp 643 89
imp 635 644
all 645
imp 646 89
all 647
imp 648 89
imp 631 649
imp 496 650
all 651
all 652
s 261
+ 565 5
* 654 655
+ 17 656
* 1 655
+ 658 17
* 659 256
+ 660 5
= 657 661
all 662
all 663
all 664
all 665
* 318 1
= 667 5
imp 668 89
all 669
imp 670 89
+ 235 5
= 672 324
imp 673 89
all 674
imp 675 89
imp 676 89
imp 322 677
imp 678 89
imp 671 679
imp 331 680
all 681
all 682
all 683
all 684
all 685
= 351 122
imp 687 89
all 688
imp 689 89
= 59 137
imp 691 89
all 692
imp 693 89
imp 535 694
imp 500 695
all 696
= 5 324
imp 698 89
all 699
imp 700 89
imp 701 89
imp 322 702
imp 703 89
= 179 235
imp 705 89
all 706
imp 707 89
v n6
* 178 709
s 710
= 7 711
imp 712 89
all 713
imp 714 89
v n7
* 1 711
+ 717 5
= 716 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 715 723
imp 724 89
= 122 718
imp 726 89
all 727
imp 728 89
imp 729 89
imp 715 730
imp 731 89
imp 725 732
imp 708 733
all 734
all 735
imp 736 89
imp 704 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 535 742
imp 697 743
imp 690 744
all 745
all 746
all 747
all 748
imp 302 580
all 750
all 751
all 752
all 753
= 138 5
imp 755 89
all 756
imp 757 89
* 178 137
s 759
= 7 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 5
= 122 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 725 773
imp 708 774
all 775
all 776
imp 777 89
all 778
imp 779 89
imp 758 780
imp 542 781
imp 500 782
all 783
all 784
all 785
all 786
s 241
= 410 788
imp 789 89
all 790
imp 791 89
* 1 788
+ 793 122
= 17 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 792 799
imp 800 89
= 179 709
imp 802 89
all 803
imp 804 89
* 178 716
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 411 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
imp 820 302
imp 805 821
all 822
all 823
imp 824 89
imp 801 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
all 833
all 834
all 835
all 836
* 178 411
s 838
= 7 839
imp 840 89
all 841
imp 842 89
* 1 839
+ 844 5
= 432 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
imp 852 725
imp 708 853
all 854
all 855
= 179 122
imp 857 89
all 858
imp 859 89
= 235 766
imp 861 89
all 862
imp 863 89
imp 864 89
imp 764 865
imp 866 89
imp 867 725
imp 860 868
imp 856 869
all 870
all 871
all 872
all 873
all 874
all 875
all 876
= 261 137
imp 878 89
all 879
imp 880 89
imp 881 438
imp 881 89
imp 883 441
imp 884 89
imp 882 885
imp 886 89
s 236
* 888 5
s 889
= 410 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 122
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
s 411
= 410 904
imp 905 89
all 906
imp 907 89
imp 908 447
all 909
all 910
all 911
imp 912 89
imp 903 913
imp 914 89
imp 915 89
imp 394 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 887 924
imp 463 925
all 926
all 927
all 928
all 929
= 122 178
s 709
* 932 5
s 933
= 410 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 122
= 17 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
= 410 432
imp 948 89
all 949
imp 950 89
imp 951 447
all 952
all 953
all 954
imp 955 89
imp 947 956
imp 957 89
imp 958 89
imp 394 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
+ 5 122
= 1 968
imp 967 969
imp 463 970
imp 931 971
all 972
all 973
all 974
all 975
s 51
* 977 5
s 978
= 410 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 122
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
= 410 716
imp 993 89
all 994
imp 995 89
= 261 411
imp 997 89
all 998
imp 999 89
imp 1000 438
imp 1000 89
imp 1002 441
imp 1003 89
imp 1001 1004
imp 1005 89
imp 431 1006
imp 331 1007
imp 996 1008
all 1009
all 1010
all 1011
= 17 51
imp 1012 1013
imp 992 1014
imp 394 1015
imp 576 1016
all 1017
all 1018
all 1019
all 1020
all 1021
imp 887 118
all 1023
all 1024
all 1025
all 1026
+ 235 1
= 1028 709
imp 1029 89
all 1030
imp 1031 89
v n10
= 261 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 438
imp 1037 89
imp 1039 441
imp 1040 89
imp 1038 1041
imp 1042 89
imp 431 1043
imp 331 1044
imp 951 1045
all 1046
all 1047
all 1048
imp 1049 142
imp 1032 1050
imp 947 1051
imp 409 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
+ 709 1
= 1061 235
imp 1062 89
all 1063
imp 1064 89
= 1028 716
imp 1066 89
all 1067
imp 1068 89
= 234 934
imp 1070 89
all 1071
imp 1072 89
+ 939 137
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
= 410 1033
imp 1082 89
all 1083
imp 1084 89
v n11
= 261 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 438
imp 1090 89
imp 1092 441
imp 1093 89
imp 1091 1094
imp 1095 89
imp 431 1096
imp 331 1097
imp 1085 1098
all 1099
all 1100
all 1101
imp 1102 142
imp 475 1103
imp 1081 1104
imp 1069 1105
imp 1065 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
+ 977 1
= 1116 17
imp 1117 89
all 1118
imp 1119 89
= 179 137
imp 1121 89
all 1122
imp 1123 89
= 70 137
imp 1125 89
all 1126
imp 1127 89
imp 486 196
imp 1128 1129
imp 1124 1130
imp 1120 1131
imp 931 1132
all 1133
all 1134
all 1135
all 1136
= 48 5
imp 1138 89
all 1139
imp 1140 89
imp 1141 201
all 1142
= 70 5
imp 1144 89
all 1145
imp 1146 89
imp 202 118
imp 1147 1148
all 1149
all 1150
= 1116 122
imp 1152 89
all 1153
imp 1154 89
= 17 6
imp 1012 89
imp 801 1157
imp 1158 89
imp 1159 89
imp 394 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
= 1 51
imp 1169 89
= 1 122
imp 1170 1171
imp 694 1172
all 1173
imp 1174 89
imp 1155 1175
imp 1176 89
imp 1169 1177
imp 1168 1178
imp 1156 1179
imp 1155 1180
all 1181
all 1182
all 1183
= 1 17
imp 1170 1185
imp 628 1186
imp 1168 1187
imp 1156 1188
imp 1155 1189
all 1190
all 1191
all 1192
imp 1168 1169
imp 1156 1194
imp 1177 1195
all 1196
all 1197
all 1198
= 410 0
imp 1200 89
all 1201
imp 1202 89
= 261 709
imp 1204 89
all 1205
imp 1206 89
imp 1207 438
imp 1207 89
imp 1209 441
imp 1210 89
imp 1208 1211
imp 1212 89
imp 431 1213
imp 331 1214
imp 1203 1215
all 1216
all 1217
all 1218
imp 1219 89
imp 394 1220
imp 1221 89
imp 1222 89
imp 394 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
all 1231
imp 1168 89
all 1233
imp 1234 89
all 1235
all 1236
all 1187
imp 1238 89
imp 1120 1239
imp 1240 89
= 261 716
imp 1242 89
all 1243
imp 1244 89
imp 1245 438
imp 1245 89
imp 1247 441
imp 1248 89
imp 1246 1249
imp 1250 89
imp 431 1251
imp 331 1252
imp 996 1253
all 1254
all 1255
all 1256
imp 1257 89
imp 801 1258
imp 1259 89
imp 1260 89
imp 394 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
+ 51 5
= 1 1270
imp 1269 1271
imp 1241 1272
all 1273
all 1274
imp 1275 89
imp 1199 1276
imp 1277 89
imp 1278 89
imp 1193 1279
imp 1280 89
imp 1281 89
imp 1184 1282
imp 1283 89
imp 1284 89
imp 1137 1285
imp 1286 89
hyp
mp 976 1288 1288
mp 1137 1288 1288
mp 1184 1288 1288
mp 1193 1288 1288
mp 1199 1288 1288
mp 1275 1293 1288
intro 1294
mp 1278 1292 1295
intro 1296
mp 1281 1291 1297
intro 1298
mp 1284 1290 1299
intro 1300
mp 1287 1289 1301
intro 1302
intro 1303
= 17 203
imp 1305 89
all 1306
spec 554 5 1288
= 351 977
imp 1309 89
all 1310
imp 1311 89
= 1116 5
imp 1313 89
all 1314
imp 1315 89
imp 1316 500
imp 1312 1317
imp 118 500
imp 496 1319
all 1320
spec 135 51 1288
spec 1321 977 1322
spec 1318 5 1323
spec 355 51 1288
mp 1312 1324 1325
mp 1120 1288 1288
intro 1327
intro 1328
mp 1240 1288 1329
intro 1330
dne 1331
mp 1120 1326 1332
mp 496 1308 1333
+ 51 17
= 5 1335
imp 996 447
all 1337
all 1338
all 1339
imp 1340 89
imp 801 1341
imp 1342 89
imp 1343 89
imp 394 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 996 1045
all 1355
all 1356
all 1357
imp 1358 89
imp 801 1359
imp 1360 89
imp 1361 89
imp 394 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
spec 1236 17 1288
spec 1373 1 1374
+ 51 122
= 17 1376
= 122 1
+ 1 122
+ 5 137
+ 1 137
= 1380 1381
= 122 6
= 1116 137
imp 1384 89
all 1385
imp 1386 89
= 1 137
imp 1170 1388
imp 584 1389
all 1390
imp 1391 89
imp 1387 1392
imp 1393 89
= 1116 235
imp 1395 89
all 1396
imp 1397 89
= 59 709
imp 1399 89
all 1400
imp 1401 89
= 1 235
imp 1170 1403
imp 1402 1404
all 1405
imp 1406 89
imp 1398 1407
imp 1408 89
= 137 178
imp 415 1045
all 1411
all 1412
all 1413
imp 1414 89
imp 475 1415
imp 1416 89
imp 1417 89
imp 394 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 1169
imp 1410 1427
imp 1409 1428
= 1116 709
imp 1430 89
all 1431
imp 1432 89
= 59 716
imp 1434 89
all 1435
imp 1436 89
= 1 709
imp 1170 1438
imp 1437 1439
all 1440
imp 1441 89
imp 1433 1442
imp 1443 89
= 235 6
imp 996 1098
all 1446
all 1447
all 1448
imp 1449 89
imp 801 1450
imp 1451 89
imp 1452 89
imp 394 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 1169
imp 1445 1462
imp 1444 1463
all 1464
spec 1198 122 1288
spec 1465 5 1466
spec 1429 1 1467
mp 1394 1468 1288
mp 1383 1469 1288
mp 1352 1470 1288
refl 1379
law 1472
subst 1382 1 51 1471 1473
+ 236 1
= 1475 934
imp 1476 89
all 1477
imp 1478 89
+ 939 235
= 17 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1479 1485
imp 1486 89
imp 1487 956
imp 1488 89
imp 1489 89
imp 394 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 409 1415
imp 1499 89
imp 1500 89
imp 394 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
s 716
* 1510 5
s 1511
= 410 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 122
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
imp 1085 1045
all 1526
all 1527
all 1528
imp 1529 89
imp 1525 1530
imp 1531 89
imp 1532 89
imp 394 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1 1380
imp 1541 1542
imp 1509 1543
imp 1410 1544
= 235 256
imp 951 1098
all 1547
all 1548
all 1549
imp 1550 89
imp 1081 1551
imp 1552 89
imp 1553 89
imp 394 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
* 904 5
s 1563
= 410 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 122
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
= 410 1086
imp 1578 89
all 1579
imp 1580 89
imp 1581 1098
all 1582
all 1583
all 1584
imp 1585 89
imp 1577 1586
imp 1587 89
imp 1588 89
imp 394 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
+ 5 235
= 1 1598
imp 1597 1599
imp 1562 1600
imp 1546 1601
all 1602
= 709 178
v n12
= 261 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 438
imp 1609 89
imp 1611 441
imp 1612 89
imp 1610 1613
imp 1614 89
imp 431 1615
imp 331 1616
imp 415 1617
all 1618
all 1619
all 1620
imp 1621 89
imp 409 1622
imp 1623 89
imp 1624 89
imp 394 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
s 432
* 1634 5
s 1635
= 410 1636
imp 1637 89
all 1638
imp 1639 89
* 1 1636
+ 1641 122
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
= 410 1605
imp 1650 89
all 1651
imp 1652 89
imp 1653 1617
all 1654
all 1655
all 1656
imp 1657 89
imp 1649 1658
imp 1659 89
imp 1660 89
imp 394 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
+ 5 709
= 1 1670
imp 1669 1671
imp 1633 1672
imp 1604 1673
all 1674
all 1675
spec 975 122 1288
spec 1676 5 1677
spec 1603 1 1678
spec 1545 17 1679
mp 1383 1680 1288
mp 1352 1681 1288
mp 1498 1682 1288
subst 1378 1379 1376 1474 1683
mp 1377 1288 1684
intro 1685
gen 1686
mp 1354 1375 1687
intro 1688
dne 1689
mp 1336 1288 1690
intro 1691
gen 1692
mp 1307 1334 1693
intro 1694
dne 1695
intro 1696
intro 1697
gen 1698
gen 1699
mp 1275 1304 1700
intro 1701
s 233
* 1703 5
s 1704
= 410 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 122
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
= 410 1510
imp 1719 89
all 1720
imp 1721 89
imp 1722 1008
all 1723
all 1724
all 1725
imp 1726 89
imp 1718 1727
imp 1728 89
imp 1729 89
imp 394 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1235 1741
all 1742
= 410 381
imp 1744 89
all 1745
imp 1746 89
+ 386 122
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1747 1753
imp 1754 89
imp 1203 1253
all 1756
all 1757
all 1758
imp 1759 89
imp 1755 1760
imp 1761 89
imp 1762 89
imp 394 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
ind 1235
spec 1772 0 1288
spec 1231 1 1288
mp 1231 1776 1777
intro 1778
mp 1774 1775 1779
imp 924 89
all 1781
imp 1782 89
imp 887 89
all 1784
* 178 1
= 1786 122
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 89
+ 1 6
= 1 1793
imp 1790 1794
= 1 1
imp 1791 1796
imp 1797 89
imp 1795 1798
imp 1799 89
spec 1784 1 1288
mp 1790 1288 1288
intro 1802
dne 1803
intro 1804
mp 1795 1288 1805
refl 1
law 1807
intro 1808
mp 1797 1806 1809
intro 1810
mp 1800 1801 1811
intro 1812
mp 1792 1288 1813
intro 1814
= 1793 1793
imp 1790 1816
= 1793 1
imp 1791 1818
imp 1819 89
imp 1817 1820
imp 1821 89
spec 1784 1793 1288
refl 1793
law 1824
intro 1825
mp 1817 1288 1826
mp 1819 1827 1805
intro 1828
mp 1822 1823 1829
intro 1830
mp 1792 1288 1831
intro 1832
mp 1791 1815 1833
intro 1834
dne 1835
s 932
* 1837 5
s 1838
= 410 1839
imp 1840 89
all 1841
imp 1842 89
* 1 1839
+ 1844 122
= 17 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
= 410 1634
imp 1853 89
all 1854
imp 1855 89
imp 1856 1045
all 1857
all 1858
all 1859
imp 1860 89
imp 1852 1861
imp 1862 89
imp 1863 89
imp 394 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
spec 1873 1 1288
imp 1049 89
imp 1487 1877
imp 1878 89
imp 1879 89
imp 394 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 244 235
imp 1889 89
all 1890
imp 1891 89
+ 17 256
= 1 1893
imp 1892 1894
imp 1892 89
imp 1896 1185
imp 1897 89
imp 1895 1898
imp 1899 89
imp 1900 1872
imp 1888 1901
= 234 1512
imp 1903 89
all 1904
imp 1905 89
+ 1517 137
= 17 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1906 1912
imp 1913 89
imp 1102 89
imp 1914 1915
imp 1916 89
imp 1917 89
imp 394 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
* 236 1
= 1927 709
imp 1928 89
all 1929
imp 1930 89
+ 5 233
= 1 1932
imp 1931 1933
imp 1931 89
imp 1935 441
imp 1936 89
imp 1934 1937
imp 1938 89
s 1510
* 1940 5
s 1941
= 410 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 122
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
s 1033
= 410 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 1098
all 1961
all 1962
all 1963
imp 1964 89
imp 1955 1965
imp 1966 89
imp 1967 89
imp 394 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1939 1976
imp 1926 1977
all 1978
imp 908 1617
all 1980
all 1981
all 1982
imp 1983 89
imp 903 1984
imp 1985 89
imp 1986 89
imp 394 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1251 1995
imp 1633 1996
all 1997
all 1998
spec 929 122 1288
spec 1999 17 2000
spec 1979 5 2001
spec 1902 1 2002
mp 463 2003 1288
mp 887 2004 1288
mp 924 1876 2005
intro 2006
mp 1875 1288 2007
intro 2008
gen 2009
mp 1785 1836 2010
intro 2011
dne 2012
mp 1783 1288 2013
intro 2014
gen 2015
mp 1234 1288 2016
intro 2017
dne 2018
intro 2019
gen 2020
mp 1743 1780 2021
gen 2022
mp 1237 1702 2023
intro 2024
= 0 387
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 385 2030
imp 2031 89
= 0 324
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 322 2037
imp 2038 89
= 0 424
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 422 2044
imp 2045 89
= 261 235
imp 2047 89
all 2048
imp 2049 89
imp 2050 438
imp 2050 89
imp 2052 441
imp 2053 89
imp 2051 2054
imp 2055 89
imp 2046 2056
imp 2039 2057
imp 1203 2058
all 2059
all 2060
all 2061
imp 2062 89
imp 2032 2063
imp 2064 89
imp 2065 89
imp 2032 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
spec 1229 0 1288
* 51 0
s 2073
= 351 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 0
= 0 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
* 256 0
s 2088
= 179 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 17
= 0 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
* 416 0
s 2103
= 7 2104
imp 2105 89
all 2106
imp 2107 89
* 1 2104
+ 2109 5
= 0 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2108 2115
imp 2116 89
imp 2117 887
imp 2102 2118
imp 1203 2119
all 2120
all 2121
all 2122
imp 2123 89
imp 2087 2124
imp 2125 89
imp 2126 89
imp 2087 2127
imp 2128 89
spec 2069 0 1288
+ 51 0
= 2131 2074
spec 2076 0 1288
= 2131 1
= 1 2074
= 2074 203
mul0 51
law 2137
refl 2074
law 2139
subst 2136 2073 0 2138 2140
subst 2135 2074 51 2141 2140
add0 51
law 2143
subst 2134 51 2074 2142 2144
mp 2132 2133 2145
intro 2146
mp 2078 1288 2147
* 0 2074
+ 2149 0
= 0 2150
spec 2082 0 1288
= 1 2150
= 2150 1
+ 0 0
add0 0
law 2156
+ 1 0
= 2150 2158
= 2149 1
* 0 51
spec 49 51 1288
= 2149 48
refl 2149
law 2164
subst 2163 2074 51 2141 2165
subst 2160 2161 0 2162 2166
refl 2150
law 2168
subst 2159 2149 0 2167 2169
subst 2154 2155 0 2157 2170
subst 2153 2150 0 2171 2169
mp 2151 2152 2172
intro 2173
mp 2084 2148 2174
intro 2175
mp 2087 1288 2176
= 410 122
imp 2178 89
all 2179
imp 2180 89
spec 191 17 1288
= 2 122
imp 2183 89
all 2184
imp 2185 89
= 234 0
imp 2187 89
all 2188
imp 2189 89
= 234 5
imp 2191 89
all 2192
imp 2193 89
imp 107 2194
imp 2190 2195
= 1475 17
imp 2197 89
all 2198
imp 2199 89
= 1475 5
imp 2201 89
all 2202
imp 2203 89
imp 118 2204
imp 2200 2205
all 2206
spec 135 178 1288
spec 2207 0 2208
spec 2196 17 2209
mp 1203 2210 1288
spec 107 17 1288
mp 2186 2211 2212
mp 2181 2182 2213
intro 2214
dne 2215
intro 2216
intro 2217
intro 2218
gen 2219
gen 2220
gen 2221
mp 2123 2177 2222
intro 2223
mp 2126 2177 2224
intro 2225
mp 2129 2130 2226
intro 2227
mp 2071 2072 2228
intro 2229
gen 2230
mp 1232 2025 2231
intro 2232
= 5 51
= 122 0
imp 2235 89
= 17 0
imp 2235 2237
imp 2236 1013
imp 2239 89
imp 2238 2240
= 138 137
imp 2242 89
all 2243
imp 2244 89
= 1028 235
imp 2246 89
all 2247
imp 2248 89
* 236 17
s 2250
= 7 2251
imp 2252 89
all 2253
imp 2254 89
* 1 2251
+ 2256 5
= 122 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2255 2262
imp 2263 89
= 137 0
imp 2265 201
imp 2265 89
imp 2267 1169
imp 2268 89
imp 2266 2269
imp 2270 89
imp 2264 2271
imp 2249 2272
= 25 709
imp 2274 89
all 2275
imp 2276 89
= 5 0
imp 2278 201
imp 2278 89
imp 2280 1169
imp 2281 89
imp 2279 2282
imp 2283 89
imp 302 2284
imp 2277 2285
all 2286
s 178
* 2288 122
s 2289
= 7 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 5
= 137 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
= 6 0
imp 2304 201
imp 2304 89
imp 2306 1169
imp 2307 89
imp 2305 2308
imp 2309 89
imp 2303 2310
imp 805 2311
all 2312
imp 2287 2313
all 2314
= 2 235
imp 2316 89
all 2317
imp 2318 89
* 51 17
s 2320
= 7 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 5
= 122 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
= 0 0
imp 2335 201
imp 2335 89
imp 2337 1169
imp 2338 89
imp 2336 2339
imp 2340 89
imp 2334 2341
imp 2319 2342
all 2343
ind 2287
= 351 2321
imp 2346 89
all 2347
imp 2348 89
+ 2326 0
= 122 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
* 51 122
s 2358
= 179 2359
imp 2360 89
all 2361
imp 2362 89
* 1 2359
+ 2364 17
= 137 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2363 2370
imp 2371 89
= 7 2359
imp 2373 89
all 2374
imp 2375 89
+ 2364 5
= 137 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 2384 114
imp 2372 2385
* 51 137
s 2387
= 179 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 17
= 235 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
= 7 2388
imp 2402 89
all 2403
imp 2404 89
+ 2393 5
= 235 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
imp 2413 114
imp 2401 2414
all 2415
= 179 596
imp 2417 89
all 2418
imp 2419 89
* 1 596
+ 2421 17
= 709 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
= 7 596
imp 2430 89
all 2431
imp 2432 89
+ 2421 5
= 709 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2433 2439
imp 2440 89
imp 2441 114
imp 2429 2442
all 2443
all 2444
= 716 324
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 322 2450
imp 2451 89
= 716 336
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 335 2457
imp 2458 89
imp 2459 114
imp 2452 2460
all 2461
all 2462
all 2463
spec 349 17 1288
spec 2464 5 2465
spec 2445 0 2466
spec 2416 1 2467
spec 2386 0 2468
mp 2334 2469 1288
mp 2357 2470 1288
intro 2471
mp 2336 1288 2472
refl 0
law 2474
mp 2335 1288 2475
intro 2476
dne 2477
intro 2478
mp 2338 2473 2479
intro 2480
intro 2481
intro 2482
gen 2483
mp 2344 2345 2484
imp 343 89
all 2486
= 7 593
imp 2488 89
all 2489
imp 2490 89
* 1 593
+ 2492 5
= 709 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
= 716 295
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 293 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
all 2513
spec 378 122 1288
spec 2514 17 2515
spec 2503 5 2516
= 178 0
imp 2518 2278
imp 2518 89
imp 2520 2234
imp 2521 89
imp 2519 2522
imp 2523 89
= 0 178
= 351 256
imp 2526 89
all 2527
imp 2528 89
= 0 1
imp 2530 89
imp 500 2531
spec 199 0 1288
spec 2532 178 2533
spec 355 17 1288
mp 2529 2534 2535
= 1 256
refl 178
law 2538
subst 2537 178 0 1288 2539
mp 2525 2536 2540
intro 2541
mp 2518 2542 1288
intro 2543
dne 2544
intro 2545
mp 2519 1288 2546
imp 2237 89
= 17 1
imp 2237 201
imp 2548 1169
imp 2551 89
imp 2550 2552
= 123 716
imp 2554 89
all 2555
imp 2556 89
= 138 411
imp 2558 89
all 2559
imp 2560 89
* 233 235
s 2562
= 7 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 5
= 709 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2235 201
imp 2236 1169
imp 2578 89
imp 2577 2579
imp 2580 89
imp 2576 2581
imp 2561 2582
spec 2583 1 1288
= 123 256
imp 2585 89
all 2586
imp 2587 89
= 138 233
imp 2589 89
all 2590
imp 2591 89
imp 2194 758
imp 2592 2593
= 1028 17
imp 2595 89
all 2596
imp 2597 89
= 1028 5
imp 2599 89
all 2600
imp 2601 89
imp 118 2602
imp 2598 2603
all 2604
spec 135 17 1288
spec 2605 178 2606
spec 2594 709 2607
spec 112 17 1288
mp 2588 2608 2609
mp 996 2610 1288
mp 2557 2584 2611
mp 343 2612 1288
mp 2551 1288 1288
intro 2614
intro 2615
mp 2553 2613 2616
intro 2617
dne 2618
mp 2548 2619 1288
+ 1 178
= 5 2621
imp 1000 2622
imp 1002 114
imp 2624 89
imp 2623 2625
= 179 418
imp 2627 89
all 2628
imp 2629 89
+ 423 17
= 235 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
= 234 411
imp 2639 89
all 2640
imp 2641 89
= 179 2563
imp 2643 89
all 2644
imp 2645 89
+ 2568 17
= 709 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
* 1703 235
s 2655
= 7 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 5
= 709 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
= 244 432
imp 2670 89
all 2671
imp 2672 89
+ 5 256
= 1 2674
imp 2673 2675
imp 2673 89
imp 2677 441
imp 2678 89
imp 2676 2679
imp 2680 89
imp 2669 2681
imp 2654 2682
imp 2642 2683
= 1475 432
imp 2685 89
all 2686
imp 2687 89
* 236 709
s 2689
= 179 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 17
= 716 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
* 888 709
s 2704
= 7 2705
imp 2706 89
all 2707
imp 2708 89
* 1 2705
+ 2710 5
= 716 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2709 2716
imp 2717 89
= 1927 1033
imp 2719 89
all 2720
imp 2721 89
imp 2722 1933
imp 2722 89
imp 2724 441
imp 2725 89
imp 2723 2726
imp 2727 89
imp 2718 2728
imp 2703 2729
imp 2688 2730
all 2731
* 256 716
s 2733
= 179 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 17
= 411 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
* 416 716
s 2748
= 7 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 5
= 411 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
imp 2762 1096
imp 2747 2763
imp 1085 2764
all 2765
all 2766
spec 2767 17 1288
spec 2732 1 2768
spec 2684 5 2769
mp 996 2770 1288
mp 343 2771 1288
mp 2638 2772 1288
mp 2624 1288 1288
intro 2774
intro 2775
mp 2626 2773 2776
intro 2777
dne 2778
+ 416 1
= 2780 256
imp 2781 89
all 2782
imp 2783 89
spec 191 178 1288
+ 411 1
= 2786 256
imp 2787 89
all 2788
imp 2789 89
= 2780 411
imp 2791 89
all 2792
imp 2793 89
+ 1703 1
= 2795 432
imp 2796 89
all 2797
imp 2798 89
+ 432 1
= 2800 5
imp 2801 89
all 2802
imp 2803 89
= 2795 5
imp 2805 89
all 2806
imp 2807 89
imp 2804 2808
imp 2799 2809
+ 888 1
= 2811 17
imp 2812 89
all 2813
imp 2814 89
= 2811 5
imp 2816 89
all 2817
imp 2818 89
imp 118 2819
imp 2815 2820
all 2821
spec 135 2288 1288
spec 2822 716 2823
spec 2810 178 2824
+ 1510 1
= 2826 411
imp 2827 89
all 2828
imp 2829 89
= 2780 1510
imp 2831 89
all 2832
imp 2833 89
= 2795 904
imp 2835 89
all 2836
imp 2837 89
+ 904 1
= 2839 5
imp 2840 89
all 2841
imp 2842 89
imp 2843 2808
imp 2838 2844
spec 2822 932 2823
spec 2845 716 2846
= 2795 6
imp 2848 89
all 2849
imp 2850 89
imp 2194 2851
spec 185 178 1288
spec 2852 709 2853
mp 996 2854 1288
mp 2834 2847 2855
= 932 716
= 1510 1
imp 2858 2843
spec 120 932 1288
spec 2859 716 2860
= 1 411
refl 716
law 2863
subst 2862 716 932 1288 2864
mp 2857 2861 2865
mp 2830 2856 2866
mp 2794 2825 2867
= 716 178
= 411 1
imp 2870 2804
spec 120 716 1288
spec 2871 178 2872
= 178 51
imp 2874 89
= 59 432
imp 2876 89
all 2877
imp 2878 89
imp 1170 2862
imp 2879 2880
= 1116 411
imp 2882 89
all 2883
imp 2884 89
all 2881
imp 2886 89
imp 2885 2887
mp 2886 1288 1288
intro 2889
intro 2890
mp 2888 1288 2891
intro 2892
dne 2893
spec 2881 178 2894
mp 1000 2895 1288
= 1116 51
imp 2897 89
all 2898
imp 2899 89
spec 191 51 1288
= 410 51
imp 2902 89
all 2903
imp 2904 89
= 1116 256
imp 2906 89
all 2907
imp 2908 89
= 1116 233
imp 2910 89
all 2911
imp 2912 89
imp 2194 1316
imp 2913 2914
imp 118 1316
imp 1120 2916
all 2917
spec 135 977 1288
spec 2918 178 2919
spec 2915 51 2920
= 1116 6
imp 2922 89
all 2923
imp 2924 89
imp 500 2925
spec 185 51 1288
spec 2926 17 2927
= 0 17
imp 2929 89
imp 2531 500
imp 107 2931
spec 220 0 1288
spec 2932 17 2933
mp 2186 2934 2212
subst 201 0 17 1288 2475
mp 2237 1288 2936
intro 2937
mp 2930 2935 2938
mp 690 2928 2939
mp 2909 2921 2940
= 256 1
imp 2942 2194
spec 120 178 1288
spec 2943 51 2944
mp 2874 2945 1288
mp 2905 2941 2946
mp 2900 2901 2947
intro 2948
mp 2875 2896 2949
subst 2537 178 716 2950 2539
mp 2869 2873 2951
mp 2790 2868 2952
mp 2784 2785 2953
intro 2954
mp 1002 2779 2955
subst 2549 1 51 2620 2956
mp 2234 1288 2957
intro 2958
= 2674 1
+ 0 178
+ 0 256
= 2962 1
+ 0 51
spec 3 51 1288
+ 0 203
= 2962 2966
refl 2961
law 2968
subst 2967 17 0 1288 2969
subst 2963 2964 51 2965 2970
+ 1 256
= 2674 2972
mp 2550 1288 1288
intro 2974
intro 2975
mp 2553 2613 2976
intro 2977
dne 2978
mp 2237 2979 1288
refl 2621
law 2981
subst 2973 1 0 2980 2982
subst 2960 2961 51 2971 2983
mp 2623 1288 1288
intro 2985
intro 2986
mp 2626 2773 2987
intro 2988
dne 2989
= 58 432
imp 2991 89
all 2992
imp 2993 89
refl 17
law 2995
subst 1171 17 0 1288 2996
spec 97 716 1288
subst 2994 0 17 2997 2998
mp 1000 2990 2999
subst 2549 2621 51 2984 3000
mp 2234 1288 3001
intro 3002
mp 2548 2959 3003
intro 3004
dne 3005
intro 3006
mp 2521 2547 3007
intro 3008
mp 2524 1288 3009
intro 3010
gen 3011
mp 2487 2517 3012
intro 3013
dne 3014
intro 3015
intro 3016
gen 3017
intro 3018
gen 3019
mp 2315 2485 3020
spec 2287 122 3021
spec 2273 17 3022
spec 102 122 1288
mp 2245 3023 3024
mp 801 3025 1288
mp 2239 1288 1288
intro 3027
intro 3028
mp 2241 3026 3029
intro 3030
dne 3031
= 1028 51
imp 3033 89
all 3034
imp 3035 89
= 1061 5
imp 3037 89
all 3038
imp 3039 89
imp 3040 1316
imp 1433 3041
spec 2918 137 2919
spec 3042 51 3043
mp 1398 1288 1288
intro 3045
intro 3046
mp 1408 1288 3047
intro 3048
dne 3049
mp 1398 3044 3050
= 137 51
= 235 1
imp 3053 3040
spec 120 137 1288
spec 3054 51 3055
= 233 203
refl 256
law 3058
subst 3057 122 0 1288 3059
subst 3053 256 51 3060 1288
mp 3052 3056 3061
mp 3036 3051 3062
mp 2900 2901 3063
intro 3064
mp 2236 3032 3065
intro 3066
mp 1012 1288 1288
intro 3068
intro 3069
mp 1158 1288 3070
intro 3071
dne 3072
mp 1012 3067 3073
intro 3074
mp 801 1288 1288
intro 3076
intro 3077
mp 1158 1288 3078
intro 3079
dne 3080
mp 801 3075 3081
intro 3082
mp 1159 1288 1288
intro 3084
intro 3085
mp 1161 1288 3086
intro 3087
dne 3088
mp 1159 3083 3089
intro 3090
mp 394 1288 1288
intro 3092
intro 3093
mp 1161 1288 3094
intro 3095
dne 3096
mp 394 3091 3097
intro 3098
mp 1162 3099 1288
mp 1013 1288 3100
intro 3101
gen 3102
mp 1164 1288 3103
intro 3104
dne 3105
mp 2234 1288 3106
intro 3107
gen 3108
mp 1167 1288 3109
intro 3110
dne 3111
intro 3112
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
mp 1199 2233 3118
intro 3119
spec 191 1 1288
= 137 256
= 70 235
imp 3123 89
all 3124
imp 3125 89
imp 947 1877
imp 3127 89
imp 3128 89
imp 394 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 196
imp 3126 3138
imp 708 3139
imp 1120 3140
imp 3122 3141
all 3142
= 235 178
= 70 709
imp 3145 89
all 3146
imp 3147 89
imp 415 1098
all 3149
all 3150
all 3151
imp 3152 89
imp 475 3153
imp 3154 89
imp 3155 89
imp 394 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 196
imp 3148 3165
imp 805 3166
imp 1120 3167
imp 3144 3168
all 3169
all 3170
spec 1136 17 1288
spec 3171 5 3172
spec 3143 1 3173
spec 1133 1 3174
mp 1156 3175 1288
= 51 1
imp 3177 89
imp 3178 1316
imp 500 3179
spec 220 51 1288
spec 3180 1 3181
spec 2932 1 2933
spec 107 1 1288
mp 107 3183 3184
spec 2532 17 2533
spec 1318 17 1323
mp 1312 3187 1325
mp 1155 3188 1288
mp 690 3186 3189
mp 2929 3190 2997
intro 3191
= 48 122
imp 3193 89
all 3194
imp 3195 89
spec 1142 17 1288
subst 694 1 0 1288 1288
mp 3196 3197 3198
mp 2237 3192 3199
intro 3200
subst 201 0 1 1288 2475
mp 201 3201 3202
intro 3203
mp 2531 3185 3204
mp 500 3182 3205
refl 51
law 3207
subst 1169 51 1 1288 3208
mp 1169 1288 3209
intro 3210
mp 3178 3206 3211
mp 1316 3176 3212
imp 1185 89
spec 220 1 1288
spec 219 17 3215
spec 1150 1 1288
spec 1149 17 3217
mp 628 3218 1288
mp 2548 3219 3192
mp 535 3216 3220
mp 3214 3221 1288
mp 635 3213 3222
mp 628 3223 1288
mp 1168 3224 1288
mp 190 3121 3225
intro 3226
dne 3227
intro 3228
intro 3229
intro 3230
intro 3231
intro 3232
gen 3233
gen 3234
gen 3235
mp 1193 3120 3236
intro 3237
mp 1155 1288 1288
= 7 51
imp 3240 89
all 3241
imp 3242 89
= 179 51
imp 3244 89
all 3245
imp 3246 89
imp 500 196
imp 3247 3248
= 410 17
imp 3250 89
all 3251
imp 3252 89
= 410 5
imp 3254 89
all 3255
imp 3256 89
imp 118 3257
imp 3253 3258
all 3259
spec 135 203 1288
spec 3260 51 3261
spec 3249 1 3262
= 7 137
imp 3264 89
all 3265
imp 3266 89
= 235 233
imp 1525 1915
imp 3269 89
imp 3270 89
imp 394 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 196
imp 3148 3280
imp 805 3281
imp 1120 3282
imp 3268 3283
all 3284
= 179 716
imp 3286 89
all 3287
imp 3288 89
= 70 716
imp 3290 89
all 3291
imp 3292 89
imp 475 1622
imp 3294 89
imp 3295 89
imp 394 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 196
imp 3293 3305
imp 3289 3306
imp 1120 3307
imp 1604 3308
all 3309
all 3310
spec 1136 122 1288
spec 3311 17 3312
spec 3285 1 3313
spec 3142 5 3314
mp 931 3315 1288
= 0 122
spec 2532 122 2533
spec 1318 122 1323
mp 1312 3319 1325
mp 1387 3320 1288
mp 576 3318 3321
refl 122
law 3323
subst 1388 122 0 1288 3324
mp 3317 3322 3325
intro 3326
= 48 137
imp 3328 89
all 3329
imp 3330 89
spec 1142 122 1288
subst 584 1 0 1288 1288
mp 3331 3332 3333
mp 2235 3327 3334
intro 3335
mp 201 3336 3202
intro 3337
mp 2531 3185 3338
mp 500 3182 3339
mp 3178 3340 3211
mp 1316 3316 3341
imp 1171 89
spec 219 122 3215
spec 1149 122 3217
mp 694 3345 1288
mp 2236 3346 3327
mp 580 3344 3347
mp 3343 3348 1288
mp 3267 3342 3349
mp 694 3350 1288
mp 463 3351 1288
subst 196 5 51 1288 3352
mp 3243 3263 3353
mp 500 3354 3339
mp 190 3121 3355
intro 3356
dne 3357
intro 3358
intro 3359
gen 3360
mp 1174 3239 3361
intro 3362
intro 3363
intro 3364
intro 3365
intro 3366
gen 3367
gen 3368
gen 3369
mp 1184 3238 3370
intro 3371
+ 158 1
= 3373 17
imp 3374 89
all 3375
imp 3376 89
= 123 158
imp 3378 89
all 3379
imp 3380 89
= 138 156
imp 3382 89
all 3383
imp 3384 89
= 157 5
imp 3386 89
all 3387
imp 3388 89
imp 3389 758
imp 3385 3390
spec 2605 70 2606
spec 3391 5 3392
* 137 5
= 138 3394
imp 3395 89
all 3396
imp 3397 89
imp 500 3398
spec 530 17 1288
spec 3399 1 3400
mp 201 1288 3202
intro 3402
mp 2531 3185 3403
mp 500 3401 3404
mp 3381 3393 3405
= 158 1
imp 3407 3389
spec 120 70 1288
spec 3408 5 3409
mp 1144 3410 1288
mp 3377 3406 3411
intro 3412
* 17 0
mul0 17
law 3415
= 158 509
refl 70
law 3418
subst 3417 1 0 1288 3419
subst 3407 3414 0 3416 3420
= 1 158
subst 3422 70 5 1288 3419
subst 2549 70 0 3421 3423
mp 2278 1288 3424
intro 3425
mp 202 3413 3426
mp 127 1288 3427
intro 3428
gen 3429
mp 1146 1288 3430
intro 3431
dne 3432
intro 3433
intro 3434
gen 3435
gen 3436
mp 1151 3372 3437
intro 3438
spec 49 1 1288
* 0 5
= 1 3441
refl 48
law 3443
subst 3442 48 5 1288 3444
subst 2549 48 0 3440 3445
mp 2278 1288 3446
intro 3447
gen 3448
mp 1140 1288 3449
intro 3450
dne 3451
intro 3452
gen 3453
mp 1143 3439 3454
intro 3455
= 234 122
imp 3457 89
all 3458
imp 3459 89
= 137 203
imp 3461 89
all 3462
spec 554 122 1288
mp 576 3464 3321
= 1475 137
imp 3466 89
all 3467
imp 3468 89
* 977 122
s 3470
= 7 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 5
= 137 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
imp 3484 89
all 3485
imp 867 89
all 3487
imp 3488 89
= 709 295
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 293 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
all 3499
spec 378 17 1288
spec 3500 5 3501
spec 3489 51 3502
+ 932 1
= 3504 235
imp 3505 89
all 3506
imp 3507 89
= 1116 3471
imp 3509 89
all 3510
imp 3511 89
+ 3476 51
= 137 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
= 2826 709
imp 3521 89
all 3522
imp 3523 89
* 904 235
s 3525
= 7 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 5
= 709 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
imp 3539 89
all 3540
imp 725 89
all 3542
imp 3543 89
= 411 295
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 293 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
all 3554
spec 378 137 1288
spec 3555 122 3556
spec 3544 709 3557
= 2839 716
imp 3559 89
all 3560
imp 3561 89
= 8 716
imp 3563 89
all 3564
imp 3565 89
+ 1634 1
= 3567 17
imp 3568 89
all 3569
imp 3570 89
= 3567 5
imp 3572 89
all 3573
imp 3574 89
imp 118 3575
imp 3571 3576
+ 1956 1
= 3578 17
imp 3579 89
all 3580
imp 3581 89
= 3578 5
imp 3583 89
all 3584
imp 3585 89
imp 118 3586
imp 3582 3587
all 3588
spec 135 1510 1288
spec 3589 1 3590
spec 3577 709 3591
+ 51 411
+ 3593 1
= 3594 5
imp 3595 89
all 3596
imp 3597 89
= 2839 3593
imp 3599 89
all 3600
imp 3601 89
+ 51 432
= 3567 3603
imp 3604 89
all 3605
imp 3606 89
+ 3603 1
= 3608 5
imp 3609 89
all 3610
imp 3611 89
imp 3612 3575
imp 3607 3613
+ 51 716
spec 3589 3615 3590
spec 3614 1 3616
= 1510 3615
= 904 1
imp 3619 3575
spec 120 1510 1288
spec 3620 3615 3621
+ 716 51
+ 1 411
= 2786 3624
spec 15 716 1288
spec 3625 51 3626
+ 411 51
= 1 3628
= 3628 1
+ 716 0
s 3631
+ 411 0
s 3633
= 3634 203
add0 716
law 3636
refl 3632
law 3638
subst 3635 3631 716 3637 3639
addS 716 0
law 3641
subst 3630 3632 1510 3640 3642
refl 3623
law 3644
subst 3629 3623 1510 3643 3645
subst 3619 3623 3615 3627 3646
mp 3618 3622 3647
mp 3602 3617 3648
+ 17 233
+ 3650 1
= 3651 5
imp 3652 89
all 3653
imp 3654 89
= 3594 3650
imp 3656 89
all 3657
imp 3658 89
+ 122 236
= 3608 3660
imp 3661 89
all 3662
imp 3663 89
+ 3660 1
= 3665 5
imp 3666 89
all 3667
imp 3668 89
imp 3669 3612
imp 3664 3670
+ 51 1033
+ 3672 1
= 3673 17
imp 3674 89
all 3675
imp 3676 89
= 3673 5
imp 3678 89
all 3679
imp 3680 89
imp 118 3681
imp 3677 3682
all 3683
spec 135 3615 1288
spec 3684 2674 3685
spec 3671 1 3686
= 2786 233
imp 3688 89
all 3689
imp 3690 89
= 3608 145
imp 3692 89
all 3693
imp 3694 89
imp 2804 3695
imp 690 3696
+ 1335 1
+ 137 5
= 3698 3699
imp 3700 89
all 3701
imp 3702 89
imp 118 3703
imp 576 3704
all 3705
= 3698 145
imp 3707 89
all 3708
imp 3709 89
imp 118 3710
imp 690 3711
all 3712
all 3713
spec 154 51 1288
spec 3714 5 3715
spec 3706 716 3716
spec 3697 256 3717
* 256 411
s 3719
= 179 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 17
= 432 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
* 416 411
s 3734
= 7 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 5
= 432 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
v n13
= 261 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 438
imp 3753 89
imp 3755 441
imp 3756 89
imp 3754 3757
imp 3758 89
imp 3748 3759
imp 3733 3760
imp 1653 3761
all 3762
all 3763
all 3764
* 977 235
s 3766
= 1116 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 51
= 709 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
= 138 432
imp 3781 89
all 3782
imp 3783 89
= 351 235
imp 3785 89
all 3786
imp 3787 89
= 1028 1033
imp 3789 89
all 3790
imp 3791 89
= 1116 979
imp 3793 89
all 3794
imp 3795 89
+ 984 51
= 716 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
= 716 468
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 467 3809
imp 3810 89
= 410 3749
imp 3812 89
all 3813
imp 3814 89
= 1033 324
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 322 3820
imp 3821 89
= 1033 424
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 422 3827
imp 3828 89
v n14
= 261 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 438
imp 3834 89
imp 3836 441
imp 3837 89
imp 3835 3838
imp 3839 89
imp 3829 3840
imp 3822 3841
imp 3815 3842
all 3843
all 3844
all 3845
imp 3846 690
imp 3811 3847
imp 3804 3848
imp 3792 3849
imp 3788 3850
= 351 709
imp 3852 89
all 3853
imp 3854 89
= 1061 1086
imp 3856 89
all 3857
imp 3858 89
= 17 3797
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3796 3864
imp 3865 89
= 410 3830
imp 3867 89
all 3868
imp 3869 89
v n15
= 261 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 438
imp 3875 89
imp 3877 441
imp 3878 89
imp 3876 3879
imp 3880 89
imp 431 3881
imp 331 3882
imp 3870 3883
all 3884
all 3885
all 3886
imp 3887 576
imp 1081 3888
imp 3866 3889
imp 3859 3890
imp 3855 3891
all 3892
= 351 716
imp 3894 89
all 3895
imp 3896 89
+ 716 1
= 3898 1605
imp 3899 89
all 3900
imp 3901 89
= 410 3871
imp 3903 89
all 3904
imp 3905 89
v n16
= 261 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 438
imp 3911 89
imp 3913 441
imp 3914 89
imp 3912 3915
imp 3916 89
imp 431 3917
imp 331 3918
imp 3906 3919
all 3920
all 3921
all 3922
imp 3923 690
imp 1525 3924
imp 3866 3925
imp 3902 3926
imp 3897 3927
all 3928
all 3929
= 351 411
imp 3931 89
all 3932
imp 3933 89
= 2786 3749
imp 3935 89
all 3936
imp 3937 89
= 234 979
imp 3939 89
all 3940
imp 3941 89
+ 984 137
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
= 410 3907
imp 3951 89
all 3952
imp 3953 89
v n17
= 261 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 438
imp 3959 89
imp 3961 441
imp 3962 89
imp 3960 3963
imp 3964 89
imp 431 3965
imp 331 3966
imp 3954 3967
all 3968
all 3969
all 3970
imp 3971 142
imp 1577 3972
imp 3950 3973
imp 3938 3974
imp 3934 3975
all 3976
all 3977
all 3978
= 1028 3830
imp 3980 89
all 3981
imp 3982 89
= 410 3955
imp 3984 89
all 3985
imp 3986 89
v n18
= 261 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 438
imp 3992 89
imp 3994 441
imp 3995 89
imp 3993 3996
imp 3997 89
imp 431 3998
imp 331 3999
imp 3987 4000
all 4001
all 4002
all 4003
imp 4004 142
imp 475 4005
imp 3950 4006
imp 3983 4007
imp 3788 4008
all 4009
all 4010
all 4011
all 4012
= 1028 3871
imp 4014 89
all 4015
imp 4016 89
= 410 3988
imp 4018 89
all 4019
imp 4020 89
v n19
= 261 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 438
imp 4026 89
imp 4028 441
imp 4029 89
imp 4027 4030
imp 4031 89
imp 431 4032
imp 331 4033
imp 4021 4034
all 4035
all 4036
all 4037
imp 4038 142
imp 475 4039
imp 1081 4040
imp 4017 4041
imp 1065 4042
all 4043
all 4044
all 4045
all 4046
all 4047
v n20
= 261 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 438
imp 4053 89
imp 4055 441
imp 4056 89
imp 4054 4057
imp 4058 89
imp 431 4059
imp 331 4060
imp 1085 4061
all 4062
all 4063
all 4064
imp 4065 142
imp 475 4066
imp 1081 4067
imp 1069 4068
imp 1065 4069
all 4070
all 4071
all 4072
all 4073
all 4074
all 4075
spec 1114 432 1288
spec 4076 411 4077
spec 4048 51 4078
spec 4013 122 4079
spec 3979 51 4080
spec 3930 5 4081
spec 3893 235 4082
spec 3851 137 4083
imp 2925 500
spec 523 51 1288
spec 4085 122 4086
subst 1316 716 256 1288 1288
mp 2913 4087 4088
mp 576 4084 4089
= 234 432
imp 4091 89
all 4092
imp 4093 89
= 1028 236
imp 4095 89
all 4096
imp 4097 89
imp 2204 2602
imp 4098 4099
= 1061 17
imp 4101 89
all 4102
imp 4103 89
imp 118 3040
imp 4104 4105
all 4106
spec 135 122 1288
spec 4107 256 4108
spec 4100 411 4109
spec 112 122 1288
mp 2592 4110 4111
= 8 1033
imp 4113 89
all 4114
imp 4115 89
= 2839 1634
imp 4117 89
all 4118
imp 4119 89
= 3567 6
imp 4121 89
all 4122
imp 4123 89
imp 4124 2804
spec 523 716 1288
spec 4125 411 4126
subst 3575 432 904 1288 1288
mp 4120 4127 4128
subst 4116 716 256 1288 4129
mp 4094 4112 4130
mp 3784 4090 4131
mp 3780 4132 1288
mp 2654 4133 1288
mp 3765 4134 1288
mp 496 3718 4135
= 716 256
spec 2871 256 2872
mp 4137 4138 1288
mp 3691 4136 4139
mp 3659 3687 4140
= 3650 1
imp 4142 3669
spec 120 2674 1288
spec 4143 1 4144
= 244 1033
imp 4146 89
all 4147
imp 4148 89
imp 4149 2675
imp 4149 89
imp 4151 441
imp 4152 89
imp 4150 4153
= 1475 1033
imp 4155 89
all 4156
imp 4157 89
= 410 2690
imp 4159 89
all 4160
imp 4161 89
+ 2695 122
= 716 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4162 4168
imp 4169 89
= 1927 1086
imp 4171 89
all 4172
imp 4173 89
= 1 3650
imp 4174 4175
imp 4174 89
imp 4177 1185
imp 4178 89
imp 4176 4179
imp 4180 89
imp 2718 4181
imp 4170 4182
imp 4158 4183
= 3504 1086
imp 4185 89
all 4186
imp 4187 89
* 932 716
s 4189
= 179 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 17
= 411 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
* 1837 716
s 4204
= 7 4205
imp 4206 89
all 4207
imp 4208 89
* 1 4205
+ 4210 5
= 411 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4209 4216
imp 4217 89
* 932 1
= 4219 1605
imp 4220 89
all 4221
imp 4222 89
+ 5 236
= 1 4224
imp 4223 4225
imp 4223 89
imp 4227 441
imp 4228 89
imp 4226 4229
imp 4230 89
imp 4218 4231
imp 4203 4232
imp 4188 4233
all 4234
spec 3764 122 1288
spec 4235 5 4236
spec 4184 1 4237
mp 4094 4238 4130
mp 2654 4239 1288
* 6 709
s 4241
= 179 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 17
= 716 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
subst 4255 716 256 1288 1288
mp 2669 4240 4256
mp 4150 1288 1288
intro 4258
intro 4259
mp 4154 4257 4260
intro 4261
dne 4262
= 59 1086
imp 4264 89
all 4265
imp 4266 89
subst 4267 716 256 1288 1288
mp 4149 4263 4268
subst 441 1 2674 4269 1808
mp 2960 4145 4270
mp 3655 4141 4271
mp 3598 3649 4272
mp 2843 3592 4273
* 1634 235
s 4275
= 2826 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 716
= 709 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
= 2800 432
imp 4290 89
all 4291
imp 4292 89
= 2786 432
imp 4294 89
all 4295
imp 4296 89
= 2800 1033
imp 4298 89
all 4299
imp 4300 89
+ 1033 1
= 4302 1033
imp 4303 89
all 4304
imp 4305 89
= 179 1636
imp 4307 89
all 4308
imp 4309 89
+ 1641 17
= 716 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4310 4316
imp 4317 89
* 1956 5
s 4319
= 2839 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 411
= 716 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
= 25 411
imp 4334 89
all 4335
imp 4336 89
imp 3846 4337
imp 4333 4338
imp 4318 4339
imp 4306 4340
imp 4301 4341
= 4302 1086
imp 4343 89
all 4344
imp 4345 89
+ 1086 1
= 4347 1086
imp 4348 89
all 4349
imp 4350 89
= 410 4320
imp 4352 89
all 4353
imp 4354 89
+ 4325 122
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4355 4361
imp 4362 89
s 1086
* 4364 5
s 4365
= 3567 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 432
= 17 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
= 123 432
imp 4380 89
all 4381
imp 4382 89
imp 3887 4383
imp 4379 4384
imp 4363 4385
imp 4351 4386
imp 4346 4387
all 4388
= 4347 1605
imp 4390 89
all 4391
imp 4392 89
+ 1605 1
= 4394 1605
imp 4395 89
all 4396
imp 4397 89
= 234 4366
imp 4399 89
all 4400
imp 4401 89
+ 4371 137
= 17 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4402 4408
imp 4409 89
s 1605
* 4411 5
s 4412
= 410 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 122
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
imp 3923 142
imp 4426 4427
imp 4410 4428
imp 4398 4429
imp 4393 4430
all 4431
all 4432
= 4394 3749
imp 4434 89
all 4435
imp 4436 89
+ 3749 1
= 4438 3749
imp 4439 89
all 4440
imp 4441 89
= 234 4413
imp 4443 89
all 4444
imp 4445 89
+ 4418 137
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4446 4452
imp 4453 89
s 3749
* 4455 5
s 4456
= 410 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 122
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
imp 4470 3972
imp 4454 4471
imp 4442 4472
imp 4437 4473
all 4474
all 4475
all 4476
= 4438 235
imp 4478 89
all 4479
imp 4480 89
= 234 4457
imp 4482 89
all 4483
imp 4484 89
+ 4462 137
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4485 4491
imp 4492 89
imp 4493 4006
imp 3983 4494
imp 4481 4495
all 4496
all 4497
all 4498
all 4499
spec 4048 716 4078
spec 4500 411 4501
spec 4477 1 4502
spec 4433 709 4503
spec 4389 235 4504
spec 4342 137 4505
mp 4297 4506 4129
spec 102 411 1288
mp 4293 4507 4508
mp 3539 4509 1288
mp 4289 4510 1288
mp 3765 4511 1288
mp 3566 4274 4512
mp 3562 1288 4513
intro 4514
gen 4515
mp 3541 3558 4516
intro 4517
dne 4518
mp 3524 1288 4519
intro 4520
gen 4521
mp 2487 2517 4522
intro 4523
dne 4524
intro 4525
* 977 137
s 4527
= 7 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 5
= 235 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
* 256 709
s 4542
= 179 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 17
= 716 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
* 416 709
s 4557
= 7 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 5
= 716 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
imp 4571 1096
imp 4556 4572
imp 1085 4573
all 4574
all 4575
all 4576
= 351 2359
imp 4578 89
all 4579
imp 4580 89
+ 2364 0
= 137 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4581 4587
imp 4588 89
= 235 387
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 385 4594
imp 4595 89
= 179 979
imp 4597 89
all 4598
imp 4599 89
+ 984 17
= 235 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
= 411 324
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 322 4613
imp 4614 89
= 411 424
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 422 4620
imp 4621 89
imp 4622 1615
imp 4615 4623
imp 1581 4624
all 4625
all 4626
all 4627
imp 4628 2234
imp 4608 4629
imp 4596 4630
imp 3934 4631
= 351 432
imp 4633 89
all 4634
imp 4635 89
imp 431 3759
imp 331 4637
imp 1653 4638
all 4639
all 4640
all 4641
imp 4642 1013
imp 992 4643
imp 394 4644
imp 4636 4645
all 4646
= 351 1033
imp 4648 89
all 4649
imp 4650 89
imp 431 3840
imp 331 4652
imp 3815 4653
all 4654
all 4655
all 4656
imp 4657 1013
imp 992 4658
imp 394 4659
imp 4651 4660
all 4661
all 4662
imp 996 3883
all 4664
all 4665
all 4666
imp 4667 1013
imp 992 4668
imp 394 4669
imp 576 4670
all 4671
all 4672
all 4673
spec 1021 716 1288
spec 4674 709 4675
spec 4663 1 4676
spec 4647 122 4677
spec 4632 17 4678
= 1061 716
imp 4680 89
all 4681
imp 4682 89
= 3898 5
imp 4684 89
all 4685
imp 4686 89
imp 4687 500
imp 3897 4688
spec 1321 235 1322
spec 4689 709 4690
spec 1318 235 1323
spec 112 51 1288
mp 1312 4692 4693
mp 1433 4694 1288
mp 3855 4691 4695
= 3504 1510
imp 4697 89
all 4698
imp 4699 89
= 2826 6
imp 4701 89
all 4702
imp 4703 89
imp 4704 4687
spec 523 235 1288
spec 4705 709 4706
= 2826 5
imp 4708 89
all 4709
imp 4710 89
subst 4711 716 932 1288 1288
mp 4700 4707 4712
mp 4683 4696 4713
mp 3897 4679 4714
mp 4589 4715 1288
mp 3484 4716 1288
mp 4577 4717 1288
subst 4541 1 51 4718 1288
mp 3520 4526 4719
mp 3508 1288 4720
intro 4721
gen 4722
mp 3486 3503 4723
intro 4724
dne 4725
mp 3469 1288 4726
intro 4727
gen 4728
mp 3463 3465 4729
intro 4730
dne 4731
intro 4732
mp 451 1288 1288
intro 4734
intro 4735
mp 476 1288 4736
intro 4737
dne 4738
mp 451 4733 4739
intro 4740
mp 475 1288 1288
intro 4742
intro 4743
mp 476 1288 4744
intro 4745
dne 4746
mp 475 4741 4747
intro 4748
mp 477 1288 1288
intro 4750
intro 4751
mp 479 1288 4752
intro 4753
dne 4754
mp 477 4749 4755
intro 4756
mp 479 1288 3094
intro 4758
dne 4759
mp 394 4757 4760
intro 4761
mp 480 4762 1288
mp 3460 1288 4763
intro 4764
gen 4765
mp 482 1288 4766
intro 4767
dne 4768
mp 3253 1288 4769
intro 4770
gen 4771
mp 485 1288 4772
intro 4773
dne 4774
intro 4775
intro 4776
intro 4777
intro 4778
intro 4779
gen 4780
gen 4781
gen 4782
gen 4783
mp 1137 3456 4784
intro 4785
= 1475 1512
imp 4787 89
all 4788
imp 4789 89
+ 1517 235
= 122 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4790 4796
imp 4797 89
= 122 1074
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 1073 4803
imp 4804 89
= 3898 709
imp 4806 89
all 4807
imp 4808 89
= 709 324
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 322 4814
imp 4815 89
= 709 424
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 422 4821
imp 4822 89
imp 4823 1615
imp 4816 4824
imp 951 4825
all 4826
all 4827
all 4828
= 1028 137
imp 4830 89
all 4831
imp 4832 89
imp 4829 4833
imp 4809 4834
imp 4805 4835
imp 4798 4836
= 3504 1564
imp 4838 89
all 4839
imp 4840 89
+ 1569 709
= 17 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4841 4847
imp 4848 89
= 17 4791
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4790 4854
imp 4855 89
= 2786 716
imp 4857 89
all 4858
imp 4859 89
imp 1085 4638
all 4861
all 4862
all 4863
imp 4864 1065
imp 4860 4865
imp 4856 4866
imp 4849 4867
all 4868
= 2826 1636
imp 4870 89
all 4871
imp 4872 89
+ 1641 716
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
= 2800 411
imp 4882 89
all 4883
imp 4884 89
imp 1581 4653
all 4886
all 4887
all 4888
= 3898 122
imp 4890 89
all 4891
imp 4892 89
imp 4889 4893
imp 4885 4894
imp 1577 4895
imp 4881 4896
all 4897
all 4898
= 234 4320
imp 4900 89
all 4901
imp 4902 89
+ 4325 137
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4903 4909
imp 4910 89
= 4302 432
imp 4912 89
all 4913
imp 4914 89
imp 1653 3883
all 4916
all 4917
all 4918
imp 4919 142
imp 4915 4920
imp 1649 4921
imp 4911 4922
all 4923
all 4924
all 4925
imp 3815 3919
all 4927
all 4928
all 4929
imp 4930 142
imp 3792 4931
imp 4363 4932
imp 409 4933
all 4934
all 4935
all 4936
all 4937
imp 951 3967
all 4939
all 4940
all 4941
imp 4942 142
imp 1032 4943
imp 947 4944
imp 409 4945
all 4946
all 4947
all 4948
all 4949
all 4950
spec 1059 716 1288
spec 4951 137 4952
spec 4938 235 4953
spec 4926 122 4954
spec 4899 17 4955
spec 4869 5 4956
spec 4837 1 4957
mp 1081 4958 1288
mp 475 4959 1288
mp 1065 4960 1288
= 234 1086
imp 4962 89
all 4963
imp 4964 89
= 410 2563
imp 4966 89
all 4967
imp 4968 89
+ 2568 122
= 709 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4969 4975
imp 4976 89
= 244 1605
imp 4978 89
all 4979
imp 4980 89
imp 4981 1894
imp 4981 89
imp 4983 1185
imp 4984 89
imp 4982 4985
imp 4986 89
imp 2669 4987
imp 4977 4988
imp 4965 4989
= 1475 1605
imp 4991 89
all 4992
imp 4993 89
= 1927 3749
imp 4995 89
all 4996
imp 4997 89
imp 4998 1933
imp 4998 89
imp 5000 441
imp 5001 89
imp 4999 5002
imp 5003 89
imp 2718 5004
imp 2703 5005
imp 4994 5006
all 5007
imp 2762 3840
imp 2747 5009
imp 3815 5010
all 5011
all 5012
spec 5013 17 1288
spec 5008 5 5014
spec 4990 1 5015
= 2786 1033
imp 5017 89
all 5018
imp 5019 89
imp 2804 2194
imp 4094 5021
spec 2207 716 2208
spec 5022 432 5023
mp 415 5024 1288
mp 5020 5025 1288
mp 1085 5016 5026
mp 331 5027 1288
mp 431 5028 1288
intro 5029
intro 5030
intro 5031
gen 5032
gen 5033
gen 5034
mp 3152 4961 5035
intro 5036
intro 5037
intro 5038
intro 5039
intro 5040
gen 5041
gen 5042
gen 5043
gen 5044
gen 5045
gen 5046
gen 5047
gen 5048
mp 1115 4786 5049
intro 5050
= 1061 709
imp 5052 89
all 5053
imp 5054 89
= 3898 716
imp 5056 89
all 5057
imp 5058 89
* 1510 17
s 5060
= 7 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 5
= 122 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
imp 4683 2602
imp 5074 5075
imp 5059 5076
= 3898 17
imp 5078 89
all 5079
imp 5080 89
imp 5081 3040
imp 302 5082
imp 4337 5083
all 5084
= 179 411
imp 5086 89
all 5087
imp 5088 89
= 3898 178
imp 5090 89
all 5091
imp 5092 89
imp 5093 3040
imp 2303 5094
imp 5089 5095
all 5096
imp 5085 5097
all 5098
= 2 716
imp 5100 89
all 5101
imp 5102 89
= 1061 0
imp 5104 89
all 5105
imp 5106 89
imp 5107 2602
imp 2334 5108
imp 5103 5109
all 5110
ind 5085
= 235 0
= 137 1
spec 3054 1 3055
= 1475 2321
imp 5116 89
all 5117
imp 5118 89
+ 2326 235
= 122 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
= 3504 2359
imp 5128 89
all 5129
imp 5130 89
+ 2364 709
= 137 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 2384 3053
imp 5139 5140
spec 2416 137 2467
spec 5141 1 5142
* 6 122
s 5144
= 3504 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 709
= 137 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
subst 5158 235 0 1288 1288
mp 5127 5143 5159
mp 2334 5160 1288
mp 5114 5115 5161
intro 5162
= 2 709
imp 5164 89
all 5165
imp 5166 89
= 709 1
imp 3566 5168
imp 4687 5169
spec 224 235 1288
spec 5170 0 5171
mp 5107 5172 1288
spec 107 235 1288
mp 5167 5173 5174
mp 5113 5163 5175
intro 5176
intro 5177
intro 5178
gen 5179
mp 5111 5112 5180
= 709 6
imp 5182 89
= 2786 17
imp 5184 89
all 5185
imp 5186 89
= 2786 5
imp 5188 89
all 5189
imp 5190 89
imp 118 5191
imp 5187 5192
= 2800 17
imp 5194 89
all 5195
imp 5196 89
imp 118 2804
imp 5197 5198
all 5199
spec 135 709 1288
spec 5200 1 5201
spec 5193 5 5202
= 2786 122
imp 5204 89
all 5205
imp 5206 89
= 138 1033
imp 5208 89
all 5209
imp 5210 89
= 2800 137
imp 5212 89
all 5213
imp 5214 89
imp 5215 5191
imp 2576 5216
imp 5211 5217
spec 5218 1 1288
spec 2594 411 2607
mp 2588 5220 2609
mp 951 5221 1288
mp 4383 5219 5222
mp 343 5223 1288
= 2839 256
imp 5225 89
all 5226
imp 5227 89
spec 4125 17 4126
imp 2869 89
imp 2870 89
imp 5231 3575
imp 2804 5232
spec 220 716 1288
spec 5233 178 5234
mp 2790 5235 1288
mp 5230 5236 1288
mp 5228 5229 5237
mp 5207 5224 5238
mp 4687 5203 5239
imp 1037 2622
imp 1039 114
imp 5242 89
imp 5241 5243
imp 5244 89
= 244 1086
imp 5246 89
all 5247
imp 5248 89
imp 5249 2675
imp 5249 89
imp 5251 441
imp 5252 89
imp 5250 5253
imp 5254 89
imp 5255 118
= 1927 1605
imp 5257 89
all 5258
imp 5259 89
imp 5260 1933
imp 5260 89
imp 5262 441
imp 5263 89
imp 5261 5264
imp 5265 89
imp 5266 118
all 5267
imp 3759 118
all 5269
all 5270
spec 1026 432 1288
spec 5271 17 5272
spec 5268 1 5273
spec 5256 5 5274
= 234 1033
imp 5276 89
all 5277
imp 5278 89
imp 2669 5255
imp 2654 5280
imp 5279 5281
= 1475 1086
imp 5283 89
all 5284
imp 5285 89
imp 2718 5266
imp 2703 5287
imp 5286 5288
all 5289
imp 2762 3759
imp 2747 5291
imp 1653 5292
all 5293
all 5294
spec 5295 17 1288
spec 5290 1 5296
spec 5282 5 5297
mp 951 5298 1288
mp 343 5299 1288
mp 2638 5300 1288
mp 5245 5275 5301
mp 214 5240 5302
mp 5081 1288 5303
intro 5304
gen 5305
mp 2487 2517 5306
intro 5307
dne 5308
mp 3040 1288 5309
intro 5310
imp 5168 4687
spec 120 235 1288
spec 5312 1 5313
= 3504 2290
imp 5315 89
all 5316
imp 5317 89
+ 2295 709
= 137 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5318 5324
imp 5325 89
= 2826 418
imp 5327 89
all 5328
imp 5329 89
+ 423 716
= 235 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 431 5168
imp 5338 5339
= 179 2656
imp 5341 89
all 5342
imp 5343 89
+ 2661 17
= 709 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 2669 114
imp 5352 5353
all 5354
= 7 4543
imp 5356 89
all 5357
imp 5358 89
+ 4548 5
= 716 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 5367 114
imp 4556 5368
all 5369
all 5370
= 411 336
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 335 5376
imp 5377 89
imp 5378 114
imp 4615 5379
all 5380
all 5381
all 5382
spec 349 122 1288
spec 5383 17 5384
spec 5371 6 5385
spec 5355 235 5386
spec 5340 1 5387
= 2826 637
imp 5389 89
all 5390
imp 5391 89
* 1 637
+ 5393 716
= 235 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
subst 5401 709 6 1288 1288
mp 5326 5388 5402
mp 2303 5403 1288
mp 3053 5314 5404
mp 3040 1288 5405
intro 5406
mp 5183 5311 5407
intro 5408
dne 5409
intro 5410
intro 5411
intro 5412
gen 5413
intro 5414
gen 5415
mp 5099 5181 5416
spec 5085 235 5417
spec 5077 17 5418
spec 102 235 1288
mp 5055 5419 5420
mp 947 5421 1288
mp 1032 5422 1288
intro 5423
intro 5424
intro 5425
intro 5426
gen 5427
gen 5428
gen 5429
gen 5430
gen 5431
gen 5432
gen 5433
mp 1060 5051 5434
intro 5435
imp 2549 131
spec 120 5 1288
spec 5437 1 5438
mp 884 1288 1288
intro 5440
intro 5441
mp 886 1288 5442
intro 5443
dne 5444
mp 883 5445 1288
subst 441 1 5 5446 1808
mp 114 5439 5447
mp 118 1288 5448
intro 5449
mp 882 1288 1288
intro 5451
intro 5452
mp 886 1288 5453
intro 5454
dne 5455
mp 881 5456 1288
subst 441 1 437 5457 1808
= 437 437
= 25 1893
imp 5460 89
spec 5461 178 1288
refl 437
law 5463
mp 5459 5462 5464
intro 5465
subst 131 437 1 5458 5466
mp 118 1288 5467
intro 5468
mp 883 5450 5469
intro 5470
dne 5471
intro 5472
gen 5473
gen 5474
gen 5475
gen 5476
mp 1027 5436 5477
intro 5478
= 55 235
imp 5480 89
all 5481
imp 5482 89
= 17 2964
imp 5483 5484
imp 5483 89
imp 5486 2237
imp 5487 89
imp 5485 5488
* 977 17
s 5490
= 7 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 5
= 122 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
= 55 709
imp 5505 89
all 5506
imp 5507 89
= 1 2964
imp 5508 5509
imp 5508 89
imp 5511 201
imp 5512 89
imp 5510 5513
imp 5514 89
imp 5504 5515
imp 2357 5516
imp 3788 5517
= 55 716
imp 5519 89
all 5520
imp 5521 89
+ 5 51
= 1 5523
imp 5522 5524
imp 5522 89
imp 5526 441
imp 5527 89
imp 5525 5528
imp 5529 89
imp 3484 5530
imp 2372 5531
imp 3855 5532
all 5533
spec 1011 0 1288
spec 5534 0 5535
spec 5518 17 5536
mp 576 5537 1288
mp 394 5538 1288
mp 992 5539 1288
mp 5485 1288 1288
intro 5541
intro 5542
mp 5489 5540 5543
intro 5544
dne 5545
spec 97 137 1288
mp 5483 5546 5547
subst 1378 2964 51 2965 5548
intro 5549
intro 5550
intro 5551
intro 5552
gen 5553
gen 5554
gen 5555
gen 5556
gen 5557
mp 1022 5479 5558
intro 5559
+ 137 709
s 5561
+ 5562 1
= 5563 934
imp 5564 89
all 5565
imp 5566 89
+ 939 5561
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 956
imp 5576 89
imp 5577 89
imp 394 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 1914 1530
imp 5587 89
imp 5588 89
imp 394 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 1541 114
imp 5597 5598
= 234 1564
imp 5600 89
all 5601
imp 5602 89
+ 1569 137
= 17 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 5611 1586
imp 5612 89
imp 5613 89
imp 394 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 1597 114
imp 5622 5623
all 5624
imp 3304 114
imp 1633 5626
all 5627
all 5628
spec 491 122 1288
spec 5629 122 5630
spec 5625 1 5631
spec 5599 968 5632
mp 967 5633 1288
+ 235 716
s 5635
+ 5636 1
* 256 5
s 5638
= 5637 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 5635
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
= 410 709
imp 5653 89
all 5654
imp 5655 89
imp 5656 1045
all 5657
all 5658
all 5659
imp 5660 89
imp 5652 5661
imp 5662 89
imp 5663 89
imp 394 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
subst 1388 122 178 1288 3324
= 968 437
imp 881 5674
= 968 5
imp 883 5676
imp 5677 89
imp 5675 5678
imp 5679 89
spec 1902 968 2002
mp 463 5681 1288
+ 17 137
= 5683 25
refl 968
law 5685
subst 5684 122 178 1288 5686
intro 5687
mp 5675 1288 5688
spec 92 122 1288
subst 584 122 178 1288 5690
mp 881 1288 5691
intro 5692
dne 5693
intro 5694
mp 5677 5689 5695
intro 5696
mp 5680 5682 5697
subst 5672 178 122 5673 5698
mp 5586 5634 5699
intro 5700
intro 5701
intro 5702
gen 5703
gen 5704
gen 5705
gen 5706
mp 976 5560 5707
intro 5708
= 234 1839
imp 5710 89
all 5711
imp 5712 89
+ 1844 137
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 1861
imp 5722 89
imp 5723 89
imp 394 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
= 1475 1942
imp 5733 89
all 5734
imp 5735 89
+ 1947 235
= 17 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
imp 5744 1965
imp 5745 89
imp 5746 89
imp 394 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
= 179 1634
imp 5756 89
all 5757
imp 5758 89
imp 2500 302
imp 5759 5760
all 5761
all 5762
imp 5763 89
imp 5744 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
s 904
* 5772 5
s 5773
= 410 5774
imp 5775 89
all 5776
imp 5777 89
* 1 5774
+ 5779 122
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5778 5785
imp 5786 89
= 179 1956
imp 5788 89
all 5789
imp 5790 89
imp 725 302
imp 5791 5792
all 5793
all 5794
imp 5795 89
imp 5787 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
= 432 813
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 811 5809
imp 5810 89
imp 5811 302
imp 805 5812
all 5813
all 5814
imp 5815 89
imp 801 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
all 5824
all 5825
spec 836 5 1288
spec 5826 1 5827
spec 834 233 5828
spec 5804 17 5829
= 3504 5774
imp 5831 89
all 5832
imp 5833 89
+ 5779 709
= 17 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5834 5840
imp 5841 89
= 410 4364
imp 5843 89
all 5844
imp 5845 89
imp 5846 1617
all 5847
all 5848
all 5849
imp 5850 89
imp 5842 5851
imp 5852 89
imp 5853 89
imp 394 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
s 1634
* 5863 5
s 5864
= 2826 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 716
= 17 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
= 410 4411
imp 5879 89
all 5880
imp 5881 89
imp 5882 4638
all 5883
all 5884
all 5885
imp 5886 89
imp 5878 5887
imp 5888 89
imp 5889 89
imp 394 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
= 122 387
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 385 5903
imp 5904 89
= 122 5835
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5834 5910
imp 5911 89
imp 5846 4825
all 5913
all 5914
all 5915
imp 5916 89
imp 5912 5917
imp 5918 89
imp 5919 89
imp 5905 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
spec 5896 5 1288
spec 5923 1 1288
= 351 1510
imp 5928 89
all 5929
imp 5930 89
= 351 904
imp 5932 89
all 5933
imp 5934 89
imp 2413 2334
imp 5935 5936
spec 5762 0 1288
spec 5937 0 5938
spec 355 709 1288
mp 5931 5939 5940
mp 4589 5941 1288
mp 394 1288 5942
mp 5744 1288 1288
= 17 432
imp 5945 89
* 233 716
s 5947
= 410 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 122
= 411 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
* 1703 716
s 5962
= 7 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 5
= 411 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
imp 5976 4987
imp 5961 5977
imp 4965 5978
* 236 411
s 5980
= 179 5981
imp 5982 89
all 5983
imp 5984 89
* 1 5981
+ 5986 17
= 432 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
* 888 411
s 5995
= 7 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 5
= 432 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
imp 6009 5004
imp 5994 6010
imp 4994 6011
all 6012
* 256 432
s 6014
= 179 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 17
= 1033 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
* 416 432
s 6029
= 7 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 5
= 1033 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
imp 6043 3840
imp 6028 6044
imp 3815 6045
all 6046
all 6047
spec 6048 17 1288
spec 6013 5 6049
spec 5979 1 6050
mp 1085 6051 1288
= 179 4411
imp 6053 89
all 6054
imp 6055 89
imp 6056 853
all 6057
all 6058
= 179 4455
imp 6060 89
all 6061
imp 6062 89
* 178 432
s 6064
= 7 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 5
= 1033 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
imp 6078 820
imp 6063 6079
all 6080
all 6081
= 234 4364
imp 6083 89
all 6084
imp 6085 89
= 7 5948
imp 6087 89
all 6088
imp 6089 89
+ 5953 5
= 411 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
imp 2576 6098
imp 6086 6099
imp 6082 6100
s 3830
= 179 6102
imp 6103 89
all 6104
imp 6105 89
* 178 1033
s 6107
= 7 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 5
= 1086 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
imp 6121 852
imp 6106 6122
all 6123
all 6124
imp 725 852
imp 6056 6126
imp 6125 6127
all 6128
* 178 1086
s 6130
= 7 6131
imp 6132 89
all 6133
imp 6134 89
* 1 6131
+ 6136 5
= 1605 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6135 6142
imp 6143 89
imp 6144 6078
imp 708 6145
all 6146
all 6147
imp 820 6078
imp 860 6149
imp 6148 6150
all 6151
all 6152
* 178 1605
s 6154
= 7 6155
imp 6156 89
all 6157
imp 6158 89
* 1 6155
+ 6160 5
= 3749 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
= 1086 718
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 715 6173
imp 6174 89
imp 6168 6175
imp 708 6176
all 6177
all 6178
= 432 766
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 764 6184
imp 6185 89
imp 6186 6121
imp 860 6187
imp 6179 6188
all 6189
all 6190
all 6191
* 178 3749
s 6193
= 7 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 5
= 3830 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
imp 6207 725
imp 708 6208
all 6209
all 6210
imp 867 6144
imp 860 6212
imp 6211 6213
all 6214
all 6215
all 6216
all 6217
= 3871 845
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 843 6223
imp 6224 89
imp 6225 725
imp 708 6226
all 6227
all 6228
= 3749 718
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 715 6234
imp 6235 89
imp 867 6236
imp 860 6237
imp 6229 6238
all 6239
all 6240
all 6241
all 6242
all 6243
spec 876 709 1288
spec 6244 235 6245
spec 6218 137 6246
spec 6192 122 6247
spec 6153 1634 6248
spec 6129 17 6249
spec 6101 5 6250
mp 6059 6251 1288
= 4302 1956
imp 6253 89
all 6254
imp 6255 89
= 4347 5
imp 6257 89
all 6258
imp 6259 89
imp 6260 2194
imp 4965 6261
spec 2207 432 2208
spec 6262 1634 6263
mp 1085 6264 1288
spec 112 432 1288
mp 6256 6265 6266
mp 1960 6252 6267
mp 331 6268 1288
mp 4556 6052 6269
= 2780 1956
imp 6271 89
all 6272
imp 6273 89
= 2795 4364
imp 6275 89
all 6276
imp 6277 89
imp 2669 5976
imp 6278 6279
imp 6082 6280
spec 6129 178 6249
spec 6281 1 6282
mp 6059 6283 1288
spec 2852 432 2853
mp 1085 6285 1288
mp 6274 6284 6286
mp 431 6287 1288
mp 4571 6270 6288
intro 6289
= 123 1033
imp 6291 89
all 6292
imp 6293 89
imp 1378 89
imp 6295 2194
imp 758 6296
spec 220 17 1288
spec 6297 432 6298
= 234 6
imp 6300 89
all 6301
imp 6302 89
imp 6303 758
spec 523 17 1288
spec 6304 432 6305
mp 1960 6306 1288
mp 6294 6299 6307
mp 5946 6308 1288
mp 1085 6290 6309
mp 1096 1288 6310
intro 6311
* 1956 137
s 6313
= 179 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 17
= 235 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
= 58 1605
imp 6328 89
all 6329
imp 6330 89
+ 17 203
= 5 6332
imp 6331 6333
imp 6331 89
= 5 17
imp 6335 6336
imp 6337 89
imp 6334 6338
imp 6339 89
subst 1171 17 432 1288 2996
* 4364 1
= 6342 1605
imp 6343 89
all 6344
imp 6345 89
+ 17 1956
= 1 6347
imp 6346 6348
imp 6346 89
imp 6350 1185
imp 6351 89
imp 6349 6352
imp 6353 89
s 1956
* 6355 137
s 6356
= 7 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 5
= 235 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
= 2839 6357
imp 6371 89
all 6372
imp 6373 89
+ 6362 411
= 235 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6374 6380
imp 6381 89
s 4364
* 6383 235
s 6384
= 3567 6385
imp 6386 89
all 6387
imp 6388 89
* 1 6385
+ 6390 432
= 709 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
= 7 6385
imp 6399 89
all 6400
imp 6401 89
+ 6390 5
= 709 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6402 6408
imp 6409 89
imp 6410 2870
imp 6398 6411
s 4411
* 6413 709
s 6414
= 179 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 17
= 716 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
= 7 6415
imp 6429 89
all 6430
imp 6431 89
+ 6420 5
= 716 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 114
imp 6428 6441
all 6442
= 7 2734
imp 6444 89
all 6445
imp 6446 89
+ 2739 5
= 411 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 114
imp 2747 6456
all 6457
all 6458
= 432 324
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 322 6464
imp 6465 89
= 432 336
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 335 6471
imp 6472 89
imp 6473 114
imp 6466 6474
all 6475
all 6476
all 6477
spec 349 137 1288
spec 6478 122 6479
spec 6459 1634 6480
spec 6443 716 6481
spec 6412 1 6482
mp 6382 6483 1288
s 6
* 6485 235
s 6486
= 179 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 17
= 709 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
subst 6500 17 432 1288 1288
mp 6370 6484 6501
+ 1 1956
= 411 6503
imp 6346 6504
imp 6350 2870
imp 6506 89
imp 6505 6507
imp 6508 89
= 3567 6314
imp 6510 89
all 6511
imp 6512 89
+ 6319 432
= 235 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
* 4364 235
s 6522
= 3578 6523
imp 6524 89
all 6525
imp 6526 89
* 1 6523
+ 6528 1033
= 709 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6527 6534
imp 6535 89
= 7 6523
imp 6537 89
all 6538
imp 6539 89
+ 6528 5
= 709 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
= 432 1
imp 6548 6549
imp 6536 6550
* 4411 709
s 6552
= 179 6553
imp 6554 89
all 6555
imp 6556 89
* 1 6553
+ 6558 17
= 716 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6557 6564
imp 6565 89
= 7 6553
imp 6567 89
all 6568
imp 6569 89
+ 6558 5
= 716 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 114
imp 6566 6579
all 6580
spec 6459 432 6480
spec 6581 411 6582
spec 6551 5 6583
* 1956 709
s 6585
= 3567 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 432
= 716 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
= 3578 1956
imp 6600 89
all 6601
imp 6602 89
+ 4364 1
= 6604 4364
imp 6605 89
all 6606
imp 6607 89
* 4364 716
s 6609
= 7 6610
imp 6611 89
all 6612
imp 6613 89
* 1 6610
+ 6615 5
= 411 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
imp 6623 6548
imp 6608 6624
spec 6058 432 1288
spec 6625 411 6626
spec 102 1634 1288
mp 6603 6627 6628
mp 6599 6629 1288
mp 6521 6584 6630
mp 6327 6631 1288
subst 6509 411 5 6632 1288
subst 6354 716 1 6502 6633
subst 6340 432 17 6341 6634
intro 6635
* 6 235
s 6637
= 410 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 122
= 709 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
subst 6651 17 432 1288 1288
mp 6327 6636 6652
mp 1096 1288 6653
intro 6654
mp 5946 6312 6655
intro 6656
dne 6657
intro 6658
intro 6659
intro 6660
gen 6661
gen 6662
gen 6663
mp 1964 5944 6664
intro 6665
mp 5746 5943 6666
intro 6667
mp 5749 5927 6668
intro 6669
mp 5925 5926 6670
intro 6671
intro 6672
mp 5763 1288 1288
intro 6674
intro 6675
mp 5765 1288 6676
intro 6677
dne 6678
mp 5763 6673 6679
intro 6680
intro 5944
intro 6682
mp 5765 1288 6683
intro 6684
dne 6685
mp 5744 6681 6686
intro 6687
mp 5766 6688 1288
mp 5898 1288 6689
intro 6690
gen 6691
mp 5768 1288 6692
intro 6693
dne 6694
mp 5862 1288 6695
intro 6696
gen 6697
mp 5771 5830 6698
intro 6699
dne 6700
intro 6701
mp 453 1288 4736
intro 6703
dne 6704
mp 451 6702 6705
intro 6706
mp 409 1288 1288
intro 6708
intro 6709
mp 453 1288 6710
intro 6711
dne 6712
mp 409 6707 6713
intro 6714
mp 454 1288 1288
intro 6716
intro 6717
mp 456 1288 6718
intro 6719
dne 6720
mp 454 6715 6721
intro 6722
mp 456 1288 3094
intro 6724
dne 6725
mp 394 6723 6726
intro 6727
mp 457 6728 1288
mp 5755 1288 6729
intro 6730
gen 6731
mp 459 1288 6732
intro 6733
dne 6734
mp 5732 1288 6735
intro 6736
gen 6737
mp 462 1288 6738
intro 6739
dne 6740
intro 6741
intro 6742
gen 6743
gen 6744
gen 6745
gen 6746
mp 930 5709 6747
intro 6748
imp 6455 89
all 6750
imp 852 89
all 6752
imp 6753 89
= 1033 295
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 293 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
all 6764
spec 378 709 1288
spec 6765 235 6766
spec 6754 5 6767
* 233 411
s 6769
= 7 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 5
= 432 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
* 233 709
s 6784
= 179 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 17
= 716 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
= 7 6785
imp 6799 89
all 6800
imp 6801 89
+ 6790 5
= 716 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6802 6808
imp 6809 89
imp 6810 114
imp 6798 6811
* 236 716
s 6813
= 179 6814
imp 6815 89
all 6816
imp 6817 89
* 1 6814
+ 6819 17
= 411 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
= 7 6814
imp 6828 89
all 6829
imp 6830 89
+ 6819 5
= 411 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 6831 6837
imp 6838 89
imp 6839 114
imp 6827 6840
all 6841
= 7 3720
imp 6843 89
all 6844
imp 6845 89
+ 3725 5
= 432 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6846 6852
imp 6853 89
imp 6854 114
imp 3733 6855
all 6856
all 6857
= 1033 336
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 335 6863
imp 6864 89
imp 6865 114
imp 3822 6866
all 6867
all 6868
all 6869
spec 349 235 1288
spec 6870 137 6871
spec 6858 17 6872
spec 6842 1 6873
spec 6812 5 6874
= 410 137
imp 6876 89
all 6877
imp 6878 89
= 234 235
imp 6880 89
all 6881
imp 6882 89
imp 6783 6810
imp 6883 6884
imp 805 6079
all 6886
spec 6887 17 1288
spec 6885 1 6888
mp 6879 6889 1288
mp 6455 6890 1288
mp 2441 6875 6891
mp 2429 6892 1288
subst 6783 1 5 6893 1288
mp 2747 1288 6894
intro 6895
gen 6896
mp 6751 6768 6897
intro 6898
dne 6899
intro 6900
intro 6901
intro 6902
gen 6903
gen 6904
gen 6905
gen 6906
gen 6907
gen 6908
gen 6909
mp 877 6749 6910
intro 6911
imp 580 539
imp 500 6913
all 6914
+ 235 17
+ 6916 1
= 6917 5
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
imp 6924 89
imp 500 6925
imp 6926 89
imp 6927 89
all 6928
+ 709 122
+ 6930 1
= 6931 5
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 542 6936
imp 6937 89
imp 6938 89
imp 500 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
spec 552 123 1288
spec 6944 5 6945
imp 852 302
imp 3289 6947
all 6948
all 6949
imp 6950 89
imp 409 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 820 773
imp 805 6960
all 6961
all 6962
imp 6963 89
all 6964
= 8 235
imp 6966 89
all 6967
imp 6968 89
imp 6969 539
imp 500 6970
all 6971
imp 852 773
imp 3289 6973
all 6974
all 6975
imp 6976 89
all 6977
imp 6978 89
imp 3040 6979
imp 6972 6980
imp 500 6981
imp 6078 773
imp 708 6983
all 6984
all 6985
imp 6986 89
all 6987
imp 6988 89
imp 4687 6989
imp 542 6990
imp 500 6991
all 6992
imp 6175 773
imp 708 6994
all 6995
all 6996
imp 6997 89
all 6998
imp 6999 89
imp 5191 7000
imp 542 7001
imp 500 7002
all 7003
all 7004
spec 786 137 1288
spec 7005 122 7006
spec 6993 17 7007
spec 6982 1 7008
mp 500 7009 1288
mp 6915 7010 1288
= 1028 6916
imp 7012 89
all 7013
imp 7014 89
= 1061 6930
imp 7016 89
all 7017
imp 7018 89
imp 6935 3040
imp 7019 7020
imp 118 4687
imp 5081 7022
all 7023
spec 135 137 1288
spec 7024 3699 7025
spec 7021 1 7026
= 3699 3699
spec 7013 5 1288
refl 3699
law 7030
mp 7028 7029 7031
intro 7032
mp 7015 7027 7033
mp 6921 7034 1288
mp 2602 7011 7035
imp 6078 302
imp 5089 7037
all 7038
all 7039
imp 7040 89
imp 1487 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
* 236 122
s 7050
= 234 7051
imp 7052 89
all 7053
imp 7054 89
* 1 7051
+ 7056 137
= 5 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7055 7062
imp 7063 89
= 137 2493
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 2491 7069
imp 7070 89
= 122 2493
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 2491 7076
imp 7077 89
imp 7071 7078
imp 3289 7079
all 7080
all 7081
imp 7082 89
imp 7064 7083
imp 7084 89
imp 7085 89
all 7086
imp 6969 628
imp 500 7088
all 7089
= 8 709
imp 7091 89
all 7092
imp 7093 89
imp 7094 694
imp 500 7095
all 7096
* 932 137
s 7098
= 179 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 17
= 5 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
= 235 718
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 715 7117
imp 7118 89
imp 7119 732
imp 5089 7120
all 7121
all 7122
imp 7123 89
imp 7112 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 535 7129
imp 7097 7130
imp 690 7131
imp 535 584
imp 500 7133
all 7134
= 5 2422
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 2420 7140
imp 7141 89
= 709 813
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 811 7147
imp 7148 89
= 122 813
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 811 7154
imp 7155 89
imp 7149 7156
imp 708 7157
all 7158
all 7159
imp 7160 89
imp 7142 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 580 7166
imp 7135 7167
imp 576 7168
all 7169
spec 748 1 1288
spec 747 5 7171
spec 7170 122 7172
spec 7132 17 7173
mp 496 7174 1288
mp 7090 7175 1288
= 6931 17
imp 7177 89
all 7178
imp 7179 89
= 123 6930
imp 7181 89
all 7182
imp 7183 89
+ 716 137
= 138 7185
imp 7186 89
all 7187
imp 7188 89
+ 7185 1
= 7190 5
imp 7191 89
all 7192
imp 7193 89
imp 7194 758
imp 7189 7195
spec 2605 6916 2606
spec 7196 5 7197
+ 17 235
= 7199 6916
spec 7182 235 1288
= 123 1379
spec 15 17 1288
spec 7202 235 7203
mp 7200 7201 7204
intro 7205
mp 7184 7198 7206
mp 7180 7207 1288
mp 127 7176 7208
= 3504 1512
imp 7210 89
all 7211
imp 7212 89
+ 1517 709
= 17 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
= 179 432
imp 7222 89
all 7223
imp 7224 89
imp 6121 302
imp 7225 7226
all 7227
all 7228
imp 7229 89
imp 7221 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
spec 7236 1 1288
imp 852 7078
imp 3289 7240
all 7241
all 7242
imp 7243 89
imp 7064 7244
imp 7245 89
spec 7044 17 1288
mp 7064 1288 1288
= 235 5360
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 5359 7253
imp 7254 89
= 137 5360
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 5359 7260
imp 7261 89
imp 7255 7262
imp 415 7263
= 235 813
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 811 7269
imp 7270 89
imp 7149 7271
imp 7225 7272
all 7273
spec 7274 5 1288
spec 7264 1 7275
mp 3289 7276 1288
= 7 6015
imp 7278 89
all 7279
imp 7280 89
+ 6020 5
= 1033 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7281 7287
imp 7288 89
imp 7289 7255
imp 415 7290
imp 6121 7149
imp 7225 7292
all 7293
spec 7294 5 1288
spec 7291 1 7295
mp 3289 7296 1288
mp 852 7297 1288
mp 7071 7277 7298
intro 7299
intro 7300
gen 7301
gen 7302
mp 7243 7248 7303
intro 7304
mp 7246 7247 7305
intro 7306
mp 7046 7239 7307
intro 7308
intro 7309
mp 7082 1288 1288
intro 7311
intro 7312
mp 7084 1288 7313
intro 7314
dne 7315
mp 7082 7310 7316
intro 7317
intro 7248
intro 7319
mp 7084 1288 7320
intro 7321
dne 7322
mp 7064 7318 7323
intro 7324
mp 7085 7325 1288
mp 7238 1288 7326
intro 7327
gen 7328
mp 7087 7209 7329
intro 7330
dne 7331
mp 7049 1288 7332
intro 7333
gen 7334
mp 6965 7036 7335
intro 7336
dne 7337
intro 7338
mp 6921 1288 1288
intro 7340
intro 7341
mp 6923 1288 7342
intro 7343
dne 7344
mp 6921 7339 7345
intro 7346
mp 6915 1288 1288
intro 7348
intro 7349
mp 6923 1288 7350
intro 7351
dne 7352
mp 6915 7347 7353
intro 7354
mp 6924 1288 1288
intro 7356
intro 7357
mp 6926 1288 7358
intro 7359
dne 7360
mp 6924 7355 7361
intro 7362
mp 500 1288 1288
intro 7364
intro 7365
mp 6926 1288 7366
intro 7367
dne 7368
mp 500 7363 7369
intro 7370
mp 6927 7371 1288
mp 6959 1288 7372
intro 7373
gen 7374
mp 6929 6946 7375
intro 7376
dne 7377
gen 7378
gen 7379
gen 7380
gen 7381
mp 837 6912 7382
intro 7383
imp 820 7078
imp 1124 7385
all 7386
all 7387
imp 7388 89
all 7389
imp 7390 89
imp 535 7391
all 7392
= 25 17
imp 7394 89
all 7395
imp 7396 89
spec 7392 5 1288
spec 102 5 1288
mp 7397 7398 7399
intro 7400
= 179 233
imp 7402 89
all 7403
imp 7404 89
imp 7405 7385
all 7406
all 7407
imp 7408 89
all 7409
imp 7410 89
imp 635 7411
imp 7392 7412
all 7413
= 2 17
imp 7415 89
all 7416
imp 7417 89
= 179 0
imp 7419 89
all 7420
imp 7421 89
imp 7422 774
all 7423
all 7424
imp 7425 89
all 7426
imp 7427 89
imp 7418 7428
ind 7392
= 0 295
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 293 7435
imp 7436 89
imp 2500 7437
imp 7422 7438
all 7439
all 7440
spec 7426 0 1288
= 179 17
imp 7443 89
all 7444
imp 7445 89
spec 191 5 1288
imp 107 3257
imp 1203 7448
= 234 17
imp 7450 89
all 7451
imp 7452 89
imp 118 2194
imp 7453 7454
all 7455
spec 135 6 1288
spec 7456 0 7457
spec 7449 5 7458
mp 7422 7459 1288
spec 107 5 1288
mp 7418 7460 7461
mp 7446 7447 7462
intro 7463
dne 7464
intro 7465
intro 7466
gen 7467
gen 7468
mp 7441 7442 7469
intro 7470
intro 7471
mp 7429 7430 7472
mp 535 1288 1288
= 179 236
imp 7475 89
all 7476
imp 7477 89
imp 852 732
imp 7478 7479
all 7480
all 7481
imp 7482 89
all 7483
imp 7484 89
imp 5367 89
all 7486
imp 820 89
all 7488
imp 7489 89
= 432 295
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 293 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
all 7500
spec 378 235 1288
spec 7501 137 7502
spec 7490 5 7503
= 179 932
imp 7505 89
all 7506
imp 7507 89
imp 6078 7156
imp 7508 7509
all 7510
all 7511
imp 7512 89
all 7513
imp 7514 89
= 5 2647
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 2646 7520
imp 7521 89
imp 7271 7156
imp 805 7523
all 7524
all 7525
imp 7526 89
imp 7522 7527
imp 7528 89
imp 7529 89
all 7530
imp 6969 1402
imp 500 7532
all 7533
= 5 2696
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 2694 7539
imp 7540 89
= 709 845
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 843 7546
imp 7547 89
= 122 845
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 843 7553
imp 7554 89
imp 7548 7555
imp 3289 7556
all 7557
all 7558
imp 7559 89
imp 7541 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 6969 7565
imp 7534 7566
imp 3788 7567
imp 535 1437
imp 500 7569
all 7570
= 5 2740
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 2738 7576
imp 7577 89
= 716 6071
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 6069 7583
imp 7584 89
= 122 6071
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 6069 7590
imp 7591 89
imp 7585 7592
imp 708 7593
all 7594
all 7595
imp 7596 89
imp 7578 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7094 7602
imp 7571 7603
imp 3855 7604
all 7605
= 411 718
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 715 7611
imp 7612 89
imp 7613 732
imp 708 7614
all 7615
all 7616
imp 7617 89
imp 704 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 535 7623
imp 697 7624
imp 690 7625
all 7626
all 7627
spec 748 5 1288
spec 7628 122 7629
spec 7606 17 7630
spec 7568 1 7631
mp 576 7632 1288
imp 3566 1402
imp 500 7634
spec 7635 1 1288
mp 500 7636 1288
= 138 709
imp 7638 89
all 7639
imp 7640 89
= 25 235
imp 7642 89
all 7643
imp 7644 89
imp 2602 118
imp 7645 7646
spec 135 1 1288
spec 134 122 7648
spec 7647 235 7649
mp 580 7650 1288
mp 7641 7651 1288
mp 7094 7637 7652
intro 7653
intro 7654
gen 7655
mp 587 7633 7656
= 3898 137
imp 7658 89
all 7659
imp 7660 89
imp 5191 118
imp 4337 7662
spec 134 709 7648
spec 7663 122 7664
= 8 411
imp 7666 89
all 7667
imp 7668 89
imp 6098 7669
= 8 432
imp 7671 89
all 7672
imp 7673 89
imp 852 7674
all 7675
imp 6761 4116
all 7677
all 7678
spec 753 709 1288
spec 7679 235 7680
spec 7676 17 7681
spec 7670 1 7682
mp 5367 7683 1288
mp 3566 7665 7684
mp 7661 7685 1288
mp 580 7657 7686
= 179 1510
imp 7688 89
all 7689
imp 7690 89
imp 6121 7555
imp 7691 7692
all 7693
all 7694
imp 7695 89
all 7696
imp 7697 89
spec 7696 1 1288
= 5 235
imp 7700 89
= 709 6847
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 6846 7706
imp 7707 89
= 137 6847
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 6846 7713
imp 7714 89
imp 7708 7715
imp 996 7716
= 235 6071
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 6069 7722
imp 7723 89
imp 7585 7724
imp 5089 7725
all 7726
spec 7727 5 1288
spec 7717 1 7728
mp 805 7729 1288
* 256 1033
s 7731
= 7 7732
imp 7733 89
all 7734
imp 7735 89
* 1 7732
+ 7737 5
= 1086 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
imp 7745 7708
imp 996 7746
imp 6144 7585
imp 5089 7748
all 7749
spec 7750 5 1288
spec 7747 1 7751
mp 805 7752 1288
mp 6078 7753 1288
mp 7271 7730 7754
intro 7755
imp 2549 89
imp 7757 3257
imp 131 7758
spec 220 5 1288
spec 7759 235 7760
= 410 6
imp 7762 89
all 7763
imp 7764 89
imp 7765 131
spec 523 5 1288
spec 7766 235 7767
mp 7508 7768 1288
mp 2277 7761 7769
mp 7701 7770 1288
mp 805 7756 7771
mp 7156 1288 7772
intro 7773
* 6 411
s 7775
= 179 7776
imp 7777 89
all 7778
imp 7779 89
* 1 7776
+ 7781 17
= 137 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7780 7787
imp 7788 89
refl 5
law 7790
subst 1185 5 235 1288 7791
* 932 432
s 7793
= 7 7794
imp 7795 89
all 7796
imp 7797 89
* 1 7794
+ 7799 5
= 1033 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7798 7805
imp 7806 89
* 1510 411
s 7808
= 7 7809
imp 7810 89
all 7811
imp 7812 89
* 1 7809
+ 7814 5
= 137 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7813 7820
imp 7821 89
= 234 7794
imp 7823 89
all 7824
imp 7825 89
+ 7799 137
= 1033 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7826 7832
imp 7833 89
* 1510 1033
s 7835
= 1475 7836
imp 7837 89
all 7838
imp 7839 89
* 1 7836
+ 7841 235
= 1086 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7840 7847
imp 7848 89
= 7 7836
imp 7850 89
all 7851
imp 7852 89
+ 7841 5
= 1086 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 7861 5114
imp 7849 7862
* 904 1086
s 7864
= 179 7865
imp 7866 89
all 7867
imp 7868 89
* 1 7865
+ 7870 17
= 1605 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7869 7876
imp 7877 89
= 7 7865
imp 7879 89
all 7880
imp 7881 89
+ 7870 5
= 1605 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
imp 7890 114
imp 7878 7891
all 7892
* 256 1605
s 7894
= 179 7895
imp 7896 89
all 7897
imp 7898 89
* 1 7895
+ 7900 17
= 3749 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 7899 7906
imp 7907 89
= 7 7895
imp 7909 89
all 7910
imp 7911 89
+ 7900 5
= 3749 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
imp 7920 114
imp 7908 7921
all 7922
all 7923
= 3830 324
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 322 7929
imp 7930 89
= 3830 336
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 335 7936
imp 7937 89
imp 7938 114
imp 7931 7939
all 7940
all 7941
all 7942
spec 349 432 1288
spec 7943 411 7944
spec 7924 235 7945
spec 7893 122 7946
spec 7863 1 7947
mp 7834 7948 1288
mp 7807 7949 1288
subst 7822 122 1 7950 1288
intro 7951
* 6 1033
s 7953
= 179 7954
imp 7955 89
all 7956
imp 7957 89
* 1 7954
+ 7959 17
= 1086 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7958 7965
imp 7966 89
refl 235
law 7968
subst 1438 235 5 7792 7969
subst 7967 5 235 7970 1288
mp 7807 7952 7971
subst 7789 235 5 7792 7972
mp 7156 1288 7973
intro 7974
mp 7701 7774 7975
intro 7976
dne 7977
intro 7978
intro 7979
gen 7980
gen 7981
mp 7512 7699 7982
intro 7983
intro 7984
mp 7526 1288 1288
intro 7986
intro 7987
mp 7528 1288 7988
intro 7989
dne 7990
mp 7526 7985 7991
intro 7992
mp 7522 1288 1288
intro 7994
intro 7995
mp 7528 1288 7996
intro 7997
dne 7998
mp 7522 7993 7999
intro 8000
mp 7529 8001 1288
mp 7698 1288 8002
intro 8003
gen 8004
mp 7531 7687 8005
intro 8006
dne 8007
mp 7515 1288 8008
intro 8009
gen 8010
mp 7487 7504 8011
intro 8012
dne 8013
mp 7485 1288 8014
intro 8015
gen 8016
mp 7390 7474 8017
intro 8018
dne 8019
intro 8020
= 25 178
imp 8022 89
all 8023
imp 8024 89
imp 196 118
imp 8025 8026
spec 134 203 7648
spec 8027 17 8028
spec 112 1 1288
mp 112 8029 8030
mp 635 8031 1288
mp 535 8021 8032
intro 8033
intro 8034
gen 8035
mp 7414 7473 8036
mp 7393 7401 8037
intro 8038
intro 8039
intro 8040
gen 8041
gen 8042
gen 8043
gen 8044
mp 787 7384 8045
intro 8046
mp 299 1288 1288
intro 8048
intro 8049
mp 301 1288 8050
intro 8051
dne 8052
+ 5 294
= 8054 137
spec 7643 294 1288
* 5 318
+ 17 8057
= 8058 1
refl 137
law 8060
subst 1403 137 295 1288 8061
= 25 42
spec 15 5 1288
spec 8063 294 8064
subst 8059 295 137 8062 8065
mp 8055 8056 8066
intro 8067
mp 7645 1288 8068
intro 8069
gen 8070
mp 298 8053 8071
intro 8072
dne 8073
intro 8074
gen 8075
gen 8076
gen 8077
gen 8078
mp 754 8047 8079
intro 8080
* 6638 1
* 2563 17
s 8083
= 8082 8084
imp 8085 89
all 8086
imp 8087 89
imp 3267 8088
all 8089
imp 8090 89
all 8091
imp 214 584
imp 500 8093
all 8094
* 4242 1
* 4543 17
s 8097
= 8096 8098
imp 8099 89
all 8100
imp 8101 89
imp 635 8102
all 8103
imp 8104 89
all 8105
imp 8106 89
imp 8095 8107
imp 576 8108
spec 652 17 1288
spec 8109 5 8110
mp 690 8111 1288
mp 697 8112 1288
= 5 4970
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 4969 8118
imp 8119 89
imp 820 7156
imp 805 8121
all 8122
all 8123
imp 8124 89
imp 8120 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
* 318 5
s 8131
* 317 235
+ 8133 17
* 8132 8134
+ 235 8135
= 8136 324
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 322 8141
imp 8142 89
* 2690 122
s 8144
* 2689 716
+ 8146 137
* 8145 8147
+ 716 8148
= 8149 718
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 715 8154
imp 8155 89
imp 725 8156
imp 708 8157
all 8158
all 8159
imp 8160 89
imp 8143 8161
imp 8162 89
s 303
* 288 137
+ 8165 5
* 8164 8166
+ 137 8167
spec 8128 8168 1288
= 25 317
imp 8170 89
all 8171
imp 8172 89
imp 131 7765
spec 185 5 1288
spec 8174 288 8175
= 138 317
imp 8177 89
all 8178
imp 8179 89
= 25 137
imp 8181 89
all 8182
imp 8183 89
= 123 235
imp 8185 89
all 8186
imp 8187 89
imp 2602 131
imp 8188 8189
= 138 17
imp 8191 89
all 8192
imp 8193 89
imp 118 758
imp 8194 8195
all 8196
spec 135 5 1288
spec 8197 122 8198
spec 8190 288 8199
mp 8184 8200 1288
+ 2387 1
= 8202 317
imp 8203 89
all 8204
imp 8205 89
= 138 2387
imp 8207 89
all 8208
imp 8209 89
* 51 235
= 1028 8211
imp 8212 89
all 8213
imp 8214 89
+ 8211 1
= 8216 5
imp 8217 89
all 8218
imp 8219 89
imp 8220 2602
imp 8215 8221
spec 4107 2358 4108
spec 8222 288 8223
= 122 2358
imp 5114 2602
spec 120 122 1288
spec 8226 2358 8227
= 1 2387
spec 56 122 1288
refl 2358
law 8231
subst 8229 2358 122 8230 8232
mp 8225 8228 8233
mp 8210 8224 8234
= 351 233
imp 8236 89
all 8237
imp 8238 89
= 8216 241
imp 8240 89
all 8241
imp 8242 89
imp 2602 8243
imp 8239 8244
= 351 236
imp 8246 89
all 8247
imp 8248 89
+ 2320 1
= 8250 395
imp 8251 89
all 8252
imp 8253 89
imp 118 8254
imp 8249 8255
all 8256
= 8250 158
imp 8258 89
all 8259
imp 8260 89
imp 118 8261
imp 690 8262
all 8263
all 8264
spec 167 51 1288
spec 8265 178 8266
spec 8257 122 8267
spec 8245 122 8268
mp 2529 8269 2535
mp 2245 8270 3024
mp 8206 8235 8271
mp 8180 8201 8272
mp 8173 8176 8273
mp 322 1288 8274
* 1 8166
+ 8276 137
* 8277 289
+ 8278 5
= 8168 8279
spec 8138 8277 1288
s 667
* 8282 8134
+ 235 8283
* 1 8134
+ 8285 235
* 8286 318
+ 8287 17
= 8284 8288
* 2563 1
s 8290
* 2562 709
+ 8292 5
* 8291 8293
+ 709 8294
* 1 8293
+ 8296 709
* 8297 2563
+ 8298 5
= 8295 8299
all 8300
* 2690 1
s 8302
* 2689 17
+ 8304 5
* 8303 8305
+ 17 8306
* 1 8305
+ 8308 17
* 8309 2690
+ 8310 5
= 8307 8311
all 8312
all 8313
spec 665 288 1288
spec 8314 137 8315
spec 8301 5 8316
spec 8289 1 8317
mp 8280 8281 8318
intro 8319
mp 8140 8275 8320
intro 8321
mp 8143 1288 8322
* 711 1
= 8324 8148
imp 8325 89
all 8326
imp 8327 89
* 2734 1
= 8329 5
imp 8330 89
all 8331
imp 8332 89
+ 411 5
= 8334 2740
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 2738 8339
imp 8340 89
imp 8333 8341
imp 2747 8342
+ 8292 122
* 8084 8344
= 179 6770
imp 8346 89
all 8347
imp 8348 89
+ 6775 17
= 432 8350
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
imp 8349 8355
imp 8356 89
* 6770 1
= 8358 5
imp 8359 89
all 8360
imp 8361 89
+ 432 5
= 8363 8350
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8349 8368
imp 8369 89
imp 8362 8370
imp 8357 8371
all 8372
* 6015 1
= 8374 5
imp 8375 89
all 8376
imp 8377 89
+ 1033 5
= 8379 6021
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 6019 8384
imp 8385 89
imp 8378 8386
imp 6028 8387
all 8388
all 8389
= 1086 324
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 322 8395
imp 8396 89
+ 1086 5
= 8398 324
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 322 8403
imp 8404 89
imp 671 8405
imp 8397 8406
all 8407
all 8408
all 8409
spec 685 709 1288
spec 8410 235 8411
spec 8390 5 8412
spec 8373 1 8413
spec 8343 8345 8414
mp 725 8415 1288
= 8324 8145
imp 8417 89
all 8418
imp 8419 89
* 4190 137
s 8421
= 8329 8422
imp 8423 89
all 8424
imp 8425 89
* 8422 5
= 8329 8427
imp 8428 89
all 8429
imp 8430 89
imp 8426 8431
= 8358 17
imp 8433 89
all 8434
imp 8435 89
= 8358 69
imp 8437 89
all 8438
imp 8439 89
imp 8436 8440
all 8441
spec 520 6638 1288
spec 8442 8084 8443
spec 8432 8344 8444
= 7 709
imp 8446 89
all 8447
imp 8448 89
* 6 716
s 8450
* 8451 1
= 8452 8422
imp 8453 89
all 8454
imp 8455 89
imp 8449 8456
spec 8457 5 1288
mp 708 8458 1288
mp 8420 8445 8459
mp 8328 8416 8460
intro 8461
intro 8462
gen 8463
gen 8464
mp 8160 8323 8465
intro 8466
mp 8163 8169 8467
intro 8468
mp 8130 1288 8469
intro 8470
gen 8471
mp 8092 8113 8472
intro 8473
dne 8474
intro 8475
intro 8476
intro 8477
gen 8478
gen 8479
gen 8480
gen 8481
mp 749 8081 8482
intro 8483
mp 322 1288 1288
intro 8485
intro 8486
mp 330 1288 8487
intro 8488
dne 8489
mp 322 1288 8490
mp 328 1288 1288
intro 8492
intro 8493
mp 330 1288 8494
intro 8495
dne 8496
+ 709 17
= 8498 4970
imp 8499 89
all 8500
imp 8501 89
= 8290 17
imp 8503 89
all 8504
+ 716 122
+ 2695 137
= 8506 8507
imp 8508 89
all 8509
imp 8510 89
* 8 2563
+ 8512 122
= 8498 8513
spec 8509 8 1288
* 18 2690
+ 8516 137
= 1379 8517
* 5 2563
+ 8519 122
= 1 716
refl 709
law 8522
subst 8521 709 8520 1288 8523
* 17 2690
+ 8525 137
+ 8526 1
= 8527 8517
* 2690 5
= 1 8529
refl 8290
law 8531
subst 8530 8290 17 1288 8532
subst 1171 17 8290 8533 2996
+ 8526 8529
= 8535 1
* 137 235
* 1 8537
* 1 235
* 5 8537
* 5 235
+ 8541 122
+ 8540 8542
+ 5 8543
+ 8539 8544
+ 8538 8545
+ 1 8546
= 1 8517
= 8517 1
+ 8540 8541
+ 5 8550
+ 8539 8551
+ 8538 8552
+ 1 8553
+ 8554 122
* 235 709
* 5 8556
* 5 709
* 17 8556
* 17 709
+ 8559 8560
+ 17 8561
+ 8558 8562
+ 8557 8563
+ 5 8564
+ 8565 137
= 8566 1
+ 8553 122
+ 1 8568
+ 8564 137
+ 5 8570
= 8571 8
= 8570 1
+ 8552 122
+ 8538 8574
+ 8563 137
+ 8557 8576
+ 8557 1
= 8577 8578
= 8576 1
+ 8551 122
+ 8539 8581
+ 8562 137
+ 8558 8583
+ 8558 1
= 8584 8585
= 8583 1
+ 8550 122
+ 5 8588
+ 8561 137
+ 17 8590
= 8591 25
+ 8561 1
+ 8560 1
+ 8559 8594
= 8593 8595
* 709 716
* 122 8597
+ 8598 5
+ 8599 1
+ 8598 8
= 8600 8601
all 8602
spec 23 8540 1288
spec 8603 8541 8604
spec 8596 122 8605
refl 8589
law 8607
subst 8592 8588 8543 8606 8608
+ 8562 1
+ 17 8593
= 8610 8611
+ 122 8
= 169 8613
all 8614
spec 23 5 1288
spec 8615 8550 8616
spec 8612 122 8617
subst 8587 8589 8544 8609 8618
refl 8582
law 8620
subst 8586 8581 8544 8619 8621
+ 8563 1
+ 8558 8610
= 8623 8624
* 17 716
+ 8626 5
+ 8627 1
+ 8626 8
= 8628 8629
all 8630
spec 23 8539 1288
spec 8631 8551 8632
spec 8625 122 8633
subst 8580 8582 8545 8622 8634
refl 8575
law 8636
subst 8579 8574 8545 8635 8637
+ 8564 1
+ 8557 8623
= 8639 8640
* 17 8597
+ 8642 5
+ 8643 1
+ 8642 8
= 8644 8645
all 8646
spec 23 8538 1288
spec 8647 8552 8648
spec 8641 122 8649
subst 8573 8575 8546 8638 8650
refl 8569
law 8652
subst 8572 8568 8546 8651 8653
+ 8565 1
+ 5 8639
= 8655 8656
spec 23 1 1288
spec 22 8553 8658
spec 8657 122 8659
subst 8567 8569 8547 8654 8660
= 8517 1381
= 8516 1
+ 8537 235
+ 51 8664
* 13 8665
+ 5 17
+ 8556 709
+ 51 8668
* 8667 8669
= 8670 1
+ 8538 8539
+ 1 8672
+ 8673 8551
+ 8557 8558
+ 5 8675
+ 8676 8562
= 8677 1
+ 8672 8551
+ 1 8679
+ 8675 8562
+ 5 8681
= 8682 8
+ 8675 1
+ 8557 8585
= 8684 8685
spec 8647 8539 8648
spec 8686 8551 8687
refl 8680
law 8689
subst 8683 8679 8553 8688 8690
+ 8676 1
+ 5 8684
= 8692 8693
spec 22 8672 8658
spec 8694 8551 8695
subst 8678 8680 8554 8691 8696
* 1 8665
* 5 8665
+ 8698 8699
* 5 8669
* 17 8669
+ 8701 8702
= 8703 1
+ 8673 8699
+ 8676 8702
= 8706 8692
= 8702 1
* 5 51
* 5 8664
+ 8709 8710
* 17 51
* 17 8668
+ 8712 8713
= 8714 1
+ 5 8710
+ 17 8713
= 8717 25
+ 8556 1
* 17 8719
+ 8559 70
= 8720 8721
* 122 8
+ 158 509
= 8723 8724
all 8725
spec 74 5 1288
spec 8726 8537 8727
spec 8722 235 8728
refl 8716
law 8730
subst 8718 8710 8550 8729 8731
+ 1 8713
= 8714 8733
spec 53 5 1288
refl 8711
law 8736
subst 8734 8709 5 8735 8737
subst 8715 8716 8551 8732 8738
* 17 351
+ 8712 70
= 8740 8741
spec 8726 51 8727
spec 8742 8664 8743
subst 8708 8711 8551 8739 8744
refl 8705
law 8746
subst 8707 8699 8551 8745 8747
+ 1 8702
= 8703 8749
= 8701 1
* 1 8664
+ 52 8752
* 5 8668
+ 8709 8754
= 8755 1
+ 1 8752
+ 5 8754
= 8758 8
* 5 8719
+ 8557 59
= 8760 8761
spec 74 1 1288
spec 73 8537 8763
spec 8762 235 8764
refl 8757
law 8766
subst 8759 8752 8672 8765 8767
+ 1 8754
= 8755 8769
spec 53 1 1288
refl 8753
law 8772
subst 8770 52 1 8771 8773
subst 8756 8757 8673 8768 8774
* 5 351
+ 8709 59
= 8776 8777
spec 73 51 8763
spec 8778 8664 8779
subst 8751 8753 8673 8775 8780
refl 8700
law 8782
subst 8750 8698 8673 8781 8783
subst 8704 8705 8674 8748 8784
* 8667 1
+ 59 70
= 8786 8787
spec 80 1 1288
spec 79 5 8789
spec 8788 8665 8790
subst 8671 8700 8674 8785 8791
subst 8671 8674 8554 8697 8792
* 13 2563
* 8667 2690
= 8795 8786
= 2690 1
+ 8664 51
+ 8668 51
= 8799 1
+ 51 235
+ 8537 8801
+ 8556 351
+ 51 8719
= 8803 8804
+ 8597 8
+ 8597 1
+ 5 8807
= 8806 8808
all 8809
spec 34 8537 1288
spec 8810 51 8811
spec 8805 235 8812
+ 235 51
+ 8537 8814
+ 709 51
+ 8556 8816
= 8817 8719
+ 1 709
= 1061 8819
spec 15 235 1288
spec 8820 51 8821
refl 8815
law 8823
subst 8818 8814 8801 8822 8824
+ 8668 1
+ 8556 1061
= 8826 8827
+ 8597 5
+ 8829 1
= 8830 8806
all 8831
spec 23 8537 1288
spec 8832 235 8833
spec 8828 51 8834
subst 8800 8815 8802 8825 8835
subst 8800 8802 8665 8813 8836
s 8664
= 1 8799
+ 8664 0
s 8840
+ 8668 0
s 8842
= 8843 203
add0 8664
law 8845
refl 8841
law 8847
subst 8844 8840 8664 8846 8848
addS 8664 0
law 8850
subst 8800 8841 8838 8849 8851
refl 8798
law 8853
subst 8839 8798 8838 8852 8854
= 2690 203
= 2689 1
+ 51 137
* 8858 235
* 8801 709
= 8860 1
+ 235 8537
spec 8820 8537 8821
+ 8211 8537
* 51 709
+ 8865 8556
+ 1 8556
= 8866 8867
spec 56 235 1288
refl 8864
law 8870
subst 8868 8211 235 8869 8871
* 8801 1
* 235 1
+ 55 8874
= 8873 8875
* 1270 1
+ 55 59
= 8877 8878
all 8879
spec 80 51 1288
spec 8880 137 8881
spec 8876 235 8882
subst 8861 8864 8862 8872 8883
subst 8861 8862 8664 8863 8884
* 1 709
= 2689 8886
= 236 1
+ 137 51
+ 1 235
= 1028 8890
spec 15 137 1288
spec 8891 51 8892
= 1 8814
= 8814 1
+ 137 0
s 8896
+ 235 0
s 8898
= 8899 203
add0 137
law 8901
refl 8897
law 8903
subst 8900 8896 137 8902 8904
addS 137 0
law 8906
subst 8895 8897 233 8905 8907
refl 8889
law 8909
subst 8894 8889 233 8908 8910
subst 8888 8889 8858 8893 8911
refl 2562
law 8913
subst 8887 233 8858 8912 8914
subst 8857 8859 8664 8885 8915
refl 2563
law 8917
subst 8856 2562 8664 8916 8918
subst 8797 8838 8798 8855 8919
subst 8797 8798 8665 8837 8920
refl 8794
law 8922
subst 8796 2563 8665 8921 8923
= 8516 2695
spec 8063 1 8064
refl 8512
law 8927
subst 8925 8 13 8926 8928
subst 8663 8794 8666 8924 8929
subst 8663 8666 8554 8793 8930
refl 8513
law 8932
subst 8662 8512 8554 8931 8933
subst 8549 8555 8547 8661 8934
subst 8548 8513 8547 8935 8933
+ 8544 8673
+ 8560 137
+ 8559 8938
+ 17 8939
+ 8940 8676
= 8941 1
+ 8539 8543
+ 8538 8943
+ 1 8944
+ 5 8945
+ 8558 8939
+ 8557 8947
+ 5 8948
+ 17 8949
= 8950 1
+ 5 8944
+ 1 8952
+ 17 8948
+ 5 8954
= 8955 8
= 8954 1
+ 5 8943
+ 8538 8958
+ 17 8947
+ 8557 8960
= 8961 8578
+ 17 8585
+ 8558 25
= 8963 8964
+ 5 123
= 8613 8966
all 8967
spec 34 5 1288
spec 8968 8539 8969
spec 8965 8543 8970
refl 8959
law 8972
subst 8962 8958 8545 8971 8973
+ 17 8578
+ 8557 25
= 8975 8976
spec 8968 8538 8969
spec 8977 8943 8978
subst 8957 8959 8546 8974 8979
refl 8953
law 8981
subst 8956 8952 8546 8980 8982
spec 8968 1 8969
spec 32 8944 8984
subst 8951 8953 8547 8983 8985
+ 8543 8673
+ 5 8987
+ 8939 8676
+ 17 8989
= 8990 25
= 8989 1
+ 8539 8542
+ 8538 8993
+ 1 8994
+ 8540 8995
+ 8558 8938
+ 8557 8997
+ 5 8998
+ 8559 8999
= 9000 1
+ 8540 8994
+ 1 9002
+ 8559 8998
+ 5 9004
= 9005 8
= 9004 1
+ 8540 8993
+ 8538 9008
+ 8559 8997
+ 8557 9010
= 9011 8578
+ 8559 8585
+ 8559 1
+ 8558 9014
= 9013 9015
+ 8598 1
+ 5 9017
= 8601 9018
all 9019
spec 34 8540 1288
spec 9020 8539 9021
spec 9016 8542 9022
refl 9009
law 9024
subst 9012 9008 8943 9023 9025
+ 8559 8578
+ 8557 9014
= 9027 9028
spec 9020 8538 9021
spec 9029 8993 9030
subst 9007 9009 8944 9026 9031
refl 9003
law 9033
subst 9006 9002 8944 9032 9034
+ 8559 8
+ 5 9014
= 9036 9037
spec 9020 1 9021
spec 9038 8994 9039
subst 9001 9003 8945 9035 9040
+ 8542 8673
+ 8540 9042
+ 8938 8676
+ 8559 9044
= 9045 9014
= 9044 1
+ 8539 122
+ 8538 9048
+ 1 9049
+ 8541 9050
+ 8558 137
+ 8557 9052
+ 5 9053
+ 8560 9054
= 9055 1
+ 8541 9049
+ 1 9057
+ 8560 9053
+ 5 9059
= 9060 8
= 9059 1
+ 8541 9048
+ 8538 9063
+ 8560 9052
+ 8557 9065
= 9066 8578
+ 8560 8585
+ 8558 8594
= 9068 9069
* 122 716
+ 9071 8
+ 9071 1
+ 5 9073
= 9072 9074
all 9075
spec 34 8541 1288
spec 9076 8539 9077
spec 9070 122 9078
refl 9064
law 9080
subst 9067 9063 8993 9079 9081
+ 8560 8578
+ 8557 8594
= 9083 9084
spec 9076 8538 9077
spec 9085 9048 9086
subst 9062 9064 8994 9082 9087
refl 9058
law 9089
subst 9061 9057 8994 9088 9090
+ 8560 8
+ 5 8594
= 9092 9093
spec 9076 1 9077
spec 9094 9049 9095
subst 9056 9058 8995 9091 9096
+ 122 8673
+ 8541 9098
+ 137 8676
+ 8560 9100
= 9101 8594
= 9100 1
+ 122 8672
+ 1 9104
+ 137 8675
+ 5 9106
= 9107 8
= 9106 1
+ 122 8539
+ 8538 9110
+ 137 8558
+ 8557 9112
= 9113 8578
= 138 1381
spec 15 122 1288
spec 9115 8539 9116
refl 9111
law 9118
subst 9114 9110 9048 9117 9119
+ 137 8578
+ 8557 138
= 9121 9122
+ 235 8
+ 5 1028
= 9124 9125
all 9126
spec 34 122 1288
spec 9127 8538 9128
spec 9123 8539 9129
subst 9109 9111 9049 9120 9130
refl 9105
law 9132
subst 9108 9104 9049 9131 9133
+ 137 8
+ 5 138
= 9135 9136
spec 9127 1 9128
spec 9137 8672 9138
subst 9103 9105 9050 9134 9139
refl 9099
law 9141
subst 9102 9098 9050 9140 9142
+ 8938 1
+ 8560 138
= 9144 9145
+ 9071 5
+ 9147 1
= 9148 9072
all 9149
spec 23 8541 1288
spec 9150 122 9151
spec 9146 8673 9152
subst 9047 9099 9051 9143 9153
subst 9047 9051 8995 9097 9154
refl 9043
law 9156
subst 9046 9042 8995 9155 9157
+ 8939 1
+ 8559 9144
= 9159 9160
spec 8603 8542 8604
spec 9161 8673 9162
subst 8992 9043 8996 9158 9163
subst 8992 8996 8945 9041 9164
refl 8988
law 9166
subst 8991 8987 8945 9165 9167
+ 8940 1
+ 17 9159
= 9169 9170
spec 8615 8543 8616
spec 9171 8673 9172
subst 8942 8988 8946 9168 9173
subst 8942 8946 8547 8986 9174
+ 8544 8290
+ 8940 8529
= 9177 9169
= 8529 1
* 8665 1
* 8669 5
= 9181 1
* 8664 1
+ 55 9183
* 8668 5
+ 380 9185
= 9186 1
+ 1 9183
+ 5 9185
= 9189 8
= 9185 1
* 8537 1
+ 9192 8874
* 8556 5
* 709 5
+ 9194 9195
= 9196 1
+ 8538 8874
+ 8557 9195
= 9199 8578
* 709 1
= 9201 8886
spec 66 235 1288
spec 9202 1 9203
refl 9198
law 9205
subst 9200 8874 8539 9204 9206
+ 1 9195
= 9196 9208
= 9194 1
* 137 8539
* 235 8558
= 9212 1
* 1 137
* 9214 235
* 8541 1
* 5 8874
= 9216 9217
spec 86 1 1288
spec 85 137 9219
spec 9218 235 9220
* 137 1
* 9222 235
* 235 5
* 9224 709
= 9225 8886
= 8874 8539
spec 66 137 1288
spec 9227 1 9228
refl 9223
law 9230
subst 9226 9222 9214 9229 9231
= 1 9225
* 9224 1
* 235 59
= 9234 9235
* 9195 1
* 709 59
= 9237 9238
all 9239
spec 86 137 1288
spec 9240 1 9241
spec 9236 235 9242
subst 9233 9223 9211 9243 9231
subst 9213 9223 9215 9232 9244
subst 9213 9215 8538 9221 9245
* 137 8874
* 235 9195
= 9248 8874
refl 9247
law 9250
subst 9249 8874 8539 9204 9251
* 8556 1
* 235 9201
= 9253 9254
spec 9240 235 9241
spec 9255 1 9256
subst 9210 9247 9211 9252 9257
subst 9210 9211 8538 9246 9258
refl 9193
law 9260
subst 9209 9192 8538 9259 9261
subst 9197 9198 8672 9207 9262
* 8668 1
+ 9253 9201
= 9264 9265
* 8829 1
* 8597 1
+ 9268 59
= 9267 9269
all 9270
spec 80 8537 1288
spec 9271 235 9272
spec 9266 1 9273
subst 9191 9193 8672 9263 9274
refl 9188
law 9276
subst 9190 9183 8672 9275 9277
+ 1 9185
= 9186 9279
spec 56 1 1288
refl 9184
law 9282
subst 9280 55 1 9281 9283
subst 9187 9188 8673 9278 9284
* 8669 1
+ 55 9264
= 9286 9287
spec 8880 8664 8881
spec 9288 1 9289
subst 9182 9184 8673 9285 9290
= 8529 64
subst 9292 2563 8665 8921 8532
subst 9179 9180 8673 9291 9293
refl 9176
law 9295
subst 9178 8290 8673 9294 9296
+ 1 8529
= 8535 9298
= 8526 1
= 8526 1381
= 8525 1
= 8525 70
refl 8519
law 9304
subst 9303 2563 8665 8921 9305
subst 9302 8699 8551 8745 9306
refl 8520
law 9308
subst 9301 8519 8551 9307 9309
subst 9300 8581 8544 8619 9310
+ 8520 8290
refl 9312
law 9313
subst 9299 8520 8544 9311 9314
subst 8536 9176 8937 9297 9315
subst 8536 8937 8547 9175 9316
subst 8536 8547 8513 8936 9317
subst 8528 8290 17 8534 9318
subst 8518 8520 709 8524 9319
mp 8514 8515 9320
intro 9321
mp 8511 1288 9322
intro 9323
gen 9324
mp 8505 1288 9325
intro 9326
dne 9327
mp 8502 1288 9328
intro 9329
gen 9330
mp 327 8497 9331
intro 9332
dne 9333
mp 676 8491 9334
intro 9335
intro 9336
intro 9337
gen 9338
gen 9339
gen 9340
gen 9341
gen 9342
mp 686 8484 9343
intro 9344
* 137 122
+ 9346 17
* 788 9347
+ 122 9348
= 9349 1
* 5 122
* 1 9351
* 17 122
* 1 9353
* 122 122
* 17 9355
* 1 9356
+ 17 9353
+ 5 9358
+ 9357 9359
+ 9354 9360
+ 9352 9361
+ 64 9362
* 5 9347
+ 9364 122
* 9365 233
+ 9366 17
= 1 9367
= 9367 1
+ 9357 9358
+ 9354 9370
+ 9352 9371
+ 64 9372
+ 9373 5
* 5 17
* 17 137
* 5 9376
* 122 137
* 5 9378
* 137 137
* 122 9380
* 5 9381
+ 122 9378
+ 9382 9383
+ 9379 9384
+ 9377 9385
+ 9375 9386
+ 9387 17
= 9388 1
+ 9372 5
+ 64 9390
+ 9386 17
+ 9375 9392
+ 9375 1
= 9393 9394
= 9392 1
+ 9371 5
+ 9352 9397
+ 9385 17
+ 9377 9399
+ 9377 1
= 9400 9401
= 9399 1
+ 9370 5
+ 9354 9404
+ 9384 17
+ 9379 9406
+ 9379 1
= 9407 9408
= 9406 1
+ 9358 5
+ 9357 9411
+ 9383 17
+ 9382 9413
+ 9382 1
= 9414 9415
= 9413 1
+ 5 9353
+ 17 9418
+ 122 25
+ 17 123
= 9420 9421
all 9137
spec 34 17 1288
spec 9423 5 9424
spec 9422 9353 9425
+ 9353 5
+ 17 9427
+ 9378 17
+ 122 9429
= 9430 123
+ 9378 1
+ 1 9378
= 9432 9433
spec 15 9353 1288
spec 9434 5 9435
refl 9428
law 9437
subst 9431 9427 9418 9436 9438
+ 9383 1
+ 122 9432
= 9440 9441
+ 3699 1
= 9443 9135
all 9444
spec 23 17 1288
spec 9445 9353 9446
spec 9442 5 9447
subst 9417 9428 9419 9439 9448
subst 9417 9419 9359 9426 9449
refl 9412
law 9451
subst 9416 9411 9359 9450 9452
+ 9384 1
+ 9382 9440
= 9454 9455
* 235 235
* 137 9457
* 17 9458
+ 9459 5
+ 9460 1
+ 9459 8
= 9461 9462
all 9463
spec 23 9357 1288
spec 9464 9358 9465
spec 9456 5 9466
subst 9410 9412 9360 9453 9467
refl 9405
law 9469
subst 9409 9404 9360 9468 9470
+ 9385 1
+ 9379 9454
= 9472 9473
* 17 8537
+ 9475 5
+ 9476 1
+ 9475 8
= 9477 9478
all 9479
spec 23 9354 1288
spec 9480 9370 9481
spec 9474 5 9482
subst 9403 9405 9361 9471 9483
refl 9398
law 9485
subst 9402 9397 9361 9484 9486
+ 9386 1
+ 9377 9472
= 9488 9489
* 122 235
* 17 9491
+ 9492 5
+ 9493 1
+ 9492 8
= 9494 9495
all 9496
spec 23 9352 1288
spec 9497 9371 9498
spec 9490 5 9499
subst 9396 9398 9362 9487 9500
refl 9391
law 9502
subst 9395 9390 9362 9501 9503
+ 9387 1
+ 9375 9488
= 9505 9506
+ 9427 1
+ 9353 8
= 9508 9509
all 9510
spec 23 64 1288
spec 9511 9372 9512
spec 9507 5 9513
subst 9389 9391 9363 9504 9514
= 9367 42
= 9366 1
+ 9354 17
+ 64 9518
* 9519 1376
+ 9379 122
+ 9375 9521
* 9522 8858
= 9523 1
+ 64 9352
+ 9525 9371
+ 9375 9377
+ 9527 1
+ 9375 9401
= 9528 9529
spec 9511 9352 9512
spec 9530 9371 9531
* 64 1376
* 9518 1376
+ 9533 9534
* 9375 8858
* 9521 8858
+ 9536 9537
= 9538 1
+ 9525 9534
+ 9527 9537
= 9541 9528
= 9537 1
+ 9354 9357
+ 9544 9358
+ 9379 9382
+ 9546 1
+ 9379 9415
= 9547 9548
spec 9480 9357 9481
spec 9549 9358 9550
* 9354 1376
* 17 1376
+ 9552 9553
* 9379 8858
* 122 8858
+ 9555 9556
= 9557 1
+ 9544 9553
+ 9546 9556
= 9560 9547
= 9556 1
+ 8712 9353
* 122 51
+ 9564 9378
= 9565 9433
spec 53 17 1288
refl 9563
law 9568
subst 9566 8712 17 9567 9569
* 122 351
+ 9564 509
= 9571 9572
* 137 8
+ 3394 9222
= 9574 9575
all 9576
spec 74 17 1288
spec 9577 51 9578
spec 9573 122 9579
subst 9562 9563 9358 9570 9580
refl 9559
law 9582
subst 9561 9553 9358 9581 9583
+ 1 9556
= 9557 9585
= 9555 1
* 9354 51
* 9354 122
+ 9588 9589
* 9379 51
* 9379 137
+ 9591 9592
= 9593 1
+ 9354 9589
+ 9379 9592
= 9596 9408
= 9592 1
* 9353 122
* 1 9599
* 9378 137
* 5 9601
= 9602 59
* 9378 1
* 122 9222
= 9604 9605
* 3394 1
* 137 59
= 9607 9608
all 9609
spec 86 17 1288
spec 9610 122 9611
spec 9606 122 9612
refl 9600
law 9614
subst 9603 9599 9356 9613 9615
* 9379 1
* 5 9604
= 9617 9618
spec 85 9353 9219
spec 9619 122 9620
subst 9598 9600 9357 9616 9621
refl 9595
law 9623
subst 9597 9589 9357 9622 9624
+ 1 9592
= 9593 9626
spec 53 9354 1288
refl 9590
law 9629
subst 9627 9588 9354 9628 9630
subst 9594 9595 9544 9625 9631
* 9379 351
+ 9591 9617
= 9633 9634
* 9475 8
* 9475 5
* 9475 1
+ 9637 9638
= 9636 9639
all 9640
spec 74 9354 1288
spec 9641 51 9642
spec 9635 122 9643
subst 9587 9590 9544 9632 9644
refl 9554
law 9646
subst 9586 9552 9544 9645 9647
subst 9558 9559 9545 9584 9648
* 9521 1
+ 9617 509
= 9650 9651
* 9476 1
+ 9638 59
= 9653 9654
all 9655
spec 80 9354 1288
spec 9656 17 9657
spec 9652 1376 9658
subst 9543 9554 9545 9649 9659
subst 9543 9545 9371 9551 9660
refl 9540
law 9662
subst 9542 9534 9371 9661 9663
+ 1 9537
= 9538 9665
= 9536 1
* 64 51
* 64 122
+ 9668 9669
* 9375 51
* 9375 137
+ 9671 9672
= 9673 1
+ 64 9669
+ 9375 9672
= 9676 9394
* 9375 1
* 5 70
= 9678 9679
spec 85 5 9219
spec 9680 122 9681
refl 9675
law 9683
subst 9677 9669 9352 9682 9684
+ 1 9672
= 9673 9686
spec 53 64 1288
refl 9670
law 9689
subst 9687 9668 64 9688 9690
subst 9674 9675 9525 9685 9691
* 9375 351
+ 9671 9678
= 9693 9694
* 9353 8
* 9353 5
* 9353 1
+ 9697 9698
= 9696 9699
all 9700
spec 74 64 1288
spec 9701 51 9702
spec 9695 122 9703
subst 9667 9670 9525 9692 9704
refl 9535
law 9706
subst 9666 9533 9525 9705 9707
subst 9539 9540 9526 9664 9708
* 9522 1
+ 9678 9650
= 9710 9711
* 9427 1
+ 9698 59
= 9713 9714
all 9715
spec 80 64 1288
spec 9716 9518 9717
spec 9712 1376 9718
subst 9524 9535 9526 9709 9719
subst 9524 9526 9373 9532 9720
* 9519 256
* 9522 233
= 9723 9710
= 233 1
+ 122 51
spec 9115 51 9116
= 1 8889
= 8889 1
+ 122 0
s 9730
= 8897 203
add0 122
law 9733
refl 9731
law 9735
subst 9732 9730 122 9734 9736
addS 122 0
law 9738
subst 9729 9731 256 9737 9739
refl 9726
law 9741
subst 9728 9726 256 9740 9742
subst 9725 9726 1376 9727 9743
refl 9722
law 9745
subst 9724 256 1376 9744 9746
* 1 233
= 9366 9748
= 9365 1
+ 64 9354
+ 9751 17
+ 9375 9379
+ 9753 1
+ 9375 9408
= 9754 9755
spec 9511 9354 9512
spec 9756 17 9757
= 9365 1379
= 9364 1
* 1 9418
* 5 25
+ 9375 59
= 9762 9763
spec 73 5 8763
spec 9764 9353 9765
= 9364 59
= 9347 1
= 9347 42
= 9222 9214
spec 66 122 1288
spec 9770 17 9771
refl 655
law 9773
subst 9769 565 9353 9772 9774
subst 9768 9427 9418 9436 9775
refl 658
law 9777
subst 9767 655 9418 9776 9778
subst 9760 9761 9751 9766 9779
refl 659
law 9781
subst 9759 658 9751 9780 9782
subst 9750 9752 9519 9758 9783
refl 660
law 9785
subst 9749 659 9519 9784 9786
subst 9517 9722 9520 9747 9787
subst 9517 9520 9373 9721 9788
refl 661
law 9790
subst 9516 660 9373 9789 9791
subst 9369 9374 9363 9515 9792
subst 9368 661 9363 9793 9791
+ 9357 9418
+ 9354 9795
+ 9352 9796
+ 64 9797
+ 17 9798
+ 17 9378
+ 9382 9800
+ 9379 9801
+ 9377 9802
+ 9375 9803
+ 122 9804
= 9805 1
+ 17 9797
+ 64 9807
+ 122 9803
+ 9375 9809
= 9810 9394
= 9809 1
+ 17 9796
+ 9352 9813
+ 122 9802
+ 9377 9815
= 9816 9401
= 9815 1
+ 17 9795
+ 9354 9819
+ 122 9801
+ 9379 9821
= 9822 9408
= 9821 1
+ 9357 9419
+ 122 9800
+ 9382 9826
= 9827 9415
refl 9825
law 9829
subst 9828 9419 9359 9426 9830
+ 122 9415
+ 9382 123
= 9832 9833
spec 9423 9357 9424
spec 9834 9418 9835
subst 9824 9825 9360 9831 9836
refl 9820
law 9838
subst 9823 9819 9360 9837 9839
+ 122 9408
+ 9379 123
= 9841 9842
spec 9423 9354 9424
spec 9843 9795 9844
subst 9818 9820 9361 9840 9845
refl 9814
law 9847
subst 9817 9813 9361 9846 9848
+ 122 9401
+ 9377 123
= 9850 9851
spec 9423 9352 9424
spec 9852 9796 9853
subst 9812 9814 9362 9849 9854
refl 9808
law 9856
subst 9811 9807 9362 9855 9857
+ 122 9394
+ 9375 123
= 9859 9860
spec 9423 64 9424
spec 9861 9797 9862
subst 9806 9808 9363 9858 9863
= 9349 123
= 9348 1
* 1 122
+ 1 9867
+ 51 9868
* 9869 9418
* 5 137
+ 5 9871
+ 51 9872
* 9873 9800
= 9874 1
+ 9352 9544
+ 64 9876
+ 9418 9877
+ 9377 9546
+ 9375 9879
+ 9800 9880
= 9881 1
+ 9357 9353
+ 9354 9883
+ 9352 9884
+ 64 9885
+ 5 9886
+ 9382 9378
+ 9379 9888
+ 9377 9889
+ 9375 9890
+ 17 9891
= 9892 1
+ 5 9885
+ 64 9894
+ 17 9890
+ 9375 9896
= 9897 9394
= 9896 1
+ 5 9884
+ 9352 9900
+ 17 9889
+ 9377 9902
= 9903 9401
= 9902 1
+ 5 9883
+ 9354 9906
+ 17 9888
+ 9379 9908
= 9909 9408
+ 17 9415
+ 9382 25
= 9911 9912
spec 8968 9357 8969
spec 9913 9353 9914
refl 9907
law 9916
subst 9910 9906 9795 9915 9917
+ 17 9408
+ 9379 25
= 9919 9920
spec 8968 9354 8969
spec 9921 9883 9922
subst 9905 9907 9796 9918 9923
refl 9901
law 9925
subst 9904 9900 9796 9924 9926
+ 17 9401
+ 9377 25
= 9928 9929
spec 8968 9352 8969
spec 9930 9884 9931
subst 9899 9901 9797 9927 9932
refl 9895
law 9934
subst 9898 9894 9797 9933 9935
+ 17 9394
+ 9375 25
= 9937 9938
spec 8968 64 8969
spec 9939 9885 9940
subst 9893 9895 9798 9936 9941
+ 9353 9877
+ 5 9943
+ 9378 9880
+ 17 9945
= 9946 25
= 9945 1
+ 9353 9876
+ 64 9949
+ 9378 9879
+ 9375 9951
= 9952 9394
= 9951 1
+ 9353 9544
+ 9352 9955
+ 9378 9546
+ 9377 9957
= 9958 9401
= 9957 1
+ 9353 9357
+ 9354 9961
+ 9378 9382
+ 9379 9963
= 9964 9408
spec 9434 9357 9435
refl 9962
law 9967
subst 9965 9961 9883 9966 9968
+ 9378 9408
+ 9379 9432
= 9970 9971
+ 8537 8
+ 8537 1
+ 5 9974
= 9973 9975
all 9976
spec 34 9353 1288
spec 9977 9354 9978
spec 9972 9357 9979
subst 9960 9962 9884 9969 9980
refl 9956
law 9982
subst 9959 9955 9884 9981 9983
+ 9378 9401
+ 9377 9432
= 9985 9986
spec 9977 9352 9978
spec 9987 9544 9988
subst 9954 9956 9885 9984 9989
refl 9950
law 9991
subst 9953 9949 9885 9990 9992
+ 9378 9394
+ 9375 9432
= 9994 9995
spec 9977 64 9978
spec 9996 9876 9997
subst 9948 9950 9886 9993 9998
refl 9944
law 10000
subst 9947 9943 9886 9999 10001
+ 9800 1
+ 17 9432
= 10003 10004
spec 8615 9353 8616
spec 10005 9877 10006
subst 9882 9944 9887 10002 10007
subst 9882 9887 9798 9942 10008
* 51 9418
* 9868 9418
+ 10010 10011
* 51 9800
* 9872 9800
+ 10013 10014
= 10015 1
+ 9418 10011
+ 9800 10014
= 10018 10003
= 10014 1
+ 9352 9357
+ 9751 10021
+ 9377 9382
+ 9753 10023
= 10024 1
+ 9354 10021
+ 64 10026
+ 9379 10023
+ 9375 10028
= 10029 9394
+ 9379 9401
+ 9377 9408
= 10031 10032
+ 9475 1
+ 5 10034
= 9478 10035
all 10036
spec 34 9354 1288
spec 10037 9352 10038
spec 10033 9357 10039
refl 10027
law 10041
subst 10030 10026 9876 10040 10042
spec 9756 10021 9757
subst 10025 10027 9877 10043 10044
* 9867 9418
+ 9761 10046
* 5 9800
* 9871 9800
+ 10048 10049
= 10050 1
+ 9751 10046
+ 9753 10049
= 10053 9754
= 10049 1
* 9867 5
* 9867 9353
+ 10056 10057
* 9871 17
* 9871 9378
+ 10059 10060
= 10061 1
+ 9352 10057
+ 9377 10060
= 10064 9401
= 10060 1
* 122 9353
* 1 10067
* 137 9378
* 5 10069
= 10070 59
= 10069 1
* 565 122
* 9346 137
= 10074 9214
refl 10073
law 10076
subst 10075 565 9353 9772 10077
= 1 10074
* 9346 1
* 137 509
= 10080 10081
all 9236
spec 86 122 1288
spec 10083 17 10084
spec 10082 122 10085
subst 10079 10073 10067 10086 10077
subst 10072 10073 9599 10078 10087
subst 10072 9599 9356 9613 10088
refl 10068
law 10090
subst 10071 10067 9356 10089 10091
* 9871 1
* 5 9222
= 10093 10094
spec 85 122 9219
spec 10095 9353 10096
subst 10066 10068 9357 10092 10097
refl 10063
law 10099
subst 10065 10057 9357 10098 10100
+ 1 10060
= 10061 10102
= 10059 1
* 1 158
* 5 156
= 10106 59
spec 9770 5 9771
refl 10105
law 10109
subst 10107 158 9351 10108 10110
spec 10095 5 10096
subst 10104 10105 9352 10111 10112
refl 10058
law 10114
subst 10103 10056 9352 10113 10115
subst 10062 10063 10021 10101 10116
* 9871 25
+ 10059 10093
= 10118 10119
* 17 235
* 10121 8
* 10121 5
* 10121 1
+ 10123 10124
= 10122 10125
all 10126
spec 74 9867 1288
spec 10127 5 10128
spec 10120 9353 10129
subst 10055 10058 10021 10117 10130
refl 10052
law 10132
subst 10054 10046 10021 10131 10133
+ 1 10049
= 10050 10135
refl 10047
law 10137
subst 10136 9761 9751 9766 10138
subst 10051 10052 10022 10134 10139
* 9872 1
+ 59 10093
= 10141 10142
spec 79 9867 8789
spec 10143 9418 10144
subst 10020 10047 10022 10140 10145
subst 10020 10022 9877 10045 10146
refl 10017
law 10148
subst 10019 10011 9877 10147 10149
+ 1 10014
= 10015 10151
= 10013 1
* 51 9353
+ 380 10154
* 51 9378
+ 2320 10156
= 10157 1
+ 5 10154
+ 17 10156
= 10160 25
spec 56 9353 1288
refl 10159
law 10163
subst 10161 10154 9353 10162 10164
+ 1 10156
= 10157 10166
spec 56 5 1288
refl 10155
law 10169
subst 10167 380 5 10168 10170
subst 10158 10159 9418 10165 10171
* 51 25
+ 2320 55
= 10173 10174
* 51 8
+ 380 55
= 10176 10177
all 10178
spec 74 51 1288
spec 10179 5 10180
spec 10175 9353 10181
subst 10153 10155 9418 10172 10182
refl 10012
law 10184
subst 10152 10010 9418 10183 10185
subst 10016 10017 9878 10150 10186
* 9873 1
+ 55 10141
= 10188 10189
spec 8880 9868 8881
spec 10190 9418 10191
subst 9875 10012 9878 10187 10192
subst 9875 9878 9798 10009 10193
* 9869 655
* 9873 9347
= 10196 10188
refl 10195
law 10198
subst 10197 655 9418 9776 10199
* 1 9347
= 9348 10201
= 788 1
+ 9868 51
+ 9872 51
= 10205 1
+ 51 9867
+ 1 10207
+ 5 351
+ 51 8
= 10209 10210
spec 34 1 1288
spec 33 51 10212
spec 10211 9867 10213
+ 9867 51
+ 1 10215
+ 9871 51
+ 5 10217
= 10218 8
+ 9871 1
+ 1 9871
= 10220 10221
spec 15 9867 1288
spec 10222 51 10223
refl 10216
law 10225
subst 10219 10215 10207 10224 10226
+ 9872 1
+ 5 10220
= 10228 10229
spec 22 9867 8658
spec 10230 51 10231
subst 10206 10216 10208 10227 10232
subst 10206 10208 9869 10214 10233
s 9868
= 1 10205
+ 9868 0
s 10237
+ 9872 0
s 10239
= 10240 203
add0 9868
law 10242
refl 10238
law 10244
subst 10241 10237 9868 10243 10245
addS 9868 0
law 10247
subst 10206 10238 10235 10246 10248
refl 10204
law 10250
subst 10236 10204 10235 10249 10251
= 788 203
= 241 1
* 1376 1
* 8858 5
= 10256 1
+ 55 509
+ 380 3394
= 10259 1
+ 1 509
+ 5 3394
= 10262 8
spec 9770 1 9771
refl 10261
law 10265
subst 10263 509 9867 10264 10266
+ 1 3394
= 10259 10268
refl 10258
law 10270
subst 10269 55 1 9281 10271
subst 10260 10261 9868 10267 10272
* 8858 1
+ 55 9222
= 10274 10275
spec 8880 122 8881
spec 10276 1 10277
subst 10257 10258 9868 10273 10278
= 241 64
refl 261
law 10281
subst 10280 256 1376 9744 10282
subst 10254 10255 9868 10279 10283
refl 654
law 10285
subst 10253 261 9868 10284 10286
subst 10203 10235 10204 10252 10287
subst 10203 10204 9869 10234 10288
refl 656
law 10290
subst 10202 654 9869 10289 10291
subst 9866 10195 9870 10200 10292
subst 9866 9870 9798 10194 10293
refl 657
law 10295
subst 9865 656 9798 10294 10296
subst 9350 9799 9363 9864 10297
subst 9350 9363 661 9794 10298
gen 10299
gen 10300
gen 10301
gen 10302
mp 666 9345 10303
intro 10304
imp 635 8088
all 10306
imp 10307 89
all 10308
imp 10309 89
imp 214 10310
all 10311
spec 10311 1 1288
spec 102 1 1288
mp 102 10313 10314
intro 10315
imp 273 8088
all 10317
imp 10318 89
all 10319
imp 10320 89
imp 229 10321
imp 10311 10322
all 10323
= 7 0
imp 10325 89
all 10326
imp 10327 89
imp 10328 644
all 10329
imp 10330 89
all 10331
imp 10332 89
imp 107 10333
ind 10311
* 5145 1
* 289 0
s 10337
= 10336 10338
imp 10339 89
all 10340
imp 10341 89
imp 10328 10342
all 10343
spec 10331 0 1288
imp 107 196
imp 7422 10346
spec 3260 0 3261
spec 10347 1 10348
mp 10328 10349 1288
mp 107 10350 3184
mp 190 3121 10351
intro 10352
dne 10353
intro 10354
gen 10355
mp 10344 10345 10356
intro 10357
intro 10358
mp 10334 10335 10359
spec 8027 5 8028
mp 112 10361 8030
mp 229 10362 1288
mp 214 1288 10363
= 7 233
imp 10365 89
all 10366
imp 10367 89
* 2690 17
s 10369
= 8096 10370
imp 10371 89
all 10372
imp 10373 89
imp 10368 10374
all 10375
imp 10376 89
all 10377
imp 10378 89
* 596 5
= 10380 8291
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
= 123 122
imp 10387 89
all 10388
imp 10389 89
* 711 5
= 10391 8303
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 3267 10398
imp 2245 10399
imp 7534 10400
imp 3788 10401
imp 7094 1437
imp 500 10403
all 10404
* 807 5
s 8329
= 10406 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 229 10414
imp 7645 10415
imp 10405 10416
imp 3855 10417
all 10418
= 59 411
imp 10420 89
all 10421
imp 10422 89
imp 580 10423
imp 500 10424
all 10425
* 839 5
* 3720 1
s 10428
= 10427 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 229 10436
imp 591 10437
imp 10426 10438
imp 3897 10439
all 10440
all 10441
spec 612 122 1288
spec 10442 17 10443
spec 10419 17 10444
spec 10402 5 10445
mp 576 10446 1288
mp 587 10447 1288
spec 102 17 1288
mp 10390 10448 10449
mp 860 10450 1288
= 7 236
imp 10452 89
all 10453
imp 10454 89
* 4190 17
s 10456
= 8452 10457
imp 10458 89
all 10459
imp 10460 89
imp 10455 10461
all 10462
imp 10463 89
all 10464
imp 10465 89
= 7 932
imp 10467 89
all 10468
imp 10469 89
* 7776 1
* 7809 17
s 10472
= 10471 10473
imp 10474 89
all 10475
imp 10476 89
imp 10470 10477
all 10478
imp 10479 89
all 10480
imp 10481 89
* 137 10457
+ 10483 17
* 4190 10484
s 10485
= 8452 10486
imp 10487 89
all 10488
imp 10489 89
imp 10455 10490
all 10491
* 17 8291
+ 10493 1
spec 10480 10494 1288
* 839 1
= 10496 5
imp 10497 89
all 10498
imp 10499 89
s 8529
* 8145 10501
* 122 10501
+ 10503 5
* 2690 10504
s 10505
= 1 10486
* 4190 1
s 10508
* 137 10509
+ 10510 1
* 4190 10511
s 10512
* 8422 10509
= 10513 10514
* 7809 1
s 10516
* 5 10517
+ 10518 1
* 7809 10519
s 10520
* 7809 5
s 10522
* 10523 10517
= 10521 10524
all 10525
spec 623 2690 1288
spec 10526 122 10527
spec 10515 5 10528
refl 10506
law 10530
subst 10507 10506 10502 10529 10531
imp 1388 89
* 8422 10457
= 8452 10534
imp 10535 89
all 10536
imp 10537 89
* 7809 235
s 10539
= 10496 10540
imp 10541 89
all 10542
imp 10543 89
* 10540 5
= 10496 10545
imp 10546 89
all 10547
imp 10548 89
imp 10544 10549
= 8374 17
imp 10551 89
all 10552
imp 10553 89
= 8374 69
imp 10555 89
all 10556
imp 10557 89
imp 10554 10558
all 10559
* 203 709
s 10561
spec 520 10562 1288
spec 10560 8145 10563
spec 10550 10501 10564
= 7 235
imp 10566 89
all 10567
imp 10568 89
= 10471 10540
imp 10570 89
all 10571
imp 10572 89
imp 8449 10573
spec 10574 1 1288
spec 219 137 3215
spec 523 1 1288
spec 522 137 10577
mp 10455 10578 1288
mp 6969 10576 10579
mp 10533 10580 1288
mp 10569 10575 10581
mp 8456 10565 10582
mp 10538 1288 10583
intro 10584
* 7809 122
s 10586
* 10540 10587
= 10471 10588
imp 10589 89
all 10590
imp 10591 89
subst 441 1 137 1288 1808
* 932 411
s 10594
* 10595 1
= 10596 5
imp 10597 89
all 10598
imp 10599 89
* 10501 8145
= 1 10534
* 8422 1
* 1 8422
= 10603 10604
spec 66 8145 1288
spec 10605 10501 10606
refl 10502
law 10608
subst 10602 10502 10601 10607 10609
* 6814 1
= 10611 10457
imp 10612 89
all 10613
imp 10614 89
= 10596 10587
imp 10616 89
all 10617
imp 10618 89
* 10587 5
= 10596 10620
imp 10621 89
all 10622
imp 10623 89
imp 10619 10624
* 1510 432
s 10626
* 10627 1
= 10628 17
imp 10629 89
all 10630
imp 10631 89
= 10628 69
imp 10633 89
all 10634
imp 10635 89
imp 10632 10636
all 10637
spec 520 6785 1288
spec 10638 10501 10639
spec 10625 8145 10640
* 6785 17
= 10642 10501
spec 10613 17 1288
mp 10643 10644 1288
intro 10645
mp 10615 10641 10646
subst 10600 10601 10502 10610 10647
subst 10592 137 1 10593 10648
mp 10538 1288 10649
intro 10650
mp 10533 10585 10651
intro 10652
dne 10653
subst 10500 10502 10506 10532 10654
intro 10655
gen 10656
mp 10492 10495 10657
intro 10658
mp 10482 1288 10659
intro 10660
gen 10661
mp 10383 1288 10662
intro 10663
dne 10664
mp 10466 1288 10665
intro 10666
gen 10667
mp 10386 10451 10668
intro 10669
dne 10670
mp 10379 1288 10671
intro 10672
gen 10673
mp 10309 10364 10674
intro 10675
dne 10676
intro 10677
intro 10678
gen 10679
mp 10324 10360 10680
mp 10312 10316 10681
intro 10682
intro 10683
gen 10684
gen 10685
mp 653 10305 10686
intro 10687
s 158
* 17 10689
+ 10690 5
* 122 10691
s 10692
= 10693 1
* 17 17
* 5 10695
* 1 10696
* 1 17
+ 10698 9375
+ 10697 10699
+ 51 10700
s 565
* 10702 10689
= 1 10703
= 10703 1
+ 51 9375
+ 51 10698
* 10706 10707
+ 51 9353
+ 51 9351
* 10709 10710
= 10711 1
+ 10697 9375
+ 10707 10713
* 5 9356
+ 10715 9353
+ 10710 10716
= 10717 1
+ 10698 10713
+ 51 10719
+ 9351 10716
+ 51 10721
= 10722 351
+ 10715 1
+ 9351 10724
+ 9351 1
+ 10715 10726
= 10725 10727
+ 9376 8
+ 9376 1
+ 5 10730
= 10729 10731
all 10732
spec 34 10698 1288
spec 10733 10697 10734
spec 10728 9375 10735
refl 10720
law 10737
subst 10723 10719 10700 10736 10738
+ 10710 1
+ 51 10726
= 10740 10741
+ 1270 1
= 10743 10210
all 10744
spec 23 51 1288
spec 10745 10698 10746
spec 10742 10713 10747
subst 10718 10720 10701 10739 10748
* 51 10707
* 9375 10707
+ 10750 10751
* 51 10710
* 9353 10710
+ 10753 10754
= 10755 1
+ 10707 10751
+ 10710 10754
= 10758 10740
= 10754 1
+ 9375 10697
+ 9353 1
+ 1 9353
= 10762 10763
spec 15 9375 1288
spec 10764 10697 10765
* 9375 10698
+ 9671 10767
* 9353 51
* 9353 9351
+ 10769 10770
= 10771 1
+ 9375 10767
+ 9353 10770
= 10774 10762
= 10770 1
* 1 10695
* 5 10777
* 5 9355
* 17 10779
= 10780 1
* 64 10695
spec 9680 10695 9681
* 59 10695
* 69 9355
* 1 9355
= 10785 10786
= 70 10698
spec 66 5 1288
spec 10788 1 10789
refl 10784
law 10791
subst 10787 59 64 10790 10792
= 1 10785
* 158 1
* 122 59
= 10795 10796
all 10797
spec 86 5 1288
spec 10798 1 10799
spec 84 10695 10800
subst 10794 10784 10778 10801 10792
subst 10781 10784 10782 10793 10802
subst 10781 10782 10697 10783 10803
* 17 10698
* 5 10805
* 122 9351
* 17 10807
= 10808 70
= 10807 1
* 10698 17
* 9351 1
* 5 509
= 10812 10813
spec 85 17 9219
spec 10814 17 10815
* 70 17
* 158 122
= 10818 9867
= 509 9867
spec 66 17 1288
spec 10820 1 10821
refl 10817
law 10823
subst 10819 70 10698 10822 10824
= 1 10818
spec 9610 1 9611
spec 10797 17 10827
subst 10826 10817 10805 10828 10824
subst 10810 10817 10811 10825 10829
subst 10810 10811 10777 10816 10830
refl 10806
law 10832
subst 10809 10805 10777 10831 10833
* 17 509
= 9698 10835
spec 10798 17 10799
spec 10836 10698 10837
subst 10776 10806 10778 10834 10838
subst 10776 10778 10697 10804 10839
refl 10773
law 10841
subst 10775 10767 10697 10840 10842
+ 1 10770
= 10771 10844
spec 53 9375 1288
refl 10768
law 10847
subst 10845 9671 9375 10846 10848
subst 10772 10773 10761 10843 10849
* 9353 351
+ 10769 9698
= 10851 10852
* 9378 8
* 9378 5
+ 10855 9604
= 10854 10856
all 10857
spec 74 9375 1288
spec 10858 51 10859
spec 10853 10698 10860
subst 10760 10768 10761 10850 10861
subst 10760 10761 10713 10766 10862
refl 10757
law 10864
subst 10759 10751 10713 10863 10865
+ 1 10754
= 10755 10867
= 10753 1
* 51 51
* 51 10698
+ 10870 10871
* 51 9351
+ 10870 10873
= 10874 1
+ 51 10871
+ 51 10873
= 10877 351
spec 56 10698 1288
refl 10876
law 10880
subst 10878 10871 10698 10879 10881
+ 1 10873
= 10874 10883
spec 56 51 1288
refl 10872
law 10886
subst 10884 10870 51 10885 10887
subst 10875 10876 10707 10882 10888
* 51 351
+ 10870 55
= 10890 10891
spec 10179 51 10180
spec 10892 10698 10893
subst 10869 10872 10707 10889 10894
refl 10752
law 10896
subst 10868 10750 10707 10895 10897
subst 10756 10757 10714 10866 10898
* 10709 1
+ 55 9698
= 10900 10901
spec 8880 9375 8881
spec 10902 10707 10903
subst 10712 10752 10714 10899 10904
subst 10712 10714 10701 10749 10905
* 10706 614
* 10709 10689
= 10908 10900
= 10689 1
+ 10698 51
+ 1 9351
= 10726 10912
spec 15 10698 1288
spec 10913 51 10914
s 10698
+ 9351 51
= 1 10917
= 10917 1
+ 10698 0
s 10920
+ 9351 0
s 10922
= 10923 203
add0 10698
law 10925
refl 10921
law 10927
subst 10924 10920 10698 10926 10928
addS 10698 0
law 10930
subst 10919 10921 10916 10929 10931
refl 10911
law 10933
subst 10918 10911 10916 10932 10934
= 10689 203
refl 614
law 10937
subst 10936 70 10698 10822 10938
subst 10910 10916 10911 10935 10939
subst 10910 10911 10707 10915 10940
refl 10907
law 10942
subst 10909 614 10707 10941 10943
* 1 10689
= 10703 10945
= 10702 1
+ 9375 51
spec 10764 51 10765
s 9375
+ 9353 51
= 1 10951
= 10951 1
+ 9375 0
s 10954
+ 9353 0
s 10956
= 10957 203
add0 9375
law 10959
refl 10955
law 10961
subst 10958 10954 9375 10960 10962
addS 9375 0
law 10964
subst 10953 10955 10950 10963 10965
refl 10948
law 10967
subst 10952 10948 10950 10966 10968
= 10702 203
spec 10820 5 10821
refl 619
law 10972
subst 10970 69 9375 10971 10973
subst 10947 10950 10948 10969 10974
subst 10947 10948 10706 10949 10975
refl 620
law 10977
subst 10946 619 10706 10976 10978
subst 10705 10907 10708 10944 10979
subst 10705 10708 10701 10906 10980
subst 10704 620 10701 10981 10978
+ 10700 51
+ 9351 9353
+ 10715 10984
+ 10985 51
= 10986 1
+ 51 10699
+ 10697 10988
+ 10715 351
+ 51 10724
= 10990 10991
* 17 9381
+ 10993 8
+ 10993 1
+ 5 10995
= 10994 10996
all 10997
spec 34 10697 1288
spec 10998 51 10999
spec 10992 10699 11000
+ 10699 51
+ 10697 11002
+ 10984 51
+ 10715 11004
= 11005 10724
= 11004 1
+ 10698 10706
+ 9351 351
= 11009 10741
spec 10733 51 10734
spec 11010 9375 11011
+ 10698 10948
+ 9351 10951
= 11014 10726
refl 11013
law 11016
subst 11015 10948 10706 10949 11017
+ 10984 1
+ 9351 10762
= 11019 11020
+ 9376 5
+ 11022 1
= 11023 10729
all 11024
spec 23 10698 1288
spec 11025 9375 11026
spec 11021 51 11027
subst 11007 11013 11008 11018 11028
subst 11007 11008 10988 11012 11029
refl 11003
law 11031
subst 11006 11002 10988 11030 11032
+ 10985 1
+ 10715 11019
= 11034 11035
+ 10993 5
+ 11037 1
= 11038 10994
all 11039
spec 23 10697 1288
spec 11040 10699 11041
spec 11036 51 11042
subst 10987 11003 10989 11033 11043
subst 10987 10989 10701 11001 11044
s 10700
= 1 10986
+ 10700 0
s 11048
+ 10985 0
s 11050
= 11051 203
add0 10700
law 11053
refl 11049
law 11055
subst 11052 11048 10700 11054 11056
addS 10700 0
law 11058
subst 10987 11049 11046 11057 11059
refl 10983
law 11061
subst 11047 10983 11046 11060 11062
= 10693 203
= 10692 1
* 1 9375
+ 11066 5
+ 1 11067
* 17 11068
* 5 9353
+ 11070 17
+ 5 11071
* 122 11072
= 11073 1
* 17 11067
+ 70 11075
* 122 11071
+ 158 11077
= 11078 1
+ 10698 11075
+ 9351 11077
= 11081 10726
= 11077 1
* 17 11066
+ 11084 69
* 122 11070
+ 11086 565
= 11087 1
+ 10697 69
+ 10715 565
= 11090 10724
refl 11089
law 11092
subst 11091 69 9375 10971 11093
+ 1 565
= 11087 11095
= 11086 1
* 17 9375
* 1 11098
* 5 10067
= 11100 59
= 10067 1
* 9375 17
spec 10836 17 10837
* 69 17
= 10073 9867
refl 11105
law 11107
subst 11106 69 9375 10971 11108
= 1 10073
* 565 1
* 122 70
= 11111 11112
spec 9610 5 9611
spec 11113 17 11114
subst 11110 11105 11098 11115 11108
subst 11102 11105 11103 11109 11116
subst 11102 11103 10696 11104 11117
refl 11099
law 11119
subst 11101 11098 10696 11118 11120
* 10698 9375
spec 10814 9375 10815
* 70 9375
* 158 9353
= 11125 9354
refl 11124
law 11127
subst 11126 70 10698 10822 11128
= 1 11125
spec 10797 9375 10827
subst 11130 11124 11084 11131 11128
subst 11097 11124 11122 11129 11132
subst 11097 11122 11099 11123 11133
subst 11097 11099 10697 11121 11134
refl 11085
law 11136
subst 11096 11084 10697 11135 11137
subst 11088 11089 10713 11094 11138
+ 11070 1
* 122 11140
+ 11086 509
= 11141 11142
spec 9577 11066 9578
spec 11143 5 11144
subst 11083 11085 10713 11139 11145
refl 11080
law 11147
subst 11082 11075 10713 11146 11148
+ 1 11077
= 11078 11150
refl 11076
law 11152
subst 11151 70 10698 10822 11153
subst 11079 11080 10719 11149 11154
spec 9577 1 9578
spec 8725 11067 11156
subst 11074 11076 10719 11155 11157
subst 11074 10719 10700 10736 11158
= 10692 509
= 10691 1
+ 11067 1
+ 11071 5
= 11163 1
+ 11066 13
+ 11070 8
+ 5 11140
= 11166 11167
* 17 9378
+ 11169 8
+ 11169 1
+ 5 11171
= 11170 11172
all 11173
spec 34 11066 1288
spec 11174 1 11175
spec 11168 5 11176
+ 11066 8
+ 11070 18
= 11179 11140
refl 11178
law 11181
subst 11180 8 13 8926 11182
+ 11071 1
+ 11070 25
= 11184 11185
+ 11169 5
+ 11187 1
= 11188 11170
all 11189
spec 23 11066 1288
spec 11190 5 11191
spec 11186 1 11192
subst 11164 11178 11165 11183 11193
subst 11164 11165 11068 11177 11194
= 10691 13
= 10690 1
* 5 10707
* 17 10710
= 11199 1
+ 5 11066
spec 8063 11066 8064
* 5 10698
+ 8709 11203
* 17 9351
+ 8712 11205
= 11206 1
+ 5 11203
+ 17 11205
= 11209 25
= 11205 1
* 64 17
spec 9680 17 9681
* 59 17
* 69 122
= 11215 9867
refl 11214
law 11217
subst 11216 59 64 10790 11218
= 1 11215
spec 84 17 10800
subst 11220 11214 11203 11221 11218
subst 11211 11214 11212 11219 11222
subst 11211 11212 11066 11213 11223
refl 11208
law 11225
subst 11210 11203 11066 11224 11226
+ 1 11205
= 11206 11228
refl 11204
law 11230
subst 11229 8709 5 8735 11231
subst 11207 11208 11201 11227 11232
spec 8742 10698 8743
subst 11200 11204 11201 11233 11234
subst 11200 11201 11067 11202 11235
= 10690 70
refl 615
law 11238
subst 11237 614 10707 10941 11239
subst 11197 11198 11067 11236 11240
refl 616
law 11242
subst 11196 615 11067 11241 11243
subst 11161 11162 11068 11195 11244
refl 617
law 11246
subst 11160 616 11068 11245 11247
subst 11065 11069 10700 11159 11248
refl 618
law 11250
subst 11064 617 10700 11249 11251
subst 10694 11046 10983 11063 11252
subst 10694 10983 10701 11045 11253
subst 10694 10701 620 10982 11254
gen 11255
gen 11256
gen 11257
mp 624 10688 11258
intro 11259
* 4543 5
* 6785 1
s 11262
= 11261 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
= 58 235
imp 11271 89
all 11272
spec 7533 203 1288
spec 355 1 1288
mp 355 11274 11275
= 123 137
imp 11277 89
all 11278
imp 11279 89
imp 758 196
imp 1124 11281
spec 3260 17 3261
spec 11282 122 11283
+ 203 5
= 11285 17
spec 633 5 1288
+ 6 17
= 11288 1
+ 51 13
+ 178 5
= 1 11291
= 11291 1
+ 1335 5
= 11294 1
+ 51 18
= 11296 351
refl 10210
law 11298
subst 11297 8 13 8926 11299
+ 51 25
= 3698 11301
spec 10745 5 10746
spec 11302 1 11303
subst 11295 10210 11290 11300 11304
= 11291 13
= 178 1
spec 8063 51 8064
+ 17 51
= 1 11309
= 11309 1
+ 5 0
s 11312
+ 17 0
s 11314
= 11315 203
add0 5
law 11317
refl 11313
law 11319
subst 11316 11312 5 11318 11320
addS 5 0
law 11322
subst 11311 11313 6 11321 11323
refl 5523
law 11325
subst 11310 5523 6 11324 11326
subst 11307 5523 1270 11308 11327
refl 7
law 11329
subst 11306 6 1270 11328 11330
subst 11293 10743 11290 11305 11331
subst 11292 7 11290 11332 11330
+ 351 5
spec 10745 1 10746
spec 10744 5 11335
= 11288 42
= 6 1
+ 1 51
spec 15 1 1288
spec 14 51 11340
= 5523 1
s 2158
= 11313 203
add0 1
law 11345
refl 11343
law 11347
subst 11344 2158 1 11346 11348
addS 1 0
law 11350
subst 11342 11343 203 11349 11351
refl 11339
law 11353
subst 5524 11339 203 11352 11354
subst 11338 11339 351 11341 11355
refl 11285
law 11357
subst 11337 203 351 11356 11358
subst 11289 11334 11290 11336 11359
subst 11289 11290 7 11333 11360
subst 11289 7 17 1288 11361
mp 11286 11287 11362
intro 11363
mp 635 11284 11364
mp 11280 11365 1288
mp 3267 11276 11366
* 5948 5
s 10611
= 11368 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
* 4543 1
* 4542 4542
* 4542 11378
s 11379
= 11377 11380
imp 11381 89
all 11382
= 351 4542
imp 11384 89
all 11385
imp 11386 89
spec 563 592 1288
= 351 241
imp 11389 89
all 11390
imp 11391 89
imp 500 11392
imp 8239 11393
spec 507 178 1288
spec 11394 235 11395
mp 2529 11396 2535
mp 3855 11397 1288
mp 11387 11388 11398
* 5981 5
s 10596
= 11400 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
* 233 17
* 233 5947
* 11409 11410
+ 11411 5
* 5948 11412
= 11413 11369
imp 11414 89
all 11415
imp 11416 89
* 256 4542
* 5638 11418
+ 11419 1
spec 11406 11420 1288
* 4543 11420
* 6785 11419
s 11423
= 11422 11424
spec 11415 11419 1288
= 11413 1
* 4543 11419
+ 11428 11377
* 5948 11411
+ 11430 11368
= 11431 1
+ 11428 11380
* 5947 5947
* 5947 11434
s 11435
+ 11430 11436
= 11437 1
* 710 11419
s 11439
+ 11428 11440
* 2733 11411
s 11442
+ 11430 11443
= 11444 1
+ 4543 710
* 11446 11419
s 11447
+ 5948 2733
* 11449 11411
s 11450
* 1 11411
s 11452
= 11451 11453
= 1 6814
= 6814 1
+ 256 178
* 11457 709
s 11458
+ 233 256
* 11460 716
s 11461
= 11462 1
+ 4542 710
s 11464
= 1 11449
+ 5948 1
+ 5947 1
s 11468
= 11467 11469
spec 11 4542 1288
spec 11470 710 11471
refl 11446
law 11473
subst 11466 11446 11465 11472 11474
= 11462 203
* 11460 1
+ 244 261
= 11477 11478
+ 236 5
* 11480 1
+ 1927 59
= 11481 11482
all 11483
spec 80 256 1288
spec 11484 178 11485
spec 11479 709 11486
refl 11459
law 11488
subst 11476 11458 11464 11487 11489
subst 11463 11465 11446 11475 11490
* 1 716
s 11492
= 6814 11493
+ 256 17
s 11495
= 1 11460
addS 256 17
law 11498
refl 11457
law 11500
subst 11497 11457 11496 11499 11501
= 236 203
+ 233 122
= 1 11504
refl 11495
law 11506
subst 11505 11495 137 1288 11507
refl 233
law 11509
subst 11503 137 11495 11508 11510
subst 8888 11496 11457 11502 11511
refl 6785
law 11513
subst 11494 233 11457 11512 11514
subst 11456 11459 11446 11491 11515
subst 11455 6785 11446 11516 11514
refl 11448
law 11518
subst 11454 11446 6785 11517 11519
+ 11428 11439
s 11521
+ 11430 11442
s 11523
= 11524 203
= 1 11450
* 11449 1
* 5948 1
* 2733 1
+ 11528 11529
= 11527 11530
+ 5981 5
* 11532 1
* 5981 1
+ 11534 59
= 11533 11535
all 11536
spec 80 4543 1288
spec 11537 710 11538
spec 11531 11419 11539
refl 11447
law 11541
subst 11526 11447 11521 11540 11542
refl 11522
law 11544
subst 11525 11521 11447 11543 11545
addS 11428 11439
law 11547
subst 11445 11522 11448 11546 11548
subst 11445 11448 11424 11520 11549
+ 11430 203
= 11437 11551
= 1 11442
= 11442 1
* 178 5638
* 709 11418
* 11555 11556
* 716 11410
* 1 11558
= 11559 11435
* 256 11409
= 1 11561
= 11561 1
* 178 5
* 256 11564
* 256 17
* 233 11566
= 11567 244
refl 11565
law 11569
subst 11568 11564 709 1288 11570
+ 11070 9351
+ 9375 11572
+ 5 11573
= 1 11567
= 11567 1
+ 5 9375
* 1376 11577
* 8858 9358
= 11579 1
+ 11577 11572
+ 9358 1
+ 17 10762
= 11582 11583
spec 8615 9375 8616
spec 11584 11572 11585
* 51 11577
* 122 11577
+ 11587 11588
* 51 9358
* 137 9358
+ 11590 11591
= 11592 1
+ 11577 11588
+ 9358 11591
= 11595 11582
= 11591 1
+ 9351 11070
+ 1 9376
= 10730 11599
spec 15 9351 1288
spec 11600 11070 11601
* 122 9375
+ 158 11603
* 137 9353
+ 156 11605
= 11606 1
+ 9351 11603
+ 9376 11605
= 11609 10730
= 11605 1
* 5 565
* 17 9346
= 11613 70
refl 11612
law 11615
subst 11614 565 9353 9772 11616
* 9351 17
* 9376 1
* 17 9222
= 11619 11620
spec 10798 122 10799
spec 11621 17 11622
* 158 17
* 156 122
= 11625 9867
refl 11624
law 11627
subst 11626 158 9351 10108 11628
= 1 11625
* 156 1
* 137 70
= 11631 11632
spec 10083 5 10084
spec 11633 17 11634
subst 11630 11624 11603 11635 11628
subst 11611 11624 11618 11629 11636
subst 11611 11618 11612 11623 11637
subst 11611 11612 11070 11617 11638
refl 11608
law 11640
subst 11610 11603 11070 11639 11641
+ 1 11605
= 11606 11643
refl 11604
law 11645
subst 11644 158 9351 10108 11646
subst 11607 11608 11598 11642 11647
* 137 25
+ 156 9222
= 11649 11650
* 235 8
+ 9224 8874
= 11652 11653
all 11654
spec 74 122 1288
spec 11655 5 11656
spec 11651 9375 11657
subst 11597 11604 11598 11648 11658
subst 11597 11598 11572 11602 11659
refl 11594
law 11661
subst 11596 11588 11572 11660 11662
+ 1 11591
= 11592 11664
= 11590 1
* 51 9375
+ 380 11667
+ 2320 10154
= 11669 1
+ 5 11667
+ 17 10154
= 11672 25
spec 56 9375 1288
refl 11671
law 11675
subst 11673 11667 9375 11674 11676
+ 1 10154
= 11669 11678
refl 11668
law 11680
subst 11679 380 5 10168 11681
subst 11670 11671 11577 11677 11682
spec 10175 9375 10181
subst 11666 11668 11577 11683 11684
refl 11589
law 11686
subst 11665 11587 11577 11685 11687
subst 11593 11594 11581 11663 11688
spec 10276 11577 10277
subst 11580 11589 11581 11689 11690
subst 11580 11581 11574 11586 11691
* 1376 11564
* 8858 11566
= 11694 10274
= 11566 1
* 1335 5
* 1376 17
= 11698 1
+ 380 69
+ 2320 565
= 11701 1
+ 5 69
+ 17 565
= 11704 25
refl 11703
law 11706
subst 11705 69 9375 10971 11707
= 11701 11095
refl 11700
law 11710
subst 11709 380 5 10168 11711
subst 11702 11703 11577 11708 11712
= 10255 10258
spec 8880 17 8881
spec 11714 5 11715
subst 11699 11700 11577 11713 11716
= 11566 10698
spec 7202 51 7203
= 1 9726
= 9726 1
= 9731 203
add0 17
law 11723
refl 11315
law 11725
subst 11722 11314 17 11724 11726
addS 17 0
law 11728
subst 11721 11315 178 11727 11729
refl 11309
law 11731
subst 11720 11309 178 11730 11732
subst 2942 11309 1335 11719 11733
refl 11564
law 11735
subst 11718 178 1335 11734 11736
subst 11696 11697 11577 11717 11737
refl 11693
law 11739
subst 11695 11564 11577 11738 11740
* 1 11566
= 11567 11742
subst 11743 256 1376 9744 11570
subst 11576 11693 11578 11741 11744
subst 11576 11578 11574 11692 11745
subst 11575 11565 11574 11746 11570
+ 5 9351
* 1335 11748
+ 17 9376
* 1376 11750
= 11751 1
+ 9375 11070
+ 11748 11753
+ 9353 11169
+ 11750 11755
= 11756 1
+ 9351 11753
+ 5 11758
+ 9376 11755
+ 17 11760
= 11761 25
= 11760 1
+ 9375 11598
+ 9376 11169
+ 9353 11765
= 11766 10762
refl 11764
law 11768
subst 11767 11598 11572 11602 11769
+ 9376 10762
+ 9353 10730
= 11771 11772
+ 9491 8
+ 9491 1
+ 5 11775
= 11774 11776
all 11777
spec 34 9351 1288
spec 11778 9375 11779
spec 11773 11070 11780
subst 11763 11764 11573 11770 11781
refl 11759
law 11783
subst 11762 11758 11573 11782 11784
+ 11750 1
+ 17 10730
= 11786 11787
spec 8615 9351 8616
spec 11788 11753 11789
subst 11757 11759 11574 11785 11790
* 51 11748
* 17 11748
+ 11792 11793
* 51 11750
* 122 11750
+ 11795 11796
= 11797 1
+ 11748 11793
+ 11750 11796
= 11800 11786
= 11796 1
+ 69 11205
* 122 9376
+ 565 11804
= 11805 1
+ 9375 11205
+ 9353 11804
= 11808 10762
= 11804 1
* 9375 122
spec 10836 122 10837
* 565 137
= 11813 9214
refl 11215
law 11815
subst 11814 69 9375 10971 11816
= 1 11813
spec 11113 122 11114
subst 11818 11215 11205 11819 11816
subst 11810 11215 11811 11817 11820
subst 11810 11811 11070 11812 11821
refl 11807
law 11823
subst 11809 11205 11070 11822 11824
+ 1 11804
= 11805 11826
refl 11803
law 11828
subst 11827 69 9375 10971 11829
subst 11806 11807 11753 11825 11830
* 122 25
+ 565 509
= 11832 11833
spec 9577 5 9578
spec 11834 9351 11835
subst 11802 11803 11753 11831 11836
refl 11799
law 11838
subst 11801 11793 11753 11837 11839
+ 1 11796
= 11797 11841
= 11795 1
+ 380 10873
* 51 9376
+ 2320 11845
= 11846 1
+ 5 10873
+ 17 11845
= 11849 25
spec 56 9351 1288
refl 11848
law 11852
subst 11850 10873 9351 11851 11853
+ 1 11845
= 11846 11855
refl 11844
law 11857
subst 11856 380 5 10168 11858
subst 11847 11848 11748 11854 11859
spec 10175 9351 10181
subst 11843 11844 11748 11860 11861
refl 11794
law 11863
subst 11842 11792 11748 11862 11864
subst 11798 11799 11754 11840 11865
spec 11714 11748 11715
subst 11752 11794 11754 11866 11867
subst 11752 11754 11574 11791 11868
* 1335 5638
* 1376 11409
= 11871 10255
= 11409 1
* 1376 5
* 8858 17
= 11875 1
+ 380 158
+ 2320 156
= 11878 1
+ 5 158
+ 17 156
= 11881 25
refl 11880
law 11883
subst 11882 158 9351 10108 11884
+ 1 156
= 11878 11886
refl 11877
law 11888
subst 11887 380 5 10168 11889
subst 11879 11880 11748 11885 11890
spec 10276 5 10277
subst 11876 11877 11748 11891 11892
= 11409 10698
refl 5638
law 11895
subst 11894 256 1376 9744 11896
subst 11873 11874 11748 11893 11897
refl 11870
law 11899
subst 11872 5638 11748 11898 11900
* 1 11409
= 11561 11902
refl 11555
law 11904
subst 11903 178 1335 11734 11905
subst 11563 11870 11749 11901 11906
subst 11563 11749 11574 11869 11907
subst 11563 11574 11565 11747 11908
subst 11563 11565 4542 11571 11909
subst 11562 11555 4542 11910 11905
* 5947 1
= 11912 11435
= 1 11558
= 11558 1
* 709 256
* 11916 4542
* 716 233
* 11918 5947
* 1 5947
= 11919 11920
* 716 1
= 11922 11492
spec 66 709 1288
spec 11923 256 11924
refl 11917
law 11926
subst 11921 11916 4542 11925 11927
= 1 11919
* 11918 1
* 716 244
= 11930 11931
* 411 5
* 11933 1
* 411 59
= 11934 11935
all 11936
spec 86 709 1288
spec 11937 256 11938
spec 11932 4542 11939
subst 11929 11917 11556 11940 11927
subst 11915 11917 11378 11928 11941
refl 11556
law 11943
subst 11914 11556 11378 11942 11944
refl 11379
law 11946
subst 11913 11378 11556 11945 11947
subst 11560 4542 11555 11911 11948
* 11409 1
* 2733 11950
* 11561 11922
= 11951 11952
* 6769 59
* 411 1
* 241 11955
= 11954 11956
all 11957
* 2250 59
* 395 70
= 11959 11960
all 11961
all 11962
spec 571 178 1288
spec 11963 709 11964
spec 11958 5638 11965
spec 11953 11418 11966
subst 11554 11557 11379 11949 11967
refl 11439
law 11969
subst 11553 11439 11379 11968 11970
refl 11433
law 11972
subst 11552 11379 11439 11971 11973
subst 11438 11441 11424 11550 11974
+ 11430 1
= 11431 11976
refl 11429
law 11978
subst 11977 11377 11380 1288 11979
subst 11432 11433 11424 11975 11980
+ 11411 1
* 5948 11982
+ 11430 11528
= 11983 11984
* 5981 8
+ 11400 11534
= 11986 11987
all 11988
spec 74 4543 1288
spec 11989 11419 11990
spec 11985 1 11991
subst 11427 11429 11424 11981 11992
mp 11425 11426 11993
intro 11994
mp 11417 11421 11995
intro 11996
mp 11408 1288 11997
intro 11998
gen 11999
mp 11383 11399 12000
intro 12001
dne 12002
mp 11376 1288 12003
intro 12004
gen 12005
mp 11273 11367 12006
intro 12007
dne 12008
mp 11270 1288 12009
intro 12010
gen 12011
mp 228 1288 12012
intro 12013
dne 12014
intro 12015
intro 12016
intro 12017
intro 12018
gen 12019
gen 12020
gen 12021
gen 12022
mp 613 11260 12023
intro 12024
* 9346 69
= 12026 1
* 122 83
* 122 69
* 137 12029
= 12030 1
* 122 9679
* 156 158
= 1 12033
spec 11633 70 11634
refl 567
law 12036
subst 12034 567 12032 12035 12037
= 12030 9222
= 12029 1
* 17 158
= 1 12041
= 12041 1
= 12041 70
refl 9679
law 12045
subst 12044 70 10698 10822 12046
subst 12043 11203 11066 11224 12047
subst 12042 9679 11066 12048 12046
* 17 64
= 11603 1
* 1 69
= 11612 59
refl 12052
law 12054
subst 12053 69 9375 10971 12055
* 10698 5
spec 10814 5 10815
* 70 5
= 11624 10698
refl 12059
law 12061
subst 12060 70 10698 10822 12062
= 1 11624
spec 10797 5 10827
subst 12064 12059 12050 12065 12062
subst 12051 12059 12057 12063 12066
subst 12051 12057 12052 12058 12067
subst 12051 12052 11066 12056 12068
= 12029 509
refl 83
law 12071
subst 12070 59 64 10790 12072
subst 12040 12050 11066 12069 12073
subst 12040 11066 9679 12049 12074
refl 12028
law 12076
subst 12039 83 9679 12075 12077
subst 12031 12032 567 12038 12078
spec 10082 59 10085
subst 12027 12028 567 12079 12080
gen 12081
gen 12082
gen 12083
gen 12084
mp 572 12025 12085
intro 12086
spec 554 1 1288
mp 500 12088 1288
* 17 10695
s 12090
= 1786 12091
imp 12092 89
all 12093
imp 12094 89
s 59
* 6 12096
= 12097 558
spec 12093 12096 1288
s 64
* 203 12100
* 1 1
* 1 12102
s 12103
= 12101 12104
subst 1185 5 203 1288 7791
* 6 5
s 12107
* 6485 12108
= 12109 1
+ 12102 12103
+ 12102 12111
+ 12102 12112
+ 1 12113
+ 1 12114
+ 1 12115
+ 51 12116
+ 51 12117
* 203 203
* 203 12119
s 12120
* 6 6
* 6 12122
s 12123
= 1 12124
= 12124 1
+ 12117 51
+ 556 557
+ 556 12128
+ 556 12129
+ 5 12130
+ 5 12131
+ 5 12132
+ 51 12133
+ 12134 51
= 12135 1
+ 12116 51
+ 51 12137
+ 12133 51
+ 51 12139
= 12140 351
= 12139 1
+ 51 12115
+ 1 12143
spec 10211 12115 10213
+ 12115 51
+ 1 12146
+ 12132 51
+ 5 12148
= 12149 8
= 12148 1
+ 51 12114
+ 1 12152
spec 10211 12114 10213
+ 12114 51
+ 1 12155
+ 12131 51
+ 5 12157
= 12158 8
= 12157 1
+ 51 12113
+ 1 12161
spec 10211 12113 10213
+ 12113 51
+ 1 12164
+ 12130 51
+ 5 12166
= 12167 8
= 12166 1
+ 51 12112
+ 12102 12170
+ 556 351
+ 556 1
+ 51 12173
= 12172 12174
+ 10695 8
+ 10695 1
+ 5 12177
= 12176 12178
all 12179
spec 34 12102 1288
spec 12180 51 12181
spec 12175 12112 12182
+ 12112 51
+ 12102 12184
+ 12129 51
+ 556 12186
= 12187 12173
= 12186 1
+ 51 12111
+ 12102 12190
spec 12175 12111 12182
+ 12111 51
+ 12102 12193
+ 12128 51
+ 556 12195
= 12196 12173
= 12195 1
+ 51 12103
+ 12102 12199
spec 12175 12103 12182
+ 12103 51
+ 12102 12202
+ 557 51
+ 556 12204
= 12205 12173
+ 557 1
+ 1 557
= 12207 12208
spec 15 12103 1288
spec 12209 51 12210
refl 12203
law 12212
subst 12206 12202 12199 12211 12213
+ 12128 1
+ 556 12207
= 12215 12216
+ 10695 5
+ 12218 1
= 12219 12176
all 12220
spec 23 12102 1288
spec 12221 12103 12222
spec 12217 51 12223
subst 12198 12203 12200 12214 12224
subst 12198 12200 12190 12201 12225
refl 12194
law 12227
subst 12197 12193 12190 12226 12228
+ 12129 1
+ 556 12215
= 12230 12231
spec 12221 12111 12222
spec 12232 51 12233
subst 12189 12194 12191 12229 12234
subst 12189 12191 12170 12192 12235
refl 12185
law 12237
subst 12188 12184 12170 12236 12238
+ 12130 1
+ 556 12230
= 12240 12241
spec 12221 12112 12222
spec 12242 51 12243
subst 12169 12185 12171 12239 12244
subst 12169 12171 12161 12183 12245
refl 12165
law 12247
subst 12168 12164 12161 12246 12248
+ 12131 1
+ 5 12240
= 12250 12251
spec 22 12113 8658
spec 12252 51 12253
subst 12160 12165 12162 12249 12254
subst 12160 12162 12152 12163 12255
refl 12156
law 12257
subst 12159 12155 12152 12256 12258
+ 12132 1
+ 5 12250
= 12260 12261
spec 22 12114 8658
spec 12262 51 12263
subst 12151 12156 12153 12259 12264
subst 12151 12153 12143 12154 12265
refl 12147
law 12267
subst 12150 12146 12143 12266 12268
+ 12133 1
+ 5 12260
= 12270 12271
spec 22 12115 8658
spec 12272 51 12273
subst 12142 12147 12144 12269 12274
subst 12142 12144 12117 12145 12275
refl 12138
law 12277
subst 12141 12137 12117 12276 12278
+ 12134 1
+ 51 12270
= 12280 12281
spec 10745 12116 10746
spec 12282 51 12283
subst 12136 12138 12118 12279 12284
s 12117
= 1 12135
+ 12117 0
s 12288
+ 12134 0
s 12290
= 12291 203
add0 12117
law 12293
refl 12289
law 12295
subst 12292 12288 12117 12294 12296
addS 12117 0
law 12298
subst 12136 12289 12286 12297 12299
refl 12127
law 12301
subst 12287 12127 12286 12300 12302
= 12124 203
= 12123 1
+ 1 12102
+ 1 12306
+ 51 12307
* 351 12308
+ 5 556
+ 5 12310
+ 51 12311
* 1270 12312
= 12313 1
+ 1 12112
+ 12308 12315
+ 5 12129
+ 12312 12317
= 12318 1
+ 12307 12315
+ 51 12320
+ 12311 12317
+ 51 12322
= 12323 351
= 12322 1
+ 12306 12315
+ 1 12326
+ 12310 12317
+ 5 12328
= 12329 8
= 12328 1
+ 12102 12315
+ 1 12332
+ 556 12317
+ 5 12334
= 12335 8
+ 556 8
+ 5 12173
= 12337 12338
spec 12180 1 12181
spec 12339 12112 12340
refl 12333
law 12342
subst 12336 12332 12114 12341 12343
+ 12310 1
= 12345 12338
spec 22 12102 8658
spec 12346 12315 12347
subst 12331 12333 12115 12344 12348
refl 12327
law 12350
subst 12330 12326 12115 12349 12351
+ 12311 1
+ 5 12345
= 12353 12354
spec 22 12306 8658
spec 12355 12315 12356
subst 12325 12327 12116 12352 12357
refl 12321
law 12359
subst 12324 12320 12116 12358 12360
+ 12312 1
+ 51 12353
= 12362 12363
spec 10745 12307 10746
spec 12364 12315 12365
subst 12319 12321 12117 12361 12366
* 51 12308
* 1 12308
+ 12368 12369
* 51 12312
* 5 12312
+ 12371 12372
= 12373 1
+ 12308 12369
+ 12312 12372
= 12376 12362
= 12372 1
* 1 12307
+ 52 12379
* 5 12311
+ 8709 12381
= 12382 1
+ 1 12379
+ 5 12381
= 12385 8
= 12381 1
* 1 12306
+ 12102 12388
* 5 12310
+ 556 12390
= 12391 12173
* 5 8
+ 556 59
= 12393 12394
spec 73 1 8763
spec 12395 12102 12396
refl 12389
law 12398
subst 12392 12388 12111 12397 12399
spec 12395 12306 12396
subst 12387 12389 12112 12400 12401
refl 12384
law 12403
subst 12386 12379 12112 12402 12404
+ 1 12381
= 12382 12406
refl 12380
law 12408
subst 12407 52 1 8771 12409
subst 12383 12384 12315 12405 12410
spec 8778 12307 8779
subst 12378 12380 12315 12411 12412
refl 12375
law 12414
subst 12377 12369 12315 12413 12415
+ 1 12372
= 12373 12417
= 12371 1
* 51 12307
+ 10870 12420
* 51 12311
+ 10870 12422
= 12423 1
+ 51 12420
+ 51 12422
= 12426 351
= 12422 1
* 51 12306
+ 55 12429
* 51 12310
+ 380 12431
= 12432 1
+ 1 12429
+ 5 12431
= 12435 8
= 12431 1
* 51 12102
+ 55 12438
* 51 556
+ 380 12440
= 12441 1
+ 1 12438
+ 5 12440
= 12444 8
spec 56 12102 1288
refl 12443
law 12447
subst 12445 12438 12102 12446 12448
+ 1 12440
= 12441 12450
refl 12439
law 12452
subst 12451 55 1 9281 12453
subst 12442 12443 12306 12449 12454
spec 10179 1 10180
spec 10178 12102 12456
subst 12437 12439 12306 12455 12457
refl 12434
law 12459
subst 12436 12429 12306 12458 12460
+ 1 12431
= 12432 12462
refl 12430
law 12464
subst 12463 55 1 9281 12465
subst 12433 12434 12307 12461 12466
spec 10178 12306 12456
subst 12428 12430 12307 12467 12468
refl 12425
law 12470
subst 12427 12420 12307 12469 12471
+ 1 12422
= 12423 12473
refl 12421
law 12475
subst 12474 10870 51 10885 12476
subst 12424 12425 12308 12472 12477
spec 10892 12307 10893
subst 12419 12421 12308 12478 12479
refl 12370
law 12481
subst 12418 12368 12308 12480 12482
subst 12374 12375 12316 12416 12483
spec 8880 1 8881
spec 8879 12308 12485
subst 12314 12370 12316 12484 12486
subst 12314 12316 12117 12367 12487
* 351 12119
* 1270 12122
= 12490 8877
= 12122 1
* 351 351
* 1270 1270
= 12494 1
+ 351 12306
spec 10744 12306 11335
* 1 351
+ 10890 12498
* 51 1270
* 5 1270
+ 12500 12501
= 12502 1
+ 351 12498
+ 1270 12501
= 12505 10743
= 12501 1
+ 52 12102
+ 8709 556
+ 1 556
= 12509 12510
refl 12508
law 12512
subst 12511 52 1 8771 12513
spec 8778 1 8779
subst 12507 12508 12306 12514 12515
refl 12504
law 12517
subst 12506 12498 12306 12516 12518
+ 1 12501
= 12502 12520
= 12500 1
+ 10870 380
= 12523 1
+ 51 55
+ 51 380
= 12526 351
refl 12525
law 12528
subst 12527 55 1 9281 12529
+ 1 380
= 12523 12531
refl 10891
law 12533
subst 12532 10870 51 10885 12534
subst 12524 12525 351 12530 12535
spec 10892 1 10893
subst 12522 10891 351 12536 12537
refl 12499
law 12539
subst 12521 10890 351 12538 12540
subst 12503 12504 12496 12519 12541
spec 8879 351 12485
subst 12495 12499 12496 12542 12543
subst 12495 12496 12308 12497 12544
* 351 203
* 1270 6
= 12547 8877
refl 12546
law 12549
subst 12548 203 351 11356 12550
* 1 6
= 12122 12552
refl 12119
law 12554
subst 12553 203 351 11356 12555
subst 12492 12546 12493 12551 12556
subst 12492 12493 12308 12545 12557
refl 12489
law 12559
subst 12491 12119 12308 12558 12560
* 1 12122
= 12123 12562
refl 12120
law 12564
subst 12563 203 351 11356 12565
subst 12305 12489 12309 12561 12566
subst 12305 12309 12117 12488 12567
refl 12121
law 12569
subst 12304 12120 12117 12568 12570
subst 12126 12286 12127 12303 12571
subst 12126 12127 12118 12285 12572
subst 12125 12121 12118 12573 12570
+ 51 351
+ 51 12306
* 12575 12576
+ 51 1270
+ 51 12310
* 12578 12579
= 12580 1
+ 1 12315
+ 51 12582
+ 12576 12583
+ 5 12317
+ 51 12585
+ 12579 12586
= 12587 1
+ 12306 12583
+ 51 12589
+ 12310 12586
+ 51 12591
= 12592 351
= 12591 1
+ 12102 12583
+ 1 12595
+ 556 12586
+ 5 12597
= 12598 8
= 12597 1
+ 12102 12582
+ 51 12601
+ 556 12585
+ 51 12603
= 12604 351
= 12603 1
spec 12339 12315 12340
subst 12606 12333 12115 12344 12607
refl 12602
law 12609
subst 12605 12601 12115 12608 12610
spec 12175 12582 12182
subst 12600 12602 12143 12611 12612
refl 12596
law 12614
subst 12599 12595 12143 12613 12615
spec 12346 12583 12347
subst 12594 12596 12144 12616 12617
subst 12594 12144 12117 12145 12618
refl 12590
law 12620
subst 12593 12589 12117 12619 12621
+ 12579 1
+ 51 12345
= 12623 12624
spec 10745 12306 10746
spec 12625 12583 12626
subst 12588 12590 12118 12622 12627
* 51 12576
* 351 12576
+ 12629 12630
* 51 12579
* 1270 12579
+ 12632 12633
= 12634 1
+ 12576 12630
+ 12579 12633
= 12637 12623
= 12633 1
+ 1 12111
+ 12576 12640
+ 5 12128
+ 12579 12642
= 12643 1
+ 12306 12640
+ 51 12645
+ 12310 12642
+ 51 12647
= 12648 351
= 12647 1
+ 12102 12640
+ 1 12651
+ 556 12642
+ 5 12653
= 12654 8
spec 12339 12111 12340
refl 12652
law 12657
subst 12655 12651 12315 12656 12658
spec 12346 12640 12347
subst 12650 12652 12582 12659 12660
refl 12646
law 12662
subst 12649 12645 12582 12661 12663
spec 12625 12640 12626
subst 12644 12646 12583 12664 12665
* 1 12576
+ 12629 12667
* 5 12579
+ 12632 12669
= 12670 1
+ 12576 12667
+ 12579 12669
= 12673 12623
= 12669 1
+ 52 12388
+ 8709 12390
= 12677 1
+ 1 12388
+ 5 12390
= 12680 8
refl 12679
law 12682
subst 12681 12388 12111 12397 12683
+ 1 12390
= 12677 12685
refl 12676
law 12687
subst 12686 52 1 8771 12688
subst 12678 12679 12640 12684 12689
spec 8778 12306 8779
subst 12675 12676 12640 12690 12691
refl 12672
law 12693
subst 12674 12667 12640 12692 12694
+ 1 12669
= 12670 12696
= 12632 1
+ 10870 12429
+ 10870 12431
= 12700 1
+ 51 12429
+ 51 12431
= 12703 351
refl 12702
law 12705
subst 12704 12429 12306 12458 12706
= 12700 12462
refl 12699
law 12709
subst 12708 10870 51 10885 12710
subst 12701 12702 12576 12707 12711
spec 10892 12306 10893
subst 12698 12699 12576 12712 12713
refl 12668
law 12715
subst 12697 12629 12576 12714 12716
subst 12671 12672 12641 12695 12717
spec 8879 12576 12485
subst 12639 12668 12641 12718 12719
subst 12639 12641 12583 12666 12720
refl 12636
law 12722
subst 12638 12630 12583 12721 12723
+ 1 12633
= 12634 12725
refl 12631
law 12727
subst 12726 12629 12576 12714 12728
subst 12635 12636 12584 12724 12729
* 12578 1
+ 55 8877
= 12731 12732
spec 8880 351 8881
spec 12733 12576 12734
subst 12581 12631 12584 12730 12735
subst 12581 12584 12118 12628 12736
* 203 1
s 12738
* 12575 12739
* 12578 12108
= 12741 12731
= 12108 1
+ 12306 51
+ 12310 51
= 12745 1
+ 51 12102
+ 1 12747
spec 10211 12102 10213
+ 12102 51
+ 1 12750
+ 556 51
+ 5 12752
= 12753 8
= 12173 12510
spec 15 12102 1288
spec 12755 51 12756
refl 12751
law 12758
subst 12754 12750 12747 12757 12759
spec 12346 51 12347
subst 12746 12751 12748 12760 12761
subst 12746 12748 12576 12749 12762
s 12306
= 1 12745
+ 12306 0
s 12766
+ 12310 0
s 12768
= 12769 203
add0 12306
law 12771
refl 12767
law 12773
subst 12770 12766 12306 12772 12774
addS 12306 0
law 12776
subst 12746 12767 12764 12775 12777
refl 12744
law 12779
subst 12765 12744 12764 12778 12780
= 12108 203
= 12107 1
* 351 1
* 1270 5
= 12785 1
+ 55 12102
+ 380 556
= 12788 12510
refl 12787
law 12790
subst 12789 55 1 9281 12791
spec 8879 1 12485
subst 12786 12787 12306 12792 12793
= 12107 64
refl 12738
law 12796
subst 12795 203 351 11356 12797
subst 12783 12784 12306 12794 12798
refl 12739
law 12800
subst 12782 12738 12306 12799 12801
subst 12743 12764 12744 12781 12802
subst 12743 12744 12576 12763 12803
refl 12740
law 12805
subst 12742 12739 12576 12804 12806
* 1 12108
= 12109 12808
s 203
= 6485 1
+ 351 51
+ 1270 51
= 12813 1
+ 51 11339
+ 51 5523
= 12816 351
refl 12815
law 12818
subst 12817 11339 351 11341 12819
spec 10744 51 11335
subst 12814 12815 12575 12820 12821
s 351
= 1 12813
+ 351 0
s 12825
+ 1270 0
s 12827
= 12828 203
add0 351
law 12830
refl 12826
law 12832
subst 12829 12825 351 12831 12833
addS 351 0
law 12835
subst 12814 12826 12823 12834 12836
refl 12812
law 12838
subst 12824 12812 12823 12837 12839
= 6485 203
refl 12810
law 12842
subst 12841 203 351 11356 12843
subst 12811 12823 12812 12840 12844
subst 12811 12812 12575 12822 12845
* 12810 12739
refl 12847
law 12848
subst 12809 12810 12575 12846 12849
subst 12110 12740 12577 12807 12850
subst 12110 12577 12118 12737 12851
subst 12110 12118 12121 12574 12852
subst 12105 203 5 12106 12853
mp 12098 12099 12854
intro 12855
mp 12095 1288 12856
intro 12857
gen 12858
mp 206 12089 12859
intro 12860
dne 12861
intro 12862
gen 12863
mp 564 12087 12864
intro 12865
spec 208 1 1288
spec 2532 1 2533
mp 500 12868 1288
subst 441 1 0 1288 1808
mp 2530 12869 12870
intro 12871
mp 202 12867 12872
intro 12873
gen 12874
mp 555 12866 12875
intro 12876
= 8 256
imp 12878 89
all 12879
imp 12880 89
imp 12881 539
imp 500 12882
all 12883
imp 12884 543
imp 12885 89
imp 12886 89
imp 500 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 551 12892
all 12893
= 8 0
imp 12895 89
all 12896
imp 12897 89
imp 12898 539
imp 500 12899
all 12900
imp 12901 210
imp 12902 89
imp 12903 89
imp 500 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
ind 551
= 59 178
imp 12911 89
all 12912
imp 12913 89
imp 12898 12914
imp 500 12915
all 12916
imp 112 89
imp 12917 12918
imp 12919 89
imp 12920 89
imp 355 12921
imp 12922 89
spec 12907 203 1288
mp 355 1288 11275
= 351 0
imp 12926 89
all 12927
imp 12928 89
spec 191 0 1288
spec 1321 1 1322
spec 1320 0 12931
mp 500 12932 1288
mp 12898 12933 1288
mp 12929 12930 12934
intro 12935
dne 12936
intro 12937
intro 12938
gen 12939
mp 12917 1288 12940
mp 112 12941 8030
intro 12942
mp 12920 12925 12943
intro 12944
mp 12923 12924 12945
intro 12946
mp 12909 12910 12947
= 8 233
imp 12949 89
all 12950
imp 12951 89
imp 12952 539
imp 500 12953
all 12954
imp 758 89
imp 12955 12956
imp 12957 89
imp 12958 89
imp 500 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
* 5 178
= 351 12965
imp 12966 89
all 12967
imp 12968 89
* 17 256
= 59 12970
imp 12971 89
all 12972
imp 12973 89
imp 12881 12974
imp 500 12975
all 12976
= 123 12965
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 12977 12982
imp 12983 89
imp 12984 89
imp 12969 12985
imp 12986 89
spec 12962 12552 1288
= 351 178
imp 12989 89
all 12990
imp 12991 89
spec 507 1 1288
spec 506 6 12993
mp 500 12994 1288
spec 355 5 1288
mp 12992 12995 12996
mp 12969 1288 12997
= 1 178
imp 12999 89
= 70 122
imp 13001 89
all 13002
imp 13003 89
= 70 158
imp 13005 89
all 13006
imp 13007 89
imp 13004 13008
spec 520 1 1288
spec 519 5 13010
spec 13009 178 13011
imp 580 628
imp 500 13013
spec 13014 1 1288
mp 500 13015 1288
spec 522 17 10577
spec 219 178 3215
mp 12881 13018 1288
mp 13000 13019 1288
mp 273 13017 13020
mp 535 13016 13021
mp 539 13012 13022
mp 12974 1288 13023
intro 13024
= 64 12965
spec 12972 5 1288
= 10698 12970
subst 441 1 178 1288 1808
* 1 256
= 261 13030
spec 66 178 1288
spec 13031 5 13032
subst 13028 178 1 13029 13033
mp 13026 13027 13034
intro 13035
mp 12974 1288 13036
intro 13037
mp 13000 13025 13038
intro 13039
dne 13040
intro 13041
intro 13042
gen 13043
mp 12977 1288 13044
= 8 12965
imp 13046 89
all 13047
imp 13048 89
spec 2605 1 2606
spec 8196 12552 13050
mp 131 13051 1288
spec 530 1 1288
spec 529 6 13053
mp 12992 13054 12996
mp 13049 13052 13055
mp 12981 13045 13056
intro 13057
mp 12984 12998 13058
intro 13059
mp 12987 12988 13060
intro 13061
intro 13062
mp 131 1288 1288
intro 13064
intro 13065
mp 544 1288 13066
intro 13067
dne 13068
mp 131 13063 13069
intro 13070
mp 542 1288 1288
intro 13072
intro 13073
mp 544 1288 13074
intro 13075
dne 13076
mp 542 13071 13077
intro 13078
mp 545 1288 1288
intro 13080
intro 13081
mp 547 1288 13082
intro 13083
dne 13084
mp 545 13079 13085
intro 13086
mp 547 1288 7366
intro 13088
dne 13089
mp 500 13087 13090
intro 13091
mp 548 13092 1288
mp 12964 1288 13093
intro 13094
gen 13095
mp 550 1288 13096
intro 13097
dne 13098
intro 13099
gen 13100
mp 12894 12948 13101
gen 13102
mp 553 12877 13103
intro 13104
+ 8712 1
= 13106 69
imp 13107 89
all 13108
imp 13109 89
= 25 8712
imp 13111 89
all 13112
imp 13113 89
= 123 9564
imp 13115 89
all 13116
imp 13117 89
+ 9564 1
= 13119 5
imp 13120 89
all 13121
imp 13122 89
imp 13123 131
imp 13118 13124
spec 8197 8709 8198
spec 13125 59 13126
= 5 8709
spec 5437 8709 5438
= 1 8712
refl 8709
law 13131
subst 13130 8709 5 8735 13132
mp 13128 13129 13133
mp 13114 13127 13134
= 13119 158
imp 13136 89
all 13137
imp 13138 89
imp 500 13139
imp 10390 13140
= 157 3394
imp 13142 89
all 13143
imp 13144 89
imp 118 13145
imp 2245 13146
all 13147
= 1028 122
imp 13149 89
all 13150
imp 13151 89
* 235 17
+ 13153 1
= 13154 158
imp 13155 89
all 13156
imp 13157 89
imp 118 13158
imp 13152 13159
all 13160
all 13161
spec 167 5 1288
spec 13162 5 13163
spec 13148 51 13164
spec 13141 1 13165
mp 7397 13166 7399
mp 500 13167 1288
mp 13110 13135 13168
intro 13169
gen 13170
gen 13171
mp 531 13105 13172
intro 13173
+ 11309 1
= 13175 5523
imp 13176 89
all 13177
imp 13178 89
= 9443 18
imp 13180 89
all 13181
imp 13182 89
imp 13183 8194
all 13184
spec 176 5 1288
spec 13185 1 13186
spec 174 51 13187
= 179 5523
imp 13189 89
all 13190
imp 13191 89
= 13175 178
imp 13193 89
all 13194
imp 13195 89
+ 9726 1
= 13197 256
imp 13198 89
all 13199
imp 13200 89
= 13197 5
imp 13202 89
all 13203
imp 13204 89
imp 3257 13205
imp 13201 13206
+ 8889 1
= 13208 17
imp 13209 89
all 13210
imp 13211 89
= 13208 5
imp 13213 89
all 13214
imp 13215 89
imp 118 13216
imp 13212 13217
all 13218
spec 135 5523 1288
spec 13219 6 13220
spec 13207 11339 13221
= 5523 6
imp 11311 13205
spec 120 5523 1288
spec 13224 6 13225
refl 6
law 13227
subst 12999 6 1270 11328 13228
subst 11311 1270 6 13229 11308
mp 13223 13226 13230
mp 13196 13222 13231
= 7 5523
imp 13233 89
all 13234
imp 13235 89
= 410 178
imp 13237 89
all 13238
imp 13239 89
imp 196 3257
imp 13240 13241
spec 7456 203 7457
spec 13242 11339 13243
mp 183 13244 1288
= 203 11339
imp 11338 196
spec 120 203 1288
spec 13247 11339 13248
subst 5524 11339 351 11341 11354
subst 11338 351 11339 13250 11356
mp 13246 13249 13251
mp 13236 13245 13252
mp 13192 13232 13253
mp 13179 13188 13254
intro 13255
gen 13256
gen 13257
mp 524 13174 13258
intro 13259
= 9222 565
imp 13261 89
all 13262
imp 13263 89
* 122 64
= 13265 69
spec 13262 64 1288
* 137 9375
= 13268 1
* 509 5
* 3394 17
= 13271 10698
refl 13270
law 13273
subst 13272 509 17 1288 13274
= 1 13271
spec 10083 1 10084
spec 9609 5 13277
subst 13276 13270 13265 13278 13274
subst 13269 13270 69 13275 13279
mp 13266 13267 13280
intro 13281
mp 13264 1288 13282
intro 13283
gen 13284
mp 512 1288 13285
intro 13286
dne 13287
intro 13288
gen 13289
gen 13290
gen 13291
mp 521 13260 13292
intro 13293
+ 10870 1
= 13295 69
imp 13296 89
all 13297
imp 13298 89
= 351 10870
imp 13300 89
all 13301
imp 13302 89
= 13295 5
imp 13304 89
all 13305
imp 13306 89
imp 13307 500
imp 13303 13308
spec 1321 10870 1322
spec 13309 59 13310
= 51 10870
imp 3177 500
spec 120 51 1288
spec 13313 10870 13314
= 1 10870
refl 10870
law 13317
subst 13316 10870 51 10885 13318
mp 13312 13315 13319
mp 13303 13311 13320
= 13295 158
imp 13322 89
all 13323
imp 13324 89
imp 500 13325
imp 690 13326
= 8250 3394
imp 13328 89
all 13329
imp 13330 89
imp 118 13331
imp 576 13332
all 13333
spec 8265 5 8266
spec 13334 51 13335
spec 13327 1 13336
mp 496 13337 1288
mp 500 13338 1288
mp 13299 13321 13339
intro 13340
intro 13341
gen 13342
gen 13343
mp 508 13294 13344
intro 13345
= 122 17
imp 4856 1915
imp 13348 89
imp 13349 89
imp 394 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
= 137 122
= 235 137
* 1510 122
s 13360
= 3504 13361
imp 13362 89
all 13363
imp 13364 89
* 1 13361
+ 13366 709
= 137 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13365 13372
imp 13373 89
= 2786 411
imp 13375 89
all 13376
imp 13377 89
* 904 137
s 13379
= 2826 13380
imp 13381 89
all 13382
imp 13383 89
* 1 13380
+ 13385 716
= 235 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13384 13391
imp 13392 89
* 904 17
s 13394
= 7 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 5
= 122 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
imp 13408 5168
imp 13393 13409
imp 13378 13410
= 179 4276
imp 13412 89
all 13413
imp 13414 89
+ 4281 17
= 709 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13415 13421
imp 13422 89
* 1634 122
s 13424
= 7 13425
imp 13426 89
all 13427
imp 13428 89
* 1 13425
+ 13430 5
= 137 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13429 13436
imp 13437 89
imp 13438 114
imp 13423 13439
imp 4293 13440
all 13441
imp 4556 344
imp 6294 13443
all 13444
all 13445
= 179 4558
imp 13447 89
all 13448
imp 13449 89
+ 4563 17
= 716 13451
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13450 13456
imp 13457 89
imp 431 114
imp 13458 13459
imp 1085 13460
all 13461
all 13462
imp 13446 13463
all 13464
= 2 432
imp 13466 89
all 13467
imp 13468 89
s 8211
= 179 13470
imp 13471 89
all 13472
imp 13473 89
* 1 13470
+ 13475 17
= 709 13476
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
imp 13474 13481
imp 13482 89
imp 13483 2385
imp 13469 13484
all 13485
all 13486
ind 13446
= 7 13470
imp 13489 89
all 13490
imp 13491 89
+ 13475 5
= 709 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13492 13498
imp 13499 89
imp 13500 114
imp 13483 13501
all 13502
spec 5371 0 5385
spec 13503 1 13504
spec 2415 0 13505
mp 2384 13506 1288
mp 4589 13507 1288
subst 441 1 0 13508 1808
= 351 13470
imp 13510 89
all 13511
imp 13512 89
+ 13475 0
= 709 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 13513 13519
imp 13520 89
s 8865
= 410 13522
imp 13523 89
all 13524
imp 13525 89
* 1 13522
+ 13527 122
= 716 13528
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 13526 13533
imp 13534 89
= 7 13522
imp 13536 89
all 13537
imp 13538 89
+ 13527 5
= 716 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13539 13545
imp 13546 89
imp 13547 2549
imp 13535 13548
* 51 716
s 13550
= 179 13551
imp 13552 89
all 13553
imp 13554 89
* 1 13551
+ 13556 17
= 411 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13555 13562
imp 13563 89
= 7 13551
imp 13565 89
all 13566
imp 13567 89
+ 13556 5
= 411 13569
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 13568 13574
imp 13575 89
imp 13576 114
imp 13564 13577
all 13578
spec 6858 0 6872
spec 13579 5 13580
spec 13549 0 13581
mp 13483 13582 1288
mp 13521 13583 1288
subst 2549 0 1 13509 13584
intro 13585
intro 13586
intro 13587
gen 13588
gen 13589
mp 13487 13488 13590
imp 6098 89
all 13592
spec 6754 17 6767
= 7 2690
imp 13595 89
all 13596
imp 13597 89
+ 2695 5
= 716 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 89
all 13607
spec 7490 122 7503
+ 1 233
= 17 13610
imp 4998 13611
imp 5000 2549
imp 13613 89
imp 13612 13614
= 410 2705
imp 13616 89
all 13617
imp 13618 89
+ 2710 122
= 716 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13619 13625
imp 13626 89
= 3504 3749
imp 13628 89
all 13629
imp 13630 89
= 4219 3830
imp 13632 89
all 13633
imp 13634 89
imp 13635 4225
imp 13635 89
imp 13637 441
imp 13638 89
imp 13636 13639
imp 13640 89
imp 4218 13641
imp 4203 13642
imp 13631 13643
= 2826 3830
imp 13645 89
all 13646
imp 13647 89
= 179 7809
imp 13649 89
all 13650
imp 13651 89
+ 7814 17
= 432 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 13652 13658
imp 13659 89
* 1940 411
s 13661
= 7 13662
imp 13663 89
all 13664
imp 13665 89
* 1 13662
+ 13667 5
= 432 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13666 13673
imp 13674 89
* 1510 1
= 13676 3871
imp 13677 89
all 13678
imp 13679 89
+ 5 932
= 1 13681
imp 13680 13682
imp 13680 89
imp 13684 441
imp 13685 89
imp 13683 13686
imp 13687 89
imp 13675 13688
imp 13660 13689
imp 13648 13690
all 13691
imp 6043 3917
imp 6028 13693
imp 3906 13694
all 13695
all 13696
spec 13697 137 1288
spec 13692 1 13698
spec 13644 17 13699
mp 4994 13700 1288
mp 13606 13701 1288
mp 13627 13702 1288
mp 13613 1288 1288
intro 13704
intro 13705
mp 13615 13703 13706
intro 13707
dne 13708
mp 5000 13709 1288
subst 1171 17 1 13710 2996
= 1028 1605
imp 13712 89
all 13713
imp 13714 89
= 1061 3749
imp 13716 89
all 13717
imp 13718 89
= 410 7794
imp 13720 89
all 13721
imp 13722 89
+ 7799 122
= 1033 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13723 13729
imp 13730 89
= 7 4190
imp 13732 89
all 13733
imp 13734 89
+ 4195 5
= 411 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13735 13741
imp 13742 89
imp 13743 2549
imp 13731 13744
imp 13719 13745
= 3898 3830
imp 13747 89
all 13748
imp 13749 89
= 179 7836
imp 13751 89
all 13752
imp 13753 89
+ 7841 17
= 1086 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13754 13760
imp 13761 89
= 432 7815
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 7813 13767
imp 13768 89
imp 13769 114
imp 13762 13770
imp 13750 13771
all 13772
spec 13773 5 1288
spec 13746 1 13774
= 1061 932
imp 13776 89
all 13777
imp 13778 89
= 3504 5
imp 13780 89
all 13781
imp 13782 89
imp 13783 3040
imp 13779 13784
spec 7024 233 7025
spec 13785 1086 13786
spec 112 137 1288
mp 4098 13787 13788
mp 4994 13789 1288
mp 13715 13775 13790
mp 5994 13791 1288
mp 13606 13792 1288
subst 2549 1 17 13711 13793
= 122 1932
imp 4998 13795
= 122 5
imp 5000 13797
imp 13798 89
imp 13796 13799
= 234 5996
imp 13801 89
all 13802
imp 13803 89
+ 6001 137
= 432 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13804 13810
imp 13811 89
* 1837 432
s 13813
= 7 13814
imp 13815 89
all 13816
imp 13817 89
* 1 13814
+ 13819 5
= 1033 13820
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13818 13825
imp 13826 89
+ 17 236
= 1 13828
imp 13635 13829
imp 13637 1185
imp 13831 89
imp 13830 13832
imp 13833 89
imp 13827 13834
imp 13731 13835
imp 13631 13836
* 1940 1033
s 13838
= 7 13839
imp 13840 89
all 13841
imp 13842 89
* 1 13839
+ 13844 5
= 1086 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13843 13850
imp 13851 89
imp 13852 13688
imp 13762 13853
imp 13648 13854
all 13855
* 256 1086
s 13857
= 179 13858
imp 13859 89
all 13860
imp 13861 89
* 1 13858
+ 13863 17
= 1605 13864
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 13862 13869
imp 13870 89
* 416 1086
s 13872
= 7 13873
imp 13874 89
all 13875
imp 13876 89
* 1 13873
+ 13878 5
= 1605 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13877 13884
imp 13885 89
imp 13886 3917
imp 13871 13887
imp 3906 13888
all 13889
all 13890
spec 13891 137 1288
spec 13856 5 13892
spec 13837 122 13893
mp 4994 13894 1288
mp 5994 13895 1288
mp 13812 13896 1288
mp 13798 1288 1288
intro 13898
intro 13899
mp 13800 13897 13900
intro 13901
dne 13902
mp 5000 13903 1288
subst 5114 5 17 13794 13904
mp 13347 1288 13905
intro 13906
= 13828 1
mp 13612 1288 1288
intro 13909
intro 13910
mp 13615 13703 13911
intro 13912
dne 13913
mp 4998 13914 1288
subst 1171 17 13610 13915 2996
+ 1 236
= 13828 13917
refl 1932
law 13919
subst 13918 5 1 13793 13920
subst 13908 13610 17 13916 13921
mp 13796 1288 1288
intro 13923
intro 13924
mp 13800 13897 13925
intro 13926
dne 13927
mp 4998 13928 1288
subst 5114 1932 17 13922 13929
mp 13347 1288 13930
intro 13931
mp 5000 13907 13932
intro 13933
dne 13934
mp 13347 1288 13935
intro 13936
gen 13937
mp 13608 13609 13938
intro 13939
dne 13940
mp 37 1288 13941
intro 13942
gen 13943
mp 13593 13594 13944
intro 13945
dne 13946
intro 13947
intro 13948
intro 13949
gen 13950
gen 13951
intro 13952
gen 13953
mp 13465 13591 13954
spec 13446 709 13955
spec 13442 235 13956
spec 13411 137 13957
spec 102 709 1288
mp 5059 13958 13959
mp 13374 13960 1288
mp 4856 13961 1288
intro 13962
mp 1102 1288 1288
intro 13964
intro 13965
mp 13348 1288 13966
intro 13967
dne 13968
mp 1102 13963 13969
intro 13970
mp 4856 1288 1288
intro 13972
intro 13973
mp 13348 1288 13974
intro 13975
dne 13976
mp 4856 13971 13977
intro 13978
mp 13349 1288 1288
intro 13980
intro 13981
mp 13351 1288 13982
intro 13983
dne 13984
mp 13349 13979 13985
intro 13986
mp 13351 1288 3094
intro 13988
dne 13989
mp 394 13987 13990
intro 13991
mp 13352 13992 1288
mp 13359 1288 13993
intro 13994
gen 13995
mp 13354 1288 13996
intro 13997
dne 13998
mp 13358 1288 13999
intro 14000
gen 14001
mp 13357 1288 14002
intro 14003
dne 14004
intro 14005
mp 451 14006 6705
intro 14007
mp 409 14008 6713
intro 14009
mp 454 14010 6721
intro 14011
mp 394 14012 6726
intro 14013
mp 457 14014 1288
mp 13347 1288 14015
intro 14016
gen 14017
mp 459 1288 14018
intro 14019
dne 14020
mp 37 1288 14021
intro 14022
gen 14023
mp 462 1288 14024
intro 14025
dne 14026
intro 14027
intro 14028
gen 14029
gen 14030
gen 14031
gen 14032
mp 492 13346 14033
intro 14034
imp 311 89
all 14036
+ 667 5
= 14038 17
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 335 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
* 203 5
spec 367 14049 1288
spec 14048 17 14050
imp 2487 89
spec 2486 1 1288
= 14038 235
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 335 14058
imp 14059 89
imp 14060 343
* 593 1
+ 14062 5
= 14063 709
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 2491 14068
imp 14069 89
imp 14070 2500
all 14071
= 304 716
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 293 14077
imp 14078 89
imp 14079 2510
all 14080
all 14081
spec 372 122 1288
spec 14082 17 14083
spec 14072 5 14084
spec 14061 1 14085
mp 311 14086 1288
mp 302 14053 14087
intro 14088
mp 14052 1288 14089
intro 14090
gen 14091
mp 14037 14051 14092
intro 14093
dne 14094
gen 14095
gen 14096
gen 14097
mp 379 14035 14098
intro 14099
mp 293 1288 1288
intro 14101
intro 14102
mp 310 1288 14103
intro 14104
dne 14105
mp 293 1288 14106
mp 308 1288 1288
intro 14108
intro 14109
mp 310 1288 14110
intro 14111
dne 14112
spec 326 1 1288
+ 8131 17
= 14115 42
= 667 323
spec 66 289 1288
spec 14117 1 14118
refl 304
law 14120
subst 14116 303 294 14119 14121
= 1 14115
subst 14123 304 137 1288 14121
subst 3053 304 295 14122 14124
mp 296 14114 14125
intro 14126
mp 328 1288 14127
intro 14128
gen 14129
mp 307 14113 14130
intro 14131
dne 14132
mp 299 14107 14133
intro 14134
intro 14135
gen 14136
gen 14137
gen 14138
gen 14139
mp 373 14100 14140
intro 14141
= 274 178
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 273 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 366 14152
all 14153
= 7 178
imp 14155 89
all 14156
imp 14157 89
+ 1786 5
= 14159 0
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 14158 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
ind 366
+ 58 0
= 14171 0
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 355 14176
imp 14177 89
spec 14167 0 1288
* 203 0
+ 14180 0
= 14181 0
spec 14173 0 1288
* 6 0
+ 14184 0
= 14185 1
mul0 203
law 14187
add0 14180
law 14189
subst 14186 14180 0 14188 14190
mp 14182 14183 14191
intro 14192
mp 14175 12925 14193
intro 14194
mp 14178 14179 14195
intro 14196
mp 14169 14170 14197
+ 244 5
= 14199 256
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 10368 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
mp 360 1288 1288
intro 14210
intro 14211
mp 362 1288 14212
intro 14213
dne 14214
+ 1927 5
= 14216 233
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 10455 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
= 6 256
imp 14227 89
+ 2288 1
= 14229 233
imp 14230 89
all 14231
imp 14232 89
+ 244 178
= 14234 256
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14233 14239
imp 14240 89
spec 14224 6 1288
imp 11307 89
= 2780 5
imp 14244 89
all 14245
imp 14246 89
imp 14243 14247
imp 3257 14248
spec 220 6 1288
spec 14249 256 14250
mp 7405 14251 1288
mp 14228 14252 1288
mp 14233 1288 14253
+ 261 6
= 14255 178
spec 14236 1 1288
+ 241 178
= 14258 1
s 274
+ 241 17
s 14261
= 14262 203
refl 14260
law 14264
subst 14263 274 17 1288 14265
addS 261 5
law 14267
subst 14259 14260 178 14266 14268
mp 14256 14257 14269
intro 14270
mp 14238 14254 14271
intro 14272
mp 14241 14242 14273
intro 14274
mp 14226 1288 14275
intro 14276
+ 244 0
= 14278 256
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 8239 14283
imp 14284 89
spec 14224 0 1288
spec 355 122 1288
mp 8239 1288 14287
* 256 203
+ 14289 0
= 14290 178
spec 14280 203 1288
* 233 6
+ 14293 0
= 14294 1
+ 261 256
+ 241 233
= 14297 1
+ 64 1
+ 64 178
= 14299 14300
= 1 233
subst 12999 6 256 1288 13228
subst 14302 256 6 14303 3059
+ 58 6
refl 14305
law 14306
subst 14301 6 256 14304 14307
subst 14298 14255 178 14269 14308
mulS 256 1
law 14310
add0 14289
law 14312
subst 14295 14289 14296 14311 14313
subst 14295 14296 178 14309 14314
mp 14291 14292 14315
intro 14316
mp 14282 14288 14317
intro 14318
mp 14285 14286 14319
intro 14320
mp 14226 1288 14321
intro 14322
mp 14228 14277 14323
intro 14324
dne 14325
mp 14226 1288 14326
intro 14327
gen 14328
mp 359 14215 14329
intro 14330
dne 14331
intro 14332
mp 273 1288 1288
intro 14334
intro 14335
mp 362 1288 14336
intro 14337
dne 14338
mp 273 14333 14339
mp 14209 1288 14340
intro 14341
gen 14342
mp 365 1288 14343
intro 14344
dne 14345
intro 14346
gen 14347
mp 14154 14198 14348
gen 14349
mp 368 14142 14350
intro 14351
imp 107 355
spec 185 0 1288
spec 14353 1 14354
mp 107 14355 3184
gen 14356
mp 356 14352 14357
intro 14358
+ 667 17
= 14360 235
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 322 14365
imp 14366 89
+ 8290 122
= 14368 709
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 4969 14373
imp 14374 89
+ 8290 5
= 14376 709
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 2567 14381
imp 14382 89
imp 14383 2549
imp 14375 14384
+ 8302 17
= 14386 716
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 2694 14391
imp 14392 89
+ 8302 5
= 14394 716
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 13598 14399
imp 14400 89
imp 14401 114
imp 14393 14402
all 14403
= 262 411
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 260 14409
imp 14410 89
= 274 411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 273 14416
imp 14417 89
imp 14418 114
imp 14411 14419
all 14420
all 14421
spec 286 137 1288
spec 14422 288 14423
spec 14404 5 14424
spec 14385 1 14425
imp 2576 14383
+ 8324 5
= 14428 716
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 715 14433
imp 14434 89
imp 725 14435
all 14436
= 304 411
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 293 14442
imp 14443 89
imp 3551 14444
all 14445
all 14446
spec 315 137 1288
spec 14447 122 14448
spec 14437 17 14449
spec 14427 5 14450
mp 331 14451 1288
mp 14367 14426 14452
spec 14427 1 14450
mp 343 14454 1288
mp 14060 14453 14455
intro 14456
intro 14457
gen 14458
gen 14459
gen 14460
gen 14461
gen 14462
mp 350 14359 14463
intro 14464
mp 301 1288 14103
intro 14466
dne 14467
mp 293 1288 14468
spec 14362 1 1288
= 14115 1
subst 14471 295 137 8062 14122
mp 305 14470 14472
intro 14473
mp 14364 1288 14474
intro 14475
gen 14476
mp 298 8053 14477
intro 14478
dne 14479
mp 308 14469 14480
intro 14481
intro 14482
gen 14483
gen 14484
gen 14485
gen 14486
mp 316 14465 14487
intro 14488
imp 246 89
all 14490
= 242 14261
= 1381 1379
imp 14493 13358
= 8890 13
= 235 5
imp 14495 14496
all 14497
spec 46 122 1288
spec 14498 17 14499
spec 14494 241 14500
+ 2250 137
= 14502 1
+ 1927 122
+ 2250 122
= 14504 14505
imp 535 2549
imp 131 14507
spec 224 5 1288
spec 14508 1 14509
= 410 236
imp 14511 89
all 14512
imp 14513 89
= 234 932
imp 14515 89
all 14516
imp 14517 89
+ 395 122
= 14519 709
+ 1927 137
= 14521 709
imp 14522 214
imp 14520 14523
imp 14518 14524
= 1475 1510
imp 14526 89
all 14527
imp 14528 89
+ 933 137
= 14530 716
+ 4219 235
= 14532 716
imp 14533 214
imp 14531 14534
imp 14529 14535
all 14536
= 3504 904
imp 14538 89
all 14539
imp 14540 89
+ 1511 235
= 14542 411
+ 13676 17
= 14544 411
imp 14545 214
imp 14543 14546
imp 14541 14547
all 14548
all 14549
= 234 1634
imp 14551 89
all 14552
imp 14553 89
+ 1563 122
= 14555 432
* 904 1
+ 14557 17
= 14558 432
imp 14559 214
imp 14556 14560
imp 14554 14561
all 14562
all 14563
all 14564
= 242 1033
= 245 1033
imp 14567 214
imp 14566 14568
imp 240 14569
all 14570
all 14571
all 14572
all 14573
spec 254 235 1288
spec 14574 137 14575
spec 14565 17 14576
spec 14550 122 14577
spec 14537 1 14578
spec 14525 5 14579
mp 14514 14580 1288
mp 246 14581 1288
mp 243 14582 1288
mp 118 14510 14583
= 1475 932
imp 14585 89
all 14586
imp 14587 89
= 14502 709
= 14504 709
imp 14590 535
imp 14589 14591
imp 14588 14592
+ 933 235
= 14594 716
+ 4219 137
= 14596 716
imp 14597 214
imp 14595 14598
imp 4700 14599
all 14600
= 2826 904
imp 14602 89
all 14603
imp 14604 89
+ 1511 709
= 14606 411
imp 14607 14546
imp 14605 14608
all 14609
all 14610
spec 14565 122 14576
spec 14611 17 14612
spec 14601 5 14613
spec 14593 1 14614
mp 240 14615 1288
mp 243 14616 1288
mp 246 14617 1288
mp 214 14584 14618
subst 1185 5 1 14619 7791
subst 441 1 5 14620 1808
refl 14261
law 14622
subst 14506 5 1 14621 14623
= 1 14519
refl 245
law 14626
subst 14625 245 235 1288 14627
subst 5168 245 14261 14624 14628
subst 14503 235 14261 14629 1288
mp 14492 14501 14630
mp 13347 1288 14631
intro 14632
gen 14633
mp 14491 1288 14634
intro 14635
dne 14636
mp 37 1288 14637
intro 14638
gen 14639
mp 265 1288 14640
intro 14641
dne 14642
intro 14643
mp 278 1288 1288
intro 14645
intro 14646
mp 280 1288 14647
intro 14648
dne 14649
mp 278 14644 14650
intro 14651
mp 280 1288 14336
intro 14653
dne 14654
mp 273 14652 14655
intro 14656
mp 281 14657 1288
intro 14658
mp 266 1288 1288
intro 14660
intro 14661
mp 268 1288 14662
intro 14663
dne 14664
mp 266 14659 14665
intro 14666
mp 260 1288 1288
intro 14668
intro 14669
mp 268 1288 14670
intro 14671
dne 14672
mp 260 14667 14673
intro 14674
mp 269 14675 1288
intro 14676
intro 14677
gen 14678
gen 14679
gen 14680
gen 14681
mp 287 14489 14682
intro 14683
s 14502
+ 14685 1
= 14686 14502
imp 14687 89
all 14688
imp 14689 89
spec 191 242 1288
+ 14519 1
= 14692 14502
imp 14693 89
all 14694
imp 14695 89
= 14686 14519
imp 14697 89
all 14698
imp 14699 89
* 932 122
+ 14701 235
s 14702
+ 14703 1
* 932 17
+ 14705 137
= 14704 14706
imp 14707 89
all 14708
imp 14709 89
+ 14706 1
= 14711 5
imp 14712 89
all 14713
imp 14714 89
= 14704 5
imp 14716 89
all 14717
imp 14718 89
imp 14715 14719
imp 14710 14720
* 1510 137
+ 14722 709
s 14723
+ 14724 1
= 14725 17
imp 14726 89
all 14727
imp 14728 89
= 14725 5
imp 14730 89
all 14731
imp 14732 89
imp 118 14733
imp 14729 14734
all 14735
s 242
spec 135 14737 1288
spec 14736 245 14738
spec 14721 242 14739
+ 2250 236
+ 14741 1
= 14742 14519
imp 14743 89
all 14744
imp 14745 89
= 14686 14741
imp 14747 89
all 14748
imp 14749 89
+ 14701 932
= 14704 14751
imp 14752 89
all 14753
imp 14754 89
+ 14751 1
= 14756 5
imp 14757 89
all 14758
imp 14759 89
imp 14760 14719
imp 14755 14761
spec 14736 14297 14738
spec 14762 245 14763
+ 2250 233
+ 14765 1
= 14766 14741
imp 14767 89
all 14768
imp 14769 89
= 14686 14765
imp 14771 89
all 14772
imp 14773 89
+ 14701 236
= 14704 14775
imp 14776 89
all 14777
imp 14778 89
+ 14775 1
= 14780 5
imp 14781 89
all 14782
imp 14783 89
imp 14784 14719
imp 14779 14785
+ 241 256
spec 14736 14787 14738
spec 14786 14297 14788
= 14737 14787
= 14685 1
imp 14791 14719
spec 120 14737 1288
spec 14792 14787 14793
= 1 14765
addS 241 122
law 14796
refl 14787
law 14798
subst 14795 14787 14737 14797 14799
mp 14790 14794 14800
mp 14774 14789 14801
+ 2250 1
= 14803 2250
imp 14804 89
all 14805
imp 14806 89
+ 14701 1
= 14808 14701
imp 14809 89
all 14810
imp 14811 89
+ 14701 5
= 14780 14813
imp 14814 89
all 14815
imp 14816 89
imp 2204 14817
imp 14812 14818
+ 14722 1
= 14820 14722
imp 14821 89
all 14822
imp 14823 89
+ 14722 17
+ 14825 1
+ 14722 5
= 14826 14827
imp 14828 89
all 14829
imp 14830 89
imp 118 14831
imp 14824 14832
all 14833
+ 3525 1
= 14835 122
imp 14836 89
all 14837
imp 14838 89
+ 3525 17
+ 14840 1
= 14841 145
imp 14842 89
all 14843
imp 14844 89
imp 118 14845
imp 14839 14846
all 14847
all 14848
spec 154 241 1288
spec 14849 241 14850
spec 14834 256 14851
spec 14819 233 14852
spec 102 241 1288
mp 14807 14853 14854
mp 240 14855 1288
mp 14770 14802 14856
mp 14750 14764 14857
+ 395 1
= 14859 14519
imp 14860 89
all 14861
imp 14862 89
= 14742 395
imp 14864 89
all 14865
imp 14866 89
= 14756 14705
imp 14868 89
all 14869
imp 14870 89
+ 14705 1
= 14872 5
imp 14873 89
all 14874
imp 14875 89
imp 14876 14760
imp 14871 14877
+ 14722 1510
+ 14879 1
= 14880 17
imp 14881 89
all 14882
imp 14883 89
= 14880 5
imp 14885 89
all 14886
imp 14887 89
imp 118 14888
imp 14884 14889
all 14890
spec 135 14297 1288
spec 14891 244 14892
spec 14878 245 14893
* 236 178
+ 14895 1
= 14896 395
imp 14897 89
all 14898
imp 14899 89
= 14742 14895
imp 14901 89
all 14902
imp 14903 89
* 932 256
= 14756 14905
imp 14906 89
all 14907
imp 14908 89
+ 14905 1
= 14910 5
imp 14911 89
all 14912
imp 14913 89
imp 14914 14760
imp 14909 14915
spec 14891 14293 14892
spec 14916 244 14917
= 14297 14293
= 14741 1
imp 14920 14760
spec 120 14297 1288
spec 14921 14293 14922
= 1 14895
mulS 233 5
law 14925
refl 14293
law 14927
subst 14924 14293 14297 14926 14928
mp 14919 14923 14929
mp 14904 14918 14930
= 1475 236
imp 14932 89
all 14933
imp 14934 89
= 3504 932
imp 14936 89
all 14937
imp 14938 89
= 14910 933
imp 14940 89
all 14941
imp 14942 89
imp 3257 14943
imp 14939 14944
= 2826 1510
imp 14946 89
all 14947
imp 14948 89
+ 5060 1
= 14950 1511
imp 14951 89
all 14952
imp 14953 89
imp 118 14954
imp 14949 14955
all 14956
= 2839 122
imp 14958 89
all 14959
imp 14960 89
+ 13394 1
= 14962 158
imp 14963 89
all 14964
imp 14965 89
imp 118 14966
imp 14961 14967
all 14968
all 14969
spec 167 233 1288
spec 14970 233 14971
spec 14957 6 14972
spec 14945 1 14973
spec 102 233 1288
mp 14935 14974 14975
mp 196 14976 1288
mp 14900 14931 14977
mp 14867 14894 14978
= 245 245
spec 14861 17 1288
mp 14980 14981 14627
intro 14982
mp 14863 14979 14983
mp 14746 14858 14984
mp 14700 14740 14985
= 245 242
= 14519 1
imp 14988 14715
spec 120 245 1288
spec 14989 242 14990
= 1 14502
refl 242
law 14993
subst 14992 242 235 1288 14994
subst 14988 235 242 14995 1288
mp 14987 14991 14996
mp 14696 14986 14997
mp 14690 14691 14998
intro 14999
imp 214 89
spec 231 1 1288
spec 230 5 15002
mp 15001 15003 1288
mp 196 15000 15004
intro 15005
dne 15006
intro 15007
intro 15008
intro 15009
gen 15010
gen 15011
gen 15012
gen 15013
gen 15014
gen 15015
mp 255 14684 15016
intro 15017
imp 441 89
spec 219 5 3215
imp 543 535
spec 216 5 1288
spec 15021 1 15022
mp 210 15023 1288
mp 214 15020 15024
subst 441 1 5 1288 1808
mp 114 5439 15026
mp 118 1288 15027
intro 15028
mp 15019 15025 15029
intro 15030
gen 15031
gen 15032
mp 232 15018 15033
intro 15034
spec 7456 1 7457
spec 3259 5 15036
spec 7759 1 7760
mp 118 15038 1288
mp 197 15039 1288
mp 196 15037 15040
mp 214 15041 1288
mp 7446 7447 15042
intro 15043
dne 15044
intro 15045
intro 15046
gen 15047
gen 15048
mp 225 15035 15049
intro 15050
mp 202 12867 1288
spec 3458 1 1288
+ 233 5
= 15054 1
= 1 143
refl 145
law 15057
subst 15056 145 17 1288 15058
subst 1171 17 145 15059 2996
= 15054 138
+ 51 1379
+ 122 203
+ 137 6
= 1 15064
= 15064 1
+ 122 351
+ 137 1270
= 15068 1
+ 51 123
+ 51 3699
= 15071 351
spec 9115 1 9116
refl 15070
law 15074
subst 15072 123 1379 15073 15075
+ 137 351
+ 51 138
= 15077 15078
spec 9127 51 9128
spec 15079 1 15080
subst 15069 15070 15062 15076 15081
= 15064 138
refl 15063
law 15084
subst 15083 203 351 11356 15085
subst 15066 15067 15062 15082 15086
subst 15065 15063 15062 15087 15085
+ 1376 1
+ 8858 5
= 15090 1
+ 8858 1
= 15092 15078
spec 10745 122 10746
spec 15093 1 15094
subst 15091 15070 15062 15076 15095
= 15054 13
refl 410
law 15098
subst 15097 256 1376 9744 15099
subst 15055 15089 15062 15096 15100
subst 15055 15062 15063 15088 15101
subst 15061 203 5 12106 15102
subst 15055 145 17 15060 15103
mp 3250 15053 15104
intro 15105
mp 3460 1288 15106
intro 15107
gen 15108
mp 206 15052 15109
intro 15110
dne 15111
mp 3253 1288 15112
intro 15113
= 122 123
= 1 9730
refl 11314
law 15117
subst 15116 11314 17 11724 15118
subst 15115 0 1 12870 15119
subst 1378 25 5 1288 15120
mp 37 1288 15121
intro 15122
dne 15123
mp 3253 1288 15124
intro 15125
mp 202 15114 15126
intro 15127
dne 15128
mp 3253 1288 15129
intro 15130
gen 15131
mp 117 1288 15132
intro 15133
dne 15134
intro 15135
intro 15136
gen 15137
gen 15138
mp 221 15051 15139
intro 15140
imp 196 89
= 8 178
imp 15143 89
all 15144
imp 15145 89
imp 15142 15146
all 15147
imp 216 15148
all 15149
imp 107 89
imp 15151 12898
all 15152
ind 216
mp 107 1288 3184
intro 15155
dne 15156
intro 15157
gen 15158
mp 15153 15154 15159
= 25 256
imp 15161 89
all 15162
imp 15163 89
spec 185 1 1288
spec 184 17 15165
imp 12956 580
spec 15167 1 1288
imp 758 6303
spec 185 17 1288
spec 15169 1 15170
mp 131 15171 1288
subst 2194 203 5 12106 15172
mp 3253 1288 15173
intro 15174
mp 543 15168 15175
mp 535 15166 15176
subst 12952 203 5 12106 15177
mp 15164 1288 15178
intro 15179
gen 15180
mp 206 15052 15181
intro 15182
dne 15183
mp 15146 1288 15184
intro 15185
spec 107 6 1288
subst 12881 0 1 12870 15187
mp 15146 1288 15188
intro 15189
mp 202 15186 15190
intro 15191
dne 15192
intro 15193
gen 15194
intro 15195
gen 15196
mp 15150 15160 15197
mp 217 15141 15198
intro 15199
= 203 0
imp 15201 89
= 6 203
imp 15203 89
all 15204
imp 15205 89
imp 15202 15206
imp 208 15207
all 15208
= 0 203
imp 15210 89
all 15211
imp 15212 89
imp 2337 15213
ind 208
mp 15214 15215 2479
= 203 203
spec 15204 1 1288
refl 203
law 15219
mp 15217 15218 15220
intro 15221
intro 15222
intro 15223
gen 15224
mp 15209 15216 15225
mp 209 15200 15226
intro 15227
mp 196 15037 1288
spec 120 1 1288
spec 119 5 15230
subst 1185 5 1 1288 7791
mp 441 15231 15232
mp 214 15229 15233
mp 7446 7447 15234
intro 15235
intro 15236
gen 15237
gen 15238
mp 200 15228 15239
intro 15240
nz 1
law 15242
+ 5 203
= 15244 11312
= 1793 2158
imp 15246 2304
= 2621 13
= 178 5
imp 15248 15249
all 15250
spec 46 203 1288
spec 15251 0 15252
spec 15247 5 15253
+ 17 6
= 15255 1
= 1 11314
refl 11312
law 15258
subst 15257 11312 5 11318 15259
subst 11293 5 11312 15260 1288
+ 17 1270
= 15262 1
+ 17 351
= 15264 11301
spec 8968 51 8969
spec 15265 1 15266
subst 15263 10210 11290 11300 15267
= 15255 25
refl 15244
law 15270
subst 15269 203 351 11356 15271
subst 15256 10209 11290 15268 15272
subst 15256 11290 7 11333 15273
subst 15256 7 11312 15261 15274
mp 15245 15254 15275
mp 15201 15243 15276
mp 89 1288 15277
intro 15278
gen 15279
mp 189 1288 15280
intro 15281
dne 15282
intro 15283
gen 15284
mp 192 15241 15285
intro 15286
spec 13238 1 1288
+ 256 5
= 15289 203
= 1 145
refl 25
law 15292
subst 15291 25 5 1288 15293
subst 1185 5 25 15294 7791
= 15289 1
+ 51 42
s 25
s 145
= 1 15299
= 15299 1
+ 42 51
+ 968 51
= 15303 1
+ 1 1335
spec 10211 17 10213
+ 1 11309
+ 5 9726
= 15308 8
refl 15307
law 15310
subst 15309 11309 1335 11719 15311
+ 968 1
= 15313 8966
spec 22 17 8658
spec 15314 51 15315
subst 15304 15307 15305 15312 15316
subst 15304 15305 15297 15306 15317
s 42
= 1 15303
+ 42 0
s 15321
+ 968 0
s 15323
= 15324 203
add0 42
law 15326
refl 15322
law 15328
subst 15325 15321 42 15327 15329
addS 42 0
law 15331
subst 15304 15322 15319 15330 15332
refl 15302
law 15334
subst 15320 15302 15319 15333 15335
= 15299 203
spec 7202 1 7203
refl 15298
law 15339
subst 15337 25 42 15338 15340
subst 15301 15319 15302 15336 15341
subst 15301 15302 15297 15318 15342
subst 15300 15298 15297 15343 15340
+ 1376 5
= 15345 1
+ 51 145
= 15347 351
refl 11301
law 15349
subst 15348 25 42 15338 15350
= 15089 15070
spec 10745 17 10746
spec 15352 1 15353
subst 15346 11301 15297 15351 15354
= 15289 13
refl 179
law 15357
subst 15356 178 1335 11734 15358
subst 15296 3698 15297 15355 15359
subst 15296 15297 15298 15344 15360
subst 15290 25 5 15295 15361
mp 180 15288 15362
intro 15363
mp 13240 1288 15364
intro 15365
gen 15366
mp 117 1288 15367
intro 15368
dne 15369
intro 15370
gen 15371
gen 15372
mp 186 15287 15373
intro 15374
spec 140 1 1288
+ 123 5
= 15377 18
= 9443 123
= 3699 122
imp 15379 15380
= 6917 8
= 6916 5
imp 15382 15383
all 15384
spec 40 123 1288
spec 15385 17 15386
spec 15381 5 15387
+ 3699 17
= 15389 1
+ 1 968
+ 143 5
= 1 15392
= 15392 1
+ 5683 5
= 15395 1
+ 5 1379
spec 32 122 8984
+ 17 3699
= 15399 25
refl 8966
law 15401
subst 15400 123 1379 15073 15402
+ 5683 1
+ 17 138
= 15404 15405
spec 8615 122 8616
spec 15406 1 15407
subst 15396 8966 15397 15403 15408
subst 15396 15397 15391 15398 15409
= 15392 13
spec 9115 5 9116
refl 169
law 15413
subst 15411 145 968 15412 15414
subst 15394 15313 15391 15410 15415
subst 15393 169 15391 15416 15414
+ 1379 5
+ 1380 17
= 15419 1
+ 1 145
+ 5 143
= 15422 8
refl 15421
law 15424
subst 15423 145 968 15412 15425
+ 1380 1
= 15427 9136
spec 22 122 8658
spec 15428 5 15429
subst 15420 15421 15391 15426 15430
= 15389 42
refl 15377
law 15433
subst 15432 123 1379 15073 15434
subst 15390 15418 15391 15431 15435
subst 15390 15391 169 15417 15436
subst 15390 169 18 1288 15437
mp 15378 15388 15438
mp 124 15376 15439
intro 15440
mp 142 1288 15441
intro 15442
gen 15443
mp 172 1288 15444
intro 15445
dne 15446
intro 15447
gen 15448
gen 15449
gen 15450
mp 177 15375 15451
intro 15452
* 235 122
+ 15454 1
= 15455 156
imp 15456 89
all 15457
imp 15458 89
* 709 137
+ 15460 1
= 15461 15454
imp 15462 89
all 15463
imp 15464 89
+ 9351 9222
+ 15454 15466
= 15467 156
spec 15463 15466 1288
+ 9376 64
+ 15460 15470
= 15471 9867
= 1 8498
refl 672
law 15474
subst 15473 672 137 1288 15475
subst 1403 137 672 15476 8061
* 8498 5
+ 9376 15478
+ 15460 15479
* 8498 1
= 15480 15481
= 1 3699
refl 123
law 15484
subst 15483 123 17 1288 15485
subst 1171 17 123 15486 2996
= 15480 1
+ 9351 9491
+ 8539 15489
+ 64 15490
* 672 123
* 8498 3699
= 1 15493
= 15493 1
* 1598 1379
+ 17 709
* 15497 1380
= 15498 1
+ 64 9351
+ 8539 9491
+ 15500 15501
+ 9375 9376
* 137 709
+ 8558 15504
+ 15503 15505
= 15506 1
+ 9351 15501
+ 64 15508
+ 9376 15505
+ 9375 15510
= 15511 9394
+ 9376 8585
+ 8558 10730
= 15513 15514
spec 11778 8539 11779
spec 15515 9491 15516
refl 15509
law 15518
subst 15512 15508 15490 15517 15519
+ 15503 1
+ 9375 10730
= 15521 15522
spec 9511 9351 9512
spec 15523 15501 15524
subst 15507 15509 15491 15520 15525
* 5 1379
* 235 1379
+ 15527 15528
* 17 1380
* 709 1380
+ 15530 15531
= 15532 1
+ 15500 15528
+ 15503 15531
= 15535 15521
= 15531 1
+ 8874 15454
+ 9195 15460
= 15539 1
+ 8539 15454
+ 8558 15460
= 15542 8585
spec 9202 122 9203
refl 15541
law 15545
subst 15543 15454 9491 15544 15546
+ 1 15460
= 15539 15548
refl 15538
law 15550
subst 15549 8874 8539 9204 15551
subst 15540 15541 15501 15547 15552
* 709 8
+ 9195 9201
= 15554 15555
* 716 8
* 716 5
+ 15558 11922
= 15557 15559
all 15560
spec 74 235 1288
spec 15561 1 15562
spec 15556 122 15563
subst 15537 15538 15501 15553 15564
refl 15534
law 15566
subst 15536 15528 15501 15565 15567
+ 1 15531
= 15532 15569
= 15530 1
+ 59 9351
+ 69 9376
= 15573 11599
refl 15572
law 15575
subst 15574 59 64 10790 15576
spec 8726 1 8727
spec 72 122 15578
subst 15571 15572 15500 15577 15579
refl 15529
law 15581
subst 15570 15527 15500 15580 15582
subst 15533 15534 15502 15568 15583
* 15497 1
+ 70 9201
= 15585 15586
* 145 1
+ 509 59
= 15588 15589
all 15590
spec 80 5 1288
spec 15591 235 15592
spec 15587 1379 15593
subst 15499 15529 15502 15584 15594
subst 15499 15502 15491 15526 15595
* 1598 123
* 15497 3699
= 15598 15585
refl 15597
law 15600
subst 15599 123 1379 15073 15601
* 1 3699
= 15493 15603
spec 8820 5 8821
refl 15492
law 15606
subst 15604 672 1598 15605 15607
subst 15495 15597 15496 15602 15608
subst 15495 15496 15491 15596 15609
subst 15494 15492 15491 15610 15607
+ 8539 9351
+ 64 15612
+ 9491 15613
+ 8558 9376
+ 9375 15615
+ 15504 15616
= 15617 1
+ 9491 15612
+ 64 15619
+ 15504 15615
+ 9375 15621
= 15622 9394
= 15621 1
+ 9491 9351
+ 8539 15625
+ 15504 9376
+ 8558 15627
= 15628 8585
+ 15504 1
+ 1 15504
= 15630 15631
spec 15 9491 1288
spec 15632 9351 15633
refl 15626
law 15635
subst 15629 15625 15489 15634 15636
+ 15504 8585
+ 8558 15630
= 15638 15639
* 235 716
+ 15641 8
+ 15641 1
+ 5 15643
= 15642 15644
all 15645
spec 34 9491 1288
spec 15646 8539 15647
spec 15640 9351 15648
subst 15624 15626 15490 15637 15649
refl 15620
law 15651
subst 15623 15619 15490 15650 15652
+ 15504 9394
+ 9375 15630
= 15654 15655
spec 15646 64 15647
spec 15656 15612 15657
subst 15618 15620 15491 15653 15658
* 672 1
+ 9351 15660
+ 9491 15661
+ 15504 15479
= 15663 15630
= 15479 1
+ 64 8539
+ 9351 15666
+ 9375 8558
+ 9376 15668
= 15669 1
+ 9351 8539
+ 64 15671
+ 9376 8558
+ 9375 15673
= 15674 9394
spec 11600 8539 11601
refl 15672
law 15677
subst 15675 15671 15612 15676 15678
+ 9376 9394
= 15680 15522
spec 11778 64 11779
spec 15681 8539 15682
subst 15670 15672 15613 15679 15683
= 15479 10730
= 15478 1
* 1598 1
* 15497 5
= 15688 1
+ 59 8874
+ 69 9195
= 15691 1
+ 64 8874
+ 9375 9195
= 15694 9394
refl 15693
law 15696
subst 15695 8874 8539 9204 15697
= 15691 9208
refl 15690
law 15700
subst 15699 59 64 10790 15701
subst 15692 15693 15666 15698 15702
spec 15587 1 15593
subst 15689 15690 15666 15703 15704
= 15478 64
refl 15660
law 15707
subst 15706 672 1598 15605 15708
subst 15686 15687 15666 15705 15709
refl 15661
law 15711
subst 15685 15660 15666 15710 15712
subst 15665 15667 15613 15684 15713
refl 15662
law 15715
subst 15664 15661 15613 15714 15716
+ 1 15479
= 15480 15718
+ 15454 15661
refl 15720
law 15721
subst 15719 15454 9491 15544 15722
subst 15488 15662 15614 15717 15723
subst 15488 15614 15491 15659 15724
subst 15488 15491 15492 15611 15725
subst 15482 123 17 15487 15726
subst 15472 672 137 15477 15727
mp 15468 15469 15728
intro 15729
mp 15465 1288 15730
intro 15731
gen 15732
mp 126 1288 15733
intro 15734
dne 15735
mp 15459 1288 15736
intro 15737
gen 15738
mp 141 1288 15739
intro 15740
dne 15741
intro 15742
intro 15743
gen 15744
gen 15745
gen 15746
gen 15747
mp 168 15453 15748
intro 15749
+ 235 122
+ 15751 1
= 15752 143
imp 15753 89
all 15754
imp 15755 89
+ 709 137
+ 15757 1
= 15758 15751
imp 15759 89
all 15760
imp 15761 89
+ 15751 8
= 15763 143
spec 15760 8 1288
+ 15757 18
= 15766 1379
+ 8498 1
= 15766 15768
= 15766 1
+ 122 235
+ 5 15771
+ 1 15772
+ 672 123
+ 8498 3699
= 1 15775
= 15775 1
+ 1598 1379
+ 15497 1380
= 15779 1
+ 1 15771
+ 5 15781
spec 32 15771 8984
+ 235 1379
+ 5 15784
+ 709 1380
+ 17 15786
= 15787 25
= 15786 1
+ 1 15751
+ 5 15757
= 15791 8
spec 8820 122 8821
refl 15790
law 15794
subst 15792 15751 15771 15793 15795
+ 709 8
+ 5 1061
= 15797 15798
+ 716 8
+ 5 3898
= 15800 15801
all 15802
spec 34 235 1288
spec 15803 1 15804
spec 15799 122 15805
subst 15789 15790 15781 15796 15806
refl 15785
law 15808
subst 15788 15784 15781 15807 15809
+ 15497 1
+ 17 1061
= 15811 15812
spec 8615 235 8616
spec 15813 1379 15814
subst 15780 15785 15782 15810 15815
subst 15780 15782 15773 15783 15816
+ 1598 123
+ 15497 3699
= 15819 15811
refl 15818
law 15821
subst 15820 123 1379 15073 15822
+ 1 3699
= 15775 15824
refl 15774
law 15826
subst 15825 672 1598 15605 15827
subst 15777 15818 15778 15823 15828
subst 15777 15778 15773 15817 15829
subst 15776 15774 15773 15830 15827
+ 15771 13
+ 5561 8667
= 15833 1
+ 1 1598
+ 122 15835
+ 5 15497
+ 137 15837
= 15838 1
+ 122 1598
+ 1 15840
+ 137 15497
+ 5 15842
= 15843 8
+ 137 25
= 15845 15405
spec 9127 5 9128
spec 15846 235 15847
refl 15841
law 15849
subst 15844 15840 15772 15848 15850
spec 9137 1598 9138
subst 15839 15841 15773 15851 15852
+ 235 13
+ 122 15854
+ 709 8667
+ 137 15856
= 15857 138
= 15856 1
+ 1 672
+ 5 8498
= 15861 8
refl 15860
law 15863
subst 15862 672 1598 15605 15864
spec 15799 5 15805
subst 15859 15860 15835 15865 15866
refl 15855
law 15868
subst 15858 15854 15835 15867 15869
+ 5561 1
+ 137 1061
= 15871 15872
+ 672 1
= 15874 9124
all 15875
spec 23 122 1288
spec 15876 235 15877
spec 15873 13 15878
subst 15834 15855 15836 15870 15879
subst 15834 15836 15773 15853 15880
+ 15771 8
+ 5561 18
= 15883 15871
refl 15882
law 15885
subst 15884 8 13 8926 15886
+ 1 18
= 15766 15888
refl 15763
law 15890
subst 15889 15751 15771 15793 15891
subst 15770 15882 15832 15887 15892
subst 15770 15832 15773 15881 15893
subst 15770 15773 15774 15831 15894
subst 15769 123 17 15487 15895
subst 15767 672 137 15477 15896
mp 15764 15765 15897
intro 15898
mp 15762 1288 15899
intro 15900
gen 15901
mp 126 1288 15902
intro 15903
dne 15904
mp 15756 1288 15905
intro 15906
gen 15907
mp 141 1288 15908
intro 15909
dne 15910
intro 15911
intro 15912
gen 15913
gen 15914
gen 15915
gen 15916
mp 155 15750 15917
intro 15918
= 9135 17
spec 13150 8 1288
+ 235 18
= 15922 1
= 15922 13
= 1 6916
subst 15925 3699 122 1288 7031
subst 1388 122 3699 15926 3324
+ 1 1380
+ 6916 5
= 1 15929
= 15929 1
+ 7199 5
= 15932 1
+ 5 1381
spec 32 137 8984
+ 17 672
= 15936 25
spec 8891 1 8892
refl 9136
law 15939
subst 15937 138 1381 15938 15940
+ 7199 1
+ 17 1028
= 15942 15943
spec 8615 137 8616
spec 15944 1 15945
subst 15933 9136 15934 15941 15946
subst 15933 15934 15928 15935 15947
= 15929 13
spec 8891 5 8892
refl 9443
law 15951
subst 15949 3699 1380 15950 15952
subst 15931 15427 15928 15948 15953
subst 15930 9443 15928 15954 15952
+ 137 13
+ 235 8667
= 15957 1
+ 5 6916
= 15959 8
refl 15824
law 15961
subst 15960 3699 1380 15950 15962
all 15799
spec 34 137 1288
spec 15964 1 15965
spec 9126 5 15966
subst 15958 15824 15928 15963 15967
= 15922 1028
refl 9135
law 15970
subst 15969 8 13 8926 15971
subst 15923 15956 15928 15968 15972
subst 15923 15928 9443 15955 15973
subst 15924 3699 122 15927 15974
subst 15923 123 17 15487 15975
mp 15920 15921 15976
intro 15977
mp 13152 1288 15978
intro 15979
gen 15980
mp 126 1288 15981
intro 15982
dne 15983
mp 8194 1288 15984
intro 15985
gen 15986
mp 126 1288 15987
intro 15988
dne 15989
intro 15990
intro 15991
gen 15992
gen 15993
gen 15994
mp 136 15919 15995
intro 15996
= 11312 1
spec 116 0 1288
= 11314 1
subst 16000 5 1 1288 11318
mp 15998 15999 16001
intro 16002
intro 16003
gen 16004
gen 16005
mp 121 15997 16006
intro 16007
= 11339 203
spec 110 51 1288
= 1 6
subst 16011 203 351 11356 15220
subst 11342 351 203 16012 11341
mp 16009 16010 16013
intro 16014
gen 16015
mp 113 16008 16016
intro 16017
spec 105 1 1288
spec 3 1 1288
mp 3 16019 16020
intro 16021
gen 16022
mp 108 16018 16023
intro 16024
= 2158 1
spec 100 0 1288
mp 16026 16027 11346
intro 16028
gen 16029
mp 103 16025 16030
intro 16031
spec 95 1 1288
mp 56 16033 9281
intro 16034
gen 16035
mp 98 16032 16036
intro 16037
spec 90 51 1288
mp 53 16039 8771
intro 16040
gen 16041
mp 93 16038 16042
intro 16043
* 69 203
* 5 203
* 17 16046
= 16045 16047
imp 84 16048
all 16049
* 59 0
* 1 0
* 5 16052
= 16051 16053
ind 84
* 69 0
= 16056 1
* 5 0
= 3414 70
= 1 16058
mul0 1
law 16061
refl 16052
law 16063
subst 16060 16052 0 16062 16064
refl 16058
law 16066
subst 16059 0 16052 16065 16067
= 1 3414
mul0 5
law 16070
subst 16069 16058 0 16071 16067
subst 2530 16058 16053 16068 16072
mul0 59
law 16074
subst 16057 0 16053 16073 16075
mp 16054 16055 16076
* 565 6
= 16078 1
+ 82 69
* 565 5
+ 16081 565
= 16082 1
+ 83 69
+ 12029 565
= 16085 1
+ 59 5
* 17 16087
+ 69 17
* 122 16089
= 16090 509
* 17 6
= 1 16092
mulS 5 1
law 16094
refl 16046
law 16096
subst 16093 16046 16087 16095 16097
refl 16088
law 16099
subst 16091 16087 16046 16098 16100
= 1 16090
+ 69 1
* 122 16103
+ 12029 509
= 16104 16105
spec 9577 59 9578
spec 16106 5 16107
subst 16102 16088 16084 16108 16100
subst 16086 16088 16047 16101 16109
= 16082 11095
refl 16080
law 16112
subst 16111 82 83 1288 16113
subst 16083 16084 16047 16110 16114
mulS 69 1
law 16116
subst 16079 16080 16047 16115 16117
intro 16118
gen 16119
mp 16050 16077 16120
gen 16121
gen 16122
mp 87 16044 16123
intro 16124
+ 122 17
* 16126 5
= 16127 1
* 1 18
* 5 16126
= 16130 1
+ 10698 64
+ 9351 9375
= 16133 1
+ 70 64
+ 158 9375
= 16136 3373
spec 66 1 1288
spec 65 5 16138
refl 16135
law 16140
subst 16137 64 59 16139 16141
+ 1 9375
= 16133 16143
spec 65 17 16138
refl 16132
law 16146
subst 16144 10698 70 16145 16147
subst 16134 16135 77 16142 16148
* 5 123
+ 9351 59
= 16150 16151
spec 73 17 8763
spec 16152 5 16153
subst 16131 16132 77 16149 16154
* 16126 1
* 1 16126
= 16156 16157
spec 66 18 1288
spec 16158 1 16159
subst 16128 16129 77 16155 16160
gen 16161
gen 16162
gen 16163
mp 81 16125 16164
intro 16165
* 17 15244
* 17 203
+ 69 16168
= 16167 16169
imp 72 16170
all 16171
* 5 2158
+ 59 16058
= 16173 16174
ind 72
* 17 11312
= 16177 1
= 69 1
+ 59 0
+ 69 0
= 16181 16103
refl 16180
law 16183
subst 16182 0 16058 16072 16184
= 1 16181
add0 59
law 16187
subst 16186 16180 59 16188 16184
subst 16179 16180 16174 16185 16189
= 16177 70
refl 16173
law 16192
subst 16191 2158 1 11346 16193
subst 16178 59 16174 16190 16194
mp 16175 16176 16195
* 122 15255
= 16197 1
* 17 9
s 18
* 122 16200
= 16201 1
+ 68 17
* 122 18
+ 16204 122
= 16205 1
+ 71 17
+ 565 158
+ 16208 122
= 16209 1
+ 70 17
+ 69 16211
+ 158 122
+ 565 16213
+ 565 1
= 16214 16215
* 122 6
= 1 16217
mulS 17 1
law 16219
refl 16168
law 16221
subst 16218 16168 16211 16220 16222
refl 16212
law 16224
subst 16216 16211 16168 16223 16225
+ 16208 1
+ 565 3373
= 16227 16228
+ 9346 5
+ 16230 1
+ 9346 8
= 16231 16232
all 16233
spec 23 69 1288
spec 16234 70 16235
spec 16229 17 16236
subst 16210 16212 16169 16226 16237
= 16205 1379
refl 16203
law 16240
subst 16239 68 71 1288 16241
subst 16206 16207 16169 16238 16242
mulS 17 8
law 16244
subst 16202 16203 16169 16243 16245
= 16197 509
addS 5 1
law 16248
refl 16167
law 16250
subst 16247 15244 9 16249 16251
subst 16198 16199 16169 16246 16252
intro 16253
gen 16254
mp 16172 16196 16255
gen 16256
gen 16257
mp 75 16166 16258
intro 16259
= 16046 14049
imp 65 16261
all 16262
= 16052 48
ind 65
= 16058 1
subst 3442 48 0 3440 3444
subst 16266 0 48 16267 16062
mp 16264 16265 16268
= 16092 1
= 16089 1
+ 64 5
* 6 17
= 1 16273
spec 62 1 1288
spec 61 5 16275
refl 14049
law 16277
subst 16274 14049 16272 16276 16278
= 16089 42
refl 16087
law 16281
subst 16280 59 64 1288 16282
subst 16271 16272 14049 16279 16283
subst 16270 16087 14049 16284 16095
intro 16285
gen 16286
mp 16263 16269 16287
gen 16288
mp 67 16260 16289
intro 16290
* 6 203
+ 16046 203
= 16292 16293
imp 61 16294
all 16295
+ 16052 0
= 14180 16297
ind 61
= 14184 1
+ 16058 0
= 1 16301
add0 16052
law 16303
refl 16297
law 16305
subst 16302 16297 16052 16304 16306
subst 2530 16052 16297 16307 16065
subst 16300 0 16297 16308 14188
mp 16298 16299 16309
* 178 6
= 16311 1
+ 11564 178
= 16313 1
+ 60 6
+ 69 5
+ 16316 178
= 16317 1
+ 60 5
s 16319
+ 16316 17
s 16321
= 16322 1
+ 16087 1
s 16324
+ 16089 5
s 16326
= 16327 1
+ 16087 203
+ 16089 6
= 16330 1793
refl 16329
law 16332
subst 16331 16087 16046 16098 16333
= 1 16330
addS 16087 1
law 16336
subst 16335 16329 16325 16337 16333
subst 16328 16329 16293 16334 16338
= 16322 203
+ 16316 1
+ 16103 5
= 16341 16342
+ 655 1
+ 16215 5
= 16344 16345
all 16346
spec 29 59 1288
spec 16347 1 16348
spec 16343 5 16349
refl 16320
law 16351
subst 16340 16319 16324 16350 16352
subst 16323 16325 16293 16339 16353
addS 60 5
law 16355
subst 16318 16320 16293 16354 16356
= 16313 2621
subst 16358 58 60 1288 14307
subst 16314 16315 16293 16357 16359
mulS 6 1
law 16361
subst 16312 14305 16293 16360 16362
intro 16363
gen 16364
mp 16296 16310 16365
gen 16366
mp 63 16291 16367
intro 16368
* 51 203
= 16370 203
imp 56 16371
all 16372
= 2073 0
ind 56
mp 16374 16375 2138
* 51 6
= 16377 1
+ 55 51
+ 380 51
= 16380 1
+ 55 0
s 16382
+ 380 0
s 16384
= 16385 1
s 55
= 381 203
refl 16387
law 16389
subst 16388 55 1 1288 16390
= 16385 203
add0 55
law 16393
refl 16383
law 16395
subst 16392 16382 55 16394 16396
subst 16386 16387 203 16391 16397
addS 55 0
law 16399
subst 16381 16383 203 16398 16400
mulS 51 1
law 16402
subst 16378 16379 203 16401 16403
intro 16404
gen 16405
mp 16373 16376 16406
mp 57 16369 16407
intro 16408
= 8709 1
+ 16052 1
+ 16058 5
= 16412 1
= 16412 13
refl 16411
law 16415
subst 16414 16052 0 16062 16416
subst 16413 2 1 16020 16417
mulS 1 0
law 16419
subst 16410 16411 1 16418 16420
gen 16421
mp 54 16409 16422
intro 16423
* 0 203
= 16425 0
imp 49 16426
all 16427
* 0 0
= 16429 0
ind 49
mul0 0
law 16432
mp 16430 16431 16433
* 0 6
= 16435 1
+ 48 0
+ 3441 0
= 16438 1
add0 48
law 16440
subst 16439 48 0 1288 16441
mulS 0 1
law 16443
subst 16436 16437 0 16442 16444
intro 16445
gen 16446
mp 16428 16434 16447
mp 50 16424 16448
intro 16449
= 123 25
imp 16451 13347
= 138 8
= 137 5
imp 16453 16454
all 16455
spec 40 17 1288
spec 16456 5 16457
spec 16452 1 16458
= 145 1
= 968 1
spec 14 5 11340
subst 16461 13 8 16462 1288
subst 16460 42 8 16463 15338
mp 36 16459 16464
intro 16465
gen 16466
gen 16467
gen 16468
mp 47 16450 16469
intro 16470
= 6332 15244
imp 16472 37
imp 38 16473
all 16474
= 11312 2158
imp 16476 114
ind 38
subst 16000 2158 1 11346 1288
subst 2549 11312 1 16479 15260
intro 16480
mp 16477 16478 16481
= 15298 9
inj 25 8
law 16484
+ 122 6
= 16486 1
subst 16487 15244 9 16249 1288
= 1 16486
addS 17 1
law 16490
refl 6332
law 16492
subst 16489 6332 15298 16491 16493
subst 15301 6332 9 16488 16494
mp 16483 16485 16495
mp 36 1288 16496
intro 16497
intro 16498
gen 16499
mp 16475 16482 16500
gen 16501
gen 16502
mp 41 16471 16503
intro 16504
+ 122 18
= 16506 1
+ 16126 5
= 16508 1
+ 8667 1
+ 17 122
+ 16511 1
= 16512 9421
spec 8615 17 8616
spec 16513 1 16514
= 16508 13
spec 7202 5 7203
refl 19
law 16518
subst 16516 18 8667 16517 16519
subst 16509 16510 31 16515 16520
= 1 16508
+ 16126 1
= 16523 9420
spec 9445 5 9446
spec 16524 1 16525
subst 16522 19 20 16526 16519
subst 16507 19 31 16521 16527
gen 16528
gen 16529
gen 16530
mp 35 16505 16531
intro 16532
+ 17 13
+ 145 17
= 1 16535
spec 9445 1 9446
spec 8614 5 16537
refl 26
law 16539
subst 16536 26 16534 16538 16540
= 16506 123
refl 20
law 16543
subst 16542 8 13 8926 16544
subst 16507 16534 26 16541 16545
subst 16509 20 26 16546 16526
gen 16547
gen 16548
gen 16549
mp 30 16533 16550
intro 16551
+ 18 203
+ 17 15244
= 16553 16554
imp 21 16555
all 16556
+ 8 0
+ 5 2158
= 16558 16559
ind 21
+ 18 0
= 16562 1
= 18 25
= 1 11312
refl 2158
law 16566
subst 16565 2158 1 11346 16567
refl 8
law 16569
subst 16564 1 2158 16568 16570
add0 8
law 16572
subst 16563 8 16559 16571 16573
mp 16560 16561 16574
+ 16126 6
= 16576 1
s 19
s 16508
= 16579 1
s 20
s 16506
= 16582 1
+ 17 9
+ 122 16200
= 16585 123
= 1 15255
subst 16587 15244 9 16249 15271
refl 16584
law 16589
subst 16586 9 15244 16588 16590
= 1 16585
addS 17 8
law 16593
subst 16592 16584 16581 16594 16590
subst 16583 16584 16554 16591 16595
= 16579 203
refl 16578
law 16598
subst 16597 19 20 1288 16599
subst 16580 16581 16554 16596 16600
addS 18 1
law 16602
subst 16577 16578 16554 16601 16603
intro 16604
gen 16605
mp 16557 16575 16606
gen 16607
gen 16608
mp 24 16552 16609
intro 16610
= 15244 11285
imp 14 16612
all 16613
= 2158 2
ind 14
+ 0 5
= 1 16617
refl 2
law 16619
subst 16618 2 1 16020 16620
subst 15998 1 2 16621 11346
mp 16615 16616 16622
= 16200 1
s 13
= 1 11288
spec 11 1 1288
spec 10 5 16627
subst 16626 11285 16625 16628 11358
= 16200 203
refl 9
law 16631
subst 16630 8 13 1288 16632
subst 16624 16625 11285 16629 16633
subst 15256 9 11285 16634 16249
intro 16635
gen 16636
mp 16614 16623 16637
gen 16638
mp 16 16611 16639
intro 16640
+ 6 203
s 15244
= 16642 16643
imp 10 16644
all 16645
+ 203 0
= 16647 11343
ind 10
+ 6 0
= 16650 1
subst 15203 1 2158 16568 15220
add0 203
law 16653
subst 16651 203 11343 16652 16654
mp 16648 16649 16655
+ 178 6
= 16657 1
s 7
s 11291
= 16660 1
s 9
s 16200
= 16663 203
refl 16662
law 16665
subst 16664 9 15244 16588 16666
= 16660 203
refl 16659
law 16669
subst 16668 7 9 1288 16670
subst 16661 16662 16643 16667 16671
addS 6 1
law 16673
subst 16658 16659 16643 16672 16674
intro 16675
gen 16676
mp 16646 16656 16677
gen 16678
mp 12 16641 16679
intro 16680
= 2966 203
imp 3 16682
all 16683
= 2155 0
ind 3
mp 16685 16686 2157
+ 0 6
= 16688 1
s 2
s 16617
= 16691 203
refl 16690
law 16693
subst 16692 2 1 1288 16694
addS 0 1
law 16696
subst 16689 16690 203 16695 16697
intro 16698
gen 16699
mp 16684 16687 16700
mp 4 16681 16701"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n1)) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n2 + n0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n1)) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → (n8 = (n7 + (Nat.succ n6)))) → (((((∀ n9 : Nat, ((((Nat.succ n6) * n9) = n0) → False)) → False) → False) → (n8 = n7)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((n0 = (Nat.succ n1)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (Nat.succ 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((n0 = (Nat.succ n1)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((n0 = (Nat.succ n1)) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → (n7 = (n6 + (Nat.succ n5)))) → (((((∀ n8 : Nat, ((((Nat.succ n5) * n8) = n0) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) * n7) = n0) → False)) → False) → (n6 = (n5 + (Nat.succ n4)))) → (((((∀ n7 : Nat, ((((Nat.succ n4) * n7) = n0) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = ((Nat.succ 0) + n0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → False) → (n8 = n7))))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → False) → (n8 = n7))))))))))))) → (n3 = (n2 + n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (Nat.succ n1)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, ((n2 * n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → (n8 = (n7 + (Nat.succ n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) * n9) = n0)) → False) → (n8 = n7))))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((n0 = (Nat.succ n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → (n7 = (n6 + (Nat.succ n5)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → False) → (n7 = n6))))))))))))) → ((n2 = (Nat.succ 0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((n0 = (Nat.succ n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → (n7 = (n6 + (Nat.succ n5)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → False) → (n7 = n6))))))))))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((n0 = (Nat.succ n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → (n7 = (n6 + (Nat.succ n5)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) * n8) = n0)) → False) → (n7 = n6))))))))))))) → (n2 = (Nat.succ 0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n4) * n7) = n0)) → (n6 = (n5 + (Nat.succ n4)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) * n7) = n0)) → False) → (n6 = n5))))))))))))) → (n1 = ((Nat.succ 0) + n0))))))))))) :=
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
