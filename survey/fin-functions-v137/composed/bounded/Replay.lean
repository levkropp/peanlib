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
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
s 0
+ 7 2
v n10
s 9
= 8 10
bot
imp 11 12
all 13
imp 14 12
s 1
+ 16 2
v n3
* 7 18
s 19
= 17 20
imp 21 12
all 22
imp 23 12
v n4
* 2 20
+ 26 1
= 25 27
imp 28 12
all 29
imp 30 12
imp 31 12
imp 24 32
imp 33 12
z
s 35
s 36
+ 37 2
* 36 1
s 39
= 38 40
imp 41 12
all 42
imp 43 12
* 2 40
+ 45 36
= 0 46
imp 47 12
all 48
imp 49 12
imp 50 12
imp 44 51
imp 52 12
v n8
= 8 54
imp 55 12
all 56
imp 57 12
v n17
* 1 59
s 60
+ 61 2
s 7
* 63 18
s 64
= 62 65
imp 66 12
all 67
imp 68 12
* 2 65
+ 70 60
= 25 71
imp 72 12
all 73
imp 74 12
imp 75 12
imp 69 76
imp 77 12
imp 34 78
imp 58 79
all 80
all 81
s 25
+ 83 2
v n6
s 85
* 86 1
s 87
= 84 88
imp 89 12
all 90
imp 91 12
* 2 88
+ 93 25
= 0 94
imp 95 12
all 96
imp 97 12
imp 98 12
imp 92 99
imp 100 12
imp 101 12
imp 82 102
imp 103 12
imp 104 12
imp 53 105
imp 106 12
imp 107 12
all 108
imp 109 12
imp 110 12
all 111
imp 112 12
+ 36 2
= 114 0
imp 115 12
all 116
imp 117 12
= 114 1
imp 118 119
+ 0 2
= 121 36
imp 122 12
all 123
imp 124 12
= 2 35
imp 125 126
imp 127 12
imp 120 128
imp 129 12
+ 36 35
* 131 131
+ 132 36
+ 35 133
* 134 134
+ 135 35
+ 18 136
* 137 137
+ 138 18
+ 36 139
* 140 140
+ 141 36
+ 2 142
* 143 143
+ 144 2
= 0 145
imp 146 12
imp 130 147
imp 148 12
imp 149 12
imp 113 150
imp 151 12
imp 152 12
all 153
imp 154 12
imp 155 12
all 156
imp 157 12
imp 34 158
imp 15 159
all 160
all 161
imp 162 12
imp 6 163
imp 164 12
imp 165 12
all 166
imp 167 12
imp 168 12
all 169
imp 170 12
* 36 0
s 172
= 17 173
imp 174 12
all 175
imp 176 12
* 2 173
+ 178 1
= 18 179
imp 180 12
all 181
imp 182 12
imp 183 12
imp 177 184
imp 185 12
s 18
+ 187 2
= 188 54
imp 189 12
all 190
imp 191 12
v n5
* 187 193
s 194
= 8 195
imp 196 12
all 197
imp 198 12
* 2 195
+ 200 0
= 85 201
imp 202 12
all 203
imp 204 12
imp 205 12
imp 199 206
imp 207 12
s 187
* 209 193
s 210
= 17 211
imp 212 12
all 213
imp 214 12
* 2 211
+ 216 1
= 85 217
imp 218 12
all 219
imp 220 12
imp 221 12
imp 215 222
imp 223 12
+ 18 0
* 225 225
+ 226 18
= 193 227
= 25 5
v n15
s 230
= 8 231
imp 232 12
all 233
imp 234 12
v n9
s 236
= 38 237
imp 238 12
all 239
imp 240 12
* 1 2
= 242 10
imp 243 12
all 244
imp 245 12
= 2 36
imp 247 12
= 2 237
imp 248 249
imp 246 250
all 251
imp 252 12
imp 241 253
imp 254 12
* 237 2
= 256 230
imp 257 12
all 258
imp 259 12
= 256 0
imp 261 12
all 262
imp 263 12
imp 264 12
imp 260 265
imp 266 12
imp 267 12
imp 255 268
imp 269 12
v n21
s 271
v n12
* 272 273
v n14
= 274 275
v n11
v n7
+ 54 278
* 279 279
+ 280 54
+ 236 281
* 282 282
+ 283 236
+ 9 284
* 285 285
+ 286 9
+ 277 287
* 288 288
+ 289 277
+ 273 290
* 291 291
+ 292 273
s 293
+ 294 2
v n18
* 231 296
s 297
= 295 298
imp 299 12
all 300
imp 301 12
v n19
* 2 298
+ 304 293
= 303 305
imp 306 12
all 307
imp 308 12
imp 309 12
imp 302 310
imp 311 12
+ 0 1
* 313 313
+ 314 0
+ 18 315
* 316 316
+ 317 18
+ 25 318
* 319 319
+ 320 25
+ 193 321
* 322 322
+ 323 193
+ 85 324
* 325 325
+ 326 85
s 327
+ 328 2
v n13
s 330
* 331 296
s 332
= 329 333
imp 334 12
all 335
imp 336 12
* 2 333
+ 338 327
= 303 339
imp 340 12
all 341
imp 342 12
imp 343 12
imp 337 344
imp 345 12
* 277 25
* 9 193
+ 236 0
+ 54 18
+ 278 2
+ 85 1
+ 351 352
* 353 353
+ 354 351
+ 350 355
* 356 356
+ 357 350
+ 349 358
* 359 359
+ 360 349
+ 348 361
* 362 362
+ 363 348
+ 347 364
* 365 365
+ 366 347
= 330 367
imp 368 12
imp 346 369
imp 370 12
imp 371 12
imp 312 372
imp 373 12
imp 374 12
imp 276 375
imp 376 12
imp 377 12
all 378
imp 379 12
imp 380 12
all 381
imp 382 12
imp 383 12
all 384
imp 385 12
imp 386 12
all 387
imp 388 12
imp 389 12
all 390
imp 391 12
imp 392 12
all 393
imp 394 12
imp 395 12
all 396
imp 397 12
imp 398 12
all 399
imp 400 12
imp 401 12
all 402
imp 403 12
imp 404 12
all 405
imp 406 12
imp 407 12
all 408
imp 409 12
imp 410 12
all 411
imp 412 12
imp 413 12
all 414
imp 415 12
imp 270 416
imp 270 12
* 7 193
s 419
= 17 420
imp 421 12
all 422
imp 423 12
* 2 420
+ 425 1
= 85 426
imp 427 12
all 428
imp 429 12
imp 430 12
imp 424 431
imp 432 12
+ 0 5
* 434 434
+ 435 0
+ 18 436
* 437 437
+ 438 18
+ 25 439
* 440 440
+ 441 25
+ 193 442
* 443 443
+ 444 193
= 85 445
imp 446 12
all 447
imp 448 12
imp 449 12
all 450
imp 451 12
imp 452 12
all 453
imp 454 12
imp 455 12
all 456
imp 457 12
imp 458 12
all 459
imp 460 12
imp 461 12
all 462
imp 463 12
imp 464 12
imp 433 465
imp 466 12
imp 418 467
imp 468 12
imp 417 469
imp 470 12
imp 34 471
imp 235 472
all 473
all 474
imp 475 12
imp 229 476
imp 477 12
imp 478 12
imp 228 479
imp 480 12
imp 481 12
all 482
imp 483 12
imp 484 12
all 485
imp 486 12
imp 487 12
all 488
imp 489 12
imp 490 12
all 491
imp 492 12
imp 224 493
imp 208 494
imp 192 495
all 496
all 497
all 498
s 193
* 500 0
s 501
= 84 502
imp 503 12
all 504
imp 505 12
* 2 502
+ 507 25
= 18 508
imp 509 12
all 510
imp 511 12
imp 512 12
imp 506 513
imp 514 12
= 193 5
imp 34 464
imp 15 517
all 518
all 519
imp 520 12
imp 516 521
imp 522 12
imp 523 12
all 524
imp 525 12
imp 526 12
all 527
imp 528 12
imp 529 12
imp 515 530
imp 531 12
imp 532 12
imp 499 533
imp 534 12
imp 535 12
imp 186 536
imp 537 12
imp 538 12
imp 171 539
imp 540 12
imp 541 12
all 542
imp 543 12
imp 544 12
all 545
imp 546 12
imp 547 12
all 548
imp 549 12
imp 550 12
all 551
imp 552 12
all 553
all 554
all 555
s 273
= 8 557
imp 558 12
all 559
imp 560 12
* 1 303
s 562
+ 563 2
= 564 65
imp 565 12
all 566
imp 567 12
+ 70 562
= 25 569
imp 570 12
all 571
imp 572 12
imp 573 12
imp 568 574
imp 575 12
imp 34 576
imp 58 577
all 578
all 579
imp 580 102
imp 581 12
imp 582 12
imp 53 583
imp 584 12
imp 585 12
all 586
imp 587 12
imp 588 12
all 589
imp 590 12
imp 591 150
imp 592 12
imp 593 12
all 594
imp 595 12
imp 596 12
all 597
imp 598 12
imp 34 599
imp 561 600
all 601
all 602
imp 603 12
imp 516 604
imp 605 12
imp 606 12
all 607
imp 608 12
imp 609 12
all 610
imp 611 12
* 36 193
s 613
= 84 614
imp 615 12
all 616
imp 617 12
* 2 614
+ 619 25
= 85 620
imp 621 12
all 622
imp 623 12
imp 624 12
imp 618 625
imp 626 12
= 188 9
imp 628 12
all 629
imp 630 12
* 187 54
s 632
= 8 633
imp 634 12
all 635
imp 636 12
* 2 633
+ 638 0
= 236 639
imp 640 12
all 641
imp 642 12
imp 643 12
imp 637 644
imp 645 12
* 209 54
s 647
= 17 648
imp 649 12
all 650
imp 651 12
* 2 648
+ 653 1
= 236 654
imp 655 12
all 656
imp 657 12
imp 658 12
imp 652 659
imp 660 12
s 59
= 8 662
imp 663 12
all 664
imp 665 12
= 256 59
imp 667 12
all 668
imp 669 12
imp 670 265
imp 671 12
imp 672 12
imp 255 673
imp 674 12
imp 675 416
imp 675 12
imp 677 467
imp 678 12
imp 676 679
imp 680 12
imp 34 681
imp 666 682
all 683
all 684
imp 685 12
imp 229 686
imp 687 12
imp 688 12
imp 228 689
imp 690 12
imp 691 12
all 692
imp 693 12
imp 694 12
all 695
imp 696 12
imp 697 12
all 698
imp 699 12
imp 700 12
all 701
imp 702 12
imp 661 703
imp 646 704
imp 631 705
all 706
all 707
all 708
s 278
* 710 193
s 711
= 188 712
imp 713 12
all 714
imp 715 12
* 2 712
+ 717 18
= 85 718
imp 719 12
all 720
imp 721 12
imp 722 12
imp 716 723
imp 724 12
imp 561 517
all 726
all 727
imp 728 12
imp 229 729
imp 730 12
imp 731 12
all 732
imp 733 12
imp 734 12
all 735
imp 736 12
imp 737 12
imp 725 738
imp 739 12
imp 740 12
imp 709 741
imp 742 12
imp 743 12
imp 627 744
imp 745 12
imp 746 12
imp 612 747
imp 748 12
= 8 710
imp 750 12
all 751
imp 752 12
s 54
= 17 754
imp 755 12
all 756
imp 757 12
s 315
+ 759 2
* 10 330
s 761
= 760 762
imp 763 12
all 764
imp 765 12
* 2 762
+ 767 315
= 275 768
imp 769 12
all 770
imp 771 12
imp 772 12
imp 766 773
imp 774 12
+ 25 18
* 776 776
+ 777 25
+ 193 778
* 779 779
+ 780 193
+ 85 781
* 782 782
+ 783 85
+ 278 784
* 785 785
+ 786 278
+ 54 787
* 788 788
+ 789 54
s 790
+ 791 2
* 237 1
s 793
= 792 794
imp 795 12
all 796
imp 797 12
* 2 794
+ 799 790
= 0 800
imp 801 12
all 802
imp 803 12
imp 804 12
imp 798 805
imp 806 12
imp 807 12
imp 775 808
imp 809 12
imp 810 12
all 811
imp 812 12
imp 813 12
all 814
imp 815 12
imp 816 12
all 817
imp 818 12
imp 819 12
all 820
imp 821 12
imp 822 12
all 823
imp 824 12
imp 825 12
all 826
imp 827 12
imp 828 12
all 829
imp 830 12
imp 831 12
all 832
imp 833 12
imp 758 834
imp 753 835
imp 749 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
v n16
s 847
* 848 59
s 849
= 760 850
imp 851 12
all 852
imp 853 12
* 2 850
+ 855 315
= 296 856
imp 857 12
all 858
imp 859 12
imp 860 12
imp 854 861
imp 862 12
+ 9 236
* 864 864
+ 865 9
+ 277 866
* 867 867
+ 868 277
+ 273 869
* 870 870
+ 871 273
+ 330 872
* 873 873
+ 874 330
+ 275 875
* 876 876
+ 877 275
s 878
+ 879 2
* 231 1
s 881
= 880 882
imp 883 12
all 884
imp 885 12
* 2 882
+ 887 878
= 0 888
imp 889 12
all 890
imp 891 12
imp 892 12
imp 886 893
imp 894 12
imp 895 12
imp 863 896
imp 897 12
imp 898 12
all 899
imp 900 12
imp 901 12
all 902
imp 903 12
= 792 882
imp 905 12
all 906
imp 907 12
+ 887 790
= 0 909
imp 910 12
all 911
imp 912 12
imp 913 12
imp 908 914
imp 915 12
imp 916 12
imp 863 917
imp 918 12
imp 919 12
all 920
imp 921 12
imp 922 12
all 923
imp 924 12
= 277 193
= 9 25
= 236 18
= 54 0
= 278 1
= 85 2
imp 931 12
imp 930 932
imp 933 12
imp 934 12
imp 929 935
imp 936 12
imp 937 12
imp 928 938
imp 939 12
imp 940 12
imp 927 941
imp 942 12
imp 943 12
imp 926 944
imp 945 12
imp 925 946
imp 904 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
all 963
= 8 754
imp 965 12
all 966
imp 967 12
* 36 278
s 969
= 760 970
imp 971 12
all 972
imp 973 12
* 2 970
+ 975 315
= 54 976
imp 977 12
all 978
imp 979 12
imp 980 12
imp 974 981
imp 982 12
* 83 1
s 984
= 188 985
imp 986 12
all 987
imp 988 12
* 2 985
+ 990 18
= 0 991
imp 992 12
all 993
imp 994 12
imp 995 12
imp 989 996
imp 997 12
imp 998 12
imp 983 999
imp 1000 12
imp 1001 12
all 1002
imp 1003 12
imp 1004 12
all 1005
imp 1006 12
* 1 230
s 1008
+ 1009 2
= 1010 65
imp 1011 12
all 1012
imp 1013 12
+ 70 1008
= 25 1015
imp 1016 12
all 1017
imp 1018 12
imp 1019 12
imp 1014 1020
imp 1021 12
imp 34 1022
imp 58 1023
all 1024
all 1025
imp 1026 102
imp 1027 12
imp 1028 12
imp 53 1029
imp 1030 12
imp 1031 12
all 1032
imp 1033 12
imp 1034 12
all 1035
imp 1036 12
imp 1037 150
imp 1038 12
imp 1039 12
all 1040
imp 1041 12
imp 1042 12
all 1043
imp 1044 12
imp 1007 1045
imp 968 1046
imp 749 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
= 85 5
= 8 331
imp 1059 12
all 1060
imp 1061 12
v n20
* 1 1063
s 1064
+ 1065 2
= 1066 65
imp 1067 12
all 1068
imp 1069 12
+ 70 1064
= 25 1071
imp 1072 12
all 1073
imp 1074 12
imp 1075 12
imp 1070 1076
imp 1077 12
imp 34 1078
imp 58 1079
all 1080
all 1081
imp 1082 102
imp 1083 12
imp 1084 12
imp 53 1085
imp 1086 12
imp 1087 12
all 1088
imp 1089 12
imp 1090 12
all 1091
imp 1092 12
imp 1093 150
imp 1094 12
imp 1095 12
all 1096
imp 1097 12
imp 1098 12
all 1099
imp 1100 12
imp 34 1101
imp 1062 1102
all 1103
all 1104
imp 1105 12
imp 1058 1106
imp 1107 12
imp 1108 12
all 1109
imp 1110 12
imp 1111 12
all 1112
imp 1113 12
+ 500 2
* 36 85
s 1116
= 1115 1117
imp 1118 12
all 1119
imp 1120 12
* 2 1117
+ 1122 193
= 278 1123
imp 1124 12
all 1125
imp 1126 12
imp 1127 12
imp 1121 1128
imp 1129 12
= 188 277
imp 1131 12
all 1132
imp 1133 12
* 187 236
s 1135
= 8 1136
imp 1137 12
all 1138
imp 1139 12
* 2 1136
+ 1141 0
= 9 1142
imp 1143 12
all 1144
imp 1145 12
imp 1146 12
imp 1140 1147
imp 1148 12
* 209 236
s 1150
= 17 1151
imp 1152 12
all 1153
imp 1154 12
* 2 1151
+ 1156 1
= 9 1157
imp 1158 12
all 1159
imp 1160 12
imp 1161 12
imp 1155 1162
imp 1163 12
s 296
= 8 1165
imp 1166 12
all 1167
imp 1168 12
= 256 296
imp 1170 12
all 1171
imp 1172 12
imp 1173 265
imp 1174 12
imp 1175 12
imp 255 1176
imp 1177 12
imp 1178 416
imp 1178 12
imp 1180 467
imp 1181 12
imp 1179 1182
imp 1183 12
imp 34 1184
imp 1169 1185
all 1186
all 1187
imp 1188 12
imp 229 1189
imp 1190 12
imp 1191 12
imp 228 1192
imp 1193 12
imp 1194 12
all 1195
imp 1196 12
imp 1197 12
all 1198
imp 1199 12
imp 1200 12
all 1201
imp 1202 12
imp 1203 12
all 1204
imp 1205 12
imp 1164 1206
imp 1149 1207
imp 1134 1208
all 1209
all 1210
all 1211
* 754 85
s 1213
= 84 1214
imp 1215 12
all 1216
imp 1217 12
* 2 1214
+ 1219 25
= 278 1220
imp 1221 12
all 1222
imp 1223 12
imp 1224 12
imp 1218 1225
imp 1226 12
imp 1062 517
all 1228
all 1229
imp 1230 12
imp 516 1231
imp 1232 12
imp 1233 12
all 1234
imp 1235 12
imp 1236 12
all 1237
imp 1238 12
imp 1239 12
imp 1227 1240
imp 1241 12
imp 1242 12
imp 1212 1243
imp 1244 12
imp 1245 12
imp 1130 1246
imp 1247 12
imp 1248 12
imp 1114 1249
imp 1250 12
= 8 237
imp 1252 12
all 1253
imp 1254 12
s 500
* 1256 54
s 1257
= 760 1258
imp 1259 12
all 1260
imp 1261 12
* 2 1258
+ 1263 315
= 236 1264
imp 1265 12
all 1266
imp 1267 12
imp 1268 12
imp 1262 1269
imp 1270 12
imp 1271 999
imp 1272 12
imp 1273 12
all 1274
imp 1275 12
imp 1276 12
all 1277
imp 1278 12
= 38 187
imp 1280 12
all 1281
imp 1282 12
= 242 83
imp 1284 12
all 1285
imp 1286 12
= 2 187
imp 248 1288
imp 1287 1289
all 1290
imp 1291 12
imp 1283 1292
imp 1293 12
* 187 2
= 1295 236
imp 1296 12
all 1297
imp 1298 12
= 1295 0
imp 1300 12
all 1301
imp 1302 12
imp 1303 12
imp 1299 1304
imp 1305 12
imp 1306 12
imp 1294 1307
imp 1308 12
* 231 273
= 1310 275
* 1165 271
s 1312
= 760 1313
imp 1314 12
all 1315
imp 1316 12
v n22
* 2 1313
+ 1319 315
= 1318 1320
imp 1321 12
all 1322
imp 1323 12
imp 1324 12
imp 1317 1325
imp 1326 12
* 662 1
s 1328
= 880 1329
imp 1330 12
all 1331
imp 1332 12
* 2 1329
+ 1334 878
= 0 1335
imp 1336 12
all 1337
imp 1338 12
imp 1339 12
imp 1333 1340
imp 1341 12
imp 1342 12
imp 1327 1343
imp 1344 12
imp 1345 12
all 1346
imp 1347 12
imp 1348 12
all 1349
imp 1350 12
imp 1327 917
imp 1352 12
imp 1353 12
all 1354
imp 1355 12
imp 1356 12
all 1357
imp 1358 12
imp 1359 369
imp 1360 12
imp 1361 12
imp 1351 1362
imp 1363 12
imp 1364 12
imp 1311 1365
imp 1366 12
imp 1367 12
all 1368
imp 1369 12
imp 1370 12
all 1371
imp 1372 12
imp 1373 12
all 1374
imp 1375 12
imp 1376 12
all 1377
imp 1378 12
imp 1379 12
all 1380
imp 1381 12
imp 1382 12
all 1383
imp 1384 12
imp 1385 12
all 1386
imp 1387 12
imp 1388 12
all 1389
imp 1390 12
imp 1391 12
all 1392
imp 1393 12
imp 1394 12
all 1395
imp 1396 12
imp 1397 12
all 1398
imp 1399 12
imp 1400 12
all 1401
imp 1402 12
imp 1403 12
all 1404
imp 1405 12
imp 1309 1406
imp 1309 12
* 500 54
s 1409
= 760 1410
imp 1411 12
all 1412
imp 1413 12
* 2 1410
+ 1415 315
= 236 1416
imp 1417 12
all 1418
imp 1419 12
imp 1420 12
imp 1414 1421
imp 1422 12
imp 1423 999
imp 1424 12
imp 1425 12
all 1426
imp 1427 12
imp 1428 12
all 1429
imp 1430 12
imp 1431 465
imp 1432 12
imp 1408 1433
imp 1434 12
imp 1407 1435
imp 1436 12
imp 1279 1437
imp 1255 1438
imp 192 1439
imp 1251 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
imp 1451 12
imp 1057 1452
imp 1453 12
imp 1454 12
imp 964 1455
imp 1456 12
imp 1457 12
imp 846 1458
imp 1459 12
imp 1460 12
imp 556 1461
imp 1462 12
= 273 5
s 303
= 8 1465
imp 1466 12
all 1467
imp 1468 12
v n26
* 1 1470
s 1471
+ 1472 2
= 1473 65
imp 1474 12
all 1475
imp 1476 12
+ 70 1471
= 25 1478
imp 1479 12
all 1480
imp 1481 12
imp 1482 12
imp 1477 1483
imp 1484 12
imp 34 1485
imp 58 1486
all 1487
all 1488
imp 1489 102
imp 1490 12
imp 1491 12
imp 53 1492
imp 1493 12
imp 1494 12
all 1495
imp 1496 12
imp 1497 12
all 1498
imp 1499 12
imp 1500 150
imp 1501 12
imp 1502 12
all 1503
imp 1504 12
imp 1505 12
all 1506
imp 1507 12
imp 34 1508
imp 1469 1509
all 1510
all 1511
imp 1512 12
imp 1464 1513
imp 1514 12
imp 1515 12
all 1516
imp 1517 12
imp 1518 12
all 1519
imp 1520 12
s 277
+ 1522 2
* 36 273
s 1524
= 1523 1525
imp 1526 12
all 1527
imp 1528 12
* 2 1525
+ 1530 277
= 330 1531
imp 1532 12
all 1533
imp 1534 12
imp 1535 12
imp 1529 1536
imp 1537 12
= 188 59
imp 1539 12
all 1540
imp 1541 12
* 187 230
s 1543
= 8 1544
imp 1545 12
all 1546
imp 1547 12
* 2 1544
+ 1549 0
= 847 1550
imp 1551 12
all 1552
imp 1553 12
imp 1554 12
imp 1548 1555
imp 1556 12
* 209 230
s 1558
= 17 1559
imp 1560 12
all 1561
imp 1562 12
* 2 1559
+ 1564 1
= 847 1565
imp 1566 12
all 1567
imp 1568 12
imp 1569 12
imp 1563 1570
imp 1571 12
v n24
s 1573
= 8 1574
imp 1575 12
all 1576
imp 1577 12
= 256 1573
imp 1579 12
all 1580
imp 1581 12
imp 1582 265
imp 1583 12
imp 1584 12
imp 255 1585
imp 1586 12
imp 1587 416
imp 1587 12
imp 1589 467
imp 1590 12
imp 1588 1591
imp 1592 12
imp 34 1593
imp 1578 1594
all 1595
all 1596
imp 1597 12
imp 229 1598
imp 1599 12
imp 1600 12
imp 228 1601
imp 1602 12
imp 1603 12
all 1604
imp 1605 12
imp 1606 12
all 1607
imp 1608 12
imp 1609 12
all 1610
imp 1611 12
imp 1612 12
all 1613
imp 1614 12
imp 1572 1615
imp 1557 1616
imp 1542 1617
all 1618
all 1619
all 1620
+ 10 2
s 275
* 1623 273
s 1624
= 1622 1625
imp 1626 12
all 1627
imp 1628 12
* 2 1625
+ 1630 9
= 330 1631
imp 1632 12
all 1633
imp 1634 12
imp 1635 12
imp 1629 1636
imp 1637 12
= 277 5
imp 1469 517
all 1640
all 1641
imp 1642 12
imp 1639 1643
imp 1644 12
imp 1645 12
all 1646
imp 1647 12
imp 1648 12
all 1649
imp 1650 12
imp 1651 12
imp 1638 1652
imp 1653 12
imp 1654 12
imp 1621 1655
imp 1656 12
imp 1657 12
imp 1538 1658
imp 1659 12
imp 1660 12
imp 1521 1661
imp 1662 12
= 38 847
imp 1664 12
all 1665
imp 1666 12
= 114 230
imp 1668 12
all 1669
imp 1670 12
+ 231 2
= 1672 1623
imp 1673 12
all 1674
imp 1675 12
* 230 2
= 1677 847
imp 1678 12
all 1679
imp 1680 12
= 8 303
imp 1682 12
all 1683
imp 1684 12
* 1 37
s 1686
+ 1687 2
= 1688 65
imp 1689 12
all 1690
imp 1691 12
+ 70 1686
= 25 1693
imp 1694 12
all 1695
imp 1696 12
imp 1697 12
imp 1692 1698
imp 1699 12
imp 34 1700
imp 1685 1701
all 1702
all 1703
= 1523 1329
imp 1705 12
all 1706
imp 1707 12
+ 1334 277
= 0 1709
imp 1710 12
all 1711
imp 1712 12
imp 1713 12
imp 1708 1714
imp 1715 12
imp 1716 12
imp 1704 1717
imp 1718 12
imp 1719 12
imp 53 1720
imp 1721 12
imp 1722 12
all 1723
imp 1724 12
imp 1725 12
all 1726
imp 1727 12
= 8 330
imp 1729 12
all 1730
imp 1731 12
imp 1732 1701
all 1733
all 1734
* 1522 1
s 1736
= 1622 1737
imp 1738 12
all 1739
imp 1740 12
* 2 1737
+ 1742 9
= 0 1743
imp 1744 12
all 1745
imp 1746 12
imp 1747 12
imp 1741 1748
imp 1749 12
imp 1750 12
imp 1735 1751
imp 1752 12
imp 1753 12
imp 53 1754
imp 1755 12
imp 1756 12
all 1757
imp 1758 12
imp 1759 12
all 1760
imp 1761 12
+ 754 2
= 1763 847
imp 1764 12
all 1765
imp 1766 12
imp 1685 1079
all 1768
all 1769
+ 236 36
s 1771
+ 1772 2
= 1773 1329
imp 1774 12
all 1775
imp 1776 12
+ 1334 1771
= 0 1778
imp 1779 12
all 1780
imp 1781 12
imp 1782 12
imp 1777 1783
imp 1784 12
imp 1785 12
imp 1770 1786
imp 1787 12
imp 1788 12
imp 53 1789
imp 1790 12
imp 1791 12
all 1792
imp 1793 12
imp 1794 12
all 1795
imp 1796 12
= 114 278
imp 1798 12
all 1799
imp 1800 12
* 662 275
s 1802
= 760 1803
imp 1804 12
all 1805
imp 1806 12
* 2 1803
+ 1808 315
= 230 1809
imp 1810 12
all 1811
imp 1812 12
imp 1813 12
imp 1807 1814
imp 1815 12
= 792 1329
imp 1817 12
all 1818
imp 1819 12
+ 1334 790
= 0 1821
imp 1822 12
all 1823
imp 1824 12
imp 1825 12
imp 1820 1826
imp 1827 12
imp 1828 12
imp 1816 1829
imp 1830 12
imp 1831 12
all 1832
imp 1833 12
imp 1834 12
all 1835
imp 1836 12
= 38 1
imp 1838 12
all 1839
imp 1840 12
= 242 0
imp 1842 12
all 1843
imp 1844 12
= 2 1
imp 248 1846
imp 1845 1847
all 1848
imp 1849 12
imp 1841 1850
imp 1851 12
= 8 271
imp 1853 12
all 1854
imp 1855 12
* 1 1318
s 1857
+ 1858 2
= 1859 65
imp 1860 12
all 1861
imp 1862 12
+ 70 1857
= 25 1864
imp 1865 12
all 1866
imp 1867 12
imp 1868 12
imp 1863 1869
imp 1870 12
imp 34 1871
imp 1856 1872
all 1873
all 1874
* 1465 1
s 1876
= 188 1877
imp 1878 12
all 1879
imp 1880 12
* 2 1877
+ 1882 18
= 0 1883
imp 1884 12
all 1885
imp 1886 12
imp 1887 12
imp 1881 1888
imp 1889 12
imp 1890 12
imp 1875 1891
imp 1892 12
imp 1893 12
imp 53 1894
imp 1895 12
imp 1896 12
all 1897
imp 1898 12
imp 1899 12
all 1900
imp 1901 12
* 18 1
+ 0 1903
* 18 2
+ 36 1905
= 1904 1906
imp 1907 12
all 1908
imp 1909 12
imp 1910 12
all 1911
imp 1912 12
imp 1913 12
imp 1902 1914
imp 1915 12
imp 1916 12
all 1917
imp 1918 12
imp 119 12
all 1920
imp 1921 12
= 17 59
imp 1923 12
all 1924
imp 1925 12
= 8 85
imp 1927 12
all 1928
imp 1929 12
v n23
* 1 1931
s 1932
+ 1933 2
= 1934 65
imp 1935 12
all 1936
imp 1937 12
+ 70 1932
= 25 1939
imp 1940 12
all 1941
imp 1942 12
imp 1943 12
imp 1938 1944
imp 1945 12
imp 34 1946
imp 1930 1947
all 1948
all 1949
imp 1950 999
imp 1951 12
imp 1952 12
imp 53 1953
imp 1954 12
imp 1955 12
all 1956
imp 1957 12
imp 1958 12
all 1959
imp 1960 12
* 25 1
+ 0 1962
* 25 2
+ 36 1964
= 1963 1965
imp 1966 12
all 1967
imp 1968 12
imp 1969 12
all 1970
imp 1971 12
imp 1972 12
imp 1961 1973
imp 1974 12
imp 1975 12
all 1976
imp 1977 12
imp 1978 12
imp 1926 1979
imp 1922 1980
all 1981
= 3 54
imp 1983 12
all 1984
imp 1985 12
imp 1986 12
imp 1982 1987
imp 1988 12
imp 1989 12
imp 1919 1990
imp 1991 12
imp 1992 12
imp 1852 1993
imp 1994 12
imp 1995 12
all 1996
imp 1997 12
imp 1837 1998
imp 1801 1999
imp 1797 2000
imp 1767 2001
imp 1762 2002
imp 1728 2003
imp 1681 2004
imp 1676 2005
imp 1671 2006
imp 1667 2007
imp 1663 2008
all 2009
all 2010
all 2011
all 2012
all 2013
all 2014
all 2015
all 2016
all 2017
all 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
= 38 193
imp 2026 12
all 2027
imp 2028 12
= 242 85
imp 2030 12
all 2031
imp 2032 12
= 2 193
imp 248 2034
imp 2033 2035
all 2036
imp 2037 12
imp 2029 2038
imp 2039 12
= 114 18
imp 2041 12
all 2042
imp 2043 12
* 1 236
s 2045
+ 2046 2
= 2047 65
imp 2048 12
all 2049
imp 2050 12
+ 70 2045
= 25 2052
imp 2053 12
all 2054
imp 2055 12
imp 2056 12
imp 2051 2057
imp 2058 12
imp 34 2059
imp 58 2060
all 2061
all 2062
= 188 88
imp 2064 12
all 2065
imp 2066 12
+ 93 18
= 0 2068
imp 2069 12
all 2070
imp 2071 12
imp 2072 12
imp 2067 2073
imp 2074 12
imp 2075 12
imp 2063 2076
imp 2077 12
imp 2078 12
imp 53 2079
imp 2080 12
imp 2081 12
all 2082
imp 2083 12
imp 2084 12
all 2085
imp 2086 12
* 278 1
+ 0 2088
* 278 2
+ 36 2090
= 2089 2091
imp 2092 12
all 2093
imp 2094 12
imp 2095 12
all 2096
imp 2097 12
imp 2098 12
imp 2087 2099
imp 2100 12
imp 2101 12
all 2102
imp 2103 12
= 17 25
imp 2105 12
all 2106
imp 2107 12
* 1 9
s 2109
+ 2110 2
= 2111 65
imp 2112 12
all 2113
imp 2114 12
+ 70 2109
= 25 2116
imp 2117 12
all 2118
imp 2119 12
imp 2120 12
imp 2115 2121
imp 2122 12
imp 34 2123
imp 1930 2124
all 2125
all 2126
imp 2127 999
imp 2128 12
imp 2129 12
imp 53 2130
imp 2131 12
imp 2132 12
all 2133
imp 2134 12
imp 2135 12
all 2136
imp 2137 12
* 54 1
+ 0 2139
* 54 2
+ 36 2141
= 2140 2142
imp 2143 12
all 2144
imp 2145 12
imp 2146 12
all 2147
imp 2148 12
imp 2149 12
imp 2138 2150
imp 2151 12
imp 2152 12
all 2153
imp 2154 12
imp 2155 12
imp 2108 2156
imp 1922 2157
all 2158
* 7 1
s 2160
+ 2161 2
= 2162 65
imp 2163 12
all 2164
imp 2165 12
+ 70 2160
= 25 2167
imp 2168 12
all 2169
imp 2170 12
imp 2171 12
imp 2166 2172
imp 2173 12
imp 34 2174
imp 1930 2175
all 2176
all 2177
imp 2178 999
imp 2179 12
imp 2180 12
imp 53 2181
imp 2182 12
imp 2183 12
all 2184
imp 2185 12
imp 2186 12
all 2187
imp 2188 12
= 242 25
imp 2190 12
all 2191
imp 2192 12
= 8 193
imp 2194 12
all 2195
imp 2196 12
+ 85 1962
= 2198 1965
imp 2199 12
all 2200
imp 2201 12
imp 2202 12
all 2203
imp 2204 12
imp 2205 12
imp 2197 2206
imp 2207 12
imp 2193 2208
imp 2189 2209
imp 2159 2210
imp 2104 2211
imp 2044 2212
imp 2040 2213
all 2214
all 2215
all 2216
all 2217
all 2218
= 114 85
imp 2220 12
all 2221
imp 2222 12
= 8 236
imp 2224 12
all 2225
imp 2226 12
imp 2227 2175
all 2228
all 2229
* 710 1
s 2231
= 84 2232
imp 2233 12
all 2234
imp 2235 12
* 2 2232
+ 2237 25
= 0 2238
imp 2239 12
all 2240
imp 2241 12
imp 2242 12
imp 2236 2243
imp 2244 12
imp 2245 12
imp 2230 2246
imp 2247 12
imp 2248 12
imp 53 2249
imp 2250 12
imp 2251 12
all 2252
imp 2253 12
imp 2254 12
all 2255
imp 2256 12
= 8 9
imp 2258 12
all 2259
imp 2260 12
imp 2261 1701
all 2262
all 2263
+ 86 2
* 754 1
s 2266
= 2265 2267
imp 2268 12
all 2269
imp 2270 12
* 2 2267
+ 2272 85
= 0 2273
imp 2274 12
all 2275
imp 2276 12
imp 2277 12
imp 2271 2278
imp 2279 12
imp 2280 12
imp 2264 2281
imp 2282 12
imp 2283 12
imp 53 2284
imp 2285 12
imp 2286 12
all 2287
imp 2288 12
imp 2289 12
all 2290
imp 2291 12
imp 58 1701
all 2293
all 2294
= 1115 88
imp 2296 12
all 2297
imp 2298 12
+ 93 193
= 0 2300
imp 2301 12
all 2302
imp 2303 12
imp 2304 12
imp 2299 2305
imp 2306 12
imp 2307 12
imp 2295 2308
imp 2309 12
imp 2310 12
imp 53 2311
imp 2312 12
imp 2313 12
all 2314
imp 2315 12
imp 2316 12
all 2317
imp 2318 12
* 9 85
+ 278 36
* 2320 2321
* 1 2322
s 2323
+ 2324 2
= 2325 65
imp 2326 12
all 2327
imp 2328 12
+ 70 2323
= 25 2330
imp 2331 12
all 2332
imp 2333 12
imp 2334 12
imp 2329 2335
imp 2336 12
imp 34 2337
imp 2261 2338
all 2339
all 2340
+ 18 36
s 2342
+ 2343 2
= 2344 2267
imp 2345 12
all 2346
imp 2347 12
+ 2272 2342
= 0 2349
imp 2350 12
all 2351
imp 2352 12
imp 2353 12
imp 2348 2354
imp 2355 12
imp 2356 12
imp 2341 2357
imp 2358 12
imp 2359 12
imp 53 2360
imp 2361 12
imp 2362 12
all 2363
imp 2364 12
imp 2365 12
all 2366
imp 2367 12
= 2265 1
imp 2369 12
all 2370
imp 2371 12
= 3 0
imp 2373 12
all 2374
imp 2375 12
imp 2376 12
imp 2149 2377
imp 2378 12
imp 2379 12
imp 2372 2380
imp 2381 12
imp 2382 12
imp 1852 2383
imp 2384 12
imp 2385 12
all 2386
imp 2387 12
imp 2368 2388
imp 2319 2389
imp 2292 2390
imp 2257 2391
imp 2223 2392
all 2393
all 2394
all 2395
all 2396
all 2397
all 2398
imp 2219 2399
imp 2025 2400
imp 1463 2401"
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
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 216 6
imp 223 89
all 224
imp 225 89
all 226
s 112
= 7 228
imp 229 89
all 230
imp 231 89
* 228 1
+ 233 5
= 234 17
imp 235 89
all 236
imp 237 89
imp 238 89
imp 232 239
imp 240 89
imp 241 89
all 242
imp 243 89
all 244
all 245
* 168 112
s 247
= 7 248
imp 249 89
all 250
imp 251 89
* 248 1
+ 253 5
= 254 127
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
* 1 248
+ 262 5
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 252 268
imp 269 89
imp 261 270
all 271
all 272
all 273
all 274
imp 270 89
all 276
imp 277 89
all 278
all 279
all 280
= 7 17
imp 282 89
all 283
imp 284 89
imp 200 285
all 286
all 287
s 127
+ 289 1
v n5
s 291
= 290 292
imp 293 89
all 294
imp 295 89
* 289 5
+ 297 112
= 298 291
* 289 1
+ 300 17
= 301 291
imp 302 204
imp 299 303
imp 296 304
all 305
all 306
all 307
all 308
all 309
all 310
= 169 228
imp 312 89
all 313
imp 314 89
+ 233 17
= 316 127
imp 317 89
all 318
imp 319 89
imp 320 89
imp 315 321
imp 322 89
= 234 127
imp 324 89
all 325
imp 326 89
imp 327 89
imp 232 328
imp 329 89
imp 330 104
imp 323 331
all 332
all 333
all 334
all 335
imp 270 261
all 337
all 338
all 339
all 340
* 228 127
s 342
= 169 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 17
= 291 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
= 7 343
imp 357 89
all 358
imp 359 89
+ 348 5
= 291 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 360 366
imp 367 89
imp 368 104
imp 356 369
all 370
all 371
all 372
all 373
all 374
s 51
+ 376 1
* 51 5
s 378
= 377 379
imp 380 89
all 381
imp 382 89
* 1 379
+ 384 51
= 17 385
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
v n6
s 393
= 169 394
imp 395 89
all 396
imp 397 89
v n7
* 5 399
s 400
+ 401 1
s 168
* 403 112
s 404
= 402 405
imp 406 89
all 407
imp 408 89
* 1 405
+ 410 400
= 127 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 409 416
imp 417 89
imp 270 418
imp 398 419
all 420
all 421
+ 228 1
s 289
* 424 5
s 425
= 423 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 112
= 17 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
imp 439 89
imp 422 440
imp 441 89
imp 442 89
imp 392 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
= 169 399
imp 452 89
all 453
imp 454 89
v n8
* 5 456
s 457
+ 458 1
= 459 405
imp 460 89
all 461
imp 462 89
+ 410 457
= 127 464
imp 465 89
all 466
imp 467 89
imp 468 89
imp 463 469
imp 470 89
imp 270 471
imp 455 472
all 473
all 474
* 292 5
s 476
= 423 477
imp 478 89
all 479
imp 480 89
* 1 477
+ 482 112
= 17 483
imp 484 89
all 485
imp 486 89
imp 487 89
imp 481 488
imp 489 89
imp 490 89
imp 475 491
imp 492 89
imp 493 89
imp 392 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
* 1 112
= 5 503
imp 504 89
imp 502 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 451 510
all 511
all 512
all 513
= 169 0
imp 515 89
all 516
imp 517 89
* 5 393
s 519
+ 520 1
= 521 405
imp 522 89
all 523
imp 524 89
+ 410 519
= 127 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 525 531
imp 532 89
imp 270 533
imp 518 534
all 535
all 536
= 423 379
imp 538 89
all 539
imp 540 89
+ 384 112
= 17 542
imp 543 89
all 544
imp 545 89
imp 546 89
imp 541 547
imp 548 89
imp 549 89
imp 537 550
imp 551 89
imp 552 89
imp 392 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
= 1 51
imp 561 562
all 563
all 564
= 216 17
imp 566 89
all 567
imp 568 89
= 216 69
imp 570 89
all 571
imp 572 89
imp 220 573
imp 569 574
all 575
all 576
= 169 393
imp 578 89
all 579
imp 580 89
imp 581 419
all 582
all 583
s 297
= 423 585
imp 586 89
all 587
imp 588 89
* 1 585
+ 590 112
= 17 591
imp 592 89
all 593
imp 594 89
imp 595 89
imp 589 596
imp 597 89
imp 598 89
imp 584 599
imp 600 89
imp 601 89
imp 392 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 220
all 611
all 612
imp 220 613
all 614
* 168 5
s 616
+ 617 1
= 618 405
imp 619 89
all 620
imp 621 89
+ 410 616
= 127 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
imp 270 630
imp 518 631
all 632
all 633
imp 634 550
imp 635 89
imp 636 89
imp 392 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 645 562
all 646
imp 398 631
all 648
all 649
imp 650 440
imp 651 89
imp 652 89
imp 392 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 455 631
all 662
all 663
imp 664 491
imp 665 89
imp 666 89
imp 392 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
* 168 1
= 5 676
imp 677 89
imp 675 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 661 683
all 684
all 685
imp 581 631
all 687
all 688
imp 689 599
imp 690 89
imp 691 89
imp 392 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 220
all 701
all 702
imp 173 108
all 704
all 705
* 8 8
+ 707 5
= 17 708
v n10
s 710
= 169 711
imp 712 89
all 713
imp 714 89
= 169 456
imp 716 89
all 717
imp 718 89
v n17
* 5 720
s 721
+ 722 1
= 723 405
imp 724 89
all 725
imp 726 89
+ 410 721
= 127 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
imp 270 735
imp 719 736
all 737
all 738
* 394 5
s 740
= 290 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 127
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 754 89
imp 739 755
imp 756 89
imp 757 89
imp 392 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 569 217
= 25 51
imp 768 89
all 769
imp 770 89
imp 771 191
imp 772 89
imp 767 773
imp 774 89
+ 51 0
* 776 776
+ 777 51
+ 0 778
* 779 779
+ 780 0
+ 112 781
* 782 782
+ 783 112
+ 51 784
* 785 785
+ 786 51
+ 1 787
* 788 788
+ 789 1
= 17 790
imp 791 89
imp 775 792
imp 793 89
imp 794 89
imp 766 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 270 803
imp 715 804
all 805
all 806
imp 807 89
imp 709 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
* 51 17
s 817
= 7 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 5
= 112 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
= 423 456
imp 832 89
all 833
imp 834 89
* 228 291
s 836
= 169 837
imp 838 89
all 839
imp 840 89
* 1 837
+ 842 17
= 393 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 841 848
imp 849 89
s 228
* 851 291
s 852
= 7 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 5
= 393 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
+ 112 17
* 867 867
+ 868 112
= 291 869
= 127 708
v n15
s 872
= 169 873
imp 874 89
all 875
imp 876 89
v n9
s 878
= 377 879
imp 880 89
all 881
imp 882 89
= 59 711
imp 884 89
all 885
imp 886 89
imp 562 89
= 1 879
imp 888 889
imp 887 890
all 891
imp 892 89
imp 883 893
imp 894 89
* 879 1
= 896 872
imp 897 89
all 898
imp 899 89
= 896 17
imp 901 89
all 902
imp 903 89
imp 904 89
imp 900 905
imp 906 89
imp 907 89
imp 895 908
imp 909 89
v n21
s 911
v n12
* 912 913
v n14
= 914 915
v n11
+ 456 399
* 918 918
+ 919 456
+ 878 920
* 921 921
+ 922 878
+ 710 923
* 924 924
+ 925 710
+ 917 926
* 927 927
+ 928 917
+ 913 929
* 930 930
+ 931 913
s 932
+ 933 1
v n18
* 873 935
s 936
= 934 937
imp 938 89
all 939
imp 940 89
v n19
* 1 937
+ 943 932
= 942 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 941 949
imp 950 89
* 18 18
+ 952 17
+ 112 953
* 954 954
+ 955 112
+ 127 956
* 957 957
+ 958 127
+ 291 959
* 960 960
+ 961 291
+ 393 962
* 963 963
+ 964 393
s 965
+ 966 1
v n13
s 968
* 969 935
s 970
= 967 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 965
= 942 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
* 917 127
* 710 291
+ 878 17
+ 456 112
+ 399 1
+ 393 5
+ 989 990
* 991 991
+ 992 989
+ 988 993
* 994 994
+ 995 988
+ 987 996
* 997 997
+ 998 987
+ 986 999
* 1000 1000
+ 1001 986
+ 985 1002
* 1003 1003
+ 1004 985
= 968 1005
imp 1006 89
imp 984 1007
imp 1008 89
imp 1009 89
imp 951 1010
imp 1011 89
imp 1012 89
imp 916 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 910 1054
imp 910 89
* 168 291
s 1057
= 7 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 5
= 393 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
+ 17 708
* 1072 1072
+ 1073 17
+ 112 1074
* 1075 1075
+ 1076 112
+ 127 1077
* 1078 1078
+ 1079 127
+ 291 1080
* 1081 1081
+ 1082 291
= 393 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1071 1103
imp 1104 89
imp 1056 1105
imp 1106 89
imp 1055 1107
imp 1108 89
imp 270 1109
imp 877 1110
all 1111
all 1112
imp 1113 89
imp 871 1114
imp 1115 89
imp 1116 89
imp 870 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 866 1131
imp 850 1132
imp 835 1133
all 1134
all 1135
all 1136
* 292 17
s 1138
= 290 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 127
= 112 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
= 291 708
imp 270 1102
imp 715 1154
all 1155
all 1156
imp 1157 89
imp 1153 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1152 1167
imp 1168 89
imp 1169 89
imp 1137 1170
imp 1171 89
imp 1172 89
imp 831 1173
imp 1174 89
imp 1175 89
imp 816 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
all 1190
all 1191
all 1192
s 913
= 169 1194
imp 1195 89
all 1196
imp 1197 89
* 5 942
s 1199
+ 1200 1
= 1201 405
imp 1202 89
all 1203
imp 1204 89
+ 410 1199
= 127 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1205 1211
imp 1212 89
imp 270 1213
imp 719 1214
all 1215
all 1216
imp 1217 755
imp 1218 89
imp 1219 89
imp 392 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 795
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 270 1236
imp 1198 1237
all 1238
all 1239
imp 1240 89
imp 1153 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 51 291
s 1250
= 290 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 127
= 393 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
= 423 710
imp 1265 89
all 1266
imp 1267 89
* 228 456
s 1269
= 169 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 17
= 878 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
* 851 456
s 1284
= 7 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 5
= 878 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
s 720
= 169 1299
imp 1300 89
all 1301
imp 1302 89
= 896 720
imp 1304 89
all 1305
imp 1306 89
imp 1307 905
imp 1308 89
imp 1309 89
imp 895 1310
imp 1311 89
imp 1312 1054
imp 1312 89
imp 1314 1105
imp 1315 89
imp 1313 1316
imp 1317 89
imp 270 1318
imp 1303 1319
all 1320
all 1321
imp 1322 89
imp 871 1323
imp 1324 89
imp 1325 89
imp 870 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1298 1340
imp 1283 1341
imp 1268 1342
all 1343
all 1344
all 1345
s 399
* 1347 291
s 1348
= 423 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 112
= 393 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1198 1154
all 1363
all 1364
imp 1365 89
imp 871 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1362 1375
imp 1376 89
imp 1377 89
imp 1346 1378
imp 1379 89
imp 1380 89
imp 1264 1381
imp 1382 89
imp 1383 89
imp 1249 1384
imp 1385 89
= 169 1347
imp 1387 89
all 1388
imp 1389 89
s 456
= 7 1391
imp 1392 89
all 1393
imp 1394 89
s 953
+ 1396 1
* 711 968
s 1398
= 1397 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 953
= 915 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
+ 127 112
* 1413 1413
+ 1414 127
+ 291 1415
* 1416 1416
+ 1417 291
+ 393 1418
* 1419 1419
+ 1420 393
+ 399 1421
* 1422 1422
+ 1423 399
+ 456 1424
* 1425 1425
+ 1426 456
s 1427
+ 1428 1
* 879 5
s 1430
= 1429 1431
imp 1432 89
all 1433
imp 1434 89
* 1 1431
+ 1436 1427
= 17 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
imp 1444 89
imp 1412 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1395 1471
imp 1390 1472
imp 1386 1473
all 1474
all 1475
all 1476
all 1477
all 1478
all 1479
all 1480
all 1481
all 1482
v n16
s 1484
* 1485 720
s 1486
= 1397 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 953
= 935 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
+ 710 878
* 1501 1501
+ 1502 710
+ 917 1503
* 1504 1504
+ 1505 917
+ 913 1506
* 1507 1507
+ 1508 913
+ 968 1509
* 1510 1510
+ 1511 968
+ 915 1512
* 1513 1513
+ 1514 915
s 1515
+ 1516 1
* 873 5
s 1518
= 1517 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 1515
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1532 89
imp 1500 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1429 1519
imp 1542 89
all 1543
imp 1544 89
+ 1524 1427
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1500 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 917 291
= 710 127
= 878 112
= 456 17
= 399 5
= 393 1
imp 1568 89
imp 1567 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 1574 89
imp 1565 1575
imp 1576 89
imp 1577 89
imp 1564 1578
imp 1579 89
imp 1580 89
imp 1563 1581
imp 1582 89
imp 1562 1583
imp 1541 1584
all 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
all 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
= 169 1391
imp 1602 89
all 1603
imp 1604 89
* 51 399
s 1606
= 1397 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 953
= 456 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 599
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
* 5 872
s 1629
+ 1630 1
= 1631 405
imp 1632 89
all 1633
imp 1634 89
+ 410 1629
= 127 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 270 1643
imp 719 1644
all 1645
all 1646
imp 1647 755
imp 1648 89
imp 1649 89
imp 392 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 795
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1628 1666
imp 1605 1667
imp 1386 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
= 393 708
= 169 969
imp 1680 89
all 1681
imp 1682 89
v n20
* 5 1684
s 1685
+ 1686 1
= 1687 405
imp 1688 89
all 1689
imp 1690 89
+ 410 1685
= 127 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
imp 270 1699
imp 719 1700
all 1701
all 1702
imp 1703 755
imp 1704 89
imp 1705 89
imp 392 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 795
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 270 1722
imp 1683 1723
all 1724
all 1725
imp 1726 89
imp 1679 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
+ 292 1
* 51 393
s 1737
= 1736 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 291
= 399 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
= 423 917
imp 1752 89
all 1753
imp 1754 89
* 228 878
s 1756
= 169 1757
imp 1758 89
all 1759
imp 1760 89
* 1 1757
+ 1762 17
= 710 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1761 1768
imp 1769 89
* 851 878
s 1771
= 7 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 5
= 710 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
s 935
= 169 1786
imp 1787 89
all 1788
imp 1789 89
= 896 935
imp 1791 89
all 1792
imp 1793 89
imp 1794 905
imp 1795 89
imp 1796 89
imp 895 1797
imp 1798 89
imp 1799 1054
imp 1799 89
imp 1801 1105
imp 1802 89
imp 1800 1803
imp 1804 89
imp 270 1805
imp 1790 1806
all 1807
all 1808
imp 1809 89
imp 871 1810
imp 1811 89
imp 1812 89
imp 870 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1785 1827
imp 1770 1828
imp 1755 1829
all 1830
all 1831
all 1832
* 1391 393
s 1834
= 290 1835
imp 1836 89
all 1837
imp 1838 89
* 1 1835
+ 1840 127
= 399 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1683 1154
all 1849
all 1850
imp 1851 89
imp 1153 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1848 1861
imp 1862 89
imp 1863 89
imp 1833 1864
imp 1865 89
imp 1866 89
imp 1751 1867
imp 1868 89
imp 1869 89
imp 1735 1870
imp 1871 89
= 169 879
imp 1873 89
all 1874
imp 1875 89
s 292
* 1877 456
s 1878
= 1397 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 953
= 878 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
imp 1892 599
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
= 377 228
imp 1901 89
all 1902
imp 1903 89
= 59 289
imp 1905 89
all 1906
imp 1907 89
= 1 228
imp 888 1909
imp 1908 1910
all 1911
imp 1912 89
imp 1904 1913
imp 1914 89
= 233 878
imp 1916 89
all 1917
imp 1918 89
= 233 17
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1919 1924
imp 1925 89
imp 1926 89
imp 1915 1927
imp 1928 89
* 873 913
= 1930 915
* 1786 911
s 1932
= 1397 1933
imp 1934 89
all 1935
imp 1936 89
v n22
* 1 1933
+ 1939 953
= 1938 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1937 1945
imp 1946 89
* 1299 5
s 1948
= 1517 1949
imp 1950 89
all 1951
imp 1952 89
* 1 1949
+ 1954 1515
= 17 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1953 1960
imp 1961 89
imp 1962 89
imp 1947 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1947 1554
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 1007
imp 1980 89
imp 1981 89
imp 1971 1982
imp 1983 89
imp 1984 89
imp 1931 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1929 2026
imp 1929 89
* 292 456
s 2029
= 1397 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 953
= 878 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
imp 2043 599
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 1103
imp 2052 89
imp 2028 2053
imp 2054 89
imp 2027 2055
imp 2056 89
imp 1900 2057
imp 1876 2058
imp 835 2059
imp 1872 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
all 2067
all 2068
all 2069
all 2070
imp 2071 89
imp 1678 2072
imp 2073 89
imp 2074 89
imp 1601 2075
imp 2076 89
imp 2077 89
imp 1483 2078
imp 2079 89
imp 2080 89
imp 1193 2081
imp 2082 89
= 913 708
s 942
= 169 2085
imp 2086 89
all 2087
imp 2088 89
v n26
* 5 2090
s 2091
+ 2092 1
= 2093 405
imp 2094 89
all 2095
imp 2096 89
+ 410 2091
= 127 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 270 2105
imp 719 2106
all 2107
all 2108
imp 2109 755
imp 2110 89
imp 2111 89
imp 392 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 795
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 270 2128
imp 2089 2129
all 2130
all 2131
imp 2132 89
imp 2084 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
s 917
+ 2142 1
* 51 913
s 2144
= 2143 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 917
= 968 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
= 423 720
imp 2159 89
all 2160
imp 2161 89
* 228 872
s 2163
= 169 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 17
= 1484 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
* 851 872
s 2178
= 7 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 5
= 1484 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
v n24
s 2193
= 169 2194
imp 2195 89
all 2196
imp 2197 89
= 896 2193
imp 2199 89
all 2200
imp 2201 89
imp 2202 905
imp 2203 89
imp 2204 89
imp 895 2205
imp 2206 89
imp 2207 1054
imp 2207 89
imp 2209 1105
imp 2210 89
imp 2208 2211
imp 2212 89
imp 270 2213
imp 2198 2214
all 2215
all 2216
imp 2217 89
imp 871 2218
imp 2219 89
imp 2220 89
imp 870 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2192 2235
imp 2177 2236
imp 2162 2237
all 2238
all 2239
all 2240
+ 711 1
s 915
* 2243 913
s 2244
= 2242 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 710
= 968 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
= 917 708
imp 2089 1154
all 2260
all 2261
imp 2262 89
imp 2259 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2258 2272
imp 2273 89
imp 2274 89
imp 2241 2275
imp 2276 89
imp 2277 89
imp 2158 2278
imp 2279 89
imp 2280 89
imp 2141 2281
imp 2282 89
= 377 1484
imp 2284 89
all 2285
imp 2286 89
= 216 872
imp 2288 89
all 2289
imp 2290 89
+ 873 1
= 2292 2243
imp 2293 89
all 2294
imp 2295 89
* 872 1
= 2297 1484
imp 2298 89
all 2299
imp 2300 89
= 169 942
imp 2302 89
all 2303
imp 2304 89
* 5 376
s 2306
+ 2307 1
= 2308 405
imp 2309 89
all 2310
imp 2311 89
+ 410 2306
= 127 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 270 2320
imp 2305 2321
all 2322
all 2323
= 2143 1949
imp 2325 89
all 2326
imp 2327 89
+ 1954 917
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 2336 89
imp 2324 2337
imp 2338 89
imp 2339 89
imp 392 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
= 169 968
imp 2349 89
all 2350
imp 2351 89
imp 2352 2321
all 2353
all 2354
* 2142 5
s 2356
= 2242 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 710
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
imp 2355 2371
imp 2372 89
imp 2373 89
imp 392 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
+ 1391 1
= 2383 1484
imp 2384 89
all 2385
imp 2386 89
imp 2305 1700
all 2388
all 2389
+ 878 51
s 2391
+ 2392 1
= 2393 1949
imp 2394 89
all 2395
imp 2396 89
+ 1954 2391
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2397 2403
imp 2404 89
imp 2405 89
imp 2390 2406
imp 2407 89
imp 2408 89
imp 392 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 216 399
imp 2418 89
all 2419
imp 2420 89
* 1299 915
s 2422
= 1397 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 953
= 872 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
= 1429 1949
imp 2437 89
all 2438
imp 2439 89
+ 1954 1427
= 17 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
imp 2448 89
imp 2436 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
= 377 5
imp 2458 89
all 2459
imp 2460 89
= 59 17
imp 2462 89
all 2463
imp 2464 89
= 1 5
imp 888 2466
imp 2465 2467
all 2468
imp 2469 89
imp 2461 2470
imp 2471 89
= 169 911
imp 2473 89
all 2474
imp 2475 89
* 5 1938
s 2477
+ 2478 1
= 2479 405
imp 2480 89
all 2481
imp 2482 89
+ 410 2477
= 127 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 270 2491
imp 2476 2492
all 2493
all 2494
* 2085 5
s 2496
= 423 2497
imp 2498 89
all 2499
imp 2500 89
* 1 2497
+ 2502 112
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2501 2508
imp 2509 89
imp 2510 89
imp 2495 2511
imp 2512 89
imp 2513 89
imp 392 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
+ 17 148
* 112 1
+ 51 2524
= 2523 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2522 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
= 7 720
imp 2539 89
all 2540
imp 2541 89
v n23
* 5 2543
s 2544
+ 2545 1
= 2546 405
imp 2547 89
all 2548
imp 2549 89
+ 410 2544
= 127 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 270 2558
imp 581 2559
all 2560
all 2561
imp 2562 599
imp 2563 89
imp 2564 89
imp 392 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
* 127 5
+ 17 2574
* 127 1
+ 51 2576
= 2575 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2573 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2542 2591
imp 220 2592
all 2593
= 8 456
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2594 2599
imp 2600 89
imp 2601 89
imp 2538 2602
imp 2603 89
imp 2604 89
imp 2472 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2457 2610
imp 2421 2611
imp 2417 2612
imp 2387 2613
imp 2382 2614
imp 2348 2615
imp 2301 2616
imp 2296 2617
imp 2291 2618
imp 2287 2619
imp 2283 2620
all 2621
all 2622
all 2623
all 2624
all 2625
all 2626
all 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
all 2634
all 2635
all 2636
= 377 291
imp 2638 89
all 2639
imp 2640 89
= 59 393
imp 2642 89
all 2643
imp 2644 89
= 1 291
imp 888 2646
imp 2645 2647
all 2648
imp 2649 89
imp 2641 2650
imp 2651 89
= 216 112
imp 2653 89
all 2654
imp 2655 89
* 5 878
s 2657
+ 2658 1
= 2659 405
imp 2660 89
all 2661
imp 2662 89
+ 410 2657
= 127 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 270 2671
imp 719 2672
all 2673
all 2674
= 423 741
imp 2676 89
all 2677
imp 2678 89
+ 746 112
= 17 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2679 2685
imp 2686 89
imp 2687 89
imp 2675 2688
imp 2689 89
imp 2690 89
imp 392 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
* 399 5
+ 17 2700
* 399 1
+ 51 2702
= 2701 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2699 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 7 127
imp 2717 89
all 2718
imp 2719 89
* 5 710
s 2721
+ 2722 1
= 2723 405
imp 2724 89
all 2725
imp 2726 89
+ 410 2721
= 127 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
imp 270 2735
imp 581 2736
all 2737
all 2738
imp 2739 599
imp 2740 89
imp 2741 89
imp 392 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
* 456 5
+ 17 2751
* 456 1
+ 51 2753
= 2752 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2750 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2720 2768
imp 220 2769
all 2770
= 59 127
imp 2772 89
all 2773
imp 2774 89
= 169 291
imp 2776 89
all 2777
imp 2778 89
+ 393 2574
= 2780 2577
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2779 2788
imp 2789 89
imp 2775 2790
imp 700 2791
imp 2771 2792
imp 2716 2793
imp 2656 2794
imp 2652 2795
all 2796
all 2797
all 2798
all 2799
all 2800
imp 2801 1191
imp 2637 2802
imp 2083 2803
all 2804
all 2805
imp 2801 1474
imp 2637 2807
imp 2083 2808
all 2809
all 2810
all 2811
all 2812
all 2813
all 2814
all 2815
all 2816
all 2817
imp 2801 2621
imp 2637 2819
imp 2083 2820
all 2821
all 2822
all 2823
all 2824
all 2825
all 2826
all 2827
all 2828
all 2829
all 2830
all 2831
all 2832
all 2833
all 2834
all 2835
all 2836
imp 610 121
imp 569 2838
imp 2656 2839
all 2840
all 2841
all 2842
imp 2801 2796
imp 2637 2844
imp 2083 2845
all 2846
all 2847
all 2848
all 2849
all 2850
= 216 393
imp 2852 89
all 2853
imp 2854 89
= 169 878
imp 2856 89
all 2857
imp 2858 89
imp 2859 631
all 2860
all 2861
* 1347 5
s 2863
= 290 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 127
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 2877 89
imp 2862 2878
imp 2879 89
imp 2880 89
imp 392 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
= 169 710
imp 2890 89
all 2891
imp 2892 89
imp 2893 2321
all 2894
all 2895
+ 394 1
* 1391 5
s 2898
= 2897 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 393
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2896 2913
imp 2914 89
imp 2915 89
imp 392 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 719 2321
all 2925
all 2926
= 1736 741
imp 2928 89
all 2929
imp 2930 89
+ 746 291
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 89
imp 2927 2940
imp 2941 89
imp 2942 89
imp 392 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
* 710 393
+ 399 51
* 2952 2953
* 5 2954
s 2955
+ 2956 1
= 2957 405
imp 2958 89
all 2959
imp 2960 89
+ 410 2955
= 127 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 270 2969
imp 2893 2970
all 2971
all 2972
+ 112 51
s 2974
+ 2975 1
= 2976 2899
imp 2977 89
all 2978
imp 2979 89
+ 2904 2974
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2980 2986
imp 2987 89
imp 2988 89
imp 2973 2989
imp 2990 89
imp 2991 89
imp 392 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 2897 5
imp 3001 89
all 3002
imp 3003 89
imp 204 89
imp 2761 3005
imp 3006 89
imp 3007 89
imp 3004 3008
imp 3009 89
imp 3010 89
imp 2472 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3000 3016
imp 2951 3017
imp 2924 3018
imp 2889 3019
imp 2855 3020
imp 2801 3021
imp 2637 3022
imp 2083 3023
all 3024
all 3025
all 3026
all 3027
all 3028
all 3029
imp 2893 631
all 3031
all 3032
= 1736 2899
imp 3034 89
all 3035
imp 3036 89
+ 2904 291
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3037 3043
imp 3044 89
imp 3045 89
imp 3033 3046
imp 3047 89
imp 3048 89
imp 392 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
= 169 917
imp 3058 89
all 3059
imp 3060 89
imp 3061 2321
all 3062
all 3063
+ 1347 1
= 3065 1431
imp 3066 89
all 3067
imp 3068 89
+ 1436 399
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3069 3075
imp 3076 89
imp 3077 89
imp 3064 3078
imp 3079 89
imp 3080 89
imp 392 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 2859 2321
all 3090
all 3091
= 2897 2864
imp 3093 89
all 3094
imp 3095 89
+ 2869 393
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
imp 3104 89
imp 3092 3105
imp 3106 89
imp 3107 89
imp 392 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
* 917 399
+ 456 51
* 3117 3118
* 5 3119
s 3120
+ 3121 1
= 3122 405
imp 3123 89
all 3124
imp 3125 89
+ 410 3120
= 127 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3126 3132
imp 3133 89
imp 270 3134
imp 3061 3135
all 3136
all 3137
= 2976 1431
imp 3139 89
all 3140
imp 3141 89
+ 1436 2974
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3142 3148
imp 3149 89
imp 3150 89
imp 3138 3151
imp 3152 89
imp 3153 89
imp 392 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
= 3065 5
imp 3163 89
all 3164
imp 3165 89
* 878 5
+ 17 3167
* 878 1
+ 51 3169
= 3168 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 3005
imp 3178 89
imp 3179 89
imp 3166 3180
imp 3181 89
imp 3182 89
imp 2472 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3162 3188
imp 3116 3189
imp 3089 3190
imp 3057 3191
imp 2421 3192
imp 2801 3193
imp 2637 3194
imp 2083 3195
= 216 456
imp 3197 89
all 3198
imp 3199 89
imp 3061 631
all 3201
all 3202
= 290 1431
imp 3204 89
all 3205
imp 3206 89
+ 1436 127
= 17 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 3215 89
imp 3203 3216
imp 3217 89
imp 3218 89
imp 392 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
= 169 913
imp 3228 89
all 3229
imp 3230 89
imp 3231 2321
all 3232
all 3233
* 711 5
s 3235
= 2383 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 456
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 89
imp 3234 3250
imp 3251 89
imp 3252 89
imp 392 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
= 3065 2899
imp 3262 89
all 3263
imp 3264 89
+ 2904 399
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 3273 89
imp 2896 3274
imp 3275 89
imp 3276 89
imp 392 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
* 913 393
* 3286 2391
* 5 3287
s 3288
+ 3289 1
= 3290 405
imp 3291 89
all 3292
imp 3293 89
+ 410 3288
= 127 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
imp 270 3302
imp 3231 3303
all 3304
all 3305
= 2976 3236
imp 3307 89
all 3308
imp 3309 89
+ 3241 2974
= 17 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 3318 89
imp 3306 3319
imp 3320 89
imp 3321 89
imp 392 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
= 2383 5
imp 3331 89
all 3332
imp 3333 89
* 710 5
+ 17 3335
* 710 1
+ 51 3337
= 3336 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 3005
imp 3346 89
imp 3347 89
imp 3334 3348
imp 3349 89
imp 3350 89
imp 2472 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3330 3356
imp 3285 3357
imp 3261 3358
imp 3227 3359
imp 3200 3360
imp 2801 3361
imp 2637 3362
imp 2083 3363
all 3364
= 216 878
imp 3366 89
all 3367
imp 3368 89
imp 3231 631
all 3370
all 3371
= 290 3236
imp 3373 89
all 3374
imp 3375 89
+ 3241 127
= 17 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3376 3382
imp 3383 89
imp 3384 89
imp 3372 3385
imp 3386 89
imp 3387 89
imp 392 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
+ 879 1
= 3397 2357
imp 3398 89
all 3399
imp 3400 89
+ 2362 878
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3401 3407
imp 3408 89
imp 3409 89
imp 2355 3410
imp 3411 89
imp 3412 89
imp 392 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
= 1736 1431
imp 3422 89
all 3423
imp 3424 89
+ 1436 291
= 17 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3425 3431
imp 3432 89
imp 3433 89
imp 3064 3434
imp 3435 89
imp 3436 89
imp 392 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
* 968 393
* 3446 2953
* 5 3447
s 3448
+ 3449 1
= 3450 405
imp 3451 89
all 3452
imp 3453 89
+ 410 3448
= 127 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 270 3462
imp 2352 3463
all 3464
all 3465
= 2976 2357
imp 3467 89
all 3468
imp 3469 89
+ 2362 2974
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3478 89
imp 3466 3479
imp 3480 89
imp 3481 89
imp 392 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
= 3397 5
imp 3491 89
all 3492
imp 3493 89
* 917 5
+ 17 3495
* 917 1
+ 51 3497
= 3496 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 3005
imp 3506 89
imp 3507 89
imp 3494 3508
imp 3509 89
imp 3510 89
imp 2472 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3490 3516
imp 3445 3517
imp 3421 3518
imp 3396 3519
imp 3369 3520
imp 2801 3521
imp 2637 3522
imp 2083 3523
all 3524
all 3525
= 216 710
imp 3527 89
all 3528
imp 3529 89
imp 2352 631
all 3531
all 3532
= 290 2357
imp 3534 89
all 3535
imp 3536 89
+ 2362 127
= 17 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
imp 3545 89
imp 3533 3546
imp 3547 89
imp 3548 89
imp 392 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
= 169 915
imp 3558 89
all 3559
imp 3560 89
imp 3561 2321
all 3562
all 3563
* 1194 5
s 3565
= 2897 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 393
= 17 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
imp 3579 89
imp 3564 3580
imp 3581 89
imp 3582 89
imp 392 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
* 915 393
* 3592 2953
* 5 3593
s 3594
+ 3595 1
= 3596 405
imp 3597 89
all 3598
imp 3599 89
+ 410 3594
= 127 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3600 3606
imp 3607 89
imp 270 3608
imp 3561 3609
all 3610
all 3611
= 2976 3566
imp 3613 89
all 3614
imp 3615 89
+ 3571 2974
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3612 3625
imp 3626 89
imp 3627 89
imp 392 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
= 2242 5
imp 3637 89
all 3638
imp 3639 89
* 913 5
+ 17 3641
* 913 1
+ 51 3643
= 3642 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 3005
imp 3652 89
imp 3653 89
imp 3640 3654
imp 3655 89
imp 3656 89
imp 2472 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3636 3662
imp 2951 3663
imp 3591 3664
imp 3557 3665
imp 3530 3666
imp 2801 3667
imp 2637 3668
imp 2083 3669
all 3670
all 3671
all 3672
= 216 917
imp 3674 89
all 3675
imp 3676 89
= 169 872
imp 3678 89
all 3679
imp 3680 89
imp 3681 2321
all 3682
all 3683
* 969 5
s 3685
= 2897 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 393
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 89
imp 3684 3700
imp 3701 89
imp 3702 89
imp 392 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
* 872 393
* 3712 2953
* 5 3713
s 3714
+ 3715 1
= 3716 405
imp 3717 89
all 3718
imp 3719 89
+ 410 3714
= 127 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 270 3728
imp 3681 3729
all 3730
all 3731
= 2976 3686
imp 3733 89
all 3734
imp 3735 89
+ 3691 2974
= 17 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 89
imp 3732 3745
imp 3746 89
imp 3747 89
imp 392 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
* 968 5
+ 17 3757
* 968 1
+ 51 3759
= 3758 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 3005
imp 3768 89
imp 3769 89
imp 3004 3770
imp 3771 89
imp 3772 89
imp 2472 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3756 3778
imp 2951 3779
imp 3711 3780
imp 2889 3781
imp 3677 3782
imp 2801 3783
imp 2637 3784
imp 2083 3785
all 3786
all 3787
all 3788
all 3789
hyp
spec 3029 291 3791
spec 3790 127 3792
spec 3673 112 3793
spec 3526 17 3794
spec 3365 5 3795
spec 3196 1 3796
mp 2083 3797 3791
mp 2637 3798 3791
mp 2801 3799 3791
gen 3800
gen 3801
gen 3802
gen 3803
gen 3804
gen 3805
intro 3806
intro 3807
intro 3808
intro 3809
= 169 2243
imp 3811 89
all 3812
imp 3813 89
* 1684 1484
+ 720 51
* 3815 3816
* 5 3817
s 3818
+ 3819 1
= 3820 405
imp 3821 89
all 3822
imp 3823 89
+ 410 3818
= 127 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 270 3832
imp 719 3833
all 3834
all 3835
imp 3836 755
imp 3837 89
imp 3838 89
imp 392 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 795
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 270 3855
imp 3814 3856
all 3857
all 3858
imp 3859 89
imp 709 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
= 423 968
imp 3869 89
all 3870
imp 3871 89
= 896 942
imp 3873 89
all 3874
imp 3875 89
imp 3876 905
imp 3877 89
imp 3878 89
imp 895 3879
imp 3880 89
imp 3881 1054
imp 3881 89
imp 3883 1105
imp 3884 89
imp 3882 3885
imp 3886 89
imp 270 3887
imp 2089 3888
all 3889
all 3890
imp 3891 89
imp 871 3892
imp 3893 89
imp 3894 89
imp 870 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 866 3909
imp 850 3910
imp 3872 3911
all 3912
all 3913
all 3914
* 711 17
s 3916
= 290 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 127
= 112 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
imp 3814 1154
all 3931
all 3932
imp 3933 89
imp 1153 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3930 3943
imp 3944 89
imp 3945 89
imp 3915 3946
imp 3947 89
imp 3948 89
imp 831 3949
imp 3950 89
imp 3951 89
imp 3868 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
* 911 720
+ 935 51
* 3966 3967
* 5 3968
s 3969
+ 3970 1
= 3971 405
imp 3972 89
all 3973
imp 3974 89
+ 410 3969
= 127 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 270 3983
imp 719 3984
all 3985
all 3986
imp 3987 755
imp 3988 89
imp 3989 89
imp 392 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 795
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 270 4006
imp 877 4007
all 4008
all 4009
imp 4010 89
imp 709 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
s 1684
= 169 4020
imp 4021 89
all 4022
imp 4023 89
= 896 1684
imp 4025 89
all 4026
imp 4027 89
imp 4028 905
imp 4029 89
imp 4030 89
imp 895 4031
imp 4032 89
imp 4033 1054
imp 4033 89
imp 4035 1105
imp 4036 89
imp 4034 4037
imp 4038 89
imp 270 4039
imp 4024 4040
all 4041
all 4042
imp 4043 89
imp 871 4044
imp 4045 89
imp 4046 89
imp 870 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 866 4061
imp 850 4062
imp 835 4063
all 4064
all 4065
all 4066
imp 877 1154
all 4068
all 4069
imp 4070 89
imp 1153 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 1152 4080
imp 4081 89
imp 4082 89
imp 4067 4083
imp 4084 89
imp 4085 89
imp 831 4086
imp 4087 89
imp 4088 89
imp 4019 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
* 1938 935
+ 942 51
* 4104 4105
* 5 4106
s 4107
+ 4108 1
= 4109 405
imp 4110 89
all 4111
imp 4112 89
+ 410 4107
= 127 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 270 4121
imp 719 4122
all 4123
all 4124
imp 4125 755
imp 4126 89
imp 4127 89
imp 392 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 795
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 270 4144
imp 715 4145
all 4146
all 4147
imp 4148 89
imp 709 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 1176
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
all 4171
imp 2801 4172
imp 2637 4173
imp 2083 4174
* 291 5
+ 17 51
* 4176 4177
spec 2805 4178 3791
spec 4175 291 4179
mp 2083 4180 3791
mp 2637 4181 3791
mp 2801 4182 3791
spec 4103 291 4183
= 8 112
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 3177 4189
imp 4190 89
imp 4191 89
imp 3166 4192
imp 4193 89
imp 4194 89
imp 2472 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
= 8 127
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 3345 4205
imp 4206 89
imp 4207 89
imp 3334 4208
imp 4209 89
imp 4210 89
imp 2472 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
= 8 291
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 3505 4221
imp 4222 89
imp 4223 89
imp 3494 4224
imp 4225 89
imp 4226 89
imp 2472 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
= 8 393
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 3651 4237
imp 4238 89
imp 4239 89
imp 3640 4240
imp 4241 89
imp 4242 89
imp 2472 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
* 1786 710
s 4249
= 1397 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 953
= 917 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
* 1786 5
s 4264
= 1429 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 1427
= 17 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4278 89
imp 4263 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
= 2242 711
imp 4305 89
all 4306
imp 4307 89
= 112 708
imp 4309 4011
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
* 51 112
s 4318
= 169 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 17
= 127 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
= 423 915
imp 4333 89
all 4334
imp 4335 89
* 228 393
s 4337
= 169 4338
imp 4339 89
all 4340
imp 4341 89
* 1 4338
+ 4343 17
= 399 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4342 4349
imp 4350 89
* 851 393
s 4352
= 7 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 5
= 399 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
imp 4366 4061
imp 4351 4367
imp 4336 4368
all 4369
all 4370
all 4371
* 2142 112
s 4373
= 1736 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 291
= 127 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 1679 4071
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4387 4396
imp 4397 89
imp 4398 89
imp 4372 4399
imp 4400 89
imp 4401 89
imp 4332 4402
imp 4403 89
imp 4404 89
imp 4317 4405
imp 4406 89
= 2143 2142
imp 4408 89
all 4409
imp 4410 89
= 7 2142
imp 4412 89
all 4413
imp 4414 89
* 2085 917
s 4416
= 1397 4417
imp 4418 89
all 4419
imp 4420 89
* 1 4417
+ 4422 953
= 913 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
imp 4430 1445
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4415 4456
imp 4411 4457
imp 4407 4458
imp 2801 4459
imp 2637 4460
imp 2083 4461
= 169 1485
imp 4463 89
all 4464
imp 4465 89
imp 4466 4145
all 4467
all 4468
imp 4469 89
imp 871 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
* 51 127
s 4479
= 423 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 112
= 291 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
= 423 872
imp 4494 89
all 4495
imp 4496 89
* 228 399
s 4498
= 169 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 17
= 456 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
* 851 399
s 4513
= 7 4514
imp 4515 89
all 4516
imp 4517 89
* 1 4514
+ 4519 5
= 456 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4518 4525
imp 4526 89
= 169 912
imp 4528 89
all 4529
imp 4530 89
= 896 911
imp 4532 89
all 4533
imp 4534 89
imp 4535 905
imp 4536 89
imp 4537 89
imp 895 4538
imp 4539 89
imp 4540 1054
imp 4540 89
imp 4542 1105
imp 4543 89
imp 4541 4544
imp 4545 89
imp 270 4546
imp 4531 4547
all 4548
all 4549
imp 4550 89
imp 871 4551
imp 4552 89
imp 4553 89
imp 870 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4527 4568
imp 4512 4569
imp 4497 4570
all 4571
all 4572
all 4573
* 1194 127
s 4575
= 2897 4576
imp 4577 89
all 4578
imp 4579 89
* 1 4576
+ 4581 393
= 291 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4580 4587
imp 4588 89
= 399 708
imp 4466 1154
all 4591
all 4592
imp 4593 89
imp 4590 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4589 4603
imp 4604 89
imp 4605 89
imp 4574 4606
imp 4607 89
imp 4608 89
imp 4493 4609
imp 4610 89
imp 4611 89
imp 4478 4612
imp 4613 89
= 7 1194
imp 4615 89
all 4616
imp 4617 89
* 711 913
s 4619
= 1397 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 953
= 968 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
imp 4633 1445
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4618 4659
imp 1198 4660
imp 4614 4661
imp 2801 4662
imp 2637 4663
imp 2083 4664
all 4665
* 2543 942
+ 1684 51
* 4667 4668
* 5 4669
s 4670
+ 4671 1
= 4672 405
imp 4673 89
all 4674
imp 4675 89
+ 410 4670
= 127 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4676 4682
imp 4683 89
imp 270 4684
imp 719 4685
all 4686
all 4687
imp 4688 755
imp 4689 89
imp 4690 89
imp 392 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 795
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 270 4707
imp 1303 4708
all 4709
all 4710
imp 4711 89
imp 1153 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
= 423 1484
imp 4721 89
all 4722
imp 4723 89
s 1938
= 169 4725
imp 4726 89
all 4727
imp 4728 89
= 896 1938
imp 4730 89
all 4731
imp 4732 89
imp 4733 905
imp 4734 89
imp 4735 89
imp 895 4736
imp 4737 89
imp 4738 1054
imp 4738 89
imp 4740 1105
imp 4741 89
imp 4739 4742
imp 4743 89
imp 270 4744
imp 4729 4745
all 4746
all 4747
imp 4748 89
imp 871 4749
imp 4750 89
imp 4751 89
imp 870 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 1298 4766
imp 1283 4767
imp 4724 4768
all 4769
all 4770
all 4771
* 969 291
s 4773
= 423 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 112
= 393 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
imp 1303 1154
all 4788
all 4789
imp 4790 89
imp 871 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4787 4800
imp 4801 89
imp 4802 89
imp 4772 4803
imp 4804 89
imp 4805 89
imp 1264 4806
imp 4807 89
imp 4808 89
imp 4720 4809
imp 4810 89
= 7 969
imp 4812 89
all 4813
imp 4814 89
imp 4815 1471
imp 1683 4816
imp 4811 4817
imp 2801 4818
imp 2637 4819
imp 2083 4820
all 4821
all 4822
* 2193 1684
+ 911 51
* 4824 4825
* 5 4826
s 4827
+ 4828 1
= 4829 405
imp 4830 89
all 4831
imp 4832 89
+ 410 4827
= 127 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 270 4841
imp 719 4842
all 4843
all 4844
imp 4845 755
imp 4846 89
imp 4847 89
imp 392 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 795
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 270 4864
imp 1790 4865
all 4866
all 4867
imp 4868 89
imp 1153 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
= 290 1738
imp 4878 89
all 4879
imp 4880 89
+ 1743 127
= 399 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
s 2543
= 169 4890
imp 4891 89
all 4892
imp 4893 89
= 896 2543
imp 4895 89
all 4896
imp 4897 89
imp 4898 905
imp 4899 89
imp 4900 89
imp 895 4901
imp 4902 89
imp 4903 1054
imp 4903 89
imp 4905 1105
imp 4906 89
imp 4904 4907
imp 4908 89
imp 270 4909
imp 4894 4910
all 4911
all 4912
imp 4913 89
imp 871 4914
imp 4915 89
imp 4916 89
imp 870 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 1785 4931
imp 1770 4932
imp 2162 4933
all 4934
all 4935
all 4936
* 2243 393
s 4938
= 423 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 112
= 399 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
imp 1790 1154
all 4953
all 4954
imp 4955 89
imp 871 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4952 4965
imp 4966 89
imp 4967 89
imp 4937 4968
imp 4969 89
imp 4970 89
imp 4889 4971
imp 4972 89
imp 4973 89
imp 4877 4974
imp 4975 89
= 7 2243
imp 4977 89
all 4978
imp 4979 89
* 711 915
s 4981
= 1397 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 953
= 872 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
imp 4995 1445
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 4980 5021
imp 3814 5022
imp 4976 5023
imp 2801 5024
imp 2637 5025
imp 2083 5026
all 5027
all 5028
all 5029
v n25
* 5031 911
+ 1938 51
* 5032 5033
* 5 5034
s 5035
+ 5036 1
= 5037 405
imp 5038 89
all 5039
imp 5040 89
+ 410 5035
= 127 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 270 5049
imp 719 5050
all 5051
all 5052
imp 5053 755
imp 5054 89
imp 5055 89
imp 392 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 795
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 270 5072
imp 2089 5073
all 5074
all 5075
imp 5076 89
imp 1153 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
= 456 1257
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 1255 5090
imp 5091 89
= 423 935
imp 5093 89
all 5094
imp 5095 89
= 917 1276
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 1274 5101
imp 5102 89
= 917 1291
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 1289 5108
imp 5109 89
imp 5110 2235
imp 5103 5111
imp 5096 5112
all 5113
all 5114
all 5115
* 873 291
s 5117
= 423 5118
imp 5119 89
all 5120
imp 5121 89
* 1 5118
+ 5123 112
= 456 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5122 5129
imp 5130 89
imp 871 2263
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5131 5140
imp 5141 89
imp 5142 89
imp 5116 5143
imp 5144 89
imp 5145 89
imp 5092 5146
imp 5147 89
imp 5148 89
imp 5085 5149
imp 5150 89
= 7 873
imp 5152 89
all 5153
imp 5154 89
= 1484 1405
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 1403 5160
imp 5161 89
imp 5162 1445
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5155 5188
imp 877 5189
imp 5151 5190
imp 2801 5191
imp 2637 5192
imp 2083 5193
all 5194
all 5195
all 5196
all 5197
* 2090 1938
+ 2543 51
* 5199 5200
* 5 5201
s 5202
+ 5203 1
= 5204 405
imp 5205 89
all 5206
imp 5207 89
+ 410 5202
= 127 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5208 5214
imp 5215 89
imp 270 5216
imp 719 5217
all 5218
all 5219
imp 5220 755
imp 5221 89
imp 5222 89
imp 392 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 795
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 270 5239
imp 4024 5240
all 5241
all 5242
imp 5243 89
imp 1153 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
= 423 942
imp 5253 89
all 5254
imp 5255 89
s 5031
= 169 5257
imp 5258 89
all 5259
imp 5260 89
= 896 5031
imp 5262 89
all 5263
imp 5264 89
imp 5265 905
imp 5266 89
imp 5267 89
imp 895 5268
imp 5269 89
imp 5270 1054
imp 5270 89
imp 5272 1105
imp 5273 89
imp 5271 5274
imp 5275 89
imp 270 5276
imp 5261 5277
all 5278
all 5279
imp 5280 89
imp 871 5281
imp 5282 89
imp 5283 89
imp 870 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 1298 5298
imp 1283 5299
imp 5256 5300
all 5301
all 5302
all 5303
* 1485 291
s 5305
= 423 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 112
= 393 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
imp 4024 1154
all 5320
all 5321
imp 5322 89
imp 871 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5319 5332
imp 5333 89
imp 5334 89
imp 5304 5335
imp 5336 89
imp 5337 89
imp 1264 5338
imp 5339 89
imp 5340 89
imp 5252 5341
imp 5342 89
= 7 1485
imp 5344 89
all 5345
imp 5346 89
imp 5347 1471
imp 4466 5348
imp 5343 5349
imp 2801 5350
imp 2637 5351
imp 2083 5352
all 5353
all 5354
all 5355
all 5356
all 5357
v n27
* 5359 2543
+ 2193 51
* 5360 5361
* 5 5362
s 5363
+ 5364 1
= 5365 405
imp 5366 89
all 5367
imp 5368 89
+ 410 5363
= 127 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 270 5377
imp 719 5378
all 5379
all 5380
imp 5381 755
imp 5382 89
imp 5383 89
imp 392 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 795
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 270 5400
imp 4531 5401
all 5402
all 5403
imp 5404 89
imp 1153 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
s 2090
= 169 5414
imp 5415 89
all 5416
imp 5417 89
= 896 2090
imp 5419 89
all 5420
imp 5421 89
imp 5422 905
imp 5423 89
imp 5424 89
imp 895 5425
imp 5426 89
imp 5427 1054
imp 5427 89
imp 5429 1105
imp 5430 89
imp 5428 5431
imp 5432 89
imp 270 5433
imp 5418 5434
all 5435
all 5436
imp 5437 89
imp 871 5438
imp 5439 89
imp 5440 89
imp 870 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 1298 5455
imp 1283 5456
imp 1268 5457
all 5458
all 5459
all 5460
imp 4531 1154
all 5462
all 5463
imp 5464 89
imp 871 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 1362 5474
imp 5475 89
imp 5476 89
imp 5461 5477
imp 5478 89
imp 5479 89
imp 1264 5480
imp 5481 89
imp 5482 89
imp 5413 5483
imp 5484 89
= 7 1299
imp 5486 89
all 5487
imp 5488 89
imp 5489 1471
imp 1390 5490
imp 5485 5491
imp 2801 5492
imp 2637 5493
imp 2083 5494
all 5495
all 5496
all 5497
all 5498
all 5499
all 5500
v n28
* 5502 2193
+ 5031 51
* 5503 5504
* 5 5505
s 5506
+ 5507 1
= 5508 405
imp 5509 89
all 5510
imp 5511 89
+ 410 5506
= 127 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
imp 270 5520
imp 719 5521
all 5522
all 5523
imp 5524 755
imp 5525 89
imp 5526 89
imp 392 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 795
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 270 5543
imp 1198 5544
all 5545
all 5546
imp 5547 89
imp 1153 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 1384
imp 5557 89
imp 5558 1473
imp 2801 5559
imp 2637 5560
imp 2083 5561
all 5562
all 5563
all 5564
all 5565
all 5566
all 5567
all 5568
* 878 291
+ 393 51
* 5570 5571
spec 2817 5572 3791
spec 5569 878 5573
spec 5501 878 5574
spec 5358 17 5575
spec 5198 5 5576
spec 5030 1 5577
spec 4823 112 5578
spec 4666 878 5579
spec 4462 878 5580
mp 2083 5581 3791
mp 2637 5582 3791
mp 2801 5583 3791
mp 3954 5584 3791
spec 92 879 3791
mp 4308 5585 5586
mp 4308 5587 5586
= 2143 5
imp 5589 89
all 5590
imp 5591 89
= 8 399
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 3767 5597
imp 5598 89
imp 5599 89
imp 5592 5600
imp 5601 89
imp 5602 89
imp 2472 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
+ 1194 1
= 5609 5
imp 5610 89
all 5611
imp 5612 89
* 915 5
+ 17 5614
* 915 1
+ 51 5616
= 5615 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 2599
imp 5625 89
imp 5626 89
imp 5613 5627
imp 5628 89
imp 5629 89
imp 2472 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
+ 969 1
= 5636 5
imp 5637 89
all 5638
imp 5639 89
* 872 5
+ 17 5641
+ 51 2297
= 5642 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
= 8 878
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5650 5655
imp 5656 89
imp 5657 89
imp 5640 5658
imp 5659 89
imp 5660 89
imp 2472 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
+ 2243 1
= 5667 5
imp 5668 89
all 5669
imp 5670 89
* 1484 5
+ 17 5672
* 1484 1
+ 51 5674
= 5673 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
= 8 710
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5682 5687
imp 5688 89
imp 5689 89
imp 5671 5690
imp 5691 89
imp 5692 89
imp 2472 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
= 2292 5
imp 5699 89
all 5700
imp 5701 89
* 720 5
+ 17 5703
* 720 1
+ 51 5705
= 5704 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
= 8 917
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5713 5718
imp 5719 89
imp 5720 89
imp 5702 5721
imp 5722 89
imp 5723 89
imp 2472 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
+ 1485 1
= 5730 5
imp 5731 89
all 5732
imp 5733 89
* 935 5
+ 17 5735
* 935 1
+ 51 5737
= 5736 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
= 8 913
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5745 5750
imp 5751 89
imp 5752 89
imp 5734 5753
imp 5754 89
imp 5755 89
imp 2472 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
= 169 1938
imp 5762 89
all 5763
imp 5764 89
imp 5765 4122
all 5766
all 5767
* 4020 5
s 5769
= 423 5770
imp 5771 89
all 5772
imp 5773 89
* 1 5770
+ 5775 112
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5774 5781
imp 5782 89
imp 5783 89
imp 5768 5784
imp 5785 89
imp 5786 89
imp 392 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 2533
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
= 7 935
imp 5801 89
all 5802
imp 5803 89
imp 581 4685
all 5805
all 5806
imp 5807 599
imp 5808 89
imp 5809 89
imp 392 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 2585
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5804 5824
imp 220 5825
all 5826
imp 5827 5750
imp 5828 89
imp 5829 89
imp 5800 5830
imp 5831 89
imp 5832 89
imp 2472 5833
imp 5834 89
imp 5835 89
all 5836
= 169 1684
imp 5838 89
all 5839
imp 5840 89
imp 5841 3833
all 5842
all 5843
+ 968 51
s 5845
+ 5846 1
= 5847 4265
imp 5848 89
all 5849
imp 5850 89
+ 4270 5845
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
imp 5859 89
imp 5844 5860
imp 5861 89
imp 5862 89
imp 392 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
* 1484 913
* 5872 5845
= 5636 5873
imp 5874 89
all 5875
imp 5876 89
= 169 935
imp 5878 89
all 5879
imp 5880 89
imp 5881 2321
all 5882
all 5883
* 1485 5
s 5885
= 2292 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 872
= 17 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
imp 5899 89
imp 5884 5900
imp 5901 89
imp 5902 89
imp 392 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5841 2321
all 5912
all 5913
= 5730 4265
imp 5915 89
all 5916
imp 5917 89
+ 4270 1484
= 17 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5918 5924
imp 5925 89
imp 5926 89
imp 5914 5927
imp 5928 89
imp 5929 89
imp 392 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
= 5674 5873
imp 5939 89
all 5940
imp 5941 89
= 5730 1485
imp 5943 89
all 5944
imp 5945 89
= 216 1484
imp 5947 89
all 5948
imp 5949 89
= 377 5873
imp 5951 89
all 5952
imp 5953 89
= 456 708
imp 5955 5244
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
* 51 456
s 5964
= 3065 5965
imp 5966 89
all 5967
imp 5968 89
* 1 5965
+ 5970 399
= 878 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5969 5976
imp 5977 89
* 228 917
s 5979
= 169 5980
imp 5981 89
all 5982
imp 5983 89
* 1 5980
+ 5985 17
= 913 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
* 851 917
s 5994
= 7 5995
imp 5996 89
all 5997
imp 5998 89
* 1 5995
+ 6000 5
= 913 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 5999 6006
imp 6007 89
imp 6008 5298
imp 5993 6009
imp 5256 6010
all 6011
all 6012
all 6013
* 1485 456
s 6015
= 2242 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 710
= 878 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
imp 2259 5323
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6029 6038
imp 6039 89
imp 6040 89
imp 6014 6041
imp 6042 89
imp 6043 89
imp 5978 6044
imp 6045 89
imp 6046 89
imp 5963 6047
imp 6048 89
= 878 708
imp 6050 5405
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
* 51 878
s 6059
= 2383 6060
imp 6061 89
all 6062
imp 6063 89
* 1 6060
+ 6065 456
= 710 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6064 6071
imp 6072 89
= 423 1684
imp 6074 89
all 6075
imp 6076 89
* 228 913
s 6078
= 169 6079
imp 6080 89
all 6081
imp 6082 89
* 1 6079
+ 6084 17
= 968 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6083 6090
imp 6091 89
* 851 913
s 6093
= 7 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 5
= 968 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
imp 6107 5455
imp 6092 6108
imp 6077 6109
all 6110
all 6111
all 6112
* 1299 878
s 6114
= 2143 6115
imp 6116 89
all 6117
imp 6118 89
* 1 6115
+ 6120 917
= 710 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6119 6126
imp 6127 89
imp 2084 5465
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6128 6137
imp 6138 89
imp 6139 89
imp 6113 6140
imp 6141 89
imp 6142 89
imp 6073 6143
imp 6144 89
imp 6145 89
imp 6058 6146
imp 6147 89
* 720 968
+ 915 51
* 6149 6150
= 377 6151
imp 6152 89
all 6153
imp 6154 89
= 216 720
imp 6156 89
all 6157
imp 6158 89
+ 1299 1
= 6160 1299
imp 6161 89
all 6162
imp 6163 89
= 5705 6151
imp 6165 89
all 6166
imp 6167 89
imp 2476 2321
all 6169
all 6170
= 6160 2497
imp 6172 89
all 6173
imp 6174 89
+ 2502 720
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6175 6181
imp 6182 89
imp 6183 89
imp 6171 6184
imp 6185 89
imp 6186 89
imp 392 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 5730 1949
imp 6196 89
all 6197
imp 6198 89
+ 1954 1484
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6199 6205
imp 6206 89
imp 6207 89
imp 2324 6208
imp 6209 89
imp 6210 89
imp 392 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
= 5667 6151
imp 6220 89
all 6221
imp 6222 89
imp 2476 3984
all 6224
all 6225
s 6150
+ 6227 1
= 6228 2497
imp 6229 89
all 6230
imp 6231 89
+ 2502 6150
= 17 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6232 6238
imp 6239 89
imp 6240 89
imp 6226 6241
imp 6242 89
imp 6243 89
imp 392 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
= 216 913
imp 6253 89
all 6254
imp 6255 89
+ 291 112
* 6257 6257
+ 6258 291
+ 393 6259
* 6260 6260
+ 6261 393
+ 399 6262
* 6263 6263
+ 6264 399
+ 456 6265
* 6266 6266
+ 6267 456
+ 878 6268
* 6269 6269
+ 6270 878
s 6271
+ 6272 1
= 6273 2497
imp 6274 89
all 6275
imp 6276 89
+ 2502 6271
= 17 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6285 89
imp 4430 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
= 169 2543
imp 6295 89
all 6296
imp 6297 89
imp 6298 4685
all 6299
all 6300
* 912 5
s 6302
= 423 6303
imp 6304 89
all 6305
imp 6306 89
* 1 6303
+ 6308 112
= 17 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6307 6314
imp 6315 89
imp 6316 89
imp 6301 6317
imp 6318 89
imp 6319 89
imp 392 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 2533
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
= 7 942
imp 6334 89
all 6335
imp 6336 89
imp 581 4842
all 6338
all 6339
imp 6340 599
imp 6341 89
imp 6342 89
imp 392 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 2585
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6337 6357
imp 220 6358
all 6359
= 8 968
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6360 6365
imp 6366 89
imp 6367 89
imp 6333 6368
imp 6369 89
imp 6370 89
imp 2472 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6294 6376
imp 6256 6377
imp 6252 6378
imp 6223 6379
imp 6219 6380
imp 6195 6381
imp 6168 6382
imp 6164 6383
imp 6159 6384
imp 6155 6385
imp 6148 6386
imp 2801 6387
imp 2637 6388
imp 2083 6389
= 710 708
imp 4729 5544
all 6392
all 6393
imp 6394 89
imp 6391 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
* 51 710
s 6404
= 3397 6405
imp 6406 89
all 6407
imp 6408 89
* 1 6405
+ 6410 878
= 917 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6409 6416
imp 6417 89
= 423 911
imp 6419 89
all 6420
imp 6421 89
* 228 968
s 6423
= 169 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 17
= 915 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
* 851 968
s 6438
= 7 6439
imp 6440 89
all 6441
imp 6442 89
* 1 6439
+ 6444 5
= 915 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6443 6450
imp 6451 89
s 5359
= 169 6453
imp 6454 89
all 6455
imp 6456 89
= 896 5359
imp 6458 89
all 6459
imp 6460 89
imp 6461 905
imp 6462 89
imp 6463 89
imp 895 6464
imp 6465 89
imp 6466 1054
imp 6466 89
imp 6468 1105
imp 6469 89
imp 6467 6470
imp 6471 89
imp 270 6472
imp 6457 6473
all 6474
all 6475
imp 6476 89
imp 871 6477
imp 6478 89
imp 6479 89
imp 870 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6452 6494
imp 6437 6495
imp 6422 6496
all 6497
all 6498
all 6499
= 5609 4250
imp 6501 89
all 6502
imp 6503 89
+ 4255 913
= 917 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
= 968 708
imp 4729 1154
all 6514
all 6515
imp 6516 89
imp 6513 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6512 6526
imp 6527 89
imp 6528 89
imp 6500 6529
imp 6530 89
imp 6531 89
imp 6418 6532
imp 6533 89
imp 6534 89
imp 6403 6535
imp 6536 89
* 935 915
+ 872 51
* 6538 6539
= 377 6540
imp 6541 89
all 6542
imp 6543 89
= 216 935
imp 6545 89
all 6546
imp 6547 89
+ 1786 1
= 6549 1786
imp 6550 89
all 6551
imp 6552 89
= 5737 6540
imp 6554 89
all 6555
imp 6556 89
imp 5765 2321
all 6558
all 6559
= 6549 5770
imp 6561 89
all 6562
imp 6563 89
+ 5775 935
= 17 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6564 6570
imp 6571 89
imp 6572 89
imp 6560 6573
imp 6574 89
imp 6575 89
imp 392 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
= 6160 4265
imp 6585 89
all 6586
imp 6587 89
+ 4270 720
= 17 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6588 6594
imp 6595 89
imp 6596 89
imp 5914 6597
imp 6598 89
imp 6599 89
imp 392 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
= 2292 6540
imp 6609 89
all 6610
imp 6611 89
s 6539
+ 6613 1
= 6614 5770
imp 6615 89
all 6616
imp 6617 89
+ 5775 6539
= 17 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6618 6624
imp 6625 89
imp 6626 89
imp 5768 6627
imp 6628 89
imp 6629 89
imp 392 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
= 216 968
imp 6639 89
all 6640
imp 6641 89
* 4020 913
s 6643
= 1397 6644
imp 6645 89
all 6646
imp 6647 89
* 1 6644
+ 6649 953
= 968 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6648 6655
imp 6656 89
+ 399 1415
* 6658 6658
+ 6659 399
+ 456 6660
* 6661 6661
+ 6662 456
+ 878 6663
* 6664 6664
+ 6665 878
+ 710 6666
* 6667 6667
+ 6668 710
s 6669
+ 6670 1
= 6671 5770
imp 6672 89
all 6673
imp 6674 89
+ 5775 6669
= 17 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6675 6681
imp 6682 89
imp 6683 89
imp 6657 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
= 169 2193
imp 6693 89
all 6694
imp 6695 89
imp 6696 4842
all 6697
all 6698
* 4725 5
s 6700
= 423 6701
imp 6702 89
all 6703
imp 6704 89
* 1 6701
+ 6706 112
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6705 6712
imp 6713 89
imp 6714 89
imp 6699 6715
imp 6716 89
imp 6717 89
imp 392 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 2533
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
= 7 1684
imp 6732 89
all 6733
imp 6734 89
imp 581 5050
all 6736
all 6737
imp 6738 599
imp 6739 89
imp 6740 89
imp 392 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 2585
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6735 6755
imp 220 6756
all 6757
= 8 915
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6758 6763
imp 6764 89
imp 6765 89
imp 6731 6766
imp 6767 89
imp 6768 89
imp 2472 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6692 6774
imp 6642 6775
imp 6638 6776
imp 6612 6777
imp 6608 6778
imp 6584 6779
imp 6557 6780
imp 6553 6781
imp 6548 6782
imp 6544 6783
imp 6537 6784
imp 2801 6785
imp 2637 6786
imp 2083 6787
all 6788
v n29
* 6790 5031
+ 2090 51
* 6791 6792
* 5 6793
s 6794
+ 6795 1
= 6796 405
imp 6797 89
all 6798
imp 6799 89
+ 410 6794
= 127 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6800 6806
imp 6807 89
imp 270 6808
imp 719 6809
all 6810
all 6811
imp 6812 755
imp 6813 89
imp 6814 89
imp 392 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 795
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 270 6831
imp 4894 6832
all 6833
all 6834
imp 6835 89
imp 2259 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
* 51 917
s 6845
= 2242 6846
imp 6847 89
all 6848
imp 6849 89
* 1 6846
+ 6851 710
= 913 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6850 6857
imp 6858 89
= 423 1938
imp 6860 89
all 6861
imp 6862 89
* 228 915
s 6864
= 169 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 17
= 872 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
* 851 915
s 6879
= 7 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 5
= 872 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
s 5502
= 169 6894
imp 6895 89
all 6896
imp 6897 89
= 896 5502
imp 6899 89
all 6900
imp 6901 89
imp 6902 905
imp 6903 89
imp 6904 89
imp 895 6905
imp 6906 89
imp 6907 1054
imp 6907 89
imp 6909 1105
imp 6910 89
imp 6908 6911
imp 6912 89
imp 270 6913
imp 6898 6914
all 6915
all 6916
imp 6917 89
imp 871 6918
imp 6919 89
imp 6920 89
imp 870 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6893 6935
imp 6878 6936
imp 6863 6937
all 6938
all 6939
all 6940
= 5636 4417
imp 6942 89
all 6943
imp 6944 89
+ 4422 968
= 913 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6945 6951
imp 6952 89
= 915 708
imp 4894 1154
all 6955
all 6956
imp 6957 89
imp 6954 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6953 6967
imp 6968 89
imp 6969 89
imp 6941 6970
imp 6971 89
imp 6972 89
imp 6859 6973
imp 6974 89
imp 6975 89
imp 6844 6976
imp 6977 89
* 942 872
+ 1484 51
* 6979 6980
= 377 6981
imp 6982 89
all 6983
imp 6984 89
= 216 942
imp 6986 89
all 6987
imp 6988 89
+ 2085 1
= 6990 2085
imp 6991 89
all 6992
imp 6993 89
* 942 1
= 6995 6981
imp 6996 89
all 6997
imp 6998 89
imp 6298 2321
all 7000
all 7001
= 6990 6303
imp 7003 89
all 7004
imp 7005 89
+ 6308 942
= 17 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 7014 89
imp 7002 7015
imp 7016 89
imp 7017 89
imp 392 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
= 6549 2497
imp 7027 89
all 7028
imp 7029 89
+ 2502 935
= 17 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7030 7036
imp 7037 89
imp 7038 89
imp 6171 7039
imp 7040 89
imp 7041 89
imp 392 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
= 5730 6981
imp 7051 89
all 7052
imp 7053 89
s 6980
+ 7055 1
= 7056 6303
imp 7057 89
all 7058
imp 7059 89
+ 6308 6980
= 17 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7067 89
imp 7068 89
imp 6301 7069
imp 7070 89
imp 7071 89
imp 392 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
= 216 915
imp 7081 89
all 7082
imp 7083 89
* 912 968
s 7085
= 1397 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 953
= 915 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
+ 878 1418
* 7100 7100
+ 7101 878
+ 710 7102
* 7103 7103
+ 7104 710
+ 917 7105
* 7106 7106
+ 7107 917
s 7108
+ 7109 1
= 7110 6303
imp 7111 89
all 7112
imp 7113 89
+ 6308 7108
= 17 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7114 7120
imp 7121 89
imp 7122 89
imp 7099 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
= 169 5031
imp 7132 89
all 7133
imp 7134 89
imp 7135 5050
all 7136
all 7137
* 4890 5
s 7139
= 423 7140
imp 7141 89
all 7142
imp 7143 89
* 1 7140
+ 7145 112
= 17 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7144 7151
imp 7152 89
imp 7153 89
imp 7138 7154
imp 7155 89
imp 7156 89
imp 392 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 2533
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
= 7 911
imp 7171 89
all 7172
imp 7173 89
imp 581 5217
all 7175
all 7176
imp 7177 599
imp 7178 89
imp 7179 89
imp 392 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 2585
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7174 7194
imp 220 7195
all 7196
= 8 872
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7197 7202
imp 7203 89
imp 7204 89
imp 7170 7205
imp 7206 89
imp 7207 89
imp 2472 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7131 7213
imp 7084 7214
imp 7080 7215
imp 7054 7216
imp 7050 7217
imp 7026 7218
imp 6999 7219
imp 6994 7220
imp 6989 7221
imp 6985 7222
imp 6978 7223
imp 2801 7224
imp 2637 7225
imp 2083 7226
all 7227
all 7228
v n30
* 7230 2090
+ 5359 51
* 7231 7232
* 5 7233
s 7234
+ 7235 1
= 7236 405
imp 7237 89
all 7238
imp 7239 89
+ 410 7234
= 127 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 270 7248
imp 719 7249
all 7250
all 7251
imp 7252 755
imp 7253 89
imp 7254 89
imp 392 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 795
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 270 7271
imp 2198 7272
all 7273
all 7274
imp 7275 89
imp 2084 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
= 423 2543
imp 7285 89
all 7286
imp 7287 89
s 6790
= 169 7289
imp 7290 89
all 7291
imp 7292 89
= 896 6790
imp 7294 89
all 7295
imp 7296 89
imp 7297 905
imp 7298 89
imp 7299 89
imp 895 7300
imp 7301 89
imp 7302 1054
imp 7302 89
imp 7304 1105
imp 7305 89
imp 7303 7306
imp 7307 89
imp 270 7308
imp 7293 7309
all 7310
all 7311
imp 7312 89
imp 871 7313
imp 7314 89
imp 7315 89
imp 870 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 2192 7330
imp 2177 7331
imp 7288 7332
all 7333
all 7334
all 7335
= 5667 6644
imp 7337 89
all 7338
imp 7339 89
+ 6649 915
= 968 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7340 7346
imp 7347 89
= 872 708
imp 2198 1154
all 7350
all 7351
imp 7352 89
imp 7349 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 7348 7362
imp 7363 89
imp 7364 89
imp 7336 7365
imp 7366 89
imp 7367 89
imp 2158 7368
imp 7369 89
imp 7370 89
imp 7284 7371
imp 7372 89
= 377 3817
imp 7374 89
all 7375
imp 7376 89
= 216 1684
imp 7378 89
all 7379
imp 7380 89
+ 4020 1
= 7382 4020
imp 7383 89
all 7384
imp 7385 89
* 1684 1
= 7387 3817
imp 7388 89
all 7389
imp 7390 89
imp 6696 2321
all 7392
all 7393
= 7382 6701
imp 7395 89
all 7396
imp 7397 89
+ 6706 1684
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7398 7404
imp 7405 89
imp 7406 89
imp 7394 7407
imp 7408 89
imp 7409 89
imp 392 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
= 6990 5770
imp 7419 89
all 7420
imp 7421 89
+ 5775 942
= 17 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7422 7428
imp 7429 89
imp 7430 89
imp 6560 7431
imp 7432 89
imp 7433 89
imp 392 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
= 6160 3817
imp 7443 89
all 7444
imp 7445 89
s 3816
+ 7447 1
= 7448 6701
imp 7449 89
all 7450
imp 7451 89
+ 6706 3816
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
imp 7460 89
imp 6699 7461
imp 7462 89
imp 7463 89
imp 392 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
* 4725 915
s 7473
= 1397 7474
imp 7475 89
all 7476
imp 7477 89
* 1 7474
+ 7479 953
= 872 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7478 7485
imp 7486 89
+ 917 1421
* 7488 7488
+ 7489 917
+ 913 7490
* 7491 7491
+ 7492 913
s 7493
+ 7494 1
= 7495 6701
imp 7496 89
all 7497
imp 7498 89
+ 6706 7493
= 17 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7499 7505
imp 7506 89
imp 7507 89
imp 7487 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
= 169 2090
imp 7517 89
all 7518
imp 7519 89
imp 7520 5217
all 7521
all 7522
* 2194 5
s 7524
= 423 7525
imp 7526 89
all 7527
imp 7528 89
* 1 7525
+ 7530 112
= 17 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7529 7536
imp 7537 89
imp 7538 89
imp 7523 7539
imp 7540 89
imp 7541 89
imp 392 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 2533
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
= 7 1938
imp 7556 89
all 7557
imp 7558 89
imp 581 5378
all 7560
all 7561
imp 7562 599
imp 7563 89
imp 7564 89
imp 392 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 2585
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7559 7579
imp 220 7580
all 7581
= 8 1484
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7582 7587
imp 7588 89
imp 7589 89
imp 7555 7590
imp 7591 89
imp 7592 89
imp 2472 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7516 7598
imp 2291 7599
imp 7472 7600
imp 7446 7601
imp 7442 7602
imp 7418 7603
imp 7391 7604
imp 7386 7605
imp 7381 7606
imp 7377 7607
imp 7373 7608
imp 2801 7609
imp 2637 7610
imp 2083 7611
all 7612
all 7613
all 7614
v n31
* 7616 5359
+ 5502 51
* 7617 7618
* 5 7619
s 7620
+ 7621 1
= 7622 405
imp 7623 89
all 7624
imp 7625 89
+ 410 7620
= 127 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 270 7634
imp 719 7635
all 7636
all 7637
imp 7638 755
imp 7639 89
imp 7640 89
imp 392 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 795
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 270 7657
imp 5261 7658
all 7659
all 7660
imp 7661 89
imp 6513 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
* 51 968
s 7671
= 5609 7672
imp 7673 89
all 7674
imp 7675 89
* 1 7672
+ 7677 913
= 915 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7676 7683
imp 7684 89
= 423 2193
imp 7686 89
all 7687
imp 7688 89
* 228 1484
s 7690
= 169 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 17
= 720 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
* 851 1484
s 7705
= 7 7706
imp 7707 89
all 7708
imp 7709 89
* 1 7706
+ 7711 5
= 720 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7710 7717
imp 7718 89
s 7230
= 169 7720
imp 7721 89
all 7722
imp 7723 89
= 896 7230
imp 7725 89
all 7726
imp 7727 89
imp 7728 905
imp 7729 89
imp 7730 89
imp 895 7731
imp 7732 89
imp 7733 1054
imp 7733 89
imp 7735 1105
imp 7736 89
imp 7734 7737
imp 7738 89
imp 270 7739
imp 7724 7740
all 7741
all 7742
imp 7743 89
imp 871 7744
imp 7745 89
imp 7746 89
imp 870 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7719 7761
imp 7704 7762
imp 7689 7763
all 7764
all 7765
all 7766
= 2292 7086
imp 7768 89
all 7769
imp 7770 89
+ 7091 872
= 915 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7771 7777
imp 7778 89
= 1484 708
imp 5261 1154
all 7781
all 7782
imp 7783 89
imp 7780 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7779 7793
imp 7794 89
imp 7795 89
imp 7767 7796
imp 7797 89
imp 7798 89
imp 7685 7799
imp 7800 89
imp 7801 89
imp 7670 7802
imp 7803 89
= 377 3968
imp 7805 89
all 7806
imp 7807 89
= 216 911
imp 7809 89
all 7810
imp 7811 89
+ 912 1
= 7813 912
imp 7814 89
all 7815
imp 7816 89
* 911 1
= 7818 3968
imp 7819 89
all 7820
imp 7821 89
imp 7135 2321
all 7823
all 7824
= 7813 7140
imp 7826 89
all 7827
imp 7828 89
+ 7145 911
= 17 7830
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7829 7835
imp 7836 89
imp 7837 89
imp 7825 7838
imp 7839 89
imp 7840 89
imp 392 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
= 7382 6303
imp 7850 89
all 7851
imp 7852 89
+ 6308 1684
= 17 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 7861 89
imp 7002 7862
imp 7863 89
imp 7864 89
imp 392 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
= 6549 3968
imp 7874 89
all 7875
imp 7876 89
s 3967
+ 7878 1
= 7879 7140
imp 7880 89
all 7881
imp 7882 89
+ 7145 3967
= 17 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7883 7889
imp 7890 89
imp 7891 89
imp 7138 7892
imp 7893 89
imp 7894 89
imp 392 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
* 4890 872
s 7904
= 1397 7905
imp 7906 89
all 7907
imp 7908 89
* 1 7905
+ 7910 953
= 1484 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7909 7916
imp 7917 89
+ 968 1424
* 7919 7919
+ 7920 968
s 7921
+ 7922 1
= 7923 7140
imp 7924 89
all 7925
imp 7926 89
+ 7145 7921
= 17 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7927 7933
imp 7934 89
imp 7935 89
imp 7918 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
= 169 5359
imp 7945 89
all 7946
imp 7947 89
imp 7948 5378
all 7949
all 7950
* 5257 5
s 7952
= 423 7953
imp 7954 89
all 7955
imp 7956 89
* 1 7953
+ 7958 112
= 17 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
imp 7966 89
imp 7951 7967
imp 7968 89
imp 7969 89
imp 392 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 2533
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
= 7 2543
imp 7984 89
all 7985
imp 7986 89
imp 581 5521
all 7988
all 7989
imp 7990 599
imp 7991 89
imp 7992 89
imp 392 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 2585
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 7987 8007
imp 220 8008
all 8009
= 8 720
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8010 8015
imp 8016 89
imp 8017 89
imp 7983 8018
imp 8019 89
imp 8020 89
imp 2472 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 7944 8026
imp 5950 8027
imp 7903 8028
imp 7877 8029
imp 7873 8030
imp 7849 8031
imp 7822 8032
imp 7817 8033
imp 7812 8034
imp 7808 8035
imp 7804 8036
imp 2801 8037
imp 2637 8038
imp 2083 8039
all 8040
all 8041
all 8042
all 8043
v n32
* 8045 5502
+ 6790 51
* 8046 8047
* 5 8048
s 8049
+ 8050 1
= 8051 405
imp 8052 89
all 8053
imp 8054 89
+ 410 8049
= 127 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8055 8061
imp 8062 89
imp 270 8063
imp 719 8064
all 8065
all 8066
imp 8067 755
imp 8068 89
imp 8069 89
imp 392 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 795
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 270 8086
imp 5418 8087
all 8088
all 8089
imp 8090 89
imp 6954 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
* 51 915
s 8100
= 5636 8101
imp 8102 89
all 8103
imp 8104 89
* 1 8101
+ 8106 968
= 872 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8105 8112
imp 8113 89
= 423 5031
imp 8115 89
all 8116
imp 8117 89
* 228 720
s 8119
= 169 8120
imp 8121 89
all 8122
imp 8123 89
* 1 8120
+ 8125 17
= 935 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8124 8131
imp 8132 89
* 851 720
s 8134
= 7 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 5
= 935 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
s 7616
= 169 8149
imp 8150 89
all 8151
imp 8152 89
= 896 7616
imp 8154 89
all 8155
imp 8156 89
imp 8157 905
imp 8158 89
imp 8159 89
imp 895 8160
imp 8161 89
imp 8162 1054
imp 8162 89
imp 8164 1105
imp 8165 89
imp 8163 8166
imp 8167 89
imp 270 8168
imp 8153 8169
all 8170
all 8171
imp 8172 89
imp 871 8173
imp 8174 89
imp 8175 89
imp 870 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8148 8190
imp 8133 8191
imp 8118 8192
all 8193
all 8194
all 8195
= 5730 7474
imp 8197 89
all 8198
imp 8199 89
+ 7479 1484
= 872 8201
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 8200 8206
imp 8207 89
= 720 708
imp 5418 1154
all 8210
all 8211
imp 8212 89
imp 8209 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8208 8222
imp 8223 89
imp 8224 89
imp 8196 8225
imp 8226 89
imp 8227 89
imp 8114 8228
imp 8229 89
imp 8230 89
imp 8099 8231
imp 8232 89
= 377 4106
imp 8234 89
all 8235
imp 8236 89
= 216 1938
imp 8238 89
all 8239
imp 8240 89
+ 4725 1
= 8242 4725
imp 8243 89
all 8244
imp 8245 89
* 1938 1
= 8247 4106
imp 8248 89
all 8249
imp 8250 89
imp 7520 2321
all 8252
all 8253
= 8242 7525
imp 8255 89
all 8256
imp 8257 89
+ 7530 1938
= 17 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 89
imp 8254 8267
imp 8268 89
imp 8269 89
imp 392 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
= 7813 6701
imp 8279 89
all 8280
imp 8281 89
+ 6706 911
= 17 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8282 8288
imp 8289 89
imp 8290 89
imp 7394 8291
imp 8292 89
imp 8293 89
imp 392 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
= 6990 4106
imp 8303 89
all 8304
imp 8305 89
s 4105
+ 8307 1
= 8308 7525
imp 8309 89
all 8310
imp 8311 89
+ 7530 4105
= 17 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8312 8318
imp 8319 89
imp 8320 89
imp 7523 8321
imp 8322 89
imp 8323 89
imp 392 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
* 2194 1484
s 8333
= 1397 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 953
= 720 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
= 1429 7525
imp 8348 89
all 8349
imp 8350 89
+ 7530 1427
= 17 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 89
imp 8347 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
= 169 5502
imp 8369 89
all 8370
imp 8371 89
imp 8372 5521
all 8373
all 8374
* 5414 5
s 8376
= 423 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 112
= 17 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
imp 8390 89
imp 8375 8391
imp 8392 89
imp 8393 89
imp 392 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 2533
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
= 7 2193
imp 8408 89
all 8409
imp 8410 89
imp 581 6809
all 8412
all 8413
imp 8414 599
imp 8415 89
imp 8416 89
imp 392 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 2585
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8411 8431
imp 220 8432
all 8433
= 8 935
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8434 8439
imp 8440 89
imp 8441 89
imp 8407 8442
imp 8443 89
imp 8444 89
imp 2472 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8368 8450
imp 6159 8451
imp 8332 8452
imp 8306 8453
imp 8302 8454
imp 8278 8455
imp 8251 8456
imp 8246 8457
imp 8241 8458
imp 8237 8459
imp 8233 8460
imp 2801 8461
imp 2637 8462
imp 2083 8463
all 8464
all 8465
all 8466
all 8467
all 8468
v n33
* 8470 6790
+ 7230 51
* 8471 8472
* 5 8473
s 8474
+ 8475 1
= 8476 405
imp 8477 89
all 8478
imp 8479 89
+ 410 8474
= 127 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8480 8486
imp 8487 89
imp 270 8488
imp 719 8489
all 8490
all 8491
imp 8492 755
imp 8493 89
imp 8494 89
imp 392 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 795
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 270 8511
imp 6457 8512
all 8513
all 8514
imp 8515 89
imp 7349 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
* 51 872
s 8525
= 5667 8526
imp 8527 89
all 8528
imp 8529 89
* 1 8526
+ 8531 915
= 1484 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8530 8537
imp 8538 89
= 423 2090
imp 8540 89
all 8541
imp 8542 89
* 228 935
s 8544
= 169 8545
imp 8546 89
all 8547
imp 8548 89
* 1 8545
+ 8550 17
= 942 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8549 8556
imp 8557 89
* 851 935
s 8559
= 7 8560
imp 8561 89
all 8562
imp 8563 89
* 1 8560
+ 8565 5
= 942 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8564 8571
imp 8572 89
s 8045
= 169 8574
imp 8575 89
all 8576
imp 8577 89
= 896 8045
imp 8579 89
all 8580
imp 8581 89
imp 8582 905
imp 8583 89
imp 8584 89
imp 895 8585
imp 8586 89
imp 8587 1054
imp 8587 89
imp 8589 1105
imp 8590 89
imp 8588 8591
imp 8592 89
imp 270 8593
imp 8578 8594
all 8595
all 8596
imp 8597 89
imp 871 8598
imp 8599 89
imp 8600 89
imp 870 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8573 8615
imp 8558 8616
imp 8543 8617
all 8618
all 8619
all 8620
= 6160 7905
imp 8622 89
all 8623
imp 8624 89
+ 7910 720
= 1484 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
= 935 708
imp 6457 1154
all 8635
all 8636
imp 8637 89
imp 8634 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 8633 8647
imp 8648 89
imp 8649 89
imp 8621 8650
imp 8651 89
imp 8652 89
imp 8539 8653
imp 8654 89
imp 8655 89
imp 8524 8656
imp 8657 89
= 377 4669
imp 8659 89
all 8660
imp 8661 89
= 216 2543
imp 8663 89
all 8664
imp 8665 89
+ 4890 1
= 8667 4890
imp 8668 89
all 8669
imp 8670 89
* 2543 1
= 8672 4669
imp 8673 89
all 8674
imp 8675 89
imp 7948 2321
all 8677
all 8678
= 8667 7953
imp 8680 89
all 8681
imp 8682 89
+ 7958 2543
= 17 8684
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 8683 8689
imp 8690 89
imp 8691 89
imp 8679 8692
imp 8693 89
imp 8694 89
imp 392 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
= 8242 7140
imp 8704 89
all 8705
imp 8706 89
+ 7145 1938
= 17 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8707 8713
imp 8714 89
imp 8715 89
imp 7825 8716
imp 8717 89
imp 8718 89
imp 392 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
= 7382 4669
imp 8728 89
all 8729
imp 8730 89
= 2393 7953
imp 8732 89
all 8733
imp 8734 89
+ 7958 2391
= 17 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8735 8741
imp 8742 89
imp 8743 89
imp 7951 8744
imp 8745 89
imp 8746 89
imp 392 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
* 5257 720
s 8756
= 1397 8757
imp 8758 89
all 8759
imp 8760 89
* 1 8757
+ 8762 953
= 935 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 8761 8768
imp 8769 89
= 1429 7953
imp 8771 89
all 8772
imp 8773 89
+ 7958 1427
= 17 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8774 8780
imp 8781 89
imp 8782 89
imp 8770 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
= 169 6790
imp 8792 89
all 8793
imp 8794 89
imp 8795 6809
all 8796
all 8797
* 6453 5
s 8799
= 423 8800
imp 8801 89
all 8802
imp 8803 89
* 1 8800
+ 8805 112
= 17 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8804 8811
imp 8812 89
imp 8813 89
imp 8798 8814
imp 8815 89
imp 8816 89
imp 392 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 2533
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
= 7 5031
imp 8831 89
all 8832
imp 8833 89
imp 581 7249
all 8835
all 8836
imp 8837 599
imp 8838 89
imp 8839 89
imp 392 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 2585
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 8834 8854
imp 220 8855
all 8856
imp 8857 2599
imp 8858 89
imp 8859 89
imp 8830 8860
imp 8861 89
imp 8862 89
imp 2472 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8791 8868
imp 2421 8869
imp 8755 8870
imp 8731 8871
imp 8727 8872
imp 8703 8873
imp 8676 8874
imp 8671 8875
imp 8666 8876
imp 8662 8877
imp 8658 8878
imp 2801 8879
imp 2637 8880
imp 2083 8881
all 8882
all 8883
all 8884
all 8885
all 8886
all 8887
v n34
* 8889 7230
+ 7616 51
* 8890 8891
* 5 8892
s 8893
+ 8894 1
= 8895 405
imp 8896 89
all 8897
imp 8898 89
+ 410 8893
= 127 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 270 8907
imp 719 8908
all 8909
all 8910
imp 8911 755
imp 8912 89
imp 8913 89
imp 392 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 795
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 270 8930
imp 6898 8931
all 8932
all 8933
imp 8934 89
imp 7780 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
* 51 1484
s 8944
= 2292 8945
imp 8946 89
all 8947
imp 8948 89
* 1 8945
+ 8950 872
= 720 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
= 423 5359
imp 8959 89
all 8960
imp 8961 89
* 228 942
s 8963
= 169 8964
imp 8965 89
all 8966
imp 8967 89
* 1 8964
+ 8969 17
= 1684 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 8968 8975
imp 8976 89
* 851 942
s 8978
= 7 8979
imp 8980 89
all 8981
imp 8982 89
* 1 8979
+ 8984 5
= 1684 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8983 8990
imp 8991 89
s 8470
= 169 8993
imp 8994 89
all 8995
imp 8996 89
= 896 8470
imp 8998 89
all 8999
imp 9000 89
imp 9001 905
imp 9002 89
imp 9003 89
imp 895 9004
imp 9005 89
imp 9006 1054
imp 9006 89
imp 9008 1105
imp 9009 89
imp 9007 9010
imp 9011 89
imp 270 9012
imp 8997 9013
all 9014
all 9015
imp 9016 89
imp 871 9017
imp 9018 89
imp 9019 89
imp 870 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 8992 9034
imp 8977 9035
imp 8962 9036
all 9037
all 9038
all 9039
= 6549 8334
imp 9041 89
all 9042
imp 9043 89
+ 8339 935
= 720 9045
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
imp 9044 9050
imp 9051 89
= 942 708
imp 6898 1154
all 9054
all 9055
imp 9056 89
imp 9053 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9052 9066
imp 9067 89
imp 9068 89
imp 9040 9069
imp 9070 89
imp 9071 89
imp 8958 9072
imp 9073 89
imp 9074 89
imp 8943 9075
imp 9076 89
= 377 4826
imp 9078 89
all 9079
imp 9080 89
= 216 2193
imp 9082 89
all 9083
imp 9084 89
+ 2194 1
= 9086 2194
imp 9087 89
all 9088
imp 9089 89
* 2193 1
= 9091 4826
imp 9092 89
all 9093
imp 9094 89
imp 8372 2321
all 9096
all 9097
= 9086 8377
imp 9099 89
all 9100
imp 9101 89
+ 8382 2193
= 17 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9102 9108
imp 9109 89
imp 9110 89
imp 9098 9111
imp 9112 89
imp 9113 89
imp 392 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
= 2242 7525
imp 9123 89
all 9124
imp 9125 89
+ 7530 710
= 17 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9126 9132
imp 9133 89
imp 9134 89
imp 8254 9135
imp 9136 89
imp 9137 89
imp 392 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
= 2383 4826
imp 9147 89
all 9148
imp 9149 89
= 2393 8377
imp 9151 89
all 9152
imp 9153 89
+ 8382 2391
= 17 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9154 9160
imp 9161 89
imp 9162 89
imp 8375 9163
imp 9164 89
imp 9165 89
imp 392 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
* 5414 935
s 9175
= 1397 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 953
= 942 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
= 1429 8377
imp 9190 89
all 9191
imp 9192 89
+ 8382 1427
= 17 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9201 89
imp 9189 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
= 169 7230
imp 9211 89
all 9212
imp 9213 89
imp 9214 7249
all 9215
all 9216
* 6894 5
s 9218
= 423 9219
imp 9220 89
all 9221
imp 9222 89
* 1 9219
+ 9224 112
= 17 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9223 9230
imp 9231 89
imp 9232 89
imp 9217 9233
imp 9234 89
imp 9235 89
imp 392 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 2533
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
= 7 2090
imp 9250 89
all 9251
imp 9252 89
imp 581 7635
all 9254
all 9255
imp 9256 599
imp 9257 89
imp 9258 89
imp 392 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 2585
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9253 9273
imp 220 9274
all 9275
imp 9276 2599
imp 9277 89
imp 9278 89
imp 9249 9279
imp 9280 89
imp 9281 89
imp 2472 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9210 9287
imp 2421 9288
imp 9174 9289
imp 9150 9290
imp 9146 9291
imp 9122 9292
imp 9095 9293
imp 9090 9294
imp 9085 9295
imp 9081 9296
imp 9077 9297
imp 2801 9298
imp 2637 9299
imp 2083 9300
all 9301
all 9302
all 9303
all 9304
all 9305
all 9306
all 9307
v n35
* 9309 7616
+ 8045 51
* 9310 9311
* 5 9312
s 9313
+ 9314 1
= 9315 405
imp 9316 89
all 9317
imp 9318 89
+ 410 9313
= 127 9320
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 9319 9325
imp 9326 89
imp 270 9327
imp 719 9328
all 9329
all 9330
imp 9331 755
imp 9332 89
imp 9333 89
imp 392 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 795
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 270 9350
imp 7293 9351
all 9352
all 9353
imp 9354 89
imp 8209 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
* 51 720
s 9364
= 5730 9365
imp 9366 89
all 9367
imp 9368 89
* 1 9365
+ 9370 1484
= 935 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9369 9376
imp 9377 89
= 423 5502
imp 9379 89
all 9380
imp 9381 89
* 228 1684
s 9383
= 169 9384
imp 9385 89
all 9386
imp 9387 89
* 1 9384
+ 9389 17
= 911 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9388 9395
imp 9396 89
* 851 1684
s 9398
= 7 9399
imp 9400 89
all 9401
imp 9402 89
* 1 9399
+ 9404 5
= 911 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9403 9410
imp 9411 89
s 8889
= 169 9413
imp 9414 89
all 9415
imp 9416 89
= 896 8889
imp 9418 89
all 9419
imp 9420 89
imp 9421 905
imp 9422 89
imp 9423 89
imp 895 9424
imp 9425 89
imp 9426 1054
imp 9426 89
imp 9428 1105
imp 9429 89
imp 9427 9430
imp 9431 89
imp 270 9432
imp 9417 9433
all 9434
all 9435
imp 9436 89
imp 871 9437
imp 9438 89
imp 9439 89
imp 870 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9412 9454
imp 9397 9455
imp 9382 9456
all 9457
all 9458
all 9459
= 6990 8757
imp 9461 89
all 9462
imp 9463 89
+ 8762 942
= 935 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9464 9470
imp 9471 89
= 1684 708
imp 7293 1154
all 9474
all 9475
imp 9476 89
imp 9473 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9472 9486
imp 9487 89
imp 9488 89
imp 9460 9489
imp 9490 89
imp 9491 89
imp 9378 9492
imp 9493 89
imp 9494 89
imp 9363 9495
imp 9496 89
= 377 5034
imp 9498 89
all 9499
imp 9500 89
= 216 5031
imp 9502 89
all 9503
imp 9504 89
+ 5257 1
= 9506 5257
imp 9507 89
all 9508
imp 9509 89
* 5031 1
= 9511 5034
imp 9512 89
all 9513
imp 9514 89
imp 8795 2321
all 9516
all 9517
= 2143 8800
imp 9519 89
all 9520
imp 9521 89
+ 8805 917
= 17 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9522 9528
imp 9529 89
imp 9530 89
imp 9518 9531
imp 9532 89
imp 9533 89
imp 392 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
= 2383 5034
imp 9543 89
all 9544
imp 9545 89
= 2393 8800
imp 9547 89
all 9548
imp 9549 89
+ 8805 2391
= 17 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9550 9556
imp 9557 89
imp 9558 89
imp 8798 9559
imp 9560 89
imp 9561 89
imp 392 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
* 6453 942
s 9571
= 1397 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 953
= 1684 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
= 1429 8800
imp 9586 89
all 9587
imp 9588 89
+ 8805 1427
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 9585 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
= 169 7616
imp 9607 89
all 9608
imp 9609 89
imp 9610 7635
all 9611
all 9612
* 7289 5
s 9614
= 423 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 112
= 17 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
imp 9628 89
imp 9613 9629
imp 9630 89
imp 9631 89
imp 392 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 2533
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
= 7 5359
imp 9646 89
all 9647
imp 9648 89
imp 581 8064
all 9650
all 9651
imp 9652 599
imp 9653 89
imp 9654 89
imp 392 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 2585
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9649 9669
imp 220 9670
all 9671
imp 9672 2599
imp 9673 89
imp 9674 89
imp 9645 9675
imp 9676 89
imp 9677 89
imp 2472 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9606 9683
imp 2421 9684
imp 9570 9685
imp 9546 9686
imp 2382 9687
imp 9542 9688
imp 9515 9689
imp 9510 9690
imp 9505 9691
imp 9501 9692
imp 9497 9693
imp 2801 9694
imp 2637 9695
imp 2083 9696
all 9697
all 9698
all 9699
all 9700
all 9701
all 9702
all 9703
all 9704
v n36
* 9706 8045
+ 8470 51
* 9707 9708
* 5 9709
s 9710
+ 9711 1
= 9712 405
imp 9713 89
all 9714
imp 9715 89
+ 410 9710
= 127 9717
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 9716 9722
imp 9723 89
imp 270 9724
imp 719 9725
all 9726
all 9727
imp 9728 755
imp 9729 89
imp 9730 89
imp 392 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 795
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 270 9747
imp 7724 9748
all 9749
all 9750
imp 9751 89
imp 8634 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
* 51 935
s 9761
= 6160 9762
imp 9763 89
all 9764
imp 9765 89
* 1 9762
+ 9767 720
= 942 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9766 9773
imp 9774 89
= 423 6790
imp 9776 89
all 9777
imp 9778 89
* 228 911
s 9780
= 169 9781
imp 9782 89
all 9783
imp 9784 89
* 1 9781
+ 9786 17
= 1938 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9785 9792
imp 9793 89
* 851 911
s 9795
= 7 9796
imp 9797 89
all 9798
imp 9799 89
* 1 9796
+ 9801 5
= 1938 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9800 9807
imp 9808 89
s 9309
= 169 9810
imp 9811 89
all 9812
imp 9813 89
= 896 9309
imp 9815 89
all 9816
imp 9817 89
imp 9818 905
imp 9819 89
imp 9820 89
imp 895 9821
imp 9822 89
imp 9823 1054
imp 9823 89
imp 9825 1105
imp 9826 89
imp 9824 9827
imp 9828 89
imp 270 9829
imp 9814 9830
all 9831
all 9832
imp 9833 89
imp 871 9834
imp 9835 89
imp 9836 89
imp 870 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9809 9851
imp 9794 9852
imp 9779 9853
all 9854
all 9855
all 9856
= 2242 9176
imp 9858 89
all 9859
imp 9860 89
+ 9181 710
= 942 9862
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 9861 9867
imp 9868 89
imp 7724 1154
all 9870
all 9871
imp 9872 89
imp 2259 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 9869 9882
imp 9883 89
imp 9884 89
imp 9857 9885
imp 9886 89
imp 9887 89
imp 9775 9888
imp 9889 89
imp 9890 89
imp 9760 9891
imp 9892 89
= 377 5201
imp 9894 89
all 9895
imp 9896 89
= 216 2090
imp 9898 89
all 9899
imp 9900 89
+ 5414 1
= 9902 5414
imp 9903 89
all 9904
imp 9905 89
* 2090 1
= 9907 5201
imp 9908 89
all 9909
imp 9910 89
imp 9214 2321
all 9912
all 9913
= 2143 9219
imp 9915 89
all 9916
imp 9917 89
+ 9224 917
= 17 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9918 9924
imp 9925 89
imp 9926 89
imp 9914 9927
imp 9928 89
imp 9929 89
imp 392 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
= 2383 5201
imp 9939 89
all 9940
imp 9941 89
= 2393 9219
imp 9943 89
all 9944
imp 9945 89
+ 9224 2391
= 17 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 9954 89
imp 9217 9955
imp 9956 89
imp 9957 89
imp 392 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
* 6894 1684
s 9967
= 1397 9968
imp 9969 89
all 9970
imp 9971 89
* 1 9968
+ 9973 953
= 911 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9972 9979
imp 9980 89
= 1429 9219
imp 9982 89
all 9983
imp 9984 89
+ 9224 1427
= 17 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9985 9991
imp 9992 89
imp 9993 89
imp 9981 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
= 169 8045
imp 10003 89
all 10004
imp 10005 89
imp 10006 8064
all 10007
all 10008
* 7720 5
s 10010
= 423 10011
imp 10012 89
all 10013
imp 10014 89
* 1 10011
+ 10016 112
= 17 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10015 10022
imp 10023 89
imp 10024 89
imp 10009 10025
imp 10026 89
imp 10027 89
imp 392 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 2533
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
= 7 5502
imp 10042 89
all 10043
imp 10044 89
imp 581 8489
all 10046
all 10047
imp 10048 599
imp 10049 89
imp 10050 89
imp 392 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 2585
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10045 10065
imp 220 10066
all 10067
imp 10068 2599
imp 10069 89
imp 10070 89
imp 10041 10071
imp 10072 89
imp 10073 89
imp 2472 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10002 10079
imp 2421 10080
imp 9966 10081
imp 9942 10082
imp 2382 10083
imp 9938 10084
imp 9911 10085
imp 9906 10086
imp 9901 10087
imp 9897 10088
imp 9893 10089
imp 2801 10090
imp 2637 10091
imp 2083 10092
all 10093
all 10094
all 10095
all 10096
all 10097
all 10098
all 10099
all 10100
all 10101
v n37
* 10103 8470
+ 8889 51
* 10104 10105
* 5 10106
s 10107
+ 10108 1
= 10109 405
imp 10110 89
all 10111
imp 10112 89
+ 410 10107
= 127 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10113 10119
imp 10120 89
imp 270 10121
imp 719 10122
all 10123
all 10124
imp 10125 755
imp 10126 89
imp 10127 89
imp 392 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 795
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 270 10144
imp 8153 10145
all 10146
all 10147
imp 10148 89
imp 2084 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
* 51 942
s 10158
= 2143 10159
imp 10160 89
all 10161
imp 10162 89
* 1 10159
+ 10164 917
= 1684 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10163 10170
imp 10171 89
= 423 7230
imp 10173 89
all 10174
imp 10175 89
* 228 1938
s 10177
= 169 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 17
= 2543 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
* 851 1938
s 10192
= 7 10193
imp 10194 89
all 10195
imp 10196 89
* 1 10193
+ 10198 5
= 2543 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 10197 10204
imp 10205 89
s 9706
= 169 10207
imp 10208 89
all 10209
imp 10210 89
= 896 9706
imp 10212 89
all 10213
imp 10214 89
imp 10215 905
imp 10216 89
imp 10217 89
imp 895 10218
imp 10219 89
imp 10220 1054
imp 10220 89
imp 10222 1105
imp 10223 89
imp 10221 10224
imp 10225 89
imp 270 10226
imp 10211 10227
all 10228
all 10229
imp 10230 89
imp 871 10231
imp 10232 89
imp 10233 89
imp 870 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10206 10248
imp 10191 10249
imp 10176 10250
all 10251
all 10252
all 10253
= 2242 9572
imp 10255 89
all 10256
imp 10257 89
+ 9577 710
= 1684 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 10258 10264
imp 10265 89
imp 8153 1154
all 10267
all 10268
imp 10269 89
imp 2259 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10266 10279
imp 10280 89
imp 10281 89
imp 10254 10282
imp 10283 89
imp 10284 89
imp 10172 10285
imp 10286 89
imp 10287 89
imp 10157 10288
imp 10289 89
= 377 5362
imp 10291 89
all 10292
imp 10293 89
= 216 5359
imp 10295 89
all 10296
imp 10297 89
+ 6453 1
= 10299 6453
imp 10300 89
all 10301
imp 10302 89
* 5359 1
= 10304 5362
imp 10305 89
all 10306
imp 10307 89
imp 9610 2321
all 10309
all 10310
= 2143 9615
imp 10312 89
all 10313
imp 10314 89
+ 9620 917
= 17 10316
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 10315 10321
imp 10322 89
imp 10323 89
imp 10311 10324
imp 10325 89
imp 10326 89
imp 392 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
= 2383 5362
imp 10336 89
all 10337
imp 10338 89
= 2393 9615
imp 10340 89
all 10341
imp 10342 89
+ 9620 2391
= 17 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10343 10349
imp 10350 89
imp 10351 89
imp 9613 10352
imp 10353 89
imp 10354 89
imp 392 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
* 7289 911
s 10364
= 1397 10365
imp 10366 89
all 10367
imp 10368 89
* 1 10365
+ 10370 953
= 1938 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10369 10376
imp 10377 89
= 1429 9615
imp 10379 89
all 10380
imp 10381 89
+ 9620 1427
= 17 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10382 10388
imp 10389 89
imp 10390 89
imp 10378 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
= 169 8470
imp 10400 89
all 10401
imp 10402 89
imp 10403 8489
all 10404
all 10405
* 8149 5
s 10407
= 423 10408
imp 10409 89
all 10410
imp 10411 89
* 1 10408
+ 10413 112
= 17 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10412 10419
imp 10420 89
imp 10421 89
imp 10406 10422
imp 10423 89
imp 10424 89
imp 392 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 2533
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
= 7 6790
imp 10439 89
all 10440
imp 10441 89
imp 581 8908
all 10443
all 10444
imp 10445 599
imp 10446 89
imp 10447 89
imp 392 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 10456 2585
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10442 10462
imp 220 10463
all 10464
imp 10465 2599
imp 10466 89
imp 10467 89
imp 10438 10468
imp 10469 89
imp 10470 89
imp 2472 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10399 10476
imp 2421 10477
imp 10363 10478
imp 10339 10479
imp 2382 10480
imp 10335 10481
imp 10308 10482
imp 10303 10483
imp 10298 10484
imp 10294 10485
imp 10290 10486
imp 2801 10487
imp 2637 10488
imp 2083 10489
all 10490
all 10491
all 10492
all 10493
all 10494
all 10495
all 10496
all 10497
all 10498
all 10499
v n38
* 10501 8889
+ 9309 51
* 10502 10503
* 5 10504
s 10505
+ 10506 1
= 10507 405
imp 10508 89
all 10509
imp 10510 89
+ 410 10505
= 127 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 10511 10517
imp 10518 89
imp 270 10519
imp 719 10520
all 10521
all 10522
imp 10523 755
imp 10524 89
imp 10525 89
imp 392 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 795
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 270 10542
imp 8578 10543
all 10544
all 10545
imp 10546 89
imp 2084 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
= 911 2151
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 2149 10560
imp 10561 89
= 423 7616
imp 10563 89
all 10564
imp 10565 89
= 2193 2170
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 2168 10571
imp 10572 89
= 2193 2185
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 2183 10578
imp 10579 89
s 10103
= 169 10581
imp 10582 89
all 10583
imp 10584 89
= 896 10103
imp 10586 89
all 10587
imp 10588 89
imp 10589 905
imp 10590 89
imp 10591 89
imp 895 10592
imp 10593 89
imp 10594 1054
imp 10594 89
imp 10596 1105
imp 10597 89
imp 10595 10598
imp 10599 89
imp 270 10600
imp 10585 10601
all 10602
all 10603
imp 10604 89
imp 871 10605
imp 10606 89
imp 10607 89
imp 870 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10580 10622
imp 10573 10623
imp 10566 10624
all 10625
all 10626
all 10627
* 6894 913
s 10629
= 2242 10630
imp 10631 89
all 10632
imp 10633 89
* 1 10630
+ 10635 710
= 911 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10634 10641
imp 10642 89
imp 8578 1154
all 10644
all 10645
imp 10646 89
imp 2259 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10643 10656
imp 10657 89
imp 10658 89
imp 10628 10659
imp 10660 89
imp 10661 89
imp 10562 10662
imp 10663 89
imp 10664 89
imp 10555 10665
imp 10666 89
= 377 5505
imp 10668 89
all 10669
imp 10670 89
= 216 5502
imp 10672 89
all 10673
imp 10674 89
+ 6894 1
= 10676 6894
imp 10677 89
all 10678
imp 10679 89
* 5502 1
= 10681 5505
imp 10682 89
all 10683
imp 10684 89
imp 10006 2321
all 10686
all 10687
= 2143 10011
imp 10689 89
all 10690
imp 10691 89
+ 10016 917
= 17 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 10692 10698
imp 10699 89
imp 10700 89
imp 10688 10701
imp 10702 89
imp 10703 89
imp 392 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
= 2383 5505
imp 10713 89
all 10714
imp 10715 89
= 2393 10011
imp 10717 89
all 10718
imp 10719 89
+ 10016 2391
= 17 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10720 10726
imp 10727 89
imp 10728 89
imp 10009 10729
imp 10730 89
imp 10731 89
imp 392 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
* 7720 915
s 10741
= 1397 10742
imp 10743 89
all 10744
imp 10745 89
* 1 10742
+ 10747 953
= 2543 10748
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 10746 10753
imp 10754 89
= 1429 10011
imp 10756 89
all 10757
imp 10758 89
+ 10016 1427
= 17 10760
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 10759 10765
imp 10766 89
imp 10767 89
imp 10755 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
= 169 8889
imp 10777 89
all 10778
imp 10779 89
imp 10780 8908
all 10781
all 10782
* 8574 5
s 10784
= 423 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 112
= 17 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
imp 10798 89
imp 10783 10799
imp 10800 89
imp 10801 89
imp 392 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 2533
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
= 7 7230
imp 10816 89
all 10817
imp 10818 89
imp 581 9328
all 10820
all 10821
imp 10822 599
imp 10823 89
imp 10824 89
imp 392 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 2585
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10819 10839
imp 220 10840
all 10841
imp 10842 2599
imp 10843 89
imp 10844 89
imp 10815 10845
imp 10846 89
imp 10847 89
imp 2472 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10776 10853
imp 2421 10854
imp 10740 10855
imp 10716 10856
imp 2382 10857
imp 10712 10858
imp 10685 10859
imp 10680 10860
imp 10675 10861
imp 10671 10862
imp 10667 10863
imp 2801 10864
imp 2637 10865
imp 2083 10866
all 10867
all 10868
all 10869
all 10870
all 10871
all 10872
all 10873
all 10874
all 10875
all 10876
all 10877
v n39
* 10879 9309
+ 9706 51
* 10880 10881
* 5 10882
s 10883
+ 10884 1
= 10885 405
imp 10886 89
all 10887
imp 10888 89
+ 410 10883
= 127 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10889 10895
imp 10896 89
imp 270 10897
imp 719 10898
all 10899
all 10900
imp 10901 755
imp 10902 89
imp 10903 89
imp 392 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 795
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 270 10920
imp 8997 10921
all 10922
all 10923
imp 10924 89
imp 2084 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
= 423 8045
imp 10934 89
all 10935
imp 10936 89
s 10501
= 169 10938
imp 10939 89
all 10940
imp 10941 89
= 896 10501
imp 10943 89
all 10944
imp 10945 89
imp 10946 905
imp 10947 89
imp 10948 89
imp 895 10949
imp 10950 89
imp 10951 1054
imp 10951 89
imp 10953 1105
imp 10954 89
imp 10952 10955
imp 10956 89
imp 270 10957
imp 10942 10958
all 10959
all 10960
imp 10961 89
imp 871 10962
imp 10963 89
imp 10964 89
imp 870 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 2192 10979
imp 2177 10980
imp 10937 10981
all 10982
all 10983
all 10984
* 7289 913
s 10986
= 2242 10987
imp 10988 89
all 10989
imp 10990 89
* 1 10987
+ 10992 710
= 968 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10991 10998
imp 10999 89
imp 8997 1154
all 11001
all 11002
imp 11003 89
imp 2259 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11000 11013
imp 11014 89
imp 11015 89
imp 10985 11016
imp 11017 89
imp 11018 89
imp 2158 11019
imp 11020 89
imp 11021 89
imp 10933 11022
imp 11023 89
= 377 6793
imp 11025 89
all 11026
imp 11027 89
= 216 6790
imp 11029 89
all 11030
imp 11031 89
+ 7289 1
= 11033 7289
imp 11034 89
all 11035
imp 11036 89
* 6790 1
= 11038 6793
imp 11039 89
all 11040
imp 11041 89
imp 10403 2321
all 11043
all 11044
= 2143 10408
imp 11046 89
all 11047
imp 11048 89
+ 10413 917
= 17 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 11057 89
imp 11045 11058
imp 11059 89
imp 11060 89
imp 392 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
= 2383 6793
imp 11070 89
all 11071
imp 11072 89
= 2393 10408
imp 11074 89
all 11075
imp 11076 89
+ 10413 2391
= 17 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
imp 11085 89
imp 10406 11086
imp 11087 89
imp 11088 89
imp 392 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
* 8149 915
s 11098
= 1397 11099
imp 11100 89
all 11101
imp 11102 89
* 1 11099
+ 11104 953
= 872 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11103 11110
imp 11111 89
= 1429 10408
imp 11113 89
all 11114
imp 11115 89
+ 10413 1427
= 17 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11116 11122
imp 11123 89
imp 11124 89
imp 11112 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
= 169 9309
imp 11134 89
all 11135
imp 11136 89
imp 11137 9328
all 11138
all 11139
* 8993 5
s 11141
= 423 11142
imp 11143 89
all 11144
imp 11145 89
* 1 11142
+ 11147 112
= 17 11148
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11146 11153
imp 11154 89
imp 11155 89
imp 11140 11156
imp 11157 89
imp 11158 89
imp 392 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 2533
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
= 7 7616
imp 11173 89
all 11174
imp 11175 89
imp 581 9725
all 11177
all 11178
imp 11179 599
imp 11180 89
imp 11181 89
imp 392 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 2585
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11176 11196
imp 220 11197
all 11198
imp 11199 2599
imp 11200 89
imp 11201 89
imp 11172 11202
imp 11203 89
imp 11204 89
imp 2472 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11133 11210
imp 2421 11211
imp 11097 11212
imp 11073 11213
imp 2382 11214
imp 11069 11215
imp 11042 11216
imp 11037 11217
imp 11032 11218
imp 11028 11219
imp 11024 11220
imp 2801 11221
imp 2637 11222
imp 2083 11223
all 11224
all 11225
all 11226
all 11227
all 11228
all 11229
all 11230
all 11231
all 11232
all 11233
all 11234
all 11235
v n40
* 11237 9706
+ 10103 51
* 11238 11239
* 5 11240
s 11241
+ 11242 1
= 11243 405
imp 11244 89
all 11245
imp 11246 89
+ 410 11241
= 127 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 11247 11253
imp 11254 89
imp 270 11255
imp 719 11256
all 11257
all 11258
imp 11259 755
imp 11260 89
imp 11261 89
imp 392 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 795
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 270 11278
imp 9417 11279
all 11280
all 11281
imp 11282 89
imp 2084 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
s 10879
= 169 11292
imp 11293 89
all 11294
imp 11295 89
= 896 10879
imp 11297 89
all 11298
imp 11299 89
imp 11300 905
imp 11301 89
imp 11302 89
imp 895 11303
imp 11304 89
imp 11305 1054
imp 11305 89
imp 11307 1105
imp 11308 89
imp 11306 11309
imp 11310 89
imp 270 11311
imp 11296 11312
all 11313
all 11314
imp 11315 89
imp 871 11316
imp 11317 89
imp 11318 89
imp 870 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 2192 11333
imp 2177 11334
imp 2162 11335
all 11336
all 11337
all 11338
imp 9417 1154
all 11340
all 11341
imp 11342 89
imp 2259 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 2258 11352
imp 11353 89
imp 11354 89
imp 11339 11355
imp 11356 89
imp 11357 89
imp 2158 11358
imp 11359 89
imp 11360 89
imp 11291 11361
imp 11362 89
= 377 7233
imp 11364 89
all 11365
imp 11366 89
= 216 7230
imp 11368 89
all 11369
imp 11370 89
+ 7720 1
= 11372 2243
imp 11373 89
all 11374
imp 11375 89
* 7230 1
= 11377 7233
imp 11378 89
all 11379
imp 11380 89
imp 10780 2321
all 11382
all 11383
= 2143 10785
imp 11385 89
all 11386
imp 11387 89
+ 10790 917
= 17 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 11388 11394
imp 11395 89
imp 11396 89
imp 11384 11397
imp 11398 89
imp 11399 89
imp 392 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
= 2383 7233
imp 11409 89
all 11410
imp 11411 89
= 2393 10785
imp 11413 89
all 11414
imp 11415 89
+ 10790 2391
= 17 11417
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 11416 11422
imp 11423 89
imp 11424 89
imp 10783 11425
imp 11426 89
imp 11427 89
imp 392 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
* 8574 915
s 11437
= 1397 11438
imp 11439 89
all 11440
imp 11441 89
* 1 11438
+ 11443 953
= 872 11444
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11442 11449
imp 11450 89
= 1429 10785
imp 11452 89
all 11453
imp 11454 89
+ 10790 1427
= 17 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11455 11461
imp 11462 89
imp 11463 89
imp 11451 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
= 169 9706
imp 11473 89
all 11474
imp 11475 89
imp 11476 9725
all 11477
all 11478
* 9413 5
s 11480
= 423 11481
imp 11482 89
all 11483
imp 11484 89
* 1 11481
+ 11486 112
= 17 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 11485 11492
imp 11493 89
imp 11494 89
imp 11479 11495
imp 11496 89
imp 11497 89
imp 392 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 2533
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
= 7 8045
imp 11512 89
all 11513
imp 11514 89
imp 581 10122
all 11516
all 11517
imp 11518 599
imp 11519 89
imp 11520 89
imp 392 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 2585
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11515 11535
imp 220 11536
all 11537
imp 11538 2599
imp 11539 89
imp 11540 89
imp 11511 11541
imp 11542 89
imp 11543 89
imp 2472 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11472 11549
imp 2421 11550
imp 11436 11551
imp 11412 11552
imp 2382 11553
imp 11408 11554
imp 11381 11555
imp 11376 11556
imp 11371 11557
imp 11367 11558
imp 11363 11559
imp 2801 11560
imp 2637 11561
imp 2083 11562
all 11563
all 11564
all 11565
all 11566
all 11567
all 11568
all 11569
all 11570
all 11571
all 11572
all 11573
all 11574
all 11575
v n41
* 11577 10103
+ 10501 51
* 11578 11579
* 5 11580
s 11581
+ 11582 1
= 11583 405
imp 11584 89
all 11585
imp 11586 89
+ 410 11581
= 127 11588
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 11587 11593
imp 11594 89
imp 270 11595
imp 719 11596
all 11597
all 11598
imp 11599 755
imp 11600 89
imp 11601 89
imp 392 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 795
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 270 11618
imp 2089 11619
all 11620
all 11621
imp 11622 89
imp 2084 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 2281
imp 11632 89
= 377 7619
imp 11634 89
all 11635
imp 11636 89
= 2297 7619
imp 11638 89
all 11639
imp 11640 89
= 2383 7619
imp 11642 89
all 11643
imp 11644 89
imp 2305 9328
all 11646
all 11647
imp 11648 2406
imp 11649 89
imp 11650 89
imp 392 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 2476 10122
all 11660
all 11661
imp 11662 2511
imp 11663 89
imp 11664 89
imp 392 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 2533
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 581 10520
all 11679
all 11680
imp 11681 599
imp 11682 89
imp 11683 89
imp 392 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 2585
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 2542 11698
imp 220 11699
all 11700
imp 11701 2599
imp 11702 89
imp 11703 89
imp 11678 11704
imp 11705 89
imp 11706 89
imp 2472 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 2457 11712
imp 2421 11713
imp 11659 11714
imp 11645 11715
imp 2382 11716
imp 2348 11717
imp 11641 11718
imp 2296 11719
imp 2291 11720
imp 11637 11721
imp 11633 11722
imp 2801 11723
imp 2637 11724
imp 2083 11725
all 11726
all 11727
all 11728
all 11729
all 11730
all 11731
all 11732
all 11733
all 11734
all 11735
all 11736
all 11737
all 11738
all 11739
* 872 917
+ 913 51
* 11741 11742
spec 2836 11743 3791
spec 11740 872 11744
spec 11576 872 11745
spec 11236 456 11746
spec 10878 399 11747
spec 10500 393 11748
spec 10102 878 11749
spec 9705 968 11750
spec 9308 913 11751
spec 8888 710 11752
spec 8469 291 11753
spec 8044 127 11754
spec 7615 112 11755
spec 7229 17 11756
spec 6789 5 11757
spec 6390 1 11758
mp 2083 11759 3791
mp 2637 11760 3791
mp 2801 11761 3791
mp 6049 11762 3791
* 51 376
+ 11764 1
= 11765 5873
imp 11766 89
all 11767
imp 11768 89
= 377 11764
imp 11770 89
all 11771
imp 11772 89
= 11765 5
imp 11774 89
all 11775
imp 11776 89
imp 11777 2461
imp 11773 11778
= 377 17
imp 11780 89
all 11781
imp 11782 89
imp 108 2461
imp 11783 11784
all 11785
spec 125 376 3791
spec 11786 11764 11787
spec 11779 11743 11788
= 376 11764
= 376 1
imp 11791 2461
spec 110 376 3791
spec 11792 11764 11793
+ 51 51
= 1 11764
= 11764 1
* 51 11795
= 11798 1
* 51 51
+ 11800 11800
= 11801 1
+ 51 11800
= 11803 216
spec 56 51 3791
refl 11803
law 11806
subst 11804 11800 51 11805 11807
+ 1 11800
= 11801 11809
refl 11801
law 11811
subst 11810 11800 51 11805 11812
subst 11802 11803 11795 11808 11813
* 51 216
+ 11800 55
= 11815 11816
* 51 8
+ 378 55
= 11818 11819
all 11820
spec 74 51 3791
spec 11821 51 11822
spec 11817 51 11823
subst 11799 11801 11795 11814 11824
= 11764 55
= 1 11795
= 11795 1
s 776
= 11829 193
add0 51
law 11831
refl 11829
law 11833
subst 11830 776 51 11832 11834
addS 51 0
law 11836
subst 11828 11829 376 11835 11837
refl 11795
law 11839
subst 11827 11795 376 11838 11840
refl 11764
law 11842
subst 11826 376 11795 11841 11843
subst 11797 11798 11795 11825 11844
subst 11796 11764 11795 11845 11843
subst 11791 11795 11764 11846 11841
mp 11790 11794 11847
mp 11773 11789 11848
+ 5873 1
= 11850 5873
imp 11851 89
all 11852
imp 11853 89
= 11765 6151
imp 11855 89
all 11856
imp 11857 89
+ 6151 1
= 11859 5
imp 11860 89
all 11861
imp 11862 89
imp 11863 11777
imp 11858 11864
= 11765 17
imp 11866 89
all 11867
imp 11868 89
imp 108 11777
imp 11869 11870
all 11871
spec 125 11764 3791
spec 11872 11743 11873
spec 11865 11743 11874
= 377 5845
imp 11876 89
all 11877
imp 11878 89
= 216 5872
imp 11880 89
all 11881
imp 11882 89
= 216 6149
imp 11884 89
all 11885
imp 11886 89
* 6149 5
= 11765 11888
imp 11889 89
all 11890
imp 11891 89
imp 2461 11892
imp 11887 11893
= 216 6538
imp 11895 89
all 11896
imp 11897 89
+ 817 1
* 6538 5
= 11899 11900
imp 11901 89
all 11902
imp 11903 89
imp 108 11904
imp 11898 11905
all 11906
= 11899 148
imp 11908 89
all 11909
imp 11910 89
imp 108 11911
imp 2656 11912
all 11913
all 11914
spec 157 51 3791
spec 11915 11741 11916
spec 11907 376 11917
spec 11894 11742 11918
= 216 5703
imp 11920 89
all 11921
imp 11922 89
imp 220 11923
imp 6159 11924
spec 576 872 3791
spec 11925 917 11926
mp 5950 11927 3791
imp 2305 631
all 11929
all 11930
= 5667 1949
imp 11932 89
all 11933
imp 11934 89
+ 1954 915
= 17 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11935 11941
imp 11942 89
imp 11943 89
imp 11931 11944
imp 11945 89
imp 11946 89
imp 392 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 5841 631
all 11956
all 11957
= 423 4265
imp 11959 89
all 11960
imp 11961 89
+ 4270 112
= 17 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11962 11968
imp 11969 89
imp 11970 89
imp 11958 11971
imp 11972 89
imp 11973 89
imp 392 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 11982 220
spec 702 915 3791
spec 11983 917 11984
mp 11955 11985 3791
mp 6256 11928 11986
mp 11883 11919 11987
= 969 1
+ 51 913
= 1 5845
+ 968 1
+ 1 968
= 11992 11993
spec 15 913 3791
spec 11994 51 11995
refl 11742
law 11997
subst 11991 11742 11990 11996 11998
= 5845 1
+ 913 0
s 12001
+ 968 0
s 12003
= 12004 193
add0 913
law 12006
refl 12002
law 12008
subst 12005 12001 913 12007 12009
addS 913 0
law 12011
subst 12000 12002 1194 12010 12012
subst 11991 11742 1194 12013 11998
subst 11989 11742 11990 11996 12014
subst 11989 11990 11742 11999 12015
= 377 6
imp 12017 89
all 12018
imp 12019 89
imp 220 12020
spec 175 51 3791
spec 12021 913 12022
= 423 1949
imp 12024 89
all 12025
imp 12026 89
+ 1954 112
= 17 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12027 12033
imp 12034 89
imp 12035 89
imp 2324 12036
imp 12037 89
imp 12038 89
imp 392 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 220
imp 581 2321
all 12049
all 12050
imp 12051 599
imp 12052 89
imp 12053 89
imp 392 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 220
all 12063
= 216 376
imp 12065 89
all 12066
imp 12067 89
spec 614 376 3791
spec 226 51 3791
mp 12068 12069 12070
spec 12064 968 12071
spec 12048 913 12072
mp 5911 12073 3791
mp 6642 12023 12074
subst 2461 1194 11742 12016 12075
mp 11879 11988 12076
mp 11769 11875 12077
= 11743 11743
= 5873 1
imp 12080 11863
spec 110 11743 3791
spec 12081 11743 12082
refl 11743
law 12084
mp 12079 12083 12085
mp 11854 12078 12086
mp 11769 11849 12087
mp 5954 11763 12088
mp 5950 12089 3791
spec 92 873 3791
mp 5946 12090 12091
* 917 11742
* 872 12093
= 12094 11743
spec 5940 12093 3791
* 913 5845
* 1484 12097
= 12098 1
* 913 872
* 917 12100
* 917 872
+ 12101 12102
= 1 5873
* 12102 11990
* 913 1484
+ 51 968
* 12106 12107
= 12108 1
+ 12102 12101
+ 12106 1
+ 1 12106
= 12111 12112
spec 15 12102 3791
spec 12113 12101 12114
* 12102 51
* 12102 913
+ 12116 12117
* 12106 51
* 12106 968
+ 12119 12120
= 12121 1
+ 12102 12117
+ 12106 12120
= 12124 12111
= 12120 1
* 872 913
* 917 12127
* 1484 968
* 913 12129
= 12130 3643
* 1 1484
= 5674 12132
spec 66 872 3791
spec 12133 913 12134
refl 12128
law 12136
subst 12131 12127 12100 12135 12137
* 12106 1
* 913 5674
= 12139 12140
* 3757 1
* 968 59
= 12142 12143
all 12144
spec 86 917 3791
spec 12145 872 12146
spec 12141 913 12147
subst 12126 12128 12101 12138 12148
refl 12123
law 12150
subst 12125 12117 12101 12149 12151
+ 1 12120
= 12121 12153
spec 53 12102 3791
refl 12118
law 12156
subst 12154 12116 12102 12155 12157
subst 12122 12123 12110 12152 12158
* 12106 216
+ 12119 12139
= 12160 12161
* 968 720
* 12163 8
* 12163 5
* 12163 1
+ 12165 12166
= 12164 12167
all 12168
spec 74 12102 3791
spec 12169 51 12170
spec 12162 913 12171
subst 12109 12118 12110 12159 12172
subst 12109 12110 12103 12115 12173
* 12102 11742
* 12106 5845
= 12176 12139
refl 12175
law 12178
subst 12177 11742 11990 11996 12179
* 1 5845
= 5873 12181
spec 12133 917 12134
subst 12182 11741 12102 12183 12085
subst 12080 12175 12105 12180 12184
subst 12080 12105 12103 12174 12185
subst 12104 11743 12103 12186 12085
* 917 913
+ 917 12188
* 872 12189
* 913 968
+ 913 12191
* 1484 12192
= 12193 1
* 872 12188
+ 11741 12195
* 1484 12191
+ 5872 12197
= 12198 1
+ 12102 12195
+ 12106 12197
= 12201 12111
= 12197 1
* 11741 913
* 5872 968
* 1 968
= 12205 12206
refl 12204
law 12208
subst 12207 11741 12102 12183 12209
= 1 12205
* 5872 1
* 1484 3643
= 12212 12213
* 5703 1
* 720 59
= 12215 12216
all 12217
spec 86 872 3791
spec 12218 917 12219
spec 12214 913 12220
subst 12211 12204 12195 12221 12209
subst 12203 12204 12117 12210 12222
subst 12203 12117 12128 12148 12223
subst 12203 12128 12101 12138 12224
refl 12200
law 12226
subst 12202 12195 12101 12225 12227
+ 1 12197
= 12198 12229
refl 12196
law 12231
subst 12230 11741 12102 12183 12232
subst 12199 12200 12110 12228 12233
+ 913 1
* 1484 12235
+ 5872 5674
= 12236 12237
* 720 8
+ 5703 5705
= 12239 12240
all 12241
spec 74 872 3791
spec 12242 917 12243
spec 12238 12188 12244
subst 12194 12196 12110 12234 12245
subst 12194 12110 12103 12115 12246
= 12098 5674
= 12097 1
* 917 11990
* 913 12107
= 12251 1
* 917 51
+ 12253 12188
* 913 51
+ 12255 12191
+ 1 12191
= 12256 12257
spec 53 917 3791
refl 12254
law 12260
subst 12258 12253 917 12259 12261
* 913 216
+ 12255 3643
= 12263 12264
* 968 8
+ 3757 3759
= 12266 12267
all 12268
spec 74 917 3791
spec 12269 51 12270
spec 12265 913 12271
subst 12252 12254 12189 12262 12272
= 12097 3643
refl 12093
law 12275
subst 12274 11742 11990 11996 12276
subst 12249 12250 12189 12273 12277
refl 12094
law 12279
subst 12248 12093 12189 12278 12280
subst 12099 12190 12103 12247 12281
subst 12099 12103 11743 12187 12282
mp 12095 12096 12283
intro 12284
mp 5942 12092 12285
mp 5938 12286 3791
mp 5911 12287 3791
+ 5845 1
= 12289 5873
imp 12290 89
all 12291
imp 12292 89
= 5636 5845
imp 12294 89
all 12295
imp 12296 89
= 5667 6150
imp 12298 89
all 12299
imp 12300 89
+ 6150 1
= 12302 5
imp 12303 89
all 12304
imp 12305 89
imp 12306 5671
imp 12301 12307
= 2292 17
imp 12309 89
all 12310
imp 12311 89
imp 108 5702
imp 12312 12313
all 12314
spec 125 1194 3791
spec 12315 11742 12316
spec 12308 11743 12317
spec 92 1194 3791
subst 5671 1194 11742 12016 12319
mp 12297 12318 12320
* 51 5845
+ 12322 1
= 12323 5873
imp 12324 89
all 12325
imp 12326 89
= 12289 12322
imp 12328 89
all 12329
imp 12330 89
* 51 6150
= 12302 12332
imp 12333 89
all 12334
imp 12335 89
+ 12332 1
= 12337 5
imp 12338 89
all 12339
imp 12340 89
imp 12341 12306
imp 12336 12342
+ 6539 1
= 12344 17
imp 12345 89
all 12346
imp 12347 89
= 12344 5
imp 12349 89
all 12350
imp 12351 89
imp 108 12352
imp 12348 12353
all 12354
* 51 11742
spec 125 11742 3791
spec 12355 12356 12357
spec 12343 11743 12358
= 11742 12356
imp 12000 12306
spec 110 11742 3791
spec 12361 12356 12362
= 1 12322
= 12322 1
* 51 11990
* 51 12107
= 12367 1
+ 11800 2144
+ 11800 7671
= 12370 1
+ 51 2144
+ 51 7671
= 12373 216
spec 56 913 3791
refl 12372
law 12376
subst 12374 2144 913 12375 12377
+ 1 7671
= 12370 12379
refl 12369
law 12381
subst 12380 11800 51 11805 12382
subst 12371 12372 11990 12378 12383
spec 11817 913 11823
subst 12368 12369 11990 12384 12385
= 12322 55
refl 12356
law 12388
subst 12387 11742 11990 11996 12389
subst 12365 12366 11990 12386 12390
subst 12364 12356 11990 12391 12389
subst 12000 11990 12356 12392 11996
mp 12360 12363 12393
mp 12331 12359 12394
= 12337 6151
imp 12396 89
all 12397
imp 12398 89
imp 11863 12341
imp 12399 12400
* 51 6539
+ 12402 1
= 12403 17
imp 12404 89
all 12405
imp 12406 89
= 12403 5
imp 12408 89
all 12409
imp 12410 89
imp 108 12411
imp 12407 12412
all 12413
spec 125 12356 3791
spec 12414 11743 12415
spec 12401 11743 12416
= 12289 5845
imp 12418 89
all 12419
imp 12420 89
= 12337 11888
imp 12422 89
all 12423
imp 12424 89
imp 12306 12425
imp 11887 12426
spec 11907 11742 11917
spec 12427 11742 12428
mp 11883 12429 11987
spec 92 11742 3791
mp 12421 12430 12431
mp 12327 12417 12432
mp 11854 12433 12086
mp 12327 12395 12434
mp 12293 12321 12435
mp 5877 12288 12436
mp 5871 12437 3791
= 377 2142
imp 12439 89
all 12440
imp 12441 89
imp 12020 220
spec 705 51 3791
spec 12443 710 12444
+ 710 51
+ 917 51
= 12447 1
+ 51 710
= 1 2142
= 2142 1
+ 917 1
+ 1 917
= 12452 12453
spec 15 710 3791
spec 12454 51 12455
= 1 12447
+ 710 0
s 12458
+ 917 0
s 12460
= 12461 193
add0 710
law 12463
refl 12459
law 12465
subst 12462 12458 710 12464 12466
addS 710 0
law 12468
subst 12448 12459 711 12467 12469
refl 12446
law 12471
subst 12457 12446 711 12470 12472
subst 12451 12446 12449 12456 12473
refl 711
law 12475
subst 12450 711 12449 12474 12476
subst 12448 12449 711 12477 12456
= 11850 12447
imp 12479 89
all 12480
imp 12481 89
imp 11863 2461
imp 6155 12483
spec 11786 11743 11787
spec 12484 12446 12485
mp 5954 12486 12088
= 216 5873
imp 12488 89
all 12489
imp 12490 89
= 216 6151
imp 12492 89
all 12493
imp 12494 89
imp 6226 2511
imp 12496 89
imp 12497 89
imp 392 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 11863
imp 6159 12507
imp 12495 12508
= 216 6540
imp 12510 89
all 12511
imp 12512 89
imp 581 4122
all 12514
all 12515
imp 12516 599
imp 12517 89
imp 12518 89
imp 392 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
+ 6540 1
= 12528 5
imp 12529 89
all 12530
imp 12531 89
imp 12527 12532
imp 569 12533
imp 12513 12534
all 12535
spec 2842 11743 3791
spec 12536 872 12537
spec 12509 12446 12538
imp 2461 220
imp 12068 12540
imp 108 220
imp 569 12542
all 12543
spec 125 51 3791
spec 12544 376 12545
spec 12541 11743 12546
spec 102 51 3791
mp 12068 12547 12548
mp 5954 12549 12088
mp 12491 12539 12550
mp 5950 12551 3791
mp 5871 12552 3791
mp 12482 12487 12553
subst 2461 12446 711 12478 12554
mp 12442 12445 12555
mp 3677 12438 12556
mp 4287 12557 3791
= 6160 5
imp 12559 89
all 12560
imp 12561 89
* 942 5
+ 17 12563
+ 51 6995
= 12564 12565
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 6365
imp 12573 89
imp 12574 89
imp 12562 12575
imp 12576 89
imp 12577 89
imp 2472 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 5745 89
imp 5734 12584
imp 12585 89
spec 12581 1 3791
mp 2472 3791 3791
mp 5734 3791 3791
mp 5745 3791 3791
mp 5749 12590 3791
intro 12591
mp 5752 12589 12592
intro 12593
mp 5755 12588 12594
intro 12595
mp 5758 12587 12596
intro 12597
intro 12598
intro 12590
intro 12600
mp 12585 3791 12601
intro 12602
dne 12603
mp 5745 12599 12604
intro 12605
intro 12589
intro 12607
mp 12585 3791 12608
intro 12609
dne 12610
mp 5734 12606 12611
intro 12612
= 3759 6151
imp 12614 89
all 12615
imp 12616 89
= 2292 4265
imp 12618 89
all 12619
imp 12620 89
+ 4270 872
= 17 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12629 89
imp 11958 12630
imp 12631 89
imp 12632 89
imp 392 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
= 59 112
imp 12642 89
all 12643
imp 12644 89
= 1 17
imp 888 12646
imp 12645 12647
all 12648
imp 12649 89
imp 11783 12650
imp 12651 89
imp 6328 2585
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
+ 17 4176
* 291 1
+ 51 12659
= 12658 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 6351 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 6337 12674
imp 220 12675
all 12676
imp 2476 631
all 12678
all 12679
imp 12680 2511
imp 12681 89
imp 12682 89
imp 392 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
= 59 6540
imp 12692 89
all 12693
imp 12694 89
= 6160 17
imp 12696 89
all 12697
imp 12698 89
+ 112 12563
= 12700 12565
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 12699 12708
imp 12709 89
imp 12695 12710
imp 12691 12711
imp 12677 12712
imp 12657 12713
imp 6548 12714
imp 12652 12715
imp 2801 12716
imp 2637 12717
imp 2083 12718
= 377 112
imp 12720 89
all 12721
imp 12722 89
= 1 112
imp 888 12724
imp 2775 12725
all 12726
imp 12727 89
imp 12723 12728
imp 12729 89
imp 6726 12668
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
* 393 5
+ 17 12736
* 393 1
+ 51 12738
= 12737 12739
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 6749 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 6735 12753
imp 220 12754
all 12755
= 59 6981
imp 12757 89
all 12758
imp 12759 89
= 169 112
imp 12761 89
all 12762
imp 12763 89
* 1684 5
+ 127 12765
+ 51 7387
= 12766 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 12764 12775
imp 12776 89
imp 12760 12777
imp 700 12778
imp 12756 12779
imp 12735 12780
imp 6989 12781
imp 12730 12782
imp 2801 12783
imp 2637 12784
imp 2083 12785
all 12786
= 377 127
imp 12788 89
all 12789
imp 12790 89
= 59 291
imp 12792 89
all 12793
imp 12794 89
= 1 127
imp 888 12796
imp 12795 12797
all 12798
imp 12799 89
imp 12791 12800
imp 12801 89
imp 5053 2688
imp 12803 89
imp 12804 89
imp 392 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 12813 12747
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 7188 2711
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 2720 12824
imp 220 12825
all 12826
= 59 3817
imp 12828 89
all 12829
imp 12830 89
= 169 127
imp 12832 89
all 12833
imp 12834 89
+ 291 2574
= 12836 2577
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12835 12844
imp 12845 89
imp 12831 12846
imp 700 12847
imp 12827 12848
imp 12818 12849
imp 2656 12850
imp 12802 12851
imp 2801 12852
imp 2637 12853
imp 2083 12854
all 12855
all 12856
spec 2850 1 3791
spec 2849 5873 12858
spec 12857 1484 12859
spec 12787 872 12860
spec 12719 913 12861
mp 2083 12862 3791
mp 2637 12863 3791
mp 2801 12864 3791
mp 2472 12865 3791
mp 6159 12866 3791
mp 5800 12867 3791
mp 5827 12868 3791
mp 12641 12869 3791
* 1484 5845
* 913 12871
= 12872 5873
spec 12615 12871 3791
* 720 6150
* 968 12875
= 12876 1
* 968 1484
* 913 12878
+ 12879 12106
= 1 6151
= 6151 1
+ 51 915
* 12163 12883
= 12884 1
+ 12106 12879
+ 12163 1
+ 1 12163
= 12887 12888
spec 15 12106 3791
spec 12889 12879 12890
* 12163 51
* 12163 915
+ 12892 12893
= 12894 1
+ 12163 12893
= 12896 12887
= 12893 1
* 720 915
* 968 12899
= 12900 3759
* 1 720
= 5705 12902
spec 66 1484 3791
spec 12903 968 12904
refl 12130
law 12906
subst 12901 12129 12878 12905 12907
* 968 5705
= 12166 12909
* 5614 1
* 915 59
= 12911 12912
all 12913
spec 86 913 3791
spec 12914 1484 12915
spec 12910 968 12916
subst 12898 12130 12879 12908 12917
refl 12124
law 12919
subst 12897 12120 12879 12918 12920
+ 1 12893
= 12894 12922
spec 53 12106 3791
refl 12121
law 12925
subst 12923 12119 12106 12924 12926
subst 12895 12124 12886 12921 12927
* 12163 216
+ 12892 12166
= 12929 12930
* 915 935
* 12932 8
* 12932 5
* 12932 1
+ 12934 12935
= 12933 12936
all 12937
spec 74 12106 3791
spec 12938 51 12939
spec 12931 968 12940
subst 12885 12121 12886 12928 12941
subst 12885 12886 12880 12891 12942
* 12163 6150
= 12944 12166
+ 915 1
+ 1 915
= 12946 12947
spec 15 968 3791
spec 12948 51 12949
refl 12176
law 12951
subst 12945 5845 12107 12950 12952
* 1 6150
= 6151 12954
spec 12903 913 12904
refl 5873
law 12957
subst 12955 5872 12106 12956 12958
subst 12882 12176 12108 12953 12959
subst 12882 12108 12880 12943 12960
subst 12881 5873 12880 12961 12958
+ 12878 1484
* 913 12963
* 915 720
+ 12965 1
* 968 12966
* 968 12965
+ 12968 3759
= 12967 12969
* 915 8
+ 5614 5616
= 12971 12972
all 12973
spec 74 913 3791
spec 12974 12878 12975
spec 12970 1484 12976
= 12876 3759
= 12875 1
* 1484 12107
* 720 12883
= 12981 1
+ 1484 12878
+ 720 1
+ 1 720
= 12984 12985
spec 15 1484 3791
spec 12986 12878 12987
* 1484 51
+ 12989 12129
* 720 51
+ 12991 12899
= 12992 1
+ 1484 12129
+ 720 12899
= 12995 12984
refl 12994
law 12997
subst 12996 12129 12878 12905 12998
+ 1 12899
= 12992 13000
spec 53 1484 3791
refl 12990
law 13003
subst 13001 12989 1484 13002 13004
subst 12993 12994 12983 12999 13005
* 720 216
+ 12991 5705
= 13007 13008
* 935 8
+ 5735 5737
= 13010 13011
all 13012
spec 74 1484 3791
spec 13013 51 13014
spec 13009 968 13015
subst 12982 12990 12983 13006 13016
subst 12982 12983 12963 12988 13017
= 12875 5705
refl 12871
law 13020
subst 13019 5845 12107 12950 13021
subst 12979 12980 12963 13018 13022
refl 12872
law 13024
subst 12978 12871 12963 13023 13025
subst 12877 12964 12880 12977 13026
subst 12877 12880 5873 12962 13027
mp 12873 12874 13028
intro 13029
mp 12617 12870 13030
mp 12586 12613 13031
intro 13032
mp 5749 3791 3791
intro 13034
intro 13035
mp 5828 3791 13036
intro 13037
dne 13038
mp 5749 13033 13039
intro 13040
mp 5827 3791 3791
intro 13042
intro 13043
mp 5828 3791 13044
intro 13045
dne 13046
mp 5827 13041 13047
intro 13048
mp 5829 3791 3791
intro 13050
intro 13051
mp 5831 3791 13052
intro 13053
dne 13054
mp 5829 13049 13055
intro 13056
mp 5800 3791 3791
intro 13058
intro 13059
mp 5831 3791 13060
intro 13061
dne 13062
mp 5800 13057 13063
intro 13064
mp 5832 3791 3791
intro 13066
intro 13067
mp 5834 3791 13068
intro 13069
dne 13070
mp 5832 13065 13071
intro 13072
intro 12588
intro 13074
mp 5834 3791 13075
intro 13076
dne 13077
mp 2472 13073 13078
intro 13079
mp 5835 13080 3791
mp 12583 3791 13081
intro 13082
gen 13083
mp 5837 12558 13084
intro 13085
dne 13086
mp 5761 3791 13087
intro 13088
gen 13089
mp 4289 3791 13090
intro 13091
dne 13092
mp 5729 3791 13093
intro 13094
gen 13095
mp 4292 3791 13096
intro 13097
dne 13098
mp 5698 3791 13099
intro 13100
gen 13101
mp 4295 3791 13102
intro 13103
dne 13104
mp 5666 3791 13105
intro 13106
gen 13107
mp 4298 3791 13108
intro 13109
dne 13110
mp 5635 3791 13111
intro 13112
gen 13113
mp 4301 3791 13114
intro 13115
dne 13116
mp 5608 3791 13117
intro 13118
gen 13119
mp 4304 5588 13120
intro 13121
dne 13122
mp 4248 3791 13123
intro 13124
gen 13125
mp 3956 3791 13126
intro 13127
dne 13128
mp 4232 3791 13129
intro 13130
gen 13131
mp 3959 3791 13132
intro 13133
dne 13134
mp 4216 3791 13135
intro 13136
gen 13137
mp 3962 3791 13138
intro 13139
dne 13140
mp 4200 3791 13141
intro 13142
gen 13143
mp 3965 4184 13144
intro 13145
dne 13146
intro 13147
intro 13148
intro 13149
intro 13150
intro 13151
intro 13152
intro 13153
intro 13154
gen 13155
gen 13156
gen 13157
gen 13158
gen 13159
gen 13160
mp 3030 3810 13161
intro 13162
= 377 393
imp 13164 89
all 13165
imp 13166 89
= 59 399
imp 13168 89
all 13169
imp 13170 89
= 1 393
imp 888 13172
imp 13171 13173
all 13174
imp 13175 89
imp 13167 13176
imp 13177 89
= 216 127
imp 13179 89
all 13180
imp 13181 89
imp 2859 2736
all 13183
all 13184
= 423 2864
imp 13186 89
all 13187
imp 13188 89
+ 2869 112
= 17 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
imp 13197 89
imp 13185 13198
imp 13199 89
imp 13200 89
imp 392 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
imp 13209 2762
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
= 7 291
imp 13215 89
all 13216
imp 13217 89
* 5 917
s 13219
+ 13220 1
= 13221 405
imp 13222 89
all 13223
imp 13224 89
+ 410 13219
= 127 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13225 13231
imp 13232 89
imp 270 13233
imp 581 13234
all 13235
all 13236
imp 13237 599
imp 13238 89
imp 13239 89
imp 392 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 3177 89
imp 13248 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13218 13255
imp 220 13256
all 13257
= 423 393
imp 13259 89
all 13260
imp 13261 89
+ 399 4176
= 13263 12660
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
imp 13262 13271
imp 13272 89
imp 12795 13273
imp 675 13274
imp 13258 13275
imp 13214 13276
imp 13182 13277
imp 13178 13278
= 377 399
imp 13280 89
all 13281
imp 13282 89
= 59 456
imp 13284 89
all 13285
imp 13286 89
= 1 399
imp 888 13288
imp 13287 13289
all 13290
imp 13291 89
imp 13283 13292
imp 13293 89
= 216 291
imp 13295 89
all 13296
imp 13297 89
imp 2893 13234
all 13299
all 13300
= 423 2899
imp 13302 89
all 13303
imp 13304 89
+ 2904 112
= 17 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13305 13311
imp 13312 89
imp 13313 89
imp 13301 13314
imp 13315 89
imp 13316 89
imp 392 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 13249
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
= 7 393
imp 13331 89
all 13332
imp 13333 89
* 5 913
s 13335
+ 13336 1
= 13337 405
imp 13338 89
all 13339
imp 13340 89
+ 410 13335
= 127 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13341 13347
imp 13348 89
imp 270 13349
imp 581 13350
all 13351
all 13352
imp 13353 599
imp 13354 89
imp 13355 89
imp 392 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 3345 89
imp 13364 13365
imp 13366 89
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13334 13371
imp 220 13372
all 13373
+ 456 12736
= 13375 12739
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 455 13383
imp 13384 89
imp 2645 13385
imp 700 13386
imp 13374 13387
imp 13330 13388
imp 13298 13389
imp 13294 13390
all 13391
= 377 456
imp 13393 89
all 13394
imp 13395 89
= 59 878
imp 13397 89
all 13398
imp 13399 89
= 1 456
imp 888 13401
imp 13400 13402
all 13403
imp 13404 89
imp 13396 13405
imp 13406 89
imp 719 13350
all 13408
all 13409
imp 13410 2688
imp 13411 89
imp 13412 89
imp 392 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 13365
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
* 5 968
s 13427
+ 13428 1
= 13429 405
imp 13430 89
all 13431
imp 13432 89
+ 410 13427
= 127 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 13433 13439
imp 13440 89
imp 270 13441
imp 581 13442
all 13443
all 13444
imp 13445 599
imp 13446 89
imp 13447 89
imp 392 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 3505 89
imp 13456 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 2720 13463
imp 220 13464
all 13465
+ 878 2574
= 13467 2577
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 719 13475
imp 13476 89
imp 13171 13477
imp 700 13478
imp 13466 13479
imp 13426 13480
imp 2656 13481
imp 13407 13482
all 13483
all 13484
= 377 878
imp 13486 89
all 13487
imp 13488 89
= 59 710
imp 13490 89
all 13491
imp 13492 89
= 1 878
imp 888 13494
imp 13493 13495
all 13496
imp 13497 89
imp 13489 13498
imp 13499 89
imp 2699 13457
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 3651 89
imp 2750 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 2720 13512
imp 220 13513
all 13514
+ 710 2574
= 13516 2577
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 2859 13524
imp 13525 89
imp 2775 13526
imp 700 13527
imp 13515 13528
imp 13505 13529
imp 2656 13530
imp 13500 13531
all 13532
all 13533
all 13534
spec 2800 127 3791
spec 13535 112 13536
spec 13485 17 13537
spec 13392 5 13538
spec 13279 1 13539
intro 13540
intro 13541
intro 13542
gen 13543
gen 13544
gen 13545
gen 13546
gen 13547
mp 2851 13163 13548
intro 13549
= 17 193
imp 13551 89
all 13552
spec 221 5 3791
mp 569 13554 3791
= 128 17
imp 13556 89
all 13557
imp 13558 89
imp 581 2672
all 13560
all 13561
imp 13562 599
imp 13563 89
imp 13564 89
imp 392 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
* 1 127
= 17 13574
imp 13575 89
imp 13573 13576
imp 13577 89
imp 13578 89
all 13579
= 169 292
imp 13581 89
all 13582
imp 13583 89
imp 13584 472
all 13585
all 13586
* 851 5
s 13588
= 290 13589
imp 13590 89
all 13591
imp 13592 89
* 1 13589
+ 13594 127
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13593 13600
imp 13601 89
imp 13602 89
imp 13587 13603
imp 13604 89
imp 13605 89
imp 392 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 398 2672
all 13615
all 13616
imp 13617 440
imp 13618 89
imp 13619 89
imp 392 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 455 2736
all 13629
all 13630
imp 13631 491
imp 13632 89
imp 13633 89
imp 392 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
* 1 291
= 5 13643
imp 13644 89
imp 13642 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13628 13650
imp 398 2736
all 13652
all 13653
imp 13654 440
imp 13655 89
imp 13656 89
imp 392 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 455 13234
all 13666
all 13667
imp 13668 491
imp 13669 89
imp 13670 89
imp 392 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
* 1 393
= 5 13680
imp 13681 89
imp 13679 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13665 13687
all 13688
spec 513 112 3791
spec 13689 1 13690
spec 13651 5 13691
imp 2779 2672
all 13693
all 13694
* 228 5
s 13696
= 1736 13697
imp 13698 89
all 13699
imp 13700 89
* 1 13697
+ 13702 291
= 17 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13701 13708
imp 13709 89
imp 13710 89
imp 13695 13711
imp 13712 89
imp 13713 89
imp 392 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
subst 13722 17 193 3791 3791
mp 13614 13692 13723
+ 291 1
= 13725 112
imp 13726 89
all 13727
imp 13728 89
+ 1250 1
= 13730 112
imp 13731 89
all 13732
imp 13733 89
= 13725 1250
imp 13735 89
all 13736
imp 13737 89
+ 393 1
= 13739 1737
imp 13740 89
all 13741
imp 13742 89
+ 1737 1
= 13744 5
imp 13745 89
all 13746
imp 13747 89
= 13739 5
imp 13749 89
all 13750
imp 13751 89
imp 13748 13752
imp 13743 13753
= 989 17
imp 13755 89
all 13756
imp 13757 89
= 989 5
imp 13759 89
all 13760
imp 13761 89
imp 108 13762
imp 13758 13763
all 13764
spec 125 127 3791
spec 13765 4479 13766
spec 13754 17 13767
= 127 4479
= 291 1
imp 13770 13752
spec 110 127 3791
spec 13771 4479 13772
= 1 1250
spec 56 127 3791
refl 4479
law 13776
subst 13774 4479 127 13775 13777
mp 13769 13773 13778
mp 13738 13768 13779
* 5 291
+ 13781 1
= 13782 112
imp 13783 89
all 13784
imp 13785 89
= 13730 13781
imp 13787 89
all 13788
imp 13789 89
* 17 393
= 13744 13791
imp 13792 89
all 13793
imp 13794 89
+ 13791 1
= 13796 5
imp 13797 89
all 13798
imp 13799 89
imp 13800 13748
imp 13795 13801
+ 1606 1
= 13803 17
imp 13804 89
all 13805
imp 13806 89
= 13803 5
imp 13808 89
all 13809
imp 13810 89
imp 108 13811
imp 13807 13812
all 13813
spec 125 4479 3791
spec 13814 13574 13815
spec 13802 17 13816
= 13725 291
imp 13818 89
all 13819
imp 13820 89
= 13744 69
imp 13822 89
all 13823
imp 13824 89
imp 13752 13825
imp 569 13826
spec 11915 1 11916
spec 11914 127 13828
spec 13827 127 13829
imp 13642 220
imp 13248 220
all 13832
spec 614 127 3791
mp 13298 13834 3791
spec 13833 5 13835
spec 13831 1 13836
mp 13573 13837 3791
mp 220 13830 13838
spec 92 127 3791
mp 13821 13839 13840
mp 13790 13817 13841
= 13574 17
= 13781 1
imp 13844 13800
spec 110 13574 3791
spec 13845 17 13846
refl 17
law 13848
subst 12724 17 13574 3791 13849
mp 13843 13847 13850
mp 13786 13842 13851
mp 13734 13780 13852
intro 13853
mp 13575 3791 3791
intro 13855
intro 13856
mp 13577 3791 13857
intro 13858
dne 13859
mp 13575 13854 13860
intro 13861
mp 13573 3791 3791
intro 13863
intro 13864
mp 13577 3791 13865
intro 13866
dne 13867
mp 13573 13862 13868
intro 13869
mp 13578 13870 3791
mp 13729 3791 13871
intro 13872
gen 13873
mp 13580 13724 13874
intro 13875
dne 13876
mp 13559 3791 13877
intro 13878
gen 13879
mp 13553 13555 13880
intro 13881
dne 13882
intro 13883
intro 13884
intro 13885
gen 13886
gen 13887
gen 13888
mp 2843 13550 13889
intro 13890
* 5 5359
s 13892
+ 13893 1
= 13894 405
imp 13895 89
all 13896
imp 13897 89
+ 410 13892
= 127 13899
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
imp 13898 13904
imp 13905 89
imp 270 13906
imp 719 13907
all 13908
all 13909
imp 13910 755
imp 13911 89
imp 13912 89
imp 392 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 795
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 270 13929
imp 4024 13930
all 13931
all 13932
imp 13933 89
imp 6513 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 7719 5298
imp 7704 13943
imp 5096 13944
all 13945
all 13946
all 13947
* 873 968
s 13949
= 2143 13950
imp 13951 89
all 13952
imp 13953 89
* 1 13950
+ 13955 917
= 915 13956
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 13954 13961
imp 13962 89
imp 2084 5323
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13963 13972
imp 13973 89
imp 13974 89
imp 13948 13975
imp 13976 89
imp 13977 89
imp 7685 13978
imp 13979 89
imp 13980 89
imp 13942 13981
imp 13982 89
= 377 720
imp 13984 89
all 13985
imp 13986 89
= 5730 873
imp 13988 89
all 13989
imp 13990 89
= 5674 720
imp 13992 89
all 13993
imp 13994 89
= 5609 4265
imp 13996 89
all 13997
imp 13998 89
+ 4270 913
= 17 14000
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 13999 14005
imp 14006 89
imp 14007 89
imp 5914 14008
imp 14009 89
imp 14010 89
imp 392 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
= 2143 3566
imp 14020 89
all 14021
imp 14022 89
+ 3571 917
= 17 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14023 14029
imp 14030 89
imp 14031 89
imp 3564 14032
imp 14033 89
imp 14034 89
imp 392 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
= 3397 720
imp 14044 89
all 14045
imp 14046 89
* 5 911
s 14048
+ 14049 1
= 14050 405
imp 14051 89
all 14052
imp 14053 89
+ 410 14048
= 127 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 14054 14060
imp 14061 89
imp 270 14062
imp 5841 14063
all 14064
all 14065
s 12446
+ 14067 1
= 14068 4265
imp 14069 89
all 14070
imp 14071 89
+ 4270 12446
= 17 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14072 14078
imp 14079 89
imp 14080 89
imp 14066 14081
imp 14082 89
imp 14083 89
imp 392 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
* 1786 872
s 14093
= 1397 14094
imp 14095 89
all 14096
imp 14097 89
* 1 14094
+ 14099 953
= 1484 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14098 14105
imp 14106 89
= 6273 4265
imp 14108 89
all 14109
imp 14110 89
+ 4270 6271
= 17 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14111 14117
imp 14118 89
imp 14119 89
imp 14107 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 5765 2559
all 14129
all 14130
imp 14131 5784
imp 14132 89
imp 14133 89
imp 392 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 2533
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
* 5 2193
s 14148
+ 14149 1
= 14150 405
imp 14151 89
all 14152
imp 14153 89
+ 410 14148
= 127 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14154 14160
imp 14161 89
imp 270 14162
imp 581 14163
all 14164
all 14165
imp 14166 599
imp 14167 89
imp 14168 89
imp 392 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 2585
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 5804 14183
imp 220 14184
all 14185
imp 14186 5655
imp 14187 89
imp 14188 89
imp 14147 14189
imp 14190 89
imp 14191 89
imp 2472 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14128 14197
imp 3200 14198
imp 14092 14199
imp 14047 14200
imp 14043 14201
imp 14019 14202
imp 13995 14203
imp 13991 14204
imp 5950 14205
imp 13987 14206
imp 13983 14207
* 5 5502
s 14209
+ 14210 1
= 14211 405
imp 14212 89
all 14213
imp 14214 89
+ 410 14209
= 127 14216
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 14215 14221
imp 14222 89
imp 270 14223
imp 719 14224
all 14225
all 14226
imp 14227 755
imp 14228 89
imp 14229 89
imp 392 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 795
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 270 14246
imp 4531 14247
all 14248
all 14249
imp 14250 89
imp 6954 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 8148 5455
imp 8133 14260
imp 5256 14261
all 14262
all 14263
all 14264
* 1485 915
s 14266
= 5609 14267
imp 14268 89
all 14269
imp 14270 89
* 1 14267
+ 14272 913
= 872 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14271 14278
imp 14279 89
imp 6513 5465
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 14280 14289
imp 14290 89
imp 14291 89
imp 14265 14292
imp 14293 89
imp 14294 89
imp 8114 14295
imp 14296 89
imp 14297 89
imp 14259 14298
imp 14299 89
= 377 935
imp 14301 89
all 14302
imp 14303 89
= 6160 1485
imp 14305 89
all 14306
imp 14307 89
= 5705 935
imp 14309 89
all 14310
imp 14311 89
= 5636 2497
imp 14313 89
all 14314
imp 14315 89
+ 2502 968
= 17 14317
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
imp 14316 14322
imp 14323 89
imp 14324 89
imp 6171 14325
imp 14326 89
imp 14327 89
imp 392 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
= 5609 3686
imp 14337 89
all 14338
imp 14339 89
+ 3691 913
= 17 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14340 14346
imp 14347 89
imp 14348 89
imp 3684 14349
imp 14350 89
imp 14351 89
imp 392 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
= 2242 935
imp 14361 89
all 14362
imp 14363 89
s 12447
+ 14365 1
= 14366 2497
imp 14367 89
all 14368
imp 14369 89
+ 2502 12447
= 17 14371
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 14370 14376
imp 14377 89
imp 14378 89
imp 2495 14379
imp 14380 89
imp 14381 89
imp 392 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
* 2085 1484
s 14391
= 1397 14392
imp 14393 89
all 14394
imp 14395 89
* 1 14392
+ 14397 953
= 720 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14396 14403
imp 14404 89
= 6671 2497
imp 14406 89
all 14407
imp 14408 89
+ 2502 6669
= 17 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14409 14415
imp 14416 89
imp 14417 89
imp 14405 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 6298 14163
all 14427
all 14428
imp 14429 6317
imp 14430 89
imp 14431 89
imp 392 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14440 2533
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
* 5 5031
s 14446
+ 14447 1
= 14448 405
imp 14449 89
all 14450
imp 14451 89
+ 410 14446
= 127 14453
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 14452 14458
imp 14459 89
imp 270 14460
imp 581 14461
all 14462
all 14463
imp 14464 599
imp 14465 89
imp 14466 89
imp 392 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 2585
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 6337 14481
imp 220 14482
all 14483
imp 14484 5687
imp 14485 89
imp 14486 89
imp 14445 14487
imp 14488 89
imp 14489 89
imp 2472 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14426 14495
imp 3369 14496
imp 14390 14497
imp 14364 14498
imp 14360 14499
imp 14336 14500
imp 14312 14501
imp 14308 14502
imp 6159 14503
imp 14304 14504
imp 14300 14505
all 14506
* 5 6790
s 14508
+ 14509 1
= 14510 405
imp 14511 89
all 14512
imp 14513 89
+ 410 14508
= 127 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14514 14520
imp 14521 89
imp 270 14522
imp 719 14523
all 14524
all 14525
imp 14526 755
imp 14527 89
imp 14528 89
imp 392 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 795
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 270 14545
imp 4729 14546
all 14547
all 14548
imp 14549 89
imp 7349 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 8573 6494
imp 8558 14559
imp 6077 14560
all 14561
all 14562
all 14563
* 1299 872
s 14565
= 5636 14566
imp 14567 89
all 14568
imp 14569 89
* 1 14566
+ 14571 968
= 1484 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14570 14577
imp 14578 89
imp 6954 6517
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14579 14588
imp 14589 89
imp 14590 89
imp 14564 14591
imp 14592 89
imp 14593 89
imp 8539 14594
imp 14595 89
imp 14596 89
imp 14558 14597
imp 14598 89
= 377 942
imp 14600 89
all 14601
imp 14602 89
= 6549 1299
imp 14604 89
all 14605
imp 14606 89
= 5737 942
imp 14608 89
all 14609
imp 14610 89
= 5667 5770
imp 14612 89
all 14613
imp 14614 89
+ 5775 915
= 17 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14615 14621
imp 14622 89
imp 14623 89
imp 6560 14624
imp 14625 89
imp 14626 89
imp 392 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
= 169 1484
imp 14636 89
all 14637
imp 14638 89
imp 14639 2321
all 14640
all 14641
* 2243 5
s 14643
= 5636 14644
imp 14645 89
all 14646
imp 14647 89
* 1 14644
+ 14649 968
= 17 14650
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 14648 14655
imp 14656 89
imp 14657 89
imp 14642 14658
imp 14659 89
imp 14660 89
imp 392 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
= 2143 942
imp 14670 89
all 14671
imp 14672 89
s 11742
+ 14674 1
= 14675 5770
imp 14676 89
all 14677
imp 14678 89
+ 5775 11742
= 17 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14679 14685
imp 14686 89
imp 14687 89
imp 14131 14688
imp 14689 89
imp 14690 89
imp 392 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
* 4020 720
s 14700
= 1397 14701
imp 14702 89
all 14703
imp 14704 89
* 1 14701
+ 14706 953
= 935 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14705 14712
imp 14713 89
= 7110 5770
imp 14715 89
all 14716
imp 14717 89
+ 5775 7108
= 17 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14718 14724
imp 14725 89
imp 14726 89
imp 14714 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 6696 14461
all 14736
all 14737
imp 14738 6715
imp 14739 89
imp 14740 89
imp 392 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 2533
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 581 2106
all 14755
all 14756
imp 14757 599
imp 14758 89
imp 14759 89
imp 392 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 2585
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 6735 14774
imp 220 14775
all 14776
imp 14777 5718
imp 14778 89
imp 14779 89
imp 14754 14780
imp 14781 89
imp 14782 89
imp 2472 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14735 14788
imp 3530 14789
imp 14699 14790
imp 14673 14791
imp 14669 14792
imp 14635 14793
imp 14611 14794
imp 14607 14795
imp 6548 14796
imp 14603 14797
imp 14599 14798
all 14799
all 14800
* 5 7230
s 14802
+ 14803 1
= 14804 405
imp 14805 89
all 14806
imp 14807 89
+ 410 14802
= 127 14809
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 14808 14814
imp 14815 89
imp 270 14816
imp 719 14817
all 14818
all 14819
imp 14820 755
imp 14821 89
imp 14822 89
imp 392 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
imp 14831 795
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 270 14839
imp 4894 14840
all 14841
all 14842
imp 14843 89
imp 7780 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 8992 6935
imp 8977 14853
imp 6422 14854
all 14855
all 14856
all 14857
* 1786 1484
s 14859
= 5667 14860
imp 14861 89
all 14862
imp 14863 89
* 1 14860
+ 14865 915
= 720 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 14864 14871
imp 14872 89
imp 7349 6958
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14873 14882
imp 14883 89
imp 14884 89
imp 14858 14885
imp 14886 89
imp 14887 89
imp 8958 14888
imp 14889 89
imp 14890 89
imp 14852 14891
imp 14892 89
= 377 1684
imp 14894 89
all 14895
imp 14896 89
= 6990 1786
imp 14898 89
all 14899
imp 14900 89
= 6995 1684
imp 14902 89
all 14903
imp 14904 89
= 2292 6303
imp 14906 89
all 14907
imp 14908 89
+ 6308 872
= 17 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 14909 14915
imp 14916 89
imp 14917 89
imp 7002 14918
imp 14919 89
imp 14920 89
imp 392 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
= 169 720
imp 14930 89
all 14931
imp 14932 89
imp 14933 2321
all 14934
all 14935
= 5667 1519
imp 14937 89
all 14938
imp 14939 89
+ 1524 915
= 17 14941
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 14940 14946
imp 14947 89
imp 14948 89
imp 14936 14949
imp 14950 89
imp 14951 89
imp 392 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
= 5609 1684
imp 14961 89
all 14962
imp 14963 89
= 5847 6303
imp 14965 89
all 14966
imp 14967 89
+ 6308 5845
= 17 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14968 14974
imp 14975 89
imp 14976 89
imp 14429 14977
imp 14978 89
imp 14979 89
imp 392 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
* 912 935
s 14989
= 1397 14990
imp 14991 89
all 14992
imp 14993 89
* 1 14990
+ 14995 953
= 942 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14994 15001
imp 15002 89
= 7495 6303
imp 15004 89
all 15005
imp 15006 89
+ 6308 7493
= 17 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15007 15013
imp 15014 89
imp 15015 89
imp 15003 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 7135 2106
all 15025
all 15026
imp 15027 7154
imp 15028 89
imp 15029 89
imp 392 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 15038 2533
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 581 13907
all 15044
all 15045
imp 15046 599
imp 15047 89
imp 15048 89
imp 392 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 2585
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 7174 15063
imp 220 15064
all 15065
imp 15066 5750
imp 15067 89
imp 15068 89
imp 15043 15069
imp 15070 89
imp 15071 89
imp 2472 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15024 15077
imp 3677 15078
imp 14988 15079
imp 14964 15080
imp 14960 15081
imp 14929 15082
imp 14905 15083
imp 14901 15084
imp 6989 15085
imp 14897 15086
imp 14893 15087
all 15088
all 15089
all 15090
* 5 7616
s 15092
+ 15093 1
= 15094 405
imp 15095 89
all 15096
imp 15097 89
+ 410 15092
= 127 15099
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 15098 15104
imp 15105 89
imp 270 15106
imp 719 15107
all 15108
all 15109
imp 15110 755
imp 15111 89
imp 15112 89
imp 392 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15121 795
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 270 15129
imp 2198 15130
all 15131
all 15132
imp 15133 89
imp 8209 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 9412 7330
imp 9397 15143
imp 6863 15144
all 15145
all 15146
all 15147
* 2085 720
s 15149
= 2292 15150
imp 15151 89
all 15152
imp 15153 89
* 1 15150
+ 15155 872
= 935 15156
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
imp 15154 15161
imp 15162 89
imp 7780 7353
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15163 15172
imp 15173 89
imp 15174 89
imp 15148 15175
imp 15176 89
imp 15177 89
imp 9378 15178
imp 15179 89
imp 15180 89
imp 15142 15181
imp 15182 89
= 377 911
imp 15184 89
all 15185
imp 15186 89
= 7382 2085
imp 15188 89
all 15189
imp 15190 89
= 7387 911
imp 15192 89
all 15193
imp 15194 89
= 5730 6701
imp 15196 89
all 15197
imp 15198 89
+ 6706 1484
= 17 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 15199 15205
imp 15206 89
imp 15207 89
imp 7394 15208
imp 15209 89
imp 15210 89
imp 392 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
= 5636 911
imp 15220 89
all 15221
imp 15222 89
= 6228 6701
imp 15224 89
all 15225
imp 15226 89
+ 6706 6150
= 17 15228
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 15227 15233
imp 15234 89
imp 15235 89
imp 14738 15236
imp 15237 89
imp 15238 89
imp 392 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
* 4725 942
s 15248
= 1397 15249
imp 15250 89
all 15251
imp 15252 89
* 1 15249
+ 15254 953
= 1684 15255
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 15253 15260
imp 15261 89
= 7923 6701
imp 15263 89
all 15264
imp 15265 89
+ 6706 7921
= 17 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 15266 15272
imp 15273 89
imp 15274 89
imp 15262 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 7520 13907
all 15284
all 15285
imp 15286 7539
imp 15287 89
imp 15288 89
imp 392 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 2533
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 581 14224
all 15303
all 15304
imp 15305 599
imp 15306 89
imp 15307 89
imp 392 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 2585
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 7559 15322
imp 220 15323
all 15324
imp 15325 6365
imp 15326 89
imp 15327 89
imp 15302 15328
imp 15329 89
imp 15330 89
imp 2472 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 15283 15336
imp 6256 15337
imp 15247 15338
imp 15223 15339
imp 5911 15340
imp 15219 15341
imp 15195 15342
imp 15191 15343
imp 7381 15344
imp 15187 15345
imp 15183 15346
all 15347
all 15348
all 15349
all 15350
* 5 8045
s 15352
+ 15353 1
= 15354 405
imp 15355 89
all 15356
imp 15357 89
+ 410 15352
= 127 15359
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 15358 15364
imp 15365 89
imp 270 15366
imp 719 15367
all 15368
all 15369
imp 15370 755
imp 15371 89
imp 15372 89
imp 392 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 15381 795
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 270 15389
imp 5261 15390
all 15391
all 15392
imp 15393 89
imp 8634 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 9809 7761
imp 9794 15403
imp 7288 15404
all 15405
all 15406
all 15407
* 4020 935
s 15409
= 5730 15410
imp 15411 89
all 15412
imp 15413 89
* 1 15410
+ 15415 1484
= 942 15416
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
imp 15414 15421
imp 15422 89
imp 8209 7784
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
imp 15423 15432
imp 15433 89
imp 15434 89
imp 15408 15435
imp 15436 89
imp 15437 89
imp 9775 15438
imp 15439 89
imp 15440 89
imp 15402 15441
imp 15442 89
= 377 1938
imp 15444 89
all 15445
imp 15446 89
= 7813 4020
imp 15448 89
all 15449
imp 15450 89
= 7818 1938
imp 15452 89
all 15453
imp 15454 89
= 6160 7140
imp 15456 89
all 15457
imp 15458 89
+ 7145 720
= 17 15460
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15459 15465
imp 15466 89
imp 15467 89
imp 7825 15468
imp 15469 89
imp 15470 89
imp 392 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
= 5667 1938
imp 15480 89
all 15481
imp 15482 89
= 6614 7140
imp 15484 89
all 15485
imp 15486 89
+ 7145 6539
= 17 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 15487 15493
imp 15494 89
imp 15495 89
imp 15027 15496
imp 15497 89
imp 15498 89
imp 392 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
* 4890 1684
s 15508
= 1397 15509
imp 15510 89
all 15511
imp 15512 89
* 1 15509
+ 15514 953
= 911 15515
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
imp 15513 15520
imp 15521 89
= 1429 7140
imp 15523 89
all 15524
imp 15525 89
+ 7145 1427
= 17 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
imp 15526 15532
imp 15533 89
imp 15534 89
imp 15522 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 7948 14224
all 15544
all 15545
imp 15546 7967
imp 15547 89
imp 15548 89
imp 392 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 15557 2533
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 581 14523
all 15563
all 15564
imp 15565 599
imp 15566 89
imp 15567 89
imp 392 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 2585
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
imp 7987 15582
imp 220 15583
all 15584
imp 15585 6763
imp 15586 89
imp 15587 89
imp 15562 15588
imp 15589 89
imp 15590 89
imp 2472 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15543 15596
imp 6642 15597
imp 15507 15598
imp 15483 15599
imp 6219 15600
imp 15479 15601
imp 15455 15602
imp 15451 15603
imp 7812 15604
imp 15447 15605
imp 15443 15606
all 15607
all 15608
all 15609
all 15610
all 15611
* 5 8470
s 15613
+ 15614 1
= 15615 405
imp 15616 89
all 15617
imp 15618 89
+ 410 15613
= 127 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 270 15627
imp 719 15628
all 15629
all 15630
imp 15631 755
imp 15632 89
imp 15633 89
imp 392 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 795
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 270 15650
imp 5418 15651
all 15652
all 15653
imp 15654 89
imp 9053 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
= 6549 10159
imp 15664 89
all 15665
imp 15666 89
+ 10164 935
= 1684 15668
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 15667 15673
imp 15674 89
imp 10206 8190
imp 10191 15676
imp 7689 15677
all 15678
all 15679
all 15680
* 912 942
s 15682
= 6160 15683
imp 15684 89
all 15685
imp 15686 89
* 1 15683
+ 15688 720
= 1684 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15687 15694
imp 15695 89
imp 8634 8213
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
imp 15696 15705
imp 15706 89
imp 15707 89
imp 15681 15708
imp 15709 89
imp 15710 89
imp 15675 15711
imp 15712 89
imp 15713 89
imp 15663 15714
imp 15715 89
= 377 2543
imp 15717 89
all 15718
imp 15719 89
= 8242 912
imp 15721 89
all 15722
imp 15723 89
= 8247 2543
imp 15725 89
all 15726
imp 15727 89
= 6549 7525
imp 15729 89
all 15730
imp 15731 89
+ 7530 935
= 17 15733
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 15732 15738
imp 15739 89
imp 15740 89
imp 8254 15741
imp 15742 89
imp 15743 89
imp 392 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
= 2292 2543
imp 15753 89
all 15754
imp 15755 89
= 2393 7525
imp 15757 89
all 15758
imp 15759 89
+ 7530 2391
= 17 15761
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 15760 15766
imp 15767 89
imp 15768 89
imp 15286 15769
imp 15770 89
imp 15771 89
imp 392 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
* 2194 911
s 15781
= 1397 15782
imp 15783 89
all 15784
imp 15785 89
* 1 15782
+ 15787 953
= 1938 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15786 15793
imp 15794 89
imp 15795 8360
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 8372 14523
all 15804
all 15805
imp 15806 8391
imp 15807 89
imp 15808 89
imp 392 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15817 2533
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 581 14817
all 15823
all 15824
imp 15825 599
imp 15826 89
imp 15827 89
imp 392 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 2585
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 8411 15842
imp 220 15843
all 15844
imp 15845 2599
imp 15846 89
imp 15847 89
imp 15822 15848
imp 15849 89
imp 15850 89
imp 2472 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15803 15856
imp 2421 15857
imp 15780 15858
imp 15756 15859
imp 6608 15860
imp 15752 15861
imp 15728 15862
imp 15724 15863
imp 8241 15864
imp 15720 15865
imp 15716 15866
all 15867
all 15868
all 15869
all 15870
all 15871
all 15872
* 5 8889
s 15874
+ 15875 1
= 15876 405
imp 15877 89
all 15878
imp 15879 89
+ 410 15874
= 127 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15880 15886
imp 15887 89
imp 270 15888
imp 719 15889
all 15890
all 15891
imp 15892 755
imp 15893 89
imp 15894 89
imp 392 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 15903 795
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 270 15911
imp 6457 15912
all 15913
all 15914
imp 15915 89
imp 9473 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
* 51 1684
s 15925
= 6990 15926
imp 15927 89
all 15928
imp 15929 89
* 1 15926
+ 15931 942
= 911 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15930 15937
imp 15938 89
* 228 2543
s 15940
= 169 15941
imp 15942 89
all 15943
imp 15944 89
* 1 15941
+ 15946 17
= 2193 15947
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
imp 15945 15952
imp 15953 89
* 851 2543
s 15955
= 7 15956
imp 15957 89
all 15958
imp 15959 89
* 1 15956
+ 15961 5
= 2193 15962
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 15960 15967
imp 15968 89
imp 15969 8615
imp 15954 15970
imp 8118 15971
all 15972
all 15973
all 15974
* 4725 1684
s 15976
= 6549 15977
imp 15978 89
all 15979
imp 15980 89
* 1 15977
+ 15982 935
= 911 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15981 15988
imp 15989 89
imp 9053 8638
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15990 15999
imp 16000 89
imp 16001 89
imp 15975 16002
imp 16003 89
imp 16004 89
imp 15939 16005
imp 16006 89
imp 16007 89
imp 15924 16008
imp 16009 89
= 377 2193
imp 16011 89
all 16012
imp 16013 89
= 8667 4725
imp 16015 89
all 16016
imp 16017 89
= 8672 2193
imp 16019 89
all 16020
imp 16021 89
= 6990 7953
imp 16023 89
all 16024
imp 16025 89
+ 7958 942
= 17 16027
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 16026 16032
imp 16033 89
imp 16034 89
imp 8679 16035
imp 16036 89
imp 16037 89
imp 392 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
= 2242 2497
imp 16047 89
all 16048
imp 16049 89
+ 2502 710
= 17 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 16050 16056
imp 16057 89
imp 16058 89
imp 6171 16059
imp 16060 89
imp 16061 89
imp 392 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
= 2383 2193
imp 16071 89
all 16072
imp 16073 89
imp 15546 8744
imp 16075 89
imp 16076 89
imp 392 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
* 5257 1938
s 16086
= 1397 16087
imp 16088 89
all 16089
imp 16090 89
* 1 16087
+ 16092 953
= 2543 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 16091 16098
imp 16099 89
imp 16100 8783
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 8795 14817
all 16109
all 16110
imp 16111 8814
imp 16112 89
imp 16113 89
imp 392 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 16122 2533
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 581 15107
all 16128
all 16129
imp 16130 599
imp 16131 89
imp 16132 89
imp 392 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16141 2585
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
imp 8834 16147
imp 220 16148
all 16149
imp 16150 2599
imp 16151 89
imp 16152 89
imp 16127 16153
imp 16154 89
imp 16155 89
imp 2472 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16108 16161
imp 2421 16162
imp 16085 16163
imp 16074 16164
imp 16070 16165
imp 16046 16166
imp 16022 16167
imp 16018 16168
imp 8666 16169
imp 16014 16170
imp 16010 16171
all 16172
all 16173
all 16174
all 16175
all 16176
all 16177
all 16178
= 911 708
* 5 9309
s 16181
+ 16182 1
= 16183 405
imp 16184 89
all 16185
imp 16186 89
+ 410 16181
= 127 16188
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 16187 16193
imp 16194 89
imp 270 16195
imp 719 16196
all 16197
all 16198
imp 16199 755
imp 16200 89
imp 16201 89
imp 392 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
imp 16210 795
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 270 16218
imp 6898 16219
all 16220
all 16221
imp 16222 89
imp 16180 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
* 51 911
s 16232
= 7382 16233
imp 16234 89
all 16235
imp 16236 89
* 1 16233
+ 16238 1684
= 1938 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16237 16244
imp 16245 89
* 228 2193
s 16247
= 169 16248
imp 16249 89
all 16250
imp 16251 89
* 1 16248
+ 16253 17
= 5031 16254
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 16252 16259
imp 16260 89
* 851 2193
s 16262
= 7 16263
imp 16264 89
all 16265
imp 16266 89
* 1 16263
+ 16268 5
= 5031 16269
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 16267 16274
imp 16275 89
imp 16276 9034
imp 16261 16277
imp 8543 16278
all 16279
all 16280
all 16281
* 4890 911
s 16283
= 6990 16284
imp 16285 89
all 16286
imp 16287 89
* 1 16284
+ 16289 942
= 1938 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16288 16295
imp 16296 89
imp 9473 9057
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 16297 16306
imp 16307 89
imp 16308 89
imp 16282 16309
imp 16310 89
imp 16311 89
imp 16246 16312
imp 16313 89
imp 16314 89
imp 16231 16315
imp 16316 89
= 377 5031
imp 16318 89
all 16319
imp 16320 89
= 9086 4890
imp 16322 89
all 16323
imp 16324 89
= 9091 5031
imp 16326 89
all 16327
imp 16328 89
= 2143 8377
imp 16330 89
all 16331
imp 16332 89
+ 8382 917
= 17 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16333 16339
imp 16340 89
imp 16341 89
imp 9098 16342
imp 16343 89
imp 16344 89
imp 392 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
= 2383 5031
imp 16354 89
all 16355
imp 16356 89
imp 15806 9163
imp 16358 89
imp 16359 89
imp 392 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
* 5414 2543
s 16369
= 1397 16370
imp 16371 89
all 16372
imp 16373 89
* 1 16370
+ 16375 953
= 2193 16376
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
imp 16374 16381
imp 16382 89
imp 16383 9202
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 9214 15107
all 16392
all 16393
imp 16394 9233
imp 16395 89
imp 16396 89
imp 392 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 2533
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 581 15367
all 16411
all 16412
imp 16413 599
imp 16414 89
imp 16415 89
imp 392 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16424 2585
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 9253 16430
imp 220 16431
all 16432
imp 16433 2599
imp 16434 89
imp 16435 89
imp 16410 16436
imp 16437 89
imp 16438 89
imp 2472 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16391 16444
imp 2421 16445
imp 16368 16446
imp 16357 16447
imp 2382 16448
imp 16353 16449
imp 16329 16450
imp 16325 16451
imp 9085 16452
imp 16321 16453
imp 16317 16454
all 16455
all 16456
all 16457
all 16458
all 16459
all 16460
all 16461
all 16462
= 1938 708
* 5 9706
s 16465
+ 16466 1
= 16467 405
imp 16468 89
all 16469
imp 16470 89
+ 410 16465
= 127 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16471 16477
imp 16478 89
imp 270 16479
imp 719 16480
all 16481
all 16482
imp 16483 755
imp 16484 89
imp 16485 89
imp 392 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 16494 795
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 270 16502
imp 7293 16503
all 16504
all 16505
imp 16506 89
imp 16464 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
* 51 1938
s 16516
= 7813 16517
imp 16518 89
all 16519
imp 16520 89
* 1 16517
+ 16522 911
= 2543 16523
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 16521 16528
imp 16529 89
* 228 5031
s 16531
= 169 16532
imp 16533 89
all 16534
imp 16535 89
* 1 16532
+ 16537 17
= 2090 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 16536 16543
imp 16544 89
* 851 5031
s 16546
= 7 16547
imp 16548 89
all 16549
imp 16550 89
* 1 16547
+ 16552 5
= 2090 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
imp 16551 16558
imp 16559 89
imp 16560 9454
imp 16545 16561
imp 8962 16562
all 16563
all 16564
all 16565
* 2194 1938
s 16567
= 2242 16568
imp 16569 89
all 16570
imp 16571 89
* 1 16568
+ 16573 710
= 2543 16574
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 16572 16579
imp 16580 89
imp 2259 9477
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
imp 16581 16590
imp 16591 89
imp 16592 89
imp 16566 16593
imp 16594 89
imp 16595 89
imp 16530 16596
imp 16597 89
imp 16598 89
imp 16515 16599
imp 16600 89
= 377 2090
imp 16602 89
all 16603
imp 16604 89
= 9506 2194
imp 16606 89
all 16607
imp 16608 89
= 9511 2090
imp 16610 89
all 16611
imp 16612 89
= 2383 2090
imp 16614 89
all 16615
imp 16616 89
imp 16111 9559
imp 16618 89
imp 16619 89
imp 392 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
* 6453 2193
s 16629
= 1397 16630
imp 16631 89
all 16632
imp 16633 89
* 1 16630
+ 16635 953
= 5031 16636
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 16634 16641
imp 16642 89
imp 16643 9598
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 9610 15367
all 16652
all 16653
imp 16654 9629
imp 16655 89
imp 16656 89
imp 392 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 16665 2533
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 581 15628
all 16671
all 16672
imp 16673 599
imp 16674 89
imp 16675 89
imp 392 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16684 2585
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 9649 16690
imp 220 16691
all 16692
imp 16693 2599
imp 16694 89
imp 16695 89
imp 16670 16696
imp 16697 89
imp 16698 89
imp 2472 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16651 16704
imp 2421 16705
imp 16628 16706
imp 16617 16707
imp 2382 16708
imp 9542 16709
imp 16613 16710
imp 16609 16711
imp 9505 16712
imp 16605 16713
imp 16601 16714
all 16715
all 16716
all 16717
all 16718
all 16719
all 16720
all 16721
all 16722
all 16723
* 5 10103
s 16725
+ 16726 1
= 16727 405
imp 16728 89
all 16729
imp 16730 89
+ 410 16725
= 127 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16731 16737
imp 16738 89
imp 270 16739
imp 719 16740
all 16741
all 16742
imp 16743 755
imp 16744 89
imp 16745 89
imp 392 16746
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
all 16752
imp 16753 89
imp 16754 795
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 270 16762
imp 7724 16763
all 16764
all 16765
imp 16766 89
imp 2084 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
* 51 2543
s 16776
= 2143 16777
imp 16778 89
all 16779
imp 16780 89
* 1 16777
+ 16782 917
= 2193 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16781 16788
imp 16789 89
* 228 2090
s 16791
= 169 16792
imp 16793 89
all 16794
imp 16795 89
* 1 16792
+ 16797 17
= 5359 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16796 16803
imp 16804 89
* 851 2090
s 16806
= 7 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 5
= 5359 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
imp 16820 9851
imp 16805 16821
imp 9382 16822
all 16823
all 16824
all 16825
* 5257 2543
s 16827
= 2242 16828
imp 16829 89
all 16830
imp 16831 89
* 1 16828
+ 16833 710
= 2193 16834
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 16832 16839
imp 16840 89
imp 16841 9882
imp 16842 89
imp 16843 89
imp 16826 16844
imp 16845 89
imp 16846 89
imp 16790 16847
imp 16848 89
imp 16849 89
imp 16775 16850
imp 16851 89
= 377 5359
imp 16853 89
all 16854
imp 16855 89
= 9902 5257
imp 16857 89
all 16858
imp 16859 89
= 9907 5359
imp 16861 89
all 16862
imp 16863 89
= 2383 5359
imp 16865 89
all 16866
imp 16867 89
imp 16394 9955
imp 16869 89
imp 16870 89
imp 392 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
* 6894 5031
s 16880
= 1397 16881
imp 16882 89
all 16883
imp 16884 89
* 1 16881
+ 16886 953
= 2090 16887
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
imp 16885 16892
imp 16893 89
imp 16894 9994
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 10006 15628
all 16903
all 16904
imp 16905 10025
imp 16906 89
imp 16907 89
imp 392 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16916 2533
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 581 15889
all 16922
all 16923
imp 16924 599
imp 16925 89
imp 16926 89
imp 392 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 2585
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
imp 10045 16941
imp 220 16942
all 16943
imp 16944 2599
imp 16945 89
imp 16946 89
imp 16921 16947
imp 16948 89
imp 16949 89
imp 2472 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16902 16955
imp 2421 16956
imp 16879 16957
imp 16868 16958
imp 2382 16959
imp 9938 16960
imp 16864 16961
imp 16860 16962
imp 9901 16963
imp 16856 16964
imp 16852 16965
all 16966
all 16967
all 16968
all 16969
all 16970
all 16971
all 16972
all 16973
all 16974
all 16975
* 5 10501
s 16977
+ 16978 1
= 16979 405
imp 16980 89
all 16981
imp 16982 89
+ 410 16977
= 127 16984
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
imp 16983 16989
imp 16990 89
imp 270 16991
imp 719 16992
all 16993
all 16994
imp 16995 755
imp 16996 89
imp 16997 89
imp 392 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 795
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 270 17014
imp 8153 17015
all 17016
all 17017
imp 17018 89
imp 2084 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
= 5031 2151
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
imp 2149 17032
imp 17033 89
= 5502 2170
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
imp 2168 17039
imp 17040 89
= 5502 2185
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 2183 17046
imp 17047 89
imp 17048 10248
imp 17041 17049
imp 9779 17050
all 17051
all 17052
all 17053
* 5414 913
s 17055
= 2242 17056
imp 17057 89
all 17058
imp 17059 89
* 1 17056
+ 17061 710
= 5031 17062
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 17060 17067
imp 17068 89
imp 17069 10279
imp 17070 89
imp 17071 89
imp 17054 17072
imp 17073 89
imp 17074 89
imp 17034 17075
imp 17076 89
imp 17077 89
imp 17027 17078
imp 17079 89
= 377 5502
imp 17081 89
all 17082
imp 17083 89
= 10299 5414
imp 17085 89
all 17086
imp 17087 89
= 10304 5502
imp 17089 89
all 17090
imp 17091 89
= 2383 5502
imp 17093 89
all 17094
imp 17095 89
imp 16654 10352
imp 17097 89
imp 17098 89
imp 392 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
* 7289 915
s 17108
= 1397 17109
imp 17110 89
all 17111
imp 17112 89
* 1 17109
+ 17114 953
= 5359 17115
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 17113 17120
imp 17121 89
imp 17122 10391
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 10403 15889
all 17131
all 17132
imp 17133 10422
imp 17134 89
imp 17135 89
imp 392 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 17144 2533
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 581 16196
all 17150
all 17151
imp 17152 599
imp 17153 89
imp 17154 89
imp 392 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17163 2585
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
imp 10442 17169
imp 220 17170
all 17171
imp 17172 2599
imp 17173 89
imp 17174 89
imp 17149 17175
imp 17176 89
imp 17177 89
imp 2472 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17130 17183
imp 2421 17184
imp 17107 17185
imp 17096 17186
imp 2382 17187
imp 10335 17188
imp 17092 17189
imp 17088 17190
imp 10298 17191
imp 17084 17192
imp 17080 17193
all 17194
all 17195
all 17196
all 17197
all 17198
all 17199
all 17200
all 17201
all 17202
all 17203
all 17204
* 5 10879
s 17206
+ 17207 1
= 17208 405
imp 17209 89
all 17210
imp 17211 89
+ 410 17206
= 127 17213
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
imp 17212 17218
imp 17219 89
imp 270 17220
imp 719 17221
all 17222
all 17223
imp 17224 755
imp 17225 89
imp 17226 89
imp 392 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 17235 795
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 270 17243
imp 8578 17244
all 17245
all 17246
imp 17247 89
imp 2084 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 2192 10622
imp 2177 17257
imp 10176 17258
all 17259
all 17260
all 17261
* 6453 913
s 17263
= 2242 17264
imp 17265 89
all 17266
imp 17267 89
* 1 17264
+ 17269 710
= 968 17270
imp 17271 89
all 17272
imp 17273 89
imp 17274 89
imp 17268 17275
imp 17276 89
imp 17277 10656
imp 17278 89
imp 17279 89
imp 17262 17280
imp 17281 89
imp 17282 89
imp 2158 17283
imp 17284 89
imp 17285 89
imp 17256 17286
imp 17287 89
= 377 6790
imp 17289 89
all 17290
imp 17291 89
= 10676 6453
imp 17293 89
all 17294
imp 17295 89
= 10681 6790
imp 17297 89
all 17298
imp 17299 89
= 2383 6790
imp 17301 89
all 17302
imp 17303 89
imp 16905 10729
imp 17305 89
imp 17306 89
imp 392 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
= 872 10748
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
imp 10746 17320
imp 17321 89
imp 17322 10768
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 10780 16196
all 17331
all 17332
imp 17333 10799
imp 17334 89
imp 17335 89
imp 392 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 2533
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 581 16480
all 17350
all 17351
imp 17352 599
imp 17353 89
imp 17354 89
imp 392 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 17363 2585
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 10819 17369
imp 220 17370
all 17371
imp 17372 2599
imp 17373 89
imp 17374 89
imp 17349 17375
imp 17376 89
imp 17377 89
imp 2472 17378
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
imp 17330 17383
imp 2421 17384
imp 17315 17385
imp 17304 17386
imp 2382 17387
imp 10712 17388
imp 17300 17389
imp 17296 17390
imp 10675 17391
imp 17292 17392
imp 17288 17393
all 17394
all 17395
all 17396
all 17397
all 17398
all 17399
all 17400
all 17401
all 17402
all 17403
all 17404
all 17405
* 5 11237
s 17407
+ 17408 1
= 17409 405
imp 17410 89
all 17411
imp 17412 89
+ 410 17407
= 127 17414
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
imp 17413 17419
imp 17420 89
imp 270 17421
imp 719 17422
all 17423
all 17424
imp 17425 755
imp 17426 89
imp 17427 89
imp 392 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 795
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 270 17444
imp 8997 17445
all 17446
all 17447
imp 17448 89
imp 2084 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 2162 10981
all 17458
all 17459
all 17460
imp 2258 11013
imp 17462 89
imp 17463 89
imp 17461 17464
imp 17465 89
imp 17466 89
imp 2158 17467
imp 17468 89
imp 17469 89
imp 17457 17470
imp 17471 89
= 377 7230
imp 17473 89
all 17474
imp 17475 89
= 11033 2243
imp 17477 89
all 17478
imp 17479 89
= 11038 7230
imp 17481 89
all 17482
imp 17483 89
= 2383 7230
imp 17485 89
all 17486
imp 17487 89
imp 17133 11086
imp 17489 89
imp 17490 89
imp 392 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 11137 16480
all 17500
all 17501
imp 17502 11156
imp 17503 89
imp 17504 89
imp 392 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 2533
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 581 16740
all 17519
all 17520
imp 17521 599
imp 17522 89
imp 17523 89
imp 392 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 2585
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 11176 17538
imp 220 17539
all 17540
imp 17541 2599
imp 17542 89
imp 17543 89
imp 17518 17544
imp 17545 89
imp 17546 89
imp 2472 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 11133 17552
imp 2421 17553
imp 17499 17554
imp 17488 17555
imp 2382 17556
imp 11069 17557
imp 17484 17558
imp 17480 17559
imp 11032 17560
imp 17476 17561
imp 17472 17562
all 17563
all 17564
all 17565
all 17566
all 17567
all 17568
all 17569
all 17570
all 17571
all 17572
all 17573
all 17574
all 17575
* 5 11577
s 17577
+ 17578 1
= 17579 405
imp 17580 89
all 17581
imp 17582 89
+ 410 17577
= 127 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 17583 17589
imp 17590 89
imp 270 17591
imp 719 17592
all 17593
all 17594
imp 17595 755
imp 17596 89
imp 17597 89
imp 392 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 795
imp 17607 89
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
all 17612
imp 17613 89
imp 270 17614
imp 2089 17615
all 17616
all 17617
imp 17618 89
imp 2084 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17627 2281
imp 17628 89
= 377 7616
imp 17630 89
all 17631
imp 17632 89
= 2297 7616
imp 17634 89
all 17635
imp 17636 89
= 2383 7616
imp 17638 89
all 17639
imp 17640 89
imp 2305 16196
all 17642
all 17643
imp 17644 2406
imp 17645 89
imp 17646 89
imp 392 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 2476 16740
all 17656
all 17657
imp 17658 2511
imp 17659 89
imp 17660 89
imp 392 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 2533
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 581 16992
all 17675
all 17676
imp 17677 599
imp 17678 89
imp 17679 89
imp 392 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 17688 2585
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 2542 17694
imp 220 17695
all 17696
imp 17697 2599
imp 17698 89
imp 17699 89
imp 17674 17700
imp 17701 89
imp 17702 89
imp 2472 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 2457 17708
imp 2421 17709
imp 17655 17710
imp 17641 17711
imp 2382 17712
imp 2348 17713
imp 17637 17714
imp 2296 17715
imp 2291 17716
imp 17633 17717
imp 17629 17718
all 17719
all 17720
all 17721
all 17722
all 17723
all 17724
all 17725
all 17726
all 17727
all 17728
all 17729
all 17730
all 17731
all 17732
spec 2636 872 3791
spec 17733 915 17734
spec 17576 968 17735
spec 17406 913 17736
spec 17205 917 17737
spec 16976 710 17738
spec 16724 878 17739
spec 16463 456 17740
spec 16179 399 17741
spec 15873 393 17742
spec 15612 291 17743
spec 15351 127 17744
spec 15091 112 17745
spec 14801 17 17746
spec 14507 5 17747
spec 14208 1 17748
intro 17749
intro 17750
intro 17751
gen 17752
gen 17753
gen 17754
gen 17755
gen 17756
gen 17757
gen 17758
gen 17759
gen 17760
gen 17761
gen 17762
gen 17763
gen 17764
gen 17765
gen 17766
gen 17767
mp 2837 13891 17768
intro 17769
= 423 1391
imp 17771 89
all 17772
imp 17773 89
= 7 879
imp 17775 89
all 17776
imp 17777 89
* 2142 915
s 17779
= 1397 17780
imp 17781 89
all 17782
imp 17783 89
* 1 17780
+ 17785 953
= 872 17786
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 17784 17791
imp 17792 89
imp 17793 1445
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17778 17819
imp 17774 17820
imp 1872 17821
imp 719 14063
all 17823
all 17824
imp 17825 755
imp 17826 89
imp 17827 89
imp 392 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 795
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 270 17844
imp 3814 17845
all 17846
all 17847
imp 17848 89
imp 4590 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
= 2897 1607
imp 17858 89
all 17859
imp 17860 89
+ 1612 393
= 456 17862
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 17861 17867
imp 17868 89
= 423 913
imp 17870 89
all 17871
imp 17872 89
* 228 710
s 17874
= 169 17875
imp 17876 89
all 17877
imp 17878 89
* 1 17875
+ 17880 17
= 917 17881
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 17879 17886
imp 17887 89
* 851 710
s 17889
= 7 17890
imp 17891 89
all 17892
imp 17893 89
* 1 17890
+ 17895 5
= 917 17896
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
imp 17894 17901
imp 17902 89
imp 17903 3909
imp 17888 17904
imp 17873 17905
all 17906
all 17907
all 17908
* 879 399
s 17910
= 1736 17911
imp 17912 89
all 17913
imp 17914 89
* 1 17911
+ 17916 291
= 456 17917
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
imp 17915 17922
imp 17923 89
imp 1679 3934
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
imp 17924 17933
imp 17934 89
imp 17935 89
imp 17909 17936
imp 17937 89
imp 17938 89
imp 17869 17939
imp 17940 89
imp 17941 89
imp 17857 17942
imp 17943 89
= 7 711
imp 17945 89
all 17946
imp 17947 89
* 711 872
s 17949
= 1397 17950
imp 17951 89
all 17952
imp 17953 89
* 1 17950
+ 17955 953
= 1484 17956
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
imp 17954 17961
imp 17962 89
imp 17963 1445
imp 17964 89
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17948 17989
imp 1876 17990
imp 17944 17991
all 17992
imp 719 2492
all 17994
all 17995
imp 17996 755
imp 17997 89
imp 17998 89
imp 392 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 18007 795
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 270 18015
imp 877 18016
all 18017
all 18018
imp 18019 89
imp 5955 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 6008 4061
imp 5993 18029
imp 3872 18030
all 18031
all 18032
all 18033
* 711 456
s 18035
= 423 18036
imp 18037 89
all 18038
imp 18039 89
* 1 18036
+ 18041 112
= 878 18042
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
imp 18040 18047
imp 18048 89
imp 871 4071
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
imp 18049 18058
imp 18059 89
imp 18060 89
imp 18034 18061
imp 18062 89
imp 18063 89
imp 5978 18064
imp 18065 89
imp 18066 89
imp 18028 18067
imp 18068 89
* 711 1484
s 18070
= 1397 18071
imp 18072 89
all 18073
imp 18074 89
* 1 18071
+ 18076 953
= 720 18077
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 18075 18082
imp 18083 89
imp 18084 1445
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 4415 18110
imp 715 18111
imp 18069 18112
all 18113
all 18114
imp 719 2559
all 18116
all 18117
imp 18118 755
imp 18119 89
imp 18120 89
imp 392 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 795
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
imp 270 18137
imp 4466 18138
all 18139
all 18140
imp 18141 89
imp 1153 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
= 290 6060
imp 18151 89
all 18152
imp 18153 89
+ 6065 127
= 710 18155
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
imp 18154 18160
imp 18161 89
imp 6107 4568
imp 6092 18163
imp 4336 18164
all 18165
all 18166
all 18167
* 2142 878
s 18169
= 423 18170
imp 18171 89
all 18172
imp 18173 89
* 1 18170
+ 18175 112
= 710 18176
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
imp 18174 18181
imp 18182 89
imp 871 4594
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18183 18192
imp 18193 89
imp 18194 89
imp 18168 18195
imp 18196 89
imp 18197 89
imp 18162 18198
imp 18199 89
imp 18200 89
imp 18150 18201
imp 18202 89
= 169 2142
imp 18204 89
all 18205
imp 18206 89
* 711 720
s 18208
= 1397 18209
imp 18210 89
all 18211
imp 18212 89
* 1 18209
+ 18214 953
= 935 18215
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
imp 18213 18220
imp 18221 89
imp 18222 1445
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 4618 18248
imp 18207 18249
imp 18203 18250
all 18251
all 18252
all 18253
imp 719 14163
all 18255
all 18256
imp 18257 755
imp 18258 89
imp 18259 89
imp 392 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 18268 795
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 270 18276
imp 1303 18277
all 18278
all 18279
imp 18280 89
imp 1153 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
= 917 1257
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 1255 18294
imp 18295 89
= 915 1276
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 1274 18301
imp 18302 89
= 915 1291
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
imp 1289 18308
imp 18309 89
imp 18310 4766
imp 18303 18311
imp 4497 18312
all 18313
all 18314
all 18315
* 1194 291
s 18317
= 423 18318
imp 18319 89
all 18320
imp 18321 89
* 1 18318
+ 18323 112
= 917 18324
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
imp 18322 18329
imp 18330 89
imp 18331 4800
imp 18332 89
imp 18333 89
imp 18316 18334
imp 18335 89
imp 18336 89
imp 18296 18337
imp 18338 89
imp 18339 89
imp 18289 18340
imp 18341 89
= 942 1405
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 1403 18347
imp 18348 89
imp 18349 1445
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
all 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 4815 18375
imp 1198 18376
imp 18342 18377
all 18378
all 18379
all 18380
all 18381
imp 719 14461
all 18383
all 18384
imp 18385 755
imp 18386 89
imp 18387 89
imp 392 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 18396 795
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 270 18404
imp 1790 18405
all 18406
all 18407
imp 18408 89
imp 1153 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 1298 4931
imp 1283 18418
imp 4724 18419
all 18420
all 18421
all 18422
imp 4787 4965
imp 18424 89
imp 18425 89
imp 18423 18426
imp 18427 89
imp 18428 89
imp 1264 18429
imp 18430 89
imp 18431 89
imp 18417 18432
imp 18433 89
imp 4980 1471
imp 1683 18435
imp 18434 18436
all 18437
all 18438
all 18439
all 18440
all 18441
imp 1153 2133
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 1298 2235
imp 1283 18451
imp 1268 18452
all 18453
all 18454
all 18455
imp 1362 5140
imp 18457 89
imp 18458 89
imp 18456 18459
imp 18460 89
imp 18461 89
imp 1264 18462
imp 18463 89
imp 18464 89
imp 18450 18465
imp 18466 89
imp 5155 1471
imp 1390 18468
imp 18467 18469
all 18470
all 18471
all 18472
all 18473
all 18474
all 18475
imp 1198 13930
all 18477
all 18478
imp 18479 89
imp 1153 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 1384
imp 18489 89
imp 18490 1473
all 18491
all 18492
all 18493
all 18494
all 18495
all 18496
all 18497
mp 2080 3791 3791
intro 18499
intro 18500
mp 2082 3791 18501
intro 18502
dne 18503
mp 1483 3791 3791
intro 18505
intro 18506
mp 2079 18504 18507
intro 18508
dne 18509
spec 1482 456 18510
spec 18498 399 18511
spec 18476 393 18512
spec 18442 291 18513
spec 18382 127 18514
spec 18254 112 18515
spec 18115 17 18516
spec 17993 5 18517
spec 17822 1 18518
intro 18519
intro 18520
intro 18521
gen 18522
gen 18523
gen 18524
gen 18525
gen 18526
gen 18527
gen 18528
gen 18529
gen 18530
mp 2818 17770 18531
intro 18532
* 5 935
s 18534
+ 18535 1
= 18536 405
imp 18537 89
all 18538
imp 18539 89
+ 410 18534
= 127 18541
imp 18542 89
all 18543
imp 18544 89
imp 18545 89
imp 18540 18546
imp 18547 89
imp 270 18548
imp 719 18549
all 18550
all 18551
imp 18552 755
imp 18553 89
imp 18554 89
imp 392 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
all 18561
imp 18562 89
imp 18563 795
imp 18564 89
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 270 18571
imp 715 18572
all 18573
all 18574
imp 18575 89
imp 709 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18584 1176
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
all 18598
mp 1193 3791 3791
intro 18600
intro 18601
mp 2082 3791 18602
intro 18603
dne 18604
spec 1192 5 18605
spec 18599 1 18606
intro 18607
intro 18608
intro 18609
gen 18610
gen 18611
mp 2806 18533 18612
intro 18613
+ 4177 1
+ 5 51
= 18615 18616
imp 18617 89
all 18618
imp 18619 89
+ 127 5
+ 18621 1
= 18622 18
imp 18623 89
all 18624
imp 18625 89
imp 18626 13559
all 18627
spec 166 5 3791
spec 18628 1 18629
spec 164 51 18630
= 169 18616
imp 18632 89
all 18633
imp 18634 89
= 18615 168
imp 18636 89
all 18637
imp 18638 89
+ 2974 1
= 18640 228
imp 18641 89
all 18642
imp 18643 89
= 423 5
imp 18645 89
all 18646
imp 18647 89
= 18640 5
imp 18649 89
all 18650
imp 18651 89
imp 18648 18652
imp 18644 18653
+ 1 51
+ 127 51
+ 18656 1
= 18657 17
imp 18658 89
all 18659
imp 18660 89
= 18657 5
imp 18662 89
all 18663
imp 18664 89
imp 108 18665
imp 18661 18666
all 18667
spec 125 18616 3791
spec 18668 6 18669
spec 18654 18655 18670
= 18616 6
= 4177 1
imp 18673 18652
spec 110 18616 3791
spec 18674 6 18675
+ 51 5
= 1 168
= 168 1
= 25 42
spec 15 5 3791
spec 18680 51 18681
= 1 4177
+ 5 0
s 18684
+ 17 0
s 18686
= 18687 193
add0 5
law 18689
refl 18685
law 18691
subst 18688 18684 5 18690 18692
addS 5 0
law 18694
subst 18673 18685 6 18693 18695
refl 18616
law 18697
subst 18683 18616 6 18696 18698
subst 18679 18616 18677 18682 18699
refl 6
law 18701
subst 18678 6 18677 18700 18702
subst 18673 18677 6 18703 18682
mp 18672 18676 18704
mp 18639 18671 18705
= 7 18616
imp 18707 89
all 18708
imp 18709 89
= 423 168
imp 18711 89
all 18712
imp 18713 89
imp 186 18648
imp 18714 18715
= 290 17
imp 18717 89
all 18718
imp 18719 89
= 290 5
imp 18721 89
all 18722
imp 18723 89
imp 108 18724
imp 18720 18725
all 18726
spec 125 6 3791
spec 18727 193 18728
spec 18716 18655 18729
mp 173 18730 3791
= 193 18655
= 6 1
imp 18733 186
spec 110 193 3791
spec 18734 18655 18735
= 1 18616
spec 15 1 3791
spec 14 51 18738
refl 18655
law 18740
subst 18737 18655 216 18739 18741
= 18616 1
+ 1 0
s 18744
= 18685 193
add0 1
law 18747
refl 18745
law 18749
subst 18746 18744 1 18748 18750
addS 1 0
law 18752
subst 18743 18745 193 18751 18753
subst 18737 18655 193 18754 18741
subst 18733 18655 216 18739 18755
subst 18733 216 18655 18742 18756
mp 18732 18736 18757
mp 18710 18731 18758
mp 18635 18706 18759
mp 18620 18631 18760
intro 18761
gen 18762
gen 18763
mp 706 18614 18764
intro 18765
imp 661 220
all 18767
imp 702 18768
all 18769
imp 645 220
all 18771
ind 702
spec 646 1 3791
mp 645 18774 3791
refl 1
law 18776
subst 2466 1 51 18775 18777
spec 226 0 3791
subst 220 51 1 18778 18779
intro 18780
gen 18781
mp 18772 18773 18782
imp 1390 631
all 18784
all 18785
* 1877 5
s 18787
= 423 18788
imp 18789 89
all 18790
imp 18791 89
* 1 18788
+ 18793 112
= 17 18794
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 18792 18799
imp 18800 89
imp 18801 89
imp 18786 18802
imp 18803 89
imp 18804 89
imp 392 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 719 631
all 18814
all 18815
imp 18816 2688
imp 18817 89
imp 18818 89
imp 392 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
= 5 233
imp 18828 89
imp 18827 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18813 18834
spec 685 5 3791
spec 18835 1 18836
mp 661 18837 3791
refl 5
law 18839
subst 12646 5 676 3791 18840
= 216 228
imp 18842 89
all 18843
imp 18844 89
= 216 289
imp 18846 89
all 18847
imp 18848 89
= 216 297
imp 18850 89
all 18851
imp 18852 89
imp 220 18853
imp 18849 18854
spec 576 168 3791
spec 18855 1 18856
spec 226 17 3791
mp 18845 18857 18858
imp 18827 220
spec 18860 1 3791
mp 675 18861 3791
mp 220 18859 18862
subst 220 676 5 18841 18863
intro 18864
mp 677 3791 3791
intro 18866
intro 18867
mp 679 3791 18868
intro 18869
dne 18870
mp 677 18865 18871
intro 18872
mp 675 3791 3791
intro 18874
intro 18875
mp 679 3791 18876
intro 18877
dne 18878
mp 675 18873 18879
intro 18880
mp 680 18881 3791
mp 569 3791 18882
intro 18883
gen 18884
mp 682 18838 18885
intro 18886
dne 18887
intro 18888
gen 18889
intro 18890
gen 18891
mp 18770 18783 18892
mp 703 18766 18893
intro 18894
= 17 233
imp 18896 89
imp 18827 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 2862 13198
imp 18903 89
imp 18904 89
imp 392 18905
imp 18906 89
imp 18907 89
all 18908
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
= 112 300
imp 18914 89
imp 18913 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
= 7 1139
imp 18921 89
all 18922
imp 18923 89
+ 1144 5
= 112 18925
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
imp 18924 18930
imp 18931 89
imp 18932 89
all 18933
= 291 263
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
imp 252 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
all 18944
spec 280 5 3791
spec 18945 1 18946
spec 278 112 18947
imp 3033 13314
imp 18949 89
imp 18950 89
imp 392 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
* 292 1
= 127 18960
imp 18961 89
imp 18959 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
spec 18965 1 3791
= 127 385
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
imp 383 18973
imp 18974 89
= 393 263
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
imp 252 18980
imp 18981 89
= 393 623
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 622 18987
imp 18988 89
imp 18982 18989
imp 719 18990
all 18991
all 18992
= 169 741
imp 18994 89
all 18995
imp 18996 89
+ 746 17
= 127 18998
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
imp 18997 19003
imp 19004 89
imp 19005 89
imp 18993 19006
imp 19007 89
imp 19008 89
imp 18975 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
spec 18911 17 3791
= 377 818
imp 19016 89
all 19017
imp 19018 89
+ 823 51
= 112 19020
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19019 19025
imp 19026 89
* 168 127
s 19028
= 7 19029
imp 19030 89
all 19031
imp 19032 89
* 1 19029
+ 19034 5
= 291 19035
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
imp 19033 19040
imp 19041 89
* 403 127
s 19043
= 618 19044
imp 19045 89
all 19046
imp 19047 89
* 1 19044
+ 19049 616
= 291 19050
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
imp 19048 19055
imp 19056 89
imp 19042 19057
imp 455 19058
all 19059
all 19060
imp 19061 18933
imp 19062 89
imp 19063 89
imp 19027 19064
imp 19065 89
spec 19012 5 3791
mp 19027 3791 3791
= 7 837
imp 19069 89
all 19070
imp 19071 89
+ 842 5
= 393 19073
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 19072 19078
imp 19079 89
+ 13697 1
= 19081 853
imp 19082 89
all 19083
imp 19084 89
+ 858 13696
= 393 19086
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
imp 19085 19091
imp 19092 89
imp 19080 19093
imp 17774 19094
* 168 393
s 19096
= 7 19097
imp 19098 89
all 19099
imp 19100 89
* 1 19097
+ 19102 5
= 399 19103
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 19101 19108
imp 19109 89
* 403 393
s 19111
= 618 19112
imp 19113 89
all 19114
imp 19115 89
* 1 19112
+ 19117 616
= 399 19118
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
imp 19116 19123
imp 19124 89
imp 19110 19125
imp 1876 19126
all 19127
spec 19128 5 3791
spec 19095 1 19129
= 989 1347
imp 19131 89
all 19132
imp 19133 89
+ 456 1
= 19135 5
imp 19136 89
all 19137
imp 19138 89
imp 19139 18648
imp 835 19140
spec 18727 393 18728
spec 19141 394 19142
mp 455 19143 3791
spec 102 393 3791
mp 19134 19144 19145
mp 1390 19130 19146
mp 19042 19147 3791
intro 19148
intro 19149
gen 19150
gen 19151
mp 19061 3791 19152
mp 18932 19153 3791
intro 19154
mp 19063 19068 19155
intro 19156
mp 19066 19067 19157
intro 19158
mp 19014 19015 19159
intro 19160
mp 18913 3791 19161
+ 477 1
* 1877 17
s 19164
= 19163 19165
imp 19166 89
all 19167
imp 19168 89
* 1 19165
+ 19170 476
= 112 19171
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
imp 19169 19176
imp 19177 89
= 290 19165
imp 19179 89
all 19180
imp 19181 89
+ 19170 127
= 112 19183
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
imp 19182 19188
imp 19189 89
s 394
* 19191 112
s 19192
= 1736 19193
imp 19194 89
all 19195
imp 19196 89
* 1 19193
+ 19198 291
= 127 19199
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
imp 19197 19204
imp 19205 89
= 7 19193
imp 19207 89
all 19208
imp 19209 89
+ 19198 5
= 127 19211
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
imp 19210 19216
imp 19217 89
= 127 1
imp 19218 19219
imp 19206 19220
s 1347
* 19222 127
s 19223
= 169 19224
imp 19225 89
all 19226
imp 19227 89
* 1 19224
+ 19229 17
= 291 19230
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 19228 19235
imp 19236 89
= 7 19224
imp 19238 89
all 19239
imp 19240 89
+ 19229 5
= 291 19242
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
imp 19241 19247
imp 19248 89
imp 19249 104
imp 19237 19250
all 19251
imp 19080 104
imp 850 19253
all 19254
all 19255
= 399 349
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 347 19261
imp 19262 89
= 399 361
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 360 19268
imp 19269 89
imp 19270 104
imp 19263 19271
all 19272
all 19273
all 19274
spec 374 17 3791
spec 19275 5 19276
spec 19256 289 19277
spec 19252 112 19278
spec 19221 300 19279
mp 19190 19280 3791
= 1736 292
imp 19282 89
all 19283
imp 19284 89
= 2897 394
imp 19286 89
all 19287
imp 19288 89
* 394 112
s 19290
= 7 19291
imp 19292 89
all 19293
imp 19294 89
* 1 19291
+ 19296 5
= 127 19297
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 19295 19302
imp 19303 89
+ 741 1
= 19305 19193
imp 19306 89
all 19307
imp 19308 89
+ 19198 740
= 127 19310
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
imp 19309 19315
imp 19316 89
imp 19304 19317
imp 19289 19318
imp 1390 19058
all 19320
spec 19321 127 3791
spec 19319 1 19322
spec 92 289 3791
mp 19285 19323 19324
mp 18932 19325 3791
mp 19178 19281 19326
mp 18914 19162 19327
intro 19328
mp 18917 18968 19329
intro 19330
mp 18967 3791 19331
intro 19332
gen 19333
mp 18934 18948 19334
intro 19335
dne 19336
intro 19337
mp 439 3791 3791
intro 19339
intro 19340
mp 651 3791 19341
intro 19342
dne 19343
mp 439 19338 19344
intro 19345
mp 650 3791 3791
intro 19347
intro 19348
mp 651 3791 19349
intro 19350
dne 19351
mp 650 19346 19352
intro 19353
mp 652 3791 3791
intro 19355
intro 19356
mp 654 3791 19357
intro 19358
dne 19359
mp 652 19354 19360
intro 19361
mp 392 3791 3791
intro 19363
intro 19364
mp 654 3791 19365
intro 19366
dne 19367
mp 392 19362 19368
intro 19369
mp 655 19370 3791
mp 18920 3791 19371
intro 19372
gen 19373
mp 657 3791 19374
intro 19375
dne 19376
mp 18902 3791 19377
intro 19378
gen 19379
mp 660 3791 19380
intro 19381
dne 19382
intro 19383
gen 19384
gen 19385
mp 686 18895 19386
intro 19387
= 5 51
= 17 51
= 290 818
imp 19391 89
all 19392
imp 19393 89
+ 823 127
= 112 19395
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 19394 19400
imp 19401 89
= 112 1
imp 831 19403
imp 19402 19404
= 7 4319
imp 19406 89
all 19407
imp 19408 89
+ 4324 5
= 127 19410
imp 19411 89
all 19412
imp 19413 89
imp 19414 89
imp 19409 19415
imp 19416 89
imp 19417 104
imp 4332 19418
all 19419
= 393 349
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
imp 347 19425
imp 19426 89
= 393 361
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 360 19432
imp 19433 89
imp 19434 104
imp 19427 19435
all 19436
all 19437
all 19438
spec 374 5 3791
spec 19439 1 19440
spec 372 0 19441
spec 19420 17 19442
spec 19405 51 19443
mp 549 19444 3791
mp 392 19445 3791
intro 19446
mp 549 3791 3791
intro 19448
intro 19449
mp 635 3791 19450
intro 19451
dne 19452
mp 549 19447 19453
intro 19454
mp 634 3791 3791
intro 19456
intro 19457
mp 635 3791 19458
intro 19459
dne 19460
mp 634 19455 19461
intro 19462
mp 636 3791 3791
intro 19464
intro 19465
mp 638 3791 19466
intro 19467
dne 19468
mp 636 19463 19469
intro 19470
mp 638 3791 19365
intro 19472
dne 19473
mp 392 19471 19474
intro 19475
mp 639 19476 3791
mp 19390 3791 19477
intro 19478
gen 19479
mp 641 3791 19480
intro 19481
dne 19482
mp 19389 3791 19483
intro 19484
gen 19485
mp 644 3791 19486
intro 19487
dne 19488
intro 19489
gen 19490
mp 647 19388 19491
intro 19492
imp 451 220
all 19494
imp 612 19495
all 19496
imp 561 220
all 19498
ind 612
imp 518 419
all 19501
all 19502
imp 19503 550
imp 19504 89
imp 19505 89
imp 392 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
imp 19514 562
spec 564 5 3791
spec 19515 1 19516
mp 561 19517 3791
subst 2466 1 51 19518 18777
spec 92 51 3791
subst 220 51 1 19519 19520
intro 19521
gen 19522
mp 19499 19500 19523
imp 1390 472
all 19525
all 19526
imp 19527 18802
imp 19528 89
imp 19529 89
imp 392 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
= 5 13574
imp 19539 89
imp 2699 19540
imp 19541 89
imp 19542 89
all 19543
imp 19544 89
imp 19538 19545
all 13651
spec 513 17 3791
spec 19547 5 19548
spec 19546 1 19549
mp 451 19550 3791
mp 504 3791 3791
intro 19552
intro 19553
mp 506 3791 19554
intro 19555
dne 19556
subst 12646 5 503 19557 18840
spec 576 1 3791
spec 575 112 19559
imp 2699 220
spec 19561 1 3791
mp 502 3791 3791
intro 19563
intro 19564
mp 506 3791 19565
intro 19566
dne 19567
mp 502 19562 19568
mp 220 19560 19569
mp 13182 19570 3791
subst 220 503 5 19558 19571
mp 569 3791 19572
intro 19573
gen 19574
mp 509 19551 19575
intro 19576
dne 19577
intro 19578
gen 19579
intro 19580
gen 19581
mp 19497 19524 19582
intro 19583
gen 19584
mp 615 19493 19585
intro 19586
+ 11800 1
= 19588 69
imp 19589 89
all 19590
imp 19591 89
= 216 11800
imp 19593 89
all 19594
imp 19595 89
= 19588 5
imp 19597 89
all 19598
imp 19599 89
imp 19600 220
imp 19596 19601
spec 12544 11800 12545
spec 19602 59 19603
= 51 11800
= 51 1
imp 19606 220
spec 110 51 3791
spec 19607 11800 19608
= 1 11800
refl 11800
law 19611
subst 19610 11800 51 11805 19612
mp 19605 19609 19613
mp 19596 19604 19614
= 19588 148
imp 19616 89
all 19617
imp 19618 89
imp 220 19619
imp 2656 19620
= 11899 2574
imp 19622 89
all 19623
imp 19624 89
imp 108 19625
imp 13182 19626
all 19627
spec 11915 5 11916
spec 19628 51 19629
spec 19621 1 19630
mp 569 19631 3791
mp 220 19632 3791
mp 19592 19615 19633
intro 19634
intro 19635
gen 19636
gen 19637
mp 577 19587 19638
intro 19639
mp 551 3791 19450
intro 19641
dne 19642
mp 549 19447 19643
intro 19644
mp 537 3791 3791
intro 19646
intro 19647
mp 551 3791 19648
intro 19649
dne 19650
mp 537 19645 19651
intro 19652
mp 552 3791 3791
intro 19654
intro 19655
mp 554 3791 19656
intro 19657
dne 19658
mp 552 19653 19659
intro 19660
mp 554 3791 19365
intro 19662
dne 19663
mp 392 19661 19664
intro 19665
mp 555 19666 3791
mp 19390 3791 19667
intro 19668
gen 19669
mp 557 3791 19670
intro 19671
dne 19672
mp 19389 3791 19673
intro 19674
gen 19675
mp 560 3791 19676
intro 19677
dne 19678
intro 19679
gen 19680
gen 19681
mp 565 19640 19682
intro 19683
imp 2699 13576
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
= 112 13643
imp 19690 89
imp 13209 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
= 127 13680
imp 19697 89
imp 13325 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
spec 19701 1 3791
= 393 2664
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 2663 19709
imp 19710 89
imp 18982 19711
imp 719 19712
all 19713
all 19714
imp 19715 19006
imp 19716 89
imp 19717 89
imp 18975 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
spec 13207 17 3791
= 459 19044
imp 19725 89
all 19726
imp 19727 89
+ 19049 457
= 291 19729
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
imp 19728 19734
imp 19735 89
imp 19042 19736
imp 455 19737
all 19738
all 19739
imp 19740 18933
imp 19741 89
imp 19742 89
imp 19027 19743
imp 19744 89
spec 19721 5 3791
= 2659 853
imp 19747 89
all 19748
imp 19749 89
+ 858 2657
= 393 19751
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 19750 19756
imp 19757 89
imp 19080 19758
imp 17774 19759
= 2723 19112
imp 19761 89
all 19762
imp 19763 89
+ 19117 2721
= 399 19765
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 19764 19770
imp 19771 89
imp 19110 19772
imp 1876 19773
all 19774
spec 19775 5 3791
spec 19760 1 19776
mp 1390 19777 19146
mp 19042 19778 3791
intro 19779
intro 19780
gen 19781
gen 19782
mp 19740 3791 19783
mp 18932 19784 3791
intro 19785
mp 19742 19068 19786
intro 19787
mp 19745 19746 19788
intro 19789
mp 19723 19724 19790
intro 19791
mp 13209 3791 19792
= 521 19165
imp 19794 89
all 19795
imp 19796 89
+ 19170 519
= 112 19798
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 19797 19803
imp 19804 89
spec 19221 13643 19279
mp 19190 19806 3791
= 402 19193
imp 19808 89
all 19809
imp 19810 89
+ 19198 400
= 127 19812
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 19811 19817
imp 19818 89
imp 19304 19819
imp 19289 19820
imp 1390 19737
all 19822
spec 19823 127 3791
spec 19821 1 19824
mp 19285 19825 19324
mp 18932 19826 3791
mp 19805 19807 19827
mp 19690 19793 19828
intro 19829
mp 19693 19704 19830
intro 19831
mp 19703 3791 19832
intro 19833
gen 19834
mp 18934 18948 19835
intro 19836
dne 19837
intro 19838
mp 441 3791 19341
intro 19840
dne 19841
mp 439 19839 19842
intro 19843
mp 422 3791 3791
intro 19845
intro 19846
mp 441 3791 19847
intro 19848
dne 19849
mp 422 19844 19850
intro 19851
mp 442 3791 3791
intro 19853
intro 19854
mp 444 3791 19855
intro 19856
dne 19857
mp 442 19852 19858
intro 19859
mp 444 3791 19365
intro 19861
dne 19862
mp 392 19860 19863
intro 19864
mp 445 19865 3791
mp 19696 3791 19866
intro 19867
gen 19868
mp 447 3791 19869
intro 19870
dne 19871
mp 19689 3791 19872
intro 19873
gen 19874
mp 450 3791 19875
intro 19876
dne 19877
intro 19878
gen 19879
gen 19880
gen 19881
mp 514 19684 19882
intro 19883
* 343 1
+ 19885 5
= 19886 291
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 360 19891
imp 19892 89
+ 19885 17
= 19894 291
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
imp 347 19899
imp 19900 89
* 289 291
s 19902
= 423 19903
imp 19904 89
all 19905
imp 19906 89
* 19903 1
+ 19908 112
= 19909 393
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
imp 19907 19914
imp 19915 89
= 7 19903
imp 19917 89
all 19918
imp 19919 89
+ 19908 5
= 19921 393
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 19920 19926
imp 19927 89
= 17 1
imp 19928 19929
imp 19916 19930
* 292 393
s 19932
= 169 19933
imp 19934 89
all 19935
imp 19936 89
* 19933 1
+ 19938 17
= 19939 399
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 19937 19944
imp 19945 89
= 7 19933
imp 19947 89
all 19948
imp 19949 89
+ 19938 5
= 19951 399
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
imp 19950 19956
imp 19957 89
imp 19958 104
imp 19946 19959
all 19960
= 316 456
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 315 19966
imp 19967 89
= 234 456
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 232 19973
imp 19974 89
imp 19975 104
imp 19968 19976
all 19977
all 19978
spec 335 127 3791
spec 19979 247 19980
spec 19961 5 19981
spec 19931 1 19982
* 1 19903
+ 19984 5
= 393 19985
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
imp 19920 19990
imp 19991 89
imp 19992 19928
* 19097 1
+ 19994 5
= 19995 399
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
imp 19101 20000
imp 20001 89
imp 19110 20002
all 20003
= 456 263
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
imp 252 20009
imp 20010 89
= 254 456
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 252 20016
imp 20017 89
imp 20011 20018
all 20019
all 20020
spec 340 127 3791
spec 20021 112 20022
spec 20004 17 20023
spec 19993 5 20024
mp 356 20025 3791
mp 19901 19983 20026
spec 19993 1 20024
mp 368 20028 3791
mp 19893 20027 20029
intro 20030
intro 20031
gen 20032
gen 20033
gen 20034
gen 20035
gen 20036
mp 375 19884 20037
intro 20038
mp 252 3791 3791
intro 20040
intro 20041
mp 269 3791 20042
intro 20043
dne 20044
mp 252 3791 20045
mp 267 3791 3791
intro 20047
intro 20048
mp 269 3791 20049
intro 20050
dne 20051
spec 19896 1 3791
* 343 5
+ 20054 17
= 20055 1
refl 127
law 20057
subst 2646 127 263 3791 20058
= 20055 42
= 19885 348
spec 66 248 3791
spec 20061 1 20062
refl 254
law 20064
subst 20060 253 262 20063 20065
subst 20056 263 127 20059 20066
mp 255 20053 20067
intro 20068
mp 19898 3791 20069
intro 20070
gen 20071
mp 266 20052 20072
intro 20073
dne 20074
mp 258 20046 20075
intro 20076
intro 20077
gen 20078
gen 20079
gen 20080
gen 20081
mp 341 20039 20082
intro 20083
imp 302 89
all 20085
= 112 17
+ 297 17
= 298 20088
+ 1 127
+ 1 112
= 20090 20091
= 127 112
imp 20092 20093
+ 1 291
= 20095 13
= 291 5
imp 20096 20097
all 20098
spec 46 112 3791
spec 20099 17 20100
spec 20094 297 20101
+ 1138 127
= 20103 1
+ 18960 112
+ 1138 112
= 20105 20106
imp 4188 19929
imp 121 20108
spec 214 5 3791
spec 20109 1 20110
= 423 292
imp 20112 89
all 20113
imp 20114 89
= 290 394
imp 20116 89
all 20117
imp 20118 89
+ 476 112
= 20120 393
+ 18960 127
= 20122 393
imp 20123 204
imp 20121 20124
imp 20119 20125
= 1736 1347
imp 20127 89
all 20128
imp 20129 89
+ 740 127
= 20131 399
* 394 1
+ 20133 291
= 20134 399
imp 20135 204
imp 20132 20136
imp 20130 20137
all 20138
= 2897 1391
imp 20140 89
all 20141
imp 20142 89
+ 2863 291
= 20144 456
* 1347 1
+ 20146 17
= 20147 456
imp 20148 204
imp 20145 20149
imp 20143 20150
all 20151
all 20152
= 290 879
imp 20154 89
all 20155
imp 20156 89
+ 2898 112
= 20158 878
* 1391 1
+ 20160 17
= 20161 878
imp 20162 204
imp 20159 20163
imp 20157 20164
all 20165
all 20166
all 20167
= 298 710
= 301 710
imp 20170 204
imp 20169 20171
imp 296 20172
all 20173
all 20174
all 20175
all 20176
spec 310 291 3791
spec 20177 127 20178
spec 20168 17 20179
spec 20153 112 20180
spec 20139 1 20181
spec 20126 5 20182
mp 20115 20183 3791
mp 302 20184 3791
mp 299 20185 3791
mp 108 20111 20186
= 1736 394
imp 20188 89
all 20189
imp 20190 89
= 20103 393
= 20105 393
imp 20193 4188
imp 20192 20194
imp 20191 20195
= 2897 1347
imp 20197 89
all 20198
imp 20199 89
+ 740 291
= 20201 399
+ 20133 127
= 20203 399
imp 20204 204
imp 20202 20205
imp 20200 20206
all 20207
= 3065 1391
imp 20209 89
all 20210
imp 20211 89
+ 2863 393
= 20213 456
imp 20214 20149
imp 20212 20215
all 20216
all 20217
spec 20168 112 20179
spec 20218 17 20219
spec 20208 5 20220
spec 20196 1 20221
mp 296 20222 3791
mp 299 20223 3791
mp 302 20224 3791
mp 204 20187 20225
subst 12646 5 1 20226 18840
subst 2466 1 5 20227 18777
refl 20088
law 20229
subst 20107 5 1 20228 20230
= 1 20120
refl 301
law 20233
subst 20232 301 291 3791 20234
subst 1568 301 20088 20231 20235
subst 20104 291 20088 20236 3791
mp 20089 20102 20237
mp 20087 3791 20238
intro 20239
gen 20240
mp 20086 3791 20241
intro 20242
dne 20243
mp 37 3791 20244
intro 20245
gen 20246
mp 319 3791 20247
intro 20248
dne 20249
intro 20250
mp 327 3791 3791
intro 20252
intro 20253
mp 329 3791 20254
intro 20255
dne 20256
mp 327 20251 20257
intro 20258
mp 232 3791 3791
intro 20260
intro 20261
mp 329 3791 20262
intro 20263
dne 20264
mp 232 20259 20265
intro 20266
mp 330 20267 3791
intro 20268
mp 320 3791 3791
intro 20270
intro 20271
mp 322 3791 20272
intro 20273
dne 20274
mp 320 20269 20275
intro 20276
mp 315 3791 3791
intro 20278
intro 20279
mp 322 3791 20280
intro 20281
dne 20282
mp 315 20277 20283
intro 20284
mp 323 20285 3791
intro 20286
intro 20287
gen 20288
gen 20289
gen 20290
gen 20291
mp 336 20084 20292
intro 20293
s 20103
+ 20295 1
= 20296 20103
imp 20297 89
all 20298
imp 20299 89
spec 181 298 3791
+ 20120 1
= 20302 20103
imp 20303 89
all 20304
imp 20305 89
= 20296 20120
imp 20307 89
all 20308
imp 20309 89
+ 19290 291
s 20311
+ 20312 1
* 394 17
+ 20314 127
= 20313 20315
imp 20316 89
all 20317
imp 20318 89
+ 20315 1
= 20320 5
imp 20321 89
all 20322
imp 20323 89
= 20313 5
imp 20325 89
all 20326
imp 20327 89
imp 20324 20328
imp 20319 20329
* 1347 127
+ 20331 393
s 20332
+ 20333 1
= 20334 17
imp 20335 89
all 20336
imp 20337 89
= 20334 5
imp 20339 89
all 20340
imp 20341 89
imp 108 20342
imp 20338 20343
all 20344
s 298
spec 125 20346 3791
spec 20345 301 20347
spec 20330 298 20348
+ 1138 292
+ 20350 1
= 20351 20120
imp 20352 89
all 20353
imp 20354 89
= 20296 20350
imp 20356 89
all 20357
imp 20358 89
+ 19290 394
= 20313 20360
imp 20361 89
all 20362
imp 20363 89
+ 20360 1
= 20365 5
imp 20366 89
all 20367
imp 20368 89
imp 20369 20328
imp 20364 20370
+ 297 289
spec 20345 20372 20347
spec 20371 301 20373
+ 1138 289
+ 20375 1
= 20376 20350
imp 20377 89
all 20378
imp 20379 89
= 20296 20375
imp 20381 89
all 20382
imp 20383 89
+ 19290 292
= 20313 20385
imp 20386 89
all 20387
imp 20388 89
+ 20385 1
= 20390 5
imp 20391 89
all 20392
imp 20393 89
imp 20394 20328
imp 20389 20395
+ 297 228
spec 20345 20397 20347
spec 20396 20372 20398
= 20346 20397
= 20295 1
imp 20401 20328
spec 110 20346 3791
spec 20402 20397 20403
= 1 20375
addS 297 112
law 20406
refl 20397
law 20408
subst 20405 20397 20346 20407 20409
mp 20400 20404 20410
mp 20384 20399 20411
+ 1138 1
= 20413 1138
imp 20414 89
all 20415
imp 20416 89
+ 19290 1
= 20418 19290
imp 20419 89
all 20420
imp 20421 89
= 1736 5
imp 20423 89
all 20424
imp 20425 89
+ 19290 5
= 20390 20427
imp 20428 89
all 20429
imp 20430 89
imp 20426 20431
imp 20422 20432
+ 20331 1
= 20434 20331
imp 20435 89
all 20436
imp 20437 89
+ 20331 17
+ 20439 1
+ 20331 5
= 20440 20441
imp 20442 89
all 20443
imp 20444 89
imp 108 20445
imp 20438 20446
all 20447
* 1391 291
+ 20449 1
= 20450 112
imp 20451 89
all 20452
imp 20453 89
+ 20449 17
+ 20455 1
= 20456 135
imp 20457 89
all 20458
imp 20459 89
imp 108 20460
imp 20454 20461
all 20462
all 20463
spec 144 297 3791
spec 20464 297 20465
spec 20448 228 20466
spec 20433 289 20467
spec 92 297 3791
mp 20417 20468 20469
mp 296 20470 3791
mp 20380 20412 20471
mp 20359 20374 20472
+ 476 1
= 20474 20120
imp 20475 89
all 20476
imp 20477 89
= 20351 476
imp 20479 89
all 20480
imp 20481 89
= 20365 20314
imp 20483 89
all 20484
imp 20485 89
+ 20314 1
= 20487 5
imp 20488 89
all 20489
imp 20490 89
imp 20491 20369
imp 20486 20492
+ 20331 1347
+ 20494 1
= 20495 17
imp 20496 89
all 20497
imp 20498 89
= 20495 5
imp 20500 89
all 20501
imp 20502 89
imp 108 20503
imp 20499 20504
all 20505
spec 125 20372 3791
spec 20506 300 20507
spec 20493 301 20508
* 292 168
+ 20510 1
= 20511 476
imp 20512 89
all 20513
imp 20514 89
= 20351 20510
imp 20516 89
all 20517
imp 20518 89
* 394 228
= 20365 20520
imp 20521 89
all 20522
imp 20523 89
+ 20520 1
= 20525 5
imp 20526 89
all 20527
imp 20528 89
imp 20529 20369
imp 20524 20530
* 289 6
spec 20506 20532 20507
spec 20531 300 20533
= 20372 20532
= 20350 1
imp 20536 20369
spec 110 20372 3791
spec 20537 20532 20538
= 1 20510
mulS 289 5
law 20541
refl 20532
law 20543
subst 20540 20532 20372 20542 20544
mp 20535 20539 20545
mp 20519 20534 20546
= 20525 740
imp 20548 89
all 20549
imp 20550 89
imp 18648 20551
imp 19289 20552
= 3065 1347
imp 20554 89
all 20555
imp 20556 89
* 1347 17
+ 20558 1
= 20559 2863
imp 20560 89
all 20561
imp 20562 89
imp 108 20563
imp 20557 20564
all 20565
= 2383 112
imp 20567 89
all 20568
imp 20569 89
* 1391 17
+ 20571 1
= 20572 148
imp 20573 89
all 20574
imp 20575 89
imp 108 20576
imp 20570 20577
all 20578
all 20579
spec 157 289 3791
spec 20580 289 20581
spec 20566 6 20582
spec 20553 1 20583
mp 19285 20584 19324
mp 186 20585 3791
mp 20515 20547 20586
mp 20482 20509 20587
= 301 301
spec 20476 17 3791
mp 20589 20590 20234
intro 20591
mp 20478 20588 20592
mp 20355 20473 20593
mp 20310 20349 20594
= 301 298
= 20120 1
imp 20597 20324
spec 110 301 3791
spec 20598 298 20599
= 1 20103
refl 298
law 20602
subst 20601 298 291 3791 20603
subst 20597 291 298 20604 3791
mp 20596 20600 20605
mp 20306 20595 20606
mp 20300 20301 20607
intro 20608
spec 287 1 3791
spec 286 5 20610
mp 3005 20611 3791
mp 186 20609 20612
intro 20613
dne 20614
intro 20615
intro 20616
intro 20617
gen 20618
gen 20619
gen 20620
gen 20621
gen 20622
gen 20623
mp 311 20294 20624
intro 20625
imp 2466 89
spec 210 1 3791
spec 209 5 20628
imp 121 89
imp 20630 4188
spec 206 5 3791
spec 20631 1 20632
mp 200 20633 3791
mp 204 20629 20634
imp 19929 121
spec 110 5 3791
spec 20636 1 20637
subst 2466 1 5 3791 18777
mp 104 20638 20639
mp 108 3791 20640
intro 20641
mp 20627 20635 20642
intro 20643
gen 20644
gen 20645
mp 288 20626 20646
intro 20647
imp 261 89
all 20649
= 19886 17
imp 20651 89
all 20652
imp 20653 89
imp 20654 89
imp 360 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
* 193 5
spec 245 20661 3791
spec 20660 17 20662
imp 368 89
all 20664
imp 20665 89
spec 20664 1 3791
imp 19893 368
* 1058 1
+ 20669 5
= 20670 393
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 1062 20675
imp 20676 89
imp 20677 1071
all 20678
= 254 399
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
imp 252 20684
imp 20685 89
= 399 263
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 252 20691
imp 20692 89
imp 20686 20693
all 20694
all 20695
spec 274 112 3791
spec 20696 17 20697
spec 20679 5 20698
spec 20668 1 20699
mp 261 20700 3791
mp 270 20667 20701
intro 20702
mp 20666 3791 20703
intro 20704
gen 20705
mp 20650 20663 20706
intro 20707
dne 20708
gen 20709
gen 20710
gen 20711
mp 281 20648 20712
intro 20713
mp 260 3791 20042
intro 20715
dne 20716
mp 252 3791 20717
mp 258 3791 3791
intro 20719
intro 20720
mp 260 3791 20721
intro 20722
dne 20723
spec 351 1 3791
= 1 20055
subst 20726 254 127 3791 20065
subst 13770 254 263 20066 20727
mp 264 20725 20728
intro 20729
mp 353 3791 20730
intro 20731
gen 20732
mp 257 20724 20733
intro 20734
dne 20735
mp 267 20718 20736
intro 20737
intro 20738
gen 20739
gen 20740
gen 20741
gen 20742
mp 275 20714 20743
intro 20744
= 234 168
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
imp 232 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
imp 244 20755
all 20756
= 7 168
imp 20758 89
all 20759
imp 20760 89
+ 676 5
= 20762 0
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
imp 20761 20767
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
ind 244
+ 58 0
= 20774 0
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
imp 226 20779
imp 20780 89
spec 20770 0 3791
spec 226 1 3791
mp 226 3791 20783
* 193 0
+ 20785 0
= 20786 0
spec 20776 0 3791
* 6 0
+ 20789 0
= 20790 1
mul0 193
law 20792
add0 20785
law 20794
subst 20791 20785 0 20793 20795
mp 20787 20788 20796
intro 20797
mp 20778 20784 20798
intro 20799
mp 20781 20782 20800
intro 20801
mp 20772 20773 20802
= 7 289
imp 20804 89
all 20805
imp 20806 89
+ 300 5
= 20808 228
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
imp 20807 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
mp 238 3791 3791
intro 20819
intro 20820
mp 240 3791 20821
intro 20822
dne 20823
= 7 292
imp 20825 89
all 20826
imp 20827 89
+ 18960 5
= 20829 289
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
imp 20828 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
= 6 228
imp 20840 89
+ 403 1
= 20842 289
imp 20843 89
all 20844
imp 20845 89
+ 300 168
= 20847 228
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
imp 20846 20852
imp 20853 89
spec 20837 6 3791
= 169 289
imp 20856 89
all 20857
imp 20858 89
imp 18679 89
+ 851 1
= 20861 5
imp 20862 89
all 20863
imp 20864 89
imp 20860 20865
imp 18648 20866
spec 210 6 3791
spec 20867 228 20868
mp 20859 20869 3791
mp 20841 20870 3791
mp 20846 3791 20871
+ 233 6
= 20873 168
spec 20849 1 3791
+ 297 168
= 20876 1
s 234
s 20088
= 20879 193
refl 20878
law 20881
subst 20880 234 17 3791 20882
addS 233 5
law 20884
subst 20877 20878 168 20883 20885
mp 20874 20875 20886
intro 20887
mp 20851 20872 20888
intro 20889
mp 20854 20855 20890
intro 20891
mp 20839 3791 20892
intro 20893
+ 300 0
= 20895 228
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
imp 18849 20900
imp 20901 89
spec 20837 0 3791
spec 226 112 3791
mp 18849 3791 20904
* 228 193
+ 20906 0
= 20907 168
spec 20897 193 3791
+ 20532 0
= 20910 1
+ 233 228
= 20372 1
+ 64 1
+ 64 168
= 20914 20915
= 1 289
subst 18678 6 228 3791 18702
refl 228
law 20919
subst 20917 228 6 20918 20920
+ 58 6
refl 20922
law 20923
subst 20916 6 228 20921 20924
subst 20913 20873 168 20886 20925
mulS 228 1
law 20927
add0 20906
law 20929
subst 20911 20906 20912 20928 20930
subst 20911 20912 168 20926 20931
mp 20908 20909 20932
intro 20933
mp 20899 20905 20934
intro 20935
mp 20902 20903 20936
intro 20937
mp 20839 3791 20938
intro 20939
mp 20841 20894 20940
intro 20941
dne 20942
mp 20839 3791 20943
intro 20944
gen 20945
mp 237 20824 20946
intro 20947
dne 20948
intro 20949
mp 240 3791 20262
intro 20951
dne 20952
mp 232 20950 20953
mp 20818 3791 20954
intro 20955
gen 20956
mp 243 3791 20957
intro 20958
dne 20959
intro 20960
gen 20961
mp 20757 20803 20962
gen 20963
mp 246 20745 20964
intro 20965
imp 97 226
spec 175 0 3791
spec 20967 1 20968
spec 97 1 3791
mp 97 20969 20970
gen 20971
mp 227 20966 20972
intro 20973
spec 198 1 3791
= 0 1
imp 20976 89
imp 220 20977
spec 189 0 3791
spec 20978 1 20979
mp 220 20980 3791
subst 2466 1 0 3791 18777
mp 20976 20981 20982
intro 20983
mp 192 20975 20984
intro 20985
gen 20986
mp 222 20974 20987
intro 20988
= 169 17
imp 20990 89
all 20991
imp 20992 89
spec 181 5 3791
= 423 17
imp 20995 89
all 20996
imp 20997 89
imp 108 18648
imp 20998 20999
spec 18727 1 18728
spec 21000 5 21001
imp 19929 89
imp 21003 18648
imp 121 21004
spec 210 5 3791
spec 21005 1 21006
mp 108 21007 3791
mp 187 21008 3791
mp 186 21002 21009
mp 204 21010 3791
mp 20993 20994 21011
intro 21012
dne 21013
intro 21014
intro 21015
gen 21016
gen 21017
mp 215 20989 21018
intro 21019
mp 192 20975 3791
= 290 112
imp 21022 89
all 21023
imp 21024 89
spec 21023 1 3791
+ 289 5
= 21027 1
= 1 133
refl 135
law 21030
subst 21029 135 17 3791 21031
subst 12724 17 135 21032 13849
= 21027 128
subst 12646 5 193 3791 18840
+ 51 20091
+ 112 193
+ 127 6
= 1 21038
= 21038 1
+ 112 216
+ 127 18677
= 21042 1
+ 51 113
+ 51 18621
= 21045 216
= 128 20090
spec 15 112 3791
spec 21047 1 21048
refl 21044
law 21050
subst 21046 113 20091 21049 21051
+ 127 216
+ 51 128
= 21053 21054
+ 291 8
+ 5 13725
= 21056 21057
all 21058
spec 34 112 3791
spec 21059 51 21060
spec 21055 1 21061
subst 21043 21044 21036 21052 21062
= 21038 128
refl 21037
law 21065
subst 21064 193 216 18756 21066
subst 21040 21041 21036 21063 21067
subst 21039 21037 21036 21068 21066
+ 51 112
+ 21070 1
+ 51 127
+ 21072 5
= 21073 1
+ 21072 1
= 21075 21054
+ 18677 1
+ 51 8
= 21077 21078
all 21079
spec 23 51 3791
spec 21080 112 21081
spec 21076 1 21082
subst 21074 21044 21036 21052 21083
= 21027 13
= 289 1
spec 21047 51 21048
= 1 18656
= 18656 1
+ 112 0
s 21090
+ 127 0
s 21092
= 21093 193
add0 112
law 21095
refl 21091
law 21097
subst 21094 21090 112 21096 21098
addS 112 0
law 21100
subst 21089 21091 228 21099 21101
refl 2974
law 21103
subst 21088 2974 228 21102 21104
subst 21086 2974 21070 21087 21105
refl 423
law 21107
subst 21085 228 21070 21106 21108
subst 21028 21071 21036 21084 21109
subst 21028 21036 21037 21069 21110
subst 21034 193 5 21035 21111
subst 21028 135 17 21033 21112
mp 20995 21026 21113
intro 21114
mp 21025 3791 21115
intro 21116
gen 21117
mp 196 21021 21118
intro 21119
dne 21120
mp 20998 3791 21121
intro 21122
= 112 113
= 1 21090
add0 17
law 21126
refl 18686
law 21128
subst 21125 18686 17 21127 21129
subst 21124 0 1 20982 21130
subst 19403 25 5 3791 21131
mp 37 3791 21132
intro 21133
dne 21134
mp 20998 3791 21135
intro 21136
mp 192 21123 21137
intro 21138
dne 21139
mp 20998 3791 21140
intro 21141
gen 21142
mp 107 3791 21143
intro 21144
dne 21145
intro 21146
intro 21147
gen 21148
gen 21149
mp 211 21020 21150
intro 21151
imp 186 89
= 8 168
imp 21154 89
all 21155
imp 21156 89
imp 21153 21157
all 21158
imp 206 21159
all 21160
imp 97 89
= 8 0
imp 21163 89
all 21164
imp 21165 89
imp 21162 21166
all 21167
ind 206
mp 97 3791 20970
intro 21170
dne 21171
intro 21172
gen 21173
mp 21168 21169 21174
= 25 228
imp 21176 89
all 21177
imp 21178 89
= 8 289
imp 21180 89
all 21181
imp 21182 89
spec 175 1 3791
spec 174 17 21184
= 128 5
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 21190 4204
spec 21191 1 3791
= 290 6
imp 21193 89
all 21194
imp 21195 89
imp 21189 21196
spec 175 17 3791
spec 21197 1 21198
mp 121 21199 3791
subst 18724 193 5 21035 21200
mp 20998 3791 21201
intro 21202
mp 20630 21192 21203
mp 4188 21185 21204
subst 21183 193 5 21035 21205
mp 21179 3791 21206
intro 21207
gen 21208
mp 196 21021 21209
intro 21210
dne 21211
mp 21157 3791 21212
intro 21213
= 8 228
imp 21215 89
all 21216
imp 21217 89
spec 97 6 3791
subst 21218 0 1 20982 21219
mp 21157 3791 21220
intro 21221
mp 192 21214 21222
intro 21223
dne 21224
intro 21225
gen 21226
intro 21227
gen 21228
mp 21161 21175 21229
mp 207 21152 21230
intro 21231
= 193 0
imp 21233 89
= 6 193
imp 21235 89
all 21236
imp 21237 89
imp 21234 21238
imp 198 21239
all 21240
= 0 0
imp 21242 89
= 0 193
imp 21244 89
all 21245
imp 21246 89
imp 21243 21247
ind 198
refl 0
law 21250
mp 21242 3791 21251
intro 21252
dne 21253
intro 21254
mp 21248 21249 21255
= 193 193
spec 21236 1 3791
refl 193
law 21259
mp 21257 21258 21260
intro 21261
intro 21262
intro 21263
gen 21264
mp 21241 21256 21265
mp 199 21232 21266
intro 21267
mp 186 21002 3791
spec 110 1 3791
spec 109 5 21270
subst 12646 5 1 3791 18840
mp 2466 21271 21272
mp 204 21269 21273
mp 20993 20994 21274
intro 21275
intro 21276
gen 21277
gen 21278
mp 190 21268 21279
intro 21280
nz 1
law 21282
+ 5 193
= 21284 18684
+ 1 6
= 21286 18744
= 6 0
imp 21287 21288
+ 1 168
= 21290 13
= 168 5
imp 21291 21292
all 21293
spec 46 193 3791
spec 21294 0 21295
spec 21289 5 21296
+ 17 6
= 21298 1
+ 168 5
= 21300 1
= 1 18686
refl 18684
law 21303
subst 21302 18684 5 18690 21304
subst 21301 5 18684 21305 3791
+ 51 13
= 1 21300
+ 51 17
+ 21309 5
= 21310 1
+ 51 18
= 21312 216
spec 18680 1 18681
refl 21078
law 21315
subst 21313 8 13 21314 21316
+ 21309 1
+ 51 25
= 21318 21319
spec 21080 5 21081
spec 21320 1 21321
subst 21311 21078 21307 21317 21322
= 21300 13
refl 7
law 21325
subst 21324 6 18677 18700 21326
subst 21301 21077 21307 21323 21327
subst 21308 7 21307 21328 21326
+ 5 216
+ 17 18677
= 21331 1
+ 17 216
= 21333 21319
+ 112 8
+ 5 113
= 21335 21336
all 21337
spec 34 5 3791
spec 21338 51 21339
spec 21334 1 21340
subst 21332 21078 21307 21317 21341
= 21298 25
refl 21284
law 21344
subst 21343 193 216 18756 21345
subst 21299 21330 21307 21342 21346
subst 21299 21307 7 21329 21347
subst 21299 7 18684 21306 21348
mp 21285 21297 21349
mp 21233 21283 21350
mp 89 3791 21351
intro 21352
gen 21353
mp 179 3791 21354
intro 21355
dne 21356
intro 21357
gen 21358
mp 182 21281 21359
intro 21360
spec 18712 1 3791
+ 228 5
= 21363 193
= 1 135
refl 25
law 21366
subst 21365 25 5 3791 21367
subst 12646 5 25 21368 18840
= 21363 1
+ 51 42
s 25
s 135
= 1 21373
= 21373 1
+ 42 51
+ 5 112
+ 21377 51
= 21378 1
+ 1 21309
= 21330 21078
spec 34 1 3791
spec 33 51 21382
spec 21381 17 21383
+ 1 4177
+ 5 2974
= 21386 8
= 113 20091
spec 15 17 3791
spec 21388 51 21389
refl 21385
law 21391
subst 21387 4177 21309 21390 21392
+ 21377 1
= 21394 21336
spec 23 1 3791
spec 22 17 21396
spec 21395 51 21397
subst 21379 21385 21380 21393 21398
subst 21379 21380 21371 21384 21399
s 42
= 1 21378
+ 42 0
s 21403
+ 21377 0
s 21405
= 21406 193
add0 42
law 21408
refl 21404
law 21410
subst 21407 21403 42 21409 21411
addS 42 0
law 21413
subst 21379 21404 21401 21412 21414
refl 21376
law 21416
subst 21402 21376 21401 21415 21417
= 21373 193
spec 21388 1 21389
refl 21372
law 21421
subst 21419 25 42 21420 21422
subst 21375 21401 21376 21418 21423
subst 21375 21376 21371 21400 21424
subst 21374 21372 21371 21425 21422
+ 21070 5
= 21427 1
+ 51 135
= 21429 216
refl 21319
law 21431
subst 21430 25 42 21420 21432
= 21071 21044
spec 21080 17 21081
spec 21434 1 21435
subst 21428 21319 21371 21433 21436
= 21363 13
= 228 1
= 1 2974
= 2974 1
= 21091 193
refl 18687
law 21443
subst 21442 18686 17 21127 21444
addS 17 0
law 21446
subst 21441 18687 168 21445 21447
refl 4177
law 21449
subst 21440 4177 168 21448 21450
subst 21439 4177 21309 21390 21451
refl 169
law 21453
subst 21438 168 21309 21452 21454
subst 21370 21318 21371 21437 21455
subst 21370 21371 21372 21426 21456
subst 21364 25 5 21369 21457
mp 170 21362 21458
intro 21459
mp 18714 3791 21460
intro 21461
gen 21462
mp 107 3791 21463
intro 21464
dne 21465
intro 21466
gen 21467
gen 21468
mp 176 21361 21469
intro 21470
spec 130 1 3791
+ 113 5
= 21473 18
= 18622 113
= 18621 112
imp 21475 21476
+ 291 17
+ 21478 1
= 21479 8
= 21478 5
imp 21480 21481
all 21482
spec 40 113 3791
spec 21483 17 21484
spec 21477 5 21485
+ 18621 17
= 21487 1
+ 1 21377
+ 133 5
= 1 21490
= 21490 1
+ 17 127
+ 21493 5
= 21494 1
+ 5 20091
spec 21338 1 21339
spec 32 112 21497
+ 17 18621
= 21499 25
refl 21336
law 21501
subst 21500 113 20091 21049 21502
+ 21493 1
+ 17 128
= 21504 21505
= 159 21335
all 21507
spec 23 5 3791
spec 21508 112 21509
spec 21506 1 21510
subst 21495 21336 21496 21503 21511
subst 21495 21496 21489 21498 21512
= 21490 13
spec 21047 5 21048
refl 159
law 21516
subst 21514 135 21377 21515 21517
subst 21492 21394 21489 21513 21518
subst 21491 159 21489 21519 21517
+ 20091 5
+ 5 127
+ 21522 17
= 21523 1
+ 1 135
+ 5 133
= 21526 8
refl 21525
law 21528
subst 21527 135 21377 21515 21529
+ 21522 1
+ 5 128
= 21531 21532
spec 22 112 21396
spec 21533 5 21534
subst 21524 21525 21489 21530 21535
= 21487 42
refl 21473
law 21538
subst 21537 113 20091 21049 21539
subst 21488 21521 21489 21536 21540
subst 21488 21489 159 21520 21541
subst 21488 159 18 3791 21542
mp 21474 21486 21543
mp 114 21472 21544
intro 21545
mp 132 3791 21546
intro 21547
gen 21548
mp 162 3791 21549
intro 21550
dne 21551
intro 21552
gen 21553
gen 21554
gen 21555
mp 167 21471 21556
intro 21557
* 291 112
+ 21559 1
= 21560 146
imp 21561 89
all 21562
imp 21563 89
* 393 127
+ 21565 1
= 21566 21559
imp 21567 89
all 21568
imp 21569 89
* 5 112
+ 21571 2576
+ 21559 21572
= 21573 146
spec 21568 21572 3791
* 17 127
+ 21576 64
+ 21565 21577
= 21578 503
+ 291 5
+ 393 17
= 1 21581
refl 21580
law 21583
subst 21582 21580 127 3791 21584
subst 2646 127 21580 21585 20058
* 21581 5
+ 21576 21587
+ 21565 21588
* 21581 1
= 21589 21590
= 1 18621
refl 113
law 21593
subst 21592 113 17 3791 21594
subst 12724 17 113 21595 13849
= 21589 1
* 112 291
+ 21571 21598
+ 13643 21599
+ 64 21600
* 21580 113
* 21581 18621
= 1 21603
= 21603 1
+ 5 291
* 21606 20091
+ 17 393
* 21608 21522
= 21609 1
+ 64 21571
+ 13643 21598
+ 21611 21612
* 5 17
+ 21614 21576
* 127 393
+ 519 21616
+ 21615 21617
= 21618 1
+ 21571 21612
+ 64 21620
+ 21576 21617
+ 21614 21622
+ 21614 1
= 21623 21624
+ 519 1
+ 21576 21626
+ 21576 1
+ 519 21628
= 21627 21629
+ 21598 8
+ 21598 1
+ 5 21632
= 21631 21633
all 21634
spec 34 21571 3791
spec 21635 13643 21636
spec 21630 21598 21637
refl 21621
law 21639
subst 21625 21620 21600 21638 21640
+ 21615 1
+ 21614 21628
= 21642 21643
* 17 112
+ 21645 5
+ 21646 1
+ 21645 8
= 21647 21648
all 21649
spec 23 64 3791
spec 21650 21571 21651
spec 21644 21612 21652
subst 21619 21621 21601 21641 21653
* 5 20091
* 291 20091
+ 21655 21656
* 17 21522
* 393 21522
+ 21658 21659
= 21660 1
+ 21611 21656
+ 21615 21659
= 21663 21642
= 21659 1
+ 12659 21559
+ 12736 21565
= 21667 1
+ 13643 21559
+ 519 21565
= 21670 21626
= 12738 13680
spec 66 291 3791
spec 21672 112 21673
refl 21669
law 21675
subst 21671 21559 21598 21674 21676
+ 1 21565
= 21667 21678
spec 21672 1 21673
refl 21666
law 21681
subst 21679 12659 13643 21680 21682
subst 21668 21669 21612 21677 21683
* 393 8
+ 12736 12738
= 21685 21686
* 399 8
+ 2700 2702
= 21688 21689
all 21690
spec 74 291 3791
spec 21691 1 21692
spec 21687 112 21693
subst 21665 21666 21612 21684 21694
refl 21662
law 21696
subst 21664 21656 21612 21695 21697
+ 1 21659
= 21660 21699
= 21658 1
+ 59 21571
+ 69 21576
+ 1 21576
= 21703 21704
* 1 17
= 70 21706
spec 66 5 3791
spec 21707 1 21708
refl 21702
law 21710
subst 21705 59 64 21709 21711
* 112 8
+ 148 2524
= 21713 21714
all 21715
spec 74 5 3791
spec 21716 1 21717
spec 72 112 21718
subst 21701 21702 21611 21712 21719
refl 21657
law 21721
subst 21700 21655 21611 21720 21722
subst 21661 21662 21613 21698 21723
* 21608 1
+ 70 12738
= 21725 21726
* 135 1
+ 2524 59
= 21728 21729
all 21730
spec 80 5 3791
spec 21731 291 21732
spec 21727 20091 21733
subst 21610 21657 21613 21724 21734
subst 21610 21613 21601 21654 21735
* 21606 113
* 21608 18621
= 21738 21725
refl 21737
law 21740
subst 21739 113 20091 21049 21741
* 1 18621
= 21603 21743
+ 1 393
= 13739 21745
spec 15 291 3791
spec 21746 5 21747
refl 21602
law 21749
subst 21744 21580 21606 21748 21750
subst 21605 21737 21607 21742 21751
subst 21605 21607 21601 21736 21752
subst 21604 21602 21601 21753 21750
+ 13643 21571
+ 64 21755
+ 21598 21756
+ 519 21576
+ 21614 21758
+ 21616 21759
= 21760 1
+ 21598 21755
+ 64 21762
+ 21616 21758
+ 21614 21764
= 21765 21624
= 21764 1
+ 21598 21571
+ 13643 21768
+ 21616 21576
+ 519 21770
= 21771 21626
+ 21616 1
+ 1 21616
= 21773 21774
spec 15 21598 3791
spec 21775 21571 21776
refl 21769
law 21778
subst 21772 21768 21599 21777 21779
+ 21616 21626
+ 519 21773
= 21781 21782
* 291 399
+ 21784 8
+ 21784 1
+ 5 21786
= 21785 21787
all 21788
spec 34 21598 3791
spec 21789 13643 21790
spec 21783 21571 21791
subst 21767 21769 21600 21780 21792
refl 21763
law 21794
subst 21766 21762 21600 21793 21795
+ 21616 21624
+ 21614 21773
= 21797 21798
spec 21789 64 21790
spec 21799 21755 21800
subst 21761 21763 21601 21796 21801
* 21580 1
+ 21571 21803
+ 21598 21804
+ 21616 21588
= 21806 21773
= 21588 1
+ 64 13643
+ 21571 21809
+ 21614 519
+ 21576 21811
= 21812 1
+ 21571 13643
+ 64 21814
+ 21576 519
+ 21614 21816
= 21817 21624
= 21628 21704
spec 15 21571 3791
spec 21819 13643 21820
refl 21815
law 21822
subst 21818 21814 21755 21821 21823
+ 21576 21624
= 21825 21643
spec 21635 64 21636
spec 21826 13643 21827
subst 21813 21815 21756 21824 21828
= 21588 21628
= 21587 1
* 21606 1
* 21608 5
= 21833 1
+ 59 12659
+ 69 12736
= 21836 1
+ 64 12659
+ 21614 12736
= 21839 21624
refl 21838
law 21841
subst 21840 12659 13643 21680 21842
+ 1 12736
= 21836 21844
refl 21835
law 21846
subst 21845 59 64 21709 21847
subst 21837 21838 21809 21843 21848
spec 21727 1 21733
subst 21834 21835 21809 21849 21850
= 21587 64
refl 21803
law 21853
subst 21852 21580 21606 21748 21854
subst 21831 21832 21809 21851 21855
refl 21804
law 21857
subst 21830 21803 21809 21856 21858
subst 21808 21810 21756 21829 21859
refl 21805
law 21861
subst 21807 21804 21756 21860 21862
+ 1 21588
= 21589 21864
+ 21559 21804
refl 21866
law 21867
subst 21865 21559 21598 21674 21868
subst 21597 21805 21757 21863 21869
subst 21597 21757 21601 21802 21870
subst 21597 21601 21602 21754 21871
subst 21591 113 17 21596 21872
subst 21579 21580 127 21586 21873
mp 21574 21575 21874
intro 21875
mp 21570 3791 21876
intro 21877
gen 21878
mp 116 3791 21879
intro 21880
dne 21881
mp 21564 3791 21882
intro 21883
gen 21884
mp 131 3791 21885
intro 21886
dne 21887
intro 21888
intro 21889
gen 21890
gen 21891
gen 21892
gen 21893
mp 158 21558 21894
intro 21895
+ 6257 1
= 21897 133
imp 21898 89
all 21899
imp 21900 89
+ 393 127
+ 21902 1
= 21903 6257
imp 21904 89
all 21905
imp 21906 89
+ 6257 8
= 21908 133
spec 21905 8 3791
+ 21902 18
= 21911 20091
+ 21581 1
= 21911 21913
= 21911 1
+ 112 291
+ 5 21916
+ 1 21917
+ 21580 113
+ 21581 18621
= 1 21920
= 21920 1
+ 21606 20091
+ 21608 21522
= 21924 1
+ 1 21916
+ 5 21926
spec 32 21916 21497
+ 291 20091
+ 5 21929
+ 393 21522
+ 17 21931
= 21932 25
= 21931 1
+ 1 6257
+ 5 21902
= 21936 8
spec 21746 112 21747
refl 21935
law 21939
subst 21937 6257 21916 21938 21940
+ 393 8
+ 5 13739
= 21942 21943
+ 399 8
+ 5 989
= 21945 21946
all 21947
spec 34 291 3791
spec 21948 1 21949
spec 21944 112 21950
subst 21934 21935 21926 21941 21951
refl 21930
law 21953
subst 21933 21929 21926 21952 21954
+ 21608 1
+ 17 13739
= 21956 21957
spec 21508 291 21509
spec 21958 20091 21959
subst 21925 21930 21927 21955 21960
subst 21925 21927 21918 21928 21961
+ 21606 113
+ 21608 18621
= 21964 21956
refl 21963
law 21966
subst 21965 113 20091 21049 21967
+ 1 18621
= 21920 21969
refl 21919
law 21971
subst 21970 21580 21606 21748 21972
subst 21922 21963 21923 21968 21973
subst 21922 21923 21918 21962 21974
subst 21921 21919 21918 21975 21972
+ 21916 13
+ 127 393
+ 5 17
+ 21978 21979
= 21980 1
+ 1 21606
+ 112 21982
+ 5 21608
+ 127 21984
= 21985 1
+ 112 21606
+ 1 21987
+ 127 21608
+ 5 21989
= 21990 8
+ 127 25
= 21992 21505
spec 21059 5 21060
spec 21993 291 21994
refl 21988
law 21996
subst 21991 21987 21917 21995 21997
+ 127 8
= 21999 21532
spec 21059 1 21060
spec 22000 21606 22001
subst 21986 21988 21918 21998 22002
+ 291 13
+ 112 22004
+ 393 21979
+ 127 22006
= 22007 128
= 22006 1
+ 1 21580
+ 5 21581
= 22011 8
refl 22010
law 22013
subst 22012 21580 21606 21748 22014
spec 21944 5 21950
subst 22009 22010 21982 22015 22016
refl 22005
law 22018
subst 22008 22004 21982 22017 22019
+ 21978 1
+ 127 13739
= 22021 22022
+ 21580 1
= 22024 21056
all 22025
spec 23 112 3791
spec 22026 291 22027
spec 22023 13 22028
subst 21981 22005 21983 22020 22029
subst 21981 21983 21918 22003 22030
+ 21916 8
+ 21978 18
= 22033 22021
refl 22032
law 22035
subst 22034 8 13 21314 22036
+ 1 18
= 21911 22038
refl 21908
law 22040
subst 22039 6257 21916 21938 22041
subst 21915 22032 21977 22037 22042
subst 21915 21977 21918 22031 22043
subst 21915 21918 21919 21976 22044
subst 21914 113 17 21596 22045
subst 21912 21580 127 21586 22046
mp 21909 21910 22047
intro 22048
mp 21907 3791 22049
intro 22050
gen 22051
mp 116 3791 22052
intro 22053
dne 22054
mp 21901 3791 22055
intro 22056
gen 22057
mp 131 3791 22058
intro 22059
dne 22060
intro 22061
intro 22062
gen 22063
gen 22064
gen 22065
gen 22066
mp 145 21896 22067
intro 22068
= 21999 17
spec 13727 8 3791
+ 291 18
= 22072 1
= 22072 13
= 1 21478
refl 18621
law 22076
subst 22075 18621 112 3791 22077
refl 112
law 22079
subst 12796 112 18621 22078 22080
+ 1 21522
+ 21478 5
= 1 22083
= 22083 1
+ 17 291
+ 22086 5
= 22087 1
+ 5 20090
spec 32 127 21497
+ 17 21580
= 22091 25
= 13725 20095
spec 15 127 3791
spec 22093 1 22094
refl 21532
law 22096
subst 22092 128 20090 22095 22097
+ 22086 1
+ 17 13725
= 22099 22100
spec 21508 127 21509
spec 22101 1 22102
subst 22088 21532 22089 22098 22103
subst 22088 22089 22082 22090 22104
= 22083 13
spec 22093 5 22094
refl 18622
law 22108
subst 22106 18621 21522 22107 22109
subst 22085 21531 22082 22105 22110
subst 22084 18622 22082 22111 22109
+ 127 13
+ 291 21979
= 22114 1
+ 5 21478
= 22116 8
refl 21969
law 22118
subst 22117 18621 21522 22107 22119
all 21944
spec 34 127 3791
spec 22121 1 22122
spec 21058 5 22123
subst 22115 21969 22082 22120 22124
= 22072 13725
refl 21999
law 22127
subst 22126 8 13 21314 22128
subst 22073 22113 22082 22125 22129
subst 22073 22082 18622 22112 22130
subst 22074 18621 112 22081 22131
subst 22073 113 17 21596 22132
mp 22070 22071 22133
intro 22134
mp 13729 3791 22135
intro 22136
gen 22137
mp 116 3791 22138
intro 22139
dne 22140
mp 13559 3791 22141
intro 22142
gen 22143
mp 116 3791 22144
intro 22145
dne 22146
intro 22147
intro 22148
gen 22149
gen 22150
gen 22151
mp 126 22069 22152
intro 22153
= 18684 1
spec 106 0 3791
= 18686 1
subst 22157 5 1 3791 18690
mp 22155 22156 22158
intro 22159
intro 22160
gen 22161
gen 22162
mp 111 22154 22163
intro 22164
= 18655 193
spec 100 51 3791
= 1 6
subst 22168 193 216 18756 21260
subst 18743 216 193 22169 18739
mp 22166 22167 22170
intro 22171
gen 22172
mp 103 22165 22173
intro 22174
spec 95 1 3791
spec 3 1 3791
mp 3 22176 22177
intro 22178
gen 22179
mp 98 22175 22180
intro 22181
= 18744 1
spec 90 0 3791
mp 22183 22184 18748
intro 22185
gen 22186
mp 93 22182 22187
intro 22188
* 69 193
* 5 193
* 17 22191
= 22190 22192
imp 84 22193
all 22194
* 59 0
* 1 0
* 5 22197
= 22196 22198
ind 84
* 69 0
= 22201 1
* 5 0
* 17 0
= 22204 70
= 1 22203
mul0 1
law 22207
refl 22197
law 22209
subst 22206 22197 0 22208 22210
refl 22203
law 22212
subst 22205 0 22197 22211 22213
= 1 22204
mul0 5
law 22216
subst 22215 22203 0 22217 22213
subst 20976 22203 22198 22214 22218
mul0 59
law 22220
subst 22202 0 22198 22219 22221
mp 22199 22200 22222
* 112 17
* 22224 6
= 22225 1
+ 82 69
* 22224 5
+ 22228 22224
= 22229 1
+ 83 69
* 112 69
+ 22232 22224
= 22233 1
+ 59 5
* 17 22235
+ 69 17
* 112 22237
= 22238 2524
* 17 6
= 1 22240
mulS 5 1
law 22242
refl 22191
law 22244
subst 22241 22191 22235 22243 22245
refl 22236
law 22247
subst 22239 22235 22191 22246 22248
= 1 22238
+ 69 1
* 112 22251
+ 22232 2524
= 22252 22253
* 127 8
+ 2574 2576
= 22255 22256
all 22257
spec 74 17 3791
spec 22258 59 22259
spec 22254 5 22260
subst 22250 22236 22231 22261 22248
subst 22234 22236 22192 22249 22262
+ 1 22224
= 22229 22264
refl 22227
law 22266
subst 22265 82 83 3791 22267
subst 22230 22231 22192 22263 22268
mulS 69 1
law 22270
subst 22226 22227 22192 22269 22271
intro 22272
gen 22273
mp 22195 22223 22274
gen 22275
gen 22276
mp 87 22189 22277
intro 22278
* 867 5
= 22280 1
* 1 18
* 5 867
= 22283 1
+ 21706 64
+ 21571 21614
= 22286 1
+ 70 64
+ 148 21614
+ 148 1
= 22289 22290
spec 66 1 3791
spec 65 5 22292
refl 22288
law 22294
subst 22291 64 59 22293 22295
+ 1 21614
= 22286 22297
spec 65 17 22292
refl 22285
law 22300
subst 22298 21706 70 22299 22301
subst 22287 22288 77 22296 22302
* 5 113
+ 21571 59
= 22304 22305
spec 74 1 3791
spec 73 17 22307
spec 22306 5 22308
subst 22284 22285 77 22303 22309
* 867 1
* 1 867
= 22311 22312
spec 66 18 3791
spec 22313 1 22314
subst 22281 22282 77 22310 22315
gen 22316
gen 22317
gen 22318
mp 81 22279 22319
intro 22320
* 17 21284
* 17 193
+ 69 22323
= 22322 22324
imp 72 22325
all 22326
* 5 18744
+ 59 22203
= 22328 22329
ind 72
* 17 18684
= 22332 1
= 69 1
+ 59 0
+ 69 0
= 22336 22251
refl 22335
law 22338
subst 22337 0 22203 22218 22339
= 1 22336
add0 59
law 22342
subst 22341 22335 59 22343 22339
subst 22334 22335 22329 22340 22344
= 22332 70
refl 22328
law 22347
subst 22346 18744 1 18748 22348
subst 22333 59 22329 22345 22349
mp 22330 22331 22350
* 112 21298
= 22352 1
* 17 9
s 18
* 112 22355
= 22356 1
+ 68 17
* 112 18
+ 22359 112
= 22360 1
+ 71 17
+ 22224 148
+ 22363 112
= 22364 1
+ 70 17
+ 69 22366
+ 148 112
+ 22224 22368
+ 22224 1
= 22369 22370
* 112 6
= 1 22372
mulS 17 1
law 22374
refl 22323
law 22376
subst 22373 22323 22366 22375 22377
refl 22367
law 22379
subst 22371 22366 22323 22378 22380
+ 22363 1
+ 22224 22290
= 22382 22383
* 127 112
+ 22385 5
+ 22386 1
+ 22385 8
= 22387 22388
all 22389
spec 23 69 3791
spec 22390 70 22391
spec 22384 17 22392
subst 22365 22367 22324 22381 22393
= 22360 20091
refl 22358
law 22396
subst 22395 68 71 3791 22397
subst 22361 22362 22324 22394 22398
mulS 17 8
law 22400
subst 22357 22358 22324 22399 22401
= 22352 2524
addS 5 1
law 22404
refl 22322
law 22406
subst 22403 21284 9 22405 22407
subst 22353 22354 22324 22402 22408
intro 22409
gen 22410
mp 22327 22351 22411
gen 22412
gen 22413
mp 75 22321 22414
intro 22415
= 22191 20661
imp 65 22417
all 22418
= 22197 48
ind 65
= 22203 1
* 0 5
= 1 22423
spec 49 1 3791
refl 48
law 22426
subst 22424 48 0 22425 22427
subst 22422 0 48 22428 22208
mp 22420 22421 22429
= 22240 1
= 22237 1
+ 64 5
* 6 17
= 1 22434
spec 62 1 3791
spec 61 5 22436
refl 20661
law 22438
subst 22435 20661 22433 22437 22439
= 22237 42
refl 22235
law 22442
subst 22441 59 64 3791 22443
subst 22432 22433 20661 22440 22444
subst 22431 22235 20661 22445 22243
intro 22446
gen 22447
mp 22419 22430 22448
gen 22449
mp 67 22416 22450
intro 22451
* 6 193
+ 22191 193
= 22453 22454
imp 61 22455
all 22456
+ 22197 0
= 20785 22458
ind 61
= 20789 1
+ 22203 0
= 1 22462
add0 22197
law 22464
refl 22458
law 22466
subst 22463 22458 22197 22465 22467
subst 20976 22197 22458 22468 22211
subst 22461 0 22458 22469 20793
mp 22459 22460 22470
* 168 6
= 22472 1
+ 616 168
= 22474 1
+ 60 6
+ 69 5
+ 22477 168
= 22478 1
+ 60 5
s 22480
+ 22477 17
s 22482
= 22483 1
+ 22235 1
s 22485
+ 22237 5
s 22487
= 22488 1
+ 22235 193
+ 22237 6
= 22491 21286
refl 22490
law 22493
subst 22492 22235 22191 22246 22494
= 1 22491
addS 22235 1
law 22497
subst 22496 22490 22486 22498 22494
subst 22489 22490 22454 22495 22499
= 22483 193
+ 22477 1
+ 22251 5
= 22502 22503
+ 22224 5
+ 22505 1
+ 22370 5
= 22506 22507
all 22508
spec 29 59 3791
spec 22509 1 22510
spec 22504 5 22511
refl 22481
law 22513
subst 22501 22480 22485 22512 22514
subst 22484 22486 22454 22500 22515
addS 60 5
law 22517
subst 22479 22481 22454 22516 22518
= 22474 21290
subst 22520 58 60 3791 20924
subst 22475 22476 22454 22519 22521
mulS 6 1
law 22523
subst 22473 20922 22454 22522 22524
intro 22525
gen 22526
mp 22457 22471 22527
gen 22528
mp 63 22452 22529
intro 22530
* 51 193
= 22532 193
imp 56 22533
all 22534
* 51 0
= 22536 0
ind 56
mul0 51
law 22539
mp 22537 22538 22540
* 51 6
= 22542 1
+ 55 51
+ 378 51
= 22545 1
+ 55 0
s 22547
+ 378 0
s 22549
= 22550 1
s 55
= 379 193
refl 22552
law 22554
subst 22553 55 1 3791 22555
= 22550 193
add0 55
law 22558
refl 22548
law 22560
subst 22557 22547 55 22559 22561
subst 22551 22552 193 22556 22562
addS 55 0
law 22564
subst 22546 22548 193 22563 22565
mulS 51 1
law 22567
subst 22543 22544 193 22566 22568
intro 22569
gen 22570
mp 22535 22541 22571
mp 57 22531 22572
intro 22573
* 5 51
= 22575 1
+ 22197 1
+ 22203 5
= 22578 1
= 22578 13
refl 22577
law 22581
subst 22580 22197 0 22208 22582
subst 22579 2 1 22177 22583
mulS 1 0
law 22585
subst 22576 22577 1 22584 22586
gen 22587
mp 54 22574 22588
intro 22589
* 0 193
= 22591 0
imp 49 22592
all 22593
* 0 0
= 22595 0
ind 49
mul0 0
law 22598
mp 22596 22597 22599
* 0 6
= 22601 1
+ 48 0
+ 22423 0
= 22604 1
add0 48
law 22606
subst 22605 48 0 3791 22607
mulS 0 1
law 22609
subst 22602 22603 0 22608 22610
intro 22611
gen 22612
mp 22594 22600 22613
mp 50 22590 22614
intro 22615
= 113 25
imp 22617 20087
= 128 8
= 127 5
imp 22619 22620
all 22621
spec 40 17 3791
spec 22622 5 22623
spec 22618 1 22624
= 135 1
= 21377 1
spec 14 5 18738
subst 22627 13 8 22628 3791
subst 22626 42 8 22629 21420
mp 36 22625 22630
intro 22631
gen 22632
gen 22633
gen 22634
mp 47 22616 22635
intro 22636
+ 17 193
= 22638 21284
imp 22639 37
imp 38 22640
all 22641
= 18684 18744
imp 22643 104
ind 38
subst 22157 18744 1 18748 3791
subst 19929 18684 1 22646 21305
intro 22647
mp 22644 22645 22648
= 21372 9
inj 25 8
law 22651
+ 112 6
= 22653 1
subst 22654 21284 9 22405 3791
= 1 22653
addS 17 1
law 22657
refl 22638
law 22659
subst 22656 22638 21372 22658 22660
subst 21375 22638 9 22655 22661
mp 22650 22652 22662
mp 36 3791 22663
intro 22664
intro 22665
gen 22666
mp 22642 22649 22667
gen 22668
gen 22669
mp 41 22637 22670
intro 22671
+ 112 18
= 22673 1
+ 867 5
= 22675 1
+ 21979 1
+ 17 112
+ 22678 1
+ 17 113
= 22679 22680
spec 21508 17 21509
spec 22681 1 22682
= 22675 13
spec 21388 5 21389
refl 19
law 22686
subst 22684 18 21979 22685 22687
subst 22676 22677 31 22683 22688
= 1 22675
+ 867 1
+ 112 25
= 22691 22692
= 18622 21999
all 22694
spec 23 17 3791
spec 22695 5 22696
spec 22693 1 22697
subst 22690 19 20 22698 22687
subst 22674 19 31 22689 22699
gen 22700
gen 22701
gen 22702
mp 35 22672 22703
intro 22704
+ 17 13
+ 135 17
= 1 22707
spec 22695 1 22696
spec 21507 5 22709
refl 26
law 22711
subst 22708 26 22706 22710 22712
= 22673 113
refl 20
law 22715
subst 22714 8 13 21314 22716
subst 22674 22706 26 22713 22717
subst 22676 20 26 22718 22698
gen 22719
gen 22720
gen 22721
mp 30 22705 22722
intro 22723
+ 18 193
+ 17 21284
= 22725 22726
imp 21 22727
all 22728
+ 8 0
+ 5 18744
= 22730 22731
ind 21
+ 18 0
= 22734 1
= 18 25
= 1 18684
refl 18744
law 22738
subst 22737 18744 1 18748 22739
refl 8
law 22741
subst 22736 1 18744 22740 22742
add0 8
law 22744
subst 22735 8 22731 22743 22745
mp 22732 22733 22746
+ 867 6
= 22748 1
s 19
s 22675
= 22751 1
s 20
s 22673
= 22754 1
+ 17 9
+ 112 22355
= 22757 113
= 1 21298
subst 22759 21284 9 22405 21345
refl 22756
law 22761
subst 22758 9 21284 22760 22762
= 1 22757
addS 17 8
law 22765
subst 22764 22756 22753 22766 22762
subst 22755 22756 22726 22763 22767
= 22751 193
refl 22750
law 22770
subst 22769 19 20 3791 22771
subst 22752 22753 22726 22768 22772
addS 18 1
law 22774
subst 22749 22750 22726 22773 22775
intro 22776
gen 22777
mp 22729 22747 22778
gen 22779
gen 22780
mp 24 22724 22781
intro 22782
+ 193 5
= 21284 22784
imp 14 22785
all 22786
= 18744 2
ind 14
+ 0 5
= 1 22790
refl 2
law 22792
subst 22791 2 1 22177 22793
subst 22155 1 2 22794 18748
mp 22788 22789 22795
= 22355 1
s 13
+ 6 17
= 1 22799
spec 11 1 3791
spec 10 5 22801
refl 22784
law 22803
subst 22800 22784 22798 22802 22804
= 22355 193
refl 9
law 22807
subst 22806 8 13 3791 22808
subst 22797 22798 22784 22805 22809
subst 21299 9 22784 22810 22405
intro 22811
gen 22812
mp 22787 22796 22813
gen 22814
mp 16 22783 22815
intro 22816
+ 6 193
s 21284
= 22818 22819
imp 10 22820
all 22821
+ 193 0
= 22823 18745
ind 10
+ 6 0
= 22826 1
subst 21235 1 18744 22740 21260
add0 193
law 22829
subst 22827 193 18745 22828 22830
mp 22824 22825 22831
+ 168 6
= 22833 1
s 7
s 21300
= 22836 1
s 9
s 22355
= 22839 193
refl 22838
law 22841
subst 22840 9 21284 22760 22842
= 22836 193
refl 22835
law 22845
subst 22844 7 9 3791 22846
subst 22837 22838 22819 22843 22847
addS 6 1
law 22849
subst 22834 22835 22819 22848 22850
intro 22851
gen 22852
mp 22822 22832 22853
gen 22854
mp 12 22817 22855
intro 22856
+ 0 193
= 22858 193
imp 3 22859
all 22860
+ 0 0
= 22862 0
ind 3
add0 0
law 22865
mp 22863 22864 22866
+ 0 6
= 22868 1
s 2
s 22790
= 22871 193
refl 22870
law 22873
subst 22872 2 1 3791 22874
addS 0 1
law 22876
subst 22869 22870 193 22875 22877
intro 22878
gen 22879
mp 22861 22867 22880
mp 4 22857 22881"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
