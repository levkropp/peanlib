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
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n10
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
* 8 0
s 19
= 18 20
imp 21 13
all 22
imp 23 13
v n4
* 2 20
+ 26 1
= 25 27
imp 28 13
all 29
imp 30 13
imp 31 13
imp 24 32
imp 33 13
z
s 35
s 36
+ 37 2
* 36 1
s 39
= 38 40
imp 41 13
all 42
imp 43 13
* 2 40
+ 45 36
= 7 46
imp 47 13
all 48
imp 49 13
imp 50 13
imp 44 51
imp 52 13
v n8
= 9 54
imp 55 13
all 56
imp 57 13
v n17
* 1 59
s 60
+ 61 2
s 8
* 63 0
s 64
= 62 65
imp 66 13
all 67
imp 68 13
* 2 65
+ 70 60
= 25 71
imp 72 13
all 73
imp 74 13
imp 75 13
imp 69 76
imp 77 13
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
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 25
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 82 102
imp 103 13
imp 104 13
imp 53 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 36 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 36
imp 122 13
all 123
imp 124 13
= 2 35
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 36 35
* 131 131
+ 132 36
+ 35 133
* 134 134
+ 135 35
+ 0 136
* 137 137
+ 138 0
+ 36 139
* 140 140
+ 141 36
+ 2 142
* 143 143
+ 144 2
= 7 145
imp 146 13
imp 130 147
imp 148 13
imp 149 13
imp 113 150
imp 151 13
imp 152 13
all 153
imp 154 13
imp 155 13
all 156
imp 157 13
imp 34 158
imp 16 159
all 160
all 161
imp 162 13
imp 6 163
imp 164 13
imp 165 13
all 166
imp 167 13
imp 168 13
all 169
imp 170 13
* 36 0
s 172
= 9 173
imp 174 13
all 175
imp 176 13
* 2 173
+ 178 7
= 25 179
imp 180 13
all 181
imp 182 13
imp 183 13
imp 177 184
imp 185 13
s 0
+ 187 2
= 188 54
imp 189 13
all 190
imp 191 13
* 187 85
s 193
= 9 194
imp 195 13
all 196
imp 197 13
v n7
* 2 194
+ 200 7
= 199 201
imp 202 13
all 203
imp 204 13
imp 205 13
imp 198 206
imp 207 13
s 187
* 209 85
s 210
= 18 211
imp 212 13
all 213
imp 214 13
* 2 211
+ 216 1
= 199 217
imp 218 13
all 219
imp 220 13
imp 221 13
imp 215 222
imp 223 13
v n5
+ 0 7
* 226 226
+ 227 0
= 225 228
= 25 5
v n15
s 231
= 9 232
imp 233 13
all 234
imp 235 13
v n9
s 237
= 38 238
imp 239 13
all 240
imp 241 13
* 1 2
= 243 11
imp 244 13
all 245
imp 246 13
= 2 36
imp 248 13
= 2 238
imp 249 250
imp 247 251
all 252
imp 253 13
imp 242 254
imp 255 13
* 238 2
= 257 231
imp 258 13
all 259
imp 260 13
= 257 7
imp 262 13
all 263
imp 264 13
imp 265 13
imp 261 266
imp 267 13
imp 268 13
imp 256 269
imp 270 13
v n21
s 272
v n12
* 273 274
v n14
= 275 276
v n11
+ 54 199
* 279 279
+ 280 54
+ 237 281
* 282 282
+ 283 237
+ 10 284
* 285 285
+ 286 10
+ 278 287
* 288 288
+ 289 278
+ 274 290
* 291 291
+ 292 274
s 293
+ 294 2
v n18
* 232 296
s 297
= 295 298
imp 299 13
all 300
imp 301 13
v n19
* 2 298
+ 304 293
= 303 305
imp 306 13
all 307
imp 308 13
imp 309 13
imp 302 310
imp 311 13
+ 7 1
* 313 313
+ 314 7
+ 0 315
* 316 316
+ 317 0
+ 25 318
* 319 319
+ 320 25
+ 225 321
* 322 322
+ 323 225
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
imp 334 13
all 335
imp 336 13
* 2 333
+ 338 327
= 303 339
imp 340 13
all 341
imp 342 13
imp 343 13
imp 337 344
imp 345 13
* 278 25
* 10 225
+ 237 7
+ 54 0
+ 199 2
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
imp 368 13
imp 346 369
imp 370 13
imp 371 13
imp 312 372
imp 373 13
imp 374 13
imp 277 375
imp 376 13
imp 377 13
all 378
imp 379 13
imp 380 13
all 381
imp 382 13
imp 383 13
all 384
imp 385 13
imp 386 13
all 387
imp 388 13
imp 389 13
all 390
imp 391 13
imp 392 13
all 393
imp 394 13
imp 395 13
all 396
imp 397 13
imp 398 13
all 399
imp 400 13
imp 401 13
all 402
imp 403 13
imp 404 13
all 405
imp 406 13
imp 407 13
all 408
imp 409 13
imp 410 13
all 411
imp 412 13
imp 413 13
all 414
imp 415 13
imp 271 416
imp 271 13
* 8 225
s 419
= 18 420
imp 421 13
all 422
imp 423 13
* 2 420
+ 425 1
= 85 426
imp 427 13
all 428
imp 429 13
imp 430 13
imp 424 431
imp 432 13
+ 7 5
* 434 434
+ 435 7
+ 0 436
* 437 437
+ 438 0
+ 25 439
* 440 440
+ 441 25
+ 225 442
* 443 443
+ 444 225
= 85 445
imp 446 13
all 447
imp 448 13
imp 449 13
all 450
imp 451 13
imp 452 13
all 453
imp 454 13
imp 455 13
all 456
imp 457 13
imp 458 13
all 459
imp 460 13
imp 461 13
all 462
imp 463 13
imp 464 13
imp 433 465
imp 466 13
imp 418 467
imp 468 13
imp 417 469
imp 470 13
imp 34 471
imp 236 472
all 473
all 474
imp 475 13
imp 230 476
imp 477 13
imp 478 13
imp 229 479
imp 480 13
imp 481 13
all 482
imp 483 13
imp 484 13
all 485
imp 486 13
imp 487 13
all 488
imp 489 13
imp 490 13
all 491
imp 492 13
imp 224 493
imp 208 494
imp 192 495
all 496
all 497
all 498
s 225
* 500 0
s 501
= 18 502
imp 503 13
all 504
imp 505 13
* 2 502
+ 507 1
= 25 508
imp 509 13
all 510
imp 511 13
imp 512 13
imp 506 513
imp 514 13
= 7 5
imp 34 464
imp 16 517
all 518
all 519
imp 520 13
imp 516 521
imp 522 13
imp 523 13
all 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
imp 515 530
imp 531 13
imp 532 13
imp 499 533
imp 534 13
imp 535 13
imp 186 536
imp 537 13
imp 538 13
imp 171 539
imp 540 13
= 38 199
imp 542 13
all 543
imp 544 13
s 54
+ 546 2
= 547 331
imp 548 13
all 549
imp 550 13
= 114 199
imp 552 13
all 553
imp 554 13
s 199
+ 556 2
s 276
= 557 558
imp 559 13
all 560
imp 561 13
s 315
+ 563 2
* 11 330
s 565
= 564 566
imp 567 13
all 568
imp 569 13
* 2 566
+ 571 315
= 276 572
imp 573 13
all 574
imp 575 13
imp 576 13
imp 570 577
imp 578 13
+ 25 0
* 580 580
+ 581 25
+ 225 582
* 583 583
+ 584 225
+ 85 585
* 586 586
+ 587 85
+ 199 588
* 589 589
+ 590 199
+ 54 591
* 592 592
+ 593 54
s 594
+ 595 2
* 238 1
s 597
= 596 598
imp 599 13
all 600
imp 601 13
* 2 598
+ 603 594
= 7 604
imp 605 13
all 606
imp 607 13
imp 608 13
imp 602 609
imp 610 13
imp 611 13
imp 579 612
imp 613 13
imp 614 13
all 615
imp 616 13
imp 617 13
all 618
imp 619 13
= 114 85
imp 621 13
all 622
imp 623 13
= 114 225
imp 625 13
all 626
imp 627 13
= 9 274
imp 629 13
all 630
imp 631 13
v n23
* 1 633
s 634
+ 635 2
= 636 65
imp 637 13
all 638
imp 639 13
+ 70 634
= 25 641
imp 642 13
all 643
imp 644 13
imp 645 13
imp 640 646
imp 647 13
imp 34 648
imp 632 649
all 650
all 651
+ 86 2
* 11 1
s 654
= 653 655
imp 656 13
all 657
imp 658 13
* 2 655
+ 660 85
= 7 661
imp 662 13
all 663
imp 664 13
imp 665 13
imp 659 666
imp 667 13
imp 668 13
imp 652 669
imp 670 13
imp 671 13
imp 53 672
imp 673 13
imp 674 13
all 675
imp 676 13
imp 677 13
all 678
imp 679 13
= 9 278
imp 681 13
all 682
imp 683 13
imp 684 649
all 685
all 686
+ 500 2
= 688 598
imp 689 13
all 690
imp 691 13
+ 603 225
= 7 693
imp 694 13
all 695
imp 696 13
imp 697 13
imp 692 698
imp 699 13
imp 700 13
imp 687 701
imp 702 13
imp 703 13
imp 53 704
imp 705 13
imp 706 13
all 707
imp 708 13
imp 709 13
all 710
imp 711 13
= 9 10
imp 713 13
all 714
imp 715 13
* 1 37
s 717
+ 718 2
= 719 65
imp 720 13
all 721
imp 722 13
+ 70 717
= 25 724
imp 725 13
all 726
imp 727 13
imp 728 13
imp 723 729
imp 730 13
imp 34 731
imp 716 732
all 733
all 734
* 546 1
s 736
= 84 737
imp 738 13
all 739
imp 740 13
* 2 737
+ 742 25
= 7 743
imp 744 13
all 745
imp 746 13
imp 747 13
imp 741 748
imp 749 13
imp 750 13
imp 735 751
imp 752 13
imp 753 13
imp 53 754
imp 755 13
imp 756 13
all 757
imp 758 13
imp 759 13
all 760
imp 761 13
= 9 237
imp 763 13
all 764
imp 765 13
imp 766 732
all 767
all 768
* 556 1
s 770
= 188 771
imp 772 13
all 773
imp 774 13
* 2 771
+ 776 0
= 7 777
imp 778 13
all 779
imp 780 13
imp 781 13
imp 775 782
imp 783 13
imp 784 13
imp 769 785
imp 786 13
imp 787 13
imp 53 788
imp 789 13
imp 790 13
all 791
imp 792 13
imp 793 13
all 794
imp 795 13
+ 10 2
= 797 25
imp 798 13
all 799
imp 800 13
+ 25 2
* 10 7
= 802 803
imp 804 13
all 805
imp 806 13
+ 237 2
= 808 0
imp 809 13
all 810
imp 811 13
+ 0 2
* 237 1
= 813 814
imp 815 13
all 816
imp 817 13
imp 818 13
imp 812 819
imp 820 13
imp 821 13
imp 807 822
imp 823 13
imp 824 13
imp 801 825
imp 826 13
imp 796 827
imp 762 828
imp 712 829
imp 680 830
all 831
all 832
all 833
all 834
imp 835 13
imp 628 836
imp 837 13
imp 838 13
imp 624 839
imp 840 13
imp 620 841
imp 562 842
imp 555 843
imp 551 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
imp 545 853
imp 541 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
= 330 5
v n20
s 864
= 9 865
imp 866 13
all 867
imp 868 13
v n27
* 1 870
s 871
+ 872 2
= 873 65
imp 874 13
all 875
imp 876 13
+ 70 871
= 25 878
imp 879 13
all 880
imp 881 13
imp 882 13
imp 877 883
imp 884 13
imp 34 885
imp 58 886
all 887
all 888
imp 889 102
imp 890 13
imp 891 13
imp 53 892
imp 893 13
imp 894 13
all 895
imp 896 13
imp 897 13
all 898
imp 899 13
imp 900 150
imp 901 13
imp 902 13
all 903
imp 904 13
imp 905 13
all 906
imp 907 13
imp 34 908
imp 869 909
all 910
all 911
imp 912 13
imp 863 913
imp 914 13
imp 915 13
all 916
imp 917 13
imp 918 13
all 919
imp 920 13
s 274
+ 922 2
* 36 330
s 924
= 923 925
imp 926 13
all 927
imp 928 13
* 2 925
+ 930 274
= 276 931
imp 932 13
all 933
imp 934 13
imp 935 13
imp 929 936
imp 937 13
= 188 296
imp 939 13
all 940
imp 941 13
v n16
* 187 943
s 944
= 9 945
imp 946 13
all 947
imp 948 13
* 2 945
+ 950 7
= 59 951
imp 952 13
all 953
imp 954 13
imp 955 13
imp 949 956
imp 957 13
* 209 943
s 959
= 18 960
imp 961 13
all 962
imp 963 13
* 2 960
+ 965 1
= 59 966
imp 967 13
all 968
imp 969 13
imp 970 13
imp 964 971
imp 972 13
v n25
s 974
= 9 975
imp 976 13
all 977
imp 978 13
= 257 974
imp 980 13
all 981
imp 982 13
imp 983 266
imp 984 13
imp 985 13
imp 256 986
imp 987 13
imp 988 416
imp 988 13
imp 990 467
imp 991 13
imp 989 992
imp 993 13
imp 34 994
imp 979 995
all 996
all 997
imp 998 13
imp 230 999
imp 1000 13
imp 1001 13
imp 229 1002
imp 1003 13
imp 1004 13
all 1005
imp 1006 13
imp 1007 13
all 1008
imp 1009 13
imp 1010 13
all 1011
imp 1012 13
imp 1013 13
all 1014
imp 1015 13
imp 973 1016
imp 958 1017
imp 942 1018
all 1019
all 1020
all 1021
s 278
+ 1023 2
* 232 330
s 1025
= 1024 1026
imp 1027 13
all 1028
imp 1029 13
* 2 1026
+ 1031 278
= 276 1032
imp 1033 13
all 1034
imp 1035 13
imp 1036 13
imp 1030 1037
imp 1038 13
= 274 5
imp 869 517
all 1041
all 1042
imp 1043 13
imp 1040 1044
imp 1045 13
imp 1046 13
all 1047
imp 1048 13
imp 1049 13
all 1050
imp 1051 13
imp 1052 13
imp 1039 1053
imp 1054 13
imp 1055 13
imp 1022 1056
imp 1057 13
imp 1058 13
imp 938 1059
imp 1060 13
imp 1061 13
imp 921 1062
imp 1063 13
= 38 59
imp 1065 13
all 1066
imp 1067 13
+ 11 2
= 1069 232
imp 1070 13
all 1071
imp 1072 13
= 114 237
imp 1074 13
all 1075
imp 1076 13
+ 238 2
s 943
= 1078 1079
imp 1080 13
all 1081
imp 1082 13
= 3 278
imp 1084 13
all 1085
imp 1086 13
= 38 1
imp 1088 13
all 1089
imp 1090 13
= 243 7
imp 1092 13
all 1093
imp 1094 13
= 2 1
imp 249 1096
imp 1095 1097
all 1098
imp 1099 13
imp 1091 1100
imp 1101 13
= 243 59
imp 1103 13
all 1104
imp 1105 13
= 243 10
imp 1107 13
all 1108
imp 1109 13
imp 1106 1110
imp 1102 1111
imp 1087 1112
all 1113
* 922 231
s 1115
= 564 1116
imp 1117 13
all 1118
imp 1119 13
* 2 1116
+ 1121 315
= 943 1122
imp 1123 13
all 1124
imp 1125 13
imp 1126 13
imp 1120 1127
imp 1128 13
+ 85 225
* 1130 1130
+ 1131 85
+ 199 1132
* 1133 1133
+ 1134 199
+ 54 1135
* 1136 1136
+ 1137 54
+ 237 1138
* 1139 1139
+ 1140 237
+ 10 1141
* 1142 1142
+ 1143 10
s 1144
+ 1145 2
* 1023 1
s 1147
= 1146 1148
imp 1149 13
all 1150
imp 1151 13
* 2 1148
+ 1153 1144
= 7 1154
imp 1155 13
all 1156
imp 1157 13
imp 1158 13
imp 1152 1159
imp 1160 13
imp 1161 13
imp 1129 1162
imp 1163 13
imp 1164 13
all 1165
imp 1166 13
imp 1167 13
all 1168
imp 1169 13
= 9 276
imp 1171 13
all 1172
imp 1173 13
imp 1174 732
all 1175
all 1176
* 922 1
s 1178
= 84 1179
imp 1180 13
all 1181
imp 1182 13
* 2 1179
+ 1184 25
= 7 1185
imp 1186 13
all 1187
imp 1188 13
imp 1189 13
imp 1183 1190
imp 1191 13
imp 1192 13
imp 1177 1193
imp 1194 13
imp 1195 13
imp 53 1196
imp 1197 13
imp 1198 13
all 1199
imp 1200 13
imp 1201 13
all 1202
imp 1203 13
= 9 85
imp 1205 13
all 1206
imp 1207 13
imp 1208 732
all 1209
all 1210
* 83 1
s 1212
= 188 1213
imp 1214 13
all 1215
imp 1216 13
* 2 1213
+ 1218 0
= 7 1219
imp 1220 13
all 1221
imp 1222 13
imp 1223 13
imp 1217 1224
imp 1225 13
imp 1226 13
imp 1211 1227
imp 1228 13
imp 1229 13
imp 53 1230
imp 1231 13
imp 1232 13
all 1233
imp 1234 13
imp 1235 13
all 1236
imp 1237 13
= 18 59
imp 1239 13
all 1240
imp 1241 13
= 557 54
imp 1243 13
all 1244
imp 1245 13
imp 1242 1246
imp 1238 1247
imp 1204 1248
imp 1170 1249
imp 1114 1250
imp 1083 1251
imp 1077 1252
imp 1073 1253
imp 1068 1254
imp 1064 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
= 1 35
imp 1274 13
imp 126 13
= 38 0
imp 1277 13
all 1278
imp 1279 13
= 243 25
imp 1281 13
all 1282
imp 1283 13
= 2 0
imp 249 1285
imp 1284 1286
all 1287
imp 1288 13
imp 1280 1289
imp 1290 13
= 802 36
imp 1292 13
all 1293
imp 1294 13
= 7 35
imp 1295 1296
= 225 35
imp 1298 1296
* 1 237
s 1300
+ 1301 2
= 1302 65
imp 1303 13
all 1304
imp 1305 13
+ 70 1300
= 25 1307
imp 1308 13
all 1309
imp 1310 13
imp 1311 13
imp 1306 1312
imp 1313 13
imp 34 1314
imp 58 1315
all 1316
all 1317
= 188 88
imp 1319 13
all 1320
imp 1321 13
+ 93 0
= 7 1323
imp 1324 13
all 1325
imp 1326 13
imp 1327 13
imp 1322 1328
imp 1329 13
imp 1330 13
imp 1318 1331
imp 1332 13
imp 1333 13
imp 53 1334
imp 1335 13
imp 1336 13
all 1337
imp 1338 13
imp 1339 13
all 1340
imp 1341 13
* 2 1
= 1343 85
imp 1344 13
imp 1342 1345
imp 1346 13
imp 1347 13
all 1348
imp 1349 13
= 38 25
imp 1351 13
all 1352
imp 1353 13
imp 1298 13
* 25 2
= 1356 1
imp 1357 13
all 1358
imp 1359 13
imp 1360 13
imp 1355 1361
imp 1354 1362
imp 1363 13
imp 1350 1364
imp 1365 13
imp 1366 13
imp 1299 1367
imp 1368 13
imp 1369 13
imp 1297 1370
imp 1371 13
imp 1372 13
all 1373
imp 1374 13
imp 1291 1375
imp 1291 13
imp 1377 1274
imp 1378 13
imp 1376 1379
imp 1380 13
imp 1295 1274
= 25 35
imp 1383 1274
= 9 199
imp 1385 13
all 1386
imp 1387 13
imp 1388 1315
all 1389
all 1390
* 500 1
s 1392
= 188 1393
imp 1394 13
all 1395
imp 1396 13
* 2 1393
+ 1398 0
= 7 1399
imp 1400 13
all 1401
imp 1402 13
imp 1403 13
imp 1397 1404
imp 1405 13
imp 1406 13
imp 1391 1407
imp 1408 13
imp 1409 13
imp 53 1410
imp 1411 13
imp 1412 13
all 1413
imp 1414 13
imp 1415 13
all 1416
imp 1417 13
= 1343 225
imp 1419 13
imp 1418 1420
imp 1421 13
imp 1422 13
all 1423
imp 1424 13
imp 1383 13
imp 1426 1361
imp 1354 1427
imp 1428 13
imp 1425 1429
imp 1430 13
imp 1431 13
imp 1384 1432
imp 1433 13
imp 1434 13
imp 1382 1435
imp 1436 13
imp 1437 13
all 1438
imp 1439 13
imp 1291 1440
imp 1377 126
imp 1442 13
imp 1441 1443
imp 1444 13
= 1 2
imp 1445 1446
imp 1381 1447
imp 1291 1448
all 1449
all 1450
all 1451
imp 1452 1446
imp 1276 1453
imp 1275 1454
all 1455
all 1456
= 9 1023
imp 1458 13
all 1459
imp 1460 13
* 1 296
s 1462
+ 1463 2
= 1464 65
imp 1465 13
all 1466
imp 1467 13
+ 70 1462
= 25 1469
imp 1470 13
all 1471
imp 1472 13
imp 1473 13
imp 1468 1474
imp 1475 13
imp 34 1476
imp 58 1477
all 1478
all 1479
imp 1480 102
imp 1481 13
imp 1482 13
imp 53 1483
imp 1484 13
imp 1485 13
all 1486
imp 1487 13
imp 1488 13
all 1489
imp 1490 13
imp 1491 150
imp 1492 13
imp 1493 13
all 1494
imp 1495 13
imp 1496 13
all 1497
imp 1498 13
imp 34 1499
imp 1461 1500
all 1501
all 1502
imp 1503 13
imp 230 1504
imp 1505 13
imp 1506 13
all 1507
imp 1508 13
imp 1509 13
all 1510
imp 1511 13
* 36 25
s 1513
= 188 1514
imp 1515 13
all 1516
imp 1517 13
* 2 1514
+ 1519 0
= 225 1520
imp 1521 13
all 1522
imp 1523 13
imp 1524 13
imp 1518 1525
imp 1526 13
= 188 237
imp 1528 13
all 1529
imp 1530 13
* 187 199
s 1532
= 9 1533
imp 1534 13
all 1535
imp 1536 13
* 2 1533
+ 1538 7
= 54 1539
imp 1540 13
all 1541
imp 1542 13
imp 1543 13
imp 1537 1544
imp 1545 13
* 209 199
s 1547
= 18 1548
imp 1549 13
all 1550
imp 1551 13
* 2 1548
+ 1553 1
= 54 1554
imp 1555 13
all 1556
imp 1557 13
imp 1558 13
imp 1552 1559
imp 1560 13
= 9 1079
imp 1562 13
all 1563
imp 1564 13
= 257 943
imp 1566 13
all 1567
imp 1568 13
imp 1569 266
imp 1570 13
imp 1571 13
imp 256 1572
imp 1573 13
imp 1574 416
imp 1574 13
imp 1576 467
imp 1577 13
imp 1575 1578
imp 1579 13
imp 34 1580
imp 1565 1581
all 1582
all 1583
imp 1584 13
imp 230 1585
imp 1586 13
imp 1587 13
imp 229 1588
imp 1589 13
imp 1590 13
all 1591
imp 1592 13
imp 1593 13
all 1594
imp 1595 13
imp 1596 13
all 1597
imp 1598 13
imp 1599 13
all 1600
imp 1601 13
imp 1561 1602
imp 1546 1603
imp 1531 1604
all 1605
all 1606
all 1607
* 86 25
s 1609
= 9 1610
imp 1611 13
all 1612
imp 1613 13
* 2 1610
+ 1615 7
= 225 1616
imp 1617 13
all 1618
imp 1619 13
imp 1620 13
imp 1614 1621
imp 1622 13
imp 1461 517
all 1624
all 1625
imp 1626 13
imp 6 1627
imp 1628 13
imp 1629 13
all 1630
imp 1631 13
imp 1632 13
all 1633
imp 1634 13
imp 1635 13
imp 1623 1636
imp 1637 13
imp 1638 13
imp 1608 1639
imp 1640 13
imp 1641 13
imp 1527 1642
imp 1643 13
imp 1644 13
imp 1512 1645
imp 1646 13
= 38 54
imp 1648 13
all 1649
imp 1650 13
= 547 558
imp 1652 13
all 1653
imp 1654 13
= 557 232
imp 1656 13
all 1657
imp 1658 13
* 11 276
s 1660
= 564 1661
imp 1662 13
all 1663
imp 1664 13
* 2 1661
+ 1666 315
= 231 1667
imp 1668 13
all 1669
imp 1670 13
imp 1671 13
imp 1665 1672
imp 1673 13
imp 1674 612
imp 1675 13
imp 1676 13
all 1677
imp 1678 13
imp 1679 13
all 1680
imp 1681 13
* 237 2
= 1683 85
imp 1684 13
all 1685
imp 1686 13
* 1 272
s 1688
+ 1689 2
= 1690 65
imp 1691 13
all 1692
imp 1693 13
+ 70 1688
= 25 1695
imp 1696 13
all 1697
imp 1698 13
imp 1699 13
imp 1694 1700
imp 1701 13
imp 34 1702
imp 632 1703
all 1704
all 1705
= 188 655
imp 1707 13
all 1708
imp 1709 13
+ 660 0
= 7 1711
imp 1712 13
all 1713
imp 1714 13
imp 1715 13
imp 1710 1716
imp 1717 13
imp 1718 13
imp 1706 1719
imp 1720 13
imp 1721 13
imp 53 1722
imp 1723 13
imp 1724 13
all 1725
imp 1726 13
imp 1727 13
all 1728
imp 1729 13
* 278 1
+ 7 1731
* 278 2
+ 36 1733
= 1732 1734
imp 1735 13
all 1736
imp 1737 13
imp 1738 13
all 1739
imp 1740 13
imp 1741 13
imp 1730 1742
imp 1743 13
imp 1744 13
all 1745
imp 1746 13
imp 1687 1747
= 1683 225
imp 1749 13
all 1750
imp 1751 13
imp 1752 1747
imp 1753 13
imp 1748 1754
imp 1755 13
imp 1682 1756
imp 1659 1757
imp 555 1758
imp 1655 1759
all 1760
all 1761
all 1762
all 1763
all 1764
all 1765
all 1766
all 1767
imp 1102 1768
imp 1651 1769
imp 1647 1770
all 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
= 85 5
= 9 331
imp 1781 13
all 1782
imp 1783 13
* 1 864
s 1785
+ 1786 2
= 1787 65
imp 1788 13
all 1789
imp 1790 13
+ 70 1785
= 25 1792
imp 1793 13
all 1794
imp 1795 13
imp 1796 13
imp 1791 1797
imp 1798 13
imp 34 1799
imp 58 1800
all 1801
all 1802
imp 1803 102
imp 1804 13
imp 1805 13
imp 53 1806
imp 1807 13
imp 1808 13
all 1809
imp 1810 13
imp 1811 13
all 1812
imp 1813 13
imp 1814 150
imp 1815 13
imp 1816 13
all 1817
imp 1818 13
imp 1819 13
all 1820
imp 1821 13
imp 34 1822
imp 1784 1823
all 1824
all 1825
imp 1826 13
imp 1780 1827
imp 1828 13
imp 1829 13
all 1830
imp 1831 13
imp 1832 13
all 1833
imp 1834 13
* 36 85
s 1836
= 688 1837
imp 1838 13
all 1839
imp 1840 13
* 2 1837
+ 1842 225
= 199 1843
imp 1844 13
all 1845
imp 1846 13
imp 1847 13
imp 1841 1848
imp 1849 13
= 188 278
imp 1851 13
all 1852
imp 1853 13
* 187 237
s 1855
= 9 1856
imp 1857 13
all 1858
imp 1859 13
* 2 1856
+ 1861 7
= 10 1862
imp 1863 13
all 1864
imp 1865 13
imp 1866 13
imp 1860 1867
imp 1868 13
* 209 237
s 1870
= 18 1871
imp 1872 13
all 1873
imp 1874 13
* 2 1871
+ 1876 1
= 10 1877
imp 1878 13
all 1879
imp 1880 13
imp 1881 13
imp 1875 1882
imp 1883 13
s 296
= 9 1885
imp 1886 13
all 1887
imp 1888 13
= 257 296
imp 1890 13
all 1891
imp 1892 13
imp 1893 266
imp 1894 13
imp 1895 13
imp 256 1896
imp 1897 13
imp 1898 416
imp 1898 13
imp 1900 467
imp 1901 13
imp 1899 1902
imp 1903 13
imp 34 1904
imp 1889 1905
all 1906
all 1907
imp 1908 13
imp 230 1909
imp 1910 13
imp 1911 13
imp 229 1912
imp 1913 13
imp 1914 13
all 1915
imp 1916 13
imp 1917 13
all 1918
imp 1919 13
imp 1920 13
all 1921
imp 1922 13
imp 1923 13
all 1924
imp 1925 13
imp 1884 1926
imp 1869 1927
imp 1854 1928
all 1929
all 1930
all 1931
* 546 85
s 1933
= 84 1934
imp 1935 13
all 1936
imp 1937 13
* 2 1934
+ 1939 25
= 199 1940
imp 1941 13
all 1942
imp 1943 13
imp 1944 13
imp 1938 1945
imp 1946 13
= 225 5
imp 1784 517
all 1949
all 1950
imp 1951 13
imp 1948 1952
imp 1953 13
imp 1954 13
all 1955
imp 1956 13
imp 1957 13
all 1958
imp 1959 13
imp 1960 13
imp 1947 1961
imp 1962 13
imp 1963 13
imp 1932 1964
imp 1965 13
imp 1966 13
imp 1850 1967
imp 1968 13
imp 1969 13
imp 1835 1970
imp 1971 13
= 38 10
imp 1973 13
all 1974
imp 1975 13
* 1 231
s 1977
+ 1978 2
= 1979 65
imp 1980 13
all 1981
imp 1982 13
+ 70 1977
= 25 1984
imp 1985 13
all 1986
imp 1987 13
imp 1988 13
imp 1983 1989
imp 1990 13
imp 34 1991
imp 1388 1992
all 1993
all 1994
imp 1995 1407
imp 1996 13
imp 1997 13
imp 53 1998
imp 1999 13
imp 2000 13
all 2001
imp 2002 13
imp 2003 13
all 2004
imp 2005 13
* 225 1
+ 7 2007
* 225 2
+ 36 2009
= 2008 2010
imp 2011 13
all 2012
imp 2013 13
imp 2014 13
all 2015
imp 2016 13
imp 2017 13
imp 2006 2018
imp 2019 13
imp 2020 13
all 2021
imp 2022 13
imp 119 13
all 2024
imp 2025 13
= 18 0
imp 2027 13
all 2028
imp 2029 13
* 1 943
s 2031
+ 2032 2
= 2033 65
imp 2034 13
all 2035
imp 2036 13
+ 70 2031
= 25 2038
imp 2039 13
all 2040
imp 2041 13
imp 2042 13
imp 2037 2043
imp 2044 13
imp 34 2045
imp 1208 2046
all 2047
all 2048
imp 2049 1227
imp 2050 13
imp 2051 13
imp 53 2052
imp 2053 13
imp 2054 13
all 2055
imp 2056 13
imp 2057 13
all 2058
imp 2059 13
* 85 1
+ 7 2061
* 85 2
+ 36 2063
= 2062 2064
imp 2065 13
all 2066
imp 2067 13
imp 2068 13
all 2069
imp 2070 13
imp 2071 13
imp 2060 2072
imp 2073 13
imp 2074 13
all 2075
imp 2076 13
imp 2077 13
imp 2030 2078
imp 2026 2079
all 2080
= 243 237
imp 2082 13
all 2083
imp 2084 13
* 0 2
= 2086 1
imp 2087 13
all 2088
imp 2089 13
imp 2090 13
= 547 1079
imp 2092 13
all 2093
imp 2094 13
= 808 54
imp 2096 13
all 2097
imp 2098 13
s 59
= 557 2100
imp 2101 13
all 2102
imp 2103 13
= 3 237
imp 2105 13
all 2106
imp 2107 13
= 243 296
imp 2109 13
all 2110
imp 2111 13
= 243 54
imp 2113 13
all 2114
imp 2115 13
imp 2112 2116
imp 1102 2117
imp 2108 2118
all 2119
= 1683 199
imp 2121 13
all 2122
imp 2123 13
* 10 2
= 2125 199
imp 2126 13
all 2127
imp 2128 13
* 10 237
* 2130 2
= 2131 199
imp 2132 13
all 2133
imp 2134 13
imp 2129 2135
* 11 943
s 2137
= 564 2138
imp 2139 13
all 2140
imp 2141 13
* 2 2138
+ 2143 315
= 59 2144
imp 2145 13
all 2146
imp 2147 13
imp 2148 13
imp 2142 2149
imp 2150 13
imp 2151 612
imp 2152 13
imp 2153 13
all 2154
imp 2155 13
imp 2156 13
all 2157
imp 2158 13
+ 276 2
= 2160 36
imp 2161 13
all 2162
imp 2163 13
imp 2164 1296
= 54 35
imp 2166 1296
* 1 303
s 2168
+ 2169 2
= 2170 65
imp 2171 13
all 2172
imp 2173 13
+ 70 2168
= 25 2175
imp 2176 13
all 2177
imp 2178 13
imp 2179 13
imp 2174 2180
imp 2181 13
imp 34 2182
imp 58 2183
all 2184
all 2185
imp 2186 1331
imp 2187 13
imp 2188 13
imp 53 2189
imp 2190 13
imp 2191 13
all 2192
imp 2193 13
imp 2194 13
all 2195
imp 2196 13
= 1343 237
imp 2198 13
imp 2197 2199
imp 2200 13
imp 2201 13
all 2202
imp 2203 13
= 38 276
imp 2205 13
all 2206
imp 2207 13
imp 2166 13
* 276 2
= 2210 1
imp 2211 13
all 2212
imp 2213 13
imp 2214 13
imp 2209 2215
imp 2208 2216
imp 2217 13
imp 2204 2218
imp 2219 13
imp 2220 13
imp 2167 2221
imp 2222 13
imp 2223 13
imp 2165 2224
imp 2225 13
imp 2226 13
all 2227
imp 2228 13
imp 2164 1274
= 199 35
imp 2231 1274
imp 1388 2183
all 2233
all 2234
imp 2235 1407
imp 2236 13
imp 2237 13
imp 53 2238
imp 2239 13
imp 2240 13
all 2241
imp 2242 13
imp 2243 13
all 2244
imp 2245 13
= 1343 54
imp 2247 13
imp 2246 2248
imp 2249 13
imp 2250 13
all 2251
imp 2252 13
imp 2231 13
imp 2254 2215
imp 2208 2255
imp 2256 13
imp 2253 2257
imp 2258 13
imp 2259 13
imp 2232 2260
imp 2261 13
imp 2262 13
imp 2230 2263
imp 2264 13
imp 2265 13
all 2266
imp 2267 13
imp 2268 1446
imp 2229 2269
all 2270
all 2271
imp 2159 2272
imp 2136 2273
imp 2124 2274
imp 2120 2275
imp 2104 2276
imp 555 2277
imp 2099 2278
imp 2095 2279
all 2280
all 2281
all 2282
all 2283
all 2284
all 2285
all 2286
all 2287
imp 2091 2288
imp 2085 2289
imp 1102 2290
imp 2081 2291
imp 2023 2292
imp 118 2293
imp 1291 2294
imp 1976 2295
imp 1972 2296
all 2297
all 2298
all 2299
all 2300
all 2301
all 2302
all 2303
all 2304
all 2305
all 2306
* 1 199
s 2308
+ 2309 2
= 2310 65
imp 2311 13
all 2312
imp 2313 13
+ 70 2308
= 25 2315
imp 2316 13
all 2317
imp 2318 13
imp 2319 13
imp 2314 2320
imp 2321 13
imp 34 2322
imp 1208 2323
all 2324
all 2325
imp 2326 1227
imp 2327 13
imp 2328 13
imp 53 2329
imp 2330 13
imp 2331 13
all 2332
imp 2333 13
imp 2334 13
all 2335
imp 2336 13
imp 2337 2018
imp 2338 13
imp 2339 13
all 2340
imp 2341 13
= 2086 7
imp 2343 13
all 2344
imp 2345 13
imp 2346 13
imp 2342 2347
imp 2026 2348
imp 1291 2349
all 2350
all 2351
all 2352
+ 0 36
s 2354
+ 2355 2
= 2356 1213
imp 2357 13
all 2358
imp 2359 13
+ 1218 2354
= 7 2361
imp 2362 13
all 2363
imp 2364 13
imp 2365 13
imp 2360 2366
imp 2367 13
imp 2368 13
imp 2326 2369
imp 2370 13
imp 2371 13
imp 53 2372
imp 2373 13
imp 2374 13
all 2375
imp 2376 13
imp 2377 13
all 2378
imp 2379 13
* 1 54
s 2381
+ 2382 2
= 2383 65
imp 2384 13
all 2385
imp 2386 13
+ 70 2381
= 25 2388
imp 2389 13
all 2390
imp 2391 13
imp 2392 13
imp 2387 2393
imp 2394 13
imp 34 2395
imp 1388 2396
all 2397
all 2398
imp 2399 1407
imp 2400 13
imp 2401 13
imp 53 2402
imp 2403 13
imp 2404 13
all 2405
imp 2406 13
imp 2407 13
all 2408
imp 2409 13
imp 2410 2072
imp 2411 13
imp 2412 13
all 2413
imp 2414 13
imp 1360 2415
imp 2415 1360
imp 2417 13
imp 2416 2418
imp 2419 13
imp 2380 2420
all 2421
all 2422
all 2423
all 2424
s 303
= 9 2426
imp 2427 13
all 2428
imp 2429 13
v n26
* 1 2431
s 2432
+ 2433 2
= 2434 65
imp 2435 13
all 2436
imp 2437 13
+ 70 2432
= 25 2439
imp 2440 13
all 2441
imp 2442 13
imp 2443 13
imp 2438 2444
imp 2445 13
imp 34 2446
imp 58 2447
all 2448
all 2449
imp 2450 102
imp 2451 13
imp 2452 13
imp 53 2453
imp 2454 13
imp 2455 13
all 2456
imp 2457 13
imp 2458 13
all 2459
imp 2460 13
imp 2461 150
imp 2462 13
imp 2463 13
all 2464
imp 2465 13
imp 2466 13
all 2467
imp 2468 13
imp 34 2469
imp 2430 2470
all 2471
all 2472
imp 2473 13
imp 1040 2474
imp 2475 13
imp 2476 13
all 2477
imp 2478 13
imp 2479 13
all 2480
imp 2481 13
* 36 274
s 2483
= 1024 2484
imp 2485 13
all 2486
imp 2487 13
* 2 2484
+ 2489 278
= 330 2490
imp 2491 13
all 2492
imp 2493 13
imp 2494 13
imp 2488 2495
imp 2496 13
= 188 59
imp 2498 13
all 2499
imp 2500 13
* 187 231
s 2502
= 9 2503
imp 2504 13
all 2505
imp 2506 13
* 2 2503
+ 2508 7
= 943 2509
imp 2510 13
all 2511
imp 2512 13
imp 2513 13
imp 2507 2514
imp 2515 13
* 209 231
s 2517
= 18 2518
imp 2519 13
all 2520
imp 2521 13
* 2 2518
+ 2523 1
= 943 2524
imp 2525 13
all 2526
imp 2527 13
imp 2528 13
imp 2522 2529
imp 2530 13
v n24
s 2532
= 9 2533
imp 2534 13
all 2535
imp 2536 13
= 257 2532
imp 2538 13
all 2539
imp 2540 13
imp 2541 266
imp 2542 13
imp 2543 13
imp 256 2544
imp 2545 13
imp 2546 416
imp 2546 13
imp 2548 467
imp 2549 13
imp 2547 2550
imp 2551 13
imp 34 2552
imp 2537 2553
all 2554
all 2555
imp 2556 13
imp 230 2557
imp 2558 13
imp 2559 13
imp 229 2560
imp 2561 13
imp 2562 13
all 2563
imp 2564 13
imp 2565 13
all 2566
imp 2567 13
imp 2568 13
all 2569
imp 2570 13
imp 2571 13
all 2572
imp 2573 13
imp 2531 2574
imp 2516 2575
imp 2501 2576
all 2577
all 2578
all 2579
* 558 274
s 2581
= 1069 2582
imp 2583 13
all 2584
imp 2585 13
* 2 2582
+ 2587 10
= 330 2588
imp 2589 13
all 2590
imp 2591 13
imp 2592 13
imp 2586 2593
imp 2594 13
= 278 5
imp 2430 517
all 2597
all 2598
imp 2599 13
imp 2596 2600
imp 2601 13
imp 2602 13
all 2603
imp 2604 13
imp 2605 13
all 2606
imp 2607 13
imp 2608 13
imp 2595 2609
imp 2610 13
imp 2611 13
imp 2580 2612
imp 2613 13
imp 2614 13
imp 2497 2615
imp 2616 13
imp 2617 13
imp 2482 2618
imp 2619 13
= 38 943
imp 2621 13
all 2622
imp 2623 13
= 114 231
imp 2625 13
all 2626
imp 2627 13
+ 232 2
= 2629 558
imp 2630 13
all 2631
imp 2632 13
* 231 2
= 2634 943
imp 2635 13
all 2636
imp 2637 13
= 9 303
imp 2639 13
all 2640
imp 2641 13
imp 2642 732
all 2643
all 2644
* 2100 1
s 2646
= 1024 2647
imp 2648 13
all 2649
imp 2650 13
* 2 2647
+ 2652 278
= 7 2653
imp 2654 13
all 2655
imp 2656 13
imp 2657 13
imp 2651 2658
imp 2659 13
imp 2660 13
imp 2645 2661
imp 2662 13
imp 2663 13
imp 53 2664
imp 2665 13
imp 2666 13
all 2667
imp 2668 13
imp 2669 13
all 2670
imp 2671 13
= 9 330
imp 2673 13
all 2674
imp 2675 13
imp 2676 732
all 2677
all 2678
= 1069 1148
imp 2680 13
all 2681
imp 2682 13
+ 1153 10
= 7 2684
imp 2685 13
all 2686
imp 2687 13
imp 2688 13
imp 2683 2689
imp 2690 13
imp 2691 13
imp 2679 2692
imp 2693 13
imp 2694 13
imp 53 2695
imp 2696 13
imp 2697 13
all 2698
imp 2699 13
imp 2700 13
all 2701
imp 2702 13
= 547 943
imp 2704 13
all 2705
imp 2706 13
imp 2642 1800
all 2708
all 2709
+ 237 36
s 2711
+ 2712 2
= 2713 2647
imp 2714 13
all 2715
imp 2716 13
+ 2652 2711
= 7 2718
imp 2719 13
all 2720
imp 2721 13
imp 2722 13
imp 2717 2723
imp 2724 13
imp 2725 13
imp 2710 2726
imp 2727 13
imp 2728 13
imp 53 2729
imp 2730 13
imp 2731 13
all 2732
imp 2733 13
imp 2734 13
all 2735
imp 2736 13
* 2100 276
s 2738
= 564 2739
imp 2740 13
all 2741
imp 2742 13
* 2 2739
+ 2744 315
= 231 2745
imp 2746 13
all 2747
imp 2748 13
imp 2749 13
imp 2743 2750
imp 2751 13
= 596 2647
imp 2753 13
all 2754
imp 2755 13
+ 2652 594
= 7 2757
imp 2758 13
all 2759
imp 2760 13
imp 2761 13
imp 2756 2762
imp 2763 13
imp 2764 13
imp 2752 2765
imp 2766 13
imp 2767 13
all 2768
imp 2769 13
imp 2770 13
all 2771
imp 2772 13
= 9 272
imp 2774 13
all 2775
imp 2776 13
v n22
* 1 2778
s 2779
+ 2780 2
= 2781 65
imp 2782 13
all 2783
imp 2784 13
+ 70 2779
= 25 2786
imp 2787 13
all 2788
imp 2789 13
imp 2790 13
imp 2785 2791
imp 2792 13
imp 34 2793
imp 2777 2794
all 2795
all 2796
* 2426 1
s 2798
= 188 2799
imp 2800 13
all 2801
imp 2802 13
* 2 2799
+ 2804 0
= 7 2805
imp 2806 13
all 2807
imp 2808 13
imp 2809 13
imp 2803 2810
imp 2811 13
imp 2812 13
imp 2797 2813
imp 2814 13
imp 2815 13
imp 53 2816
imp 2817 13
imp 2818 13
all 2819
imp 2820 13
imp 2821 13
all 2822
imp 2823 13
* 0 1
+ 7 2825
+ 36 2086
= 2826 2827
imp 2828 13
all 2829
imp 2830 13
imp 2831 13
all 2832
imp 2833 13
imp 2834 13
imp 2824 2835
imp 2836 13
imp 2837 13
all 2838
imp 2839 13
imp 1208 649
all 2841
all 2842
imp 2843 1227
imp 2844 13
imp 2845 13
imp 53 2846
imp 2847 13
imp 2848 13
all 2849
imp 2850 13
imp 2851 13
all 2852
imp 2853 13
* 25 1
+ 7 2855
+ 36 1356
= 2856 2857
imp 2858 13
all 2859
imp 2860 13
imp 2861 13
all 2862
imp 2863 13
imp 2864 13
imp 2854 2865
imp 2866 13
imp 2867 13
all 2868
imp 2869 13
imp 2870 13
imp 1242 2871
imp 2026 2872
all 2873
= 3 54
imp 2875 13
all 2876
imp 2877 13
imp 2878 13
imp 2874 2879
imp 2880 13
imp 2881 13
imp 2840 2882
imp 2883 13
imp 2884 13
imp 1102 2885
imp 2886 13
imp 2887 13
all 2888
imp 2889 13
imp 2773 2890
imp 555 2891
imp 2737 2892
imp 2707 2893
imp 2703 2894
imp 2672 2895
imp 2638 2896
imp 2633 2897
imp 2628 2898
imp 2624 2899
imp 2620 2900
all 2901
all 2902
all 2903
all 2904
all 2905
all 2906
all 2907
all 2908
all 2909
all 2910
all 2911
all 2912
all 2913
all 2914
all 2915
all 2916
imp 2425 2917
imp 2353 2918
imp 2307 2919
imp 1779 2920
imp 1457 2921
imp 1273 2922
imp 862 2923"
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
= 59 0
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
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
= 7 17
imp 241 89
all 242
imp 243 89
imp 210 244
all 245
all 246
s 137
+ 248 1
v n5
s 250
= 249 251
imp 252 89
all 253
imp 254 89
* 248 5
+ 256 122
= 257 250
* 248 1
+ 259 17
= 260 250
imp 261 214
imp 258 262
imp 255 263
all 264
all 265
all 266
all 267
all 268
all 269
s 122
= 179 271
imp 272 89
all 273
imp 274 89
* 271 1
+ 276 17
= 277 137
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
= 7 271
imp 285 89
all 286
imp 287 89
+ 276 5
= 289 137
imp 290 89
all 291
imp 292 89
imp 293 89
imp 288 294
imp 295 89
imp 296 114
imp 284 297
all 298
all 299
all 300
all 301
* 178 122
s 303
= 7 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 5
= 137 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
* 304 1
+ 318 5
= 319 137
imp 320 89
all 321
imp 322 89
imp 323 89
imp 308 324
imp 325 89
imp 317 326
all 327
all 328
all 329
all 330
* 271 137
s 332
= 179 333
imp 334 89
all 335
imp 336 89
* 1 333
+ 338 17
= 250 339
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
= 7 333
imp 347 89
all 348
imp 349 89
+ 338 5
= 250 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 350 356
imp 357 89
imp 358 114
imp 346 359
all 360
all 361
all 362
all 363
all 364
s 51
+ 366 1
* 51 5
s 368
= 367 369
imp 370 89
all 371
imp 372 89
* 1 369
+ 374 51
= 17 375
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
= 179 0
imp 383 89
all 384
imp 385 89
v n6
* 5 387
s 388
+ 389 1
s 178
* 391 122
s 392
= 390 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 388
= 137 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
imp 317 406
imp 386 407
all 408
all 409
+ 271 1
= 411 369
imp 412 89
all 413
imp 414 89
+ 374 122
= 17 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 415 421
imp 422 89
imp 423 89
imp 410 424
imp 425 89
imp 426 89
imp 382 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 89
all 433
imp 434 89
= 1 51
imp 435 436
all 437
all 438
+ 51 1
= 440 6
imp 441 89
all 442
imp 443 89
all 444
= 289 17
imp 446 89
all 447
imp 448 89
imp 449 89
imp 288 450
imp 451 89
imp 452 89
all 453
imp 454 89
all 455
all 456
imp 326 317
all 458
all 459
all 460
all 461
imp 317 89
all 463
imp 464 89
all 465
all 466
all 467
s 387
= 179 469
imp 470 89
all 471
imp 472 89
v n7
* 5 474
s 475
+ 476 1
= 477 393
imp 478 89
all 479
imp 480 89
+ 398 475
= 137 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 481 487
imp 488 89
imp 317 489
imp 473 490
all 491
all 492
s 248
* 494 5
s 495
= 411 496
imp 497 89
all 498
imp 499 89
* 1 496
+ 501 122
= 17 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 500 507
imp 508 89
imp 509 89
imp 493 510
imp 511 89
imp 512 89
imp 382 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
= 179 474
imp 522 89
all 523
imp 524 89
v n8
* 5 526
s 527
+ 528 1
= 529 393
imp 530 89
all 531
imp 532 89
+ 398 527
= 137 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 533 539
imp 540 89
imp 317 541
imp 525 542
all 543
all 544
* 251 5
s 546
= 411 547
imp 548 89
all 549
imp 550 89
* 1 547
+ 552 122
= 17 553
imp 554 89
all 555
imp 556 89
imp 557 89
imp 551 558
imp 559 89
imp 560 89
imp 545 561
imp 562 89
imp 563 89
imp 382 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 569 89
all 570
imp 571 89
* 1 122
= 5 573
imp 574 89
imp 572 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 521 580
all 581
all 582
all 583
= 249 547
imp 585 89
all 586
imp 587 89
+ 552 137
= 17 589
imp 590 89
all 591
imp 592 89
imp 593 89
imp 588 594
imp 595 89
imp 596 89
imp 545 597
imp 598 89
imp 599 89
imp 382 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 572 114
imp 608 609
all 610
all 611
all 612
all 613
* 5 250
s 615
+ 616 1
= 617 393
imp 618 89
all 619
imp 620 89
+ 398 615
= 137 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 317 629
imp 386 630
all 631
all 632
imp 382 89
imp 633 634
imp 635 89
imp 636 89
imp 382 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 642 89
all 643
imp 644 89
all 645
= 440 17
imp 647 89
all 648
imp 649 89
= 440 5
imp 651 89
all 652
imp 653 89
= 440 69
imp 655 89
all 656
imp 657 89
imp 654 658
imp 650 659
all 660
all 661
* 122 1
= 663 17
imp 664 89
all 665
imp 666 89
= 663 69
imp 668 89
all 669
imp 670 89
imp 667 671
all 672
all 673
all 674
imp 183 118
all 676
all 677
= 25 69
imp 679 89
all 680
imp 681 89
imp 654 682
all 683
all 684
= 8 122
imp 686 89
all 687
imp 688 89
= 59 17
imp 690 89
all 691
imp 692 89
imp 689 693
imp 654 694
all 695
imp 131 89
imp 696 697
imp 698 89
imp 699 89
imp 654 700
imp 701 89
imp 702 89
all 703
imp 704 89
all 705
all 706
imp 654 207
all 708
* 5 5
* 5 710
s 711
= 58 712
imp 713 89
all 714
imp 715 89
imp 654 716
all 717
* 122 17
* 719 59
* 158 70
= 720 721
all 722
all 723
all 724
all 725
= 440 137
imp 727 89
all 728
imp 729 89
= 8 137
imp 731 89
all 732
imp 733 89
= 59 250
imp 735 89
all 736
imp 737 89
imp 734 738
imp 654 739
all 740
= 25 122
imp 742 89
all 743
imp 744 89
* 178 250
s 746
* 747 5
* 271 250
s 749
* 750 1
s 751
= 748 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 244 759
imp 745 760
imp 741 761
imp 730 762
all 763
all 764
all 765
all 766
s 70
* 5 768
+ 769 1
* 17 770
s 771
s 69
* 773 768
= 772 774
all 775
all 776
all 777
= 59 122
imp 779 89
all 780
imp 781 89
imp 214 782
imp 654 783
all 784
= 7 122
imp 786 89
all 787
imp 788 89
* 6 137
s 790
* 791 1
* 333 17
s 793
= 792 794
imp 795 89
all 796
imp 797 89
imp 789 798
all 799
imp 800 89
all 801
imp 802 89
imp 785 803
imp 650 804
all 805
all 806
s 276
+ 719 5
* 808 809
+ 17 810
* 1 809
+ 812 17
* 813 271
+ 814 5
= 811 815
all 816
all 817
all 818
all 819
* 333 1
= 821 5
imp 822 89
all 823
imp 824 89
+ 250 5
= 826 339
imp 827 89
all 828
imp 829 89
imp 830 89
imp 337 831
imp 832 89
imp 825 833
imp 346 834
all 835
all 836
all 837
all 838
all 839
= 440 122
imp 841 89
all 842
imp 843 89
= 59 137
imp 845 89
all 846
imp 847 89
imp 689 848
imp 654 849
all 850
= 5 339
imp 852 89
all 853
imp 854 89
imp 855 89
imp 337 856
imp 857 89
= 179 250
imp 859 89
all 860
imp 861 89
* 178 387
s 863
= 7 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 5
= 474 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
= 122 870
imp 878 89
all 879
imp 880 89
imp 881 89
imp 868 882
imp 883 89
imp 877 884
imp 862 885
all 886
all 887
imp 888 89
imp 858 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 689 894
imp 851 895
imp 844 896
all 897
all 898
all 899
all 900
imp 317 734
all 902
all 903
all 904
all 905
= 138 5
imp 907 89
all 908
imp 909 89
* 178 137
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 122 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 877 925
imp 862 926
all 927
all 928
imp 929 89
all 930
imp 931 89
imp 910 932
imp 696 933
imp 654 934
all 935
all 936
all 937
all 938
s 256
= 411 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 122
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
= 179 387
imp 954 89
all 955
imp 956 89
* 178 474
s 958
= 7 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 5
= 526 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
imp 972 317
imp 957 973
all 974
all 975
imp 976 89
imp 953 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
all 985
all 986
all 987
all 988
* 178 526
s 990
= 7 991
imp 992 89
all 993
imp 994 89
v n9
* 1 991
+ 997 5
= 996 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 995 1003
imp 1004 89
imp 1005 877
imp 862 1006
all 1007
all 1008
= 179 122
imp 1010 89
all 1011
imp 1012 89
= 250 918
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 916 1018
imp 1019 89
imp 1020 877
imp 1013 1021
imp 1009 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 957 490
all 1031
all 1032
imp 953 89
imp 1033 1034
imp 1035 89
imp 1036 89
imp 382 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
* 122 250
s 1046
+ 1047 1
= 1048 496
imp 1049 89
all 1050
imp 1051 89
+ 501 1046
= 17 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1052 1058
imp 1059 89
imp 1060 89
imp 493 1061
imp 1062 89
imp 1063 89
imp 382 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1045 1072
all 1073
all 1074
all 1075
imp 1045 89
all 1077
imp 1078 89
all 1079
all 1080
= 70 5
imp 1082 89
all 1083
imp 1084 89
= 663 5
imp 1086 89
all 1087
imp 1088 89
imp 1085 1089
imp 667 1090
all 1091
all 1092
all 1093
* 5 996
s 1095
+ 1096 1
= 1097 393
imp 1098 89
all 1099
imp 1100 89
+ 398 1095
= 137 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 317 1109
imp 957 1110
all 1111
all 1112
imp 1113 1034
imp 1114 89
imp 1115 89
imp 382 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
+ 526 387
= 179 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 1110
all 1130
all 1131
* 250 122
s 1133
+ 1134 1
+ 387 137
s 1136
* 1137 5
s 1138
= 1135 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 1133
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
imp 1152 89
imp 1132 1153
imp 1154 89
imp 1155 89
imp 382 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1124 1164
all 1165
all 1166
imp 1045 1167
all 1168
all 1169
all 1170
= 179 526
imp 1172 89
all 1173
imp 1174 89
imp 1175 1110
all 1176
all 1177
* 469 5
s 1179
= 249 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 137
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 89
imp 1178 1194
imp 1195 89
imp 1196 89
imp 382 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 525 1110
all 1206
all 1207
imp 1208 561
imp 1209 89
imp 1210 89
imp 382 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 1085
imp 1205 1220
imp 142 1221
all 1222
all 1223
all 1224
all 1225
all 1226
= 17 0
imp 1228 89
* 719 1
= 1230 158
imp 1231 89
all 1232
imp 1233 89
imp 1234 1085
imp 1229 1235
all 1236
all 1237
all 1238
= 367 250
imp 1240 89
all 1241
imp 1242 89
v n10
* 5 1244
s 1245
+ 1246 1
= 1247 393
imp 1248 89
all 1249
imp 1250 89
+ 398 1245
= 137 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 317 1259
imp 525 1260
all 1261
all 1262
imp 1263 561
imp 1264 89
imp 1265 89
imp 382 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
= 64 122
imp 1274 1275
all 1276
* 250 1
= 1278 5
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
= 179 996
imp 1284 89
all 1285
imp 1286 89
imp 1287 1260
all 1288
all 1289
s 474
* 1291 5
s 1292
= 411 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 122
= 17 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
imp 1306 89
imp 1290 1307
imp 1308 89
imp 1309 89
imp 382 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 848
all 1319
= 138 17
imp 1321 89
all 1322
imp 1323 89
imp 1320 1324
imp 1324 1320
imp 1326 89
imp 1325 1327
imp 1328 89
imp 1283 1329
imp 1277 1330
imp 1229 1331
imp 1243 1332
all 1333
all 1334
all 1335
all 1336
all 1337
* 250 5
+ 137 1339
+ 122 1278
= 1340 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
+ 122 1339
+ 17 1278
= 1349 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
= 1340 1350
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1357 1364
imp 1348 1365
all 1366
all 1367
all 1368
all 1369
* 137 5
+ 122 1371
* 137 1
+ 17 1373
= 1372 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
+ 17 1371
+ 122 1373
= 1382 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1381 1390
all 1391
all 1392
all 1393
+ 156 1339
+ 719 1278
= 1395 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1348 1403
all 1404
all 1405
all 1406
all 1407
* 17 137
+ 1409 1339
* 17 122
+ 1411 1278
= 1410 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1348 1419
all 1420
all 1421
all 1422
all 1423
* 387 5
+ 250 1425
* 387 1
+ 137 1427
= 1426 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
+ 122 1425
+ 17 1427
= 1436 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
+ 1133 1425
+ 156 1427
= 1445 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1444 1453
imp 1435 1454
all 1455
all 1456
all 1457
all 1458
all 1459
+ 17 158
+ 17 663
= 1461 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
all 1469
all 1470
+ 69 1
= 1472 122
imp 1473 89
imp 789 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 654 1482
all 1483
all 1484
= 367 5
imp 1486 89
all 1487
imp 1488 89
imp 436 89
= 1 5
imp 1490 1491
imp 693 1492
all 1493
imp 1494 89
imp 1489 1495
imp 1496 89
imp 1497 89
imp 1491 89
imp 1499 89
imp 1490 1500
imp 1501 89
imp 1502 89
imp 693 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1498 1508
imp 1489 1509
all 1510
= 48 5
imp 1512 89
all 1513
imp 1514 89
imp 1515 201
all 1516
= 5 0
imp 1518 89
imp 202 1519
imp 1085 1520
all 1521
all 1522
imp 202 118
imp 1085 1524
all 1525
all 1526
imp 244 89
imp 1489 1528
imp 1529 89
imp 1530 89
imp 693 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1498 1536
imp 1489 1537
all 1538
* 0 0
+ 1540 1
= 1541 0
imp 1542 89
all 1543
imp 1544 89
* 51 51
= 440 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 196 89
imp 1554 214
all 1555
all 1556
s 710
+ 1558 1
* 6 6
= 1559 1560
imp 1561 89
all 1562
imp 1563 89
all 1564
+ 710 1
= 1566 710
imp 1567 89
all 1568
imp 1569 89
imp 1564 89
imp 1570 1571
imp 1572 89
all 1573
= 1566 17
imp 1575 89
all 1576
imp 1577 89
= 179 1560
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1578 1583
imp 1584 89
= 1566 271
imp 1586 89
all 1587
imp 1588 89
s 271
+ 1590 1
= 1591 1560
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1585 1601
all 1602
all 1603
imp 1585 89
all 1605
imp 1606 89
all 1607
= 5 51
imp 1609 89
imp 197 1498
imp 1610 1611
imp 1085 1612
all 1613
all 1614
= 367 17
imp 1616 89
all 1617
imp 1618 89
imp 196 1498
imp 1619 1620
imp 1085 1621
all 1622
all 1623
= 249 122
imp 1625 89
all 1626
imp 1627 89
s 156
+ 1629 1
= 1630 158
imp 1631 89
all 1632
imp 1633 89
imp 118 1634
imp 650 1635
imp 1628 1636
all 1637
all 1638
all 1639
all 1640
= 7 710
imp 1642 89
all 1643
imp 1644 89
imp 1489 1645
all 1646
imp 1585 244
imp 1619 1648
all 1649
all 1650
all 1648
imp 1489 1652
all 1653
* 17 17
+ 1655 1
= 1656 122
imp 1657 89
all 1658
imp 1659 89
= 1566 122
imp 1661 89
all 1662
imp 1663 89
= 411 1560
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1664 1669
imp 1670 89
imp 1671 118
imp 1660 1672
all 1673
all 1674
all 1675
all 1672
imp 693 89
imp 1677 1678
imp 1489 1679
all 1680
imp 1681 89
imp 1489 1682
imp 1683 89
imp 1497 1684
imp 1684 1497
imp 1686 89
imp 1685 1687
imp 1688 89
all 1689
imp 782 89
imp 214 1691
imp 1489 1692
all 1693
= 1 17
imp 1490 1695
imp 782 1696
all 1697
imp 1698 89
imp 1619 1699
imp 1700 89
imp 1694 1701
imp 1582 1702
imp 1619 1703
all 1704
all 1705
= 367 366
imp 1707 89
all 1708
imp 1709 89
= 59 366
imp 1711 89
all 1712
imp 1713 89
= 1 366
imp 1490 1715
imp 1714 1716
all 1717
imp 1718 89
imp 1710 1719
imp 1720 89
imp 1497 1678
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1490 1726
all 1727
* 8 8
+ 1729 5
= 122 1730
s 1244
= 179 1732
imp 1733 89
all 1734
imp 1735 89
v n17
* 5 1737
s 1738
+ 1739 1
= 1740 393
imp 1741 89
all 1742
imp 1743 89
+ 398 1738
= 137 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
imp 317 1752
imp 1175 1753
all 1754
all 1755
imp 1756 1194
imp 1757 89
imp 1758 89
imp 382 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 650 651
= 25 51
imp 1769 89
all 1770
imp 1771 89
imp 1772 201
imp 1773 89
imp 1768 1774
imp 1775 89
+ 51 0
* 1777 1777
+ 1778 51
+ 0 1779
* 1780 1780
+ 1781 0
+ 122 1782
* 1783 1783
+ 1784 122
+ 51 1785
* 1786 1786
+ 1787 51
+ 1 1788
* 1789 1789
+ 1790 1
= 17 1791
imp 1792 89
imp 1776 1793
imp 1794 89
imp 1795 89
imp 1767 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 317 1804
imp 1736 1805
all 1806
all 1807
imp 1808 89
imp 1731 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
* 51 122
s 1818
= 179 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 17
= 137 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
= 411 526
imp 1833 89
all 1834
imp 1835 89
* 271 387
s 1837
= 179 1838
imp 1839 89
all 1840
imp 1841 89
* 1 1838
+ 1843 17
= 474 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1842 1849
imp 1850 89
* 1590 387
s 1852
= 7 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 5
= 474 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
+ 122 17
* 1867 1867
+ 1868 122
= 250 1869
= 137 1730
v n15
s 1872
= 179 1873
imp 1874 89
all 1875
imp 1876 89
s 996
= 367 1878
imp 1879 89
all 1880
imp 1881 89
= 59 1732
imp 1883 89
all 1884
imp 1885 89
= 1 1878
imp 1490 1887
imp 1886 1888
all 1889
imp 1890 89
imp 1882 1891
imp 1892 89
* 1878 1
= 1894 1872
imp 1895 89
all 1896
imp 1897 89
= 1894 17
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1898 1903
imp 1904 89
imp 1905 89
imp 1893 1906
imp 1907 89
v n21
s 1909
v n12
* 1910 1911
v n14
= 1912 1913
v n11
+ 526 474
* 1916 1916
+ 1917 526
+ 996 1918
* 1919 1919
+ 1920 996
+ 1244 1921
* 1922 1922
+ 1923 1244
+ 1915 1924
* 1925 1925
+ 1926 1915
+ 1911 1927
* 1928 1928
+ 1929 1911
s 1930
+ 1931 1
v n18
* 1873 1933
s 1934
= 1932 1935
imp 1936 89
all 1937
imp 1938 89
v n19
* 1 1935
+ 1941 1930
= 1940 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1939 1947
imp 1948 89
* 18 18
+ 1950 17
+ 122 1951
* 1952 1952
+ 1953 122
+ 137 1954
* 1955 1955
+ 1956 137
+ 250 1957
* 1958 1958
+ 1959 250
+ 387 1960
* 1961 1961
+ 1962 387
s 1963
+ 1964 1
v n13
s 1966
* 1967 1933
s 1968
= 1965 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 1963
= 1940 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
* 1915 137
* 1244 250
+ 996 17
+ 526 122
+ 474 1
+ 387 5
+ 1987 1988
* 1989 1989
+ 1990 1987
+ 1986 1991
* 1992 1992
+ 1993 1986
+ 1985 1994
* 1995 1995
+ 1996 1985
+ 1984 1997
* 1998 1998
+ 1999 1984
+ 1983 2000
* 2001 2001
+ 2002 1983
= 1966 2003
imp 2004 89
imp 1982 2005
imp 2006 89
imp 2007 89
imp 1949 2008
imp 2009 89
imp 2010 89
imp 1914 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1908 2052
imp 1908 89
= 7 747
imp 2055 89
all 2056
imp 2057 89
* 1 747
+ 2059 5
= 387 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2058 2065
imp 2066 89
+ 17 1730
* 2068 2068
+ 2069 17
+ 122 2070
* 2071 2071
+ 2072 122
+ 137 2073
* 2074 2074
+ 2075 137
+ 250 2076
* 2077 2077
+ 2078 250
= 387 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2067 2099
imp 2100 89
imp 2054 2101
imp 2102 89
imp 2053 2103
imp 2104 89
imp 317 2105
imp 1877 2106
all 2107
all 2108
imp 2109 89
imp 1871 2110
imp 2111 89
imp 2112 89
imp 1870 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 1866 2127
imp 1851 2128
imp 1836 2129
all 2130
all 2131
all 2132
* 251 122
s 2134
= 7 2135
imp 2136 89
all 2137
imp 2138 89
* 1 2135
+ 2140 5
= 137 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2139 2146
imp 2147 89
= 17 1730
imp 317 2098
imp 1736 2150
all 2151
all 2152
imp 2153 89
imp 2149 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2148 2163
imp 2164 89
imp 2165 89
imp 2133 2166
imp 2167 89
imp 2168 89
imp 1832 2169
imp 2170 89
imp 2171 89
imp 1817 2172
imp 2173 89
= 367 474
imp 2175 89
all 2176
imp 2177 89
s 526
+ 2179 1
= 2180 1967
imp 2181 89
all 2182
imp 2183 89
= 440 474
imp 2185 89
all 2186
imp 2187 89
+ 1291 1
s 1913
= 2189 2190
imp 2191 89
all 2192
imp 2193 89
s 1951
+ 2195 1
* 1732 1966
s 2197
= 2196 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 1951
= 1913 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
+ 137 122
* 2212 2212
+ 2213 137
+ 250 2214
* 2215 2215
+ 2216 250
+ 387 2217
* 2218 2218
+ 2219 387
+ 474 2220
* 2221 2221
+ 2222 474
+ 526 2223
* 2224 2224
+ 2225 526
s 2226
+ 2227 1
* 1878 5
s 2229
= 2228 2230
imp 2231 89
all 2232
imp 2233 89
* 1 2230
+ 2235 2226
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2234 2241
imp 2242 89
imp 2243 89
imp 2211 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
= 440 387
imp 2253 89
all 2254
imp 2255 89
= 440 250
imp 2257 89
all 2258
imp 2259 89
= 179 1911
imp 2261 89
all 2262
imp 2263 89
v n23
* 5 2265
s 2266
+ 2267 1
= 2268 393
imp 2269 89
all 2270
imp 2271 89
+ 398 2266
= 137 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 317 2280
imp 2264 2281
all 2282
all 2283
+ 469 1
* 1732 5
s 2286
= 2285 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 387
= 17 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2300 89
imp 2284 2301
imp 2302 89
imp 2303 89
imp 382 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 179 1915
imp 2313 89
all 2314
imp 2315 89
imp 2316 2281
all 2317
all 2318
+ 251 1
= 2320 2230
imp 2321 89
all 2322
imp 2323 89
+ 2235 250
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
imp 2332 89
imp 2319 2333
imp 2334 89
imp 2335 89
imp 382 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
= 179 1244
imp 2345 89
all 2346
imp 2347 89
* 5 366
s 2349
+ 2350 1
= 2351 393
imp 2352 89
all 2353
imp 2354 89
+ 398 2349
= 137 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2355 2361
imp 2362 89
imp 317 2363
imp 2348 2364
all 2365
all 2366
* 2179 5
s 2368
= 249 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 137
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2382 89
imp 2367 2383
imp 2384 89
imp 2385 89
imp 382 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 1287 2364
all 2395
all 2396
imp 2397 1307
imp 2398 89
imp 2399 89
imp 382 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
+ 1244 1
= 2409 137
imp 2410 89
all 2411
imp 2412 89
* 1244 17
= 138 2414
imp 2415 89
all 2416
imp 2417 89
+ 996 1
= 2419 122
imp 2420 89
all 2421
imp 2422 89
* 996 5
= 123 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 89
imp 2418 2432
imp 2433 89
imp 2434 89
imp 2413 2435
imp 2436 89
imp 2408 2437
imp 2394 2438
imp 2344 2439
imp 2312 2440
all 2441
all 2442
all 2443
all 2444
imp 2445 89
imp 2260 2446
imp 2447 89
imp 2448 89
imp 2256 2449
imp 2450 89
imp 2252 2451
imp 2194 2452
imp 2188 2453
imp 2184 2454
all 2455
all 2456
all 2457
all 2458
all 2459
all 2460
all 2461
all 2462
imp 2178 2463
imp 2174 2464
all 2465
all 2466
all 2467
all 2468
all 2469
all 2470
all 2471
= 1966 1730
v n20
s 2474
= 179 2475
imp 2476 89
all 2477
imp 2478 89
v n27
* 5 2480
s 2481
+ 2482 1
= 2483 393
imp 2484 89
all 2485
imp 2486 89
+ 398 2481
= 137 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2487 2493
imp 2494 89
imp 317 2495
imp 1175 2496
all 2497
all 2498
imp 2499 1194
imp 2500 89
imp 2501 89
imp 382 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 1796
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 317 2518
imp 2479 2519
all 2520
all 2521
imp 2522 89
imp 2473 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
s 1911
+ 2532 1
* 51 1966
s 2534
= 2533 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 1911
= 1913 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
= 411 1933
imp 2549 89
all 2550
imp 2551 89
v n16
* 271 2553
s 2554
= 179 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 17
= 1737 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
* 1590 2553
s 2569
= 7 2570
imp 2571 89
all 2572
imp 2573 89
* 1 2570
+ 2575 5
= 1737 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
v n25
s 2584
= 179 2585
imp 2586 89
all 2587
imp 2588 89
= 1894 2584
imp 2590 89
all 2591
imp 2592 89
imp 2593 1903
imp 2594 89
imp 2595 89
imp 1893 2596
imp 2597 89
imp 2598 2052
imp 2598 89
imp 2600 2101
imp 2601 89
imp 2599 2602
imp 2603 89
imp 317 2604
imp 2589 2605
all 2606
all 2607
imp 2608 89
imp 1871 2609
imp 2610 89
imp 2611 89
imp 1870 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2583 2626
imp 2568 2627
imp 2552 2628
all 2629
all 2630
all 2631
s 1915
+ 2633 1
* 1873 1966
s 2635
= 2634 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 1915
= 1913 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
= 1911 1730
imp 2479 2150
all 2651
all 2652
imp 2653 89
imp 2650 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2649 2663
imp 2664 89
imp 2665 89
imp 2632 2666
imp 2667 89
imp 2668 89
imp 2548 2669
imp 2670 89
imp 2671 89
imp 2531 2672
imp 2673 89
= 367 1737
imp 2675 89
all 2676
imp 2677 89
+ 1732 1
= 2679 1873
imp 2680 89
all 2681
imp 2682 89
= 440 996
imp 2684 89
all 2685
imp 2686 89
+ 1878 1
s 2553
= 2688 2689
imp 2690 89
all 2691
imp 2692 89
= 8 1915
imp 2694 89
all 2695
imp 2696 89
= 59 1737
imp 2698 89
all 2699
imp 2700 89
= 59 1244
imp 2702 89
all 2703
imp 2704 89
imp 2701 2705
imp 1497 2706
imp 2697 2707
all 2708
* 2532 1872
s 2710
= 2196 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 1951
= 2553 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
+ 387 250
* 2725 2725
+ 2726 387
+ 474 2727
* 2728 2728
+ 2729 474
+ 526 2730
* 2731 2731
+ 2732 526
+ 996 2733
* 2734 2734
+ 2735 996
+ 1244 2736
* 2737 2737
+ 2738 1244
s 2739
+ 2740 1
* 2633 5
s 2742
= 2741 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 2739
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2756 89
imp 2724 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
= 179 1913
imp 2766 89
all 2767
imp 2768 89
imp 2769 2364
all 2770
all 2771
* 2532 5
s 2773
= 249 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 137
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2787 89
imp 2772 2788
imp 2789 89
imp 2790 89
imp 382 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 957 2364
all 2800
all 2801
imp 2802 1034
imp 2803 89
imp 2804 89
imp 382 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
= 7 1737
imp 2814 89
all 2815
imp 2816 89
= 2189 526
imp 2818 89
all 2819
imp 2820 89
imp 2817 2821
imp 2813 2822
imp 2799 2823
imp 2765 2824
imp 2709 2825
imp 2693 2826
imp 2687 2827
imp 2683 2828
imp 2678 2829
imp 2674 2830
all 2831
all 2832
all 2833
all 2834
all 2835
all 2836
all 2837
all 2838
all 2839
all 2840
all 2841
all 2842
all 2843
all 2844
all 2845
all 2846
all 2847
= 367 122
imp 2849 89
all 2850
imp 2851 89
= 1 122
imp 1490 2853
imp 848 2854
all 2855
imp 2856 89
imp 2852 2857
imp 2858 89
= 138 51
imp 2860 89
all 2861
imp 2862 89
imp 2863 1228
= 250 0
imp 2865 1228
= 411 1180
imp 2867 89
all 2868
imp 2869 89
+ 1185 122
= 17 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2870 2876
imp 2877 89
imp 2878 89
imp 1178 2879
imp 2880 89
imp 2881 89
imp 382 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
= 64 387
imp 2891 89
imp 2890 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 367 137
imp 2898 89
all 2899
imp 2900 89
imp 2865 89
= 1373 5
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2902 2907
imp 2901 2908
imp 2909 89
imp 2897 2910
imp 2911 89
imp 2912 89
imp 2866 2913
imp 2914 89
imp 2915 89
imp 2864 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2859 2921
imp 2859 89
imp 2923 1518
imp 2924 89
imp 2922 2925
imp 2926 89
imp 2863 1518
= 137 0
imp 2929 1518
= 64 250
imp 2931 89
imp 1219 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2929 89
imp 2938 2907
imp 2901 2939
imp 2940 89
imp 2937 2941
imp 2942 89
imp 2943 89
imp 2930 2944
imp 2945 89
imp 2946 89
imp 2928 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2859 2952
imp 2923 201
imp 2954 89
imp 2953 2955
imp 2956 89
imp 2957 114
imp 2927 2958
imp 2859 2959
all 2960
all 2961
all 2962
imp 2963 114
imp 202 2964
imp 1519 2965
all 2966
all 2967
= 179 2633
imp 2969 89
all 2970
imp 2971 89
* 5 1933
s 2973
+ 2974 1
= 2975 393
imp 2976 89
all 2977
imp 2978 89
+ 398 2973
= 137 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2979 2985
imp 2986 89
imp 317 2987
imp 1175 2988
all 2989
all 2990
imp 2991 1194
imp 2992 89
imp 2993 89
imp 382 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 1796
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 317 3010
imp 2972 3011
all 3012
all 3013
imp 3014 89
imp 1871 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
* 51 137
s 3024
= 411 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 122
= 250 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
= 411 996
imp 3039 89
all 3040
imp 3041 89
* 271 474
s 3043
= 179 3044
imp 3045 89
all 3046
imp 3047 89
* 1 3044
+ 3049 17
= 526 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3048 3055
imp 3056 89
* 1590 474
s 3058
= 7 3059
imp 3060 89
all 3061
imp 3062 89
* 1 3059
+ 3064 5
= 526 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3063 3070
imp 3071 89
= 179 2689
imp 3073 89
all 3074
imp 3075 89
= 1894 2553
imp 3077 89
all 3078
imp 3079 89
imp 3080 1903
imp 3081 89
imp 3082 89
imp 1893 3083
imp 3084 89
imp 3085 2052
imp 3085 89
imp 3087 2101
imp 3088 89
imp 3086 3089
imp 3090 89
imp 317 3091
imp 3076 3092
all 3093
all 3094
imp 3095 89
imp 1871 3096
imp 3097 89
imp 3098 89
imp 1870 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3072 3113
imp 3057 3114
imp 3042 3115
all 3116
all 3117
all 3118
* 469 137
s 3120
= 179 3121
imp 3122 89
all 3123
imp 3124 89
* 1 3121
+ 3126 17
= 250 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3125 3132
imp 3133 89
imp 2972 2150
all 3135
all 3136
imp 3137 89
imp 1731 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3134 3147
imp 3148 89
imp 3149 89
imp 3119 3150
imp 3151 89
imp 3152 89
imp 3038 3153
imp 3154 89
imp 3155 89
imp 3023 3156
imp 3157 89
= 367 526
imp 3159 89
all 3160
imp 3161 89
= 2180 2190
imp 3163 89
all 3164
imp 3165 89
= 2189 1873
imp 3167 89
all 3168
imp 3169 89
* 1732 1913
s 3171
= 2196 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 1951
= 1872 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 2244
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
* 996 1
= 3194 387
imp 3195 89
all 3196
imp 3197 89
* 5 1909
s 3199
+ 3200 1
= 3201 393
imp 3202 89
all 3203
imp 3204 89
+ 398 3199
= 137 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 317 3213
imp 2264 3214
all 3215
all 3216
= 411 2287
imp 3218 89
all 3219
imp 3220 89
+ 2292 122
= 17 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 3229 89
imp 3217 3230
imp 3231 89
imp 3232 89
imp 382 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
* 1915 5
+ 17 3242
* 1915 1
+ 51 3244
= 3243 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3241 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3198 3258
= 3194 250
imp 3260 89
all 3261
imp 3262 89
imp 3263 3258
imp 3264 89
imp 3259 3265
imp 3266 89
imp 3193 3267
imp 3170 3268
imp 2188 3269
imp 3166 3270
all 3271
all 3272
all 3273
all 3274
all 3275
all 3276
all 3277
all 3278
imp 1497 3279
imp 3162 3280
imp 3158 3281
all 3282
all 3283
all 3284
all 3285
all 3286
all 3287
all 3288
all 3289
= 387 1730
= 179 1967
imp 3292 89
all 3293
imp 3294 89
* 5 2474
s 3296
+ 3297 1
= 3298 393
imp 3299 89
all 3300
imp 3301 89
+ 398 3296
= 137 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 317 3310
imp 1175 3311
all 3312
all 3313
imp 3314 1194
imp 3315 89
imp 3316 89
imp 382 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 1796
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 317 3333
imp 3295 3334
all 3335
all 3336
imp 3337 89
imp 3291 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
* 51 387
s 3347
= 2320 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 250
= 474 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
= 411 1915
imp 3362 89
all 3363
imp 3364 89
* 271 996
s 3366
= 179 3367
imp 3368 89
all 3369
imp 3370 89
* 1 3367
+ 3372 17
= 1244 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3371 3378
imp 3379 89
* 1590 996
s 3381
= 7 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 5
= 1244 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
s 1933
= 179 3396
imp 3397 89
all 3398
imp 3399 89
= 1894 1933
imp 3401 89
all 3402
imp 3403 89
imp 3404 1903
imp 3405 89
imp 3406 89
imp 1893 3407
imp 3408 89
imp 3409 2052
imp 3409 89
imp 3411 2101
imp 3412 89
imp 3410 3413
imp 3414 89
imp 317 3415
imp 3400 3416
all 3417
all 3418
imp 3419 89
imp 1871 3420
imp 3421 89
imp 3422 89
imp 1870 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3395 3437
imp 3380 3438
imp 3365 3439
all 3440
all 3441
all 3442
* 2179 387
s 3444
= 249 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 137
= 474 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
= 250 1730
imp 3295 2150
all 3460
all 3461
imp 3462 89
imp 3459 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3458 3472
imp 3473 89
imp 3474 89
imp 3443 3475
imp 3476 89
imp 3477 89
imp 3361 3478
imp 3479 89
imp 3480 89
imp 3346 3481
imp 3482 89
= 367 1244
imp 3484 89
all 3485
imp 3486 89
* 5 1872
s 3488
+ 3489 1
= 3490 393
imp 3491 89
all 3492
imp 3493 89
+ 398 3488
= 137 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3494 3500
imp 3501 89
imp 317 3502
imp 525 3503
all 3504
all 3505
imp 3506 561
imp 3507 89
imp 3508 89
imp 382 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
+ 17 1339
+ 51 1278
= 3518 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3517 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
* 5 2553
s 3533
+ 3534 1
= 3535 393
imp 3536 89
all 3537
imp 3538 89
+ 398 3533
= 137 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
imp 317 3547
imp 957 3548
all 3549
all 3550
imp 3551 1034
imp 3552 89
imp 3553 89
imp 382 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
+ 17 1425
+ 51 1427
= 3563 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3562 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 789 3578
imp 654 3579
all 3580
= 59 996
imp 3582 89
all 3583
imp 3584 89
imp 1089 89
= 2180 2689
imp 3587 89
all 3588
imp 3589 89
= 2419 526
imp 3591 89
all 3592
imp 3593 89
s 1737
= 2189 3595
imp 3596 89
all 3597
imp 3598 89
= 8 996
imp 3600 89
all 3601
imp 3602 89
= 59 1933
imp 3604 89
all 3605
imp 3606 89
= 59 526
imp 3608 89
all 3609
imp 3610 89
imp 3607 3611
imp 1497 3612
imp 3603 3613
all 3614
= 3194 474
imp 3616 89
all 3617
imp 3618 89
* 1244 1
= 3620 474
imp 3621 89
all 3622
imp 3623 89
* 1244 996
* 3625 1
= 3626 474
imp 3627 89
all 3628
imp 3629 89
imp 3624 3630
* 1732 2553
s 3632
= 2196 3633
imp 3634 89
all 3635
imp 3636 89
* 1 3633
+ 3638 1951
= 1737 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3637 3644
imp 3645 89
imp 3646 2244
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
+ 1913 1
= 3655 51
imp 3656 89
all 3657
imp 3658 89
imp 3659 1228
= 526 0
imp 3661 1228
* 5 1940
s 3663
+ 3664 1
= 3665 393
imp 3666 89
all 3667
imp 3668 89
+ 398 3663
= 137 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3669 3675
imp 3676 89
imp 317 3677
imp 1175 3678
all 3679
all 3680
imp 3681 2879
imp 3682 89
imp 3683 89
imp 382 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
= 64 996
imp 3693 89
imp 3692 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 367 1913
imp 3700 89
all 3701
imp 3702 89
imp 3661 89
* 1913 1
= 3705 5
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3704 3710
imp 3703 3711
imp 3712 89
imp 3699 3713
imp 3714 89
imp 3715 89
imp 3662 3716
imp 3717 89
imp 3718 89
imp 3660 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3659 1518
= 474 0
imp 3726 1518
imp 525 3678
all 3728
all 3729
imp 3730 561
imp 3731 89
imp 3732 89
imp 382 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
= 64 526
imp 3742 89
imp 3741 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3726 89
imp 3749 3710
imp 3703 3750
imp 3751 89
imp 3748 3752
imp 3753 89
imp 3754 89
imp 3727 3755
imp 3756 89
imp 3757 89
imp 3725 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 114
imp 3724 3764
all 3765
all 3766
imp 3654 3767
imp 3631 3768
imp 3619 3769
imp 3615 3770
imp 3599 3771
imp 2188 3772
imp 3594 3773
imp 3590 3774
all 3775
all 3776
all 3777
all 3778
all 3779
all 3780
all 3781
all 3782
imp 3586 3783
imp 3585 3784
imp 1497 3785
imp 3581 3786
imp 3532 3787
imp 650 3788
imp 2859 3789
imp 3487 3790
imp 3483 3791
all 3792
all 3793
all 3794
all 3795
all 3796
all 3797
all 3798
all 3799
all 3800
all 3801
imp 1045 3527
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 667 89
imp 3807 3808
imp 654 3809
imp 2859 3810
all 3811
all 3812
all 3813
+ 122 51
s 3815
+ 3816 1
= 3817 940
imp 3818 89
all 3819
imp 3820 89
+ 945 3815
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
imp 3829 89
imp 1033 3830
imp 3831 89
imp 3832 89
imp 382 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 572 3572
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 2906 3846
imp 3846 2906
imp 3848 89
imp 3847 3849
imp 3850 89
imp 3841 3851
all 3852
all 3853
all 3854
all 3855
imp 3856 2465
imp 3814 3857
imp 3802 3858
imp 3290 3859
imp 2968 3860
imp 2848 3861
imp 2472 3862
all 3863
all 3864
all 3865
all 3866
all 3867
all 3868
all 3869
imp 3856 2831
imp 3814 3871
imp 3802 3872
imp 3290 3873
imp 2968 3874
imp 2848 3875
imp 2472 3876
all 3877
all 3878
all 3879
all 3880
all 3881
all 3882
all 3883
all 3884
all 3885
all 3886
all 3887
all 3888
all 3889
all 3890
all 3891
all 3892
all 3893
imp 782 782
imp 1497 3895
imp 214 3896
all 3897
all 3898
all 3899
imp 3856 2968
imp 3814 3901
imp 3802 3902
imp 3290 3903
imp 2968 3904
imp 2848 3905
imp 2472 3906
+ 250 1
= 3908 51
imp 3909 89
all 3910
imp 3911 89
imp 3912 1228
= 122 0
imp 3914 1228
imp 1175 1260
all 3916
all 3917
imp 3918 2879
imp 3919 89
imp 3920 89
imp 382 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
* 1 17
= 3930 137
imp 3931 89
imp 3929 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3914 89
= 1278 17
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3938 3943
imp 1243 3944
imp 3945 89
imp 3937 3946
imp 3947 89
imp 3948 89
imp 3915 3949
imp 3950 89
imp 3951 89
imp 3913 3952
imp 3953 89
imp 1219 1275
imp 3954 3955
all 3956
all 3957
all 3958
all 3959
all 3960
imp 1228 1518
imp 1275 89
imp 1219 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 1229 2907
imp 2901 3969
imp 3970 89
imp 3968 3971
imp 3972 89
imp 3973 89
imp 3962 3974
imp 3975 89
imp 3976 89
imp 2928 3977
imp 3978 89
all 3955
imp 3979 3980
all 3981
all 3982
all 3983
all 3984
imp 3979 3970
all 3986
all 3987
all 3988
all 3989
imp 1219 848
all 3991
imp 3979 3992
all 3993
all 3994
all 3995
all 3996
= 123 51
imp 3998 89
all 3999
imp 4000 89
imp 4001 1518
= 0 0
imp 4003 1518
= 64 0
imp 4005 89
imp 572 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4003 89
imp 4012 3586
imp 2852 4013
imp 4014 89
imp 4011 4015
imp 4016 89
imp 4017 89
imp 4004 4018
imp 4019 89
imp 4020 89
imp 4002 4021
imp 4022 89
imp 4023 1518
all 4024
all 4025
all 4026
imp 3979 2928
all 4028
all 4029
all 4030
all 4031
+ 387 1
= 4033 51
imp 4034 89
all 4035
imp 4036 89
imp 4037 3914
imp 2929 3914
* 5 1915
s 4040
+ 4041 1
= 4042 393
imp 4043 89
all 4044
imp 4045 89
+ 398 4040
= 137 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 317 4054
imp 1287 4055
all 4056
all 4057
imp 4058 1307
imp 4059 89
imp 4060 89
imp 382 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
= 573 250
imp 4070 89
imp 4069 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
= 367 387
imp 4077 89
all 4078
imp 4079 89
= 1427 122
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 2938 4085
imp 4080 4086
imp 4087 89
imp 4076 4088
imp 4089 89
imp 4090 89
imp 4039 4091
imp 4092 89
imp 4093 89
imp 4038 4094
imp 4095 89
imp 4037 1518
imp 525 4055
all 4098
all 4099
imp 4100 561
imp 4101 89
imp 4102 89
imp 382 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 2932
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
= 1427 5
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 2938 4121
imp 4080 4122
imp 4123 89
imp 4116 4124
imp 4125 89
imp 4126 89
imp 2930 4127
imp 4128 89
imp 4129 89
imp 4097 4130
imp 4131 89
= 122 5
imp 4132 4133
imp 4096 4134
all 4135
all 4136
all 4137
all 4138
all 4139
all 4140
imp 1085 89
imp 3979 89
all 4143
imp 4144 89
imp 4145 201
all 4146
imp 4142 4147
all 4148
all 4149
imp 4037 1228
imp 2929 1228
imp 1175 4055
all 4153
all 4154
imp 4155 2879
imp 4156 89
imp 4157 89
imp 382 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 2932
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 4124
imp 4172 89
imp 4173 89
imp 4152 4174
imp 4175 89
imp 4176 89
imp 4151 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 3914 1518
= 64 137
imp 4184 89
imp 4111 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 3938 4121
imp 4080 4191
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
imp 4183 4196
imp 4197 89
imp 4198 89
imp 4097 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 114
imp 4182 4205
all 4206
all 4207
imp 3586 4208
imp 3808 4209
all 4210
all 4211
all 4212
imp 3856 3282
imp 3814 4214
imp 3802 4215
imp 3290 4216
imp 2968 4217
imp 2848 4218
imp 2472 4219
all 4220
all 4221
all 4222
all 4223
all 4224
all 4225
all 4226
all 4227
imp 957 542
all 4229
all 4230
imp 4231 1034
imp 4232 89
imp 4233 89
imp 382 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 3572
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
* 474 5
+ 17 4248
* 474 1
+ 51 4250
= 4249 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 1124 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 244 4265
imp 654 4266
all 4267
imp 4268 89
imp 4247 4269
imp 4270 89
imp 4271 89
imp 214 4272
imp 4273 89
imp 4274 89
imp 654 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 3807 4280
imp 654 4281
all 4282
all 4283
all 4284
+ 474 387
= 179 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 542
all 4291
all 4292
+ 250 137
s 4294
* 4295 5
s 4296
= 411 4297
imp 4298 89
all 4299
imp 4300 89
* 1 4297
+ 4302 122
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4301 4308
imp 4309 89
imp 4310 89
imp 4293 4311
imp 4312 89
imp 4313 89
imp 382 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 3572
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 4247
imp 3846 4328
all 4329
all 4330
all 4331
all 4332
imp 4247 4327
imp 3846 4334
all 4335
all 4336
all 4337
all 4338
* 474 387
= 179 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 542
all 4345
all 4346
* 250 137
s 4348
* 4349 5
s 4350
= 411 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 122
= 17 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
imp 4364 89
imp 4347 4365
imp 4366 89
imp 4367 89
imp 382 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 3572
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
all 4381
imp 3807 4382
all 4383
all 4384
all 4385
imp 789 4265
imp 654 4387
all 4388
imp 4247 1085
imp 4389 4390
imp 3846 4391
imp 650 4392
all 4393
all 4394
all 4395
all 4396
imp 3856 3792
imp 3814 4398
imp 3802 4399
imp 3290 4400
imp 2968 4401
imp 2848 4402
imp 2472 4403
all 4404
all 4405
all 4406
all 4407
all 4408
all 4409
all 4410
all 4411
all 4412
all 4413
imp 3856 3811
imp 3814 4415
imp 3802 4416
imp 3290 4417
imp 2968 4418
imp 2848 4419
imp 2472 4420
all 4421
all 4422
all 4423
imp 3856 3852
imp 3814 4425
imp 3802 4426
imp 3290 4427
imp 2968 4428
imp 2848 4429
imp 2472 4430
all 4431
all 4432
all 4433
all 4434
imp 572 4185
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 3938 3586
imp 2852 4441
imp 4442 89
imp 4440 4443
imp 4444 89
imp 4445 89
imp 4183 4446
imp 4447 89
imp 4448 89
imp 4002 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 1701 4454
imp 1701 89
imp 4456 201
imp 4457 89
imp 4455 4458
imp 4459 89
imp 4460 4454
imp 1701 4461
all 4462
all 4463
all 4464
s 1940
= 179 4466
imp 4467 89
all 4468
imp 4469 89
v n26
* 5 4471
s 4472
+ 4473 1
= 4474 393
imp 4475 89
all 4476
imp 4477 89
+ 398 4472
= 137 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 317 4486
imp 1175 4487
all 4488
all 4489
imp 4490 1194
imp 4491 89
imp 4492 89
imp 382 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 1796
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 317 4509
imp 4470 4510
all 4511
all 4512
imp 4513 89
imp 2650 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
* 51 1911
s 4523
= 2634 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 1915
= 1966 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
= 411 1737
imp 4538 89
all 4539
imp 4540 89
* 271 1872
s 4542
= 179 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 17
= 2553 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
* 1590 1872
s 4557
= 7 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 5
= 2553 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
v n24
s 4572
= 179 4573
imp 4574 89
all 4575
imp 4576 89
= 1894 4572
imp 4578 89
all 4579
imp 4580 89
imp 4581 1903
imp 4582 89
imp 4583 89
imp 1893 4584
imp 4585 89
imp 4586 2052
imp 4586 89
imp 4588 2101
imp 4589 89
imp 4587 4590
imp 4591 89
imp 317 4592
imp 4577 4593
all 4594
all 4595
imp 4596 89
imp 1871 4597
imp 4598 89
imp 4599 89
imp 1870 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4571 4614
imp 4556 4615
imp 4541 4616
all 4617
all 4618
all 4619
* 2190 1911
s 4621
= 2679 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 1244
= 1966 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
= 1915 1730
imp 4470 2150
all 4637
all 4638
imp 4639 89
imp 4636 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4635 4649
imp 4650 89
imp 4651 89
imp 4620 4652
imp 4653 89
imp 4654 89
imp 4537 4655
imp 4656 89
imp 4657 89
imp 4522 4658
imp 4659 89
= 367 2553
imp 4661 89
all 4662
imp 4663 89
= 440 1872
imp 4665 89
all 4666
imp 4667 89
+ 1873 1
= 4669 2190
imp 4670 89
all 4671
imp 4672 89
* 1872 1
= 4674 2553
imp 4675 89
all 4676
imp 4677 89
= 179 1940
imp 4679 89
all 4680
imp 4681 89
imp 4682 2364
all 4683
all 4684
* 3595 5
s 4686
= 2634 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 1915
= 17 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
imp 4700 89
imp 4685 4701
imp 4702 89
imp 4703 89
imp 382 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
= 179 1966
imp 4713 89
all 4714
imp 4715 89
imp 4716 2364
all 4717
all 4718
= 2679 2743
imp 4720 89
all 4721
imp 4722 89
+ 2748 1244
= 17 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 89
imp 4719 4732
imp 4733 89
imp 4734 89
imp 382 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
= 2180 2553
imp 4744 89
all 4745
imp 4746 89
imp 4682 3311
all 4748
all 4749
+ 996 51
s 4751
+ 4752 1
= 4753 4687
imp 4754 89
all 4755
imp 4756 89
+ 4692 4751
= 17 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4757 4763
imp 4764 89
imp 4765 89
imp 4750 4766
imp 4767 89
imp 4768 89
imp 382 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
* 3595 1913
s 4778
= 2196 4779
imp 4780 89
all 4781
imp 4782 89
* 1 4779
+ 4784 1951
= 1872 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4783 4790
imp 4791 89
= 2228 4687
imp 4793 89
all 4794
imp 4795 89
+ 4692 2226
= 17 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4796 4802
imp 4803 89
imp 4804 89
imp 4792 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
= 179 1909
imp 4814 89
all 4815
imp 4816 89
v n22
* 5 4818
s 4819
+ 4820 1
= 4821 393
imp 4822 89
all 4823
imp 4824 89
+ 398 4819
= 137 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 317 4833
imp 4817 4834
all 4835
all 4836
* 4466 5
s 4838
= 411 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 122
= 17 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4852 89
imp 4837 4853
imp 4854 89
imp 4855 89
imp 382 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
+ 51 663
= 1461 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4864 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 957 2281
all 4879
all 4880
imp 4881 1034
imp 4882 89
imp 4883 89
imp 382 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
+ 51 1373
= 1382 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4892 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 2817 4907
imp 654 4908
all 4909
= 8 526
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4910 4915
imp 4916 89
imp 4917 89
imp 4878 4918
imp 4919 89
imp 4920 89
imp 1497 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4813 4926
imp 2188 4927
imp 4777 4928
imp 4747 4929
imp 4743 4930
imp 4712 4931
imp 4678 4932
imp 4673 4933
imp 4668 4934
imp 4664 4935
imp 4660 4936
imp 3856 4937
imp 3814 4938
imp 3802 4939
imp 3290 4940
imp 2968 4941
imp 2848 4942
imp 2472 4943
all 4944
all 4945
all 4946
all 4947
all 4948
all 4949
all 4950
all 4951
all 4952
all 4953
all 4954
all 4955
all 4956
all 4957
all 4958
all 4959
= 440 2553
imp 4961 89
all 4962
imp 4963 89
+ 2689 1
= 4965 1873
imp 4966 89
all 4967
imp 4968 89
* 2553 1
= 4970 1737
imp 4971 89
all 4972
imp 4973 89
= 179 2474
imp 4975 89
all 4976
imp 4977 89
imp 4978 2364
all 4979
all 4980
* 3396 5
s 4982
= 2533 4983
imp 4984 89
all 4985
imp 4986 89
* 1 4983
+ 4988 1911
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4987 4994
imp 4995 89
imp 4996 89
imp 4981 4997
imp 4998 89
imp 4999 89
imp 382 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 2634 2774
imp 5009 89
all 5010
imp 5011 89
+ 2779 1915
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 2772 5021
imp 5022 89
imp 5023 89
imp 382 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 2688 1737
imp 5033 89
all 5034
imp 5035 89
imp 4978 3214
all 5037
all 5038
+ 1244 51
s 5040
+ 5041 1
= 5042 4983
imp 5043 89
all 5044
imp 5045 89
+ 4988 5040
= 17 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5046 5052
imp 5053 89
imp 5054 89
imp 5039 5055
imp 5056 89
imp 5057 89
imp 382 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
= 440 526
imp 5067 89
all 5068
imp 5069 89
* 3396 1872
s 5071
= 2196 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 1951
= 2553 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
+ 250 122
* 5086 5086
+ 5087 250
+ 387 5088
* 5089 5089
+ 5090 387
+ 474 5091
* 5092 5092
+ 5093 474
+ 526 5094
* 5095 5095
+ 5096 526
+ 996 5097
* 5098 5098
+ 5099 996
s 5100
+ 5101 1
= 5102 4983
imp 5103 89
all 5104
imp 5105 89
+ 4988 5100
= 17 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5106 5112
imp 5113 89
imp 5114 89
imp 5085 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
= 179 4818
imp 5124 89
all 5125
imp 5126 89
imp 5127 2281
all 5128
all 5129
* 2475 5
s 5131
= 411 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 122
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
imp 5130 5146
imp 5147 89
imp 5148 89
imp 382 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 4873
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
= 7 1933
imp 5163 89
all 5164
imp 5165 89
* 5 4572
s 5167
+ 5168 1
= 5169 393
imp 5170 89
all 5171
imp 5172 89
+ 398 5167
= 137 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 317 5181
imp 957 5182
all 5183
all 5184
imp 5185 1034
imp 5186 89
imp 5187 89
imp 382 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 4901
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5166 5202
imp 654 5203
all 5204
imp 3603 89
imp 5205 5206
imp 5207 89
imp 5208 89
imp 5162 5209
imp 5210 89
imp 5211 89
imp 1497 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5123 5217
imp 5070 5218
imp 5066 5219
imp 5036 5220
imp 5032 5221
imp 5008 5222
imp 4974 5223
imp 4969 5224
imp 4964 5225
imp 2678 5226
imp 2674 5227
imp 3856 5228
imp 3814 5229
imp 3802 5230
imp 3290 5231
imp 2968 5232
imp 2848 5233
imp 2472 5234
= 1913 1730
= 179 1910
imp 5237 89
all 5238
imp 5239 89
v n28
* 5 5241
s 5242
+ 5243 1
= 5244 393
imp 5245 89
all 5246
imp 5247 89
+ 398 5242
= 137 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5248 5254
imp 5255 89
imp 317 5256
imp 1175 5257
all 5258
all 5259
imp 5260 1194
imp 5261 89
imp 5262 89
imp 382 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 1796
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 317 5279
imp 5240 5280
all 5281
all 5282
imp 5283 89
imp 5236 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
+ 1967 1
* 51 1913
s 5294
= 5293 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 1966
= 1872 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
= 411 1940
imp 5309 89
all 5310
imp 5311 89
* 271 1737
s 5313
= 179 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 17
= 1933 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
* 1590 1737
s 5328
= 7 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 5
= 1933 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
s 4471
= 179 5343
imp 5344 89
all 5345
imp 5346 89
= 1894 4471
imp 5348 89
all 5349
imp 5350 89
imp 5351 1903
imp 5352 89
imp 5353 89
imp 1893 5354
imp 5355 89
imp 5356 2052
imp 5356 89
imp 5358 2101
imp 5359 89
imp 5357 5360
imp 5361 89
imp 317 5362
imp 5347 5363
all 5364
all 5365
imp 5366 89
imp 1871 5367
imp 5368 89
imp 5369 89
imp 1870 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5342 5384
imp 5327 5385
imp 5312 5386
all 5387
all 5388
all 5389
* 2689 1913
s 5391
= 2533 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 1911
= 1872 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 5240 2150
all 5406
all 5407
imp 5408 89
imp 2473 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5405 5418
imp 5419 89
imp 5420 89
imp 5390 5421
imp 5422 89
imp 5423 89
imp 5308 5424
imp 5425 89
imp 5426 89
imp 5292 5427
imp 5428 89
= 367 1933
imp 5430 89
all 5431
imp 5432 89
= 440 1737
imp 5434 89
all 5435
imp 5436 89
+ 3595 1
= 5438 2689
imp 5439 89
all 5440
imp 5441 89
* 1737 1
= 5443 1933
imp 5444 89
all 5445
imp 5446 89
imp 4817 2364
all 5448
all 5449
= 5293 4839
imp 5451 89
all 5452
imp 5453 89
+ 4844 1966
= 17 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 5462 89
imp 5450 5463
imp 5464 89
imp 5465 89
imp 382 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
= 179 1872
imp 5475 89
all 5476
imp 5477 89
imp 5478 2364
all 5479
all 5480
* 1967 5
s 5482
= 2533 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 1911
= 17 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
imp 5496 89
imp 5481 5497
imp 5498 89
imp 5499 89
imp 382 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 2679 1933
imp 5509 89
all 5510
imp 5511 89
+ 1915 51
s 5513
+ 5514 1
= 5515 4839
imp 5516 89
all 5517
imp 5518 89
+ 4844 5513
= 17 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5519 5525
imp 5526 89
imp 5527 89
imp 4837 5528
imp 5529 89
imp 5530 89
imp 382 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
* 4466 2553
s 5540
= 2196 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 1951
= 1737 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
+ 474 2214
* 5555 5555
+ 5556 474
+ 526 5557
* 5558 5558
+ 5559 526
+ 996 5560
* 5561 5561
+ 5562 996
+ 1244 5563
* 5564 5564
+ 5565 1244
s 5566
+ 5567 1
= 5568 4839
imp 5569 89
all 5570
imp 5571 89
+ 4844 5566
= 17 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
imp 5580 89
imp 5554 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
= 179 2265
imp 5590 89
all 5591
imp 5592 89
imp 5593 5182
all 5594
all 5595
* 1910 5
s 5597
= 411 5598
imp 5599 89
all 5600
imp 5601 89
* 1 5598
+ 5603 122
= 17 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
imp 5611 89
imp 5596 5612
imp 5613 89
imp 5614 89
imp 382 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 4873
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 7 1940
imp 5629 89
all 5630
imp 5631 89
* 5 2584
s 5633
+ 5634 1
= 5635 393
imp 5636 89
all 5637
imp 5638 89
+ 398 5633
= 137 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5639 5645
imp 5646 89
imp 317 5647
imp 957 5648
all 5649
all 5650
imp 5651 1034
imp 5652 89
imp 5653 89
imp 382 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 4901
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5632 5668
imp 654 5669
all 5670
= 8 1244
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5671 5676
imp 5677 89
imp 5678 89
imp 5628 5679
imp 5680 89
imp 5681 89
imp 1497 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5589 5687
imp 2687 5688
imp 5539 5689
imp 5512 5690
imp 5508 5691
imp 5474 5692
imp 5447 5693
imp 5442 5694
imp 5437 5695
imp 5433 5696
imp 5429 5697
imp 3856 5698
imp 3814 5699
imp 3802 5700
imp 3290 5701
imp 2968 5702
imp 2848 5703
imp 2472 5704
all 5705
= 1872 1730
s 4818
= 179 5708
imp 5709 89
all 5710
imp 5711 89
v n29
* 5 5713
s 5714
+ 5715 1
= 5716 393
imp 5717 89
all 5718
imp 5719 89
+ 398 5714
= 137 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5720 5726
imp 5727 89
imp 317 5728
imp 1175 5729
all 5730
all 5731
imp 5732 1194
imp 5733 89
imp 5734 89
imp 382 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 1796
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 317 5751
imp 5712 5752
all 5753
all 5754
imp 5755 89
imp 5707 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
+ 2190 1
* 51 1872
s 5766
= 5765 5767
imp 5768 89
all 5769
imp 5770 89
* 1 5767
+ 5772 1913
= 2553 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5771 5778
imp 5779 89
= 411 2474
imp 5781 89
all 5782
imp 5783 89
* 271 1933
s 5785
= 179 5786
imp 5787 89
all 5788
imp 5789 89
* 1 5786
+ 5791 17
= 1940 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5790 5797
imp 5798 89
* 1590 1933
s 5800
= 7 5801
imp 5802 89
all 5803
imp 5804 89
* 1 5801
+ 5806 5
= 1940 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5805 5812
imp 5813 89
s 2480
= 179 5815
imp 5816 89
all 5817
imp 5818 89
= 1894 2480
imp 5820 89
all 5821
imp 5822 89
imp 5823 1903
imp 5824 89
imp 5825 89
imp 1893 5826
imp 5827 89
imp 5828 2052
imp 5828 89
imp 5830 2101
imp 5831 89
imp 5829 5832
imp 5833 89
imp 317 5834
imp 5819 5835
all 5836
all 5837
imp 5838 89
imp 1871 5839
imp 5840 89
imp 5841 89
imp 1870 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5814 5856
imp 5799 5857
imp 5784 5858
all 5859
all 5860
all 5861
* 3595 1872
s 5863
= 5293 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 1966
= 2553 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5712 2150
all 5878
all 5879
imp 5880 89
imp 5236 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5877 5890
imp 5891 89
imp 5892 89
imp 5862 5893
imp 5894 89
imp 5895 89
imp 5780 5896
imp 5897 89
imp 5898 89
imp 5764 5899
imp 5900 89
= 367 1940
imp 5902 89
all 5903
imp 5904 89
= 440 1933
imp 5906 89
all 5907
imp 5908 89
+ 3396 1
= 5910 3595
imp 5911 89
all 5912
imp 5913 89
* 1933 1
= 5915 1940
imp 5916 89
all 5917
imp 5918 89
imp 5127 2364
all 5920
all 5921
= 5765 5132
imp 5923 89
all 5924
imp 5925 89
+ 5137 1913
= 17 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5926 5932
imp 5933 89
imp 5934 89
imp 5922 5935
imp 5936 89
imp 5937 89
imp 382 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
= 179 2553
imp 5947 89
all 5948
imp 5949 89
imp 5950 2364
all 5951
all 5952
* 2190 5
s 5954
= 5293 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 1966
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 5968 89
imp 5953 5969
imp 5970 89
imp 5971 89
imp 382 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
= 2634 1940
imp 5981 89
all 5982
imp 5983 89
+ 1911 51
s 5985
+ 5986 1
= 5987 5132
imp 5988 89
all 5989
imp 5990 89
+ 5137 5985
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5991 5997
imp 5998 89
imp 5999 89
imp 5130 6000
imp 6001 89
imp 6002 89
imp 382 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
= 440 1244
imp 6012 89
all 6013
imp 6014 89
* 2475 1737
s 6016
= 2196 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 1951
= 1933 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
+ 996 2217
* 6031 6031
+ 6032 996
+ 1244 6033
* 6034 6034
+ 6035 1244
+ 1915 6036
* 6037 6037
+ 6038 1915
s 6039
+ 6040 1
= 6041 5132
imp 6042 89
all 6043
imp 6044 89
+ 5137 6039
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6045 6051
imp 6052 89
imp 6053 89
imp 6030 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
= 179 4572
imp 6063 89
all 6064
imp 6065 89
imp 6066 5648
all 6067
all 6068
* 5708 5
s 6070
= 411 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 122
= 17 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
imp 6084 89
imp 6069 6085
imp 6086 89
imp 6087 89
imp 382 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 4873
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
= 7 2474
imp 6102 89
all 6103
imp 6104 89
imp 957 4487
all 6106
all 6107
imp 6108 1034
imp 6109 89
imp 6110 89
imp 382 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 4901
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6105 6125
imp 654 6126
all 6127
imp 2697 89
imp 6128 6129
imp 6130 89
imp 6131 89
imp 6101 6132
imp 6133 89
imp 6134 89
imp 1497 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6062 6140
imp 6015 6141
imp 6011 6142
imp 5984 6143
imp 5980 6144
imp 5946 6145
imp 5919 6146
imp 5914 6147
imp 5909 6148
imp 5905 6149
imp 5901 6150
imp 3856 6151
imp 3814 6152
imp 3802 6153
imp 3290 6154
imp 2968 6155
imp 2848 6156
imp 2472 6157
all 6158
all 6159
= 2553 1730
s 2265
= 179 6162
imp 6163 89
all 6164
imp 6165 89
v n30
* 5 6167
s 6168
+ 6169 1
= 6170 393
imp 6171 89
all 6172
imp 6173 89
+ 398 6168
= 137 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
imp 317 6182
imp 1175 6183
all 6184
all 6185
imp 6186 1194
imp 6187 89
imp 6188 89
imp 382 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 1796
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 317 6205
imp 6166 6206
all 6207
all 6208
imp 6209 89
imp 6161 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
* 51 2553
s 6219
= 4669 6220
imp 6221 89
all 6222
imp 6223 89
* 1 6220
+ 6225 1872
= 1737 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6224 6231
imp 6232 89
= 411 1909
imp 6234 89
all 6235
imp 6236 89
* 271 1940
s 6238
= 179 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 17
= 2474 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
* 1590 1940
s 6253
= 7 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 5
= 2474 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
s 5241
= 179 6268
imp 6269 89
all 6270
imp 6271 89
= 1894 5241
imp 6273 89
all 6274
imp 6275 89
imp 6276 1903
imp 6277 89
imp 6278 89
imp 1893 6279
imp 6280 89
imp 6281 2052
imp 6281 89
imp 6283 2101
imp 6284 89
imp 6282 6285
imp 6286 89
imp 317 6287
imp 6272 6288
all 6289
all 6290
imp 6291 89
imp 1871 6292
imp 6293 89
imp 6294 89
imp 1870 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6267 6309
imp 6252 6310
imp 6237 6311
all 6312
all 6313
all 6314
* 3396 2553
s 6316
= 5765 6317
imp 6318 89
all 6319
imp 6320 89
* 1 6317
+ 6322 1913
= 1737 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6321 6328
imp 6329 89
imp 6166 2150
all 6331
all 6332
imp 6333 89
imp 5707 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6330 6343
imp 6344 89
imp 6345 89
imp 6315 6346
imp 6347 89
imp 6348 89
imp 6233 6349
imp 6350 89
imp 6351 89
imp 6218 6352
imp 6353 89
= 367 2474
imp 6355 89
all 6356
imp 6357 89
= 440 1940
imp 6359 89
all 6360
imp 6361 89
+ 4466 1
= 6363 3396
imp 6364 89
all 6365
imp 6366 89
* 1940 1
= 6368 2474
imp 6369 89
all 6370
imp 6371 89
imp 5593 2364
all 6373
all 6374
= 4669 5598
imp 6376 89
all 6377
imp 6378 89
+ 5603 1872
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 6387 89
imp 6375 6388
imp 6389 89
imp 6390 89
imp 382 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
= 179 1737
imp 6400 89
all 6401
imp 6402 89
imp 6403 2364
all 6404
all 6405
* 1873 5
s 6407
= 5765 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 1913
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 89
imp 6406 6422
imp 6423 89
imp 6424 89
imp 382 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
= 2533 2474
imp 6434 89
all 6435
imp 6436 89
+ 1966 51
s 6438
+ 6439 1
= 6440 5598
imp 6441 89
all 6442
imp 6443 89
+ 5603 6438
= 17 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6444 6450
imp 6451 89
imp 6452 89
imp 5596 6453
imp 6454 89
imp 6455 89
imp 382 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
= 440 1915
imp 6465 89
all 6466
imp 6467 89
* 1910 1933
s 6469
= 2196 6470
imp 6471 89
all 6472
imp 6473 89
* 1 6470
+ 6475 1951
= 1940 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6474 6481
imp 6482 89
+ 1915 2220
* 6484 6484
+ 6485 1915
+ 1911 6486
* 6487 6487
+ 6488 1911
s 6489
+ 6490 1
= 6491 5598
imp 6492 89
all 6493
imp 6494 89
+ 5603 6489
= 17 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6495 6501
imp 6502 89
imp 6503 89
imp 6483 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 179 2584
imp 6513 89
all 6514
imp 6515 89
imp 6516 4487
all 6517
all 6518
* 6162 5
s 6520
= 411 6521
imp 6522 89
all 6523
imp 6524 89
* 1 6521
+ 6526 122
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6525 6532
imp 6533 89
imp 6534 89
imp 6519 6535
imp 6536 89
imp 6537 89
imp 382 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 4873
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
= 7 1909
imp 6552 89
all 6553
imp 6554 89
imp 957 2496
all 6556
all 6557
imp 6558 1034
imp 6559 89
imp 6560 89
imp 382 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 4901
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6555 6575
imp 654 6576
all 6577
= 8 1911
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6578 6583
imp 6584 89
imp 6585 89
imp 6551 6586
imp 6587 89
imp 6588 89
imp 1497 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6512 6594
imp 6468 6595
imp 6464 6596
imp 6437 6597
imp 6433 6598
imp 6399 6599
imp 6372 6600
imp 6367 6601
imp 6362 6602
imp 6358 6603
imp 6354 6604
imp 3856 6605
imp 3814 6606
imp 3802 6607
imp 3290 6608
imp 2968 6609
imp 2848 6610
imp 2472 6611
all 6612
all 6613
all 6614
= 1737 1730
v n31
* 5 6617
s 6618
+ 6619 1
= 6620 393
imp 6621 89
all 6622
imp 6623 89
+ 398 6618
= 137 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6624 6630
imp 6631 89
imp 317 6632
imp 1175 6633
all 6634
all 6635
imp 6636 1194
imp 6637 89
imp 6638 89
imp 382 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 1796
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 317 6655
imp 4577 6656
all 6657
all 6658
imp 6659 89
imp 6616 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
* 51 1737
s 6669
= 4965 6670
imp 6671 89
all 6672
imp 6673 89
* 1 6670
+ 6675 2553
= 1933 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6674 6681
imp 6682 89
= 411 4818
imp 6684 89
all 6685
imp 6686 89
* 271 2474
s 6688
= 179 6689
imp 6690 89
all 6691
imp 6692 89
* 1 6689
+ 6694 17
= 1909 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
* 1590 2474
s 6703
= 7 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 5
= 1909 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
s 5713
= 179 6718
imp 6719 89
all 6720
imp 6721 89
= 1894 5713
imp 6723 89
all 6724
imp 6725 89
imp 6726 1903
imp 6727 89
imp 6728 89
imp 1893 6729
imp 6730 89
imp 6731 2052
imp 6731 89
imp 6733 2101
imp 6734 89
imp 6732 6735
imp 6736 89
imp 317 6737
imp 6722 6738
all 6739
all 6740
imp 6741 89
imp 1871 6742
imp 6743 89
imp 6744 89
imp 1870 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6717 6759
imp 6702 6760
imp 6687 6761
all 6762
all 6763
all 6764
* 4466 1737
s 6766
= 4669 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 1872
= 1933 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
imp 4577 2150
all 6781
all 6782
imp 6783 89
imp 6161 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6780 6793
imp 6794 89
imp 6795 89
imp 6765 6796
imp 6797 89
imp 6798 89
imp 6683 6799
imp 6800 89
imp 6801 89
imp 6668 6802
imp 6803 89
= 367 1909
imp 6805 89
all 6806
imp 6807 89
= 440 2474
imp 6809 89
all 6810
imp 6811 89
+ 2475 1
= 6813 4466
imp 6814 89
all 6815
imp 6816 89
* 2474 1
= 6818 1909
imp 6819 89
all 6820
imp 6821 89
imp 6066 2364
all 6823
all 6824
= 4965 6071
imp 6826 89
all 6827
imp 6828 89
+ 6076 2553
= 17 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6829 6835
imp 6836 89
imp 6837 89
imp 6825 6838
imp 6839 89
imp 6840 89
imp 382 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
= 179 1933
imp 6850 89
all 6851
imp 6852 89
imp 6853 2364
all 6854
all 6855
* 2689 5
s 6857
= 4669 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 1872
= 17 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
imp 6871 89
imp 6856 6872
imp 6873 89
imp 6874 89
imp 382 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
= 5293 1909
imp 6884 89
all 6885
imp 6886 89
+ 1913 51
s 6888
+ 6889 1
= 6890 6071
imp 6891 89
all 6892
imp 6893 89
+ 6076 6888
= 17 6895
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 6894 6900
imp 6901 89
imp 6902 89
imp 6069 6903
imp 6904 89
imp 6905 89
imp 382 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
= 440 1911
imp 6915 89
all 6916
imp 6917 89
* 5708 1940
s 6919
= 2196 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 1951
= 2474 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
+ 1966 2223
* 6934 6934
+ 6935 1966
s 6936
+ 6937 1
= 6938 6071
imp 6939 89
all 6940
imp 6941 89
+ 6076 6936
= 17 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6942 6948
imp 6949 89
imp 6950 89
imp 6933 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
= 179 4471
imp 6960 89
all 6961
imp 6962 89
imp 6963 2496
all 6964
all 6965
* 4573 5
s 6967
= 411 6968
imp 6969 89
all 6970
imp 6971 89
* 1 6968
+ 6973 122
= 17 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
imp 6981 89
imp 6966 6982
imp 6983 89
imp 6984 89
imp 382 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 4873
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
= 7 4818
imp 6999 89
all 7000
imp 7001 89
imp 957 5257
all 7003
all 7004
imp 7005 1034
imp 7006 89
imp 7007 89
imp 382 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 4901
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7002 7022
imp 654 7023
all 7024
= 8 1966
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7025 7030
imp 7031 89
imp 7032 89
imp 6998 7033
imp 7034 89
imp 7035 89
imp 1497 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 6959 7041
imp 6918 7042
imp 6914 7043
imp 6887 7044
imp 6883 7045
imp 6849 7046
imp 6822 7047
imp 6817 7048
imp 6812 7049
imp 6808 7050
imp 6804 7051
imp 3856 7052
imp 3814 7053
imp 3802 7054
imp 3290 7055
imp 2968 7056
imp 2848 7057
imp 2472 7058
all 7059
all 7060
all 7061
all 7062
= 1933 1730
v n32
* 5 7065
s 7066
+ 7067 1
= 7068 393
imp 7069 89
all 7070
imp 7071 89
+ 398 7066
= 137 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
imp 317 7080
imp 1175 7081
all 7082
all 7083
imp 7084 1194
imp 7085 89
imp 7086 89
imp 382 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 1796
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 317 7103
imp 2589 7104
all 7105
all 7106
imp 7107 89
imp 7064 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
* 51 1933
s 7117
= 5438 7118
imp 7119 89
all 7120
imp 7121 89
* 1 7118
+ 7123 1737
= 1940 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7122 7129
imp 7130 89
= 411 2265
imp 7132 89
all 7133
imp 7134 89
* 271 1909
s 7136
= 179 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 17
= 4818 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
* 1590 1909
s 7151
= 7 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 5
= 4818 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
s 6167
= 179 7166
imp 7167 89
all 7168
imp 7169 89
= 1894 6167
imp 7171 89
all 7172
imp 7173 89
imp 7174 1903
imp 7175 89
imp 7176 89
imp 1893 7177
imp 7178 89
imp 7179 2052
imp 7179 89
imp 7181 2101
imp 7182 89
imp 7180 7183
imp 7184 89
imp 317 7185
imp 7170 7186
all 7187
all 7188
imp 7189 89
imp 1871 7190
imp 7191 89
imp 7192 89
imp 1870 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7165 7207
imp 7150 7208
imp 7135 7209
all 7210
all 7211
all 7212
* 2475 1933
s 7214
= 4965 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 2553
= 1940 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
imp 2589 2150
all 7229
all 7230
imp 7231 89
imp 6616 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7228 7241
imp 7242 89
imp 7243 89
imp 7213 7244
imp 7245 89
imp 7246 89
imp 7131 7247
imp 7248 89
imp 7249 89
imp 7116 7250
imp 7251 89
= 367 4818
imp 7253 89
all 7254
imp 7255 89
= 440 1909
imp 7257 89
all 7258
imp 7259 89
+ 1910 1
= 7261 2475
imp 7262 89
all 7263
imp 7264 89
* 1909 1
= 7266 4818
imp 7267 89
all 7268
imp 7269 89
imp 6516 2364
all 7271
all 7272
= 5438 6521
imp 7274 89
all 7275
imp 7276 89
+ 6526 1737
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 7273 7286
imp 7287 89
imp 7288 89
imp 382 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
= 4965 4687
imp 7298 89
all 7299
imp 7300 89
+ 4692 2553
= 17 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
imp 7309 89
imp 4685 7310
imp 7311 89
imp 7312 89
imp 382 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
= 5765 4818
imp 7322 89
all 7323
imp 7324 89
+ 1872 51
s 7326
+ 7327 1
= 7328 6521
imp 7329 89
all 7330
imp 7331 89
+ 6526 7326
= 17 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 7340 89
imp 6519 7341
imp 7342 89
imp 7343 89
imp 382 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
= 440 1966
imp 7353 89
all 7354
imp 7355 89
* 6162 2474
s 7357
= 2196 7358
imp 7359 89
all 7360
imp 7361 89
* 1 7358
+ 7363 1951
= 1909 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7362 7369
imp 7370 89
= 2228 6521
imp 7372 89
all 7373
imp 7374 89
+ 6526 2226
= 17 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7375 7381
imp 7382 89
imp 7383 89
imp 7371 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
= 179 2480
imp 7393 89
all 7394
imp 7395 89
imp 7396 5257
all 7397
all 7398
* 2585 5
s 7400
= 411 7401
imp 7402 89
all 7403
imp 7404 89
* 1 7401
+ 7406 122
= 17 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7405 7412
imp 7413 89
imp 7414 89
imp 7399 7415
imp 7416 89
imp 7417 89
imp 382 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 4873
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
= 7 2265
imp 7432 89
all 7433
imp 7434 89
imp 957 5729
all 7436
all 7437
imp 7438 1034
imp 7439 89
imp 7440 89
imp 382 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 4901
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7435 7455
imp 654 7456
all 7457
= 8 1913
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7458 7463
imp 7464 89
imp 7465 89
imp 7431 7466
imp 7467 89
imp 7468 89
imp 1497 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7392 7474
imp 7356 7475
imp 7352 7476
imp 7325 7477
imp 7321 7478
imp 7297 7479
imp 7270 7480
imp 7265 7481
imp 7260 7482
imp 7256 7483
imp 7252 7484
imp 3856 7485
imp 3814 7486
imp 3802 7487
imp 3290 7488
imp 2968 7489
imp 2848 7490
imp 2472 7491
all 7492
all 7493
all 7494
all 7495
all 7496
= 1940 1730
v n33
* 5 7499
s 7500
+ 7501 1
= 7502 393
imp 7503 89
all 7504
imp 7505 89
+ 398 7500
= 137 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7506 7512
imp 7513 89
imp 317 7514
imp 1175 7515
all 7516
all 7517
imp 7518 1194
imp 7519 89
imp 7520 89
imp 382 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 1796
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 317 7537
imp 5347 7538
all 7539
all 7540
imp 7541 89
imp 7498 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
* 51 1940
s 7551
= 5910 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 1933
= 2474 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
= 411 4572
imp 7566 89
all 7567
imp 7568 89
* 271 4818
s 7570
= 179 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 17
= 2265 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
* 1590 4818
s 7585
= 7 7586
imp 7587 89
all 7588
imp 7589 89
* 1 7586
+ 7591 5
= 2265 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7590 7597
imp 7598 89
s 6617
= 179 7600
imp 7601 89
all 7602
imp 7603 89
= 1894 6617
imp 7605 89
all 7606
imp 7607 89
imp 7608 1903
imp 7609 89
imp 7610 89
imp 1893 7611
imp 7612 89
imp 7613 2052
imp 7613 89
imp 7615 2101
imp 7616 89
imp 7614 7617
imp 7618 89
imp 317 7619
imp 7604 7620
all 7621
all 7622
imp 7623 89
imp 1871 7624
imp 7625 89
imp 7626 89
imp 1870 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7599 7641
imp 7584 7642
imp 7569 7643
all 7644
all 7645
all 7646
* 1910 1940
s 7648
= 5438 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 1737
= 2474 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
imp 5347 2150
all 7663
all 7664
imp 7665 89
imp 7064 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7662 7675
imp 7676 89
imp 7677 89
imp 7647 7678
imp 7679 89
imp 7680 89
imp 7565 7681
imp 7682 89
imp 7683 89
imp 7550 7684
imp 7685 89
= 367 2265
imp 7687 89
all 7688
imp 7689 89
= 440 4818
imp 7691 89
all 7692
imp 7693 89
+ 5708 1
= 7695 1910
imp 7696 89
all 7697
imp 7698 89
* 4818 1
= 7700 2265
imp 7701 89
all 7702
imp 7703 89
imp 6963 2364
all 7705
all 7706
= 5910 6968
imp 7708 89
all 7709
imp 7710 89
+ 6973 1933
= 17 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
imp 7719 89
imp 7707 7720
imp 7721 89
imp 7722 89
imp 382 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
= 5438 4983
imp 7732 89
all 7733
imp 7734 89
+ 4988 1737
= 17 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 89
imp 4981 7744
imp 7745 89
imp 7746 89
imp 382 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
= 4669 2265
imp 7756 89
all 7757
imp 7758 89
= 4753 6968
imp 7760 89
all 7761
imp 7762 89
+ 6973 4751
= 17 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7763 7769
imp 7770 89
imp 7771 89
imp 6966 7772
imp 7773 89
imp 7774 89
imp 382 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
* 4573 1909
s 7784
= 2196 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 1951
= 4818 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
= 2228 6968
imp 7799 89
all 7800
imp 7801 89
+ 6973 2226
= 17 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 89
imp 7798 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
= 179 5241
imp 7820 89
all 7821
imp 7822 89
imp 7823 5729
all 7824
all 7825
* 5343 5
s 7827
= 411 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 122
= 17 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
imp 7841 89
imp 7826 7842
imp 7843 89
imp 7844 89
imp 382 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 4873
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
= 7 4572
imp 7859 89
all 7860
imp 7861 89
imp 957 6183
all 7863
all 7864
imp 7865 1034
imp 7866 89
imp 7867 89
imp 382 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 4901
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 7862 7882
imp 654 7883
all 7884
imp 7885 4915
imp 7886 89
imp 7887 89
imp 7858 7888
imp 7889 89
imp 7890 89
imp 1497 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7819 7896
imp 2188 7897
imp 7783 7898
imp 7759 7899
imp 7755 7900
imp 7731 7901
imp 7704 7902
imp 7699 7903
imp 7694 7904
imp 7690 7905
imp 7686 7906
imp 3856 7907
imp 3814 7908
imp 3802 7909
imp 3290 7910
imp 2968 7911
imp 2848 7912
imp 2472 7913
all 7914
all 7915
all 7916
all 7917
all 7918
all 7919
= 2474 1730
v n34
* 5 7922
s 7923
+ 7924 1
= 7925 393
imp 7926 89
all 7927
imp 7928 89
+ 398 7923
= 137 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 317 7937
imp 1175 7938
all 7939
all 7940
imp 7941 1194
imp 7942 89
imp 7943 89
imp 382 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 1796
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 317 7960
imp 5819 7961
all 7962
all 7963
imp 7964 89
imp 7921 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
* 51 2474
s 7974
= 6363 7975
imp 7976 89
all 7977
imp 7978 89
* 1 7975
+ 7980 1940
= 1909 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7979 7986
imp 7987 89
= 411 2584
imp 7989 89
all 7990
imp 7991 89
* 271 2265
s 7993
= 179 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 17
= 4572 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
* 1590 2265
s 8008
= 7 8009
imp 8010 89
all 8011
imp 8012 89
* 1 8009
+ 8014 5
= 4572 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8013 8020
imp 8021 89
s 7065
= 179 8023
imp 8024 89
all 8025
imp 8026 89
= 1894 7065
imp 8028 89
all 8029
imp 8030 89
imp 8031 1903
imp 8032 89
imp 8033 89
imp 1893 8034
imp 8035 89
imp 8036 2052
imp 8036 89
imp 8038 2101
imp 8039 89
imp 8037 8040
imp 8041 89
imp 317 8042
imp 8027 8043
all 8044
all 8045
imp 8046 89
imp 1871 8047
imp 8048 89
imp 8049 89
imp 1870 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8022 8064
imp 8007 8065
imp 7992 8066
all 8067
all 8068
all 8069
* 5708 2474
s 8071
= 5910 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 1933
= 1909 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
imp 5819 2150
all 8086
all 8087
imp 8088 89
imp 7498 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8085 8098
imp 8099 89
imp 8100 89
imp 8070 8101
imp 8102 89
imp 8103 89
imp 7988 8104
imp 8105 89
imp 8106 89
imp 7973 8107
imp 8108 89
= 367 4572
imp 8110 89
all 8111
imp 8112 89
= 440 2265
imp 8114 89
all 8115
imp 8116 89
+ 6162 1
= 8118 5708
imp 8119 89
all 8120
imp 8121 89
* 2265 1
= 8123 4572
imp 8124 89
all 8125
imp 8126 89
imp 7396 2364
all 8128
all 8129
= 6363 7401
imp 8131 89
all 8132
imp 8133 89
+ 7406 1940
= 17 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
imp 8142 89
imp 8130 8143
imp 8144 89
imp 8145 89
imp 382 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
= 2679 4839
imp 8155 89
all 8156
imp 8157 89
+ 4844 1244
= 17 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8158 8164
imp 8165 89
imp 8166 89
imp 5450 8167
imp 8168 89
imp 8169 89
imp 382 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
= 2180 4572
imp 8179 89
all 8180
imp 8181 89
= 4753 7401
imp 8183 89
all 8184
imp 8185 89
+ 7406 4751
= 17 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8186 8192
imp 8193 89
imp 8194 89
imp 7399 8195
imp 8196 89
imp 8197 89
imp 382 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
* 2585 4818
s 8207
= 2196 8208
imp 8209 89
all 8210
imp 8211 89
* 1 8208
+ 8213 1951
= 2265 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8212 8219
imp 8220 89
= 2228 7401
imp 8222 89
all 8223
imp 8224 89
+ 7406 2226
= 17 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
imp 8233 89
imp 8221 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
= 179 5713
imp 8243 89
all 8244
imp 8245 89
imp 8246 6183
all 8247
all 8248
* 5815 5
s 8250
= 411 8251
imp 8252 89
all 8253
imp 8254 89
* 1 8251
+ 8256 122
= 17 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 8255 8262
imp 8263 89
imp 8264 89
imp 8249 8265
imp 8266 89
imp 8267 89
imp 382 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 4873
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
= 7 2584
imp 8282 89
all 8283
imp 8284 89
imp 957 6633
all 8286
all 8287
imp 8288 1034
imp 8289 89
imp 8290 89
imp 382 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 4901
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8285 8305
imp 654 8306
all 8307
imp 8308 4915
imp 8309 89
imp 8310 89
imp 8281 8311
imp 8312 89
imp 8313 89
imp 1497 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8242 8319
imp 2188 8320
imp 8206 8321
imp 8182 8322
imp 8178 8323
imp 8154 8324
imp 8127 8325
imp 8122 8326
imp 8117 8327
imp 8113 8328
imp 8109 8329
imp 3856 8330
imp 3814 8331
imp 3802 8332
imp 3290 8333
imp 2968 8334
imp 2848 8335
imp 2472 8336
all 8337
all 8338
all 8339
all 8340
all 8341
all 8342
all 8343
= 1909 1730
v n35
* 5 8346
s 8347
+ 8348 1
= 8349 393
imp 8350 89
all 8351
imp 8352 89
+ 398 8347
= 137 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8353 8359
imp 8360 89
imp 317 8361
imp 1175 8362
all 8363
all 8364
imp 8365 1194
imp 8366 89
imp 8367 89
imp 382 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 1796
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 317 8384
imp 6272 8385
all 8386
all 8387
imp 8388 89
imp 8345 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
* 51 1909
s 8398
= 6813 8399
imp 8400 89
all 8401
imp 8402 89
* 1 8399
+ 8404 2474
= 4818 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8403 8410
imp 8411 89
= 411 4471
imp 8413 89
all 8414
imp 8415 89
* 271 4572
s 8417
= 179 8418
imp 8419 89
all 8420
imp 8421 89
* 1 8418
+ 8423 17
= 2584 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8422 8429
imp 8430 89
* 1590 4572
s 8432
= 7 8433
imp 8434 89
all 8435
imp 8436 89
* 1 8433
+ 8438 5
= 2584 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 8437 8444
imp 8445 89
s 7499
= 179 8447
imp 8448 89
all 8449
imp 8450 89
= 1894 7499
imp 8452 89
all 8453
imp 8454 89
imp 8455 1903
imp 8456 89
imp 8457 89
imp 1893 8458
imp 8459 89
imp 8460 2052
imp 8460 89
imp 8462 2101
imp 8463 89
imp 8461 8464
imp 8465 89
imp 317 8466
imp 8451 8467
all 8468
all 8469
imp 8470 89
imp 1871 8471
imp 8472 89
imp 8473 89
imp 1870 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8446 8488
imp 8431 8489
imp 8416 8490
all 8491
all 8492
all 8493
* 6162 1909
s 8495
= 6363 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 1940
= 4818 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
imp 6272 2150
all 8510
all 8511
imp 8512 89
imp 7921 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8509 8522
imp 8523 89
imp 8524 89
imp 8494 8525
imp 8526 89
imp 8527 89
imp 8412 8528
imp 8529 89
imp 8530 89
imp 8397 8531
imp 8532 89
= 367 2584
imp 8534 89
all 8535
imp 8536 89
= 440 4572
imp 8538 89
all 8539
imp 8540 89
+ 4573 1
= 8542 6162
imp 8543 89
all 8544
imp 8545 89
* 4572 1
= 8547 2584
imp 8548 89
all 8549
imp 8550 89
imp 7823 2364
all 8552
all 8553
= 2634 7828
imp 8555 89
all 8556
imp 8557 89
+ 7833 1915
= 17 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 8566 89
imp 8554 8567
imp 8568 89
imp 8569 89
imp 382 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
= 2180 2584
imp 8579 89
all 8580
imp 8581 89
= 4753 7828
imp 8583 89
all 8584
imp 8585 89
+ 7833 4751
= 17 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8586 8592
imp 8593 89
imp 8594 89
imp 7826 8595
imp 8596 89
imp 8597 89
imp 382 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
* 5343 2265
s 8607
= 2196 8608
imp 8609 89
all 8610
imp 8611 89
* 1 8608
+ 8613 1951
= 4572 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
= 2228 7828
imp 8622 89
all 8623
imp 8624 89
+ 7833 2226
= 17 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
imp 8633 89
imp 8621 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
= 179 6167
imp 8643 89
all 8644
imp 8645 89
imp 8646 6633
all 8647
all 8648
* 6268 5
s 8650
= 411 8651
imp 8652 89
all 8653
imp 8654 89
* 1 8651
+ 8656 122
= 17 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8655 8662
imp 8663 89
imp 8664 89
imp 8649 8665
imp 8666 89
imp 8667 89
imp 382 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 4873
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
= 7 4471
imp 8682 89
all 8683
imp 8684 89
imp 957 7081
all 8686
all 8687
imp 8688 1034
imp 8689 89
imp 8690 89
imp 382 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8699 4901
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8685 8705
imp 654 8706
all 8707
imp 8708 4915
imp 8709 89
imp 8710 89
imp 8681 8711
imp 8712 89
imp 8713 89
imp 1497 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8642 8719
imp 2188 8720
imp 8606 8721
imp 8582 8722
imp 4743 8723
imp 8578 8724
imp 8551 8725
imp 8546 8726
imp 8541 8727
imp 8537 8728
imp 8533 8729
imp 3856 8730
imp 3814 8731
imp 3802 8732
imp 3290 8733
imp 2968 8734
imp 2848 8735
imp 2472 8736
all 8737
all 8738
all 8739
all 8740
all 8741
all 8742
all 8743
all 8744
= 4818 1730
v n36
* 5 8747
s 8748
+ 8749 1
= 8750 393
imp 8751 89
all 8752
imp 8753 89
+ 398 8748
= 137 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8754 8760
imp 8761 89
imp 317 8762
imp 1175 8763
all 8764
all 8765
imp 8766 1194
imp 8767 89
imp 8768 89
imp 382 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 1796
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 317 8785
imp 6722 8786
all 8787
all 8788
imp 8789 89
imp 8746 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
* 51 4818
s 8799
= 7261 8800
imp 8801 89
all 8802
imp 8803 89
* 1 8800
+ 8805 1909
= 2265 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8804 8811
imp 8812 89
= 411 2480
imp 8814 89
all 8815
imp 8816 89
* 271 2584
s 8818
= 179 8819
imp 8820 89
all 8821
imp 8822 89
* 1 8819
+ 8824 17
= 4471 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
* 1590 2584
s 8833
= 7 8834
imp 8835 89
all 8836
imp 8837 89
* 1 8834
+ 8839 5
= 4471 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8838 8845
imp 8846 89
s 7922
= 179 8848
imp 8849 89
all 8850
imp 8851 89
= 1894 7922
imp 8853 89
all 8854
imp 8855 89
imp 8856 1903
imp 8857 89
imp 8858 89
imp 1893 8859
imp 8860 89
imp 8861 2052
imp 8861 89
imp 8863 2101
imp 8864 89
imp 8862 8865
imp 8866 89
imp 317 8867
imp 8852 8868
all 8869
all 8870
imp 8871 89
imp 1871 8872
imp 8873 89
imp 8874 89
imp 1870 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8847 8889
imp 8832 8890
imp 8817 8891
all 8892
all 8893
all 8894
* 4573 4818
s 8896
= 2679 8897
imp 8898 89
all 8899
imp 8900 89
* 1 8897
+ 8902 1244
= 2265 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8901 8908
imp 8909 89
imp 6722 2150
all 8911
all 8912
imp 8913 89
imp 4636 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8910 8923
imp 8924 89
imp 8925 89
imp 8895 8926
imp 8927 89
imp 8928 89
imp 8813 8929
imp 8930 89
imp 8931 89
imp 8798 8932
imp 8933 89
= 367 4471
imp 8935 89
all 8936
imp 8937 89
= 440 2584
imp 8939 89
all 8940
imp 8941 89
+ 2585 1
= 8943 4573
imp 8944 89
all 8945
imp 8946 89
* 2584 1
= 8948 4471
imp 8949 89
all 8950
imp 8951 89
imp 8246 2364
all 8953
all 8954
= 2634 8251
imp 8956 89
all 8957
imp 8958 89
+ 8256 1915
= 17 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8959 8965
imp 8966 89
imp 8967 89
imp 8955 8968
imp 8969 89
imp 8970 89
imp 382 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
= 2180 4471
imp 8980 89
all 8981
imp 8982 89
= 4753 8251
imp 8984 89
all 8985
imp 8986 89
+ 8256 4751
= 17 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8987 8993
imp 8994 89
imp 8995 89
imp 8249 8996
imp 8997 89
imp 8998 89
imp 382 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
* 5815 4572
s 9008
= 2196 9009
imp 9010 89
all 9011
imp 9012 89
* 1 9009
+ 9014 1951
= 2584 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9013 9020
imp 9021 89
= 2228 8251
imp 9023 89
all 9024
imp 9025 89
+ 8256 2226
= 17 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9026 9032
imp 9033 89
imp 9034 89
imp 9022 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
= 179 6617
imp 9044 89
all 9045
imp 9046 89
imp 9047 7081
all 9048
all 9049
* 6718 5
s 9051
= 411 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 122
= 17 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
imp 9065 89
imp 9050 9066
imp 9067 89
imp 9068 89
imp 382 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 4873
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
= 7 2480
imp 9083 89
all 9084
imp 9085 89
imp 957 7515
all 9087
all 9088
imp 9089 1034
imp 9090 89
imp 9091 89
imp 382 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 4901
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9086 9106
imp 654 9107
all 9108
imp 9109 4915
imp 9110 89
imp 9111 89
imp 9082 9112
imp 9113 89
imp 9114 89
imp 1497 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9043 9120
imp 2188 9121
imp 9007 9122
imp 8983 9123
imp 4743 9124
imp 8979 9125
imp 8952 9126
imp 8947 9127
imp 8942 9128
imp 8938 9129
imp 8934 9130
imp 3856 9131
imp 3814 9132
imp 3802 9133
imp 3290 9134
imp 2968 9135
imp 2848 9136
imp 2472 9137
all 9138
all 9139
all 9140
all 9141
all 9142
all 9143
all 9144
all 9145
all 9146
v n37
* 5 9148
s 9149
+ 9150 1
= 9151 393
imp 9152 89
all 9153
imp 9154 89
+ 398 9149
= 137 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9155 9161
imp 9162 89
imp 317 9163
imp 1175 9164
all 9165
all 9166
imp 9167 1194
imp 9168 89
imp 9169 89
imp 382 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 1796
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 317 9186
imp 7170 9187
all 9188
all 9189
imp 9190 89
imp 2650 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
* 51 2265
s 9200
= 2634 9201
imp 9202 89
all 9203
imp 9204 89
* 1 9201
+ 9206 1915
= 4572 9207
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 9205 9212
imp 9213 89
= 411 5241
imp 9215 89
all 9216
imp 9217 89
* 271 4471
s 9219
= 179 9220
imp 9221 89
all 9222
imp 9223 89
* 1 9220
+ 9225 17
= 2480 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9224 9231
imp 9232 89
* 1590 4471
s 9234
= 7 9235
imp 9236 89
all 9237
imp 9238 89
* 1 9235
+ 9240 5
= 2480 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9239 9246
imp 9247 89
s 8346
= 179 9249
imp 9250 89
all 9251
imp 9252 89
= 1894 8346
imp 9254 89
all 9255
imp 9256 89
imp 9257 1903
imp 9258 89
imp 9259 89
imp 1893 9260
imp 9261 89
imp 9262 2052
imp 9262 89
imp 9264 2101
imp 9265 89
imp 9263 9266
imp 9267 89
imp 317 9268
imp 9253 9269
all 9270
all 9271
imp 9272 89
imp 1871 9273
imp 9274 89
imp 9275 89
imp 1870 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9248 9290
imp 9233 9291
imp 9218 9292
all 9293
all 9294
all 9295
* 2585 2265
s 9297
= 2679 9298
imp 9299 89
all 9300
imp 9301 89
* 1 9298
+ 9303 1244
= 4572 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9302 9309
imp 9310 89
imp 7170 2150
all 9312
all 9313
imp 9314 89
imp 4636 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9311 9324
imp 9325 89
imp 9326 89
imp 9296 9327
imp 9328 89
imp 9329 89
imp 9214 9330
imp 9331 89
imp 9332 89
imp 9199 9333
imp 9334 89
= 367 2480
imp 9336 89
all 9337
imp 9338 89
= 440 4471
imp 9340 89
all 9341
imp 9342 89
+ 5343 1
= 9344 2585
imp 9345 89
all 9346
imp 9347 89
* 4471 1
= 9349 2480
imp 9350 89
all 9351
imp 9352 89
imp 8646 2364
all 9354
all 9355
= 2634 8651
imp 9357 89
all 9358
imp 9359 89
+ 8656 1915
= 17 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9360 9366
imp 9367 89
imp 9368 89
imp 9356 9369
imp 9370 89
imp 9371 89
imp 382 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
= 2180 2480
imp 9381 89
all 9382
imp 9383 89
= 4753 8651
imp 9385 89
all 9386
imp 9387 89
+ 8656 4751
= 17 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9388 9394
imp 9395 89
imp 9396 89
imp 8649 9397
imp 9398 89
imp 9399 89
imp 382 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
* 6268 2584
s 9409
= 2196 9410
imp 9411 89
all 9412
imp 9413 89
* 1 9410
+ 9415 1951
= 4471 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
= 2228 8651
imp 9424 89
all 9425
imp 9426 89
+ 8656 2226
= 17 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 9427 9433
imp 9434 89
imp 9435 89
imp 9423 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
= 179 7065
imp 9445 89
all 9446
imp 9447 89
imp 9448 7515
all 9449
all 9450
* 7166 5
s 9452
= 411 9453
imp 9454 89
all 9455
imp 9456 89
* 1 9453
+ 9458 122
= 17 9459
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 9457 9464
imp 9465 89
imp 9466 89
imp 9451 9467
imp 9468 89
imp 9469 89
imp 382 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 4873
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
= 7 5241
imp 9484 89
all 9485
imp 9486 89
imp 957 7938
all 9488
all 9489
imp 9490 1034
imp 9491 89
imp 9492 89
imp 382 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 4901
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9487 9507
imp 654 9508
all 9509
imp 9510 4915
imp 9511 89
imp 9512 89
imp 9483 9513
imp 9514 89
imp 9515 89
imp 1497 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9444 9521
imp 2188 9522
imp 9408 9523
imp 9384 9524
imp 4743 9525
imp 9380 9526
imp 9353 9527
imp 9348 9528
imp 9343 9529
imp 9339 9530
imp 9335 9531
imp 3856 9532
imp 3814 9533
imp 3802 9534
imp 3290 9535
imp 2968 9536
imp 2848 9537
imp 2472 9538
all 9539
all 9540
all 9541
all 9542
all 9543
all 9544
all 9545
all 9546
all 9547
all 9548
v n38
* 5 9550
s 9551
+ 9552 1
= 9553 393
imp 9554 89
all 9555
imp 9556 89
+ 398 9551
= 137 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 317 9565
imp 1175 9566
all 9567
all 9568
imp 9569 1194
imp 9570 89
imp 9571 89
imp 382 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 1796
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 317 9588
imp 7604 9589
all 9590
all 9591
imp 9592 89
imp 2650 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
= 2584 4530
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 4528 9606
imp 9607 89
= 411 5713
imp 9609 89
all 9610
imp 9611 89
= 5241 4549
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 4547 9617
imp 9618 89
= 5241 4564
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 4562 9624
imp 9625 89
s 8747
= 179 9627
imp 9628 89
all 9629
imp 9630 89
= 1894 8747
imp 9632 89
all 9633
imp 9634 89
imp 9635 1903
imp 9636 89
imp 9637 89
imp 1893 9638
imp 9639 89
imp 9640 2052
imp 9640 89
imp 9642 2101
imp 9643 89
imp 9641 9644
imp 9645 89
imp 317 9646
imp 9631 9647
all 9648
all 9649
imp 9650 89
imp 1871 9651
imp 9652 89
imp 9653 89
imp 1870 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9626 9668
imp 9619 9669
imp 9612 9670
all 9671
all 9672
all 9673
* 5343 1911
s 9675
= 2679 9676
imp 9677 89
all 9678
imp 9679 89
* 1 9676
+ 9681 1244
= 2584 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9680 9687
imp 9688 89
imp 7604 2150
all 9690
all 9691
imp 9692 89
imp 4636 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9689 9702
imp 9703 89
imp 9704 89
imp 9674 9705
imp 9706 89
imp 9707 89
imp 9608 9708
imp 9709 89
imp 9710 89
imp 9601 9711
imp 9712 89
= 367 5241
imp 9714 89
all 9715
imp 9716 89
= 440 2480
imp 9718 89
all 9719
imp 9720 89
+ 5815 1
= 9722 5343
imp 9723 89
all 9724
imp 9725 89
* 2480 1
= 9727 5241
imp 9728 89
all 9729
imp 9730 89
imp 9047 2364
all 9732
all 9733
= 2634 9052
imp 9735 89
all 9736
imp 9737 89
+ 9057 1915
= 17 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
imp 9746 89
imp 9734 9747
imp 9748 89
imp 9749 89
imp 382 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
= 2180 5241
imp 9759 89
all 9760
imp 9761 89
= 4753 9052
imp 9763 89
all 9764
imp 9765 89
+ 9057 4751
= 17 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9766 9772
imp 9773 89
imp 9774 89
imp 9050 9775
imp 9776 89
imp 9777 89
imp 382 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
* 6718 1913
s 9787
= 2196 9788
imp 9789 89
all 9790
imp 9791 89
* 1 9788
+ 9793 1951
= 2480 9794
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 9792 9799
imp 9800 89
= 2228 9052
imp 9802 89
all 9803
imp 9804 89
+ 9057 2226
= 17 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
imp 9813 89
imp 9801 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
= 179 7499
imp 9823 89
all 9824
imp 9825 89
imp 9826 7938
all 9827
all 9828
* 7600 5
s 9830
= 411 9831
imp 9832 89
all 9833
imp 9834 89
* 1 9831
+ 9836 122
= 17 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9835 9842
imp 9843 89
imp 9844 89
imp 9829 9845
imp 9846 89
imp 9847 89
imp 382 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 4873
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
= 7 5713
imp 9862 89
all 9863
imp 9864 89
imp 957 8362
all 9866
all 9867
imp 9868 1034
imp 9869 89
imp 9870 89
imp 382 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 4901
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 9865 9885
imp 654 9886
all 9887
imp 9888 4915
imp 9889 89
imp 9890 89
imp 9861 9891
imp 9892 89
imp 9893 89
imp 1497 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9822 9899
imp 2188 9900
imp 9786 9901
imp 9762 9902
imp 4743 9903
imp 9758 9904
imp 9731 9905
imp 9726 9906
imp 9721 9907
imp 9717 9908
imp 9713 9909
imp 3856 9910
imp 3814 9911
imp 3802 9912
imp 3290 9913
imp 2968 9914
imp 2848 9915
imp 2472 9916
all 9917
all 9918
all 9919
all 9920
all 9921
all 9922
all 9923
all 9924
all 9925
all 9926
all 9927
v n39
* 5 9929
s 9930
+ 9931 1
= 9932 393
imp 9933 89
all 9934
imp 9935 89
+ 398 9930
= 137 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9936 9942
imp 9943 89
imp 317 9944
imp 1175 9945
all 9946
all 9947
imp 9948 1194
imp 9949 89
imp 9950 89
imp 382 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 1796
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 317 9967
imp 8027 9968
all 9969
all 9970
imp 9971 89
imp 2650 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
= 411 6167
imp 9981 89
all 9982
imp 9983 89
s 9148
= 179 9985
imp 9986 89
all 9987
imp 9988 89
= 1894 9148
imp 9990 89
all 9991
imp 9992 89
imp 9993 1903
imp 9994 89
imp 9995 89
imp 1893 9996
imp 9997 89
imp 9998 2052
imp 9998 89
imp 10000 2101
imp 10001 89
imp 9999 10002
imp 10003 89
imp 317 10004
imp 9989 10005
all 10006
all 10007
imp 10008 89
imp 1871 10009
imp 10010 89
imp 10011 89
imp 1870 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 4571 10026
imp 4556 10027
imp 9984 10028
all 10029
all 10030
all 10031
* 5815 1911
s 10033
= 2679 10034
imp 10035 89
all 10036
imp 10037 89
* 1 10034
+ 10039 1244
= 1966 10040
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10038 10045
imp 10046 89
imp 8027 2150
all 10048
all 10049
imp 10050 89
imp 4636 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10047 10060
imp 10061 89
imp 10062 89
imp 10032 10063
imp 10064 89
imp 10065 89
imp 4537 10066
imp 10067 89
imp 10068 89
imp 9980 10069
imp 10070 89
= 367 5713
imp 10072 89
all 10073
imp 10074 89
= 440 5241
imp 10076 89
all 10077
imp 10078 89
+ 6268 1
= 10080 5815
imp 10081 89
all 10082
imp 10083 89
* 5241 1
= 10085 5713
imp 10086 89
all 10087
imp 10088 89
imp 9448 2364
all 10090
all 10091
= 2634 9453
imp 10093 89
all 10094
imp 10095 89
+ 9458 1915
= 17 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10096 10102
imp 10103 89
imp 10104 89
imp 10092 10105
imp 10106 89
imp 10107 89
imp 382 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
= 2180 5713
imp 10117 89
all 10118
imp 10119 89
= 4753 9453
imp 10121 89
all 10122
imp 10123 89
+ 9458 4751
= 17 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10124 10130
imp 10131 89
imp 10132 89
imp 9451 10133
imp 10134 89
imp 10135 89
imp 382 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
* 7166 1913
s 10145
= 2196 10146
imp 10147 89
all 10148
imp 10149 89
* 1 10146
+ 10151 1951
= 1872 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10150 10157
imp 10158 89
= 2228 9453
imp 10160 89
all 10161
imp 10162 89
+ 9458 2226
= 17 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 89
imp 10159 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
= 179 7922
imp 10181 89
all 10182
imp 10183 89
imp 10184 8362
all 10185
all 10186
* 8023 5
s 10188
= 411 10189
imp 10190 89
all 10191
imp 10192 89
* 1 10189
+ 10194 122
= 17 10195
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 10193 10200
imp 10201 89
imp 10202 89
imp 10187 10203
imp 10204 89
imp 10205 89
imp 382 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 4873
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
= 7 6167
imp 10220 89
all 10221
imp 10222 89
imp 957 8763
all 10224
all 10225
imp 10226 1034
imp 10227 89
imp 10228 89
imp 382 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 4901
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10223 10243
imp 654 10244
all 10245
imp 10246 4915
imp 10247 89
imp 10248 89
imp 10219 10249
imp 10250 89
imp 10251 89
imp 1497 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10180 10257
imp 2188 10258
imp 10144 10259
imp 10120 10260
imp 4743 10261
imp 10116 10262
imp 10089 10263
imp 10084 10264
imp 10079 10265
imp 10075 10266
imp 10071 10267
imp 3856 10268
imp 3814 10269
imp 3802 10270
imp 3290 10271
imp 2968 10272
imp 2848 10273
imp 2472 10274
all 10275
all 10276
all 10277
all 10278
all 10279
all 10280
all 10281
all 10282
all 10283
all 10284
all 10285
all 10286
v n40
* 5 10288
s 10289
+ 10290 1
= 10291 393
imp 10292 89
all 10293
imp 10294 89
+ 398 10289
= 137 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10295 10301
imp 10302 89
imp 317 10303
imp 1175 10304
all 10305
all 10306
imp 10307 1194
imp 10308 89
imp 10309 89
imp 382 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 1796
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 317 10326
imp 8451 10327
all 10328
all 10329
imp 10330 89
imp 2650 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
s 9550
= 179 10340
imp 10341 89
all 10342
imp 10343 89
= 1894 9550
imp 10345 89
all 10346
imp 10347 89
imp 10348 1903
imp 10349 89
imp 10350 89
imp 1893 10351
imp 10352 89
imp 10353 2052
imp 10353 89
imp 10355 2101
imp 10356 89
imp 10354 10357
imp 10358 89
imp 317 10359
imp 10344 10360
all 10361
all 10362
imp 10363 89
imp 1871 10364
imp 10365 89
imp 10366 89
imp 1870 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 4571 10381
imp 4556 10382
imp 4541 10383
all 10384
all 10385
all 10386
imp 8451 2150
all 10388
all 10389
imp 10390 89
imp 4636 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 4635 10400
imp 10401 89
imp 10402 89
imp 10387 10403
imp 10404 89
imp 10405 89
imp 4537 10406
imp 10407 89
imp 10408 89
imp 10339 10409
imp 10410 89
= 367 6167
imp 10412 89
all 10413
imp 10414 89
= 440 5713
imp 10416 89
all 10417
imp 10418 89
+ 6718 1
= 10420 2190
imp 10421 89
all 10422
imp 10423 89
* 5713 1
= 10425 6167
imp 10426 89
all 10427
imp 10428 89
imp 9826 2364
all 10430
all 10431
= 2634 9831
imp 10433 89
all 10434
imp 10435 89
+ 9836 1915
= 17 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10444 89
imp 10432 10445
imp 10446 89
imp 10447 89
imp 382 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
= 2180 6167
imp 10457 89
all 10458
imp 10459 89
= 4753 9831
imp 10461 89
all 10462
imp 10463 89
+ 9836 4751
= 17 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10464 10470
imp 10471 89
imp 10472 89
imp 9829 10473
imp 10474 89
imp 10475 89
imp 382 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
* 7600 1913
s 10485
= 2196 10486
imp 10487 89
all 10488
imp 10489 89
* 1 10486
+ 10491 1951
= 1872 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10490 10497
imp 10498 89
= 2228 9831
imp 10500 89
all 10501
imp 10502 89
+ 9836 2226
= 17 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10511 89
imp 10499 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
= 179 8346
imp 10521 89
all 10522
imp 10523 89
imp 10524 8763
all 10525
all 10526
* 8447 5
s 10528
= 411 10529
imp 10530 89
all 10531
imp 10532 89
* 1 10529
+ 10534 122
= 17 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10533 10540
imp 10541 89
imp 10542 89
imp 10527 10543
imp 10544 89
imp 10545 89
imp 382 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 4873
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
= 7 6617
imp 10560 89
all 10561
imp 10562 89
imp 957 9164
all 10564
all 10565
imp 10566 1034
imp 10567 89
imp 10568 89
imp 382 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 4901
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10563 10583
imp 654 10584
all 10585
imp 10586 4915
imp 10587 89
imp 10588 89
imp 10559 10589
imp 10590 89
imp 10591 89
imp 1497 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10520 10597
imp 2188 10598
imp 10484 10599
imp 10460 10600
imp 4743 10601
imp 10456 10602
imp 10429 10603
imp 10424 10604
imp 10419 10605
imp 10415 10606
imp 10411 10607
imp 3856 10608
imp 3814 10609
imp 3802 10610
imp 3290 10611
imp 2968 10612
imp 2848 10613
imp 2472 10614
all 10615
all 10616
all 10617
all 10618
all 10619
all 10620
all 10621
all 10622
all 10623
all 10624
all 10625
all 10626
all 10627
v n41
* 5 10629
s 10630
+ 10631 1
= 10632 393
imp 10633 89
all 10634
imp 10635 89
+ 398 10630
= 137 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
imp 317 10644
imp 1175 10645
all 10646
all 10647
imp 10648 1194
imp 10649 89
imp 10650 89
imp 382 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 1796
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 317 10667
imp 4470 10668
all 10669
all 10670
imp 10671 89
imp 2650 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 4658
imp 10681 89
= 367 6617
imp 10683 89
all 10684
imp 10685 89
= 4674 6617
imp 10687 89
all 10688
imp 10689 89
= 2180 6617
imp 10691 89
all 10692
imp 10693 89
imp 4682 8362
all 10695
all 10696
imp 10697 4766
imp 10698 89
imp 10699 89
imp 382 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 4817 9164
all 10709
all 10710
imp 10711 4853
imp 10712 89
imp 10713 89
imp 382 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 4873
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 957 9566
all 10728
all 10729
imp 10730 1034
imp 10731 89
imp 10732 89
imp 382 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 4901
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 2817 10747
imp 654 10748
all 10749
imp 10750 4915
imp 10751 89
imp 10752 89
imp 10727 10753
imp 10754 89
imp 10755 89
imp 1497 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 4813 10761
imp 2188 10762
imp 10708 10763
imp 10694 10764
imp 4743 10765
imp 4712 10766
imp 10690 10767
imp 4673 10768
imp 4668 10769
imp 10686 10770
imp 10682 10771
imp 3856 10772
imp 3814 10773
imp 3802 10774
imp 3290 10775
imp 2968 10776
imp 2848 10777
imp 2472 10778
all 10779
all 10780
all 10781
all 10782
all 10783
all 10784
all 10785
all 10786
all 10787
all 10788
all 10789
all 10790
all 10791
all 10792
hyp
spec 4959 1872 10794
spec 10793 1913 10795
spec 10628 1966 10796
spec 10287 1911 10797
spec 9928 1915 10798
spec 9549 1244 10799
spec 9147 996 10800
spec 8745 526 10801
spec 8344 474 10802
spec 7920 387 10803
spec 7497 250 10804
spec 7063 137 10805
spec 6615 122 10806
spec 6160 17 10807
spec 5706 5 10808
spec 5235 1 10809
mp 2472 10810 10794
mp 2848 10811 10794
mp 2968 10812 10794
mp 3290 10813 10794
mp 3802 10814 10794
mp 3814 10815 10794
mp 3856 10816 10794
gen 10817
gen 10818
gen 10819
gen 10820
gen 10821
gen 10822
gen 10823
gen 10824
gen 10825
gen 10826
gen 10827
gen 10828
gen 10829
gen 10830
gen 10831
gen 10832
intro 10833
intro 10834
intro 10835
intro 10836
intro 10837
intro 10838
intro 10839
intro 10840
imp 2264 5182
all 10842
all 10843
imp 10844 2301
imp 10845 89
imp 10846 89
imp 382 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 2316 5182
all 10856
all 10857
imp 10858 2333
imp 10859 89
imp 10860 89
imp 382 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 2439
imp 10855 10870
all 10871
all 10872
all 10873
all 10874
imp 10875 89
imp 2260 10876
imp 10877 89
imp 10878 89
imp 2256 10879
imp 10880 89
= 2320 250
imp 10882 89
all 10883
imp 10884 89
spec 191 137 10794
= 4033 250
imp 10887 89
all 10888
imp 10889 89
= 2320 387
imp 10891 89
all 10892
imp 10893 89
= 2285 474
imp 10895 89
all 10896
imp 10897 89
= 1987 5
imp 10899 89
all 10900
imp 10901 89
= 2285 5
imp 10903 89
all 10904
imp 10905 89
imp 10902 10906
imp 10898 10907
= 2189 17
imp 10909 89
all 10910
imp 10911 89
= 2189 5
imp 10913 89
all 10914
imp 10915 89
imp 118 10916
imp 10912 10917
all 10918
spec 135 248 10794
spec 10919 250 10920
spec 10908 137 10921
= 8 2553
imp 10923 89
all 10924
imp 10925 89
= 59 2553
imp 10927 89
all 10928
imp 10929 89
imp 10930 10930
imp 1497 10931
imp 10926 10932
all 10933
= 4669 1873
imp 10935 89
all 10936
imp 10937 89
= 4965 2689
imp 10939 89
all 10940
imp 10941 89
= 8 1737
imp 10943 89
all 10944
imp 10945 89
imp 2701 2701
imp 1497 10947
imp 10946 10948
all 10949
* 4294 4294
+ 10951 250
+ 387 10952
* 10953 10953
+ 10954 387
+ 474 10955
* 10956 10956
+ 10957 474
+ 526 10958
* 10959 10959
+ 10960 526
+ 996 10961
* 10962 10962
+ 10963 996
s 10964
+ 10965 1
= 10966 4983
imp 10967 89
all 10968
imp 10969 89
+ 4988 10964
= 17 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10970 10976
imp 10977 89
imp 10978 89
imp 5085 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
= 411 2774
imp 10988 89
all 10989
imp 10990 89
+ 2779 122
= 17 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 10991 10997
imp 10998 89
imp 10999 89
imp 2772 11000
imp 11001 89
imp 11002 89
imp 382 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 2817 10898
imp 11011 11012
imp 5008 11013
imp 10987 11014
imp 10950 11015
imp 10942 11016
imp 4964 11017
imp 4969 11018
imp 2678 11019
imp 2674 11020
imp 3856 11021
imp 3814 11022
imp 3802 11023
imp 3290 11024
imp 2968 11025
imp 2848 11026
imp 2472 11027
= 5438 3595
imp 11029 89
all 11030
imp 11031 89
= 8 1933
imp 11033 89
all 11034
imp 11035 89
imp 3607 3607
imp 1497 11037
imp 11036 11038
all 11039
= 2741 4839
imp 11041 89
all 11042
imp 11043 89
+ 4844 2739
= 17 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11044 11050
imp 11051 89
imp 11052 89
imp 5554 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
= 249 4839
imp 11062 89
all 11063
imp 11064 89
+ 4844 137
= 17 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11065 11071
imp 11072 89
imp 11073 89
imp 5450 11074
imp 11075 89
imp 11076 89
imp 382 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 5166 2821
imp 2813 11086
imp 11085 11087
imp 11061 11088
imp 11040 11089
imp 11032 11090
imp 5437 11091
imp 5442 11092
imp 5433 11093
imp 5429 11094
imp 3856 11095
imp 3814 11096
imp 3802 11097
imp 3290 11098
imp 2968 11099
imp 2848 11100
imp 2472 11101
all 11102
= 5910 3396
imp 11104 89
all 11105
imp 11106 89
= 8 1940
imp 11108 89
all 11109
imp 11110 89
= 59 1940
imp 11112 89
all 11113
imp 11114 89
imp 11115 11115
imp 1497 11116
imp 11111 11117
all 11118
+ 474 250
* 11120 11120
+ 11121 474
+ 526 11122
* 11123 11123
+ 11124 526
+ 996 11125
* 11126 11126
+ 11127 996
+ 1244 11128
* 11129 11129
+ 11130 1244
+ 1915 11131
* 11132 11132
+ 11133 1915
s 11134
+ 11135 1
= 11136 5132
imp 11137 89
all 11138
imp 11139 89
+ 5137 11134
= 17 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11140 11146
imp 11147 89
imp 11148 89
imp 6030 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
= 249 5132
imp 11158 89
all 11159
imp 11160 89
+ 5137 137
= 17 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11161 11167
imp 11168 89
imp 11169 89
imp 5922 11170
imp 11171 89
imp 11172 89
imp 382 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
= 2180 996
imp 11182 89
all 11183
imp 11184 89
imp 5632 11185
imp 2813 11186
imp 11181 11187
imp 11157 11188
imp 11119 11189
imp 11107 11190
imp 5909 11191
imp 5914 11192
imp 5905 11193
imp 5901 11194
imp 3856 11195
imp 3814 11196
imp 3802 11197
imp 3290 11198
imp 2968 11199
imp 2848 11200
imp 2472 11201
all 11202
all 11203
= 6363 4466
imp 11205 89
all 11206
imp 11207 89
= 8 2474
imp 11209 89
all 11210
imp 11211 89
= 59 2474
imp 11213 89
all 11214
imp 11215 89
imp 11216 11216
imp 1497 11217
imp 11212 11218
all 11219
+ 996 2727
* 11221 11221
+ 11222 996
+ 1244 11223
* 11224 11224
+ 11225 1244
+ 1915 11226
* 11227 11227
+ 11228 1915
+ 1911 11229
* 11230 11230
+ 11231 1911
s 11232
+ 11233 1
= 11234 5598
imp 11235 89
all 11236
imp 11237 89
+ 5603 11232
= 17 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11238 11244
imp 11245 89
imp 11246 89
imp 6483 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
= 249 5598
imp 11256 89
all 11257
imp 11258 89
+ 5603 137
= 17 11260
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 11259 11265
imp 11266 89
imp 11267 89
imp 6375 11268
imp 11269 89
imp 11270 89
imp 382 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
= 2688 1244
imp 11280 89
all 11281
imp 11282 89
imp 6105 11283
imp 2813 11284
imp 11279 11285
imp 11255 11286
imp 11220 11287
imp 11208 11288
imp 6362 11289
imp 6367 11290
imp 6358 11291
imp 6354 11292
imp 3856 11293
imp 3814 11294
imp 3802 11295
imp 3290 11296
imp 2968 11297
imp 2848 11298
imp 2472 11299
all 11300
all 11301
all 11302
= 6813 2475
imp 11304 89
all 11305
imp 11306 89
= 8 1909
imp 11308 89
all 11309
imp 11310 89
= 59 1909
imp 11312 89
all 11313
imp 11314 89
imp 11315 11315
imp 1497 11316
imp 11311 11317
all 11318
+ 1915 2730
* 11320 11320
+ 11321 1915
+ 1911 11322
* 11323 11323
+ 11324 1911
+ 1966 11325
* 11326 11326
+ 11327 1966
s 11328
+ 11329 1
= 11330 6071
imp 11331 89
all 11332
imp 11333 89
+ 6076 11328
= 17 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11334 11340
imp 11341 89
imp 11342 89
imp 6933 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
= 249 6071
imp 11352 89
all 11353
imp 11354 89
+ 6076 137
= 17 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11363 89
imp 6825 11364
imp 11365 89
imp 11366 89
imp 382 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
= 2679 1915
imp 11376 89
all 11377
imp 11378 89
imp 6555 11379
imp 2813 11380
imp 11375 11381
imp 11351 11382
imp 11319 11383
imp 11307 11384
imp 6812 11385
imp 6817 11386
imp 6808 11387
imp 6804 11388
imp 3856 11389
imp 3814 11390
imp 3802 11391
imp 3290 11392
imp 2968 11393
imp 2848 11394
imp 2472 11395
all 11396
all 11397
all 11398
all 11399
= 7261 1910
imp 11401 89
all 11402
imp 11403 89
= 8 4818
imp 11405 89
all 11406
imp 11407 89
= 59 4818
imp 11409 89
all 11410
imp 11411 89
imp 11412 11412
imp 1497 11413
imp 11408 11414
all 11415
+ 1966 2733
* 11417 11417
+ 11418 1966
+ 1913 11419
* 11420 11420
+ 11421 1913
s 11422
+ 11423 1
= 11424 6521
imp 11425 89
all 11426
imp 11427 89
+ 6526 11422
= 17 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 11428 11434
imp 11435 89
imp 11436 89
imp 7371 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
= 249 6521
imp 11446 89
all 11447
imp 11448 89
+ 6526 137
= 17 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11449 11455
imp 11456 89
imp 11457 89
imp 7273 11458
imp 11459 89
imp 11460 89
imp 382 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
= 2634 1911
imp 11470 89
all 11471
imp 11472 89
imp 7002 11473
imp 2813 11474
imp 11469 11475
imp 11445 11476
imp 11416 11477
imp 11404 11478
imp 7260 11479
imp 7265 11480
imp 7256 11481
imp 7252 11482
imp 3856 11483
imp 3814 11484
imp 3802 11485
imp 3290 11486
imp 2968 11487
imp 2848 11488
imp 2472 11489
all 11490
all 11491
all 11492
all 11493
all 11494
= 7695 5708
imp 11496 89
all 11497
imp 11498 89
= 8 2265
imp 11500 89
all 11501
imp 11502 89
= 59 2265
imp 11504 89
all 11505
imp 11506 89
imp 11507 11507
imp 1497 11508
imp 11503 11509
all 11510
+ 1872 2736
* 11512 11512
+ 11513 1872
s 11514
+ 11515 1
= 11516 6968
imp 11517 89
all 11518
imp 11519 89
+ 6973 11514
= 17 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11520 11526
imp 11527 89
imp 11528 89
imp 7798 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
= 249 6968
imp 11538 89
all 11539
imp 11540 89
+ 6973 137
= 17 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11541 11547
imp 11548 89
imp 11549 89
imp 7707 11550
imp 11551 89
imp 11552 89
imp 382 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
= 2189 1966
imp 11562 89
all 11563
imp 11564 89
imp 7435 11565
imp 2813 11566
imp 11561 11567
imp 11537 11568
imp 11511 11569
imp 11499 11570
imp 7694 11571
imp 7699 11572
imp 7690 11573
imp 7686 11574
imp 3856 11575
imp 3814 11576
imp 3802 11577
imp 3290 11578
imp 2968 11579
imp 2848 11580
imp 2472 11581
all 11582
all 11583
all 11584
all 11585
all 11586
all 11587
= 8118 6162
imp 11589 89
all 11590
imp 11591 89
= 8 4572
imp 11593 89
all 11594
imp 11595 89
= 59 4572
imp 11597 89
all 11598
imp 11599 89
imp 11600 11600
imp 1497 11601
imp 11596 11602
all 11603
= 2741 7401
imp 11605 89
all 11606
imp 11607 89
+ 7406 2739
= 17 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11608 11614
imp 11615 89
imp 11616 89
imp 8221 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
= 249 7401
imp 11626 89
all 11627
imp 11628 89
+ 7406 137
= 17 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11629 11635
imp 11636 89
imp 11637 89
imp 8130 11638
imp 11639 89
imp 11640 89
imp 382 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 7862 2821
imp 2813 11650
imp 11649 11651
imp 11625 11652
imp 11604 11653
imp 11592 11654
imp 8117 11655
imp 8122 11656
imp 8113 11657
imp 8109 11658
imp 3856 11659
imp 3814 11660
imp 3802 11661
imp 3290 11662
imp 2968 11663
imp 2848 11664
imp 2472 11665
all 11666
all 11667
all 11668
all 11669
all 11670
all 11671
all 11672
= 2688 4573
imp 11674 89
all 11675
imp 11676 89
= 8 2584
imp 11678 89
all 11679
imp 11680 89
= 59 2584
imp 11682 89
all 11683
imp 11684 89
imp 11685 2705
imp 1497 11686
imp 11681 11687
all 11688
imp 8621 2757
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
= 249 7828
imp 11698 89
all 11699
imp 11700 89
+ 7833 137
= 17 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 11701 11707
imp 11708 89
imp 11709 89
imp 8554 11710
imp 11711 89
imp 11712 89
imp 382 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 8285 2821
imp 2813 11722
imp 11721 11723
imp 11697 11724
imp 11689 11725
imp 11677 11726
imp 2687 11727
imp 8546 11728
imp 8537 11729
imp 8533 11730
imp 3856 11731
imp 3814 11732
imp 3802 11733
imp 3290 11734
imp 2968 11735
imp 2848 11736
imp 2472 11737
all 11738
all 11739
all 11740
all 11741
all 11742
all 11743
all 11744
all 11745
= 6813 8897
imp 11747 89
all 11748
imp 11749 89
+ 8902 2474
= 2265 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11750 11756
imp 11757 89
imp 8345 8914
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11758 11767
imp 11768 89
imp 11769 89
imp 8895 11770
imp 11771 89
imp 11772 89
imp 8813 11773
imp 11774 89
imp 11775 89
imp 8798 11776
imp 11777 89
= 2679 4573
imp 11779 89
all 11780
imp 11781 89
= 2688 2585
imp 11783 89
all 11784
imp 11785 89
= 59 4471
imp 11787 89
all 11788
imp 11789 89
imp 11790 2705
imp 1497 11791
imp 2697 11792
all 11793
* 2532 4572
s 11795
= 2196 11796
imp 11797 89
all 11798
imp 11799 89
* 1 11796
+ 11801 1951
= 2584 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11800 11807
imp 11808 89
imp 11809 2757
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 8685 2821
imp 2813 11818
imp 2799 11819
imp 11817 11820
imp 11794 11821
imp 11786 11822
imp 2687 11823
imp 11782 11824
imp 8938 11825
imp 11778 11826
imp 3856 11827
imp 3814 11828
imp 3802 11829
imp 3290 11830
imp 2968 11831
imp 2848 11832
imp 2472 11833
all 11834
all 11835
all 11836
all 11837
all 11838
all 11839
all 11840
all 11841
all 11842
= 2265 1730
imp 11844 9191
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
= 7695 9201
imp 11853 89
all 11854
imp 11855 89
+ 9206 4818
= 4572 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
= 2634 9298
imp 11865 89
all 11866
imp 11867 89
+ 9303 1915
= 4572 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11868 11874
imp 11875 89
imp 2650 9315
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 11876 11885
imp 11886 89
imp 11887 89
imp 9296 11888
imp 11889 89
imp 11890 89
imp 11864 11891
imp 11892 89
imp 11893 89
imp 11852 11894
imp 11895 89
= 2679 2585
imp 11897 89
all 11898
imp 11899 89
= 2688 5343
imp 11901 89
all 11902
imp 11903 89
= 59 2480
imp 11905 89
all 11906
imp 11907 89
imp 11908 2705
imp 1497 11909
imp 2697 11910
all 11911
* 2532 2584
s 11913
= 2196 11914
imp 11915 89
all 11916
imp 11917 89
* 1 11914
+ 11919 1951
= 4471 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 11918 11925
imp 11926 89
imp 11927 2757
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 9086 2821
imp 2813 11936
imp 2799 11937
imp 11935 11938
imp 11912 11939
imp 11904 11940
imp 2687 11941
imp 11900 11942
imp 9339 11943
imp 11896 11944
imp 3856 11945
imp 3814 11946
imp 3802 11947
imp 3290 11948
imp 2968 11949
imp 2848 11950
imp 2472 11951
all 11952
all 11953
all 11954
all 11955
all 11956
all 11957
all 11958
all 11959
all 11960
all 11961
imp 2473 9593
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
* 51 4572
s 11971
= 2533 11972
imp 11973 89
all 11974
imp 11975 89
* 1 11972
+ 11977 1911
= 2584 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
imp 11976 11983
imp 11984 89
* 271 2480
s 11986
= 179 11987
imp 11988 89
all 11989
imp 11990 89
* 1 11987
+ 11992 17
= 5241 11993
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
imp 11991 11998
imp 11999 89
* 1590 2480
s 12001
= 7 12002
imp 12003 89
all 12004
imp 12005 89
* 1 12002
+ 12007 5
= 5241 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12006 12013
imp 12014 89
imp 12015 9668
imp 12000 12016
imp 9612 12017
all 12018
all 12019
all 12020
* 5343 4572
s 12022
= 2634 12023
imp 12024 89
all 12025
imp 12026 89
* 1 12023
+ 12028 1915
= 2584 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12027 12034
imp 12035 89
imp 2650 9693
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12036 12045
imp 12046 89
imp 12047 89
imp 12021 12048
imp 12049 89
imp 12050 89
imp 11985 12051
imp 12052 89
imp 12053 89
imp 11970 12054
imp 12055 89
= 2679 5343
imp 12057 89
all 12058
imp 12059 89
= 2688 5815
imp 12061 89
all 12062
imp 12063 89
= 59 5241
imp 12065 89
all 12066
imp 12067 89
imp 12068 2705
imp 1497 12069
imp 2697 12070
all 12071
* 2532 4471
s 12073
= 2196 12074
imp 12075 89
all 12076
imp 12077 89
* 1 12074
+ 12079 1951
= 2480 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12078 12085
imp 12086 89
imp 12087 2757
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 9487 2821
imp 2813 12096
imp 2799 12097
imp 12095 12098
imp 12072 12099
imp 12064 12100
imp 2687 12101
imp 12060 12102
imp 9717 12103
imp 12056 12104
imp 3856 12105
imp 3814 12106
imp 3802 12107
imp 3290 12108
imp 2968 12109
imp 2848 12110
imp 2472 12111
all 12112
all 12113
all 12114
all 12115
all 12116
all 12117
all 12118
all 12119
all 12120
all 12121
all 12122
imp 2473 9972
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
= 4471 2541
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 2539 12136
imp 12137 89
= 5713 2561
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 2559 12143
imp 12144 89
= 5713 2576
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 2574 12150
imp 12151 89
imp 12152 10026
imp 12145 12153
imp 9984 12154
all 12155
all 12156
all 12157
* 5815 1966
s 12159
= 2634 12160
imp 12161 89
all 12162
imp 12163 89
* 1 12160
+ 12165 1915
= 4471 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 12164 12171
imp 12172 89
imp 2650 10051
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 12173 12182
imp 12183 89
imp 12184 89
imp 12158 12185
imp 12186 89
imp 12187 89
imp 12138 12188
imp 12189 89
imp 12190 89
imp 12131 12191
imp 12192 89
= 2679 5815
imp 12194 89
all 12195
imp 12196 89
= 2688 6268
imp 12198 89
all 12199
imp 12200 89
= 59 5713
imp 12202 89
all 12203
imp 12204 89
imp 12205 2705
imp 1497 12206
imp 2697 12207
all 12208
= 5241 2717
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 2715 12214
imp 12215 89
imp 12216 2757
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 9865 2821
imp 2813 12225
imp 2799 12226
imp 12224 12227
imp 12209 12228
imp 12201 12229
imp 2687 12230
imp 12197 12231
imp 10075 12232
imp 12193 12233
imp 3856 12234
imp 3814 12235
imp 3802 12236
imp 3290 12237
imp 2968 12238
imp 2848 12239
imp 2472 12240
all 12241
all 12242
all 12243
all 12244
all 12245
all 12246
all 12247
all 12248
all 12249
all 12250
all 12251
all 12252
imp 2473 10331
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
= 411 6617
imp 12262 89
all 12263
imp 12264 89
imp 2583 10381
imp 2568 12266
imp 12265 12267
all 12268
all 12269
all 12270
* 6268 1966
s 12272
= 2634 12273
imp 12274 89
all 12275
imp 12276 89
* 1 12273
+ 12278 1915
= 1913 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
imp 12277 12284
imp 12285 89
imp 2650 10391
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12286 12295
imp 12296 89
imp 12297 89
imp 12271 12298
imp 12299 89
imp 12300 89
imp 2548 12301
imp 12302 89
imp 12303 89
imp 12261 12304
imp 12305 89
= 2679 6268
imp 12307 89
all 12308
imp 12309 89
= 2688 6718
imp 12311 89
all 12312
imp 12313 89
= 59 6167
imp 12315 89
all 12316
imp 12317 89
imp 12318 2705
imp 1497 12319
imp 2697 12320
all 12321
imp 10223 2821
imp 2813 12323
imp 2799 12324
imp 2765 12325
imp 12322 12326
imp 12314 12327
imp 2687 12328
imp 12310 12329
imp 10415 12330
imp 12306 12331
imp 3856 12332
imp 3814 12333
imp 3802 12334
imp 3290 12335
imp 2968 12336
imp 2848 12337
imp 2472 12338
all 12339
all 12340
all 12341
all 12342
all 12343
all 12344
all 12345
all 12346
all 12347
all 12348
all 12349
all 12350
all 12351
imp 8852 10668
all 12353
all 12354
imp 12355 89
imp 2473 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
s 9929
= 179 12365
imp 12366 89
all 12367
imp 12368 89
= 1894 9929
imp 12370 89
all 12371
imp 12372 89
imp 12373 1903
imp 12374 89
imp 12375 89
imp 1893 12376
imp 12377 89
imp 12378 2052
imp 12378 89
imp 12380 2101
imp 12381 89
imp 12379 12382
imp 12383 89
imp 317 12384
imp 12369 12385
all 12386
all 12387
imp 12388 89
imp 1871 12389
imp 12390 89
imp 12391 89
imp 1870 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 2583 12406
imp 2568 12407
imp 2552 12408
all 12409
all 12410
all 12411
imp 8852 2150
all 12413
all 12414
imp 12415 89
imp 2650 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 2649 12425
imp 12426 89
imp 12427 89
imp 12412 12428
imp 12429 89
imp 12430 89
imp 2548 12431
imp 12432 89
imp 12433 89
imp 12364 12434
imp 12435 89
= 2688 7166
imp 12437 89
all 12438
imp 12439 89
= 59 6617
imp 12441 89
all 12442
imp 12443 89
imp 12444 2705
imp 1497 12445
imp 2697 12446
all 12447
imp 10563 2821
imp 2813 12449
imp 2799 12450
imp 2765 12451
imp 12448 12452
imp 12440 12453
imp 2687 12454
imp 2683 12455
imp 10686 12456
imp 12436 12457
imp 3856 12458
imp 3814 12459
imp 3802 12460
imp 3290 12461
imp 2968 12462
imp 2848 12463
imp 2472 12464
all 12465
all 12466
all 12467
all 12468
all 12469
all 12470
all 12471
all 12472
all 12473
all 12474
all 12475
all 12476
all 12477
all 12478
v n42
* 5 12480
s 12481
+ 12482 1
= 12483 393
imp 12484 89
all 12485
imp 12486 89
+ 398 12481
= 137 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12487 12493
imp 12494 89
imp 317 12495
imp 1175 12496
all 12497
all 12498
imp 12499 1194
imp 12500 89
imp 12501 89
imp 382 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 1796
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 317 12518
imp 2479 12519
all 12520
all 12521
imp 12522 89
imp 2473 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 2672
imp 12532 89
= 367 7065
imp 12534 89
all 12535
imp 12536 89
= 7 7065
imp 12538 89
all 12539
imp 12540 89
imp 12541 2821
imp 2813 12542
imp 2799 12543
imp 2765 12544
imp 2709 12545
imp 2693 12546
imp 2687 12547
imp 2683 12548
imp 12537 12549
imp 12533 12550
imp 3856 12551
imp 3814 12552
imp 3802 12553
imp 3290 12554
imp 2968 12555
imp 2848 12556
imp 2472 12557
all 12558
all 12559
all 12560
all 12561
all 12562
all 12563
all 12564
all 12565
all 12566
all 12567
all 12568
all 12569
all 12570
all 12571
all 12572
spec 3893 1872 10794
spec 12573 1913 12574
spec 12479 1966 12575
spec 12352 1911 12576
spec 12253 1915 12577
spec 12123 1244 12578
spec 11962 996 12579
spec 11843 1913 12580
spec 11746 1913 12581
spec 11673 250 12582
spec 11588 137 12583
spec 11495 122 12584
spec 11400 17 12585
spec 11303 5 12586
spec 11204 1 12587
spec 11103 526 12588
spec 11028 474 12589
mp 2472 12590 10794
mp 2848 12591 10794
mp 2968 12592 10794
mp 3290 12593 10794
mp 3802 12594 10794
mp 3814 12595 10794
mp 3856 12596 10794
mp 4660 12597 10794
mp 4664 12598 10794
mp 4673 12599 10794
mp 4668 12600 10794
spec 102 2190 10794
mp 10938 12601 12602
imp 214 10948
all 12604
spec 3899 1913 10794
spec 12605 1913 12606
mp 10934 12603 12607
mp 4813 12608 10794
mp 4712 12609 10794
mp 4743 12610 10794
mp 4747 12611 10794
mp 10894 10922 12612
= 996 0
imp 12614 1228
= 64 1244
imp 12616 89
imp 2890 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12614 89
imp 12623 2907
imp 2901 12624
imp 12625 89
imp 12622 12626
imp 12627 89
imp 12628 89
imp 12615 12629
imp 12630 89
imp 12631 89
imp 2864 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 2859 12637
imp 12638 2925
imp 12639 89
imp 3661 1518
imp 1219 3694
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 3704 2907
imp 2901 12647
imp 12648 89
imp 12646 12649
imp 12650 89
imp 12651 89
imp 12641 12652
imp 12653 89
imp 12654 89
imp 2928 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 2859 12660
imp 12661 2955
imp 12662 89
imp 12663 114
imp 12640 12664
imp 2859 12665
all 12666
all 12667
all 12668
= 387 0
imp 12670 89
= 1244 0
imp 12672 1228
= 64 1915
imp 12674 89
imp 2890 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12672 89
imp 12681 2907
imp 2901 12682
imp 12683 89
imp 12680 12684
imp 12685 89
imp 12686 89
imp 12673 12687
imp 12688 89
imp 12689 89
imp 2864 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
imp 2859 12695
imp 12696 2925
imp 12697 89
imp 12698 2958
imp 2859 12699
all 12700
all 12701
all 12702
= 387 1
imp 12703 12704
imp 202 12705
imp 12671 12706
mp 2472 10794 10794
mp 2848 12708 10794
mp 2968 12709 10794
mp 3290 12710 10794
mp 3802 12711 10794
mp 3814 12712 10794
mp 3856 12713 10794
spec 2967 250 12714
spec 12707 137 12715
= 0 250
= 0 1
imp 12718 89
imp 654 12719
spec 199 0 10794
spec 12720 250 12721
mp 2256 12722 10794
= 1 387
refl 250
law 12725
subst 12724 250 0 10794 12726
mp 12717 12723 12727
intro 12728
mp 2902 12716 12729
= 0 137
spec 12720 137 12721
mp 2260 12732 10794
= 1 250
refl 137
law 12735
subst 12734 137 0 10794 12736
mp 12731 12733 12737
intro 12738
mp 2938 12730 12739
imp 3912 3914
imp 12672 3914
imp 1318 12675
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12681 1283
imp 1243 12748
imp 12749 89
imp 12747 12750
imp 12751 89
imp 12752 89
imp 12742 12753
imp 12754 89
imp 12755 89
imp 12741 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 3912 1518
imp 12614 1518
imp 1274 12617
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12623 1283
imp 1243 12769
imp 12770 89
imp 12768 12771
imp 12772 89
imp 12773 89
imp 12763 12774
imp 12775 89
imp 12776 89
imp 12762 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
= 17 1
imp 12782 12783
imp 12761 12784
= 1915 0
imp 12786 1228
= 64 1911
imp 12788 89
imp 4166 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12786 89
imp 12795 4121
imp 4080 12796
imp 12797 89
imp 12794 12798
imp 12799 89
imp 12800 89
imp 12787 12801
imp 12802 89
imp 12803 89
imp 4151 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12672 1518
imp 4111 12675
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12681 4121
imp 4080 12816
imp 12817 89
imp 12815 12818
imp 12819 89
imp 12820 89
imp 12810 12821
imp 12822 89
imp 12823 89
imp 4097 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 114
imp 12809 12830
all 12831
= 663 996
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12832
= 663 526
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
= 1373 1244
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
= 1987 51
imp 12849 89
all 12850
imp 12851 89
imp 12852 1228
= 1911 0
imp 12854 1228
* 5 1911
s 12856
+ 12857 1
= 12858 393
imp 12859 89
all 12860
imp 12861 89
+ 398 12856
= 137 12863
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 12862 12868
imp 12869 89
imp 317 12870
imp 1175 12871
all 12872
all 12873
imp 12874 2879
imp 12875 89
imp 12876 89
imp 382 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
= 64 1966
imp 12886 89
imp 12885 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12854 89
= 4250 5
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 12893 12898
imp 2178 12899
imp 12900 89
imp 12892 12901
imp 12902 89
imp 12903 89
imp 12855 12904
imp 12905 89
imp 12906 89
imp 12853 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12852 1518
imp 525 12871
all 12914
all 12915
imp 12916 561
imp 12917 89
imp 12918 89
imp 382 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 4185
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 3938 12898
imp 2178 12933
imp 12934 89
imp 12932 12935
imp 12936 89
imp 12937 89
imp 4183 12938
imp 12939 89
imp 12940 89
imp 12913 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 114
imp 12912 12947
all 12948
all 12949
imp 2907 12950
imp 12848 12951
+ 526 1
= 12953 51
imp 12954 89
all 12955
imp 12956 89
imp 12957 1228
* 5 1966
s 12959
+ 12960 1
= 12961 393
imp 12962 89
all 12963
imp 12964 89
+ 398 12959
= 137 12966
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 12965 12971
imp 12972 89
imp 317 12973
imp 1175 12974
all 12975
all 12976
imp 12977 2879
imp 12978 89
imp 12979 89
imp 382 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 2932
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
* 526 1
= 12994 5
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 2938 12999
imp 3162 13000
imp 13001 89
imp 12993 13002
imp 13003 89
imp 13004 89
imp 4152 13005
imp 13006 89
imp 13007 89
imp 12958 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 12957 1518
imp 525 12974
all 13015
all 13016
imp 13017 561
imp 13018 89
imp 13019 89
imp 382 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 4185
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 3938 12999
imp 3162 13034
imp 13035 89
imp 13033 13036
imp 13037 89
imp 13038 89
imp 4183 13039
imp 13040 89
imp 13041 89
imp 13014 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 114
imp 13013 13048
all 13049
all 13050
imp 1283 13051
imp 3943 13052
all 13053
spec 4212 17 10794
spec 13054 526 13055
spec 12952 474 13056
mp 12837 13057 10794
mp 12843 13058 10794
mp 12838 10794 13059
intro 13060
imp 5623 3527
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 5662 3572
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 6119 4259
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 244 13077
imp 654 13078
all 13079
imp 13080 89
imp 13071 13081
imp 13082 89
imp 13083 89
imp 11111 13084
imp 13085 89
imp 13086 89
imp 654 13087
imp 13088 89
imp 13089 89
all 13090
* 526 5
+ 17 13092
+ 51 12994
= 13093 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 6569 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 244 13108
imp 654 13109
all 13110
imp 13111 89
imp 13076 13112
imp 13113 89
imp 13114 89
imp 214 13115
imp 13116 89
imp 13117 89
imp 654 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13071 13123
imp 654 13124
imp 1045 4259
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 4242 13102
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
+ 17 2424
+ 51 3194
= 13136 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 1124 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
imp 244 13151
imp 654 13152
all 13153
imp 13154 89
imp 13135 13155
imp 13156 89
imp 13157 89
imp 214 13158
imp 13159 89
imp 13160 89
imp 654 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13130 13166
imp 654 13167
all 13168
spec 4284 17 10794
spec 13169 1933 13170
spec 13125 1737 13171
mp 5909 13172 10794
mp 13066 13173 10794
imp 12786 1518
imp 12927 12789
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
imp 12795 12898
imp 2178 13181
imp 13182 89
imp 13180 13183
imp 13184 89
imp 13185 89
imp 13175 13186
imp 13187 89
imp 13188 89
imp 12913 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 114
imp 12912 13195
all 13196
all 13197
= 1 1933
imp 13199 89
imp 6096 3572
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 525 4487
all 13206
all 13207
imp 13208 561
imp 13209 89
imp 13210 89
imp 382 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13219 4259
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 789 13108
imp 654 13225
all 13226
imp 13076 1085
imp 13227 13228
imp 13224 13229
imp 650 13230
imp 525 2496
all 13232
all 13233
imp 13234 561
imp 13235 89
imp 13236 89
imp 382 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 13102
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 7016 13145
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 789 13256
imp 654 13257
all 13258
imp 13107 1085
imp 13259 13260
imp 13250 13261
imp 650 13262
all 13263
imp 572 13145
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
* 1244 5
+ 17 13270
+ 51 3620
= 13271 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 1124 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 789 13286
imp 654 13287
all 13288
imp 4242 13145
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 1085
imp 13289 13295
imp 13269 13296
imp 650 13297
all 13298
all 13299
spec 4396 122 10794
spec 13300 1940 13301
spec 13264 1 13302
spec 13231 1933 13303
mp 654 13304 10794
mp 13071 13305 10794
mp 13080 13306 10794
mp 13205 13307 10794
= 1966 0
imp 13309 1228
= 64 1913
imp 13311 89
imp 12988 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13309 89
imp 13318 12999
imp 3162 13319
imp 13320 89
imp 13317 13321
imp 13322 89
imp 13323 89
imp 13310 13324
imp 13325 89
imp 13326 89
imp 12958 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 12854 1518
imp 13028 12887
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 12893 12999
imp 3162 13339
imp 13340 89
imp 13338 13341
imp 13342 89
imp 13343 89
imp 13333 13344
imp 13345 89
imp 13346 89
imp 13014 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 13352 114
imp 13332 13353
all 13354
all 13355
spec 1727 1 10794
= 5 1940
* 5 51
* 17 51
= 13360 1
= 13360 70
refl 1
law 13363
subst 1491 1 51 10794 13364
refl 13359
law 13366
subst 13362 51 1 13365 13367
subst 13361 59 1940 10794 13368
= 1 13360
spec 53 5 10794
subst 13370 13359 5 13371 13367
subst 12783 13359 1940 13369 13372
mp 13358 10794 13373
intro 13374
mp 1490 13357 13375
= 2419 51
imp 13377 89
all 13378
imp 13379 89
imp 13380 1228
= 1913 0
imp 13382 1228
* 5 1913
s 13384
+ 13385 1
= 13386 393
imp 13387 89
all 13388
imp 13389 89
+ 398 13384
= 137 13391
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
imp 13390 13396
imp 13397 89
imp 317 13398
imp 1175 13399
all 13400
all 13401
imp 13402 2879
imp 13403 89
imp 13404 89
imp 382 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
= 64 1872
imp 13414 89
imp 13413 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
= 367 996
imp 13421 89
all 13422
imp 13423 89
imp 13382 89
= 3194 5
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13425 13430
imp 13424 13431
imp 13432 89
imp 13420 13433
imp 13434 89
imp 13435 89
imp 13383 13436
imp 13437 89
imp 13438 89
imp 13381 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13380 1518
imp 13309 1518
imp 525 13399
all 13447
all 13448
imp 13449 561
imp 13450 89
imp 13451 89
imp 382 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 13312
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 13318 13430
imp 13424 13466
imp 13467 89
imp 13465 13468
imp 13469 89
imp 13470 89
imp 13446 13471
imp 13472 89
imp 13473 89
imp 13445 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 114
imp 13444 13480
all 13481
all 13482
+ 1244 996
* 13484 13484
+ 13485 1244
+ 1915 13486
* 13487 13487
+ 13488 1915
+ 1911 13489
* 13490 13490
+ 13491 1911
+ 1966 13492
* 13493 13493
+ 13494 1966
+ 1913 13495
* 13496 13496
+ 13497 1913
s 13498
+ 13499 1
= 13500 6521
imp 13501 89
all 13502
imp 13503 89
+ 6526 13498
= 17 13505
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 13504 13510
imp 13511 89
imp 13512 89
imp 7371 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
= 663 1909
imp 13522 89
all 13523
imp 13524 89
* 158 1
= 13526 1909
imp 13527 89
all 13528
imp 13529 89
imp 13525 13530
= 25 4818
imp 13532 89
all 13533
imp 13534 89
= 70 4818
imp 13536 89
all 13537
imp 13538 89
= 1373 4818
imp 13540 89
all 13541
imp 13542 89
* 156 1
= 13544 4818
imp 13545 89
all 13546
imp 13547 89
imp 13543 13548
+ 1915 122
* 13550 13550
+ 13551 1915
+ 1911 13552
* 13553 13553
+ 13554 1911
+ 1966 13555
* 13556 13556
+ 13557 1966
+ 1913 13558
* 13559 13559
+ 13560 1913
+ 1872 13561
* 13562 13562
+ 13563 1872
s 13564
+ 13565 1
= 13566 6968
imp 13567 89
all 13568
imp 13569 89
+ 6973 13564
= 17 13571
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 13570 13576
imp 13577 89
imp 13578 89
imp 7798 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
= 2409 51
imp 13588 89
all 13589
imp 13590 89
imp 13591 1228
= 1872 0
imp 13593 1228
imp 1175 3503
all 13595
all 13596
imp 13597 2879
imp 13598 89
imp 13599 89
imp 382 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
= 64 2553
imp 13609 89
imp 13608 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13593 89
= 3620 5
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
imp 13616 13621
imp 3487 13622
imp 13623 89
imp 13615 13624
imp 13625 89
imp 13626 89
imp 13594 13627
imp 13628 89
imp 13629 89
imp 13592 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13591 1518
imp 13382 1518
imp 3517 13415
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13425 13621
imp 3487 13643
imp 13644 89
imp 13642 13645
imp 13646 89
imp 13647 89
imp 13637 13648
imp 13649 89
imp 13650 89
imp 13636 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 114
imp 13635 13657
all 13658
all 13659
imp 13587 13660
imp 13549 13661
imp 13539 13662
imp 11511 13663
imp 11499 13664
imp 7694 13665
imp 13535 13666
imp 7699 13667
= 123 2265
imp 13669 89
all 13670
imp 13671 89
= 663 2265
imp 13673 89
all 13674
imp 13675 89
= 1278 2265
imp 13677 89
all 13678
imp 13679 89
* 1133 1
= 13681 2265
imp 13682 89
all 13683
imp 13684 89
imp 13680 13685
+ 1966 2214
* 13687 13687
+ 13688 1966
+ 1913 13689
* 13690 13690
+ 13691 1913
+ 1872 13692
* 13693 13693
+ 13694 1872
+ 2553 13695
* 13696 13696
+ 13697 2553
s 13698
+ 13699 1
= 13700 7401
imp 13701 89
all 13702
imp 13703 89
+ 7406 13698
= 17 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13704 13710
imp 13711 89
imp 13712 89
imp 8221 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
+ 1915 1
= 13722 51
imp 13723 89
all 13724
imp 13725 89
imp 13726 1228
= 2553 0
imp 13728 1228
imp 1175 3548
all 13730
all 13731
imp 13732 2879
imp 13733 89
imp 13734 89
imp 382 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
= 64 1737
imp 13744 89
imp 13743 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
= 367 1915
imp 13751 89
all 13752
imp 13753 89
imp 13728 89
= 3244 5
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13755 13760
imp 13754 13761
imp 13762 89
imp 13750 13763
imp 13764 89
imp 13765 89
imp 13729 13766
imp 13767 89
imp 13768 89
imp 13727 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13726 1518
imp 13593 1518
imp 525 3548
all 13777
all 13778
imp 13779 561
imp 13780 89
imp 13781 89
imp 382 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 13610
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13616 13760
imp 13754 13796
imp 13797 89
imp 13795 13798
imp 13799 89
imp 13800 89
imp 13776 13801
imp 13802 89
imp 13803 89
imp 13775 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 114
imp 13774 13810
all 13811
all 13812
imp 13721 13813
imp 13686 13814
imp 13676 13815
imp 11604 13816
imp 11592 13817
imp 8117 13818
imp 13672 13819
imp 8122 13820
all 13821
= 138 4572
imp 13823 89
all 13824
imp 13825 89
= 8542 4573
imp 13827 89
all 13828
imp 13829 89
imp 11685 11685
imp 1497 13831
imp 11681 13832
all 13833
= 1373 4572
imp 13835 89
all 13836
imp 13837 89
= 1427 4572
imp 13839 89
all 13840
imp 13841 89
* 387 137
* 13843 1
= 13844 4572
imp 13845 89
all 13846
imp 13847 89
imp 13842 13848
+ 1872 2217
* 13850 13850
+ 13851 1872
+ 2553 13852
* 13853 13853
+ 13854 2553
+ 1737 13855
* 13856 13856
+ 13857 1737
s 13858
+ 13859 1
= 13860 7828
imp 13861 89
all 13862
imp 13863 89
+ 7833 13858
= 17 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13864 13870
imp 13871 89
imp 13872 89
imp 8621 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
+ 1911 1
= 13882 51
imp 13883 89
all 13884
imp 13885 89
imp 13886 1228
= 1737 0
imp 13888 1228
imp 1756 2879
imp 13890 89
imp 13891 89
imp 382 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
= 64 1933
imp 13901 89
imp 13900 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
= 367 1911
imp 13908 89
all 13909
imp 13910 89
imp 13888 89
* 1911 1
= 13913 5
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13912 13918
imp 13911 13919
imp 13920 89
imp 13907 13921
imp 13922 89
imp 13923 89
imp 13889 13924
imp 13925 89
imp 13926 89
imp 13887 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13886 1518
imp 13728 1518
imp 525 1753
all 13935
all 13936
imp 13937 561
imp 13938 89
imp 13939 89
imp 382 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 13745
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13755 13918
imp 13911 13954
imp 13955 89
imp 13953 13956
imp 13957 89
imp 13958 89
imp 13934 13959
imp 13960 89
imp 13961 89
imp 13933 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 114
imp 13932 13968
all 13969
all 13970
imp 13881 13971
imp 13849 13972
imp 13838 13973
imp 13834 13974
imp 13830 13975
imp 8541 13976
imp 13826 13977
imp 8546 13978
all 13979
all 13980
= 3908 2584
imp 13982 89
all 13983
imp 13984 89
= 8943 2585
imp 13986 89
all 13987
imp 13988 89
= 8 4471
imp 13990 89
all 13991
imp 13992 89
imp 11790 11790
imp 1497 13994
imp 13993 13995
all 13996
= 1278 2584
imp 13998 89
all 13999
imp 14000 89
= 4250 2584
imp 14002 89
all 14003
imp 14004 89
* 474 250
* 14006 1
= 14007 2584
imp 14008 89
all 14009
imp 14010 89
imp 14005 14011
+ 1737 2220
* 14013 14013
+ 14014 1737
+ 1933 14015
* 14016 14016
+ 14017 1933
s 14018
+ 14019 1
= 14020 8251
imp 14021 89
all 14022
imp 14023 89
+ 8256 14018
= 17 14025
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14024 14030
imp 14031 89
imp 14032 89
imp 9022 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
+ 1966 1
= 14042 51
imp 14043 89
all 14044
imp 14045 89
imp 14046 1228
= 1933 0
imp 14048 1228
imp 2991 2879
imp 14050 89
imp 14051 89
imp 382 14052
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
= 64 1940
imp 14061 89
imp 14060 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
= 367 1966
imp 14068 89
all 14069
imp 14070 89
imp 14048 89
* 1966 1
= 14073 5
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14072 14078
imp 14071 14079
imp 14080 89
imp 14067 14081
imp 14082 89
imp 14083 89
imp 14049 14084
imp 14085 89
imp 14086 89
imp 14047 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14046 1518
imp 13888 1518
imp 525 2988
all 14095
all 14096
imp 14097 561
imp 14098 89
imp 14099 89
imp 382 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 13902
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 13912 14078
imp 14071 14114
imp 14115 89
imp 14113 14116
imp 14117 89
imp 14118 89
imp 14094 14119
imp 14120 89
imp 14121 89
imp 14093 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 114
imp 14092 14128
all 14129
all 14130
imp 14041 14131
imp 14012 14132
imp 14001 14133
imp 13997 14134
imp 13989 14135
imp 8942 14136
imp 13985 14137
imp 8947 14138
all 14139
all 14140
all 14141
= 4033 4471
imp 14143 89
all 14144
imp 14145 89
= 9344 5343
imp 14147 89
all 14148
imp 14149 89
= 8 2480
imp 14151 89
all 14152
imp 14153 89
imp 11908 11908
imp 1497 14155
imp 14154 14156
all 14157
= 1427 4471
imp 14159 89
all 14160
imp 14161 89
= 12994 4471
imp 14163 89
all 14164
imp 14165 89
* 526 387
* 14167 1
= 14168 4471
imp 14169 89
all 14170
imp 14171 89
imp 14166 14172
+ 1940 2223
* 14174 14174
+ 14175 1940
s 14176
+ 14177 1
= 14178 8651
imp 14179 89
all 14180
imp 14181 89
+ 8656 14176
= 17 14183
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 14182 14188
imp 14189 89
imp 14190 89
imp 9423 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
= 1940 0
imp 14200 1228
= 64 2474
imp 14202 89
imp 3692 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14200 89
imp 14209 3710
imp 3703 14210
imp 14211 89
imp 14208 14212
imp 14213 89
imp 14214 89
imp 14201 14215
imp 14216 89
imp 14217 89
imp 3660 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 3764
all 14224
all 14225
imp 14199 14226
imp 14173 14227
imp 14162 14228
imp 14158 14229
imp 14150 14230
imp 9343 14231
imp 14146 14232
imp 9348 14233
all 14234
all 14235
all 14236
all 14237
= 1987 2480
imp 14239 89
all 14240
imp 14241 89
= 9722 5815
imp 14243 89
all 14244
imp 14245 89
= 8 5241
imp 14247 89
all 14248
imp 14249 89
imp 12068 12068
imp 1497 14251
imp 14250 14252
all 14253
= 4250 2480
imp 14255 89
all 14256
imp 14257 89
= 3194 2480
imp 14259 89
all 14260
imp 14261 89
* 996 474
* 14263 1
= 14264 2480
imp 14265 89
all 14266
imp 14267 89
imp 14262 14268
* 6718 4471
s 14270
= 2196 14271
imp 14272 89
all 14273
imp 14274 89
* 1 14271
+ 14276 1951
= 2480 14277
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 14275 14282
imp 14283 89
imp 14284 9814
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
+ 1872 1
= 14293 51
imp 14294 89
all 14295
imp 14296 89
imp 14297 1228
imp 3314 2879
imp 14299 89
imp 14300 89
imp 382 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 3694
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
= 367 1872
imp 14315 89
all 14316
imp 14317 89
= 4674 5
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 3704 14323
imp 14318 14324
imp 14325 89
imp 14314 14326
imp 14327 89
imp 14328 89
imp 3662 14329
imp 14330 89
imp 14331 89
imp 14298 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14297 1518
imp 525 3311
all 14339
all 14340
imp 14341 561
imp 14342 89
imp 14343 89
imp 382 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
imp 14352 3743
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 3749 14323
imp 14318 14358
imp 14359 89
imp 14357 14360
imp 14361 89
imp 14362 89
imp 3727 14363
imp 14364 89
imp 14365 89
imp 14338 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 114
imp 14337 14372
all 14373
all 14374
imp 14292 14375
imp 14269 14376
imp 14258 14377
imp 14254 14378
imp 14246 14379
imp 9721 14380
imp 14242 14381
imp 9726 14382
all 14383
all 14384
all 14385
all 14386
all 14387
= 12953 5241
imp 14389 89
all 14390
imp 14391 89
= 2189 6268
imp 14393 89
all 14394
imp 14395 89
= 8 5713
imp 14397 89
all 14398
imp 14399 89
imp 12205 3611
imp 1497 14401
imp 14400 14402
all 14403
= 12994 474
imp 14405 89
all 14406
imp 14407 89
* 1244 526
* 14409 1
= 14410 474
imp 14411 89
all 14412
imp 14413 89
imp 3624 14414
* 7166 2480
s 14416
= 2196 14417
imp 14418 89
all 14419
imp 14420 89
* 1 14417
+ 14422 1951
= 5241 14423
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 14421 14428
imp 14429 89
imp 14430 2244
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
+ 2553 1
= 14439 51
imp 14440 89
all 14441
imp 14442 89
imp 14443 1228
imp 1175 3214
all 14445
all 14446
imp 14447 2879
imp 14448 89
imp 14449 89
imp 382 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 14458 3694
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
= 4970 5
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
imp 3704 14468
imp 4664 14469
imp 14470 89
imp 14463 14471
imp 14472 89
imp 14473 89
imp 3662 14474
imp 14475 89
imp 14476 89
imp 14444 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14443 1518
imp 525 3214
all 14484
all 14485
imp 14486 561
imp 14487 89
imp 14488 89
imp 382 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 3743
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 3749 14468
imp 4664 14503
imp 14504 89
imp 14502 14505
imp 14506 89
imp 14507 89
imp 3727 14508
imp 14509 89
imp 14510 89
imp 14483 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 114
imp 14482 14517
all 14518
all 14519
imp 14438 14520
imp 14415 14521
imp 14408 14522
imp 14404 14523
imp 14396 14524
imp 2188 14525
imp 14392 14526
imp 10084 14527
all 14528
all 14529
all 14530
all 14531
all 14532
all 14533
= 2180 6268
imp 14535 89
all 14536
imp 14537 89
= 2189 6718
imp 14539 89
all 14540
imp 14541 89
imp 12318 3611
imp 1497 14543
imp 3603 14544
all 14545
= 3244 474
imp 14547 89
all 14548
imp 14549 89
* 1915 996
* 14551 1
= 14552 474
imp 14553 89
all 14554
imp 14555 89
imp 14550 14556
* 1732 5241
s 14558
= 2196 14559
imp 14560 89
all 14561
imp 14562 89
* 1 14559
+ 14564 1951
= 5713 14565
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 14563 14570
imp 14571 89
imp 14572 2244
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
+ 1737 1
= 14581 51
imp 14582 89
all 14583
imp 14584 89
imp 14585 1228
imp 1175 4834
all 14587
all 14588
imp 14589 2879
imp 14590 89
imp 14591 89
imp 382 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 3694
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
= 5443 5
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 3704 14610
imp 2678 14611
imp 14612 89
imp 14605 14613
imp 14614 89
imp 14615 89
imp 3662 14616
imp 14617 89
imp 14618 89
imp 14586 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14585 1518
imp 525 4834
all 14626
all 14627
imp 14628 561
imp 14629 89
imp 14630 89
imp 382 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 3743
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 3749 14610
imp 2678 14645
imp 14646 89
imp 14644 14647
imp 14648 89
imp 14649 89
imp 3727 14650
imp 14651 89
imp 14652 89
imp 14625 14653
imp 14654 89
imp 14655 89
all 14656
imp 14657 89
imp 14658 114
imp 14624 14659
all 14660
all 14661
imp 14580 14662
imp 14557 14663
imp 3619 14664
imp 14546 14665
imp 14542 14666
imp 2188 14667
imp 3594 14668
imp 14538 14669
all 14670
all 14671
all 14672
all 14673
all 14674
all 14675
all 14676
= 7 137
imp 14678 89
all 14679
imp 14680 89
imp 14681 13256
imp 654 14682
all 14683
imp 2499 2879
imp 14685 89
imp 14686 89
imp 382 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14695 13102
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
= 59 474
imp 14701 89
all 14702
imp 14703 89
imp 1490 12724
imp 14704 14705
all 14706
imp 14707 89
imp 4080 14708
imp 14709 89
= 1 474
imp 1490 14711
imp 3611 14712
all 14713
imp 14714 89
imp 2178 14715
imp 14716 89
imp 1287 5257
all 14718
all 14719
imp 14720 1307
imp 14721 89
imp 14722 89
imp 382 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 13145
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
= 7 250
imp 14737 89
all 14738
imp 14739 89
imp 7449 13280
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14740 14746
imp 654 14747
all 14748
= 2180 6718
imp 14750 89
all 14751
imp 14752 89
= 2189 7166
imp 14754 89
all 14755
imp 14756 89
imp 12444 3611
imp 1497 14758
imp 3603 14759
all 14760
= 13913 474
imp 14762 89
all 14763
imp 14764 89
* 1911 996
* 14766 1
= 14767 474
imp 14768 89
all 14769
imp 14770 89
imp 14765 14771
* 1732 5713
s 14773
= 2196 14774
imp 14775 89
all 14776
imp 14777 89
* 1 14774
+ 14779 1951
= 6167 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14778 14785
imp 14786 89
imp 14787 2244
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
+ 1933 1
= 14796 51
imp 14797 89
all 14798
imp 14799 89
imp 14800 1228
imp 1175 2281
all 14802
all 14803
imp 14804 2879
imp 14805 89
imp 14806 89
imp 382 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 3694
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
= 5915 5
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 3704 14825
imp 5433 14826
imp 14827 89
imp 14820 14828
imp 14829 89
imp 14830 89
imp 3662 14831
imp 14832 89
imp 14833 89
imp 14801 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14800 1518
imp 525 2281
all 14841
all 14842
imp 14843 561
imp 14844 89
imp 14845 89
imp 382 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 3743
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 3749 14825
imp 5433 14860
imp 14861 89
imp 14859 14862
imp 14863 89
imp 14864 89
imp 3727 14865
imp 14866 89
imp 14867 89
imp 14840 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 114
imp 14839 14874
all 14875
all 14876
imp 14795 14877
imp 14772 14878
imp 3619 14879
imp 14761 14880
imp 14757 14881
imp 2188 14882
imp 3594 14883
imp 14753 14884
all 14885
all 14886
all 14887
all 14888
all 14889
all 14890
all 14891
all 14892
imp 12898 14893
imp 11412 14894
imp 1497 14895
imp 14749 14896
imp 14736 14897
imp 730 14898
imp 14717 14899
imp 7690 14900
imp 7686 14901
imp 3856 14902
imp 3814 14903
imp 3802 14904
imp 3290 14905
imp 2968 14906
imp 2848 14907
imp 2472 14908
= 1 526
imp 1490 14910
imp 3585 14911
all 14912
imp 14913 89
imp 3162 14914
imp 14915 89
imp 525 5729
all 14917
all 14918
imp 14919 561
imp 14920 89
imp 14921 89
imp 382 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 13280
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 7876 3253
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
imp 789 14941
imp 654 14942
all 14943
= 2180 7166
imp 14945 89
all 14946
imp 14947 89
= 2189 7600
imp 14949 89
all 14950
imp 14951 89
= 59 7065
imp 14953 89
all 14954
imp 14955 89
imp 14956 3611
imp 1497 14957
imp 3603 14958
all 14959
* 1732 6167
s 14961
= 2196 14962
imp 14963 89
all 14964
imp 14965 89
* 1 14962
+ 14967 1951
= 6617 14968
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 14966 14973
imp 14974 89
imp 14975 2244
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
+ 1940 1
= 14984 51
imp 14985 89
all 14986
imp 14987 89
imp 14988 1228
imp 1175 5182
all 14990
all 14991
imp 14992 2879
imp 14993 89
imp 14994 89
imp 382 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 3694
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
= 6368 5
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 3704 15013
imp 5905 15014
imp 15015 89
imp 15008 15016
imp 15017 89
imp 15018 89
imp 3662 15019
imp 15020 89
imp 15021 89
imp 14989 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 14988 1518
imp 525 5182
all 15029
all 15030
imp 15031 561
imp 15032 89
imp 15033 89
imp 382 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 3743
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 3749 15013
imp 5905 15048
imp 15049 89
imp 15047 15050
imp 15051 89
imp 15052 89
imp 3727 15053
imp 15054 89
imp 15055 89
imp 15028 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 114
imp 15027 15062
all 15063
all 15064
imp 14983 15065
imp 3631 15066
imp 3619 15067
imp 14960 15068
imp 14952 15069
imp 2188 15070
imp 3594 15071
imp 14948 15072
all 15073
all 15074
all 15075
all 15076
all 15077
all 15078
all 15079
all 15080
imp 12999 15081
imp 11507 15082
imp 1497 15083
imp 14944 15084
imp 14935 15085
imp 650 15086
imp 14916 15087
imp 8113 15088
imp 8109 15089
imp 3856 15090
imp 3814 15091
imp 3802 15092
imp 3290 15093
imp 2968 15094
imp 2848 15095
imp 2472 15096
all 15097
imp 525 6183
all 15099
all 15100
imp 15101 561
imp 15102 89
imp 15103 89
imp 382 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 3527
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 8299 3572
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 789 15123
imp 654 15124
all 15125
= 2180 7600
imp 15127 89
all 15128
imp 15129 89
= 2189 8023
imp 15131 89
all 15132
imp 15133 89
= 59 7499
imp 15135 89
all 15136
imp 15137 89
imp 15138 3611
imp 1497 15139
imp 3603 15140
all 15141
* 1732 6617
s 15143
= 2196 15144
imp 15145 89
all 15146
imp 15147 89
* 1 15144
+ 15149 1951
= 7065 15150
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 15148 15155
imp 15156 89
imp 15157 2244
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15165 3767
imp 3631 15166
imp 3619 15167
imp 15142 15168
imp 15134 15169
imp 2188 15170
imp 3594 15171
imp 15130 15172
all 15173
all 15174
all 15175
all 15176
all 15177
all 15178
all 15179
all 15180
imp 3586 15181
imp 11600 15182
imp 1497 15183
imp 15126 15184
imp 15117 15185
imp 650 15186
imp 2859 15187
imp 8537 15188
imp 8533 15189
imp 3856 15190
imp 3814 15191
imp 3802 15192
imp 3290 15193
imp 2968 15194
imp 2848 15195
imp 2472 15196
all 15197
all 15198
= 249 8897
imp 15200 89
all 15201
imp 15202 89
+ 8902 137
= 2265 15204
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 15203 15209
imp 15210 89
imp 3459 8914
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
imp 15211 15220
imp 15221 89
imp 15222 89
imp 8895 15223
imp 15224 89
imp 15225 89
imp 8813 15226
imp 15227 89
imp 15228 89
imp 8798 15229
imp 15230 89
imp 525 6633
all 15232
all 15233
imp 15234 561
imp 15235 89
imp 15236 89
imp 382 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 3527
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 8699 3572
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 789 15256
imp 654 15257
all 15258
= 2180 8023
imp 15260 89
all 15261
imp 15262 89
= 2189 8447
imp 15264 89
all 15265
imp 15266 89
= 59 7922
imp 15268 89
all 15269
imp 15270 89
imp 15271 3611
imp 1497 15272
imp 3603 15273
all 15274
* 1732 7065
s 15276
= 2196 15277
imp 15278 89
all 15279
imp 15280 89
* 1 15277
+ 15282 1951
= 7499 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 15281 15288
imp 15289 89
imp 15290 2244
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 3767
imp 3631 15299
imp 3619 15300
imp 15275 15301
imp 15267 15302
imp 2188 15303
imp 3594 15304
imp 15263 15305
all 15306
all 15307
all 15308
all 15309
all 15310
all 15311
all 15312
all 15313
imp 3586 15314
imp 11685 15315
imp 1497 15316
imp 15259 15317
imp 15250 15318
imp 650 15319
imp 2859 15320
imp 8938 15321
imp 15231 15322
imp 3856 15323
imp 3814 15324
imp 3802 15325
imp 3290 15326
imp 2968 15327
imp 2848 15328
imp 2472 15329
all 15330
all 15331
all 15332
imp 3291 9191
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
= 2320 9201
imp 15342 89
all 15343
imp 15344 89
+ 9206 250
= 4572 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15345 15351
imp 15352 89
= 249 9298
imp 15354 89
all 15355
imp 15356 89
+ 9303 137
= 4572 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15357 15363
imp 15364 89
imp 3459 9315
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 15365 15374
imp 15375 89
imp 15376 89
imp 9296 15377
imp 15378 89
imp 15379 89
imp 15353 15380
imp 15381 89
imp 15382 89
imp 15341 15383
imp 15384 89
imp 525 7081
all 15386
all 15387
imp 15388 561
imp 15389 89
imp 15390 89
imp 382 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 3527
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 9100 3572
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 789 15410
imp 654 15411
all 15412
= 2180 8447
imp 15414 89
all 15415
imp 15416 89
= 2189 8848
imp 15418 89
all 15419
imp 15420 89
= 59 8346
imp 15422 89
all 15423
imp 15424 89
imp 15425 3611
imp 1497 15426
imp 3603 15427
all 15428
* 1732 7499
s 15430
= 2196 15431
imp 15432 89
all 15433
imp 15434 89
* 1 15431
+ 15436 1951
= 7922 15437
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 15435 15442
imp 15443 89
imp 15444 2244
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15452 3767
imp 3631 15453
imp 3619 15454
imp 15429 15455
imp 15421 15456
imp 2188 15457
imp 3594 15458
imp 15417 15459
all 15460
all 15461
all 15462
all 15463
all 15464
all 15465
all 15466
all 15467
imp 3586 15468
imp 11790 15469
imp 1497 15470
imp 15413 15471
imp 15404 15472
imp 650 15473
imp 2859 15474
imp 9339 15475
imp 15385 15476
imp 3856 15477
imp 3814 15478
imp 3802 15479
imp 3290 15480
imp 2968 15481
imp 2848 15482
imp 2472 15483
all 15484
all 15485
all 15486
all 15487
imp 3291 9593
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
= 2584 3354
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 3352 15501
imp 15502 89
= 5241 3373
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 3371 15508
imp 15509 89
= 5241 3388
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 3386 15515
imp 15516 89
imp 15517 9668
imp 15510 15518
imp 9612 15519
all 15520
all 15521
all 15522
* 5343 387
s 15524
= 249 15525
imp 15526 89
all 15527
imp 15528 89
* 1 15525
+ 15530 137
= 2584 15531
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15529 15536
imp 15537 89
imp 3459 9693
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 15538 15547
imp 15548 89
imp 15549 89
imp 15523 15550
imp 15551 89
imp 15552 89
imp 15503 15553
imp 15554 89
imp 15555 89
imp 15496 15556
imp 15557 89
imp 525 7515
all 15559
all 15560
imp 15561 561
imp 15562 89
imp 15563 89
imp 382 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 3527
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 9501 3572
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
imp 789 15583
imp 654 15584
all 15585
= 2180 8848
imp 15587 89
all 15588
imp 15589 89
= 2189 9249
imp 15591 89
all 15592
imp 15593 89
= 59 8747
imp 15595 89
all 15596
imp 15597 89
imp 15598 3611
imp 1497 15599
imp 3603 15600
all 15601
= 8346 3639
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 3637 15607
imp 15608 89
imp 15609 2244
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 3767
imp 3631 15618
imp 3619 15619
imp 15602 15620
imp 15594 15621
imp 2188 15622
imp 3594 15623
imp 15590 15624
all 15625
all 15626
all 15627
all 15628
all 15629
all 15630
all 15631
all 15632
imp 3586 15633
imp 11908 15634
imp 1497 15635
imp 15586 15636
imp 15577 15637
imp 650 15638
imp 2859 15639
imp 9717 15640
imp 15558 15641
imp 3856 15642
imp 3814 15643
imp 3802 15644
imp 3290 15645
imp 2968 15646
imp 2848 15647
imp 2472 15648
all 15649
all 15650
all 15651
all 15652
all 15653
imp 3291 9972
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 3395 10026
imp 3380 15663
imp 9984 15664
all 15665
all 15666
all 15667
* 5815 387
s 15669
= 249 15670
imp 15671 89
all 15672
imp 15673 89
* 1 15670
+ 15675 137
= 474 15676
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
imp 15674 15681
imp 15682 89
imp 3459 10051
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 15683 15692
imp 15693 89
imp 15694 89
imp 15668 15695
imp 15696 89
imp 15697 89
imp 3361 15698
imp 15699 89
imp 15700 89
imp 15662 15701
imp 15702 89
imp 525 7938
all 15704
all 15705
imp 15706 561
imp 15707 89
imp 15708 89
imp 382 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 3527
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 9879 3572
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 789 15728
imp 654 15729
all 15730
= 2180 9249
imp 15732 89
all 15733
imp 15734 89
= 2189 9627
imp 15736 89
all 15737
imp 15738 89
= 59 9148
imp 15740 89
all 15741
imp 15742 89
imp 15743 3611
imp 1497 15744
imp 3603 15745
all 15746
imp 15747 3770
imp 15739 15748
imp 2188 15749
imp 3594 15750
imp 15735 15751
all 15752
all 15753
all 15754
all 15755
all 15756
all 15757
all 15758
all 15759
imp 3586 15760
imp 12068 15761
imp 1497 15762
imp 15731 15763
imp 15722 15764
imp 650 15765
imp 2859 15766
imp 10075 15767
imp 15703 15768
imp 3856 15769
imp 3814 15770
imp 3802 15771
imp 3290 15772
imp 2968 15773
imp 2848 15774
imp 2472 15775
all 15776
all 15777
all 15778
all 15779
all 15780
all 15781
imp 3291 10331
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 3395 10381
imp 3380 15791
imp 3365 15792
all 15793
all 15794
all 15795
imp 3459 10391
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 3458 15805
imp 15806 89
imp 15807 89
imp 15796 15808
imp 15809 89
imp 15810 89
imp 3361 15811
imp 15812 89
imp 15813 89
imp 15790 15814
imp 15815 89
imp 525 8362
all 15817
all 15818
imp 15819 561
imp 15820 89
imp 15821 89
imp 382 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 3527
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 10237 3572
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 789 15841
imp 654 15842
all 15843
= 2189 9985
imp 15845 89
all 15846
imp 15847 89
= 59 9550
imp 15849 89
all 15850
imp 15851 89
imp 15852 3611
imp 1497 15853
imp 3603 15854
all 15855
imp 15856 3770
imp 15848 15857
imp 2188 15858
imp 3594 15859
imp 3590 15860
all 15861
all 15862
all 15863
all 15864
all 15865
all 15866
all 15867
all 15868
imp 3586 15869
imp 12205 15870
imp 1497 15871
imp 15844 15872
imp 15835 15873
imp 650 15874
imp 2859 15875
imp 10415 15876
imp 15816 15877
imp 3856 15878
imp 3814 15879
imp 3802 15880
imp 3290 15881
imp 2968 15882
imp 2848 15883
imp 2472 15884
all 15885
all 15886
all 15887
all 15888
all 15889
all 15890
all 15891
imp 3295 10668
all 15893
all 15894
imp 15895 89
imp 3291 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 3481
imp 15905 89
imp 525 8763
all 15907
all 15908
imp 15909 561
imp 15910 89
imp 15911 89
imp 382 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 3527
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 10577 3572
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
imp 789 15931
imp 654 15932
all 15933
imp 15934 3786
imp 15925 15935
imp 650 15936
imp 2859 15937
imp 10686 15938
imp 15906 15939
imp 3856 15940
imp 3814 15941
imp 3802 15942
imp 3290 15943
imp 2968 15944
imp 2848 15945
imp 2472 15946
all 15947
all 15948
all 15949
all 15950
all 15951
all 15952
all 15953
all 15954
spec 4413 1909 10794
spec 15955 2474 15956
spec 15892 1940 15957
spec 15782 1933 15958
spec 15654 1737 15959
spec 15488 2553 15960
spec 15333 1872 15961
spec 15199 250 15962
spec 15098 17 15963
spec 14909 1 15964
mp 2472 15965 10794
mp 2848 15966 10794
mp 2968 15967 10794
mp 3290 15968 10794
mp 3802 15969 10794
mp 3814 15970 10794
mp 3856 15971 10794
mp 7252 15972 10794
mp 7256 15973 10794
mp 14710 15974 10794
mp 844 15975 10794
mp 14700 15976 10794
mp 14684 15977 10794
mp 1497 15978 10794
* 5 17
= 1 719
= 663 573
spec 66 17 10794
spec 15982 5 15983
refl 69
law 15985
subst 15981 69 15980 15984 15986
= 70 122
imp 15988 89
all 15989
imp 15990 89
= 70 158
imp 15992 89
all 15993
imp 15994 89
imp 15991 15995
spec 674 1 10794
spec 673 5 15997
spec 15996 17 15998
mp 693 15999 10794
subst 1085 15980 69 15987 16000
subst 1085 69 2474 10794 16001
mp 11315 15979 16002
= 1427 1909
imp 16004 89
all 16005
imp 16006 89
= 1427 4818
imp 16008 89
all 16009
imp 16010 89
imp 6993 13102
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
= 4250 2265
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 13255 16021
imp 654 16022
imp 14717 16023
imp 3856 16024
imp 3814 16025
imp 3802 16026
imp 3290 16027
imp 2968 16028
imp 2848 16029
imp 2472 16030
imp 1045 13280
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
= 12994 17
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 16036 16041
imp 654 16042
imp 14916 16043
imp 3856 16044
imp 3814 16045
imp 3802 16046
imp 3290 16047
imp 2968 16048
imp 2848 16049
imp 2472 16050
all 16051
spec 4423 250 10794
spec 16052 1909 16053
spec 16031 2474 16054
mp 2472 16055 10794
mp 2848 16056 10794
mp 2968 16057 10794
mp 3290 16058 10794
mp 3802 16059 10794
mp 3814 16060 10794
mp 3856 16061 10794
mp 14710 16062 10794
mp 7260 16063 10794
mp 16016 16064 10794
= 4250 4818
imp 16066 89
all 16067
imp 16068 89
= 7700 5
imp 16070 89
all 16071
imp 16072 89
imp 16073 12897
imp 16069 16074
imp 1085 12998
imp 16040 16076
all 16077
spec 1093 250 10794
spec 16078 2474 16079
spec 16075 1909 16080
mp 16007 16081 10794
mp 7270 16082 10794
mp 16011 16065 16083
intro 16084
= 4250 17
imp 16086 89
all 16087
imp 16088 89
imp 1085 12897
imp 16089 16090
spec 16078 1 16079
spec 16091 2474 16092
mp 4120 16093 10794
mp 11315 16094 16002
mp 16007 16085 16095
intro 16096
mp 4121 16003 16097
spec 14677 2474 16098
spec 14534 2474 16099
spec 14388 1915 16100
spec 14238 1244 16101
spec 14142 996 16102
spec 13981 526 16103
spec 13822 474 16104
spec 13668 387 16105
mp 7265 16106 10794
= 2474 0
imp 16108 89
spec 1526 1 10794
spec 1525 2474 16110
mp 11315 16111 16002
= 0 2474
spec 12720 2474 12721
mp 7260 16114 10794
= 1 1909
refl 2474
law 16117
subst 16116 2474 0 10794 16118
mp 16113 16115 16119
intro 16120
mp 16109 16112 16121
mp 11311 16107 16122
mp 7260 16123 10794
spec 102 2475 10794
mp 11404 16124 16125
imp 214 11509
all 16127
spec 3899 2474 10794
spec 16128 2474 16129
mp 11416 16126 16130
mp 11315 16131 16002
spec 13546 1 10794
* 156 5
= 16134 1
* 122 59
* 137 69
= 16137 1
= 16137 1373
refl 16136
law 16140
subst 16139 59 17 10794 16141
subst 16138 719 1909 10794 16142
* 5 122
* 1 16144
= 1 16137
* 122 64
* 137 15980
= 16148 1
* 1 158
* 5 156
= 16151 59
* 1 137
= 1373 16153
spec 66 122 10794
spec 16154 5 16155
refl 16150
law 16157
subst 16152 158 16144 16156 16158
* 573 5
* 5 137
* 16161 1
* 5 1373
= 16162 16163
spec 86 1 10794
spec 85 122 16165
spec 16164 5 16166
* 663 5
* 1371 17
= 16169 3930
spec 16154 1 16155
refl 16168
law 16172
subst 16170 663 573 16171 16173
= 1 16169
* 1371 1
* 137 59
= 16176 16177
* 1339 1
* 250 59
= 16179 16180
all 16181
spec 86 122 10794
spec 16182 1 16183
spec 16178 5 16184
subst 16175 16168 16147 16185 16173
subst 16149 16168 16160 16174 16186
subst 16149 16160 16150 16167 16187
subst 16149 16150 16145 16159 16188
= 70 3930
spec 66 5 10794
spec 16190 1 16191
subst 16139 59 64 16192 16141
subst 16138 16147 16145 16189 16193
subst 16146 16136 16145 16194 16141
* 16144 1
* 1409 5
= 16197 1
* 5 573
* 17 16161
= 16200 1
* 64 122
* 15980 1
* 5 70
= 16203 16204
spec 85 5 16165
spec 16205 122 16206
* 59 122
* 69 137
= 16209 16153
refl 16208
law 16211
subst 16210 59 64 16192 16212
= 1 16209
= 13526 16136
all 16215
spec 86 5 10794
spec 16216 1 16217
spec 84 122 16218
subst 16214 16208 16199 16219 16212
subst 16201 16208 16202 16213 16220
subst 16201 16202 16145 16207 16221
* 5 663
* 17 1371
= 16224 70
refl 16223
law 16226
subst 16225 663 573 16171 16227
* 1409 1
* 17 1373
= 16229 16230
spec 16216 122 16217
spec 16231 1 16232
subst 16198 16223 16199 16228 16233
subst 16198 16199 16145 16222 16234
= 16134 64
refl 13526
law 16237
subst 16236 158 16144 16156 16238
subst 16135 16196 16145 16235 16239
subst 16135 16145 16136 16195 16240
subst 16135 16136 1909 16143 16241
mp 13527 16133 16242
intro 16243
mp 13548 10794 16244
intro 16245
gen 16246
mp 692 10794 16247
intro 16248
dne 16249
intro 16250
mp 13531 16132 16251
mp 13521 16252 10794
intro 16253
mp 693 10794 10794
intro 16255
intro 16256
mp 1722 10794 16257
intro 16258
dne 16259
mp 693 16254 16260
intro 16261
mp 1497 10794 10794
intro 16263
intro 16264
mp 1722 10794 16265
intro 16266
dne 16267
mp 1497 16262 16268
intro 16269
mp 1723 16270 10794
mp 13483 10794 16271
intro 16272
gen 16273
mp 1725 13376 16274
intro 16275
dne 16276
mp 13356 10794 16277
intro 16278
gen 16279
mp 11114 13308 16280
intro 16281
dne 16282
mp 13198 10794 16283
intro 16284
= 1 137
imp 1490 16286
imp 738 16287
all 16288
imp 16289 89
imp 2901 16290
imp 16291 89
imp 6105 13077
imp 654 16293
all 16294
= 138 1915
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 16295 16300
imp 16301 89
imp 16302 89
imp 13205 16303
imp 16304 89
imp 16305 89
imp 16292 16306
imp 16307 89
spec 6592 122 10794
mp 16292 10794 10794
mp 13205 10794 10794
subst 13111 1 1933 10794 10794
mp 16295 10794 16312
= 1373 1915
imp 16314 89
all 16315
imp 16316 89
= 3908 5
imp 16318 89
all 16319
imp 16320 89
imp 202 16321
imp 1282 16322
spec 1526 122 10794
spec 16323 1244 16324
imp 16317 13205
imp 13205 16317
imp 16327 89
imp 16326 16328
= 3817 6071
imp 16330 89
all 16331
imp 16332 89
+ 6076 3815
= 17 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16333 16339
imp 16340 89
imp 16341 89
imp 6069 16342
imp 16343 89
imp 16344 89
imp 382 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 6546 4259
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 1282 16358
imp 16358 1282
imp 16360 89
imp 16359 16361
imp 16362 89
imp 16353 16363
imp 3856 16364
imp 3814 16365
imp 3802 16366
imp 3290 16367
imp 2968 16368
imp 2848 16369
imp 2472 16370
imp 6108 3830
imp 16372 89
imp 16373 89
imp 382 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 4120 13250
imp 13250 4120
imp 16384 89
imp 16383 16385
imp 16386 89
imp 16382 16387
imp 3856 16388
imp 3814 16389
imp 3802 16390
imp 3290 16391
imp 2968 16392
imp 2848 16393
imp 2472 16394
all 16395
imp 12897 13269
imp 13269 12897
imp 16398 89
imp 16397 16399
imp 16400 89
imp 3841 16401
imp 3856 16402
imp 3814 16403
imp 3802 16404
imp 3290 16405
imp 2968 16406
imp 2848 16407
imp 2472 16408
all 16409
all 16410
spec 4434 122 10794
spec 16411 1940 16412
spec 16396 1933 16413
spec 16371 1244 16414
mp 2472 16415 10794
mp 2848 16416 10794
mp 2968 16417 10794
mp 3290 16418 10794
mp 3802 16419 10794
mp 3814 16420 10794
mp 3856 16421 10794
mp 6464 16422 10794
mp 16327 10794 10794
intro 16424
intro 16425
mp 16329 16423 16426
intro 16427
dne 16428
mp 13205 16429 10794
mp 16317 16325 16430
= 0 1244
spec 12720 1244 12721
mp 6468 16433 10794
= 1 1915
refl 1244
law 16436
subst 16435 1244 0 10794 16437
mp 16432 16434 16438
intro 16439
mp 12681 16431 16440
mp 16299 16313 16441
intro 16442
mp 16302 16311 16443
intro 16444
mp 16305 16310 16445
intro 16446
mp 16308 16309 16447
intro 16448
mp 6594 10794 16449
intro 16450
dne 16451
mp 13198 10794 16452
intro 16453
mp 13200 16285 16454
intro 16455
dne 16456
intro 16457
mp 13080 10794 10794
intro 16459
intro 16460
mp 13082 10794 16461
intro 16462
dne 16463
mp 13080 16458 16464
intro 16465
mp 13071 10794 10794
intro 16467
intro 16468
mp 13082 10794 16469
intro 16470
dne 16471
mp 13071 16466 16472
intro 16473
mp 13083 10794 10794
intro 16475
intro 16476
mp 13085 10794 16477
intro 16478
dne 16479
mp 13083 16474 16480
intro 16481
mp 11111 10794 10794
intro 16483
intro 16484
mp 13085 10794 16485
intro 16486
dne 16487
mp 11111 16482 16488
intro 16489
mp 13086 10794 10794
intro 16491
intro 16492
mp 13088 10794 16493
intro 16494
dne 16495
mp 13086 16490 16496
intro 16497
mp 654 10794 10794
intro 16499
intro 16500
mp 13088 10794 16501
intro 16502
dne 16503
mp 654 16498 16504
intro 16505
mp 13089 16506 10794
mp 13198 10794 16507
intro 16508
gen 16509
mp 13091 13174 16510
intro 16511
dne 16512
intro 16513
imp 12836 13066
imp 12842 13066
imp 16516 89
imp 16515 16517
* 4286 4286
+ 16519 474
+ 526 16520
* 16521 16521
+ 16522 526
+ 996 16523
* 16524 16524
+ 16525 996
+ 1244 16526
* 16527 16527
+ 16528 1244
+ 1915 16529
* 16530 16530
+ 16531 1915
s 16532
+ 16533 1
= 16534 5132
imp 16535 89
all 16536
imp 16537 89
+ 5137 16532
= 17 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16538 16544
imp 16545 89
imp 16546 89
imp 6030 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
* 1986 1986
+ 16556 526
+ 996 16557
* 16558 16558
+ 16559 996
+ 1244 16560
* 16561 16561
+ 16562 1244
+ 1915 16563
* 16564 16564
+ 16565 1915
+ 1911 16566
* 16567 16567
+ 16568 1911
s 16569
+ 16570 1
= 16571 5598
imp 16572 89
all 16573
imp 16574 89
+ 5603 16569
= 17 16576
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16575 16581
imp 16582 89
imp 16583 89
imp 6483 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
imp 12847 13205
= 1373 996
imp 16594 89
all 16595
imp 16596 89
imp 16597 13205
imp 16598 89
imp 16593 16599
imp 16600 89
imp 16592 16601
imp 11208 16602
imp 6362 16603
imp 6367 16604
+ 1244 2214
* 16606 16606
+ 16607 1244
+ 1915 16608
* 16609 16609
+ 16610 1915
+ 1911 16611
* 16612 16612
+ 16613 1911
+ 1966 16614
* 16615 16615
+ 16616 1966
s 16617
+ 16618 1
= 16619 6071
imp 16620 89
all 16621
imp 16622 89
+ 6076 16617
= 17 16624
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 16623 16629
imp 16630 89
imp 16631 89
imp 6933 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
= 1278 1915
imp 16641 89
all 16642
imp 16643 89
imp 16644 16358
= 1278 1244
imp 16646 89
all 16647
imp 16648 89
imp 16649 16358
imp 16650 89
imp 16645 16651
imp 16652 89
imp 16640 16653
imp 11307 16654
imp 6812 16655
imp 6817 16656
all 16657
+ 1911 2217
* 16659 16659
+ 16660 1911
+ 1966 16661
* 16662 16662
+ 16663 1966
+ 1913 16664
* 16665 16665
+ 16666 1913
s 16667
+ 16668 1
= 16669 6521
imp 16670 89
all 16671
imp 16672 89
+ 6526 16667
= 17 16674
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
imp 16673 16679
imp 16680 89
imp 16681 89
imp 7371 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
= 1427 1911
imp 16691 89
all 16692
imp 16693 89
imp 16694 16016
= 1427 1915
imp 16696 89
all 16697
imp 16698 89
imp 16699 16016
imp 16700 89
imp 16695 16701
imp 16702 89
imp 16690 16703
imp 11404 16704
imp 7260 16705
imp 7265 16706
all 16707
all 16708
+ 1913 2220
* 16710 16710
+ 16711 1913
+ 1872 16712
* 16713 16713
+ 16714 1872
s 16715
+ 16716 1
= 16717 6968
imp 16718 89
all 16719
imp 16720 89
+ 6973 16715
= 17 16722
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
imp 16721 16727
imp 16728 89
imp 16729 89
imp 7798 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
all 16736
imp 16737 89
= 4250 1966
imp 16739 89
all 16740
imp 16741 89
imp 7426 13145
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16742 16747
= 4250 1911
imp 16749 89
all 16750
imp 16751 89
imp 16752 16747
imp 16753 89
imp 16748 16754
imp 16755 89
imp 16738 16756
imp 11499 16757
imp 7694 16758
imp 7699 16759
all 16760
all 16761
all 16762
+ 2553 2223
* 16764 16764
+ 16765 2553
s 16766
+ 16767 1
= 16768 7401
imp 16769 89
all 16770
imp 16771 89
+ 7406 16766
= 17 16773
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 16772 16778
imp 16779 89
imp 16780 89
imp 8221 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
= 12994 1913
imp 16790 89
all 16791
imp 16792 89
imp 7853 13280
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 16793 16798
= 12994 250
imp 16800 89
all 16801
imp 16802 89
imp 16803 16798
imp 16804 89
imp 16799 16805
imp 16806 89
imp 16789 16807
imp 11592 16808
imp 8117 16809
imp 8122 16810
all 16811
all 16812
all 16813
all 16814
imp 8276 3253
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 3198 16820
imp 3263 16820
imp 16822 89
imp 16821 16823
imp 16824 89
imp 8642 16825
imp 13830 16826
imp 8541 16827
imp 8546 16828
all 16829
all 16830
all 16831
all 16832
all 16833
= 2189 2585
imp 16835 89
all 16836
imp 16837 89
imp 9022 2244
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
= 3620 387
imp 16847 89
all 16848
imp 16849 89
imp 2264 6633
all 16851
all 16852
imp 16853 3230
imp 16854 89
imp 16855 89
imp 382 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
* 1911 5
+ 17 16865
+ 51 13913
= 16866 16867
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
imp 16864 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16850 16880
= 3620 250
imp 16882 89
all 16883
imp 16884 89
imp 16885 16880
imp 16886 89
imp 16881 16887
imp 16888 89
imp 16846 16889
imp 16838 16890
imp 2188 16891
imp 8947 16892
all 16893
all 16894
all 16895
all 16896
all 16897
all 16898
= 2180 2585
imp 16900 89
all 16901
imp 16902 89
= 2189 5343
imp 16904 89
all 16905
imp 16906 89
* 1732 2584
s 16908
= 2196 16909
imp 16910 89
all 16911
imp 16912 89
* 1 16909
+ 16914 1951
= 4471 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 16913 16920
imp 16921 89
imp 16922 2244
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
= 3244 387
imp 16931 89
all 16932
imp 16933 89
imp 2264 7081
all 16935
all 16936
imp 16937 3230
imp 16938 89
imp 16939 89
imp 382 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
* 1966 5
+ 17 16949
+ 51 14073
= 16950 16951
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
imp 16948 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16934 16964
= 3244 250
imp 16966 89
all 16967
imp 16968 89
imp 16969 16964
imp 16970 89
imp 16965 16971
imp 16972 89
imp 16930 16973
imp 16907 16974
imp 2188 16975
imp 16903 16976
all 16977
all 16978
all 16979
all 16980
all 16981
all 16982
all 16983
= 2180 5343
imp 16985 89
all 16986
imp 16987 89
= 2189 5815
imp 16989 89
all 16990
imp 16991 89
* 1732 4471
s 16993
= 2196 16994
imp 16995 89
all 16996
imp 16997 89
* 1 16994
+ 16999 1951
= 2480 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16998 17005
imp 17006 89
imp 17007 2244
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 2264 7515
all 17016
all 17017
imp 17018 3230
imp 17019 89
imp 17020 89
imp 382 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 3253
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 3198 17034
imp 3263 17034
imp 17036 89
imp 17035 17037
imp 17038 89
imp 17015 17039
imp 16992 17040
imp 2188 17041
imp 16988 17042
all 17043
all 17044
all 17045
all 17046
all 17047
all 17048
all 17049
all 17050
imp 1497 17051
imp 6358 17052
imp 6354 17053
imp 3856 17054
imp 3814 17055
imp 3802 17056
imp 3290 17057
imp 2968 17058
imp 2848 17059
imp 2472 17060
= 179 6767
imp 17062 89
all 17063
imp 17064 89
+ 6772 17
= 1933 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17065 17071
imp 17072 89
imp 1731 6784
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17073 17082
imp 17083 89
imp 17084 89
imp 6765 17085
imp 17086 89
imp 17087 89
imp 6683 17088
imp 17089 89
imp 17090 89
imp 6668 17091
imp 17092 89
= 2180 5815
imp 17094 89
all 17095
imp 17096 89
* 1732 2480
s 17098
= 2196 17099
imp 17100 89
all 17101
imp 17102 89
* 1 17099
+ 17104 1951
= 5241 17105
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
imp 17103 17110
imp 17111 89
imp 17112 2244
imp 17113 89
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 2264 7938
all 17121
all 17122
imp 17123 3230
imp 17124 89
imp 17125 89
imp 382 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 3253
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 3198 17139
imp 3263 17139
imp 17141 89
imp 17140 17142
imp 17143 89
imp 17120 17144
imp 14396 17145
imp 2188 17146
imp 17097 17147
all 17148
all 17149
all 17150
all 17151
all 17152
all 17153
all 17154
all 17155
imp 1497 17156
imp 6808 17157
imp 17093 17158
imp 3856 17159
imp 3814 17160
imp 3802 17161
imp 3290 17162
imp 2968 17163
imp 2848 17164
imp 2472 17165
all 17166
imp 1871 7108
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
= 411 7118
imp 17176 89
all 17177
imp 17178 89
+ 7123 122
= 1940 17180
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17179 17185
imp 17186 89
= 179 7215
imp 17188 89
all 17189
imp 17190 89
+ 7220 17
= 1940 17192
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 17191 17197
imp 17198 89
imp 1731 7232
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 17199 17208
imp 17209 89
imp 17210 89
imp 7213 17211
imp 17212 89
imp 17213 89
imp 17187 17214
imp 17215 89
imp 17216 89
imp 17175 17217
imp 17218 89
imp 2264 8362
all 17220
all 17221
imp 17222 3230
imp 17223 89
imp 17224 89
imp 382 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17233 3253
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 3198 17238
imp 3263 17238
imp 17240 89
imp 17239 17241
imp 17242 89
imp 14580 17243
imp 14542 17244
imp 2188 17245
imp 14538 17246
all 17247
all 17248
all 17249
all 17250
all 17251
all 17252
all 17253
all 17254
imp 1497 17255
imp 7256 17256
imp 17219 17257
imp 3856 17258
imp 3814 17259
imp 3802 17260
imp 3290 17261
imp 2968 17262
imp 2848 17263
imp 2472 17264
all 17265
all 17266
imp 1871 7542
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
= 2474 3031
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 3029 17280
imp 17281 89
= 2265 3050
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
imp 3048 17287
imp 17288 89
= 2265 3065
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 3063 17294
imp 17295 89
imp 17296 7641
imp 17289 17297
imp 7569 17298
all 17299
all 17300
all 17301
* 1910 137
s 17303
= 179 17304
imp 17305 89
all 17306
imp 17307 89
* 1 17304
+ 17309 17
= 2474 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 17308 17315
imp 17316 89
imp 1731 7666
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 17317 17326
imp 17327 89
imp 17328 89
imp 17302 17329
imp 17330 89
imp 17331 89
imp 17282 17332
imp 17333 89
imp 17334 89
imp 17275 17335
imp 17336 89
= 6167 3178
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 3176 17342
imp 17343 89
imp 17344 2244
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
imp 2264 8763
all 17353
all 17354
imp 17355 3230
imp 17356 89
imp 17357 89
imp 382 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17366 3253
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 3198 17371
imp 3263 17371
imp 17373 89
imp 17372 17374
imp 17375 89
imp 17352 17376
imp 14757 17377
imp 2188 17378
imp 14753 17379
all 17380
all 17381
all 17382
all 17383
all 17384
all 17385
all 17386
all 17387
imp 1497 17388
imp 7690 17389
imp 17337 17390
imp 3856 17391
imp 3814 17392
imp 3802 17393
imp 3290 17394
imp 2968 17395
imp 2848 17396
imp 2472 17397
all 17398
all 17399
all 17400
imp 1871 7965
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 3072 8064
imp 3057 17410
imp 7992 17411
all 17412
all 17413
all 17414
* 5708 137
s 17416
= 179 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 17
= 250 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
imp 1731 8089
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
imp 17430 17439
imp 17440 89
imp 17441 89
imp 17415 17442
imp 17443 89
imp 17444 89
imp 3038 17445
imp 17446 89
imp 17447 89
imp 17409 17448
imp 17449 89
imp 2264 9164
all 17451
all 17452
imp 17453 3230
imp 17454 89
imp 17455 89
imp 382 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 3253
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 3198 17469
imp 3263 17469
imp 17471 89
imp 17470 17472
imp 17473 89
imp 3193 17474
imp 14952 17475
imp 2188 17476
imp 14948 17477
all 17478
all 17479
all 17480
all 17481
all 17482
all 17483
all 17484
all 17485
imp 1497 17486
imp 8113 17487
imp 17450 17488
imp 3856 17489
imp 3814 17490
imp 3802 17491
imp 3290 17492
imp 2968 17493
imp 2848 17494
imp 2472 17495
all 17496
all 17497
all 17498
all 17499
imp 1871 8389
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 3072 8488
imp 3057 17509
imp 3042 17510
all 17511
all 17512
all 17513
imp 1731 8513
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 3134 17523
imp 17524 89
imp 17525 89
imp 17514 17526
imp 17527 89
imp 17528 89
imp 3038 17529
imp 17530 89
imp 17531 89
imp 17508 17532
imp 17533 89
imp 2264 9566
all 17535
all 17536
imp 17537 3230
imp 17538 89
imp 17539 89
imp 382 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 17548 3253
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 3198 17553
imp 3263 17553
imp 17555 89
imp 17554 17556
imp 17557 89
imp 3193 17558
imp 15134 17559
imp 2188 17560
imp 3166 17561
all 17562
all 17563
all 17564
all 17565
all 17566
all 17567
all 17568
all 17569
imp 1497 17570
imp 8537 17571
imp 17534 17572
imp 3856 17573
imp 3814 17574
imp 3802 17575
imp 3290 17576
imp 2968 17577
imp 2848 17578
imp 2472 17579
all 17580
all 17581
all 17582
all 17583
all 17584
imp 2972 8786
all 17586
all 17587
imp 17588 89
imp 1871 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 3156
imp 17598 89
imp 2264 9945
all 17600
all 17601
imp 17602 3230
imp 17603 89
imp 17604 89
imp 382 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17613 3253
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 3198 17618
imp 3263 17618
imp 17620 89
imp 17619 17621
imp 17622 89
imp 3193 17623
imp 3170 17624
imp 2188 17625
imp 3166 17626
all 17627
all 17628
all 17629
all 17630
all 17631
all 17632
all 17633
all 17634
imp 1497 17635
imp 8938 17636
imp 17599 17637
imp 3856 17638
imp 3814 17639
imp 3802 17640
imp 3290 17641
imp 2968 17642
imp 2848 17643
imp 2472 17644
all 17645
all 17646
all 17647
all 17648
all 17649
all 17650
spec 4227 1933 10794
spec 17651 1737 17652
spec 17585 2553 17653
spec 17500 1872 17654
spec 17401 1913 17655
spec 17267 1966 17656
spec 17167 1911 17657
spec 17061 17 17658
mp 2472 17659 10794
mp 2848 17660 10794
mp 2968 17661 10794
mp 3290 17662 10794
mp 3802 17663 10794
mp 3814 17664 10794
mp 3856 17665 10794
mp 5901 17666 10794
mp 5905 17667 10794
mp 2859 17668 10794
spec 16984 1737 17669
spec 16899 1737 17670
spec 16834 526 17671
spec 16815 474 17672
spec 16763 387 17673
spec 16709 250 17674
spec 16658 137 17675
spec 16605 122 17676
mp 5914 17677 10794
mp 5909 17678 10794
spec 102 3595 10794
mp 11107 17679 17680
mp 16555 17681 10794
mp 16516 10794 10794
intro 17683
intro 17684
mp 16518 17682 17685
intro 17686
dne 17687
mp 12842 17688 10794
mp 13066 16514 17689
mp 12838 10794 17690
intro 17691
mp 12843 13061 17692
intro 17693
dne 17694
mp 12838 10794 17695
intro 17696
mp 16515 10794 10794
intro 17698
intro 17699
mp 16518 17682 17700
intro 17701
dne 17702
mp 12836 17703 10794
mp 13066 16514 17704
mp 12838 10794 17705
intro 17706
mp 12837 17697 17707
intro 17708
dne 17709
spec 12832 5 17710
spec 12785 1 17711
imp 1274 12675
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 12750
imp 17718 89
imp 17719 89
imp 12810 17720
imp 17721 89
imp 17722 89
imp 12762 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 16292 17728
imp 16292 89
imp 17730 201
imp 17731 89
imp 17729 17732
imp 17733 89
imp 17734 17728
imp 16292 17735
imp 572 12789
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 12795 3586
imp 2852 17742
imp 17743 89
imp 17741 17744
imp 17745 89
imp 17746 89
imp 13175 17747
imp 17748 89
imp 17749 89
imp 4002 17750
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 1701 17755
imp 17756 4458
imp 17757 89
imp 17758 17755
imp 1701 17759
all 17760
spec 4464 526 10794
spec 17761 17 17762
spec 17736 5 17763
mp 2859 17764 10794
mp 12640 17765 10794
mp 12637 17712 17766
imp 16292 12782
imp 17768 17732
imp 17769 89
imp 17770 12782
imp 16292 17771
imp 572 12675
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 12681 3586
imp 2852 17778
imp 17779 89
imp 17777 17780
imp 17781 89
imp 17782 89
imp 12810 17783
imp 17784 89
imp 17785 89
imp 4002 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 1701 17791
imp 17792 4458
imp 17793 89
imp 17794 17791
imp 1701 17795
all 17796
spec 4464 474 10794
spec 17797 17 17798
spec 17772 1 17799
mp 2859 17800 10794
mp 12663 17801 10794
mp 12660 17767 17802
intro 17803
intro 17804
intro 17805
gen 17806
gen 17807
gen 17808
mp 12669 12740 17809
spec 102 250 10794
subst 10902 250 137 17810 17811
mp 10890 12613 17812
mp 10885 10886 17813
intro 17814
mp 10875 10794 10794
intro 17816
intro 17817
mp 10877 10794 17818
intro 17819
dne 17820
mp 10875 17815 17821
intro 17822
mp 2260 10794 10794
intro 17824
intro 17825
mp 10877 10794 17826
intro 17827
dne 17828
mp 2260 17823 17829
intro 17830
mp 10878 10794 10794
intro 17832
intro 17833
mp 10880 10794 17834
intro 17835
dne 17836
mp 10878 17831 17837
intro 17838
mp 2256 10794 10794
intro 17840
intro 17841
mp 10880 10794 17842
intro 17843
dne 17844
mp 2256 17839 17845
intro 17846
imp 4716 5648
all 17848
all 17849
= 2285 2743
imp 17851 89
all 17852
imp 17853 89
+ 2748 387
= 17 17855
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 17854 17860
imp 17861 89
imp 17862 89
imp 17850 17863
imp 17864 89
imp 17865 89
imp 382 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 2264 5648
all 17875
all 17876
= 2320 2287
imp 17878 89
all 17879
imp 17880 89
+ 2292 250
= 17 17882
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 17881 17887
imp 17888 89
imp 17889 89
imp 17877 17890
imp 17891 89
imp 17892 89
imp 382 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 2316 2364
all 17902
all 17903
= 249 2230
imp 17905 89
all 17906
imp 17907 89
+ 2235 137
= 17 17909
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
imp 17908 17914
imp 17915 89
imp 17916 89
imp 17904 17917
imp 17918 89
imp 17919 89
imp 382 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
= 13722 137
imp 17929 89
all 17930
imp 17931 89
* 1915 17
= 138 17933
imp 17934 89
all 17935
imp 17936 89
= 2409 122
imp 17938 89
all 17939
imp 17940 89
= 123 13270
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 17941 17946
imp 17947 89
imp 17948 89
imp 17937 17949
imp 17950 89
imp 17951 89
imp 17932 17952
imp 17953 89
imp 2408 17954
imp 17928 17955
imp 17901 17956
imp 17874 17957
all 17958
all 17959
all 17960
all 17961
imp 17962 89
imp 2256 17963
imp 17964 89
imp 17965 89
imp 2188 17966
imp 17967 89
imp 5123 17968
imp 10942 17969
imp 4964 17970
imp 4969 17971
imp 2769 4487
all 17973
all 17974
= 2285 2774
imp 17976 89
all 17977
imp 17978 89
+ 2779 387
= 17 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
imp 17979 17985
imp 17986 89
imp 17987 89
imp 17975 17988
imp 17989 89
imp 17990 89
imp 382 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
imp 4716 4487
all 18000
all 18001
= 2320 2743
imp 18003 89
all 18004
imp 18005 89
+ 2748 250
= 17 18007
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 18006 18012
imp 18013 89
imp 18014 89
imp 18002 18015
imp 18016 89
imp 18017 89
imp 382 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
= 13882 137
imp 18027 89
all 18028
imp 18029 89
* 1911 17
= 138 18031
imp 18032 89
all 18033
imp 18034 89
= 13722 122
imp 18036 89
all 18037
imp 18038 89
= 123 3242
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
imp 18039 18044
imp 18045 89
imp 18046 89
imp 18035 18047
imp 18048 89
imp 18049 89
imp 18030 18050
imp 18051 89
imp 2408 18052
imp 2394 18053
imp 18026 18054
imp 17999 18055
all 18056
all 18057
all 18058
all 18059
imp 18060 89
imp 2188 18061
imp 18062 89
imp 18063 89
imp 5070 18064
imp 18065 89
imp 5589 18066
imp 11032 18067
imp 5437 18068
imp 5442 18069
all 18070
imp 5478 2496
all 18072
all 18073
= 2285 5483
imp 18075 89
all 18076
imp 18077 89
+ 5488 387
= 17 18079
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 18078 18084
imp 18085 89
imp 18086 89
imp 18074 18087
imp 18088 89
imp 18089 89
imp 382 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 2316 2496
all 18099
all 18100
imp 18101 2333
imp 18102 89
imp 18103 89
imp 382 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
= 14042 137
imp 18113 89
all 18114
imp 18115 89
* 1966 17
= 138 18117
imp 18118 89
all 18119
imp 18120 89
= 13882 122
imp 18122 89
all 18123
imp 18124 89
= 123 16865
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 18125 18130
imp 18131 89
imp 18132 89
imp 18121 18133
imp 18134 89
imp 18135 89
imp 18116 18136
imp 18137 89
imp 2408 18138
imp 2394 18139
imp 18112 18140
imp 18098 18141
all 18142
all 18143
all 18144
all 18145
imp 18146 89
imp 5070 18147
imp 18148 89
imp 18149 89
imp 2687 18150
imp 18151 89
imp 6062 18152
imp 11107 18153
imp 5909 18154
imp 5914 18155
all 18156
all 18157
imp 2264 5257
all 18159
all 18160
imp 18161 2301
imp 18162 89
imp 18163 89
imp 382 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 2316 5257
all 18173
all 18174
imp 18175 2333
imp 18176 89
imp 18177 89
imp 382 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
= 3655 137
imp 18187 89
all 18188
imp 18189 89
* 1913 17
= 138 18191
imp 18192 89
all 18193
imp 18194 89
= 14042 122
imp 18196 89
all 18197
imp 18198 89
= 123 16949
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 18199 18204
imp 18205 89
imp 18206 89
imp 18195 18207
imp 18208 89
imp 18209 89
imp 18190 18210
imp 18211 89
imp 2408 18212
imp 2394 18213
imp 18186 18214
imp 18172 18215
all 18216
all 18217
all 18218
all 18219
imp 18220 89
imp 2687 18221
imp 18222 89
imp 18223 89
imp 6015 18224
imp 18225 89
imp 6512 18226
imp 11208 18227
imp 6362 18228
imp 6367 18229
all 18230
all 18231
all 18232
imp 2264 5729
all 18234
all 18235
imp 18236 2301
imp 18237 89
imp 18238 89
imp 382 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 2316 5729
all 18248
all 18249
imp 18250 2333
imp 18251 89
imp 18252 89
imp 382 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
= 14293 137
imp 18262 89
all 18263
imp 18264 89
* 1872 17
= 138 18266
imp 18267 89
all 18268
imp 18269 89
imp 18270 2432
imp 18271 89
imp 18272 89
imp 18265 18273
imp 18274 89
imp 2408 18275
imp 2394 18276
imp 18261 18277
imp 18247 18278
all 18279
all 18280
all 18281
all 18282
imp 18283 89
imp 2260 18284
imp 18285 89
imp 18286 89
imp 6468 18287
imp 18288 89
imp 6959 18289
imp 11307 18290
imp 6812 18291
imp 6817 18292
all 18293
all 18294
all 18295
all 18296
imp 2264 6183
all 18298
all 18299
imp 18300 2301
imp 18301 89
imp 18302 89
imp 382 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 2316 6183
all 18312
all 18313
imp 18314 2333
imp 18315 89
imp 18316 89
imp 382 18317
imp 18318 89
imp 18319 89
all 18320
imp 18321 89
imp 18322 89
all 18323
imp 18324 89
imp 18325 2439
imp 18311 18326
all 18327
all 18328
all 18329
all 18330
imp 18331 89
imp 2260 18332
imp 18333 89
imp 18334 89
imp 2256 18335
imp 18336 89
imp 7392 18337
imp 11404 18338
imp 7260 18339
imp 7265 18340
all 18341
all 18342
all 18343
all 18344
all 18345
= 2189 5708
imp 18347 89
all 18348
imp 18349 89
imp 7798 2244
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 16853 2301
imp 18359 89
imp 18360 89
imp 382 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 2316 6633
all 18370
all 18371
imp 18372 2333
imp 18373 89
imp 18374 89
imp 382 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 2439
imp 18369 18384
all 18385
all 18386
all 18387
all 18388
imp 18389 89
imp 2260 18390
imp 18391 89
imp 18392 89
imp 2256 18393
imp 18394 89
imp 18358 18395
imp 18350 18396
imp 2188 18397
imp 7699 18398
all 18399
all 18400
all 18401
all 18402
all 18403
all 18404
= 2180 5708
imp 18406 89
all 18407
imp 18408 89
= 2189 6162
imp 18410 89
all 18411
imp 18412 89
* 1732 4818
s 18414
= 2196 18415
imp 18416 89
all 18417
imp 18418 89
* 1 18415
+ 18420 1951
= 2265 18421
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
imp 18419 18426
imp 18427 89
imp 18428 2244
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 16937 2301
imp 18437 89
imp 18438 89
imp 382 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 2316 7081
all 18448
all 18449
imp 18450 2333
imp 18451 89
imp 18452 89
imp 382 18453
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 18461 2439
imp 18447 18462
all 18463
all 18464
all 18465
all 18466
imp 18467 89
imp 2260 18468
imp 18469 89
imp 18470 89
imp 2256 18471
imp 18472 89
imp 18436 18473
imp 18413 18474
imp 2188 18475
imp 18409 18476
all 18477
all 18478
all 18479
all 18480
all 18481
all 18482
all 18483
= 7 2636
imp 18485 89
all 18486
imp 18487 89
+ 2641 5
= 1913 18489
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 18488 18494
imp 18495 89
imp 2149 2654
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
imp 18496 18505
imp 18506 89
imp 18507 89
imp 2632 18508
imp 18509 89
imp 18510 89
imp 2548 18511
imp 18512 89
imp 18513 89
imp 2531 18514
imp 18515 89
= 2180 6162
imp 18517 89
all 18518
imp 18519 89
= 2189 4573
imp 18521 89
all 18522
imp 18523 89
* 1732 2265
s 18525
= 2196 18526
imp 18527 89
all 18528
imp 18529 89
* 1 18526
+ 18531 1951
= 4572 18532
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
imp 18530 18537
imp 18538 89
imp 18539 2244
imp 18540 89
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 17018 2301
imp 18548 89
imp 18549 89
imp 382 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
all 18556
imp 18557 89
imp 2316 7515
all 18559
all 18560
imp 18561 2333
imp 18562 89
imp 18563 89
imp 382 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 18572 2439
imp 18558 18573
all 18574
all 18575
all 18576
all 18577
imp 18578 89
imp 2260 18579
imp 18580 89
imp 18581 89
imp 2256 18582
imp 18583 89
imp 18547 18584
imp 18524 18585
imp 2188 18586
imp 18520 18587
all 18588
all 18589
all 18590
all 18591
all 18592
all 18593
all 18594
all 18595
imp 2678 18596
imp 18516 18597
imp 3856 18598
imp 3814 18599
imp 3802 18600
imp 3290 18601
imp 2968 18602
imp 2848 18603
imp 2472 18604
imp 1731 5284
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
= 179 5295
imp 18614 89
all 18615
imp 18616 89
+ 5300 17
= 1872 18618
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
imp 18617 18623
imp 18624 89
= 7 5392
imp 18626 89
all 18627
imp 18628 89
+ 5397 5
= 1872 18630
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 18629 18635
imp 18636 89
imp 2149 5409
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
imp 18637 18646
imp 18647 89
imp 18648 89
imp 5390 18649
imp 18650 89
imp 18651 89
imp 18625 18652
imp 18653 89
imp 18654 89
imp 18613 18655
imp 18656 89
= 2180 4573
imp 18658 89
all 18659
imp 18660 89
* 1732 4572
s 18662
= 2196 18663
imp 18664 89
all 18665
imp 18666 89
* 1 18663
+ 18668 1951
= 2584 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
imp 18667 18674
imp 18675 89
imp 18676 2244
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 17123 2301
imp 18685 89
imp 18686 89
imp 382 18687
imp 18688 89
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
imp 2316 7938
all 18696
all 18697
imp 18698 2333
imp 18699 89
imp 18700 89
imp 382 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 2439
imp 18695 18710
all 18711
all 18712
all 18713
all 18714
imp 18715 89
imp 2260 18716
imp 18717 89
imp 18718 89
imp 2256 18719
imp 18720 89
imp 18684 18721
imp 16838 18722
imp 2188 18723
imp 18661 18724
all 18725
all 18726
all 18727
all 18728
all 18729
all 18730
all 18731
all 18732
imp 5433 18733
imp 18657 18734
imp 3856 18735
imp 3814 18736
imp 3802 18737
imp 3290 18738
imp 2968 18739
imp 2848 18740
imp 2472 18741
all 18742
imp 1731 5756
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
= 2553 1825
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 1823 18756
imp 18757 89
= 1940 1844
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 1842 18763
imp 18764 89
= 1940 1859
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
imp 1857 18770
imp 18771 89
imp 18772 5856
imp 18765 18773
imp 5784 18774
all 18775
all 18776
all 18777
* 3595 122
s 18779
= 7 18780
imp 18781 89
all 18782
imp 18783 89
* 1 18780
+ 18785 5
= 2553 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18784 18791
imp 18792 89
imp 2149 5881
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
imp 18793 18802
imp 18803 89
imp 18804 89
imp 18778 18805
imp 18806 89
imp 18807 89
imp 18758 18808
imp 18809 89
imp 18810 89
imp 18751 18811
imp 18812 89
= 4471 2204
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
imp 2202 18818
imp 18819 89
imp 18820 2244
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 17222 2301
imp 18829 89
imp 18830 89
imp 382 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 2316 8362
all 18840
all 18841
imp 18842 2333
imp 18843 89
imp 18844 89
imp 382 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 18850 89
all 18851
imp 18852 89
imp 18853 2439
imp 18839 18854
all 18855
all 18856
all 18857
all 18858
imp 18859 89
imp 2260 18860
imp 18861 89
imp 18862 89
imp 2256 18863
imp 18864 89
imp 18828 18865
imp 16907 18866
imp 2188 18867
imp 16903 18868
all 18869
all 18870
all 18871
all 18872
all 18873
all 18874
all 18875
all 18876
imp 5905 18877
imp 18813 18878
imp 3856 18879
imp 3814 18880
imp 3802 18881
imp 3290 18882
imp 2968 18883
imp 2848 18884
imp 2472 18885
all 18886
all 18887
imp 1731 6210
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 1866 6309
imp 1851 18897
imp 6237 18898
all 18899
all 18900
all 18901
* 3396 122
s 18903
= 7 18904
imp 18905 89
all 18906
imp 18907 89
* 1 18904
+ 18909 5
= 137 18910
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18908 18915
imp 18916 89
imp 2149 6334
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 18917 18926
imp 18927 89
imp 18928 89
imp 18902 18929
imp 18930 89
imp 18931 89
imp 1832 18932
imp 18933 89
imp 18934 89
imp 18896 18935
imp 18936 89
imp 17355 2301
imp 18938 89
imp 18939 89
imp 382 18940
imp 18941 89
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
imp 2316 8763
all 18949
all 18950
imp 18951 2333
imp 18952 89
imp 18953 89
imp 382 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 2439
imp 18948 18963
all 18964
all 18965
all 18966
all 18967
imp 18968 89
imp 2260 18969
imp 18970 89
imp 18971 89
imp 2256 18972
imp 18973 89
imp 2252 18974
imp 16992 18975
imp 2188 18976
imp 16988 18977
all 18978
all 18979
all 18980
all 18981
all 18982
all 18983
all 18984
all 18985
imp 6358 18986
imp 18937 18987
imp 3856 18988
imp 3814 18989
imp 3802 18990
imp 3290 18991
imp 2968 18992
imp 2848 18993
imp 2472 18994
all 18995
all 18996
all 18997
imp 1731 6660
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 1866 6759
imp 1851 19007
imp 1836 19008
all 19009
all 19010
all 19011
imp 2149 6784
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
imp 2148 19021
imp 19022 89
imp 19023 89
imp 19012 19024
imp 19025 89
imp 19026 89
imp 1832 19027
imp 19028 89
imp 19029 89
imp 19006 19030
imp 19031 89
imp 17453 2301
imp 19033 89
imp 19034 89
imp 382 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 2316 9164
all 19044
all 19045
imp 19046 2333
imp 19047 89
imp 19048 89
imp 382 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 19057 2439
imp 19043 19058
all 19059
all 19060
all 19061
all 19062
imp 19063 89
imp 2260 19064
imp 19065 89
imp 19066 89
imp 2256 19067
imp 19068 89
imp 2252 19069
imp 14396 19070
imp 2188 19071
imp 2184 19072
all 19073
all 19074
all 19075
all 19076
all 19077
all 19078
all 19079
all 19080
imp 6808 19081
imp 19032 19082
imp 3856 19083
imp 3814 19084
imp 3802 19085
imp 3290 19086
imp 2968 19087
imp 2848 19088
imp 2472 19089
all 19090
all 19091
all 19092
all 19093
imp 1736 7104
all 19095
all 19096
imp 19097 89
imp 1731 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 19106 2172
imp 19107 89
imp 17537 2301
imp 19109 89
imp 19110 89
imp 382 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 2316 9566
all 19120
all 19121
imp 19122 2333
imp 19123 89
imp 19124 89
imp 382 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 19133 2439
imp 19119 19134
all 19135
all 19136
all 19137
all 19138
imp 19139 89
imp 2260 19140
imp 19141 89
imp 19142 89
imp 2256 19143
imp 19144 89
imp 2252 19145
imp 2194 19146
imp 2188 19147
imp 2184 19148
all 19149
all 19150
all 19151
all 19152
all 19153
all 19154
all 19155
all 19156
imp 7256 19157
imp 19108 19158
imp 3856 19159
imp 3814 19160
imp 3802 19161
imp 3290 19162
imp 2968 19163
imp 2848 19164
imp 2472 19165
all 19166
all 19167
all 19168
all 19169
all 19170
spec 3869 1872 10794
spec 19171 1913 19172
spec 19094 1966 19173
spec 18998 1911 19174
spec 18888 1915 19175
spec 18743 1244 19176
spec 18605 996 19177
mp 2472 19178 10794
mp 2848 19179 10794
mp 2968 19180 10794
mp 3290 19181 10794
mp 3802 19182 10794
mp 3814 19183 10794
mp 3856 19184 10794
mp 4660 19185 10794
mp 4664 19186 10794
spec 18484 1913 19187
spec 18405 1913 19188
spec 18346 250 19189
spec 18297 137 19190
spec 18233 122 19191
spec 18158 17 19192
spec 18071 5 19193
spec 17972 1 19194
mp 4673 19195 10794
mp 4668 19196 10794
mp 10938 19197 12602
mp 4813 19198 10794
mp 10881 17847 19199
intro 19200
dne 19201
intro 19202
intro 19203
intro 19204
intro 19205
intro 19206
intro 19207
intro 19208
intro 19209
intro 19210
intro 19211
intro 19212
intro 19213
intro 19214
intro 19215
intro 19216
intro 19217
intro 19218
intro 19219
gen 19220
gen 19221
gen 19222
gen 19223
gen 19224
gen 19225
gen 19226
gen 19227
gen 19228
gen 19229
gen 19230
gen 19231
gen 19232
gen 19233
gen 19234
gen 19235
mp 4960 10841 19236
intro 19237
mp 4455 10794 10794
intro 19239
intro 19240
mp 4459 10794 19241
intro 19242
dne 19243
mp 1701 19244 10794
intro 19245
intro 19246
gen 19247
gen 19248
gen 19249
mp 4465 19238 19250
intro 19251
= 3817 547
imp 19253 89
all 19254
imp 19255 89
+ 552 3815
= 17 19257
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 19256 19262
imp 19263 89
imp 19264 89
imp 545 19265
imp 19266 89
imp 19267 89
imp 382 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
imp 2890 4259
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 1282 19281
imp 19281 1282
imp 19283 89
imp 19282 19284
imp 19285 89
imp 19276 19286
imp 1113 3830
imp 19288 89
imp 19289 89
imp 382 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 1274 13102
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
imp 4120 19303
imp 19303 4120
imp 19305 89
imp 19304 19306
imp 19307 89
imp 19298 19308
all 19309
all 16402
all 19311
spec 3855 122 10794
spec 19312 17 19313
spec 19310 5 19314
spec 19287 1 19315
intro 19316
intro 19317
intro 19318
intro 19319
intro 19320
intro 19321
intro 19322
gen 19323
gen 19324
gen 19325
gen 19326
mp 4435 19252 19327
intro 19328
= 1373 122
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 4247 19334
imp 654 19335
imp 16292 19336
= 59 387
imp 19338 89
all 19339
imp 19340 89
imp 1490 12734
imp 19341 19342
all 19343
imp 19344 89
imp 1243 19345
imp 19346 89
imp 13130 3943
imp 654 19348
imp 19347 19349
all 19350
spec 3813 17 10794
spec 19351 5 19352
spec 19337 1 19353
intro 19354
intro 19355
intro 19356
intro 19357
intro 19358
intro 19359
intro 19360
gen 19361
gen 19362
gen 19363
mp 4424 19329 19364
intro 19365
= 474 1730
= 179 2190
imp 19368 89
all 19369
imp 19370 89
imp 14447 1194
imp 19372 89
imp 19373 89
imp 382 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 19382 1796
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 317 19390
imp 19371 19391
all 19392
all 19393
imp 19394 89
imp 19367 19395
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
* 51 474
s 19404
= 2285 19405
imp 19406 89
all 19407
imp 19408 89
* 1 19405
+ 19410 387
= 526 19411
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 19409 19416
imp 19417 89
= 411 1911
imp 19419 89
all 19420
imp 19421 89
* 271 1244
s 19423
= 179 19424
imp 19425 89
all 19426
imp 19427 89
* 1 19424
+ 19429 17
= 1915 19430
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
imp 19428 19435
imp 19436 89
* 1590 1244
s 19438
= 7 19439
imp 19440 89
all 19441
imp 19442 89
* 1 19439
+ 19444 5
= 1915 19445
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
imp 19443 19450
imp 19451 89
= 1894 1940
imp 19453 89
all 19454
imp 19455 89
imp 19456 1903
imp 19457 89
imp 19458 89
imp 1893 19459
imp 19460 89
imp 19461 2052
imp 19461 89
imp 19463 2101
imp 19464 89
imp 19462 19465
imp 19466 89
imp 317 19467
imp 4470 19468
all 19469
all 19470
imp 19471 89
imp 1871 19472
imp 19473 89
imp 19474 89
imp 1870 19475
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 19452 19489
imp 19437 19490
imp 19422 19491
all 19492
all 19493
all 19494
* 1878 474
s 19496
= 2320 19497
imp 19498 89
all 19499
imp 19500 89
* 1 19497
+ 19502 250
= 526 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 19501 19508
imp 19509 89
imp 19371 2150
all 19511
all 19512
imp 19513 89
imp 3291 19514
imp 19515 89
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 19510 19523
imp 19524 89
imp 19525 89
imp 19495 19526
imp 19527 89
imp 19528 89
imp 19418 19529
imp 19530 89
imp 19531 89
imp 19403 19532
imp 19533 89
imp 13743 3572
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 957 1753
all 19540
all 19541
imp 19542 1034
imp 19543 89
imp 19544 89
imp 382 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 4259
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
imp 14681 19559
imp 654 19560
all 19561
= 2180 3595
imp 19563 89
all 19564
imp 19565 89
= 2189 3396
imp 19567 89
all 19568
imp 19569 89
imp 11115 3611
imp 1497 19571
imp 3603 19572
all 19573
* 1732 1737
s 19575
= 2196 19576
imp 19577 89
all 19578
imp 19579 89
* 1 19576
+ 19581 1951
= 1933 19582
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 19580 19587
imp 19588 89
imp 19589 2244
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 19597 14375
imp 14557 19598
imp 3619 19599
imp 19574 19600
imp 19570 19601
imp 2188 19602
imp 3594 19603
imp 19566 19604
all 19605
all 19606
all 19607
all 19608
all 19609
all 19610
all 19611
all 19612
imp 2907 19613
imp 2705 19614
imp 1497 19615
imp 19562 19616
imp 19539 19617
imp 844 19618
imp 16292 19619
imp 13754 19620
imp 19534 19621
= 526 1730
imp 14589 1194
imp 19624 89
imp 19625 89
imp 382 19626
imp 19627 89
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19634 1796
imp 19635 89
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
all 19640
imp 19641 89
imp 317 19642
imp 1877 19643
all 19644
all 19645
imp 19646 89
imp 19623 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
* 51 526
s 19656
= 2189 19657
imp 19658 89
all 19659
imp 19660 89
* 1 19657
+ 19662 474
= 996 19663
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
imp 19661 19668
imp 19669 89
= 411 1966
imp 19671 89
all 19672
imp 19673 89
* 271 1915
s 19675
= 179 19676
imp 19677 89
all 19678
imp 19679 89
* 1 19676
+ 19681 17
= 1911 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19680 19687
imp 19688 89
* 1590 1915
s 19690
= 7 19691
imp 19692 89
all 19693
imp 19694 89
* 1 19691
+ 19696 5
= 1911 19697
imp 19698 89
all 19699
imp 19700 89
imp 19701 89
imp 19695 19702
imp 19703 89
= 1894 2474
imp 19705 89
all 19706
imp 19707 89
imp 19708 1903
imp 19709 89
imp 19710 89
imp 1893 19711
imp 19712 89
imp 19713 2052
imp 19713 89
imp 19715 2101
imp 19716 89
imp 19714 19717
imp 19718 89
imp 317 19719
imp 2479 19720
all 19721
all 19722
imp 19723 89
imp 1871 19724
imp 19725 89
imp 19726 89
imp 1870 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 19704 19741
imp 19689 19742
imp 19674 19743
all 19744
all 19745
all 19746
* 1732 526
s 19748
= 2285 19749
imp 19750 89
all 19751
imp 19752 89
* 1 19749
+ 19754 387
= 996 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19753 19760
imp 19761 89
imp 1877 2150
all 19763
all 19764
imp 19765 89
imp 19367 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 19762 19775
imp 19776 89
imp 19777 89
imp 19747 19778
imp 19779 89
imp 19780 89
imp 19670 19781
imp 19782 89
imp 19783 89
imp 19655 19784
imp 19785 89
imp 13948 4259
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 957 2988
all 19792
all 19793
imp 19794 1034
imp 19795 89
imp 19796 89
imp 382 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
imp 19805 13102
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
imp 19810 89
imp 789 19811
imp 654 19812
all 19813
= 59 1915
imp 19815 89
all 19816
imp 19817 89
= 2180 3396
imp 19819 89
all 19820
imp 19821 89
= 2189 4466
imp 19823 89
all 19824
imp 19825 89
imp 11216 3611
imp 1497 19827
imp 3603 19828
all 19829
* 1732 1933
s 19831
= 2196 19832
imp 19833 89
all 19834
imp 19835 89
* 1 19832
+ 19837 1951
= 1940 19838
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 19836 19843
imp 19844 89
imp 19845 2244
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19853 14520
imp 3631 19854
imp 3619 19855
imp 19830 19856
imp 19826 19857
imp 2188 19858
imp 3594 19859
imp 19822 19860
all 19861
all 19862
all 19863
all 19864
all 19865
all 19866
all 19867
all 19868
imp 1283 19869
imp 19818 19870
imp 1497 19871
imp 19814 19872
imp 19791 19873
imp 650 19874
imp 19347 19875
imp 13911 19876
imp 19786 19877
all 19878
= 996 1730
imp 14804 1194
imp 19881 89
imp 19882 89
imp 382 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
all 19889
imp 19890 89
imp 19891 1796
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 317 19899
imp 3076 19900
all 19901
all 19902
imp 19903 89
imp 19880 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
* 51 996
s 19913
= 2180 19914
imp 19915 89
all 19916
imp 19917 89
* 1 19914
+ 19919 526
= 1244 19920
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
imp 19918 19925
imp 19926 89
= 411 1913
imp 19928 89
all 19929
imp 19930 89
* 271 1911
s 19932
= 179 19933
imp 19934 89
all 19935
imp 19936 89
* 1 19933
+ 19938 17
= 1966 19939
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 19937 19944
imp 19945 89
* 1590 1911
s 19947
= 7 19948
imp 19949 89
all 19950
imp 19951 89
* 1 19948
+ 19953 5
= 1966 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 19952 19959
imp 19960 89
= 1894 1909
imp 19962 89
all 19963
imp 19964 89
imp 19965 1903
imp 19966 89
imp 19967 89
imp 1893 19968
imp 19969 89
imp 19970 2052
imp 19970 89
imp 19972 2101
imp 19973 89
imp 19971 19974
imp 19975 89
imp 317 19976
imp 5240 19977
all 19978
all 19979
imp 19980 89
imp 1871 19981
imp 19982 89
imp 19983 89
imp 1870 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
imp 19961 19998
imp 19946 19999
imp 19931 20000
all 20001
all 20002
all 20003
* 2633 996
s 20005
= 2189 20006
imp 20007 89
all 20008
imp 20009 89
* 1 20006
+ 20011 474
= 1244 20012
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20010 20017
imp 20018 89
imp 3076 2150
all 20020
all 20021
imp 20022 89
imp 19623 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
imp 20019 20032
imp 20033 89
imp 20034 89
imp 20004 20035
imp 20036 89
imp 20037 89
imp 19927 20038
imp 20039 89
imp 20040 89
imp 19912 20041
imp 20042 89
imp 14108 3527
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
imp 957 3678
all 20049
all 20050
imp 20051 1034
imp 20052 89
imp 20053 89
imp 382 20054
imp 20055 89
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
all 20060
imp 20061 89
imp 20062 3572
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
imp 789 20068
imp 654 20069
all 20070
= 59 1911
imp 20072 89
all 20073
imp 20074 89
= 2180 4466
imp 20076 89
all 20077
imp 20078 89
= 2189 2475
imp 20080 89
all 20081
imp 20082 89
imp 11315 3611
imp 1497 20084
imp 3603 20085
all 20086
* 1732 1940
s 20088
= 2196 20089
imp 20090 89
all 20091
imp 20092 89
* 1 20089
+ 20094 1951
= 2474 20095
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 20093 20100
imp 20101 89
imp 20102 2244
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 3767
imp 3631 20111
imp 3619 20112
imp 20087 20113
imp 20083 20114
imp 2188 20115
imp 3594 20116
imp 20079 20117
all 20118
all 20119
all 20120
all 20121
all 20122
all 20123
all 20124
all 20125
imp 3586 20126
imp 20075 20127
imp 1497 20128
imp 20071 20129
imp 20048 20130
imp 650 20131
imp 2859 20132
imp 14071 20133
imp 20043 20134
all 20135
all 20136
= 1244 1730
= 179 3595
imp 20139 89
all 20140
imp 20141 89
imp 14992 1194
imp 20143 89
imp 20144 89
imp 382 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 1796
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
imp 317 20161
imp 20142 20162
all 20163
all 20164
imp 20165 89
imp 20138 20166
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
imp 20171 89
all 20172
imp 20173 89
* 51 1244
s 20175
= 2688 20176
imp 20177 89
all 20178
imp 20179 89
* 1 20176
+ 20181 996
= 1915 20182
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 20180 20187
imp 20188 89
= 411 1872
imp 20190 89
all 20191
imp 20192 89
* 271 1966
s 20194
= 179 20195
imp 20196 89
all 20197
imp 20198 89
* 1 20195
+ 20200 17
= 1913 20201
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
imp 20199 20206
imp 20207 89
* 1590 1966
s 20209
= 7 20210
imp 20211 89
all 20212
imp 20213 89
* 1 20210
+ 20215 5
= 1913 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20214 20221
imp 20222 89
= 1894 4818
imp 20224 89
all 20225
imp 20226 89
imp 20227 1903
imp 20228 89
imp 20229 89
imp 1893 20230
imp 20231 89
imp 20232 2052
imp 20232 89
imp 20234 2101
imp 20235 89
imp 20233 20236
imp 20237 89
imp 317 20238
imp 5712 20239
all 20240
all 20241
imp 20242 89
imp 1871 20243
imp 20244 89
imp 20245 89
imp 1870 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
all 20258
imp 20259 89
imp 20223 20260
imp 20208 20261
imp 20193 20262
all 20263
all 20264
all 20265
* 2532 1244
s 20267
= 249 20268
imp 20269 89
all 20270
imp 20271 89
* 1 20268
+ 20273 137
= 1915 20274
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
imp 20272 20279
imp 20280 89
imp 20142 2150
all 20282
all 20283
imp 20284 89
imp 3459 20285
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
imp 20281 20294
imp 20295 89
imp 20296 89
imp 20266 20297
imp 20298 89
imp 20299 89
imp 20189 20300
imp 20301 89
imp 20302 89
imp 20174 20303
imp 20304 89
imp 3741 3527
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
imp 957 3311
all 20311
all 20312
imp 20313 1034
imp 20314 89
imp 20315 89
imp 382 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
imp 20321 89
all 20322
imp 20323 89
imp 20324 3572
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 789 20330
imp 654 20331
all 20332
= 59 1966
imp 20334 89
all 20335
imp 20336 89
= 2180 2475
imp 20338 89
all 20339
imp 20340 89
= 2189 1910
imp 20342 89
all 20343
imp 20344 89
imp 11412 3611
imp 1497 20346
imp 3603 20347
all 20348
* 1732 2474
s 20350
= 2196 20351
imp 20352 89
all 20353
imp 20354 89
* 1 20351
+ 20356 1951
= 1909 20357
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 20355 20362
imp 20363 89
imp 20364 2244
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
imp 20372 3767
imp 3631 20373
imp 3619 20374
imp 20349 20375
imp 20345 20376
imp 2188 20377
imp 3594 20378
imp 20341 20379
all 20380
all 20381
all 20382
all 20383
all 20384
all 20385
all 20386
all 20387
imp 3586 20388
imp 20337 20389
imp 1497 20390
imp 20333 20391
imp 20310 20392
imp 650 20393
imp 2859 20394
imp 3703 20395
imp 20305 20396
all 20397
all 20398
all 20399
imp 1175 5648
all 20401
all 20402
imp 20403 1194
imp 20404 89
imp 20405 89
imp 382 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 1796
imp 20415 89
imp 20416 89
all 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 317 20422
imp 3400 20423
all 20424
all 20425
imp 20426 89
imp 3291 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
all 20433
imp 20434 89
* 51 1915
s 20436
= 2320 20437
imp 20438 89
all 20439
imp 20440 89
* 1 20437
+ 20442 250
= 1911 20443
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
imp 20441 20448
imp 20449 89
= 411 2553
imp 20451 89
all 20452
imp 20453 89
* 271 1913
s 20455
= 179 20456
imp 20457 89
all 20458
imp 20459 89
* 1 20456
+ 20461 17
= 1872 20462
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 20460 20467
imp 20468 89
* 1590 1913
s 20470
= 7 20471
imp 20472 89
all 20473
imp 20474 89
* 1 20471
+ 20476 5
= 1872 20477
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
imp 20475 20482
imp 20483 89
= 1894 2265
imp 20485 89
all 20486
imp 20487 89
imp 20488 1903
imp 20489 89
imp 20490 89
imp 1893 20491
imp 20492 89
imp 20493 2052
imp 20493 89
imp 20495 2101
imp 20496 89
imp 20494 20497
imp 20498 89
imp 317 20499
imp 6166 20500
all 20501
all 20502
imp 20503 89
imp 1871 20504
imp 20505 89
imp 20506 89
imp 1870 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20484 20521
imp 20469 20522
imp 20454 20523
all 20524
all 20525
all 20526
* 1967 1915
s 20528
= 249 20529
imp 20530 89
all 20531
imp 20532 89
* 1 20529
+ 20534 137
= 1911 20535
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 20533 20540
imp 20541 89
imp 3400 2150
all 20543
all 20544
imp 20545 89
imp 3459 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
imp 20542 20555
imp 20556 89
imp 20557 89
imp 20527 20558
imp 20559 89
imp 20560 89
imp 20450 20561
imp 20562 89
imp 20563 89
imp 20435 20564
imp 20565 89
imp 14352 3527
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
imp 957 3214
all 20572
all 20573
imp 20574 1034
imp 20575 89
imp 20576 89
imp 382 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
imp 20585 3572
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
imp 789 20591
imp 654 20592
all 20593
= 59 1913
imp 20595 89
all 20596
imp 20597 89
= 2180 1910
imp 20599 89
all 20600
imp 20601 89
imp 11507 3611
imp 1497 20603
imp 3603 20604
all 20605
* 1732 1909
s 20607
= 2196 20608
imp 20609 89
all 20610
imp 20611 89
* 1 20608
+ 20613 1951
= 4818 20614
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
imp 20612 20619
imp 20620 89
imp 20621 2244
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 20629 3767
imp 3631 20630
imp 3619 20631
imp 20606 20632
imp 18350 20633
imp 2188 20634
imp 3594 20635
imp 20602 20636
all 20637
all 20638
all 20639
all 20640
all 20641
all 20642
all 20643
all 20644
imp 3586 20645
imp 20598 20646
imp 1497 20647
imp 20594 20648
imp 20571 20649
imp 650 20650
imp 2859 20651
imp 14318 20652
imp 20566 20653
all 20654
all 20655
all 20656
all 20657
imp 3291 4514
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
= 1966 3354
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 3352 20671
imp 20672 89
= 2553 3373
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 3371 20678
imp 20679 89
= 2553 3388
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 3386 20685
imp 20686 89
imp 20687 4614
imp 20680 20688
imp 4541 20689
all 20690
all 20691
all 20692
* 2190 387
s 20694
= 249 20695
imp 20696 89
all 20697
imp 20698 89
* 1 20695
+ 20700 137
= 1966 20701
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
imp 20699 20706
imp 20707 89
imp 3459 4640
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 20708 20717
imp 20718 89
imp 20719 89
imp 20693 20720
imp 20721 89
imp 20722 89
imp 20673 20723
imp 20724 89
imp 20725 89
imp 20666 20726
imp 20727 89
imp 14497 3527
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 957 4834
all 20734
all 20735
imp 20736 1034
imp 20737 89
imp 20738 89
imp 382 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 20747 3572
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
imp 789 20753
imp 654 20754
all 20755
= 59 1872
imp 20757 89
all 20758
imp 20759 89
imp 11600 3611
imp 1497 20761
imp 3603 20762
all 20763
= 2265 3639
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 3637 20769
imp 20770 89
imp 20771 2244
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 20779 3767
imp 3631 20780
imp 3619 20781
imp 20764 20782
imp 18413 20783
imp 2188 20784
imp 3594 20785
imp 18409 20786
all 20787
all 20788
all 20789
all 20790
all 20791
all 20792
all 20793
all 20794
imp 3586 20795
imp 20760 20796
imp 1497 20797
imp 20756 20798
imp 20733 20799
imp 650 20800
imp 2859 20801
imp 4664 20802
imp 20728 20803
all 20804
all 20805
all 20806
all 20807
all 20808
imp 3291 2523
imp 20810 89
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
imp 3395 2626
imp 3380 20818
imp 2552 20819
all 20820
all 20821
all 20822
* 1873 387
s 20824
= 249 20825
imp 20826 89
all 20827
imp 20828 89
* 1 20825
+ 20830 137
= 474 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20829 20836
imp 20837 89
imp 3459 2654
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20838 20847
imp 20848 89
imp 20849 89
imp 20823 20850
imp 20851 89
imp 20852 89
imp 3361 20853
imp 20854 89
imp 20855 89
imp 20817 20856
imp 20857 89
imp 14639 3527
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 4892 3572
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
imp 789 20869
imp 654 20870
all 20871
imp 11685 3611
imp 1497 20873
imp 3603 20874
all 20875
imp 20876 3770
imp 18524 20877
imp 2188 20878
imp 3594 20879
imp 18520 20880
all 20881
all 20882
all 20883
all 20884
all 20885
all 20886
all 20887
all 20888
imp 3586 20889
imp 10930 20890
imp 1497 20891
imp 20872 20892
imp 20863 20893
imp 650 20894
imp 2859 20895
imp 2678 20896
imp 20858 20897
all 20898
all 20899
all 20900
all 20901
all 20902
all 20903
imp 3291 5284
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 20909 89
all 20910
imp 20911 89
imp 3395 5384
imp 3380 20913
imp 3365 20914
all 20915
all 20916
all 20917
imp 3459 5409
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 3458 20927
imp 20928 89
imp 20929 89
imp 20918 20930
imp 20931 89
imp 20932 89
imp 3361 20933
imp 20934 89
imp 20935 89
imp 20912 20936
imp 20937 89
imp 14854 3527
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 5196 3572
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
imp 789 20949
imp 654 20950
all 20951
imp 11790 3611
imp 1497 20953
imp 3603 20954
all 20955
imp 20956 3770
imp 16838 20957
imp 2188 20958
imp 3594 20959
imp 3590 20960
all 20961
all 20962
all 20963
all 20964
all 20965
all 20966
all 20967
all 20968
imp 3586 20969
imp 2701 20970
imp 1497 20971
imp 20952 20972
imp 20943 20973
imp 650 20974
imp 2859 20975
imp 5433 20976
imp 20938 20977
all 20978
all 20979
all 20980
all 20981
all 20982
all 20983
all 20984
imp 3295 5752
all 20986
all 20987
imp 20988 89
imp 3291 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
all 20995
imp 20996 89
imp 20997 3481
imp 20998 89
imp 15042 3527
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 13071 89
imp 789 21005
imp 654 21006
all 21007
imp 21008 3786
imp 21004 21009
imp 650 21010
imp 2859 21011
imp 5905 21012
imp 20999 21013
all 21014
all 21015
all 21016
all 21017
all 21018
all 21019
all 21020
all 21021
spec 3801 996 10794
spec 21022 526 21023
spec 20985 474 21024
spec 20904 387 21025
spec 20809 250 21026
spec 20658 137 21027
spec 20400 122 21028
spec 20137 17 21029
spec 19879 5 21030
spec 19622 1 21031
intro 21032
intro 21033
intro 21034
intro 21035
intro 21036
intro 21037
intro 21038
gen 21039
gen 21040
gen 21041
gen 21042
gen 21043
gen 21044
gen 21045
gen 21046
gen 21047
gen 21048
mp 4414 19366 21049
intro 21050
+ 158 1
= 21052 17
imp 21053 89
imp 14681 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
spec 1484 1 10794
spec 1483 5 21062
mp 650 21063 10794
imp 957 1260
all 21065
all 21066
imp 21067 1034
imp 21068 89
imp 21069 89
imp 382 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 13102
imp 21079 89
imp 21080 89
all 21081
imp 21082 89
imp 957 4055
all 21084
all 21085
imp 21086 1034
imp 21087 89
imp 21088 89
imp 382 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21097 13145
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
imp 14740 21103
imp 654 21104
spec 21105 1 10794
imp 12719 654
imp 107 21107
spec 220 0 10794
spec 21108 1 21109
spec 107 1 10794
mp 107 21110 21111
refl 0
law 21113
subst 201 0 1 10794 21114
mp 201 10794 21115
intro 21116
mp 12719 21112 21117
mp 654 21106 21118
mp 14681 21119 10794
+ 14263 387
= 179 21121
imp 21122 89
all 21123
imp 21124 89
imp 21125 1260
all 21126
all 21127
+ 14006 137
s 21129
* 21130 5
s 21131
= 411 21132
imp 21133 89
all 21134
imp 21135 89
* 1 21132
+ 21137 122
= 17 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
imp 21136 21143
imp 21144 89
imp 21145 89
imp 21128 21146
imp 21147 89
imp 21148 89
imp 382 21149
imp 21150 89
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
imp 21157 13102
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
= 179 14263
imp 21163 89
all 21164
imp 21165 89
imp 21166 1260
all 21167
all 21168
s 14006
* 21170 5
s 21171
= 411 21172
imp 21173 89
all 21174
imp 21175 89
* 1 21172
+ 21177 122
= 17 21178
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 21176 21183
imp 21184 89
imp 21185 89
imp 21169 21186
imp 21187 89
imp 21188 89
imp 382 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
all 21195
imp 21196 89
imp 21197 13102
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
= 179 14409
imp 21203 89
all 21204
imp 21205 89
imp 21206 4055
all 21207
all 21208
s 14167
* 21210 5
s 21211
= 411 21212
imp 21213 89
all 21214
imp 21215 89
* 1 21212
+ 21217 122
= 17 21218
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
imp 21216 21223
imp 21224 89
imp 21225 89
imp 21209 21226
imp 21227 89
imp 21228 89
imp 382 21229
imp 21230 89
imp 21231 89
all 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 21237 13145
imp 21238 89
imp 21239 89
all 21240
imp 21241 89
+ 14409 387
= 179 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 4055
all 21248
all 21249
+ 14167 137
s 21251
* 21252 5
s 21253
= 411 21254
imp 21255 89
all 21256
imp 21257 89
* 1 21254
+ 21259 122
= 17 21260
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
imp 21258 21265
imp 21266 89
imp 21267 89
imp 21250 21268
imp 21269 89
imp 21270 89
imp 382 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 13145
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 21102
imp 21242 21285
imp 12927 13280
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 4290 12871
all 21292
all 21293
imp 21294 4311
imp 21295 89
imp 21296 89
imp 382 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
imp 21305 13280
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 957 12871
all 21311
all 21312
imp 21313 1034
imp 21314 89
imp 21315 89
imp 382 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 21324 13280
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
imp 21310 21329
imp 21291 21330
all 21331
imp 572 3253
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 4322 3253
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 4242 3253
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21342 21347
imp 21337 21348
all 21349
all 21350
spec 4332 250 10794
spec 21351 137 21352
spec 21332 158 21353
spec 21286 1 21354
* 1244 387
= 179 21356
imp 21357 89
all 21358
imp 21359 89
imp 21360 4055
all 21361
all 21362
* 526 137
s 21364
* 21365 5
s 21366
= 411 21367
imp 21368 89
all 21369
imp 21370 89
* 1 21367
+ 21372 122
= 17 21373
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 21371 21378
imp 21379 89
imp 21380 89
imp 21363 21381
imp 21382 89
imp 21383 89
imp 382 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
imp 21392 13145
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 1318 13102
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 4344 12871
all 21403
all 21404
imp 21405 4365
imp 21406 89
imp 21407 89
imp 382 21408
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 21416 13280
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
all 21421
imp 21102 21422
imp 4376 3253
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
all 21428
imp 16036 21429
all 21430
spec 4385 250 10794
spec 21431 137 21432
spec 21423 122 21433
mp 21402 21434 10794
spec 21397 5 21435
mp 21202 21355 21436
+ 156 5
= 1 21438
refl 21052
law 21440
subst 21439 21052 17 10794 21441
subst 21102 17 21052 21442 10794
mp 21162 21437 21443
mp 21083 21120 21444
intro 21445
dne 21446
mp 19333 10794 21447
intro 21448
= 158 17
spec 19331 5 10794
= 156 1
= 156 157
subst 1491 1 0 10794 13364
+ 158 0
+ 156 0
= 1 21456
= 21456 1
+ 16144 0
add0 16144
law 21460
+ 1 0
= 21456 21462
refl 21455
law 21464
subst 21463 158 16144 16156 21465
subst 21458 21459 16144 21461 21466
subst 21457 21455 16144 21467 21465
subst 21452 16144 21455 21468 16156
subst 21453 0 1 21454 21469
subst 21452 21052 17 10794 21470
mp 21450 21451 21471
intro 21472
mp 19333 10794 21473
intro 21474
mp 202 21449 21475
intro 21476
dne 21477
intro 21478
mp 21053 10794 10794
intro 21480
intro 21481
mp 21055 10794 21482
intro 21483
dne 21484
mp 21053 21479 21485
intro 21486
mp 14681 10794 10794
intro 21488
intro 21489
mp 21055 10794 21490
intro 21491
dne 21492
mp 14681 21487 21493
intro 21494
mp 21056 21495 10794
mp 19333 10794 21496
intro 21497
gen 21498
mp 21058 10794 21499
intro 21500
dne 21501
mp 667 10794 21502
intro 21503
gen 21504
mp 21061 21064 21505
intro 21506
dne 21507
intro 21508
intro 21509
intro 21510
intro 21511
gen 21512
gen 21513
gen 21514
gen 21515
mp 4397 21051 21516
intro 21517
* 474 469
= 179 21519
imp 21520 89
all 21521
imp 21522 89
imp 21523 542
all 21524
all 21525
* 250 248
s 21527
* 21528 5
s 21529
= 411 21530
imp 21531 89
all 21532
imp 21533 89
* 1 21530
+ 21535 122
= 17 21536
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
imp 21534 21541
imp 21542 89
imp 21543 89
imp 21526 21544
imp 21545 89
imp 21546 89
imp 382 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21555 3572
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 4381 21560
all 21561
* 387 0
= 179 21563
imp 21564 89
all 21565
imp 21566 89
imp 21567 490
all 21568
all 21569
* 137 0
s 21571
* 21572 5
s 21573
= 411 21574
imp 21575 89
all 21576
imp 21577 89
* 1 21574
+ 21579 122
= 17 21580
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 21578 21585
imp 21586 89
imp 21587 89
imp 21570 21588
imp 21589 89
imp 21590 89
imp 382 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
imp 21596 89
all 21597
imp 21598 89
imp 21599 3527
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
ind 4381
* 1 0
* 5 0
= 1 21607
mul0 1
law 21609
refl 21606
law 21611
subst 21608 21606 0 21610 21612
imp 410 634
imp 21614 89
imp 21615 89
imp 382 21616
imp 21617 89
imp 21618 89
all 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
+ 51 1371
= 21625 4893
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 21632 89
imp 21624 21633
imp 21634 89
imp 386 490
all 21636
all 21637
imp 21638 424
imp 21639 89
imp 21640 89
imp 382 21641
imp 21642 89
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
all 21647
imp 21648 89
imp 21649 3527
imp 21650 89
imp 21651 89
spec 21652 51 10794
spec 645 5 10794
mp 21624 10794 21654
= 3518 1350
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
spec 1470 17 10794
spec 21662 51 21663
mp 21632 21655 21664
intro 21665
mp 21635 21653 21666
intro 21667
subst 4247 0 21606 21613 21668
mp 21604 21605 21669
+ 59 5
+ 69 17
= 21672 1
+ 64 5
* 17 6
= 1 21675
= 21675 1
* 5 440
+ 51 5
* 17 21679
= 21680 1
+ 5 64
= 25 42
spec 15 5 10794
spec 21683 64 21684
+ 13359 59
+ 13360 69
= 21687 1
+ 5 59
+ 17 69
= 21690 25
refl 21689
law 21692
subst 21691 59 64 16192 21693
+ 1 69
= 21687 21695
refl 21686
law 21697
subst 21696 13359 5 13371 21698
subst 21688 21689 21682 21694 21699
* 17 440
+ 13360 70
= 21701 21702
* 122 8
+ 158 663
= 21704 21705
all 21706
spec 74 5 10794
spec 21707 51 21708
spec 21703 1 21709
subst 21681 21686 21682 21700 21710
subst 21681 21682 21674 21685 21711
= 21675 70
= 6 1
+ 1 51
spec 15 1 10794
spec 14 51 21716
+ 5 51
= 1 21718
= 21718 1
s 21462
+ 5 0
s 21722
= 21723 203
add0 1
law 21725
refl 21721
law 21727
subst 21724 21462 1 21726 21728
addS 1 0
law 21730
subst 21720 21721 203 21729 21731
refl 21715
law 21733
subst 21719 21715 203 21732 21734
subst 21714 21715 440 21717 21735
refl 231
law 21737
subst 21713 203 440 21736 21738
subst 21677 21678 21674 21712 21739
subst 21676 231 21674 21740 21738
= 21672 42
refl 21671
law 21743
subst 21742 59 64 16192 21744
subst 21673 21674 231 21741 21745
* 526 474
= 179 21747
imp 21748 89
all 21749
imp 21750 89
imp 21751 1110
all 21752
all 21753
* 387 250
s 21755
* 21756 5
s 21757
= 411 21758
imp 21759 89
all 21760
imp 21761 89
* 1 21758
+ 21763 122
= 17 21764
imp 21765 89
all 21766
imp 21767 89
imp 21768 89
imp 21762 21769
imp 21770 89
imp 21771 89
imp 21754 21772
imp 21773 89
imp 21774 89
imp 382 21775
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 4259
imp 21784 89
imp 21785 89
all 21786
imp 21787 89
+ 21747 387
= 179 21789
imp 21790 89
all 21791
imp 21792 89
imp 21793 1110
all 21794
all 21795
+ 21755 137
s 21797
* 21798 5
s 21799
= 411 21800
imp 21801 89
all 21802
imp 21803 89
* 1 21800
+ 21805 122
= 17 21806
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 21804 21811
imp 21812 89
imp 21813 89
imp 21796 21814
imp 21815 89
imp 21816 89
imp 382 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
all 21823
imp 21824 89
imp 21825 4259
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 4264 21830
imp 21788 21831
imp 4290 1260
all 21833
all 21834
imp 21835 4311
imp 21836 89
imp 21837 89
imp 382 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
imp 21846 13102
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 21083 21851
imp 19303 21852
all 21853
imp 4322 13145
imp 21855 89
imp 21856 89
all 21857
imp 21858 89
imp 13294 21859
imp 13269 21860
all 21861
all 21862
spec 4338 122 10794
spec 21863 17 21864
spec 21854 59 21865
spec 21832 5 21866
mp 4381 21867 10794
mp 3846 21868 10794
subst 4264 21671 231 21746 21869
intro 21870
gen 21871
mp 21562 21670 21872
intro 21873
gen 21874
gen 21875
gen 21876
mp 4386 21518 21877
intro 21878
= 179 1916
imp 21880 89
all 21881
imp 21882 89
imp 21883 1110
all 21884
all 21885
s 2725
* 21887 5
s 21888
= 411 21889
imp 21890 89
all 21891
imp 21892 89
* 1 21889
+ 21894 122
= 17 21895
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
imp 21893 21900
imp 21901 89
imp 21902 89
imp 21886 21903
imp 21904 89
imp 21905 89
imp 382 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
imp 21911 89
all 21912
imp 21913 89
imp 21914 4259
imp 21915 89
imp 21916 89
all 21917
imp 21918 89
imp 1219 4259
imp 21920 89
imp 21921 89
all 21922
+ 996 526
= 179 21924
imp 21925 89
all 21926
imp 21927 89
imp 21928 1260
all 21929
all 21930
s 4286
* 21932 5
s 21933
= 411 21934
imp 21935 89
all 21936
imp 21937 89
* 1 21934
+ 21939 122
= 17 21940
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 21938 21945
imp 21946 89
imp 21947 89
imp 21931 21948
imp 21949 89
imp 21950 89
imp 382 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21959 13102
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
* 137 122
s 21965
+ 21966 1
= 21967 21889
imp 21968 89
all 21969
imp 21970 89
+ 21894 21965
= 17 21972
imp 21973 89
all 21974
imp 21975 89
imp 21976 89
imp 21971 21977
imp 21978 89
imp 21979 89
imp 21886 21980
imp 21981 89
imp 21982 89
imp 382 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
+ 719 4248
= 21992 4251
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 21999 89
imp 21991 22000
imp 22001 89
spec 21962 59 10794
= 1135 21934
imp 22004 89
all 22005
imp 22006 89
+ 21939 1133
= 17 22008
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
imp 22007 22013
imp 22014 89
imp 22015 89
imp 21931 22016
imp 22017 89
imp 22018 89
imp 382 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
imp 3929 22027
+ 1244 387
= 179 22029
imp 22030 89
all 22031
imp 22032 89
imp 22033 4055
all 22034
all 22035
* 387 122
s 22037
+ 22038 1
+ 526 137
s 22040
* 22041 5
s 22042
= 22039 22043
imp 22044 89
all 22045
imp 22046 89
* 1 22043
+ 22048 22037
= 17 22049
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
imp 22047 22054
imp 22055 89
imp 22056 89
imp 22036 22057
imp 22058 89
imp 22059 89
imp 382 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
imp 21097 22068
all 22069
+ 1915 387
= 179 22071
imp 22072 89
all 22073
imp 22074 89
imp 22075 12871
all 22076
all 22077
+ 996 137
s 22079
* 22080 5
s 22081
= 1135 22082
imp 22083 89
all 22084
imp 22085 89
* 1 22082
+ 22087 1133
= 17 22088
imp 22089 89
all 22090
imp 22091 89
imp 22092 89
imp 22086 22093
imp 22094 89
imp 22095 89
imp 22078 22096
imp 22097 89
imp 22098 89
imp 382 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
imp 22104 89
all 22105
imp 22106 89
imp 21324 22107
all 22108
all 22109
imp 1318 22110
imp 957 12974
all 22112
all 22113
imp 22114 1034
imp 22115 89
imp 22116 89
imp 382 22117
imp 22118 89
imp 22119 89
all 22120
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
imp 1129 12974
all 22126
all 22127
imp 22128 1153
imp 22129 89
imp 22130 89
imp 382 22131
imp 22132 89
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
imp 22125 22139
all 22140
all 22141
imp 21097 22142
all 22143
spec 1170 137 10794
spec 22144 122 22145
spec 22111 5 22146
mp 1205 22147 10794
spec 22070 17 22148
spec 22028 1 22149
mp 1219 22150 10794
mp 21991 10794 22151
+ 21965 13092
+ 17 12994
= 22153 22154
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
spec 56 51 10794
+ 1546 12994
= 13093 22163
imp 22164 89
all 22165
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
refl 59
law 22171
+ 122 4248
= 22173 4251
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
all 22178
imp 22179 89
+ 137 13092
= 22181 13094
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
+ 122 13092
= 22189 22154
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
* 51 17
+ 22197 12994
= 22153 22198
imp 22199 89
all 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22196 22205
imp 22188 22206
+ 250 2424
= 22208 13137
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
all 22213
imp 22214 89
+ 122 2424
+ 17 3194
= 22216 22217
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
+ 1133 2424
+ 22197 3194
= 22225 22226
imp 22227 89
all 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22224 22233
imp 22215 22234
all 22235
+ 387 13270
+ 137 3620
= 22237 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
+ 122 13270
+ 17 3620
= 22246 22247
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
+ 22037 13270
+ 156 3620
= 22255 22256
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 22254 22263
imp 22245 22264
all 22265
all 22266
+ 250 3242
+ 137 3244
= 22268 22269
imp 22270 89
all 22271
imp 22272 89
imp 22273 89
all 22274
imp 22275 89
+ 122 3242
+ 17 3244
= 22277 22278
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
+ 1133 3242
+ 156 3244
= 22286 22287
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
imp 22285 22294
imp 22276 22295
all 22296
all 22297
all 22298
spec 1459 250 10794
spec 22299 5 22300
spec 22267 51 22301
spec 22236 1 22302
spec 22207 51 22303
mp 22180 22304 10794
mp 4258 22305 10794
subst 22170 59 59 22172 22306
subst 22161 1546 51 22162 22307
mp 21999 22152 22308
intro 22309
mp 22002 22003 22310
intro 22311
intro 22312
mp 4258 10794 10794
intro 22314
intro 22315
mp 21920 10794 22316
intro 22317
dne 22318
mp 4258 22313 22319
intro 22320
mp 1219 10794 10794
intro 22322
intro 22323
mp 21920 10794 22324
intro 22325
dne 22326
mp 1219 22321 22327
intro 22328
mp 21921 22329 10794
mp 21964 10794 22330
intro 22331
gen 22332
mp 21923 10794 22333
intro 22334
dne 22335
intro 22336
mp 3571 10794 10794
intro 22338
intro 22339
mp 3842 10794 22340
intro 22341
dne 22342
mp 3571 22337 22343
intro 22344
mp 572 10794 10794
intro 22346
intro 22347
mp 3842 10794 22348
intro 22349
dne 22350
mp 572 22345 22351
intro 22352
mp 3843 22353 10794
mp 21919 10794 22354
intro 22355
gen 22356
mp 3845 10794 22357
intro 22358
dne 22359
intro 22360
intro 22361
gen 22362
gen 22363
gen 22364
gen 22365
mp 4339 21879 22366
intro 22367
imp 21923 89
imp 3929 13102
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 3929 89
all 22375
imp 21097 89
all 22377
imp 22378 89
spec 1080 137 10794
spec 22379 17 22380
imp 4069 13145
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
spec 22384 1 10794
mp 3929 10794 10794
+ 156 13092
= 22389 13094
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
+ 156 12994
= 13093 22397
imp 22398 89
all 22399
imp 22400 89
imp 22401 89
all 22402
imp 22403 89
+ 1133 3194
= 22216 22405
imp 22406 89
all 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
= 22225 22217
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22419 22224
imp 22412 22420
+ 137 13270
+ 122 3620
= 22422 22423
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
= 22422 22247
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
all 22435
imp 22436 89
imp 22254 22437
imp 22430 22438
all 22439
+ 137 3242
+ 122 3244
= 22441 22442
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
= 22441 22278
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
all 22454
imp 22455 89
imp 22285 22456
imp 22449 22457
all 22458
all 22459
spec 1369 387 10794
spec 22460 1 22461
spec 22440 70 22462
spec 22421 51 22463
= 22389 22154
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
= 13136 22405
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22419 22478
= 13271 22423
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
imp 22254 22486
all 22487
spec 1393 387 10794
spec 22488 70 22489
spec 22479 1 22490
spec 56 1 10794
+ 1818 3194
= 13136 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
refl 70
law 22501
* 250 17
+ 22503 2424
= 22504 22226
imp 22505 89
all 22506
imp 22507 89
imp 22508 89
all 22509
imp 22510 89
imp 22215 22511
= 22237 22423
imp 22513 89
all 22514
imp 22515 89
imp 22516 89
all 22517
imp 22518 89
* 387 17
+ 22520 13270
+ 719 3620
= 22521 22522
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
all 22527
imp 22528 89
imp 22519 22529
all 22530
+ 156 3242
+ 719 3244
= 22532 22533
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
imp 22449 22540
all 22541
all 22542
spec 1407 387 10794
spec 22543 17 22544
spec 22531 51 22545
spec 22512 1 22546
mp 22188 22547 10794
subst 22500 70 70 22502 22548
subst 22419 55 1 22492 22549
mp 22471 22491 22550
mp 22404 22464 22551
= 1 158
= 249 21934
imp 22554 89
all 22555
imp 22556 89
+ 21939 137
= 17 22558
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
imp 22557 22563
imp 22564 89
imp 22565 89
imp 21931 22566
imp 22567 89
imp 22568 89
imp 382 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
= 179 13484
imp 22578 89
all 22579
imp 22580 89
imp 22581 4055
all 22582
all 22583
s 13843
+ 22585 1
s 1916
* 22587 5
s 22588
= 22586 22589
imp 22590 89
all 22591
imp 22592 89
* 1 22589
+ 22594 13843
= 17 22595
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
imp 22593 22600
imp 22601 89
imp 22602 89
imp 22584 22603
imp 22604 89
imp 22605 89
imp 382 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
all 22612
imp 22613 89
= 411 22589
imp 22615 89
all 22616
imp 22617 89
+ 22594 122
= 17 22619
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
imp 22618 22624
imp 22625 89
imp 22626 89
imp 22584 22627
imp 22628 89
imp 22629 89
imp 382 22630
imp 22631 89
imp 22632 89
all 22633
imp 22634 89
imp 22635 89
all 22636
imp 22637 89
= 158 1
imp 22638 22639
imp 22614 22640
+ 1915 1244
= 179 22642
imp 22643 89
all 22644
imp 22645 89
imp 22646 12871
all 22647
all 22648
s 21924
* 22650 5
s 22651
= 249 22652
imp 22653 89
all 22654
imp 22655 89
* 1 22652
+ 22657 137
= 17 22658
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
imp 22656 22663
imp 22664 89
imp 22665 89
imp 22649 22666
imp 22667 89
imp 22668 89
imp 382 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
= 411 22652
imp 22678 89
all 22679
imp 22680 89
+ 22657 122
= 17 22682
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
imp 22681 22687
imp 22688 89
imp 22689 89
imp 22649 22690
imp 22691 89
imp 22692 89
imp 382 22693
imp 22694 89
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
all 22699
imp 22700 89
imp 22701 114
imp 22677 22702
all 22703
imp 13017 597
imp 22705 89
imp 22706 89
imp 382 22707
imp 22708 89
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
all 22713
imp 22714 89
imp 13028 114
imp 22715 22716
all 22717
all 22718
spec 613 250 10794
spec 22719 2212 22720
spec 22704 70 22721
spec 22641 5 22722
= 22039 22589
imp 22724 89
all 22725
imp 22726 89
+ 22594 22037
= 17 22728
imp 22729 89
all 22730
imp 22731 89
imp 22732 89
imp 22727 22733
imp 22734 89
imp 22735 89
imp 22584 22736
imp 22737 89
imp 22738 89
imp 382 22739
imp 22740 89
imp 22741 89
all 22742
imp 22743 89
imp 22744 89
all 22745
imp 22746 89
imp 4069 22747
* 474 122
s 22749
+ 22750 1
= 22751 22082
imp 22752 89
all 22753
imp 22754 89
+ 22087 22749
= 17 22756
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
imp 22755 22761
imp 22762 89
imp 22763 89
imp 22078 22764
imp 22765 89
imp 22766 89
imp 382 22767
imp 22768 89
imp 22769 89
all 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 21324 22775
all 22776
= 2320 1293
imp 22778 89
all 22779
imp 22780 89
+ 1298 250
= 17 22782
imp 22783 89
all 22784
imp 22785 89
imp 22786 89
imp 22781 22787
imp 22788 89
imp 22789 89
imp 1290 22790
imp 22791 89
imp 22792 89
imp 382 22793
imp 22794 89
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 2348 4055
all 22802
all 22803
= 411 2369
imp 22805 89
all 22806
imp 22807 89
+ 2374 122
= 17 22809
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
imp 22808 22814
imp 22815 89
imp 22816 89
imp 22804 22817
imp 22818 89
imp 22819 89
imp 382 22820
imp 22821 89
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
all 22826
imp 22827 89
+ 1911 387
= 179 22829
imp 22830 89
all 22831
imp 22832 89
imp 22833 12974
all 22834
all 22835
+ 1244 137
s 22837
* 22838 5
s 22839
= 1135 22840
imp 22841 89
all 22842
imp 22843 89
* 1 22840
+ 22845 1133
= 17 22846
imp 22847 89
all 22848
imp 22849 89
imp 22850 89
imp 22844 22851
imp 22852 89
imp 22853 89
imp 22836 22854
imp 22855 89
imp 22856 89
imp 382 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 22125 22865
all 22866
all 22867
imp 22828 22868
imp 957 13399
all 22870
all 22871
imp 22872 1034
imp 22873 89
imp 22874 89
imp 382 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 1129 13399
all 22884
all 22885
imp 22886 1153
imp 22887 89
imp 22888 89
imp 382 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 22894 89
all 22895
imp 22896 89
imp 22883 22897
all 22898
all 22899
imp 21324 22900
all 22901
spec 1170 250 10794
spec 22902 137 22903
spec 22869 17 22904
mp 22801 22905 10794
spec 22777 122 22906
spec 22748 1 22907
mp 3929 22908 10794
mp 22027 22723 22909
mp 22577 22910 10794
subst 22553 70 5 22911 22502
subst 13144 5 70 22912 10794
mp 22396 22552 22913
mp 13101 22388 22914
intro 22915
mp 22371 22387 22916
intro 22917
mp 22386 10794 22918
intro 22919
gen 22920
mp 22376 22381 22921
intro 22922
dne 22923
intro 22924
mp 21915 10794 22316
intro 22926
dne 22927
mp 4258 22925 22928
intro 22929
mp 21914 10794 10794
intro 22931
intro 22932
mp 21915 10794 22933
intro 22934
dne 22935
mp 21914 22930 22936
intro 22937
mp 21916 22938 10794
mp 22374 10794 22939
intro 22940
gen 22941
mp 21918 10794 22942
intro 22943
dne 22944
intro 22945
mp 3571 22946 22343
intro 22947
mp 572 22948 22351
intro 22949
mp 3843 22950 10794
mp 22369 10794 22951
intro 22952
gen 22953
mp 3845 10794 22954
intro 22955
dne 22956
intro 22957
intro 22958
gen 22959
gen 22960
gen 22961
gen 22962
mp 4333 22368 22963
intro 22964
imp 21083 89
imp 244 22966
imp 654 22967
all 22968
imp 22969 89
imp 4264 22970
imp 22971 89
imp 22972 89
imp 214 22973
imp 22974 89
imp 22975 89
imp 654 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
imp 4247 22981
imp 654 22982
imp 244 22983
all 22984
all 22985
= 7 6
imp 22987 89
all 22988
imp 22989 89
= 7 178
imp 22991 89
all 22992
imp 22993 89
imp 22994 22983
imp 244 21103
imp 654 22996
all 22997
imp 22998 89
imp 21083 22999
imp 23000 89
imp 23001 89
imp 214 23002
imp 23003 89
imp 23004 89
imp 654 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 4264 23010
imp 654 23011
imp 244 23012
all 23013
spec 23014 203 10794
spec 22995 1 23015
spec 102 203 10794
mp 22990 23016 23017
gen 23018
intro 23019
all 22995
imp 22985 23021
all 23022
= 7 0
imp 23024 89
all 23025
imp 23026 89
imp 23027 4282
all 23028
ind 22985
spec 191 1 10794
imp 107 196
imp 386 23032
= 411 17
imp 23034 89
all 23035
imp 23036 89
= 411 5
imp 23038 89
all 23039
imp 23040 89
imp 118 23041
imp 23037 23042
all 23043
spec 135 203 10794
spec 23044 0 23045
spec 23033 1 23046
mp 23027 23047 10794
mp 107 23048 21111
mp 190 23031 23049
intro 23050
dne 23051
intro 23052
gen 23053
mp 23029 23030 23054
imp 4266 89
imp 23056 89
imp 654 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
imp 102 4272
imp 23064 89
imp 23065 89
imp 654 23066
imp 23067 89
spec 22979 1 10794
spec 102 1 10794
mp 102 10794 23070
mp 4247 10794 10794
imp 789 22966
imp 23073 89
imp 23074 89
imp 654 23075
imp 23076 89
imp 23077 89
all 23078
imp 23079 89
spec 23078 1 10794
mp 244 10794 10794
mp 4264 23082 10794
intro 23083
mp 23056 16499 23084
intro 23085
mp 23059 23081 23086
intro 23087
mp 23080 10794 23088
intro 23089
intro 23090
intro 23091
gen 23092
mp 4268 23072 23093
intro 23094
mp 4271 23071 23095
intro 23096
mp 23065 16499 23097
intro 23098
mp 23068 23069 23099
intro 23100
mp 22981 10794 23101
intro 23102
imp 689 23002
imp 23104 89
imp 23105 89
imp 654 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
imp 21329 89
imp 244 23112
imp 654 23113
all 23114
imp 23115 89
imp 21102 23116
imp 23117 89
imp 23118 89
imp 214 23119
imp 23120 89
imp 23121 89
imp 654 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 21083 23127
imp 654 23128
imp 789 23129
spec 23130 1 10794
mp 244 23131 10794
mp 654 23132 10794
mp 4264 23133 10794
imp 734 23119
imp 23135 89
imp 23136 89
imp 654 23137
imp 23138 89
imp 23139 89
all 23140
imp 23141 89
spec 23140 1 10794
imp 131 118
imp 745 23144
spec 135 1 10794
spec 134 5 23146
spec 23145 17 23147
mp 214 23148 10794
= 25 178
imp 23150 89
all 23151
imp 23152 89
= 123 271
imp 23154 89
all 23155
imp 23156 89
imp 23041 131
imp 23157 23158
imp 118 910
imp 1324 23160
all 23161
spec 135 5 10794
spec 23162 6 23163
spec 23159 17 23164
spec 112 5 10794
mp 23153 23165 23166
mp 1013 23167 10794
mp 745 23149 23168
mp 689 10794 23169
mp 21083 10794 10794
mp 22998 23171 10794
intro 23172
mp 23001 23170 23173
intro 23174
mp 23105 16499 23175
intro 23176
mp 23108 23143 23177
intro 23178
intro 23179
mp 22998 10794 10794
intro 23181
intro 23182
mp 23000 10794 23183
intro 23184
dne 23185
mp 22998 23180 23186
intro 23187
intro 23171
intro 23189
mp 23000 10794 23190
intro 23191
dne 23192
mp 21083 23188 23193
intro 23194
mp 23001 10794 10794
intro 23196
intro 23197
mp 23003 10794 23198
intro 23199
dne 23200
mp 23001 23195 23201
intro 23202
mp 214 10794 10794
intro 23204
intro 23205
mp 23003 10794 23206
intro 23207
dne 23208
mp 214 23203 23209
intro 23210
mp 23004 10794 10794
intro 23212
intro 23213
mp 23006 10794 23214
intro 23215
dne 23216
mp 23004 23211 23217
intro 23218
mp 23006 10794 16501
intro 23220
dne 23221
mp 654 23219 23222
intro 23223
mp 23007 23224 10794
mp 23142 10794 23225
intro 23226
gen 23227
mp 23009 23134 23228
intro 23229
dne 23230
intro 23231
mp 4264 10794 10794
intro 23233
intro 23234
mp 4266 10794 23235
intro 23236
dne 23237
mp 4264 23232 23238
intro 23239
intro 23082
intro 23241
mp 4266 10794 23242
intro 23243
dne 23244
mp 244 23240 23245
intro 23246
mp 23056 10794 10794
intro 23248
intro 23249
mp 23058 10794 23250
intro 23251
dne 23252
mp 23056 23247 23253
intro 23254
mp 23058 10794 16501
intro 23256
dne 23257
mp 654 23255 23258
intro 23259
mp 23059 23260 10794
mp 23111 10794 23261
intro 23262
gen 23263
mp 23061 10794 23264
intro 23265
dne 23266
mp 22981 10794 23267
intro 23268
mp 23063 23103 23269
intro 23270
dne 23271
intro 23272
intro 23273
intro 23274
imp 14681 23129
spec 23276 1 10794
imp 131 196
imp 1013 23278
spec 23044 5 23045
spec 23279 17 23280
mp 244 23281 10794
= 411 6
imp 23283 89
all 23284
imp 23285 89
imp 23286 131
spec 677 5 10794
spec 23287 17 23288
mp 275 23289 10794
mp 745 23282 23290
mp 789 23277 23291
intro 23292
gen 23293
mp 23014 23275 23294
intro 23295
gen 23296
intro 23297
gen 23298
mp 23023 23055 23299
mp 22986 23020 23300
gen 23301
gen 23302
mp 4285 22965 23303
intro 23304
= 179 2532
imp 23306 89
all 23307
imp 23308 89
imp 3681 1194
imp 23310 89
imp 23311 89
imp 382 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
all 23318
imp 23319 89
imp 23320 1796
imp 23321 89
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
all 23326
imp 23327 89
imp 317 23328
imp 23309 23329
all 23330
all 23331
imp 23332 89
imp 3459 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
all 23339
imp 23340 89
* 51 250
s 23342
= 249 23343
imp 23344 89
all 23345
imp 23346 89
* 1 23343
+ 23348 137
= 387 23349
imp 23350 89
all 23351
imp 23352 89
imp 23353 89
imp 23347 23354
imp 23355 89
= 411 1244
imp 23357 89
all 23358
imp 23359 89
* 271 526
s 23361
= 179 23362
imp 23363 89
all 23364
imp 23365 89
* 1 23362
+ 23367 17
= 996 23368
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
imp 23366 23373
imp 23374 89
* 1590 526
s 23376
= 7 23377
imp 23378 89
all 23379
imp 23380 89
* 1 23377
+ 23382 5
= 996 23383
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
imp 23381 23388
imp 23389 89
= 1894 1737
imp 23391 89
all 23392
imp 23393 89
imp 23394 1903
imp 23395 89
imp 23396 89
imp 1893 23397
imp 23398 89
imp 23399 2052
imp 23399 89
imp 23401 2101
imp 23402 89
imp 23400 23403
imp 23404 89
imp 317 23405
imp 20142 23406
all 23407
all 23408
imp 23409 89
imp 1871 23410
imp 23411 89
imp 23412 89
imp 1870 23413
imp 23414 89
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
all 23425
imp 23426 89
imp 23390 23427
imp 23375 23428
imp 23360 23429
all 23430
all 23431
all 23432
* 1291 250
s 23434
= 411 23435
imp 23436 89
all 23437
imp 23438 89
* 1 23435
+ 23440 122
= 387 23441
imp 23442 89
all 23443
imp 23444 89
imp 23445 89
imp 23439 23446
imp 23447 89
imp 23309 2150
all 23449
all 23450
imp 23451 89
imp 1871 23452
imp 23453 89
imp 23454 89
all 23455
imp 23456 89
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
imp 23448 23461
imp 23462 89
imp 23463 89
imp 23433 23464
imp 23465 89
imp 23466 89
imp 23356 23467
imp 23468 89
imp 23469 89
imp 23341 23470
imp 23471 89
= 2180 1873
imp 23473 89
all 23474
imp 23475 89
= 2189 2689
imp 23477 89
all 23478
imp 23479 89
* 1732 1872
s 23481
= 2196 23482
imp 23483 89
all 23484
imp 23485 89
* 1 23482
+ 23487 1951
= 2553 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23486 23493
imp 23494 89
imp 23495 2244
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
imp 2264 4834
all 23504
all 23505
imp 23506 3230
imp 23507 89
imp 23508 89
imp 382 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 23517 3253
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 3198 23522
imp 3263 23522
imp 23524 89
imp 23523 23525
imp 23526 89
imp 23503 23527
imp 23480 23528
imp 2188 23529
imp 23476 23530
all 23531
all 23532
all 23533
all 23534
all 23535
all 23536
all 23537
all 23538
imp 1497 23539
imp 13424 23540
imp 23472 23541
= 179 3445
imp 23543 89
all 23544
imp 23545 89
+ 3450 17
= 474 23547
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
imp 23546 23552
imp 23553 89
imp 1731 3463
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
imp 23554 23563
imp 23564 89
imp 23565 89
imp 3443 23566
imp 23567 89
imp 23568 89
imp 3361 23569
imp 23570 89
imp 23571 89
imp 3346 23572
imp 23573 89
imp 2284 3230
imp 23575 89
imp 23576 89
imp 382 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
imp 23585 3253
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 3198 23590
imp 3263 23590
imp 23592 89
imp 23591 23593
imp 23594 89
imp 3654 23595
imp 3599 23596
imp 2188 23597
imp 3590 23598
all 23599
all 23600
all 23601
all 23602
all 23603
all 23604
all 23605
all 23606
imp 1497 23607
imp 3487 23608
imp 23574 23609
all 23610
imp 1871 19395
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 23616 89
all 23617
imp 23618 89
= 411 19405
imp 23620 89
all 23621
imp 23622 89
+ 19410 122
= 526 23624
imp 23625 89
all 23626
imp 23627 89
imp 23628 89
imp 23623 23629
imp 23630 89
= 179 19497
imp 23632 89
all 23633
imp 23634 89
+ 19502 17
= 526 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 23635 23641
imp 23642 89
imp 1731 19514
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
all 23649
imp 23650 89
imp 23651 89
imp 23643 23652
imp 23653 89
imp 23654 89
imp 19495 23655
imp 23656 89
imp 23657 89
imp 23631 23658
imp 23659 89
imp 23660 89
imp 23619 23661
imp 23662 89
imp 10844 3230
imp 23664 89
imp 23665 89
imp 382 23666
imp 23667 89
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 23674 3253
imp 23675 89
imp 23676 89
all 23677
imp 23678 89
imp 3198 23679
imp 3263 23679
imp 23681 89
imp 23680 23682
imp 23683 89
imp 19597 23684
imp 19570 23685
imp 2188 23686
imp 19566 23687
all 23688
all 23689
all 23690
all 23691
all 23692
all 23693
all 23694
all 23695
imp 1497 23696
imp 13754 23697
imp 23663 23698
all 23699
all 23700
imp 1871 19647
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
all 23707
imp 23708 89
= 996 3031
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 3029 23714
imp 23715 89
= 1911 3050
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 3048 23721
imp 23722 89
= 1911 3065
imp 23724 89
all 23725
imp 23726 89
imp 23727 89
imp 3063 23728
imp 23729 89
imp 23730 19741
imp 23723 23731
imp 19674 23732
all 23733
all 23734
all 23735
* 1732 137
s 23737
= 179 23738
imp 23739 89
all 23740
imp 23741 89
* 1 23738
+ 23743 17
= 996 23744
imp 23745 89
all 23746
imp 23747 89
imp 23748 89
imp 23742 23749
imp 23750 89
imp 1731 19766
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
imp 23751 23760
imp 23761 89
imp 23762 89
imp 23736 23763
imp 23764 89
imp 23765 89
imp 23716 23766
imp 23767 89
imp 23768 89
imp 23709 23769
imp 23770 89
= 1940 3178
imp 23772 89
all 23773
imp 23774 89
imp 23775 89
imp 3176 23776
imp 23777 89
imp 23778 2244
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 17877 3230
imp 23787 89
imp 23788 89
imp 382 23789
imp 23790 89
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
all 23795
imp 23796 89
imp 23797 3253
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 3198 23802
imp 3263 23802
imp 23804 89
imp 23803 23805
imp 23806 89
imp 23786 23807
imp 19826 23808
imp 2188 23809
imp 19822 23810
all 23811
all 23812
all 23813
all 23814
all 23815
all 23816
all 23817
all 23818
imp 1497 23819
imp 13911 23820
imp 23771 23821
all 23822
all 23823
all 23824
imp 1871 19904
imp 23826 89
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 3072 19998
imp 3057 23834
imp 19931 23835
all 23836
all 23837
all 23838
* 2633 137
s 23840
= 179 23841
imp 23842 89
all 23843
imp 23844 89
* 1 23841
+ 23846 17
= 250 23847
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
imp 23845 23852
imp 23853 89
imp 1731 20023
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
imp 23854 23863
imp 23864 89
imp 23865 89
imp 23839 23866
imp 23867 89
imp 23868 89
imp 3038 23869
imp 23870 89
imp 23871 89
imp 23833 23872
imp 23873 89
imp 2264 4487
all 23875
all 23876
imp 23877 3230
imp 23878 89
imp 23879 89
imp 382 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
imp 23885 89
all 23886
imp 23887 89
imp 23888 3253
imp 23889 89
imp 23890 89
all 23891
imp 23892 89
imp 3198 23893
imp 3263 23893
imp 23895 89
imp 23894 23896
imp 23897 89
imp 3193 23898
imp 20083 23899
imp 2188 23900
imp 20079 23901
all 23902
all 23903
all 23904
all 23905
all 23906
all 23907
all 23908
all 23909
imp 1497 23910
imp 14071 23911
imp 23874 23912
all 23913
all 23914
all 23915
all 23916
imp 1871 20166
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 3072 20260
imp 3057 23926
imp 3042 23927
all 23928
all 23929
all 23930
imp 1731 20285
imp 23932 89
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
imp 3134 23940
imp 23941 89
imp 23942 89
imp 23931 23943
imp 23944 89
imp 23945 89
imp 3038 23946
imp 23947 89
imp 23948 89
imp 23925 23949
imp 23950 89
imp 2264 2496
all 23952
all 23953
imp 23954 3230
imp 23955 89
imp 23956 89
imp 382 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 23965 3253
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 3198 23970
imp 3263 23970
imp 23972 89
imp 23971 23973
imp 23974 89
imp 3193 23975
imp 20345 23976
imp 2188 23977
imp 3166 23978
all 23979
all 23980
all 23981
all 23982
all 23983
all 23984
all 23985
all 23986
imp 1497 23987
imp 3703 23988
imp 23951 23989
all 23990
all 23991
all 23992
all 23993
all 23994
imp 2972 20423
all 23996
all 23997
imp 23998 89
imp 1871 23999
imp 24000 89
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
all 24005
imp 24006 89
imp 24007 3156
imp 24008 89
imp 18161 3230
imp 24010 89
imp 24011 89
imp 382 24012
imp 24013 89
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
all 24018
imp 24019 89
imp 24020 3253
imp 24021 89
imp 24022 89
all 24023
imp 24024 89
imp 3198 24025
imp 3263 24025
imp 24027 89
imp 24026 24028
imp 24029 89
imp 3193 24030
imp 3170 24031
imp 2188 24032
imp 3166 24033
all 24034
all 24035
all 24036
all 24037
all 24038
all 24039
all 24040
all 24041
imp 1497 24042
imp 14318 24043
imp 24009 24044
all 24045
all 24046
all 24047
all 24048
all 24049
all 24050
spec 3289 474 10794
spec 24051 387 24052
spec 23995 250 24053
spec 23917 137 24054
spec 23825 122 24055
spec 23701 17 24056
spec 23611 5 24057
spec 23542 1 24058
intro 24059
intro 24060
intro 24061
intro 24062
intro 24063
intro 24064
intro 24065
gen 24066
gen 24067
gen 24068
gen 24069
gen 24070
gen 24071
gen 24072
gen 24073
mp 4228 23305 24074
intro 24075
imp 12927 2932
imp 24077 89
imp 24078 89
all 24079
imp 24080 89
imp 2938 12898
imp 2178 24082
imp 24083 89
imp 24081 24084
imp 24085 89
imp 24086 89
imp 2930 24087
imp 24088 89
imp 24089 89
imp 12913 24090
imp 24091 89
imp 24092 89
all 24093
imp 24094 89
imp 24095 201
= 1278 122
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
imp 13028 3963
imp 24102 89
imp 24103 89
all 24104
imp 24105 89
imp 1229 12999
imp 3162 24107
imp 24108 89
imp 24106 24109
imp 24110 89
imp 24111 89
imp 3962 24112
imp 24113 89
imp 24114 89
imp 13014 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 24120 201
all 24121
imp 4121 24122
spec 4149 137 10794
spec 24123 17 24124
mp 24101 24125 10794
spec 24096 1 24126
mp 4204 24127 10794
subst 1491 1 0 24128 13364
imp 2865 1518
imp 12927 2892
imp 24131 89
imp 24132 89
all 24133
imp 24134 89
imp 2902 12898
imp 2178 24136
imp 24137 89
imp 24135 24138
imp 24139 89
imp 24140 89
imp 24130 24141
imp 24142 89
imp 24143 89
imp 12913 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 24149 201
= 1278 137
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
spec 24123 122 24124
mp 24155 24156 10794
spec 24150 5 24157
mp 4182 24158 10794
subst 12783 0 1 24129 24159
intro 24160
intro 24161
gen 24162
gen 24163
intro 24164
intro 24165
gen 24166
gen 24167
gen 24168
mp 4213 24076 24169
intro 24170
imp 2863 4003
imp 1228 4003
imp 386 1110
all 24174
all 24175
imp 24176 424
imp 24177 89
imp 24178 89
imp 382 24179
imp 24180 89
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
all 24185
imp 24186 89
= 573 122
imp 24188 89
imp 24187 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 1229 19334
imp 2901 24195
imp 24196 89
imp 24194 24197
imp 24198 89
imp 24199 89
imp 24173 24200
imp 24201 89
imp 24202 89
imp 24172 24203
imp 24204 89
imp 3912 4003
imp 3914 4003
imp 386 1260
all 24208
all 24209
imp 24210 424
imp 24211 89
imp 24212 89
imp 382 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
imp 24218 89
all 24219
imp 24220 89
imp 24221 4185
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 3938 1283
imp 1243 24227
imp 24228 89
imp 24226 24229
imp 24230 89
imp 24231 89
imp 24207 24232
imp 24233 89
imp 24234 89
imp 24206 24235
imp 24236 89
imp 24237 1228
imp 3954 24238
imp 12852 2929
imp 2865 2929
imp 2348 12871
all 24242
all 24243
imp 24244 22817
imp 24245 89
imp 24246 89
imp 382 24247
imp 24248 89
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
= 573 387
imp 24256 89
imp 24255 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
= 4250 122
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
imp 2902 24267
imp 2178 24268
imp 24269 89
imp 24262 24270
imp 24271 89
imp 24272 89
imp 24241 24273
imp 24274 89
imp 24275 89
imp 24240 24276
imp 24277 89
= 137 5
imp 24146 24279
imp 24278 24280
all 24281
all 24282
imp 12957 3914
imp 12670 3914
imp 1287 12974
all 24286
all 24287
imp 24288 1307
imp 24289 89
imp 24290 89
imp 382 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
imp 24296 89
all 24297
imp 24298 89
= 573 474
imp 24300 89
imp 24299 24301
imp 24302 89
imp 24303 89
all 24304
imp 24305 89
= 12994 122
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
imp 12671 24311
imp 3162 24312
imp 24313 89
imp 24306 24314
imp 24315 89
imp 24316 89
imp 24285 24317
imp 24318 89
imp 24319 89
imp 24284 24320
imp 24321 89
imp 12670 1518
= 64 474
imp 24324 89
imp 13028 24325
imp 24326 89
imp 24327 89
all 24328
imp 24329 89
imp 12671 12999
imp 3162 24331
imp 24332 89
imp 24330 24333
imp 24334 89
imp 24335 89
imp 24323 24336
imp 24337 89
imp 24338 89
imp 13014 24339
imp 24340 89
imp 24341 4133
imp 24322 24342
all 24343
all 24344
all 24345
imp 13380 3914
imp 1287 13399
all 24348
all 24349
imp 24350 1307
imp 24351 89
imp 24352 89
imp 382 24353
imp 24354 89
imp 24355 89
all 24356
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 24361 4071
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
= 3194 122
imp 24367 89
all 24368
imp 24369 89
imp 24370 89
imp 2938 24371
imp 13424 24372
imp 24373 89
imp 24366 24374
imp 24375 89
imp 24376 89
imp 4039 24377
imp 24378 89
imp 24379 89
imp 24347 24380
imp 24381 89
imp 13460 2932
imp 24383 89
imp 24384 89
all 24385
imp 24386 89
imp 2938 13430
imp 13424 24388
imp 24389 89
imp 24387 24390
imp 24391 89
imp 24392 89
imp 2930 24393
imp 24394 89
imp 24395 89
imp 13445 24396
imp 24397 89
imp 24398 4133
imp 24382 24399
all 24400
all 24401
all 24402
all 24403
spec 4140 122 10794
spec 24404 17 24405
spec 24346 5 24406
spec 24283 1 24407
spec 4136 0 24408
spec 24239 17 24409
mp 3979 24410 10794
intro 21114
mp 24172 10794 24412
mp 24173 10794 24412
imp 386 542
all 24415
all 24416
imp 24417 634
imp 24418 89
imp 24419 89
imp 382 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
imp 24425 89
all 24426
imp 24427 89
= 22197 17
imp 24429 89
imp 24428 24430
imp 24431 89
spec 24192 51 10794
spec 645 122 10794
mp 24428 10794 24434
spec 56 17 10794
mp 24429 24435 24436
intro 24437
mp 24432 24433 24438
intro 24439
mp 24194 10794 24440
intro 10794
intro 24442
mp 24196 24441 24443
intro 24444
mp 24199 24414 24445
intro 24446
mp 24202 24413 24447
intro 24448
mp 24205 24411 24449
mp 1518 10794 24450
intro 24451
gen 24452
mp 4144 10794 24453
intro 24454
dne 24455
intro 24456
gen 24457
intro 24458
gen 24459
gen 24460
mp 4150 24171 24461
intro 24462
imp 4037 89
= 25 137
imp 24465 89
all 24466
imp 24467 89
= 8 250
imp 24469 89
all 24470
imp 24471 89
= 137 1
imp 24472 24473
imp 16321 24474
spec 224 122 10794
spec 24475 5 24476
imp 4069 19341
all 24478
imp 24479 1324
imp 1324 24479
imp 24481 89
imp 24480 24482
imp 4111 2931
all 24484
imp 12885 2891
all 24486
imp 24255 14704
all 24488
= 3908 122
imp 24490 89
all 24491
imp 24492 89
imp 24489 24493
imp 24493 24489
imp 24495 89
imp 24494 24496
imp 24497 89
imp 12898 24498
imp 24487 24499
imp 2902 24500
imp 2178 24501
imp 13028 24324
all 24503
imp 2316 12974
all 24505
all 24506
= 411 2230
imp 24508 89
all 24509
imp 24510 89
+ 2235 122
= 17 24512
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
imp 24511 24517
imp 24518 89
imp 24519 89
imp 24507 24520
imp 24521 89
imp 24522 89
imp 382 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
imp 24531 3611
all 24532
= 4033 17
imp 24534 89
all 24535
imp 24536 89
imp 24533 24537
imp 24537 24533
imp 24539 89
imp 24538 24540
imp 24541 89
imp 12999 24542
imp 24504 24543
imp 12671 24544
imp 3162 24545
all 24546
imp 13460 1275
all 24548
imp 2264 13399
all 24550
all 24551
imp 24552 3230
imp 24553 89
imp 24554 89
imp 382 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
imp 24563 848
all 24564
= 1987 17
imp 24566 89
all 24567
imp 24568 89
imp 24565 24569
imp 24569 24565
imp 24571 89
imp 24570 24572
imp 24573 89
imp 13430 24574
imp 24549 24575
imp 1229 24576
imp 13424 24577
all 24578
all 24579
imp 3517 1275
all 24581
imp 1287 3503
all 24583
all 24584
imp 24585 1307
imp 24586 89
imp 24587 89
imp 382 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
imp 24595 89
imp 24596 848
all 24597
imp 24598 1324
imp 1324 24598
imp 24600 89
imp 24599 24601
imp 24602 89
imp 13621 24603
imp 24582 24604
imp 1229 24605
imp 3487 24606
all 24607
all 24608
all 24609
spec 1337 250 10794
spec 24610 122 24611
spec 24580 137 24612
spec 24547 5 24613
spec 24502 1 24614
imp 10902 89
= 7 474
imp 24617 89
all 24618
imp 24619 89
imp 24616 24620
spec 246 250 10794
spec 24621 51 24622
mp 24464 24623 10794
mp 4080 24615 24624
mp 2938 24625 10794
imp 12885 2892
imp 24627 89
imp 24628 89
all 24629
imp 24630 89
imp 24631 24138
imp 24632 89
imp 24633 89
imp 2866 24634
imp 24635 89
imp 24636 89
imp 12853 24637
imp 24638 89
imp 24639 24487
imp 24341 24504
all 24641
imp 13460 3963
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
imp 1229 13430
imp 13424 24648
imp 24649 89
imp 24647 24650
imp 24651 89
imp 24652 89
imp 3962 24653
imp 24654 89
imp 24655 89
imp 13445 24656
imp 24657 89
imp 24658 24549
all 24659
all 24660
spec 3984 250 10794
spec 24661 137 24662
spec 24642 5 24663
spec 24640 1 24664
mp 4132 24665 10794
mp 24485 24626 24666
imp 24639 24137
imp 24341 24332
all 24669
imp 24658 24649
all 24671
all 24672
spec 3989 250 10794
spec 24673 137 24674
spec 24670 5 24675
spec 24668 1 24676
mp 4132 24677 10794
mp 4080 24678 24624
mp 2938 24679 10794
mp 4121 24667 24680
mp 24480 10794 10794
intro 24682
intro 24683
mp 24483 24681 24684
intro 24685
dne 24686
imp 24255 2892
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 24692 24138
imp 24693 89
imp 24694 89
imp 24241 24695
imp 24696 89
imp 24697 89
imp 24240 24698
imp 24699 89
imp 24700 24489
imp 13028 3611
all 24702
imp 24341 24703
all 24704
imp 13460 848
all 24706
imp 24658 24707
all 24708
all 24709
spec 3996 250 10794
spec 24710 137 24711
spec 24705 122 24712
spec 24701 17 24713
mp 4096 24714 10794
mp 24479 24687 24715
mp 1324 24477 24716
imp 4111 19341
all 24718
imp 24719 24468
imp 24468 24719
imp 24721 89
imp 24720 24722
imp 4069 4070
all 24724
imp 24255 2891
all 24726
imp 12885 14704
all 24728
= 123 250
imp 24730 89
all 24731
imp 24732 89
imp 24729 24733
imp 24733 24729
imp 24735 89
imp 24734 24736
imp 24737 89
imp 12898 24738
imp 24727 24739
imp 2902 24740
imp 2178 24741
imp 24299 3611
all 24743
imp 24744 1324
imp 1324 24744
imp 24746 89
imp 24745 24747
imp 24748 89
imp 12999 24749
imp 24504 24750
imp 12671 24751
imp 3162 24752
all 24753
imp 2348 13399
all 24755
all 24756
imp 24757 22817
imp 24758 89
imp 24759 89
imp 382 24760
imp 24761 89
imp 24762 89
all 24763
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
imp 24768 848
all 24769
= 3908 17
imp 24771 89
all 24772
imp 24773 89
imp 24770 24774
imp 24774 24770
imp 24776 89
imp 24775 24777
imp 24778 89
imp 13430 24779
imp 24549 24780
imp 1229 24781
imp 13424 24782
all 24783
all 24784
spec 24610 5 24611
spec 24785 137 24786
spec 24754 122 24787
spec 24742 17 24788
mp 4080 24789 24624
mp 2938 24790 10794
imp 24700 24727
spec 24642 122 24663
spec 24792 17 24793
mp 4096 24794 10794
mp 24725 24791 24795
imp 24700 24137
spec 24670 122 24675
spec 24797 17 24798
mp 4096 24799 10794
mp 4080 24800 24624
mp 2938 24801 10794
mp 4085 24796 24802
mp 24720 10794 10794
intro 24804
intro 24805
mp 24723 24803 24806
intro 24807
dne 24808
imp 24639 24729
spec 24705 5 24712
spec 24810 1 24811
mp 4132 24812 10794
mp 24719 24809 24813
mp 24468 24717 24814
mp 4133 10794 24815
intro 24816
imp 4111 4006
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 4012 4121
imp 4080 24823
imp 24824 89
imp 24822 24825
imp 24826 89
imp 24827 89
imp 4004 24828
imp 24829 89
imp 24830 89
imp 4097 24831
imp 24832 89
imp 4003 1228
imp 12885 4006
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 4012 12898
imp 2178 24840
imp 24841 89
imp 24839 24842
imp 24843 89
imp 24844 89
imp 24834 24845
imp 24846 89
imp 24847 89
imp 12853 24848
imp 24849 89
imp 24850 1228
imp 13028 4006
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 4012 12999
imp 3162 24857
imp 24858 89
imp 24856 24859
imp 24860 89
imp 24861 89
imp 4004 24862
imp 24863 89
imp 24864 89
imp 13014 24865
imp 24866 89
imp 24867 1518
all 24868
spec 4026 250 10794
spec 24869 5 24870
spec 24851 1 24871
imp 201 1228
= 3930 5
imp 24874 89
imp 12885 24875
imp 24876 89
imp 24877 89
all 24878
imp 24879 89
imp 16089 89
imp 202 24881
imp 2178 24882
imp 24883 89
imp 24880 24884
imp 24885 89
imp 24886 89
imp 24873 24887
imp 24888 89
imp 24889 89
imp 12853 24890
imp 24891 89
subst 24892 137 0 10794 10794
mp 24833 24872 24893
refl 5
law 24895
subst 1695 5 0 24894 24896
imp 4003 3914
= 573 0
imp 24899 89
imp 4069 24900
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
imp 4012 4085
imp 4080 24906
imp 24907 89
imp 24905 24908
imp 24909 89
imp 24910 89
imp 24898 24911
imp 24912 89
imp 24913 89
imp 4038 24914
imp 24915 89
imp 4003 2929
imp 24255 4006
imp 24918 89
imp 24919 89
all 24920
imp 24921 89
imp 24922 24842
imp 24923 89
imp 24924 89
imp 24917 24925
imp 24926 89
imp 24927 89
imp 24240 24928
imp 24929 89
imp 24930 2929
spec 24869 122 24870
spec 24931 17 24932
imp 201 2929
= 16153 5
imp 24935 89
imp 24255 24936
imp 24937 89
imp 24938 89
all 24939
imp 24940 89
= 4250 137
imp 24942 89
all 24943
imp 24944 89
imp 24945 89
imp 202 24946
imp 2178 24947
imp 24948 89
imp 24941 24949
imp 24950 89
imp 24951 89
imp 24934 24952
imp 24953 89
imp 24954 89
imp 24240 24955
imp 24956 89
subst 24957 137 0 10794 10794
mp 24916 24933 24958
subst 24473 0 5 24897 24959
mp 4133 10794 24960
intro 24961
mp 2938 24817 24962
intro 24963
dne 24964
mp 4133 10794 24965
intro 24966
imp 24639 12853
imp 24341 13014
all 24969
imp 24658 13445
all 24971
all 24972
spec 4031 250 10794
spec 24973 137 24974
spec 24970 5 24975
spec 24968 1 24976
mp 4132 24977 10794
mp 4037 24978 10794
subst 1695 5 0 24979 24896
imp 24700 24240
spec 24970 122 24975
spec 24981 17 24982
mp 4096 24983 10794
mp 4037 24984 10794
subst 24473 0 5 24980 24985
mp 4133 10794 24986
intro 24987
mp 24464 24967 24988
intro 24989
dne 24990
intro 24991
intro 24992
gen 24993
gen 24994
gen 24995
gen 24996
gen 24997
gen 24998
mp 4141 24463 24999
intro 25000
mp 2863 10794 10794
intro 25002
mp 3970 10794 10794
intro 25004
intro 25005
mp 3972 10794 25006
intro 25007
dne 25008
mp 3970 25003 25009
intro 25010
mp 3968 10794 10794
intro 25012
intro 25013
mp 3972 10794 25014
intro 25015
dne 25016
mp 3968 25011 25017
intro 25018
mp 3973 10794 10794
intro 25020
intro 25021
mp 3975 10794 25022
intro 25023
dne 25024
mp 3973 25019 25025
intro 25026
mp 3962 10794 10794
intro 25028
intro 25029
mp 3975 10794 25030
intro 25031
dne 25032
mp 3962 25027 25033
intro 25034
mp 3976 10794 10794
intro 25036
intro 25037
mp 3978 10794 25038
intro 25039
dne 25040
mp 3976 25035 25041
intro 25042
mp 2928 10794 10794
intro 25044
intro 25045
mp 3978 10794 25046
intro 25047
dne 25048
mp 2928 25043 25049
intro 25050
mp 3979 25051 10794
intro 25052
intro 25053
gen 25054
gen 25055
gen 25056
gen 25057
mp 4032 25001 25058
intro 25059
mp 4003 10794 21114
intro 25061
mp 4014 10794 10794
intro 25063
intro 25064
mp 4016 10794 25065
intro 25066
dne 25067
mp 4014 25062 25068
intro 25069
mp 4011 10794 10794
intro 25071
intro 25072
mp 4016 10794 25073
intro 25074
dne 25075
mp 4011 25070 25076
intro 25077
mp 4017 10794 10794
intro 25079
intro 25080
mp 4019 10794 25081
intro 25082
dne 25083
mp 4017 25078 25084
intro 25085
mp 4004 10794 10794
intro 25087
intro 25088
mp 4019 10794 25089
intro 25090
dne 25091
mp 4004 25086 25092
intro 25093
mp 4020 10794 10794
intro 25095
intro 25096
mp 4022 10794 25097
intro 25098
dne 25099
mp 4020 25094 25100
intro 25101
mp 4002 10794 10794
intro 25103
intro 25104
mp 4022 10794 25105
intro 25106
dne 25107
mp 4002 25102 25108
intro 25109
mp 4023 25110 10794
intro 25111
gen 25112
gen 25113
gen 25114
mp 4027 25060 25115
intro 25116
spec 846 5 10794
imp 3929 3931
imp 4096 25119
= 3930 387
imp 25121 89
imp 24255 25122
imp 25123 89
imp 25124 89
all 25125
imp 25126 89
imp 2902 24881
imp 2178 25128
imp 25129 89
imp 25127 25130
imp 25131 89
imp 25132 89
imp 24241 25133
imp 25134 89
imp 25135 89
imp 24240 25136
imp 25137 89
imp 4069 2931
imp 25138 25139
all 25140
imp 12670 1228
= 3930 474
imp 25143 89
imp 12988 25144
imp 25145 89
imp 25146 89
all 25147
imp 25148 89
imp 12671 16041
imp 3162 25150
imp 25151 89
imp 25149 25152
imp 25153 89
imp 25154 89
imp 25142 25155
imp 25156 89
imp 25157 89
imp 12958 25158
imp 25159 89
imp 12927 2891
imp 25160 25161
all 25162
all 25163
imp 13413 3932
imp 25165 89
imp 25166 89
all 25167
imp 25168 89
= 3194 17
imp 25170 89
all 25171
imp 25172 89
imp 25173 89
imp 3938 25174
imp 13424 25175
imp 25176 89
imp 25169 25177
imp 25178 89
imp 25179 89
imp 3915 25180
imp 25181 89
imp 25182 89
imp 13381 25183
imp 25184 89
imp 13028 1275
imp 25185 25186
all 25187
all 25188
all 25189
spec 3960 137 10794
spec 25190 122 25191
spec 25164 17 25192
spec 25141 5 25193
spec 25120 1 25194
mp 3954 25195 10794
mp 1219 25196 10794
mp 1275 25118 25197
intro 25198
intro 25199
gen 25200
intro 25201
gen 25202
gen 25203
gen 25204
gen 25205
mp 3997 25117 25206
intro 25207
mp 2901 10794 10794
mp 1229 25209 10794
intro 25210
mp 3970 25211 25009
intro 25212
mp 3968 25213 25017
intro 25214
mp 3973 25215 25025
intro 25216
mp 3962 25217 25033
intro 25218
mp 3976 25219 25041
intro 25220
mp 2928 25221 25049
intro 25222
mp 3979 25223 10794
intro 25224
intro 25225
intro 25226
gen 25227
gen 25228
gen 25229
gen 25230
mp 3990 25208 25231
intro 25232
intro 25197
gen 25234
intro 25235
gen 25236
gen 25237
gen 25238
gen 25239
mp 3985 25233 25240
intro 25241
= 15980 137
imp 3918 1194
imp 25244 89
imp 25245 89
imp 382 25246
imp 25247 89
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
all 25252
imp 25253 89
= 249 1293
imp 25255 89
all 25256
imp 25257 89
+ 1298 137
= 17 25259
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
imp 25258 25264
imp 25265 89
imp 25266 89
imp 4058 25267
imp 25268 89
imp 25269 89
imp 382 25270
imp 25271 89
imp 25272 89
all 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
imp 4069 114
imp 25278 25279
imp 24244 2383
imp 25281 89
imp 25282 89
imp 382 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
imp 24255 114
imp 25291 25292
all 25293
spec 22719 122 22720
spec 25294 1 25295
spec 25280 5 25296
mp 3929 25297 10794
mp 25254 25298 10794
subst 4070 1 5 25299 10794
intro 25300
mp 3931 10794 10794
intro 25302
intro 25303
mp 3933 10794 25304
intro 25305
dne 25306
mp 3931 25301 25307
intro 25308
intro 22388
intro 25310
mp 3933 10794 25311
intro 25312
dne 25313
mp 3929 25309 25314
intro 25315
mp 3934 25316 10794
mp 25243 10794 25317
intro 25318
gen 25319
mp 3936 10794 25320
intro 25321
dne 25322
intro 25323
mp 3945 10794 10794
intro 25325
intro 25326
mp 3947 10794 25327
intro 25328
dne 25329
mp 3945 25324 25330
intro 25331
mp 3937 10794 10794
intro 25333
intro 25334
mp 3947 10794 25335
intro 25336
dne 25337
mp 3937 25332 25338
intro 25339
mp 3948 10794 10794
intro 25341
intro 25342
mp 3950 10794 25343
intro 25344
dne 25345
mp 3948 25340 25346
intro 25347
mp 3915 10794 10794
intro 25349
intro 25350
mp 3950 10794 25351
intro 25352
dne 25353
mp 3915 25348 25354
intro 25355
mp 3951 10794 10794
intro 25357
intro 25358
mp 3953 10794 25359
intro 25360
dne 25361
mp 3951 25356 25362
intro 25363
mp 3913 10794 10794
intro 25365
intro 25366
mp 3953 10794 25367
intro 25368
dne 25369
mp 3913 25364 25370
intro 25371
mp 3954 25372 10794
intro 25373
intro 25374
gen 25375
gen 25376
gen 25377
gen 25378
gen 25379
mp 3961 25242 25380
intro 25381
intro 24443
intro 25383
intro 25384
intro 25385
intro 25386
mp 3907 25382 25387
intro 25388
gen 25383
gen 25390
gen 25391
mp 3900 25389 25392
intro 25393
= 2634 2689
imp 25395 89
all 25396
imp 25397 89
= 2679 3595
imp 25399 89
all 25400
imp 25401 89
imp 3607 19818
imp 1497 25403
imp 6582 25404
all 25405
* 1967 2553
s 25407
= 2196 25408
imp 25409 89
all 25410
imp 25411 89
* 1 25408
+ 25413 1951
= 1737 25414
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
imp 25412 25419
imp 25420 89
= 16534 2774
imp 25422 89
all 25423
imp 25424 89
+ 2779 16532
= 17 25426
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
imp 25425 25431
imp 25432 89
imp 25433 89
imp 25421 25434
imp 25435 89
imp 25436 89
all 25437
imp 25438 89
imp 25439 89
all 25440
imp 25441 89
= 2320 5483
imp 25443 89
all 25444
imp 25445 89
+ 5488 250
= 17 25447
imp 25448 89
all 25449
imp 25450 89
imp 25451 89
imp 25446 25452
imp 25453 89
imp 25454 89
imp 5481 25455
imp 25456 89
imp 25457 89
imp 382 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
imp 25463 89
all 25464
imp 25465 89
imp 525 2364
all 25467
all 25468
imp 25469 561
imp 25470 89
imp 25471 89
imp 382 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
all 25478
imp 25479 89
imp 5166 11185
imp 25480 25481
imp 25466 25482
imp 25442 25483
imp 25406 25484
imp 25402 25485
imp 6015 25486
imp 25398 25487
imp 5433 25488
imp 5429 25489
= 2533 3595
imp 25491 89
all 25492
imp 25493 89
= 2634 3396
imp 25495 89
all 25496
imp 25497 89
imp 11115 20075
imp 1497 25499
imp 7029 25500
all 25501
* 2190 1737
s 25503
= 2196 25504
imp 25505 89
all 25506
imp 25507 89
* 1 25504
+ 25509 1951
= 1933 25510
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
imp 25508 25515
imp 25516 89
= 1932 5483
imp 25518 89
all 25519
imp 25520 89
+ 5488 1930
= 17 25522
imp 25523 89
all 25524
imp 25525 89
imp 25526 89
imp 25521 25527
imp 25528 89
imp 25529 89
imp 25517 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
= 249 5955
imp 25539 89
all 25540
imp 25541 89
+ 5960 137
= 17 25543
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
imp 25542 25548
imp 25549 89
imp 25550 89
imp 5953 25551
imp 25552 89
imp 25553 89
imp 382 25554
imp 25555 89
imp 25556 89
all 25557
imp 25558 89
imp 25559 89
all 25560
imp 25561 89
imp 5632 11283
imp 2813 25563
imp 25562 25564
imp 25538 25565
imp 25502 25566
imp 25498 25567
imp 6468 25568
imp 25494 25569
imp 5905 25570
imp 5901 25571
all 25572
= 5293 3396
imp 25574 89
all 25575
imp 25576 89
= 2533 4466
imp 25578 89
all 25579
imp 25580 89
imp 11216 20337
imp 1497 25582
imp 7462 25583
all 25584
= 2196 1935
imp 25586 89
all 25587
imp 25588 89
+ 1941 1951
= 1940 25590
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 25589 25595
imp 25596 89
+ 996 250
* 25598 25598
+ 25599 996
+ 1244 25600
* 25601 25601
+ 25602 1244
+ 1915 25603
* 25604 25604
+ 25605 1915
+ 1911 25606
* 25607 25607
+ 25608 1911
+ 1966 25609
* 25610 25610
+ 25611 1966
s 25612
+ 25613 1
= 25614 5955
imp 25615 89
all 25616
imp 25617 89
+ 5960 25612
= 17 25619
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
imp 25618 25624
imp 25625 89
imp 25626 89
imp 25597 25627
imp 25628 89
imp 25629 89
all 25630
imp 25631 89
imp 25632 89
all 25633
imp 25634 89
= 249 6408
imp 25636 89
all 25637
imp 25638 89
+ 6413 137
= 17 25640
imp 25641 89
all 25642
imp 25643 89
imp 25644 89
imp 25639 25645
imp 25646 89
imp 25647 89
imp 6406 25648
imp 25649 89
imp 25650 89
imp 382 25651
imp 25652 89
imp 25653 89
all 25654
imp 25655 89
imp 25656 89
all 25657
imp 25658 89
imp 6105 11379
imp 2813 25660
imp 25659 25661
imp 25635 25662
imp 25585 25663
imp 25581 25664
imp 6918 25665
imp 25577 25666
imp 6358 25667
imp 6354 25668
all 25669
all 25670
= 5765 4466
imp 25672 89
all 25673
imp 25674 89
= 5293 2475
imp 25676 89
all 25677
imp 25678 89
= 8 1872
imp 25680 89
all 25681
imp 25682 89
imp 11315 20598
imp 1497 25684
imp 25683 25685
all 25686
* 2689 1940
s 25688
= 2196 25689
imp 25690 89
all 25691
imp 25692 89
* 1 25689
+ 25694 1951
= 2474 25695
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
imp 25693 25700
imp 25701 89
+ 1915 2727
* 25703 25703
+ 25704 1915
+ 1911 25705
* 25706 25706
+ 25707 1911
+ 1966 25708
* 25709 25709
+ 25710 1966
+ 1913 25711
* 25712 25712
+ 25713 1913
s 25714
+ 25715 1
= 25716 6408
imp 25717 89
all 25718
imp 25719 89
+ 6413 25714
= 17 25721
imp 25722 89
all 25723
imp 25724 89
imp 25725 89
imp 25720 25726
imp 25727 89
imp 25728 89
imp 25702 25729
imp 25730 89
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
all 25735
imp 25736 89
= 249 6858
imp 25738 89
all 25739
imp 25740 89
+ 6863 137
= 17 25742
imp 25743 89
all 25744
imp 25745 89
imp 25746 89
imp 25741 25747
imp 25748 89
imp 25749 89
imp 6856 25750
imp 25751 89
imp 25752 89
imp 382 25753
imp 25754 89
imp 25755 89
all 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
imp 6555 11473
imp 2813 25762
imp 25761 25763
imp 25737 25764
imp 25687 25765
imp 25679 25766
imp 7356 25767
imp 25675 25768
imp 6808 25769
imp 6804 25770
all 25771
all 25772
all 25773
= 4669 2475
imp 25775 89
all 25776
imp 25777 89
= 440 1913
imp 25779 89
all 25780
imp 25781 89
= 5765 1910
imp 25783 89
all 25784
imp 25785 89
imp 11412 20760
imp 1497 25787
imp 10926 25788
all 25789
* 3595 2474
s 25791
= 2196 25792
imp 25793 89
all 25794
imp 25795 89
* 1 25792
+ 25797 1951
= 1909 25798
imp 25799 89
all 25800
imp 25801 89
imp 25802 89
imp 25796 25803
imp 25804 89
+ 1966 2730
* 25806 25806
+ 25807 1966
+ 1913 25808
* 25809 25809
+ 25810 1913
+ 1872 25811
* 25812 25812
+ 25813 1872
s 25814
+ 25815 1
= 25816 6858
imp 25817 89
all 25818
imp 25819 89
+ 6863 25814
= 17 25821
imp 25822 89
all 25823
imp 25824 89
imp 25825 89
imp 25820 25826
imp 25827 89
imp 25828 89
imp 25805 25829
imp 25830 89
imp 25831 89
all 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
= 249 4687
imp 25838 89
all 25839
imp 25840 89
+ 4692 137
= 17 25842
imp 25843 89
all 25844
imp 25845 89
imp 25846 89
imp 25841 25847
imp 25848 89
imp 25849 89
imp 4685 25850
imp 25851 89
imp 25852 89
imp 382 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
imp 25858 89
all 25859
imp 25860 89
= 2533 1966
imp 25862 89
all 25863
imp 25864 89
imp 7002 25865
imp 2813 25866
imp 25861 25867
imp 25837 25868
imp 25790 25869
imp 25786 25870
imp 25782 25871
imp 25778 25872
imp 7256 25873
imp 7252 25874
all 25875
all 25876
all 25877
all 25878
= 4965 1910
imp 25880 89
all 25881
imp 25882 89
= 4669 5708
imp 25884 89
all 25885
imp 25886 89
imp 11507 10930
imp 1497 25888
imp 10946 25889
all 25890
* 3396 1909
s 25892
= 2196 25893
imp 25894 89
all 25895
imp 25896 89
* 1 25893
+ 25898 1951
= 4818 25899
imp 25900 89
all 25901
imp 25902 89
imp 25903 89
imp 25897 25904
imp 25905 89
+ 1872 2733
* 25907 25907
+ 25908 1872
+ 2553 25909
* 25910 25910
+ 25911 2553
s 25912
+ 25913 1
= 25914 4687
imp 25915 89
all 25916
imp 25917 89
+ 4692 25912
= 17 25919
imp 25920 89
all 25921
imp 25922 89
imp 25923 89
imp 25918 25924
imp 25925 89
imp 25926 89
imp 25906 25927
imp 25928 89
imp 25929 89
all 25930
imp 25931 89
imp 25932 89
all 25933
imp 25934 89
= 249 4983
imp 25936 89
all 25937
imp 25938 89
+ 4988 137
= 17 25940
imp 25941 89
all 25942
imp 25943 89
imp 25944 89
imp 25939 25945
imp 25946 89
imp 25947 89
imp 4981 25948
imp 25949 89
imp 25950 89
imp 382 25951
imp 25952 89
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
all 25957
imp 25958 89
= 5293 1913
imp 25960 89
all 25961
imp 25962 89
imp 7435 25963
imp 2813 25964
imp 25959 25965
imp 25935 25966
imp 25891 25967
imp 25887 25968
imp 4668 25969
imp 25883 25970
imp 7690 25971
imp 7686 25972
all 25973
all 25974
all 25975
all 25976
all 25977
= 5438 5708
imp 25979 89
all 25980
imp 25981 89
= 4965 6162
imp 25983 89
all 25984
imp 25985 89
imp 11600 2701
imp 1497 25987
imp 11036 25988
all 25989
* 4466 4818
s 25991
= 2196 25992
imp 25993 89
all 25994
imp 25995 89
* 1 25992
+ 25997 1951
= 2265 25998
imp 25999 89
all 26000
imp 26001 89
imp 26002 89
imp 25996 26003
imp 26004 89
+ 1737 2736
* 26006 26006
+ 26007 1737
s 26008
+ 26009 1
= 26010 4983
imp 26011 89
all 26012
imp 26013 89
+ 4988 26008
= 17 26015
imp 26016 89
all 26017
imp 26018 89
imp 26019 89
imp 26014 26020
imp 26021 89
imp 26022 89
imp 26005 26023
imp 26024 89
imp 26025 89
all 26026
imp 26027 89
imp 26028 89
all 26029
imp 26030 89
= 2189 1872
imp 26032 89
all 26033
imp 26034 89
imp 7862 26035
imp 2813 26036
imp 11085 26037
imp 26031 26038
imp 25990 26039
imp 25986 26040
imp 4964 26041
imp 25982 26042
imp 8113 26043
imp 8109 26044
all 26045
all 26046
all 26047
all 26048
all 26049
all 26050
= 5910 6162
imp 26052 89
all 26053
imp 26054 89
= 5438 4573
imp 26056 89
all 26057
imp 26058 89
imp 11685 3607
imp 1497 26060
imp 11111 26061
all 26062
* 2475 2265
s 26064
= 2196 26065
imp 26066 89
all 26067
imp 26068 89
* 1 26065
+ 26070 1951
= 4572 26071
imp 26072 89
all 26073
imp 26074 89
imp 26075 89
imp 26069 26076
imp 26077 89
imp 26078 11053
imp 26079 89
imp 26080 89
all 26081
imp 26082 89
imp 26083 89
all 26084
imp 26085 89
imp 11181 11723
imp 26086 26087
imp 26063 26088
imp 26059 26089
imp 5437 26090
imp 26055 26091
imp 8537 26092
imp 8533 26093
all 26094
all 26095
all 26096
all 26097
all 26098
all 26099
all 26100
= 6363 4573
imp 26102 89
all 26103
imp 26104 89
imp 11212 11792
all 26106
* 1910 4572
s 26108
= 2196 26109
imp 26110 89
all 26111
imp 26112 89
* 1 26109
+ 26114 1951
= 2584 26115
imp 26116 89
all 26117
imp 26118 89
imp 26119 89
imp 26113 26120
imp 26121 89
imp 26122 2757
imp 26123 89
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 11279 11819
imp 26130 26131
imp 26107 26132
imp 11786 26133
imp 2687 26134
imp 26105 26135
imp 8938 26136
imp 11778 26137
all 26138
all 26139
all 26140
all 26141
all 26142
all 26143
all 26144
all 26145
= 7261 9298
imp 26147 89
all 26148
imp 26149 89
+ 9303 1909
= 4572 26151
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
imp 26150 26156
imp 26157 89
imp 8746 9315
imp 26159 89
imp 26160 89
all 26161
imp 26162 89
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
imp 26158 26167
imp 26168 89
imp 26169 89
imp 9296 26170
imp 26171 89
imp 26172 89
imp 11864 26173
imp 26174 89
imp 26175 89
imp 11852 26176
imp 26177 89
imp 26178 11944
all 26179
all 26180
all 26181
all 26182
all 26183
all 26184
all 26185
all 26186
all 26187
= 4572 1730
imp 26189 9593
imp 26190 89
imp 26191 89
all 26192
imp 26193 89
imp 26194 89
all 26195
imp 26196 89
= 8118 11972
imp 26198 89
all 26199
imp 26200 89
+ 11977 2265
= 2584 26202
imp 26203 89
all 26204
imp 26205 89
imp 26206 89
imp 26201 26207
imp 26208 89
imp 26209 12051
imp 26210 89
imp 26211 89
imp 26197 26212
imp 26213 89
imp 26214 12104
all 26215
all 26216
all 26217
all 26218
all 26219
all 26220
all 26221
all 26222
all 26223
all 26224
* 51 2584
s 26226
= 2533 26227
imp 26228 89
all 26229
imp 26230 89
* 1 26227
+ 26232 1911
= 4471 26233
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
imp 26231 26238
imp 26239 89
* 271 5241
s 26241
= 179 26242
imp 26243 89
all 26244
imp 26245 89
* 1 26242
+ 26247 17
= 5713 26248
imp 26249 89
all 26250
imp 26251 89
imp 26252 89
imp 26246 26253
imp 26254 89
* 1590 5241
s 26256
= 7 26257
imp 26258 89
all 26259
imp 26260 89
* 1 26257
+ 26262 5
= 5713 26263
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
imp 26261 26268
imp 26269 89
imp 26270 10026
imp 26255 26271
imp 9984 26272
all 26273
all 26274
all 26275
* 5815 2584
s 26277
= 2634 26278
imp 26279 89
all 26280
imp 26281 89
* 1 26278
+ 26283 1915
= 4471 26284
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
imp 26282 26289
imp 26290 89
imp 26291 12182
imp 26292 89
imp 26293 89
imp 26276 26294
imp 26295 89
imp 26296 89
imp 26240 26297
imp 26298 89
imp 26299 89
imp 12131 26300
imp 26301 89
* 2532 2480
s 26303
= 2196 26304
imp 26305 89
all 26306
imp 26307 89
* 1 26304
+ 26309 1951
= 5241 26310
imp 26311 89
all 26312
imp 26313 89
imp 26314 89
imp 26308 26315
imp 26316 89
imp 26317 2757
imp 26318 89
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
imp 26325 12227
imp 12209 26326
imp 12201 26327
imp 2687 26328
imp 12197 26329
imp 10075 26330
imp 26302 26331
all 26332
all 26333
all 26334
all 26335
all 26336
all 26337
all 26338
all 26339
all 26340
all 26341
all 26342
= 2480 2541
imp 26344 89
all 26345
imp 26346 89
imp 26347 89
imp 2539 26348
imp 26349 89
= 6167 2561
imp 26351 89
all 26352
imp 26353 89
imp 26354 89
imp 2559 26355
imp 26356 89
= 6167 2576
imp 26358 89
all 26359
imp 26360 89
imp 26361 89
imp 2574 26362
imp 26363 89
imp 26364 10381
imp 26357 26365
imp 12265 26366
all 26367
all 26368
all 26369
= 2480 12279
imp 26371 89
all 26372
imp 26373 89
imp 26374 89
imp 12277 26375
imp 26376 89
imp 26377 12295
imp 26378 89
imp 26379 89
imp 26370 26380
imp 26381 89
imp 26382 89
imp 26350 26383
imp 26384 89
imp 26385 89
imp 12261 26386
imp 26387 89
= 5713 2717
imp 26389 89
all 26390
imp 26391 89
imp 26392 89
imp 2715 26393
imp 26394 89
imp 26395 2757
imp 26396 89
imp 26397 89
all 26398
imp 26399 89
imp 26400 89
all 26401
imp 26402 89
imp 26403 12325
imp 12322 26404
imp 12314 26405
imp 2687 26406
imp 12310 26407
imp 10415 26408
imp 26388 26409
all 26410
all 26411
all 26412
all 26413
all 26414
all 26415
all 26416
all 26417
all 26418
all 26419
all 26420
all 26421
= 411 7065
imp 26423 89
all 26424
imp 26425 89
imp 26426 12408
all 26427
all 26428
all 26429
* 6718 1966
s 26431
= 2634 26432
imp 26433 89
all 26434
imp 26435 89
* 1 26432
+ 26437 1915
= 1913 26438
imp 26439 89
all 26440
imp 26441 89
imp 26442 89
imp 26436 26443
imp 26444 89
imp 26445 12425
imp 26446 89
imp 26447 89
imp 26430 26448
imp 26449 89
imp 26450 89
imp 2548 26451
imp 26452 89
imp 26453 89
imp 12364 26454
imp 26455 89
= 2679 6718
imp 26457 89
all 26458
imp 26459 89
imp 26460 12455
imp 10686 26461
imp 26456 26462
all 26463
all 26464
all 26465
all 26466
all 26467
all 26468
all 26469
all 26470
all 26471
all 26472
all 26473
all 26474
all 26475
imp 9253 12519
all 26477
all 26478
imp 26479 89
imp 2473 26480
imp 26481 89
imp 26482 89
all 26483
imp 26484 89
imp 26485 89
all 26486
imp 26487 89
s 10288
= 179 26489
imp 26490 89
all 26491
imp 26492 89
= 1894 10288
imp 26494 89
all 26495
imp 26496 89
imp 26497 1903
imp 26498 89
imp 26499 89
imp 1893 26500
imp 26501 89
imp 26502 2052
imp 26502 89
imp 26504 2101
imp 26505 89
imp 26503 26506
imp 26507 89
imp 317 26508
imp 26493 26509
all 26510
all 26511
imp 26512 89
imp 1871 26513
imp 26514 89
imp 26515 89
imp 1870 26516
imp 26517 89
imp 26518 89
all 26519
imp 26520 89
imp 26521 89
all 26522
imp 26523 89
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 2583 26530
imp 2568 26531
imp 2552 26532
all 26533
all 26534
all 26535
imp 9253 2150
all 26537
all 26538
imp 26539 89
imp 2650 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
imp 26545 89
all 26546
imp 26547 89
imp 26548 89
imp 2649 26549
imp 26550 89
imp 26551 89
imp 26536 26552
imp 26553 89
imp 26554 89
imp 2548 26555
imp 26556 89
imp 26557 89
imp 26488 26558
imp 26559 89
= 2688 7600
imp 26561 89
all 26562
imp 26563 89
imp 14956 2705
imp 1497 26565
imp 2697 26566
all 26567
imp 26568 12545
imp 26564 26569
imp 2687 26570
imp 2683 26571
imp 12537 26572
imp 26560 26573
all 26574
all 26575
all 26576
all 26577
all 26578
all 26579
all 26580
all 26581
all 26582
all 26583
all 26584
all 26585
all 26586
all 26587
v n43
* 5 26589
s 26590
+ 26591 1
= 26592 393
imp 26593 89
all 26594
imp 26595 89
+ 398 26590
= 137 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26596 26602
imp 26603 89
imp 317 26604
imp 1175 26605
all 26606
all 26607
imp 26608 1194
imp 26609 89
imp 26610 89
imp 382 26611
imp 26612 89
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
all 26617
imp 26618 89
imp 26619 1796
imp 26620 89
imp 26621 89
all 26622
imp 26623 89
imp 26624 89
all 26625
imp 26626 89
imp 317 26627
imp 2479 26628
all 26629
all 26630
imp 26631 89
imp 2473 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26640 2672
imp 26641 89
= 367 7499
imp 26643 89
all 26644
imp 26645 89
= 7 7499
imp 26647 89
all 26648
imp 26649 89
imp 26650 2821
imp 2813 26651
imp 2799 26652
imp 2765 26653
imp 2709 26654
imp 2693 26655
imp 2687 26656
imp 2683 26657
imp 26646 26658
imp 26642 26659
all 26660
all 26661
all 26662
all 26663
all 26664
all 26665
all 26666
all 26667
all 26668
all 26669
all 26670
all 26671
all 26672
all 26673
all 26674
spec 2847 2553 10794
spec 26675 1872 26676
spec 26588 1913 26677
spec 26476 1966 26678
spec 26422 1911 26679
spec 26343 1915 26680
spec 26225 1244 26681
spec 26188 996 26682
spec 26146 526 26683
spec 26101 474 26684
spec 26051 387 26685
spec 25978 250 26686
spec 25879 137 26687
spec 25774 122 26688
spec 25671 17 26689
spec 25573 5 26690
spec 25490 1 26691
intro 26692
intro 26693
intro 26694
intro 26695
intro 26696
intro 26697
intro 26698
gen 26699
gen 26700
gen 26701
gen 26702
gen 26703
gen 26704
gen 26705
gen 26706
gen 26707
gen 26708
gen 26709
gen 26710
gen 26711
gen 26712
gen 26713
gen 26714
gen 26715
mp 3894 25394 26716
intro 26717
= 7 3121
imp 26719 89
all 26720
imp 26721 89
+ 3126 5
= 250 26723
imp 26724 89
all 26725
imp 26726 89
imp 26727 89
imp 26722 26728
imp 26729 89
imp 2149 3138
imp 26731 89
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
all 26736
imp 26737 89
imp 26738 89
imp 26730 26739
imp 26740 89
imp 26741 89
imp 3119 26742
imp 26743 89
imp 26744 89
imp 3038 26745
imp 26746 89
imp 26747 89
imp 3023 26748
imp 26749 89
imp 3193 10881
imp 3170 26751
imp 2188 26752
imp 3166 26753
all 26754
all 26755
all 26756
all 26757
all 26758
all 26759
all 26760
all 26761
imp 3162 26762
imp 26750 26763
imp 1731 23333
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
= 179 23343
imp 26773 89
all 26774
imp 26775 89
+ 23348 17
= 387 26777
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
imp 26776 26782
imp 26783 89
= 7 23435
imp 26785 89
all 26786
imp 26787 89
+ 23440 5
= 387 26789
imp 26790 89
all 26791
imp 26792 89
imp 26793 89
imp 26788 26794
imp 26795 89
imp 2149 23452
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
imp 26796 26805
imp 26806 89
imp 26807 89
imp 23433 26808
imp 26809 89
imp 26810 89
imp 26784 26811
imp 26812 89
imp 26813 89
imp 26772 26814
imp 26815 89
imp 17877 2301
imp 26817 89
imp 26818 89
imp 382 26819
imp 26820 89
imp 26821 89
all 26822
imp 26823 89
imp 26824 89
all 26825
imp 26826 89
imp 2316 5648
all 26828
all 26829
imp 26830 2333
imp 26831 89
imp 26832 89
imp 382 26833
imp 26834 89
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
all 26839
imp 26840 89
imp 26841 2439
imp 26827 26842
all 26843
all 26844
all 26845
all 26846
imp 26847 89
imp 2260 26848
imp 26849 89
imp 26850 89
imp 2256 26851
imp 26852 89
imp 23503 26853
imp 23480 26854
imp 2188 26855
imp 23476 26856
all 26857
all 26858
all 26859
all 26860
all 26861
all 26862
all 26863
all 26864
imp 13424 26865
imp 26816 26866
all 26867
imp 1731 3338
imp 26869 89
imp 26870 89
all 26871
imp 26872 89
imp 26873 89
all 26874
imp 26875 89
= 474 1825
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
imp 1823 26881
imp 26882 89
= 1244 1844
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
imp 1842 26888
imp 26889 89
= 1244 1859
imp 26891 89
all 26892
imp 26893 89
imp 26894 89
imp 1857 26895
imp 26896 89
imp 26897 3437
imp 26890 26898
imp 3365 26899
all 26900
all 26901
all 26902
* 2179 122
s 26904
= 7 26905
imp 26906 89
all 26907
imp 26908 89
* 1 26905
+ 26910 5
= 474 26911
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
imp 26909 26916
imp 26917 89
imp 2149 3463
imp 26919 89
imp 26920 89
all 26921
imp 26922 89
imp 26923 89
all 26924
imp 26925 89
imp 26926 89
imp 26918 26927
imp 26928 89
imp 26929 89
imp 26903 26930
imp 26931 89
imp 26932 89
imp 26883 26933
imp 26934 89
imp 26935 89
imp 26876 26936
imp 26937 89
= 1737 2204
imp 26939 89
all 26940
imp 26941 89
imp 26942 89
imp 2202 26943
imp 26944 89
imp 26945 2244
imp 26946 89
imp 26947 89
all 26948
imp 26949 89
imp 26950 89
all 26951
imp 26952 89
imp 23877 2301
imp 26954 89
imp 26955 89
imp 382 26956
imp 26957 89
imp 26958 89
all 26959
imp 26960 89
imp 26961 89
all 26962
imp 26963 89
imp 2316 4487
all 26965
all 26966
imp 26967 2333
imp 26968 89
imp 26969 89
imp 382 26970
imp 26971 89
imp 26972 89
all 26973
imp 26974 89
imp 26975 89
all 26976
imp 26977 89
imp 26978 2439
imp 26964 26979
all 26980
all 26981
all 26982
all 26983
imp 26984 89
imp 2260 26985
imp 26986 89
imp 26987 89
imp 2256 26988
imp 26989 89
imp 26953 26990
imp 3599 26991
imp 2188 26992
imp 3590 26993
all 26994
all 26995
all 26996
all 26997
all 26998
all 26999
all 27000
all 27001
imp 3487 27002
imp 26938 27003
all 27004
all 27005
imp 1731 19395
imp 27007 89
imp 27008 89
all 27009
imp 27010 89
imp 27011 89
all 27012
imp 27013 89
imp 1866 19489
imp 1851 27015
imp 19422 27016
all 27017
all 27018
all 27019
* 1878 122
s 27021
= 7 27022
imp 27023 89
all 27024
imp 27025 89
* 1 27022
+ 27027 5
= 137 27028
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
imp 27026 27033
imp 27034 89
imp 2149 19514
imp 27036 89
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
imp 27035 27044
imp 27045 89
imp 27046 89
imp 27020 27047
imp 27048 89
imp 27049 89
imp 1832 27050
imp 27051 89
imp 27052 89
imp 27014 27053
imp 27054 89
imp 23954 2301
imp 27056 89
imp 27057 89
imp 382 27058
imp 27059 89
imp 27060 89
all 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
imp 18112 2439
imp 27066 27067
all 27068
all 27069
all 27070
all 27071
imp 27072 89
imp 2260 27073
imp 27074 89
imp 27075 89
imp 2256 27076
imp 27077 89
imp 2252 27078
imp 19570 27079
imp 2188 27080
imp 19566 27081
all 27082
all 27083
all 27084
all 27085
all 27086
all 27087
all 27088
all 27089
imp 13754 27090
imp 27055 27091
all 27092
all 27093
all 27094
imp 1731 19647
imp 27096 89
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
all 27101
imp 27102 89
imp 1866 19741
imp 1851 27104
imp 1836 27105
all 27106
all 27107
all 27108
imp 2149 19766
imp 27110 89
imp 27111 89
all 27112
imp 27113 89
imp 27114 89
all 27115
imp 27116 89
imp 27117 89
imp 2148 27118
imp 27119 89
imp 27120 89
imp 27109 27121
imp 27122 89
imp 27123 89
imp 1832 27124
imp 27125 89
imp 27126 89
imp 27103 27127
imp 27128 89
imp 18186 2439
imp 18172 27130
all 27131
all 27132
all 27133
all 27134
imp 27135 89
imp 2260 27136
imp 27137 89
imp 27138 89
imp 2256 27139
imp 27140 89
imp 2252 27141
imp 19826 27142
imp 2188 27143
imp 2184 27144
all 27145
all 27146
all 27147
all 27148
all 27149
all 27150
all 27151
all 27152
imp 13911 27153
imp 27129 27154
all 27155
all 27156
all 27157
all 27158
imp 1736 19900
all 27160
all 27161
imp 27162 89
imp 1731 27163
imp 27164 89
imp 27165 89
all 27166
imp 27167 89
imp 27168 89
all 27169
imp 27170 89
imp 27171 2172
imp 27172 89
imp 18261 2439
imp 18247 27174
all 27175
all 27176
all 27177
all 27178
imp 27179 89
imp 2260 27180
imp 27181 89
imp 27182 89
imp 2256 27183
imp 27184 89
imp 2252 27185
imp 2194 27186
imp 2188 27187
imp 2184 27188
all 27189
all 27190
all 27191
all 27192
all 27193
all 27194
all 27195
all 27196
imp 14071 27197
imp 27173 27198
all 27199
all 27200
all 27201
all 27202
all 27203
spec 2471 387 10794
spec 27204 250 27205
spec 27159 137 27206
spec 27095 122 27207
spec 27006 17 27208
spec 26868 5 27209
spec 26764 1 27210
intro 27211
intro 27212
intro 27213
intro 27214
intro 27215
intro 27216
intro 27217
gen 27218
gen 27219
gen 27220
gen 27221
gen 27222
gen 27223
gen 27224
mp 3870 26718 27225
intro 27226
imp 244 1727
all 27228
all 27229
imp 22994 1727
spec 27229 203 10794
spec 27231 1 27232
mp 22990 27233 23017
gen 27234
intro 27235
all 27231
imp 27229 27237
all 27238
imp 23027 1727
all 27240
ind 27229
mp 27241 27242 23054
spec 1538 1 10794
= 51 1
imp 27245 89
imp 27246 1489
imp 654 27247
spec 220 51 10794
spec 27248 1 27249
mp 654 27250 21118
refl 51
law 27252
subst 436 51 1 10794 27253
mp 436 10794 27254
intro 27255
mp 27246 27251 27256
mp 1489 27244 27257
mp 1498 27258 10794
imp 1497 1691
imp 27260 89
imp 27261 89
all 27262
imp 27263 89
imp 789 1727
spec 27265 1 10794
mp 244 27266 10794
imp 1489 27246
spec 199 51 10794
spec 27268 1 27269
mp 1489 27270 10794
mp 27245 27271 13365
intro 27272
mp 1490 27267 27273
imp 848 89
imp 1497 27275
imp 27276 89
imp 27277 89
all 27278
imp 27279 89
spec 27278 1 10794
imp 1089 1085
imp 15991 27282
spec 1093 1 10794
spec 1092 5 27284
spec 27283 17 27285
mp 693 27286 10794
mp 15991 27287 10794
mp 782 16263 27288
intro 27289
mp 27261 27281 27290
intro 27291
intro 27292
mp 693 27293 16260
intro 27294
mp 1497 27295 16268
intro 27296
mp 1723 27297 10794
mp 27280 10794 27298
intro 27299
gen 27300
mp 1725 27274 27301
intro 27302
dne 27303
intro 27304
mp 1529 10794 23242
intro 27306
dne 27307
mp 244 27305 27308
intro 27309
mp 1489 10794 10794
intro 27311
intro 27312
mp 1529 10794 27313
intro 27314
dne 27315
mp 1489 27310 27316
intro 27317
mp 1530 10794 10794
intro 27319
intro 27320
mp 1532 10794 27321
intro 27322
dne 27323
mp 1530 27318 27324
intro 27325
mp 1532 10794 16257
intro 27327
dne 27328
mp 693 27326 27329
intro 27330
mp 1533 27331 10794
mp 27264 10794 27332
intro 27333
gen 27334
mp 1535 27259 27335
intro 27336
dne 27337
mp 1726 10794 27338
intro 27339
imp 92 89
imp 1497 27341
imp 27342 89
spec 1724 1 10794
spec 92 1 10794
mp 92 16263 27345
intro 27346
mp 27343 27344 27347
intro 27348
mp 1726 10794 27349
intro 27350
mp 1498 27340 27351
intro 27352
dne 27353
mp 1726 10794 27354
intro 27355
* 366 1
= 27357 5
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
imp 1721 27362
imp 27363 89
spec 1724 366 10794
mp 1721 10794 10794
spec 97 366 10794
subst 27361 0 1 21454 27367
mp 27361 27366 27368
intro 27369
mp 27364 27365 27370
intro 27371
mp 1726 10794 27372
intro 27373
mp 202 27356 27374
intro 27375
dne 27376
intro 27377
intro 27378
imp 14681 1727
spec 27380 1 10794
mp 789 27381 23291
intro 27382
gen 27383
mp 27229 27379 27384
intro 27385
gen 27386
intro 27387
gen 27388
mp 27239 27243 27389
mp 27230 27236 27390
mp 1728 27227 27391
intro 27392
= 8 51
imp 27394 89
all 27395
imp 27396 89
imp 1714 89
imp 27397 27398
imp 1489 27399
all 27400
s 366
+ 27402 1
* 366 366
= 27403 27404
imp 27405 89
all 27406
imp 27407 89
= 27403 1560
imp 27409 89
all 27410
imp 27411 89
imp 214 27398
imp 1489 27413
all 27414
imp 27415 1721
imp 27412 27416
imp 1710 27417
spec 1705 366 10794
spec 27418 51 27419
+ 366 0
= 27421 366
spec 1708 0 10794
= 27421 1
+ 51 51
= 1 27425
= 27425 1
s 1777
= 27428 203
add0 51
law 27430
refl 27428
law 27432
subst 27429 1777 51 27431 27433
addS 51 0
law 27435
subst 27427 27428 366 27434 27436
refl 27425
law 27438
subst 27426 27425 366 27437 27439
refl 366
law 27441
subst 1715 366 27425 27440 27442
+ 27425 0
add0 27425
law 27445
= 27421 21462
refl 27421
law 27448
subst 27447 366 27425 27440 27449
subst 27424 27444 27425 27446 27450
subst 27424 27425 366 27443 27451
mp 27422 27423 27452
intro 27453
mp 1710 27420 27454
+ 27402 51
= 27456 27404
spec 27406 51 10794
= 27456 1
+ 51 27425
+ 51 27460
= 1 27404
= 27404 1
* 27425 27425
= 27464 1
+ 27425 27425
+ 27425 1
+ 51 440
= 27467 27468
+ 21679 1
+ 51 8
= 27470 27471
all 27472
spec 23 51 10794
spec 27473 51 27474
spec 27469 27425 27475
* 51 27425
+ 27477 27477
= 27478 1
+ 27425 27477
= 27480 27467
= 27477 1
+ 1546 1546
= 27483 1
+ 51 1546
= 27485 440
refl 27485
law 27487
subst 27486 1546 51 22162 27488
+ 1 1546
= 27483 27490
refl 27483
law 27492
subst 27491 1546 51 22162 27493
subst 27484 27485 27425 27489 27494
* 51 440
+ 1546 55
= 27496 27497
* 51 8
+ 368 55
= 27499 27500
all 27501
spec 74 51 10794
spec 27502 51 27503
spec 27498 51 27504
subst 27482 27483 27425 27495 27505
refl 27480
law 27507
subst 27481 27477 27425 27506 27508
+ 1 27477
= 27478 27510
refl 27478
law 27512
subst 27511 27477 27425 27506 27513
subst 27479 27480 27466 27509 27514
* 27425 1
+ 55 55
= 27516 27517
* 21679 1
+ 55 59
= 27519 27520
all 27521
spec 80 51 10794
spec 27522 51 27523
spec 27518 27425 27524
subst 27465 27478 27466 27515 27525
subst 27465 27466 27461 27476 27526
* 27425 366
= 27528 27516
refl 27528
law 27530
subst 27529 366 27425 27440 27531
* 1 366
= 27404 27533
refl 27404
law 27535
subst 27534 366 27425 27440 27536
subst 27463 27528 27464 27532 27537
subst 27463 27464 27461 27527 27538
subst 27462 27404 27461 27539 27536
+ 27460 51
= 27541 1
+ 27425 51
+ 51 27543
= 27544 440
spec 27469 51 27475
refl 27544
law 27547
subst 27545 27543 27460 27546 27548
+ 27460 1
+ 51 27467
= 27550 27551
spec 27473 27425 27474
spec 27552 51 27553
subst 27542 27544 27461 27549 27554
= 27456 21715
= 27402 1
s 27425
= 1 27543
= 27543 1
s 27444
= 27561 203
refl 27561
law 27563
subst 27562 27444 27425 27446 27564
addS 27425 0
law 27566
subst 27560 27561 27558 27565 27567
refl 27543
law 27569
subst 27559 27543 27558 27568 27570
= 27402 203
refl 27402
law 27573
subst 27572 366 27425 27440 27574
subst 27557 27558 27543 27571 27575
subst 27557 27543 27460 27546 27576
refl 27456
law 27578
subst 27556 27402 27460 27577 27579
subst 27459 27541 27461 27555 27580
subst 27459 27461 27404 27540 27581
mp 27457 27458 27582
intro 27583
mp 27408 27455 27584
= 367 51
imp 27586 89
all 27587
imp 27588 89
spec 191 51 10794
imp 118 1489
imp 1619 27591
all 27592
spec 135 366 10794
spec 27593 1 27594
spec 27592 51 27595
mp 1489 27596 10794
mp 27397 27597 10794
mp 27589 27590 27598
intro 27599
intro 27600
intro 27601
gen 27602
mp 27401 27585 27603
mp 1721 27393 27604
intro 27605
= 1566 137
imp 27607 89
all 27608
imp 27609 89
= 249 1560
imp 27611 89
all 27612
imp 27613 89
imp 27614 89
imp 27610 27615
imp 27616 89
imp 27617 118
all 27618
imp 27619 1691
imp 1489 27620
all 27621
imp 27622 89
imp 1619 27623
imp 27624 89
imp 1701 27625
imp 27625 1701
imp 27627 89
imp 27626 27628
spec 1689 5 10794
mp 27627 10794 10794
intro 27631
intro 27632
mp 27629 27630 27633
intro 27634
dne 27635
mp 1619 10794 10794
imp 689 27275
imp 1489 27638
spec 27639 1 10794
mp 1489 27640 10794
imp 23041 89
imp 27642 689
spec 1556 5 10794
spec 27643 1 27644
imp 27617 89
all 27646
spec 1607 17 10794
= 249 137
imp 27649 89
all 27650
imp 27651 89
spec 191 122 10794
* 271 271
+ 27654 1
= 27655 137
imp 27656 89
all 27657
imp 27658 89
= 249 27654
imp 27660 89
all 27661
imp 27662 89
* 248 248
= 2320 27664
imp 27665 89
all 27666
imp 27667 89
+ 27664 1
= 27669 5
imp 27670 89
all 27671
imp 27672 89
= 2320 5
imp 27674 89
all 27675
imp 27676 89
imp 27673 27677
imp 27668 27678
= 2285 17
imp 27680 89
all 27681
imp 27682 89
imp 118 10906
imp 27683 27684
all 27685
* 178 178
spec 135 271 10794
spec 27686 27687 27688
spec 27679 122 27689
mp 27663 27690 10794
= 27655 710
imp 27692 89
all 27693
imp 27694 89
= 27669 1655
imp 27696 89
all 27697
imp 27698 89
= 1656 5
imp 27700 89
all 27701
imp 27702 89
imp 27703 27673
imp 27699 27704
* 251 251
+ 27706 1
= 27707 17
imp 27708 89
all 27709
imp 27710 89
= 27707 5
imp 27712 89
all 27713
imp 27714 89
imp 118 27715
imp 27711 27716
all 27717
* 1 1
spec 135 27687 10794
spec 27718 27719 27720
spec 27705 122 27721
= 249 17
imp 27723 89
all 27724
imp 27725 89
= 249 5
imp 27727 89
all 27728
imp 27729 89
= 27669 69
imp 27731 89
all 27732
imp 27733 89
imp 27730 27734
imp 27726 27735
= 2320 122
imp 27737 89
all 27738
imp 27739 89
* 251 17
+ 27741 1
= 27742 158
imp 27743 89
all 27744
imp 27745 89
imp 118 27746
imp 27740 27747
all 27748
= 2285 122
imp 27750 89
all 27751
imp 27752 89
* 469 17
+ 27754 1
= 27755 158
imp 27756 89
all 27757
imp 27758 89
imp 118 27759
imp 27753 27760
all 27761
all 27762
spec 167 178 10794
spec 27763 1 27764
spec 27749 178 27765
spec 27736 1 27766
imp 131 27730
imp 1628 27768
= 2320 17
imp 27770 89
all 27771
imp 27772 89
imp 118 27677
imp 27773 27774
all 27775
spec 135 178 10794
spec 27776 5 27777
spec 27769 1 27778
mp 23037 27779 10794
= 1566 250
imp 27781 89
all 27782
imp 27783 89
= 2320 1560
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
imp 27784 27789
imp 27790 89
imp 27791 131
spec 27792 1 10794
mp 27617 27793 10794
mp 118 27780 27794
mp 23041 27767 27795
mp 23041 27796 27795
mp 27695 27722 27797
mp 27610 10794 10794
intro 27799
intro 27800
mp 27616 10794 27801
intro 27802
dne 27803
mp 27610 27798 27804
mp 27659 27691 27805
mp 27652 27653 27806
mp 89 10794 27807
intro 27808
gen 27809
mp 27647 27648 27810
intro 27811
dne 27812
intro 27813
mp 1554 27645 27814
mp 214 27641 27815
mp 782 27816 10794
intro 27817
intro 27818
intro 27819
gen 27820
mp 27622 27637 27821
intro 27822
mp 27625 27636 27823
intro 27824
intro 27825
intro 27826
gen 27827
gen 27828
mp 1706 27606 27829
intro 27830
mp 1496 10794 27313
intro 27832
dne 27833
mp 1489 10794 27834
imp 1671 89
all 27836
spec 1607 5 10794
imp 23041 1498
imp 2852 27839
imp 1089 27840
spec 1623 5 10794
spec 27841 17 27842
mp 15991 27843 10794
mp 1619 27844 10794
= 411 178
imp 27846 89
all 27847
imp 27848 89
imp 196 23041
imp 27849 27850
imp 118 27730
imp 27726 27852
all 27853
spec 135 6 10794
spec 27854 203 27855
spec 27851 17 27856
imp 131 23286
spec 185 5 10794
spec 27858 1 27859
imp 27617 131
spec 27861 1 10794
mp 1671 27862 10794
mp 118 27860 27863
mp 183 27857 27864
imp 27617 14681
spec 1653 17 10794
mp 2852 10794 10794
intro 27868
intro 27869
mp 2858 10794 27870
intro 27871
dne 27872
mp 2852 27867 27873
spec 27866 1 27874
mp 1671 27875 10794
mp 789 27865 27876
mp 1013 27845 27877
mp 2859 27878 10794
mp 89 10794 27879
intro 27880
gen 27881
mp 27837 27838 27882
intro 27883
dne 27884
intro 27885
intro 27886
intro 27887
gen 27888
mp 1681 27835 27889
intro 27890
intro 27891
mp 1685 10794 27892
mp 1489 27244 10794
mp 1498 27894 10794
imp 27791 118
all 27896
imp 27897 27275
imp 1489 27898
spec 27899 1 10794
spec 1522 1 10794
spec 1521 17 27901
= 64 17
spec 780 5 10794
= 15980 1
= 1 69
subst 27906 59 64 16192 22172
subst 27905 59 17 10794 27907
mp 27903 27904 27908
intro 27909
mp 782 27902 27910
= 0 17
spec 12720 17 12721
= 440 366
imp 27914 89
all 27915
imp 27916 89
imp 1489 654
imp 27917 27918
imp 118 654
imp 650 27920
all 27921
spec 135 51 10794
spec 27922 366 27923
spec 27919 17 27924
spec 112 51 10794
mp 27917 27925 27926
mp 2852 27927 10794
mp 844 27913 27928
refl 17
law 27930
subst 2853 17 0 10794 27931
mp 27912 27929 27932
intro 27933
mp 1229 27911 27934
mp 201 27935 21115
intro 27936
mp 12719 21112 27937
mp 654 27250 27938
= 5 17
imp 12783 89
imp 23041 27941
spec 199 5 10794
spec 27942 17 27943
mp 1013 27944 10794
= 70 17
subst 27946 51 1 13365 13371
subst 27906 59 5 27947 22172
subst 12783 59 17 10794 27948
mp 27940 27945 27949
intro 27950
mp 436 27951 27254
intro 27952
mp 27246 27939 27953
mp 1489 27900 27954
= 1656 137
imp 27956 89
all 27957
imp 27958 89
* 122 122
+ 27960 1
= 27961 250
imp 27962 89
all 27963
imp 27964 89
imp 27965 27792
= 1656 387
imp 27967 89
all 27968
imp 27969 89
= 1566 387
imp 27971 89
all 27972
imp 27973 89
= 2285 1560
imp 27975 89
all 27976
imp 27977 89
imp 27978 89
imp 27974 27979
imp 27980 89
imp 27981 118
imp 27970 27982
all 27983
spec 1675 122 10794
spec 27984 5 27985
spec 27966 1 27986
+ 719 1
= 27988 137
imp 27989 89
all 27990
imp 27991 89
= 1656 719
imp 27993 89
all 27994
imp 27995 89
= 27961 21965
imp 27997 89
all 27998
imp 27999 89
+ 21965 1
= 28001 5
imp 28002 89
all 28003
imp 28004 89
= 27961 5
imp 28006 89
all 28007
imp 28008 89
imp 28005 28009
imp 28000 28010
* 137 137
+ 28012 1
= 28013 17
imp 28014 89
all 28015
imp 28016 89
= 28013 5
imp 28018 89
all 28019
imp 28020 89
imp 118 28021
imp 28017 28022
all 28023
spec 135 710 10794
spec 28024 69 28025
spec 28011 122 28026
= 25 17
imp 28028 89
all 28029
imp 28030 89
= 123 137
imp 28032 89
all 28033
imp 28034 89
= 27961 1371
imp 28036 89
all 28037
imp 28038 89
imp 131 28039
imp 28035 28040
= 138 250
imp 28042 89
all 28043
imp 28044 89
= 157 1339
imp 28046 89
all 28047
imp 28048 89
imp 118 28049
imp 28045 28050
all 28051
+ 22503 1
= 28053 158
imp 28054 89
all 28055
imp 28056 89
imp 118 28057
imp 24493 28058
all 28059
all 28060
spec 167 5 10794
spec 28061 17 28062
spec 28052 5 28063
spec 28041 5 28064
imp 127 89
imp 910 89
imp 28067 734
spec 216 17 10794
spec 28068 5 28069
mp 28066 28070 10794
mp 745 28065 28071
spec 102 5 10794
mp 28031 28072 28073
mp 27996 28027 28074
= 69 122
= 719 1
imp 28077 28005
spec 120 69 10794
spec 28078 122 28079
mp 28076 28080 10794
mp 27992 28075 28081
mp 27959 27987 28082
mp 27617 28083 10794
intro 28084
gen 28085
mp 27619 27955 28086
mp 782 28087 27910
mp 89 10794 28088
intro 28089
all 27861
spec 27899 5 10794
mp 1619 28092 10794
= 27961 137
imp 28094 89
all 28095
imp 28096 89
= 28013 250
imp 28098 89
all 28099
imp 28100 89
imp 27791 910
imp 28101 28102
spec 27984 17 27985
spec 28103 1 28104
= 27961 719
imp 28106 89
all 28107
imp 28108 89
= 28013 21965
imp 28110 89
all 28111
imp 28112 89
imp 28005 28021
imp 28113 28114
* 250 250
+ 28116 1
= 28117 17
imp 28118 89
all 28119
imp 28120 89
= 28117 5
imp 28122 89
all 28123
imp 28124 89
imp 118 28125
imp 28121 28126
all 28127
spec 135 1655 10794
spec 28128 69 28129
spec 28115 122 28130
= 123 122
imp 28132 89
all 28133
imp 28134 89
= 138 137
imp 28136 89
all 28137
imp 28138 89
= 28013 1371
imp 28140 89
all 28141
imp 28142 89
imp 910 28143
imp 28139 28144
= 3908 250
imp 28146 89
all 28147
imp 28148 89
= 28053 1339
imp 28150 89
all 28151
imp 28152 89
imp 118 28153
imp 28149 28154
all 28155
= 4033 122
imp 28157 89
all 28158
imp 28159 89
+ 22520 1
= 28161 158
imp 28162 89
all 28163
imp 28164 89
imp 118 28165
imp 28160 28166
all 28167
all 28168
spec 167 17 10794
spec 28169 17 28170
spec 28156 17 28171
spec 28145 5 28172
spec 102 17 10794
mp 28135 28173 28174
mp 127 28175 10794
mp 28109 28131 28176
mp 27992 28177 28081
mp 28097 28105 28178
mp 27617 28179 10794
intro 28180
gen 28181
mp 28091 28093 28182
mp 15991 28183 10794
mp 89 10794 28184
intro 28185
mp 210 28090 28186
intro 28187
dne 28188
mp 89 10794 28189
intro 28190
gen 28191
mp 692 10794 28192
intro 28193
dne 28194
intro 28195
mp 244 28196 27308
intro 28197
mp 1489 28198 27316
intro 28199
mp 1530 28200 27324
intro 28201
mp 693 28202 27329
intro 28203
mp 1533 28204 10794
mp 89 10794 28205
intro 28206
gen 28207
mp 1535 27895 28208
intro 28209
dne 28210
intro 28211
dne 28212
intro 28213
mp 1681 10794 10794
intro 28215
intro 28216
mp 1683 10794 28217
intro 28218
dne 28219
mp 1681 28214 28220
intro 28221
mp 1683 10794 27313
intro 28223
dne 28224
mp 1489 28222 28225
intro 28226
mp 1684 28227 10794
intro 28228
mp 1686 27893 28229
intro 28230
gen 28231
mp 1690 27831 28232
intro 28233
spec 1556 1 10794
spec 1555 5 28235
= 411 122
imp 28237 89
all 28238
imp 28239 89
spec 191 17 10794
+ 1560 1
= 28242 122
imp 28243 89
all 28244
imp 28245 89
= 249 27687
imp 28247 89
all 28248
imp 28249 89
+ 27687 1
= 28251 5
imp 28252 89
all 28253
imp 28254 89
imp 28255 27730
imp 28250 28256
* 203 203
spec 27776 28258 27777
spec 28257 17 28259
mp 1668 10794 10794
intro 28261
intro 28262
mp 1670 10794 28263
intro 28264
dne 28265
mp 1668 28260 28266
= 28242 1655
imp 28268 89
all 28269
imp 28270 89
= 28251 27960
imp 28272 89
all 28273
imp 28274 89
imp 28009 28255
imp 28275 28276
= 27655 17
imp 28278 89
all 28279
imp 28280 89
= 27655 5
imp 28282 89
all 28283
imp 28284 89
imp 118 28285
imp 28281 28286
all 28287
spec 135 28258 10794
spec 28288 710 28289
spec 28277 17 28290
= 28251 158
imp 28292 89
all 28293
imp 28294 89
imp 196 28295
imp 1013 28296
= 411 137
imp 28298 89
all 28299
imp 28300 89
* 271 17
+ 28302 1
= 28303 1371
imp 28304 89
all 28305
imp 28306 89
imp 118 28307
imp 28301 28308
all 28309
* 248 17
+ 28311 1
= 28312 158
imp 28313 89
all 28314
imp 28315 89
imp 118 28316
imp 1628 28317
all 28318
all 28319
spec 167 203 10794
spec 28320 5 28321
spec 28310 203 28322
spec 28297 5 28323
mp 244 28324 10794
mp 244 28325 10794
mp 28271 28291 28326
mp 1660 28327 10794
mp 28246 28267 28328
mp 28240 28241 28329
intro 28330
mp 1528 28236 28331
intro 28332
intro 28333
gen 28334
gen 28335
gen 28336
mp 1676 28234 28337
intro 28338
imp 1671 789
imp 2852 28340
spec 1650 5 10794
spec 28341 1 28342
mp 1619 28343 10794
mp 1585 28344 10794
intro 28345
gen 28346
intro 28347
gen 28348
mp 1654 28339 28349
intro 28350
imp 697 789
spec 246 5 10794
spec 28352 1 28353
= 179 17
imp 28355 89
all 28356
imp 28357 89
spec 191 5 10794
= 1656 17
imp 28360 89
all 28361
imp 28362 89
= 179 1655
imp 28364 89
all 28365
imp 28366 89
= 411 27960
imp 28368 89
all 28369
imp 28370 89
imp 28009 23041
imp 28371 28372
spec 27854 710 27855
spec 28373 5 28374
spec 1646 5 10794
mp 1619 28376 10794
mp 28367 28375 28377
= 1656 710
imp 28379 89
all 28380
imp 28381 89
= 27961 1655
imp 28383 89
all 28384
imp 28385 89
imp 27703 28009
imp 28386 28387
spec 28024 27719 28025
spec 28388 5 28389
= 27961 69
imp 28391 89
all 28392
imp 28393 89
imp 131 28394
imp 127 28395
spec 28061 1 28062
spec 165 5 28397
spec 28396 1 28398
mp 118 28399 10794
mp 118 28400 10794
mp 28382 28390 28401
mp 1578 10794 10794
intro 28403
intro 28404
mp 1584 10794 28405
intro 28406
dne 28407
mp 1578 28402 28408
mp 28363 28378 28409
mp 28358 28359 28410
intro 28411
mp 210 28354 28412
intro 28413
intro 28414
gen 28415
gen 28416
mp 1651 28351 28417
intro 28418
+ 369 1
= 28420 710
imp 28421 89
all 28422
imp 28423 89
= 7 369
imp 28425 89
all 28426
imp 28427 89
s 22197
= 179 28429
imp 28430 89
all 28431
imp 28432 89
+ 28429 1
= 28434 5
imp 28435 89
all 28436
imp 28437 89
imp 28438 196
imp 28433 28439
s 55
spec 23044 28441 23045
spec 28440 27719 28442
= 203 28441
imp 21714 196
spec 120 203 10794
spec 28445 28441 28446
= 1 369
= 369 1
= 369 203
refl 28441
law 28451
subst 28450 55 1 22492 28452
subst 28449 203 21715 21735 28453
subst 28449 21715 440 21717 28454
subst 28448 28441 440 28455 28452
subst 21714 440 28441 28456 21736
mp 28444 28447 28457
mp 28428 28443 28458
= 28434 1655
imp 28460 89
all 28461
imp 28462 89
imp 27703 28438
imp 28463 28464
+ 1819 1
= 28466 17
imp 28467 89
all 28468
imp 28469 89
= 28466 5
imp 28471 89
all 28472
imp 28473 89
imp 118 28474
imp 28470 28475
all 28476
spec 135 28441 10794
spec 28477 27719 28478
spec 28465 27719 28479
= 28434 69
imp 28481 89
all 28482
imp 28483 89
imp 118 28484
imp 650 28485
imp 1619 28486
= 28434 158
imp 28488 89
all 28489
imp 28490 89
imp 118 28491
imp 650 28492
imp 2852 28493
all 28494
all 28495
spec 1640 51 10794
spec 28496 1 28497
spec 28495 1 28498
spec 28487 1 28499
mp 1489 28500 10794
spec 27919 1 27924
mp 27917 28502 27926
mp 1489 28503 10794
mp 654 28501 28504
mp 102 28505 23070
mp 28424 28480 28506
= 27719 27719
= 710 1
imp 28509 27703
spec 120 27719 10794
spec 28510 27719 28511
refl 27719
law 28513
mp 28508 28512 28514
mp 1570 28507 28515
mp 28424 28459 28516
intro 28517
gen 28518
mp 1647 28419 28519
intro 28520
= 1630 28311
imp 28522 89
all 28523
imp 28524 89
= 1135 2134
imp 28526 89
all 28527
imp 28528 89
+ 2134 1
= 28530 5
imp 28531 89
all 28532
imp 28533 89
= 1135 5
imp 28535 89
all 28536
imp 28537 89
imp 28534 28538
imp 28529 28539
= 22586 17
imp 28541 89
all 28542
imp 28543 89
= 22586 5
imp 28545 89
all 28546
imp 28547 89
imp 118 28548
imp 28544 28549
all 28550
* 271 5
s 158
spec 135 28553 10794
spec 28551 28552 28554
spec 28540 70 28555
+ 156 51
+ 28557 1
= 28558 28311
imp 28559 89
all 28560
imp 28561 89
= 1630 28557
imp 28563 89
all 28564
imp 28565 89
+ 1133 51
= 1135 28567
imp 28568 89
all 28569
imp 28570 89
+ 28567 1
= 28572 5
imp 28573 89
all 28574
imp 28575 89
imp 28576 28538
imp 28571 28577
+ 158 51
spec 28551 28579 28554
spec 28578 28552 28580
= 28553 28579
= 1629 1
imp 28583 28538
spec 120 28553 10794
spec 28584 28579 28585
+ 51 16144
= 1 28557
= 28557 1
+ 16144 51
+ 1409 1
+ 1 1409
= 28591 28592
spec 15 16144 10794
spec 28593 51 28594
= 28557 21715
refl 28579
law 28597
subst 28596 158 16144 16156 28598
subst 28589 28590 28587 28595 28599
subst 28588 28579 28587 28600 28598
s 16144
+ 1409 51
= 1 28603
= 28603 1
s 21459
+ 1409 0
s 28607
= 28608 203
refl 28606
law 28610
subst 28609 21459 16144 21461 28611
addS 16144 0
law 28613
subst 28605 28606 28602 28612 28614
refl 28590
law 28616
subst 28604 28590 28602 28615 28617
= 1629 203
refl 28553
law 28620
subst 28619 158 16144 16156 28621
subst 28583 28602 28590 28618 28622
subst 28583 28590 28587 28595 28623
subst 28583 28587 28579 28601 28624
mp 28582 28586 28625
mp 28566 28581 28626
+ 156 17
+ 28628 1
= 28629 28311
imp 28630 89
all 28631
imp 28632 89
= 28558 28628
imp 28634 89
all 28635
imp 28636 89
+ 1133 122
= 28572 28638
imp 28639 89
all 28640
imp 28641 89
+ 28638 1
= 28643 5
imp 28644 89
all 28645
imp 28646 89
imp 28647 28576
imp 28642 28648
+ 13843 51
+ 28650 1
= 28651 17
imp 28652 89
all 28653
imp 28654 89
= 28651 5
imp 28656 89
all 28657
imp 28658 89
imp 118 28659
imp 28655 28660
all 28661
+ 158 5
spec 135 28579 10794
spec 28662 28663 28664
spec 28649 28552 28665
= 157 156
imp 28667 89
all 28668
imp 28669 89
+ 1133 1
= 28671 1133
imp 28672 89
all 28673
imp 28674 89
+ 1133 5
= 28572 28676
imp 28677 89
all 28678
imp 28679 89
imp 654 28680
imp 28675 28681
+ 13843 1
= 28683 13843
imp 28684 89
all 28685
imp 28686 89
+ 13843 17
+ 28688 1
+ 13843 5
= 28689 28690
imp 28691 89
all 28692
imp 28693 89
imp 118 28694
imp 28687 28695
all 28696
+ 14006 1
= 28698 122
imp 28699 89
all 28700
imp 28701 89
+ 14006 17
+ 28703 1
= 28704 145
imp 28705 89
all 28706
imp 28707 89
imp 118 28708
imp 28702 28709
all 28710
all 28711
spec 154 158 10794
spec 28712 158 28713
spec 28697 51 28714
spec 28682 5 28715
spec 102 158 10794
mp 28670 28716 28717
mp 650 28718 10794
mp 28637 28666 28719
= 28663 28552
= 28628 1
imp 28722 28647
spec 120 28663 10794
spec 28723 28552 28724
+ 5 16144
= 1 28311
= 28311 1
+ 51 122
* 28729 5
+ 51 137
* 28731 17
= 28732 1
+ 368 158
+ 22197 156
= 28735 1
+ 5 158
+ 17 156
= 28738 25
refl 28737
law 28740
subst 28739 158 16144 16156 28741
+ 1 156
= 28735 28743
spec 56 5 10794
refl 28734
law 28746
subst 28744 368 5 28745 28747
subst 28736 28737 28726 28742 28748
* 28731 1
+ 55 1373
= 28750 28751
spec 27522 122 27523
spec 28752 5 28753
subst 28733 28734 28726 28749 28754
= 28311 3930
= 248 1
+ 1 137
= 138 28758
spec 15 122 10794
spec 28759 51 28760
+ 137 51
= 1 28762
= 28762 1
+ 122 0
s 28765
+ 137 0
s 28767
= 28768 203
add0 122
law 28770
refl 28766
law 28772
subst 28769 28765 122 28771 28773
addS 122 0
law 28775
subst 28764 28766 271 28774 28776
refl 3815
law 28778
subst 28763 3815 271 28777 28779
subst 28757 3815 28729 28761 28780
refl 28552
law 28782
subst 28756 271 28729 28781 28783
subst 28728 28730 28726 28755 28784
subst 28727 28552 28726 28785 28783
+ 16144 5
spec 28593 5 28594
= 28628 42
refl 28663
law 28790
subst 28789 158 16144 16156 28791
subst 28722 28787 28726 28788 28792
subst 28722 28726 28552 28786 28793
mp 28721 28725 28794
mp 28633 28720 28795
mp 28562 28627 28796
mp 28525 28556 28797
= 2320 137
imp 28799 89
all 28800
imp 28801 89
= 28530 1371
imp 28803 89
all 28804
imp 28805 89
imp 131 28806
imp 28802 28807
= 2285 250
imp 28809 89
all 28810
imp 28811 89
= 27755 1339
imp 28813 89
all 28814
imp 28815 89
imp 118 28816
imp 28812 28817
all 28818
= 2189 122
imp 28820 89
all 28821
imp 28822 89
* 1291 17
+ 28824 1
= 28825 158
imp 28826 89
all 28827
imp 28828 89
imp 118 28829
imp 28823 28830
all 28831
all 28832
spec 167 271 10794
spec 28833 17 28834
spec 28819 5 28835
spec 28808 1 28836
mp 1628 28837 10794
mp 118 28838 10794
mp 28316 28798 28839
intro 28840
intro 28841
intro 28842
gen 28843
gen 28844
gen 28845
gen 28846
mp 1641 28521 28847
intro 28848
= 17 51
imp 28850 89
imp 27941 1498
imp 28851 28852
imp 1089 28853
spec 1614 5 10794
spec 28854 1 28855
mp 1085 28856 10794
= 51 5
spec 27268 5 27269
mp 1619 28859 10794
subst 1695 5 51 10794 24896
mp 28858 28860 28861
intro 28862
mp 1610 28857 28863
spec 27942 1 27943
mp 196 28865 10794
mp 197 28864 28866
intro 28867
intro 28868
intro 28869
gen 28870
gen 28871
mp 1624 28849 28872
intro 28873
mp 1494 10794 10794
intro 28875
intro 28876
mp 1496 10794 28877
intro 28878
dne 28879
spec 1493 5 28880
mp 1085 28881 10794
mp 1610 28882 10794
mp 114 10794 28883
intro 28884
intro 28885
intro 28886
intro 28887
gen 28888
gen 28889
mp 1615 28874 28890
intro 28891
= 1566 178
imp 28893 89
all 28894
imp 28895 89
+ 391 1
= 28897 1560
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
imp 28896 28902
imp 28903 89
imp 28904 89
all 28905
imp 28906 89
imp 1607 28907
all 28908
= 1566 0
imp 28910 89
all 28911
imp 28912 89
= 440 1560
imp 28914 89
all 28915
imp 28916 89
imp 28917 89
imp 28913 28918
imp 28919 89
imp 28920 89
all 28921
imp 28922 89
ind 1607
spec 28921 0 10794
mp 1553 28925 10794
intro 28926
mp 28923 28924 28927
= 1566 248
imp 28929 89
all 28930
imp 28931 89
+ 494 1
= 28933 1560
imp 28934 89
all 28935
imp 28936 89
imp 28937 89
imp 28932 28938
imp 28939 89
imp 28940 89
all 28941
imp 28942 89
imp 1671 28943
spec 1603 5 10794
spec 28944 1 28945
mp 1585 28946 10794
mp 1601 10794 28947
intro 28948
gen 28949
mp 1606 10794 28950
intro 28951
dne 28952
intro 28953
gen 28954
mp 28909 28928 28955
mp 1608 28892 28956
intro 28957
= 28242 178
imp 28959 89
all 28960
imp 28961 89
s 6
* 28963 28963
= 28897 28964
imp 28965 89
all 28966
imp 28967 89
imp 28968 89
imp 28962 28969
imp 28970 89
spec 1599 203 10794
* 391 391
= 7 28973
imp 28974 89
all 28975
imp 28976 89
imp 28977 89
imp 28255 28978
imp 28979 89
= 8 27687
imp 28981 89
all 28982
imp 28983 89
= 1560 1
imp 28984 28985
imp 28255 28986
spec 224 28258 10794
spec 28987 6 28988
= 1591 5
imp 28990 89
all 28991
imp 28992 89
imp 28993 89
= 8 271
imp 28995 89
all 28996
imp 28997 89
imp 28994 28998
spec 1556 6 10794
spec 28999 28258 29000
mp 28902 29001 10794
mp 28962 28989 29002
mp 1582 10794 10794
intro 29004
intro 29005
mp 1584 10794 29006
intro 29007
dne 29008
mp 1582 29003 29009
spec 1573 203 10794
subst 28980 28258 6 29010 29011
mp 28971 28972 29012
intro 29013
mp 1601 10794 29014
intro 29015
spec 1599 1 10794
imp 131 27703
imp 1660 29018
= 27961 17
imp 29020 89
all 29021
imp 29022 89
imp 118 28009
imp 29023 29024
all 29025
spec 135 27719 10794
spec 29026 5 29027
spec 29019 6 29028
mp 1578 29029 28408
mp 23153 29030 23166
mp 28896 10794 29031
mp 28901 29032 10794
intro 29033
mp 28904 29017 29034
intro 29035
mp 1601 10794 29036
intro 29037
mp 28902 29016 29038
intro 29039
dne 29040
intro 29041
gen 29042
gen 29043
mp 1604 28958 29044
intro 29045
spec 102 27719 10794
mp 1570 10794 29047
spec 1564 1 10794
mp 1564 29048 29049
intro 29050
gen 29051
mp 1574 29046 29052
intro 29053
s 27719
+ 1 1
+ 29055 29056
= 29057 28258
spec 1562 29056 10794
+ 5 5
+ 1558 29060
= 29061 1
+ 1 27719
+ 1 29063
+ 51 29064
= 1 1560
* 440 440
* 21679 21679
= 29068 1
+ 440 29063
spec 27473 1 27474
spec 27472 29063 29071
* 1 440
+ 27496 29073
* 51 21679
* 5 21679
+ 29075 29076
= 29077 1
+ 440 29073
+ 21679 29076
= 29080 27470
= 29076 1
+ 52 27719
+ 13359 710
+ 1 710
= 29084 29085
spec 53 1 10794
refl 29083
law 29088
subst 29086 52 1 29087 29089
= 21678 21686
spec 74 1 10794
spec 73 51 29092
spec 29091 1 29093
subst 29082 29083 29063 29090 29094
refl 29079
law 29096
subst 29081 29073 29063 29095 29097
+ 1 29076
= 29077 29099
= 29075 1
+ 1546 368
= 29102 1
+ 51 55
+ 51 368
= 29105 440
refl 29104
law 29107
subst 29106 55 1 22492 29108
+ 1 368
= 29102 29110
refl 27497
law 29112
subst 29111 1546 51 22162 29113
subst 29103 29104 440 29109 29114
spec 27498 1 27504
subst 29101 27497 440 29115 29116
refl 29074
law 29118
subst 29100 27496 440 29117 29119
subst 29078 29079 29070 29098 29120
spec 27522 1 27523
spec 27521 440 29122
subst 29069 29074 29070 29121 29123
subst 29069 29070 29065 29072 29124
* 440 203
* 21679 6
= 29127 27519
refl 29126
law 29129
subst 29128 203 440 21736 29130
* 1 6
= 1560 29132
refl 28258
law 29134
subst 29133 203 440 21736 29135
subst 28985 29126 29067 29131 29136
subst 28985 29067 29065 29125 29137
subst 29066 28258 29065 29138 29135
+ 51 27719
+ 29140 29056
+ 51 710
+ 29142 29060
= 29143 1
+ 27719 29056
+ 51 29145
+ 710 29060
+ 51 29147
= 29148 440
= 29147 1
+ 27719 1
+ 1 29151
+ 710 5
+ 5 29153
= 29154 8
= 1566 29085
spec 15 27719 10794
spec 29156 1 29157
refl 29152
law 29159
subst 29155 29151 29063 29158 29160
+ 710 8
+ 5 1566
= 29162 29163
+ 1655 8
+ 5 1656
= 29165 29166
all 29167
spec 34 27719 10794
spec 29168 1 29169
spec 29164 1 29170
subst 29150 29152 29064 29161 29171
refl 29146
law 29173
subst 29149 29145 29064 29172 29174
+ 29142 1
+ 51 1566
= 29176 29177
spec 27473 27719 27474
spec 29178 29056 29179
subst 29144 29146 29065 29175 29180
+ 1 29060
= 29061 29182
= 1558 1
+ 27719 51
spec 29156 51 29157
+ 710 51
= 1 29187
= 29187 1
+ 27719 0
s 29190
+ 710 0
s 29192
= 29193 203
add0 27719
law 29195
refl 29191
law 29197
subst 29194 29190 27719 29196 29198
addS 27719 0
law 29200
subst 29189 29191 29055 29199 29201
refl 29185
law 29203
subst 29188 29185 29055 29202 29204
subst 29184 29185 29140 29186 29205
refl 29057
law 29207
subst 29183 29055 29140 29206 29208
subst 29062 29141 29065 29181 29209
subst 29062 29065 28258 29139 29210
mp 29058 29059 29211
intro 29212
gen 29213
mp 1565 29054 29214
intro 29215
imp 214 89
spec 246 1 10794
spec 245 5 29218
mp 29217 29219 10794
mp 196 10794 29220
intro 29221
dne 29222
intro 29223
gen 29224
gen 29225
mp 1557 29216 29226
intro 29227
+ 1540 0
= 29229 0
spec 1543 0 10794
= 29229 1
+ 0 0
add0 0
law 29234
= 29229 21462
mul0 0
law 29237
refl 29229
law 29239
subst 29236 1540 0 29238 29240
subst 29232 29233 0 29235 29241
mp 29230 29231 29242
intro 29243
mp 1545 10794 29244
= 1777 1546
spec 1548 0 10794
= 1777 1
= 1 1546
refl 1546
law 29250
subst 29249 1546 51 22162 29251
subst 29248 51 1546 29252 27431
mp 29246 29247 29253
intro 29254
mp 1550 29245 29255
intro 29256
mp 1553 29228 29257
intro 29258
spec 1510 1 10794
mp 1489 29260 10794
mp 1498 29261 10794
imp 789 89
imp 1489 29263
imp 29264 89
imp 29265 89
imp 782 29266
imp 29267 89
imp 29268 89
all 29269
imp 29270 89
spec 29269 1 10794
spec 1521 5 27901
mp 693 29273 10794
= 0 5
spec 12720 5 12721
spec 27919 5 27924
mp 27917 29277 27926
mp 1619 29278 10794
mp 650 29276 29279
subst 1695 5 0 10794 24896
mp 29275 29280 29281
intro 29282
mp 1519 29274 29283
mp 201 29284 21115
intro 29285
mp 12719 21112 29286
mp 654 27250 29287
mp 27246 29288 27256
mp 1489 10794 29289
spec 220 1 10794
spec 219 5 29291
spec 1525 5 16110
mp 693 29293 10794
mp 1519 29294 29283
mp 214 29292 29295
mp 1499 29296 10794
mp 244 29290 29297
intro 29298
mp 1530 16255 29299
intro 29300
mp 1533 29272 29301
intro 29302
intro 29303
mp 1499 10794 10794
intro 29305
intro 29306
mp 1501 10794 29307
intro 29308
dne 29309
mp 1499 29304 29310
intro 29311
mp 1490 10794 10794
intro 29313
intro 29314
mp 1501 10794 29315
intro 29316
dne 29317
mp 1490 29312 29318
intro 29319
mp 1502 10794 10794
intro 29321
intro 29322
mp 1504 10794 29323
intro 29324
dne 29325
mp 1502 29320 29326
intro 29327
mp 1504 10794 16257
intro 29329
dne 29330
mp 693 29328 29331
intro 29332
mp 1505 29333 10794
mp 29271 10794 29334
intro 29335
gen 29336
mp 1507 29262 29337
intro 29338
dne 29339
intro 29340
intro 29341
gen 29342
mp 1539 29259 29343
intro 29344
all 21054
imp 29346 89
= 123 158
imp 29348 89
all 29349
imp 29350 89
= 138 156
imp 29352 89
all 29353
imp 29354 89
= 157 5
imp 29356 89
all 29357
imp 29358 89
imp 29359 910
imp 29355 29360
imp 118 16321
imp 24774 29362
all 29363
spec 135 17 10794
spec 29364 70 29365
spec 29361 5 29366
= 138 1371
imp 29368 89
all 29369
imp 29370 89
imp 654 29371
spec 684 17 10794
spec 29372 1 29373
mp 654 29374 21118
mp 29351 29367 29375
imp 22639 29359
spec 120 70 10794
spec 29377 5 29378
mp 1082 29379 10794
mp 29347 29376 29380
intro 29381
* 17 0
mul0 17
law 29384
= 158 663
subst 29386 1 0 10794 22502
subst 22639 29383 0 29385 29387
subst 22553 70 5 10794 22502
subst 12783 70 0 29388 29389
mp 1518 10794 29390
intro 29391
mp 202 29382 29392
mp 127 10794 29393
intro 29394
gen 29395
mp 1084 10794 29396
intro 29397
dne 29398
intro 29399
intro 29400
gen 29401
gen 29402
mp 1527 29345 29403
intro 29404
spec 1516 1 10794
subst 693 5 0 10794 10794
mp 1515 29406 29407
mp 201 10794 29408
intro 29409
intro 29410
intro 29411
gen 29412
gen 29413
mp 1523 29405 29414
intro 29415
spec 49 1 10794
* 0 5
= 1 29418
refl 48
law 29420
subst 29419 48 5 10794 29421
subst 12783 48 0 29417 29422
mp 1518 10794 29423
intro 29424
gen 29425
mp 1514 10794 29426
intro 29427
dne 29428
intro 29429
gen 29430
mp 1517 29416 29431
intro 29432
imp 1695 89
imp 29434 89
imp 1490 29435
imp 29436 89
imp 29437 89
imp 782 29438
imp 29439 89
imp 29440 89
all 29441
imp 29442 89
spec 29441 1 10794
mp 1499 29313 10794
intro 29445
mp 1502 16255 29446
intro 29447
mp 1505 29444 29448
intro 29449
mp 29443 10794 29450
intro 29451
dne 29452
intro 29453
intro 29454
gen 29455
mp 1494 27311 29456
intro 29457
mp 1497 10794 29458
intro 29459
dne 29460
intro 29461
intro 29462
gen 29463
mp 1511 29433 29464
intro 29465
spec 708 1 10794
mp 654 29467 10794
= 21052 137
imp 29469 89
imp 14681 29470
imp 29471 89
imp 29472 89
all 29473
imp 29474 89
imp 29475 89
all 29476
imp 29477 89
= 1472 250
imp 29479 89
imp 789 29480
imp 29481 89
imp 29482 89
all 29483
imp 29484 89
imp 29485 89
all 29486
imp 29487 89
subst 1695 5 203 10794 24896
* 178 1
+ 29490 5
= 29491 137
imp 29492 89
all 29493
imp 29494 89
imp 29495 89
imp 22994 29496
imp 29497 89
imp 29498 89
all 29499
spec 456 1 10794
spec 455 17 29501
= 7 248
imp 29503 89
all 29504
imp 29505 89
+ 28552 1
= 29507 250
imp 29508 89
imp 29506 29509
imp 29510 89
imp 29511 89
all 29512
imp 29513 89
imp 29514 89
all 29515
imp 29516 89
= 7 251
imp 29518 89
all 29519
imp 29520 89
+ 256 1
= 29522 387
imp 29523 89
imp 29521 29524
imp 29525 89
imp 29526 89
all 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
spec 29530 1 10794
imp 275 29493
imp 29534 89
spec 29512 5 10794
mp 275 10794 10794
mp 29492 29537 10794
intro 29538
mp 29535 29536 29539
intro 29540
mp 29514 29533 29541
intro 29542
mp 29532 10794 29543
intro 29544
gen 29545
mp 29494 10794 29546
intro 29547
dne 29548
intro 29549
mp 29495 10794 10794
intro 29551
intro 29552
mp 29497 10794 29553
intro 29554
dne 29555
mp 29495 29550 29556
intro 29557
mp 22994 10794 10794
intro 29559
intro 29560
mp 29497 10794 29561
intro 29562
dne 29563
mp 22994 29558 29564
intro 29565
mp 29498 29566 10794
mp 29517 10794 29567
intro 29568
gen 29569
mp 29500 29502 29570
intro 29571
dne 29572
subst 29488 203 5 29489 29573
mp 29478 10794 29574
intro 29575
gen 29576
mp 206 29468 29577
intro 29578
dne 29579
intro 29580
gen 29581
gen 29582
mp 1485 29466 29583
intro 29584
+ 5 29383
+ 5 70
= 29586 29587
imp 29588 89
all 29589
imp 29590 89
spec 1467 0 10794
+ 1 21607
= 29593 29593
spec 29589 0 10794
refl 29593
law 29596
mp 29594 29595 29597
intro 29598
mp 29591 29592 29599
intro 29600
gen 29601
gen 29602
mp 1471 29585 29603
intro 29604
+ 21965 1425
= 29606 1446
imp 29607 89
all 29608
imp 29609 89
imp 29610 89
all 29611
imp 29612 89
+ 21965 1427
= 1445 29614
imp 29615 89
all 29616
imp 29617 89
imp 29618 89
all 29619
imp 29620 89
+ 13843 4248
+ 4348 4250
= 29622 29623
imp 29624 89
all 29625
imp 29626 89
imp 29627 89
all 29628
imp 29629 89
+ 4348 4248
+ 17 4250
= 29631 29632
imp 29633 89
all 29634
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
= 29622 29632
imp 29640 89
all 29641
imp 29642 89
imp 29643 89
all 29644
imp 29645 89
imp 29639 29646
imp 29630 29647
+ 14006 13092
+ 122 12994
= 29649 29650
imp 29651 89
all 29652
imp 29653 89
imp 29654 89
all 29655
imp 29656 89
= 29649 22154
imp 29658 89
all 29659
imp 29660 89
imp 29661 89
all 29662
imp 29663 89
imp 22196 29664
imp 29657 29665
all 29666
+ 137 2424
+ 122 3194
= 29668 29669
imp 29670 89
all 29671
imp 29672 89
imp 29673 89
all 29674
imp 29675 89
= 29668 22217
imp 29677 89
all 29678
imp 29679 89
imp 29680 89
all 29681
imp 29682 89
imp 22224 29683
imp 29676 29684
all 29685
all 29686
spec 1369 137 10794
spec 29687 158 29688
spec 29667 69 29689
spec 29648 70 29690
+ 387 4248
+ 250 4250
= 29692 29693
imp 29694 89
all 29695
imp 29696 89
imp 29697 89
all 29698
imp 29699 89
+ 22520 4248
+ 22503 4250
= 29701 29702
imp 29703 89
all 29704
imp 29705 89
imp 29706 89
all 29707
imp 29708 89
imp 29700 29709
+ 474 13092
= 29711 29650
imp 29712 89
all 29713
imp 29714 89
imp 29715 89
all 29716
imp 29717 89
* 474 17
+ 29719 13092
+ 719 12994
= 29720 29721
imp 29722 89
all 29723
imp 29724 89
imp 29725 89
all 29726
imp 29727 89
imp 29718 29728
all 29729
+ 156 2424
+ 719 3194
= 29731 29732
imp 29733 89
all 29734
imp 29735 89
imp 29736 89
all 29737
imp 29738 89
imp 29676 29739
all 29740
all 29741
spec 1407 137 10794
spec 29742 122 29743
spec 29730 17 29744
spec 29710 5 29745
mp 1435 29746 10794
mp 29621 29691 29747
+ 137 4248
+ 122 4250
= 29749 29750
imp 29751 89
all 29752
imp 29753 89
imp 29754 89
all 29755
imp 29756 89
+ 1409 4248
+ 1411 4250
= 29758 29759
imp 29760 89
all 29761
imp 29762 89
imp 29763 89
all 29764
imp 29765 89
imp 29757 29766
+ 250 13092
= 29768 29650
imp 29769 89
all 29770
imp 29771 89
imp 29772 89
all 29773
imp 29774 89
* 17 250
+ 29776 13092
+ 1411 12994
= 29777 29778
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
all 29783
imp 29784 89
imp 29775 29785
all 29786
+ 1409 2424
+ 1411 3194
= 29788 29789
imp 29790 89
all 29791
imp 29792 89
imp 29793 89
all 29794
imp 29795 89
imp 29676 29796
all 29797
all 29798
spec 1423 137 10794
spec 29799 5 29800
spec 29787 1 29801
spec 29767 17 29802
mp 1444 29803 10794
mp 29613 29748 29804
intro 29805
intro 29806
gen 29807
gen 29808
gen 29809
gen 29810
gen 29811
mp 1460 29605 29812
intro 29813
+ 1046 1425
* 122 137
+ 29816 1427
= 29815 29817
imp 29818 89
all 29819
imp 29820 89
imp 29821 89
all 29822
imp 29823 89
* 137 387
+ 29825 4248
* 137 250
+ 29827 4250
= 29826 29828
imp 29829 89
all 29830
imp 29831 89
imp 29832 89
all 29833
imp 29834 89
* 387 719
+ 1046 29836
= 29837 29817
imp 29838 89
all 29839
imp 29840 89
spec 29833 69 10794
* 250 69
+ 1409 29843
* 250 70
+ 1411 29845
= 29844 29846
spec 29839 70 10794
= 29837 1
* 17 1340
+ 250 22520
* 122 29851
= 29852 1
* 17 1341
+ 137 1425
* 122 29855
= 29856 1
* 1 29776
+ 29858 1411
* 387 158
+ 29816 29860
= 1 29861
= 29861 1
+ 1411 29858
+ 29816 1
+ 1 29816
= 29865 29866
spec 15 1411 10794
spec 29867 29858 29868
= 29861 29865
= 29860 1
* 250 3930
* 387 16144
= 29873 1
* 1 22503
* 5 22037
= 29876 59
* 1 387
= 1427 29878
spec 66 250 10794
spec 29879 17 29880
refl 29875
law 29882
subst 29877 22503 29776 29881 29883
* 1 250
* 29885 17
* 388 1
* 5 1427
= 29887 29888
spec 85 250 16165
spec 29889 17 29890
* 1278 17
* 1425 122
= 29893 573
spec 29879 1 29880
refl 29892
law 29896
subst 29894 1278 29885 29895 29897
= 1 29893
* 1425 1
* 387 59
= 29900 29901
* 4248 1
* 474 59
= 29903 29904
all 29905
spec 86 250 10794
spec 29906 1 29907
spec 29902 17 29908
subst 29899 29892 29872 29909 29897
subst 29874 29892 29886 29898 29910
subst 29874 29886 29875 29891 29911
subst 29874 29875 29858 29884 29912
= 29860 1427
spec 15982 1 15983
refl 29845
law 29916
subst 29914 70 3930 29915 29917
subst 29871 29872 29858 29913 29918
refl 29846
law 29920
subst 29870 29845 29858 29919 29921
subst 29863 29864 29859 29869 29922
subst 29862 29846 29859 29923 29921
+ 29885 122
* 17 29925
+ 388 137
* 122 29927
= 29928 1
* 17 29885
+ 29930 1411
* 122 388
+ 29932 29816
= 29933 29866
= 29932 1
* 3930 250
= 16196 16223
spec 85 17 16165
spec 29937 250 29938
* 70 250
* 158 387
= 29941 29878
refl 29940
law 29943
subst 29942 70 3930 29915 29944
= 1 29941
all 16178
spec 86 17 10794
spec 29947 1 29948
spec 16215 250 29949
subst 29946 29940 29930 29950 29944
subst 29935 29940 29936 29945 29951
subst 29935 29936 29858 29939 29952
refl 29931
law 29954
subst 29934 29930 29858 29953 29955
+ 388 1
* 122 29957
+ 29932 663
= 29958 29959
* 137 8
+ 1371 1373
= 29961 29962
all 29963
spec 74 17 10794
spec 29964 29885 29965
spec 29960 122 29966
subst 29929 29931 29859 29956 29967
= 29856 663
= 29855 1
+ 122 29885
spec 28759 29885 28760
= 29855 138
refl 1341
law 29974
subst 29973 1278 29885 29895 29975
subst 29970 29971 29925 29972 29976
refl 29854
law 29978
subst 29969 1341 29925 29977 29979
subst 29857 29926 29859 29968 29980
subst 29857 29859 29846 29924 29981
= 29852 663
refl 29850
law 29984
subst 29983 1340 1341 10794 29985
subst 29853 29854 29846 29982 29986
* 5 29776
+ 29988 1409
= 1 29852
+ 615 137
* 17 29991
* 17 387
+ 29993 250
* 122 29994
= 29995 1
* 17 615
+ 29997 1409
* 122 29993
+ 29999 1046
+ 1 1046
= 30000 30001
= 29999 1
* 15980 250
* 1411 1
* 17 663
= 30005 30006
spec 16216 17 16217
spec 30007 250 30008
* 69 250
* 719 387
= 30011 29878
refl 30010
law 30013
subst 30012 69 15980 15984 30014
= 1 30011
* 122 70
= 1230 30017
spec 29947 5 29948
spec 30018 250 30019
subst 30016 30010 29997 30020 30014
subst 30003 30010 30004 30015 30021
subst 30003 30004 29988 30009 30022
refl 29998
law 30024
subst 30002 29997 29988 30023 30025
+ 29993 1
* 122 30027
+ 29999 663
= 30028 30029
spec 29964 615 29965
spec 30030 137 30031
subst 29996 29998 29989 30026 30032
= 29851 1
+ 137 615
+ 1 250
= 3908 30036
spec 15 137 10794
spec 30037 615 30038
= 29851 3908
spec 29879 5 29880
refl 1340
law 30042
subst 30040 1339 615 30041 30043
subst 30034 30035 29991 30039 30044
subst 29983 1340 29991 30045 29985
subst 29853 29992 29989 30033 30046
subst 29990 29850 29989 30047 29985
+ 1409 29988
+ 1046 1
= 30050 30001
spec 15 1409 10794
spec 30051 29988 30052
= 29837 30050
= 29836 1
* 250 15980
* 387 1411
= 30057 1
* 5 22503
* 17 22037
= 30060 70
refl 30059
law 30062
subst 30061 22503 29776 29881 30063
* 615 17
* 29993 1
* 17 1427
= 30066 30067
spec 16216 250 16217
spec 30068 17 30069
* 1339 17
* 22520 122
= 30072 573
refl 30071
law 30074
subst 30073 1339 615 30041 30075
= 1 30072
* 22520 1
* 387 70
= 30078 30079
spec 29906 5 29907
spec 30080 17 30081
subst 30077 30071 30056 30082 30075
subst 30058 30071 30065 30076 30083
subst 30058 30065 30059 30070 30084
subst 30058 30059 29988 30064 30085
= 29836 1427
refl 29843
law 30088
subst 30087 69 15980 15984 30089
subst 30055 30056 29988 30086 30090
refl 29844
law 30092
subst 30054 29843 29988 30091 30093
subst 29849 30049 29989 30053 30094
subst 29849 29989 29850 30048 30095
subst 29849 29850 29846 29987 30096
mp 29847 29848 30097
intro 30098
mp 29841 29842 30099
intro 30100
mp 29835 10794 30101
intro 30102
gen 30103
mp 1344 10794 30104
intro 30105
dne 30106
mp 29824 10794 30107
intro 30108
gen 30109
mp 1347 10794 30110
intro 30111
dne 30112
intro 30113
gen 30114
gen 30115
gen 30116
gen 30117
mp 1424 29814 30118
intro 30119
+ 1133 29836
= 30121 29614
imp 30122 89
all 30123
imp 30124 89
spec 29628 69 10794
+ 156 29843
+ 719 29845
= 30127 30128
spec 30123 70 10794
= 30121 1
* 1340 17
* 29851 122
= 30133 1
* 1341 17
* 29855 122
= 30136 1
+ 21965 29860
= 1 30138
= 30138 1
+ 1 29860
= 30138 30141
spec 16154 17 16155
refl 30128
law 30144
subst 30142 719 1411 30143 30145
subst 30140 29846 29864 29922 30146
subst 30140 29864 29859 29869 30147
subst 30139 30128 29859 30148 30145
* 29925 17
* 29927 122
= 30151 1
+ 29886 719
* 388 122
+ 30154 21965
= 30155 1
+ 29858 719
* 122 387
* 5 30158
+ 30159 21965
+ 30159 1
= 30160 30161
refl 30157
law 30163
subst 30162 719 1411 30143 30164
+ 1 21965
= 30155 30166
= 30154 1
subst 30168 29875 29858 29884 29891
refl 30153
law 30170
subst 30167 29886 29858 30169 30171
subst 30156 30157 29859 30165 30172
* 29927 1
+ 29887 1373
= 30174 30175
* 17 474
+ 30177 5
* 30178 1
* 30177 1
+ 30180 59
= 30179 30181
all 30182
spec 80 29885 10794
spec 30183 122 30184
spec 30176 17 30185
subst 30152 30153 29859 30173 30186
= 30136 573
refl 30135
law 30189
subst 30188 1341 29925 29977 30190
subst 30137 30150 29859 30187 30191
subst 30137 29859 30128 30149 30192
= 30133 573
refl 30132
law 30195
subst 30194 1340 1341 10794 30196
subst 30134 30135 30128 30193 30197
= 1 30133
* 29991 17
* 29994 122
= 30201 1
+ 30065 156
* 29993 122
+ 30204 1133
= 30205 1
+ 29988 156
* 17 30158
+ 30208 1133
+ 30208 1
= 30209 30210
= 1278 29885
spec 66 137 10794
spec 30212 17 30213
refl 30207
law 30215
subst 30211 156 1409 30214 30216
+ 1 1133
= 30205 30218
= 30204 1
subst 30220 30059 29988 30064 30070
refl 30203
law 30222
subst 30219 30065 29988 30221 30223
subst 30206 30207 29989 30217 30224
* 29994 1
+ 30066 1278
= 30226 30227
* 122 474
+ 30229 5
* 30230 1
* 30229 1
+ 30232 59
= 30231 30233
all 30234
spec 80 615 10794
spec 30235 137 30236
spec 30228 17 30237
subst 30202 30203 29989 30225 30238
subst 30194 1340 29991 30045 30196
subst 30134 30200 29989 30239 30240
subst 30199 30132 29989 30241 30196
+ 1 29836
= 30121 30243
refl 30127
law 30245
subst 30244 156 1409 30214 30246
subst 30131 29844 30049 30094 30247
subst 30131 30049 29989 30053 30248
subst 30131 29989 30132 30242 30249
subst 30131 30132 30128 30198 30250
mp 30129 30130 30251
intro 30252
mp 30125 30126 30253
intro 30254
mp 29630 10794 30255
intro 30256
gen 30257
mp 1344 10794 30258
intro 30259
dne 30260
mp 29621 10794 30261
intro 30262
gen 30263
mp 1347 10794 30264
intro 30265
dne 30266
intro 30267
gen 30268
gen 30269
gen 30270
gen 30271
mp 1408 30120 30272
intro 30273
+ 137 1278
= 1349 30275
imp 30276 89
all 30277
imp 30278 89
imp 30279 89
all 30280
imp 30281 89
+ 250 1427
= 29855 30283
imp 30284 89
all 30285
imp 30286 89
imp 30287 89
all 30288
imp 30289 89
spec 30288 1 10794
= 1374 1372
spec 30277 5 10794
+ 137 22503
= 1 30294
refl 1372
law 30296
subst 30295 1372 1374 10794 30297
mp 30292 30293 30298
intro 30299
mp 30279 30291 30300
intro 30301
mp 30290 10794 30302
intro 30303
gen 30304
mp 1377 10794 30305
intro 30306
dne 30307
mp 30282 10794 30308
intro 30309
gen 30310
mp 1380 10794 30311
intro 30312
dne 30313
intro 30314
gen 30315
gen 30316
gen 30317
mp 1394 30274 30318
intro 30319
+ 122 1427
= 1426 30321
imp 30322 89
all 30323
imp 30324 89
imp 30325 89
all 30326
imp 30327 89
+ 137 4250
= 29692 30329
imp 30330 89
all 30331
imp 30332 89
imp 30333 89
all 30334
imp 30335 89
+ 250 4248
= 30337 30329
imp 30338 89
all 30339
imp 30340 89
imp 30341 89
all 30342
+ 250 12994
= 29711 30344
imp 30345 89
all 30346
imp 30347 89
imp 30348 89
all 30349
imp 30350 89
+ 526 2424
+ 387 3194
= 30352 30353
imp 30354 89
all 30355
imp 30356 89
imp 30357 89
all 30358
imp 30359 89
* 526 143
+ 474 30361
= 30362 30344
imp 30363 89
all 30364
imp 30365 89
spec 30358 145 10794
* 474 145
+ 387 30368
* 474 25
+ 137 30370
= 30369 30371
spec 30364 25 10794
= 30362 1
+ 387 22749
+ 30375 4248
+ 474 21364
* 526 17
+ 30377 30378
= 30379 1
+ 250 29719
+ 30381 4248
* 526 122
+ 387 30383
+ 30384 30378
= 30385 1
+ 30337 29719
+ 387 30378
+ 30388 30383
= 30389 1
+ 30329 29719
+ 29768 30383
= 30392 1
* 1 474
+ 30177 137
+ 30394 30395
* 526 145
+ 250 30397
= 1 30398
= 30398 1
+ 30394 30177
+ 137 30401
* 122 526
+ 527 30403
+ 250 30404
= 30405 1
+ 137 30177
+ 30394 30407
+ 250 30403
+ 527 30409
+ 527 1
= 30410 30411
spec 30037 30177 30038
refl 30408
law 30414
subst 30412 30407 30395 30413 30415
+ 250 30411
+ 527 3908
= 30417 30418
+ 387 8
+ 5 4033
= 30420 30421
all 30422
spec 34 137 10794
spec 30423 30394 30424
spec 30419 30177 30425
subst 30406 30408 30396 30416 30426
= 30398 3908
= 30397 1
* 474 42
+ 5 122
* 526 30431
= 30432 1
+ 4250 29719
+ 13092 30383
= 30435 1
+ 30394 29719
+ 527 30383
= 30438 30411
* 1 526
= 12994 30440
spec 66 474 10794
spec 30441 17 30442
refl 30437
law 30444
subst 30439 29719 30177 30443 30445
+ 1 30383
= 30435 30447
spec 30441 1 30442
refl 30434
law 30450
subst 30448 4250 30394 30449 30451
subst 30436 30437 30401 30446 30452
* 526 8
+ 13092 12994
= 30454 30455
* 996 8
+ 2424 3194
= 30457 30458
all 30459
spec 74 474 10794
spec 30460 1 30461
spec 30456 17 30462
subst 30433 30434 30401 30453 30463
= 30397 12994
+ 1 122
= 123 30466
spec 15 17 10794
spec 30467 1 30468
refl 30370
law 30470
subst 30465 25 42 30469 30471
subst 30429 30430 30401 30464 30472
refl 30371
law 30474
subst 30428 30370 30401 30473 30475
subst 30400 30402 30396 30427 30476
subst 30399 30371 30396 30477 30475
+ 30394 137
+ 30479 30177
+ 527 250
+ 30481 30403
= 30482 1
+ 30481 1
= 30484 30418
* 17 996
+ 30486 5
+ 30487 1
+ 30486 8
= 30488 30489
all 30490
spec 23 30394 10794
spec 30491 137 30492
spec 30485 30177 30493
subst 30483 30408 30396 30416 30494
+ 30479 29719
+ 30481 30383
= 30497 30484
refl 30496
law 30499
subst 30498 29719 30177 30443 30500
= 30392 30447
= 29768 1
+ 137 30394
spec 30037 30394 30038
= 29768 3908
refl 30329
law 30507
subst 30506 4250 30394 30449 30508
subst 30503 30504 30479 30505 30509
refl 30391
law 30511
subst 30502 30329 30479 30510 30512
subst 30393 30496 30480 30501 30513
subst 30393 30480 30396 30495 30514
subst 30393 30396 30371 30478 30515
= 30389 30447
refl 30387
law 30518
subst 30517 30337 30329 10794 30519
subst 30390 30391 30371 30516 30520
+ 30177 250
+ 475 30522
= 1 30389
+ 475 250
+ 30525 30177
* 17 526
+ 30527 387
+ 30528 30403
= 30529 1
+ 250 30177
+ 475 30531
+ 387 30403
+ 30527 30533
+ 30527 1
= 30534 30535
+ 1 387
= 4033 30537
spec 15 250 10794
spec 30538 30177 30539
refl 30532
law 30541
subst 30536 30531 30522 30540 30542
+ 30528 1
+ 30527 4033
= 30544 30545
* 122 996
+ 30547 5
+ 30548 1
+ 30547 8
= 30549 30550
all 30551
spec 23 475 10794
spec 30552 250 30553
spec 30546 30177 30554
subst 30530 30532 30523 30543 30555
+ 30525 29719
+ 30528 30383
= 30558 30544
refl 30557
law 30560
subst 30559 29719 30177 30443 30561
= 30388 1
+ 250 475
spec 30538 475 30539
= 30388 4033
spec 30441 5 30442
refl 30337
law 30568
subst 30566 4248 475 30567 30569
subst 30563 30564 30525 30565 30570
subst 30517 30337 30525 30571 30519
subst 30390 30557 30526 30562 30572
subst 30390 30526 30523 30556 30573
subst 30524 30387 30523 30574 30519
+ 30522 475
+ 30403 387
+ 30577 30527
= 30578 1
+ 30177 30525
+ 30403 30535
+ 30403 1
+ 30527 30582
= 30581 30583
* 137 996
+ 30585 8
+ 30585 1
+ 5 30587
= 30586 30588
all 30589
spec 34 30177 10794
spec 30590 475 30591
spec 30584 250 30592
+ 30177 30564
+ 387 30527
+ 30403 30595
= 30596 30582
refl 30594
law 30598
subst 30597 30564 30525 30565 30599
+ 30577 1
+ 30403 4033
= 30601 30602
+ 30585 5
+ 30604 1
= 30605 30586
all 30606
spec 23 30177 10794
spec 30607 250 30608
spec 30603 475 30609
subst 30579 30594 30580 30600 30610
subst 30579 30580 30523 30593 30611
+ 30522 4248
+ 30577 30378
= 30614 30601
refl 30613
law 30616
subst 30615 4248 475 30567 30617
+ 1 30378
= 30385 30619
= 30384 1
= 30384 4033
refl 30381
law 30623
subst 30622 29719 30177 30443 30624
subst 30621 30531 30522 30540 30625
refl 30382
law 30627
subst 30620 30381 30522 30626 30628
subst 30386 30613 30576 30618 30629
subst 30386 30576 30523 30612 30630
subst 30386 30523 30387 30575 30631
subst 30386 30387 30371 30521 30632
= 30379 30619
refl 30376
law 30635
subst 30634 30375 30381 10794 30636
subst 30380 30382 30371 30633 30637
+ 30229 387
+ 475 30639
= 1 30379
+ 30639 475
* 137 526
+ 30643 474
+ 30644 30527
= 30645 1
+ 475 387
+ 30229 30647
+ 30643 30535
+ 30643 1
+ 30527 30650
= 30649 30651
* 250 996
+ 30653 8
+ 30653 1
+ 5 30655
= 30654 30656
all 30657
spec 34 30229 10794
spec 30658 475 30659
spec 30652 387 30660
+ 387 475
+ 30229 30662
+ 474 30527
+ 30643 30664
= 30665 30650
+ 1 474
= 1987 30667
spec 15 387 10794
spec 30668 475 30669
refl 30663
law 30671
subst 30666 30662 30647 30670 30672
+ 30644 1
+ 30643 1987
= 30674 30675
+ 30653 5
+ 30677 1
= 30678 30654
all 30679
spec 23 30229 10794
spec 30680 387 30681
spec 30676 475 30682
subst 30646 30663 30648 30673 30683
subst 30646 30648 30640 30661 30684
+ 30639 4248
+ 30644 30378
= 30687 30674
refl 30686
law 30689
subst 30688 4248 475 30567 30690
= 30377 1
+ 387 30229
spec 30668 30229 30669
= 30377 1987
spec 30441 122 30442
refl 30375
law 30697
subst 30695 22749 30229 30696 30698
subst 30692 30693 30639 30694 30699
subst 30634 30375 30639 30700 30636
subst 30380 30686 30642 30691 30701
subst 30380 30642 30640 30685 30702
subst 30641 30376 30640 30703 30636
+ 475 30229
+ 387 30705
+ 30527 30643
+ 474 30707
= 30708 1
+ 475 30693
+ 474 30643
+ 30527 30711
= 30712 30535
refl 30710
law 30714
subst 30713 30693 30639 30694 30715
+ 474 30535
+ 30527 1987
= 30717 30718
+ 526 8
+ 5 12953
= 30720 30721
all 30722
spec 34 387 10794
spec 30723 475 30724
spec 30719 30229 30725
subst 30709 30710 30640 30716 30726
= 30362 1987
= 30361 1
* 474 30431
+ 17 137
* 526 30731
= 30732 1
+ 4248 22749
+ 30378 21364
= 30735 1
+ 475 22749
+ 30527 21364
= 30738 30535
refl 30737
law 30740
subst 30739 22749 30229 30696 30741
+ 1 21364
= 30735 30743
refl 30734
law 30745
subst 30744 4248 475 30567 30746
subst 30736 30737 30705 30742 30747
* 526 25
+ 30378 12994
= 30749 30750
spec 30460 5 30461
spec 30751 122 30752
subst 30733 30734 30705 30748 30753
= 30361 12994
spec 28759 5 28760
refl 30368
law 30757
subst 30755 145 30431 30756 30758
subst 30729 30730 30705 30754 30759
refl 30369
law 30761
subst 30728 30368 30705 30760 30762
subst 30374 30706 30640 30727 30763
subst 30374 30640 30376 30704 30764
subst 30374 30376 30371 30638 30765
mp 30372 30373 30766
intro 30767
mp 30366 30367 30768
intro 30769
mp 30360 10794 30770
intro 30771
gen 30772
mp 30340 10794 30773
intro 30774
dne 30775
mp 30351 10794 30776
intro 30777
gen 30778
mp 30343 10794 30779
intro 30780
dne 30781
mp 30336 10794 30782
intro 30783
gen 30784
mp 1344 10794 30785
intro 30786
dne 30787
mp 30328 10794 30788
intro 30789
gen 30790
mp 1347 10794 30791
intro 30792
dne 30793
intro 30794
intro 30795
gen 30796
gen 30797
gen 30798
gen 30799
mp 1370 30320 30800
intro 30801
imp 1274 89
all 30803
spec 22379 5 22380
imp 22828 89
all 30806
imp 21324 89
all 30808
imp 30809 89
spec 1080 250 10794
spec 30810 137 30811
= 30180 250
imp 30813 89
all 30814
imp 30815 89
= 30180 1411
imp 30817 89
all 30818
imp 30819 89
* 30403 1
= 30821 158
imp 30822 89
all 30823
imp 30824 89
imp 30825 12998
imp 1229 30826
= 13544 1371
imp 30828 89
all 30829
imp 30830 89
imp 30831 1085
imp 3938 30832
all 30833
spec 1238 5 10794
spec 30834 387 30835
spec 30827 17 30836
= 250 1
spec 49 17 10794
subst 24899 0 5 29281 30839
= 1 1411
refl 15980
law 30842
subst 30841 15980 137 10794 30843
subst 30838 15980 0 30840 30844
mp 2929 10794 30845
intro 30846
mp 1519 30837 30847
= 30821 5
imp 30849 89
all 30850
imp 30851 89
subst 30852 137 15980 30844 10794
mp 30820 30848 30853
mp 24266 10794 30854
intro 30855
= 30180 5
imp 30857 89
all 30858
imp 30859 89
= 30821 17
imp 30861 89
all 30862
imp 30863 89
imp 1085 30852
imp 30864 30865
* 30585 1
= 30867 17
imp 30868 89
all 30869
imp 30870 89
= 30867 5
imp 30872 89
all 30873
imp 30874 89
imp 1085 30875
imp 30871 30876
all 30877
spec 1093 388 10794
spec 30878 1 30879
spec 30866 137 30880
= 179 2179
imp 30882 89
all 30883
imp 30884 89
imp 30885 4055
all 30886
all 30887
s 30585
+ 30889 1
s 469
* 30891 5
s 30892
= 30890 30893
imp 30894 89
all 30895
imp 30896 89
* 1 30893
+ 30898 30585
= 17 30899
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
imp 30897 30904
imp 30905 89
imp 30906 89
imp 30888 30907
imp 30908 89
imp 30909 89
imp 382 30910
imp 30911 89
imp 30912 89
all 30913
imp 30914 89
imp 30915 89
all 30916
imp 30917 89
= 249 387
imp 30919 89
all 30920
imp 30921 89
= 2320 474
imp 30923 89
all 30924
imp 30925 89
= 179 1878
imp 30927 89
all 30928
imp 30929 89
imp 30930 12871
all 30931
all 30932
* 250 1244
s 30934
+ 30935 1
s 1291
* 30937 5
s 30938
= 30936 30939
imp 30940 89
all 30941
imp 30942 89
* 1 30939
+ 30944 30934
= 17 30945
imp 30946 89
all 30947
imp 30948 89
imp 30949 89
imp 30943 30950
imp 30951 89
imp 30952 89
imp 30933 30953
imp 30954 89
imp 30955 89
imp 382 30956
imp 30957 89
imp 30958 89
all 30959
imp 30960 89
imp 30961 89
all 30962
imp 30963 89
imp 2316 12871
all 30965
all 30966
imp 30967 24520
imp 30968 89
imp 30969 89
imp 382 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
imp 30975 89
all 30976
imp 30977 89
imp 30978 30852
imp 30964 30979
imp 30926 30980
= 2285 526
imp 30982 89
all 30983
imp 30984 89
imp 1736 12974
all 30986
all 30987
s 2179
* 30989 5
s 30990
= 249 30991
imp 30992 89
all 30993
imp 30994 89
* 1 30991
+ 30996 137
= 17 30997
imp 30998 89
all 30999
imp 31000 89
imp 31001 89
imp 30995 31002
imp 31003 89
imp 31004 89
imp 30988 31005
imp 31006 89
imp 31007 89
imp 382 31008
imp 31009 89
imp 31010 89
all 31011
imp 31012 89
imp 31013 89
all 31014
imp 31015 89
imp 2264 12974
all 31017
all 31018
imp 31019 3230
imp 31020 89
imp 31021 89
imp 382 31022
imp 31023 89
imp 31024 89
all 31025
imp 31026 89
imp 31027 89
all 31028
imp 31029 89
imp 31030 1085
imp 31016 31031
imp 30985 31032
all 31033
imp 2972 13399
all 31035
all 31036
s 1878
* 31038 5
s 31039
= 249 31040
imp 31041 89
all 31042
imp 31043 89
* 1 31040
+ 31045 137
= 17 31046
imp 31047 89
all 31048
imp 31049 89
imp 31050 89
imp 31044 31051
imp 31052 89
imp 31053 89
imp 31037 31054
imp 31055 89
imp 31056 89
imp 382 31057
imp 31058 89
imp 31059 89
all 31060
imp 31061 89
imp 31062 89
all 31063
imp 31064 89
imp 13460 1085
imp 31065 31066
imp 28823 31067
all 31068
all 31069
imp 13597 1194
imp 31071 89
imp 31072 89
imp 382 31073
imp 31074 89
imp 31075 89
all 31076
imp 31077 89
imp 31078 89
all 31079
imp 31080 89
imp 3517 1085
imp 31081 31082
imp 142 31083
all 31084
all 31085
all 31086
spec 1226 387 10794
spec 31087 271 31088
spec 31070 250 31089
spec 31034 388 31090
spec 30981 1 31091
= 4033 137
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
spec 24621 122 24622
mp 31097 31098 10794
mp 30922 31092 31099
imp 4155 1194
imp 31101 89
imp 31102 89
imp 382 31103
imp 31104 89
imp 31105 89
all 31106
imp 31107 89
imp 31108 89
all 31109
imp 31110 89
imp 1287 12871
all 31112
all 31113
imp 31114 1307
imp 31115 89
imp 31116 89
imp 382 31117
imp 31118 89
imp 31119 89
all 31120
imp 31121 89
imp 31122 89
all 31123
imp 31124 89
* 122 1244
s 31126
+ 31127 1
= 31128 30939
imp 31129 89
all 31130
imp 31131 89
+ 30944 31126
= 17 31133
imp 31134 89
all 31135
imp 31136 89
imp 31137 89
imp 31132 31138
imp 31139 89
imp 31140 89
imp 30933 31141
imp 31142 89
imp 31143 89
imp 382 31144
imp 31145 89
imp 31146 89
all 31147
imp 31148 89
imp 31149 89
all 31150
imp 31151 89
imp 31125 31152
imp 473 12974
all 31154
all 31155
* 122 1915
s 31157
+ 31158 1
= 31159 496
imp 31160 89
all 31161
imp 31162 89
+ 501 31157
= 17 31164
imp 31165 89
all 31166
imp 31167 89
imp 31168 89
imp 31163 31169
imp 31170 89
imp 31171 89
imp 31156 31172
imp 31173 89
imp 31174 89
imp 382 31175
imp 31176 89
imp 31177 89
all 31178
imp 31179 89
imp 31180 89
all 31181
imp 31182 89
imp 22125 31183
all 31184
spec 1075 387 10794
spec 31185 122 31186
spec 31153 5 31187
mp 31111 31188 10794
mp 30918 31100 31189
mp 22828 31190 10794
mp 30860 30881 31191
imp 30978 19341
spec 31193 1 10794
mp 22828 31194 10794
mp 738 31192 31195
mp 30816 30856 31196
intro 31197
imp 31125 4070
spec 31199 5 10794
mp 31111 31200 10794
mp 25243 31198 31201
mp 89 10794 31202
intro 31203
gen 31204
mp 30807 30812 31205
intro 31206
dne 31207
mp 89 10794 31208
intro 31209
gen 31210
mp 30804 30805 31211
intro 31212
dne 31213
intro 31214
dne 31215
intro 31216
mp 1325 10794 31217
imp 4166 89
all 31219
spec 30810 17 30811
= 70 250
imp 31222 89
all 31223
imp 31224 89
= 1373 17
imp 31226 89
all 31227
imp 31228 89
imp 1085 2906
imp 31229 31230
all 31231
spec 1093 5 10794
spec 31232 1 31233
spec 1091 137 31234
imp 22804 2383
imp 31236 89
imp 31237 89
imp 382 31238
imp 31239 89
imp 31240 89
all 31241
imp 31242 89
imp 31243 89
all 31244
imp 31245 89
= 1987 250
imp 31247 89
all 31248
imp 31249 89
imp 30967 2333
imp 31251 89
imp 31252 89
imp 382 31253
imp 31254 89
imp 31255 89
all 31256
imp 31257 89
imp 31258 89
all 31259
imp 31260 89
imp 31125 1089
imp 31261 31262
imp 31250 31263
= 12953 387
imp 31265 89
all 31266
imp 31267 89
= 249 2287
imp 31269 89
all 31270
imp 31271 89
+ 2292 137
= 17 31273
imp 31274 89
all 31275
imp 31276 89
imp 31277 89
imp 31272 31278
imp 31279 89
imp 31280 89
imp 31019 31281
imp 31282 89
imp 31283 89
imp 382 31284
imp 31285 89
imp 31286 89
all 31287
imp 31288 89
imp 31289 89
all 31290
imp 31291 89
imp 2348 12974
all 31293
all 31294
imp 31295 22817
imp 31296 89
imp 31297 89
imp 382 31298
imp 31299 89
imp 31300 89
all 31301
imp 31302 89
imp 31303 89
all 31304
imp 31305 89
imp 31306 1085
imp 31292 31307
imp 31268 31308
all 31309
imp 4716 13399
all 31311
all 31312
= 249 2743
imp 31314 89
all 31315
imp 31316 89
+ 2748 137
= 17 31318
imp 31319 89
all 31320
imp 31321 89
imp 31322 89
imp 31317 31323
imp 31324 89
imp 31325 89
imp 31313 31326
imp 31327 89
imp 31328 89
imp 382 31329
imp 31330 89
imp 31331 89
all 31332
imp 31333 89
imp 31334 89
all 31335
imp 31336 89
imp 31337 31066
imp 2423 31338
all 31339
all 31340
spec 31087 250 31088
spec 31341 122 31342
spec 31310 5 31343
spec 31264 1 31344
mp 31096 31345 10794
mp 31246 31346 10794
mp 4166 31347 10794
mp 1085 31235 31348
spec 736 17 10794
spec 31199 1 10794
mp 4166 31351 10794
mp 3931 31350 31352
intro 31353
mp 738 31349 31354
mp 31225 10794 31355
intro 31356
gen 31357
mp 31220 31221 31358
intro 31359
dne 31360
intro 31361
gen 31362
intro 31363
mp 1326 31218 31364
intro 31365
intro 31366
intro 31367
intro 31368
intro 31369
gen 31370
gen 31371
gen 31372
gen 31373
gen 31374
mp 1338 30802 31375
intro 31376
spec 665 1 10794
= 137 203
imp 31379 89
all 31380
spec 208 122 10794
mp 3938 31382 10794
* 158 203
= 31384 230
* 156 203
* 122 203
= 31386 31387
= 156 122
imp 31388 31389
* 1133 203
= 31391 231
= 1133 5
imp 31392 31393
all 31394
spec 239 158 10794
spec 31395 17 31396
spec 31390 1 31397
= 13544 663
* 156 250
= 31400 1
* 21965 5
* 4348 17
= 31403 1
subst 31404 156 1409 30214 10794
* 5 29816
= 1 31403
* 29816 5
* 29827 17
= 31409 1
* 122 16161
* 137 29776
= 31412 1
* 16144 137
spec 16231 137 16232
* 158 137
= 31400 29885
refl 31416
law 31418
subst 31417 158 16144 16156 31419
= 1 31400
* 137 70
= 13544 31422
spec 16182 5 16183
spec 31423 137 31424
subst 31421 31416 31411 31425 31419
subst 31413 31416 31414 31420 31426
subst 31413 31414 31406 31415 31427
* 122 1371
* 137 22503
= 31430 1373
spec 30212 5 30213
refl 31429
law 31433
subst 31431 1371 16161 31432 31434
* 29827 1
* 137 1278
= 31436 31437
spec 16182 137 16183
spec 31438 5 31439
subst 31410 31429 31411 31435 31440
subst 31410 31411 31406 31428 31441
= 31403 3930
spec 30212 122 30213
refl 31402
law 31445
subst 31443 21965 29816 31444 31446
subst 31404 31408 31406 31442 31447
subst 31407 31402 31406 31448 31446
subst 31401 31414 31406 31415 31420
subst 31401 31406 31402 31449 31450
subst 31401 31402 1409 31405 31451
subst 31399 137 203 10794 31452
mp 31385 31398 31453
mp 21450 10794 31454
intro 31455
gen 31456
mp 31381 31383 31457
intro 31458
dne 31459
mp 1082 31378 31460
intro 31461
mp 667 10794 31462
intro 31463
gen 31464
mp 1233 10794 31465
intro 31466
dne 31467
intro 31468
intro 31469
gen 31470
gen 31471
gen 31472
mp 1239 31377 31473
intro 31474
spec 30810 1 30811
imp 4058 22790
imp 31477 89
imp 31478 89
imp 382 31479
imp 31480 89
imp 31481 89
all 31482
imp 31483 89
imp 31484 89
all 31485
imp 31486 89
= 22039 1293
imp 31488 89
all 31489
imp 31490 89
+ 1298 22037
= 17 31492
imp 31493 89
all 31494
imp 31495 89
imp 31496 89
imp 31491 31497
imp 31498 89
imp 31499 89
imp 4058 31500
imp 31501 89
imp 31502 89
imp 382 31503
imp 31504 89
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
all 31509
imp 31510 89
* 474 137
s 31512
+ 31513 1
= 31514 2369
imp 31515 89
all 31516
imp 31517 89
+ 2374 31512
= 17 31519
imp 31520 89
all 31521
imp 31522 89
imp 31523 89
imp 31518 31524
imp 31525 89
imp 31526 89
imp 24244 31527
imp 31528 89
imp 31529 89
imp 382 31530
imp 31531 89
imp 31532 89
all 31533
imp 31534 89
imp 31535 89
all 31536
imp 31537 89
= 1371 1
imp 24255 31539
imp 31538 31540
imp 24507 17917
imp 31542 89
imp 31543 89
imp 382 31544
imp 31545 89
imp 31546 89
all 31547
imp 31548 89
imp 31549 89
all 31550
imp 31551 89
imp 24531 114
imp 31552 31553
all 31554
imp 13449 597
imp 31556 89
imp 31557 89
imp 382 31558
imp 31559 89
imp 31560 89
all 31561
imp 31562 89
imp 31563 89
all 31564
imp 31565 89
imp 13460 114
imp 31566 31567
all 31568
all 31569
spec 613 387 10794
spec 31570 137 31571
spec 31555 663 31572
spec 31541 17 31573
imp 862 12871
all 31575
all 31576
s 28552
= 31514 31578
imp 31579 89
all 31580
imp 31581 89
* 1 31578
+ 31583 31512
= 17 31584
imp 31585 89
all 31586
imp 31587 89
imp 31588 89
imp 31582 31589
imp 31590 89
imp 31591 89
imp 31577 31592
imp 31593 89
imp 31594 89
imp 382 31595
imp 31596 89
imp 31597 89
all 31598
imp 31599 89
imp 31600 89
all 31601
imp 31602 89
+ 1915 474
= 179 31604
imp 31605 89
all 31606
imp 31607 89
imp 31608 12871
all 31609
all 31610
s 25598
* 31612 5
s 31613
= 22751 31614
imp 31615 89
all 31616
imp 31617 89
* 1 31614
+ 31619 22749
= 17 31620
imp 31621 89
all 31622
imp 31623 89
imp 31624 89
imp 31618 31625
imp 31626 89
imp 31627 89
imp 31611 31628
imp 31629 89
imp 31630 89
imp 382 31631
imp 31632 89
imp 31633 89
all 31634
imp 31635 89
imp 31636 89
all 31637
imp 31638 89
imp 12927 31639
s 30383
+ 31641 1
= 31642 22840
imp 31643 89
all 31644
imp 31645 89
+ 22845 30383
= 17 31647
imp 31648 89
all 31649
imp 31650 89
imp 31651 89
imp 31646 31652
imp 31653 89
imp 31654 89
imp 22836 31655
imp 31656 89
imp 31657 89
imp 382 31658
imp 31659 89
imp 31660 89
all 31661
imp 31662 89
imp 31663 89
all 31664
imp 31665 89
imp 22125 31666
all 31667
= 2285 2369
imp 31669 89
all 31670
imp 31671 89
+ 2374 387
= 17 31673
imp 31674 89
all 31675
imp 31676 89
imp 31677 89
imp 31672 31678
imp 31679 89
imp 31680 89
imp 22804 31681
imp 31682 89
imp 31683 89
imp 382 31684
imp 31685 89
imp 31686 89
all 31687
imp 31688 89
imp 31689 89
all 31690
imp 31691 89
+ 1966 387
= 179 31693
imp 31694 89
all 31695
imp 31696 89
imp 31697 13399
all 31698
all 31699
+ 1915 137
s 31701
* 31702 5
s 31703
= 1135 31704
imp 31705 89
all 31706
imp 31707 89
* 1 31704
+ 31709 1133
= 17 31710
imp 31711 89
all 31712
imp 31713 89
imp 31714 89
imp 31708 31715
imp 31716 89
imp 31717 89
imp 31700 31718
imp 31719 89
imp 31720 89
imp 382 31721
imp 31722 89
imp 31723 89
all 31724
imp 31725 89
imp 31726 89
all 31727
imp 31728 89
imp 22883 31729
all 31730
all 31731
imp 30978 31732
imp 957 3503
all 31734
all 31735
imp 31736 1034
imp 31737 89
imp 31738 89
imp 382 31739
imp 31740 89
imp 31741 89
all 31742
imp 31743 89
imp 31744 89
all 31745
imp 31746 89
imp 1129 3503
all 31748
all 31749
imp 31750 1153
imp 31751 89
imp 31752 89
imp 382 31753
imp 31754 89
imp 31755 89
all 31756
imp 31757 89
imp 31758 89
all 31759
imp 31760 89
imp 31747 31761
all 31762
all 31763
imp 22125 31764
all 31765
spec 1170 387 10794
spec 31766 250 31767
spec 31733 122 31768
mp 31692 31769 10794
spec 31668 5 31770
spec 31640 1 31771
mp 21097 31772 10794
subst 31603 826 137 10794 31773
mp 31511 31574 31774
mp 31487 31775 10794
= 663 663
= 1373 1371
imp 31778 89
spec 31779 1 10794
refl 663
law 31781
mp 31777 31780 31782
intro 31783
subst 1282 663 17 31776 31784
mp 19333 10794 31785
intro 31786
gen 31787
mp 22378 31476 31788
intro 31789
dne 31790
mp 667 10794 31791
intro 31792
gen 31793
mp 141 10794 31794
intro 31795
dne 31796
intro 31797
intro 31798
intro 31799
gen 31800
gen 31801
gen 31802
gen 31803
gen 31804
mp 1227 31475 31805
intro 31806
imp 473 1110
all 31808
all 31809
imp 31810 510
imp 31811 89
imp 31812 89
imp 382 31813
imp 31814 89
imp 31815 89
all 31816
imp 31817 89
imp 31818 89
all 31819
imp 31820 89
+ 526 469
= 179 31822
imp 31823 89
all 31824
imp 31825 89
imp 31826 1110
all 31827
all 31828
+ 387 248
s 31830
* 31831 5
s 31832
= 1135 31833
imp 31834 89
all 31835
imp 31836 89
* 1 31833
+ 31838 1133
= 17 31839
imp 31840 89
all 31841
imp 31842 89
imp 31843 89
imp 31837 31844
imp 31845 89
imp 31846 89
imp 31829 31847
imp 31848 89
imp 31849 89
imp 382 31850
imp 31851 89
imp 31852 89
all 31853
imp 31854 89
imp 31855 89
all 31856
imp 31857 89
imp 31821 31858
all 31859
imp 1166 31860
all 31861
imp 24417 424
imp 31863 89
imp 31864 89
imp 382 31865
imp 31866 89
imp 31867 89
all 31868
imp 31869 89
imp 31870 89
all 31871
imp 31872 89
+ 474 0
= 179 31874
imp 31875 89
all 31876
imp 31877 89
imp 31878 542
all 31879
all 31880
+ 250 0
s 31882
* 31883 5
s 31884
= 21967 31885
imp 31886 89
all 31887
imp 31888 89
* 1 31885
+ 31890 21965
= 17 31891
imp 31892 89
all 31893
imp 31894 89
imp 31895 89
imp 31889 31896
imp 31897 89
imp 31898 89
imp 31881 31899
imp 31900 89
imp 31901 89
imp 382 31902
imp 31903 89
imp 31904 89
all 31905
imp 31906 89
imp 31907 89
all 31908
imp 31909 89
imp 31873 31910
all 31911
ind 1166
+ 526 0
= 179 31914
imp 31915 89
all 31916
imp 31917 89
imp 31918 1110
all 31919
all 31920
+ 387 0
s 31922
* 31923 5
s 31924
= 411 31925
imp 31926 89
all 31927
imp 31928 89
* 1 31925
+ 31930 122
= 17 31931
imp 31932 89
all 31933
imp 31934 89
imp 31935 89
imp 31929 31936
imp 31937 89
imp 31938 89
imp 31921 31939
imp 31940 89
imp 31941 89
imp 382 31942
imp 31943 89
imp 31944 89
all 31945
imp 31946 89
imp 31947 89
all 31948
imp 31949 89
imp 24187 436
spec 438 122 10794
spec 31951 1 31952
mp 31873 31953 10794
subst 1491 1 51 31954 13364
subst 27946 51 1 31955 13371
subst 27906 59 5 31956 22172
imp 862 1110
all 31958
all 31959
= 2320 31578
imp 31961 89
all 31962
imp 31963 89
+ 31583 250
= 17 31965
imp 31966 89
all 31967
imp 31968 89
imp 31969 89
imp 31964 31970
imp 31971 89
imp 31972 89
imp 31960 31973
imp 31974 89
imp 31975 89
imp 382 31976
imp 31977 89
imp 31978 89
all 31979
imp 31980 89
imp 31981 89
all 31982
imp 31983 89
+ 17 0
= 1 28765
add0 17
law 31987
refl 31985
law 31989
subst 31986 31985 17 31988 31990
subst 31984 17 31985 31991 10794
subst 31950 5 59 31957 31992
intro 31993
gen 31994
mp 31912 31913 31995
= 5 29885
imp 31997 89
imp 1274 31998
imp 31999 89
imp 32000 89
all 32001
= 179 1291
imp 32003 89
all 32004
imp 32005 89
imp 32006 1260
all 32007
all 32008
s 251
* 32010 5
s 32011
= 411 32012
imp 32013 89
all 32014
imp 32015 89
* 1 32012
+ 32017 122
= 17 32018
imp 32019 89
all 32020
imp 32021 89
imp 32022 89
imp 32016 32023
imp 32024 89
imp 32025 89
imp 32009 32026
imp 32027 89
imp 32028 89
imp 382 32029
imp 32030 89
imp 32031 89
all 32032
imp 32033 89
imp 32034 89
all 32035
imp 32036 89
= 5 29878
imp 32038 89
imp 4166 32039
imp 32040 89
imp 32041 89
all 32042
imp 32043 89
imp 32037 32044
imp 473 4055
all 32046
all 32047
imp 32048 510
imp 32049 89
imp 32050 89
imp 382 32051
imp 32052 89
imp 32053 89
all 32054
imp 32055 89
imp 32056 89
all 32057
imp 32058 89
= 5 30394
imp 32060 89
imp 12927 32061
imp 32062 89
imp 32063 89
all 32064
imp 32065 89
imp 32059 32066
all 32067
spec 583 137 10794
spec 32068 5 32069
spec 32045 1 32070
mp 31821 32071 10794
+ 996 1291
= 179 32073
imp 32074 89
all 32075
imp 32076 89
imp 32077 1260
all 32078
all 32079
+ 474 251
s 32081
* 32082 5
s 32083
= 22586 32084
imp 32085 89
all 32086
imp 32087 89
* 1 32084
+ 32089 13843
= 17 32090
imp 32091 89
all 32092
imp 32093 89
imp 32094 89
imp 32088 32095
imp 32096 89
imp 32097 89
imp 32080 32098
imp 32099 89
imp 32100 89
imp 382 32101
imp 32102 89
imp 32103 89
all 32104
imp 32105 89
imp 32106 89
all 32107
imp 32108 89
+ 1244 2179
= 179 32110
imp 32111 89
all 32112
imp 32113 89
imp 32114 4055
all 32115
all 32116
s 31822
* 32118 5
s 32119
= 411 32120
imp 32121 89
all 32122
imp 32123 89
* 1 32120
+ 32125 122
= 17 32126
imp 32127 89
all 32128
imp 32129 89
imp 32130 89
imp 32124 32131
imp 32132 89
imp 32133 89
imp 32117 32134
imp 32135 89
imp 32136 89
imp 382 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
imp 32142 89
all 32143
imp 32144 89
* 663 250
* 1371 387
= 32147 1
* 122 29885
* 137 388
= 32150 1373
subst 1695 5 29885 10794 24896
refl 32149
law 32153
subst 32151 29885 5 32152 32154
* 1 1046
= 1 32150
= 32150 1
* 573 250
spec 16164 250 16166
= 32147 29878
refl 32146
law 32162
subst 32161 663 573 16171 32163
= 1 32147
spec 16178 250 16184
subst 32165 32146 32149 32166 32163
subst 32158 32146 32159 32164 32167
subst 32158 32159 32156 32160 32168
subst 32157 32149 32156 32169 32154
subst 32148 32159 32156 32160 32164
subst 32148 32156 32149 32170 32171
subst 32148 32149 158 32155 32172
imp 862 4055
all 32174
all 32175
* 31512 996
s 32177
+ 32178 1
= 32179 31578
imp 32180 89
all 32181
imp 32182 89
+ 31583 32177
= 17 32184
imp 32185 89
all 32186
imp 32187 89
imp 32188 89
imp 32183 32189
imp 32190 89
imp 32191 89
imp 32176 32192
imp 32193 89
imp 32194 89
imp 382 32195
imp 32196 89
imp 32197 89
all 32198
imp 32199 89
imp 32200 89
all 32201
imp 32202 89
s 143
+ 137 178
s 5086
= 32206 1
+ 51 30731
+ 250 271
= 1 32209
= 32209 1
+ 51 17
+ 137 32212
+ 250 28729
= 32214 1
+ 51 143
+ 51 5086
= 32217 440
spec 30037 17 30038
refl 32216
law 32220
subst 32218 143 30731 32219 32221
+ 250 440
+ 51 3908
= 32223 32224
spec 30423 51 30424
spec 32225 17 32226
subst 32215 32216 32208 32222 32227
= 32209 3908
= 271 1
+ 17 51
spec 30467 51 30468
= 1 3815
= 3815 1
s 31985
= 28766 203
refl 32235
law 32237
subst 32236 31985 17 31988 32238
addS 17 0
law 32240
subst 32234 32235 178 32239 32241
refl 32231
law 32243
subst 32233 32231 178 32242 32244
subst 32230 32231 32212 32232 32245
refl 32205
law 32247
subst 32229 178 32212 32246 32248
subst 32211 32213 32208 32228 32249
subst 32210 32205 32208 32250 32248
+ 30731 51
+ 122 250
+ 32253 51
= 32254 1
+ 17 28731
+ 122 440
+ 51 123
= 32257 32258
+ 137 8
+ 5 138
= 32260 32261
all 32262
spec 34 17 10794
spec 32263 51 32264
spec 32259 137 32265
+ 17 28762
+ 250 51
+ 122 32268
= 32269 123
spec 30037 51 30038
refl 32267
law 32272
subst 32270 28762 28731 32271 32273
+ 32253 1
+ 122 3908
= 32275 32276
+ 137 5
+ 32278 1
= 32279 32260
all 32280
spec 23 17 10794
spec 32281 137 32282
spec 32277 51 32283
subst 32255 32267 32256 32274 32284
subst 32255 32256 32208 32266 32285
s 30731
= 1 32254
+ 30731 0
s 32289
+ 32253 0
s 32291
= 32292 203
add0 30731
law 32294
refl 32290
law 32296
subst 32293 32289 30731 32295 32297
addS 30731 0
law 32299
subst 32255 32290 32287 32298 32300
refl 32252
law 32302
subst 32288 32252 32287 32301 32303
= 32206 203
refl 32204
law 32306
subst 32305 143 30731 32219 32307
subst 32207 32287 32252 32304 32308
subst 32207 32252 32208 32286 32309
subst 32207 32208 32205 32251 32310
+ 996 474
= 179 32312
imp 32313 89
all 32314
imp 32315 89
imp 32316 1260
all 32317
all 32318
s 11120
* 32320 5
s 32321
= 22039 32322
imp 32323 89
all 32324
imp 32325 89
* 1 32322
+ 32327 22037
= 17 32328
imp 32329 89
all 32330
imp 32331 89
imp 32332 89
imp 32326 32333
imp 32334 89
imp 32335 89
imp 32319 32336
imp 32337 89
imp 32338 89
imp 382 32339
imp 32340 89
imp 32341 89
all 32342
imp 32343 89
imp 32344 89
all 32345
imp 32346 89
+ 1244 526
= 179 32348
imp 32349 89
all 32350
imp 32351 89
imp 32352 4055
all 32353
all 32354
s 1125
* 32356 5
s 32357
= 411 32358
imp 32359 89
all 32360
imp 32361 89
* 1 32358
+ 32363 122
= 17 32364
imp 32365 89
all 32366
imp 32367 89
imp 32368 89
imp 32362 32369
imp 32370 89
imp 32371 89
imp 32355 32372
imp 32373 89
imp 32374 89
imp 382 32375
imp 32376 89
imp 32377 89
all 32378
imp 32379 89
imp 32380 89
all 32381
imp 32382 89
s 32348
= 179 32384
imp 32385 89
all 32386
imp 32387 89
imp 32388 4055
all 32389
all 32390
s 30547
+ 32392 1
s 32356
* 32394 5
s 32395
= 32393 32396
imp 32397 89
all 32398
imp 32399 89
* 1 32396
+ 32401 30547
= 17 32402
imp 32403 89
all 32404
imp 32405 89
imp 32406 89
imp 32400 32407
imp 32408 89
imp 32409 89
imp 32391 32410
imp 32411 89
imp 32412 89
imp 382 32413
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
imp 32418 89
all 32419
imp 32420 89
imp 32383 32421
imp 473 12871
all 32423
all 32424
= 31128 496
imp 32426 89
all 32427
imp 32428 89
+ 501 31126
= 17 32430
imp 32431 89
all 32432
imp 32433 89
imp 32434 89
imp 32429 32435
imp 32436 89
imp 32437 89
imp 32425 32438
imp 32439 89
imp 32440 89
imp 382 32441
imp 32442 89
imp 32443 89
all 32444
imp 32445 89
imp 32446 89
all 32447
imp 32448 89
imp 21324 32449
all 32450
spec 1075 250 10794
spec 32451 143 32452
spec 32422 663 32453
= 22751 32358
imp 32455 89
all 32456
imp 32457 89
+ 32363 22749
= 17 32459
imp 32460 89
all 32461
imp 32462 89
imp 32463 89
imp 32458 32464
imp 32465 89
imp 32466 89
imp 32355 32467
imp 32468 89
imp 32469 89
imp 382 32470
imp 32471 89
imp 32472 89
all 32473
imp 32474 89
imp 32475 89
all 32476
imp 32477 89
imp 4166 32478
spec 32479 1 10794
mp 1274 32480 10794
mp 32347 32454 32481
subst 32203 32204 32205 32311 32482
subst 32145 32146 158 32173 32483
intro 32484
mp 31997 10794 10794
intro 32486
intro 32487
mp 31999 10794 32488
intro 32489
dne 32490
mp 31997 32485 32491
intro 32492
mp 1274 10794 10794
intro 32494
intro 32495
mp 31999 10794 32496
intro 32497
dne 32498
mp 1274 32493 32499
intro 32500
mp 32000 32501 10794
mp 32109 10794 32502
intro 32503
gen 32504
mp 32002 32072 32505
intro 32506
dne 32507
intro 32508
gen 32509
intro 32510
gen 32511
mp 31862 31996 32512
intro 32513
gen 32514
gen 32515
gen 32516
mp 1171 31807 32517
intro 32518
= 16177 17
spec 24098 59 10794
= 29843 1
* 22503 5
= 32523 1
= 32523 64
refl 16176
law 32526
subst 32525 1371 122 10794 32527
subst 32524 663 17 10794 32528
= 1 32523
* 22503 1
= 32531 29845
all 29902
spec 86 137 10794
spec 32533 5 32534
spec 32532 1 32535
subst 32530 16176 16177 32536 32527
subst 32522 16176 17 32529 32537
mp 32520 32521 32538
intro 32539
mp 24100 10794 32540
intro 32541
gen 32542
mp 666 10794 32543
intro 32544
dne 32545
mp 31229 10794 32546
intro 32547
gen 32548
mp 666 10794 32549
intro 32550
dne 32551
intro 32552
intro 32553
gen 32554
gen 32555
gen 32556
mp 1094 32519 32557
intro 32558
imp 521 89
all 32560
imp 32561 89
imp 1079 32562
all 32563
imp 435 89
all 32565
imp 32566 89
ind 1079
spec 32565 51 10794
spec 645 1 10794
mp 645 32569 32570
intro 32571
mp 32567 32568 32572
imp 32006 542
all 32574
all 32575
imp 32576 32026
imp 32577 89
imp 32578 89
imp 382 32579
imp 32580 89
imp 32581 89
all 32582
imp 32583 89
imp 32584 89
all 32585
imp 32586 89
imp 32587 89
all 32588
imp 32589 89
spec 32588 3930 10794
s 30158
+ 32592 1
= 32593 32012
imp 32594 89
all 32595
imp 32596 89
+ 32017 30158
= 17 32598
imp 32599 89
all 32600
imp 32601 89
imp 32602 89
imp 32597 32603
imp 32604 89
imp 32605 89
imp 32576 32606
imp 32607 89
imp 32608 89
imp 382 32609
imp 32610 89
imp 32611 89
all 32612
imp 32613 89
imp 32614 89
all 32615
imp 32616 89
imp 572 32617
s 30229
+ 32619 1
= 32620 496
imp 32621 89
all 32622
imp 32623 89
+ 501 30229
= 17 32625
imp 32626 89
all 32627
imp 32628 89
imp 32629 89
imp 32624 32630
imp 32631 89
imp 32632 89
imp 31810 32633
imp 32634 89
imp 32635 89
imp 382 32636
imp 32637 89
imp 32638 89
all 32639
imp 32640 89
imp 32641 89
all 32642
imp 32643 89
imp 1124 32644
all 32645
spec 1075 17 10794
spec 32646 5 32647
spec 32618 1 32648
mp 1045 32649 10794
mp 1072 32591 32650
intro 32651
mp 32590 10794 32652
intro 32653
gen 32654
mp 1078 10794 32655
intro 32656
dne 32657
intro 32658
gen 32659
mp 32564 32573 32660
gen 32661
mp 1081 32559 32662
intro 32663
s 29825
+ 32665 1
= 32666 32012
imp 32667 89
all 32668
imp 32669 89
+ 32017 29825
= 17 32671
imp 32672 89
all 32673
imp 32674 89
imp 32675 89
imp 32670 32676
imp 32677 89
imp 32678 89
imp 32576 32679
imp 32680 89
imp 32681 89
imp 382 32682
imp 32683 89
imp 32684 89
all 32685
imp 32686 89
imp 32687 89
all 32688
imp 32689 89
imp 30885 1110
all 32691
all 32692
* 250 474
s 32694
+ 32695 1
= 32696 30893
imp 32697 89
all 32698
imp 32699 89
+ 30898 32694
= 17 32701
imp 32702 89
all 32703
imp 32704 89
imp 32705 89
imp 32700 32706
imp 32707 89
imp 32708 89
imp 32693 32709
imp 32710 89
imp 32711 89
imp 382 32712
imp 32713 89
imp 32714 89
all 32715
imp 32716 89
imp 32717 89
all 32718
imp 32719 89
imp 2067 317
imp 30885 32721
all 32722
all 32723
imp 32724 89
imp 32708 32725
imp 32726 89
imp 32727 89
all 32728
imp 32729 89
imp 32730 89
all 32731
= 411 30939
imp 32733 89
all 32734
imp 32735 89
+ 30944 122
= 17 32737
imp 32738 89
all 32739
imp 32740 89
imp 32741 89
imp 32736 32742
imp 32743 89
imp 877 317
imp 30930 32745
all 32746
all 32747
imp 32748 89
imp 32744 32749
imp 32750 89
imp 32751 89
all 32752
imp 32753 89
imp 32754 89
all 32755
imp 32756 89
= 996 965
imp 32758 89
all 32759
imp 32760 89
imp 32761 89
imp 963 32762
imp 32763 89
imp 32764 317
imp 957 32765
all 32766
all 32767
imp 32768 89
imp 953 32769
imp 32770 89
imp 32771 89
all 32772
imp 32773 89
imp 32774 89
all 32775
imp 32776 89
all 32777
all 32778
spec 988 5 10794
spec 32779 1 32780
spec 986 271 32781
spec 32757 1409 32782
imp 30930 1260
all 32784
all 32785
* 387 526
s 32787
+ 32788 1
= 32789 30939
imp 32790 89
all 32791
imp 32792 89
+ 30944 32787
= 17 32794
imp 32795 89
all 32796
imp 32797 89
imp 32798 89
imp 32793 32799
imp 32800 89
imp 32801 89
imp 32786 32802
imp 32803 89
imp 32804 89
imp 382 32805
imp 32806 89
imp 32807 89
all 32808
imp 32809 89
imp 32810 89
all 32811
imp 32812 89
imp 1736 4055
all 32814
all 32815
* 474 996
s 32817
+ 32818 1
= 32819 30991
imp 32820 89
all 32821
imp 32822 89
+ 30996 32817
= 17 32824
imp 32825 89
all 32826
imp 32827 89
imp 32828 89
imp 32823 32829
imp 32830 89
imp 32831 89
imp 32816 32832
imp 32833 89
imp 32834 89
imp 382 32835
imp 32836 89
imp 32837 89
all 32838
imp 32839 89
imp 32840 89
all 32841
imp 32842 89
= 122 375
imp 32844 89
all 32845
imp 32846 89
imp 32847 89
imp 373 32848
imp 32849 89
= 250 310
imp 32851 89
all 32852
imp 32853 89
imp 32854 89
imp 308 32855
imp 32856 89
= 250 1252
imp 32858 89
all 32859
imp 32860 89
imp 32861 89
imp 1251 32862
imp 32863 89
imp 32857 32864
imp 30930 32865
all 32866
all 32867
= 122 32794
imp 32869 89
all 32870
imp 32871 89
imp 32872 89
imp 32793 32873
imp 32874 89
imp 32875 89
imp 32868 32876
imp 32877 89
imp 32878 89
imp 32850 32879
imp 32880 89
imp 32881 89
all 32882
imp 32883 89
spec 32841 5 10794
spec 32882 1 10794
= 367 1819
imp 32887 89
all 32888
imp 32889 89
+ 1824 51
= 137 32891
imp 32892 89
all 32893
imp 32894 89
imp 32895 89
imp 32890 32896
imp 32897 89
= 440 469
imp 32899 89
all 32900
imp 32901 89
= 440 1291
imp 32903 89
all 32904
imp 32905 89
= 7 3025
imp 32907 89
all 32908
imp 32909 89
+ 3030 5
= 250 32911
imp 32912 89
all 32913
imp 32914 89
imp 32915 89
imp 32910 32916
imp 32917 89
= 7 28429
imp 32919 89
all 32920
imp 32921 89
* 1 28429
+ 32923 5
= 122 32924
imp 32925 89
all 32926
imp 32927 89
imp 32928 89
imp 32922 32929
imp 32930 89
imp 32918 32931
imp 32906 32932
spec 32723 0 10794
spec 32933 51 32934
spec 444 250 10794
mp 32902 32935 32936
mp 32898 32937 10794
mp 382 10794 32938
= 5 474
imp 32940 89
* 391 250
s 32942
= 1097 32943
imp 32944 89
all 32945
imp 32946 89
* 1 32943
+ 32948 1095
= 387 32949
imp 32950 89
all 32951
imp 32952 89
imp 32953 89
imp 32947 32954
imp 32955 89
= 28897 2179
imp 32957 89
all 32958
imp 32959 89
= 1591 1878
imp 32961 89
all 32962
imp 32963 89
* 1590 137
s 32965
= 7 32966
imp 32967 89
all 32968
imp 32969 89
* 1 32966
+ 32971 5
= 250 32972
imp 32973 89
all 32974
imp 32975 89
imp 32976 89
imp 32970 32977
imp 32978 89
imp 1866 32979
imp 32964 32980
imp 972 2067
imp 1736 32982
all 32983
spec 32984 6 10794
spec 32981 30440 32985
= 1591 6
imp 32987 89
all 32988
imp 32989 89
imp 23041 32990
spec 185 6 10794
spec 32991 474 32992
mp 1175 32993 10794
mp 32960 32986 32994
= 7 1838
imp 32996 89
all 32997
imp 32998 89
+ 1843 5
= 474 33000
imp 33001 89
all 33002
imp 33003 89
imp 33004 89
imp 32999 33005
imp 33006 89
= 1247 1853
imp 33008 89
all 33009
imp 33010 89
+ 1858 1245
= 474 33012
imp 33013 89
all 33014
imp 33015 89
imp 33016 89
imp 33011 33017
imp 33018 89
imp 33007 33019
imp 3042 33020
* 391 474
s 33022
= 4042 33023
imp 33024 89
all 33025
imp 33026 89
* 1 33023
+ 33028 4040
= 526 33029
imp 33030 89
all 33031
imp 33032 89
imp 33033 89
imp 33027 33034
imp 33035 89
imp 972 33036
imp 2348 33037
all 33038
spec 33039 5 10794
spec 33021 1 33040
mp 1175 33041 10794
all 32984
imp 2972 1006
all 33044
all 33045
= 411 1878
imp 33047 89
all 33048
imp 33049 89
imp 358 33007
imp 33050 33051
imp 33046 33052
* 178 996
s 33054
= 7 33055
imp 33056 89
all 33057
imp 33058 89
* 1 33055
+ 33060 5
= 1244 33061
imp 33062 89
all 33063
imp 33064 89
imp 33065 89
imp 33059 33066
imp 33067 89
imp 33068 972
imp 23309 33069
all 33070
all 33071
imp 2067 972
imp 1736 33073
imp 33072 33074
all 33075
* 178 1244
s 33077
= 7 33078
imp 33079 89
all 33080
imp 33081 89
* 1 33078
+ 33083 5
= 1915 33084
imp 33085 89
all 33086
imp 33087 89
imp 33088 89
imp 33082 33089
imp 33090 89
imp 33091 1005
imp 862 33092
all 33093
all 33094
imp 877 1005
imp 1013 33096
imp 33095 33097
all 33098
all 33099
* 178 1915
s 33101
= 7 33102
imp 33103 89
all 33104
imp 33105 89
* 1 33102
+ 33107 5
= 1911 33108
imp 33109 89
all 33110
imp 33111 89
imp 33112 89
imp 33106 33113
imp 33114 89
= 1244 870
imp 33116 89
all 33117
imp 33118 89
imp 33119 89
imp 868 33120
imp 33121 89
imp 33115 33122
imp 862 33123
all 33124
all 33125
= 526 918
imp 33127 89
all 33128
imp 33129 89
imp 33130 89
imp 916 33131
imp 33132 89
imp 33133 33068
imp 1013 33134
imp 33126 33135
all 33136
all 33137
all 33138
* 178 1911
s 33140
= 7 33141
imp 33142 89
all 33143
imp 33144 89
* 1 33141
+ 33146 5
= 1966 33147
imp 33148 89
all 33149
imp 33150 89
imp 33151 89
imp 33145 33152
imp 33153 89
imp 33154 877
imp 862 33155
all 33156
all 33157
imp 1020 33091
imp 1013 33159
imp 33158 33160
all 33161
all 33162
all 33163
all 33164
= 1913 998
imp 33166 89
all 33167
imp 33168 89
imp 33169 89
imp 995 33170
imp 33171 89
imp 33172 877
imp 862 33173
all 33174
all 33175
= 1911 870
imp 33177 89
all 33178
imp 33179 89
imp 33180 89
imp 868 33181
imp 33182 89
imp 1020 33183
imp 1013 33184
imp 33176 33185
all 33186
all 33187
all 33188
all 33189
all 33190
spec 1029 250 10794
spec 33191 137 33192
spec 33165 122 33193
spec 33139 17 33194
spec 33100 1291 33195
spec 33076 5 33196
spec 33053 1 33197
mp 33043 33198 10794
mp 30885 33199 10794
mp 317 33200 10794
mp 2067 33042 33201
mp 32956 32995 33202
intro 33203
= 25 526
imp 33205 89
all 33206
imp 33207 89
imp 27941 23041
imp 131 33209
spec 220 5 10794
spec 33210 474 33211
spec 23287 474 23288
mp 30885 33213 10794
mp 33208 33212 33214
mp 32941 33215 10794
mp 1175 33204 33216
mp 1109 10794 33217
intro 33218
* 17 1244
s 33220
+ 33221 1
* 28963 137
s 33223
= 33222 33224
imp 33225 89
all 33226
imp 33227 89
* 1 33224
+ 33229 33220
= 250 33230
imp 33231 89
all 33232
imp 33233 89
imp 33234 89
imp 33228 33235
imp 33236 89
subst 1695 5 474 10794 24896
* 31038 137
s 33239
= 1247 33240
imp 33241 89
all 33242
imp 33243 89
* 1 33240
+ 33245 1245
= 250 33246
imp 33247 89
all 33248
imp 33249 89
imp 33250 89
imp 33244 33251
imp 33252 89
= 137 26911
imp 33254 89
all 33255
imp 33256 89
imp 33257 89
imp 26909 33258
imp 33259 89
= 2189 26905
imp 33261 89
all 33262
imp 33263 89
+ 26910 474
= 137 33265
imp 33266 89
all 33267
imp 33268 89
imp 33269 89
imp 33264 33270
imp 33271 89
* 1878 137
s 33273
= 2180 33274
imp 33275 89
all 33276
imp 33277 89
* 1 33274
+ 33279 526
= 250 33280
imp 33281 89
all 33282
imp 33283 89
imp 33284 89
imp 33278 33285
imp 33286 89
= 7 33274
imp 33288 89
all 33289
imp 33290 89
+ 33279 5
= 250 33292
imp 33293 89
all 33294
imp 33295 89
imp 33296 89
imp 33291 33297
imp 33298 89
= 474 1
imp 33299 33300
imp 33287 33301
* 1732 250
s 33303
= 179 33304
imp 33305 89
all 33306
imp 33307 89
* 1 33304
+ 33309 17
= 387 33310
imp 33311 89
all 33312
imp 33313 89
imp 33314 89
imp 33308 33315
imp 33316 89
= 7 33304
imp 33318 89
all 33319
imp 33320 89
+ 33309 5
= 387 33322
imp 33323 89
all 33324
imp 33325 89
imp 33326 89
imp 33321 33327
imp 33328 89
imp 33329 114
imp 33317 33330
all 33331
imp 33007 114
imp 1851 33333
all 33334
all 33335
= 526 339
imp 33337 89
all 33338
imp 33339 89
imp 33340 89
imp 337 33341
imp 33342 89
= 526 351
imp 33344 89
all 33345
imp 33346 89
imp 33347 89
imp 350 33348
imp 33349 89
imp 33350 114
imp 33343 33351
all 33352
all 33353
all 33354
spec 364 122 10794
spec 33355 17 33356
spec 33336 474 33357
spec 33332 387 33358
spec 33302 1 33359
* 2179 250
s 33361
= 2189 33362
imp 33363 89
all 33364
imp 33365 89
* 1 33362
+ 33367 474
= 387 33368
imp 33369 89
all 33370
imp 33371 89
imp 33372 89
imp 33366 33373
imp 33374 89
= 2180 2179
imp 33376 89
all 33377
imp 33378 89
= 2688 1878
imp 33380 89
all 33381
imp 33382 89
* 1878 387
s 33384
= 7 33385
imp 33386 89
all 33387
imp 33388 89
* 1 33385
+ 33390 5
= 474 33391
imp 33392 89
all 33393
imp 33394 89
imp 33395 89
imp 33389 33396
imp 33397 89
imp 33398 33299
imp 33383 33399
spec 32984 474 10794
spec 33400 387 33401
spec 102 1291 10794
mp 33379 33402 33403
mp 33375 33404 10794
mp 33272 33360 33405
= 179 791
imp 33407 89
all 33408
imp 33409 89
* 1 791
+ 33411 17
= 250 33412
imp 33413 89
all 33414
imp 33415 89
imp 33416 89
imp 33410 33417
imp 33418 89
subst 33419 5 474 10794 10794
mp 33260 33406 33420
subst 33253 387 1 33421 10794
subst 33237 474 5 33238 33422
mp 1109 10794 33423
intro 33424
mp 32941 33219 33425
intro 33426
dne 33427
intro 33428
intro 33429
gen 33430
gen 33431
mp 32693 10794 33432
mp 32708 33433 10794
intro 33434
mp 32711 32939 33435
intro 33436
mp 32714 32886 33437
intro 33438
mp 32884 32885 33439
intro 33440
intro 33441
mp 32724 10794 10794
intro 33443
intro 33444
mp 32726 10794 33445
intro 33446
dne 33447
mp 32724 33442 33448
intro 33449
mp 32708 10794 10794
intro 33451
intro 33452
mp 32726 10794 33453
intro 33454
dne 33455
mp 32708 33450 33456
intro 33457
mp 32727 33458 10794
mp 32843 10794 33459
intro 33460
gen 33461
mp 32729 10794 33462
intro 33463
dne 33464
mp 32813 10794 33465
intro 33466
gen 33467
mp 32732 32783 33468
intro 33469
dne 33470
intro 33471
mp 953 10794 10794
intro 33473
intro 33474
mp 1035 10794 33475
intro 33476
dne 33477
mp 953 33472 33478
intro 33479
mp 1033 10794 10794
intro 33481
intro 33482
mp 1035 10794 33483
intro 33484
dne 33485
mp 1033 33480 33486
intro 33487
mp 1036 10794 10794
intro 33489
intro 33490
mp 1038 10794 33491
intro 33492
dne 33493
mp 1036 33488 33494
intro 33495
mp 382 10794 10794
intro 33497
intro 33498
mp 1038 10794 33499
intro 33500
dne 33501
mp 382 33496 33502
intro 33503
mp 1039 33504 10794
mp 32720 10794 33505
intro 33506
gen 33507
mp 1041 10794 33508
intro 33509
dne 33510
mp 32690 10794 33511
intro 33512
gen 33513
mp 1044 10794 33514
intro 33515
dne 33516
intro 33517
gen 33518
gen 33519
gen 33520
mp 1076 32664 33521
intro 33522
= 7 3044
imp 33524 89
all 33525
imp 33526 89
+ 3049 5
= 526 33528
imp 33529 89
all 33530
imp 33531 89
imp 33532 89
imp 33527 33533
imp 33534 89
imp 33535 89
all 33536
imp 1005 89
all 33538
imp 33539 89
= 1244 310
imp 33541 89
all 33542
imp 33543 89
imp 33544 89
imp 308 33545
imp 33546 89
imp 33547 89
all 33548
imp 33549 89
all 33550
spec 467 387 10794
spec 33551 250 33552
spec 33540 5 33553
* 248 526
s 33555
= 7 33556
imp 33557 89
all 33558
imp 33559 89
* 1 33556
+ 33561 5
= 996 33562
imp 33563 89
all 33564
imp 33565 89
imp 33566 89
imp 33560 33567
imp 33568 89
= 179 750
imp 33570 89
all 33571
imp 33572 89
* 1 750
+ 33574 17
= 387 33575
imp 33576 89
all 33577
imp 33578 89
imp 33579 89
imp 33573 33580
imp 33581 89
= 7 750
imp 33583 89
all 33584
imp 33585 89
+ 33574 5
= 387 33587
imp 33588 89
all 33589
imp 33590 89
imp 33591 89
imp 33586 33592
imp 33593 89
* 248 387
s 33595
= 179 33596
imp 33597 89
all 33598
imp 33599 89
* 1 33596
+ 33601 17
= 474 33602
imp 33603 89
all 33604
imp 33605 89
imp 33606 89
imp 33600 33607
imp 33608 89
= 7 33596
imp 33610 89
all 33611
imp 33612 89
+ 33601 5
= 474 33614
imp 33615 89
all 33616
imp 33617 89
imp 33618 89
imp 33613 33619
imp 33620 89
imp 33621 114
imp 33609 33622
* 251 474
s 33624
= 179 33625
imp 33626 89
all 33627
imp 33628 89
* 1 33625
+ 33630 17
= 526 33631
imp 33632 89
all 33633
imp 33634 89
imp 33635 89
imp 33629 33636
imp 33637 89
= 7 33625
imp 33639 89
all 33640
imp 33641 89
+ 33630 5
= 526 33643
imp 33644 89
all 33645
imp 33646 89
imp 33647 89
imp 33642 33648
imp 33649 89
imp 33650 114
imp 33638 33651
all 33652
= 7 23362
imp 33654 89
all 33655
imp 33656 89
+ 23367 5
= 996 33658
imp 33659 89
all 33660
imp 33661 89
imp 33662 89
imp 33657 33663
imp 33664 89
imp 33665 114
imp 23375 33666
all 33667
all 33668
= 1244 339
imp 33670 89
all 33671
imp 33672 89
imp 33673 89
imp 337 33674
imp 33675 89
= 1244 351
imp 33677 89
all 33678
imp 33679 89
imp 33680 89
imp 350 33681
imp 33682 89
imp 33683 114
imp 33676 33684
all 33685
all 33686
all 33687
spec 364 250 10794
spec 33688 137 33689
spec 33669 17 33690
spec 33653 1 33691
spec 33623 5 33692
= 249 250
imp 33694 89
all 33695
imp 33696 89
imp 33569 33621
imp 33697 33698
imp 957 33069
all 33700
spec 33701 17 10794
spec 33699 1 33702
mp 28301 33703 10794
mp 33535 33704 10794
mp 33594 33693 33705
mp 33582 33706 10794
subst 33569 1 5 33707 10794
mp 3057 10794 33708
intro 33709
gen 33710
mp 33537 33554 33711
intro 33712
dne 33713
intro 33714
intro 33715
intro 33716
gen 33717
gen 33718
gen 33719
gen 33720
gen 33721
gen 33722
gen 33723
mp 1030 33523 33724
intro 33725
imp 734 693
imp 654 33727
all 33728
+ 250 17
+ 33730 1
= 33731 5
imp 33732 89
all 33733
imp 33734 89
imp 33735 89
imp 33729 33736
imp 33737 89
imp 33738 89
imp 654 33739
imp 33740 89
imp 33741 89
all 33742
+ 387 122
+ 33744 1
= 33745 5
imp 33746 89
all 33747
imp 33748 89
imp 33749 89
imp 696 33750
imp 33751 89
imp 33752 89
imp 654 33753
imp 33754 89
imp 33755 89
all 33756
imp 33757 89
spec 706 123 10794
spec 33758 5 33759
imp 1005 317
imp 525 33761
all 33762
all 33763
imp 33764 89
imp 596 33765
imp 33766 89
imp 33767 89
all 33768
imp 33769 89
imp 33770 89
all 33771
imp 33772 89
imp 972 925
imp 957 33774
all 33775
all 33776
imp 33777 89
all 33778
imp 24472 693
imp 654 33780
all 33781
= 4033 5
imp 33783 89
all 33784
imp 33785 89
imp 1005 925
imp 525 33787
all 33788
all 33789
imp 33790 89
all 33791
imp 33792 89
imp 33786 33793
imp 33782 33794
imp 654 33795
imp 33068 925
imp 862 33797
all 33798
all 33799
imp 33800 89
all 33801
imp 33802 89
imp 10902 33803
imp 696 33804
imp 654 33805
all 33806
= 12953 5
imp 33808 89
all 33809
imp 33810 89
= 1915 870
imp 33812 89
all 33813
imp 33814 89
imp 33815 89
imp 868 33816
imp 33817 89
imp 33818 925
imp 862 33819
all 33820
all 33821
imp 33822 89
all 33823
imp 33824 89
imp 33811 33825
imp 696 33826
imp 654 33827
all 33828
all 33829
spec 938 137 10794
spec 33830 122 33831
spec 33807 17 33832
spec 33796 1 33833
mp 654 33834 10794
mp 33729 33835 10794
= 3908 33730
imp 33837 89
all 33838
imp 33839 89
= 4033 33744
imp 33841 89
all 33842
imp 33843 89
imp 33749 33786
imp 33844 33845
imp 118 10902
imp 24569 33847
all 33848
spec 135 137 10794
spec 33849 32278 33850
spec 33846 1 33851
= 32278 32278
spec 33838 5 10794
refl 32278
law 33855
mp 33853 33854 33856
intro 33857
mp 33840 33852 33858
mp 33735 33859 10794
mp 16321 33836 33860
= 2320 1180
imp 33862 89
all 33863
imp 33864 89
+ 1185 250
= 17 33866
imp 33867 89
all 33868
imp 33869 89
imp 33870 89
imp 33865 33871
imp 33872 89
imp 33068 317
imp 1175 33874
all 33875
all 33876
imp 33877 89
imp 33873 33878
imp 33879 89
imp 33880 89
all 33881
imp 33882 89
imp 33883 89
all 33884
imp 33885 89
= 249 2135
imp 33887 89
all 33888
imp 33889 89
+ 2140 137
= 5 33891
imp 33892 89
all 33893
imp 33894 89
imp 33895 89
imp 33890 33896
imp 33897 89
= 137 2060
imp 33899 89
all 33900
imp 33901 89
imp 33902 89
imp 2058 33903
imp 33904 89
= 122 2060
imp 33906 89
all 33907
imp 33908 89
imp 33909 89
imp 2058 33910
imp 33911 89
imp 33905 33912
imp 525 33913
all 33914
all 33915
imp 33916 89
imp 33898 33917
imp 33918 89
imp 33919 89
all 33920
imp 24472 782
imp 654 33922
all 33923
= 8 387
imp 33925 89
all 33926
imp 33927 89
imp 33928 848
imp 654 33929
all 33930
= 5 3127
imp 33932 89
all 33933
imp 33934 89
imp 33935 89
imp 3125 33936
imp 33937 89
= 250 870
imp 33939 89
all 33940
imp 33941 89
imp 33942 89
imp 868 33943
imp 33944 89
imp 33945 884
imp 1175 33946
all 33947
all 33948
imp 33949 89
imp 33938 33950
imp 33951 89
imp 33952 89
all 33953
imp 33954 89
imp 689 33955
imp 33931 33956
imp 844 33957
imp 689 738
imp 654 33959
all 33960
= 5 33575
imp 33962 89
all 33963
imp 33964 89
imp 33965 89
imp 33573 33966
imp 33967 89
= 387 965
imp 33969 89
all 33970
imp 33971 89
imp 33972 89
imp 963 33973
imp 33974 89
= 122 965
imp 33976 89
all 33977
imp 33978 89
imp 33979 89
imp 963 33980
imp 33981 89
imp 33975 33982
imp 862 33983
all 33984
all 33985
imp 33986 89
imp 33968 33987
imp 33988 89
imp 33989 89
all 33990
imp 33991 89
imp 734 33992
imp 33961 33993
imp 730 33994
all 33995
spec 900 1 10794
spec 899 5 33997
spec 33996 122 33998
spec 33958 17 33999
mp 650 34000 10794
mp 33924 34001 10794
= 33745 17
imp 34003 89
all 34004
imp 34005 89
= 123 33744
imp 34007 89
all 34008
imp 34009 89
+ 474 137
= 138 34011
imp 34012 89
all 34013
imp 34014 89
+ 34011 1
= 34016 5
imp 34017 89
all 34018
imp 34019 89
imp 34020 910
imp 34015 34021
spec 29364 33730 29365
spec 34022 5 34023
+ 17 250
= 34025 33730
spec 34008 250 10794
spec 30467 250 30468
mp 34026 34027 34028
intro 34029
mp 34010 34024 34030
mp 34006 34031 10794
mp 127 34002 34032
= 2285 1293
imp 34034 89
all 34035
imp 34036 89
+ 1298 387
= 17 34038
imp 34039 89
all 34040
imp 34041 89
imp 34042 89
imp 34037 34043
imp 34044 89
imp 33091 317
imp 1287 34046
all 34047
all 34048
imp 34049 89
imp 34045 34050
imp 34051 89
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
all 34056
imp 34057 89
spec 34056 1 10794
imp 1005 33912
imp 525 34060
all 34061
all 34062
imp 34063 89
imp 33898 34064
imp 34065 89
spec 33881 17 10794
mp 33898 10794 10794
= 250 33000
imp 34069 89
all 34070
imp 34071 89
imp 34072 89
imp 32999 34073
imp 34074 89
= 137 33000
imp 34076 89
all 34077
imp 34078 89
imp 34079 89
imp 32999 34080
imp 34081 89
imp 34075 34082
imp 1836 34083
= 250 965
imp 34085 89
all 34086
imp 34087 89
imp 34088 89
imp 963 34089
imp 34090 89
imp 33975 34091
imp 1287 34092
all 34093
spec 34094 5 10794
spec 34084 1 34095
mp 525 34096 10794
= 7 3367
imp 34098 89
all 34099
imp 34100 89
+ 3372 5
= 1244 34102
imp 34103 89
all 34104
imp 34105 89
imp 34106 89
imp 34101 34107
imp 34108 89
imp 34109 34075
imp 1836 34110
imp 33091 33975
imp 1287 34112
all 34113
spec 34114 5 10794
spec 34111 1 34115
mp 525 34116 10794
mp 1005 34117 10794
mp 33905 34097 34118
intro 34119
intro 34120
gen 34121
gen 34122
mp 34063 34068 34123
intro 34124
mp 34066 34067 34125
intro 34126
mp 33883 34059 34127
intro 34128
intro 34129
mp 33916 10794 10794
intro 34131
intro 34132
mp 33918 10794 34133
intro 34134
dne 34135
mp 33916 34130 34136
intro 34137
intro 34068
intro 34139
mp 33918 10794 34140
intro 34141
dne 34142
mp 33898 34138 34143
intro 34144
mp 33919 34145 10794
mp 34058 10794 34146
intro 34147
gen 34148
mp 33921 34033 34149
intro 34150
dne 34151
mp 33886 10794 34152
intro 34153
gen 34154
mp 33779 33861 34155
intro 34156
dne 34157
intro 34158
mp 33735 10794 10794
intro 34160
intro 34161
mp 33737 10794 34162
intro 34163
dne 34164
mp 33735 34159 34165
intro 34166
mp 33729 10794 10794
intro 34168
intro 34169
mp 33737 10794 34170
intro 34171
dne 34172
mp 33729 34167 34173
intro 34174
mp 33738 10794 10794
intro 34176
intro 34177
mp 33740 10794 34178
intro 34179
dne 34180
mp 33738 34175 34181
intro 34182
mp 33740 10794 16501
intro 34184
dne 34185
mp 654 34183 34186
intro 34187
mp 33741 34188 10794
mp 33773 10794 34189
intro 34190
gen 34191
mp 33743 33760 34192
intro 34193
dne 34194
gen 34195
gen 34196
gen 34197
gen 34198
mp 989 33726 34199
intro 34200
= 179 137
imp 34202 89
all 34203
imp 34204 89
imp 972 33912
imp 34205 34206
all 34207
all 34208
imp 34209 89
all 34210
imp 34211 89
imp 689 34212
all 34213
spec 34213 5 10794
mp 28031 34215 28073
intro 34216
= 179 248
imp 34218 89
all 34219
imp 34220 89
imp 34221 34206
all 34222
all 34223
imp 34224 89
all 34225
imp 34226 89
imp 789 34227
imp 34213 34228
all 34229
= 2 17
imp 34231 89
all 34232
imp 34233 89
imp 386 926
all 34235
all 34236
imp 34237 89
all 34238
imp 34239 89
imp 34234 34240
ind 34213
= 0 310
imp 34243 89
all 34244
imp 34245 89
imp 34246 89
imp 308 34247
imp 34248 89
imp 2067 34249
imp 386 34250
all 34251
all 34252
spec 34238 0 10794
= 411 0
imp 34255 89
all 34256
imp 34257 89
imp 107 23041
imp 34258 34259
spec 27854 0 27855
spec 34260 5 34261
mp 386 34262 10794
spec 107 5 10794
mp 34234 34263 34264
mp 28358 28359 34265
intro 34266
dne 34267
intro 34268
intro 34269
gen 34270
gen 34271
mp 34253 34254 34272
intro 34273
intro 34274
mp 34241 34242 34275
mp 689 10794 10794
= 179 251
imp 34278 89
all 34279
imp 34280 89
imp 1005 884
imp 34281 34282
all 34283
all 34284
imp 34285 89
all 34286
imp 34287 89
imp 33007 89
all 34289
imp 972 89
all 34291
imp 34292 89
= 996 310
imp 34294 89
all 34295
imp 34296 89
imp 34297 89
imp 308 34298
imp 34299 89
imp 34300 89
all 34301
imp 34302 89
all 34303
spec 467 250 10794
spec 34304 137 34305
spec 34293 5 34306
imp 33068 33982
imp 473 34308
all 34309
all 34310
imp 34311 89
all 34312
imp 34313 89
* 248 250
s 34315
= 179 34316
imp 34317 89
all 34318
imp 34319 89
* 1 34316
+ 34321 17
= 5 34322
imp 34323 89
all 34324
imp 34325 89
imp 34326 89
imp 34320 34327
imp 34328 89
imp 34091 33982
imp 957 34330
all 34331
all 34332
imp 34333 89
imp 34329 34334
imp 34335 89
imp 34336 89
all 34337
imp 24472 19341
imp 654 34339
all 34340
* 251 387
s 34342
= 179 34343
imp 34344 89
all 34345
imp 34346 89
* 1 34343
+ 34348 17
= 5 34349
imp 34350 89
all 34351
imp 34352 89
imp 34353 89
imp 34347 34354
imp 34355 89
= 387 998
imp 34357 89
all 34358
imp 34359 89
imp 34360 89
imp 995 34361
imp 34362 89
= 122 998
imp 34364 89
all 34365
imp 34366 89
imp 34367 89
imp 995 34368
imp 34369 89
imp 34363 34370
imp 525 34371
all 34372
all 34373
imp 34374 89
imp 34356 34375
imp 34376 89
imp 34377 89
all 34378
imp 34379 89
imp 24472 34380
imp 34341 34381
imp 2260 34382
imp 689 14704
imp 654 34384
all 34385
= 5 3050
imp 34387 89
all 34388
imp 34389 89
imp 34390 89
imp 3048 34391
imp 34392 89
= 474 33061
imp 34394 89
all 34395
imp 34396 89
imp 34397 89
imp 33059 34398
imp 34399 89
= 122 33061
imp 34401 89
all 34402
imp 34403 89
imp 34404 89
imp 33059 34405
imp 34406 89
imp 34400 34407
imp 862 34408
all 34409
all 34410
imp 34411 89
imp 34393 34412
imp 34413 89
imp 34414 89
all 34415
imp 34416 89
imp 33928 34417
imp 34386 34418
imp 2256 34419
all 34420
= 526 870
imp 34422 89
all 34423
imp 34424 89
imp 34425 89
imp 868 34426
imp 34427 89
imp 34428 884
imp 862 34429
all 34430
all 34431
imp 34432 89
imp 858 34433
imp 34434 89
imp 34435 89
all 34436
imp 34437 89
imp 689 34438
imp 851 34439
imp 844 34440
all 34441
all 34442
spec 900 5 10794
spec 34443 122 34444
spec 34421 17 34445
spec 34383 1 34446
mp 730 34447 10794
= 8 474
imp 34449 89
all 34450
imp 34451 89
imp 34452 19341
imp 654 34453
spec 34454 1 10794
mp 654 34455 10794
= 138 387
imp 34457 89
all 34458
imp 34459 89
= 25 250
imp 34461 89
all 34462
imp 34463 89
imp 16321 118
imp 34464 34465
spec 134 122 23146
spec 34466 250 34467
mp 734 34468 10794
mp 34460 34469 10794
mp 33928 34456 34470
intro 34471
intro 34472
gen 34473
mp 741 34448 34474
= 1987 137
imp 34476 89
all 34477
imp 34478 89
imp 33811 118
imp 33208 34480
spec 134 387 23146
spec 34481 122 34482
* 248 474
s 34484
= 7 34485
imp 34486 89
all 34487
imp 34488 89
* 1 34485
+ 34490 5
= 526 34491
imp 34492 89
all 34493
imp 34494 89
imp 34495 89
imp 34489 34496
imp 34497 89
imp 34498 4914
imp 1005 3603
all 34500
imp 33547 5675
all 34502
all 34503
spec 905 387 10794
spec 34504 250 34505
spec 34501 17 34506
spec 34499 1 34507
mp 33007 34508 10794
mp 34452 34483 34509
mp 34479 34510 10794
mp 734 34475 34511
imp 33091 34370
imp 32006 34513
all 34514
all 34515
imp 34516 89
all 34517
imp 34518 89
spec 34517 1 10794
= 5 250
imp 34521 89
= 411 474
imp 34523 89
all 34524
imp 34525 89
= 387 33658
imp 34527 89
all 34528
imp 34529 89
imp 34530 89
imp 33657 34531
imp 34532 89
= 137 33658
imp 34534 89
all 34535
imp 34536 89
imp 34537 89
imp 33657 34538
imp 34539 89
imp 34533 34540
imp 34526 34541
= 250 33061
imp 34543 89
all 34544
imp 34545 89
imp 34546 89
imp 33059 34547
imp 34548 89
imp 34400 34549
imp 1175 34550
all 34551
spec 34552 5 10794
spec 34542 1 34553
mp 957 34554 10794
= 7 19424
imp 34556 89
all 34557
imp 34558 89
+ 19429 5
= 1915 34560
imp 34561 89
all 34562
imp 34563 89
imp 34564 89
imp 34559 34565
imp 34566 89
imp 34567 34533
imp 34526 34568
imp 33115 34400
imp 1175 34570
all 34571
spec 34572 5 10794
spec 34569 1 34573
mp 957 34574 10794
mp 33068 34575 10794
mp 34091 34555 34576
intro 34577
= 25 387
imp 34579 89
all 34580
imp 34581 89
spec 33210 250 33211
spec 23287 250 23288
mp 473 34584 10794
mp 34582 34583 34585
mp 34522 34586 10794
mp 957 34578 34587
mp 33982 10794 34588
intro 34589
* 6 526
s 34591
= 179 34592
imp 34593 89
all 34594
imp 34595 89
* 1 34592
+ 34597 17
= 137 34598
imp 34599 89
all 34600
imp 34601 89
imp 34602 89
imp 34596 34603
imp 34604 89
subst 1695 5 250 10794 24896
* 469 996
s 34607
= 7 34608
imp 34609 89
all 34610
imp 34611 89
* 1 34608
+ 34613 5
= 1244 34614
imp 34615 89
all 34616
imp 34617 89
imp 34618 89
imp 34612 34619
imp 34620 89
* 1291 526
s 34622
= 7 34623
imp 34624 89
all 34625
imp 34626 89
* 1 34623
+ 34628 5
= 137 34629
imp 34630 89
all 34631
imp 34632 89
imp 34633 89
imp 34627 34634
imp 34635 89
= 249 34608
imp 34637 89
all 34638
imp 34639 89
+ 34613 137
= 1244 34641
imp 34642 89
all 34643
imp 34644 89
imp 34645 89
imp 34640 34646
imp 34647 89
* 1291 1244
s 34649
= 2320 34650
imp 34651 89
all 34652
imp 34653 89
* 1 34650
+ 34655 250
= 1915 34656
imp 34657 89
all 34658
imp 34659 89
imp 34660 89
imp 34654 34661
imp 34662 89
= 7 34650
imp 34664 89
all 34665
imp 34666 89
+ 34655 5
= 1915 34668
imp 34669 89
all 34670
imp 34671 89
imp 34672 89
imp 34667 34673
imp 34674 89
imp 34675 24473
imp 34663 34676
* 2179 1915
s 34678
= 179 34679
imp 34680 89
all 34681
imp 34682 89
* 1 34679
+ 34684 17
= 1911 34685
imp 34686 89
all 34687
imp 34688 89
imp 34689 89
imp 34683 34690
imp 34691 89
= 7 34679
imp 34693 89
all 34694
imp 34695 89
+ 34684 5
= 1911 34697
imp 34698 89
all 34699
imp 34700 89
imp 34701 89
imp 34696 34702
imp 34703 89
imp 34704 114
imp 34692 34705
all 34706
= 7 19933
imp 34708 89
all 34709
imp 34710 89
+ 19938 5
= 1966 34712
imp 34713 89
all 34714
imp 34715 89
imp 34716 89
imp 34711 34717
imp 34718 89
imp 34719 114
imp 19946 34720
all 34721
all 34722
= 1913 339
imp 34724 89
all 34725
imp 34726 89
imp 34727 89
imp 337 34728
imp 34729 89
= 1913 351
imp 34731 89
all 34732
imp 34733 89
imp 34734 89
imp 350 34735
imp 34736 89
imp 34737 114
imp 34730 34738
all 34739
all 34740
all 34741
spec 364 996 10794
spec 34742 526 34743
spec 34723 250 34744
spec 34707 122 34745
spec 34677 1 34746
mp 34648 34747 10794
mp 34621 34748 10794
subst 34636 122 1 34749 10794
intro 34750
* 6 1244
s 34752
= 179 34753
imp 34754 89
all 34755
imp 34756 89
* 1 34753
+ 34758 17
= 1915 34759
imp 34760 89
all 34761
imp 34762 89
imp 34763 89
imp 34757 34764
imp 34765 89
subst 12724 250 5 34606 12726
subst 34766 5 250 34767 10794
mp 34621 34751 34768
subst 34605 250 5 34606 34769
mp 33982 10794 34770
intro 34771
mp 34522 34590 34772
intro 34773
dne 34774
intro 34775
intro 34776
gen 34777
gen 34778
mp 34311 34520 34779
intro 34780
intro 34781
mp 34333 10794 10794
intro 34783
intro 34784
mp 34335 10794 34785
intro 34786
dne 34787
mp 34333 34782 34788
intro 34789
mp 34329 10794 10794
intro 34791
intro 34792
mp 34335 10794 34793
intro 34794
dne 34795
mp 34329 34790 34796
intro 34797
mp 34336 34798 10794
mp 34519 10794 34799
intro 34800
gen 34801
mp 34338 34512 34802
intro 34803
dne 34804
mp 34314 10794 34805
intro 34806
gen 34807
mp 34290 34307 34808
intro 34809
dne 34810
mp 34288 10794 34811
intro 34812
gen 34813
mp 34211 34277 34814
intro 34815
dne 34816
intro 34817
imp 196 118
imp 23153 34819
spec 134 203 23146
spec 34820 17 34821
spec 112 1 10794
mp 112 34822 34823
mp 789 34824 10794
mp 689 34818 34825
intro 34826
intro 34827
gen 34828
mp 34230 34276 34829
mp 34214 34217 34830
intro 34831
intro 34832
intro 34833
gen 34834
gen 34835
gen 34836
gen 34837
mp 939 34201 34838
intro 34839
mp 314 10794 10794
intro 34841
intro 34842
mp 316 10794 34843
intro 34844
dne 34845
+ 5 309
= 34847 137
spec 34462 309 10794
* 5 333
+ 17 34850
= 34851 1
subst 12734 137 310 10794 12736
spec 21683 309 21684
subst 34852 310 137 34853 34854
mp 34848 34849 34855
intro 34856
mp 34464 10794 34857
intro 34858
gen 34859
mp 313 34846 34860
intro 34861
dne 34862
intro 34863
gen 34864
gen 34865
gen 34866
gen 34867
mp 906 34840 34868
intro 34869
* 6 250
s 34871
* 34872 1
* 34316 17
s 34874
= 34873 34875
imp 34876 89
all 34877
imp 34878 89
imp 14681 34879
all 34880
imp 34881 89
all 34882
imp 214 738
imp 654 34884
all 34885
* 6 387
s 34887
* 34888 1
* 1838 17
s 34890
= 34889 34891
imp 34892 89
all 34893
imp 34894 89
imp 789 34895
all 34896
imp 34897 89
all 34898
imp 34899 89
imp 34886 34900
imp 730 34901
spec 806 17 10794
spec 34902 5 34903
mp 844 34904 10794
mp 851 34905 10794
= 411 34316
imp 34907 89
all 34908
imp 34909 89
+ 34321 122
= 5 34911
imp 34912 89
all 34913
imp 34914 89
imp 34915 89
imp 34910 34916
imp 34917 89
imp 972 33982
imp 957 34919
all 34920
all 34921
imp 34922 89
imp 34918 34923
imp 34924 89
imp 34925 89
all 34926
imp 34927 89
* 333 5
s 34929
* 332 250
+ 34931 17
* 34930 34932
+ 250 34933
= 34934 339
imp 34935 89
all 34936
imp 34937 89
imp 34938 89
imp 337 34939
imp 34940 89
* 34343 122
s 34942
* 34342 474
+ 34944 137
* 34943 34945
+ 474 34946
= 34947 870
imp 34948 89
all 34949
imp 34950 89
imp 34951 89
imp 868 34952
imp 34953 89
imp 877 34954
imp 862 34955
all 34956
all 34957
imp 34958 89
imp 34941 34959
imp 34960 89
s 318
* 303 137
+ 34963 5
* 34962 34964
+ 137 34965
spec 34926 34966 10794
= 25 332
imp 34968 89
all 34969
imp 34970 89
spec 27858 303 27859
= 138 332
imp 34973 89
all 34974
imp 34975 89
imp 16321 131
imp 24733 34977
spec 23162 122 23163
spec 34978 303 34979
mp 24468 34980 10794
+ 3024 1
= 34982 332
imp 34983 89
all 34984
imp 34985 89
= 138 3024
imp 34987 89
all 34988
imp 34989 89
= 3908 23342
imp 34991 89
all 34992
imp 34993 89
+ 23342 1
= 34995 5
imp 34996 89
all 34997
imp 34998 89
imp 34999 16321
imp 34994 35000
imp 118 33786
imp 24537 35002
all 35003
spec 135 122 10794
spec 35004 1818 35005
spec 35001 303 35006
= 122 1818
imp 24473 16321
spec 120 122 10794
spec 35009 1818 35010
= 1 3024
spec 56 122 10794
refl 1818
law 35014
subst 35012 1818 122 35013 35015
mp 35008 35011 35016
mp 34990 35007 35017
= 440 271
imp 35019 89
all 35020
imp 35021 89
= 440 248
imp 35023 89
all 35024
imp 35025 89
= 34995 256
imp 35027 89
all 35028
imp 35029 89
imp 16321 35030
imp 35026 35031
= 440 251
imp 35033 89
all 35034
imp 35035 89
+ 22197 1
= 35037 546
imp 35038 89
all 35039
imp 35040 89
imp 118 35041
imp 35036 35042
all 35043
= 35037 158
imp 35045 89
all 35046
imp 35047 89
imp 118 35048
imp 844 35049
all 35050
all 35051
spec 167 51 10794
spec 35052 178 35053
spec 35044 122 35054
spec 35032 122 35055
spec 444 17 10794
mp 35022 35056 35057
spec 102 122 10794
mp 28139 35058 35059
mp 34986 35018 35060
mp 34976 34981 35061
mp 34971 34972 35062
mp 337 10794 35063
* 1 34964
+ 35065 137
* 35066 304
+ 35067 5
= 34966 35068
spec 34936 35066 10794
s 821
* 35071 34932
+ 250 35072
* 1 34932
+ 35074 250
* 35075 333
+ 35076 17
= 35073 35077
* 34316 1
s 35079
* 34315 387
+ 35081 5
* 35080 35082
+ 387 35083
* 1 35082
+ 35085 387
* 35086 34316
+ 35087 5
= 35084 35088
all 35089
* 34343 1
s 35091
* 34342 17
+ 35093 5
* 35092 35094
+ 17 35095
* 1 35094
+ 35097 17
* 35098 34343
+ 35099 5
= 35096 35100
all 35101
all 35102
spec 819 303 10794
spec 35103 137 35104
spec 35090 5 35105
spec 35078 1 35106
mp 35069 35070 35107
intro 35108
mp 34938 35064 35109
intro 35110
mp 34941 10794 35111
* 864 1
= 35113 34946
imp 35114 89
all 35115
imp 35116 89
* 3044 1
= 35118 5
imp 35119 89
all 35120
imp 35121 89
+ 526 5
= 35123 3050
imp 35124 89
all 35125
imp 35126 89
imp 35127 89
imp 3048 35128
imp 35129 89
imp 35122 35130
imp 3057 35131
+ 35081 122
* 34875 35133
= 179 33556
imp 35135 89
all 35136
imp 35137 89
+ 33561 17
= 996 35139
imp 35140 89
all 35141
imp 35142 89
imp 35143 89
imp 35138 35144
imp 35145 89
* 33556 1
= 35147 5
imp 35148 89
all 35149
imp 35150 89
+ 996 5
= 35152 35139
imp 35153 89
all 35154
imp 35155 89
imp 35156 89
imp 35138 35157
imp 35158 89
imp 35151 35159
imp 35146 35160
all 35161
* 3367 1
= 35163 5
imp 35164 89
all 35165
imp 35166 89
+ 1244 5
= 35168 3373
imp 35169 89
all 35170
imp 35171 89
imp 35172 89
imp 3371 35173
imp 35174 89
imp 35167 35175
imp 3380 35176
all 35177
all 35178
= 1915 339
imp 35180 89
all 35181
imp 35182 89
imp 35183 89
imp 337 35184
imp 35185 89
+ 1915 5
= 35187 339
imp 35188 89
all 35189
imp 35190 89
imp 35191 89
imp 337 35192
imp 35193 89
imp 825 35194
imp 35186 35195
all 35196
all 35197
all 35198
spec 839 387 10794
spec 35199 250 35200
spec 35179 5 35201
spec 35162 1 35202
spec 35132 35134 35203
mp 877 35204 10794
= 35113 34943
imp 35206 89
all 35207
imp 35208 89
* 469 474
s 35210
* 35211 137
s 35212
= 35118 35213
imp 35214 89
all 35215
imp 35216 89
* 35213 5
= 35118 35218
imp 35219 89
all 35220
imp 35221 89
imp 35217 35222
= 35147 17
imp 35224 89
all 35225
imp 35226 89
= 35147 69
imp 35228 89
all 35229
imp 35230 89
imp 35227 35231
all 35232
spec 674 34872 10794
spec 35233 34875 35234
spec 35223 35133 35235
= 7 387
imp 35237 89
all 35238
imp 35239 89
* 6 474
s 35241
* 35242 1
= 35243 35213
imp 35244 89
all 35245
imp 35246 89
imp 35240 35247
spec 35248 5 10794
mp 862 35249 10794
mp 35209 35236 35250
mp 35117 35205 35251
intro 35252
intro 35253
gen 35254
gen 35255
mp 34958 35112 35256
intro 35257
mp 34961 34967 35258
intro 35259
mp 34928 10794 35260
intro 35261
gen 35262
mp 34883 34906 35263
intro 35264
dne 35265
intro 35266
intro 35267
intro 35268
gen 35269
gen 35270
gen 35271
gen 35272
mp 901 34870 35273
intro 35274
mp 337 10794 10794
intro 35276
intro 35277
mp 345 10794 35278
intro 35279
dne 35280
mp 337 10794 35281
mp 343 10794 10794
intro 35283
intro 35284
mp 345 10794 35285
intro 35286
dne 35287
+ 387 17
= 35289 34911
imp 35290 89
all 35291
imp 35292 89
= 35079 17
imp 35294 89
all 35295
+ 474 122
+ 34348 137
= 35297 35298
imp 35299 89
all 35300
imp 35301 89
* 8 34316
+ 35303 122
= 35289 35304
spec 35300 8 10794
* 18 34343
+ 35307 137
= 30466 35308
* 5 34316
+ 35310 122
refl 387
law 35312
subst 14711 387 35311 10794 35313
* 17 34343
+ 35315 137
+ 35316 1
= 35317 35308
* 34343 5
= 1 35319
refl 35079
law 35321
subst 35320 35079 17 10794 35322
subst 2853 17 35079 35323 27931
+ 35316 35319
= 35325 1
* 1 29827
* 5 29827
+ 615 122
+ 35328 35329
+ 5 35330
+ 29885 35331
+ 35327 35332
+ 1 35333
= 1 35308
= 35308 1
+ 35328 615
+ 5 35337
+ 29885 35338
+ 35327 35339
+ 1 35340
+ 35341 122
* 250 387
* 5 35343
* 17 35343
+ 35345 29993
+ 17 35346
+ 388 35347
+ 35344 35348
+ 5 35349
+ 35350 137
= 35351 1
+ 35340 122
+ 1 35353
+ 35349 137
+ 5 35355
= 35356 8
= 35355 1
+ 35339 122
+ 35327 35359
+ 35348 137
+ 35344 35361
+ 35344 1
= 35362 35363
= 35361 1
+ 35338 122
+ 29885 35366
+ 35347 137
+ 388 35368
= 35369 29957
= 35368 1
+ 35337 122
+ 5 35372
+ 35346 137
+ 17 35374
= 35375 25
+ 35346 1
+ 35345 30027
= 35377 35378
* 387 474
* 122 35380
+ 35381 5
+ 35382 1
+ 35381 8
= 35383 35384
all 35385
spec 23 35328 10794
spec 35386 615 35387
spec 35379 122 35388
refl 35373
law 35390
subst 35376 35372 35330 35389 35391
+ 35347 1
+ 17 35377
= 35393 35394
+ 122 8
= 169 35396
all 35397
spec 23 5 10794
spec 35398 35337 35399
spec 35395 122 35400
subst 35371 35373 35331 35392 35401
refl 35367
law 35403
subst 35370 35366 35331 35402 35404
+ 35348 1
+ 388 35393
= 35406 35407
+ 30178 1
+ 30177 8
= 35409 35410
all 35411
spec 23 29885 10794
spec 35412 35338 35413
spec 35408 122 35414
subst 35365 35367 35332 35405 35415
refl 35360
law 35417
subst 35364 35359 35332 35416 35418
+ 35349 1
+ 35344 35406
= 35420 35421
* 17 35380
+ 35423 5
+ 35424 1
+ 35423 8
= 35425 35426
all 35427
spec 23 35327 10794
spec 35428 35339 35429
spec 35422 122 35430
subst 35358 35360 35333 35419 35431
refl 35354
law 35433
subst 35357 35353 35333 35432 35434
+ 35350 1
+ 5 35420
= 35436 35437
spec 23 1 10794
spec 22 35340 35439
spec 35438 122 35440
subst 35352 35354 35334 35435 35441
= 35308 28758
= 35307 1
+ 29827 250
+ 51 35445
* 13 35446
+ 5 17
+ 35343 387
+ 51 35449
* 35448 35450
= 35451 1
+ 35327 29885
+ 1 35453
+ 35454 35338
+ 35344 388
+ 5 35456
+ 35457 35347
= 35458 1
+ 35453 35338
+ 1 35460
+ 35456 35347
+ 5 35462
= 35463 8
+ 35456 1
+ 35344 29957
= 35465 35466
spec 35428 29885 35429
spec 35467 35338 35468
refl 35461
law 35470
subst 35464 35460 35340 35469 35471
+ 35457 1
+ 5 35465
= 35473 35474
spec 22 35453 35439
spec 35475 35338 35476
subst 35459 35461 35341 35472 35477
* 1 35446
* 5 35446
+ 35479 35480
* 5 35450
* 17 35450
+ 35482 35483
= 35484 1
+ 35454 35480
+ 35457 35483
= 35487 35473
= 35483 1
* 5 35445
+ 13359 35490
* 17 35449
+ 13360 35492
= 35493 1
+ 5 35490
+ 17 35492
= 35496 25
+ 35343 1
* 17 35498
+ 35345 70
= 35499 35500
spec 21707 29827 21708
spec 35501 250 35502
refl 35495
law 35504
subst 35497 35490 35337 35503 35505
+ 1 35492
= 35493 35507
refl 35491
law 35509
subst 35508 13359 5 13371 35510
subst 35494 35495 35338 35506 35511
spec 21703 35445 21709
subst 35489 35491 35338 35512 35513
refl 35486
law 35515
subst 35488 35480 35338 35514 35516
+ 1 35483
= 35484 35518
= 35482 1
* 1 35445
+ 52 35521
* 5 35449
+ 13359 35523
= 35524 1
+ 1 35521
+ 5 35523
= 35527 8
* 5 35498
+ 35344 59
= 35529 35530
spec 73 29827 29092
spec 35531 250 35532
refl 35526
law 35534
subst 35528 35521 35453 35533 35535
+ 1 35523
= 35524 35537
refl 35522
law 35539
subst 35538 52 1 29087 35540
subst 35525 35526 35454 35536 35541
spec 29091 35445 29093
subst 35520 35522 35454 35542 35543
refl 35481
law 35545
subst 35519 35479 35454 35544 35546
subst 35485 35486 35455 35517 35547
* 35448 1
+ 59 70
= 35549 35550
spec 80 1 10794
spec 79 5 35552
spec 35551 35446 35553
subst 35452 35481 35455 35548 35554
subst 35452 35455 35341 35478 35555
* 13 34316
* 35448 34343
= 35558 35549
= 34343 1
+ 35445 51
+ 35449 51
= 35562 1
+ 51 250
+ 29827 35564
+ 35343 440
+ 51 35498
= 35566 35567
+ 35380 8
+ 35380 1
+ 5 35570
= 35569 35571
all 35572
spec 34 29827 10794
spec 35573 51 35574
spec 35568 250 35575
+ 29827 32268
+ 387 51
+ 35343 35578
= 35579 35498
spec 30538 51 30539
refl 35577
law 35582
subst 35580 32268 35564 35581 35583
+ 35449 1
+ 35343 4033
= 35585 35586
+ 35380 5
+ 35588 1
= 35589 35569
all 35590
spec 23 29827 10794
spec 35591 250 35592
spec 35587 51 35593
subst 35563 35577 35565 35584 35594
subst 35563 35565 35446 35576 35595
s 35445
= 1 35562
+ 35445 0
s 35599
+ 35449 0
s 35601
= 35602 203
add0 35445
law 35604
refl 35600
law 35606
subst 35603 35599 35445 35605 35607
addS 35445 0
law 35609
subst 35563 35600 35597 35608 35610
refl 35561
law 35612
subst 35598 35561 35597 35611 35613
= 34343 203
= 34342 1
* 28731 250
* 35564 387
= 35618 1
+ 250 29827
spec 30538 29827 30539
+ 23342 29827
+ 3347 35343
+ 1 35343
= 35623 35624
spec 56 250 10794
refl 35622
law 35627
subst 35625 23342 250 35626 35628
* 35564 1
+ 55 1278
= 35630 35631
spec 27522 137 27523
spec 35632 250 35633
subst 35619 35622 35620 35629 35634
subst 35619 35620 35445 35621 35635
= 34342 29878
= 251 1
= 1 32268
= 32268 1
= 31883 203
add0 137
law 35642
refl 28768
law 35644
subst 35641 28767 137 35643 35645
addS 137 0
law 35647
subst 35640 28768 248 35646 35648
refl 28762
law 35650
subst 35639 28762 248 35649 35651
subst 35638 28762 28731 32271 35652
refl 34315
law 35654
subst 35637 248 28731 35653 35655
subst 35616 35617 35445 35636 35656
refl 34316
law 35658
subst 35615 34315 35445 35657 35659
subst 35560 35597 35561 35614 35660
subst 35560 35561 35446 35596 35661
refl 35557
law 35663
subst 35559 34316 35446 35662 35664
= 35307 34348
spec 21683 1 21684
refl 35303
law 35668
subst 35666 8 13 35667 35669
subst 35444 35557 35447 35665 35670
subst 35444 35447 35341 35556 35671
refl 35304
law 35673
subst 35443 35303 35341 35672 35674
subst 35336 35342 35334 35442 35675
subst 35335 35304 35334 35676 35674
+ 35331 35454
+ 29993 137
+ 35345 35679
+ 17 35680
+ 35681 35457
= 35682 1
+ 29885 35330
+ 35327 35684
+ 1 35685
+ 5 35686
+ 388 35680
+ 35344 35688
+ 5 35689
+ 17 35690
= 35691 1
+ 5 35685
+ 1 35693
+ 17 35689
+ 5 35695
= 35696 8
= 35695 1
+ 5 35684
+ 35327 35699
+ 17 35688
+ 35344 35701
= 35702 35363
+ 17 29957
+ 388 25
= 35704 35705
+ 5 123
= 35396 35707
all 35708
spec 34 5 10794
spec 35709 29885 35710
spec 35706 35330 35711
refl 35700
law 35713
subst 35703 35699 35332 35712 35714
+ 17 35363
+ 35344 25
= 35716 35717
spec 35709 35327 35710
spec 35718 35684 35719
subst 35698 35700 35333 35715 35720
refl 35694
law 35722
subst 35697 35693 35333 35721 35723
spec 35709 1 35710
spec 32 35685 35725
subst 35692 35694 35334 35724 35726
+ 35330 35454
+ 5 35728
+ 35680 35457
+ 17 35730
= 35731 25
= 35730 1
+ 29885 35329
+ 35327 35734
+ 1 35735
+ 35328 35736
+ 388 35679
+ 35344 35738
+ 5 35739
+ 35345 35740
= 35741 1
+ 35328 35735
+ 1 35743
+ 35345 35739
+ 5 35745
= 35746 8
= 35745 1
+ 35328 35734
+ 35327 35749
+ 35345 35738
+ 35344 35751
= 35752 35363
+ 35345 29957
+ 35345 1
+ 388 35755
= 35754 35756
+ 35381 1
+ 5 35758
= 35384 35759
all 35760
spec 34 35328 10794
spec 35761 29885 35762
spec 35757 35329 35763
refl 35750
law 35765
subst 35753 35749 35684 35764 35766
+ 35345 35363
+ 35344 35755
= 35768 35769
spec 35761 35327 35762
spec 35770 35734 35771
subst 35748 35750 35685 35767 35772
refl 35744
law 35774
subst 35747 35743 35685 35773 35775
+ 35345 8
+ 5 35755
= 35777 35778
spec 35761 1 35762
spec 35779 35735 35780
subst 35742 35744 35686 35776 35781
+ 35329 35454
+ 35328 35783
+ 35679 35457
+ 35345 35785
= 35786 35755
= 35785 1
+ 35327 29925
+ 1 35789
+ 615 35790
+ 35344 29927
+ 5 35792
+ 29993 35793
= 35794 1
+ 615 35789
+ 1 35796
+ 29993 35792
+ 5 35798
= 35799 8
= 35798 1
+ 615 29925
+ 35327 35802
+ 29993 29927
+ 35344 35804
= 35805 35363
+ 29993 29957
+ 388 30027
= 35807 35808
+ 30229 8
+ 30229 1
+ 5 35811
= 35810 35812
all 35813
spec 34 615 10794
spec 35814 29885 35815
spec 35809 122 35816
refl 35803
law 35818
subst 35806 35802 35734 35817 35819
+ 29993 35363
+ 35344 30027
= 35821 35822
spec 35814 35327 35815
spec 35823 29925 35824
subst 35801 35803 35735 35820 35825
refl 35797
law 35827
subst 35800 35796 35735 35826 35828
+ 29993 8
+ 5 30027
= 35830 35831
spec 35814 1 35815
spec 35832 35789 35833
subst 35795 35797 35736 35829 35834
+ 122 35454
+ 615 35836
+ 137 35457
+ 29993 35838
= 35839 30027
= 35838 1
+ 122 35453
+ 1 35842
+ 137 35456
+ 5 35844
= 35845 8
= 35844 1
+ 35327 29971
+ 137 388
+ 35344 35849
= 35850 35363
refl 35848
law 35852
subst 35851 29971 29925 29972 35853
+ 137 35363
+ 35344 138
= 35855 35856
+ 250 8
+ 5 3908
= 35858 35859
all 35860
spec 34 122 10794
spec 35861 35327 35862
spec 35857 29885 35863
subst 35847 35848 35789 35854 35864
refl 35843
law 35866
subst 35846 35842 35789 35865 35867
spec 35861 1 35862
spec 32262 35453 35869
subst 35841 35843 35790 35868 35870
refl 35837
law 35872
subst 35840 35836 35790 35871 35873
+ 35679 1
+ 29993 138
= 35875 35876
+ 30230 1
= 35878 35810
all 35879
spec 23 615 10794
spec 35880 122 35881
spec 35877 35454 35882
subst 35788 35837 35791 35874 35883
subst 35788 35791 35736 35835 35884
refl 35784
law 35886
subst 35787 35783 35736 35885 35887
+ 35680 1
+ 35345 35875
= 35889 35890
spec 35386 35329 35387
spec 35891 35454 35892
subst 35733 35784 35737 35888 35893
subst 35733 35737 35686 35782 35894
refl 35729
law 35896
subst 35732 35728 35686 35895 35897
+ 35681 1
+ 17 35889
= 35899 35900
spec 35398 35330 35399
spec 35901 35454 35902
subst 35683 35729 35687 35898 35903
subst 35683 35687 35334 35727 35904
+ 35331 35079
+ 35681 35319
= 35907 35899
= 35319 1
* 35446 1
* 35450 5
= 35911 1
* 35445 1
+ 55 35913
* 35449 5
+ 368 35915
= 35916 1
+ 1 35913
+ 5 35915
= 35919 8
= 35915 1
+ 31436 1278
* 35343 5
+ 35923 1425
= 35924 1
+ 35327 1278
+ 35344 1425
= 35927 35363
refl 35926
law 35929
subst 35928 1278 29885 29895 35930
+ 1 1425
= 35924 35932
= 35923 1
* 137 29885
* 250 388
= 35936 1
* 16153 250
* 615 1
* 5 1278
= 35939 35940
spec 85 137 16165
spec 35941 250 35942
* 1373 250
* 1339 387
= 35945 29878
spec 30212 1 30213
refl 35944
law 35948
subst 35946 1373 16153 35947 35949
= 1 35945
spec 32533 1 32534
spec 16181 250 35952
subst 35951 35944 35935 35953 35949
subst 35937 35944 35938 35950 35954
subst 35937 35938 35327 35943 35955
* 250 1425
= 35957 1278
refl 31437
law 35959
subst 35958 1278 29885 29895 35960
* 35343 1
* 250 1427
= 35962 35963
spec 32533 250 32534
spec 35964 1 35965
subst 35934 31437 35935 35961 35966
subst 35934 35935 35327 35956 35967
refl 35922
law 35969
subst 35933 31436 35327 35968 35970
subst 35925 35926 35453 35931 35971
* 35449 1
+ 35962 1427
= 35973 35974
* 35588 1
* 35380 1
+ 35977 59
= 35976 35978
all 35979
spec 80 29827 10794
spec 35980 250 35981
spec 35975 1 35982
subst 35921 35922 35453 35972 35983
refl 35918
law 35985
subst 35920 35913 35453 35984 35986
+ 1 35915
= 35916 35988
refl 35914
law 35990
subst 35989 55 1 22492 35991
subst 35917 35918 35454 35987 35992
* 35450 1
+ 55 35973
= 35994 35995
spec 27522 35445 27523
spec 35996 1 35997
subst 35912 35914 35454 35993 35998
= 35319 64
subst 36000 34316 35446 35662 35322
subst 35909 35910 35454 35999 36001
refl 35906
law 36003
subst 35908 35079 35454 36002 36004
+ 1 35319
= 35325 36006
= 35316 1
= 35316 28758
= 35315 1
= 35315 70
refl 35310
law 36012
subst 36011 34316 35446 35662 36013
subst 36010 35480 35338 35514 36014
refl 35311
law 36016
subst 36009 35310 35338 36015 36017
subst 36008 35366 35331 35402 36018
+ 35311 35079
refl 36020
law 36021
subst 36007 35311 35331 36019 36022
subst 35326 35906 35678 36005 36023
subst 35326 35678 35334 35905 36024
subst 35326 35334 35304 35677 36025
subst 35318 35079 17 35324 36026
subst 35309 35311 387 35314 36027
mp 35305 35306 36028
intro 36029
mp 35302 10794 36030
intro 36031
gen 36032
mp 35296 10794 36033
intro 36034
dne 36035
mp 35293 10794 36036
intro 36037
gen 36038
mp 342 35288 36039
intro 36040
dne 36041
mp 830 35282 36042
intro 36043
intro 36044
intro 36045
gen 36046
gen 36047
gen 36048
gen 36049
gen 36050
mp 840 35275 36051
intro 36052
+ 21965 17
* 940 36054
+ 122 36055
= 36056 1
* 1 1411
* 17 27960
* 1 36059
+ 17 1411
+ 5 36061
+ 36060 36062
+ 36058 36063
+ 16145 36064
+ 64 36065
* 5 36054
+ 36067 122
* 36068 248
+ 36069 17
= 1 36070
= 36070 1
+ 36060 36061
+ 36058 36073
+ 16145 36074
+ 64 36075
+ 36076 5
* 5 1409
* 122 28012
* 5 36079
+ 122 29816
+ 36080 36081
+ 31406 36082
+ 36078 36083
+ 15980 36084
+ 36085 17
= 36086 1
+ 36075 5
+ 64 36088
+ 36084 17
+ 15980 36090
+ 15980 1
= 36091 36092
= 36090 1
+ 36074 5
+ 16145 36095
+ 36083 17
+ 36078 36097
+ 36078 1
= 36098 36099
= 36097 1
+ 36073 5
+ 36058 36102
+ 36082 17
+ 31406 36104
+ 31406 1
= 36105 36106
= 36104 1
+ 36061 5
+ 36060 36109
+ 36081 17
+ 36080 36111
+ 36080 1
= 36112 36113
= 36111 1
+ 5 1411
+ 17 36116
+ 122 25
+ 17 123
= 36118 36119
spec 32263 5 32264
spec 36120 1411 36121
+ 1411 5
+ 17 36123
+ 29816 17
+ 122 36125
= 36126 123
spec 29867 5 29868
refl 36124
law 36129
subst 36127 36123 36116 36128 36130
+ 36081 1
+ 122 29865
= 36132 36133
spec 32281 1411 32282
spec 36134 5 36135
subst 36115 36124 36117 36131 36136
subst 36115 36117 36062 36122 36137
refl 36110
law 36139
subst 36114 36109 36062 36138 36140
+ 36082 1
+ 36080 36132
= 36142 36143
* 137 28116
* 17 36145
+ 36146 5
+ 36147 1
+ 36146 8
= 36148 36149
all 36150
spec 23 36060 10794
spec 36151 36061 36152
spec 36144 5 36153
subst 36108 36110 36063 36141 36154
refl 36103
law 36156
subst 36107 36102 36063 36155 36157
+ 36083 1
+ 31406 36142
= 36159 36160
* 17 29827
+ 36162 5
+ 36163 1
+ 36162 8
= 36164 36165
all 36166
spec 23 36058 10794
spec 36167 36073 36168
spec 36161 5 36169
subst 36101 36103 36064 36158 36170
refl 36096
law 36172
subst 36100 36095 36064 36171 36173
+ 36084 1
+ 36078 36159
= 36175 36176
* 17 1046
+ 36178 5
+ 36179 1
+ 36178 8
= 36180 36181
all 36182
spec 23 16145 10794
spec 36183 36074 36184
spec 36177 5 36185
subst 36094 36096 36065 36174 36186
refl 36089
law 36188
subst 36093 36088 36065 36187 36189
+ 36085 1
+ 15980 36175
= 36191 36192
+ 36123 1
+ 1411 8
= 36194 36195
all 36196
spec 23 64 10794
spec 36197 36075 36198
spec 36193 5 36199
subst 36087 36089 36066 36190 36200
= 36070 42
= 36069 1
+ 36058 17
+ 64 36204
* 36205 28729
+ 31406 122
+ 15980 36207
* 36208 28731
= 36209 1
+ 64 16145
+ 36211 36074
+ 15980 36078
+ 36213 1
+ 15980 36099
= 36214 36215
spec 36197 16145 36198
spec 36216 36074 36217
* 64 28729
* 36204 28729
+ 36219 36220
* 15980 28731
* 36207 28731
+ 36222 36223
= 36224 1
+ 36211 36220
+ 36213 36223
= 36227 36214
= 36223 1
+ 36058 36060
+ 36230 36061
+ 31406 36080
+ 36232 1
+ 31406 36113
= 36233 36234
spec 36167 36060 36168
spec 36235 36061 36236
* 36058 28729
* 17 28729
+ 36238 36239
* 31406 28731
* 122 28731
+ 36241 36242
= 36243 1
+ 36230 36239
+ 36232 36242
= 36246 36233
= 36242 1
+ 13360 1411
* 122 51
+ 36250 29816
= 36251 29866
spec 53 17 10794
refl 36249
law 36254
subst 36252 13360 17 36253 36255
* 122 440
+ 36250 663
= 36257 36258
spec 29964 51 29965
spec 36259 122 36260
subst 36248 36249 36061 36256 36261
refl 36245
law 36263
subst 36247 36239 36061 36262 36264
+ 1 36242
= 36243 36266
= 36241 1
* 36058 51
* 36058 122
+ 36269 36270
* 31406 51
* 31406 137
+ 36272 36273
= 36274 1
+ 36058 36270
+ 31406 36273
= 36277 36106
= 36273 1
* 1411 122
* 1 36280
* 29816 137
* 5 36282
= 36283 59
* 29816 1
* 122 1373
= 36285 36286
spec 29947 122 29948
spec 36287 122 36288
refl 36281
law 36290
subst 36284 36280 36059 36289 36291
* 31406 1
* 5 36285
= 36293 36294
spec 85 1411 16165
spec 36295 122 36296
subst 36279 36281 36060 36292 36297
refl 36276
law 36299
subst 36278 36270 36060 36298 36300
+ 1 36273
= 36274 36302
spec 53 36058 10794
refl 36271
law 36305
subst 36303 36269 36058 36304 36306
subst 36275 36276 36230 36301 36307
* 31406 440
+ 36272 36293
= 36309 36310
* 36162 8
* 36162 5
* 36162 1
+ 36313 36314
= 36312 36315
all 36316
spec 74 36058 10794
spec 36317 51 36318
spec 36311 122 36319
subst 36268 36271 36230 36308 36320
refl 36240
law 36322
subst 36267 36238 36230 36321 36323
subst 36244 36245 36231 36265 36324
* 36207 1
+ 36293 663
= 36326 36327
* 36163 1
+ 36314 59
= 36329 36330
all 36331
spec 80 36058 10794
spec 36332 17 36333
spec 36328 28729 36334
subst 36229 36240 36231 36325 36335
subst 36229 36231 36074 36237 36336
refl 36226
law 36338
subst 36228 36220 36074 36337 36339
+ 1 36223
= 36224 36341
= 36222 1
* 64 51
+ 36344 16202
* 15980 51
* 15980 137
+ 36346 36347
= 36348 1
+ 64 16202
+ 15980 36347
= 36351 36092
refl 36350
law 36353
subst 36352 16202 16145 16207 36354
+ 1 36347
= 36348 36356
spec 53 64 10794
refl 36345
law 36359
subst 36357 36344 64 36358 36360
subst 36349 36350 36211 36355 36361
* 15980 440
+ 36346 16203
= 36363 36364
* 1411 8
* 1411 5
+ 36367 30005
= 36366 36368
all 36369
spec 74 64 10794
spec 36370 51 36371
spec 36365 122 36372
subst 36343 36345 36211 36362 36373
refl 36221
law 36375
subst 36342 36219 36211 36374 36376
subst 36225 36226 36212 36340 36377
* 36208 1
+ 16203 36326
= 36379 36380
* 36123 1
+ 30005 59
= 36382 36383
all 36384
spec 80 64 10794
spec 36385 36204 36386
spec 36381 28729 36387
subst 36210 36221 36212 36378 36388
subst 36210 36212 36076 36218 36389
* 36205 271
* 36208 248
= 36392 36379
refl 36391
law 36394
subst 36393 271 28729 28781 36395
* 1 248
= 36069 36397
= 36068 1
+ 64 36058
+ 36400 17
+ 15980 31406
+ 36402 1
+ 15980 36106
= 36403 36404
spec 36197 36058 36198
spec 36405 17 36406
= 36068 30466
= 36067 1
* 1 36116
* 5 25
+ 15980 59
= 36411 36412
spec 73 5 29092
spec 36413 1411 36414
= 36067 59
= 36054 1
= 36054 42
refl 809
law 36419
subst 36418 719 1411 30143 36420
subst 36417 36123 36116 36128 36421
refl 812
law 36423
subst 36416 809 36116 36422 36424
subst 36409 36410 36400 36415 36425
refl 813
law 36427
subst 36408 812 36400 36426 36428
subst 36399 36401 36205 36407 36429
refl 814
law 36431
subst 36398 813 36205 36430 36432
subst 36203 36391 36206 36396 36433
subst 36203 36206 36076 36390 36434
refl 815
law 36436
subst 36202 814 36076 36435 36437
subst 36072 36077 36066 36201 36438
subst 36071 815 36066 36439 36437
+ 36060 36116
+ 36058 36441
+ 16145 36442
+ 64 36443
+ 17 36444
+ 17 29816
+ 36080 36446
+ 31406 36447
+ 36078 36448
+ 15980 36449
+ 122 36450
= 36451 1
+ 17 36443
+ 64 36453
+ 122 36449
+ 15980 36455
= 36456 36092
= 36455 1
+ 17 36442
+ 16145 36459
+ 122 36448
+ 36078 36461
= 36462 36099
= 36461 1
+ 17 36441
+ 36058 36465
+ 122 36447
+ 31406 36467
= 36468 36106
= 36467 1
+ 36060 36117
+ 122 36446
+ 36080 36472
= 36473 36113
refl 36471
law 36475
subst 36474 36117 36062 36122 36476
+ 122 36113
+ 36080 123
= 36478 36479
spec 32263 36060 32264
spec 36480 36116 36481
subst 36470 36471 36063 36477 36482
refl 36466
law 36484
subst 36469 36465 36063 36483 36485
+ 122 36106
+ 31406 123
= 36487 36488
spec 32263 36058 32264
spec 36489 36441 36490
subst 36464 36466 36064 36486 36491
refl 36460
law 36493
subst 36463 36459 36064 36492 36494
+ 122 36099
+ 36078 123
= 36496 36497
spec 32263 16145 32264
spec 36498 36442 36499
subst 36458 36460 36065 36495 36500
refl 36454
law 36502
subst 36457 36453 36065 36501 36503
+ 122 36092
+ 15980 123
= 36505 36506
spec 32263 64 32264
spec 36507 36443 36508
subst 36452 36454 36066 36504 36509
= 36056 123
= 36055 1
+ 1 573
+ 51 36513
* 36514 36116
+ 5 16161
+ 51 36516
* 36517 36446
= 36518 1
+ 16145 36230
+ 64 36520
+ 36116 36521
+ 36078 36232
+ 15980 36523
+ 36446 36524
= 36525 1
+ 36060 1411
+ 36058 36527
+ 16145 36528
+ 64 36529
+ 5 36530
+ 36080 29816
+ 31406 36532
+ 36078 36533
+ 15980 36534
+ 17 36535
= 36536 1
+ 5 36529
+ 64 36538
+ 17 36534
+ 15980 36540
= 36541 36092
= 36540 1
+ 5 36528
+ 16145 36544
+ 17 36533
+ 36078 36546
= 36547 36099
= 36546 1
+ 5 36527
+ 36058 36550
+ 17 36532
+ 31406 36552
= 36553 36106
+ 17 36113
+ 36080 25
= 36555 36556
spec 35709 36060 35710
spec 36557 1411 36558
refl 36551
law 36560
subst 36554 36550 36441 36559 36561
+ 17 36106
+ 31406 25
= 36563 36564
spec 35709 36058 35710
spec 36565 36527 36566
subst 36549 36551 36442 36562 36567
refl 36545
law 36569
subst 36548 36544 36442 36568 36570
+ 17 36099
+ 36078 25
= 36572 36573
spec 35709 16145 35710
spec 36574 36528 36575
subst 36543 36545 36443 36571 36576
refl 36539
law 36578
subst 36542 36538 36443 36577 36579
+ 17 36092
+ 15980 25
= 36581 36582
spec 35709 64 35710
spec 36583 36529 36584
subst 36537 36539 36444 36580 36585
+ 1411 36521
+ 5 36587
+ 29816 36524
+ 17 36589
= 36590 25
= 36589 1
+ 1411 36520
+ 64 36593
+ 29816 36523
+ 15980 36595
= 36596 36092
= 36595 1
+ 1411 36230
+ 16145 36599
+ 29816 36232
+ 36078 36601
= 36602 36099
= 36601 1
+ 1411 36060
+ 36058 36605
+ 29816 36080
+ 31406 36607
= 36608 36106
spec 29867 36060 29868
refl 36606
law 36611
subst 36609 36605 36527 36610 36612
+ 29816 36106
+ 31406 29865
= 36614 36615
+ 29827 8
+ 29827 1
+ 5 36618
= 36617 36619
all 36620
spec 34 1411 10794
spec 36621 36058 36622
spec 36616 36060 36623
subst 36604 36606 36528 36613 36624
refl 36600
law 36626
subst 36603 36599 36528 36625 36627
+ 29816 36099
+ 36078 29865
= 36629 36630
spec 36621 16145 36622
spec 36631 36230 36632
subst 36598 36600 36529 36628 36633
refl 36594
law 36635
subst 36597 36593 36529 36634 36636
+ 29816 36092
+ 15980 29865
= 36638 36639
spec 36621 64 36622
spec 36640 36520 36641
subst 36592 36594 36530 36637 36642
refl 36588
law 36644
subst 36591 36587 36530 36643 36645
+ 36446 1
+ 17 29865
= 36647 36648
spec 35398 1411 35399
spec 36649 36521 36650
subst 36526 36588 36531 36646 36651
subst 36526 36531 36444 36586 36652
* 51 36116
* 36513 36116
+ 36654 36655
* 51 36446
* 36516 36446
+ 36657 36658
= 36659 1
+ 36116 36655
+ 36446 36658
= 36662 36647
= 36658 1
+ 16145 36060
+ 36400 36665
+ 36078 36080
+ 36402 36667
= 36668 1
+ 36058 36665
+ 64 36670
+ 31406 36667
+ 15980 36672
= 36673 36092
+ 31406 36099
+ 36078 36106
= 36675 36676
+ 36162 1
+ 5 36678
= 36165 36679
all 36680
spec 34 36058 10794
spec 36681 16145 36682
spec 36677 36060 36683
refl 36671
law 36685
subst 36674 36670 36520 36684 36686
spec 36405 36665 36406
subst 36669 36671 36521 36687 36688
* 573 36116
+ 36410 36690
* 5 36446
* 16161 36446
+ 36692 36693
= 36694 1
+ 36400 36690
+ 36402 36693
= 36697 36403
= 36693 1
* 573 1411
+ 16160 36700
* 16161 17
* 16161 29816
+ 36702 36703
= 36704 1
+ 16145 36700
+ 36078 36703
= 36707 36099
= 36703 1
* 122 1411
* 1 36710
* 137 29816
* 5 36712
= 36713 59
= 36712 1
* 719 122
* 21965 137
= 36717 16153
refl 36716
law 36719
subst 36718 719 1411 30143 36720
= 1 36717
* 21965 1
* 137 663
= 36723 36724
spec 16182 17 16183
spec 36725 122 36726
subst 36722 36716 36710 36727 36720
subst 36715 36716 36280 36721 36728
subst 36715 36280 36059 36289 36729
refl 36711
law 36731
subst 36714 36710 36059 36730 36732
spec 16164 1411 16166
subst 36709 36711 36060 36733 36734
refl 36706
law 36736
subst 36708 36700 36060 36735 36737
+ 1 36703
= 36704 36739
= 36702 1
subst 36741 16150 16145 16159 16167
refl 36701
law 36743
subst 36740 16160 16145 36742 36744
subst 36705 36706 36665 36738 36745
* 16161 25
+ 36702 16162
= 36747 36748
* 29776 8
* 29776 5
* 29776 1
+ 36751 36752
= 36750 36753
all 36754
spec 74 573 10794
spec 36755 5 36756
spec 36749 1411 36757
subst 36699 36701 36665 36746 36758
refl 36696
law 36760
subst 36698 36690 36665 36759 36761
+ 1 36693
= 36694 36763
refl 36691
law 36765
subst 36764 36410 36400 36415 36766
subst 36695 36696 36666 36762 36767
* 36516 1
+ 59 16162
= 36769 36770
spec 79 573 35552
spec 36771 36116 36772
subst 36664 36691 36666 36768 36773
subst 36664 36666 36521 36689 36774
refl 36661
law 36776
subst 36663 36655 36521 36775 36777
+ 1 36658
= 36659 36779
= 36657 1
* 51 1411
+ 368 36782
* 51 29816
+ 22197 36784
= 36785 1
+ 5 36782
+ 17 36784
= 36788 25
spec 56 1411 10794
refl 36787
law 36791
subst 36789 36782 1411 36790 36792
+ 1 36784
= 36785 36794
refl 36783
law 36796
subst 36795 368 5 28745 36797
subst 36786 36787 36116 36793 36798
* 51 25
+ 22197 55
= 36800 36801
spec 27502 5 27503
spec 36802 1411 36803
subst 36781 36783 36116 36799 36804
refl 36656
law 36806
subst 36780 36654 36116 36805 36807
subst 36660 36661 36522 36778 36808
* 36517 1
+ 55 36769
= 36810 36811
spec 27522 36513 27523
spec 36812 36116 36813
subst 36519 36656 36522 36809 36814
subst 36519 36522 36444 36653 36815
* 36514 809
* 36517 36054
= 36818 36810
refl 36817
law 36820
subst 36819 809 36116 36422 36821
* 1 36054
= 36055 36823
= 940 1
+ 36513 51
+ 36516 51
= 36827 1
+ 51 573
+ 1 36829
+ 5 440
= 36831 27471
spec 34 1 10794
spec 33 51 36833
spec 36832 573 36834
+ 573 51
+ 1 36836
+ 16161 51
+ 5 36838
= 36839 8
+ 16161 1
+ 1 16161
= 36841 36842
spec 15 573 10794
spec 36843 51 36844
refl 36837
law 36846
subst 36840 36836 36829 36845 36847
+ 36516 1
+ 5 36841
= 36849 36850
spec 22 573 35439
spec 36851 51 36852
subst 36828 36837 36830 36848 36853
subst 36828 36830 36514 36835 36854
s 36513
= 1 36827
+ 36513 0
s 36858
+ 36516 0
s 36860
= 36861 203
add0 36513
law 36863
refl 36859
law 36865
subst 36862 36858 36513 36864 36866
addS 36513 0
law 36868
subst 36828 36859 36856 36867 36869
refl 36826
law 36871
subst 36857 36826 36856 36870 36872
= 940 203
= 256 1
* 28729 1
* 28731 5
= 36877 1
+ 55 663
+ 368 1371
= 36880 1
+ 1 663
+ 5 1371
= 36883 8
refl 36882
law 36885
subst 36884 663 573 16171 36886
+ 1 1371
= 36880 36888
refl 36879
law 36890
subst 36889 55 1 22492 36891
subst 36881 36882 36513 36887 36892
spec 28752 1 28753
subst 36878 36879 36513 36893 36894
= 256 64
refl 276
law 36897
subst 36896 271 28729 28781 36898
subst 36875 36876 36513 36895 36899
refl 808
law 36901
subst 36874 276 36513 36900 36902
subst 36825 36856 36826 36873 36903
subst 36825 36826 36514 36855 36904
refl 810
law 36906
subst 36824 808 36514 36905 36907
subst 36512 36817 36515 36822 36908
subst 36512 36515 36444 36816 36909
refl 811
law 36911
subst 36511 810 36444 36910 36912
subst 36057 36445 36066 36510 36913
subst 36057 36066 815 36440 36914
gen 36915
gen 36916
gen 36917
gen 36918
mp 820 36053 36919
intro 36920
imp 789 34879
all 36922
imp 36923 89
all 36924
imp 36925 89
imp 214 36926
all 36927
spec 36927 1 10794
mp 102 36929 23070
intro 36930
imp 288 34879
all 36932
imp 36933 89
all 36934
imp 36935 89
imp 244 36936
imp 36927 36937
all 36938
imp 23027 798
all 36940
imp 36941 89
all 36942
imp 36943 89
imp 107 36944
ind 36927
* 6 122
s 36947
* 36948 1
* 304 0
s 36950
= 36949 36951
imp 36952 89
all 36953
imp 36954 89
imp 23027 36955
all 36956
spec 36942 0 10794
mp 36957 36958 23054
intro 36959
intro 36960
mp 36945 36946 36961
spec 34820 5 34821
mp 112 36963 34823
mp 244 36964 10794
mp 214 10794 36965
* 34343 17
s 36967
= 34889 36968
imp 36969 89
all 36970
imp 36971 89
imp 29506 36972
all 36973
imp 36974 89
all 36975
imp 36976 89
* 750 5
= 36978 35080
imp 36979 89
all 36980
imp 36981 89
imp 36982 89
all 36983
* 864 5
= 36985 35092
imp 36986 89
all 36987
imp 36988 89
imp 36989 89
all 36990
imp 36991 89
imp 14681 36992
imp 28139 36993
imp 34341 36994
imp 2260 36995
imp 33928 14704
imp 654 36997
all 36998
* 959 5
s 35118
= 37000 37001
imp 37002 89
all 37003
imp 37004 89
imp 37005 89
all 37006
imp 37007 89
imp 244 37008
imp 34464 37009
imp 36999 37010
imp 2256 37011
all 37012
imp 734 3611
imp 654 37014
all 37015
* 991 5
* 23362 1
s 37018
= 37017 37019
imp 37020 89
all 37021
imp 37022 89
imp 37023 89
all 37024
imp 37025 89
imp 244 37026
imp 745 37027
imp 37016 37028
imp 2188 37029
all 37030
all 37031
spec 766 122 10794
spec 37032 17 37033
spec 37013 17 37034
spec 36996 5 37035
mp 730 37036 10794
mp 741 37037 10794
mp 28135 37038 28174
mp 1013 37039 10794
* 35211 17
s 37041
= 35243 37042
imp 37043 89
all 37044
imp 37045 89
imp 29521 37046
all 37047
imp 37048 89
all 37049
imp 37050 89
= 7 469
imp 37052 89
all 37053
imp 37054 89
* 34592 1
* 34623 17
s 37057
= 37056 37058
imp 37059 89
all 37060
imp 37061 89
imp 37055 37062
all 37063
imp 37064 89
all 37065
imp 37066 89
* 137 37042
+ 37068 17
* 35211 37069
s 37070
= 35243 37071
imp 37072 89
all 37073
imp 37074 89
imp 29521 37075
all 37076
* 17 35080
+ 37078 1
spec 37065 37079 10794
* 991 1
= 37081 5
imp 37082 89
all 37083
imp 37084 89
s 35319
* 34943 37086
* 122 37086
+ 37088 5
* 34343 37089
s 37090
= 1 37071
* 35211 1
s 37093
* 137 37094
+ 37095 1
* 35211 37096
s 37097
* 35213 37094
= 37098 37099
* 34623 1
s 37101
* 5 37102
+ 37103 1
* 34623 37104
s 37105
* 34623 5
s 37107
* 37108 37102
= 37106 37109
all 37110
spec 777 34343 10794
spec 37111 122 37112
spec 37100 5 37113
refl 37091
law 37115
subst 37092 37091 37087 37114 37116
imp 16286 89
* 35213 37042
= 35243 37119
imp 37120 89
all 37121
imp 37122 89
* 34623 250
s 37124
= 37081 37125
imp 37126 89
all 37127
imp 37128 89
* 37125 5
= 37081 37130
imp 37131 89
all 37132
imp 37133 89
imp 37129 37134
= 35163 17
imp 37136 89
all 37137
imp 37138 89
= 35163 69
imp 37140 89
all 37141
imp 37142 89
imp 37139 37143
all 37144
* 203 387
s 37146
spec 674 37147 10794
spec 37145 34943 37148
spec 37135 37086 37149
= 37056 37125
imp 37151 89
all 37152
imp 37153 89
imp 35240 37154
spec 37155 1 10794
spec 219 137 29291
spec 677 1 10794
spec 676 137 37158
mp 29521 37159 10794
mp 24472 37157 37160
mp 37118 37161 10794
mp 14740 37156 37162
mp 35247 37150 37163
mp 37123 10794 37164
intro 37165
* 34623 122
s 37167
* 37125 37168
= 37056 37169
imp 37170 89
all 37171
imp 37172 89
subst 1491 1 137 10794 13364
* 469 526
s 37175
* 37176 1
= 37177 5
imp 37178 89
all 37179
imp 37180 89
* 37086 34943
= 1 37119
* 35213 1
* 1 35213
= 37184 37185
spec 66 34943 10794
spec 37186 37086 37187
refl 37087
law 37189
subst 37183 37087 37182 37188 37190
* 33625 1
= 37192 37042
imp 37193 89
all 37194
imp 37195 89
= 37177 37168
imp 37197 89
all 37198
imp 37199 89
* 37168 5
= 37177 37201
imp 37202 89
all 37203
imp 37204 89
imp 37200 37205
* 1291 996
s 37207
* 37208 1
= 37209 17
imp 37210 89
all 37211
imp 37212 89
= 37209 69
imp 37214 89
all 37215
imp 37216 89
imp 37213 37217
all 37218
spec 674 33596 10794
spec 37219 37086 37220
spec 37206 34943 37221
* 33596 17
= 37223 37086
spec 37194 17 10794
mp 37224 37225 10794
intro 37226
mp 37196 37222 37227
subst 37181 37182 37087 37191 37228
subst 37173 137 1 37174 37229
mp 37123 10794 37230
intro 37231
mp 37118 37166 37232
intro 37233
dne 37234
subst 37085 37087 37091 37117 37235
intro 37236
gen 37237
mp 37077 37080 37238
intro 37239
mp 37067 10794 37240
intro 37241
gen 37242
mp 36981 10794 37243
intro 37244
dne 37245
mp 37051 10794 37246
intro 37247
gen 37248
mp 36984 37040 37249
intro 37250
dne 37251
mp 36977 10794 37252
intro 37253
gen 37254
mp 36925 36966 37255
intro 37256
dne 37257
intro 37258
intro 37259
gen 37260
mp 36939 36962 37261
mp 36928 36931 37262
intro 37263
intro 37264
gen 37265
gen 37266
mp 807 36921 37267
intro 37268
* 17 28553
+ 37270 5
* 122 37271
s 37272
= 37273 1
* 5 1655
* 1 37275
+ 3930 15980
+ 37276 37277
+ 51 37278
s 719
* 37280 28553
= 1 37281
= 37281 1
+ 51 15980
+ 51 3930
* 37284 37285
+ 51 1411
* 37287 28587
= 37288 1
+ 37276 15980
+ 37285 37290
* 5 36059
+ 37292 1411
+ 28587 37293
= 37294 1
+ 3930 37290
+ 51 37296
+ 16144 37293
+ 51 37298
= 37299 440
+ 37292 1
+ 16144 37301
+ 16144 1
+ 37292 37303
= 37302 37304
+ 1409 8
+ 5 28591
= 37306 37307
all 37308
spec 34 3930 10794
spec 37309 37276 37310
spec 37305 15980 37311
refl 37297
law 37313
subst 37300 37296 37278 37312 37314
+ 28587 1
+ 51 37303
= 37316 37317
spec 27473 3930 27474
spec 37318 37290 37319
subst 37295 37297 37279 37315 37320
* 51 37285
* 15980 37285
+ 37322 37323
* 51 28587
* 1411 28587
+ 37325 37326
= 37327 1
+ 37285 37323
+ 28587 37326
= 37330 37316
= 37326 1
+ 15980 37276
+ 1411 1
+ 1 1411
= 37334 37335
spec 15 15980 10794
spec 37336 37276 37337
* 15980 3930
+ 36346 37339
* 1411 51
* 1411 16144
+ 37341 37342
= 37343 1
+ 15980 37339
+ 1411 37342
= 37346 37334
= 37342 1
* 1 1655
* 5 37349
* 5 27960
* 17 37351
= 37352 1
* 64 1655
spec 16205 1655 16206
* 59 1655
* 69 27960
* 1 27960
= 37357 37358
refl 37356
law 37360
subst 37359 59 64 16192 37361
= 1 37357
spec 84 1655 16218
subst 37363 37356 37350 37364 37361
subst 37353 37356 37354 37362 37365
subst 37353 37354 37276 37355 37366
* 17 3930
* 5 37368
* 122 16144
* 17 37370
= 37371 70
= 37370 1
* 3930 17
spec 29937 17 29938
* 70 17
* 158 122
= 37377 573
refl 37376
law 37379
subst 37378 70 3930 29915 37380
= 1 37377
spec 16215 17 29949
subst 37382 37376 37368 37383 37380
subst 37373 37376 37374 37381 37384
subst 37373 37374 37349 37375 37385
refl 37369
law 37387
subst 37372 37368 37349 37386 37388
spec 30007 3930 30008
subst 37348 37369 37350 37389 37390
subst 37348 37350 37276 37367 37391
refl 37345
law 37393
subst 37347 37339 37276 37392 37394
+ 1 37342
= 37343 37396
spec 53 15980 10794
refl 37340
law 37399
subst 37397 36346 15980 37398 37400
subst 37344 37345 37333 37395 37401
* 1411 440
+ 37341 30005
= 37403 37404
* 29816 8
+ 31408 36285
= 37406 37407
all 37408
spec 74 15980 10794
spec 37409 51 37410
spec 37405 3930 37411
subst 37332 37340 37333 37402 37412
subst 37332 37333 37290 37338 37413
refl 37329
law 37415
subst 37331 37323 37290 37414 37416
+ 1 37326
= 37327 37418
= 37325 1
* 51 3930
+ 1546 37421
* 51 16144
+ 1546 37423
= 37424 1
+ 51 37421
+ 51 37423
= 37427 440
spec 56 3930 10794
refl 37426
law 37430
subst 37428 37421 3930 37429 37431
+ 1 37423
= 37424 37433
refl 37422
law 37435
subst 37434 1546 51 22162 37436
subst 37425 37426 37285 37432 37437
spec 27498 3930 27504
subst 37420 37422 37285 37438 37439
refl 37324
law 37441
subst 37419 37322 37285 37440 37442
subst 37328 37329 37291 37417 37443
* 37287 1
+ 55 30005
= 37445 37446
spec 27522 15980 27523
spec 37447 37285 37448
subst 37289 37324 37291 37444 37449
subst 37289 37291 37279 37321 37450
* 37284 768
* 37287 28553
= 37453 37445
= 28553 1
+ 3930 51
+ 1 16144
= 37303 37457
spec 15 3930 10794
spec 37458 51 37459
s 3930
= 1 28590
= 28590 1
+ 3930 0
s 37464
= 28606 203
add0 3930
law 37467
refl 37465
law 37469
subst 37466 37464 3930 37468 37470
addS 3930 0
law 37472
subst 37463 37465 37461 37471 37473
refl 37456
law 37475
subst 37462 37456 37461 37474 37476
= 28553 203
refl 768
law 37479
subst 37478 70 3930 29915 37480
subst 37455 37461 37456 37477 37481
subst 37455 37456 37285 37460 37482
refl 37452
law 37484
subst 37454 768 37285 37483 37485
* 1 28553
= 37281 37487
= 37280 1
+ 15980 51
spec 37336 51 37337
s 15980
+ 1411 51
= 1 37493
= 37493 1
+ 15980 0
s 37496
+ 1411 0
s 37498
= 37499 203
add0 15980
law 37501
refl 37497
law 37503
subst 37500 37496 15980 37502 37504
addS 15980 0
law 37506
subst 37495 37497 37492 37505 37507
refl 37490
law 37509
subst 37494 37490 37492 37508 37510
= 37280 203
refl 773
law 37513
subst 37512 69 15980 15984 37514
subst 37489 37492 37490 37511 37515
subst 37489 37490 37284 37491 37516
refl 774
law 37518
subst 37488 773 37284 37517 37519
subst 37283 37452 37286 37486 37520
subst 37283 37286 37279 37451 37521
subst 37282 774 37279 37522 37519
+ 37278 51
+ 16144 1411
+ 37292 37525
+ 37526 51
= 37527 1
+ 51 37277
+ 37276 37529
+ 37292 440
+ 51 37301
= 37531 37532
* 17 36079
+ 37534 8
+ 37534 1
+ 5 37536
= 37535 37537
all 37538
spec 34 37276 10794
spec 37539 51 37540
spec 37533 37277 37541
+ 37277 51
+ 37276 37543
+ 37525 51
+ 37292 37545
= 37546 37301
= 37545 1
+ 3930 37284
+ 16144 440
= 37550 37317
spec 37309 51 37310
spec 37551 15980 37552
+ 3930 37490
+ 16144 37493
= 37555 37303
refl 37554
law 37557
subst 37556 37490 37284 37491 37558
+ 37525 1
+ 16144 37334
= 37560 37561
+ 1409 5
+ 37563 1
= 37564 37306
all 37565
spec 23 3930 10794
spec 37566 15980 37567
spec 37562 51 37568
subst 37548 37554 37549 37559 37569
subst 37548 37549 37529 37553 37570
refl 37544
law 37572
subst 37547 37543 37529 37571 37573
+ 37526 1
+ 37292 37560
= 37575 37576
+ 37534 5
+ 37578 1
= 37579 37535
all 37580
spec 23 37276 10794
spec 37581 37277 37582
spec 37577 51 37583
subst 37528 37544 37530 37574 37584
subst 37528 37530 37279 37542 37585
s 37278
= 1 37527
+ 37278 0
s 37589
+ 37526 0
s 37591
= 37592 203
add0 37278
law 37594
refl 37590
law 37596
subst 37593 37589 37278 37595 37597
addS 37278 0
law 37599
subst 37528 37590 37587 37598 37600
refl 37524
law 37602
subst 37588 37524 37587 37601 37603
= 37273 203
= 37272 1
* 1 15980
+ 37607 5
+ 1 37608
* 17 37609
* 5 1411
+ 37611 17
+ 5 37612
* 122 37613
= 37614 1
* 17 37608
+ 70 37616
* 122 37612
+ 158 37618
= 37619 1
+ 3930 37616
+ 16144 37618
= 37622 37303
= 37618 1
* 17 37607
+ 37625 69
* 122 37611
+ 37627 719
= 37628 1
+ 37276 69
+ 37292 719
= 37631 37301
refl 37630
law 37633
subst 37632 69 15980 15984 37634
+ 1 719
= 37628 37636
= 37627 1
* 17 15980
* 1 37639
* 5 36710
= 37641 59
= 36710 1
* 15980 17
spec 30007 17 30008
* 69 17
= 36716 573
refl 37646
law 37648
subst 37647 69 15980 15984 37649
= 1 36716
spec 30018 17 30019
subst 37651 37646 37639 37652 37649
subst 37643 37646 37644 37650 37653
subst 37643 37644 37275 37645 37654
refl 37640
law 37656
subst 37642 37639 37275 37655 37657
* 3930 15980
spec 29937 15980 29938
* 70 15980
* 158 1411
= 37662 36058
refl 37661
law 37664
subst 37663 70 3930 29915 37665
= 1 37662
spec 16215 15980 29949
subst 37667 37661 37625 37668 37665
subst 37638 37661 37659 37666 37669
subst 37638 37659 37640 37660 37670
subst 37638 37640 37276 37658 37671
refl 37626
law 37673
subst 37637 37625 37276 37672 37674
subst 37629 37630 37290 37635 37675
+ 37611 1
* 122 37677
+ 37627 663
= 37678 37679
spec 29964 37607 29965
spec 37680 5 37681
subst 37624 37626 37290 37676 37682
refl 37621
law 37684
subst 37623 37616 37290 37683 37685
+ 1 37618
= 37619 37687
refl 37617
law 37689
subst 37688 70 3930 29915 37690
subst 37620 37621 37296 37686 37691
spec 29964 1 29965
spec 21706 37608 37693
subst 37615 37617 37296 37692 37694
subst 37615 37296 37278 37312 37695
= 37272 663
= 37271 1
+ 37608 1
+ 37612 5
= 37700 1
+ 37607 13
+ 37611 8
+ 5 37677
= 37703 37704
* 17 29816
+ 37706 8
+ 37706 1
+ 5 37708
= 37707 37709
all 37710
spec 34 37607 10794
spec 37711 1 37712
spec 37705 5 37713
+ 37607 8
+ 37611 18
= 37716 37677
refl 37715
law 37718
subst 37717 8 13 35667 37719
+ 37612 1
+ 37611 25
= 37721 37722
+ 37706 5
+ 37724 1
= 37725 37707
all 37726
spec 23 37607 10794
spec 37727 5 37728
spec 37723 1 37729
subst 37701 37715 37702 37720 37730
subst 37701 37702 37609 37714 37731
= 37271 13
= 37270 1
* 5 37285
* 17 28587
= 37736 1
+ 5 37607
spec 21683 37607 21684
* 5 3930
+ 13359 37740
* 17 16144
+ 13360 37742
= 37743 1
+ 5 37740
+ 17 37742
= 37746 25
= 37742 1
* 64 17
spec 16205 17 16206
* 59 17
* 69 122
= 37752 573
refl 37751
law 37754
subst 37753 59 64 16192 37755
= 1 37752
spec 84 17 16218
subst 37757 37751 37740 37758 37755
subst 37748 37751 37749 37756 37759
subst 37748 37749 37607 37750 37760
refl 37745
law 37762
subst 37747 37740 37607 37761 37763
+ 1 37742
= 37743 37765
refl 37741
law 37767
subst 37766 13359 5 13371 37768
subst 37744 37745 37738 37764 37769
spec 21703 3930 21709
subst 37737 37741 37738 37770 37771
subst 37737 37738 37608 37739 37772
= 37270 70
refl 769
law 37775
subst 37774 768 37285 37483 37776
subst 37734 37735 37608 37773 37777
refl 770
law 37779
subst 37733 769 37608 37778 37780
subst 37698 37699 37609 37732 37781
refl 771
law 37783
subst 37697 770 37609 37782 37784
subst 37606 37610 37278 37696 37785
refl 772
law 37787
subst 37605 771 37278 37786 37788
subst 37274 37587 37524 37604 37789
subst 37274 37524 37279 37586 37790
subst 37274 37279 774 37523 37791
gen 37792
gen 37793
gen 37794
mp 778 37269 37795
intro 37796
* 1838 5
* 33596 1
s 37799
= 37798 37800
imp 37801 89
all 37802
imp 37803 89
imp 37804 89
all 37805
imp 37806 89
= 58 250
imp 37808 89
all 37809
spec 34340 203 10794
spec 444 1 10794
mp 444 37811 37812
imp 910 196
imp 34205 37814
spec 23044 17 23045
spec 37815 122 37816
+ 203 5
= 37818 17
spec 787 5 10794
+ 6 17
= 37821 1
+ 51 13
+ 178 5
= 1 37824
= 37824 1
+ 32212 5
= 37827 1
+ 51 18
= 37829 440
refl 27471
law 37831
subst 37830 8 13 35667 37832
+ 32212 1
+ 51 25
= 37834 37835
spec 27473 5 27474
spec 37836 1 37837
subst 37828 27471 37823 37833 37838
= 37824 13
= 178 1
spec 21683 51 21684
= 1 32231
= 32231 1
= 32235 203
add0 5
law 37846
refl 21723
law 37848
subst 37845 21722 5 37847 37849
addS 5 0
law 37851
subst 37844 21723 6 37850 37852
refl 21718
law 37854
subst 37843 21718 6 37853 37855
subst 37841 21718 21679 37842 37856
refl 7
law 37858
subst 37840 6 21679 37857 37859
subst 37826 27470 37823 37839 37860
subst 37825 7 37823 37861 37859
+ 440 5
spec 27472 5 29071
= 37821 42
refl 37818
law 37866
subst 37865 203 440 21736 37867
subst 37822 37863 37823 37864 37868
subst 37822 37823 7 37862 37869
subst 37822 7 17 10794 37870
mp 37819 37820 37871
intro 37872
mp 789 37817 37873
mp 28035 37874 10794
mp 14681 37813 37875
* 34485 5
s 37192
= 37877 37878
imp 37879 89
all 37880
imp 37881 89
imp 37882 89
all 37883
imp 37884 89
* 1838 1
* 1837 1837
* 1837 37887
s 37888
= 37886 37889
imp 37890 89
all 37891
= 440 1837
imp 37893 89
all 37894
imp 37895 89
spec 717 746 10794
= 440 256
imp 37898 89
all 37899
imp 37900 89
imp 654 37901
imp 35026 37902
spec 661 178 10794
spec 37903 250 37904
mp 35022 37905 35057
mp 2256 37906 10794
mp 37896 37897 37907
* 251 526
s 37909
* 37910 5
s 37177
= 37911 37912
imp 37913 89
all 37914
imp 37915 89
imp 37916 89
all 37917
imp 37918 89
* 248 34484
* 28311 37920
+ 37921 5
* 34485 37922
= 37923 37878
imp 37924 89
all 37925
imp 37926 89
* 271 1837
* 28552 37928
+ 37929 1
spec 37917 37930 10794
* 1838 37930
* 33596 37929
s 37933
= 37932 37934
spec 37925 37929 10794
= 37923 1
* 1838 37929
+ 37938 37886
* 34485 37921
+ 37940 37877
= 37941 1
+ 37938 37889
* 34484 34484
* 34484 37944
s 37945
+ 37940 37946
= 37947 1
* 863 37929
s 37949
+ 37938 37950
* 3043 37921
s 37952
+ 37940 37953
= 37954 1
+ 1838 863
* 37956 37929
s 37957
+ 34485 3043
* 37959 37921
s 37960
* 1 37921
s 37962
= 37961 37963
= 1 33625
= 33625 1
+ 271 178
* 37967 387
s 37968
+ 248 271
* 37970 474
s 37971
= 37972 1
+ 1837 863
s 37974
= 1 37959
+ 34485 1
+ 34484 1
s 37978
= 37977 37979
spec 11 1837 10794
spec 37980 863 37981
refl 37956
law 37983
subst 37976 37956 37975 37982 37984
= 37972 203
* 37970 1
+ 259 276
= 37987 37988
+ 251 5
* 37990 1
* 251 1
+ 37992 59
= 37991 37993
all 37994
spec 80 271 10794
spec 37995 178 37996
spec 37989 387 37997
refl 37969
law 37999
subst 37986 37968 37974 37998 38000
subst 37973 37975 37956 37985 38001
s 30394
= 33625 38003
+ 271 17
s 38005
= 1 37970
addS 271 17
law 38008
refl 37967
law 38010
subst 38007 37967 38006 38009 38011
= 251 203
+ 248 122
= 1 38014
refl 38005
law 38016
subst 38015 38005 137 10794 38017
refl 248
law 38019
subst 38013 137 38005 38018 38020
subst 35638 38006 37967 38012 38021
refl 33596
law 38023
subst 38004 248 37967 38022 38024
subst 37966 37969 37956 38002 38025
subst 37965 33596 37956 38026 38024
refl 37958
law 38028
subst 37964 37956 33596 38027 38029
+ 37938 37949
s 38031
+ 37940 37952
s 38033
= 38034 203
= 1 37960
* 37959 1
* 34485 1
* 3043 1
+ 38038 38039
= 38037 38040
+ 37910 5
* 38042 1
* 37910 1
+ 38044 59
= 38043 38045
all 38046
spec 80 1838 10794
spec 38047 863 38048
spec 38041 37929 38049
refl 37957
law 38051
subst 38036 37957 38031 38050 38052
refl 38032
law 38054
subst 38035 38031 37957 38053 38055
addS 37938 37949
law 38057
subst 37955 38032 37958 38056 38058
subst 37955 37958 37934 38030 38059
+ 37940 203
= 37947 38061
= 1 37952
= 37952 1
* 178 28552
* 387 37928
* 38065 38066
* 474 37920
* 1 38068
= 38069 37945
* 271 28311
= 1 38071
= 38071 1
* 178 5
* 271 38074
* 248 28302
= 38076 259
refl 38075
law 38078
subst 38077 38074 387 10794 38079
+ 37611 16144
+ 15980 38081
+ 5 38082
= 1 38076
= 38076 1
+ 5 15980
* 28729 38086
* 28731 36061
= 38088 1
+ 38086 38081
+ 36061 1
+ 17 37334
= 38091 38092
spec 35398 15980 35399
spec 38093 38081 38094
* 51 38086
* 122 38086
+ 38096 38097
* 51 36061
* 137 36061
+ 38099 38100
= 38101 1
+ 38086 38097
+ 36061 38100
= 38104 38091
= 38100 1
+ 16144 37611
spec 28593 37611 28594
* 122 15980
+ 158 38109
* 137 1411
+ 156 38111
= 38112 1
+ 16144 38109
+ 1409 38111
= 38115 28591
= 38111 1
* 5 719
* 17 21965
= 38119 70
refl 38118
law 38121
subst 38120 719 1411 30143 38122
* 16144 17
spec 16231 17 16232
* 158 17
* 156 122
= 38127 573
refl 38126
law 38129
subst 38128 158 16144 16156 38130
= 1 38127
spec 31423 17 31424
subst 38132 38126 38109 38133 38130
subst 38117 38126 38124 38131 38134
subst 38117 38124 38118 38125 38135
subst 38117 38118 37611 38123 38136
refl 38114
law 38138
subst 38116 38109 37611 38137 38139
+ 1 38111
= 38112 38141
refl 38110
law 38143
subst 38142 158 16144 16156 38144
subst 38113 38114 38107 38140 38145
* 137 25
+ 156 1373
= 38147 38148
* 250 8
+ 1339 1278
= 38150 38151
all 38152
spec 74 122 10794
spec 38153 5 38154
spec 38149 15980 38155
subst 38106 38110 38107 38146 38156
subst 38106 38107 38081 38108 38157
refl 38103
law 38159
subst 38105 38097 38081 38158 38160
+ 1 38100
= 38101 38162
= 38099 1
* 51 15980
+ 368 38165
+ 22197 36782
= 38167 1
+ 5 38165
+ 17 36782
= 38170 25
spec 56 15980 10794
refl 38169
law 38173
subst 38171 38165 15980 38172 38174
+ 1 36782
= 38167 38176
refl 38166
law 38178
subst 38177 368 5 28745 38179
subst 38168 38169 38086 38175 38180
spec 36802 15980 36803
subst 38164 38166 38086 38181 38182
refl 38098
law 38184
subst 38163 38096 38086 38183 38185
subst 38102 38103 38090 38161 38186
spec 28752 38086 28753
subst 38089 38098 38090 38187 38188
subst 38089 38090 38083 38095 38189
* 28729 38074
* 28731 28302
= 38192 28750
= 28302 1
* 32212 5
* 28729 17
= 38196 1
+ 368 69
+ 22197 719
= 38199 1
+ 5 69
+ 17 719
= 38202 25
refl 38201
law 38204
subst 38203 69 15980 15984 38205
= 38199 37636
refl 38198
law 38208
subst 38207 368 5 28745 38209
subst 38200 38201 38086 38206 38210
= 36876 36879
spec 27522 17 27523
spec 38212 5 38213
subst 38197 38198 38086 38211 38214
= 28302 3930
refl 38074
law 38217
subst 38216 178 32212 32246 38218
subst 38194 38195 38086 38215 38219
refl 38191
law 38221
subst 38193 38074 38086 38220 38222
* 1 28302
= 38076 38224
subst 38225 271 28729 28781 38079
subst 38085 38191 38087 38223 38226
subst 38085 38087 38083 38190 38227
subst 38084 38075 38083 38228 38079
* 32212 28726
+ 17 1409
* 28729 38231
= 38232 1
+ 15980 37611
+ 28726 38234
+ 1411 37706
+ 38231 38236
= 38237 1
+ 16144 38234
+ 5 38239
+ 1409 38236
+ 17 38241
= 38242 25
= 38241 1
+ 15980 38107
+ 1409 37706
+ 1411 38246
= 38247 37334
refl 38245
law 38249
subst 38248 38107 38081 38108 38250
+ 1409 37334
+ 1411 28591
= 38252 38253
+ 1046 8
+ 5 30050
= 38255 38256
all 38257
spec 34 16144 10794
spec 38258 15980 38259
spec 38254 37611 38260
subst 38244 38245 38082 38251 38261
refl 38240
law 38263
subst 38243 38239 38082 38262 38264
+ 38231 1
+ 17 28591
= 38266 38267
spec 35398 16144 35399
spec 38268 38234 38269
subst 38238 38240 38083 38265 38270
* 51 28726
* 17 28726
+ 38272 38273
* 51 38231
* 122 38231
+ 38275 38276
= 38277 1
+ 28726 38273
+ 38231 38276
= 38280 38266
= 38276 1
+ 69 37742
* 122 1409
+ 719 38284
= 38285 1
+ 15980 37742
+ 1411 38284
= 38288 37334
= 38284 1
* 15980 122
spec 30007 122 30008
* 719 137
= 38293 16153
refl 37752
law 38295
subst 38294 69 15980 15984 38296
= 1 38293
spec 30018 122 30019
subst 38298 37752 37742 38299 38296
subst 38290 37752 38291 38297 38300
subst 38290 38291 37611 38292 38301
refl 38287
law 38303
subst 38289 37742 37611 38302 38304
+ 1 38284
= 38285 38306
refl 38283
law 38308
subst 38307 69 15980 15984 38309
subst 38286 38287 38234 38305 38310
* 122 25
+ 719 663
= 38312 38313
spec 29964 5 29965
spec 38314 16144 38315
subst 38282 38283 38234 38311 38316
refl 38279
law 38318
subst 38281 38273 38234 38317 38319
+ 1 38276
= 38277 38321
= 38275 1
+ 368 37423
* 51 1409
+ 22197 38325
= 38326 1
+ 5 37423
+ 17 38325
= 38329 25
spec 56 16144 10794
refl 38328
law 38332
subst 38330 37423 16144 38331 38333
+ 1 38325
= 38326 38335
refl 38324
law 38337
subst 38336 368 5 28745 38338
subst 38327 38328 28726 38334 38339
spec 36802 16144 36803
subst 38323 38324 28726 38340 38341
refl 38274
law 38343
subst 38322 38272 28726 38342 38344
subst 38278 38279 38235 38320 38345
spec 38212 28726 38213
subst 38233 38274 38235 38346 38347
subst 38233 38235 38083 38271 38348
* 32212 28552
* 28729 28311
= 38351 36876
refl 38350
law 38353
subst 38352 28552 28726 28785 38354
* 1 28311
= 38071 38356
refl 38065
law 38358
subst 38357 178 32212 32246 38359
subst 38073 38350 38230 38355 38360
subst 38073 38230 38083 38349 38361
subst 38073 38083 38075 38229 38362
subst 38073 38075 1837 38080 38363
subst 38072 38065 1837 38364 38359
* 34484 1
= 38366 37945
= 1 38068
= 38068 1
* 387 271
* 38370 1837
* 474 248
* 38372 34484
* 1 34484
= 38373 38374
= 4250 30394
spec 66 387 10794
spec 38376 271 38377
refl 38371
law 38379
subst 38375 38370 1837 38378 38380
= 1 38373
* 38372 1
* 474 259
= 38383 38384
* 13092 1
* 526 59
= 38386 38387
all 38388
spec 86 387 10794
spec 38389 271 38390
spec 38385 1837 38391
subst 38382 38371 38066 38392 38380
subst 38369 38371 37887 38381 38393
refl 38066
law 38395
subst 38368 38066 37887 38394 38396
refl 37888
law 38398
subst 38367 37887 38066 38397 38399
subst 38070 1837 38065 38365 38400
* 28311 1
* 3043 38402
* 38071 4250
= 38403 38404
* 33555 59
* 256 12994
= 38406 38407
all 38408
* 27741 59
* 546 70
= 38410 38411
all 38412
all 38413
spec 725 178 10794
spec 38414 387 38415
spec 38409 28552 38416
spec 38405 37928 38417
subst 38064 38067 37888 38401 38418
refl 37949
law 38420
subst 38063 37949 37888 38419 38421
refl 37943
law 38423
subst 38062 37888 37949 38422 38424
subst 37948 37951 37934 38060 38425
+ 37940 1
= 37941 38427
refl 37939
law 38429
subst 38428 37886 37889 10794 38430
subst 37942 37943 37934 38426 38431
+ 37921 1
* 34485 38433
+ 37940 38038
= 38434 38435
* 37910 8
+ 37911 38044
= 38437 38438
all 38439
spec 74 1838 10794
spec 38440 37929 38441
spec 38436 1 38442
subst 37937 37939 37934 38432 38443
mp 37935 37936 38444
intro 38445
mp 37927 37931 38446
intro 38447
mp 37919 10794 38448
intro 38449
gen 38450
mp 37892 37908 38451
intro 38452
dne 38453
mp 37885 10794 38454
intro 38455
gen 38456
mp 37810 37876 38457
intro 38458
dne 38459
mp 37807 10794 38460
intro 38461
gen 38462
mp 243 10794 38463
intro 38464
dne 38465
intro 38466
intro 38467
intro 38468
intro 38469
gen 38470
gen 38471
gen 38472
gen 38473
mp 767 37797 38474
intro 38475
* 21965 69
= 38477 1
* 122 83
* 122 69
* 137 38480
= 38481 1
* 122 16204
* 156 158
= 1 38484
spec 31423 70 31424
refl 721
law 38487
subst 38485 721 38483 38486 38488
= 38481 1373
= 38480 1
* 17 158
= 1 38492
= 38492 1
= 38492 70
refl 16204
law 38496
subst 38495 70 3930 29915 38497
subst 38494 37740 37607 37761 38498
subst 38493 16204 37607 38499 38497
* 17 64
= 38109 1
* 1 69
= 38118 59
refl 38503
law 38505
subst 38504 69 15980 15984 38506
* 3930 5
spec 29937 5 29938
* 70 5
= 38126 3930
refl 38510
law 38512
subst 38511 70 3930 29915 38513
= 1 38126
spec 16215 5 29949
subst 38515 38510 38501 38516 38513
subst 38502 38510 38508 38514 38517
subst 38502 38508 38503 38509 38518
subst 38502 38503 37607 38507 38519
= 38480 663
refl 83
law 38522
subst 38521 59 64 16192 38523
subst 38491 38501 37607 38520 38524
subst 38491 37607 16204 38500 38525
refl 38479
law 38527
subst 38490 83 16204 38526 38528
subst 38482 38483 721 38489 38529
spec 36725 59 36726
subst 38478 38479 721 38530 38531
gen 38532
gen 38533
gen 38534
gen 38535
mp 726 38476 38536
intro 38537
* 17 1655
s 38539
= 29490 38540
imp 38541 89
all 38542
imp 38543 89
s 59
* 6 38545
= 38546 712
spec 38542 38545 10794
s 64
* 203 38549
* 1 27719
s 38551
= 38550 38552
* 6 5
s 38554
* 28963 38555
= 38556 1
+ 27719 38551
+ 27719 38558
+ 27719 38559
+ 1 38560
+ 1 38561
+ 1 38562
+ 51 38563
+ 51 38564
* 203 28258
s 38566
* 6 1560
s 38568
= 1 38569
= 38569 1
+ 38564 51
+ 710 711
+ 710 38573
+ 710 38574
+ 5 38575
+ 5 38576
+ 5 38577
+ 51 38578
+ 38579 51
= 38580 1
+ 38563 51
+ 51 38582
+ 38578 51
+ 51 38584
= 38585 440
= 38584 1
+ 51 38562
+ 1 38588
spec 36832 38562 36834
+ 38562 51
+ 1 38591
+ 38577 51
+ 5 38593
= 38594 8
= 38593 1
+ 51 38561
+ 1 38597
spec 36832 38561 36834
+ 38561 51
+ 1 38600
+ 38576 51
+ 5 38602
= 38603 8
= 38602 1
+ 51 38560
+ 1 38606
spec 36832 38560 36834
+ 38560 51
+ 1 38609
+ 38575 51
+ 5 38611
= 38612 8
= 38611 1
+ 51 38559
+ 27719 38615
+ 710 440
= 38617 29177
spec 29168 51 29169
spec 38618 38559 38619
+ 38559 51
+ 27719 38621
+ 38574 51
+ 710 38623
= 38624 1566
= 38623 1
+ 51 38558
+ 27719 38627
spec 38618 38558 38619
+ 38558 51
+ 27719 38630
+ 38573 51
+ 710 38632
= 38633 1566
= 38632 1
+ 51 38551
+ 27719 38636
spec 38618 38551 38619
+ 38551 51
+ 27719 38639
+ 711 51
+ 710 38641
= 38642 1566
+ 711 1
+ 1 711
= 38644 38645
spec 15 38551 10794
spec 38646 51 38647
refl 38640
law 38649
subst 38643 38639 38636 38648 38650
+ 38573 1
+ 710 38644
= 38652 38653
+ 1655 5
+ 38655 1
= 38656 29165
all 38657
spec 23 27719 10794
spec 38658 38551 38659
spec 38654 51 38660
subst 38635 38640 38637 38651 38661
subst 38635 38637 38627 38638 38662
refl 38631
law 38664
subst 38634 38630 38627 38663 38665
+ 38574 1
+ 710 38652
= 38667 38668
spec 38658 38558 38659
spec 38669 51 38670
subst 38626 38631 38628 38666 38671
subst 38626 38628 38615 38629 38672
refl 38622
law 38674
subst 38625 38621 38615 38673 38675
+ 38575 1
+ 710 38667
= 38677 38678
spec 38658 38559 38659
spec 38679 51 38680
subst 38614 38622 38616 38676 38681
subst 38614 38616 38606 38620 38682
refl 38610
law 38684
subst 38613 38609 38606 38683 38685
+ 38576 1
+ 5 38677
= 38687 38688
spec 22 38560 35439
spec 38689 51 38690
subst 38605 38610 38607 38686 38691
subst 38605 38607 38597 38608 38692
refl 38601
law 38694
subst 38604 38600 38597 38693 38695
+ 38577 1
+ 5 38687
= 38697 38698
spec 22 38561 35439
spec 38699 51 38700
subst 38596 38601 38598 38696 38701
subst 38596 38598 38588 38599 38702
refl 38592
law 38704
subst 38595 38591 38588 38703 38705
+ 38578 1
+ 5 38697
= 38707 38708
spec 22 38562 35439
spec 38709 51 38710
subst 38587 38592 38589 38706 38711
subst 38587 38589 38564 38590 38712
refl 38583
law 38714
subst 38586 38582 38564 38713 38715
+ 38579 1
+ 51 38707
= 38717 38718
spec 27473 38563 27474
spec 38719 51 38720
subst 38581 38583 38565 38716 38721
s 38564
= 1 38580
+ 38564 0
s 38725
+ 38579 0
s 38727
= 38728 203
add0 38564
law 38730
refl 38726
law 38732
subst 38729 38725 38564 38731 38733
addS 38564 0
law 38735
subst 38581 38726 38723 38734 38736
refl 38572
law 38738
subst 38724 38572 38723 38737 38739
= 38569 203
= 38568 1
* 440 29065
+ 5 710
+ 5 38744
+ 51 38745
* 21679 38746
= 38747 1
+ 1 38559
+ 29065 38749
+ 5 38574
+ 38746 38751
= 38752 1
+ 29064 38749
+ 51 38754
+ 38745 38751
+ 51 38756
= 38757 440
= 38756 1
+ 29063 38749
+ 1 38760
+ 38744 38751
+ 5 38762
= 38763 8
= 38762 1
+ 27719 38749
+ 1 38766
+ 710 38751
+ 5 38768
= 38769 8
spec 29164 38559 29170
refl 38767
law 38772
subst 38770 38766 38561 38771 38773
+ 38744 1
= 38775 29163
spec 22 27719 35439
spec 38776 38749 38777
subst 38765 38767 38562 38774 38778
refl 38761
law 38780
subst 38764 38760 38562 38779 38781
+ 38745 1
+ 5 38775
= 38783 38784
spec 22 29063 35439
spec 38785 38749 38786
subst 38759 38761 38563 38782 38787
refl 38755
law 38789
subst 38758 38754 38563 38788 38790
+ 38746 1
+ 51 38783
= 38792 38793
spec 27473 29064 27474
spec 38794 38749 38795
subst 38753 38755 38564 38791 38796
* 51 29065
* 1 29065
+ 38798 38799
* 51 38746
* 5 38746
+ 38801 38802
= 38803 1
+ 29065 38799
+ 38746 38802
= 38806 38792
= 38802 1
* 1 29064
+ 52 38809
* 5 38745
+ 13359 38811
= 38812 1
+ 1 38809
+ 5 38811
= 38815 8
= 38811 1
* 1 29063
+ 27719 38818
* 5 38744
+ 710 38820
= 38821 1566
* 5 8
+ 710 59
= 38823 38824
spec 73 1 29092
spec 38825 27719 38826
refl 38819
law 38828
subst 38822 38818 38558 38827 38829
spec 38825 29063 38826
subst 38817 38819 38559 38830 38831
refl 38814
law 38833
subst 38816 38809 38559 38832 38834
+ 1 38811
= 38812 38836
refl 38810
law 38838
subst 38837 52 1 29087 38839
subst 38813 38814 38749 38835 38840
spec 29091 29064 29093
subst 38808 38810 38749 38841 38842
refl 38805
law 38844
subst 38807 38799 38749 38843 38845
+ 1 38802
= 38803 38847
= 38801 1
* 51 29064
+ 1546 38850
* 51 38745
+ 1546 38852
= 38853 1
+ 51 38850
+ 51 38852
= 38856 440
= 38852 1
* 51 29063
+ 55 38859
* 51 38744
+ 368 38861
= 38862 1
+ 1 38859
+ 5 38861
= 38865 8
= 38861 1
* 51 27719
+ 55 38868
* 51 710
+ 368 38870
= 38871 1
+ 1 38868
+ 5 38870
= 38874 8
spec 56 27719 10794
refl 38873
law 38877
subst 38875 38868 27719 38876 38878
+ 1 38870
= 38871 38880
refl 38869
law 38882
subst 38881 55 1 22492 38883
subst 38872 38873 29063 38879 38884
spec 27502 1 27503
spec 27501 27719 38886
subst 38867 38869 29063 38885 38887
refl 38864
law 38889
subst 38866 38859 29063 38888 38890
+ 1 38861
= 38862 38892
refl 38860
law 38894
subst 38893 55 1 22492 38895
subst 38863 38864 29064 38891 38896
spec 27501 29063 38886
subst 38858 38860 29064 38897 38898
refl 38855
law 38900
subst 38857 38850 29064 38899 38901
+ 1 38852
= 38853 38903
refl 38851
law 38905
subst 38904 1546 51 22162 38906
subst 38854 38855 29065 38902 38907
spec 27498 29064 27504
subst 38849 38851 29065 38908 38909
refl 38800
law 38911
subst 38848 38798 29065 38910 38912
subst 38804 38805 38750 38846 38913
spec 27521 29065 29122
subst 38748 38800 38750 38914 38915
subst 38748 38750 38564 38797 38916
* 440 28258
* 21679 1560
= 38919 27519
refl 38918
law 38921
subst 38920 28258 29065 29138 38922
* 1 1560
= 38568 38924
refl 38566
law 38926
subst 38925 203 440 21736 38927
subst 38742 38918 38743 38923 38928
subst 38742 38743 38564 38917 38929
refl 38567
law 38931
subst 38741 38566 38564 38930 38932
subst 38571 38723 38572 38740 38933
subst 38571 38572 38565 38722 38934
subst 38570 38567 38565 38935 38932
+ 51 29063
* 27468 38937
+ 51 21679
+ 51 38744
* 38939 38940
= 38941 1
+ 1 38749
+ 51 38943
+ 38937 38944
+ 5 38751
+ 51 38946
+ 38940 38947
= 38948 1
+ 29063 38944
+ 51 38950
+ 38744 38947
+ 51 38952
= 38953 440
= 38952 1
+ 27719 38944
+ 1 38956
+ 710 38947
+ 5 38958
= 38959 8
= 38958 1
+ 27719 38943
+ 51 38962
+ 710 38946
+ 51 38964
= 38965 440
= 38964 1
spec 29164 38749 29170
subst 38967 38767 38562 38774 38968
refl 38963
law 38970
subst 38966 38962 38562 38969 38971
spec 38618 38943 38619
subst 38961 38963 38588 38972 38973
refl 38957
law 38975
subst 38960 38956 38588 38974 38976
spec 38776 38944 38777
subst 38955 38957 38589 38977 38978
subst 38955 38589 38564 38590 38979
refl 38951
law 38981
subst 38954 38950 38564 38980 38982
+ 38940 1
+ 51 38775
= 38984 38985
spec 27473 29063 27474
spec 38986 38944 38987
subst 38949 38951 38565 38983 38988
* 51 38937
* 440 38937
+ 38990 38991
* 51 38940
* 21679 38940
+ 38993 38994
= 38995 1
+ 38937 38991
+ 38940 38994
= 38998 38984
= 38994 1
+ 1 38558
+ 38937 39001
+ 5 38573
+ 38940 39003
= 39004 1
+ 29063 39001
+ 51 39006
+ 38744 39003
+ 51 39008
= 39009 440
= 39008 1
+ 27719 39001
+ 1 39012
+ 710 39003
+ 5 39014
= 39015 8
spec 29164 38558 29170
refl 39013
law 39018
subst 39016 39012 38749 39017 39019
spec 38776 39001 38777
subst 39011 39013 38943 39020 39021
refl 39007
law 39023
subst 39010 39006 38943 39022 39024
spec 38986 39001 38987
subst 39005 39007 38944 39025 39026
* 1 38937
+ 38990 39028
* 5 38940
+ 38993 39030
= 39031 1
+ 38937 39028
+ 38940 39030
= 39034 38984
= 39030 1
+ 52 38818
+ 13359 38820
= 39038 1
+ 1 38818
+ 5 38820
= 39041 8
refl 39040
law 39043
subst 39042 38818 38558 38827 39044
+ 1 38820
= 39038 39046
refl 39037
law 39048
subst 39047 52 1 29087 39049
subst 39039 39040 39001 39045 39050
spec 29091 29063 29093
subst 39036 39037 39001 39051 39052
refl 39033
law 39054
subst 39035 39028 39001 39053 39055
+ 1 39030
= 39031 39057
= 38993 1
+ 1546 38859
+ 1546 38861
= 39061 1
+ 51 38859
+ 51 38861
= 39064 440
refl 39063
law 39066
subst 39065 38859 29063 38888 39067
= 39061 38892
refl 39060
law 39070
subst 39069 1546 51 22162 39071
subst 39062 39063 38937 39068 39072
spec 27498 29063 27504
subst 39059 39060 38937 39073 39074
refl 39029
law 39076
subst 39058 38990 38937 39075 39077
subst 39032 39033 39002 39056 39078
spec 27521 38937 29122
subst 39000 39029 39002 39079 39080
subst 39000 39002 38944 39027 39081
refl 38997
law 39083
subst 38999 38991 38944 39082 39084
+ 1 38994
= 38995 39086
refl 38992
law 39088
subst 39087 38990 38937 39075 39089
subst 38996 38997 38945 39085 39090
* 38939 1
+ 55 27519
= 39092 39093
spec 27522 440 27523
spec 39094 38937 39095
subst 38942 38992 38945 39091 39096
subst 38942 38945 38565 38989 39097
* 203 1
s 39099
* 27468 39100
* 38939 38555
= 39102 39092
= 38555 1
+ 29063 51
+ 38744 51
= 39106 1
+ 1 29140
spec 36832 27719 36834
+ 1 29185
+ 5 29187
= 39111 8
refl 39110
law 39113
subst 39112 29185 29140 29186 39114
spec 38776 51 38777
subst 39107 39110 39108 39115 39116
subst 39107 39108 38937 39109 39117
s 29063
= 1 39106
+ 29063 0
s 39121
+ 38744 0
s 39123
= 39124 203
add0 29063
law 39126
refl 39122
law 39128
subst 39125 39121 29063 39127 39129
addS 29063 0
law 39131
subst 39107 39122 39119 39130 39132
refl 39105
law 39134
subst 39120 39105 39119 39133 39135
= 38555 203
= 38554 1
* 440 1
* 21679 5
= 39140 1
+ 55 27719
+ 368 710
= 39143 29085
refl 39142
law 39145
subst 39144 55 1 22492 39146
spec 27521 1 29122
subst 39141 39142 29063 39147 39148
= 38554 64
refl 39099
law 39151
subst 39150 203 440 21736 39152
subst 39138 39139 29063 39149 39153
refl 39100
law 39155
subst 39137 39099 29063 39154 39156
subst 39104 39119 39105 39136 39157
subst 39104 39105 38937 39118 39158
refl 39101
law 39160
subst 39103 39100 38937 39159 39161
* 1 38555
= 38556 39163
s 203
= 28963 1
+ 440 51
+ 21679 51
= 39168 1
+ 51 21715
+ 51 21718
= 39171 440
refl 39170
law 39173
subst 39172 21715 440 21717 39174
spec 27472 51 29071
subst 39169 39170 27468 39175 39176
s 440
= 1 39168
+ 440 0
s 39180
+ 21679 0
s 39182
= 39183 203
add0 440
law 39185
refl 39181
law 39187
subst 39184 39180 440 39186 39188
addS 440 0
law 39190
subst 39169 39181 39178 39189 39191
refl 39167
law 39193
subst 39179 39167 39178 39192 39194
= 28963 203
refl 39165
law 39197
subst 39196 203 440 21736 39198
subst 39166 39178 39167 39195 39199
subst 39166 39167 27468 39177 39200
* 39165 39100
refl 39202
law 39203
subst 39164 39165 27468 39201 39204
subst 38557 39101 38938 39162 39205
subst 38557 38938 38565 39098 39206
subst 38557 38565 38567 38936 39207
subst 38553 203 5 29489 39208
mp 38547 38548 39209
intro 39210
mp 38544 10794 39211
intro 39212
gen 39213
mp 206 29468 39214
intro 39215
dne 39216
intro 39217
gen 39218
mp 718 38538 39219
intro 39220
spec 208 1 10794
spec 12720 1 12721
mp 654 39223 10794
mp 12718 39224 21454
intro 39225
mp 202 39222 39226
intro 39227
gen 39228
mp 709 39221 39229
intro 39230
imp 28998 693
imp 654 39232
all 39233
imp 39234 697
imp 39235 89
imp 39236 89
imp 654 39237
imp 39238 89
imp 39239 89
all 39240
imp 39241 89
imp 705 39242
all 39243
imp 226 89
all 39245
imp 39246 89
imp 39247 693
imp 654 39248
all 39249
imp 39250 210
imp 39251 89
imp 39252 89
imp 654 39253
imp 39254 89
imp 39255 89
all 39256
imp 39257 89
ind 705
= 59 178
imp 39260 89
all 39261
imp 39262 89
imp 39247 39263
imp 654 39264
all 39265
imp 112 89
imp 39266 39267
imp 39268 89
imp 39269 89
imp 444 39270
imp 39271 89
spec 39256 203 10794
mp 444 10794 37812
= 440 0
imp 39275 89
all 39276
imp 39277 89
spec 191 0 10794
spec 27922 1 27923
spec 27921 0 39280
mp 654 39281 10794
mp 39247 39282 10794
mp 39278 39279 39283
intro 39284
dne 39285
intro 39286
intro 39287
gen 39288
mp 39266 10794 39289
mp 112 39290 34823
intro 39291
mp 39269 39274 39292
intro 39293
mp 39272 39273 39294
intro 39295
mp 39258 39259 39296
= 8 248
imp 39298 89
all 39299
imp 39300 89
imp 39301 693
imp 654 39302
all 39303
imp 39304 28067
imp 39305 89
imp 39306 89
imp 654 39307
imp 39308 89
imp 39309 89
all 39310
imp 39311 89
* 5 178
= 440 39313
imp 39314 89
all 39315
imp 39316 89
* 17 271
= 59 39318
imp 39319 89
all 39320
imp 39321 89
imp 28998 39322
imp 654 39323
all 39324
= 123 39313
imp 39326 89
all 39327
imp 39328 89
imp 39329 89
imp 39325 39330
imp 39331 89
imp 39332 89
imp 39317 39333
imp 39334 89
spec 39310 29132 10794
= 440 178
imp 39337 89
all 39338
imp 39339 89
spec 661 1 10794
spec 660 6 39341
mp 654 39342 10794
spec 444 5 10794
mp 39340 39343 39344
mp 39317 10794 39345
= 1 178
imp 39347 89
spec 15996 178 15998
imp 734 782
imp 654 39350
spec 39351 1 10794
mp 654 39352 10794
spec 676 17 37158
spec 219 178 29291
mp 28998 39355 10794
mp 39348 39356 10794
mp 288 39354 39357
mp 689 39353 39358
mp 693 39349 39359
mp 39322 10794 39360
intro 39361
= 64 39313
spec 39320 5 10794
= 3930 39318
subst 1491 1 178 10794 13364
* 1 271
= 276 39367
spec 66 178 10794
spec 39368 5 39369
subst 39365 178 1 39366 39370
mp 39363 39364 39371
intro 39372
mp 39322 10794 39373
intro 39374
mp 39348 39362 39375
intro 39376
dne 39377
intro 39378
intro 39379
gen 39380
mp 39325 10794 39381
= 8 39313
imp 39383 89
all 39384
imp 39385 89
spec 29364 1 29365
spec 23161 29132 39387
mp 131 39388 10794
spec 684 1 10794
spec 683 6 39390
mp 39340 39391 39344
mp 39386 39389 39392
mp 39329 39382 39393
intro 39394
mp 39332 39346 39395
intro 39396
mp 39335 39336 39397
intro 39398
intro 39399
mp 131 10794 10794
intro 39401
intro 39402
mp 698 10794 39403
intro 39404
dne 39405
mp 131 39400 39406
intro 39407
mp 696 10794 10794
intro 39409
intro 39410
mp 698 10794 39411
intro 39412
dne 39413
mp 696 39408 39414
intro 39415
mp 699 10794 10794
intro 39417
intro 39418
mp 701 10794 39419
intro 39420
dne 39421
mp 699 39416 39422
intro 39423
mp 701 10794 16501
intro 39425
dne 39426
mp 654 39424 39427
intro 39428
mp 702 39429 10794
mp 39312 10794 39430
intro 39431
gen 39432
mp 704 10794 39433
intro 39434
dne 39435
intro 39436
gen 39437
mp 39244 39297 39438
gen 39439
mp 707 39231 39440
intro 39441
+ 13360 1
= 39443 69
imp 39444 89
all 39445
imp 39446 89
= 25 13360
imp 39448 89
all 39449
imp 39450 89
= 123 36250
imp 39452 89
all 39453
imp 39454 89
+ 36250 1
= 39456 5
imp 39457 89
all 39458
imp 39459 89
imp 39460 131
imp 39455 39461
spec 23162 13359 23163
spec 39462 59 39463
= 5 13359
imp 12783 131
spec 120 5 10794
spec 39466 13359 39467
mp 39465 39468 13372
mp 39451 39464 39469
= 39456 158
imp 39471 89
all 39472
imp 39473 89
imp 654 39474
imp 28135 39475
= 157 1371
imp 39477 89
all 39478
imp 39479 89
imp 118 39480
imp 28139 39481
all 39482
spec 28061 5 28062
spec 39483 51 39484
spec 39476 1 39485
mp 28031 39486 28073
mp 654 39487 10794
mp 39447 39470 39488
intro 39489
gen 39490
gen 39491
mp 685 39442 39492
intro 39493
+ 32231 1
= 39495 21718
imp 39496 89
all 39497
imp 39498 89
= 32279 18
imp 39500 89
all 39501
imp 39502 89
imp 39503 1324
all 39504
spec 176 5 10794
spec 39505 1 39506
spec 174 51 39507
= 179 21718
imp 39509 89
all 39510
imp 39511 89
= 39495 178
imp 39513 89
all 39514
imp 39515 89
+ 3815 1
= 39517 271
imp 39518 89
all 39519
imp 39520 89
= 39517 5
imp 39522 89
all 39523
imp 39524 89
imp 23041 39525
imp 39521 39526
+ 28762 1
= 39528 17
imp 39529 89
all 39530
imp 39531 89
= 39528 5
imp 39533 89
all 39534
imp 39535 89
imp 118 39536
imp 39532 39537
all 39538
spec 135 21718 10794
spec 39539 6 39540
spec 39527 21715 39541
= 21718 6
imp 37844 39525
spec 120 21718 10794
spec 39544 6 39545
refl 6
law 39547
subst 39347 6 21679 37857 39548
subst 37844 21679 6 39549 37842
mp 39543 39546 39550
mp 39516 39542 39551
= 7 21718
imp 39553 89
all 39554
imp 39555 89
spec 27851 21715 27856
mp 183 39557 10794
= 203 21715
spec 28445 21715 28446
subst 21719 21715 440 21717 21734
subst 21714 440 21715 39561 21736
mp 39559 39560 39562
mp 39556 39558 39563
mp 39512 39552 39564
mp 39499 39508 39565
intro 39566
gen 39567
gen 39568
mp 678 39494 39569
intro 39570
= 1373 719
imp 39572 89
all 39573
imp 39574 89
= 16147 69
spec 39573 64 10794
subst 16170 663 17 10794 16173
subst 16149 16168 69 39578 16186
mp 39576 39577 39579
intro 39580
mp 39575 10794 39581
intro 39582
gen 39583
mp 666 10794 39584
intro 39585
dne 39586
intro 39587
gen 39588
gen 39589
gen 39590
mp 675 39571 39591
intro 39592
+ 1546 1
= 39594 69
imp 39595 89
all 39596
imp 39597 89
= 39594 5
imp 39599 89
all 39600
imp 39601 89
imp 39602 654
imp 1550 39603
spec 27922 1546 27923
spec 39604 59 39605
= 51 1546
imp 27245 654
spec 120 51 10794
spec 39608 1546 39609
mp 39607 39610 29252
mp 1550 39606 39611
= 39594 158
imp 39613 89
all 39614
imp 39615 89
imp 654 39616
imp 844 39617
= 35037 1371
imp 39619 89
all 39620
imp 39621 89
imp 118 39622
imp 730 39623
all 39624
spec 35052 5 35053
spec 39625 51 39626
spec 39618 1 39627
mp 650 39628 10794
mp 654 39629 10794
mp 39598 39612 39630
intro 39631
intro 39632
gen 39633
gen 39634
mp 662 39593 39635
intro 39636
= 51 375
imp 39638 89
all 39639
imp 39640 89
imp 39641 89
imp 373 39642
imp 39643 89
= 51 310
imp 39645 89
all 39646
imp 39647 89
imp 39648 89
imp 308 39649
imp 39650 89
s 16161
+ 39652 1
= 39653 393
imp 39654 89
all 39655
imp 39656 89
+ 398 16161
= 51 39658
imp 39659 89
all 39660
imp 39661 89
imp 39662 89
imp 39657 39663
imp 39664 89
imp 39651 39665
imp 386 39666
all 39667
all 39668
imp 39644 89
imp 39669 39670
imp 39671 89
imp 39672 89
imp 39644 39673
imp 39674 89
imp 39675 89
all 39676
imp 39677 89
spec 643 51 10794
s 1546
= 367 39680
imp 39681 89
all 39682
imp 39683 89
* 1 39680
+ 39685 51
= 51 39686
imp 39687 89
all 39688
imp 39689 89
imp 39690 89
imp 39684 39691
imp 39692 89
* 178 51
s 39694
= 7 39695
imp 39696 89
all 39697
imp 39698 89
* 1 39695
+ 39700 5
= 51 39701
imp 39702 89
all 39703
imp 39704 89
imp 39705 89
imp 39699 39706
imp 39707 89
+ 28602 1
* 391 51
s 39710
= 39709 39711
imp 39712 89
all 39713
imp 39714 89
* 1 39711
+ 39716 16144
= 51 39717
imp 39718 89
all 39719
imp 39720 89
imp 39721 89
imp 39715 39722
imp 39723 89
imp 39708 39724
imp 386 39725
all 39726
all 39727
imp 39693 89
imp 39728 39729
imp 39730 89
imp 39731 89
imp 39693 39732
imp 39733 89
spec 39676 51 10794
= 27421 39680
spec 39682 0 10794
= 1 39680
= 39680 1
= 39680 203
refl 39680
law 39741
subst 39740 1546 51 22162 39742
subst 39739 366 27425 27440 39743
subst 39738 39680 27425 39744 39742
subst 27424 27425 39680 39745 27451
mp 39736 39737 39746
intro 39747
mp 39684 10794 39748
* 0 39680
+ 39750 51
= 51 39751
spec 39688 0 10794
= 1 39751
= 39751 1
+ 0 51
spec 3 51 10794
= 39751 21715
= 39750 1
* 0 27425
spec 49 27425 10794
= 39750 48
refl 39750
law 39763
subst 39762 39680 27425 39744 39764
subst 39759 39760 0 39761 39765
refl 39751
law 39767
subst 39758 39750 0 39766 39768
subst 39755 39756 51 39757 39769
subst 39754 39751 51 39770 39768
mp 39752 39753 39771
intro 39772
mp 39690 39749 39773
intro 39774
mp 39693 10794 39775
mp 39728 10794 34272
mp 39693 39777 39775
intro 39778
mp 39731 39776 39779
intro 39780
mp 39734 39735 39781
intro 39782
mp 39678 39679 39783
intro 39784
gen 39785
mp 646 39637 39786
intro 39787
= 249 32012
imp 39789 89
all 39790
imp 39791 89
+ 32017 137
= 17 39793
imp 39794 89
all 39795
imp 39796 89
imp 39797 89
imp 39792 39798
imp 39799 89
imp 39800 89
imp 32576 39801
imp 39802 89
imp 39803 89
imp 382 39804
imp 39805 89
imp 39806 89
all 39807
imp 39808 89
imp 39809 89
all 39810
imp 39811 89
imp 32587 114
imp 39812 39813
all 39814
all 39815
imp 612 39816
all 39817
= 249 369
imp 39819 89
all 39820
imp 39821 89
+ 374 137
= 17 39823
imp 39824 89
all 39825
imp 39826 89
imp 39827 89
imp 39822 39828
imp 39829 89
imp 39830 89
imp 21638 39831
imp 39832 89
imp 39833 89
imp 382 39834
imp 39835 89
imp 39836 89
all 39837
imp 39838 89
imp 39839 89
all 39840
imp 39841 89
imp 21649 114
imp 39842 39843
all 39844
all 39845
ind 612
imp 31873 436
spec 438 17 10794
spec 39848 1 39849
mp 21649 39850 10794
subst 1491 1 51 39851 13364
spec 39848 5 39849
mp 39842 39853 10794
subst 12783 51 1 39852 39854
intro 39855
intro 39856
gen 39857
gen 39858
mp 39846 39847 39859
= 17 16153
imp 39861 89
imp 2890 39862
imp 39863 89
imp 39864 89
all 39865
= 411 30893
imp 39867 89
all 39868
imp 39869 89
+ 30898 122
= 17 39871
imp 39872 89
all 39873
imp 39874 89
imp 39875 89
imp 39870 39876
imp 39877 89
imp 39878 89
imp 32693 39879
imp 39880 89
imp 39881 89
imp 382 39882
imp 39883 89
imp 39884 89
all 39885
imp 39886 89
imp 39887 89
all 39888
imp 39889 89
imp 1318 31998
imp 39891 89
imp 39892 89
all 39893
imp 39894 89
imp 39890 39895
imp 473 1260
all 39897
all 39898
imp 39899 510
imp 39900 89
imp 39901 89
imp 382 39902
imp 39903 89
imp 39904 89
all 39905
imp 39906 89
imp 39907 89
all 39908
imp 39909 89
imp 4111 32039
imp 39911 89
imp 39912 89
all 39913
imp 39914 89
imp 39910 39915
all 39916
spec 583 122 10794
spec 39917 17 39918
spec 39896 5 39919
mp 39812 39920 10794
= 17 29885
imp 39922 89
imp 1318 39923
imp 39924 89
imp 39925 89
all 39926
= 249 30893
imp 39928 89
all 39929
imp 39930 89
+ 30898 137
= 17 39932
imp 39933 89
all 39934
imp 39935 89
imp 39936 89
imp 39931 39937
imp 39938 89
imp 39939 89
imp 32693 39940
imp 39941 89
imp 39942 89
imp 382 39943
imp 39944 89
imp 39945 89
all 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
imp 32744 89
imp 32786 39952
imp 39953 89
imp 39954 89
imp 382 39955
imp 39956 89
imp 39957 89
all 39958
imp 39959 89
imp 39960 89
all 39961
imp 39962 89
imp 22828 32039
imp 39964 89
imp 39965 89
all 39966
imp 39967 89
imp 39963 39968
spec 32068 122 32069
spec 39969 5 39970
mp 39951 39971 10794
= 122 17
= 29993 1
mp 39922 10794 10794
intro 39975
intro 39976
mp 39924 10794 39977
intro 39978
dne 39979
subst 2853 17 29885 39980 27931
= 29993 29878
imp 1290 25267
imp 39983 89
imp 39984 89
imp 382 39985
imp 39986 89
imp 39987 89
all 39988
imp 39989 89
imp 39990 89
all 39991
imp 39992 89
= 2320 2369
imp 39994 89
all 39995
imp 39996 89
+ 2374 250
= 17 39998
imp 39999 89
all 40000
imp 40001 89
imp 40002 89
imp 39997 40003
imp 40004 89
imp 40005 89
imp 22804 40006
imp 40007 89
imp 40008 89
imp 382 40009
imp 40010 89
imp 40011 89
all 40012
imp 40013 89
imp 40014 89
all 40015
imp 40016 89
imp 22828 12783
imp 40017 40018
imp 30967 17917
imp 40020 89
imp 40021 89
imp 382 40022
imp 40023 89
imp 40024 89
all 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
imp 30978 114
imp 40030 40031
all 40032
spec 40033 5 10794
spec 40019 1 40034
= 122 615
imp 40036 89
imp 39993 40037
mp 39993 10794 10794
intro 40039
intro 40040
mp 40038 10794 40041
intro 40042
dne 40043
mp 39993 40035 40044
mp 1318 10794 10794
intro 40046
intro 40047
mp 39924 10794 40048
intro 40049
dne 40050
mp 1318 40045 40051
refl 615
law 40053
subst 39982 5 1 40052 40054
subst 39974 29885 17 39981 40055
mp 40036 10794 10794
intro 40057
intro 40058
mp 40038 10794 40059
intro 40060
dne 40061
subst 24473 615 17 40056 40062
mp 39973 10794 40063
intro 40064
gen 40065
mp 39927 39972 40066
intro 40067
dne 40068
mp 37 10794 40069
intro 40070
gen 40071
mp 39866 39921 40072
intro 40073
dne 40074
intro 40075
intro 40076
gen 40077
gen 40078
intro 40079
gen 40080
mp 39818 39860 40081
gen 40082
mp 614 39788 40083
intro 40084
imp 39866 89
= 122 29885
imp 40087 89
imp 1318 40088
imp 40089 89
imp 40090 89
all 40091
imp 40092 89
s 27741
= 7 40094
imp 40095 89
all 40096
imp 40097 89
* 1 40094
+ 40099 5
= 122 40100
imp 40101 89
all 40102
imp 40103 89
imp 40104 89
imp 40098 40105
imp 40106 89
imp 40107 89
all 40108
imp 32857 89
all 40110
imp 40111 89
all 40112
spec 467 5 10794
spec 40113 1 40114
spec 465 122 40115
= 137 29878
imp 40117 89
imp 22828 40118
imp 40119 89
imp 40120 89
all 40121
imp 40122 89
spec 40121 1 10794
= 137 375
imp 40125 89
all 40126
imp 40127 89
imp 40128 89
imp 373 40129
imp 40130 89
= 387 310
imp 40132 89
all 40133
imp 40134 89
imp 40135 89
imp 308 40136
imp 40137 89
= 387 1102
imp 40139 89
all 40140
imp 40141 89
imp 40142 89
imp 1101 40143
imp 40144 89
imp 40138 40145
imp 1175 40146
all 40147
all 40148
= 179 1180
imp 40150 89
all 40151
imp 40152 89
+ 1185 17
= 137 40154
imp 40155 89
all 40156
imp 40157 89
imp 40158 89
imp 40153 40159
imp 40160 89
imp 40161 89
imp 40149 40162
imp 40163 89
imp 40164 89
imp 40131 40165
imp 40166 89
imp 40167 89
all 40168
imp 40169 89
spec 1316 17 10794
= 367 28429
imp 40172 89
all 40173
imp 40174 89
+ 32923 51
= 122 40176
imp 40177 89
all 40178
imp 40179 89
imp 40180 89
imp 40175 40181
imp 40182 89
* 391 137
s 40184
= 529 40185
imp 40186 89
all 40187
imp 40188 89
* 1 40185
+ 40190 527
= 250 40191
imp 40192 89
all 40193
imp 40194 89
imp 40195 89
imp 40189 40196
imp 40197 89
imp 1020 40198
imp 525 40199
all 40200
all 40201
imp 40202 40108
imp 40203 89
imp 40204 89
imp 40183 40205
imp 40206 89
spec 40168 5 10794
mp 40183 10794 10794
= 411 2179
imp 40210 89
all 40211
imp 40212 89
* 1590 250
s 40214
= 1097 40215
imp 40216 89
all 40217
imp 40218 89
* 1 40215
+ 40220 1095
= 387 40221
imp 40222 89
all 40223
imp 40224 89
imp 40225 89
imp 40219 40226
imp 40227 89
imp 33594 40228
imp 40213 40229
* 391 387
s 40231
= 1247 40232
imp 40233 89
all 40234
imp 40235 89
* 1 40232
+ 40237 1245
= 474 40238
imp 40239 89
all 40240
imp 40241 89
imp 40242 89
imp 40236 40243
imp 40244 89
imp 877 40245
imp 30930 40246
all 40247
spec 40248 5 10794
spec 40230 1 40249
= 1987 1291
imp 40251 89
all 40252
imp 40253 89
imp 33811 23041
imp 1836 40255
spec 27854 387 27855
spec 40256 469 40257
mp 525 40258 10794
spec 112 387 10794
mp 40254 40259 40260
mp 32006 40250 40261
mp 1020 40262 10794
intro 40263
intro 40264
gen 40265
gen 40266
mp 40202 10794 40267
mp 40107 40268 10794
intro 40269
mp 40204 40209 40270
intro 40271
mp 40207 40208 40272
intro 40273
mp 40170 40171 40274
intro 40275
mp 1318 10794 40276
* 32010 17
s 40278
= 390 40279
imp 40280 89
all 40281
imp 40282 89
* 1 40279
+ 40284 388
= 122 40285
imp 40286 89
all 40287
imp 40288 89
imp 40289 89
imp 40283 40290
imp 40291 89
= 249 40279
imp 40293 89
all 40294
imp 40295 89
+ 40284 137
= 122 40297
imp 40298 89
all 40299
imp 40300 89
imp 40301 89
imp 40296 40302
imp 40303 89
* 30891 122
s 40305
= 2320 40306
imp 40307 89
all 40308
imp 40309 89
* 1 40306
+ 40311 250
= 137 40312
imp 40313 89
all 40314
imp 40315 89
imp 40316 89
imp 40310 40317
imp 40318 89
= 7 40306
imp 40320 89
all 40321
imp 40322 89
+ 40311 5
= 137 40324
imp 40325 89
all 40326
imp 40327 89
imp 40328 89
imp 40323 40329
imp 40330 89
imp 40331 24473
imp 40319 40332
* 30937 137
s 40334
= 179 40335
imp 40336 89
all 40337
imp 40338 89
* 1 40335
+ 40340 17
= 250 40341
imp 40342 89
all 40343
imp 40344 89
imp 40345 89
imp 40339 40346
imp 40347 89
= 7 40335
imp 40349 89
all 40350
imp 40351 89
+ 40340 5
= 250 40353
imp 40354 89
all 40355
imp 40356 89
imp 40357 89
imp 40352 40358
imp 40359 89
imp 40360 114
imp 40348 40361
all 40362
imp 33594 114
imp 33582 40364
all 40365
all 40366
= 474 339
imp 40368 89
all 40369
imp 40370 89
imp 40371 89
imp 337 40372
imp 40373 89
= 474 351
imp 40375 89
all 40376
imp 40377 89
imp 40378 89
imp 350 40379
imp 40380 89
imp 40381 114
imp 40374 40382
all 40383
all 40384
all 40385
spec 364 17 10794
spec 40386 5 40387
spec 40367 248 40388
spec 40363 122 40389
spec 40333 29885 40390
mp 40304 40391 10794
= 2320 251
imp 40393 89
all 40394
imp 40395 89
= 2285 469
imp 40397 89
all 40398
imp 40399 89
* 469 122
s 40401
= 7 40402
imp 40403 89
all 40404
imp 40405 89
* 1 40402
+ 40407 5
= 137 40408
imp 40409 89
all 40410
imp 40411 89
imp 40412 89
imp 40406 40413
imp 40414 89
= 477 40306
imp 40416 89
all 40417
imp 40418 89
+ 40311 475
= 137 40420
imp 40421 89
all 40422
imp 40423 89
imp 40424 89
imp 40419 40425
imp 40426 89
imp 40415 40427
imp 40400 40428
imp 32006 40199
all 40430
spec 40431 137 10794
spec 40429 1 40432
spec 102 248 10794
mp 40396 40433 40434
mp 40107 40435 10794
mp 40292 40392 40436
mp 40087 40277 40437
intro 40438
mp 40090 40124 40439
intro 40440
mp 40123 10794 40441
intro 40442
gen 40443
mp 40109 40116 40444
intro 40445
dne 40446
intro 40447
mp 509 10794 10794
intro 40449
intro 40450
mp 511 10794 40451
intro 40452
dne 40453
mp 509 40448 40454
intro 40455
mp 493 10794 10794
intro 40457
intro 40458
mp 511 10794 40459
intro 40460
dne 40461
mp 493 40456 40462
intro 40463
mp 512 10794 10794
intro 40465
intro 40466
mp 514 10794 40467
intro 40468
dne 40469
mp 512 40464 40470
intro 40471
mp 514 10794 33499
intro 40473
dne 40474
mp 382 40472 40475
intro 40476
mp 515 40477 10794
mp 40093 10794 40478
intro 40479
gen 40480
mp 517 10794 40481
intro 40482
dne 40483
mp 40086 10794 40484
intro 40485
gen 40486
mp 520 10794 40487
intro 40488
dne 40489
intro 40490
gen 40491
gen 40492
gen 40493
mp 584 40085 40494
intro 40495
imp 326 89
all 40497
+ 821 5
= 40499 17
imp 40500 89
all 40501
imp 40502 89
imp 40503 89
imp 350 40504
imp 40505 89
imp 40506 89
all 40507
imp 40508 89
* 203 5
spec 456 40510 10794
spec 40509 17 40511
imp 358 89
all 40513
imp 40514 89
spec 40513 1 10794
= 40499 250
imp 40517 89
all 40518
imp 40519 89
imp 40520 89
imp 350 40521
imp 40522 89
imp 40523 358
* 747 1
+ 40525 5
= 40526 387
imp 40527 89
all 40528
imp 40529 89
imp 40530 89
imp 2058 40531
imp 40532 89
imp 40533 2067
all 40534
= 319 474
imp 40536 89
all 40537
imp 40538 89
imp 40539 89
imp 308 40540
imp 40541 89
= 474 310
imp 40543 89
all 40544
imp 40545 89
imp 40546 89
imp 308 40547
imp 40548 89
imp 40542 40549
all 40550
all 40551
spec 461 122 10794
spec 40552 17 40553
spec 40535 5 40554
spec 40524 1 40555
mp 326 40556 10794
mp 317 40516 40557
intro 40558
mp 40515 10794 40559
intro 40560
gen 40561
mp 40498 40512 40562
intro 40563
dne 40564
gen 40565
gen 40566
gen 40567
mp 468 40496 40568
intro 40569
mp 308 10794 10794
intro 40571
intro 40572
mp 325 10794 40573
intro 40574
dne 40575
mp 308 10794 40576
mp 323 10794 10794
intro 40578
intro 40579
mp 325 10794 40580
intro 40581
dne 40582
spec 341 1 10794
+ 34929 17
= 40585 42
= 821 338
spec 66 304 10794
spec 40587 1 40588
refl 319
law 40590
subst 40586 318 309 40589 40591
= 1 40585
subst 40593 319 137 10794 40591
subst 30838 319 310 40592 40594
mp 311 40584 40595
intro 40596
mp 343 10794 40597
intro 40598
gen 40599
mp 322 40583 40600
intro 40601
dne 40602
mp 314 40577 40603
intro 40604
intro 40605
gen 40606
gen 40607
gen 40608
gen 40609
mp 462 40570 40610
intro 40611
= 289 178
imp 40613 89
all 40614
imp 40615 89
imp 40616 89
imp 288 40617
imp 40618 89
imp 40619 89
all 40620
imp 40621 89
imp 455 40622
all 40623
= 29491 0
imp 40625 89
all 40626
imp 40627 89
imp 40628 89
imp 22994 40629
imp 40630 89
imp 40631 89
all 40632
imp 40633 89
ind 455
+ 58 0
= 40636 0
imp 40637 89
all 40638
imp 40639 89
imp 40640 89
imp 444 40641
imp 40642 89
spec 40632 0 10794
* 203 0
+ 40645 0
= 40646 0
spec 40638 0 10794
* 6 0
+ 40649 0
= 40650 1
mul0 203
law 40652
add0 40645
law 40654
subst 40651 40645 0 40653 40655
mp 40647 40648 40656
intro 40657
mp 40640 39274 40658
intro 40659
mp 40643 40644 40660
intro 40661
mp 40634 40635 40662
+ 259 5
= 40664 271
imp 40665 89
all 40666
imp 40667 89
imp 40668 89
imp 29506 40669
imp 40670 89
imp 40671 89
all 40672
imp 40673 89
mp 449 10794 10794
intro 40675
intro 40676
mp 451 10794 40677
intro 40678
dne 40679
+ 37992 5
= 40681 248
imp 40682 89
all 40683
imp 40684 89
imp 40685 89
imp 29521 40686
imp 40687 89
imp 40688 89
all 40689
imp 40690 89
= 6 271
imp 40692 89
= 28897 248
imp 40694 89
all 40695
imp 40696 89
+ 259 178
= 40698 271
imp 40699 89
all 40700
imp 40701 89
imp 40702 89
imp 40697 40703
imp 40704 89
spec 40689 6 10794
imp 37841 89
imp 40707 28993
imp 23041 40708
spec 220 6 10794
spec 40709 271 40710
mp 34221 40711 10794
mp 40693 40712 10794
mp 40697 10794 40713
+ 276 6
= 40715 178
spec 40700 1 10794
+ 256 178
= 40718 1
s 289
+ 256 17
s 40721
= 40722 203
refl 40720
law 40724
subst 40723 289 17 10794 40725
addS 276 5
law 40727
subst 40719 40720 178 40726 40728
mp 40716 40717 40729
intro 40730
mp 40702 40714 40731
intro 40732
mp 40705 40706 40733
intro 40734
mp 40691 10794 40735
intro 40736
+ 259 0
= 40738 271
imp 40739 89
all 40740
imp 40741 89
imp 40742 89
imp 35026 40743
imp 40744 89
spec 40689 0 10794
spec 444 122 10794
mp 35026 10794 40747
* 271 203
+ 40749 0
= 40750 178
spec 40740 203 10794
* 248 6
+ 40753 0
= 40754 1
+ 276 271
+ 256 248
= 40757 1
+ 64 1
+ 64 178
= 40759 40760
= 1 248
subst 39347 6 271 10794 39548
refl 271
law 40764
subst 40762 271 6 40763 40765
+ 58 6
refl 40767
law 40768
subst 40761 6 271 40766 40769
subst 40758 40715 178 40729 40770
mulS 271 1
law 40772
add0 40749
law 40774
subst 40755 40749 40756 40773 40775
subst 40755 40756 178 40771 40776
mp 40751 40752 40777
intro 40778
mp 40742 40748 40779
intro 40780
mp 40745 40746 40781
intro 40782
mp 40691 10794 40783
intro 40784
mp 40693 40737 40785
intro 40786
dne 40787
mp 40691 10794 40788
intro 40789
gen 40790
mp 448 40680 40791
intro 40792
dne 40793
intro 40794
mp 288 10794 10794
intro 40796
intro 40797
mp 451 10794 40798
intro 40799
dne 40800
mp 288 40795 40801
mp 40674 10794 40802
intro 40803
gen 40804
mp 454 10794 40805
intro 40806
dne 40807
intro 40808
gen 40809
mp 40624 40663 40810
gen 40811
mp 457 40612 40812
intro 40813
imp 107 444
spec 185 0 10794
spec 40815 1 40816
mp 107 40817 21111
gen 40818
mp 445 40814 40819
intro 40820
= 249 28429
imp 40822 89
all 40823
imp 40824 89
+ 32923 137
= 122 40826
imp 40827 89
all 40828
imp 40829 89
imp 40830 89
imp 40825 40831
imp 40832 89
= 122 1
imp 32931 40834
imp 40833 40835
= 7 1819
imp 40837 89
all 40838
imp 40839 89
+ 1824 5
= 137 40841
imp 40842 89
all 40843
imp 40844 89
imp 40845 89
imp 40840 40846
imp 40847 89
imp 40848 114
imp 1832 40849
all 40850
= 387 339
imp 40852 89
all 40853
imp 40854 89
imp 40855 89
imp 337 40856
imp 40857 89
= 387 351
imp 40859 89
all 40860
imp 40861 89
imp 40862 89
imp 350 40863
imp 40864 89
imp 40865 114
imp 40858 40866
all 40867
all 40868
all 40869
spec 364 5 10794
spec 40870 1 40871
spec 362 0 40872
spec 40851 17 40873
spec 40836 51 40874
mp 423 40875 10794
mp 382 40876 10794
intro 40877
mp 423 10794 10794
intro 40879
intro 40880
mp 425 10794 40881
intro 40882
dne 40883
mp 423 40878 40884
intro 40885
mp 410 10794 10794
intro 40887
intro 40888
mp 425 10794 40889
intro 40890
dne 40891
mp 410 40886 40892
intro 40893
mp 426 10794 10794
intro 40895
intro 40896
mp 428 10794 40897
intro 40898
dne 40899
mp 426 40894 40900
intro 40901
mp 428 10794 33499
intro 40903
dne 40904
mp 382 40902 40905
intro 40906
mp 429 40907 10794
mp 28850 10794 40908
intro 40909
gen 40910
mp 431 10794 40911
intro 40912
dne 40913
mp 1609 10794 40914
intro 40915
gen 40916
mp 434 10794 40917
intro 40918
dne 40919
intro 40920
gen 40921
gen 40922
mp 439 40821 40923
intro 40924
+ 821 17
= 40926 250
imp 40927 89
all 40928
imp 40929 89
imp 40930 89
imp 337 40931
imp 40932 89
+ 35079 122
= 40934 387
imp 40935 89
all 40936
imp 40937 89
imp 40938 89
imp 34910 40939
imp 40940 89
= 7 34316
imp 40942 89
all 40943
imp 40944 89
+ 35079 5
= 40946 387
imp 40947 89
all 40948
imp 40949 89
imp 40950 89
imp 40945 40951
imp 40952 89
imp 40953 12783
imp 40941 40954
+ 35091 17
= 40956 474
imp 40957 89
all 40958
imp 40959 89
imp 40960 89
imp 34347 40961
imp 40962 89
= 7 34343
imp 40964 89
all 40965
imp 40966 89
+ 35091 5
= 40968 474
imp 40969 89
all 40970
imp 40971 89
imp 40972 89
imp 40967 40973
imp 40974 89
imp 40975 114
imp 40963 40976
all 40977
= 277 526
imp 40979 89
all 40980
imp 40981 89
imp 40982 89
imp 275 40983
imp 40984 89
= 289 526
imp 40986 89
all 40987
imp 40988 89
imp 40989 89
imp 288 40990
imp 40991 89
imp 40992 114
imp 40985 40993
all 40994
all 40995
spec 301 137 10794
spec 40996 303 40997
spec 40978 5 40998
spec 40955 1 40999
+ 34321 5
= 387 41001
imp 41002 89
all 41003
imp 41004 89
imp 41005 89
imp 40945 41006
imp 41007 89
imp 41008 40953
+ 35113 5
= 41010 474
imp 41011 89
all 41012
imp 41013 89
imp 41014 89
imp 868 41015
imp 41016 89
imp 877 41017
all 41018
= 526 310
imp 41020 89
all 41021
imp 41022 89
imp 41023 89
imp 308 41024
imp 41025 89
= 319 526
imp 41027 89
all 41028
imp 41029 89
imp 41030 89
imp 308 41031
imp 41032 89
imp 41026 41033
all 41034
all 41035
spec 330 137 10794
spec 41036 122 41037
spec 41019 17 41038
spec 41009 5 41039
mp 346 41040 10794
mp 40933 41000 41041
spec 41009 1 41039
mp 358 41043 10794
mp 40523 41042 41044
intro 41045
intro 41046
gen 41047
gen 41048
gen 41049
gen 41050
gen 41051
mp 365 40925 41052
intro 41053
mp 316 10794 40573
intro 41055
dne 41056
mp 308 10794 41057
spec 40928 1 10794
= 40585 1
subst 41060 310 137 34853 40592
mp 320 41059 41061
intro 41062
mp 40930 10794 41063
intro 41064
gen 41065
mp 313 34846 41066
intro 41067
dne 41068
mp 323 41058 41069
intro 41070
intro 41071
gen 41072
gen 41073
gen 41074
gen 41075
mp 331 41054 41076
intro 41077
imp 261 89
all 41079
= 257 40721
= 28758 30466
= 137 122
imp 41082 41083
= 30036 13
= 250 5
imp 41085 41086
all 41087
spec 46 122 10794
spec 41088 17 41089
spec 41084 256 41090
+ 27741 137
= 41092 1
+ 37992 122
+ 27741 122
= 41094 41095
imp 689 12783
imp 131 41097
spec 224 5 10794
spec 41098 1 41099
= 411 251
imp 41101 89
all 41102
imp 41103 89
= 249 469
imp 41105 89
all 41106
imp 41107 89
+ 546 122
= 41109 387
+ 37992 137
= 41111 387
imp 41112 214
imp 41110 41113
imp 41108 41114
= 2320 1291
imp 41116 89
all 41117
imp 41118 89
+ 1179 137
= 41120 474
* 469 1
+ 41122 250
= 41123 474
imp 41124 214
imp 41121 41125
imp 41119 41126
all 41127
= 2285 2179
imp 41129 89
all 41130
imp 41131 89
+ 1292 250
= 41133 526
* 1291 1
+ 41135 17
= 41136 526
imp 41137 214
imp 41134 41138
imp 41132 41139
all 41140
all 41141
= 249 1878
imp 41143 89
all 41144
imp 41145 89
+ 2368 122
= 41147 996
* 2179 1
+ 41149 17
= 41150 996
imp 41151 214
imp 41148 41152
imp 41146 41153
all 41154
all 41155
all 41156
= 257 1244
= 260 1244
imp 41159 214
imp 41158 41160
imp 255 41161
all 41162
all 41163
all 41164
all 41165
spec 269 250 10794
spec 41166 137 41167
spec 41157 17 41168
spec 41142 122 41169
spec 41128 1 41170
spec 41115 5 41171
mp 41104 41172 10794
mp 261 41173 10794
mp 258 41174 10794
mp 118 41100 41175
= 2320 469
imp 41177 89
all 41178
imp 41179 89
= 41092 387
= 41094 387
imp 41182 689
imp 41181 41183
imp 41180 41184
= 2285 1291
imp 41186 89
all 41187
imp 41188 89
+ 1179 250
= 41190 474
+ 41122 137
= 41192 474
imp 41193 214
imp 41191 41194
imp 41189 41195
all 41196
= 2189 2179
imp 41198 89
all 41199
imp 41200 89
+ 1292 387
= 41202 526
imp 41203 41138
imp 41201 41204
all 41205
all 41206
spec 41157 122 41168
spec 41207 17 41208
spec 41197 5 41209
spec 41185 1 41210
mp 255 41211 10794
mp 258 41212 10794
mp 261 41213 10794
mp 214 41176 41214
subst 1695 5 1 41215 24896
subst 1491 1 5 41216 13364
refl 40721
law 41218
subst 41096 5 1 41217 41219
= 1 41109
refl 260
law 41222
subst 41221 260 250 10794 41223
subst 12704 260 40721 41220 41224
subst 41093 250 40721 41225 10794
mp 41081 41091 41226
mp 39973 10794 41227
intro 41228
gen 41229
mp 41080 10794 41230
intro 41231
dne 41232
mp 37 10794 41233
intro 41234
gen 41235
mp 280 10794 41236
intro 41237
dne 41238
intro 41239
mp 293 10794 10794
intro 41241
intro 41242
mp 295 10794 41243
intro 41244
dne 41245
mp 293 41240 41246
intro 41247
mp 295 10794 40798
intro 41249
dne 41250
mp 288 41248 41251
intro 41252
mp 296 41253 10794
intro 41254
mp 281 10794 10794
intro 41256
intro 41257
mp 283 10794 41258
intro 41259
dne 41260
mp 281 41255 41261
intro 41262
intro 29537
intro 41264
mp 283 10794 41265
intro 41266
dne 41267
mp 275 41263 41268
intro 41269
mp 284 41270 10794
intro 41271
intro 41272
gen 41273
gen 41274
gen 41275
gen 41276
mp 302 41078 41277
intro 41278
s 41092
+ 41280 1
= 41281 41092
imp 41282 89
all 41283
imp 41284 89
spec 191 257 10794
+ 41109 1
= 41287 41092
imp 41288 89
all 41289
imp 41290 89
= 41281 41109
imp 41292 89
all 41293
imp 41294 89
+ 40401 250
s 41296
+ 41297 1
+ 27754 137
= 41298 41299
imp 41300 89
all 41301
imp 41302 89
+ 41299 1
= 41304 5
imp 41305 89
all 41306
imp 41307 89
= 41298 5
imp 41309 89
all 41310
imp 41311 89
imp 41308 41312
imp 41303 41313
* 1291 137
+ 41315 387
s 41316
+ 41317 1
= 41318 17
imp 41319 89
all 41320
imp 41321 89
= 41318 5
imp 41323 89
all 41324
imp 41325 89
imp 118 41326
imp 41322 41327
all 41328
s 257
spec 135 41330 10794
spec 41329 260 41331
spec 41314 257 41332
+ 27741 251
+ 41334 1
= 41335 41109
imp 41336 89
all 41337
imp 41338 89
= 41281 41334
imp 41340 89
all 41341
imp 41342 89
+ 40401 469
= 41298 41344
imp 41345 89
all 41346
imp 41347 89
+ 41344 1
= 41349 5
imp 41350 89
all 41351
imp 41352 89
imp 41353 41312
imp 41348 41354
spec 41329 40757 41331
spec 41355 260 41356
+ 27741 248
+ 41358 1
= 41359 41334
imp 41360 89
all 41361
imp 41362 89
= 41281 41358
imp 41364 89
all 41365
imp 41366 89
+ 40401 251
= 41298 41368
imp 41369 89
all 41370
imp 41371 89
+ 41368 1
= 41373 5
imp 41374 89
all 41375
imp 41376 89
imp 41377 41312
imp 41372 41378
+ 256 271
spec 41329 41380 41331
spec 41379 40757 41381
= 41330 41380
= 41280 1
imp 41384 41312
spec 120 41330 10794
spec 41385 41380 41386
= 1 41358
addS 256 122
law 41389
refl 41380
law 41391
subst 41388 41380 41330 41390 41392
mp 41383 41387 41393
mp 41367 41382 41394
= 27742 27741
imp 41396 89
all 41397
imp 41398 89
+ 40401 1
= 41400 40401
imp 41401 89
all 41402
imp 41403 89
+ 40401 5
= 41373 41405
imp 41406 89
all 41407
imp 41408 89
imp 27677 41409
imp 41404 41410
+ 41315 1
= 41412 41315
imp 41413 89
all 41414
imp 41415 89
+ 41315 17
+ 41417 1
+ 41315 5
= 41418 41419
imp 41420 89
all 41421
imp 41422 89
imp 118 41423
imp 41416 41424
all 41425
+ 33361 1
= 41427 122
imp 41428 89
all 41429
imp 41430 89
+ 33361 17
+ 41432 1
= 41433 145
imp 41434 89
all 41435
imp 41436 89
imp 118 41437
imp 41431 41438
all 41439
all 41440
spec 154 256 10794
spec 41441 256 41442
spec 41426 271 41443
spec 41411 248 41444
spec 102 256 10794
mp 41399 41445 41446
mp 255 41447 10794
mp 41363 41395 41448
mp 41343 41357 41449
+ 546 1
= 41451 41109
imp 41452 89
all 41453
imp 41454 89
= 41335 546
imp 41456 89
all 41457
imp 41458 89
= 41349 27754
imp 41460 89
all 41461
imp 41462 89
= 27755 5
imp 41464 89
all 41465
imp 41466 89
imp 41467 41353
imp 41463 41468
+ 41315 1291
+ 41470 1
= 41471 17
imp 41472 89
all 41473
imp 41474 89
= 41471 5
imp 41476 89
all 41477
imp 41478 89
imp 118 41479
imp 41475 41480
all 41481
spec 135 40757 10794
spec 41482 259 41483
spec 41469 260 41484
* 251 178
+ 41486 1
= 41487 546
imp 41488 89
all 41489
imp 41490 89
= 41335 41486
imp 41492 89
all 41493
imp 41494 89
* 469 271
= 41349 41496
imp 41497 89
all 41498
imp 41499 89
+ 41496 1
= 41501 5
imp 41502 89
all 41503
imp 41504 89
imp 41505 41353
imp 41500 41506
spec 41482 40753 41483
spec 41507 259 41508
= 40757 40753
= 41334 1
imp 41511 41353
spec 120 40757 10794
spec 41512 40753 41513
= 1 41486
mulS 248 5
law 41516
refl 40753
law 41518
subst 41515 40753 40757 41517 41519
mp 41510 41514 41520
mp 41495 41509 41521
= 41501 1179
imp 41523 89
all 41524
imp 41525 89
imp 23041 41526
imp 40400 41527
= 2189 1291
imp 41529 89
all 41530
imp 41531 89
= 28825 1292
imp 41533 89
all 41534
imp 41535 89
imp 118 41536
imp 41532 41537
all 41538
= 2180 122
imp 41540 89
all 41541
imp 41542 89
* 2179 17
+ 41544 1
= 41545 158
imp 41546 89
all 41547
imp 41548 89
imp 118 41549
imp 41543 41550
all 41551
all 41552
spec 167 248 10794
spec 41553 248 41554
spec 41539 6 41555
spec 41528 1 41556
mp 40396 41557 40434
mp 196 41558 10794
mp 41491 41522 41559
mp 41459 41485 41560
= 260 260
spec 41453 17 10794
mp 41562 41563 41223
intro 41564
mp 41455 41561 41565
mp 41339 41450 41566
mp 41295 41333 41567
= 260 257
= 41109 1
imp 41570 41308
spec 120 260 10794
spec 41571 257 41572
= 1 41092
refl 257
law 41575
subst 41574 257 250 10794 41576
subst 41570 250 257 41577 10794
mp 41569 41573 41578
mp 41291 41568 41579
mp 41285 41286 41580
intro 41581
mp 196 41582 29220
intro 41583
dne 41584
intro 41585
intro 41586
intro 41587
gen 41588
gen 41589
gen 41590
gen 41591
gen 41592
gen 41593
mp 270 41279 41594
intro 41595
imp 697 689
spec 216 5 10794
spec 41597 1 41598
mp 210 41599 10794
mp 214 29292 41600
spec 39466 1 39467
subst 1491 1 5 10794 13364
mp 114 41602 41603
mp 118 10794 41604
intro 41605
mp 1499 41601 41606
intro 41607
gen 41608
gen 41609
mp 247 41596 41610
intro 41611
= 231 230
= 230 31387
= 17 122
imp 41614 41615
imp 28035 41616
= 31387 231
imp 41618 4133
imp 1324 41619
all 41620
spec 236 5 10794
spec 41621 17 41622
spec 41617 1 41623
mp 745 41624 28071
* 122 6
= 1 41626
refl 230
law 41628
subst 41627 230 231 10794 41629
mp 41613 41625 41630
subst 1695 5 17 41631 24896
mp 37 10794 41632
intro 41633
= 31387 230
imp 41635 39973
imp 142 41636
* 137 203
= 41638 231
imp 41639 24279
imp 24774 41640
all 41641
spec 236 17 10794
spec 41642 5 41643
spec 41637 1 41644
mp 127 41645 10794
mp 232 41646 10794
mp 37 10794 41647
intro 41648
mp 28066 41634 41649
intro 41650
dne 41651
intro 41652
gen 41653
gen 41654
gen 41655
mp 240 41612 41656
intro 41657
= 29132 0
= 137 138
= 1 28767
refl 28765
law 41662
subst 41661 28765 122 28771 41663
subst 41660 0 1 21454 41664
subst 24473 123 17 10794 41665
intro 41666
= 40759 0
= 36092 0
imp 41669 201
spec 228 64 10794
spec 41670 1 41671
+ 15980 5
= 41673 1
= 1 39313
mulS 1 5
law 41676
refl 29132
law 41678
subst 41675 29132 40759 41677 41679
subst 41674 29132 0 10794 41680
mp 41668 41672 41681
mp 201 41667 41682
intro 41683
+ 41626 29132
+ 41626 0
= 41685 41686
+ 1 39313
= 41688 21462
= 39313 0
imp 41689 41690
+ 1 39318
= 41692 13
= 39318 5
imp 41693 41694
all 41695
spec 46 29132 10794
spec 41696 0 41697
spec 41691 41626 41698
* 137 178
+ 41700 39313
= 41701 1
* 123 6
* 32278 178
= 41704 1
* 122 178
= 41706 1
+ 41700 0
= 1 41708
add0 41626
law 41710
refl 41686
law 41712
subst 41709 41686 41626 41711 41713
= 1 41700
refl 41626
law 41716
subst 41715 41626 21675 10794 41717
subst 41707 41626 41686 41714 41718
* 1 178
= 41704 41720
refl 41703
law 41722
subst 41721 123 17 10794 41723
subst 41705 21675 41686 41719 41724
+ 16144 122
+ 64 41726
+ 1 41727
= 1 41704
* 30466 21679
+ 5 137
* 41731 32212
= 41732 1
+ 1 64
+ 41734 41726
+ 38086 1
+ 5 36092
= 41736 41737
spec 22 64 35439
spec 41738 41726 41739
* 1 21679
* 122 21679
+ 41741 41742
* 5 32212
* 137 32212
+ 41744 41745
= 41746 1
+ 41734 41742
+ 38086 41745
= 41749 41736
= 41745 1
+ 122 16144
spec 28759 16144 28760
+ 36250 158
* 137 51
+ 41755 156
= 41756 1
+ 122 158
+ 137 156
= 41759 138
refl 41758
law 41761
subst 41760 158 16144 16156 41762
= 41756 28743
spec 53 122 10794
refl 41754
law 41766
subst 41764 36250 122 41765 41767
subst 41757 41758 41752 41763 41768
* 137 440
+ 41755 1373
= 41770 41771
spec 38153 51 38154
spec 41772 5 41773
subst 41751 41754 41752 41769 41774
subst 41751 41752 41726 41753 41775
refl 41748
law 41777
subst 41750 41742 41726 41776 41778
+ 1 41745
= 41746 41780
= 41744 1
+ 52 64
+ 13359 15980
+ 1 15980
= 41784 41785
refl 41783
law 41787
subst 41786 52 1 29087 41788
spec 29091 5 29093
subst 41782 41783 41734 41789 41790
refl 41743
law 41792
subst 41781 41741 41734 41791 41793
subst 41747 41748 41735 41779 41794
* 41731 1
+ 59 1373
= 41796 41797
spec 79 122 35552
spec 41798 21679 41799
subst 41733 41743 41735 41795 41800
subst 41733 41735 41728 41740 41801
* 30466 6
* 41731 178
= 41804 41796
refl 41803
law 41806
subst 41805 6 21679 37857 41807
spec 28759 1 28760
subst 41721 123 30466 41809 41723
subst 41705 41803 41730 41808 41810
subst 41705 41730 41728 41802 41811
subst 41729 41703 41728 41812 41723
+ 41726 41734
+ 1409 137
+ 41815 38086
= 41816 1
+ 64 122
+ 1 41818
+ 16144 41819
+ 15980 137
+ 5 41821
+ 1409 41822
= 41823 1
+ 16144 41818
+ 1 41825
+ 1409 41821
+ 5 41827
= 41828 8
+ 1409 36092
+ 15980 28591
= 41830 41831
spec 38258 64 38259
spec 41832 122 41833
refl 41826
law 41835
subst 41829 41825 41727 41834 41836
spec 38258 1 38259
spec 37308 41818 41838
subst 41824 41826 41728 41837 41839
+ 122 41734
+ 16144 41841
+ 137 38086
+ 1409 41843
= 41844 28591
= 41843 1
+ 122 64
+ 1 41847
+ 137 15980
+ 5 41849
= 41850 8
spec 28759 64 28760
refl 41848
law 41853
subst 41851 41847 41818 41852 41854
spec 32262 64 35869
subst 41846 41848 41819 41855 41856
refl 41842
law 41858
subst 41845 41841 41819 41857 41859
+ 41815 1
+ 1409 138
= 41861 41862
+ 1046 5
+ 41864 1
= 41865 38255
all 41866
spec 23 16144 10794
spec 41867 122 41868
spec 41863 41734 41869
subst 41817 41842 41820 41860 41870
subst 41817 41820 41728 41840 41871
+ 41726 29132
+ 41815 39313
= 41874 41861
= 39313 1
= 39313 59
subst 41877 6 21679 37857 41679
subst 41876 41741 41734 41791 41878
refl 41873
law 41880
subst 41875 29132 41734 41879 41881
= 41701 41688
= 41700 1
= 41700 1373
subst 41885 6 21679 37857 41717
subst 41884 41742 41726 41776 41886
refl 41685
law 41888
subst 41883 41626 41726 41887 41889
subst 41702 41873 41814 41882 41890
subst 41702 41814 41728 41872 41891
subst 41702 41728 41703 41813 41892
subst 41702 41703 41686 41725 41893
mp 41687 41699 41894
mp 41659 41684 41895
mp 39973 10794 41896
intro 41897
gen 41898
mp 126 10794 41899
intro 41900
dne 41901
intro 41902
intro 41903
gen 41904
gen 41905
gen 41906
mp 237 41658 41907
intro 41908
+ 5 203
= 41910 0
= 203 0
imp 41911 41912
imp 227 41913
all 41914
= 21462 0
imp 41916 4003
ind 227
mp 41917 41918 24412
= 9 0
nz 8
law 41921
s 18
= 41923 1
+ 17 6
= 1 41925
addS 5 1
law 41927
refl 41910
law 41929
subst 41926 41910 9 41928 41930
subst 41924 41910 0 10794 41931
mp 41920 41922 41932
intro 41933
dne 41934
intro 41935
intro 41936
gen 41937
mp 41915 41919 41938
gen 41939
mp 229 41909 41940
intro 41941
spec 27854 1 27855
spec 23043 5 41943
spec 33210 1 33211
mp 118 41945 10794
mp 197 41946 10794
mp 196 41944 41947
mp 214 41948 10794
mp 28358 28359 41949
intro 41950
dne 41951
intro 41952
intro 41953
gen 41954
gen 41955
mp 225 41942 41956
intro 41957
mp 202 39222 10794
spec 1626 1 10794
+ 248 5
= 41961 1
= 1 143
refl 145
law 41964
subst 41963 145 17 10794 41965
subst 2853 17 145 41966 27931
= 41961 138
+ 51 30466
+ 122 203
+ 137 6
= 1 41971
= 41971 1
+ 137 21679
= 41974 1
+ 51 32278
= 41976 440
refl 32258
law 41978
subst 41977 123 30466 41809 41979
+ 137 440
+ 51 138
= 41981 41982
spec 35861 51 35862
spec 41983 1 41984
subst 41975 32258 41969 41980 41985
= 41971 138
refl 41970
law 41988
subst 41987 203 440 21736 41989
subst 41973 32257 41969 41986 41990
subst 41972 41970 41969 41991 41989
+ 28729 1
+ 28731 5
= 41994 1
+ 28731 1
= 41996 41982
spec 27473 122 27474
spec 41997 1 41998
subst 41995 32258 41969 41980 41999
= 41961 13
refl 411
law 42002
subst 42001 271 28729 28781 42003
subst 41962 41993 41969 42000 42004
subst 41962 41969 41970 41992 42005
subst 41968 203 5 29489 42006
subst 41962 145 17 41967 42007
mp 23034 41960 42008
intro 42009
mp 1628 10794 42010
intro 42011
gen 42012
mp 206 41959 42013
intro 42014
dne 42015
mp 23037 10794 42016
intro 42017
= 122 123
subst 42019 0 1 21454 31991
subst 40834 25 5 10794 42020
mp 37 10794 42021
intro 42022
dne 42023
mp 23037 10794 42024
intro 42025
mp 202 42018 42026
intro 42027
dne 42028
mp 23037 10794 42029
intro 42030
gen 42031
mp 117 10794 42032
intro 42033
dne 42034
intro 42035
intro 42036
gen 42037
gen 42038
mp 221 41958 42039
intro 42040
= 8 178
imp 42042 89
all 42043
imp 42044 89
imp 1554 42045
all 42046
imp 216 42047
all 42048
imp 107 89
imp 42050 39247
all 42051
ind 216
mp 107 10794 21111
intro 42054
dne 42055
intro 42056
gen 42057
mp 42052 42053 42058
= 25 271
imp 42060 89
all 42061
imp 42062 89
spec 185 1 10794
spec 184 17 42064
spec 28068 1 10794
= 249 6
imp 42067 89
all 42068
imp 42069 89
imp 910 42070
spec 185 17 10794
spec 42071 1 42072
mp 131 42073 10794
subst 27730 203 5 29489 42074
mp 23037 10794 42075
intro 42076
mp 697 42066 42077
mp 689 42065 42078
subst 39301 203 5 29489 42079
mp 42063 10794 42080
intro 42081
gen 42082
mp 206 41959 42083
intro 42084
dne 42085
mp 42045 10794 42086
intro 42087
spec 107 6 10794
subst 28998 0 1 21454 42089
mp 42045 10794 42090
intro 42091
mp 202 42088 42092
intro 42093
dne 42094
intro 42095
gen 42096
intro 42097
gen 42098
mp 42049 42059 42099
mp 217 42041 42100
intro 42101
imp 41912 89
= 6 203
imp 42104 89
all 42105
imp 42106 89
imp 42103 42107
imp 208 42108
all 42109
= 0 203
imp 42111 89
all 42112
imp 42113 89
imp 4012 42114
ind 208
dne 25062
intro 42117
mp 42115 42116 42118
= 203 203
spec 42105 1 10794
refl 203
law 42122
mp 42120 42121 42123
intro 42124
intro 42125
intro 42126
gen 42127
mp 42110 42119 42128
mp 209 42102 42129
intro 42130
mp 196 41944 10794
spec 120 1 10794
spec 119 5 42133
subst 1695 5 1 10794 24896
mp 1491 42134 42135
mp 214 42132 42136
mp 28358 28359 42137
intro 42138
intro 42139
gen 42140
gen 42141
mp 200 42131 42142
intro 42143
nz 1
law 42145
= 41910 21722
+ 1 6
= 42148 21462
= 6 0
imp 42149 42150
+ 1 178
= 42152 13
= 178 5
imp 42153 42154
all 42155
spec 46 203 10794
spec 42156 0 42157
spec 42151 5 42158
= 41925 1
= 1 31985
refl 21722
law 42162
subst 42161 21722 5 37847 42163
subst 37826 5 21722 42164 10794
+ 17 21679
= 42166 1
+ 17 440
= 42168 37835
spec 35709 51 35710
spec 42169 1 42170
subst 42167 27471 37823 37833 42171
= 41925 25
subst 42173 203 440 21736 41930
subst 42160 36831 37823 42172 42174
subst 42160 37823 7 37862 42175
subst 42160 7 21722 42165 42176
mp 42147 42159 42177
mp 41912 42146 42178
mp 89 10794 42179
intro 42180
gen 42181
mp 189 10794 42182
intro 42183
dne 42184
intro 42185
gen 42186
mp 192 42144 42187
intro 42188
spec 27847 1 10794
+ 271 5
= 42191 203
= 1 145
refl 25
law 42194
subst 42193 25 5 10794 42195
subst 1695 5 25 42196 24896
= 42191 1
+ 51 42
s 25
s 145
= 1 42201
= 42201 1
+ 42 51
+ 30431 51
= 42205 1
+ 1 32212
spec 36832 17 36834
+ 1 32231
+ 5 3815
= 42210 8
refl 42209
law 42212
subst 42211 32231 32212 32232 42213
+ 30431 1
= 42215 35707
spec 22 17 35439
spec 42216 51 42217
subst 42206 42209 42207 42214 42218
subst 42206 42207 42199 42208 42219
s 42
= 1 42205
+ 42 0
s 42223
+ 30431 0
s 42225
= 42226 203
add0 42
law 42228
refl 42224
law 42230
subst 42227 42223 42 42229 42231
addS 42 0
law 42233
subst 42206 42224 42221 42232 42234
refl 42204
law 42236
subst 42222 42204 42221 42235 42237
= 42201 203
refl 42200
law 42240
subst 42239 25 42 30469 42241
subst 42203 42221 42204 42238 42242
subst 42203 42204 42199 42220 42243
subst 42202 42200 42199 42244 42241
+ 28729 5
= 42246 1
+ 51 145
= 42248 440
refl 37835
law 42250
subst 42249 25 42 30469 42251
= 41993 32258
spec 27473 17 27474
spec 42253 1 42254
subst 42247 37835 42199 42252 42255
= 42191 13
refl 179
law 42258
subst 42257 178 32212 32246 42259
subst 42198 37834 42199 42256 42260
subst 42198 42199 42200 42245 42261
subst 42192 25 5 42197 42262
mp 180 42190 42263
intro 42264
mp 27849 10794 42265
intro 42266
gen 42267
mp 117 10794 42268
intro 42269
dne 42270
intro 42271
gen 42272
gen 42273
mp 186 42189 42274
intro 42275
spec 140 1 10794
+ 123 5
= 42278 18
= 32279 123
= 32278 122
imp 42280 42281
= 33731 8
= 33730 5
imp 42283 42284
all 42285
spec 40 123 10794
spec 42286 17 42287
spec 42282 5 42288
+ 32278 17
= 42290 1
+ 1 30431
+ 143 5
= 1 42293
= 42293 1
+ 30731 5
= 42296 1
+ 5 30466
spec 32 122 35725
+ 17 32278
= 42300 25
refl 35707
law 42302
subst 42301 123 30466 41809 42303
+ 30731 1
+ 17 138
= 42305 42306
spec 35398 122 35399
spec 42307 1 42308
subst 42297 35707 42298 42304 42309
subst 42297 42298 42292 42299 42310
= 42293 13
refl 169
law 42313
subst 42312 145 30431 30756 42314
subst 42295 42215 42292 42311 42315
subst 42294 169 42292 42316 42314
+ 30466 5
+ 41731 17
= 42319 1
+ 1 145
+ 5 143
= 42322 8
refl 42321
law 42324
subst 42323 145 30431 30756 42325
+ 41731 1
= 42327 32261
spec 22 122 35439
spec 42328 5 42329
subst 42320 42321 42292 42326 42330
= 42290 42
refl 42278
law 42333
subst 42332 123 30466 41809 42334
subst 42291 42318 42292 42331 42335
subst 42291 42292 169 42317 42336
subst 42291 169 18 10794 42337
mp 42279 42289 42338
mp 124 42277 42339
intro 42340
mp 142 10794 42341
intro 42342
gen 42343
mp 172 10794 42344
intro 42345
dne 42346
intro 42347
gen 42348
gen 42349
gen 42350
mp 177 42276 42351
intro 42352
= 28671 156
imp 42354 89
all 42355
imp 42356 89
= 28683 1133
imp 42358 89
all 42359
imp 42360 89
+ 16144 1373
+ 1133 42362
= 42363 156
spec 42359 42362 10794
+ 1409 64
+ 13843 42366
= 42367 573
= 1 35289
refl 826
law 42370
subst 42369 826 137 10794 42371
subst 12734 137 826 42372 12736
* 35289 5
+ 1409 42374
+ 13843 42375
* 35289 1
= 42376 42377
= 1 32278
refl 123
law 42380
subst 42379 123 17 10794 42381
subst 2853 17 123 42382 27931
= 42376 1
+ 16144 1046
+ 29885 42385
+ 64 42386
* 826 123
* 35289 32278
= 1 42389
= 42389 1
+ 5 250
* 42392 30466
+ 17 387
* 42394 41731
= 42395 1
+ 64 16144
+ 29885 1046
+ 42397 42398
+ 15980 1409
+ 388 29825
+ 42400 42401
= 42402 1
+ 16144 42398
+ 64 42404
+ 1409 42401
+ 15980 42406
= 42407 36092
+ 1409 29957
+ 388 28591
= 42409 42410
spec 38258 29885 38259
spec 42411 1046 42412
refl 42405
law 42414
subst 42408 42404 42386 42413 42415
+ 42400 1
= 42417 41831
spec 36197 16144 36198
spec 42418 42398 42419
subst 42403 42405 42387 42416 42420
* 5 30466
* 250 30466
+ 42422 42423
* 17 41731
* 387 41731
+ 42425 42426
= 42427 1
+ 42397 42423
+ 42400 42426
= 42430 42417
= 42426 1
+ 1278 1133
+ 1425 13843
= 42434 1
+ 29885 1133
+ 388 13843
= 42437 29957
spec 29879 122 29880
refl 42436
law 42440
subst 42438 1133 1046 42439 42441
+ 1 13843
= 42434 42443
refl 42433
law 42445
subst 42444 1278 29885 29895 42446
subst 42435 42436 42398 42442 42447
* 387 8
+ 1425 1427
= 42449 42450
* 474 8
+ 4248 4250
= 42452 42453
all 42454
spec 74 250 10794
spec 42455 1 42456
spec 42451 122 42457
subst 42432 42433 42398 42448 42458
refl 42429
law 42460
subst 42431 42423 42398 42459 42461
+ 1 42426
= 42427 42463
= 42425 1
+ 59 16144
+ 69 1409
= 42467 28592
refl 42466
law 42469
subst 42468 59 64 16192 42470
spec 21707 1 21708
spec 72 122 42472
subst 42465 42466 42397 42471 42473
refl 42424
law 42475
subst 42464 42422 42397 42474 42476
subst 42428 42429 42399 42462 42477
* 42394 1
+ 70 1427
= 42479 42480
* 145 1
+ 663 59
= 42482 42483
all 42484
spec 80 5 10794
spec 42485 250 42486
spec 42481 30466 42487
subst 42396 42424 42399 42478 42488
subst 42396 42399 42387 42421 42489
* 42392 123
* 42394 32278
= 42492 42479
refl 42491
law 42494
subst 42493 123 30466 41809 42495
* 1 32278
= 42389 42497
spec 30538 5 30539
refl 42388
law 42500
subst 42498 826 42392 42499 42501
subst 42391 42491 42393 42496 42502
subst 42391 42393 42387 42490 42503
subst 42390 42388 42387 42504 42501
+ 29885 16144
+ 64 42506
+ 1046 42507
+ 388 1409
+ 15980 42509
+ 29825 42510
= 42511 1
+ 1046 42506
+ 64 42513
+ 29825 42509
+ 15980 42515
= 42516 36092
= 42515 1
+ 1046 16144
+ 29885 42519
+ 29825 1409
+ 388 42521
= 42522 29957
+ 29825 1
+ 1 29825
= 42524 42525
spec 15 1046 10794
spec 42526 16144 42527
refl 42520
law 42529
subst 42523 42519 42385 42528 42530
+ 29825 29957
+ 388 42524
= 42532 42533
+ 32694 8
+ 32694 1
+ 5 42536
= 42535 42537
all 42538
spec 34 1046 10794
spec 42539 29885 42540
spec 42534 16144 42541
subst 42518 42520 42386 42531 42542
refl 42514
law 42544
subst 42517 42513 42386 42543 42545
+ 29825 36092
+ 15980 42524
= 42547 42548
spec 42539 64 42540
spec 42549 42506 42550
subst 42512 42514 42387 42546 42551
* 826 1
+ 16144 42553
+ 1046 42554
+ 29825 42375
= 42556 42524
= 42375 1
+ 64 29885
+ 16144 42559
+ 15980 388
+ 1409 42561
= 42562 1
+ 16144 29885
+ 64 42564
+ 1409 388
+ 15980 42566
= 42567 36092
spec 28593 29885 28594
refl 42565
law 42570
subst 42568 42564 42506 42569 42571
spec 41832 29885 41833
subst 42563 42565 42507 42572 42573
= 42375 28591
= 42374 1
* 42392 1
* 42394 5
= 42578 1
+ 59 1278
+ 69 1425
= 42581 1
+ 64 1278
+ 15980 1425
= 42584 36092
refl 42583
law 42586
subst 42585 1278 29885 29895 42587
= 42581 35932
refl 42580
law 42590
subst 42589 59 64 16192 42591
subst 42582 42583 42559 42588 42592
spec 42481 1 42487
subst 42579 42580 42559 42593 42594
= 42374 64
refl 42553
law 42597
subst 42596 826 42392 42499 42598
subst 42576 42577 42559 42595 42599
refl 42554
law 42601
subst 42575 42553 42559 42600 42602
subst 42558 42560 42507 42574 42603
refl 42555
law 42605
subst 42557 42554 42507 42604 42606
+ 1 42375
= 42376 42608
+ 1133 42554
refl 42610
law 42611
subst 42609 1133 1046 42439 42612
subst 42384 42555 42508 42607 42613
subst 42384 42508 42387 42552 42614
subst 42384 42387 42388 42505 42615
subst 42378 123 17 42383 42616
subst 42368 826 137 42373 42617
mp 42364 42365 42618
intro 42619
mp 42361 10794 42620
intro 42621
gen 42622
mp 126 10794 42623
intro 42624
dne 42625
mp 42357 10794 42626
intro 42627
gen 42628
mp 141 10794 42629
intro 42630
dne 42631
intro 42632
intro 42633
gen 42634
gen 42635
gen 42636
gen 42637
mp 168 42353 42638
intro 42639
+ 5086 1
= 42641 143
imp 42642 89
all 42643
imp 42644 89
+ 1136 1
= 42646 5086
imp 42647 89
all 42648
imp 42649 89
+ 5086 8
= 42651 143
spec 42648 8 10794
+ 1136 18
= 42654 30466
+ 35289 1
= 42654 42656
= 42654 1
+ 5 32253
+ 1 42659
+ 826 123
+ 35289 32278
= 1 42662
= 42662 1
+ 42392 30466
+ 42394 41731
= 42666 1
+ 1 32253
+ 5 42668
spec 32 32253 35725
+ 250 30466
+ 5 42671
+ 387 41731
+ 17 42673
= 42674 25
= 42673 1
+ 1 5086
+ 5 1136
= 42678 8
spec 30538 122 30539
refl 42677
law 42681
subst 42679 5086 32253 42680 42682
+ 474 8
+ 5 1987
= 42684 42685
all 42686
spec 34 250 10794
spec 42687 1 42688
spec 30422 122 42689
subst 42676 42677 42668 42683 42690
refl 42672
law 42692
subst 42675 42671 42668 42691 42693
+ 42394 1
+ 17 4033
= 42695 42696
spec 35398 250 35399
spec 42697 30466 42698
subst 42667 42672 42669 42694 42699
subst 42667 42669 42660 42670 42700
+ 42392 123
+ 42394 32278
= 42703 42695
refl 42702
law 42705
subst 42704 123 30466 41809 42706
+ 1 32278
= 42662 42708
refl 42661
law 42710
subst 42709 826 42392 42499 42711
subst 42664 42702 42665 42707 42712
subst 42664 42665 42660 42701 42713
subst 42663 42661 42660 42714 42711
+ 32253 13
+ 137 387
+ 42717 35448
= 42718 1
+ 1 42392
+ 122 42720
+ 5 42394
+ 137 42722
= 42723 1
+ 122 42392
+ 1 42725
+ 137 42394
+ 5 42727
= 42728 8
+ 137 25
= 42730 42306
spec 35861 5 35862
spec 42731 250 42732
refl 42726
law 42734
subst 42729 42725 42659 42733 42735
spec 32262 42392 35869
subst 42724 42726 42660 42736 42737
+ 250 13
+ 122 42739
+ 387 35448
+ 137 42741
= 42742 138
= 42741 1
+ 1 826
+ 5 35289
= 42746 8
refl 42745
law 42748
subst 42747 826 42392 42499 42749
spec 30422 5 42689
subst 42744 42745 42720 42750 42751
refl 42740
law 42753
subst 42743 42739 42720 42752 42754
+ 42717 1
+ 137 4033
= 42756 42757
+ 826 1
= 42759 35858
all 42760
spec 23 122 10794
spec 42761 250 42762
spec 42758 13 42763
subst 42719 42740 42721 42755 42764
subst 42719 42721 42660 42738 42765
+ 32253 8
+ 42717 18
= 42768 42756
refl 42767
law 42770
subst 42769 8 13 35667 42771
+ 1 18
= 42654 42773
refl 42651
law 42775
subst 42774 5086 32253 42680 42776
subst 42658 42767 42716 42772 42777
subst 42658 42716 42660 42766 42778
subst 42658 42660 42661 42715 42779
subst 42657 123 17 42383 42780
subst 42655 826 137 42373 42781
mp 42652 42653 42782
intro 42783
mp 42650 10794 42784
intro 42785
gen 42786
mp 126 10794 42787
intro 42788
dne 42789
mp 42645 10794 42790
intro 42791
gen 42792
mp 141 10794 42793
intro 42794
dne 42795
intro 42796
intro 42797
gen 42798
gen 42799
gen 42800
gen 42801
mp 155 42640 42802
intro 42803
= 32260 17
spec 24491 8 10794
+ 250 18
= 42807 1
= 42807 13
= 1 33730
subst 42810 32278 122 10794 33856
refl 122
law 42812
subst 16286 122 32278 42811 42813
+ 1 41731
+ 33730 5
= 1 42816
= 42816 1
+ 34025 5
= 42819 1
+ 5 28758
spec 32 137 35725
+ 17 826
= 42823 25
spec 30037 1 30038
refl 32261
law 42826
subst 42824 138 28758 42825 42827
+ 34025 1
+ 17 3908
= 42829 42830
spec 35398 137 35399
spec 42831 1 42832
subst 42820 32261 42821 42828 42833
subst 42820 42821 42815 42822 42834
= 42816 13
spec 30037 5 30038
refl 32279
law 42838
subst 42836 32278 41731 42837 42839
subst 42818 42327 42815 42835 42840
subst 42817 32279 42815 42841 42839
+ 137 13
+ 250 35448
= 42844 1
+ 5 33730
= 42846 8
refl 42708
law 42848
subst 42847 32278 41731 42837 42849
spec 30423 1 30424
spec 35860 5 42851
subst 42845 42708 42815 42850 42852
= 42807 3908
refl 32260
law 42855
subst 42854 8 13 35667 42856
subst 42808 42843 42815 42853 42857
subst 42808 42815 32279 42842 42858
subst 42809 32278 122 42814 42859
subst 42808 123 17 42383 42860
mp 42805 42806 42861
intro 42862
mp 24493 10794 42863
intro 42864
gen 42865
mp 126 10794 42866
intro 42867
dne 42868
mp 1324 10794 42869
intro 42870
gen 42871
mp 126 10794 42872
intro 42873
dne 42874
intro 42875
intro 42876
gen 42877
gen 42878
gen 42879
mp 136 42804 42880
intro 42881
= 21722 1
spec 116 0 10794
= 31985 1
subst 42885 5 1 10794 37847
mp 42883 42884 42886
intro 42887
intro 42888
gen 42889
gen 42890
mp 121 42882 42891
intro 42892
= 21715 203
spec 110 51 10794
= 1 6
subst 42896 203 440 21736 42123
subst 21720 440 203 42897 21717
mp 42894 42895 42898
intro 42899
gen 42900
mp 113 42893 42901
intro 42902
spec 105 1 10794
spec 3 1 10794
mp 3 42904 42905
intro 42906
gen 42907
mp 108 42903 42908
intro 42909
= 21462 1
spec 100 0 10794
mp 42911 42912 21726
intro 42913
gen 42914
mp 103 42910 42915
intro 42916
= 21606 0
spec 95 0 10794
mp 42918 42919 21610
intro 42920
gen 42921
mp 98 42917 42922
intro 42923
spec 90 51 10794
mp 53 42925 29087
intro 42926
gen 42927
mp 93 42924 42928
intro 42929
* 69 203
* 17 231
= 42931 42932
imp 84 42933
all 42934
* 59 0
* 5 21606
= 42936 42937
ind 84
* 69 0
= 42940 1
= 29383 70
refl 21607
law 42943
subst 42942 0 21606 21613 42944
= 1 29383
mul0 5
law 42947
subst 42946 21607 0 42948 42944
subst 12718 21607 42937 42945 42949
mul0 59
law 42951
subst 42941 0 42937 42950 42952
mp 42938 42939 42953
* 719 6
= 42955 1
+ 82 69
* 719 5
+ 42958 719
= 42959 1
+ 83 69
+ 38480 719
= 42962 1
* 17 21671
* 122 21672
= 42965 663
mulS 5 1
law 42967
subst 21676 231 21671 42968 21738
refl 42964
law 42970
subst 42966 21671 231 42969 42971
= 1 42965
* 122 1472
+ 38480 663
= 42974 42975
spec 29964 59 29965
spec 42976 5 42977
subst 42973 42964 42961 42978 42971
subst 42963 42964 42932 42972 42979
= 42959 37636
refl 42957
law 42982
subst 42981 82 83 10794 42983
subst 42960 42961 42932 42980 42984
mulS 69 1
law 42986
subst 42956 42957 42932 42985 42987
intro 42988
gen 42989
mp 42935 42954 42990
gen 42991
gen 42992
mp 87 42930 42993
intro 42994
* 1867 5
= 42996 1
* 1 18
* 5 1867
= 42999 1
+ 3930 64
+ 16144 15980
= 43002 1
+ 70 64
+ 158 15980
= 43005 21052
spec 66 1 10794
spec 65 5 43007
refl 43004
law 43009
subst 43006 64 59 43008 43010
= 43002 41785
spec 65 17 43007
refl 43001
law 43014
subst 43012 3930 70 43013 43015
subst 43003 43004 77 43011 43016
* 5 123
+ 16144 59
= 43018 43019
spec 73 17 29092
spec 43020 5 43021
subst 43000 43001 77 43017 43022
* 1867 1
* 1 1867
= 43024 43025
spec 66 18 10794
spec 43026 1 43027
subst 42997 42998 77 43023 43028
gen 43029
gen 43030
gen 43031
mp 81 42995 43032
intro 43033
* 17 41910
+ 69 230
= 43035 43036
imp 72 43037
all 43038
* 5 21462
+ 59 21607
= 43040 43041
ind 72
* 17 21722
= 43044 1
= 69 1
+ 59 0
+ 69 0
= 43048 1472
refl 43047
law 43050
subst 43049 0 21607 42949 43051
= 1 43048
add0 59
law 43054
subst 43053 43047 59 43055 43051
subst 43046 43047 43041 43052 43056
= 43044 70
refl 43040
law 43059
subst 43058 21462 1 21726 43060
subst 43045 59 43041 43057 43061
mp 43042 43043 43062
* 122 41925
= 43064 1
* 17 9
* 122 41923
= 43067 1
+ 68 17
* 122 18
+ 43070 122
= 43071 1
+ 71 17
+ 719 158
+ 43074 122
= 43075 1
+ 70 17
+ 69 43077
+ 158 122
+ 719 43079
= 43080 27988
mulS 17 1
law 43082
subst 41627 230 43077 43083 41629
refl 43078
law 43085
subst 43081 43077 230 43084 43086
+ 43074 1
+ 719 21052
= 43088 43089
+ 21965 5
+ 43091 1
+ 21965 8
= 43092 43093
all 43094
spec 23 69 10794
spec 43095 70 43096
spec 43090 17 43097
subst 43076 43078 43036 43087 43098
= 43071 30466
refl 43069
law 43101
subst 43100 68 71 10794 43102
subst 43072 43073 43036 43099 43103
mulS 17 8
law 43105
subst 43068 43069 43036 43104 43106
= 43064 663
refl 43035
law 43109
subst 43108 41910 9 41928 43110
subst 43065 43066 43036 43107 43111
intro 43112
gen 43113
mp 43039 43063 43114
gen 43115
gen 43116
mp 75 43034 43117
intro 43118
= 231 40510
imp 65 43120
all 43121
= 21606 48
ind 65
= 21607 1
subst 29419 48 0 29417 29421
subst 43125 0 48 43126 21610
mp 43123 43124 43127
* 6 17
= 1 43129
spec 62 1 10794
spec 61 5 43131
refl 40510
law 43133
subst 43130 40510 21674 43132 43134
subst 21742 59 64 10794 21744
subst 21673 21674 40510 43135 43136
subst 21677 21671 40510 43137 42968
intro 43138
gen 43139
mp 43122 43128 43140
gen 43141
mp 67 43119 43142
intro 43143
* 6 203
+ 231 203
= 43145 43146
imp 61 43147
all 43148
+ 21606 0
= 40645 43150
ind 61
= 40649 1
+ 21607 0
= 1 43154
add0 21606
law 43156
refl 43150
law 43158
subst 43155 43150 21606 43157 43159
subst 12718 21606 43150 43160 21613
subst 43153 0 43150 43161 40653
mp 43151 43152 43162
* 178 6
= 43164 1
+ 38074 178
= 43166 1
+ 60 6
+ 69 5
+ 43169 178
= 43170 1
+ 60 5
s 43172
+ 43169 17
s 43174
= 43175 1
+ 21671 1
s 43177
+ 21672 5
s 43179
= 43180 1
+ 21671 203
+ 21672 6
= 43183 42148
refl 43182
law 43185
subst 43184 21671 231 42969 43186
= 1 43183
addS 21671 1
law 43189
subst 43188 43182 43178 43190 43186
subst 43181 43182 43146 43187 43191
= 43175 203
+ 43169 1
+ 1472 5
= 43194 43195
+ 809 1
+ 27988 5
= 43197 43198
all 43199
spec 29 59 10794
spec 43200 1 43201
spec 43196 5 43202
refl 43173
law 43204
subst 43193 43172 43177 43203 43205
subst 43176 43178 43146 43192 43206
addS 60 5
law 43208
subst 43171 43173 43146 43207 43209
= 43166 42152
subst 43211 58 60 10794 40769
subst 43167 43168 43146 43210 43212
mulS 6 1
law 43214
subst 43165 40767 43146 43213 43215
intro 43216
gen 43217
mp 43149 43163 43218
gen 43219
mp 63 43144 43220
intro 43221
* 51 203
= 43223 203
imp 56 43224
all 43225
* 51 0
= 43227 0
ind 56
mul0 51
law 43230
mp 43228 43229 43231
* 51 6
= 43233 1
+ 55 51
+ 368 51
= 43236 1
+ 55 0
s 43238
+ 368 0
s 43240
= 43241 1
subst 28450 55 1 10794 28452
= 43241 203
add0 55
law 43245
refl 43239
law 43247
subst 43244 43238 55 43246 43248
subst 43242 28441 203 43243 43249
addS 55 0
law 43251
subst 43237 43239 203 43250 43252
mulS 51 1
law 43254
subst 43234 43235 203 43253 43255
intro 43256
gen 43257
mp 43226 43232 43258
mp 57 43222 43259
intro 43260
= 13359 1
+ 21606 1
+ 21607 5
= 43264 1
= 43264 13
refl 43263
law 43267
subst 43266 21606 0 21610 43268
subst 43265 2 1 42905 43269
mulS 1 0
law 43271
subst 43262 43263 1 43270 43272
gen 43273
mp 54 43261 43274
intro 43275
* 0 203
= 43277 0
imp 49 43278
all 43279
= 1540 0
ind 49
mp 43281 43282 29238
* 0 6
= 43284 1
+ 48 0
+ 29418 0
= 43287 1
add0 48
law 43289
subst 43288 48 0 10794 43290
mulS 0 1
law 43292
subst 43285 43286 0 43291 43293
intro 43294
gen 43295
mp 43280 43283 43296
mp 50 43276 43297
intro 43298
= 123 25
imp 43300 39973
= 138 8
imp 43302 24279
all 43303
spec 40 17 10794
spec 43304 5 43305
spec 43301 1 43306
= 145 1
= 30431 1
spec 14 5 21716
subst 43309 13 8 43310 10794
subst 43308 42 8 43311 30469
mp 36 43307 43312
intro 43313
gen 43314
gen 43315
gen 43316
mp 47 43299 43317
intro 43318
+ 17 203
= 43320 41910
imp 43321 37
imp 38 43322
all 43323
= 21722 21462
imp 43325 114
ind 38
subst 42885 21462 1 21726 10794
subst 12783 21722 1 43328 42164
intro 43329
mp 43326 43327 43330
= 42200 9
inj 25 8
law 43333
+ 122 6
= 43335 1
subst 43336 41910 9 41928 10794
= 1 43335
addS 17 1
law 43339
refl 43320
law 43341
subst 43338 43320 42200 43340 43342
subst 42203 43320 9 43337 43343
mp 43332 43334 43344
mp 36 10794 43345
intro 43346
intro 43347
gen 43348
mp 43324 43331 43349
gen 43350
gen 43351
mp 41 43319 43352
intro 43353
+ 122 18
= 43355 1
+ 1867 5
= 43357 1
+ 35448 1
+ 17 122
+ 43360 1
= 43361 36119
spec 35398 17 35399
spec 43362 1 43363
= 43357 13
spec 30467 5 30468
refl 19
law 43367
subst 43365 18 35448 43366 43368
subst 43358 43359 31 43364 43369
= 1 43357
+ 1867 1
= 43372 36118
spec 32281 5 32282
spec 43373 1 43374
subst 43371 19 20 43375 43368
subst 43356 19 31 43370 43376
gen 43377
gen 43378
gen 43379
mp 35 43354 43380
intro 43381
+ 17 13
+ 145 17
= 1 43384
spec 32281 1 32282
spec 35397 5 43386
refl 26
law 43388
subst 43385 26 43383 43387 43389
= 43355 123
refl 20
law 43392
subst 43391 8 13 35667 43393
subst 43356 43383 26 43390 43394
subst 43358 20 26 43395 43375
gen 43396
gen 43397
gen 43398
mp 30 43382 43399
intro 43400
+ 18 203
+ 17 41910
= 43402 43403
imp 21 43404
all 43405
+ 8 0
+ 5 21462
= 43407 43408
ind 21
+ 18 0
= 43411 1
= 18 25
= 1 21722
refl 21462
law 43415
subst 43414 21462 1 21726 43416
refl 8
law 43418
subst 43413 1 21462 43417 43419
add0 8
law 43421
subst 43412 8 43408 43420 43422
mp 43409 43410 43423
+ 1867 6
= 43425 1
s 19
s 43357
= 43428 1
s 20
s 43355
= 43431 1
+ 17 9
+ 122 41923
= 43434 123
refl 43433
law 43436
subst 43435 9 41910 41931 43437
= 1 43434
addS 17 8
law 43440
subst 43439 43433 43430 43441 43437
subst 43432 43433 43403 43438 43442
= 43428 203
refl 43427
law 43445
subst 43444 19 20 10794 43446
subst 43429 43430 43403 43443 43447
addS 18 1
law 43449
subst 43426 43427 43403 43448 43450
intro 43451
gen 43452
mp 43406 43424 43453
gen 43454
gen 43455
mp 24 43401 43456
intro 43457
= 41910 37818
imp 14 43459
all 43460
= 21462 2
ind 14
+ 0 5
= 1 43464
refl 2
law 43466
subst 43465 2 1 42905 43467
subst 42883 1 2 43468 21726
mp 43462 43463 43469
s 13
= 1 37821
spec 11 1 10794
spec 10 5 43473
subst 43472 37818 43471 43474 37867
= 41923 203
refl 9
law 43477
subst 43476 8 13 10794 43478
subst 41924 43471 37818 43475 43479
subst 42160 9 37818 43480 41928
intro 43481
gen 43482
mp 43461 43470 43483
gen 43484
mp 16 43458 43485
intro 43486
+ 6 203
s 41910
= 43488 43489
imp 10 43490
all 43491
+ 203 0
= 43493 21721
ind 10
+ 6 0
= 43496 1
subst 42104 1 21462 43417 42123
add0 203
law 43499
subst 43497 203 21721 43498 43500
mp 43494 43495 43501
+ 178 6
= 43503 1
s 7
s 37824
= 43506 1
s 9
s 41923
= 43509 203
refl 43508
law 43511
subst 43510 9 41910 41931 43512
= 43506 203
refl 43505
law 43515
subst 43514 7 9 10794 43516
subst 43507 43508 43489 43513 43517
addS 6 1
law 43519
subst 43504 43505 43489 43518 43520
intro 43521
gen 43522
mp 43492 43502 43523
gen 43524
mp 12 43487 43525
intro 43526
+ 0 203
= 43528 203
imp 3 43529
all 43530
= 29233 0
ind 3
mp 43532 43533 29235
+ 0 6
= 43535 1
s 2
s 43464
= 43538 203
refl 43537
law 43540
subst 43539 2 1 10794 43541
addS 0 1
law 43543
subst 43536 43537 203 43542 43544
intro 43545
gen 43546
mp 43531 43534 43547
mp 4 43527 43548"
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
