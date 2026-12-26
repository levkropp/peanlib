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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
+ 32 1
s 73
+ 74 3
s 39
* 76 5
s 77
= 75 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 73
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
* 39 3
= 104 5
imp 105 9
all 106
imp 107 9
= 24 49
imp 109 9
all 110
imp 111 9
v n8
* 5 113
s 114
+ 115 3
= 116 55
imp 117 9
all 118
imp 119 9
+ 60 114
= 39 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 120 126
imp 127 9
imp 48 128
imp 112 129
all 130
all 131
s 32
+ 133 3
v n5
s 135
* 136 5
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 32
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 132 152
imp 153 9
imp 154 9
imp 22 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
* 25 5
+ 13 164
* 25 3
+ 1 166
= 165 167
imp 168 9
all 169
imp 170 9
imp 171 9
all 172
imp 173 9
imp 174 9
imp 163 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 108 180
imp 180 108
imp 182 9
imp 181 183
imp 184 9
imp 103 185
all 186
all 187
all 188
all 189
= 4 113
imp 191 9
all 192
imp 193 9
* 5 3
v n9
= 195 196
imp 197 9
all 198
imp 199 9
= 3 1
imp 201 9
= 3 113
imp 202 203
imp 200 204
all 205
imp 206 9
imp 194 207
imp 208 9
* 113 3
= 210 39
imp 211 9
all 212
imp 213 9
= 210 135
imp 215 9
all 216
imp 217 9
imp 218 9
v n10
= 24 220
imp 221 9
all 222
imp 223 9
v n11
* 5 225
s 226
+ 227 3
= 228 55
imp 229 9
all 230
imp 231 9
+ 60 226
= 39 233
imp 234 9
all 235
imp 236 9
imp 237 9
imp 232 238
imp 239 9
imp 48 240
imp 224 241
all 242
all 243
+ 25 1
s 245
+ 246 3
s 113
* 248 5
s 249
= 247 250
imp 251 9
all 252
imp 253 9
* 3 250
+ 255 245
= 13 256
imp 257 9
all 258
imp 259 9
imp 260 9
imp 254 261
imp 262 9
imp 263 9
imp 244 264
imp 265 9
imp 266 9
imp 22 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
* 220 196
= 24 276
imp 277 9
all 278
imp 279 9
imp 280 241
all 281
all 282
+ 135 1
s 284
+ 285 3
* 113 49
s 287
* 288 5
s 289
= 286 290
imp 291 9
all 292
imp 293 9
* 3 290
+ 295 284
= 13 296
imp 297 9
all 298
imp 299 9
imp 300 9
imp 294 301
imp 302 9
imp 303 9
imp 283 304
imp 305 9
imp 306 9
imp 22 307
imp 308 9
imp 309 9
all 310
imp 311 9
imp 312 9
all 313
imp 314 9
v n12
* 5 316
s 317
+ 318 3
= 319 55
imp 320 9
all 321
imp 322 9
+ 60 317
= 39 324
imp 325 9
all 326
imp 327 9
imp 328 9
imp 323 329
imp 330 9
imp 48 331
imp 29 332
all 333
all 334
= 134 78
imp 336 9
all 337
imp 338 9
+ 83 32
= 13 340
imp 341 9
all 342
imp 343 9
imp 344 9
imp 339 345
imp 346 9
imp 347 9
imp 335 348
imp 349 9
imp 350 9
imp 22 351
imp 352 9
imp 353 9
all 354
imp 355 9
imp 356 9
all 357
imp 358 9
= 195 32
imp 360 9
all 361
imp 362 9
= 195 39
imp 364 9
all 365
imp 366 9
imp 363 367
imp 367 363
imp 369 9
imp 368 370
imp 371 9
imp 359 372
imp 315 373
imp 275 374
imp 219 375
imp 214 376
imp 209 377
all 378
all 379
all 380
all 381
all 382
all 383
all 384
all 385
+ 1 3
= 387 25
imp 388 9
all 389
imp 390 9
= 24 225
imp 392 9
all 393
imp 394 9
imp 395 332
all 396
all 397
s 196
* 399 5
s 400
= 134 401
imp 402 9
all 403
imp 404 9
* 3 401
+ 406 32
= 13 407
imp 408 9
all 409
imp 410 9
imp 411 9
imp 405 412
imp 413 9
imp 414 9
imp 398 415
imp 416 9
imp 417 9
imp 22 418
imp 419 9
imp 420 9
all 421
imp 422 9
imp 423 9
all 424
imp 425 9
* 220 5
+ 13 427
* 220 3
+ 1 429
= 428 430
imp 431 9
all 432
imp 433 9
imp 434 9
all 435
imp 436 9
imp 437 9
imp 426 438
imp 439 9
imp 440 9
all 441
imp 442 9
= 387 5
imp 444 9
all 445
imp 446 9
= 31 49
imp 448 9
all 449
imp 450 9
v n13
* 5 452
s 453
+ 454 3
= 455 55
imp 456 9
all 457
imp 458 9
+ 60 453
= 39 460
imp 461 9
all 462
imp 463 9
imp 464 9
imp 459 465
imp 466 9
imp 48 467
imp 29 468
all 469
all 470
imp 471 348
imp 472 9
imp 473 9
imp 22 474
imp 475 9
imp 476 9
all 477
imp 478 9
imp 479 9
all 480
imp 481 9
* 225 5
+ 13 483
* 225 3
+ 1 485
= 484 486
imp 487 9
all 488
imp 489 9
imp 490 9
all 491
imp 492 9
imp 493 9
imp 482 494
imp 495 9
imp 496 9
all 497
imp 498 9
imp 499 9
imp 451 500
imp 447 501
all 502
= 387 135
imp 504 9
all 505
imp 506 9
* 39 13
= 32 508
= 166 39
imp 510 9
all 511
imp 512 9
* 25 135
* 514 3
= 515 39
imp 516 9
all 517
imp 518 9
imp 513 519
= 24 113
imp 521 9
all 522
imp 523 9
imp 524 241
all 525
all 526
+ 39 1
s 528
+ 529 3
s 25
* 531 5
s 532
= 530 533
imp 534 9
all 535
imp 536 9
* 3 533
+ 538 528
= 13 539
imp 540 9
all 541
imp 542 9
imp 543 9
imp 537 544
imp 545 9
imp 546 9
imp 527 547
imp 548 9
imp 549 9
imp 22 550
imp 551 9
imp 552 9
all 553
imp 554 9
imp 555 9
all 556
imp 557 9
imp 112 241
all 559
all 560
= 75 138
imp 562 9
all 563
imp 564 9
+ 143 73
= 13 566
imp 567 9
all 568
imp 569 9
imp 570 9
imp 565 571
imp 572 9
imp 573 9
imp 561 574
imp 575 9
imp 576 9
imp 22 577
imp 578 9
imp 579 9
all 580
imp 581 9
imp 582 9
all 583
imp 584 9
= 387 13
imp 586 9
all 587
imp 588 9
+ 225 3
= 590 1
imp 591 9
all 592
imp 593 9
= 13 0
imp 594 595
= 39 0
imp 597 595
v n16
* 5 599
s 600
+ 601 3
= 602 55
imp 603 9
all 604
imp 605 9
+ 60 600
= 39 607
imp 608 9
all 609
imp 610 9
imp 611 9
imp 606 612
imp 613 9
imp 48 614
imp 524 615
all 616
all 617
= 134 533
imp 619 9
all 620
imp 621 9
+ 538 32
= 13 623
imp 624 9
all 625
imp 626 9
imp 627 9
imp 622 628
imp 629 9
imp 630 9
imp 618 631
imp 632 9
imp 633 9
imp 22 634
imp 635 9
imp 636 9
all 637
imp 638 9
imp 639 9
all 640
imp 641 9
* 3 5
= 643 135
imp 644 9
imp 642 645
imp 646 9
imp 647 9
all 648
imp 649 9
= 4 225
imp 651 9
all 652
imp 653 9
imp 597 9
= 485 5
imp 656 9
all 657
imp 658 9
imp 659 9
imp 655 660
imp 654 661
imp 662 9
imp 650 663
imp 664 9
imp 665 9
imp 598 666
imp 667 9
imp 668 9
imp 596 669
imp 670 9
imp 671 9
all 672
imp 673 9
= 5 0
imp 594 675
= 32 0
imp 677 675
imp 112 615
all 679
all 680
imp 681 152
imp 682 9
imp 683 9
imp 22 684
imp 685 9
imp 686 9
all 687
imp 688 9
imp 689 9
all 690
imp 691 9
= 643 39
imp 693 9
imp 692 694
imp 695 9
imp 696 9
all 697
imp 698 9
imp 677 9
imp 700 660
imp 654 701
imp 702 9
imp 699 703
imp 704 9
imp 705 9
imp 678 706
imp 707 9
imp 708 9
imp 676 709
imp 710 9
imp 711 9
all 712
imp 713 9
= 5 3
imp 714 715
imp 674 716
all 717
all 718
imp 447 719
imp 589 720
imp 585 721
imp 558 722
imp 520 723
imp 509 724
imp 219 725
imp 507 726
imp 503 727
imp 443 728
imp 391 729
imp 209 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
imp 386 739
imp 190 740"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
v n6
* 5 377
s 378
+ 379 1
s 168
* 381 112
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 378
= 127 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 307 396
imp 376 397
all 398
all 399
+ 261 1
= 401 359
imp 402 89
all 403
imp 404 89
+ 364 112
= 17 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 413 89
imp 400 414
imp 415 89
imp 416 89
imp 372 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 1 51
imp 425 426
all 427
all 428
+ 51 1
= 430 6
imp 431 89
all 432
imp 433 89
all 434
= 279 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 278 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
imp 316 307
all 448
all 449
all 450
all 451
imp 307 89
all 453
imp 454 89
all 455
all 456
all 457
s 377
= 169 459
imp 460 89
all 461
imp 462 89
v n7
* 5 464
s 465
+ 466 1
= 467 383
imp 468 89
all 469
imp 470 89
+ 388 465
= 127 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 471 477
imp 478 89
imp 307 479
imp 463 480
all 481
all 482
s 238
* 484 5
s 485
= 401 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 112
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
imp 499 89
imp 483 500
imp 501 89
imp 502 89
imp 372 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
= 169 464
imp 512 89
all 513
imp 514 89
v n8
* 5 516
s 517
+ 518 1
= 519 383
imp 520 89
all 521
imp 522 89
+ 388 517
= 127 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 523 529
imp 530 89
imp 307 531
imp 515 532
all 533
all 534
* 241 5
s 536
= 401 537
imp 538 89
all 539
imp 540 89
* 1 537
+ 542 112
= 17 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
imp 550 89
imp 535 551
imp 552 89
imp 553 89
imp 372 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
* 1 112
= 5 563
imp 564 89
imp 562 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 511 570
all 571
all 572
all 573
= 239 537
imp 575 89
all 576
imp 577 89
+ 542 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 578 584
imp 585 89
imp 586 89
imp 535 587
imp 588 89
imp 589 89
imp 372 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 562 104
imp 598 599
all 600
all 601
all 602
all 603
* 5 240
s 605
+ 606 1
= 607 383
imp 608 89
all 609
imp 610 89
+ 388 605
= 127 612
imp 613 89
all 614
imp 615 89
imp 616 89
imp 611 617
imp 618 89
imp 307 619
imp 376 620
all 621
all 622
imp 372 89
imp 623 624
imp 625 89
imp 626 89
imp 372 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
all 635
= 430 17
imp 637 89
all 638
imp 639 89
= 430 5
imp 641 89
all 642
imp 643 89
= 430 69
imp 645 89
all 646
imp 647 89
imp 644 648
imp 640 649
all 650
all 651
* 112 1
= 653 17
imp 654 89
all 655
imp 656 89
= 653 69
imp 658 89
all 659
imp 660 89
imp 657 661
all 662
all 663
all 664
imp 173 108
all 666
all 667
= 25 69
imp 669 89
all 670
imp 671 89
imp 644 672
all 673
all 674
= 8 112
imp 676 89
all 677
imp 678 89
= 59 17
imp 680 89
all 681
imp 682 89
imp 679 683
imp 644 684
all 685
imp 121 89
imp 686 687
imp 688 89
imp 689 89
imp 644 690
imp 691 89
imp 692 89
all 693
imp 694 89
all 695
all 696
imp 644 197
all 698
* 5 5
* 5 700
s 701
= 58 702
imp 703 89
all 704
imp 705 89
imp 644 706
all 707
* 112 17
* 709 59
* 148 70
= 710 711
all 712
all 713
all 714
all 715
= 430 127
imp 717 89
all 718
imp 719 89
= 8 127
imp 721 89
all 722
imp 723 89
= 59 240
imp 725 89
all 726
imp 727 89
imp 724 728
imp 644 729
all 730
= 25 112
imp 732 89
all 733
imp 734 89
* 168 240
s 736
* 737 5
* 261 240
s 739
* 740 1
s 741
= 738 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 234 749
imp 735 750
imp 731 751
imp 720 752
all 753
all 754
all 755
all 756
s 70
* 5 758
+ 759 1
* 17 760
s 761
s 69
* 763 758
= 762 764
all 765
all 766
all 767
= 59 112
imp 769 89
all 770
imp 771 89
imp 204 772
imp 644 773
all 774
= 7 112
imp 776 89
all 777
imp 778 89
* 6 127
s 780
* 781 1
* 323 17
s 783
= 782 784
imp 785 89
all 786
imp 787 89
imp 779 788
all 789
imp 790 89
all 791
imp 792 89
imp 775 793
imp 640 794
all 795
all 796
s 266
+ 709 5
* 798 799
+ 17 800
* 1 799
+ 802 17
* 803 261
+ 804 5
= 801 805
all 806
all 807
all 808
all 809
* 323 1
= 811 5
imp 812 89
all 813
imp 814 89
+ 240 5
= 816 329
imp 817 89
all 818
imp 819 89
imp 820 89
imp 327 821
imp 822 89
imp 815 823
imp 336 824
all 825
all 826
all 827
all 828
all 829
= 430 112
imp 831 89
all 832
imp 833 89
= 59 127
imp 835 89
all 836
imp 837 89
imp 679 838
imp 644 839
all 840
= 5 329
imp 842 89
all 843
imp 844 89
imp 845 89
imp 327 846
imp 847 89
= 169 240
imp 849 89
all 850
imp 851 89
* 168 377
s 853
= 7 854
imp 855 89
all 856
imp 857 89
* 1 854
+ 859 5
= 464 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 858 865
imp 866 89
= 112 860
imp 868 89
all 869
imp 870 89
imp 871 89
imp 858 872
imp 873 89
imp 867 874
imp 852 875
all 876
all 877
imp 878 89
imp 848 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 679 884
imp 841 885
imp 834 886
all 887
all 888
all 889
all 890
imp 307 724
all 892
all 893
all 894
all 895
= 128 5
imp 897 89
all 898
imp 899 89
* 168 127
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 112 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 867 915
imp 852 916
all 917
all 918
imp 919 89
all 920
imp 921 89
imp 900 922
imp 686 923
imp 644 924
all 925
all 926
all 927
all 928
s 246
= 401 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 112
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
= 169 377
imp 944 89
all 945
imp 946 89
* 168 464
s 948
= 7 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 5
= 516 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 307
imp 947 963
all 964
all 965
imp 966 89
imp 943 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
all 975
all 976
all 977
all 978
* 168 516
s 980
= 7 981
imp 982 89
all 983
imp 984 89
v n9
* 1 981
+ 987 5
= 986 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 985 993
imp 994 89
imp 995 867
imp 852 996
all 997
all 998
= 169 112
imp 1000 89
all 1001
imp 1002 89
= 240 908
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 906 1008
imp 1009 89
imp 1010 867
imp 1003 1011
imp 999 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
imp 947 480
all 1021
all 1022
imp 943 89
imp 1023 1024
imp 1025 89
imp 1026 89
imp 372 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
* 112 240
s 1036
+ 1037 1
= 1038 486
imp 1039 89
all 1040
imp 1041 89
+ 491 1036
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 483 1051
imp 1052 89
imp 1053 89
imp 372 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1035 1062
all 1063
all 1064
all 1065
imp 1035 89
all 1067
imp 1068 89
all 1069
all 1070
= 70 5
imp 1072 89
all 1073
imp 1074 89
= 653 5
imp 1076 89
all 1077
imp 1078 89
imp 1075 1079
imp 657 1080
all 1081
all 1082
all 1083
* 5 986
s 1085
+ 1086 1
= 1087 383
imp 1088 89
all 1089
imp 1090 89
+ 388 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 307 1099
imp 947 1100
all 1101
all 1102
imp 1103 1024
imp 1104 89
imp 1105 89
imp 372 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 516 377
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 240 112
s 1123
+ 1124 1
+ 377 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 372 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 1035 1157
all 1158
all 1159
all 1160
= 169 516
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 459 5
s 1169
= 239 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 372 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 515 1100
all 1196
all 1197
imp 1198 551
imp 1199 89
imp 1200 89
imp 372 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 1075
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 709 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 1075
imp 1219 1225
all 1226
all 1227
all 1228
= 357 240
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 383
imp 1238 89
all 1239
imp 1240 89
+ 388 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 307 1249
imp 515 1250
all 1251
all 1252
imp 1253 551
imp 1254 89
imp 1255 89
imp 372 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 240 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 986
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 464
* 1281 5
s 1282
= 401 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 372 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 838
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
* 240 5
+ 127 1329
+ 112 1268
= 1330 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
+ 112 1329
+ 17 1268
= 1339 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
= 1330 1340
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1347 1354
imp 1338 1355
all 1356
all 1357
all 1358
all 1359
* 127 5
+ 112 1361
* 127 1
+ 17 1363
= 1362 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
+ 17 1361
+ 112 1363
= 1372 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1371 1380
all 1381
all 1382
all 1383
+ 146 1329
+ 709 1268
= 1385 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1338 1393
all 1394
all 1395
all 1396
all 1397
* 17 127
+ 1399 1329
* 17 112
+ 1401 1268
= 1400 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1338 1409
all 1410
all 1411
all 1412
all 1413
* 377 5
+ 240 1415
* 377 1
+ 127 1417
= 1416 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
+ 112 1415
+ 17 1417
= 1426 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
+ 1123 1415
+ 146 1417
= 1435 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1434 1443
imp 1425 1444
all 1445
all 1446
all 1447
all 1448
all 1449
+ 17 148
+ 17 653
= 1451 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
all 1459
all 1460
+ 69 1
= 1462 112
imp 1463 89
imp 779 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 644 1472
all 1473
all 1474
= 239 112
imp 1476 89
all 1477
imp 1478 89
s 146
+ 1480 1
= 1481 148
imp 1482 89
all 1483
imp 1484 89
imp 108 1485
imp 640 1486
imp 1479 1487
all 1488
all 1489
all 1490
all 1491
+ 240 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1218
= 112 0
imp 1499 1218
imp 1165 1250
all 1501
all 1502
= 401 1170
imp 1504 89
all 1505
imp 1506 89
+ 1175 112
= 17 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1507 1513
imp 1514 89
imp 1515 89
imp 1503 1516
imp 1517 89
imp 1518 89
imp 372 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
* 1 17
= 1528 127
imp 1529 89
imp 1527 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1499 89
= 1268 17
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1536 1541
imp 1233 1542
imp 1543 89
imp 1535 1544
imp 1545 89
imp 1546 89
imp 1500 1547
imp 1548 89
imp 1549 89
imp 1498 1550
imp 1551 89
imp 1209 1265
imp 1552 1553
all 1554
all 1555
all 1556
all 1557
all 1558
= 128 51
imp 1560 89
all 1561
imp 1562 89
= 5 0
imp 1563 1564
imp 1218 1564
imp 1265 89
imp 1209 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
= 357 127
imp 1573 89
all 1574
imp 1575 89
= 1363 5
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1219 1581
imp 1576 1582
imp 1583 89
imp 1572 1584
imp 1585 89
imp 1586 89
imp 1566 1587
imp 1588 89
imp 1589 89
imp 1565 1590
imp 1591 89
all 1553
imp 1592 1593
all 1594
all 1595
all 1596
all 1597
imp 1592 1583
all 1599
all 1600
all 1601
all 1602
imp 1209 838
all 1604
imp 1592 1605
all 1606
all 1607
all 1608
all 1609
= 113 51
imp 1611 89
all 1612
imp 1613 89
imp 1614 1564
= 0 0
imp 1616 1564
= 64 0
imp 1618 89
imp 562 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
= 357 112
imp 1625 89
all 1626
imp 1627 89
imp 1616 89
imp 1079 89
imp 1629 1630
imp 1628 1631
imp 1632 89
imp 1624 1633
imp 1634 89
imp 1635 89
imp 1617 1636
imp 1637 89
imp 1638 89
imp 1615 1639
imp 1640 89
imp 1641 1564
all 1642
all 1643
all 1644
imp 1592 1565
all 1646
all 1647
all 1648
all 1649
+ 377 1
= 1651 51
imp 1652 89
all 1653
imp 1654 89
imp 1655 1499
= 127 0
imp 1657 1499
v n11
* 5 1659
s 1660
+ 1661 1
= 1662 383
imp 1663 89
all 1664
imp 1665 89
+ 388 1660
= 127 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 307 1674
imp 1277 1675
all 1676
all 1677
imp 1678 1297
imp 1679 89
imp 1680 89
imp 372 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
= 563 240
imp 1690 89
imp 1689 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
= 357 377
imp 1697 89
all 1698
imp 1699 89
imp 1657 89
= 1417 112
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1701 1706
imp 1700 1707
imp 1708 89
imp 1696 1709
imp 1710 89
imp 1711 89
imp 1658 1712
imp 1713 89
imp 1714 89
imp 1656 1715
imp 1716 89
imp 1655 1564
imp 1657 1564
imp 515 1675
all 1720
all 1721
imp 1722 551
imp 1723 89
imp 1724 89
imp 372 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
= 64 240
imp 1734 89
imp 1733 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 1417 5
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1701 1745
imp 1700 1746
imp 1747 89
imp 1740 1748
imp 1749 89
imp 1750 89
imp 1719 1751
imp 1752 89
imp 1753 89
imp 1718 1754
imp 1755 89
= 112 5
imp 1756 1757
imp 1717 1758
all 1759
all 1760
all 1761
all 1762
all 1763
all 1764
imp 1075 89
imp 1592 89
all 1767
imp 1768 89
imp 1769 191
all 1770
imp 1766 1771
all 1772
all 1773
imp 657 89
imp 1655 1218
imp 1657 1218
imp 1165 1675
all 1778
all 1779
imp 1780 1516
imp 1781 89
imp 1782 89
imp 372 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 1735
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 1748
imp 1797 89
imp 1798 89
imp 1777 1799
imp 1800 89
imp 1801 89
imp 1776 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1499 1564
= 64 127
imp 1809 89
imp 1733 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1536 1745
imp 1700 1816
imp 1817 89
imp 1815 1818
imp 1819 89
imp 1820 89
imp 1808 1821
imp 1822 89
imp 1823 89
imp 1718 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 104
imp 1807 1830
all 1831
all 1832
imp 1630 1833
imp 1775 1834
all 1835
all 1836
all 1837
+ 112 51
s 1839
+ 1840 1
= 1841 930
imp 1842 89
all 1843
imp 1844 89
+ 935 1839
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 1853 89
imp 1023 1854
imp 1855 89
imp 1856 89
imp 372 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
+ 17 1415
+ 51 1417
= 1866 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 562 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1580 1880
imp 1880 1580
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1865 1885
all 1886
all 1887
all 1888
all 1889
= 357 516
imp 1891 89
all 1892
imp 1893 89
= 59 986
imp 1895 89
all 1896
imp 1897 89
imp 426 89
= 1 516
imp 1899 1900
imp 1898 1901
all 1902
imp 1903 89
imp 1894 1904
imp 1905 89
* 516 1
= 1907 127
imp 1908 89
all 1909
imp 1910 89
= 1907 240
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
= 169 1234
imp 1917 89
all 1918
imp 1919 89
imp 1920 1675
all 1921
all 1922
+ 377 51
s 1924
+ 1925 1
s 516
* 1927 5
s 1928
= 1926 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 1924
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
imp 1942 89
imp 1923 1943
imp 1944 89
imp 1945 89
imp 372 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
* 1234 986
= 169 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 1675
all 1960
all 1961
+ 240 51
s 1963
+ 1964 1
* 516 464
s 1966
* 1967 5
s 1968
= 1965 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 1963
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 89
imp 1962 1983
imp 1984 89
imp 1985 89
imp 372 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
v n12
* 5 1995
s 1996
+ 1997 1
= 1998 383
imp 1999 89
all 2000
imp 2001 89
+ 388 1996
= 127 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 307 2010
imp 947 2011
all 2012
all 2013
imp 2014 1024
imp 2015 89
imp 2016 89
imp 372 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 772 838
imp 838 772
imp 2027 89
imp 2026 2028
imp 2029 89
imp 2025 2030
imp 1994 2031
imp 1954 2032
imp 1916 2033
imp 1911 2034
imp 1906 2035
all 2036
all 2037
all 2038
all 2039
all 2040
all 2041
all 2042
all 2043
imp 2044 1886
imp 1890 2045
all 2046
all 2047
all 2048
all 2049
= 5 653
* 112 127
* 2052 1
= 2053 17
imp 2054 89
all 2055
imp 2056 89
imp 657 2057
imp 657 1079
imp 1079 657
imp 2060 89
imp 2059 2061
imp 2062 89
imp 2058 2063
imp 2051 2064
imp 720 2065
all 2066
all 2067
all 2068
all 2069
+ 464 377
= 169 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 532
all 2076
all 2077
+ 240 127
s 2079
* 2080 5
s 2081
= 401 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 112
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
imp 2095 89
imp 2078 2096
imp 2097 89
imp 2098 89
imp 372 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 1875
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 947 532
all 2113
all 2114
imp 2115 1024
imp 2116 89
imp 2117 89
imp 372 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 1875
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2112 2131
imp 1880 2132
all 2133
all 2134
all 2135
all 2136
imp 2131 2112
imp 1880 2138
all 2139
all 2140
all 2141
all 2142
+ 17 1329
+ 51 1268
= 2144 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 1035 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
* 464 377
= 169 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 532
all 2164
all 2165
* 240 127
s 2167
* 2168 5
s 2169
= 401 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 112
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2183 89
imp 2166 2184
imp 2185 89
imp 2186 89
imp 372 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 1875
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
all 2200
imp 2158 2201
all 2202
all 2203
all 2204
* 464 5
+ 17 2206
* 464 1
+ 51 2208
= 2207 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 1114 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 779 2223
imp 644 2224
all 2225
imp 2131 1075
imp 2226 2227
imp 1880 2228
imp 640 2229
all 2230
all 2231
all 2232
all 2233
imp 1769 89
all 2235
imp 2236 89
all 2237
all 2238
imp 562 683
all 2240
imp 1497 1564
imp 1264 1567
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 1219 1273
imp 1233 2248
imp 2249 89
imp 2247 2250
imp 2251 89
imp 2252 89
imp 1566 2253
imp 2254 89
imp 2255 89
imp 2242 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 121
all 2262
imp 2241 2263
imp 2263 2241
imp 2265 89
imp 2264 2266
imp 2267 89
imp 192 2268
imp 1628 2269
all 2270
all 2271
all 2272
= 1 112
imp 1899 2274
imp 838 2275
all 2276
imp 2277 89
imp 1628 2278
imp 2279 89
imp 1564 89
imp 2126 772
all 2282
imp 1264 1810
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 1536 1273
imp 1233 2289
imp 2290 89
imp 2288 2291
imp 2292 89
imp 2293 89
imp 1808 2294
imp 2295 89
imp 2296 89
imp 2242 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 108
all 2303
imp 2283 2304
imp 2304 2283
imp 2306 89
imp 2305 2307
imp 2308 89
imp 2281 2309
imp 2280 2310
all 2311
all 2312
all 2313
imp 2026 89
imp 2027 2315
imp 2316 89
imp 1114 2317
all 2318
all 2319
imp 2320 1833
imp 644 2321
imp 640 2322
imp 2280 2323
all 2324
all 2325
all 2326
imp 2044 2036
imp 1890 2328
all 2329
all 2330
all 2331
all 2332
all 2333
all 2334
all 2335
all 2336
= 430 377
imp 2338 89
all 2339
imp 2340 89
= 169 1659
imp 2342 89
all 2343
imp 2344 89
imp 2345 2011
all 2346
all 2347
s 986
* 2349 5
s 2350
= 401 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 112
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
imp 2364 89
imp 2348 2365
imp 2366 89
imp 2367 89
imp 372 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
* 1234 5
+ 17 2377
* 1234 1
+ 51 2379
= 2378 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2376 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
= 7 464
imp 2394 89
all 2395
imp 2396 89
v n13
* 5 2398
s 2399
+ 2400 1
= 2401 383
imp 2402 89
all 2403
imp 2404 89
+ 388 2399
= 127 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
imp 307 2413
imp 947 2414
all 2415
all 2416
imp 2417 1024
imp 2418 89
imp 2419 89
imp 372 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
* 1659 5
+ 17 2429
* 1659 1
+ 51 2431
= 2430 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2428 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2397 2446
imp 644 2447
all 2448
= 430 240
imp 2450 89
all 2451
imp 2452 89
= 112 146
= 1417 127
imp 2455 89
all 2456
imp 2457 89
* 377 240
* 2459 1
= 2460 127
imp 2461 89
all 2462
imp 2463 89
imp 2458 2464
+ 127 51
s 2466
+ 2467 1
= 2468 1170
imp 2469 89
all 2470
imp 2471 89
+ 1175 2466
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2472 2478
imp 2479 89
imp 2480 89
imp 1780 2481
imp 2482 89
imp 2483 89
imp 372 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 1841 537
imp 2493 89
all 2494
imp 2495 89
+ 542 1839
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2496 2502
imp 2503 89
imp 2504 89
imp 1722 2505
imp 2506 89
imp 2507 89
imp 372 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
+ 1659 1
= 2517 51
imp 2518 89
all 2519
imp 2520 89
imp 2521 1218
v n16
* 5 2523
s 2524
+ 2525 1
= 2526 383
imp 2527 89
all 2528
imp 2529 89
+ 388 2524
= 127 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 307 2538
imp 1165 2539
all 2540
all 2541
imp 2542 1516
imp 2543 89
imp 2544 89
imp 372 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 1735
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
= 357 1659
imp 2559 89
all 2560
imp 2561 89
= 2431 5
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 1701 2567
imp 2562 2568
imp 2569 89
imp 2558 2570
imp 2571 89
imp 2572 89
imp 1777 2573
imp 2574 89
imp 2575 89
imp 2522 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2521 1564
imp 515 2539
all 2583
all 2584
imp 2585 551
imp 2586 89
imp 2587 89
imp 372 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 1810
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 1536 2567
imp 2562 2602
imp 2603 89
imp 2601 2604
imp 2605 89
imp 2606 89
imp 1808 2607
imp 2608 89
imp 2609 89
imp 2582 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 104
imp 2581 2616
all 2617
all 2618
imp 644 2619
imp 640 2620
imp 2516 2621
imp 2492 2622
imp 2465 2623
imp 2454 2624
imp 1916 2625
imp 2453 2626
imp 2449 2627
imp 2393 2628
imp 2341 2629
imp 1906 2630
imp 2044 2631
imp 1890 2632
all 2633
all 2634
all 2635
all 2636
all 2637
all 2638
all 2639
all 2640
= 357 986
imp 2642 89
all 2643
imp 2644 89
= 59 1234
imp 2646 89
all 2647
imp 2648 89
= 1 986
imp 1899 2650
imp 2649 2651
all 2652
imp 2653 89
imp 2645 2654
imp 2655 89
= 430 464
imp 2657 89
all 2658
imp 2659 89
= 169 1995
imp 2661 89
all 2662
imp 2663 89
imp 2664 2414
all 2665
all 2666
s 1234
* 2668 5
s 2669
= 401 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 112
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
imp 2683 89
imp 2667 2684
imp 2685 89
imp 2686 89
imp 372 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 2440
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
= 7 516
imp 2701 89
all 2702
imp 2703 89
v n14
* 5 2705
s 2706
+ 2707 1
= 2708 383
imp 2709 89
all 2710
imp 2711 89
+ 388 2706
= 127 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 307 2720
imp 947 2721
all 2722
all 2723
imp 2724 1024
imp 2725 89
imp 2726 89
imp 372 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
* 1995 5
+ 17 2736
* 1995 1
+ 51 2738
= 2737 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2735 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2704 2753
imp 644 2754
all 2755
* 986 1
= 2757 377
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
= 127 1123
= 2208 240
imp 2764 89
all 2765
imp 2766 89
* 2159 1
= 2768 240
imp 2769 89
all 2770
imp 2771 89
imp 2767 2772
imp 1277 2011
all 2774
all 2775
= 1965 1283
imp 2777 89
all 2778
imp 2779 89
+ 1288 1963
= 17 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 2788 89
imp 2776 2789
imp 2790 89
imp 2791 89
imp 372 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 1165 2011
all 2801
all 2802
= 1841 1170
imp 2804 89
all 2805
imp 2806 89
+ 1175 1839
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 2815 89
imp 2803 2816
imp 2817 89
imp 2818 89
imp 372 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
+ 1995 1
= 2828 51
imp 2829 89
all 2830
imp 2831 89
imp 2832 1218
= 240 0
imp 2834 1218
v n17
* 5 2836
s 2837
+ 2838 1
= 2839 383
imp 2840 89
all 2841
imp 2842 89
+ 388 2837
= 127 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
imp 307 2851
imp 1165 2852
all 2853
all 2854
imp 2855 1516
imp 2856 89
imp 2857 89
imp 372 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
= 64 377
imp 2867 89
imp 2866 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
= 357 1995
imp 2874 89
all 2875
imp 2876 89
imp 2834 89
= 2738 5
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2878 2883
imp 2877 2884
imp 2885 89
imp 2873 2886
imp 2887 89
imp 2888 89
imp 2835 2889
imp 2890 89
imp 2891 89
imp 2833 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2832 1564
imp 515 2852
all 2899
all 2900
imp 2901 551
imp 2902 89
imp 2903 89
imp 372 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 1810
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 1536 2883
imp 2877 2918
imp 2919 89
imp 2917 2920
imp 2921 89
imp 2922 89
imp 1808 2923
imp 2924 89
imp 2925 89
imp 2898 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 104
imp 2897 2932
all 2933
all 2934
imp 644 2935
imp 834 2936
imp 2827 2937
imp 2800 2938
imp 2773 2939
imp 2763 2940
imp 2762 2941
imp 2341 2942
imp 2756 2943
imp 2700 2944
imp 2660 2945
imp 2656 2946
imp 2044 2947
imp 1890 2948
= 357 1234
imp 2950 89
all 2951
imp 2952 89
= 59 1659
imp 2954 89
all 2955
imp 2956 89
= 1 1234
imp 1899 2958
imp 2957 2959
all 2960
imp 2961 89
imp 2953 2962
imp 2963 89
= 430 516
imp 2965 89
all 2966
imp 2967 89
= 169 2398
imp 2969 89
all 2970
imp 2971 89
imp 2972 2721
all 2973
all 2974
s 1659
* 2976 5
s 2977
= 401 2978
imp 2979 89
all 2980
imp 2981 89
* 1 2978
+ 2983 112
= 17 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2982 2989
imp 2990 89
imp 2991 89
imp 2975 2992
imp 2993 89
imp 2994 89
imp 372 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 2747
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
= 7 986
imp 3009 89
all 3010
imp 3011 89
v n15
* 5 3013
s 3014
+ 3015 1
= 3016 383
imp 3017 89
all 3018
imp 3019 89
+ 388 3014
= 127 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 307 3028
imp 947 3029
all 3030
all 3031
imp 3032 1024
imp 3033 89
imp 3034 89
imp 372 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
* 2398 5
+ 17 3044
* 2398 1
+ 51 3046
= 3045 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3043 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3012 3061
imp 644 3062
all 3063
= 2379 464
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
* 377 127
= 240 3070
= 1907 377
imp 3072 89
all 3073
imp 3074 89
* 1966 1
= 3076 377
imp 3077 89
all 3078
imp 3079 89
imp 3075 3080
imp 1920 2414
all 3082
all 3083
= 2468 1929
imp 3085 89
all 3086
imp 3087 89
+ 1934 2466
= 17 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
imp 3096 89
imp 3084 3097
imp 3098 89
imp 3099 89
imp 372 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 1277 2414
all 3109
all 3110
= 1841 1283
imp 3112 89
all 3113
imp 3114 89
+ 1288 1839
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 3123 89
imp 3111 3124
imp 3125 89
imp 3126 89
imp 372 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
+ 2398 1
= 3136 51
imp 3137 89
all 3138
imp 3139 89
imp 3140 1218
v n18
* 5 3142
s 3143
+ 3144 1
= 3145 383
imp 3146 89
all 3147
imp 3148 89
+ 388 3143
= 127 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 307 3157
imp 1165 3158
all 3159
all 3160
imp 3161 1516
imp 3162 89
imp 3163 89
imp 372 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 1735
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
= 357 2398
imp 3178 89
all 3179
imp 3180 89
= 3046 5
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 1701 3186
imp 3181 3187
imp 3188 89
imp 3177 3189
imp 3190 89
imp 3191 89
imp 1777 3192
imp 3193 89
imp 3194 89
imp 3141 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3140 1564
imp 515 3158
all 3202
all 3203
imp 3204 551
imp 3205 89
imp 3206 89
imp 372 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 1810
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 1536 3186
imp 3181 3221
imp 3222 89
imp 3220 3223
imp 3224 89
imp 3225 89
imp 1808 3226
imp 3227 89
imp 3228 89
imp 3201 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 104
imp 3200 3235
all 3236
all 3237
imp 644 3238
imp 640 3239
imp 3135 3240
imp 3108 3241
imp 3081 3242
imp 3071 3243
imp 3069 3244
imp 2660 3245
imp 3064 3246
imp 3008 3247
imp 2968 3248
imp 2964 3249
imp 2044 3250
imp 1890 3251
all 3252
= 59 1995
imp 3254 89
all 3255
imp 3256 89
= 1 1659
imp 1899 3258
imp 3257 3259
all 3260
imp 3261 89
imp 2562 3262
imp 3263 89
= 430 986
imp 3265 89
all 3266
imp 3267 89
= 169 2705
imp 3269 89
all 3270
imp 3271 89
imp 3272 3029
all 3273
all 3274
s 1995
* 3276 5
s 3277
= 401 3278
imp 3279 89
all 3280
imp 3281 89
* 1 3278
+ 3283 112
= 17 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3282 3289
imp 3290 89
imp 3291 89
imp 3275 3292
imp 3293 89
imp 3294 89
imp 372 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 3055
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
= 7 1234
imp 3309 89
all 3310
imp 3311 89
imp 947 2539
all 3313
all 3314
imp 3315 1024
imp 3316 89
imp 3317 89
imp 372 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
* 2705 5
+ 17 3327
* 2705 1
+ 51 3329
= 3328 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3326 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3312 3344
imp 644 3345
all 3346
= 2431 516
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
* 464 17
= 377 3353
= 2757 464
imp 3355 89
all 3356
imp 3357 89
* 986 516
* 3359 1
= 3360 464
imp 3361 89
all 3362
imp 3363 89
imp 3358 3364
imp 2345 2721
all 3366
all 3367
= 2468 2351
imp 3369 89
all 3370
imp 3371 89
+ 2356 2466
= 17 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 3380 89
imp 3368 3381
imp 3382 89
imp 3383 89
imp 372 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 515 2721
all 3393
all 3394
imp 3395 2505
imp 3396 89
imp 3397 89
imp 372 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
+ 2705 1
= 3407 51
imp 3408 89
all 3409
imp 3410 89
imp 3411 1218
v n19
* 5 3413
s 3414
+ 3415 1
= 3416 383
imp 3417 89
all 3418
imp 3419 89
+ 388 3414
= 127 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 307 3428
imp 1165 3429
all 3430
all 3431
imp 3432 1516
imp 3433 89
imp 3434 89
imp 372 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 1735
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
= 357 2705
imp 3449 89
all 3450
imp 3451 89
= 3329 5
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 1701 3457
imp 3452 3458
imp 3459 89
imp 3448 3460
imp 3461 89
imp 3462 89
imp 1777 3463
imp 3464 89
imp 3465 89
imp 3412 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3411 1564
imp 515 3429
all 3473
all 3474
imp 3475 551
imp 3476 89
imp 3477 89
imp 372 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 1810
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 1536 3457
imp 3452 3492
imp 3493 89
imp 3491 3494
imp 3495 89
imp 3496 89
imp 1808 3497
imp 3498 89
imp 3499 89
imp 3472 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 104
imp 3471 3506
all 3507
all 3508
imp 644 3509
imp 640 3510
imp 3406 3511
imp 3392 3512
imp 3365 3513
imp 3354 3514
imp 3352 3515
imp 2968 3516
imp 3347 3517
imp 3308 3518
imp 3268 3519
imp 3264 3520
imp 2044 3521
imp 1890 3522
all 3523
all 3524
= 59 2398
imp 3526 89
all 3527
imp 3528 89
= 1 1995
imp 1899 3530
imp 3529 3531
all 3532
imp 3533 89
imp 2877 3534
imp 3535 89
= 430 1234
imp 3537 89
all 3538
imp 3539 89
= 169 3013
imp 3541 89
all 3542
imp 3543 89
imp 3544 2539
all 3545
all 3546
s 2398
* 3548 5
s 3549
= 401 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 112
= 17 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3563 89
imp 3547 3564
imp 3565 89
imp 3566 89
imp 372 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 3338
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 7 1659
imp 3581 89
all 3582
imp 3583 89
imp 947 2852
all 3585
all 3586
imp 3587 1024
imp 3588 89
imp 3589 89
imp 372 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
* 3013 5
+ 17 3599
* 3013 1
+ 51 3601
= 3600 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3598 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3584 3616
imp 644 3617
all 3618
= 2738 986
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
* 516 17
= 112 3625
= 2379 127
imp 3627 89
all 3628
imp 3629 89
* 1955 1
= 3631 127
imp 3632 89
all 3633
imp 3634 89
imp 3630 3635
imp 1165 3029
all 3637
all 3638
imp 3639 2481
imp 3640 89
imp 3641 89
imp 372 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 515 3029
all 3651
all 3652
imp 3653 2505
imp 3654 89
imp 3655 89
imp 372 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
+ 3013 1
= 3665 51
imp 3666 89
all 3667
imp 3668 89
imp 3669 1218
v n20
* 5 3671
s 3672
+ 3673 1
= 3674 383
imp 3675 89
all 3676
imp 3677 89
+ 388 3672
= 127 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 307 3686
imp 1165 3687
all 3688
all 3689
imp 3690 1516
imp 3691 89
imp 3692 89
imp 372 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 1735
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
= 357 3013
imp 3707 89
all 3708
imp 3709 89
= 3601 5
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 1701 3715
imp 3710 3716
imp 3717 89
imp 3706 3718
imp 3719 89
imp 3720 89
imp 1777 3721
imp 3722 89
imp 3723 89
imp 3670 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3669 1564
imp 515 3687
all 3731
all 3732
imp 3733 551
imp 3734 89
imp 3735 89
imp 372 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 1810
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 1536 3715
imp 3710 3750
imp 3751 89
imp 3749 3752
imp 3753 89
imp 3754 89
imp 1808 3755
imp 3756 89
imp 3757 89
imp 3730 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 104
imp 3729 3764
all 3765
all 3766
imp 644 3767
imp 640 3768
imp 3664 3769
imp 3650 3770
imp 3636 3771
imp 3626 3772
imp 3624 3773
imp 3268 3774
imp 3619 3775
imp 3580 3776
imp 3540 3777
imp 3536 3778
imp 2044 3779
imp 1890 3780
all 3781
all 3782
all 3783
= 59 2705
imp 3785 89
all 3786
imp 3787 89
= 1 2398
imp 1899 3789
imp 3788 3790
all 3791
imp 3792 89
imp 3181 3793
imp 3794 89
= 430 1659
imp 3796 89
all 3797
imp 3798 89
= 169 2523
imp 3800 89
all 3801
imp 3802 89
imp 3803 2852
all 3804
all 3805
s 2705
* 3807 5
s 3808
= 401 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 112
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3806 3823
imp 3824 89
imp 3825 89
imp 372 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 3610
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
= 7 1995
imp 3840 89
all 3841
imp 3842 89
imp 947 3158
all 3844
all 3845
imp 3846 1024
imp 3847 89
imp 3848 89
imp 372 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
* 2523 5
+ 17 3858
* 2523 1
+ 51 3860
= 3859 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3857 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3843 3875
imp 644 3876
all 3877
= 3046 240
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
= 2431 127
imp 3884 89
all 3885
imp 3886 89
* 1659 240
* 3888 1
= 3889 127
imp 3890 89
all 3891
imp 3892 89
imp 3887 3893
imp 2542 2481
imp 3895 89
imp 3896 89
imp 372 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 2585 2505
imp 3906 89
imp 3907 89
imp 372 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
+ 2523 1
= 3917 51
imp 3918 89
all 3919
imp 3920 89
imp 3921 1218
v n21
* 5 3923
s 3924
+ 3925 1
= 3926 383
imp 3927 89
all 3928
imp 3929 89
+ 388 3924
= 127 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 307 3938
imp 1165 3939
all 3940
all 3941
imp 3942 1516
imp 3943 89
imp 3944 89
imp 372 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 1735
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
= 357 2523
imp 3959 89
all 3960
imp 3961 89
= 3860 5
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 1701 3967
imp 3962 3968
imp 3969 89
imp 3958 3970
imp 3971 89
imp 3972 89
imp 1777 3973
imp 3974 89
imp 3975 89
imp 3922 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3921 1564
imp 515 3939
all 3983
all 3984
imp 3985 551
imp 3986 89
imp 3987 89
imp 372 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 1810
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 1536 3967
imp 3962 4002
imp 4003 89
imp 4001 4004
imp 4005 89
imp 4006 89
imp 1808 4007
imp 4008 89
imp 4009 89
imp 3982 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 104
imp 3981 4016
all 4017
all 4018
imp 644 4019
imp 640 4020
imp 3916 4021
imp 3905 4022
imp 3894 4023
imp 2454 4024
imp 3883 4025
imp 2453 4026
imp 3878 4027
imp 3839 4028
imp 3799 4029
imp 3795 4030
imp 2044 4031
imp 1890 4032
all 4033
all 4034
all 4035
all 4036
= 59 3013
imp 4038 89
all 4039
imp 4040 89
= 1 2705
imp 1899 4042
imp 4041 4043
all 4044
imp 4045 89
imp 3452 4046
imp 4047 89
imp 2345 3158
all 4049
all 4050
imp 4051 2365
imp 4052 89
imp 4053 89
imp 372 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 3869
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 947 3429
all 4068
all 4069
imp 4070 1024
imp 4071 89
imp 4072 89
imp 372 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
* 2836 5
+ 17 4082
* 2836 1
+ 51 4084
= 4083 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4081 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 2397 4099
imp 644 4100
all 4101
= 3329 240
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 2855 2481
imp 4108 89
imp 4109 89
imp 372 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 2901 2505
imp 4119 89
imp 4120 89
imp 372 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
+ 2836 1
= 4130 51
imp 4131 89
all 4132
imp 4133 89
imp 4134 1218
v n22
* 5 4136
s 4137
+ 4138 1
= 4139 383
imp 4140 89
all 4141
imp 4142 89
+ 388 4137
= 127 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
imp 307 4151
imp 1165 4152
all 4153
all 4154
imp 4155 1516
imp 4156 89
imp 4157 89
imp 372 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 1735
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
= 357 2836
imp 4172 89
all 4173
imp 4174 89
= 4084 5
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 1701 4180
imp 4175 4181
imp 4182 89
imp 4171 4183
imp 4184 89
imp 4185 89
imp 1777 4186
imp 4187 89
imp 4188 89
imp 4135 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4134 1564
imp 515 4152
all 4196
all 4197
imp 4198 551
imp 4199 89
imp 4200 89
imp 372 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 1810
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 1536 4180
imp 4175 4215
imp 4216 89
imp 4214 4217
imp 4218 89
imp 4219 89
imp 1808 4220
imp 4221 89
imp 4222 89
imp 4195 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 104
imp 4194 4229
all 4230
all 4231
imp 644 4232
imp 640 4233
imp 4129 4234
imp 4118 4235
imp 2465 4236
imp 2454 4237
imp 4107 4238
imp 2453 4239
imp 4102 4240
imp 4067 4241
imp 2341 4242
imp 4048 4243
imp 2044 4244
imp 1890 4245
all 4246
all 4247
all 4248
all 4249
all 4250
= 59 2523
imp 4252 89
all 4253
imp 4254 89
= 1 3013
imp 1899 4256
imp 4255 4257
all 4258
imp 4259 89
imp 3710 4260
imp 4261 89
imp 2376 4093
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
* 3142 5
+ 17 4268
* 3142 1
+ 51 4270
= 4269 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 2428 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 2397 4285
imp 644 4286
all 4287
= 3601 240
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
+ 3142 1
= 4294 51
imp 4295 89
all 4296
imp 4297 89
imp 4298 1218
v n23
* 5 4300
s 4301
+ 4302 1
= 4303 383
imp 4304 89
all 4305
imp 4306 89
+ 388 4301
= 127 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
imp 307 4315
imp 1165 4316
all 4317
all 4318
imp 4319 1516
imp 4320 89
imp 4321 89
imp 372 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 1735
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
= 357 3142
imp 4336 89
all 4337
imp 4338 89
= 4270 5
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 1701 4344
imp 4339 4345
imp 4346 89
imp 4335 4347
imp 4348 89
imp 4349 89
imp 1777 4350
imp 4351 89
imp 4352 89
imp 4299 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4298 1564
imp 515 4316
all 4360
all 4361
imp 4362 551
imp 4363 89
imp 4364 89
imp 372 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 1810
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 1536 4344
imp 4339 4379
imp 4380 89
imp 4378 4381
imp 4382 89
imp 4383 89
imp 1808 4384
imp 4385 89
imp 4386 89
imp 4359 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 104
imp 4358 4393
all 4394
all 4395
imp 644 4396
imp 640 4397
imp 2516 4398
imp 2492 4399
imp 2465 4400
imp 2454 4401
imp 4293 4402
imp 2453 4403
imp 4288 4404
imp 4267 4405
imp 2341 4406
imp 4262 4407
imp 2044 4408
imp 1890 4409
all 4410
all 4411
all 4412
all 4413
all 4414
all 4415
hyp
spec 2640 464 4417
spec 4416 377 4418
spec 4251 240 4419
spec 4037 127 4420
spec 3784 112 4421
spec 3525 17 4422
spec 3253 5 4423
spec 2949 1 4424
mp 1890 4425 4417
mp 2044 4426 4417
gen 4427
gen 4428
gen 4429
gen 4430
gen 4431
gen 4432
gen 4433
gen 4434
intro 4435
intro 4436
intro 4437
= 1907 5
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
= 1907 17
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
= 2757 112
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
= 2757 5
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4458 2935
imp 4453 4459
= 2379 17
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
= 2379 5
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4470 3238
imp 4465 4471
all 4472
spec 1837 464 4417
spec 4473 5 4474
spec 4460 1 4475
imp 2803 1516
imp 4477 89
imp 4478 89
imp 372 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 2388
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4442 4492
imp 4492 4442
imp 4494 89
imp 4493 4495
imp 3111 1297
imp 4497 89
imp 4498 89
imp 372 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 2440
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4457 4512
imp 4512 4457
imp 4514 89
imp 4513 4515
imp 4516 89
imp 2827 4517
imp 2044 4518
imp 1890 4519
imp 2417 1854
imp 4521 89
imp 4522 89
imp 372 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 3395 551
imp 4532 89
imp 4533 89
imp 372 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 2747
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4469 4547
imp 4547 4469
imp 4549 89
imp 4548 4550
imp 4551 89
imp 4531 4552
imp 2044 4553
imp 1890 4554
all 4555
imp 562 3055
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 2566 4561
imp 4561 2566
imp 4563 89
imp 4562 4564
imp 4565 89
imp 1865 4566
imp 2044 4567
imp 1890 4568
all 4569
all 4570
spec 2049 464 4417
spec 4571 377 4572
spec 4556 17 4573
spec 4520 1 4574
mp 1890 4575 4417
mp 2044 4576 4417
mp 2516 4577 4417
mp 4494 4417 4417
intro 4579
intro 4580
mp 4496 4578 4581
intro 4582
dne 4583
imp 2458 1705
imp 1705 2458
imp 4586 89
imp 4585 4587
= 127 1268
= 2208 5
imp 4590 89
all 4591
imp 4592 89
imp 2767 4593
imp 4593 2767
imp 4595 89
imp 4594 4596
imp 4597 89
imp 2773 4598
imp 4589 4599
imp 2341 4600
= 5 1417
= 3076 17
imp 4603 89
all 4604
imp 4605 89
imp 4447 4606
imp 4447 4442
imp 4442 4447
imp 4609 89
imp 4608 4610
imp 4611 89
imp 4607 4612
imp 4602 4613
imp 2660 4614
all 4615
= 5 2208
* 112 516
* 4618 1
= 4619 17
imp 4620 89
all 4621
imp 4622 89
imp 657 4623
imp 4624 2063
imp 4617 4625
imp 2968 4626
all 4627
all 4628
spec 2069 127 4417
spec 4629 240 4630
spec 4616 112 4631
spec 4601 17 4632
mp 2453 4633 4417
mp 2454 4634 4417
mp 2465 4635 4417
mp 4585 4417 4417
intro 4637
intro 4638
mp 4588 4636 4639
intro 4640
dne 4641
imp 2776 1297
imp 4643 89
imp 4644 89
imp 372 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 2388
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 2445 4593
imp 2756 4659
imp 2700 4660
imp 2660 4661
imp 779 3061
imp 644 4663
all 4664
imp 2752 1075
imp 4665 4666
imp 4547 4667
imp 640 4668
all 4669
imp 1114 3338
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 779 4676
imp 644 4677
all 4678
imp 2126 3055
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 1075
imp 4679 4685
imp 4561 4686
imp 640 4687
all 4688
all 4689
spec 2233 464 4417
spec 4690 377 4691
spec 4670 240 4692
spec 4662 112 4693
mp 2341 4694 4417
mp 2393 4695 4417
mp 2449 4696 4417
imp 4447 4658
imp 4658 4447
imp 4699 89
imp 4698 4700
imp 2776 3124
imp 4702 89
imp 4703 89
imp 372 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
= 401 1929
imp 4713 89
all 4714
imp 4715 89
+ 1934 112
= 17 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4716 4722
imp 4723 89
imp 4724 89
imp 3084 4725
imp 4726 89
imp 4727 89
imp 372 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 2440
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4457 4741
imp 4741 4457
imp 4743 89
imp 4742 4744
imp 4745 89
imp 4712 4746
imp 2044 4747
imp 1890 4748
spec 4556 112 4573
spec 4749 5 4750
mp 1890 4751 4417
mp 2044 4752 4417
mp 2492 4753 4417
mp 4698 4417 4417
intro 4755
intro 4756
mp 4701 4754 4757
intro 4758
dne 4759
mp 4447 4760 4417
mp 4658 4697 4761
mp 2458 4642 4762
* 2398 377
= 169 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 2721
all 4769
all 4770
* 1659 127
s 4772
* 4773 5
s 4774
= 401 4775
imp 4776 89
all 4777
imp 4778 89
* 1 4775
+ 4780 112
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4779 4786
imp 4787 89
imp 4788 89
imp 4771 4789
imp 4790 89
imp 4791 89
imp 372 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 2747
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 2163 3029
all 4806
all 4807
imp 4808 2184
imp 4809 89
imp 4810 89
imp 372 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 3055
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
all 4824
imp 2752 4825
imp 1035 3055
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 2195 3338
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
all 4836
imp 4831 4837
all 4838
spec 2204 516 4417
spec 4839 464 4840
spec 4826 377 4841
mp 2700 4842 4417
spec 4805 1 4843
subst 2752 1417 112 4417 4844
mp 4512 4417 4845
intro 4846
gen 4847
mp 1704 4763 4848
intro 4849
dne 4850
mp 4492 4584 4851
mp 4442 4417 4852
intro 4853
mp 4448 4476 4854
mp 4443 4855 4417
mp 2619 4417 4856
intro 4857
imp 2735 2317
all 4859
all 4860
imp 728 772
imp 772 728
imp 4863 89
imp 4862 4864
imp 4865 89
imp 3043 4866
all 4867
all 4868
imp 4869 2935
imp 644 4870
imp 834 4871
imp 2656 4872
imp 3326 2317
all 4874
all 4875
imp 4876 3238
imp 644 4877
imp 640 4878
imp 2964 4879
all 4880
spec 2326 464 4417
spec 4881 5 4882
spec 4873 1 4883
mp 1906 4884 4417
mp 640 4885 4417
mp 644 4886 4417
* 986 1659
= 169 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 2414
all 4893
all 4894
* 464 986
s 4896
* 4897 5
s 4898
= 1926 4899
imp 4900 89
all 4901
imp 4902 89
* 1 4899
+ 4904 1924
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
imp 4912 89
imp 4895 4913
imp 4914 89
imp 4915 89
imp 372 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 3111 2789
imp 4925 89
imp 4926 89
imp 372 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
= 2379 112
imp 4936 89
all 4937
imp 4938 89
imp 1920 2721
all 4940
all 4941
imp 4942 1943
imp 4943 89
imp 4944 89
imp 372 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
* 1234 1995
= 169 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 2721
all 4959
all 4960
+ 464 51
s 4962
+ 4963 1
* 516 1234
s 4965
* 4966 5
s 4967
= 4964 4968
imp 4969 89
all 4970
imp 4971 89
* 1 4968
+ 4973 4962
= 17 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4972 4979
imp 4980 89
imp 4981 89
imp 4961 4982
imp 4983 89
imp 4984 89
imp 372 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 3653 551
imp 4994 89
imp 4995 89
imp 372 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 728 838
imp 838 728
imp 5006 89
imp 5005 5007
imp 5008 89
imp 5004 5009
imp 4993 5010
imp 4953 5011
imp 3352 5012
imp 3887 5013
imp 3264 5014
imp 2044 5015
imp 1890 5016
= 2738 240
imp 5018 89
all 5019
imp 5020 89
imp 2345 3029
all 5022
all 5023
= 4964 2351
imp 5025 89
all 5026
imp 5027 89
+ 2356 4962
= 17 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
imp 5036 89
imp 5024 5037
imp 5038 89
imp 5039 89
imp 372 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
* 1659 2398
= 169 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 3029
all 5054
all 5055
+ 516 51
s 5057
+ 5058 1
s 4888
* 5060 5
s 5061
= 5059 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 5057
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
imp 5075 89
imp 5056 5076
imp 5077 89
imp 5078 89
imp 372 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
= 59 377
imp 5088 89
all 5089
imp 5090 89
imp 5091 728
imp 728 5091
imp 5093 89
imp 5092 5094
imp 5095 89
imp 3326 5096
imp 5087 5097
imp 5048 5098
imp 3624 5099
imp 5021 5100
imp 3536 5101
imp 2044 5102
imp 1890 5103
all 5104
= 3046 377
imp 5106 89
all 5107
imp 5108 89
= 3046 1234
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 2664 2539
all 5115
all 5116
= 5059 2670
imp 5118 89
all 5119
imp 5120 89
+ 2675 5057
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 5129 89
imp 5117 5130
imp 5131 89
imp 5132 89
imp 372 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
* 1995 2705
= 169 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 2539
all 5147
all 5148
s 4954
* 5150 5
s 5151
= 1965 5152
imp 5153 89
all 5154
imp 5155 89
* 1 5152
+ 5157 1963
= 17 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5156 5163
imp 5164 89
imp 5165 89
imp 5149 5166
imp 5167 89
imp 5168 89
imp 372 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 772 5091
imp 5091 772
imp 5179 89
imp 5178 5180
imp 5181 89
imp 3598 5182
imp 5177 5183
imp 5141 5184
imp 5114 5185
imp 5109 5186
imp 3795 5187
imp 2044 5188
imp 1890 5189
all 5190
all 5191
= 3329 127
imp 5193 89
all 5194
imp 5195 89
= 3329 1659
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 2972 2852
all 5202
all 5203
= 1926 2978
imp 5205 89
all 5206
imp 5207 89
+ 2983 1924
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5208 5214
imp 5215 89
imp 5216 89
imp 5204 5217
imp 5218 89
imp 5219 89
imp 372 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
* 2398 3013
= 169 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 2852
all 5234
all 5235
s 5049
* 5237 5
s 5238
= 1965 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 1963
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 89
imp 5236 5253
imp 5254 89
imp 5255 89
imp 372 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 3857 2030
imp 5264 5265
imp 5228 5266
imp 5201 5267
imp 5196 5268
imp 4048 5269
imp 2044 5270
imp 1890 5271
all 5272
all 5273
all 5274
= 3601 127
imp 5276 89
all 5277
imp 5278 89
imp 3272 3158
all 5280
all 5281
= 1926 3278
imp 5283 89
all 5284
imp 5285 89
+ 3283 1924
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 5282 5295
imp 5296 89
imp 5297 89
imp 372 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
* 2705 986
= 169 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 3158
all 5312
all 5313
* 1995 464
s 5315
* 5316 5
s 5317
= 1965 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 1963
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
imp 5331 89
imp 5314 5332
imp 5333 89
imp 5334 89
imp 372 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 4081 2030
imp 5343 5344
imp 5306 5345
imp 4293 5346
imp 5279 5347
imp 4262 5348
imp 2044 5349
imp 1890 5350
all 5351
all 5352
all 5353
all 5354
= 59 2836
imp 5356 89
all 5357
imp 5358 89
= 1 2523
imp 1899 5360
imp 5359 5361
all 5362
imp 5363 89
imp 3962 5364
imp 5365 89
= 3860 127
imp 5367 89
all 5368
imp 5369 89
= 3860 240
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 1920 3429
all 5376
all 5377
imp 5378 1943
imp 5379 89
imp 5380 89
imp 372 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 1959 3429
all 5390
all 5391
imp 5392 1983
imp 5393 89
imp 5394 89
imp 372 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 947 3687
all 5404
all 5405
imp 5406 1024
imp 5407 89
imp 5408 89
imp 372 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 2030
imp 5403 5418
imp 5389 5419
imp 5375 5420
imp 5370 5421
imp 5366 5422
imp 2044 5423
imp 1890 5424
all 5425
all 5426
all 5427
all 5428
all 5429
= 59 3142
imp 5431 89
all 5432
imp 5433 89
= 1 2836
imp 1899 5435
imp 5434 5436
all 5437
imp 5438 89
imp 4175 5439
imp 5440 89
= 4084 127
imp 5442 89
all 5443
imp 5444 89
= 4084 240
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 947 3939
all 5451
all 5452
imp 5453 1024
imp 5454 89
imp 5455 89
imp 372 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 2030
imp 1994 5465
imp 1954 5466
imp 5450 5467
imp 5445 5468
imp 5441 5469
imp 2044 5470
imp 1890 5471
all 5472
all 5473
all 5474
all 5475
all 5476
all 5477
spec 2336 986 4417
spec 5478 516 5479
spec 5430 127 5480
spec 5355 377 5481
spec 5275 17 5482
spec 5192 112 5483
spec 5105 5 5484
spec 5017 1 5485
mp 1890 5486 4417
mp 2044 5487 4417
mp 2964 5488 4417
mp 4939 5489 4417
mp 3069 5490 4417
mp 4935 5491 4417
imp 852 2721
all 5493
all 5494
* 261 5
s 5496
= 4964 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 4962
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
imp 5510 89
imp 5495 5511
imp 5512 89
imp 5513 89
imp 372 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
* 127 377
= 377 1
* 1 464
= 2208 5525
spec 66 377 4417
spec 5526 127 5527
subst 5524 3070 5523 5528 4417
subst 5522 240 5523 5529 4417
mp 4924 5492 5530
mp 2735 5531 4417
intro 5532
gen 5533
gen 5534
mp 4861 4887 5535
mp 2619 4417 5536
intro 5537
mp 4443 4858 5538
intro 5539
dne 5540
intro 5541
intro 5542
intro 5543
intro 5544
intro 5545
intro 5546
intro 5547
intro 5548
intro 5549
intro 5550
intro 5551
intro 5552
intro 5553
intro 5554
gen 5555
gen 5556
gen 5557
gen 5558
gen 5559
gen 5560
gen 5561
gen 5562
mp 2641 4438 5563
intro 5564
= 2757 240
imp 5566 89
all 5567
imp 5568 89
imp 2348 5037
imp 5570 89
imp 5571 89
imp 372 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
* 1659 1234
= 169 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 2011
all 5586
all 5587
s 3359
* 5589 5
s 5590
= 1926 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 1924
= 17 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
imp 5604 89
imp 5588 5605
imp 5606 89
imp 5607 89
imp 372 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 515 2414
all 5617
all 5618
imp 5619 551
imp 5620 89
imp 5621 89
imp 372 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5005 89
imp 5006 5631
imp 5632 89
imp 5630 5633
imp 5616 5634
imp 5580 5635
imp 2762 5636
imp 5569 5637
imp 2656 5638
= 2379 377
imp 5640 89
all 5641
imp 5642 89
imp 2667 5130
imp 5644 89
imp 5645 89
imp 372 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
* 1995 1659
= 169 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 2414
all 5660
all 5661
s 1955
* 5663 5
s 5664
= 4964 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 4962
= 17 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 89
imp 5662 5679
imp 5680 89
imp 5681 89
imp 372 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5092 89
imp 5093 5691
imp 5692 89
imp 2735 5693
imp 5690 5694
imp 5654 5695
imp 3069 5696
imp 5643 5697
imp 2964 5698
all 5699
= 2431 464
imp 5701 89
all 5702
imp 5703 89
+ 986 51
s 5705
+ 5706 1
= 5707 2978
imp 5708 89
all 5709
imp 5710 89
+ 2983 5705
= 17 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
imp 5719 89
imp 2975 5720
imp 5721 89
imp 5722 89
imp 372 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
* 2398 1995
= 169 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 2721
all 5737
all 5738
s 5581
* 5740 5
s 5741
= 1965 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 1963
= 17 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
imp 5755 89
imp 5739 5756
imp 5757 89
imp 5758 89
imp 372 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
= 59 464
imp 5768 89
all 5769
imp 5770 89
imp 772 5771
imp 5771 772
imp 5773 89
imp 5772 5774
imp 5775 89
imp 3043 5776
imp 5767 5777
imp 5731 5778
imp 3352 5779
imp 5704 5780
imp 3264 5781
all 5782
all 5783
= 2738 127
imp 5785 89
all 5786
imp 5787 89
imp 3275 5295
imp 5789 89
imp 5790 89
imp 372 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
* 2705 2398
= 169 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 3029
all 5805
all 5806
s 5655
* 5808 5
s 5809
= 1965 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 1963
= 17 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5823 89
imp 5807 5824
imp 5825 89
imp 5826 89
imp 372 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 3326 2030
imp 5835 5836
imp 5799 5837
imp 3624 5838
imp 5788 5839
imp 3536 5840
all 5841
all 5842
all 5843
= 3046 127
imp 5845 89
all 5846
imp 5847 89
= 1926 3550
imp 5849 89
all 5850
imp 5851 89
+ 3555 1924
= 17 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5852 5858
imp 5859 89
imp 5860 89
imp 3547 5861
imp 5862 89
imp 5863 89
imp 372 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
* 3013 986
= 169 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 2539
all 5878
all 5879
* 2398 464
s 5881
* 5882 5
s 5883
= 1965 5884
imp 5885 89
all 5886
imp 5887 89
* 1 5884
+ 5889 1963
= 17 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5888 5895
imp 5896 89
imp 5897 89
imp 5880 5898
imp 5899 89
imp 5900 89
imp 372 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 3598 2030
imp 5909 5910
imp 5872 5911
imp 3883 5912
imp 5848 5913
imp 3795 5914
all 5915
all 5916
all 5917
all 5918
imp 1920 2852
all 5920
all 5921
imp 5922 1943
imp 5923 89
imp 5924 89
imp 372 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 1959 2852
all 5934
all 5935
imp 5936 1983
imp 5937 89
imp 5938 89
imp 372 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 5265
imp 5933 5948
imp 4107 5949
imp 5196 5950
imp 4048 5951
all 5952
all 5953
all 5954
all 5955
all 5956
imp 1994 5344
imp 1954 5958
imp 4293 5959
imp 5279 5960
imp 4262 5961
all 5962
all 5963
all 5964
all 5965
all 5966
all 5967
spec 2043 464 4417
spec 5968 377 5969
spec 5957 240 5970
spec 5919 127 5971
spec 5844 112 5972
spec 5784 17 5973
spec 5700 5 5974
spec 5639 1 5975
intro 5976
intro 5977
gen 5978
gen 5979
gen 5980
gen 5981
gen 5982
gen 5983
gen 5984
gen 5985
mp 2337 5565 5986
intro 5987
= 17 1
imp 679 5989
imp 121 5990
spec 214 5 4417
spec 5991 1 5992
+ 464 1
= 5994 51
imp 5995 89
all 5996
imp 5997 89
imp 5998 1564
imp 515 2011
all 6000
all 6001
imp 6002 551
imp 6003 89
imp 6004 89
imp 372 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 1735
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
= 357 464
imp 6019 89
all 6020
imp 6021 89
imp 4593 89
imp 1701 6023
imp 6022 6024
imp 6025 89
imp 6018 6026
imp 6027 89
imp 6028 89
imp 1719 6029
imp 6030 89
imp 6031 89
imp 5999 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 121
imp 1264 838
all 6039
all 6038
imp 6040 6041
imp 6041 6040
imp 6043 89
imp 6042 6044
= 1 240
imp 1899 6046
imp 5091 6047
all 6048
imp 6049 89
imp 1233 6050
imp 6051 89
= 1 377
imp 1899 6053
imp 5771 6054
all 6055
imp 6056 89
imp 1700 6057
imp 6058 89
imp 947 1675
all 6060
all 6061
imp 6062 1024
imp 6063 89
imp 6064 89
imp 372 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 728
all 6074
+ 516 1
= 6076 51
imp 6077 89
all 6078
imp 6079 89
imp 6080 1564
imp 2834 1564
imp 5630 2868
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 2878 4443
imp 1894 6088
imp 6089 89
imp 6087 6090
imp 6091 89
imp 6092 89
imp 6082 6093
imp 6094 89
imp 6095 89
imp 6081 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 108
all 6102
imp 6075 6103
imp 6103 6075
imp 6105 89
imp 6104 6106
imp 6107 89
imp 1536 6108
imp 6059 6109
= 59 516
imp 6111 89
all 6112
imp 6113 89
= 1 464
imp 1899 6115
imp 6114 6116
all 6117
imp 6118 89
imp 6022 6119
imp 6120 89
imp 2025 772
all 6122
+ 986 1
= 6124 51
imp 6125 89
all 6126
imp 6127 89
imp 6128 1564
imp 4542 1810
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 1536 4458
imp 2645 6135
imp 6136 89
imp 6134 6137
imp 6138 89
imp 6139 89
imp 1808 6140
imp 6141 89
imp 6142 89
imp 6129 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 108
all 6149
imp 6123 6150
imp 6150 6123
imp 6152 89
imp 6151 6153
imp 6154 89
imp 2281 6155
imp 6121 6156
all 6157
spec 2313 127 4417
spec 6158 17 6159
spec 6110 5 6160
mp 6052 6161 4417
= 0 17
= 0 1
imp 6164 89
imp 644 6165
spec 189 0 4417
spec 6166 17 6167
mp 834 6168 4417
refl 17
law 6170
subst 2274 17 0 4417 6171
mp 6163 6169 6172
intro 6173
mp 1219 6162 6174
mp 6042 4417 4417
intro 6176
intro 6177
mp 6045 6175 6178
intro 6179
dne 6180
imp 1791 5096
imp 5771 5091
imp 5091 5771
imp 6184 89
imp 6183 6185
imp 6186 89
imp 2025 6187
all 6188
spec 6189 17 4417
spec 6182 1 6190
mp 1264 6191 4417
mp 5005 4417 4417
intro 6193
intro 6194
mp 5008 6192 6195
intro 6196
dne 6197
imp 1791 5091
imp 5998 1499
imp 2834 1499
imp 4653 2868
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 2878 6023
imp 6022 6207
imp 6208 89
imp 6206 6209
imp 6210 89
imp 6211 89
imp 6201 6212
imp 6213 89
imp 6214 89
imp 6200 6215
imp 6216 89
imp 6217 89
all 6218
imp 4653 5771
all 6220
imp 6080 1657
= 377 0
imp 6223 1657
= 64 464
imp 6225 89
imp 4736 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6223 89
imp 6232 4443
imp 1894 6233
imp 6234 89
imp 6231 6235
imp 6236 89
imp 6237 89
imp 6224 6238
imp 6239 89
imp 6240 89
imp 6222 6241
imp 6242 89
imp 4736 6114
all 6244
imp 6243 6245
= 464 0
imp 6247 1564
= 64 516
imp 6249 89
imp 4542 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6247 89
imp 6256 4458
imp 2645 6257
imp 6258 89
imp 6255 6259
imp 6260 89
imp 6261 89
imp 6248 6262
imp 6263 89
imp 6264 89
imp 6129 6265
imp 6266 89
imp 4542 1898
all 6268
imp 6267 6269
all 6270
+ 1234 1
= 6272 51
imp 6273 89
all 6274
imp 6275 89
imp 6276 1564
imp 5004 1567
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 1219 4470
imp 2953 6283
imp 6284 89
imp 6282 6285
imp 6286 89
imp 6287 89
imp 1566 6288
imp 6289 89
imp 6290 89
imp 6277 6291
imp 6292 89
imp 5004 838
all 6294
imp 6293 6295
all 6296
all 6297
spec 1609 377 4417
spec 6298 240 6299
spec 6271 112 6300
spec 6246 1 6301
mp 6217 6302 4417
mp 6221 4417 6303
intro 6304
gen 6305
mp 6219 4417 6306
intro 6307
dne 6308
spec 6199 1 6309
mp 1264 6310 4417
mp 728 6198 6311
intro 6312
gen 6313
mp 6040 6181 6314
spec 6038 1 6315
mp 1829 6316 4417
mp 108 5993 6317
imp 6013 2868
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 6209
imp 6324 89
imp 6325 89
imp 6082 6326
imp 6327 89
imp 6328 89
imp 5999 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 108
imp 947 1250
all 6336
all 6337
imp 6338 1024
imp 6339 89
imp 6340 89
imp 372 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 728
all 6350
all 6335
imp 6351 6352
imp 6352 6351
imp 6354 89
imp 6353 6355
imp 6073 5091
all 6357
imp 6223 1564
imp 5630 6226
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 6235
imp 6365 89
imp 6366 89
imp 6359 6367
imp 6368 89
imp 6369 89
imp 6081 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 108
all 6376
imp 6358 6377
imp 6377 6358
imp 6379 89
imp 6378 6380
imp 6381 89
imp 1701 6382
imp 6059 6383
spec 6158 112 6159
spec 6384 1 6385
mp 6052 6386 4417
= 0 112
spec 6166 112 6167
mp 720 6389 4417
= 1 127
refl 112
law 6392
subst 6391 112 0 4417 6393
mp 6388 6390 6394
intro 6395
mp 1536 6387 6396
mp 6353 4417 4417
intro 6398
intro 6399
mp 6356 6397 6400
intro 6401
dne 6402
imp 1733 5096
spec 6189 5 4417
spec 6404 1 6405
mp 6349 6406 4417
mp 5006 4417 4417
intro 6408
intro 6409
mp 5008 6407 6410
intro 6411
dne 6412
imp 1733 728
imp 5998 1218
imp 4487 1735
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 6026
imp 6421 89
imp 6422 89
imp 1777 6423
imp 6424 89
imp 6425 89
imp 6415 6426
imp 6427 89
imp 6428 89
all 6429
imp 4487 5091
all 6431
imp 6080 1499
imp 4507 2868
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 6090
imp 6439 89
imp 6440 89
imp 6201 6441
imp 6442 89
imp 6443 89
imp 6433 6444
imp 6445 89
imp 4507 5771
all 6447
imp 6446 6448
imp 4542 6226
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6232 4458
imp 2645 6455
imp 6456 89
imp 6454 6457
imp 6458 89
imp 6459 89
imp 6359 6460
imp 6461 89
imp 6462 89
imp 6129 6463
imp 6464 89
imp 4542 6114
all 6466
imp 6465 6467
all 6468
spec 6298 127 6299
spec 6469 17 6470
spec 6449 1 6471
mp 6428 6472 4417
mp 6432 4417 6473
intro 6474
gen 6475
mp 6430 4417 6476
intro 6477
dne 6478
spec 6414 1 6479
mp 6349 6480 4417
mp 838 6413 6481
intro 6482
gen 6483
mp 6351 6403 6484
spec 6335 5 6485
mp 1807 6486 4417
mp 204 6318 6487
intro 6488
intro 6489
gen 6490
gen 6491
intro 6492
intro 6493
intro 6494
intro 6495
gen 6496
gen 6497
gen 6498
mp 2327 5988 6499
intro 6500
imp 1209 683
all 6502
imp 1733 1567
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 1219 1745
imp 1700 6509
imp 6510 89
imp 6508 6511
imp 6512 89
imp 6513 89
imp 1566 6514
imp 6515 89
imp 6516 89
imp 1718 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 121
all 6523
imp 6503 6524
imp 6524 6503
imp 6526 89
imp 6525 6527
imp 6528 89
imp 192 6529
imp 1576 6530
imp 1264 683
all 6532
imp 6013 1567
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 1219 6023
imp 6022 6539
imp 6540 89
imp 6538 6541
imp 6542 89
imp 6543 89
imp 1566 6544
imp 6545 89
imp 6546 89
imp 5999 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 121
all 6553
imp 6533 6554
imp 6554 6533
imp 6556 89
imp 6555 6557
imp 6558 89
imp 192 6559
imp 1233 6560
all 6561
spec 2272 17 4417
spec 6562 1 6563
spec 6531 5 6564
mp 1628 4417 4417
intro 6566
intro 6567
mp 2279 4417 6568
intro 6569
dne 6570
mp 1628 6565 6571
mp 2281 6572 4417
intro 6573
intro 6574
gen 6575
gen 6576
gen 6577
mp 2314 6501 6578
intro 6579
imp 1791 1809
all 6581
imp 1923 4725
imp 6583 89
imp 6584 89
imp 372 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 728
all 6594
= 1493 112
imp 6596 89
all 6597
imp 6598 89
imp 6595 6599
imp 6599 6595
imp 6601 89
imp 6600 6602
imp 6603 89
imp 1745 6604
imp 6582 6605
imp 1536 6606
imp 1700 6607
imp 6013 1734
all 6609
imp 2376 5091
all 6611
= 1651 17
imp 6613 89
all 6614
imp 6615 89
imp 6612 6616
imp 6616 6612
imp 6618 89
imp 6617 6619
imp 6620 89
imp 6023 6621
imp 6610 6622
imp 1701 6623
imp 6022 6624
all 6625
imp 5630 1265
all 6627
imp 2695 838
all 6629
= 5994 17
imp 6631 89
all 6632
imp 6633 89
imp 6630 6634
imp 6634 6630
imp 6636 89
imp 6635 6637
imp 6638 89
imp 4443 6639
imp 6628 6640
imp 1219 6641
imp 1894 6642
all 6643
all 6644
imp 4542 1265
all 6646
imp 1277 2721
all 6648
all 6649
imp 6650 1297
imp 6651 89
imp 6652 89
imp 372 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 838
all 6662
imp 6663 1314
imp 1314 6663
imp 6665 89
imp 6664 6666
imp 6667 89
imp 4458 6668
imp 6647 6669
imp 1219 6670
imp 2645 6671
all 6672
all 6673
all 6674
spec 1327 127 4417
spec 6675 112 6676
spec 6645 17 6677
spec 6626 5 6678
spec 6608 1 6679
mp 1233 6680 4417
mp 1219 6681 4417
imp 1791 1810
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 1818
imp 6688 89
imp 6689 89
imp 1500 6690
imp 6691 89
imp 6692 89
imp 1776 6693
imp 6694 89
imp 6695 6582
imp 6034 6610
all 6697
imp 5630 1567
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 1219 4443
imp 1894 6704
imp 6705 89
imp 6703 6706
imp 6707 89
imp 6708 89
imp 1566 6709
imp 6710 89
imp 6711 89
imp 6081 6712
imp 6713 89
imp 6714 6628
all 6715
all 6716
spec 1597 127 4417
spec 6717 17 6718
spec 6698 5 6719
spec 6696 1 6720
mp 2258 6721 4417
mp 1267 6682 6722
imp 6695 1817
imp 6034 6025
all 6725
imp 6714 6705
all 6727
all 6728
spec 1602 127 4417
spec 6729 17 6730
spec 6726 5 6731
spec 6724 1 6732
mp 2258 6733 4417
mp 1233 6734 4417
mp 1219 6735 4417
mp 1273 6723 6736
mp 1315 4417 4417
intro 6738
intro 6739
mp 1318 6737 6740
intro 6741
dne 6742
mp 1310 6743 4417
mp 1314 4417 6744
intro 6745
gen 6746
mp 2260 4417 6747
intro 6748
dne 6749
intro 6750
gen 6751
intro 6752
mp 2264 4417 6753
imp 2261 89
all 6755
imp 6522 89
all 6757
imp 6758 89
spec 2238 17 4417
spec 6759 1 6760
imp 1168 1516
imp 6762 89
imp 6763 89
imp 372 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 772
all 6773
mp 1316 4417 4417
intro 6775
intro 6776
mp 1318 6737 6777
intro 6778
dne 6779
imp 6695 89
all 6781
imp 6782 89
= 1493 5
imp 6784 89
all 6785
imp 6786 89
imp 6037 6787
spec 6788 5 4417
spec 6781 1 4417
mp 2258 6790 4417
intro 6791
mp 6783 6789 6792
mp 1314 6780 6793
mp 1310 4417 6794
intro 6795
gen 6796
mp 2260 4417 6797
intro 6798
dne 6799
mp 6774 4417 6800
intro 6801
gen 6802
mp 6756 6761 6803
intro 6804
dne 6805
intro 6806
mp 2265 6754 6807
intro 6808
intro 6809
intro 6810
gen 6811
gen 6812
gen 6813
mp 2273 6580 6814
intro 6815
imp 6756 89
imp 234 6817
all 6818
all 6819
= 7 6
imp 6821 89
all 6822
imp 6823 89
= 7 168
imp 6825 89
all 6826
imp 6827 89
imp 6828 6817
imp 234 6759
all 6830
spec 6831 193 4417
spec 6829 1 6832
spec 92 193 4417
mp 6824 6833 6834
gen 6835
intro 6836
all 6829
imp 6819 6838
all 6839
= 7 0
imp 6841 89
all 6842
imp 6843 89
imp 6844 2237
all 6845
ind 6819
spec 181 1 4417
imp 97 186
imp 376 6849
= 401 17
imp 6851 89
all 6852
imp 6853 89
= 401 5
imp 6855 89
all 6856
imp 6857 89
imp 108 6858
imp 6854 6859
all 6860
spec 125 193 4417
spec 6861 0 6862
spec 6850 1 6863
mp 6844 6864 4417
spec 97 1 4417
mp 97 6865 6866
mp 180 6848 6867
intro 6868
dne 6869
intro 6870
gen 6871
mp 6846 6847 6872
imp 1614 89
imp 1563 1616
imp 1564 1616
imp 376 1100
all 6877
all 6878
imp 6879 414
imp 6880 89
imp 6881 89
imp 372 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
= 64 17
imp 6891 89
imp 6890 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 2281 1581
imp 1576 6898
imp 6899 89
imp 6897 6900
imp 6901 89
imp 6902 89
imp 6876 6903
imp 6904 89
imp 6905 89
imp 6875 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
spec 6755 0 4417
imp 1614 1616
imp 191 1616
imp 376 532
all 6915
all 6916
imp 6917 414
imp 6918 89
imp 6919 89
imp 372 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
= 64 5
imp 6929 89
imp 6928 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 192 1630
imp 1628 6936
imp 6937 89
imp 6935 6938
imp 6939 89
imp 6940 89
imp 6914 6941
imp 6942 89
imp 6943 89
imp 6913 6944
imp 6945 89
spec 6909 1 4417
refl 0
law 6948
intro 6949
mp 6913 4417 6950
mp 6914 4417 6950
imp 376 480
all 6953
all 6954
imp 6955 624
imp 6956 89
imp 6957 89
imp 372 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 56 89
imp 6966 6967
imp 6968 89
spec 6933 51 4417
spec 635 17 4417
mp 6966 4417 6971
spec 56 1 4417
mp 56 6972 6973
intro 6974
mp 6969 6970 6975
intro 6976
mp 6935 4417 6977
intro 4417
intro 6979
mp 6937 6978 6980
intro 6981
mp 6940 6952 6982
intro 6983
mp 6943 6951 6984
intro 6985
mp 6946 6947 6986
intro 6987
mp 6911 6912 6988
intro 6989
mp 6817 4417 6990
intro 6991
imp 1829 89
all 6993
imp 6994 89
imp 6552 89
all 6996
imp 6997 89
imp 779 6998
spec 6999 1 4417
+ 359 1
= 7001 17
imp 7002 89
all 7003
imp 7004 89
= 7 359
imp 7006 89
all 7007
imp 7008 89
* 51 17
s 7010
= 169 7011
imp 7012 89
all 7013
imp 7014 89
+ 7011 1
= 7016 5
imp 7017 89
all 7018
imp 7019 89
imp 7020 186
imp 7015 7021
s 55
spec 6861 7023 6862
spec 7022 5 7024
= 193 7023
= 6 1
imp 7027 186
spec 110 193 4417
spec 7028 7023 7029
= 1 359
= 359 1
+ 1 51
spec 15 1 4417
spec 14 51 7034
+ 5 51
= 1 7036
= 7036 1
+ 1 0
s 7039
+ 5 0
s 7041
= 7042 193
add0 1
law 7044
refl 7040
law 7046
subst 7043 7039 1 7045 7047
addS 1 0
law 7049
subst 7038 7040 193 7048 7050
refl 7033
law 7052
subst 7037 7033 193 7051 7053
= 359 193
refl 7023
law 7056
subst 7055 55 1 6973 7057
subst 7032 193 7033 7054 7058
subst 7032 7033 430 7035 7059
subst 7031 7023 430 7060 7057
subst 7027 7033 430 7035 7054
subst 7027 430 7023 7061 7062
mp 7026 7030 7063
mp 7009 7025 7064
+ 1361 1
= 7066 17
imp 7067 89
all 7068
imp 7069 89
= 7001 1361
imp 7071 89
all 7072
imp 7073 89
* 240 17
= 7016 7075
imp 7076 89
all 7077
imp 7078 89
+ 7075 1
= 7080 5
imp 7081 89
all 7082
imp 7083 89
imp 7084 7020
imp 7079 7085
* 51 112
s 7087
+ 7088 1
= 7089 17
imp 7090 89
all 7091
imp 7092 89
= 7089 5
imp 7094 89
all 7095
imp 7096 89
imp 108 7097
imp 7093 7098
all 7099
spec 125 7023 4417
spec 7100 653 7101
spec 7086 5 7102
= 7016 1329
imp 7104 89
all 7105
imp 7106 89
imp 108 7107
imp 640 7108
imp 1233 7109
= 7016 1415
imp 7111 89
all 7112
imp 7113 89
imp 108 7114
imp 640 7115
imp 1700 7116
all 7117
= 7016 148
imp 7119 89
all 7120
imp 7121 89
imp 108 7122
imp 640 7123
imp 1628 7124
all 7125
all 7126
spec 1491 51 4417
spec 7127 112 7128
spec 7118 1 7129
spec 7110 1 7130
imp 1563 89
imp 6787 89
= 7 240
imp 7134 89
all 7135
imp 7136 89
imp 7133 7137
spec 236 112 4417
spec 7138 51 7139
mp 7132 7140 4417
mp 1576 7131 7141
imp 6165 644
imp 97 7143
spec 210 0 4417
spec 7144 1 7145
mp 97 7146 6866
= 1363 0
= 1 5
refl 1
law 7150
subst 7149 1 0 4417 7151
mul0 112
law 7153
subst 7148 0 1 7152 7154
= 1 1361
refl 653
law 7157
subst 7156 653 5 4417 7158
subst 5989 653 0 7155 7159
mp 1564 4417 7160
intro 7161
subst 191 0 1 4417 6949
mp 191 7162 7163
intro 7164
mp 6165 7147 7165
mp 644 7142 7166
spec 92 1 4417
mp 92 7167 7168
mp 7074 7103 7169
= 1361 1
imp 7171 7084
spec 110 653 4417
spec 7172 5 7173
mp 1076 7174 4417
mp 7070 7170 7175
mp 7005 7065 7176
mp 234 7000 7177
imp 6037 89
all 7179
imp 7180 89
imp 6101 89
all 7182
imp 7183 89
imp 6465 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
= 261 0
imp 6080 7191
imp 2834 7191
= 169 2349
imp 7194 89
all 7195
imp 7196 89
imp 7197 2414
all 7198
all 7199
s 1281
* 7201 5
s 7202
= 401 7203
imp 7204 89
all 7205
imp 7206 89
* 1 7203
+ 7208 112
= 17 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7207 7214
imp 7215 89
imp 7216 89
imp 7200 7217
imp 7218 89
imp 7219 89
imp 372 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 2868
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 6090
imp 7234 89
imp 7235 89
imp 7193 7236
imp 7237 89
imp 7238 89
imp 7192 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
spec 7188 168 4417
= 168 0
imp 5998 7246
imp 1657 7246
= 169 1927
imp 7249 89
all 7250
imp 7251 89
imp 7252 2011
all 7253
all 7254
s 459
* 7256 5
s 7257
= 401 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 112
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
imp 7271 89
imp 7255 7272
imp 7273 89
imp 7274 89
imp 372 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
= 1528 240
imp 7284 89
imp 7283 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
= 2208 17
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 1701 7295
imp 6022 7296
imp 7297 89
imp 7290 7298
imp 7299 89
imp 7300 89
imp 7248 7301
imp 7302 89
imp 7303 89
imp 7247 7304
imp 7305 89
spec 7242 5 4417
mp 5998 4417 4417
intro 7308
dne 7309
intro 7310
mp 7247 4417 7311
mp 1657 4417 4417
intro 7313
dne 7314
intro 7315
mp 7248 4417 7316
= 169 1281
imp 7318 89
all 7319
imp 7320 89
imp 7321 1675
all 7322
all 7323
* 112 986
s 7325
+ 7326 1
s 241
* 7328 5
s 7329
= 7327 7330
imp 7331 89
all 7332
imp 7333 89
* 1 7330
+ 7335 7325
= 17 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7334 7341
imp 7342 89
imp 7343 89
imp 7324 7344
imp 7345 89
imp 7346 89
imp 372 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
* 1 377
* 7356 5
= 7357 127
imp 7358 89
imp 7355 7359
imp 7360 89
spec 7288 7356 4417
* 112 1234
s 7363
+ 7364 1
= 7365 7258
imp 7366 89
all 7367
imp 7368 89
+ 7263 7363
= 17 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7369 7375
imp 7376 89
imp 7377 89
imp 7255 7378
imp 7379 89
imp 7380 89
imp 372 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 4487 7389
imp 463 2414
all 7391
all 7392
* 112 1659
s 7394
+ 7395 1
= 7396 486
imp 7397 89
all 7398
imp 7399 89
+ 491 7394
= 17 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
imp 7408 89
imp 7393 7409
imp 7410 89
imp 7411 89
imp 372 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 2428 7420
all 7421
spec 1065 377 4417
spec 7422 17 7423
spec 7390 1 7424
mp 1733 7425 4417
mp 7355 4417 7426
* 465 17
= 7428 1
* 377 64
* 5 17
* 464 7431
= 7432 1
* 377 112
= 7432 2208
refl 7430
law 7436
subst 7435 64 112 4417 7437
subst 7433 7434 127 4417 7438
* 1 378
= 1 7432
* 1 1415
* 5 3353
= 7443 59
spec 5526 5 5527
refl 7442
law 7446
subst 7444 1415 378 7445 7447
* 465 1
* 5 2208
= 7449 7450
spec 86 1 4417
spec 85 377 7452
spec 7451 5 7453
* 1417 5
* 2206 17
= 7456 1528
spec 5526 1 5527
refl 7455
law 7459
subst 7457 1417 7356 7458 7460
= 1 7456
* 2206 1
* 464 59
= 7463 7464
* 516 5
* 7466 1
* 516 59
= 7467 7468
all 7469
spec 86 377 4417
spec 7470 1 7471
spec 7465 5 7472
subst 7462 7455 7430 7473 7460
subst 7433 7455 7357 7461 7474
subst 7433 7357 7442 7454 7475
subst 7433 7442 7440 7448 7476
subst 7441 7430 7440 7477 7437
subst 7429 7442 7440 7448 7454
subst 7429 7440 7430 7478 7479
subst 7429 7430 127 7439 7480
mp 7358 7427 7481
intro 7482
mp 7361 7362 7483
intro 7484
mp 7290 4417 7485
mp 6022 4417 4417
= 240 1
= 2208 0
mul0 377
law 7490
subst 7489 0 112 6394 7491
* 464 127
= 1 7493
refl 7434
law 7495
subst 7494 7434 127 4417 7496
subst 7488 7434 0 7492 7497
mp 1657 4417 7498
intro 7499
mp 1536 7487 7500
intro 7501
intro 7502
mp 7297 7486 7503
intro 7504
mp 7300 7317 7505
intro 7506
mp 7303 7312 7507
intro 7508
mp 7306 7307 7509
intro 7510
mp 7244 7245 7511
intro 7512
intro 7513
mp 1265 4417 4417
intro 7515
intro 7516
mp 6504 4417 7517
intro 7518
dne 7519
mp 1265 7514 7520
intro 7521
mp 1733 4417 4417
intro 7523
intro 7524
mp 6504 4417 7525
intro 7526
dne 7527
mp 1733 7522 7528
intro 7529
mp 6505 7530 4417
mp 7190 4417 7531
intro 7532
gen 7533
mp 6507 4417 7534
intro 7535
dne 7536
intro 7537
mp 6510 4417 4417
intro 7539
intro 7540
mp 6512 4417 7541
intro 7542
dne 7543
mp 6510 7538 7544
intro 7545
mp 6508 4417 4417
intro 7547
intro 7548
mp 6512 4417 7549
intro 7550
dne 7551
mp 6508 7546 7552
intro 7553
mp 6513 4417 4417
intro 7555
intro 7556
mp 6515 4417 7557
intro 7558
dne 7559
mp 6513 7554 7560
intro 7561
mp 1566 4417 4417
intro 7563
intro 7564
mp 6515 4417 7565
intro 7566
dne 7567
mp 1566 7562 7568
intro 7569
mp 6516 4417 4417
intro 7571
intro 7572
mp 6518 4417 7573
intro 7574
dne 7575
mp 6516 7570 7576
intro 7577
mp 1718 4417 4417
intro 7579
intro 7580
mp 6518 4417 7581
intro 7582
dne 7583
mp 1718 7578 7584
intro 7585
mp 6519 7586 4417
mp 7184 4417 7587
intro 7588
gen 7589
mp 6521 4417 7590
intro 7591
dne 7592
mp 7181 4417 7593
intro 7594
gen 7595
mp 6758 7178 7596
intro 7597
dne 7598
mp 6995 4417 7599
intro 7600
gen 7601
mp 1078 4417 7602
intro 7603
dne 7604
mp 6817 4417 7605
intro 7606
mp 1630 6992 7607
intro 7608
dne 7609
mp 6817 4417 7610
intro 7611
mp 191 4417 4417
intro 7613
dne 7614
intro 7615
intro 7616
mp 6937 6978 7617
intro 7618
mp 6940 6952 7619
intro 7620
mp 6943 6951 7621
intro 7622
mp 6946 6947 7623
intro 7624
mp 6911 6912 7625
intro 7626
mp 6817 4417 7627
intro 7628
mp 192 7612 7629
intro 7630
dne 7631
mp 6817 4417 7632
intro 7633
= 357 51
imp 7635 89
all 7636
imp 7637 89
spec 181 51 4417
= 357 5
imp 7640 89
all 7641
imp 7642 89
imp 900 7643
imp 1576 7644
= 357 17
imp 7646 89
all 7647
imp 7648 89
imp 108 7643
imp 7649 7650
all 7651
spec 125 356 4417
spec 7652 17 7653
spec 7645 51 7654
mp 1628 7655 4417
mp 1614 7656 4417
mp 7638 7639 7657
intro 7658
dne 7659
intro 7660
intro 7661
mp 6937 6978 7662
intro 7663
mp 6940 6952 7664
intro 7665
mp 6943 6951 7666
intro 7667
mp 6946 6947 7668
intro 7669
mp 6911 6912 7670
intro 7671
mp 6817 4417 7672
intro 7673
mp 6874 7634 7674
intro 7675
dne 7676
intro 7677
= 7 127
imp 7679 89
all 7680
imp 7681 89
imp 7682 6998
spec 7683 1 4417
imp 121 186
imp 1003 7685
spec 6861 5 6862
spec 7686 17 7687
mp 234 7688 4417
= 401 6
imp 7690 89
all 7691
imp 7692 89
imp 7693 121
spec 667 5 4417
spec 7694 17 7695
mp 265 7696 4417
mp 735 7689 7697
mp 779 7684 7698
intro 7699
gen 7700
mp 6831 7678 7701
intro 7702
gen 7703
intro 7704
gen 7705
mp 6840 6873 7706
mp 6820 6837 7707
gen 7708
mp 2239 6816 7709
intro 7710
+ 148 1
= 7712 17
imp 7713 89
imp 7682 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
spec 1474 1 4417
spec 1473 5 7722
mp 640 7723 4417
= 1363 112
imp 7725 89
all 7726
imp 7727 89
+ 17 7466
+ 51 1907
= 7729 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 6349 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
* 986 5
+ 17 7744
+ 51 2757
= 7745 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 6073 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7137 7760
imp 644 7761
spec 7762 1 4417
mp 191 4417 7163
intro 7764
mp 6165 7147 7765
mp 644 7763 7766
mp 7682 7767 4417
* 986 464
+ 7769 377
= 169 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 1250
all 7775
all 7776
* 464 240
+ 7778 127
s 7779
* 7780 5
s 7781
= 401 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 112
= 17 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
imp 7795 89
imp 7777 7796
imp 7797 89
imp 7798 89
imp 372 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 7738
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
= 169 7769
imp 7813 89
all 7814
imp 7815 89
imp 7816 1250
all 7817
all 7818
s 7778
* 7820 5
s 7821
= 401 7822
imp 7823 89
all 7824
imp 7825 89
* 1 7822
+ 7827 112
= 17 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7826 7833
imp 7834 89
imp 7835 89
imp 7819 7836
imp 7837 89
imp 7838 89
imp 372 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 7738
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
* 1234 516
= 169 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 1675
all 7858
all 7859
* 516 377
s 7861
* 7862 5
s 7863
= 401 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 112
= 17 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 89
imp 7860 7878
imp 7879 89
imp 7880 89
imp 372 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 7754
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
+ 7853 377
= 169 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 1675
all 7900
all 7901
+ 7861 127
s 7903
* 7904 5
s 7905
= 401 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 112
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
imp 7919 89
imp 7902 7920
imp 7921 89
imp 7922 89
imp 372 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 7754
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 7759
imp 7894 7937
imp 6013 2388
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 2075 2011
all 7944
all 7945
imp 7946 2096
imp 7947 89
imp 7948 89
imp 372 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 2388
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 2025 2388
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7962 7967
imp 7943 7968
all 7969
imp 562 2440
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 2107 2440
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 2126 2440
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7980 7985
imp 7975 7986
all 7987
all 7988
spec 2136 240 4417
spec 7989 127 7990
spec 7970 148 7991
spec 7938 1 7992
* 1234 377
= 169 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 1675
all 7999
all 8000
* 516 127
s 8002
* 8003 5
s 8004
= 401 8005
imp 8006 89
all 8007
imp 8008 89
* 1 8005
+ 8010 112
= 17 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8009 8016
imp 8017 89
imp 8018 89
imp 8001 8019
imp 8020 89
imp 8021 89
imp 372 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 7754
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 1308 7738
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 2163 2011
all 8041
all 8042
imp 8043 2184
imp 8044 89
imp 8045 89
imp 372 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 2388
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
all 8059
imp 7759 8060
imp 1035 2388
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 2195 2440
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
all 8071
imp 8066 8072
all 8073
spec 2204 240 4417
spec 8074 127 8075
spec 8061 112 8076
mp 8040 8077 4417
spec 8035 5 8078
mp 7852 7993 8079
+ 146 5
= 1 8081
refl 7712
law 8083
subst 8082 7712 17 4417 8084
subst 7759 17 7712 8085 4417
mp 7812 8080 8086
mp 7743 7768 8087
intro 8088
dne 8089
mp 7728 4417 8090
intro 8091
= 148 17
spec 7726 5 4417
= 146 1
= 146 147
* 5 112
+ 148 0
+ 146 0
= 1 8099
= 8099 1
+ 8097 0
add0 8097
law 8103
= 8099 7039
* 1 127
= 1363 8106
spec 66 112 4417
spec 8107 5 8108
refl 8098
law 8110
subst 8105 148 8097 8109 8111
subst 8101 8102 8097 8104 8112
subst 8100 8098 8097 8113 8111
subst 8095 8097 8098 8114 8109
subst 8096 0 1 7152 8115
subst 8095 7712 17 4417 8116
mp 8093 8094 8117
intro 8118
mp 7728 4417 8119
intro 8120
mp 192 8092 8121
intro 8122
dne 8123
intro 8124
mp 7713 4417 4417
intro 8126
intro 8127
mp 7715 4417 8128
intro 8129
dne 8130
mp 7713 8125 8131
intro 8132
mp 7682 4417 4417
intro 8134
intro 8135
mp 7715 4417 8136
intro 8137
dne 8138
mp 7682 8133 8139
intro 8140
mp 7716 8141 4417
mp 7728 4417 8142
intro 8143
gen 8144
mp 7718 4417 8145
intro 8146
dne 8147
mp 657 4417 8148
intro 8149
gen 8150
mp 7721 7724 8151
intro 8152
dne 8153
intro 8154
intro 8155
intro 8156
intro 8157
gen 8158
gen 8159
gen 8160
gen 8161
mp 2234 7711 8162
intro 8163
* 464 459
= 169 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 532
all 8170
all 8171
* 240 238
s 8173
* 8174 5
s 8175
= 401 8176
imp 8177 89
all 8178
imp 8179 89
* 1 8176
+ 8181 112
= 17 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8180 8187
imp 8188 89
imp 8189 89
imp 8172 8190
imp 8191 89
imp 8192 89
imp 372 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 1875
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 2200 8206
all 8207
* 377 0
= 169 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 480
all 8214
all 8215
* 127 0
s 8217
* 8218 5
s 8219
= 401 8220
imp 8221 89
all 8222
imp 8223 89
* 1 8220
+ 8225 112
= 17 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8224 8231
imp 8232 89
imp 8233 89
imp 8216 8234
imp 8235 89
imp 8236 89
imp 372 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 2153
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
ind 2200
* 1 0
* 5 0
= 1 8253
mul0 1
law 8255
refl 8252
law 8257
subst 8254 8252 0 8256 8258
imp 400 624
imp 8260 89
imp 8261 89
imp 372 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
+ 51 1361
+ 51 1363
= 8271 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8270 8280
imp 8281 89
imp 6955 414
imp 8283 89
imp 8284 89
imp 372 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 2153
imp 8294 89
imp 8295 89
spec 8296 51 4417
spec 635 5 4417
mp 8270 4417 8298
= 2144 1340
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
spec 1460 17 4417
spec 8306 51 8307
mp 8279 8299 8308
intro 8309
mp 8282 8297 8310
intro 8311
subst 2131 0 8252 8259 8312
mp 8250 8251 8313
+ 59 5
+ 69 17
= 8316 1
+ 64 5
* 17 6
= 1 8319
= 8319 1
* 5 430
+ 51 5
* 17 8323
= 8324 1
+ 5 64
= 25 42
spec 15 5 4417
spec 8327 64 8328
* 5 51
+ 8330 59
* 17 51
+ 8332 69
= 8333 1
+ 5 59
+ 17 69
= 8336 25
= 70 1528
spec 66 5 4417
spec 8338 1 8339
refl 8335
law 8341
subst 8337 59 64 8340 8342
+ 1 69
= 8333 8344
spec 53 5 4417
refl 8331
law 8347
subst 8345 8330 5 8346 8348
subst 8334 8335 8326 8343 8349
* 17 430
+ 8332 70
= 8351 8352
* 112 8
+ 148 653
= 8354 8355
all 8356
spec 74 5 4417
spec 8357 51 8358
spec 8353 1 8359
subst 8325 8331 8326 8350 8360
subst 8325 8326 8318 8329 8361
= 8319 70
refl 221
law 8364
subst 8363 193 430 7062 8365
subst 8321 8322 8318 8362 8366
subst 8320 221 8318 8367 8365
= 8316 42
refl 8315
law 8370
subst 8369 59 64 8340 8371
subst 8317 8318 221 8368 8372
= 169 1966
imp 8374 89
all 8375
imp 8376 89
imp 8377 1100
all 8378
all 8379
s 2459
* 8381 5
s 8382
= 401 8383
imp 8384 89
all 8385
imp 8386 89
* 1 8383
+ 8388 112
= 17 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8387 8394
imp 8395 89
imp 8396 89
imp 8380 8397
imp 8398 89
imp 8399 89
imp 372 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 2217
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
+ 1966 377
= 169 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 1100
all 8419
all 8420
+ 2459 127
s 8422
* 8423 5
s 8424
= 401 8425
imp 8426 89
all 8427
imp 8428 89
* 1 8425
+ 8430 112
= 17 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8429 8436
imp 8437 89
imp 8438 89
imp 8421 8439
imp 8440 89
imp 8441 89
imp 372 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 2217
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 2222 8455
imp 8413 8456
imp 1264 7738
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 2075 1250
all 8463
all 8464
imp 8465 2096
imp 8466 89
imp 8467 89
imp 372 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 7738
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 7743 8481
imp 8462 8482
all 8483
imp 562 7754
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 2126 7754
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 2107 7754
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8494 8499
imp 8489 8500
all 8501
all 8502
spec 2142 112 4417
spec 8503 17 8504
spec 8484 59 8505
spec 8457 5 8506
mp 2200 8507 4417
mp 1880 8508 4417
subst 2222 8315 221 8373 8509
intro 8510
gen 8511
mp 8208 8314 8512
intro 8513
gen 8514
gen 8515
gen 8516
mp 2205 8164 8517
intro 8518
+ 516 464
= 169 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 1100
all 8525
all 8526
+ 377 240
s 8528
* 8529 5
s 8530
= 401 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 112
= 17 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
imp 8544 89
imp 8527 8545
imp 8546 89
imp 8547 89
imp 372 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 2217
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 1209 2217
imp 8562 89
imp 8563 89
all 8564
+ 986 516
= 169 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 1250
all 8571
all 8572
s 2071
* 8574 5
s 8575
= 401 8576
imp 8577 89
all 8578
imp 8579 89
* 1 8576
+ 8581 112
= 17 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
imp 8589 89
imp 8573 8590
imp 8591 89
imp 8592 89
imp 372 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8601 7738
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
* 127 112
s 8607
+ 8608 1
= 8609 8531
imp 8610 89
all 8611
imp 8612 89
+ 8536 8607
= 17 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8613 8619
imp 8620 89
imp 8621 89
imp 8527 8622
imp 8623 89
imp 8624 89
imp 372 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
+ 709 2206
= 8634 2209
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8633 8642
imp 8643 89
spec 8604 59 4417
= 1125 8576
imp 8646 89
all 8647
imp 8648 89
+ 8581 1123
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8649 8655
imp 8656 89
imp 8657 89
imp 8573 8658
imp 8659 89
imp 8660 89
imp 372 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 1527 8669
+ 1234 377
= 169 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 1675
all 8676
all 8677
s 7434
+ 8679 1
+ 516 127
s 8681
* 8682 5
s 8683
= 8680 8684
imp 8685 89
all 8686
imp 8687 89
* 1 8684
+ 8689 7434
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8688 8695
imp 8696 89
imp 8697 89
imp 8678 8698
imp 8699 89
imp 8700 89
imp 372 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 6073 8709
all 8710
+ 1659 377
= 169 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 2011
all 8717
all 8718
+ 986 127
s 8720
* 8721 5
s 8722
= 1125 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 1123
= 17 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
imp 8736 89
imp 8719 8737
imp 8738 89
imp 8739 89
imp 372 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 2025 8748
all 8749
all 8750
imp 1308 8751
imp 1119 2414
all 8753
all 8754
imp 8755 1143
imp 8756 89
imp 8757 89
imp 372 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 2428 8766
all 8767
all 8768
imp 6073 8769
all 8770
spec 1160 127 4417
spec 8771 112 8772
spec 8752 5 8773
mp 1195 8774 4417
spec 8711 17 8775
spec 8670 1 8776
mp 1209 8777 4417
mp 8633 4417 8778
+ 8607 7466
+ 17 1907
= 8780 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
* 51 51
spec 56 51 4417
+ 8789 1907
= 7729 8791
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
refl 59
law 8799
+ 112 2206
= 8801 2209
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
+ 127 7466
= 8809 7730
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
+ 112 7466
= 8817 8781
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
+ 7010 1907
= 8780 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8824 8832
imp 8816 8833
+ 240 7744
= 8835 7746
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
+ 112 7744
+ 17 2757
= 8843 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
+ 1123 7744
+ 7010 2757
= 8852 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8851 8860
imp 8842 8861
all 8862
+ 377 2377
+ 127 2379
= 8864 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
+ 112 2377
+ 17 2379
= 8873 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
+ 7434 2377
+ 146 2379
= 8882 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8881 8890
imp 8872 8891
all 8892
all 8893
+ 240 2429
+ 127 2431
= 8895 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
+ 112 2429
+ 17 2431
= 8904 8905
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
+ 1123 2429
+ 146 2431
= 8913 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8912 8921
imp 8903 8922
all 8923
all 8924
all 8925
spec 1449 240 4417
spec 8926 5 8927
spec 8894 51 8928
spec 8863 1 8929
spec 8834 51 8930
mp 8808 8931 4417
mp 2216 8932 4417
subst 8798 59 59 8800 8933
subst 8788 8789 51 8790 8934
mp 8641 8779 8935
intro 8936
mp 8644 8645 8937
intro 8938
intro 8939
mp 2216 4417 4417
intro 8941
intro 8942
mp 8562 4417 8943
intro 8944
dne 8945
mp 2216 8940 8946
intro 8947
mp 1209 4417 4417
intro 8949
intro 8950
mp 8562 4417 8951
intro 8952
dne 8953
mp 1209 8948 8954
intro 8955
mp 8563 8956 4417
mp 8606 4417 8957
intro 8958
gen 8959
mp 8565 4417 8960
intro 8961
dne 8962
intro 8963
mp 1874 4417 4417
intro 8965
intro 8966
mp 1876 4417 8967
intro 8968
dne 8969
mp 1874 8964 8970
intro 8971
mp 562 4417 4417
intro 8973
intro 8974
mp 1876 4417 8975
intro 8976
dne 8977
mp 562 8972 8978
intro 8979
mp 1877 8980 4417
mp 8561 4417 8981
intro 8982
gen 8983
mp 1879 4417 8984
intro 8985
dne 8986
intro 8987
intro 8988
gen 8989
gen 8990
gen 8991
gen 8992
mp 2143 8519 8993
intro 8994
imp 8565 89
imp 1527 7738
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 1527 89
all 9002
imp 6073 89
all 9004
imp 9005 89
spec 1070 127 4417
spec 9006 17 9007
imp 1689 7754
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
spec 9011 1 4417
mp 1527 4417 4417
+ 146 7466
= 9016 7730
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
+ 146 1907
= 7729 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
+ 1123 2757
= 8843 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
= 8852 8844
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 8851
imp 9039 9047
+ 127 2377
+ 112 2379
= 9049 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
= 9049 8874
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 8881 9064
imp 9057 9065
all 9066
+ 127 2429
+ 112 2431
= 9068 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 9068 8905
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 8912 9083
imp 9076 9084
all 9085
all 9086
spec 1359 377 4417
spec 9087 1 9088
spec 9067 70 9089
spec 9048 51 9090
= 9016 8781
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
= 7745 9032
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9046 9105
= 2378 9050
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 8881 9113
all 9114
spec 1383 377 4417
spec 9115 70 9116
spec 9106 1 9117
+ 7087 2757
= 7745 9119
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
refl 70
law 9127
+ 7075 7744
= 9129 8853
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 8842 9136
= 8864 9050
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
* 377 17
+ 9145 2377
+ 709 2379
= 9146 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9144 9154
all 9155
+ 146 2429
+ 709 2431
= 9157 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9076 9165
all 9166
all 9167
spec 1397 377 4417
spec 9168 17 9169
spec 9156 51 9170
spec 9137 1 9171
mp 8816 9172 4417
subst 9126 70 70 9128 9173
subst 9046 55 1 6973 9174
mp 9098 9118 9175
mp 9031 9091 9176
= 1 148
= 239 8576
imp 9179 89
all 9180
imp 9181 89
+ 8581 127
= 17 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9182 9188
imp 9189 89
imp 9190 89
imp 8573 9191
imp 9192 89
imp 9193 89
imp 372 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
+ 1234 986
= 169 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 1675
all 9208
all 9209
s 3070
+ 9211 1
s 8520
* 9213 5
s 9214
= 9212 9215
imp 9216 89
all 9217
imp 9218 89
* 1 9215
+ 9220 3070
= 17 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9219 9226
imp 9227 89
imp 9228 89
imp 9210 9229
imp 9230 89
imp 9231 89
imp 372 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
= 401 9215
imp 9241 89
all 9242
imp 9243 89
+ 9220 112
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
imp 9252 89
imp 9210 9253
imp 9254 89
imp 9255 89
imp 372 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
= 148 1
imp 9264 9265
imp 9240 9266
+ 1659 1234
= 169 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 2011
all 9273
all 9274
s 8566
* 9276 5
s 9277
= 239 9278
imp 9279 89
all 9280
imp 9281 89
* 1 9278
+ 9283 127
= 17 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9282 9289
imp 9290 89
imp 9291 89
imp 9275 9292
imp 9293 89
imp 9294 89
imp 372 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
= 401 9278
imp 9304 89
all 9305
imp 9306 89
+ 9283 112
= 17 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 9307 9313
imp 9314 89
imp 9315 89
imp 9275 9316
imp 9317 89
imp 9318 89
imp 372 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 104
imp 9303 9328
all 9329
imp 5619 587
imp 9331 89
imp 9332 89
imp 372 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 5630 104
imp 9341 9342
all 9343
all 9344
+ 127 112
spec 603 240 4417
spec 9345 9346 9347
spec 9330 70 9348
spec 9267 5 9349
= 8680 9215
imp 9351 89
all 9352
imp 9353 89
+ 9220 7434
= 17 9355
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 9354 9360
imp 9361 89
imp 9362 89
imp 9210 9363
imp 9364 89
imp 9365 89
imp 372 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 1689 9374
* 464 112
s 9376
+ 9377 1
= 9378 8723
imp 9379 89
all 9380
imp 9381 89
+ 8728 9376
= 17 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9382 9388
imp 9389 89
imp 9390 89
imp 8719 9391
imp 9392 89
imp 9393 89
imp 372 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 2025 9402
all 9403
+ 241 1
= 9405 1283
imp 9406 89
all 9407
imp 9408 89
+ 1288 240
= 17 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9409 9415
imp 9416 89
imp 9417 89
imp 1280 9418
imp 9419 89
imp 9420 89
imp 372 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
+ 1995 377
= 169 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 2414
all 9435
all 9436
+ 1234 127
s 9438
* 9439 5
s 9440
= 1125 9441
imp 9442 89
all 9443
imp 9444 89
* 1 9441
+ 9446 1123
= 17 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
imp 9454 89
imp 9437 9455
imp 9456 89
imp 9457 89
imp 372 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 2428 9466
all 9467
all 9468
imp 6593 9469
imp 1119 2721
all 9471
all 9472
imp 9473 1143
imp 9474 89
imp 9475 89
imp 372 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 2735 9484
all 9485
all 9486
imp 2025 9487
all 9488
spec 1160 240 4417
spec 9489 127 9490
spec 9470 17 9491
mp 9429 9492 4417
spec 9404 112 9493
spec 9375 1 9494
mp 1527 9495 4417
mp 8669 9350 9496
mp 9202 9497 4417
subst 9178 70 5 9498 9128
subst 7753 5 70 9499 4417
mp 9023 9177 9500
mp 7737 9015 9501
intro 9502
mp 8998 9014 9503
intro 9504
mp 9013 4417 9505
intro 9506
gen 9507
mp 9003 9008 9508
intro 9509
dne 9510
intro 9511
mp 8557 4417 8943
intro 9513
dne 9514
mp 2216 9512 9515
intro 9516
mp 8556 4417 4417
intro 9518
intro 9519
mp 8557 4417 9520
intro 9521
dne 9522
mp 8556 9517 9523
intro 9524
mp 8558 9525 4417
mp 9001 4417 9526
intro 9527
gen 9528
mp 8560 4417 9529
intro 9530
dne 9531
intro 9532
mp 1874 9533 8970
intro 9534
mp 562 9535 8978
intro 9536
mp 1877 9537 4417
mp 8996 4417 9538
intro 9539
gen 9540
mp 1879 4417 9541
intro 9542
dne 9543
intro 9544
intro 9545
gen 9546
gen 9547
gen 9548
gen 9549
mp 2137 8995 9550
intro 9551
mp 657 4417 4417
= 1363 17
imp 9554 89
all 9555
imp 9556 89
spec 9555 1 4417
= 240 193
imp 9559 89
all 9560
spec 198 127 4417
= 0 127
spec 6166 127 6167
mp 2453 9564 4417
refl 127
law 9566
subst 6046 127 0 4417 9567
mp 9563 9565 9568
intro 9569
mp 1701 9562 9570
= 1361 17
* 1361 193
= 9573 220
* 7075 193
* 112 193
= 9575 9576
= 7075 112
imp 9577 9578
* 7434 193
= 9580 221
= 7434 5
imp 9581 9582
all 9583
spec 229 1361 4417
spec 9584 17 9585
spec 9579 1 9586
* 7075 1
= 9588 653
* 7075 377
= 9590 1
* 127 240
* 9592 5
* 17 240
* 240 377
* 9595 17
= 9596 1
= 127 1
= 1417 7356
spec 66 240 4417
spec 9599 17 9600
subst 9598 7075 9594 9601 4417
subst 9597 112 9594 9602 4417
* 5 9592
= 1 9596
* 127 605
* 17 377
* 240 9607
= 9608 1
* 5 127
* 9610 240
* 9594 1
* 17 1268
= 9612 9613
* 148 1
* 112 59
= 9615 9616
all 9617
spec 86 5 4417
spec 9618 127 9619
spec 9614 240 9620
* 1361 240
= 9590 7356
* 1 240
= 1268 9624
spec 66 127 4417
spec 9625 5 9626
refl 9622
law 9628
subst 9623 1361 9610 9627 9629
= 1 9590
* 240 70
= 9588 9632
* 1415 1
* 377 59
= 9634 9635
all 9636
spec 86 127 4417
spec 9637 5 9638
spec 9633 240 9639
subst 9631 9622 9606 9640 9629
subst 9609 9622 9611 9630 9641
subst 9609 9611 9604 9621 9642
* 127 1329
* 240 9145
= 9645 1268
spec 9599 5 9600
refl 9644
law 9648
subst 9646 1329 605 9647 9649
* 9595 1
* 240 1417
= 9651 9652
spec 9637 240 9638
spec 9653 5 9654
subst 9597 9644 9606 9650 9655
subst 9597 9606 9604 9643 9656
refl 9593
law 9658
subst 9605 9593 9604 9657 9659
subst 9591 9611 9604 9621 9630
subst 9591 9604 9593 9660 9661
subst 9591 9593 9594 9603 9662
subst 9589 240 193 4417 9663
mp 9574 9587 9664
mp 9572 4417 9665
intro 9666
gen 9667
mp 9561 9571 9668
intro 9669
dne 9670
mp 1076 9558 9671
intro 9672
mp 9557 4417 9673
intro 9674
gen 9675
mp 2056 9553 9676
intro 9677
dne 9678
intro 9679
mp 2059 4417 9680
= 1 17
refl 5
law 9683
subst 9682 5 653 4417 9684
spec 8107 1 8108
subst 7156 653 563 9686 7158
= 1363 69
imp 9688 89
all 9689
imp 9690 89
imp 9557 9691
= 1268 69
imp 9693 89
all 9694
imp 9695 89
imp 1540 9696
all 9697
spec 664 17 4417
spec 9698 1 9699
spec 9692 112 9700
mp 1079 9701 4417
subst 1580 563 653 9687 9702
subst 1580 653 5 9685 9703
intro 9704
mp 2060 9681 9705
intro 9706
intro 9707
intro 9708
intro 9709
gen 9710
gen 9711
gen 9712
gen 9713
mp 2070 9552 9714
intro 9715
imp 535 2505
imp 9717 89
imp 9718 89
imp 372 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 6772 2217
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 1272 9732
imp 9732 1272
imp 9734 89
imp 9733 9735
imp 9736 89
imp 9727 9737
imp 1103 1854
imp 9739 89
imp 9740 89
imp 372 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 1744 8462
imp 8462 1744
imp 9751 89
imp 9750 9752
imp 9753 89
imp 9749 9754
all 9755
imp 4593 8489
imp 8489 4593
imp 9758 89
imp 9757 9759
imp 9760 89
imp 1865 9761
all 9762
all 9763
spec 1889 112 4417
spec 9764 17 9765
spec 9756 5 9766
spec 9738 1 9767
intro 9768
intro 9769
gen 9770
gen 9771
gen 9772
gen 9773
mp 2050 9716 9774
intro 9775
imp 6037 191
= 1268 112
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 6714 89
all 9783
imp 9784 89
imp 9785 191
all 9786
imp 1745 9787
spec 1773 127 4417
spec 9788 17 9789
mp 9782 9790 4417
spec 9777 1 9791
mp 1829 9792 4417
subst 7149 1 0 9793 7151
imp 6334 191
= 1268 127
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
spec 9788 112 9789
mp 9800 9801 4417
spec 9795 5 9802
mp 1807 9803 4417
subst 5989 0 1 9794 9804
intro 9805
intro 9806
gen 9807
gen 9808
intro 9809
intro 9810
gen 9811
gen 9812
gen 9813
mp 1838 9776 9814
intro 9815
imp 1218 1616
= 563 112
imp 9818 89
imp 6890 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 7728 89
imp 1219 9825
imp 1576 9826
imp 9827 89
imp 9824 9828
imp 9829 89
imp 9830 89
imp 9817 9831
imp 9832 89
imp 9833 89
imp 6875 9834
imp 9835 89
imp 1497 1616
imp 1499 1616
imp 376 1250
all 9839
all 9840
imp 9841 414
imp 9842 89
imp 9843 89
imp 372 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 1810
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 2291
imp 9858 89
imp 9859 89
imp 9838 9860
imp 9861 89
imp 9862 89
imp 9837 9863
imp 9864 89
imp 9865 1218
imp 1552 9866
imp 5998 1657
imp 2834 1657
imp 1920 2011
all 9870
all 9871
imp 9872 4725
imp 9873 89
imp 9874 89
imp 372 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
= 563 377
imp 9884 89
imp 9883 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
= 2208 112
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 2878 9895
imp 6022 9896
imp 9897 89
imp 9890 9898
imp 9899 89
imp 9900 89
imp 9869 9901
imp 9902 89
imp 9903 89
imp 9868 9904
imp 9905 89
= 127 5
imp 6331 9907
imp 9906 9908
all 9909
all 9910
imp 6223 1499
= 563 464
imp 9913 89
imp 4507 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
= 1907 112
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 6232 9924
imp 1894 9925
imp 9926 89
imp 9919 9927
imp 9928 89
imp 9929 89
imp 9912 9930
imp 9931 89
imp 9932 89
imp 6433 9933
imp 9934 89
imp 6372 1757
imp 9935 9936
all 9937
all 9938
all 9939
imp 6128 1499
imp 6661 1691
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 1701 4453
imp 2645 9947
imp 9948 89
imp 9946 9949
imp 9950 89
imp 9951 89
imp 1658 9952
imp 9953 89
imp 9954 89
imp 9941 9955
imp 9956 89
imp 4542 1735
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 1701 4458
imp 2645 9963
imp 9964 89
imp 9962 9965
imp 9966 89
imp 9967 89
imp 1719 9968
imp 9969 89
imp 9970 89
imp 6129 9971
imp 9972 89
imp 9973 1757
imp 9957 9974
all 9975
all 9976
all 9977
all 9978
spec 1764 112 4417
spec 9979 17 9980
spec 9940 5 9981
spec 9911 1 9982
spec 1760 0 9983
spec 9867 17 9984
mp 1592 9985 4417
mp 6875 4417 6950
mp 9817 4417 6950
imp 6917 624
imp 9989 89
imp 9990 89
imp 372 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
= 7010 17
imp 10000 89
imp 9999 10001
imp 10002 89
spec 9822 51 4417
spec 635 112 4417
mp 9999 4417 10005
spec 56 17 4417
mp 10000 10006 10007
intro 10008
mp 10003 10004 10009
intro 10010
mp 9824 4417 10011
mp 9827 10012 6980
intro 10013
mp 9830 9988 10014
intro 10015
mp 9833 9987 10016
intro 10017
mp 9836 9986 10018
mp 1564 4417 10019
intro 10020
gen 10021
mp 1768 4417 10022
intro 10023
dne 10024
intro 10025
gen 10026
intro 10027
gen 10028
gen 10029
mp 1774 9816 10030
intro 10031
imp 1655 89
= 25 127
imp 10034 89
all 10035
imp 10036 89
= 8 240
imp 10038 89
all 10039
imp 10040 89
imp 10041 9598
imp 6787 10042
spec 214 112 4417
spec 10043 5 10044
imp 1689 5091
all 10046
imp 10047 1314
imp 1314 10047
imp 10049 89
imp 10048 10050
imp 1733 1734
all 10052
imp 4487 2867
all 10054
imp 9883 5771
all 10056
imp 10057 6599
imp 6599 10057
imp 10059 89
imp 10058 10060
imp 10061 89
imp 6023 10062
imp 10055 10063
imp 2878 10064
imp 6022 10065
imp 5630 6225
all 10067
imp 2345 2414
all 10069
all 10070
imp 10071 2365
imp 10072 89
imp 10073 89
imp 372 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 6114
all 10083
imp 10084 6616
imp 6616 10084
imp 10086 89
imp 10085 10087
imp 10088 89
imp 4443 10089
imp 10068 10090
imp 6232 10091
imp 1894 10092
all 10093
imp 2664 2721
all 10095
all 10096
imp 10097 2684
imp 10098 89
imp 10099 89
imp 372 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 838
all 10109
imp 10110 6634
imp 6634 10110
imp 10112 89
imp 10111 10113
imp 10114 89
imp 4458 10115
imp 6647 10116
imp 1219 10117
imp 2645 10118
all 10119
all 10120
imp 5004 1265
all 10122
imp 1277 3029
all 10124
all 10125
imp 10126 1297
imp 10127 89
imp 10128 89
imp 372 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 838
all 10138
imp 10139 1314
imp 1314 10139
imp 10141 89
imp 10140 10142
imp 10143 89
imp 4470 10144
imp 10123 10145
imp 1219 10146
imp 2953 10147
all 10148
all 10149
all 10150
spec 1327 240 4417
spec 10151 112 10152
spec 10121 127 10153
spec 10094 5 10154
spec 10066 1 10155
= 5994 5
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10161 2397
spec 236 240 4417
spec 10162 51 10163
mp 10033 10164 4417
mp 1700 10156 10165
mp 1701 10166 4417
imp 4487 2868
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 6209
imp 10173 89
imp 10174 89
imp 2835 10175
imp 10176 89
imp 10177 89
imp 6415 10178
imp 10179 89
imp 10180 10055
imp 6372 10068
all 10182
imp 4542 1567
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 1219 4458
imp 2645 10189
imp 10190 89
imp 10188 10191
imp 10192 89
imp 10193 89
imp 1566 10194
imp 10195 89
imp 10196 89
imp 6129 10197
imp 10198 89
imp 10199 6647
all 10200
all 10201
spec 1597 240 4417
spec 10202 127 10203
spec 10183 5 10204
spec 10181 1 10205
mp 1756 10206 4417
mp 10053 10167 10207
imp 10180 6208
imp 6372 6234
all 10210
imp 10199 10190
all 10212
all 10213
spec 1602 240 4417
spec 10214 127 10215
spec 10211 5 10216
spec 10209 1 10217
mp 1756 10218 4417
mp 1700 10219 10165
mp 1701 10220 4417
mp 1745 10208 10221
mp 10048 4417 4417
intro 10223
intro 10224
mp 10051 10222 10225
intro 10226
dne 10227
imp 9883 2868
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 6209
imp 10234 89
imp 10235 89
imp 9869 10236
imp 10237 89
imp 10238 89
imp 9868 10239
imp 10240 89
imp 10241 10057
imp 5630 6114
all 10243
imp 6372 10244
all 10245
imp 4542 838
all 10247
imp 10199 10248
all 10249
all 10250
spec 1609 240 4417
spec 10251 127 10252
spec 10246 112 10253
spec 10242 17 10254
mp 1717 10255 4417
mp 10047 10228 10256
mp 1314 10045 10257
imp 1733 5091
all 10259
imp 10260 10037
imp 10037 10260
imp 10262 89
imp 10261 10263
imp 1689 1690
all 10265
imp 9883 2867
all 10267
imp 4487 5771
all 10269
= 113 240
imp 10271 89
all 10272
imp 10273 89
imp 10270 10274
imp 10274 10270
imp 10276 89
imp 10275 10277
imp 10278 89
imp 6023 10279
imp 10268 10280
imp 2878 10281
imp 6022 10282
imp 4507 6114
all 10284
imp 10285 1314
imp 1314 10285
imp 10287 89
imp 10286 10288
imp 10289 89
imp 4443 10290
imp 10068 10291
imp 6232 10292
imp 1894 10293
all 10294
imp 4942 4725
imp 10296 89
imp 10297 89
imp 372 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 838
all 10307
= 1493 17
imp 10309 89
all 10310
imp 10311 89
imp 10308 10312
imp 10312 10308
imp 10314 89
imp 10313 10315
imp 10316 89
imp 4458 10317
imp 6647 10318
imp 1219 10319
imp 2645 10320
all 10321
all 10322
spec 10151 5 10152
spec 10323 127 10324
spec 10295 112 10325
spec 10283 17 10326
mp 1700 10327 10165
mp 1701 10328 4417
imp 10241 10268
spec 10183 112 10204
spec 10330 17 10331
mp 1717 10332 4417
mp 10266 10329 10333
imp 10241 6208
spec 10211 112 10216
spec 10335 17 10336
mp 1717 10337 4417
mp 1700 10338 10165
mp 1701 10339 4417
mp 1706 10334 10340
mp 10261 4417 4417
intro 10342
intro 10343
mp 10264 10341 10344
intro 10345
dne 10346
imp 10180 10270
spec 10246 5 10253
spec 10348 1 10349
mp 1756 10350 4417
mp 10260 10347 10351
mp 10037 10258 10352
mp 1757 4417 10353
intro 10354
imp 1733 1619
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 1629 1745
imp 1700 10361
imp 10362 89
imp 10360 10363
imp 10364 89
imp 10365 89
imp 1617 10366
imp 10367 89
imp 10368 89
imp 1718 10369
imp 10370 89
imp 1616 1218
imp 4487 1619
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 1629 6023
imp 6022 10378
imp 10379 89
imp 10377 10380
imp 10381 89
imp 10382 89
imp 10372 10383
imp 10384 89
imp 10385 89
imp 6415 10386
imp 10387 89
imp 10388 1218
imp 5630 1619
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 1629 4443
imp 1894 10395
imp 10396 89
imp 10394 10397
imp 10398 89
imp 10399 89
imp 1617 10400
imp 10401 89
imp 10402 89
imp 6081 10403
imp 10404 89
imp 10405 1564
all 10406
spec 1644 240 4417
spec 10407 5 10408
spec 10389 1 10409
imp 191 1218
= 1528 5
imp 10412 89
imp 4487 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 192 7295
imp 6022 10419
imp 10420 89
imp 10418 10421
imp 10422 89
imp 10423 89
imp 10411 10424
imp 10425 89
imp 10426 89
imp 6415 10427
imp 10428 89
subst 10429 127 0 4417 4417
mp 10371 10410 10430
subst 9682 5 0 10431 9684
imp 1616 1499
= 563 0
imp 10434 89
imp 1689 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 1629 1706
imp 1700 10441
imp 10442 89
imp 10440 10443
imp 10444 89
imp 10445 89
imp 10433 10446
imp 10447 89
imp 10448 89
imp 1656 10449
imp 10450 89
imp 1616 1657
imp 9883 1619
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 10380
imp 10458 89
imp 10459 89
imp 10452 10460
imp 10461 89
imp 10462 89
imp 9868 10463
imp 10464 89
imp 10465 1657
spec 10407 112 10408
spec 10466 17 10467
imp 191 1657
= 8106 5
imp 10470 89
imp 9883 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
= 2208 127
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 192 10481
imp 6022 10482
imp 10483 89
imp 10476 10484
imp 10485 89
imp 10486 89
imp 10469 10487
imp 10488 89
imp 10489 89
imp 9868 10490
imp 10491 89
subst 10492 127 0 4417 4417
mp 10451 10468 10493
subst 9598 0 5 10432 10494
mp 1757 4417 10495
intro 10496
mp 1701 10355 10497
intro 10498
dne 10499
mp 1757 4417 10500
intro 10501
imp 10180 6415
imp 6372 6081
all 10504
imp 10199 6129
all 10506
all 10507
spec 1649 240 4417
spec 10508 127 10509
spec 10505 5 10510
spec 10503 1 10511
mp 1756 10512 4417
mp 1655 10513 4417
subst 9682 5 0 10514 9684
imp 10241 9868
spec 10505 112 10510
spec 10516 17 10517
mp 1717 10518 4417
mp 1655 10519 4417
subst 9598 0 5 10515 10520
mp 1757 4417 10521
intro 10522
mp 10033 10502 10523
intro 10524
dne 10525
intro 10526
intro 10527
gen 10528
gen 10529
gen 10530
gen 10531
gen 10532
gen 10533
mp 1765 10032 10534
intro 10535
mp 1563 4417 4417
intro 10537
mp 1583 4417 4417
intro 10539
intro 10540
mp 1585 4417 10541
intro 10542
dne 10543
mp 1583 10538 10544
intro 10545
mp 1572 4417 4417
intro 10547
intro 10548
mp 1585 4417 10549
intro 10550
dne 10551
mp 1572 10546 10552
intro 10553
mp 1586 4417 4417
intro 10555
intro 10556
mp 1588 4417 10557
intro 10558
dne 10559
mp 1586 10554 10560
intro 10561
mp 1588 4417 7565
intro 10563
dne 10564
mp 1566 10562 10565
intro 10566
mp 1589 4417 4417
intro 10568
intro 10569
mp 1591 4417 10570
intro 10571
dne 10572
mp 1589 10567 10573
intro 10574
mp 1565 4417 4417
intro 10576
intro 10577
mp 1591 4417 10578
intro 10579
dne 10580
mp 1565 10575 10581
intro 10582
mp 1592 10583 4417
intro 10584
intro 10585
gen 10586
gen 10587
gen 10588
gen 10589
mp 1650 10536 10590
intro 10591
mp 1616 4417 6949
intro 10593
mp 1632 4417 4417
intro 10595
intro 10596
mp 1634 4417 10597
intro 10598
dne 10599
mp 1632 10594 10600
intro 10601
mp 1624 4417 4417
intro 10603
intro 10604
mp 1634 4417 10605
intro 10606
dne 10607
mp 1624 10602 10608
intro 10609
mp 1635 4417 4417
intro 10611
intro 10612
mp 1637 4417 10613
intro 10614
dne 10615
mp 1635 10610 10616
intro 10617
mp 1617 4417 4417
intro 10619
intro 10620
mp 1637 4417 10621
intro 10622
dne 10623
mp 1617 10618 10624
intro 10625
mp 1638 4417 4417
intro 10627
intro 10628
mp 1640 4417 10629
intro 10630
dne 10631
mp 1638 10626 10632
intro 10633
mp 1615 4417 4417
intro 10635
intro 10636
mp 1640 4417 10637
intro 10638
dne 10639
mp 1615 10634 10640
intro 10641
mp 1641 10642 4417
intro 10643
gen 10644
gen 10645
gen 10646
mp 1645 10592 10647
intro 10648
spec 836 5 4417
imp 1527 1529
imp 1717 10651
= 1528 377
imp 10653 89
imp 9883 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 2878 7295
imp 6022 10660
imp 10661 89
imp 10659 10662
imp 10663 89
imp 10664 89
imp 9869 10665
imp 10666 89
imp 10667 89
imp 9868 10668
imp 10669 89
imp 1689 1734
imp 10670 10671
all 10672
imp 6080 1218
imp 6223 1218
imp 1165 2414
all 10676
all 10677
imp 10678 1516
imp 10679 89
imp 10680 89
imp 372 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
= 1528 464
imp 10690 89
imp 10689 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 6232 4448
imp 1894 10697
imp 10698 89
imp 10696 10699
imp 10700 89
imp 10701 89
imp 10675 10702
imp 10703 89
imp 10704 89
imp 10674 10705
imp 10706 89
imp 6013 2867
imp 10707 10708
all 10709
all 10710
imp 6128 1218
imp 1165 2721
all 10713
all 10714
imp 10715 1516
imp 10716 89
imp 10717 89
imp 372 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 1530
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
= 2757 17
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 1536 10736
imp 2645 10737
imp 10738 89
imp 10731 10739
imp 10740 89
imp 10741 89
imp 1500 10742
imp 10743 89
imp 10744 89
imp 10712 10745
imp 10746 89
imp 10747 6627
all 10748
all 10749
all 10750
spec 1558 127 4417
spec 10751 112 10752
spec 10711 17 10753
spec 10673 5 10754
spec 10652 1 10755
mp 1552 10756 4417
mp 1209 10757 4417
mp 1265 10650 10758
intro 10759
intro 10760
gen 10761
intro 10762
gen 10763
gen 10764
gen 10765
gen 10766
mp 1610 10649 10767
intro 10768
mp 1576 4417 4417
mp 1219 10770 4417
intro 10771
mp 1583 10772 10544
intro 10773
mp 1572 10774 10552
intro 10775
mp 1586 10776 10560
intro 10777
mp 1566 10778 10565
intro 10779
mp 1589 10780 10573
intro 10781
mp 1565 10782 10581
intro 10783
mp 1592 10784 4417
intro 10785
intro 10786
intro 10787
gen 10788
gen 10789
gen 10790
gen 10791
mp 1603 10769 10792
intro 10793
intro 10758
gen 10795
intro 10796
gen 10797
gen 10798
gen 10799
gen 10800
mp 1598 10794 10801
intro 10802
= 7431 127
imp 1503 1184
imp 10805 89
imp 10806 89
imp 372 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
= 239 1283
imp 10816 89
all 10817
imp 10818 89
+ 1288 127
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10819 10825
imp 10826 89
imp 10827 89
imp 1678 10828
imp 10829 89
imp 10830 89
imp 372 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 1689 104
imp 10839 10840
= 239 1929
imp 10842 89
all 10843
imp 10844 89
+ 1934 127
= 17 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10845 10851
imp 10852 89
imp 10853 89
imp 9872 10854
imp 10855 89
imp 10856 89
imp 372 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 9883 104
imp 10865 10866
all 10867
spec 9345 112 9347
spec 10868 1 10869
spec 10841 5 10870
mp 1527 10871 4417
mp 10815 10872 4417
subst 1690 1 5 10873 4417
intro 10874
mp 1529 4417 4417
intro 10876
intro 10877
mp 1531 4417 10878
intro 10879
dne 10880
mp 1529 10875 10881
intro 10882
intro 9015
intro 10884
mp 1531 4417 10885
intro 10886
dne 10887
mp 1527 10883 10888
intro 10889
mp 1532 10890 4417
mp 10804 4417 10891
intro 10892
gen 10893
mp 1534 4417 10894
intro 10895
dne 10896
intro 10897
mp 1543 4417 4417
intro 10899
intro 10900
mp 1545 4417 10901
intro 10902
dne 10903
mp 1543 10898 10904
intro 10905
mp 1535 4417 4417
intro 10907
intro 10908
mp 1545 4417 10909
intro 10910
dne 10911
mp 1535 10906 10912
intro 10913
mp 1546 4417 4417
intro 10915
intro 10916
mp 1548 4417 10917
intro 10918
dne 10919
mp 1546 10914 10920
intro 10921
mp 1500 4417 4417
intro 10923
intro 10924
mp 1548 4417 10925
intro 10926
dne 10927
mp 1500 10922 10928
intro 10929
mp 1549 4417 4417
intro 10931
intro 10932
mp 1551 4417 10933
intro 10934
dne 10935
mp 1549 10930 10936
intro 10937
mp 1498 4417 4417
intro 10939
intro 10940
mp 1551 4417 10941
intro 10942
dne 10943
mp 1498 10938 10944
intro 10945
mp 1552 10946 4417
intro 10947
intro 10948
gen 10949
gen 10950
gen 10951
gen 10952
gen 10953
mp 1559 10803 10954
intro 10955
* 238 17
+ 10957 1
= 10958 148
imp 10959 89
all 10960
imp 10961 89
= 1481 10957
imp 10963 89
all 10964
imp 10965 89
* 241 112
= 1125 10967
imp 10968 89
all 10969
imp 10970 89
+ 10967 1
= 10972 5
imp 10973 89
all 10974
imp 10975 89
= 1125 5
imp 10977 89
all 10978
imp 10979 89
imp 10976 10980
imp 10971 10981
= 9212 17
imp 10983 89
all 10984
imp 10985 89
= 9212 5
imp 10987 89
all 10988
imp 10989 89
imp 108 10990
imp 10986 10991
all 10992
s 148
spec 125 10994 4417
spec 10993 5496 10995
spec 10982 70 10996
+ 146 51
+ 10998 1
= 10999 10957
imp 11000 89
all 11001
imp 11002 89
= 1481 10998
imp 11004 89
all 11005
imp 11006 89
+ 1123 51
= 1125 11008
imp 11009 89
all 11010
imp 11011 89
+ 11008 1
= 11013 5
imp 11014 89
all 11015
imp 11016 89
imp 11017 10980
imp 11012 11018
+ 148 51
spec 10993 11020 10995
spec 11019 5496 11021
= 10994 11020
= 1480 1
imp 11024 10980
spec 110 10994 4417
spec 11025 11020 11026
+ 51 8097
= 1 10998
= 10998 1
+ 8097 51
+ 1399 1
+ 1 1399
= 11032 11033
spec 15 8097 4417
spec 11034 51 11035
= 10998 7033
refl 11020
law 11038
subst 11037 148 8097 8109 11039
subst 11030 11031 11028 11036 11040
subst 11029 11020 11028 11041 11039
s 8097
+ 1399 51
= 1 11044
= 11044 1
s 8102
+ 1399 0
s 11048
= 11049 193
refl 11047
law 11051
subst 11050 8102 8097 8104 11052
addS 8097 0
law 11054
subst 11046 11047 11043 11053 11055
refl 11031
law 11057
subst 11045 11031 11043 11056 11058
= 1480 193
refl 10994
law 11061
subst 11060 148 8097 8109 11062
subst 11024 11043 11031 11059 11063
subst 11024 11031 11028 11036 11064
subst 11024 11028 11020 11042 11065
mp 11023 11027 11066
mp 11007 11022 11067
+ 146 17
+ 11069 1
= 11070 10957
imp 11071 89
all 11072
imp 11073 89
= 10999 11069
imp 11075 89
all 11076
imp 11077 89
+ 1123 112
= 11013 11079
imp 11080 89
all 11081
imp 11082 89
+ 11079 1
= 11084 5
imp 11085 89
all 11086
imp 11087 89
imp 11088 11017
imp 11083 11089
+ 3070 51
+ 11091 1
= 11092 17
imp 11093 89
all 11094
imp 11095 89
= 11092 5
imp 11097 89
all 11098
imp 11099 89
imp 108 11100
imp 11096 11101
all 11102
+ 148 5
spec 125 11020 4417
spec 11103 11104 11105
spec 11090 5496 11106
= 147 146
imp 11108 89
all 11109
imp 11110 89
+ 1123 1
= 11112 1123
imp 11113 89
all 11114
imp 11115 89
+ 1123 5
= 11013 11117
imp 11118 89
all 11119
imp 11120 89
imp 644 11121
imp 11116 11122
+ 3070 1
= 11124 3070
imp 11125 89
all 11126
imp 11127 89
+ 3070 17
+ 11129 1
+ 3070 5
= 11130 11131
imp 11132 89
all 11133
imp 11134 89
imp 108 11135
imp 11128 11136
all 11137
+ 7778 1
= 11139 112
imp 11140 89
all 11141
imp 11142 89
+ 7778 17
+ 11144 1
= 11145 135
imp 11146 89
all 11147
imp 11148 89
imp 108 11149
imp 11143 11150
all 11151
all 11152
spec 144 148 4417
spec 11153 148 11154
spec 11138 51 11155
spec 11123 5 11156
spec 92 148 4417
mp 11111 11157 11158
mp 640 11159 4417
mp 11078 11107 11160
= 11104 5496
= 11069 1
imp 11163 11088
spec 110 11104 4417
spec 11164 5496 11165
+ 5 8097
= 1 10957
= 10957 1
+ 51 112
* 11170 5
+ 51 127
* 11172 17
= 11173 1
+ 358 148
+ 7010 146
= 11176 1
+ 5 148
+ 17 146
= 11179 25
refl 11178
law 11181
subst 11180 148 8097 8109 11182
+ 1 146
= 11176 11184
spec 56 5 4417
refl 11175
law 11187
subst 11185 358 5 11186 11188
subst 11177 11178 11167 11183 11189
* 11172 1
+ 55 1363
= 11191 11192
* 8323 1
+ 55 59
= 11194 11195
all 11196
spec 80 51 4417
spec 11197 112 11198
spec 11193 5 11199
subst 11174 11175 11167 11190 11200
= 10957 1528
= 238 1
+ 1 127
= 128 11204
spec 15 112 4417
spec 11205 51 11206
= 1 2466
= 2466 1
+ 112 0
s 11210
+ 127 0
s 11212
= 11213 193
add0 112
law 11215
refl 11211
law 11217
subst 11214 11210 112 11216 11218
addS 112 0
law 11220
subst 11209 11211 261 11219 11221
refl 1839
law 11223
subst 11208 1839 261 11222 11224
subst 11203 1839 11170 11207 11225
refl 5496
law 11227
subst 11202 261 11170 11226 11228
subst 11169 11171 11167 11201 11229
subst 11168 5496 11167 11230 11228
+ 8097 5
spec 11034 5 11035
= 11069 42
refl 11104
law 11235
subst 11234 148 8097 8109 11236
subst 11163 11232 11167 11233 11237
subst 11163 11167 5496 11231 11238
mp 11162 11166 11239
mp 11074 11161 11240
mp 11003 11068 11241
mp 10966 10997 11242
= 9405 127
imp 11244 89
all 11245
imp 11246 89
= 10972 1361
imp 11248 89
all 11249
imp 11250 89
imp 121 11251
imp 11247 11252
+ 459 1
= 11254 240
imp 11255 89
all 11256
imp 11257 89
* 459 17
+ 11259 1
= 11260 1329
imp 11261 89
all 11262
imp 11263 89
imp 108 11264
imp 11258 11265
all 11266
+ 1281 1
= 11268 112
imp 11269 89
all 11270
imp 11271 89
* 1281 17
+ 11273 1
= 11274 148
imp 11275 89
all 11276
imp 11277 89
imp 108 11278
imp 11272 11279
all 11280
all 11281
spec 157 261 4417
spec 11282 17 11283
spec 11267 5 11284
spec 11253 1 11285
mp 1479 11286 4417
mp 108 11287 4417
mp 10962 11243 11288
intro 11289
intro 11290
intro 11291
gen 11292
gen 11293
gen 11294
gen 11295
mp 1492 10956 11296
intro 11297
spec 698 1 4417
mp 644 11299 4417
= 7712 127
imp 11301 89
imp 7682 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
= 1462 240
imp 11311 89
imp 779 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
subst 9682 5 193 4417 9684
* 168 1
+ 11322 5
= 11323 127
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 6828 11328
imp 11329 89
imp 11330 89
all 11331
spec 446 1 4417
spec 445 17 11333
= 7 238
imp 11335 89
all 11336
imp 11337 89
+ 5496 1
= 11339 240
imp 11340 89
imp 11338 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
= 7 241
imp 11350 89
all 11351
imp 11352 89
+ 246 1
= 11354 377
imp 11355 89
imp 11353 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
spec 11362 1 4417
imp 265 11325
imp 11366 89
spec 11344 5 4417
mp 265 4417 4417
mp 11324 11369 4417
intro 11370
mp 11367 11368 11371
intro 11372
mp 11346 11365 11373
intro 11374
mp 11364 4417 11375
intro 11376
gen 11377
mp 11326 4417 11378
intro 11379
dne 11380
intro 11381
mp 11327 4417 4417
intro 11383
intro 11384
mp 11329 4417 11385
intro 11386
dne 11387
mp 11327 11382 11388
intro 11389
mp 6828 4417 4417
intro 11391
intro 11392
mp 11329 4417 11393
intro 11394
dne 11395
mp 6828 11390 11396
intro 11397
mp 11330 11398 4417
mp 11349 4417 11399
intro 11400
gen 11401
mp 11332 11334 11402
intro 11403
dne 11404
subst 11320 193 5 11321 11405
mp 11310 4417 11406
intro 11407
gen 11408
mp 196 11300 11409
intro 11410
dne 11411
intro 11412
gen 11413
gen 11414
mp 1475 11298 11415
intro 11416
* 17 0
+ 5 11418
+ 5 70
= 11419 11420
imp 11421 89
all 11422
imp 11423 89
spec 1457 0 4417
+ 1 8253
= 11426 11426
spec 11422 0 4417
refl 11426
law 11429
mp 11427 11428 11430
intro 11431
mp 11424 11425 11432
intro 11433
gen 11434
gen 11435
mp 1461 11417 11436
intro 11437
+ 8607 1415
= 11439 1436
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
+ 8607 1417
= 1435 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
+ 3070 2206
+ 2167 2208
= 11455 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
+ 2167 2206
+ 17 2208
= 11464 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
= 11455 11465
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11472 11479
imp 11463 11480
+ 7778 7466
+ 112 1907
= 11482 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
= 11482 8781
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 8824 11497
imp 11490 11498
all 11499
+ 127 7744
+ 112 2757
= 11501 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
= 11501 8844
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 8851 11516
imp 11509 11517
all 11518
all 11519
spec 1359 127 4417
spec 11520 148 11521
spec 11500 69 11522
spec 11481 70 11523
+ 377 2206
+ 240 2208
= 11525 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
+ 9145 2206
+ 7075 2208
= 11534 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11533 11542
+ 464 7466
= 11544 11483
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
+ 3353 7466
+ 709 1907
= 11552 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11551 11560
all 11561
+ 146 7744
+ 709 2757
= 11563 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11509 11571
all 11572
all 11573
spec 1397 127 4417
spec 11574 112 11575
spec 11562 17 11576
spec 11543 5 11577
mp 1425 11578 4417
mp 11454 11524 11579
+ 127 2206
+ 112 2208
= 11581 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
+ 1399 2206
+ 1401 2208
= 11590 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11589 11598
+ 240 7466
= 11600 11483
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
+ 9594 7466
+ 1401 1907
= 11608 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11607 11616
all 11617
+ 1399 7744
+ 1401 2757
= 11619 11620
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11509 11627
all 11628
all 11629
spec 1413 127 4417
spec 11630 5 11631
spec 11618 1 11632
spec 11599 17 11633
mp 1434 11634 4417
mp 11446 11580 11635
intro 11636
intro 11637
gen 11638
gen 11639
gen 11640
gen 11641
gen 11642
mp 1450 11438 11643
intro 11644
+ 1036 1415
+ 2052 1417
= 11646 11647
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
+ 5523 2206
+ 9592 2208
= 11655 11656
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
* 377 709
+ 1036 11664
= 11665 11647
imp 11666 89
all 11667
imp 11668 89
spec 11661 69 4417
* 240 69
+ 1399 11671
+ 1401 9632
= 11672 11673
spec 11667 70 4417
= 11665 1
* 17 1330
+ 240 9145
* 112 11678
= 11679 1
* 17 1331
+ 127 1415
* 112 11682
= 11683 1
* 1 9594
+ 11685 1401
* 377 148
+ 2052 11687
= 1 11688
= 11688 1
+ 1401 11685
+ 2052 1
+ 1 2052
= 11692 11693
spec 15 1401 4417
spec 11694 11685 11695
= 11688 11692
= 11687 1
* 240 1528
* 377 8097
= 11700 1
* 1 7075
* 5 7434
= 11703 59
refl 11702
law 11705
subst 11704 7075 9594 9601 11706
* 9624 17
* 378 1
* 5 1417
= 11709 11710
spec 85 240 7452
spec 11711 17 11712
* 1268 17
* 1415 112
= 11715 563
spec 9599 1 9600
refl 11714
law 11718
subst 11716 1268 9624 11717 11719
= 1 11715
all 7465
spec 86 240 4417
spec 11722 1 11723
spec 9636 17 11724
subst 11721 11714 11699 11725 11719
subst 11701 11714 11708 11720 11726
subst 11701 11708 11702 11713 11727
subst 11701 11702 11685 11707 11728
= 11687 1417
= 653 563
spec 66 17 4417
spec 11731 1 11732
refl 9632
law 11734
subst 11730 70 1528 11733 11735
subst 11698 11699 11685 11729 11736
refl 11673
law 11738
subst 11697 9632 11685 11737 11739
subst 11690 11691 11686 11696 11740
subst 11689 11673 11686 11741 11739
+ 9624 112
* 17 11743
+ 378 127
* 112 11745
= 11746 1
* 17 9624
+ 11748 1401
* 112 378
+ 11750 2052
= 11751 11693
= 11750 1
* 1528 240
* 8097 1
* 5 653
= 11755 11756
spec 85 17 7452
spec 11757 240 11758
* 70 240
* 148 377
= 11761 7356
refl 11760
law 11763
subst 11762 70 1528 11733 11764
= 1 11761
* 1361 1
* 127 59
= 11767 11768
all 11769
spec 86 17 4417
spec 11770 1 11771
spec 9617 240 11772
subst 11766 11760 11748 11773 11764
subst 11753 11760 11754 11765 11774
subst 11753 11754 11685 11759 11775
refl 11749
law 11777
subst 11752 11748 11685 11776 11778
+ 378 1
* 112 11780
+ 11750 653
= 11781 11782
* 127 8
+ 1361 1363
= 11784 11785
all 11786
spec 74 17 4417
spec 11787 9624 11788
spec 11783 112 11789
subst 11747 11749 11686 11779 11790
= 11683 653
= 11682 1
+ 112 9624
spec 11205 9624 11206
= 11682 128
refl 1331
law 11797
subst 11796 1268 9624 11717 11798
subst 11793 11794 11743 11795 11799
refl 11681
law 11801
subst 11792 1331 11743 11800 11802
subst 11684 11744 11686 11791 11803
subst 11684 11686 11673 11742 11804
= 11679 653
refl 11677
law 11807
subst 11806 1330 1331 4417 11808
subst 11680 11681 11673 11805 11809
* 5 9594
+ 11811 1399
= 1 11679
+ 605 127
* 17 11814
+ 9607 240
* 112 11816
= 11817 1
* 17 605
+ 11819 1399
* 112 9607
+ 11821 1036
+ 1 1036
= 11822 11823
= 11821 1
* 7431 240
* 1401 1
* 17 653
= 11827 11828
spec 9618 17 9619
spec 11829 240 11830
* 69 240
* 709 377
= 11833 7356
spec 11731 5 11732
refl 11832
law 11836
subst 11834 69 7431 11835 11837
= 1 11833
* 112 70
= 1220 11840
spec 11770 5 11771
spec 11841 240 11842
subst 11839 11832 11819 11843 11837
subst 11825 11832 11826 11838 11844
subst 11825 11826 11811 11831 11845
refl 11820
law 11847
subst 11824 11819 11811 11846 11848
+ 9607 1
* 112 11850
+ 11821 653
= 11851 11852
spec 11787 605 11788
spec 11853 127 11854
subst 11818 11820 11812 11849 11855
= 11678 1
+ 127 605
+ 1 240
= 1493 11859
spec 15 127 4417
spec 11860 605 11861
= 11678 1493
refl 1330
law 11864
subst 11863 1329 605 9647 11865
subst 11857 11858 11814 11862 11866
subst 11806 1330 11814 11867 11808
subst 11680 11815 11812 11856 11868
subst 11813 11677 11812 11869 11808
+ 1399 11811
+ 1036 1
= 11872 11823
spec 15 1399 4417
spec 11873 11811 11874
= 11665 11872
= 11664 1
* 240 7431
* 377 1401
= 11879 1
* 5 7075
* 17 7434
= 11882 70
refl 11881
law 11884
subst 11883 7075 9594 9601 11885
* 605 17
* 9607 1
* 17 1417
= 11888 11889
spec 9618 240 9619
spec 11890 17 11891
* 1329 17
* 9145 112
= 11894 563
refl 11893
law 11896
subst 11895 1329 605 9647 11897
= 1 11894
* 9145 1
* 377 70
= 11900 11901
spec 11722 5 11723
spec 11902 17 11903
subst 11899 11893 11878 11904 11897
subst 11880 11893 11887 11898 11905
subst 11880 11887 11881 11892 11906
subst 11880 11881 11811 11886 11907
= 11664 1417
refl 11671
law 11910
subst 11909 69 7431 11835 11911
subst 11877 11878 11811 11908 11912
refl 11672
law 11914
subst 11876 11671 11811 11913 11915
subst 11676 11871 11812 11875 11916
subst 11676 11812 11677 11870 11917
subst 11676 11677 11673 11810 11918
mp 11674 11675 11919
intro 11920
mp 11669 11670 11921
intro 11922
mp 11663 4417 11923
intro 11924
gen 11925
mp 1334 4417 11926
intro 11927
dne 11928
mp 11654 4417 11929
intro 11930
gen 11931
mp 1337 4417 11932
intro 11933
dne 11934
intro 11935
gen 11936
gen 11937
gen 11938
gen 11939
mp 1414 11645 11940
intro 11941
+ 1123 11664
= 11943 11447
imp 11944 89
all 11945
imp 11946 89
spec 11461 69 4417
+ 146 11671
+ 709 9632
= 11949 11950
spec 11945 70 4417
= 11943 1
* 1330 17
* 11678 112
= 11955 1
* 1331 17
* 11682 112
= 11958 1
+ 8607 11687
= 1 11960
= 11960 1
+ 1 11687
= 11960 11963
spec 8107 17 8108
refl 11950
law 11966
subst 11964 709 1401 11965 11967
subst 11962 11673 11691 11740 11968
subst 11962 11691 11686 11696 11969
subst 11961 11950 11686 11970 11967
* 11743 17
* 11745 112
= 11973 1
+ 11708 709
* 378 112
+ 11976 8607
= 11977 1
+ 11685 709
* 112 377
* 5 11980
+ 11981 8607
+ 11981 1
= 11982 11983
refl 11979
law 11985
subst 11984 709 1401 11965 11986
+ 1 8607
= 11977 11988
= 11976 1
subst 11990 11702 11685 11707 11713
refl 11975
law 11992
subst 11989 11708 11685 11991 11993
subst 11978 11979 11686 11987 11994
* 11745 1
+ 11709 1363
= 11996 11997
* 17 464
+ 11999 5
* 12000 1
* 11999 1
+ 12002 59
= 12001 12003
all 12004
spec 80 9624 4417
spec 12005 112 12006
spec 11998 17 12007
subst 11974 11975 11686 11995 12008
= 11958 563
refl 11957
law 12011
subst 12010 1331 11743 11800 12012
subst 11959 11972 11686 12009 12013
subst 11959 11686 11950 11971 12014
= 11955 563
refl 11954
law 12017
subst 12016 1330 1331 4417 12018
subst 11956 11957 11950 12015 12019
= 1 11955
* 11814 17
* 11816 112
= 12023 1
+ 11887 146
* 9607 112
+ 12026 1123
= 12027 1
+ 11811 146
* 17 11980
+ 12030 1123
+ 12030 1
= 12031 12032
spec 9625 17 9626
refl 12029
law 12035
subst 12033 146 1399 12034 12036
+ 1 1123
= 12027 12038
= 12026 1
subst 12040 11881 11811 11886 11892
refl 12025
law 12042
subst 12039 11887 11811 12041 12043
subst 12028 12029 11812 12037 12044
* 11816 1
+ 11888 1268
= 12046 12047
* 112 464
+ 12049 5
* 12050 1
* 12049 1
+ 12052 59
= 12051 12053
all 12054
spec 80 605 4417
spec 12055 127 12056
spec 12048 17 12057
subst 12024 12025 11812 12045 12058
subst 12016 1330 11814 11867 12018
subst 11956 12022 11812 12059 12060
subst 12021 11954 11812 12061 12018
+ 1 11664
= 11943 12063
refl 11949
law 12065
subst 12064 146 1399 12034 12066
subst 11953 11672 11871 11916 12067
subst 11953 11871 11812 11875 12068
subst 11953 11812 11954 12062 12069
subst 11953 11954 11950 12020 12070
mp 11951 11952 12071
intro 12072
mp 11947 11948 12073
intro 12074
mp 11463 4417 12075
intro 12076
gen 12077
mp 1334 4417 12078
intro 12079
dne 12080
mp 11454 4417 12081
intro 12082
gen 12083
mp 1337 4417 12084
intro 12085
dne 12086
intro 12087
gen 12088
gen 12089
gen 12090
gen 12091
mp 1398 11942 12092
intro 12093
+ 127 1268
= 1339 12095
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
+ 240 1417
= 11682 12103
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
spec 12108 1 4417
= 1364 1362
spec 12097 5 4417
+ 127 7075
= 1 12114
refl 1362
law 12116
subst 12115 1362 1364 4417 12117
mp 12112 12113 12118
intro 12119
mp 12099 12111 12120
intro 12121
mp 12110 4417 12122
intro 12123
gen 12124
mp 1367 4417 12125
intro 12126
dne 12127
mp 12102 4417 12128
intro 12129
gen 12130
mp 1370 4417 12131
intro 12132
dne 12133
intro 12134
gen 12135
gen 12136
gen 12137
mp 1384 12094 12138
intro 12139
+ 112 1417
= 1416 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
+ 127 2208
= 11525 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
+ 240 2206
= 12157 12149
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
+ 240 1907
= 11544 12164
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
+ 516 7744
+ 377 2757
= 12172 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
* 516 133
+ 464 12181
= 12182 12164
imp 12183 89
all 12184
imp 12185 89
spec 12178 135 4417
* 464 135
+ 377 12188
* 464 25
+ 127 12190
= 12189 12191
spec 12184 25 4417
= 12182 1
+ 377 9376
+ 12195 2206
+ 464 8002
+ 12197 3625
= 12198 1
+ 240 3353
+ 12200 2206
* 516 112
+ 377 12202
+ 12203 3625
= 12204 1
+ 12157 3353
+ 377 3625
+ 12207 12202
= 12208 1
+ 12149 3353
+ 11600 12202
= 12211 1
+ 11999 127
+ 5525 12213
* 516 135
+ 240 12215
= 1 12216
= 12216 1
+ 5525 11999
+ 127 12219
+ 517 4618
+ 240 12221
= 12222 1
+ 127 11999
+ 5525 12224
+ 240 4618
+ 517 12226
+ 517 1
= 12227 12228
spec 11860 11999 11861
refl 12225
law 12231
subst 12229 12224 12213 12230 12232
+ 240 12228
+ 517 1493
= 12234 12235
+ 377 8
+ 5 1651
= 12237 12238
all 12239
spec 34 127 4417
spec 12240 5525 12241
spec 12236 11999 12242
subst 12223 12225 12214 12233 12243
= 12216 1493
= 12215 1
* 464 42
+ 5 112
* 516 12248
= 12249 1
+ 2208 3353
+ 7466 12202
= 12252 1
+ 5525 3353
+ 517 12202
= 12255 12228
* 1 516
= 1907 12257
spec 66 464 4417
spec 12258 17 12259
refl 12254
law 12261
subst 12256 3353 11999 12260 12262
+ 1 12202
= 12252 12264
spec 12258 1 12259
refl 12251
law 12267
subst 12265 2208 5525 12266 12268
subst 12253 12254 12219 12263 12269
* 516 8
+ 7466 1907
= 12271 12272
* 986 8
+ 7744 2757
= 12274 12275
all 12276
spec 74 464 4417
spec 12277 1 12278
spec 12273 17 12279
subst 12250 12251 12219 12270 12280
= 12215 1907
+ 1 112
= 113 12283
spec 15 17 4417
spec 12284 1 12285
refl 12190
law 12287
subst 12282 25 42 12286 12288
subst 12246 12247 12219 12281 12289
refl 12191
law 12291
subst 12245 12190 12219 12290 12292
subst 12218 12220 12214 12244 12293
subst 12217 12191 12214 12294 12292
+ 5525 127
+ 12296 11999
+ 517 240
+ 12298 4618
= 12299 1
+ 12298 1
= 12301 12235
* 17 986
+ 12303 5
+ 12304 1
+ 12303 8
= 12305 12306
all 12307
spec 23 5525 4417
spec 12308 127 12309
spec 12302 11999 12310
subst 12300 12225 12214 12233 12311
+ 12296 3353
+ 12298 12202
= 12314 12301
refl 12313
law 12316
subst 12315 3353 11999 12260 12317
= 12211 12264
= 11600 1
+ 127 5525
spec 11860 5525 11861
= 11600 1493
refl 12149
law 12324
subst 12323 2208 5525 12266 12325
subst 12320 12321 12296 12322 12326
refl 12210
law 12328
subst 12319 12149 12296 12327 12329
subst 12212 12313 12297 12318 12330
subst 12212 12297 12214 12312 12331
subst 12212 12214 12191 12295 12332
= 12208 12264
refl 12206
law 12335
subst 12334 12157 12149 4417 12336
subst 12209 12210 12191 12333 12337
+ 11999 240
+ 465 12339
= 1 12208
+ 465 240
+ 12342 11999
* 17 516
+ 12344 377
+ 12345 4618
= 12346 1
+ 240 11999
+ 465 12348
+ 377 4618
+ 12344 12350
+ 12344 1
= 12351 12352
+ 1 377
= 1651 12354
spec 15 240 4417
spec 12355 11999 12356
refl 12349
law 12358
subst 12353 12348 12339 12357 12359
+ 12345 1
+ 12344 1651
= 12361 12362
+ 7325 5
+ 12364 1
+ 7325 8
= 12365 12366
all 12367
spec 23 465 4417
spec 12368 240 12369
spec 12363 11999 12370
subst 12347 12349 12340 12360 12371
+ 12342 3353
+ 12345 12202
= 12374 12361
refl 12373
law 12376
subst 12375 3353 11999 12260 12377
= 12207 1
+ 240 465
spec 12355 465 12356
= 12207 1651
spec 12258 5 12259
refl 12157
law 12384
subst 12382 2206 465 12383 12385
subst 12379 12380 12342 12381 12386
subst 12334 12157 12342 12387 12336
subst 12209 12373 12343 12378 12388
subst 12209 12343 12340 12372 12389
subst 12341 12206 12340 12390 12336
+ 12339 465
+ 4618 377
+ 12393 12344
= 12394 1
+ 11999 12342
+ 4618 12352
+ 4618 1
+ 12344 12398
= 12397 12399
* 127 986
+ 12401 8
+ 12401 1
+ 5 12403
= 12402 12404
all 12405
spec 34 11999 4417
spec 12406 465 12407
spec 12400 240 12408
+ 11999 12380
+ 377 12344
+ 4618 12411
= 12412 12398
refl 12410
law 12414
subst 12413 12380 12342 12381 12415
+ 12393 1
+ 4618 1651
= 12417 12418
+ 12401 5
+ 12420 1
= 12421 12402
all 12422
spec 23 11999 4417
spec 12423 240 12424
spec 12419 465 12425
subst 12395 12410 12396 12416 12426
subst 12395 12396 12340 12409 12427
+ 12339 2206
+ 12393 3625
= 12430 12417
refl 12429
law 12432
subst 12431 2206 465 12383 12433
+ 1 3625
= 12204 12435
= 12203 1
= 12203 1651
refl 12200
law 12439
subst 12438 3353 11999 12260 12440
subst 12437 12348 12339 12357 12441
refl 12201
law 12443
subst 12436 12200 12339 12442 12444
subst 12205 12429 12392 12434 12445
subst 12205 12392 12340 12428 12446
subst 12205 12340 12206 12391 12447
subst 12205 12206 12191 12338 12448
= 12198 12435
refl 12196
law 12451
subst 12450 12195 12200 4417 12452
subst 12199 12201 12191 12449 12453
+ 12049 377
+ 465 12455
= 1 12198
+ 12455 465
* 127 516
+ 12459 464
+ 12460 12344
= 12461 1
+ 465 377
+ 12049 12463
+ 12459 12352
+ 12459 1
+ 12344 12466
= 12465 12467
* 240 986
+ 12469 8
+ 12469 1
+ 5 12471
= 12470 12472
all 12473
spec 34 12049 4417
spec 12474 465 12475
spec 12468 377 12476
+ 377 465
+ 12049 12478
+ 464 12344
+ 12459 12480
= 12481 12466
+ 1 464
= 5994 12483
spec 15 377 4417
spec 12484 465 12485
refl 12479
law 12487
subst 12482 12478 12463 12486 12488
+ 12460 1
+ 12459 5994
= 12490 12491
+ 12469 5
+ 12493 1
= 12494 12470
all 12495
spec 23 12049 4417
spec 12496 377 12497
spec 12492 465 12498
subst 12462 12479 12464 12489 12499
subst 12462 12464 12456 12477 12500
+ 12455 2206
+ 12460 3625
= 12503 12490
refl 12502
law 12505
subst 12504 2206 465 12383 12506
= 12197 1
+ 377 12049
spec 12484 12049 12485
= 12197 5994
spec 12258 112 12259
refl 12195
law 12513
subst 12511 9376 12049 12512 12514
subst 12508 12509 12455 12510 12515
subst 12450 12195 12455 12516 12452
subst 12199 12502 12458 12507 12517
subst 12199 12458 12456 12501 12518
subst 12457 12196 12456 12519 12452
+ 465 12049
+ 377 12521
+ 12344 12459
+ 464 12523
= 12524 1
+ 465 12509
+ 464 12459
+ 12344 12527
= 12528 12352
refl 12526
law 12530
subst 12529 12509 12455 12510 12531
+ 464 12352
+ 12344 5994
= 12533 12534
+ 516 8
+ 5 6076
= 12536 12537
all 12538
spec 34 377 4417
spec 12539 465 12540
spec 12535 12049 12541
subst 12525 12526 12456 12532 12542
= 12182 5994
= 12181 1
* 464 12248
+ 17 127
* 516 12547
= 12548 1
+ 2206 9376
+ 3625 8002
= 12551 1
+ 465 9376
+ 12344 8002
= 12554 12352
refl 12553
law 12556
subst 12555 9376 12049 12512 12557
+ 1 8002
= 12551 12559
refl 12550
law 12561
subst 12560 2206 465 12383 12562
subst 12552 12553 12521 12558 12563
* 516 25
+ 3625 1907
= 12565 12566
spec 12277 5 12278
spec 12567 112 12568
subst 12549 12550 12521 12564 12569
= 12181 1907
spec 11205 5 11206
refl 12188
law 12573
subst 12571 135 12248 12572 12574
subst 12545 12546 12521 12570 12575
refl 12189
law 12577
subst 12544 12188 12521 12576 12578
subst 12194 12522 12456 12543 12579
subst 12194 12456 12196 12520 12580
subst 12194 12196 12191 12454 12581
mp 12192 12193 12582
intro 12583
mp 12186 12187 12584
intro 12585
mp 12180 4417 12586
intro 12587
gen 12588
mp 12160 4417 12589
intro 12590
dne 12591
mp 12171 4417 12592
intro 12593
gen 12594
mp 12163 4417 12595
intro 12596
dne 12597
mp 12156 4417 12598
intro 12599
gen 12600
mp 1334 4417 12601
intro 12602
dne 12603
mp 12148 4417 12604
intro 12605
gen 12606
mp 1337 4417 12607
intro 12608
dne 12609
intro 12610
intro 12611
gen 12612
gen 12613
gen 12614
gen 12615
mp 1360 12140 12616
intro 12617
imp 1264 89
all 12619
spec 9006 5 9007
imp 6593 89
all 12622
imp 2025 89
all 12624
imp 12625 89
spec 1070 240 4417
spec 12626 127 12627
= 12002 240
imp 12629 89
all 12630
imp 12631 89
= 12002 1401
imp 12633 89
all 12634
imp 12635 89
= 4619 148
imp 12637 89
all 12638
imp 12639 89
imp 12640 4442
imp 1219 12641
* 146 1
= 12643 1361
imp 12644 89
all 12645
imp 12646 89
imp 12647 1075
imp 1536 12648
all 12649
spec 1228 5 4417
spec 12650 377 12651
spec 12642 17 12652
subst 9682 5 0 4417 9684
spec 49 17 4417
subst 10434 0 5 12654 12655
= 1 1401
refl 7431
law 12658
subst 12657 7431 127 4417 12659
subst 7488 7431 0 12656 12660
mp 1657 4417 12661
intro 12662
mp 2281 12653 12663
= 4619 5
imp 12665 89
all 12666
imp 12667 89
subst 12668 127 7431 12660 4417
mp 12636 12664 12669
mp 9894 4417 12670
intro 12671
= 12002 5
imp 12673 89
all 12674
imp 12675 89
imp 1075 12668
imp 4623 12677
* 12401 1
= 12679 17
imp 12680 89
all 12681
imp 12682 89
= 12679 5
imp 12684 89
all 12685
imp 12686 89
imp 1075 12687
imp 12683 12688
all 12689
spec 1083 378 4417
spec 12690 1 12691
spec 12678 127 12692
imp 7252 1675
all 12694
all 12695
s 12401
+ 12697 1
= 12698 7258
imp 12699 89
all 12700
imp 12701 89
+ 7263 12401
= 17 12703
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 12702 12708
imp 12709 89
imp 12710 89
imp 12696 12711
imp 12712 89
imp 12713 89
imp 372 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
= 239 377
imp 12723 89
all 12724
imp 12725 89
= 9405 464
imp 12727 89
all 12728
imp 12729 89
imp 7197 2011
all 12731
all 12732
* 240 1234
s 12734
+ 12735 1
= 12736 7203
imp 12737 89
all 12738
imp 12739 89
+ 7208 12734
= 17 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 12740 12746
imp 12747 89
imp 12748 89
imp 12733 12749
imp 12750 89
imp 12751 89
imp 372 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 2376 12668
imp 12760 12761
imp 12730 12762
= 11254 516
imp 12764 89
all 12765
imp 12766 89
= 169 2668
imp 12768 89
all 12769
imp 12770 89
imp 12771 2414
all 12772
all 12773
s 1927
* 12775 5
s 12776
= 239 12777
imp 12778 89
all 12779
imp 12780 89
* 1 12777
+ 12782 127
= 17 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12781 12788
imp 12789 89
imp 12790 89
imp 12774 12791
imp 12792 89
imp 12793 89
imp 372 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 2695 1075
imp 12802 12803
imp 12767 12804
all 12805
= 169 2976
imp 12807 89
all 12808
imp 12809 89
imp 12810 2721
all 12811
all 12812
s 2349
* 12814 5
s 12815
= 239 12816
imp 12817 89
all 12818
imp 12819 89
* 1 12816
+ 12821 127
= 17 12822
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
imp 12820 12827
imp 12828 89
imp 12829 89
imp 12813 12830
imp 12831 89
imp 12832 89
imp 372 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 4542 1075
imp 12841 12842
imp 11272 12843
all 12844
all 12845
imp 3639 1184
imp 12847 89
imp 12848 89
imp 372 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 5004 1075
imp 12857 12858
imp 132 12859
all 12860
all 12861
all 12862
spec 1216 377 4417
spec 12863 261 12864
spec 12846 240 12865
spec 12806 378 12866
spec 12763 1 12867
= 1651 127
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
spec 10162 112 10163
mp 12873 12874 4417
mp 12726 12868 12875
imp 1780 1184
imp 12877 89
imp 12878 89
imp 372 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
= 7365 7203
imp 12888 89
all 12889
imp 12890 89
+ 7208 7363
= 17 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12891 12897
imp 12898 89
imp 12899 89
imp 12733 12900
imp 12901 89
imp 12902 89
imp 372 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 4653 12911
spec 7422 112 7423
spec 12912 5 12913
mp 12887 12914 4417
mp 12722 12876 12915
mp 6593 12916 4417
mp 12676 12693 12917
spec 6611 1 4417
mp 6593 12919 4417
mp 728 12918 12920
mp 12632 12672 12921
intro 12922
imp 4653 1690
spec 12924 5 4417
mp 12887 12925 4417
mp 10804 12923 12926
mp 89 4417 12927
intro 12928
gen 12929
mp 12623 12628 12930
intro 12931
dne 12932
mp 89 4417 12933
intro 12934
gen 12935
mp 12620 12621 12936
intro 12937
dne 12938
intro 12939
dne 12940
intro 12941
mp 1315 4417 12942
imp 1791 89
all 12944
spec 12626 17 12627
= 70 240
imp 12947 89
all 12948
imp 12949 89
imp 1075 1580
imp 9557 12951
all 12952
spec 1083 5 4417
spec 12953 1 12954
spec 1081 127 12955
imp 1923 10854
imp 12957 89
imp 12958 89
imp 372 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
= 5994 240
imp 12968 89
all 12969
imp 12970 89
= 9405 2351
imp 12972 89
all 12973
imp 12974 89
+ 2356 240
= 17 12976
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
imp 12975 12981
imp 12982 89
imp 12983 89
imp 2348 12984
imp 12985 89
imp 12986 89
imp 372 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 4653 1079
imp 12995 12996
imp 12971 12997
= 6076 377
imp 12999 89
all 13000
imp 13001 89
= 239 2670
imp 13003 89
all 13004
imp 13005 89
+ 2675 127
= 17 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 13006 13012
imp 13013 89
imp 13014 89
imp 2667 13015
imp 13016 89
imp 13017 89
imp 372 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 4736 1075
imp 13026 13027
imp 13002 13028
all 13029
= 6124 112
imp 13031 89
all 13032
imp 13033 89
= 239 2978
imp 13035 89
all 13036
imp 13037 89
+ 2983 127
= 17 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
imp 13046 89
imp 2975 13047
imp 13048 89
imp 13049 89
imp 372 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 12842
imp 13034 13059
all 13060
all 13061
spec 12863 240 12864
spec 13062 112 13063
spec 13030 5 13064
spec 12998 1 13065
mp 12872 13066 4417
mp 12967 13067 4417
mp 1791 13068 4417
mp 1075 12956 13069
spec 726 17 4417
spec 12924 1 4417
mp 1791 13072 4417
mp 1529 13071 13073
intro 13074
mp 728 13070 13075
mp 12950 4417 13076
intro 13077
gen 13078
mp 12945 12946 13079
intro 13080
dne 13081
intro 13082
gen 13083
intro 13084
mp 1316 12943 13085
intro 13086
intro 13087
intro 13088
intro 13089
intro 13090
gen 13091
gen 13092
gen 13093
gen 13094
gen 13095
mp 1328 12618 13096
intro 13097
spec 655 1 4417
= 127 193
imp 13100 89
all 13101
spec 198 112 4417
mp 1536 13103 4417
* 148 193
= 13105 220
* 146 193
= 13107 9576
= 146 112
imp 13108 13109
* 1123 193
= 13111 221
= 1123 5
imp 13112 13113
all 13114
spec 229 148 4417
spec 13115 17 13116
spec 13110 1 13117
= 12643 653
* 146 240
= 13120 1
* 8607 5
* 2167 17
= 13123 1
subst 13124 146 1399 12034 4417
* 5 2052
= 1 13123
* 2052 5
* 9592 17
= 13129 1
* 112 9610
* 127 9594
= 13132 1
* 8097 127
* 1399 1
* 17 1363
= 13135 13136
spec 9618 112 9619
spec 13137 127 13138
* 148 127
= 13120 9624
refl 13140
law 13142
subst 13141 148 8097 8109 13143
= 1 13120
* 127 70
= 12643 13146
* 1329 1
* 240 59
= 13148 13149
all 13150
spec 86 112 4417
spec 13151 5 13152
spec 13147 127 13153
subst 13145 13140 13131 13154 13143
subst 13133 13140 13134 13144 13155
subst 13133 13134 13126 13139 13156
* 112 1361
* 127 7075
= 13159 1363
refl 13158
law 13161
subst 13160 1361 9610 9627 13162
* 9592 1
* 127 1268
= 13164 13165
spec 13151 127 13152
spec 13166 5 13167
subst 13130 13158 13131 13163 13168
subst 13130 13131 13126 13157 13169
= 13123 1528
spec 9625 112 9626
refl 13122
law 13173
subst 13171 8607 2052 13172 13174
subst 13124 13128 13126 13170 13175
subst 13127 13122 13126 13176 13174
subst 13121 13134 13126 13139 13144
subst 13121 13126 13122 13177 13178
subst 13121 13122 1399 13125 13179
subst 13119 127 193 4417 13180
mp 13106 13118 13181
mp 8093 4417 13182
intro 13183
gen 13184
mp 13102 13104 13185
intro 13186
dne 13187
mp 1072 13099 13188
intro 13189
mp 657 4417 13190
intro 13191
gen 13192
mp 1223 4417 13193
intro 13194
dne 13195
intro 13196
intro 13197
gen 13198
gen 13199
gen 13200
mp 1229 13098 13201
intro 13202
spec 12626 1 12627
imp 1678 9418
imp 13205 89
imp 13206 89
imp 372 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
= 8680 1283
imp 13216 89
all 13217
imp 13218 89
+ 1288 7434
= 17 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13219 13225
imp 13226 89
imp 13227 89
imp 1678 13228
imp 13229 89
imp 13230 89
imp 372 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
s 7493
+ 13240 1
= 13241 1929
imp 13242 89
all 13243
imp 13244 89
+ 1934 7493
= 17 13246
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13245 13251
imp 13252 89
imp 13253 89
imp 9872 13254
imp 13255 89
imp 13256 89
imp 372 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 9883 7171
imp 13265 13266
= 239 2351
imp 13268 89
all 13269
imp 13270 89
+ 2356 127
= 17 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13271 13277
imp 13278 89
imp 13279 89
imp 10071 13280
imp 13281 89
imp 13282 89
imp 372 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 10082 104
imp 13291 13292
all 13293
imp 3395 587
imp 13295 89
imp 13296 89
imp 372 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 4542 104
imp 13305 13306
all 13307
all 13308
spec 603 377 4417
spec 13309 127 13310
spec 13294 653 13311
spec 13267 17 13312
imp 852 2011
all 13314
all 13315
= 13241 5497
imp 13317 89
all 13318
imp 13319 89
+ 5502 7493
= 17 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13320 13326
imp 13327 89
imp 13328 89
imp 13316 13329
imp 13330 89
imp 13331 89
imp 372 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
+ 1659 464
= 169 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 2011
all 13346
all 13347
+ 986 240
s 13349
* 13350 5
s 13351
= 9378 13352
imp 13353 89
all 13354
imp 13355 89
* 1 13352
+ 13357 9376
= 17 13358
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
imp 13356 13363
imp 13364 89
imp 13365 89
imp 13348 13366
imp 13367 89
imp 13368 89
imp 372 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 6013 13377
s 12202
+ 13379 1
= 13380 9441
imp 13381 89
all 13382
imp 13383 89
+ 9446 12202
= 17 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 89
imp 9437 13393
imp 13394 89
imp 13395 89
imp 372 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 2428 13404
all 13405
= 11254 1929
imp 13407 89
all 13408
imp 13409 89
+ 1934 377
= 17 13411
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13410 13416
imp 13417 89
imp 13418 89
imp 1923 13419
imp 13420 89
imp 13421 89
imp 372 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
+ 2398 377
= 169 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 2721
all 13436
all 13437
+ 1659 127
s 13439
* 13440 5
s 13441
= 1125 13442
imp 13443 89
all 13444
imp 13445 89
* 1 13442
+ 13447 1123
= 17 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13446 13453
imp 13454 89
imp 13455 89
imp 13438 13456
imp 13457 89
imp 13458 89
imp 372 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 2735 13467
all 13468
all 13469
imp 2376 13470
imp 1119 3029
all 13472
all 13473
imp 13474 1143
imp 13475 89
imp 13476 89
imp 372 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 3043 13485
all 13486
all 13487
imp 2428 13488
all 13489
spec 1160 377 4417
spec 13490 240 13491
spec 13471 112 13492
mp 13430 13493 4417
spec 13406 5 13494
spec 13378 1 13495
mp 6073 13496 4417
subst 13340 816 127 4417 13497
mp 13239 13313 13498
mp 13215 13499 4417
= 653 653
= 1363 1361
imp 13502 89
spec 13503 1 4417
mp 13501 13504 7158
intro 13505
subst 1272 653 17 13500 13506
mp 7728 4417 13507
intro 13508
gen 13509
mp 9005 13204 13510
intro 13511
dne 13512
mp 657 4417 13513
intro 13514
gen 13515
mp 131 4417 13516
intro 13517
dne 13518
intro 13519
intro 13520
intro 13521
gen 13522
gen 13523
gen 13524
gen 13525
gen 13526
mp 1217 13203 13527
intro 13528
imp 463 1100
all 13530
all 13531
imp 13532 500
imp 13533 89
imp 13534 89
imp 372 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
+ 516 459
= 169 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 1100
all 13549
all 13550
+ 377 238
s 13552
* 13553 5
s 13554
= 1125 13555
imp 13556 89
all 13557
imp 13558 89
* 1 13555
+ 13560 1123
= 17 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13559 13566
imp 13567 89
imp 13568 89
imp 13551 13569
imp 13570 89
imp 13571 89
imp 372 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13543 13580
all 13581
imp 1156 13582
all 13583
+ 464 0
= 169 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 532
all 13590
all 13591
+ 240 0
s 13593
* 13594 5
s 13595
= 8609 13596
imp 13597 89
all 13598
imp 13599 89
* 1 13596
+ 13601 8607
= 17 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13600 13607
imp 13608 89
imp 13609 89
imp 13592 13610
imp 13611 89
imp 13612 89
imp 372 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 6928 13621
all 13622
ind 1156
+ 516 0
= 169 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 1100
all 13630
all 13631
+ 377 0
s 13633
* 13634 5
s 13635
= 401 13636
imp 13637 89
all 13638
imp 13639 89
* 1 13636
+ 13641 112
= 17 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13640 13647
imp 13648 89
imp 13649 89
imp 13632 13650
imp 13651 89
imp 13652 89
imp 372 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
= 1 69
= 70 17
imp 6890 426
spec 428 112 4417
spec 13664 1 13665
mp 6928 13666 4417
subst 7149 1 51 13667 7151
subst 13663 51 1 13668 8346
subst 13662 59 5 13669 8800
imp 852 1100
all 13671
all 13672
= 9405 5497
imp 13674 89
all 13675
imp 13676 89
+ 5502 240
= 17 13678
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 13677 13683
imp 13684 89
imp 13685 89
imp 13673 13686
imp 13687 89
imp 13688 89
imp 372 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
+ 17 0
= 1 11210
add0 17
law 13700
refl 13698
law 13702
subst 13699 13698 17 13701 13703
subst 13697 17 13698 13704 4417
subst 13661 5 59 13670 13705
intro 13706
gen 13707
mp 13623 13624 13708
= 5 9624
imp 13710 89
imp 1264 13711
imp 13712 89
imp 13713 89
all 13714
imp 7321 1250
all 13716
all 13717
= 401 7330
imp 13719 89
all 13720
imp 13721 89
+ 7335 112
= 17 13723
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 13722 13728
imp 13729 89
imp 13730 89
imp 13718 13731
imp 13732 89
imp 13733 89
imp 372 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
= 5 7356
imp 13743 89
imp 1791 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13742 13749
imp 463 1675
all 13751
all 13752
imp 13753 500
imp 13754 89
imp 13755 89
imp 372 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
= 5 5525
imp 13765 89
imp 6013 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13764 13771
all 13772
spec 573 127 4417
spec 13773 5 13774
spec 13750 1 13775
mp 13543 13776 4417
+ 986 1281
= 169 13778
imp 13779 89
all 13780
imp 13781 89
imp 13782 1250
all 13783
all 13784
+ 464 241
s 13786
* 13787 5
s 13788
= 9212 13789
imp 13790 89
all 13791
imp 13792 89
* 1 13789
+ 13794 3070
= 17 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13793 13800
imp 13801 89
imp 13802 89
imp 13785 13803
imp 13804 89
imp 13805 89
imp 372 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
+ 1234 1927
= 169 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 1675
all 13820
all 13821
s 13544
* 13823 5
s 13824
= 401 13825
imp 13826 89
all 13827
imp 13828 89
* 1 13825
+ 13830 112
= 17 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13829 13836
imp 13837 89
imp 13838 89
imp 13822 13839
imp 13840 89
imp 13841 89
imp 372 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
* 653 240
* 1361 377
= 13852 1
* 112 9624
* 127 378
= 13855 1363
subst 9682 5 9624 4417 9684
refl 13854
law 13858
subst 13856 9624 5 13857 13859
* 1 1036
= 1 13855
= 13855 1
* 563 240
* 9610 1
* 5 1363
= 13865 13866
spec 85 112 7452
spec 13867 240 13868
= 13852 7356
refl 13851
law 13871
subst 13870 653 563 9686 13872
= 1 13852
spec 13151 1 13152
spec 11769 240 13875
subst 13874 13851 13854 13876 13872
subst 13863 13851 13864 13873 13877
subst 13863 13864 13861 13869 13878
subst 13862 13854 13861 13879 13859
subst 13853 13864 13861 13869 13873
subst 13853 13861 13854 13880 13881
subst 13853 13854 148 13860 13882
imp 852 1675
all 13884
all 13885
* 7493 986
s 13887
+ 13888 1
= 13889 5497
imp 13890 89
all 13891
imp 13892 89
+ 5502 13887
= 17 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 13901 89
imp 13886 13902
imp 13903 89
imp 13904 89
imp 372 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
s 133
+ 127 168
+ 240 112
s 13916
= 13917 1
+ 51 12547
+ 240 261
= 1 13920
= 13920 1
+ 51 17
+ 127 13923
+ 240 11170
= 13925 1
+ 51 133
+ 51 13916
= 13928 430
spec 11860 17 11861
refl 13927
law 13931
subst 13929 133 12547 13930 13932
+ 240 430
+ 51 1493
= 13934 13935
spec 12240 51 12241
spec 13936 17 13937
subst 13926 13927 13919 13933 13938
= 13920 1493
= 261 1
+ 17 51
spec 12284 51 12285
= 1 1839
= 1839 1
s 13698
= 11211 193
refl 13946
law 13948
subst 13947 13698 17 13701 13949
addS 17 0
law 13951
subst 13945 13946 168 13950 13952
refl 13942
law 13954
subst 13944 13942 168 13953 13955
subst 13941 13942 13923 13943 13956
refl 13915
law 13958
subst 13940 168 13923 13957 13959
subst 13922 13924 13919 13939 13960
subst 13921 13915 13919 13961 13959
+ 12547 51
+ 112 240
+ 13964 51
= 13965 1
+ 17 11172
+ 112 430
+ 51 113
= 13968 13969
+ 127 8
+ 5 128
= 13971 13972
all 13973
spec 34 17 4417
spec 13974 51 13975
spec 13970 127 13976
+ 17 2466
+ 112 1963
= 13979 113
spec 11860 51 11861
refl 13978
law 13982
subst 13980 2466 11172 13981 13983
+ 13964 1
+ 112 1493
= 13985 13986
+ 127 5
+ 13988 1
= 13989 13971
all 13990
spec 23 17 4417
spec 13991 127 13992
spec 13987 51 13993
subst 13966 13978 13967 13984 13994
subst 13966 13967 13919 13977 13995
s 12547
= 1 13965
+ 12547 0
s 13999
+ 13964 0
s 14001
= 14002 193
add0 12547
law 14004
refl 14000
law 14006
subst 14003 13999 12547 14005 14007
addS 12547 0
law 14009
subst 13966 14000 13997 14008 14010
refl 13963
law 14012
subst 13998 13963 13997 14011 14013
= 13917 193
refl 13914
law 14016
subst 14015 133 12547 13930 14017
subst 13918 13997 13963 14014 14018
subst 13918 13963 13919 13996 14019
subst 13918 13919 13915 13962 14020
+ 986 464
= 169 14022
imp 14023 89
all 14024
imp 14025 89
imp 14026 1250
all 14027
all 14028
+ 464 240
s 14030
* 14031 5
s 14032
= 8680 14033
imp 14034 89
all 14035
imp 14036 89
* 1 14033
+ 14038 7434
= 17 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14037 14044
imp 14045 89
imp 14046 89
imp 14029 14047
imp 14048 89
imp 14049 89
imp 372 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
+ 1234 516
= 169 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 1675
all 14064
all 14065
s 1115
* 14067 5
s 14068
= 401 14069
imp 14070 89
all 14071
imp 14072 89
* 1 14069
+ 14074 112
= 17 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14073 14080
imp 14081 89
imp 14082 89
imp 14066 14083
imp 14084 89
imp 14085 89
imp 372 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
s 14059
= 169 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 1675
all 14100
all 14101
s 14067
* 14103 5
s 14104
= 7327 14105
imp 14106 89
all 14107
imp 14108 89
* 1 14105
+ 14110 7325
= 17 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14109 14116
imp 14117 89
imp 14118 89
imp 14102 14119
imp 14120 89
imp 14121 89
imp 372 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14094 14130
imp 463 2011
all 14132
all 14133
= 7365 486
imp 14135 89
all 14136
imp 14137 89
+ 491 7363
= 17 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14138 14144
imp 14145 89
imp 14146 89
imp 14134 14147
imp 14148 89
imp 14149 89
imp 372 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 2025 14158
all 14159
spec 1065 240 4417
spec 14160 133 14161
spec 14131 653 14162
= 9378 14069
imp 14164 89
all 14165
imp 14166 89
+ 14074 9376
= 17 14168
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 14167 14173
imp 14174 89
imp 14175 89
imp 14066 14176
imp 14177 89
imp 14178 89
imp 372 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 1791 14187
spec 14188 1 4417
mp 1264 14189 4417
mp 14058 14163 14190
subst 13913 13914 13915 14021 14191
subst 13850 13851 148 13883 14192
intro 14193
mp 13710 4417 4417
intro 14195
intro 14196
mp 13712 4417 14197
intro 14198
dne 14199
mp 13710 14194 14200
intro 14201
mp 1264 4417 4417
intro 14203
intro 14204
mp 13712 4417 14205
intro 14206
dne 14207
mp 1264 14202 14208
intro 14209
mp 13713 14210 4417
mp 13814 4417 14211
intro 14212
gen 14213
mp 13715 13777 14214
intro 14215
dne 14216
intro 14217
gen 14218
intro 14219
gen 14220
mp 13584 13709 14221
intro 14222
gen 14223
gen 14224
gen 14225
mp 1161 13529 14226
intro 14227
= 11768 17
spec 9779 59 4417
= 11671 1
* 7075 5
= 14232 1
= 14232 64
refl 11767
law 14235
subst 14234 1361 112 4417 14236
subst 14233 653 17 4417 14237
= 1 14232
spec 9633 1 9639
subst 14239 11767 11768 14240 14236
subst 14231 11767 17 14238 14241
mp 14229 14230 14242
intro 14243
mp 9781 4417 14244
intro 14245
gen 14246
mp 656 4417 14247
intro 14248
dne 14249
mp 9557 4417 14250
intro 14251
gen 14252
mp 656 4417 14253
intro 14254
dne 14255
intro 14256
intro 14257
gen 14258
gen 14259
gen 14260
mp 1084 14228 14261
intro 14262
imp 511 89
all 14264
imp 14265 89
imp 1069 14266
all 14267
imp 425 89
all 14269
imp 14270 89
ind 1069
spec 14269 51 4417
spec 635 1 4417
mp 635 14273 14274
intro 14275
mp 14271 14272 14276
imp 7321 532
all 14278
all 14279
imp 14280 13731
imp 14281 89
imp 14282 89
imp 372 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
spec 14292 1528 4417
s 11980
+ 14296 1
= 14297 7330
imp 14298 89
all 14299
imp 14300 89
+ 7335 11980
= 17 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 14301 14307
imp 14308 89
imp 14309 89
imp 14280 14310
imp 14311 89
imp 14312 89
imp 372 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 562 14321
s 12049
+ 14323 1
= 14324 486
imp 14325 89
all 14326
imp 14327 89
+ 491 12049
= 17 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14328 14334
imp 14335 89
imp 14336 89
imp 13532 14337
imp 14338 89
imp 14339 89
imp 372 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 1114 14348
all 14349
spec 1065 17 4417
spec 14350 5 14351
spec 14322 1 14352
mp 1035 14353 4417
mp 1062 14295 14354
intro 14355
mp 14294 4417 14356
intro 14357
gen 14358
mp 1068 4417 14359
intro 14360
dne 14361
intro 14362
gen 14363
mp 14268 14277 14364
gen 14365
mp 1071 14263 14366
intro 14367
s 5523
+ 14369 1
= 14370 7330
imp 14371 89
all 14372
imp 14373 89
+ 7335 5523
= 17 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 14374 14380
imp 14381 89
imp 14382 89
imp 14280 14383
imp 14384 89
imp 14385 89
imp 372 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 7252 1100
all 14395
all 14396
* 240 464
s 14398
+ 14399 1
= 14400 7258
imp 14401 89
all 14402
imp 14403 89
+ 7263 14398
= 17 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14404 14410
imp 14411 89
imp 14412 89
imp 14397 14413
imp 14414 89
imp 14415 89
imp 372 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
= 7 737
imp 14425 89
all 14426
imp 14427 89
* 1 737
+ 14429 5
= 377 14430
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 14428 14435
imp 14436 89
imp 14437 307
imp 7252 14438
all 14439
all 14440
imp 14441 89
imp 14412 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 867 307
imp 7197 14450
all 14451
all 14452
imp 14453 89
imp 7216 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
= 986 955
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 953 14467
imp 14468 89
imp 14469 307
imp 947 14470
all 14471
all 14472
imp 14473 89
imp 943 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
all 14482
all 14483
spec 978 5 4417
spec 14484 1 14485
spec 976 261 14486
spec 14462 1399 14487
imp 7197 1250
all 14489
all 14490
* 377 516
s 14492
+ 14493 1
= 14494 7203
imp 14495 89
all 14496
imp 14497 89
+ 7208 14492
= 17 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14498 14504
imp 14505 89
imp 14506 89
imp 14491 14507
imp 14508 89
imp 14509 89
imp 372 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 12771 1675
all 14519
all 14520
+ 4897 1
= 14522 12777
imp 14523 89
all 14524
imp 14525 89
+ 12782 4896
= 17 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14526 14532
imp 14533 89
imp 14534 89
imp 14521 14535
imp 14536 89
imp 14537 89
imp 372 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
= 112 365
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 363 14551
imp 14552 89
= 240 300
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 298 14558
imp 14559 89
= 240 1242
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 1241 14565
imp 14566 89
imp 14560 14567
imp 7197 14568
all 14569
all 14570
= 112 14499
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14498 14576
imp 14577 89
imp 14578 89
imp 14571 14579
imp 14580 89
imp 14581 89
imp 14553 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
spec 14544 5 4417
spec 14585 1 4417
= 357 7088
imp 14590 89
all 14591
imp 14592 89
* 1 7088
+ 14594 51
= 127 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14593 14600
imp 14601 89
= 430 459
imp 14603 89
all 14604
imp 14605 89
= 430 1281
imp 14607 89
all 14608
imp 14609 89
* 51 127
s 14611
= 7 14612
imp 14613 89
all 14614
imp 14615 89
* 1 14612
+ 14617 5
= 240 14618
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 14616 14623
imp 14624 89
= 7 7011
imp 14626 89
all 14627
imp 14628 89
* 1 7011
+ 14630 5
= 112 14631
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 14629 14636
imp 14637 89
imp 14625 14638
imp 14610 14639
spec 14440 0 4417
spec 14640 51 14641
spec 434 240 4417
mp 14606 14642 14643
mp 14602 14644 4417
mp 372 4417 14645
= 5 464
imp 14647 89
* 381 240
s 14649
= 1087 14650
imp 14651 89
all 14652
imp 14653 89
* 1 14650
+ 14655 1085
= 377 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14654 14661
imp 14662 89
+ 381 1
= 14664 1927
imp 14665 89
all 14666
imp 14667 89
s 261
+ 14669 1
= 14670 2349
imp 14671 89
all 14672
imp 14673 89
* 14669 377
s 14675
= 7 14676
imp 14677 89
all 14678
imp 14679 89
* 1 14676
+ 14681 5
= 464 14682
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 14680 14687
imp 14688 89
* 14669 127
s 14690
= 7 14691
imp 14692 89
all 14693
imp 14694 89
* 1 14691
+ 14696 5
= 240 14697
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 14695 14702
imp 14703 89
imp 14689 14704
imp 14674 14705
imp 962 14437
imp 12771 14707
all 14708
spec 14709 6 4417
spec 14706 12257 14710
= 14670 6
imp 14712 89
all 14713
imp 14714 89
imp 6858 14715
spec 175 6 4417
spec 14716 464 14717
mp 1165 14718 4417
mp 14668 14711 14719
= 401 986
imp 14721 89
all 14722
imp 14723 89
* 261 377
s 14725
= 7 14726
imp 14727 89
all 14728
imp 14729 89
* 1 14726
+ 14731 5
= 464 14732
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 14730 14737
imp 14738 89
= 1237 14676
imp 14740 89
all 14741
imp 14742 89
+ 14681 1235
= 464 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14743 14749
imp 14750 89
imp 14739 14751
imp 14724 14752
* 381 464
s 14754
= 1662 14755
imp 14756 89
all 14757
imp 14758 89
* 1 14755
+ 14760 1660
= 516 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
imp 14759 14766
imp 14767 89
imp 962 14768
imp 1920 14769
all 14770
spec 14771 5 4417
spec 14753 1 14772
mp 1165 14773 4417
all 14709
imp 12810 996
all 14776
all 14777
= 401 2349
imp 14779 89
all 14780
imp 14781 89
imp 348 14739
imp 14782 14783
imp 14778 14784
= 169 3276
imp 14786 89
all 14787
imp 14788 89
* 168 986
s 14790
= 7 14791
imp 14792 89
all 14793
imp 14794 89
* 1 14791
+ 14796 5
= 1234 14797
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
imp 14795 14802
imp 14803 89
imp 14804 962
imp 14789 14805
all 14806
all 14807
imp 14437 962
imp 12771 14809
imp 14808 14810
all 14811
* 168 1234
s 14813
= 7 14814
imp 14815 89
all 14816
imp 14817 89
* 1 14814
+ 14819 5
= 1659 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14818 14825
imp 14826 89
imp 14827 995
imp 852 14828
all 14829
all 14830
imp 867 995
imp 1003 14832
imp 14831 14833
all 14834
all 14835
* 168 1659
s 14837
= 7 14838
imp 14839 89
all 14840
imp 14841 89
* 1 14838
+ 14843 5
= 1995 14844
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
imp 14842 14849
imp 14850 89
= 1234 860
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 858 14856
imp 14857 89
imp 14851 14858
imp 852 14859
all 14860
all 14861
= 516 908
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 906 14867
imp 14868 89
imp 14869 14804
imp 1003 14870
imp 14862 14871
all 14872
all 14873
all 14874
* 168 1995
s 14876
= 7 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 5
= 2398 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
imp 14890 867
imp 852 14891
all 14892
all 14893
imp 1010 14827
imp 1003 14895
imp 14894 14896
all 14897
all 14898
all 14899
all 14900
= 2705 988
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 985 14906
imp 14907 89
imp 14908 867
imp 852 14909
all 14910
all 14911
= 1995 860
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 858 14917
imp 14918 89
imp 1010 14919
imp 1003 14920
imp 14912 14921
all 14922
all 14923
all 14924
all 14925
all 14926
spec 1019 240 4417
spec 14927 127 14928
spec 14901 112 14929
spec 14875 17 14930
spec 14836 1281 14931
spec 14812 5 14932
spec 14785 1 14933
mp 14775 14934 4417
mp 7252 14935 4417
mp 307 14936 4417
mp 14437 14774 14937
mp 14663 14720 14938
intro 14939
= 25 516
imp 14941 89
all 14942
imp 14943 89
imp 5989 89
imp 14945 6858
imp 121 14946
spec 210 5 4417
spec 14947 464 14948
spec 7694 464 7695
mp 7252 14950 4417
mp 14944 14949 14951
mp 14648 14952 4417
mp 1165 14940 14953
mp 1099 4417 14954
intro 14955
* 17 1234
s 14957
+ 14958 1
s 6
* 14960 127
s 14961
= 14959 14962
imp 14963 89
all 14964
imp 14965 89
* 1 14962
+ 14967 14957
= 240 14968
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 14966 14973
imp 14974 89
subst 9682 5 464 4417 9684
* 12814 127
s 14977
= 1237 14978
imp 14979 89
all 14980
imp 14981 89
* 1 14978
+ 14983 1235
= 240 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14982 14989
imp 14990 89
* 1927 112
s 14992
= 7 14993
imp 14994 89
all 14995
imp 14996 89
* 1 14993
+ 14998 5
= 127 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14997 15004
imp 15005 89
= 11268 14993
imp 15007 89
all 15008
imp 15009 89
+ 14998 464
= 127 15011
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 15010 15016
imp 15017 89
+ 1927 1
* 2349 127
s 15020
= 15019 15021
imp 15022 89
all 15023
imp 15024 89
* 1 15021
+ 15026 516
= 240 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15025 15032
imp 15033 89
= 7 15021
imp 15035 89
all 15036
imp 15037 89
+ 15026 5
= 240 15039
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 15038 15044
imp 15045 89
= 464 1
imp 15046 15047
imp 15034 15048
* 2668 240
s 15050
= 169 15051
imp 15052 89
all 15053
imp 15054 89
* 1 15051
+ 15056 17
= 377 15057
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 15055 15062
imp 15063 89
= 7 15051
imp 15065 89
all 15066
imp 15067 89
+ 15056 5
= 377 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 15068 15074
imp 15075 89
imp 15076 104
imp 15064 15077
all 15078
= 169 14726
imp 15080 89
all 15081
imp 15082 89
+ 14731 17
= 464 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 15083 15089
imp 15090 89
imp 14739 104
imp 15091 15092
all 15093
all 15094
= 516 329
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 327 15100
imp 15101 89
= 516 341
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 340 15107
imp 15108 89
imp 15109 104
imp 15102 15110
all 15111
all 15112
all 15113
spec 354 112 4417
spec 15114 17 15115
spec 15095 464 15116
spec 15079 377 15117
spec 15049 1 15118
* 1927 240
s 15120
= 11268 15121
imp 15122 89
all 15123
imp 15124 89
* 1 15121
+ 15126 464
= 377 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 15125 15132
imp 15133 89
= 15019 1927
imp 15135 89
all 15136
imp 15137 89
+ 2349 1
= 15139 2349
imp 15140 89
all 15141
imp 15142 89
* 2349 377
s 15144
= 7 15145
imp 15146 89
all 15147
imp 15148 89
* 1 15145
+ 15150 5
= 464 15151
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 15149 15156
imp 15157 89
imp 15158 15046
imp 15143 15159
spec 14709 464 4417
spec 15160 377 15161
spec 92 1281 4417
mp 15138 15162 15163
mp 15134 15164 4417
mp 15018 15119 15165
= 169 781
imp 15167 89
all 15168
imp 15169 89
* 1 781
+ 15171 17
= 240 15172
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
imp 15170 15177
imp 15178 89
subst 15179 5 464 4417 4417
mp 15006 15166 15180
subst 14991 377 1 15181 4417
subst 14975 464 5 14976 15182
mp 1099 4417 15183
intro 15184
mp 14648 14956 15185
intro 15186
dne 15187
intro 15188
intro 15189
gen 15190
gen 15191
mp 14397 4417 15192
mp 14412 15193 4417
intro 15194
mp 14415 14646 15195
intro 15196
mp 14418 14589 15197
intro 15198
mp 14587 14588 15199
intro 15200
intro 15201
mp 14441 4417 4417
intro 15203
intro 15204
mp 14443 4417 15205
intro 15206
dne 15207
mp 14441 15202 15208
intro 15209
mp 14412 4417 4417
intro 15211
intro 15212
mp 14443 4417 15213
intro 15214
dne 15215
mp 14412 15210 15216
intro 15217
mp 14444 15218 4417
mp 14546 4417 15219
intro 15220
gen 15221
mp 14446 4417 15222
intro 15223
dne 15224
mp 14518 4417 15225
intro 15226
gen 15227
mp 14449 14488 15228
intro 15229
dne 15230
intro 15231
mp 943 4417 4417
intro 15233
intro 15234
mp 1025 4417 15235
intro 15236
dne 15237
mp 943 15232 15238
intro 15239
mp 1023 4417 4417
intro 15241
intro 15242
mp 1025 4417 15243
intro 15244
dne 15245
mp 1023 15240 15246
intro 15247
mp 1026 4417 4417
intro 15249
intro 15250
mp 1028 4417 15251
intro 15252
dne 15253
mp 1026 15248 15254
intro 15255
mp 372 4417 4417
intro 15257
intro 15258
mp 1028 4417 15259
intro 15260
dne 15261
mp 372 15256 15262
intro 15263
mp 1029 15264 4417
mp 14424 4417 15265
intro 15266
gen 15267
mp 1031 4417 15268
intro 15269
dne 15270
mp 14394 4417 15271
intro 15272
gen 15273
mp 1034 4417 15274
intro 15275
dne 15276
intro 15277
gen 15278
gen 15279
gen 15280
mp 1066 14368 15281
intro 15282
* 261 464
s 15284
= 7 15285
imp 15286 89
all 15287
imp 15288 89
* 1 15285
+ 15290 5
= 516 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
imp 15298 89
all 15299
imp 995 89
all 15301
imp 15302 89
= 1234 300
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 298 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
all 15313
spec 457 377 4417
spec 15314 240 15315
spec 15303 5 15316
= 169 15285
imp 15318 89
all 15319
imp 15320 89
+ 15290 17
= 516 15322
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 15321 15327
imp 15328 89
* 238 516
s 15330
= 7 15331
imp 15332 89
all 15333
imp 15334 89
* 1 15331
+ 15336 5
= 986 15337
imp 15338 89
all 15339
imp 15340 89
imp 15341 89
imp 15335 15342
imp 15343 89
= 169 740
imp 15345 89
all 15346
imp 15347 89
* 1 740
+ 15349 17
= 377 15350
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 15348 15355
imp 15356 89
= 7 740
imp 15358 89
all 15359
imp 15360 89
+ 15349 5
= 377 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15361 15367
imp 15368 89
* 238 377
s 15370
= 169 15371
imp 15372 89
all 15373
imp 15374 89
* 1 15371
+ 15376 17
= 464 15377
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
imp 15375 15382
imp 15383 89
= 7 15371
imp 15385 89
all 15386
imp 15387 89
+ 15376 5
= 464 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 15388 15394
imp 15395 89
imp 15396 104
imp 15384 15397
* 241 464
s 15399
= 169 15400
imp 15401 89
all 15402
imp 15403 89
* 1 15400
+ 15405 17
= 516 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15404 15411
imp 15412 89
= 7 15400
imp 15414 89
all 15415
imp 15416 89
+ 15405 5
= 516 15418
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
imp 15417 15423
imp 15424 89
imp 15425 104
imp 15413 15426
all 15427
* 261 516
s 15429
= 169 15430
imp 15431 89
all 15432
imp 15433 89
* 1 15430
+ 15435 17
= 986 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15434 15441
imp 15442 89
= 7 15430
imp 15444 89
all 15445
imp 15446 89
+ 15435 5
= 986 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15447 15453
imp 15454 89
imp 15455 104
imp 15443 15456
all 15457
all 15458
= 1234 329
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 327 15464
imp 15465 89
= 1234 341
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 340 15471
imp 15472 89
imp 15473 104
imp 15466 15474
all 15475
all 15476
all 15477
spec 354 240 4417
spec 15478 127 15479
spec 15459 17 15480
spec 15428 1 15481
spec 15398 5 15482
= 401 127
imp 15484 89
all 15485
imp 15486 89
= 239 240
imp 15488 89
all 15489
imp 15490 89
imp 15344 15396
imp 15491 15492
imp 947 14805
all 15494
spec 15495 17 4417
spec 15493 1 15496
mp 15487 15497 4417
mp 15298 15498 4417
mp 15369 15483 15499
mp 15357 15500 4417
subst 15344 1 5 15501 4417
mp 15329 4417 15502
intro 15503
gen 15504
mp 15300 15317 15505
intro 15506
dne 15507
intro 15508
intro 15509
intro 15510
gen 15511
gen 15512
gen 15513
gen 15514
gen 15515
gen 15516
gen 15517
mp 1020 15283 15518
intro 15519
imp 724 683
imp 644 15521
all 15522
+ 240 17
+ 15524 1
= 15525 5
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15523 15530
imp 15531 89
imp 15532 89
imp 644 15533
imp 15534 89
imp 15535 89
all 15536
+ 377 112
+ 15538 1
= 15539 5
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 686 15544
imp 15545 89
imp 15546 89
imp 644 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
spec 696 113 4417
spec 15552 5 15553
imp 995 307
imp 515 15555
all 15556
all 15557
imp 15558 89
imp 586 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 962 915
imp 947 15568
all 15569
all 15570
imp 15571 89
all 15572
imp 10041 683
imp 644 15574
all 15575
= 1651 5
imp 15577 89
all 15578
imp 15579 89
imp 995 915
imp 515 15581
all 15582
all 15583
imp 15584 89
all 15585
imp 15586 89
imp 15580 15587
imp 15576 15588
imp 644 15589
imp 14804 915
imp 852 15591
all 15592
all 15593
imp 15594 89
all 15595
imp 15596 89
imp 10160 15597
imp 686 15598
imp 644 15599
all 15600
= 6076 5
imp 15602 89
all 15603
imp 15604 89
= 1659 860
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 858 15610
imp 15611 89
imp 15612 915
imp 852 15613
all 15614
all 15615
imp 15616 89
all 15617
imp 15618 89
imp 15605 15619
imp 686 15620
imp 644 15621
all 15622
all 15623
spec 928 127 4417
spec 15624 112 15625
spec 15601 17 15626
spec 15590 1 15627
mp 644 15628 4417
mp 15523 15629 4417
= 1493 15524
imp 15631 89
all 15632
imp 15633 89
= 1651 15538
imp 15635 89
all 15636
imp 15637 89
imp 15543 15580
imp 15638 15639
imp 108 10160
imp 6634 15641
all 15642
spec 125 127 4417
spec 15643 13988 15644
spec 15640 1 15645
= 13988 13988
spec 15632 5 4417
refl 13988
law 15649
mp 15647 15648 15650
intro 15651
mp 15634 15646 15652
mp 15529 15653 4417
mp 6787 15630 15654
= 9405 1170
imp 15656 89
all 15657
imp 15658 89
+ 1175 240
= 17 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15659 15665
imp 15666 89
imp 14804 307
imp 1165 15668
all 15669
all 15670
imp 15671 89
imp 15667 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
s 10967
= 239 15681
imp 15682 89
all 15683
imp 15684 89
* 1 15681
+ 15686 127
= 5 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 15685 15692
imp 15693 89
= 127 14430
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 14428 15699
imp 15700 89
= 112 14430
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 14428 15706
imp 15707 89
imp 15701 15708
imp 515 15709
all 15710
all 15711
imp 15712 89
imp 15694 15713
imp 15714 89
imp 15715 89
all 15716
imp 10041 772
imp 644 15718
all 15719
= 8 377
imp 15721 89
all 15722
imp 15723 89
imp 15724 838
imp 644 15725
all 15726
* 459 127
s 15728
= 169 15729
imp 15730 89
all 15731
imp 15732 89
* 1 15729
+ 15734 17
= 5 15735
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
imp 15733 15740
imp 15741 89
= 240 860
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
imp 858 15747
imp 15748 89
imp 15749 874
imp 1165 15750
all 15751
all 15752
imp 15753 89
imp 15742 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 679 15759
imp 15727 15760
imp 834 15761
imp 679 728
imp 644 15763
all 15764
= 5 15350
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 15348 15770
imp 15771 89
= 377 955
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 953 15777
imp 15778 89
= 112 955
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 953 15784
imp 15785 89
imp 15779 15786
imp 852 15787
all 15788
all 15789
imp 15790 89
imp 15772 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
imp 724 15796
imp 15765 15797
imp 720 15798
all 15799
spec 890 1 4417
spec 889 5 15801
spec 15800 112 15802
spec 15762 17 15803
mp 640 15804 4417
mp 15720 15805 4417
= 15539 17
imp 15807 89
all 15808
imp 15809 89
= 113 15538
imp 15811 89
all 15812
imp 15813 89
+ 464 127
= 128 15815
imp 15816 89
all 15817
imp 15818 89
+ 15815 1
= 15820 5
imp 15821 89
all 15822
imp 15823 89
imp 15824 900
imp 15819 15825
imp 108 6787
imp 10312 15827
all 15828
spec 125 17 4417
spec 15829 15524 15830
spec 15826 5 15831
+ 17 240
= 15833 15524
spec 15812 240 4417
spec 12284 240 12285
mp 15834 15835 15836
intro 15837
mp 15814 15832 15838
mp 15810 15839 4417
mp 117 15806 15840
= 11254 1283
imp 15842 89
all 15843
imp 15844 89
+ 1288 377
= 17 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15845 15851
imp 15852 89
imp 14827 307
imp 1277 15854
all 15855
all 15856
imp 15857 89
imp 15853 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
spec 15864 1 4417
imp 995 15708
imp 515 15868
all 15869
all 15870
imp 15871 89
imp 15694 15872
imp 15873 89
spec 15675 17 4417
mp 15694 4417 4417
= 401 516
imp 15877 89
all 15878
imp 15879 89
= 240 14732
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 14730 15885
imp 15886 89
= 127 14732
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 14730 15892
imp 15893 89
imp 15887 15894
imp 15880 15895
= 240 955
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 953 15901
imp 15902 89
imp 15779 15903
imp 1277 15904
all 15905
spec 15906 5 4417
spec 15896 1 15907
mp 515 15908 4417
* 261 986
s 15910
= 7 15911
imp 15912 89
all 15913
imp 15914 89
* 1 15911
+ 15916 5
= 1234 15917
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15915 15922
imp 15923 89
imp 15924 15887
imp 15880 15925
imp 14827 15779
imp 1277 15927
all 15928
spec 15929 5 4417
spec 15926 1 15930
mp 515 15931 4417
mp 995 15932 4417
mp 15701 15909 15933
intro 15934
intro 15935
gen 15936
gen 15937
mp 15871 15876 15938
intro 15939
mp 15874 15875 15940
intro 15941
mp 15677 15867 15942
intro 15943
intro 15944
mp 15712 4417 4417
intro 15946
intro 15947
mp 15714 4417 15948
intro 15949
dne 15950
mp 15712 15945 15951
intro 15952
intro 15876
intro 15954
mp 15714 4417 15955
intro 15956
dne 15957
mp 15694 15953 15958
intro 15959
mp 15715 15960 4417
mp 15866 4417 15961
intro 15962
gen 15963
mp 15717 15841 15964
intro 15965
dne 15966
mp 15680 4417 15967
intro 15968
gen 15969
mp 15573 15655 15970
intro 15971
dne 15972
intro 15973
mp 15529 4417 4417
intro 15975
intro 15976
mp 15531 4417 15977
intro 15978
dne 15979
mp 15529 15974 15980
intro 15981
mp 15523 4417 4417
intro 15983
intro 15984
mp 15531 4417 15985
intro 15986
dne 15987
mp 15523 15982 15988
intro 15989
mp 15532 4417 4417
intro 15991
intro 15992
mp 15534 4417 15993
intro 15994
dne 15995
mp 15532 15990 15996
intro 15997
mp 644 4417 4417
intro 15999
intro 16000
mp 15534 4417 16001
intro 16002
dne 16003
mp 644 15998 16004
intro 16005
mp 15535 16006 4417
mp 15567 4417 16007
intro 16008
gen 16009
mp 15537 15554 16010
intro 16011
dne 16012
gen 16013
gen 16014
gen 16015
gen 16016
mp 979 15520 16017
intro 16018
= 169 127
imp 16020 89
all 16021
imp 16022 89
imp 962 15708
imp 16023 16024
all 16025
all 16026
imp 16027 89
all 16028
imp 16029 89
imp 679 16030
all 16031
= 25 17
imp 16033 89
all 16034
imp 16035 89
spec 16031 5 4417
spec 92 5 4417
mp 16036 16037 16038
intro 16039
= 169 238
imp 16041 89
all 16042
imp 16043 89
imp 16044 16024
all 16045
all 16046
imp 16047 89
all 16048
imp 16049 89
imp 779 16050
imp 16031 16051
all 16052
= 2 17
imp 16054 89
all 16055
imp 16056 89
imp 376 916
all 16058
all 16059
imp 16060 89
all 16061
imp 16062 89
imp 16057 16063
ind 16031
= 0 300
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 298 16070
imp 16071 89
imp 14437 16072
imp 376 16073
all 16074
all 16075
spec 16061 0 4417
= 169 17
imp 16078 89
all 16079
imp 16080 89
spec 181 5 4417
= 401 0
imp 16083 89
all 16084
imp 16085 89
imp 97 6858
imp 16086 16087
= 239 17
imp 16089 89
all 16090
imp 16091 89
= 239 5
imp 16093 89
all 16094
imp 16095 89
imp 108 16096
imp 16092 16097
all 16098
spec 125 6 4417
spec 16099 0 16100
spec 16088 5 16101
mp 376 16102 4417
spec 97 5 4417
mp 16057 16103 16104
mp 16081 16082 16105
intro 16106
dne 16107
intro 16108
intro 16109
gen 16110
gen 16111
mp 16076 16077 16112
intro 16113
intro 16114
mp 16064 16065 16115
mp 679 4417 4417
= 169 241
imp 16118 89
all 16119
imp 16120 89
imp 995 874
imp 16121 16122
all 16123
all 16124
imp 16125 89
all 16126
imp 16127 89
imp 14739 89
all 16129
imp 962 89
all 16131
imp 16132 89
= 986 300
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 298 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
all 16143
spec 457 240 4417
spec 16144 127 16145
spec 16133 5 16146
imp 14804 15786
imp 463 16148
all 16149
all 16150
imp 16151 89
all 16152
imp 16153 89
* 238 240
s 16155
= 169 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 17
= 5 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
imp 15903 15786
imp 947 16170
all 16171
all 16172
imp 16173 89
imp 16169 16174
imp 16175 89
imp 16176 89
all 16177
imp 10041 5091
imp 644 16179
all 16180
* 241 377
s 16182
= 169 16183
imp 16184 89
all 16185
imp 16186 89
* 1 16183
+ 16188 17
= 5 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16187 16194
imp 16195 89
= 377 988
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 985 16201
imp 16202 89
= 112 988
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 985 16208
imp 16209 89
imp 16203 16210
imp 515 16211
all 16212
all 16213
imp 16214 89
imp 16196 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 10041 16220
imp 16181 16221
imp 2453 16222
imp 679 5771
imp 644 16224
all 16225
= 5 15322
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 15321 16231
imp 16232 89
= 464 14797
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 14795 16238
imp 16239 89
= 112 14797
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 14795 16245
imp 16246 89
imp 16240 16247
imp 852 16248
all 16249
all 16250
imp 16251 89
imp 16233 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 15724 16257
imp 16226 16258
imp 2341 16259
all 16260
= 516 860
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
imp 858 16266
imp 16267 89
imp 16268 874
imp 852 16269
all 16270
all 16271
imp 16272 89
imp 848 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 679 16278
imp 841 16279
imp 834 16280
all 16281
all 16282
spec 890 5 4417
spec 16283 112 16284
spec 16261 17 16285
spec 16223 1 16286
mp 720 16287 4417
= 8 464
imp 16289 89
all 16290
imp 16291 89
imp 16292 5091
imp 644 16293
spec 16294 1 4417
mp 644 16295 4417
= 128 377
imp 16297 89
all 16298
imp 16299 89
= 25 240
imp 16301 89
all 16302
imp 16303 89
imp 6787 108
imp 16304 16305
spec 125 1 4417
spec 124 112 16307
spec 16306 240 16308
mp 724 16309 4417
mp 16300 16310 4417
mp 15724 16296 16311
intro 16312
intro 16313
gen 16314
mp 731 16288 16315
= 5994 127
imp 16317 89
all 16318
imp 16319 89
imp 15605 108
imp 14944 16321
spec 124 377 16307
spec 16322 112 16323
* 238 464
s 16325
= 7 16326
imp 16327 89
all 16328
imp 16329 89
* 1 16326
+ 16331 5
= 516 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
imp 16330 16337
imp 16338 89
= 8 516
imp 16340 89
all 16341
imp 16342 89
imp 16339 16343
= 8 986
imp 16345 89
all 16346
imp 16347 89
imp 995 16348
all 16349
= 8 1234
imp 16351 89
all 16352
imp 16353 89
imp 15310 16354
all 16355
all 16356
spec 895 377 4417
spec 16357 240 16358
spec 16350 17 16359
spec 16344 1 16360
mp 14739 16361 4417
mp 16292 16324 16362
mp 16320 16363 4417
mp 724 16316 16364
imp 14827 16210
imp 7321 16366
all 16367
all 16368
imp 16369 89
all 16370
imp 16371 89
spec 16370 1 4417
= 5 240
imp 16374 89
= 401 464
imp 16376 89
all 16377
imp 16378 89
= 377 15448
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 15447 16384
imp 16385 89
= 127 15448
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 15447 16391
imp 16392 89
imp 16386 16393
imp 16379 16394
= 240 14797
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 14795 16400
imp 16401 89
imp 16240 16402
imp 1165 16403
all 16404
spec 16405 5 4417
spec 16395 1 16406
mp 947 16407 4417
* 261 1234
s 16409
= 7 16410
imp 16411 89
all 16412
imp 16413 89
* 1 16410
+ 16415 5
= 1659 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16414 16421
imp 16422 89
imp 16423 16386
imp 16379 16424
imp 14851 16240
imp 1165 16426
all 16427
spec 16428 5 4417
spec 16425 1 16429
mp 947 16430 4417
mp 14804 16431 4417
mp 15903 16408 16432
intro 16433
= 25 377
imp 16435 89
all 16436
imp 16437 89
spec 14947 240 14948
spec 7694 240 7695
mp 463 16440 4417
mp 16438 16439 16441
mp 16375 16442 4417
mp 947 16434 16443
mp 15786 4417 16444
intro 16445
* 6 516
s 16447
= 169 16448
imp 16449 89
all 16450
imp 16451 89
* 1 16448
+ 16453 17
= 127 16454
imp 16455 89
all 16456
imp 16457 89
imp 16458 89
imp 16452 16459
imp 16460 89
subst 9682 5 240 4417 9684
* 459 986
s 16463
= 7 16464
imp 16465 89
all 16466
imp 16467 89
* 1 16464
+ 16469 5
= 1234 16470
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 16468 16475
imp 16476 89
* 1281 516
s 16478
= 7 16479
imp 16480 89
all 16481
imp 16482 89
* 1 16479
+ 16484 5
= 127 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 16483 16490
imp 16491 89
= 239 16464
imp 16493 89
all 16494
imp 16495 89
+ 16469 127
= 1234 16497
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 16496 16502
imp 16503 89
* 1281 1234
s 16505
= 9405 16506
imp 16507 89
all 16508
imp 16509 89
* 1 16506
+ 16511 240
= 1659 16512
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 16510 16517
imp 16518 89
= 7 16506
imp 16520 89
all 16521
imp 16522 89
+ 16511 5
= 1659 16524
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 16523 16529
imp 16530 89
imp 16531 9598
imp 16519 16532
* 1927 1659
s 16534
= 169 16535
imp 16536 89
all 16537
imp 16538 89
* 1 16535
+ 16540 17
= 1995 16541
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
imp 16539 16546
imp 16547 89
= 7 16535
imp 16549 89
all 16550
imp 16551 89
+ 16540 5
= 1995 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
imp 16552 16558
imp 16559 89
imp 16560 104
imp 16548 16561
all 16562
* 261 1995
s 16564
= 169 16565
imp 16566 89
all 16567
imp 16568 89
* 1 16565
+ 16570 17
= 2398 16571
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 16569 16576
imp 16577 89
= 7 16565
imp 16579 89
all 16580
imp 16581 89
+ 16570 5
= 2398 16583
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
imp 16582 16588
imp 16589 89
imp 16590 104
imp 16578 16591
all 16592
all 16593
= 2705 329
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 327 16599
imp 16600 89
= 2705 341
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
imp 340 16606
imp 16607 89
imp 16608 104
imp 16601 16609
all 16610
all 16611
all 16612
spec 354 986 4417
spec 16613 516 16614
spec 16594 240 16615
spec 16563 112 16616
spec 16533 1 16617
mp 16504 16618 4417
mp 16477 16619 4417
subst 16492 112 1 16620 4417
intro 16621
* 6 1234
s 16623
= 169 16624
imp 16625 89
all 16626
imp 16627 89
* 1 16624
+ 16629 17
= 1659 16630
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
imp 16628 16635
imp 16636 89
refl 240
law 16638
subst 6053 240 5 16462 16639
subst 16637 5 240 16640 4417
mp 16477 16622 16641
subst 16461 240 5 16462 16642
mp 15786 4417 16643
intro 16644
mp 16375 16446 16645
intro 16646
dne 16647
intro 16648
intro 16649
gen 16650
gen 16651
mp 16151 16373 16652
intro 16653
intro 16654
mp 16173 4417 4417
intro 16656
intro 16657
mp 16175 4417 16658
intro 16659
dne 16660
mp 16173 16655 16661
intro 16662
mp 16169 4417 4417
intro 16664
intro 16665
mp 16175 4417 16666
intro 16667
dne 16668
mp 16169 16663 16669
intro 16670
mp 16176 16671 4417
mp 16372 4417 16672
intro 16673
gen 16674
mp 16178 16365 16675
intro 16676
dne 16677
mp 16154 4417 16678
intro 16679
gen 16680
mp 16130 16147 16681
intro 16682
dne 16683
mp 16128 4417 16684
intro 16685
gen 16686
mp 16029 16117 16687
intro 16688
dne 16689
intro 16690
= 25 168
imp 16692 89
all 16693
imp 16694 89
imp 186 108
imp 16695 16696
spec 124 193 16307
spec 16697 17 16698
spec 102 1 4417
mp 102 16699 16700
mp 779 16701 4417
mp 679 16691 16702
intro 16703
intro 16704
gen 16705
mp 16053 16116 16706
mp 16032 16040 16707
intro 16708
intro 16709
intro 16710
gen 16711
gen 16712
gen 16713
gen 16714
mp 929 16019 16715
intro 16716
mp 304 4417 4417
intro 16718
intro 16719
mp 306 4417 16720
intro 16721
dne 16722
+ 5 299
= 16724 127
spec 16302 299 4417
* 5 323
+ 17 16727
= 16728 1
subst 6046 127 300 4417 9567
spec 8327 299 8328
subst 16729 300 127 16730 16731
mp 16725 16726 16732
intro 16733
mp 16304 4417 16734
intro 16735
gen 16736
mp 303 16723 16737
intro 16738
dne 16739
intro 16740
gen 16741
gen 16742
gen 16743
gen 16744
mp 896 16717 16745
intro 16746
* 6 240
s 16748
* 16749 1
* 16156 17
s 16751
= 16750 16752
imp 16753 89
all 16754
imp 16755 89
imp 7682 16756
all 16757
imp 16758 89
all 16759
imp 204 728
imp 644 16761
all 16762
* 6 377
s 16764
* 16765 1
* 14726 17
s 16767
= 16766 16768
imp 16769 89
all 16770
imp 16771 89
imp 779 16772
all 16773
imp 16774 89
all 16775
imp 16776 89
imp 16763 16777
imp 720 16778
spec 796 17 4417
spec 16779 5 16780
mp 834 16781 4417
mp 841 16782 4417
= 401 16156
imp 16784 89
all 16785
imp 16786 89
+ 16161 112
= 5 16788
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 16787 16793
imp 16794 89
imp 962 15786
imp 947 16796
all 16797
all 16798
imp 16799 89
imp 16795 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
* 323 5
s 16806
* 322 240
+ 16808 17
* 16807 16809
+ 240 16810
= 16811 329
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 327 16816
imp 16817 89
* 16183 112
s 16819
* 16182 464
+ 16821 127
* 16820 16822
+ 464 16823
= 16824 860
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 858 16829
imp 16830 89
imp 867 16831
imp 852 16832
all 16833
all 16834
imp 16835 89
imp 16818 16836
imp 16837 89
s 308
* 293 127
+ 16840 5
* 16839 16841
+ 127 16842
spec 16803 16843 4417
= 25 322
imp 16845 89
all 16846
imp 16847 89
imp 121 7693
spec 175 5 4417
spec 16849 293 16850
= 128 322
imp 16852 89
all 16853
imp 16854 89
imp 6787 121
imp 10274 16856
imp 108 900
imp 1314 16858
all 16859
spec 125 5 4417
spec 16860 112 16861
spec 16857 293 16862
mp 10037 16863 4417
+ 14611 1
= 16865 322
imp 16866 89
all 16867
imp 16868 89
= 128 14611
imp 16870 89
all 16871
imp 16872 89
* 51 240
= 1493 16874
imp 16875 89
all 16876
imp 16877 89
+ 16874 1
= 16879 5
imp 16880 89
all 16881
imp 16882 89
imp 16883 6787
imp 16878 16884
imp 108 15580
imp 6616 16886
all 16887
spec 125 112 4417
spec 16888 7087 16889
spec 16885 293 16890
= 112 7087
imp 9598 6787
spec 110 112 4417
spec 16893 7087 16894
= 1 14611
spec 56 112 4417
refl 7087
law 16898
subst 16896 7087 112 16897 16899
mp 16892 16895 16900
mp 16873 16891 16901
= 128 127
imp 16903 89
all 16904
imp 16905 89
= 430 261
imp 16907 89
all 16908
imp 16909 89
= 430 238
imp 16911 89
all 16912
imp 16913 89
= 16879 246
imp 16915 89
all 16916
imp 16917 89
imp 6787 16918
imp 16914 16919
= 430 241
imp 16921 89
all 16922
imp 16923 89
+ 7010 1
= 16925 536
imp 16926 89
all 16927
imp 16928 89
imp 108 16929
imp 16924 16930
all 16931
= 16925 148
imp 16933 89
all 16934
imp 16935 89
imp 108 16936
imp 834 16937
all 16938
all 16939
spec 157 51 4417
spec 16940 168 16941
spec 16932 112 16942
spec 16920 112 16943
spec 434 17 4417
mp 16910 16944 16945
spec 92 112 4417
mp 16906 16946 16947
mp 16869 16902 16948
mp 16855 16864 16949
mp 16848 16851 16950
mp 327 4417 16951
* 1 16841
+ 16953 127
* 16954 294
+ 16955 5
= 16843 16956
spec 16813 16954 4417
s 811
* 16959 16809
+ 240 16960
* 1 16809
+ 16962 240
* 16963 323
+ 16964 17
= 16961 16965
* 16156 1
s 16967
* 16155 377
+ 16969 5
* 16968 16970
+ 377 16971
* 1 16970
+ 16973 377
* 16974 16156
+ 16975 5
= 16972 16976
all 16977
* 16183 1
s 16979
* 16182 17
+ 16981 5
* 16980 16982
+ 17 16983
* 1 16982
+ 16985 17
* 16986 16183
+ 16987 5
= 16984 16988
all 16989
all 16990
spec 809 293 4417
spec 16991 127 16992
spec 16978 5 16993
spec 16966 1 16994
mp 16957 16958 16995
intro 16996
mp 16815 16952 16997
intro 16998
mp 16818 4417 16999
* 854 1
= 17001 16823
imp 17002 89
all 17003
imp 17004 89
* 15285 1
= 17006 5
imp 17007 89
all 17008
imp 17009 89
+ 516 5
= 17011 15322
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
imp 15321 17016
imp 17017 89
imp 17010 17018
imp 15329 17019
+ 16969 112
* 16752 17021
= 169 15331
imp 17023 89
all 17024
imp 17025 89
+ 15336 17
= 986 17027
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
imp 17026 17032
imp 17033 89
* 15331 1
= 17035 5
imp 17036 89
all 17037
imp 17038 89
+ 986 5
= 17040 17027
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17026 17045
imp 17046 89
imp 17039 17047
imp 17034 17048
all 17049
= 169 15911
imp 17051 89
all 17052
imp 17053 89
+ 15916 17
= 1234 17055
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 17054 17060
imp 17061 89
* 15911 1
= 17063 5
imp 17064 89
all 17065
imp 17066 89
+ 1234 5
= 17068 17055
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 17054 17073
imp 17074 89
imp 17067 17075
imp 17062 17076
all 17077
all 17078
= 1659 329
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 327 17084
imp 17085 89
+ 1659 5
= 17087 329
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 327 17092
imp 17093 89
imp 815 17094
imp 17086 17095
all 17096
all 17097
all 17098
spec 829 377 4417
spec 17099 240 17100
spec 17079 5 17101
spec 17050 1 17102
spec 17020 17022 17103
mp 867 17104 4417
= 17001 16820
imp 17106 89
all 17107
imp 17108 89
* 459 464
s 17110
* 17111 127
s 17112
= 17006 17113
imp 17114 89
all 17115
imp 17116 89
* 17113 5
= 17006 17118
imp 17119 89
all 17120
imp 17121 89
imp 17117 17122
= 17035 17
imp 17124 89
all 17125
imp 17126 89
= 17035 69
imp 17128 89
all 17129
imp 17130 89
imp 17127 17131
all 17132
spec 664 16749 4417
spec 17133 16752 17134
spec 17123 17021 17135
= 7 377
imp 17137 89
all 17138
imp 17139 89
* 6 464
s 17141
* 17142 1
= 17143 17113
imp 17144 89
all 17145
imp 17146 89
imp 17140 17147
spec 17148 5 4417
mp 852 17149 4417
mp 17109 17136 17150
mp 17005 17105 17151
intro 17152
intro 17153
gen 17154
gen 17155
mp 16835 17000 17156
intro 17157
mp 16838 16844 17158
intro 17159
mp 16805 4417 17160
intro 17161
gen 17162
mp 16760 16783 17163
intro 17164
dne 17165
intro 17166
intro 17167
intro 17168
gen 17169
gen 17170
gen 17171
gen 17172
mp 891 16747 17173
intro 17174
mp 327 4417 4417
intro 17176
intro 17177
mp 335 4417 17178
intro 17179
dne 17180
mp 327 4417 17181
mp 333 4417 4417
intro 17183
intro 17184
mp 335 4417 17185
intro 17186
dne 17187
+ 377 17
= 17189 16788
imp 17190 89
all 17191
imp 17192 89
= 16967 17
imp 17194 89
all 17195
+ 464 112
+ 16188 127
= 17197 17198
imp 17199 89
all 17200
imp 17201 89
* 8 16156
+ 17203 112
= 17189 17204
spec 17200 8 4417
* 18 16183
+ 17207 127
= 12283 17208
* 5 16156
+ 17210 112
refl 377
law 17212
subst 6115 377 17211 4417 17213
* 17 16183
+ 17215 127
+ 17216 1
= 17217 17208
* 16183 5
= 1 17219
refl 16967
law 17221
subst 17220 16967 17 4417 17222
subst 2274 17 16967 17223 6171
+ 17216 17219
= 17225 1
* 1 9592
+ 605 112
+ 9604 17228
+ 5 17229
+ 9624 17230
+ 17227 17231
+ 1 17232
= 1 17208
= 17208 1
+ 9604 605
+ 5 17236
+ 9624 17237
+ 17227 17238
+ 1 17239
+ 17240 112
* 5 9595
* 17 9595
+ 17243 9607
+ 17 17244
+ 378 17245
+ 17242 17246
+ 5 17247
+ 17248 127
= 17249 1
+ 17239 112
+ 1 17251
+ 17247 127
+ 5 17253
= 17254 8
= 17253 1
+ 17238 112
+ 17227 17257
+ 17246 127
+ 17242 17259
+ 17242 1
= 17260 17261
= 17259 1
+ 17237 112
+ 9624 17264
+ 17245 127
+ 378 17266
= 17267 11780
= 17266 1
+ 17236 112
+ 5 17270
+ 17244 127
+ 17 17272
= 17273 25
+ 17244 1
+ 17243 11850
= 17275 17276
* 377 464
* 112 17278
+ 17279 5
+ 17280 1
+ 17279 8
= 17281 17282
all 17283
spec 23 9604 4417
spec 17284 605 17285
spec 17277 112 17286
refl 17271
law 17288
subst 17274 17270 17229 17287 17289
+ 17245 1
+ 17 17275
= 17291 17292
+ 112 8
= 159 17294
all 17295
spec 23 5 4417
spec 17296 17236 17297
spec 17293 112 17298
subst 17269 17271 17230 17290 17299
refl 17265
law 17301
subst 17268 17264 17230 17300 17302
+ 17246 1
+ 378 17291
= 17304 17305
+ 12000 1
+ 11999 8
= 17307 17308
all 17309
spec 23 9624 4417
spec 17310 17237 17311
spec 17306 112 17312
subst 17263 17265 17231 17303 17313
refl 17258
law 17315
subst 17262 17257 17231 17314 17316
+ 17247 1
+ 17242 17304
= 17318 17319
* 17 17278
+ 17321 5
+ 17322 1
+ 17321 8
= 17323 17324
all 17325
spec 23 17227 4417
spec 17326 17238 17327
spec 17320 112 17328
subst 17256 17258 17232 17317 17329
refl 17252
law 17331
subst 17255 17251 17232 17330 17332
+ 17248 1
+ 5 17318
= 17334 17335
spec 23 1 4417
spec 22 17239 17337
spec 17336 112 17338
subst 17250 17252 17233 17333 17339
= 17208 11204
= 17207 1
+ 9592 240
+ 51 17343
* 13 17344
+ 5 17
+ 9595 377
+ 51 17347
* 17346 17348
= 17349 1
+ 17227 9624
+ 1 17351
+ 17352 17237
+ 17242 378
+ 5 17354
+ 17355 17245
= 17356 1
+ 17351 17237
+ 1 17358
+ 17354 17245
+ 5 17360
= 17361 8
+ 17354 1
+ 17242 11780
= 17363 17364
spec 17326 9624 17327
spec 17365 17237 17366
refl 17359
law 17368
subst 17362 17358 17239 17367 17369
+ 17355 1
+ 5 17363
= 17371 17372
spec 22 17351 17337
spec 17373 17237 17374
subst 17357 17359 17240 17370 17375
* 1 17344
* 5 17344
+ 17377 17378
* 5 17348
* 17 17348
+ 17380 17381
= 17382 1
+ 17352 17378
+ 17355 17381
= 17385 17371
= 17381 1
* 5 17343
+ 8330 17388
* 17 17347
+ 8332 17390
= 17391 1
+ 5 17388
+ 17 17390
= 17394 25
+ 9595 1
* 17 17396
+ 17243 70
= 17397 17398
spec 8357 9592 8358
spec 17399 240 17400
refl 17393
law 17402
subst 17395 17388 17236 17401 17403
+ 1 17390
= 17391 17405
refl 17389
law 17407
subst 17406 8330 5 8346 17408
subst 17392 17393 17237 17404 17409
spec 8353 17343 8359
subst 17387 17389 17237 17410 17411
refl 17384
law 17413
subst 17386 17378 17237 17412 17414
+ 1 17381
= 17382 17416
= 17380 1
* 1 17343
+ 52 17419
* 5 17347
+ 8330 17421
= 17422 1
+ 1 17419
+ 5 17421
= 17425 8
* 5 17396
+ 17242 59
= 17427 17428
spec 74 1 4417
spec 73 9592 17430
spec 17429 240 17431
refl 17424
law 17433
subst 17426 17419 17351 17432 17434
+ 1 17421
= 17422 17436
spec 53 1 4417
refl 17420
law 17439
subst 17437 52 1 17438 17440
subst 17423 17424 17352 17435 17441
= 8322 8331
spec 73 51 17430
spec 17443 17343 17444
subst 17418 17420 17352 17442 17445
refl 17379
law 17447
subst 17417 17377 17352 17446 17448
subst 17383 17384 17353 17415 17449
* 17346 1
+ 59 70
= 17451 17452
spec 80 1 4417
spec 79 5 17454
spec 17453 17344 17455
subst 17350 17379 17353 17450 17456
subst 17350 17353 17240 17376 17457
* 13 16156
* 17346 16183
= 17460 17451
= 16183 1
+ 17343 51
+ 17347 51
= 17464 1
+ 51 240
+ 9592 17466
+ 9595 430
+ 51 17396
= 17468 17469
+ 17278 8
+ 17278 1
+ 5 17472
= 17471 17473
all 17474
spec 34 9592 4417
spec 17475 51 17476
spec 17470 240 17477
+ 9592 1963
+ 9595 1924
= 17480 17396
spec 12355 51 12356
refl 17479
law 17483
subst 17481 1963 17466 17482 17484
+ 17347 1
+ 9595 1651
= 17486 17487
+ 17278 5
+ 17489 1
= 17490 17471
all 17491
spec 23 9592 4417
spec 17492 240 17493
spec 17488 51 17494
subst 17465 17479 17467 17485 17495
subst 17465 17467 17344 17478 17496
s 17343
= 1 17464
+ 17343 0
s 17500
+ 17347 0
s 17502
= 17503 193
add0 17343
law 17505
refl 17501
law 17507
subst 17504 17500 17343 17506 17508
addS 17343 0
law 17510
subst 17465 17501 17498 17509 17511
refl 17463
law 17513
subst 17499 17463 17498 17512 17514
= 16183 193
= 16182 1
* 11172 240
* 17466 377
= 17519 1
+ 240 9592
spec 12355 9592 12356
+ 16874 9592
* 51 377
+ 17524 9595
+ 1 9595
= 17525 17526
spec 56 240 4417
refl 17523
law 17529
subst 17527 16874 240 17528 17530
* 17466 1
+ 55 1268
= 17532 17533
spec 11197 127 11198
spec 17534 240 17535
subst 17520 17523 17521 17531 17536
subst 17520 17521 17343 17522 17537
= 16182 7356
= 241 1
= 1 1963
= 1963 1
= 13594 193
add0 127
law 17544
refl 11213
law 17546
subst 17543 11212 127 17545 17547
addS 127 0
law 17549
subst 17542 11213 238 17548 17550
refl 2466
law 17552
subst 17541 2466 238 17551 17553
subst 17540 2466 11172 13981 17554
refl 16155
law 17556
subst 17539 238 11172 17555 17557
subst 17517 17518 17343 17538 17558
refl 16156
law 17560
subst 17516 16155 17343 17559 17561
subst 17462 17498 17463 17515 17562
subst 17462 17463 17344 17497 17563
refl 17459
law 17565
subst 17461 16156 17344 17564 17566
= 17207 16188
spec 8327 1 8328
refl 17203
law 17570
subst 17568 8 13 17569 17571
subst 17342 17459 17345 17567 17572
subst 17342 17345 17240 17458 17573
refl 17204
law 17575
subst 17341 17203 17240 17574 17576
subst 17235 17241 17233 17340 17577
subst 17234 17204 17233 17578 17576
+ 17230 17352
+ 9607 127
+ 17243 17581
+ 17 17582
+ 17583 17355
= 17584 1
+ 9624 17229
+ 17227 17586
+ 1 17587
+ 5 17588
+ 378 17582
+ 17242 17590
+ 5 17591
+ 17 17592
= 17593 1
+ 5 17587
+ 1 17595
+ 17 17591
+ 5 17597
= 17598 8
= 17597 1
+ 5 17586
+ 17227 17601
+ 17 17590
+ 17242 17603
= 17604 17261
+ 17 11780
+ 378 25
= 17606 17607
+ 5 113
= 17294 17609
all 17610
spec 34 5 4417
spec 17611 9624 17612
spec 17608 17229 17613
refl 17602
law 17615
subst 17605 17601 17231 17614 17616
+ 17 17261
+ 17242 25
= 17618 17619
spec 17611 17227 17612
spec 17620 17586 17621
subst 17600 17602 17232 17617 17622
refl 17596
law 17624
subst 17599 17595 17232 17623 17625
spec 17611 1 17612
spec 32 17587 17627
subst 17594 17596 17233 17626 17628
+ 17229 17352
+ 5 17630
+ 17582 17355
+ 17 17632
= 17633 25
= 17632 1
+ 9624 17228
+ 17227 17636
+ 1 17637
+ 9604 17638
+ 378 17581
+ 17242 17640
+ 5 17641
+ 17243 17642
= 17643 1
+ 9604 17637
+ 1 17645
+ 17243 17641
+ 5 17647
= 17648 8
= 17647 1
+ 9604 17636
+ 17227 17651
+ 17243 17640
+ 17242 17653
= 17654 17261
+ 17243 11780
+ 17243 1
+ 378 17657
= 17656 17658
+ 17279 1
+ 5 17660
= 17282 17661
all 17662
spec 34 9604 4417
spec 17663 9624 17664
spec 17659 17228 17665
refl 17652
law 17667
subst 17655 17651 17586 17666 17668
+ 17243 17261
+ 17242 17657
= 17670 17671
spec 17663 17227 17664
spec 17672 17636 17673
subst 17650 17652 17587 17669 17674
refl 17646
law 17676
subst 17649 17645 17587 17675 17677
+ 17243 8
+ 5 17657
= 17679 17680
spec 17663 1 17664
spec 17681 17637 17682
subst 17644 17646 17588 17678 17683
+ 17228 17352
+ 9604 17685
+ 17581 17355
+ 17243 17687
= 17688 17657
= 17687 1
+ 17227 11743
+ 1 17691
+ 605 17692
+ 17242 11745
+ 5 17694
+ 9607 17695
= 17696 1
+ 605 17691
+ 1 17698
+ 9607 17694
+ 5 17700
= 17701 8
= 17700 1
+ 605 11743
+ 17227 17704
+ 9607 11745
+ 17242 17706
= 17707 17261
+ 9607 11780
+ 378 11850
= 17709 17710
+ 12049 8
+ 12049 1
+ 5 17713
= 17712 17714
all 17715
spec 34 605 4417
spec 17716 9624 17717
spec 17711 112 17718
refl 17705
law 17720
subst 17708 17704 17636 17719 17721
+ 9607 17261
+ 17242 11850
= 17723 17724
spec 17716 17227 17717
spec 17725 11743 17726
subst 17703 17705 17637 17722 17727
refl 17699
law 17729
subst 17702 17698 17637 17728 17730
+ 9607 8
+ 5 11850
= 17732 17733
spec 17716 1 17717
spec 17734 17691 17735
subst 17697 17699 17638 17731 17736
+ 112 17352
+ 605 17738
+ 127 17355
+ 9607 17740
= 17741 11850
= 17740 1
+ 112 17351
+ 1 17744
+ 127 17354
+ 5 17746
= 17747 8
= 17746 1
+ 17227 11794
+ 127 378
+ 17242 17751
= 17752 17261
refl 17750
law 17754
subst 17753 11794 11743 11795 17755
+ 127 17261
+ 17242 128
= 17757 17758
+ 240 8
+ 5 1493
= 17760 17761
all 17762
spec 34 112 4417
spec 17763 17227 17764
spec 17759 9624 17765
subst 17749 17750 17691 17756 17766
refl 17745
law 17768
subst 17748 17744 17691 17767 17769
spec 17763 1 17764
spec 13973 17351 17771
subst 17743 17745 17692 17770 17772
refl 17739
law 17774
subst 17742 17738 17692 17773 17775
+ 17581 1
+ 9607 128
= 17777 17778
+ 12050 1
= 17780 17712
all 17781
spec 23 605 4417
spec 17782 112 17783
spec 17779 17352 17784
subst 17690 17739 17693 17776 17785
subst 17690 17693 17638 17737 17786
refl 17686
law 17788
subst 17689 17685 17638 17787 17789
+ 17582 1
+ 17243 17777
= 17791 17792
spec 17284 17228 17285
spec 17793 17352 17794
subst 17635 17686 17639 17790 17795
subst 17635 17639 17588 17684 17796
refl 17631
law 17798
subst 17634 17630 17588 17797 17799
+ 17583 1
+ 17 17791
= 17801 17802
spec 17296 17229 17297
spec 17803 17352 17804
subst 17585 17631 17589 17800 17805
subst 17585 17589 17233 17629 17806
+ 17230 16967
+ 17583 17219
= 17809 17801
= 17219 1
* 17344 1
* 17348 5
= 17813 1
* 17343 1
+ 55 17815
* 17347 5
+ 358 17817
= 17818 1
+ 1 17815
+ 5 17817
= 17821 8
= 17817 1
+ 13164 1268
* 9595 5
+ 17825 1415
= 17826 1
+ 17227 1268
+ 17242 1415
= 17829 17261
refl 17828
law 17831
subst 17830 1268 9624 11717 17832
+ 1 1415
= 17826 17834
= 17825 1
* 127 9624
* 240 378
= 17838 1
* 8106 240
* 605 1
* 5 1268
= 17841 17842
spec 85 127 7452
spec 17843 240 17844
* 1363 240
* 1329 377
= 17847 7356
spec 9625 1 9626
refl 17846
law 17850
subst 17848 1363 8106 17849 17851
= 1 17847
spec 9637 1 9638
spec 13150 240 17854
subst 17853 17846 17837 17855 17851
subst 17839 17846 17840 17852 17856
subst 17839 17840 17227 17845 17857
* 240 1415
= 17859 1268
refl 13165
law 17861
subst 17860 1268 9624 11717 17862
spec 9653 1 9654
subst 17836 13165 17837 17863 17864
subst 17836 17837 17227 17858 17865
refl 17824
law 17867
subst 17835 13164 17227 17866 17868
subst 17827 17828 17351 17833 17869
* 17347 1
+ 9651 1417
= 17871 17872
* 17489 1
* 17278 1
+ 17875 59
= 17874 17876
all 17877
spec 80 9592 4417
spec 17878 240 17879
spec 17873 1 17880
subst 17823 17824 17351 17870 17881
refl 17820
law 17883
subst 17822 17815 17351 17882 17884
+ 1 17817
= 17818 17886
refl 17816
law 17888
subst 17887 55 1 6973 17889
subst 17819 17820 17352 17885 17890
* 17348 1
+ 55 17871
= 17892 17893
spec 11197 17343 11198
spec 17894 1 17895
subst 17814 17816 17352 17891 17896
= 17219 64
subst 17898 16156 17344 17564 17222
subst 17811 17812 17352 17897 17899
refl 17808
law 17901
subst 17810 16967 17352 17900 17902
+ 1 17219
= 17225 17904
= 17216 1
= 17216 11204
= 17215 1
= 17215 70
refl 17210
law 17910
subst 17909 16156 17344 17564 17911
subst 17908 17378 17237 17412 17912
refl 17211
law 17914
subst 17907 17210 17237 17913 17915
subst 17906 17264 17230 17300 17916
+ 17211 16967
refl 17918
law 17919
subst 17905 17211 17230 17917 17920
subst 17226 17808 17580 17903 17921
subst 17226 17580 17233 17807 17922
subst 17226 17233 17204 17579 17923
subst 17218 16967 17 17224 17924
subst 17209 17211 377 17214 17925
mp 17205 17206 17926
intro 17927
mp 17202 4417 17928
intro 17929
gen 17930
mp 17196 4417 17931
intro 17932
dne 17933
mp 17193 4417 17934
intro 17935
gen 17936
mp 332 17188 17937
intro 17938
dne 17939
mp 820 17182 17940
intro 17941
intro 17942
intro 17943
gen 17944
gen 17945
gen 17946
gen 17947
gen 17948
mp 830 17175 17949
intro 17950
+ 8607 17
* 930 17952
+ 112 17953
= 17954 1
* 1 8097
* 1 1401
* 112 112
* 17 17958
* 1 17959
+ 17 1401
+ 5 17961
+ 17960 17962
+ 17957 17963
+ 17956 17964
+ 64 17965
* 5 17952
+ 17967 112
* 17968 238
+ 17969 17
= 1 17970
= 17970 1
+ 17960 17961
+ 17957 17973
+ 17956 17974
+ 64 17975
+ 17976 5
* 5 1399
* 127 127
* 112 17979
* 5 17980
+ 112 2052
+ 17981 17982
+ 13126 17983
+ 17978 17984
+ 7431 17985
+ 17986 17
= 17987 1
+ 17975 5
+ 64 17989
+ 17985 17
+ 7431 17991
+ 7431 1
= 17992 17993
= 17991 1
+ 17974 5
+ 17956 17996
+ 17984 17
+ 17978 17998
+ 17978 1
= 17999 18000
= 17998 1
+ 17973 5
+ 17957 18003
+ 17983 17
+ 13126 18005
+ 13126 1
= 18006 18007
= 18005 1
+ 17961 5
+ 17960 18010
+ 17982 17
+ 17981 18012
+ 17981 1
= 18013 18014
= 18012 1
+ 5 1401
+ 17 18017
+ 112 25
+ 17 113
= 18019 18020
spec 13974 5 13975
spec 18021 1401 18022
+ 1401 5
+ 17 18024
+ 2052 17
+ 112 18026
= 18027 113
spec 11694 5 11695
refl 18025
law 18030
subst 18028 18024 18017 18029 18031
+ 17982 1
+ 112 11692
= 18033 18034
spec 13991 1401 13992
spec 18035 5 18036
subst 18016 18025 18018 18032 18037
subst 18016 18018 17962 18023 18038
refl 18011
law 18040
subst 18015 18010 17962 18039 18041
+ 17983 1
+ 17981 18033
= 18043 18044
* 240 240
* 127 18046
* 17 18047
+ 18048 5
+ 18049 1
+ 18048 8
= 18050 18051
all 18052
spec 23 17960 4417
spec 18053 17961 18054
spec 18045 5 18055
subst 18009 18011 17963 18042 18056
refl 18004
law 18058
subst 18008 18003 17963 18057 18059
+ 17984 1
+ 13126 18043
= 18061 18062
* 17 9592
+ 18064 5
+ 18065 1
+ 18064 8
= 18066 18067
all 18068
spec 23 17957 4417
spec 18069 17973 18070
spec 18063 5 18071
subst 18002 18004 17964 18060 18072
refl 17997
law 18074
subst 18001 17996 17964 18073 18075
+ 17985 1
+ 17978 18061
= 18077 18078
* 17 1036
+ 18080 5
+ 18081 1
+ 18080 8
= 18082 18083
all 18084
spec 23 17956 4417
spec 18085 17974 18086
spec 18079 5 18087
subst 17995 17997 17965 18076 18088
refl 17990
law 18090
subst 17994 17989 17965 18089 18091
+ 17986 1
+ 7431 18077
= 18093 18094
+ 18024 1
+ 1401 8
= 18096 18097
all 18098
spec 23 64 4417
spec 18099 17975 18100
spec 18095 5 18101
subst 17988 17990 17966 18092 18102
= 17970 42
= 17969 1
+ 17957 17
+ 64 18106
* 18107 11170
+ 13126 112
+ 7431 18109
* 18110 11172
= 18111 1
+ 64 17956
+ 18113 17974
+ 7431 17978
+ 18115 1
+ 7431 18000
= 18116 18117
spec 18099 17956 18100
spec 18118 17974 18119
* 64 11170
* 18106 11170
+ 18121 18122
* 7431 11172
* 18109 11172
+ 18124 18125
= 18126 1
+ 18113 18122
+ 18115 18125
= 18129 18116
= 18125 1
+ 17957 17960
+ 18132 17961
+ 13126 17981
+ 18134 1
+ 13126 18014
= 18135 18136
spec 18069 17960 18070
spec 18137 17961 18138
* 17957 11170
* 17 11170
+ 18140 18141
* 13126 11172
* 112 11172
+ 18143 18144
= 18145 1
+ 18132 18141
+ 18134 18144
= 18148 18135
= 18144 1
+ 8332 1401
* 112 51
+ 18152 2052
= 18153 11693
spec 53 17 4417
refl 18151
law 18156
subst 18154 8332 17 18155 18157
* 112 430
+ 18152 653
= 18159 18160
spec 11787 51 11788
spec 18161 112 18162
subst 18150 18151 17961 18158 18163
refl 18147
law 18165
subst 18149 18141 17961 18164 18166
+ 1 18144
= 18145 18168
= 18143 1
* 17957 51
* 17957 112
+ 18171 18172
* 13126 51
* 13126 127
+ 18174 18175
= 18176 1
+ 17957 18172
+ 13126 18175
= 18179 18007
= 18175 1
* 1401 112
* 1 18182
* 2052 127
* 5 18184
= 18185 59
* 112 1363
= 2053 18187
spec 11770 112 11771
spec 18188 112 18189
refl 18183
law 18191
subst 18186 18182 17959 18190 18192
* 13126 1
* 5 2053
= 18194 18195
spec 85 1401 7452
spec 18196 112 18197
subst 18181 18183 17960 18193 18198
refl 18178
law 18200
subst 18180 18172 17960 18199 18201
+ 1 18175
= 18176 18203
spec 53 17957 4417
refl 18173
law 18206
subst 18204 18171 17957 18205 18207
subst 18177 18178 18132 18202 18208
* 13126 430
+ 18174 18194
= 18210 18211
* 18064 8
* 18064 5
* 18064 1
+ 18214 18215
= 18213 18216
all 18217
spec 74 17957 4417
spec 18218 51 18219
spec 18212 112 18220
subst 18170 18173 18132 18209 18221
refl 18142
law 18223
subst 18169 18140 18132 18222 18224
subst 18146 18147 18133 18167 18225
* 18109 1
+ 18194 653
= 18227 18228
* 18065 1
+ 18215 59
= 18230 18231
all 18232
spec 80 17957 4417
spec 18233 17 18234
spec 18229 11170 18235
subst 18131 18142 18133 18226 18236
subst 18131 18133 17974 18139 18237
refl 18128
law 18239
subst 18130 18122 17974 18238 18240
+ 1 18125
= 18126 18242
= 18124 1
* 64 51
* 64 112
+ 18245 18246
* 7431 51
* 7431 127
+ 18248 18249
= 18250 1
+ 64 18246
+ 7431 18249
= 18253 17993
* 7431 1
* 5 70
= 18255 18256
spec 85 5 7452
spec 18257 112 18258
refl 18252
law 18260
subst 18254 18246 17956 18259 18261
+ 1 18249
= 18250 18263
spec 53 64 4417
refl 18247
law 18266
subst 18264 18245 64 18265 18267
subst 18251 18252 18113 18262 18268
* 7431 430
+ 18248 18255
= 18270 18271
* 1401 8
* 1401 5
+ 18274 11827
= 18273 18275
all 18276
spec 74 64 4417
spec 18277 51 18278
spec 18272 112 18279
subst 18244 18247 18113 18269 18280
refl 18123
law 18282
subst 18243 18121 18113 18281 18283
subst 18127 18128 18114 18241 18284
* 18110 1
+ 18255 18227
= 18286 18287
* 18024 1
+ 11827 59
= 18289 18290
all 18291
spec 80 64 4417
spec 18292 18106 18293
spec 18288 11170 18294
subst 18112 18123 18114 18285 18295
subst 18112 18114 17976 18120 18296
* 18107 261
* 18110 238
= 18299 18286
refl 18298
law 18301
subst 18300 261 11170 11226 18302
* 1 238
= 17969 18304
= 17968 1
+ 64 17957
+ 18307 17
+ 7431 13126
+ 18309 1
+ 7431 18007
= 18310 18311
spec 18099 17957 18100
spec 18312 17 18313
= 17968 12283
= 17967 1
* 1 18017
* 5 25
+ 7431 59
= 18318 18319
spec 73 5 17430
spec 18320 1401 18321
= 17967 59
= 17952 1
= 17952 42
refl 799
law 18326
subst 18325 709 1401 11965 18327
subst 18324 18024 18017 18029 18328
refl 802
law 18330
subst 18323 799 18017 18329 18331
subst 18316 18317 18307 18322 18332
refl 803
law 18334
subst 18315 802 18307 18333 18335
subst 18306 18308 18107 18314 18336
refl 804
law 18338
subst 18305 803 18107 18337 18339
subst 18105 18298 18108 18303 18340
subst 18105 18108 17976 18297 18341
refl 805
law 18343
subst 18104 804 17976 18342 18344
subst 17972 17977 17966 18103 18345
subst 17971 805 17966 18346 18344
+ 17960 18017
+ 17957 18348
+ 17956 18349
+ 64 18350
+ 17 18351
+ 17 2052
+ 17981 18353
+ 13126 18354
+ 17978 18355
+ 7431 18356
+ 112 18357
= 18358 1
+ 17 18350
+ 64 18360
+ 112 18356
+ 7431 18362
= 18363 17993
= 18362 1
+ 17 18349
+ 17956 18366
+ 112 18355
+ 17978 18368
= 18369 18000
= 18368 1
+ 17 18348
+ 17957 18372
+ 112 18354
+ 13126 18374
= 18375 18007
= 18374 1
+ 17960 18018
+ 112 18353
+ 17981 18379
= 18380 18014
refl 18378
law 18382
subst 18381 18018 17962 18023 18383
+ 112 18014
+ 17981 113
= 18385 18386
spec 13974 17960 13975
spec 18387 18017 18388
subst 18377 18378 17963 18384 18389
refl 18373
law 18391
subst 18376 18372 17963 18390 18392
+ 112 18007
+ 13126 113
= 18394 18395
spec 13974 17957 13975
spec 18396 18348 18397
subst 18371 18373 17964 18393 18398
refl 18367
law 18400
subst 18370 18366 17964 18399 18401
+ 112 18000
+ 17978 113
= 18403 18404
spec 13974 17956 13975
spec 18405 18349 18406
subst 18365 18367 17965 18402 18407
refl 18361
law 18409
subst 18364 18360 17965 18408 18410
+ 112 17993
+ 7431 113
= 18412 18413
spec 13974 64 13975
spec 18414 18350 18415
subst 18359 18361 17966 18411 18416
= 17954 113
= 17953 1
+ 1 563
+ 51 18420
* 18421 18017
+ 5 9610
+ 51 18423
* 18424 18353
= 18425 1
+ 17956 18132
+ 64 18427
+ 18017 18428
+ 17978 18134
+ 7431 18430
+ 18353 18431
= 18432 1
+ 17960 1401
+ 17957 18434
+ 17956 18435
+ 64 18436
+ 5 18437
+ 17981 2052
+ 13126 18439
+ 17978 18440
+ 7431 18441
+ 17 18442
= 18443 1
+ 5 18436
+ 64 18445
+ 17 18441
+ 7431 18447
= 18448 17993
= 18447 1
+ 5 18435
+ 17956 18451
+ 17 18440
+ 17978 18453
= 18454 18000
= 18453 1
+ 5 18434
+ 17957 18457
+ 17 18439
+ 13126 18459
= 18460 18007
+ 17 18014
+ 17981 25
= 18462 18463
spec 17611 17960 17612
spec 18464 1401 18465
refl 18458
law 18467
subst 18461 18457 18348 18466 18468
+ 17 18007
+ 13126 25
= 18470 18471
spec 17611 17957 17612
spec 18472 18434 18473
subst 18456 18458 18349 18469 18474
refl 18452
law 18476
subst 18455 18451 18349 18475 18477
+ 17 18000
+ 17978 25
= 18479 18480
spec 17611 17956 17612
spec 18481 18435 18482
subst 18450 18452 18350 18478 18483
refl 18446
law 18485
subst 18449 18445 18350 18484 18486
+ 17 17993
+ 7431 25
= 18488 18489
spec 17611 64 17612
spec 18490 18436 18491
subst 18444 18446 18351 18487 18492
+ 1401 18428
+ 5 18494
+ 2052 18431
+ 17 18496
= 18497 25
= 18496 1
+ 1401 18427
+ 64 18500
+ 2052 18430
+ 7431 18502
= 18503 17993
= 18502 1
+ 1401 18132
+ 17956 18506
+ 2052 18134
+ 17978 18508
= 18509 18000
= 18508 1
+ 1401 17960
+ 17957 18512
+ 2052 17981
+ 13126 18514
= 18515 18007
spec 11694 17960 11695
refl 18513
law 18518
subst 18516 18512 18434 18517 18519
+ 2052 18007
+ 13126 11692
= 18521 18522
+ 9592 8
+ 9592 1
+ 5 18525
= 18524 18526
all 18527
spec 34 1401 4417
spec 18528 17957 18529
spec 18523 17960 18530
subst 18511 18513 18435 18520 18531
refl 18507
law 18533
subst 18510 18506 18435 18532 18534
+ 2052 18000
+ 17978 11692
= 18536 18537
spec 18528 17956 18529
spec 18538 18132 18539
subst 18505 18507 18436 18535 18540
refl 18501
law 18542
subst 18504 18500 18436 18541 18543
+ 2052 17993
+ 7431 11692
= 18545 18546
spec 18528 64 18529
spec 18547 18427 18548
subst 18499 18501 18437 18544 18549
refl 18495
law 18551
subst 18498 18494 18437 18550 18552
+ 18353 1
+ 17 11692
= 18554 18555
spec 17296 1401 17297
spec 18556 18428 18557
subst 18433 18495 18438 18553 18558
subst 18433 18438 18351 18493 18559
* 51 18017
* 18420 18017
+ 18561 18562
* 51 18353
* 18423 18353
+ 18564 18565
= 18566 1
+ 18017 18562
+ 18353 18565
= 18569 18554
= 18565 1
+ 17956 17960
+ 18307 18572
+ 17978 17981
+ 18309 18574
= 18575 1
+ 17957 18572
+ 64 18577
+ 13126 18574
+ 7431 18579
= 18580 17993
+ 13126 18000
+ 17978 18007
= 18582 18583
+ 18064 1
+ 5 18585
= 18067 18586
all 18587
spec 34 17957 4417
spec 18588 17956 18589
spec 18584 17960 18590
refl 18578
law 18592
subst 18581 18577 18427 18591 18593
spec 18312 18572 18313
subst 18576 18578 18428 18594 18595
* 563 18017
+ 18317 18597
* 5 18353
* 9610 18353
+ 18599 18600
= 18601 1
+ 18307 18597
+ 18309 18600
= 18604 18310
= 18600 1
* 563 5
* 563 1401
+ 18607 18608
* 9610 17
* 9610 2052
+ 18610 18611
= 18612 1
+ 17956 18608
+ 17978 18611
= 18615 18000
= 18611 1
* 112 1401
* 1 18618
* 127 2052
* 5 18620
= 18621 59
= 18620 1
* 709 112
* 8607 127
= 18625 8106
refl 18624
law 18627
subst 18626 709 1401 11965 18628
= 1 18625
* 8607 1
* 127 653
= 18631 18632
spec 13151 17 13152
spec 18633 112 18634
subst 18630 18624 18618 18635 18628
subst 18623 18624 18182 18629 18636
subst 18623 18182 17959 18190 18637
refl 18619
law 18639
subst 18622 18618 17959 18638 18640
spec 13867 1401 13868
subst 18617 18619 17960 18641 18642
refl 18614
law 18644
subst 18616 18608 17960 18643 18645
+ 1 18611
= 18612 18647
= 18610 1
* 1 148
* 5 146
= 18651 59
refl 18650
law 18653
subst 18652 148 8097 8109 18654
spec 13867 5 13868
subst 18649 18650 17956 18655 18656
refl 18609
law 18658
subst 18648 18607 17956 18657 18659
subst 18613 18614 18572 18646 18660
* 9610 25
+ 18610 13865
= 18662 18663
* 9594 8
* 9594 5
+ 18666 9612
= 18665 18667
all 18668
spec 74 563 4417
spec 18669 5 18670
spec 18664 1401 18671
subst 18606 18609 18572 18661 18672
refl 18603
law 18674
subst 18605 18597 18572 18673 18675
+ 1 18600
= 18601 18677
refl 18598
law 18679
subst 18678 18317 18307 18322 18680
subst 18602 18603 18573 18676 18681
* 18423 1
+ 59 13865
= 18683 18684
spec 79 563 17454
spec 18685 18017 18686
subst 18571 18598 18573 18682 18687
subst 18571 18573 18428 18596 18688
refl 18568
law 18690
subst 18570 18562 18428 18689 18691
+ 1 18565
= 18566 18693
= 18564 1
* 51 1401
+ 358 18696
* 51 2052
+ 7010 18698
= 18699 1
+ 5 18696
+ 17 18698
= 18702 25
spec 56 1401 4417
refl 18701
law 18705
subst 18703 18696 1401 18704 18706
+ 1 18698
= 18699 18708
refl 18697
law 18710
subst 18709 358 5 11186 18711
subst 18700 18701 18017 18707 18712
* 51 25
+ 7010 55
= 18714 18715
* 51 8
+ 358 55
= 18717 18718
all 18719
spec 74 51 4417
spec 18720 5 18721
spec 18716 1401 18722
subst 18695 18697 18017 18713 18723
refl 18563
law 18725
subst 18694 18561 18017 18724 18726
subst 18567 18568 18429 18692 18727
* 18424 1
+ 55 18683
= 18729 18730
spec 11197 18420 11198
spec 18731 18017 18732
subst 18426 18563 18429 18728 18733
subst 18426 18429 18351 18560 18734
* 18421 799
* 18424 17952
= 18737 18729
refl 18736
law 18739
subst 18738 799 18017 18329 18740
* 1 17952
= 17953 18742
= 930 1
+ 18420 51
+ 18423 51
= 18746 1
+ 51 563
+ 1 18748
+ 5 430
+ 51 8
= 18750 18751
spec 34 1 4417
spec 33 51 18753
spec 18752 563 18754
+ 563 51
+ 1 18756
+ 9610 51
+ 5 18758
= 18759 8
+ 9610 1
+ 1 9610
= 18761 18762
spec 15 563 4417
spec 18763 51 18764
refl 18757
law 18766
subst 18760 18756 18748 18765 18767
+ 18423 1
+ 5 18761
= 18769 18770
spec 22 563 17337
spec 18771 51 18772
subst 18747 18757 18749 18768 18773
subst 18747 18749 18421 18755 18774
s 18420
= 1 18746
+ 18420 0
s 18778
+ 18423 0
s 18780
= 18781 193
add0 18420
law 18783
refl 18779
law 18785
subst 18782 18778 18420 18784 18786
addS 18420 0
law 18788
subst 18747 18779 18776 18787 18789
refl 18745
law 18791
subst 18777 18745 18776 18790 18792
= 930 193
= 246 1
* 11170 1
* 11172 5
= 18797 1
+ 55 653
+ 358 1361
= 18800 1
+ 1 653
+ 5 1361
= 18803 8
refl 18802
law 18805
subst 18804 653 563 9686 18806
+ 1 1361
= 18800 18808
refl 18799
law 18810
subst 18809 55 1 6973 18811
subst 18801 18802 18420 18807 18812
spec 11193 1 11199
subst 18798 18799 18420 18813 18814
= 246 64
refl 266
law 18817
subst 18816 261 11170 11226 18818
subst 18795 18796 18420 18815 18819
refl 798
law 18821
subst 18794 266 18420 18820 18822
subst 18744 18776 18745 18793 18823
subst 18744 18745 18421 18775 18824
refl 800
law 18826
subst 18743 798 18421 18825 18827
subst 18419 18736 18422 18741 18828
subst 18419 18422 18351 18735 18829
refl 801
law 18831
subst 18418 800 18351 18830 18832
subst 17955 18352 17966 18417 18833
subst 17955 17966 805 18347 18834
gen 18835
gen 18836
gen 18837
gen 18838
mp 810 17951 18839
intro 18840
imp 779 16756
all 18842
imp 18843 89
all 18844
imp 18845 89
imp 204 18846
all 18847
spec 18847 1 4417
mp 92 18849 7168
intro 18850
imp 278 16756
all 18852
imp 18853 89
all 18854
imp 18855 89
imp 234 18856
imp 18847 18857
all 18858
imp 6844 788
all 18860
imp 18861 89
all 18862
imp 18863 89
imp 97 18864
ind 18847
* 6 112
s 18867
* 18868 1
* 294 0
s 18870
= 18869 18871
imp 18872 89
all 18873
imp 18874 89
imp 6844 18875
all 18876
spec 18862 0 4417
mp 18877 18878 6872
intro 18879
intro 18880
mp 18865 18866 18881
spec 16697 5 16698
mp 102 18883 16700
mp 234 18884 4417
mp 204 4417 18885
* 16183 17
s 18887
= 16766 18888
imp 18889 89
all 18890
imp 18891 89
imp 11338 18892
all 18893
imp 18894 89
all 18895
imp 18896 89
* 740 5
= 18898 16968
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
= 113 112
imp 18905 89
all 18906
imp 18907 89
* 854 5
= 18909 16980
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
all 18914
imp 18915 89
imp 7682 18916
imp 16906 18917
imp 16181 18918
imp 2453 18919
imp 15724 5771
imp 644 18921
all 18922
* 949 5
s 17006
= 18924 18925
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 234 18932
imp 16304 18933
imp 18923 18934
imp 2341 18935
all 18936
imp 724 6114
imp 644 18938
all 18939
* 981 5
* 15430 1
s 18942
= 18941 18943
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 234 18950
imp 735 18951
imp 18940 18952
imp 2660 18953
all 18954
all 18955
spec 756 112 4417
spec 18956 17 18957
spec 18937 17 18958
spec 18920 5 18959
mp 720 18960 4417
mp 731 18961 4417
spec 92 17 4417
mp 18908 18962 18963
mp 1003 18964 4417
* 17111 17
s 18966
= 17143 18967
imp 18968 89
all 18969
imp 18970 89
imp 11353 18971
all 18972
imp 18973 89
all 18974
imp 18975 89
= 7 459
imp 18977 89
all 18978
imp 18979 89
* 16448 1
* 16479 17
s 18982
= 18981 18983
imp 18984 89
all 18985
imp 18986 89
imp 18980 18987
all 18988
imp 18989 89
all 18990
imp 18991 89
* 127 18967
+ 18993 17
* 17111 18994
s 18995
= 17143 18996
imp 18997 89
all 18998
imp 18999 89
imp 11353 19000
all 19001
* 17 16968
+ 19003 1
spec 18990 19004 4417
* 981 1
= 19006 5
imp 19007 89
all 19008
imp 19009 89
s 17219
* 16820 19011
* 112 19011
+ 19013 5
* 16183 19014
s 19015
= 1 18996
* 17111 1
s 19018
* 127 19019
+ 19020 1
* 17111 19021
s 19022
* 17113 19019
= 19023 19024
* 16479 1
s 19026
* 5 19027
+ 19028 1
* 16479 19029
s 19030
* 16479 5
s 19032
* 19033 19027
= 19031 19034
all 19035
spec 767 16183 4417
spec 19036 112 19037
spec 19025 5 19038
refl 19016
law 19040
subst 19017 19016 19012 19039 19041
imp 6391 89
* 17113 18967
= 17143 19044
imp 19045 89
all 19046
imp 19047 89
* 16479 240
s 19049
= 19006 19050
imp 19051 89
all 19052
imp 19053 89
* 19050 5
= 19006 19055
imp 19056 89
all 19057
imp 19058 89
imp 19054 19059
= 17063 17
imp 19061 89
all 19062
imp 19063 89
= 17063 69
imp 19065 89
all 19066
imp 19067 89
imp 19064 19068
all 19069
* 193 377
s 19071
spec 664 19072 4417
spec 19070 16820 19073
spec 19060 19011 19074
= 18981 19050
imp 19076 89
all 19077
imp 19078 89
imp 17140 19079
spec 19080 1 4417
spec 210 1 4417
spec 209 127 19082
spec 667 1 4417
spec 666 127 19084
mp 11353 19085 4417
mp 10041 19083 19086
mp 19043 19087 4417
mp 7137 19081 19088
mp 17147 19075 19089
mp 19048 4417 19090
intro 19091
* 16479 112
s 19093
* 19050 19094
= 18981 19095
imp 19096 89
all 19097
imp 19098 89
subst 7149 1 127 4417 7151
* 459 516
s 19101
* 19102 1
= 19103 5
imp 19104 89
all 19105
imp 19106 89
* 19011 16820
= 1 19044
* 17113 1
* 1 17113
= 19110 19111
spec 66 16820 4417
spec 19112 19011 19113
refl 19012
law 19115
subst 19109 19012 19108 19114 19116
* 15400 1
= 19118 18967
imp 19119 89
all 19120
imp 19121 89
= 19103 19094
imp 19123 89
all 19124
imp 19125 89
* 19094 5
= 19103 19127
imp 19128 89
all 19129
imp 19130 89
imp 19126 19131
* 1281 986
s 19133
* 19134 1
= 19135 17
imp 19136 89
all 19137
imp 19138 89
= 19135 69
imp 19140 89
all 19141
imp 19142 89
imp 19139 19143
all 19144
spec 664 15371 4417
spec 19145 19011 19146
spec 19132 16820 19147
* 15371 17
= 19149 19011
spec 19120 17 4417
mp 19150 19151 4417
intro 19152
mp 19122 19148 19153
subst 19107 19108 19012 19117 19154
subst 19099 127 1 19100 19155
mp 19048 4417 19156
intro 19157
mp 19043 19092 19158
intro 19159
dne 19160
subst 19010 19012 19016 19042 19161
intro 19162
gen 19163
mp 19002 19005 19164
intro 19165
mp 18992 4417 19166
intro 19167
gen 19168
mp 18901 4417 19169
intro 19170
dne 19171
mp 18976 4417 19172
intro 19173
gen 19174
mp 18904 18965 19175
intro 19176
dne 19177
mp 18897 4417 19178
intro 19179
gen 19180
mp 18845 18886 19181
intro 19182
dne 19183
intro 19184
intro 19185
gen 19186
mp 18859 18882 19187
mp 18848 18851 19188
intro 19189
intro 19190
gen 19191
gen 19192
mp 797 18841 19193
intro 19194
* 17 10994
+ 19196 5
* 112 19197
s 19198
= 19199 1
* 17 17
* 5 19201
* 1 19202
+ 1528 7431
+ 19203 19204
+ 51 19205
s 709
* 19207 10994
= 1 19208
= 19208 1
+ 51 7431
+ 51 1528
* 19211 19212
+ 51 1401
* 19214 11028
= 19215 1
+ 19203 7431
+ 19212 19217
* 5 17959
+ 19219 1401
+ 11028 19220
= 19221 1
+ 1528 19217
+ 51 19223
+ 8097 19220
+ 51 19225
= 19226 430
+ 19219 1
+ 8097 19228
+ 8097 1
+ 19219 19230
= 19229 19231
+ 1399 8
+ 5 11032
= 19233 19234
all 19235
spec 34 1528 4417
spec 19236 19203 19237
spec 19232 7431 19238
refl 19224
law 19240
subst 19227 19223 19205 19239 19241
+ 11028 1
+ 51 19230
= 19243 19244
+ 8323 1
= 19246 18751
all 19247
spec 23 51 4417
spec 19248 1528 19249
spec 19245 19217 19250
subst 19222 19224 19206 19242 19251
* 51 19212
* 7431 19212
+ 19253 19254
* 51 11028
* 1401 11028
+ 19256 19257
= 19258 1
+ 19212 19254
+ 11028 19257
= 19261 19243
= 19257 1
+ 7431 19203
+ 1401 1
+ 1 1401
= 19265 19266
spec 15 7431 4417
spec 19267 19203 19268
* 7431 1528
+ 18248 19270
* 1401 51
* 1401 8097
+ 19272 19273
= 19274 1
+ 7431 19270
+ 1401 19273
= 19277 19265
= 19273 1
* 1 19201
* 5 19280
* 5 17958
* 17 19282
= 19283 1
* 64 19201
spec 18257 19201 18258
* 59 19201
* 69 17958
* 1 17958
= 19288 19289
refl 19287
law 19291
subst 19290 59 64 8340 19292
= 1 19288
spec 9618 1 9619
spec 84 19201 19295
subst 19294 19287 19281 19296 19292
subst 19284 19287 19285 19293 19297
subst 19284 19285 19203 19286 19298
* 17 1528
* 5 19300
* 112 8097
* 17 19302
= 19303 70
= 19302 1
* 1528 17
spec 11757 17 11758
* 70 17
* 148 112
= 19309 563
refl 19308
law 19311
subst 19310 70 1528 11733 19312
= 1 19309
spec 9617 17 11772
subst 19314 19308 19300 19315 19312
subst 19305 19308 19306 19313 19316
subst 19305 19306 19280 19307 19317
refl 19301
law 19319
subst 19304 19300 19280 19318 19320
spec 11829 1528 11830
subst 19279 19301 19281 19321 19322
subst 19279 19281 19203 19299 19323
refl 19276
law 19325
subst 19278 19270 19203 19324 19326
+ 1 19273
= 19274 19328
spec 53 7431 4417
refl 19271
law 19331
subst 19329 18248 7431 19330 19332
subst 19275 19276 19264 19327 19333
* 1401 430
+ 19272 11827
= 19335 19336
* 2052 8
+ 13128 2053
= 19338 19339
all 19340
spec 74 7431 4417
spec 19341 51 19342
spec 19337 1528 19343
subst 19263 19271 19264 19334 19344
subst 19263 19264 19217 19269 19345
refl 19260
law 19347
subst 19262 19254 19217 19346 19348
+ 1 19257
= 19258 19350
= 19256 1
* 51 1528
+ 8789 19353
* 51 8097
+ 8789 19355
= 19356 1
+ 51 19353
+ 51 19355
= 19359 430
spec 56 1528 4417
refl 19358
law 19362
subst 19360 19353 1528 19361 19363
+ 1 19355
= 19356 19365
refl 19354
law 19367
subst 19366 8789 51 8790 19368
subst 19357 19358 19212 19364 19369
* 51 430
+ 8789 55
= 19371 19372
spec 18720 51 18721
spec 19373 1528 19374
subst 19352 19354 19212 19370 19375
refl 19255
law 19377
subst 19351 19253 19212 19376 19378
subst 19259 19260 19218 19349 19379
* 19214 1
+ 55 11827
= 19381 19382
spec 11197 7431 11198
spec 19383 19212 19384
subst 19216 19255 19218 19380 19385
subst 19216 19218 19206 19252 19386
* 19211 758
* 19214 10994
= 19389 19381
= 10994 1
+ 1528 51
+ 1 8097
= 19230 19393
spec 15 1528 4417
spec 19394 51 19395
s 1528
= 1 11031
= 11031 1
+ 1528 0
s 19400
= 11047 193
add0 1528
law 19403
refl 19401
law 19405
subst 19402 19400 1528 19404 19406
addS 1528 0
law 19408
subst 19399 19401 19397 19407 19409
refl 19392
law 19411
subst 19398 19392 19397 19410 19412
= 10994 193
refl 758
law 19415
subst 19414 70 1528 11733 19416
subst 19391 19397 19392 19413 19417
subst 19391 19392 19212 19396 19418
refl 19388
law 19420
subst 19390 758 19212 19419 19421
* 1 10994
= 19208 19423
= 19207 1
+ 7431 51
spec 19267 51 19268
s 7431
+ 1401 51
= 1 19429
= 19429 1
+ 7431 0
s 19432
+ 1401 0
s 19434
= 19435 193
add0 7431
law 19437
refl 19433
law 19439
subst 19436 19432 7431 19438 19440
addS 7431 0
law 19442
subst 19431 19433 19428 19441 19443
refl 19426
law 19445
subst 19430 19426 19428 19444 19446
= 19207 193
refl 763
law 19449
subst 19448 69 7431 11835 19450
subst 19425 19428 19426 19447 19451
subst 19425 19426 19211 19427 19452
refl 764
law 19454
subst 19424 763 19211 19453 19455
subst 19210 19388 19213 19422 19456
subst 19210 19213 19206 19387 19457
subst 19209 764 19206 19458 19455
+ 19205 51
+ 8097 1401
+ 19219 19461
+ 19462 51
= 19463 1
+ 51 19204
+ 19203 19465
+ 19219 430
+ 51 19228
= 19467 19468
* 17 17980
+ 19470 8
+ 19470 1
+ 5 19472
= 19471 19473
all 19474
spec 34 19203 4417
spec 19475 51 19476
spec 19469 19204 19477
+ 19204 51
+ 19203 19479
+ 19461 51
+ 19219 19481
= 19482 19228
= 19481 1
+ 1528 19211
+ 8097 430
= 19486 19244
spec 19236 51 19237
spec 19487 7431 19488
+ 1528 19426
+ 8097 19429
= 19491 19230
refl 19490
law 19493
subst 19492 19426 19211 19427 19494
+ 19461 1
+ 8097 19265
= 19496 19497
+ 1399 5
+ 19499 1
= 19500 19233
all 19501
spec 23 1528 4417
spec 19502 7431 19503
spec 19498 51 19504
subst 19484 19490 19485 19495 19505
subst 19484 19485 19465 19489 19506
refl 19480
law 19508
subst 19483 19479 19465 19507 19509
+ 19462 1
+ 19219 19496
= 19511 19512
+ 19470 5
+ 19514 1
= 19515 19471
all 19516
spec 23 19203 4417
spec 19517 19204 19518
spec 19513 51 19519
subst 19464 19480 19466 19510 19520
subst 19464 19466 19206 19478 19521
s 19205
= 1 19463
+ 19205 0
s 19525
+ 19462 0
s 19527
= 19528 193
add0 19205
law 19530
refl 19526
law 19532
subst 19529 19525 19205 19531 19533
addS 19205 0
law 19535
subst 19464 19526 19523 19534 19536
refl 19460
law 19538
subst 19524 19460 19523 19537 19539
= 19199 193
= 19198 1
* 1 7431
+ 19543 5
+ 1 19544
* 17 19545
* 5 1401
+ 19547 17
+ 5 19548
* 112 19549
= 19550 1
* 17 19544
+ 70 19552
* 112 19548
+ 148 19554
= 19555 1
+ 1528 19552
+ 8097 19554
= 19558 19230
= 19554 1
* 17 19543
+ 19561 69
* 112 19547
+ 19563 709
= 19564 1
+ 19203 69
+ 19219 709
= 19567 19228
refl 19566
law 19569
subst 19568 69 7431 11835 19570
+ 1 709
= 19564 19572
= 19563 1
* 17 7431
* 1 19575
* 5 18618
= 19577 59
= 18618 1
* 7431 17
spec 11829 17 11830
* 69 17
= 18624 563
refl 19582
law 19584
subst 19583 69 7431 11835 19585
= 1 18624
spec 11841 17 11842
subst 19587 19582 19575 19588 19585
subst 19579 19582 19580 19586 19589
subst 19579 19580 19202 19581 19590
refl 19576
law 19592
subst 19578 19575 19202 19591 19593
* 1528 7431
spec 11757 7431 11758
* 70 7431
* 148 1401
= 19598 17957
refl 19597
law 19600
subst 19599 70 1528 11733 19601
= 1 19598
spec 9617 7431 11772
subst 19603 19597 19561 19604 19601
subst 19574 19597 19595 19602 19605
subst 19574 19595 19576 19596 19606
subst 19574 19576 19203 19594 19607
refl 19562
law 19609
subst 19573 19561 19203 19608 19610
subst 19565 19566 19217 19571 19611
+ 19547 1
* 112 19613
+ 19563 653
= 19614 19615
spec 11787 19543 11788
spec 19616 5 19617
subst 19560 19562 19217 19612 19618
refl 19557
law 19620
subst 19559 19552 19217 19619 19621
+ 1 19554
= 19555 19623
refl 19553
law 19625
subst 19624 70 1528 11733 19626
subst 19556 19557 19223 19622 19627
spec 11787 1 11788
spec 8356 19544 19629
subst 19551 19553 19223 19628 19630
subst 19551 19223 19205 19239 19631
= 19198 653
= 19197 1
+ 19544 1
+ 19548 5
= 19636 1
+ 19543 13
+ 19547 8
+ 5 19613
= 19639 19640
* 17 2052
+ 19642 8
+ 19642 1
+ 5 19644
= 19643 19645
all 19646
spec 34 19543 4417
spec 19647 1 19648
spec 19641 5 19649
+ 19543 8
+ 19547 18
= 19652 19613
refl 19651
law 19654
subst 19653 8 13 17569 19655
+ 19548 1
+ 19547 25
= 19657 19658
+ 19642 5
+ 19660 1
= 19661 19643
all 19662
spec 23 19543 4417
spec 19663 5 19664
spec 19659 1 19665
subst 19637 19651 19638 19656 19666
subst 19637 19638 19545 19650 19667
= 19197 13
= 19196 1
* 5 19212
* 17 11028
= 19672 1
+ 5 19543
spec 8327 19543 8328
* 5 1528
+ 8330 19676
* 17 8097
+ 8332 19678
= 19679 1
+ 5 19676
+ 17 19678
= 19682 25
= 19678 1
* 64 17
spec 18257 17 18258
* 59 17
* 69 112
= 19688 563
refl 19687
law 19690
subst 19689 59 64 8340 19691
= 1 19688
spec 84 17 19295
subst 19693 19687 19676 19694 19691
subst 19684 19687 19685 19692 19695
subst 19684 19685 19543 19686 19696
refl 19681
law 19698
subst 19683 19676 19543 19697 19699
+ 1 19678
= 19679 19701
refl 19677
law 19703
subst 19702 8330 5 8346 19704
subst 19680 19681 19674 19700 19705
spec 8353 1528 8359
subst 19673 19677 19674 19706 19707
subst 19673 19674 19544 19675 19708
= 19196 70
refl 759
law 19711
subst 19710 758 19212 19419 19712
subst 19670 19671 19544 19709 19713
refl 760
law 19715
subst 19669 759 19544 19714 19716
subst 19634 19635 19545 19668 19717
refl 761
law 19719
subst 19633 760 19545 19718 19720
subst 19542 19546 19205 19632 19721
refl 762
law 19723
subst 19541 761 19205 19722 19724
subst 19200 19523 19460 19540 19725
subst 19200 19460 19206 19522 19726
subst 19200 19206 764 19459 19727
gen 19728
gen 19729
gen 19730
mp 768 19195 19731
intro 19732
* 14726 5
* 15371 1
s 19735
= 19734 19736
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
all 19741
imp 19742 89
= 58 240
imp 19744 89
all 19745
spec 16180 193 4417
spec 434 1 4417
mp 434 19747 19748
= 113 127
imp 19750 89
all 19751
imp 19752 89
imp 900 186
imp 16023 19754
spec 6861 17 6862
spec 19755 112 19756
+ 193 5
= 19758 17
spec 777 5 4417
+ 6 17
= 19761 1
+ 51 13
+ 168 5
= 1 19764
= 19764 1
+ 13923 5
= 19767 1
+ 51 18
= 19769 430
refl 18751
law 19771
subst 19770 8 13 17569 19772
+ 13923 1
+ 51 25
= 19774 19775
spec 19248 5 19249
spec 19776 1 19777
subst 19768 18751 19763 19773 19778
= 19764 13
= 168 1
spec 8327 51 8328
= 1 13942
= 13942 1
= 13946 193
add0 5
law 19786
refl 7042
law 19788
subst 19785 7041 5 19787 19789
addS 5 0
law 19791
subst 19784 7042 6 19790 19792
refl 7036
law 19794
subst 19783 7036 6 19793 19795
subst 19781 7036 8323 19782 19796
refl 7
law 19798
subst 19780 6 8323 19797 19799
subst 19766 19246 19763 19779 19800
subst 19765 7 19763 19801 19799
+ 430 5
spec 19248 1 19249
spec 19247 5 19804
= 19761 42
refl 19758
law 19807
subst 19806 193 430 7062 19808
subst 19762 19803 19763 19805 19809
subst 19762 19763 7 19802 19810
subst 19762 7 17 4417 19811
mp 19759 19760 19812
intro 19813
mp 779 19757 19814
mp 19753 19815 4417
mp 7682 19749 19816
* 16326 5
s 19118
= 19818 19819
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
* 14726 1
* 14725 14725
* 14725 19828
s 19829
= 19827 19830
imp 19831 89
all 19832
= 430 14725
imp 19834 89
all 19835
imp 19836 89
spec 707 736 4417
= 430 246
imp 19839 89
all 19840
imp 19841 89
imp 644 19842
imp 16914 19843
spec 651 168 4417
spec 19844 240 19845
mp 16910 19846 16945
mp 2341 19847 4417
mp 19837 19838 19848
* 241 516
s 19850
* 19851 5
s 19103
= 19852 19853
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
* 238 16325
* 10957 19861
+ 19862 5
* 16326 19863
= 19864 19819
imp 19865 89
all 19866
imp 19867 89
* 261 14725
* 5496 19869
+ 19870 1
spec 19858 19871 4417
* 14726 19871
* 15371 19870
s 19874
= 19873 19875
spec 19866 19870 4417
= 19864 1
* 14726 19870
+ 19879 19827
* 16326 19862
+ 19881 19818
= 19882 1
+ 19879 19830
* 16325 16325
* 16325 19885
s 19886
+ 19881 19887
= 19888 1
* 853 19870
s 19890
+ 19879 19891
* 15284 19862
s 19893
+ 19881 19894
= 19895 1
+ 14726 853
* 19897 19870
s 19898
+ 16326 15284
* 19900 19862
s 19901
* 1 19862
s 19903
= 19902 19904
= 1 15400
= 15400 1
+ 261 168
* 19908 377
s 19909
+ 238 261
* 19911 464
s 19912
= 19913 1
+ 14725 853
s 19915
= 1 19900
+ 16326 1
+ 16325 1
s 19919
= 19918 19920
spec 11 14725 4417
spec 19921 853 19922
refl 19897
law 19924
subst 19917 19897 19916 19923 19925
= 19913 193
* 19911 1
+ 249 266
= 19928 19929
+ 241 5
* 19931 1
* 241 1
+ 19933 59
= 19932 19934
all 19935
spec 80 261 4417
spec 19936 168 19937
spec 19930 377 19938
refl 19910
law 19940
subst 19927 19909 19915 19939 19941
subst 19914 19916 19897 19926 19942
s 5525
= 15400 19944
+ 261 17
s 19946
= 1 19911
addS 261 17
law 19949
refl 19908
law 19951
subst 19948 19908 19947 19950 19952
= 241 193
+ 238 112
= 1 19955
refl 19946
law 19957
subst 19956 19946 127 4417 19958
refl 238
law 19960
subst 19954 127 19946 19959 19961
subst 17540 19947 19908 19953 19962
refl 15371
law 19964
subst 19945 238 19908 19963 19965
subst 19907 19910 19897 19943 19966
subst 19906 15371 19897 19967 19965
refl 19899
law 19969
subst 19905 19897 15371 19968 19970
+ 19879 19890
s 19972
+ 19881 19893
s 19974
= 19975 193
= 1 19901
* 19900 1
* 16326 1
* 15284 1
+ 19979 19980
= 19978 19981
+ 19851 5
* 19983 1
* 19851 1
+ 19985 59
= 19984 19986
all 19987
spec 80 14726 4417
spec 19988 853 19989
spec 19982 19870 19990
refl 19898
law 19992
subst 19977 19898 19972 19991 19993
refl 19973
law 19995
subst 19976 19972 19898 19994 19996
addS 19879 19890
law 19998
subst 19896 19973 19899 19997 19999
subst 19896 19899 19875 19971 20000
+ 19881 193
= 19888 20002
= 1 19893
= 19893 1
* 168 5496
* 377 19869
* 20006 20007
* 464 19861
* 1 20009
= 20010 19886
* 261 10957
= 1 20012
= 20012 1
* 168 5
* 261 20015
* 261 17
* 238 20017
= 20018 249
refl 20016
law 20020
subst 20019 20015 377 4417 20021
+ 19547 8097
+ 7431 20023
+ 5 20024
= 1 20018
= 20018 1
+ 5 7431
* 11170 20028
* 11172 17961
= 20030 1
+ 20028 20023
+ 17961 1
+ 17 19265
= 20033 20034
spec 17296 7431 17297
spec 20035 20023 20036
* 51 20028
* 112 20028
+ 20038 20039
* 51 17961
* 127 17961
+ 20041 20042
= 20043 1
+ 20028 20039
+ 17961 20042
= 20046 20033
= 20042 1
+ 8097 19547
spec 11034 19547 11035
* 112 7431
+ 148 20051
* 127 1401
+ 146 20053
= 20054 1
+ 8097 20051
+ 1399 20053
= 20057 11032
= 20053 1
* 5 709
* 17 8607
= 20061 70
refl 20060
law 20063
subst 20062 709 1401 11965 20064
* 8097 17
spec 13137 17 13138
* 148 17
* 146 112
= 20069 563
refl 20068
law 20071
subst 20070 148 8097 8109 20072
= 1 20069
spec 13147 17 13153
subst 20074 20068 20051 20075 20072
subst 20059 20068 20066 20073 20076
subst 20059 20066 20060 20067 20077
subst 20059 20060 19547 20065 20078
refl 20056
law 20080
subst 20058 20051 19547 20079 20081
+ 1 20053
= 20054 20083
refl 20052
law 20085
subst 20084 148 8097 8109 20086
subst 20055 20056 20049 20082 20087
* 127 25
+ 146 1363
= 20089 20090
* 240 8
+ 1329 1268
= 20092 20093
all 20094
spec 74 112 4417
spec 20095 5 20096
spec 20091 7431 20097
subst 20048 20052 20049 20088 20098
subst 20048 20049 20023 20050 20099
refl 20045
law 20101
subst 20047 20039 20023 20100 20102
+ 1 20042
= 20043 20104
= 20041 1
* 51 7431
+ 358 20107
+ 7010 18696
= 20109 1
+ 5 20107
+ 17 18696
= 20112 25
spec 56 7431 4417
refl 20111
law 20115
subst 20113 20107 7431 20114 20116
+ 1 18696
= 20109 20118
refl 20108
law 20120
subst 20119 358 5 11186 20121
subst 20110 20111 20028 20117 20122
spec 18716 7431 18722
subst 20106 20108 20028 20123 20124
refl 20040
law 20126
subst 20105 20038 20028 20125 20127
subst 20044 20045 20032 20103 20128
spec 11193 20028 11199
subst 20031 20040 20032 20129 20130
subst 20031 20032 20025 20037 20131
* 11170 20015
* 11172 20017
= 20134 11191
= 20017 1
* 13923 5
* 11170 17
= 20138 1
+ 358 69
+ 7010 709
= 20141 1
+ 5 69
+ 17 709
= 20144 25
refl 20143
law 20146
subst 20145 69 7431 11835 20147
= 20141 19572
refl 20140
law 20150
subst 20149 358 5 11186 20151
subst 20142 20143 20028 20148 20152
= 18796 18799
spec 11197 17 11198
spec 20154 5 20155
subst 20139 20140 20028 20153 20156
= 20017 1528
refl 20015
law 20159
subst 20158 168 13923 13957 20160
subst 20136 20137 20028 20157 20161
refl 20133
law 20163
subst 20135 20015 20028 20162 20164
* 1 20017
= 20018 20166
subst 20167 261 11170 11226 20021
subst 20027 20133 20029 20165 20168
subst 20027 20029 20025 20132 20169
subst 20026 20016 20025 20170 20021
* 13923 11167
+ 17 1399
* 11170 20173
= 20174 1
+ 7431 19547
+ 11167 20176
+ 1401 19642
+ 20173 20178
= 20179 1
+ 8097 20176
+ 5 20181
+ 1399 20178
+ 17 20183
= 20184 25
= 20183 1
+ 7431 20049
+ 1399 19642
+ 1401 20188
= 20189 19265
refl 20187
law 20191
subst 20190 20049 20023 20050 20192
+ 1399 19265
+ 1401 11032
= 20194 20195
+ 1036 8
+ 5 11872
= 20197 20198
all 20199
spec 34 8097 4417
spec 20200 7431 20201
spec 20196 19547 20202
subst 20186 20187 20024 20193 20203
refl 20182
law 20205
subst 20185 20181 20024 20204 20206
+ 20173 1
+ 17 11032
= 20208 20209
spec 17296 8097 17297
spec 20210 20176 20211
subst 20180 20182 20025 20207 20212
* 51 11167
* 17 11167
+ 20214 20215
* 51 20173
* 112 20173
+ 20217 20218
= 20219 1
+ 11167 20215
+ 20173 20218
= 20222 20208
= 20218 1
+ 69 19678
* 112 1399
+ 709 20226
= 20227 1
+ 7431 19678
+ 1401 20226
= 20230 19265
= 20226 1
* 7431 112
spec 11829 112 11830
* 709 127
= 20235 8106
refl 19688
law 20237
subst 20236 69 7431 11835 20238
= 1 20235
spec 11841 112 11842
subst 20240 19688 19678 20241 20238
subst 20232 19688 20233 20239 20242
subst 20232 20233 19547 20234 20243
refl 20229
law 20245
subst 20231 19678 19547 20244 20246
+ 1 20226
= 20227 20248
refl 20225
law 20250
subst 20249 69 7431 11835 20251
subst 20228 20229 20176 20247 20252
* 112 25
+ 709 653
= 20254 20255
spec 11787 5 11788
spec 20256 8097 20257
subst 20224 20225 20176 20253 20258
refl 20221
law 20260
subst 20223 20215 20176 20259 20261
+ 1 20218
= 20219 20263
= 20217 1
+ 358 19355
* 51 1399
+ 7010 20267
= 20268 1
+ 5 19355
+ 17 20267
= 20271 25
spec 56 8097 4417
refl 20270
law 20274
subst 20272 19355 8097 20273 20275
+ 1 20267
= 20268 20277
refl 20266
law 20279
subst 20278 358 5 11186 20280
subst 20269 20270 11167 20276 20281
spec 18716 8097 18722
subst 20265 20266 11167 20282 20283
refl 20216
law 20285
subst 20264 20214 11167 20284 20286
subst 20220 20221 20177 20262 20287
spec 20154 11167 20155
subst 20175 20216 20177 20288 20289
subst 20175 20177 20025 20213 20290
* 13923 5496
* 11170 10957
= 20293 18796
refl 20292
law 20295
subst 20294 5496 11167 11230 20296
* 1 10957
= 20012 20298
refl 20006
law 20300
subst 20299 168 13923 13957 20301
subst 20014 20292 20172 20297 20302
subst 20014 20172 20025 20291 20303
subst 20014 20025 20016 20171 20304
subst 20014 20016 14725 20022 20305
subst 20013 20006 14725 20306 20301
* 16325 1
= 20308 19886
= 1 20009
= 20009 1
* 377 261
* 20312 14725
* 464 238
* 20314 16325
* 1 16325
= 20315 20316
spec 5526 261 5527
refl 20313
law 20319
subst 20317 20312 14725 20318 20320
= 1 20315
* 20314 1
* 464 249
= 20323 20324
spec 7470 261 7471
spec 20325 14725 20326
subst 20322 20313 20007 20327 20320
subst 20311 20313 19828 20321 20328
refl 20007
law 20330
subst 20310 20007 19828 20329 20331
refl 19829
law 20333
subst 20309 19828 20007 20332 20334
subst 20011 14725 20006 20307 20335
* 10957 1
* 15284 20337
* 20012 2208
= 20338 20339
* 15330 59
* 246 1907
= 20341 20342
all 20343
* 241 17
* 20345 59
* 536 70
= 20346 20347
all 20348
all 20349
spec 715 168 4417
spec 20350 377 20351
spec 20344 5496 20352
spec 20340 19869 20353
subst 20005 20008 19829 20336 20354
refl 19890
law 20356
subst 20004 19890 19829 20355 20357
refl 19884
law 20359
subst 20003 19829 19890 20358 20360
subst 19889 19892 19875 20001 20361
+ 19881 1
= 19882 20363
refl 19880
law 20365
subst 20364 19827 19830 4417 20366
subst 19883 19884 19875 20362 20367
+ 19862 1
* 16326 20369
+ 19881 19979
= 20370 20371
* 19851 8
+ 19852 19985
= 20373 20374
all 20375
spec 74 14726 4417
spec 20376 19870 20377
spec 20372 1 20378
subst 19878 19880 19875 20368 20379
mp 19876 19877 20380
intro 20381
mp 19868 19872 20382
intro 20383
mp 19860 4417 20384
intro 20385
gen 20386
mp 19833 19849 20387
intro 20388
dne 20389
mp 19826 4417 20390
intro 20391
gen 20392
mp 19746 19817 20393
intro 20394
dne 20395
mp 19743 4417 20396
intro 20397
gen 20398
mp 233 4417 20399
intro 20400
dne 20401
intro 20402
intro 20403
intro 20404
intro 20405
gen 20406
gen 20407
gen 20408
gen 20409
mp 757 19733 20410
intro 20411
* 8607 69
= 20413 1
* 112 83
* 112 69
* 127 20416
= 20417 1
* 112 18256
* 146 148
= 1 20420
spec 13147 70 13153
refl 711
law 20423
subst 20421 711 20419 20422 20424
= 20417 1363
= 20416 1
* 17 148
= 1 20428
= 20428 1
= 20428 70
refl 18256
law 20432
subst 20431 70 1528 11733 20433
subst 20430 19676 19543 19697 20434
subst 20429 18256 19543 20435 20433
* 17 64
= 20051 1
* 1 69
= 20060 59
refl 20439
law 20441
subst 20440 69 7431 11835 20442
* 1528 5
spec 11757 5 11758
* 70 5
= 20068 1528
refl 20446
law 20448
subst 20447 70 1528 11733 20449
= 1 20068
spec 9617 5 11772
subst 20451 20446 20437 20452 20449
subst 20438 20446 20444 20450 20453
subst 20438 20444 20439 20445 20454
subst 20438 20439 19543 20443 20455
= 20416 653
refl 83
law 20458
subst 20457 59 64 8340 20459
subst 20427 20437 19543 20456 20460
subst 20427 19543 18256 20436 20461
refl 20415
law 20463
subst 20426 83 18256 20462 20464
subst 20418 20419 711 20425 20465
spec 18633 59 18634
subst 20414 20415 711 20466 20467
gen 20468
gen 20469
gen 20470
gen 20471
mp 716 20412 20472
intro 20473
* 17 19201
s 20475
= 11322 20476
imp 20477 89
all 20478
imp 20479 89
s 59
* 6 20481
= 20482 702
spec 20478 20481 4417
s 64
* 193 20485
* 1 1
* 1 20487
s 20488
= 20486 20489
* 6 5
s 20491
* 14960 20492
= 20493 1
+ 20487 20488
+ 20487 20495
+ 20487 20496
+ 1 20497
+ 1 20498
+ 1 20499
+ 51 20500
+ 51 20501
* 193 193
* 193 20503
s 20504
* 6 6
* 6 20506
s 20507
= 1 20508
= 20508 1
+ 20501 51
+ 700 701
+ 700 20512
+ 700 20513
+ 5 20514
+ 5 20515
+ 5 20516
+ 51 20517
+ 20518 51
= 20519 1
+ 20500 51
+ 51 20521
+ 20517 51
+ 51 20523
= 20524 430
= 20523 1
+ 51 20499
+ 1 20527
spec 18752 20499 18754
+ 20499 51
+ 1 20530
+ 20516 51
+ 5 20532
= 20533 8
= 20532 1
+ 51 20498
+ 1 20536
spec 18752 20498 18754
+ 20498 51
+ 1 20539
+ 20515 51
+ 5 20541
= 20542 8
= 20541 1
+ 51 20497
+ 1 20545
spec 18752 20497 18754
+ 20497 51
+ 1 20548
+ 20514 51
+ 5 20550
= 20551 8
= 20550 1
+ 51 20496
+ 20487 20554
+ 700 430
+ 700 1
+ 51 20557
= 20556 20558
+ 19201 8
+ 19201 1
+ 5 20561
= 20560 20562
all 20563
spec 34 20487 4417
spec 20564 51 20565
spec 20559 20496 20566
+ 20496 51
+ 20487 20568
+ 20513 51
+ 700 20570
= 20571 20557
= 20570 1
+ 51 20495
+ 20487 20574
spec 20559 20495 20566
+ 20495 51
+ 20487 20577
+ 20512 51
+ 700 20579
= 20580 20557
= 20579 1
+ 51 20488
+ 20487 20583
spec 20559 20488 20566
+ 20488 51
+ 20487 20586
+ 701 51
+ 700 20588
= 20589 20557
+ 701 1
+ 1 701
= 20591 20592
spec 15 20488 4417
spec 20593 51 20594
refl 20587
law 20596
subst 20590 20586 20583 20595 20597
+ 20512 1
+ 700 20591
= 20599 20600
+ 19201 5
+ 20602 1
= 20603 20560
all 20604
spec 23 20487 4417
spec 20605 20488 20606
spec 20601 51 20607
subst 20582 20587 20584 20598 20608
subst 20582 20584 20574 20585 20609
refl 20578
law 20611
subst 20581 20577 20574 20610 20612
+ 20513 1
+ 700 20599
= 20614 20615
spec 20605 20495 20606
spec 20616 51 20617
subst 20573 20578 20575 20613 20618
subst 20573 20575 20554 20576 20619
refl 20569
law 20621
subst 20572 20568 20554 20620 20622
+ 20514 1
+ 700 20614
= 20624 20625
spec 20605 20496 20606
spec 20626 51 20627
subst 20553 20569 20555 20623 20628
subst 20553 20555 20545 20567 20629
refl 20549
law 20631
subst 20552 20548 20545 20630 20632
+ 20515 1
+ 5 20624
= 20634 20635
spec 22 20497 17337
spec 20636 51 20637
subst 20544 20549 20546 20633 20638
subst 20544 20546 20536 20547 20639
refl 20540
law 20641
subst 20543 20539 20536 20640 20642
+ 20516 1
+ 5 20634
= 20644 20645
spec 22 20498 17337
spec 20646 51 20647
subst 20535 20540 20537 20643 20648
subst 20535 20537 20527 20538 20649
refl 20531
law 20651
subst 20534 20530 20527 20650 20652
+ 20517 1
+ 5 20644
= 20654 20655
spec 22 20499 17337
spec 20656 51 20657
subst 20526 20531 20528 20653 20658
subst 20526 20528 20501 20529 20659
refl 20522
law 20661
subst 20525 20521 20501 20660 20662
+ 20518 1
+ 51 20654
= 20664 20665
spec 19248 20500 19249
spec 20666 51 20667
subst 20520 20522 20502 20663 20668
s 20501
= 1 20519
+ 20501 0
s 20672
+ 20518 0
s 20674
= 20675 193
add0 20501
law 20677
refl 20673
law 20679
subst 20676 20672 20501 20678 20680
addS 20501 0
law 20682
subst 20520 20673 20670 20681 20683
refl 20511
law 20685
subst 20671 20511 20670 20684 20686
= 20508 193
= 20507 1
+ 1 20487
+ 1 20690
+ 51 20691
* 430 20692
+ 5 700
+ 5 20694
+ 51 20695
* 8323 20696
= 20697 1
+ 1 20496
+ 20692 20699
+ 5 20513
+ 20696 20701
= 20702 1
+ 20691 20699
+ 51 20704
+ 20695 20701
+ 51 20706
= 20707 430
= 20706 1
+ 20690 20699
+ 1 20710
+ 20694 20701
+ 5 20712
= 20713 8
= 20712 1
+ 20487 20699
+ 1 20716
+ 700 20701
+ 5 20718
= 20719 8
+ 700 8
+ 5 20557
= 20721 20722
spec 20564 1 20565
spec 20723 20496 20724
refl 20717
law 20726
subst 20720 20716 20498 20725 20727
+ 20694 1
= 20729 20722
spec 22 20487 17337
spec 20730 20699 20731
subst 20715 20717 20499 20728 20732
refl 20711
law 20734
subst 20714 20710 20499 20733 20735
+ 20695 1
+ 5 20729
= 20737 20738
spec 22 20690 17337
spec 20739 20699 20740
subst 20709 20711 20500 20736 20741
refl 20705
law 20743
subst 20708 20704 20500 20742 20744
+ 20696 1
+ 51 20737
= 20746 20747
spec 19248 20691 19249
spec 20748 20699 20749
subst 20703 20705 20501 20745 20750
* 51 20692
* 1 20692
+ 20752 20753
* 51 20696
* 5 20696
+ 20755 20756
= 20757 1
+ 20692 20753
+ 20696 20756
= 20760 20746
= 20756 1
* 1 20691
+ 52 20763
* 5 20695
+ 8330 20765
= 20766 1
+ 1 20763
+ 5 20765
= 20769 8
= 20765 1
* 1 20690
+ 20487 20772
* 5 20694
+ 700 20774
= 20775 20557
* 5 8
+ 700 59
= 20777 20778
spec 73 1 17430
spec 20779 20487 20780
refl 20773
law 20782
subst 20776 20772 20495 20781 20783
spec 20779 20690 20780
subst 20771 20773 20496 20784 20785
refl 20768
law 20787
subst 20770 20763 20496 20786 20788
+ 1 20765
= 20766 20790
refl 20764
law 20792
subst 20791 52 1 17438 20793
subst 20767 20768 20699 20789 20794
spec 17443 20691 17444
subst 20762 20764 20699 20795 20796
refl 20759
law 20798
subst 20761 20753 20699 20797 20799
+ 1 20756
= 20757 20801
= 20755 1
* 51 20691
+ 8789 20804
* 51 20695
+ 8789 20806
= 20807 1
+ 51 20804
+ 51 20806
= 20810 430
= 20806 1
* 51 20690
+ 55 20813
* 51 20694
+ 358 20815
= 20816 1
+ 1 20813
+ 5 20815
= 20819 8
= 20815 1
* 51 20487
+ 55 20822
* 51 700
+ 358 20824
= 20825 1
+ 1 20822
+ 5 20824
= 20828 8
spec 56 20487 4417
refl 20827
law 20831
subst 20829 20822 20487 20830 20832
+ 1 20824
= 20825 20834
refl 20823
law 20836
subst 20835 55 1 6973 20837
subst 20826 20827 20690 20833 20838
spec 18720 1 18721
spec 18719 20487 20840
subst 20821 20823 20690 20839 20841
refl 20818
law 20843
subst 20820 20813 20690 20842 20844
+ 1 20815
= 20816 20846
refl 20814
law 20848
subst 20847 55 1 6973 20849
subst 20817 20818 20691 20845 20850
spec 18719 20690 20840
subst 20812 20814 20691 20851 20852
refl 20809
law 20854
subst 20811 20804 20691 20853 20855
+ 1 20806
= 20807 20857
refl 20805
law 20859
subst 20858 8789 51 8790 20860
subst 20808 20809 20692 20856 20861
spec 19373 20691 19374
subst 20803 20805 20692 20862 20863
refl 20754
law 20865
subst 20802 20752 20692 20864 20866
subst 20758 20759 20700 20800 20867
spec 11197 1 11198
spec 11196 20692 20869
subst 20698 20754 20700 20868 20870
subst 20698 20700 20501 20751 20871
* 430 20503
* 8323 20506
= 20874 11194
= 20506 1
* 430 430
* 8323 8323
= 20878 1
+ 430 20690
spec 19247 20690 19804
* 1 430
+ 19371 20882
* 51 8323
* 5 8323
+ 20884 20885
= 20886 1
+ 430 20882
+ 8323 20885
= 20889 19246
= 20885 1
+ 52 20487
+ 8330 700
+ 1 700
= 20893 20894
refl 20892
law 20896
subst 20895 52 1 17438 20897
spec 17443 1 17444
subst 20891 20892 20690 20898 20899
refl 20888
law 20901
subst 20890 20882 20690 20900 20902
+ 1 20885
= 20886 20904
= 20884 1
+ 8789 358
= 20907 1
+ 51 55
+ 51 358
= 20910 430
refl 20909
law 20912
subst 20911 55 1 6973 20913
+ 1 358
= 20907 20915
refl 19372
law 20917
subst 20916 8789 51 8790 20918
subst 20908 20909 430 20914 20919
spec 19373 1 19374
subst 20906 19372 430 20920 20921
refl 20883
law 20923
subst 20905 19371 430 20922 20924
subst 20887 20888 20880 20903 20925
spec 11196 430 20869
subst 20879 20883 20880 20926 20927
subst 20879 20880 20692 20881 20928
* 430 193
* 8323 6
= 20931 11194
refl 20930
law 20933
subst 20932 193 430 7062 20934
* 1 6
= 20506 20936
refl 20503
law 20938
subst 20937 193 430 7062 20939
subst 20876 20930 20877 20935 20940
subst 20876 20877 20692 20929 20941
refl 20873
law 20943
subst 20875 20503 20692 20942 20944
* 1 20506
= 20507 20946
refl 20504
law 20948
subst 20947 193 430 7062 20949
subst 20689 20873 20693 20945 20950
subst 20689 20693 20501 20872 20951
refl 20505
law 20953
subst 20688 20504 20501 20952 20954
subst 20510 20670 20511 20687 20955
subst 20510 20511 20502 20669 20956
subst 20509 20505 20502 20957 20954
+ 51 430
+ 51 20690
* 20959 20960
+ 51 8323
+ 51 20694
* 20962 20963
= 20964 1
+ 1 20699
+ 51 20966
+ 20960 20967
+ 5 20701
+ 51 20969
+ 20963 20970
= 20971 1
+ 20690 20967
+ 51 20973
+ 20694 20970
+ 51 20975
= 20976 430
= 20975 1
+ 20487 20967
+ 1 20979
+ 700 20970
+ 5 20981
= 20982 8
= 20981 1
+ 20487 20966
+ 51 20985
+ 700 20969
+ 51 20987
= 20988 430
= 20987 1
spec 20723 20699 20724
subst 20990 20717 20499 20728 20991
refl 20986
law 20993
subst 20989 20985 20499 20992 20994
spec 20559 20966 20566
subst 20984 20986 20527 20995 20996
refl 20980
law 20998
subst 20983 20979 20527 20997 20999
spec 20730 20967 20731
subst 20978 20980 20528 21000 21001
subst 20978 20528 20501 20529 21002
refl 20974
law 21004
subst 20977 20973 20501 21003 21005
+ 20963 1
+ 51 20729
= 21007 21008
spec 19248 20690 19249
spec 21009 20967 21010
subst 20972 20974 20502 21006 21011
* 51 20960
* 430 20960
+ 21013 21014
* 51 20963
* 8323 20963
+ 21016 21017
= 21018 1
+ 20960 21014
+ 20963 21017
= 21021 21007
= 21017 1
+ 1 20495
+ 20960 21024
+ 5 20512
+ 20963 21026
= 21027 1
+ 20690 21024
+ 51 21029
+ 20694 21026
+ 51 21031
= 21032 430
= 21031 1
+ 20487 21024
+ 1 21035
+ 700 21026
+ 5 21037
= 21038 8
spec 20723 20495 20724
refl 21036
law 21041
subst 21039 21035 20699 21040 21042
spec 20730 21024 20731
subst 21034 21036 20966 21043 21044
refl 21030
law 21046
subst 21033 21029 20966 21045 21047
spec 21009 21024 21010
subst 21028 21030 20967 21048 21049
* 1 20960
+ 21013 21051
* 5 20963
+ 21016 21053
= 21054 1
+ 20960 21051
+ 20963 21053
= 21057 21007
= 21053 1
+ 52 20772
+ 8330 20774
= 21061 1
+ 1 20772
+ 5 20774
= 21064 8
refl 21063
law 21066
subst 21065 20772 20495 20781 21067
+ 1 20774
= 21061 21069
refl 21060
law 21071
subst 21070 52 1 17438 21072
subst 21062 21063 21024 21068 21073
spec 17443 20690 17444
subst 21059 21060 21024 21074 21075
refl 21056
law 21077
subst 21058 21051 21024 21076 21078
+ 1 21053
= 21054 21080
= 21016 1
+ 8789 20813
+ 8789 20815
= 21084 1
+ 51 20813
+ 51 20815
= 21087 430
refl 21086
law 21089
subst 21088 20813 20690 20842 21090
= 21084 20846
refl 21083
law 21093
subst 21092 8789 51 8790 21094
subst 21085 21086 20960 21091 21095
spec 19373 20690 19374
subst 21082 21083 20960 21096 21097
refl 21052
law 21099
subst 21081 21013 20960 21098 21100
subst 21055 21056 21025 21079 21101
spec 11196 20960 20869
subst 21023 21052 21025 21102 21103
subst 21023 21025 20967 21050 21104
refl 21020
law 21106
subst 21022 21014 20967 21105 21107
+ 1 21017
= 21018 21109
refl 21015
law 21111
subst 21110 21013 20960 21098 21112
subst 21019 21020 20968 21108 21113
* 20962 1
+ 55 11194
= 21115 21116
spec 11197 430 11198
spec 21117 20960 21118
subst 20965 21015 20968 21114 21119
subst 20965 20968 20502 21012 21120
* 193 1
s 21122
* 20959 21123
* 20962 20492
= 21125 21115
= 20492 1
+ 20690 51
+ 20694 51
= 21129 1
+ 51 20487
+ 1 21131
spec 18752 20487 18754
+ 20487 51
+ 1 21134
+ 700 51
+ 5 21136
= 21137 8
= 20557 20894
spec 15 20487 4417
spec 21139 51 21140
refl 21135
law 21142
subst 21138 21134 21131 21141 21143
spec 20730 51 20731
subst 21130 21135 21132 21144 21145
subst 21130 21132 20960 21133 21146
s 20690
= 1 21129
+ 20690 0
s 21150
+ 20694 0
s 21152
= 21153 193
add0 20690
law 21155
refl 21151
law 21157
subst 21154 21150 20690 21156 21158
addS 20690 0
law 21160
subst 21130 21151 21148 21159 21161
refl 21128
law 21163
subst 21149 21128 21148 21162 21164
= 20492 193
= 20491 1
* 430 1
* 8323 5
= 21169 1
+ 55 20487
+ 358 700
= 21172 20894
refl 21171
law 21174
subst 21173 55 1 6973 21175
spec 11196 1 20869
subst 21170 21171 20690 21176 21177
= 20491 64
refl 21122
law 21180
subst 21179 193 430 7062 21181
subst 21167 21168 20690 21178 21182
refl 21123
law 21184
subst 21166 21122 20690 21183 21185
subst 21127 21148 21128 21165 21186
subst 21127 21128 20960 21147 21187
refl 21124
law 21189
subst 21126 21123 20960 21188 21190
* 1 20492
= 20493 21192
s 193
= 14960 1
+ 430 51
+ 8323 51
= 21197 1
+ 51 7033
+ 51 7036
= 21200 430
refl 21199
law 21202
subst 21201 7033 430 7035 21203
spec 19247 51 19804
subst 21198 21199 20959 21204 21205
s 430
= 1 21197
+ 430 0
s 21209
+ 8323 0
s 21211
= 21212 193
add0 430
law 21214
refl 21210
law 21216
subst 21213 21209 430 21215 21217
addS 430 0
law 21219
subst 21198 21210 21207 21218 21220
refl 21196
law 21222
subst 21208 21196 21207 21221 21223
= 14960 193
refl 21194
law 21226
subst 21225 193 430 7062 21227
subst 21195 21207 21196 21224 21228
subst 21195 21196 20959 21206 21229
* 21194 21123
refl 21231
law 21232
subst 21193 21194 20959 21230 21233
subst 20494 21124 20961 21191 21234
subst 20494 20961 20502 21121 21235
subst 20494 20502 20505 20958 21236
subst 20490 193 5 11321 21237
mp 20483 20484 21238
intro 21239
mp 20480 4417 21240
intro 21241
gen 21242
mp 196 11300 21243
intro 21244
dne 21245
intro 21246
gen 21247
mp 708 20474 21248
intro 21249
spec 198 1 4417
spec 6166 1 6167
mp 644 21252 4417
mp 6164 21253 7152
intro 21254
mp 192 21251 21255
intro 21256
gen 21257
mp 699 21250 21258
intro 21259
= 8 261
imp 21261 89
all 21262
imp 21263 89
imp 21264 683
imp 644 21265
all 21266
imp 21267 687
imp 21268 89
imp 21269 89
imp 644 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 695 21275
all 21276
imp 216 89
all 21278
imp 21279 89
imp 21280 683
imp 644 21281
all 21282
imp 21283 200
imp 21284 89
imp 21285 89
imp 644 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
ind 695
= 59 168
imp 21293 89
all 21294
imp 21295 89
imp 21280 21296
imp 644 21297
all 21298
imp 102 89
imp 21299 21300
imp 21301 89
imp 21302 89
imp 434 21303
imp 21304 89
spec 21289 193 4417
mp 434 4417 19748
= 430 0
imp 21308 89
all 21309
imp 21310 89
spec 181 0 4417
imp 108 644
imp 640 21313
all 21314
spec 125 51 4417
spec 21315 1 21316
spec 21314 0 21317
mp 644 21318 4417
mp 21280 21319 4417
mp 21311 21312 21320
intro 21321
dne 21322
intro 21323
intro 21324
gen 21325
mp 21299 4417 21326
mp 102 21327 16700
intro 21328
mp 21302 21307 21329
intro 21330
mp 21305 21306 21331
intro 21332
mp 21291 21292 21333
= 8 238
imp 21335 89
all 21336
imp 21337 89
imp 21338 683
imp 644 21339
all 21340
imp 900 89
imp 21341 21342
imp 21343 89
imp 21344 89
imp 644 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
* 5 168
= 430 21351
imp 21352 89
all 21353
imp 21354 89
* 17 261
= 59 21356
imp 21357 89
all 21358
imp 21359 89
imp 21264 21360
imp 644 21361
all 21362
= 113 21351
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
imp 21363 21368
imp 21369 89
imp 21370 89
imp 21355 21371
imp 21372 89
spec 21348 20936 4417
= 430 168
imp 21375 89
all 21376
imp 21377 89
spec 651 1 4417
spec 650 6 21379
mp 644 21380 4417
spec 434 5 4417
mp 21378 21381 21382
mp 21355 4417 21383
= 1 168
imp 21385 89
= 70 112
imp 21387 89
all 21388
imp 21389 89
= 70 148
imp 21391 89
all 21392
imp 21393 89
imp 21390 21394
spec 664 1 4417
spec 663 5 21396
spec 21395 168 21397
imp 724 772
imp 644 21399
spec 21400 1 4417
mp 644 21401 4417
spec 666 17 19084
spec 209 168 19082
mp 21264 21404 4417
mp 21386 21405 4417
mp 278 21403 21406
mp 679 21402 21407
mp 683 21398 21408
mp 21360 4417 21409
intro 21410
= 64 21351
spec 21358 5 4417
= 1528 21356
subst 7149 1 168 4417 7151
* 1 261
= 266 21416
spec 66 168 4417
spec 21417 5 21418
subst 21414 168 1 21415 21419
mp 21412 21413 21420
intro 21421
mp 21360 4417 21422
intro 21423
mp 21386 21411 21424
intro 21425
dne 21426
intro 21427
intro 21428
gen 21429
mp 21363 4417 21430
= 8 21351
imp 21432 89
all 21433
imp 21434 89
spec 15829 1 15830
spec 16859 20936 21436
mp 121 21437 4417
spec 674 1 4417
spec 673 6 21439
mp 21378 21440 21382
mp 21435 21438 21441
mp 21367 21431 21442
intro 21443
mp 21370 21384 21444
intro 21445
mp 21373 21374 21446
intro 21447
intro 21448
mp 121 4417 4417
intro 21450
intro 21451
mp 688 4417 21452
intro 21453
dne 21454
mp 121 21449 21455
intro 21456
mp 686 4417 4417
intro 21458
intro 21459
mp 688 4417 21460
intro 21461
dne 21462
mp 686 21457 21463
intro 21464
mp 689 4417 4417
intro 21466
intro 21467
mp 691 4417 21468
intro 21469
dne 21470
mp 689 21465 21471
intro 21472
mp 691 4417 16001
intro 21474
dne 21475
mp 644 21473 21476
intro 21477
mp 692 21478 4417
mp 21350 4417 21479
intro 21480
gen 21481
mp 694 4417 21482
intro 21483
dne 21484
intro 21485
gen 21486
mp 21277 21334 21487
gen 21488
mp 697 21260 21489
intro 21490
+ 8332 1
= 21492 69
imp 21493 89
all 21494
imp 21495 89
= 25 8332
imp 21497 89
all 21498
imp 21499 89
= 113 18152
imp 21501 89
all 21502
imp 21503 89
+ 18152 1
= 21505 5
imp 21506 89
all 21507
imp 21508 89
imp 21509 121
imp 21504 21510
spec 16860 8330 16861
spec 21511 59 21512
= 5 8330
imp 5989 121
spec 110 5 4417
spec 21515 8330 21516
= 1 8332
refl 8330
law 21519
subst 21518 8330 5 8346 21520
mp 21514 21517 21521
mp 21500 21513 21522
= 21505 148
imp 21524 89
all 21525
imp 21526 89
imp 644 21527
imp 18908 21528
= 147 1361
imp 21530 89
all 21531
imp 21532 89
imp 108 21533
imp 16906 21534
all 21535
= 7080 148
imp 21537 89
all 21538
imp 21539 89
imp 108 21540
imp 6599 21541
all 21542
all 21543
spec 157 5 4417
spec 21544 5 21545
spec 21536 51 21546
spec 21529 1 21547
mp 16036 21548 16038
mp 644 21549 4417
mp 21496 21523 21550
intro 21551
gen 21552
gen 21553
mp 675 21491 21554
intro 21555
+ 13942 1
= 21557 7036
imp 21558 89
all 21559
imp 21560 89
= 13989 18
imp 21562 89
all 21563
imp 21564 89
imp 21565 1314
all 21566
spec 166 5 4417
spec 21567 1 21568
spec 164 51 21569
= 169 7036
imp 21571 89
all 21572
imp 21573 89
= 21557 168
imp 21575 89
all 21576
imp 21577 89
+ 1839 1
= 21579 261
imp 21580 89
all 21581
imp 21582 89
= 21579 5
imp 21584 89
all 21585
imp 21586 89
imp 6858 21587
imp 21583 21588
+ 2466 1
= 21590 17
imp 21591 89
all 21592
imp 21593 89
= 21590 5
imp 21595 89
all 21596
imp 21597 89
imp 108 21598
imp 21594 21599
all 21600
spec 125 7036 4417
spec 21601 6 21602
spec 21589 7033 21603
= 7036 6
imp 19784 21587
spec 110 7036 4417
spec 21606 6 21607
refl 6
law 21609
subst 21385 6 8323 19797 21610
subst 19784 8323 6 21611 19782
mp 21605 21608 21612
mp 21578 21604 21613
= 7 7036
imp 21615 89
all 21616
imp 21617 89
= 401 168
imp 21619 89
all 21620
imp 21621 89
imp 186 6858
imp 21622 21623
spec 16099 193 16100
spec 21624 7033 21625
mp 173 21626 4417
= 193 7033
spec 7028 7033 7029
subst 7037 7033 430 7035 7053
subst 7027 430 7033 21630 7062
mp 21628 21629 21631
mp 21618 21627 21632
mp 21574 21614 21633
mp 21561 21570 21634
intro 21635
gen 21636
gen 21637
mp 668 21556 21638
intro 21639
= 1363 709
imp 21641 89
all 21642
imp 21643 89
* 112 64
= 21645 69
spec 21642 64 4417
* 127 7431
= 21648 1
* 653 5
* 1361 17
= 21651 1528
refl 21650
law 21653
subst 21652 653 17 4417 21654
= 1 21651
spec 11769 5 13875
subst 21656 21650 21645 21657 21654
subst 21649 21650 69 21655 21658
mp 21646 21647 21659
intro 21660
mp 21644 4417 21661
intro 21662
gen 21663
mp 656 4417 21664
intro 21665
dne 21666
intro 21667
gen 21668
gen 21669
gen 21670
mp 665 21640 21671
intro 21672
+ 8789 1
= 21674 69
imp 21675 89
all 21676
imp 21677 89
= 430 8789
imp 21679 89
all 21680
imp 21681 89
= 21674 5
imp 21683 89
all 21684
imp 21685 89
imp 21686 644
imp 21682 21687
spec 21315 8789 21316
spec 21688 59 21689
= 51 8789
= 51 1
imp 21692 644
spec 110 51 4417
spec 21693 8789 21694
= 1 8789
refl 8789
law 21697
subst 21696 8789 51 8790 21698
mp 21691 21695 21699
mp 21682 21690 21700
= 21674 148
imp 21702 89
all 21703
imp 21704 89
imp 644 21705
imp 834 21706
= 16925 1361
imp 21708 89
all 21709
imp 21710 89
imp 108 21711
imp 720 21712
all 21713
spec 16940 5 16941
spec 21714 51 21715
spec 21707 1 21716
mp 640 21717 4417
mp 644 21718 4417
mp 21678 21701 21719
intro 21720
intro 21721
gen 21722
gen 21723
mp 652 21673 21724
intro 21725
= 51 365
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
imp 363 21731
imp 21732 89
= 51 300
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
imp 298 21738
imp 21739 89
s 9610
+ 21741 1
= 21742 383
imp 21743 89
all 21744
imp 21745 89
+ 388 9610
= 51 21747
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
imp 21746 21752
imp 21753 89
imp 21740 21754
imp 376 21755
all 21756
all 21757
imp 21733 89
imp 21758 21759
imp 21760 89
imp 21761 89
imp 21733 21762
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
spec 633 51 4417
s 8789
= 357 21769
imp 21770 89
all 21771
imp 21772 89
* 1 21769
+ 21774 51
= 51 21775
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
imp 21773 21780
imp 21781 89
* 168 51
s 21783
= 7 21784
imp 21785 89
all 21786
imp 21787 89
* 1 21784
+ 21789 5
= 51 21790
imp 21791 89
all 21792
imp 21793 89
imp 21794 89
imp 21788 21795
imp 21796 89
+ 11043 1
* 381 51
s 21799
= 21798 21800
imp 21801 89
all 21802
imp 21803 89
* 1 21800
+ 21805 8097
= 51 21806
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 21804 21811
imp 21812 89
imp 21797 21813
imp 376 21814
all 21815
all 21816
imp 21782 89
imp 21817 21818
imp 21819 89
imp 21820 89
imp 21782 21821
imp 21822 89
spec 21765 51 4417
+ 356 0
= 21825 21769
spec 21771 0 4417
= 21825 1
+ 51 51
= 1 21769
= 21769 1
= 1 21829
= 21829 1
+ 51 0
s 21834
= 21835 193
add0 51
law 21837
refl 21835
law 21839
subst 21836 21834 51 21838 21840
addS 51 0
law 21842
subst 21833 21835 356 21841 21843
refl 21829
law 21845
subst 21832 21829 356 21844 21846
= 21769 193
refl 21769
law 21849
subst 21848 8789 51 8790 21850
subst 21831 356 21829 21847 21851
subst 21830 21769 21829 21852 21850
+ 21829 0
add0 21829
law 21855
= 21825 7039
refl 21825
law 21858
subst 21857 356 21829 21847 21859
subst 21828 21854 21829 21856 21860
subst 21828 21829 21769 21853 21861
mp 21826 21827 21862
intro 21863
mp 21773 4417 21864
* 0 21769
+ 21866 51
= 51 21867
spec 21777 0 4417
= 1 21867
= 21867 1
+ 0 51
spec 3 51 4417
= 21867 7033
= 21866 1
* 0 21829
spec 49 21829 4417
= 21866 48
refl 21866
law 21879
subst 21878 21769 21829 21852 21880
subst 21875 21876 0 21877 21881
refl 21867
law 21883
subst 21874 21866 0 21882 21884
subst 21871 21872 51 21873 21885
subst 21870 21867 51 21886 21884
mp 21868 21869 21887
intro 21888
mp 21779 21865 21889
intro 21890
mp 21782 4417 21891
mp 21817 4417 16112
mp 21782 21893 21891
intro 21894
mp 21820 21892 21895
intro 21896
mp 21823 21824 21897
intro 21898
mp 21767 21768 21899
intro 21900
gen 21901
mp 636 21726 21902
intro 21903
= 239 7330
imp 21905 89
all 21906
imp 21907 89
+ 7335 127
= 17 21909
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
imp 21908 21914
imp 21915 89
imp 21916 89
imp 14280 21917
imp 21918 89
imp 21919 89
imp 372 21920
imp 21921 89
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
imp 14291 104
imp 21928 21929
all 21930
all 21931
imp 602 21932
all 21933
= 239 359
imp 21935 89
all 21936
imp 21937 89
+ 364 127
= 17 21939
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
imp 21938 21944
imp 21945 89
imp 21946 89
imp 6955 21947
imp 21948 89
imp 21949 89
imp 372 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
imp 8293 104
imp 21958 21959
all 21960
all 21961
ind 602
imp 6928 426
spec 428 17 4417
spec 21964 1 21965
mp 8293 21966 4417
subst 7149 1 51 21967 7151
spec 21964 5 21965
mp 21958 21969 4417
subst 5989 51 1 21968 21970
intro 21971
intro 21972
gen 21973
gen 21974
mp 21962 21963 21975
= 17 8106
imp 21977 89
imp 6772 21978
imp 21979 89
imp 21980 89
all 21981
imp 14397 7272
imp 21983 89
imp 21984 89
imp 372 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 1308 13711
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
imp 21993 21998
imp 463 1250
all 22000
all 22001
imp 22002 500
imp 22003 89
imp 22004 89
imp 372 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 1733 13744
imp 22014 89
imp 22015 89
all 22016
imp 22017 89
imp 22013 22018
all 22019
spec 573 112 4417
spec 22020 17 22021
spec 21999 5 22022
mp 21928 22023 4417
= 17 9624
imp 22025 89
imp 1308 22026
imp 22027 89
imp 22028 89
all 22029
= 239 7258
imp 22031 89
all 22032
imp 22033 89
+ 7263 127
= 17 22035
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
imp 22034 22040
imp 22041 89
imp 22042 89
imp 14397 22043
imp 22044 89
imp 22045 89
imp 372 22046
imp 22047 89
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 14491 7217
imp 22055 89
imp 22056 89
imp 372 22057
imp 22058 89
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
imp 6593 13744
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
imp 22065 22070
spec 13773 112 13774
spec 22071 5 22072
mp 22054 22073 4417
= 112 17
= 9607 1
mp 22025 4417 4417
intro 22077
intro 22078
mp 22027 4417 22079
intro 22080
dne 22081
subst 2274 17 9624 22082 6171
= 9607 7356
imp 1280 10828
imp 22085 89
imp 22086 89
imp 372 22087
imp 22088 89
imp 22089 89
all 22090
imp 22091 89
imp 22092 89
all 22093
imp 22094 89
= 9405 1929
imp 22096 89
all 22097
imp 22098 89
+ 1934 240
= 17 22100
imp 22101 89
all 22102
imp 22103 89
imp 22104 89
imp 22099 22105
imp 22106 89
imp 22107 89
imp 1923 22108
imp 22109 89
imp 22110 89
imp 372 22111
imp 22112 89
imp 22113 89
all 22114
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
imp 6593 5989
imp 22119 22120
imp 2348 13280
imp 22122 89
imp 22123 89
imp 372 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 2376 104
imp 22132 22133
all 22134
spec 22135 5 4417
spec 22121 1 22136
= 112 605
imp 22138 89
imp 22095 22139
mp 22095 4417 4417
intro 22141
intro 22142
mp 22140 4417 22143
intro 22144
dne 22145
mp 22095 22137 22146
mp 1308 4417 4417
intro 22148
intro 22149
mp 22027 4417 22150
intro 22151
dne 22152
mp 1308 22147 22153
refl 605
law 22155
subst 22084 5 1 22154 22156
subst 22076 9624 17 22083 22157
mp 22138 4417 4417
intro 22159
intro 22160
mp 22140 4417 22161
intro 22162
dne 22163
subst 9598 605 17 22158 22164
mp 22075 4417 22165
intro 22166
gen 22167
mp 22030 22074 22168
intro 22169
dne 22170
mp 37 4417 22171
intro 22172
gen 22173
mp 21982 22024 22174
intro 22175
dne 22176
intro 22177
intro 22178
gen 22179
gen 22180
intro 22181
gen 22182
mp 21934 21976 22183
gen 22184
mp 604 21904 22185
intro 22186
imp 21982 89
= 112 9624
imp 22189 89
imp 1308 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
s 20345
= 7 22196
imp 22197 89
all 22198
imp 22199 89
* 1 22196
+ 22201 5
= 112 22202
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
imp 22200 22207
imp 22208 89
imp 22209 89
all 22210
imp 14560 89
all 22212
imp 22213 89
all 22214
spec 457 5 4417
spec 22215 1 22216
spec 455 112 22217
= 127 7356
imp 22219 89
imp 6593 22220
imp 22221 89
imp 22222 89
all 22223
imp 22224 89
spec 22223 1 4417
= 127 365
imp 22227 89
all 22228
imp 22229 89
imp 22230 89
imp 363 22231
imp 22232 89
= 377 300
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 298 22238
imp 22239 89
= 377 1092
imp 22241 89
all 22242
imp 22243 89
imp 22244 89
imp 1091 22245
imp 22246 89
imp 22240 22247
imp 1165 22248
all 22249
all 22250
= 169 1170
imp 22252 89
all 22253
imp 22254 89
+ 1175 17
= 127 22256
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
imp 22255 22261
imp 22262 89
imp 22263 89
imp 22251 22264
imp 22265 89
imp 22266 89
imp 22233 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
spec 1306 17 4417
= 357 7011
imp 22274 89
all 22275
imp 22276 89
+ 14630 51
= 112 22278
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
imp 22277 22283
imp 22284 89
* 381 127
s 22286
= 519 22287
imp 22288 89
all 22289
imp 22290 89
* 1 22287
+ 22292 517
= 240 22293
imp 22294 89
all 22295
imp 22296 89
imp 22297 89
imp 22291 22298
imp 22299 89
imp 1010 22300
imp 515 22301
all 22302
all 22303
imp 22304 22210
imp 22305 89
imp 22306 89
imp 22285 22307
imp 22308 89
spec 22270 5 4417
mp 22285 4417 4417
= 401 1927
imp 22312 89
all 22313
imp 22314 89
* 14669 240
s 22316
= 1087 22317
imp 22318 89
all 22319
imp 22320 89
* 1 22317
+ 22322 1085
= 377 22323
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
imp 22321 22328
imp 22329 89
imp 15369 22330
imp 22315 22331
* 381 377
s 22333
= 1237 22334
imp 22335 89
all 22336
imp 22337 89
* 1 22334
+ 22339 1235
= 464 22340
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
imp 22338 22345
imp 22346 89
imp 867 22347
imp 7197 22348
all 22349
spec 22350 5 4417
spec 22332 1 22351
= 5994 1281
imp 22353 89
all 22354
imp 22355 89
imp 15605 6858
imp 15880 22357
spec 16099 377 16100
spec 22358 459 22359
mp 515 22360 4417
spec 102 377 4417
mp 22356 22361 22362
mp 7321 22352 22363
mp 1010 22364 4417
intro 22365
intro 22366
gen 22367
gen 22368
mp 22304 4417 22369
mp 22209 22370 4417
intro 22371
mp 22306 22311 22372
intro 22373
mp 22309 22310 22374
intro 22375
mp 22272 22273 22376
intro 22377
mp 1308 4417 22378
* 7328 17
s 22380
= 380 22381
imp 22382 89
all 22383
imp 22384 89
* 1 22381
+ 22386 378
= 112 22387
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
imp 22385 22392
imp 22393 89
= 239 22381
imp 22395 89
all 22396
imp 22397 89
+ 22386 127
= 112 22399
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
imp 22398 22404
imp 22405 89
* 7256 112
s 22407
= 9405 22408
imp 22409 89
all 22410
imp 22411 89
* 1 22408
+ 22413 240
= 127 22414
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
imp 22412 22419
imp 22420 89
= 7 22408
imp 22422 89
all 22423
imp 22424 89
+ 22413 5
= 127 22426
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
imp 22425 22431
imp 22432 89
imp 22433 9598
imp 22421 22434
* 7201 127
s 22436
= 169 22437
imp 22438 89
all 22439
imp 22440 89
* 1 22437
+ 22442 17
= 240 22443
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
imp 22441 22448
imp 22449 89
= 7 22437
imp 22451 89
all 22452
imp 22453 89
+ 22442 5
= 240 22455
imp 22456 89
all 22457
imp 22458 89
imp 22459 89
imp 22454 22460
imp 22461 89
imp 22462 104
imp 22450 22463
all 22464
imp 15369 104
imp 15357 22466
all 22467
all 22468
= 464 329
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
imp 327 22474
imp 22475 89
= 464 341
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 340 22481
imp 22482 89
imp 22483 104
imp 22476 22484
all 22485
all 22486
all 22487
spec 354 17 4417
spec 22488 5 22489
spec 22469 238 22490
spec 22465 112 22491
spec 22435 9624 22492
mp 22406 22493 4417
= 9405 241
imp 22495 89
all 22496
imp 22497 89
= 11254 459
imp 22499 89
all 22500
imp 22501 89
* 459 112
s 22503
= 7 22504
imp 22505 89
all 22506
imp 22507 89
* 1 22504
+ 22509 5
= 127 22510
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
imp 22508 22515
imp 22516 89
= 467 22408
imp 22518 89
all 22519
imp 22520 89
+ 22413 465
= 127 22522
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 22521 22527
imp 22528 89
imp 22517 22529
imp 22502 22530
imp 7321 22301
all 22532
spec 22533 127 4417
spec 22531 1 22534
spec 92 238 4417
mp 22498 22535 22536
mp 22209 22537 4417
mp 22394 22494 22538
mp 22189 22379 22539
intro 22540
mp 22192 22226 22541
intro 22542
mp 22225 4417 22543
intro 22544
gen 22545
mp 22211 22218 22546
intro 22547
dne 22548
intro 22549
mp 499 4417 4417
intro 22551
intro 22552
mp 501 4417 22553
intro 22554
dne 22555
mp 499 22550 22556
intro 22557
mp 483 4417 4417
intro 22559
intro 22560
mp 501 4417 22561
intro 22562
dne 22563
mp 483 22558 22564
intro 22565
mp 502 4417 4417
intro 22567
intro 22568
mp 504 4417 22569
intro 22570
dne 22571
mp 502 22566 22572
intro 22573
mp 504 4417 15259
intro 22575
dne 22576
mp 372 22574 22577
intro 22578
mp 505 22579 4417
mp 22195 4417 22580
intro 22581
gen 22582
mp 507 4417 22583
intro 22584
dne 22585
mp 22188 4417 22586
intro 22587
gen 22588
mp 510 4417 22589
intro 22590
dne 22591
intro 22592
gen 22593
gen 22594
gen 22595
mp 574 22187 22596
intro 22597
imp 316 89
all 22599
+ 811 5
= 22601 17
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
imp 340 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
* 193 5
spec 446 22612 4417
spec 22611 17 22613
imp 348 89
all 22615
imp 22616 89
spec 22615 1 4417
= 22601 240
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
imp 340 22623
imp 22624 89
imp 22625 348
* 737 1
+ 22627 5
= 22628 377
imp 22629 89
all 22630
imp 22631 89
imp 22632 89
imp 14428 22633
imp 22634 89
imp 22635 14437
all 22636
= 309 464
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 298 22642
imp 22643 89
= 464 300
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
imp 298 22649
imp 22650 89
imp 22644 22651
all 22652
all 22653
spec 451 112 4417
spec 22654 17 22655
spec 22637 5 22656
spec 22626 1 22657
mp 316 22658 4417
mp 307 22618 22659
intro 22660
mp 22617 4417 22661
intro 22662
gen 22663
mp 22600 22614 22664
intro 22665
dne 22666
gen 22667
gen 22668
gen 22669
mp 458 22598 22670
intro 22671
mp 298 4417 4417
intro 22673
intro 22674
mp 315 4417 22675
intro 22676
dne 22677
mp 298 4417 22678
mp 313 4417 4417
intro 22680
intro 22681
mp 315 4417 22682
intro 22683
dne 22684
spec 331 1 4417
+ 16806 17
= 22687 42
= 811 328
spec 66 294 4417
spec 22689 1 22690
refl 309
law 22692
subst 22688 308 299 22691 22693
= 1 22687
subst 22695 309 127 4417 22693
subst 7488 309 300 22694 22696
mp 301 22686 22697
intro 22698
mp 333 4417 22699
intro 22700
gen 22701
mp 312 22685 22702
intro 22703
dne 22704
mp 304 22679 22705
intro 22706
intro 22707
gen 22708
gen 22709
gen 22710
gen 22711
mp 452 22672 22712
intro 22713
= 279 168
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
imp 278 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 445 22724
all 22725
= 11323 0
imp 22727 89
all 22728
imp 22729 89
imp 22730 89
imp 6828 22731
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
ind 445
+ 58 0
= 22738 0
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
imp 434 22743
imp 22744 89
spec 22734 0 4417
* 193 0
+ 22747 0
= 22748 0
spec 22740 0 4417
* 6 0
+ 22751 0
= 22752 1
mul0 193
law 22754
add0 22747
law 22756
subst 22753 22747 0 22755 22757
mp 22749 22750 22758
intro 22759
mp 22742 21307 22760
intro 22761
mp 22745 22746 22762
intro 22763
mp 22736 22737 22764
+ 249 5
= 22766 261
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
imp 11338 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
mp 439 4417 4417
intro 22777
intro 22778
mp 441 4417 22779
intro 22780
dne 22781
+ 19933 5
= 22783 238
imp 22784 89
all 22785
imp 22786 89
imp 22787 89
imp 11353 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
= 6 261
imp 22794 89
= 14664 238
imp 22796 89
all 22797
imp 22798 89
+ 249 168
= 22800 261
imp 22801 89
all 22802
imp 22803 89
imp 22804 89
imp 22799 22805
imp 22806 89
spec 22791 6 4417
imp 19781 89
= 14670 5
imp 22810 89
all 22811
imp 22812 89
imp 22809 22813
imp 6858 22814
spec 210 6 4417
spec 22815 261 22816
mp 16044 22817 4417
mp 22795 22818 4417
mp 22799 4417 22819
+ 266 6
= 22821 168
spec 22802 1 4417
+ 246 168
= 22824 1
s 279
+ 246 17
s 22827
= 22828 193
refl 22826
law 22830
subst 22829 279 17 4417 22831
addS 266 5
law 22833
subst 22825 22826 168 22832 22834
mp 22822 22823 22835
intro 22836
mp 22804 22820 22837
intro 22838
mp 22807 22808 22839
intro 22840
mp 22793 4417 22841
intro 22842
+ 249 0
= 22844 261
imp 22845 89
all 22846
imp 22847 89
imp 22848 89
imp 16914 22849
imp 22850 89
spec 22791 0 4417
spec 434 112 4417
mp 16914 4417 22853
* 261 193
+ 22855 0
= 22856 168
spec 22846 193 4417
* 238 6
+ 22859 0
= 22860 1
+ 266 261
+ 246 238
= 22863 1
+ 64 1
+ 64 168
= 22865 22866
= 1 238
subst 21385 6 261 4417 21610
refl 261
law 22870
subst 22868 261 6 22869 22871
+ 58 6
refl 22873
law 22874
subst 22867 6 261 22872 22875
subst 22864 22821 168 22835 22876
mulS 261 1
law 22878
add0 22855
law 22880
subst 22861 22855 22862 22879 22881
subst 22861 22862 168 22877 22882
mp 22857 22858 22883
intro 22884
mp 22848 22854 22885
intro 22886
mp 22851 22852 22887
intro 22888
mp 22793 4417 22889
intro 22890
mp 22795 22843 22891
intro 22892
dne 22893
mp 22793 4417 22894
intro 22895
gen 22896
mp 438 22782 22897
intro 22898
dne 22899
intro 22900
mp 278 4417 4417
intro 22902
intro 22903
mp 441 4417 22904
intro 22905
dne 22906
mp 278 22901 22907
mp 22776 4417 22908
intro 22909
gen 22910
mp 444 4417 22911
intro 22912
dne 22913
intro 22914
gen 22915
mp 22726 22765 22916
gen 22917
mp 447 22714 22918
intro 22919
imp 97 434
spec 175 0 4417
spec 22921 1 22922
mp 97 22923 6866
gen 22924
mp 435 22920 22925
intro 22926
= 5 51
= 17 51
= 239 7011
imp 22930 89
all 22931
imp 22932 89
+ 14630 127
= 112 22934
imp 22935 89
all 22936
imp 22937 89
imp 22938 89
imp 22933 22939
imp 22940 89
= 112 1
imp 14638 22942
imp 22941 22943
= 169 7088
imp 22945 89
all 22946
imp 22947 89
+ 14594 17
= 127 22949
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
imp 22948 22954
imp 22955 89
= 7 7088
imp 22957 89
all 22958
imp 22959 89
+ 14594 5
= 127 22961
imp 22962 89
all 22963
imp 22964 89
imp 22965 89
imp 22960 22966
imp 22967 89
imp 22968 104
imp 22956 22969
all 22970
= 377 329
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
imp 327 22976
imp 22977 89
= 377 341
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
imp 340 22983
imp 22984 89
imp 22985 104
imp 22978 22986
all 22987
all 22988
all 22989
spec 354 5 4417
spec 22990 1 22991
spec 352 0 22992
spec 22971 17 22993
spec 22944 51 22994
mp 413 22995 4417
mp 372 22996 4417
intro 22997
mp 413 4417 4417
intro 22999
intro 23000
mp 415 4417 23001
intro 23002
dne 23003
mp 413 22998 23004
intro 23005
mp 400 4417 4417
intro 23007
intro 23008
mp 415 4417 23009
intro 23010
dne 23011
mp 400 23006 23012
intro 23013
mp 416 4417 4417
intro 23015
intro 23016
mp 418 4417 23017
intro 23018
dne 23019
mp 416 23014 23020
intro 23021
mp 418 4417 15259
intro 23023
dne 23024
mp 372 23022 23025
intro 23026
mp 419 23027 4417
mp 22929 4417 23028
intro 23029
gen 23030
mp 421 4417 23031
intro 23032
dne 23033
mp 22928 4417 23034
intro 23035
gen 23036
mp 424 4417 23037
intro 23038
dne 23039
intro 23040
gen 23041
gen 23042
mp 429 22927 23043
intro 23044
+ 811 17
= 23046 240
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
imp 327 23051
imp 23052 89
+ 16967 112
= 23054 377
imp 23055 89
all 23056
imp 23057 89
imp 23058 89
imp 16787 23059
imp 23060 89
= 7 16156
imp 23062 89
all 23063
imp 23064 89
+ 16967 5
= 23066 377
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
imp 23065 23071
imp 23072 89
imp 23073 5989
imp 23061 23074
+ 16979 17
= 23076 464
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
imp 16187 23081
imp 23082 89
= 7 16183
imp 23084 89
all 23085
imp 23086 89
+ 16979 5
= 23088 464
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
imp 23087 23093
imp 23094 89
imp 23095 104
imp 23083 23096
all 23097
= 267 516
imp 23099 89
all 23100
imp 23101 89
imp 23102 89
imp 265 23103
imp 23104 89
= 279 516
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
imp 278 23110
imp 23111 89
imp 23112 104
imp 23105 23113
all 23114
all 23115
spec 291 127 4417
spec 23116 293 23117
spec 23098 5 23118
spec 23075 1 23119
+ 16161 5
= 377 23121
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
imp 23065 23126
imp 23127 89
imp 23128 23073
+ 17001 5
= 23130 464
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
imp 858 23135
imp 23136 89
imp 867 23137
all 23138
= 516 300
imp 23140 89
all 23141
imp 23142 89
imp 23143 89
imp 298 23144
imp 23145 89
= 309 516
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
imp 298 23151
imp 23152 89
imp 23146 23153
all 23154
all 23155
spec 320 127 4417
spec 23156 112 23157
spec 23139 17 23158
spec 23129 5 23159
mp 336 23160 4417
mp 23053 23120 23161
spec 23129 1 23159
mp 348 23163 4417
mp 22625 23162 23164
intro 23165
intro 23166
gen 23167
gen 23168
gen 23169
gen 23170
gen 23171
mp 355 23045 23172
intro 23173
mp 306 4417 22675
intro 23175
dne 23176
mp 298 4417 23177
spec 23048 1 4417
= 22687 1
subst 23180 300 127 16730 22694
mp 310 23179 23181
intro 23182
mp 23050 4417 23183
intro 23184
gen 23185
mp 303 16723 23186
intro 23187
dne 23188
mp 313 23178 23189
intro 23190
intro 23191
gen 23192
gen 23193
gen 23194
gen 23195
mp 321 23174 23196
intro 23197
imp 251 89
all 23199
= 247 22827
= 11204 12283
= 127 112
imp 23202 23203
= 11859 13
= 240 5
imp 23205 23206
all 23207
spec 46 112 4417
spec 23208 17 23209
spec 23204 246 23210
+ 20345 127
= 23212 1
+ 19933 112
+ 20345 112
= 23214 23215
= 401 241
imp 23217 89
all 23218
imp 23219 89
= 239 459
imp 23221 89
all 23222
imp 23223 89
+ 536 112
= 23225 377
+ 19933 127
= 23227 377
imp 23228 204
imp 23226 23229
imp 23224 23230
= 9405 1281
imp 23232 89
all 23233
imp 23234 89
+ 1169 127
= 23236 464
* 459 1
+ 23238 240
= 23239 464
imp 23240 204
imp 23237 23241
imp 23235 23242
all 23243
= 11254 1927
imp 23245 89
all 23246
imp 23247 89
+ 1282 240
= 23249 516
* 1281 1
+ 23251 17
= 23252 516
imp 23253 204
imp 23250 23254
imp 23248 23255
all 23256
all 23257
= 239 2349
imp 23259 89
all 23260
imp 23261 89
+ 1928 112
= 23263 986
* 1927 1
+ 23265 17
= 23266 986
imp 23267 204
imp 23264 23268
imp 23262 23269
all 23270
all 23271
all 23272
= 247 1234
= 250 1234
imp 23275 204
imp 23274 23276
imp 245 23277
all 23278
all 23279
all 23280
all 23281
spec 259 240 4417
spec 23282 127 23283
spec 23273 17 23284
spec 23258 112 23285
spec 23244 1 23286
spec 23231 5 23287
mp 23220 23288 4417
mp 251 23289 4417
mp 248 23290 4417
mp 108 5993 23291
= 9405 459
imp 23293 89
all 23294
imp 23295 89
= 23212 377
= 23214 377
imp 23298 679
imp 23297 23299
imp 23296 23300
= 11254 1281
imp 23302 89
all 23303
imp 23304 89
+ 1169 240
= 23306 464
+ 23238 127
= 23308 464
imp 23309 204
imp 23307 23310
imp 23305 23311
all 23312
= 11268 1927
imp 23314 89
all 23315
imp 23316 89
+ 1282 377
= 23318 516
imp 23319 23254
imp 23317 23320
all 23321
all 23322
spec 23273 112 23284
spec 23323 17 23324
spec 23313 5 23325
spec 23301 1 23326
mp 245 23327 4417
mp 248 23328 4417
mp 251 23329 4417
mp 204 23292 23330
subst 9682 5 1 23331 9684
subst 7149 1 5 23332 7151
refl 22827
law 23334
subst 23216 5 1 23333 23335
= 1 23225
refl 250
law 23338
subst 23337 250 240 4417 23339
subst 5524 250 22827 23336 23340
subst 23213 240 22827 23341 4417
mp 23201 23211 23342
mp 22075 4417 23343
intro 23344
gen 23345
mp 23200 4417 23346
intro 23347
dne 23348
mp 37 4417 23349
intro 23350
gen 23351
mp 270 4417 23352
intro 23353
dne 23354
intro 23355
mp 283 4417 4417
intro 23357
intro 23358
mp 285 4417 23359
intro 23360
dne 23361
mp 283 23356 23362
intro 23363
mp 285 4417 22904
intro 23365
dne 23366
mp 278 23364 23367
intro 23368
mp 286 23369 4417
intro 23370
mp 271 4417 4417
intro 23372
intro 23373
mp 273 4417 23374
intro 23375
dne 23376
mp 271 23371 23377
intro 23378
intro 11369
intro 23380
mp 273 4417 23381
intro 23382
dne 23383
mp 265 23379 23384
intro 23385
mp 274 23386 4417
intro 23387
intro 23388
gen 23389
gen 23390
gen 23391
gen 23392
mp 292 23198 23393
intro 23394
s 23212
+ 23396 1
= 23397 23212
imp 23398 89
all 23399
imp 23400 89
spec 181 247 4417
+ 23225 1
= 23403 23212
imp 23404 89
all 23405
imp 23406 89
= 23397 23225
imp 23408 89
all 23409
imp 23410 89
+ 22503 240
s 23412
+ 23413 1
+ 11259 127
= 23414 23415
imp 23416 89
all 23417
imp 23418 89
+ 23415 1
= 23420 5
imp 23421 89
all 23422
imp 23423 89
= 23414 5
imp 23425 89
all 23426
imp 23427 89
imp 23424 23428
imp 23419 23429
* 1281 127
+ 23431 377
s 23432
+ 23433 1
= 23434 17
imp 23435 89
all 23436
imp 23437 89
= 23434 5
imp 23439 89
all 23440
imp 23441 89
imp 108 23442
imp 23438 23443
all 23444
s 247
spec 125 23446 4417
spec 23445 250 23447
spec 23430 247 23448
+ 20345 241
+ 23450 1
= 23451 23225
imp 23452 89
all 23453
imp 23454 89
= 23397 23450
imp 23456 89
all 23457
imp 23458 89
+ 22503 459
= 23414 23460
imp 23461 89
all 23462
imp 23463 89
+ 23460 1
= 23465 5
imp 23466 89
all 23467
imp 23468 89
imp 23469 23428
imp 23464 23470
spec 23445 22863 23447
spec 23471 250 23472
+ 20345 238
+ 23474 1
= 23475 23450
imp 23476 89
all 23477
imp 23478 89
= 23397 23474
imp 23480 89
all 23481
imp 23482 89
+ 22503 241
= 23414 23484
imp 23485 89
all 23486
imp 23487 89
+ 23484 1
= 23489 5
imp 23490 89
all 23491
imp 23492 89
imp 23493 23428
imp 23488 23494
+ 246 261
spec 23445 23496 23447
spec 23495 22863 23497
= 23446 23496
= 23396 1
imp 23500 23428
spec 110 23446 4417
spec 23501 23496 23502
= 1 23474
addS 246 112
law 23505
refl 23496
law 23507
subst 23504 23496 23446 23506 23508
mp 23499 23503 23509
mp 23483 23498 23510
+ 20345 1
= 23512 20345
imp 23513 89
all 23514
imp 23515 89
+ 22503 1
= 23517 22503
imp 23518 89
all 23519
imp 23520 89
= 9405 5
imp 23522 89
all 23523
imp 23524 89
+ 22503 5
= 23489 23526
imp 23527 89
all 23528
imp 23529 89
imp 23525 23530
imp 23521 23531
+ 23431 1
= 23533 23431
imp 23534 89
all 23535
imp 23536 89
+ 23431 17
+ 23538 1
+ 23431 5
= 23539 23540
imp 23541 89
all 23542
imp 23543 89
imp 108 23544
imp 23537 23545
all 23546
+ 15120 1
= 23548 112
imp 23549 89
all 23550
imp 23551 89
+ 15120 17
+ 23553 1
= 23554 135
imp 23555 89
all 23556
imp 23557 89
imp 108 23558
imp 23552 23559
all 23560
all 23561
spec 144 246 4417
spec 23562 246 23563
spec 23547 261 23564
spec 23532 238 23565
spec 92 246 4417
mp 23516 23566 23567
mp 245 23568 4417
mp 23479 23511 23569
mp 23459 23473 23570
+ 536 1
= 23572 23225
imp 23573 89
all 23574
imp 23575 89
= 23451 536
imp 23577 89
all 23578
imp 23579 89
= 23465 11259
imp 23581 89
all 23582
imp 23583 89
= 11260 5
imp 23585 89
all 23586
imp 23587 89
imp 23588 23469
imp 23584 23589
+ 23431 1281
+ 23591 1
= 23592 17
imp 23593 89
all 23594
imp 23595 89
= 23592 5
imp 23597 89
all 23598
imp 23599 89
imp 108 23600
imp 23596 23601
all 23602
spec 125 22863 4417
spec 23603 249 23604
spec 23590 250 23605
* 241 168
+ 23607 1
= 23608 536
imp 23609 89
all 23610
imp 23611 89
= 23451 23607
imp 23613 89
all 23614
imp 23615 89
* 459 261
= 23465 23617
imp 23618 89
all 23619
imp 23620 89
+ 23617 1
= 23622 5
imp 23623 89
all 23624
imp 23625 89
imp 23626 23469
imp 23621 23627
spec 23603 22859 23604
spec 23628 249 23629
= 22863 22859
= 23450 1
imp 23632 23469
spec 110 22863 4417
spec 23633 22859 23634
= 1 23607
mulS 238 5
law 23637
refl 22859
law 23639
subst 23636 22859 22863 23638 23640
mp 23631 23635 23641
mp 23616 23630 23642
= 23622 1169
imp 23644 89
all 23645
imp 23646 89
imp 6858 23647
imp 22502 23648
= 11268 1281
imp 23650 89
all 23651
imp 23652 89
= 11274 1282
imp 23654 89
all 23655
imp 23656 89
imp 108 23657
imp 23653 23658
all 23659
= 15019 112
imp 23661 89
all 23662
imp 23663 89
* 1927 17
+ 23665 1
= 23666 148
imp 23667 89
all 23668
imp 23669 89
imp 108 23670
imp 23664 23671
all 23672
all 23673
spec 157 238 4417
spec 23674 238 23675
spec 23660 6 23676
spec 23649 1 23677
mp 22498 23678 22536
mp 186 23679 4417
mp 23612 23643 23680
mp 23580 23606 23681
= 250 250
spec 23574 17 4417
mp 23683 23684 23339
intro 23685
mp 23576 23682 23686
mp 23455 23571 23687
mp 23411 23449 23688
= 250 247
= 23225 1
imp 23691 23424
spec 110 250 4417
spec 23692 247 23693
= 1 23212
refl 247
law 23696
subst 23695 247 240 4417 23697
subst 23691 240 247 23698 4417
mp 23690 23694 23699
mp 23407 23689 23700
mp 23401 23402 23701
intro 23702
imp 204 89
spec 236 1 4417
spec 235 5 23705
mp 23704 23706 4417
mp 186 23703 23707
intro 23708
dne 23709
intro 23710
intro 23711
intro 23712
gen 23713
gen 23714
gen 23715
gen 23716
gen 23717
gen 23718
mp 260 23395 23719
intro 23720
imp 7149 89
spec 209 5 19082
imp 687 679
spec 206 5 4417
spec 23724 1 23725
mp 200 23726 4417
mp 204 23723 23727
spec 21515 1 21516
subst 7149 1 5 4417 7151
mp 104 23729 23730
mp 108 4417 23731
intro 23732
mp 23722 23728 23733
intro 23734
gen 23735
gen 23736
mp 237 23721 23737
intro 23738
imp 117 89
= 221 220
= 220 9576
= 17 112
imp 23742 23743
imp 19753 23744
= 9576 221
imp 23746 1757
imp 1314 23747
all 23748
spec 226 5 4417
spec 23749 17 23750
spec 23745 1 23751
imp 21342 724
spec 206 17 4417
spec 23753 5 23754
mp 23740 23755 4417
mp 735 23752 23756
* 112 6
= 1 23758
refl 220
law 23760
subst 23759 220 221 4417 23761
mp 23741 23757 23762
subst 9682 5 17 23763 9684
mp 37 4417 23764
intro 23765
= 9576 220
imp 23767 22075
imp 132 23768
* 127 193
= 23770 221
imp 23771 9907
imp 10312 23772
all 23773
spec 226 17 4417
spec 23774 5 23775
spec 23769 1 23776
mp 117 23777 4417
mp 222 23778 4417
mp 37 4417 23779
intro 23780
mp 23740 23766 23781
intro 23782
dne 23783
intro 23784
gen 23785
gen 23786
gen 23787
mp 230 23739 23788
intro 23789
= 20936 0
= 127 128
= 1 11212
refl 11210
law 23794
subst 23793 11210 112 11216 23795
subst 23792 0 1 7152 23796
subst 9598 113 17 4417 23797
intro 23798
= 22865 0
= 17993 0
imp 23801 191
spec 218 64 4417
spec 23802 1 23803
+ 7431 5
= 23805 1
= 1 21351
mulS 1 5
law 23808
refl 20936
law 23810
subst 23807 20936 22865 23809 23811
subst 23806 20936 0 4417 23812
mp 23800 23804 23813
mp 191 23799 23814
intro 23815
+ 23758 20936
+ 23758 0
= 23817 23818
+ 1 21351
= 23820 7039
= 21351 0
imp 23821 23822
+ 1 21356
= 23824 13
= 21356 5
imp 23825 23826
all 23827
spec 46 20936 4417
spec 23828 0 23829
spec 23823 23758 23830
* 127 168
+ 23832 21351
= 23833 1
* 113 6
* 13988 168
= 23836 1
* 112 168
= 23838 1
+ 23832 0
= 1 23840
add0 23758
law 23842
refl 23818
law 23844
subst 23841 23818 23758 23843 23845
= 1 23832
refl 23758
law 23848
subst 23847 23758 8319 4417 23849
subst 23839 23758 23818 23846 23850
* 1 168
= 23836 23852
refl 23835
law 23854
subst 23853 113 17 4417 23855
subst 23837 8319 23818 23851 23856
+ 8097 112
+ 64 23858
+ 1 23859
= 1 23836
* 12283 8323
+ 5 127
* 23863 13923
= 23864 1
+ 1 64
+ 23866 23858
+ 20028 1
+ 5 17993
= 23868 23869
spec 22 64 17337
spec 23870 23858 23871
* 1 8323
* 112 8323
+ 23873 23874
* 5 13923
* 127 13923
+ 23876 23877
= 23878 1
+ 23866 23874
+ 20028 23877
= 23881 23868
= 23877 1
+ 112 8097
spec 11205 8097 11206
+ 18152 148
* 127 51
+ 23887 146
= 23888 1
+ 112 148
+ 127 146
= 23891 128
refl 23890
law 23893
subst 23892 148 8097 8109 23894
= 23888 11184
spec 53 112 4417
refl 23886
law 23898
subst 23896 18152 112 23897 23899
subst 23889 23890 23884 23895 23900
* 127 430
+ 23887 1363
= 23902 23903
spec 20095 51 20096
spec 23904 5 23905
subst 23883 23886 23884 23901 23906
subst 23883 23884 23858 23885 23907
refl 23880
law 23909
subst 23882 23874 23858 23908 23910
+ 1 23877
= 23878 23912
= 23876 1
+ 52 64
+ 8330 7431
+ 1 7431
= 23916 23917
refl 23915
law 23919
subst 23918 52 1 17438 23920
spec 17443 5 17444
subst 23914 23915 23866 23921 23922
refl 23875
law 23924
subst 23913 23873 23866 23923 23925
subst 23879 23880 23867 23911 23926
* 23863 1
+ 59 1363
= 23928 23929
spec 79 112 17454
spec 23930 8323 23931
subst 23865 23875 23867 23927 23932
subst 23865 23867 23860 23872 23933
* 12283 6
* 23863 168
= 23936 23928
refl 23935
law 23938
subst 23937 6 8323 19797 23939
spec 11205 1 11206
subst 23853 113 12283 23941 23855
subst 23837 23935 23862 23940 23942
subst 23837 23862 23860 23934 23943
subst 23861 23835 23860 23944 23855
+ 23858 23866
+ 1399 127
+ 23947 20028
= 23948 1
+ 64 112
+ 1 23950
+ 8097 23951
+ 7431 127
+ 5 23953
+ 1399 23954
= 23955 1
+ 8097 23950
+ 1 23957
+ 1399 23953
+ 5 23959
= 23960 8
+ 1399 17993
+ 7431 11032
= 23962 23963
spec 20200 64 20201
spec 23964 112 23965
refl 23958
law 23967
subst 23961 23957 23859 23966 23968
spec 20200 1 20201
spec 19235 23950 23970
subst 23956 23958 23860 23969 23971
+ 112 23866
+ 8097 23973
+ 127 20028
+ 1399 23975
= 23976 11032
= 23975 1
+ 112 64
+ 1 23979
+ 127 7431
+ 5 23981
= 23982 8
spec 11205 64 11206
refl 23980
law 23985
subst 23983 23979 23950 23984 23986
spec 13973 64 17771
subst 23978 23980 23951 23987 23988
refl 23974
law 23990
subst 23977 23973 23951 23989 23991
+ 23947 1
+ 1399 128
= 23993 23994
+ 1036 5
+ 23996 1
= 23997 20197
all 23998
spec 23 8097 4417
spec 23999 112 24000
spec 23995 23866 24001
subst 23949 23974 23952 23992 24002
subst 23949 23952 23860 23972 24003
+ 23858 20936
+ 23947 21351
= 24006 23993
= 21351 1
= 21351 59
subst 24009 6 8323 19797 23811
subst 24008 23873 23866 23923 24010
refl 24005
law 24012
subst 24007 20936 23866 24011 24013
= 23833 23820
= 23832 1
= 23832 1363
subst 24017 6 8323 19797 23849
subst 24016 23874 23858 23908 24018
refl 23817
law 24020
subst 24015 23758 23858 24019 24021
subst 23834 24005 23946 24014 24022
subst 23834 23946 23860 24004 24023
subst 23834 23860 23835 23945 24024
subst 23834 23835 23818 23857 24025
mp 23819 23831 24026
mp 23791 23816 24027
mp 22075 4417 24028
intro 24029
gen 24030
mp 116 4417 24031
intro 24032
dne 24033
intro 24034
intro 24035
gen 24036
gen 24037
gen 24038
mp 227 23790 24039
intro 24040
+ 5 193
= 24042 0
= 193 0
imp 24043 24044
imp 217 24045
all 24046
= 7039 0
imp 24048 1616
ind 217
mp 24049 24050 6950
= 9 0
nz 8
law 24053
s 18
= 24055 1
+ 17 6
= 1 24057
addS 5 1
law 24059
refl 24042
law 24061
subst 24058 24042 9 24060 24062
subst 24056 24042 0 4417 24063
mp 24052 24054 24064
intro 24065
dne 24066
intro 24067
intro 24068
gen 24069
mp 24047 24051 24070
gen 24071
mp 219 24041 24072
intro 24073
spec 16099 1 16100
spec 6860 5 24075
spec 14947 1 14948
mp 108 24077 4417
mp 187 24078 4417
mp 186 24076 24079
mp 204 24080 4417
mp 16081 16082 24081
intro 24082
dne 24083
intro 24084
intro 24085
gen 24086
gen 24087
mp 215 24074 24088
intro 24089
mp 192 21251 4417
spec 1477 1 4417
+ 238 5
= 24093 1
= 1 133
refl 135
law 24096
subst 24095 135 17 4417 24097
subst 2274 17 135 24098 6171
= 24093 128
+ 51 12283
+ 112 193
+ 127 6
= 1 24103
= 24103 1
+ 127 8323
= 24106 1
+ 51 13988
= 24108 430
refl 13969
law 24110
subst 24109 113 12283 23941 24111
+ 127 430
+ 51 128
= 24113 24114
spec 17763 51 17764
spec 24115 1 24116
subst 24107 13969 24101 24112 24117
= 24103 128
refl 24102
law 24120
subst 24119 193 430 7062 24121
subst 24105 13968 24101 24118 24122
subst 24104 24102 24101 24123 24121
+ 11170 1
+ 11172 5
= 24126 1
+ 11172 1
= 24128 24114
spec 19248 112 19249
spec 24129 1 24130
subst 24127 13969 24101 24112 24131
= 24093 13
refl 401
law 24134
subst 24133 261 11170 11226 24135
subst 24094 24125 24101 24132 24136
subst 24094 24101 24102 24124 24137
subst 24100 193 5 11321 24138
subst 24094 135 17 24099 24139
mp 6851 24092 24140
intro 24141
mp 1479 4417 24142
intro 24143
gen 24144
mp 196 24091 24145
intro 24146
dne 24147
mp 6854 4417 24148
intro 24149
= 112 113
subst 24151 0 1 7152 13704
subst 22942 25 5 4417 24152
mp 37 4417 24153
intro 24154
dne 24155
mp 6854 4417 24156
intro 24157
mp 192 24150 24158
intro 24159
dne 24160
mp 6854 4417 24161
intro 24162
gen 24163
mp 107 4417 24164
intro 24165
dne 24166
intro 24167
intro 24168
gen 24169
gen 24170
mp 211 24090 24171
intro 24172
imp 186 89
= 8 168
imp 24175 89
all 24176
imp 24177 89
imp 24174 24178
all 24179
imp 206 24180
all 24181
imp 97 89
imp 24183 21280
all 24184
ind 206
mp 97 4417 6866
intro 24187
dne 24188
intro 24189
gen 24190
mp 24185 24186 24191
= 25 261
imp 24193 89
all 24194
imp 24195 89
spec 175 1 4417
spec 174 17 24197
spec 23753 1 4417
= 239 6
imp 24200 89
all 24201
imp 24202 89
imp 900 24203
spec 175 17 4417
spec 24204 1 24205
mp 121 24206 4417
subst 16096 193 5 11321 24207
mp 6854 4417 24208
intro 24209
mp 687 24199 24210
mp 679 24198 24211
subst 21338 193 5 11321 24212
mp 24196 4417 24213
intro 24214
gen 24215
mp 196 24091 24216
intro 24217
dne 24218
mp 24178 4417 24219
intro 24220
spec 97 6 4417
subst 21264 0 1 7152 24222
mp 24178 4417 24223
intro 24224
mp 192 24221 24225
intro 24226
dne 24227
intro 24228
gen 24229
intro 24230
gen 24231
mp 24182 24192 24232
mp 207 24173 24233
intro 24234
imp 24044 89
= 6 193
imp 24237 89
all 24238
imp 24239 89
imp 24236 24240
imp 198 24241
all 24242
= 0 193
imp 24244 89
all 24245
imp 24246 89
imp 1629 24247
ind 198
dne 10594
intro 24250
mp 24248 24249 24251
= 193 193
spec 24238 1 4417
refl 193
law 24255
mp 24253 24254 24256
intro 24257
intro 24258
intro 24259
gen 24260
mp 24243 24252 24261
mp 199 24235 24262
intro 24263
mp 186 24076 4417
spec 110 1 4417
spec 109 5 24266
subst 9682 5 1 4417 9684
mp 7149 24267 24268
mp 204 24265 24269
mp 16081 16082 24270
intro 24271
intro 24272
gen 24273
gen 24274
mp 190 24264 24275
intro 24276
nz 1
law 24278
= 24042 7041
+ 1 6
= 24281 7039
= 6 0
imp 24282 24283
+ 1 168
= 24285 13
= 168 5
imp 24286 24287
all 24288
spec 46 193 4417
spec 24289 0 24290
spec 24284 5 24291
= 24057 1
= 1 13698
refl 7041
law 24295
subst 24294 7041 5 19787 24296
subst 19766 5 7041 24297 4417
+ 17 8323
= 24299 1
+ 17 430
= 24301 19775
spec 17611 51 17612
spec 24302 1 24303
subst 24300 18751 19763 19773 24304
= 24057 25
subst 24306 193 430 7062 24062
subst 24293 18750 19763 24305 24307
subst 24293 19763 7 19802 24308
subst 24293 7 7041 24298 24309
mp 24280 24292 24310
mp 24044 24279 24311
mp 89 4417 24312
intro 24313
gen 24314
mp 179 4417 24315
intro 24316
dne 24317
intro 24318
gen 24319
mp 182 24277 24320
intro 24321
spec 21620 1 4417
+ 261 5
= 24324 193
= 1 135
refl 25
law 24327
subst 24326 25 5 4417 24328
subst 9682 5 25 24329 9684
= 24324 1
+ 51 42
s 25
s 135
= 1 24334
= 24334 1
+ 42 51
+ 12248 51
= 24338 1
+ 1 13923
spec 18752 17 18754
+ 1 13942
+ 5 1839
= 24343 8
refl 24342
law 24345
subst 24344 13942 13923 13943 24346
+ 12248 1
= 24348 17609
spec 22 17 17337
spec 24349 51 24350
subst 24339 24342 24340 24347 24351
subst 24339 24340 24332 24341 24352
s 42
= 1 24338
+ 42 0
s 24356
+ 12248 0
s 24358
= 24359 193
add0 42
law 24361
refl 24357
law 24363
subst 24360 24356 42 24362 24364
addS 42 0
law 24366
subst 24339 24357 24354 24365 24367
refl 24337
law 24369
subst 24355 24337 24354 24368 24370
= 24334 193
refl 24333
law 24373
subst 24372 25 42 12286 24374
subst 24336 24354 24337 24371 24375
subst 24336 24337 24332 24353 24376
subst 24335 24333 24332 24377 24374
+ 11170 5
= 24379 1
+ 51 135
= 24381 430
refl 19775
law 24383
subst 24382 25 42 12286 24384
= 24125 13969
spec 19248 17 19249
spec 24386 1 24387
subst 24380 19775 24332 24385 24388
= 24324 13
refl 169
law 24391
subst 24390 168 13923 13957 24392
subst 24331 19774 24332 24389 24393
subst 24331 24332 24333 24378 24394
subst 24325 25 5 24330 24395
mp 170 24323 24396
intro 24397
mp 21622 4417 24398
intro 24399
gen 24400
mp 107 4417 24401
intro 24402
dne 24403
intro 24404
gen 24405
gen 24406
mp 176 24322 24407
intro 24408
spec 130 1 4417
+ 113 5
= 24411 18
= 13989 113
= 13988 112
imp 24413 24414
= 15525 8
= 15524 5
imp 24416 24417
all 24418
spec 40 113 4417
spec 24419 17 24420
spec 24415 5 24421
+ 13988 17
= 24423 1
+ 1 12248
+ 133 5
= 1 24426
= 24426 1
+ 12547 5
= 24429 1
+ 5 12283
spec 32 112 17627
+ 17 13988
= 24433 25
refl 17609
law 24435
subst 24434 113 12283 23941 24436
+ 12547 1
+ 17 128
= 24438 24439
spec 17296 112 17297
spec 24440 1 24441
subst 24430 17609 24431 24437 24442
subst 24430 24431 24425 24432 24443
= 24426 13
refl 159
law 24446
subst 24445 135 12248 12572 24447
subst 24428 24348 24425 24444 24448
subst 24427 159 24425 24449 24447
+ 12283 5
+ 23863 17
= 24452 1
+ 1 135
+ 5 133
= 24455 8
refl 24454
law 24457
subst 24456 135 12248 12572 24458
+ 23863 1
= 24460 13972
spec 22 112 17337
spec 24461 5 24462
subst 24453 24454 24425 24459 24463
= 24423 42
refl 24411
law 24466
subst 24465 113 12283 23941 24467
subst 24424 24451 24425 24464 24468
subst 24424 24425 159 24450 24469
subst 24424 159 18 4417 24470
mp 24412 24422 24471
mp 114 24410 24472
intro 24473
mp 132 4417 24474
intro 24475
gen 24476
mp 162 4417 24477
intro 24478
dne 24479
intro 24480
gen 24481
gen 24482
gen 24483
mp 167 24409 24484
intro 24485
= 11112 146
imp 24487 89
all 24488
imp 24489 89
= 11124 1123
imp 24491 89
all 24492
imp 24493 89
+ 8097 1363
+ 1123 24495
= 24496 146
spec 24492 24495 4417
+ 1399 64
+ 3070 24499
= 24500 563
= 1 17189
refl 816
law 24503
subst 24502 816 127 4417 24504
subst 6046 127 816 24505 9567
* 17189 5
+ 1399 24507
+ 3070 24508
* 17189 1
= 24509 24510
= 1 13988
refl 113
law 24513
subst 24512 113 17 4417 24514
subst 2274 17 113 24515 6171
= 24509 1
+ 8097 1036
+ 9624 24518
+ 64 24519
* 816 113
* 17189 13988
= 1 24522
= 24522 1
+ 5 240
* 24525 12283
+ 17 377
* 24527 23863
= 24528 1
+ 64 8097
+ 9624 1036
+ 24530 24531
+ 7431 1399
+ 378 5523
+ 24533 24534
= 24535 1
+ 8097 24531
+ 64 24537
+ 1399 24534
+ 7431 24539
= 24540 17993
+ 1399 11780
+ 378 11032
= 24542 24543
spec 20200 9624 20201
spec 24544 1036 24545
refl 24538
law 24547
subst 24541 24537 24519 24546 24548
+ 24533 1
= 24550 23963
spec 18099 8097 18100
spec 24551 24531 24552
subst 24536 24538 24520 24549 24553
* 5 12283
* 240 12283
+ 24555 24556
* 17 23863
* 377 23863
+ 24558 24559
= 24560 1
+ 24530 24556
+ 24533 24559
= 24563 24550
= 24559 1
+ 1268 1123
+ 1415 3070
= 24567 1
+ 9624 1123
+ 378 3070
= 24570 11780
spec 9599 112 9600
refl 24569
law 24573
subst 24571 1123 1036 24572 24574
+ 1 3070
= 24567 24576
refl 24566
law 24578
subst 24577 1268 9624 11717 24579
subst 24568 24569 24531 24575 24580
* 377 8
+ 1415 1417
= 24582 24583
* 464 8
+ 2206 2208
= 24585 24586
all 24587
spec 74 240 4417
spec 24588 1 24589
spec 24584 112 24590
subst 24565 24566 24531 24581 24591
refl 24562
law 24593
subst 24564 24556 24531 24592 24594
+ 1 24559
= 24560 24596
= 24558 1
+ 59 8097
+ 69 1399
= 24600 11033
refl 24599
law 24602
subst 24601 59 64 8340 24603
spec 8357 1 8358
spec 72 112 24605
subst 24598 24599 24530 24604 24606
refl 24557
law 24608
subst 24597 24555 24530 24607 24609
subst 24561 24562 24532 24595 24610
* 24527 1
+ 70 1417
= 24612 24613
* 135 1
+ 653 59
= 24615 24616
all 24617
spec 80 5 4417
spec 24618 240 24619
spec 24614 12283 24620
subst 24529 24557 24532 24611 24621
subst 24529 24532 24520 24554 24622
* 24525 113
* 24527 13988
= 24625 24612
refl 24624
law 24627
subst 24626 113 12283 23941 24628
* 1 13988
= 24522 24630
spec 12355 5 12356
refl 24521
law 24633
subst 24631 816 24525 24632 24634
subst 24524 24624 24526 24629 24635
subst 24524 24526 24520 24623 24636
subst 24523 24521 24520 24637 24634
+ 9624 8097
+ 64 24639
+ 1036 24640
+ 378 1399
+ 7431 24642
+ 5523 24643
= 24644 1
+ 1036 24639
+ 64 24646
+ 5523 24642
+ 7431 24648
= 24649 17993
= 24648 1
+ 1036 8097
+ 9624 24652
+ 5523 1399
+ 378 24654
= 24655 11780
+ 5523 1
+ 1 5523
= 24657 24658
spec 15 1036 4417
spec 24659 8097 24660
refl 24653
law 24662
subst 24656 24652 24518 24661 24663
+ 5523 11780
+ 378 24657
= 24665 24666
+ 14398 8
+ 14398 1
+ 5 24669
= 24668 24670
all 24671
spec 34 1036 4417
spec 24672 9624 24673
spec 24667 8097 24674
subst 24651 24653 24519 24664 24675
refl 24647
law 24677
subst 24650 24646 24519 24676 24678
+ 5523 17993
+ 7431 24657
= 24680 24681
spec 24672 64 24673
spec 24682 24639 24683
subst 24645 24647 24520 24679 24684
* 816 1
+ 8097 24686
+ 1036 24687
+ 5523 24508
= 24689 24657
= 24508 1
+ 64 9624
+ 8097 24692
+ 7431 378
+ 1399 24694
= 24695 1
+ 8097 9624
+ 64 24697
+ 1399 378
+ 7431 24699
= 24700 17993
spec 11034 9624 11035
refl 24698
law 24703
subst 24701 24697 24639 24702 24704
spec 23964 9624 23965
subst 24696 24698 24640 24705 24706
= 24508 11032
= 24507 1
* 24525 1
* 24527 5
= 24711 1
+ 59 1268
+ 69 1415
= 24714 1
+ 64 1268
+ 7431 1415
= 24717 17993
refl 24716
law 24719
subst 24718 1268 9624 11717 24720
= 24714 17834
refl 24713
law 24723
subst 24722 59 64 8340 24724
subst 24715 24716 24692 24721 24725
spec 24614 1 24620
subst 24712 24713 24692 24726 24727
= 24507 64
refl 24686
law 24730
subst 24729 816 24525 24632 24731
subst 24709 24710 24692 24728 24732
refl 24687
law 24734
subst 24708 24686 24692 24733 24735
subst 24691 24693 24640 24707 24736
refl 24688
law 24738
subst 24690 24687 24640 24737 24739
+ 1 24508
= 24509 24741
+ 1123 24687
refl 24743
law 24744
subst 24742 1123 1036 24572 24745
subst 24517 24688 24641 24740 24746
subst 24517 24641 24520 24685 24747
subst 24517 24520 24521 24638 24748
subst 24511 113 17 24516 24749
subst 24501 816 127 24506 24750
mp 24497 24498 24751
intro 24752
mp 24494 4417 24753
intro 24754
gen 24755
mp 116 4417 24756
intro 24757
dne 24758
mp 24490 4417 24759
intro 24760
gen 24761
mp 131 4417 24762
intro 24763
dne 24764
intro 24765
intro 24766
gen 24767
gen 24768
gen 24769
gen 24770
mp 158 24486 24771
intro 24772
+ 13916 1
= 24774 133
imp 24775 89
all 24776
imp 24777 89
+ 1126 1
= 24779 13916
imp 24780 89
all 24781
imp 24782 89
+ 13916 8
= 24784 133
spec 24781 8 4417
+ 1126 18
= 24787 12283
+ 17189 1
= 24787 24789
= 24787 1
+ 5 13964
+ 1 24792
+ 816 113
+ 17189 13988
= 1 24795
= 24795 1
+ 24525 12283
+ 24527 23863
= 24799 1
+ 1 13964
+ 5 24801
spec 32 13964 17627
+ 240 12283
+ 5 24804
+ 377 23863
+ 17 24806
= 24807 25
= 24806 1
+ 1 13916
+ 5 1126
= 24811 8
spec 12355 112 12356
refl 24810
law 24814
subst 24812 13916 13964 24813 24815
+ 464 8
+ 5 5994
= 24817 24818
all 24819
spec 34 240 4417
spec 24820 1 24821
spec 12239 112 24822
subst 24809 24810 24801 24816 24823
refl 24805
law 24825
subst 24808 24804 24801 24824 24826
+ 24527 1
+ 17 1651
= 24828 24829
spec 17296 240 17297
spec 24830 12283 24831
subst 24800 24805 24802 24827 24832
subst 24800 24802 24793 24803 24833
+ 24525 113
+ 24527 13988
= 24836 24828
refl 24835
law 24838
subst 24837 113 12283 23941 24839
+ 1 13988
= 24795 24841
refl 24794
law 24843
subst 24842 816 24525 24632 24844
subst 24797 24835 24798 24840 24845
subst 24797 24798 24793 24834 24846
subst 24796 24794 24793 24847 24844
+ 13964 13
+ 127 377
+ 24850 17346
= 24851 1
+ 1 24525
+ 112 24853
+ 5 24527
+ 127 24855
= 24856 1
+ 112 24525
+ 1 24858
+ 127 24527
+ 5 24860
= 24861 8
+ 127 25
= 24863 24439
spec 17763 5 17764
spec 24864 240 24865
refl 24859
law 24867
subst 24862 24858 24792 24866 24868
spec 13973 24525 17771
subst 24857 24859 24793 24869 24870
+ 240 13
+ 112 24872
+ 377 17346
+ 127 24874
= 24875 128
= 24874 1
+ 1 816
+ 5 17189
= 24879 8
refl 24878
law 24881
subst 24880 816 24525 24632 24882
spec 12239 5 24822
subst 24877 24878 24853 24883 24884
refl 24873
law 24886
subst 24876 24872 24853 24885 24887
+ 24850 1
+ 127 1651
= 24889 24890
+ 816 1
= 24892 17760
all 24893
spec 23 112 4417
spec 24894 240 24895
spec 24891 13 24896
subst 24852 24873 24854 24888 24897
subst 24852 24854 24793 24871 24898
+ 13964 8
+ 24850 18
= 24901 24889
refl 24900
law 24903
subst 24902 8 13 17569 24904
+ 1 18
= 24787 24906
refl 24784
law 24908
subst 24907 13916 13964 24813 24909
subst 24791 24900 24849 24905 24910
subst 24791 24849 24793 24899 24911
subst 24791 24793 24794 24848 24912
subst 24790 113 17 24516 24913
subst 24788 816 127 24506 24914
mp 24785 24786 24915
intro 24916
mp 24783 4417 24917
intro 24918
gen 24919
mp 116 4417 24920
intro 24921
dne 24922
mp 24778 4417 24923
intro 24924
gen 24925
mp 131 4417 24926
intro 24927
dne 24928
intro 24929
intro 24930
gen 24931
gen 24932
gen 24933
gen 24934
mp 145 24773 24935
intro 24936
= 13971 17
spec 6597 8 4417
+ 240 18
= 24940 1
= 24940 13
= 1 15524
subst 24943 13988 112 4417 15650
subst 6391 112 13988 24944 6393
+ 1 23863
+ 15524 5
= 1 24947
= 24947 1
+ 15833 5
= 24950 1
+ 5 11204
spec 32 127 17627
+ 17 816
= 24954 25
spec 11860 1 11861
refl 13972
law 24957
subst 24955 128 11204 24956 24958
+ 15833 1
+ 17 1493
= 24960 24961
spec 17296 127 17297
spec 24962 1 24963
subst 24951 13972 24952 24959 24964
subst 24951 24952 24946 24953 24965
= 24947 13
spec 11860 5 11861
refl 13989
law 24969
subst 24967 13988 23863 24968 24970
subst 24949 24460 24946 24966 24971
subst 24948 13989 24946 24972 24970
+ 127 13
+ 240 17346
= 24975 1
+ 5 15524
= 24977 8
refl 24841
law 24979
subst 24978 13988 23863 24968 24980
spec 12240 1 12241
spec 17762 5 24982
subst 24976 24841 24946 24981 24983
= 24940 1493
refl 13971
law 24986
subst 24985 8 13 17569 24987
subst 24941 24974 24946 24984 24988
subst 24941 24946 13989 24973 24989
subst 24942 13988 112 24945 24990
subst 24941 113 17 24516 24991
mp 24938 24939 24992
intro 24993
mp 6599 4417 24994
intro 24995
gen 24996
mp 116 4417 24997
intro 24998
dne 24999
mp 1314 4417 25000
intro 25001
gen 25002
mp 116 4417 25003
intro 25004
dne 25005
intro 25006
intro 25007
gen 25008
gen 25009
gen 25010
mp 126 24937 25011
intro 25012
= 7041 1
spec 106 0 4417
= 13698 1
subst 25016 5 1 4417 19787
mp 25014 25015 25017
intro 25018
intro 25019
gen 25020
gen 25021
mp 111 25013 25022
intro 25023
= 7033 193
spec 100 51 4417
= 1 6
subst 25027 193 430 7062 24256
subst 7038 430 193 25028 7035
mp 25025 25026 25029
intro 25030
gen 25031
mp 103 25024 25032
intro 25033
spec 95 1 4417
spec 3 1 4417
mp 3 25035 25036
intro 25037
gen 25038
mp 98 25034 25039
intro 25040
= 7039 1
spec 90 0 4417
mp 25042 25043 7045
intro 25044
gen 25045
mp 93 25041 25046
intro 25047
* 69 193
* 17 221
= 25049 25050
imp 84 25051
all 25052
* 59 0
* 5 8252
= 25054 25055
ind 84
* 69 0
= 25058 1
= 11418 70
refl 8253
law 25061
subst 25060 0 8252 8259 25062
= 1 11418
mul0 5
law 25065
subst 25064 8253 0 25066 25062
subst 6164 8253 25055 25063 25067
mul0 59
law 25069
subst 25059 0 25055 25068 25070
mp 25056 25057 25071
* 709 6
= 25073 1
+ 82 69
* 709 5
+ 25076 709
= 25077 1
+ 83 69
+ 20416 709
= 25080 1
* 17 8315
* 112 8316
= 25083 653
mulS 5 1
law 25085
subst 8320 221 8315 25086 8365
refl 25082
law 25088
subst 25084 8315 221 25087 25089
= 1 25083
* 112 1462
+ 20416 653
= 25092 25093
spec 11787 59 11788
spec 25094 5 25095
subst 25091 25082 25079 25096 25089
subst 25081 25082 25050 25090 25097
= 25077 19572
refl 25075
law 25100
subst 25099 82 83 4417 25101
subst 25078 25079 25050 25098 25102
mulS 69 1
law 25104
subst 25074 25075 25050 25103 25105
intro 25106
gen 25107
mp 25053 25072 25108
gen 25109
gen 25110
mp 87 25048 25111
intro 25112
+ 112 17
* 25114 5
= 25115 1
* 1 18
* 5 25114
= 25118 1
+ 1528 64
+ 8097 7431
= 25121 1
+ 70 64
+ 148 7431
= 25124 7712
spec 66 1 4417
spec 65 5 25126
refl 25123
law 25128
subst 25125 64 59 25127 25129
= 25121 23917
spec 65 17 25126
refl 25120
law 25133
subst 25131 1528 70 25132 25134
subst 25122 25123 77 25130 25135
* 5 113
+ 8097 59
= 25137 25138
spec 73 17 17430
spec 25139 5 25140
subst 25119 25120 77 25136 25141
* 25114 1
* 1 25114
= 25143 25144
spec 66 18 4417
spec 25145 1 25146
subst 25116 25117 77 25142 25147
gen 25148
gen 25149
gen 25150
mp 81 25113 25151
intro 25152
* 17 24042
+ 69 220
= 25154 25155
imp 72 25156
all 25157
* 5 7039
+ 59 8253
= 25159 25160
ind 72
* 17 7041
= 25163 1
= 69 1
+ 59 0
+ 69 0
= 25167 1462
refl 25166
law 25169
subst 25168 0 8253 25067 25170
= 1 25167
add0 59
law 25173
subst 25172 25166 59 25174 25170
subst 25165 25166 25160 25171 25175
= 25163 70
refl 25159
law 25178
subst 25177 7039 1 7045 25179
subst 25164 59 25160 25176 25180
mp 25161 25162 25181
* 112 24057
= 25183 1
* 17 9
* 112 24055
= 25186 1
+ 68 17
* 112 18
+ 25189 112
= 25190 1
+ 71 17
+ 709 148
+ 25193 112
= 25194 1
+ 70 17
+ 69 25196
+ 148 112
+ 709 25198
+ 709 1
= 25199 25200
mulS 17 1
law 25202
subst 23759 220 25196 25203 23761
refl 25197
law 25205
subst 25201 25196 220 25204 25206
+ 25193 1
+ 709 7712
= 25208 25209
+ 8607 5
+ 25211 1
+ 8607 8
= 25212 25213
all 25214
spec 23 69 4417
spec 25215 70 25216
spec 25210 17 25217
subst 25195 25197 25155 25207 25218
= 25190 12283
refl 25188
law 25221
subst 25220 68 71 4417 25222
subst 25191 25192 25155 25219 25223
mulS 17 8
law 25225
subst 25187 25188 25155 25224 25226
= 25183 653
refl 25154
law 25229
subst 25228 24042 9 24060 25230
subst 25184 25185 25155 25227 25231
intro 25232
gen 25233
mp 25158 25182 25234
gen 25235
gen 25236
mp 75 25153 25237
intro 25238
= 221 22612
imp 65 25240
all 25241
= 8252 48
ind 65
= 8253 1
* 0 5
= 1 25246
spec 49 1 4417
refl 48
law 25249
subst 25247 48 0 25248 25250
subst 25245 0 48 25251 8256
mp 25243 25244 25252
* 6 17
= 1 25254
spec 62 1 4417
spec 61 5 25256
refl 22612
law 25258
subst 25255 22612 8318 25257 25259
subst 8369 59 64 4417 8371
subst 8317 8318 22612 25260 25261
subst 8321 8315 22612 25262 25086
intro 25263
gen 25264
mp 25242 25253 25265
gen 25266
mp 67 25239 25267
intro 25268
* 6 193
+ 221 193
= 25270 25271
imp 61 25272
all 25273
+ 8252 0
= 22747 25275
ind 61
= 22751 1
+ 8253 0
= 1 25279
add0 8252
law 25281
refl 25275
law 25283
subst 25280 25275 8252 25282 25284
subst 6164 8252 25275 25285 8259
subst 25278 0 25275 25286 22755
mp 25276 25277 25287
* 168 6
= 25289 1
+ 20015 168
= 25291 1
+ 60 6
+ 69 5
+ 25294 168
= 25295 1
+ 60 5
s 25297
+ 25294 17
s 25299
= 25300 1
+ 8315 1
s 25302
+ 8316 5
s 25304
= 25305 1
+ 8315 193
+ 8316 6
= 25308 24281
refl 25307
law 25310
subst 25309 8315 221 25087 25311
= 1 25308
addS 8315 1
law 25314
subst 25313 25307 25303 25315 25311
subst 25306 25307 25271 25312 25316
= 25300 193
+ 25294 1
+ 1462 5
= 25319 25320
+ 799 1
+ 25200 5
= 25322 25323
all 25324
spec 29 59 4417
spec 25325 1 25326
spec 25321 5 25327
refl 25298
law 25329
subst 25318 25297 25302 25328 25330
subst 25301 25303 25271 25317 25331
addS 60 5
law 25333
subst 25296 25298 25271 25332 25334
= 25291 24285
subst 25336 58 60 4417 22875
subst 25292 25293 25271 25335 25337
mulS 6 1
law 25339
subst 25290 22873 25271 25338 25340
intro 25341
gen 25342
mp 25274 25288 25343
gen 25344
mp 63 25269 25345
intro 25346
* 51 193
= 25348 193
imp 56 25349
all 25350
* 51 0
= 25352 0
ind 56
mul0 51
law 25355
mp 25353 25354 25356
* 51 6
= 25358 1
+ 55 51
+ 358 51
= 25361 1
+ 55 0
s 25363
+ 358 0
s 25365
= 25366 1
subst 7055 55 1 4417 7057
= 25366 193
add0 55
law 25370
refl 25364
law 25372
subst 25369 25363 55 25371 25373
subst 25367 7023 193 25368 25374
addS 55 0
law 25376
subst 25362 25364 193 25375 25377
mulS 51 1
law 25379
subst 25359 25360 193 25378 25380
intro 25381
gen 25382
mp 25351 25357 25383
mp 57 25347 25384
intro 25385
= 8330 1
+ 8252 1
+ 8253 5
= 25389 1
= 25389 13
refl 25388
law 25392
subst 25391 8252 0 8256 25393
subst 25390 2 1 25036 25394
mulS 1 0
law 25396
subst 25387 25388 1 25395 25397
gen 25398
mp 54 25386 25399
intro 25400
* 0 193
= 25402 0
imp 49 25403
all 25404
* 0 0
= 25406 0
ind 49
mul0 0
law 25409
mp 25407 25408 25410
* 0 6
= 25412 1
+ 48 0
+ 25246 0
= 25415 1
add0 48
law 25417
subst 25416 48 0 4417 25418
mulS 0 1
law 25420
subst 25413 25414 0 25419 25421
intro 25422
gen 25423
mp 25405 25411 25424
mp 50 25401 25425
intro 25426
= 113 25
imp 25428 22075
= 128 8
imp 25430 9907
all 25431
spec 40 17 4417
spec 25432 5 25433
spec 25429 1 25434
= 135 1
= 12248 1
spec 14 5 7034
subst 25437 13 8 25438 4417
subst 25436 42 8 25439 12286
mp 36 25435 25440
intro 25441
gen 25442
gen 25443
gen 25444
mp 47 25427 25445
intro 25446
+ 17 193
= 25448 24042
imp 25449 37
imp 38 25450
all 25451
= 7041 7039
imp 25453 104
ind 38
subst 25016 7039 1 7045 4417
subst 5989 7041 1 25456 24297
intro 25457
mp 25454 25455 25458
= 24333 9
inj 25 8
law 25461
+ 112 6
= 25463 1
subst 25464 24042 9 24060 4417
= 1 25463
addS 17 1
law 25467
refl 25448
law 25469
subst 25466 25448 24333 25468 25470
subst 24336 25448 9 25465 25471
mp 25460 25462 25472
mp 36 4417 25473
intro 25474
intro 25475
gen 25476
mp 25452 25459 25477
gen 25478
gen 25479
mp 41 25447 25480
intro 25481
+ 112 18
= 25483 1
+ 25114 5
= 25485 1
+ 17346 1
+ 17 112
+ 25488 1
= 25489 18020
spec 17296 17 17297
spec 25490 1 25491
= 25485 13
spec 12284 5 12285
refl 19
law 25495
subst 25493 18 17346 25494 25496
subst 25486 25487 31 25492 25497
= 1 25485
+ 25114 1
= 25500 18019
spec 13991 5 13992
spec 25501 1 25502
subst 25499 19 20 25503 25496
subst 25484 19 31 25498 25504
gen 25505
gen 25506
gen 25507
mp 35 25482 25508
intro 25509
+ 17 13
+ 135 17
= 1 25512
spec 13991 1 13992
spec 17295 5 25514
refl 26
law 25516
subst 25513 26 25511 25515 25517
= 25483 113
refl 20
law 25520
subst 25519 8 13 17569 25521
subst 25484 25511 26 25518 25522
subst 25486 20 26 25523 25503
gen 25524
gen 25525
gen 25526
mp 30 25510 25527
intro 25528
+ 18 193
+ 17 24042
= 25530 25531
imp 21 25532
all 25533
+ 8 0
+ 5 7039
= 25535 25536
ind 21
+ 18 0
= 25539 1
= 18 25
= 1 7041
refl 7039
law 25543
subst 25542 7039 1 7045 25544
refl 8
law 25546
subst 25541 1 7039 25545 25547
add0 8
law 25549
subst 25540 8 25536 25548 25550
mp 25537 25538 25551
+ 25114 6
= 25553 1
s 19
s 25485
= 25556 1
s 20
s 25483
= 25559 1
+ 17 9
+ 112 24055
= 25562 113
refl 25561
law 25564
subst 25563 9 24042 24063 25565
= 1 25562
addS 17 8
law 25568
subst 25567 25561 25558 25569 25565
subst 25560 25561 25531 25566 25570
= 25556 193
refl 25555
law 25573
subst 25572 19 20 4417 25574
subst 25557 25558 25531 25571 25575
addS 18 1
law 25577
subst 25554 25555 25531 25576 25578
intro 25579
gen 25580
mp 25534 25552 25581
gen 25582
gen 25583
mp 24 25529 25584
intro 25585
= 24042 19758
imp 14 25587
all 25588
= 7039 2
ind 14
+ 0 5
= 1 25592
refl 2
law 25594
subst 25593 2 1 25036 25595
subst 25014 1 2 25596 7045
mp 25590 25591 25597
s 13
= 1 19761
spec 11 1 4417
spec 10 5 25601
subst 25600 19758 25599 25602 19808
= 24055 193
refl 9
law 25605
subst 25604 8 13 4417 25606
subst 24056 25599 19758 25603 25607
subst 24293 9 19758 25608 24060
intro 25609
gen 25610
mp 25589 25598 25611
gen 25612
mp 16 25586 25613
intro 25614
+ 6 193
s 24042
= 25616 25617
imp 10 25618
all 25619
+ 193 0
= 25621 7040
ind 10
+ 6 0
= 25624 1
subst 24237 1 7039 25545 24256
add0 193
law 25627
subst 25625 193 7040 25626 25628
mp 25622 25623 25629
+ 168 6
= 25631 1
s 7
s 19764
= 25634 1
s 9
s 24055
= 25637 193
refl 25636
law 25639
subst 25638 9 24042 24063 25640
= 25634 193
refl 25633
law 25643
subst 25642 7 9 4417 25644
subst 25635 25636 25617 25641 25645
addS 6 1
law 25647
subst 25632 25633 25617 25646 25648
intro 25649
gen 25650
mp 25620 25630 25651
gen 25652
mp 12 25615 25653
intro 25654
+ 0 193
= 25656 193
imp 3 25657
all 25658
+ 0 0
= 25660 0
ind 3
add0 0
law 25663
mp 25661 25662 25664
+ 0 6
= 25666 1
s 2
s 25592
= 25669 193
refl 25668
law 25671
subst 25670 2 1 4417 25672
addS 0 1
law 25674
subst 25667 25668 193 25673 25675
intro 25676
gen 25677
mp 25659 25665 25678
mp 4 25655 25679"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n3 + (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + (n3 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → (((∀ n8 : Nat, (((n0 * n8) = n4) → False)) → False) → ((((∀ n8 : Nat, (((n0 * n8) = n3) → False)) → False) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n4 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + (n4 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n2 * n3)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n5 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ (n2 * n3)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n2 * n3)) * n9))) + (n5 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False)) → ((((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)) → False)) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n8) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n9 + (n0 * n10)) = ((Nat.succ 0) + (n0 * n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n3) → False)) → False) → ((((∀ n8 : Nat, (((n0 * n8) = n3) → False)) → False) → False) → ((n4 = (n3 * n5)) → ((((∀ n8 : Nat, (((n2 * n8) = n4) → False)) → False) → ((∀ n8 : Nat, ((((n2 * n3) * n8) = n4) → False)) → False)) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n6 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + (n6 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n7 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + (n7 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False) → (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n0 + n11) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n6 = 0) → (n8 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n6) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n6 = 0) → False) → (((∀ n11 : Nat, (((n0 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n0 + n11) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → (((((n7 = 0) → (n9 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n9) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n7) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n7 = 0) → False) → (((∀ n11 : Nat, (((n0 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n8 = n9))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n3 + (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + (n3 + (Nat.succ 0)))))))))) → (((∃ n4 : Nat, ((n0 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n4 : Nat, ((n0 * n4) = n3))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → ((∃ n8 : Nat, ((n0 * n8) = n4)) → (((∃ n8 : Nat, ((n0 * n8) = n3)) → False) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n4 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + (n4 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n2 * n3))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n5 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ (n2 * n3)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n2 * n3)) * n9))) + (n5 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) → (((∃ n8 : Nat, ((n7 * n8) = n5)) → (∃ n8 : Nat, ((n7 * n8) = n4))) ∧ ((∃ n8 : Nat, ((n7 * n8) = n4)) → (∃ n8 : Nat, ((n7 * n8) = n5)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))))))) → ((∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n8)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n9 + (n0 * n10)) = ((Nat.succ 0) + (n0 * n11))))))) → False)))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n3)) → (((∃ n8 : Nat, ((n0 * n8) = n3)) → False) → ((n4 = (n3 * n5)) → (((∃ n8 : Nat, ((n2 * n8) = n4)) → (∃ n8 : Nat, (((n2 * n3) * n8) = n4))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n6 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + (n6 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n7 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + (n7 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)) → (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((∃ n11 : Nat, ((n0 + n11) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n6 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ ((n11 * n10) = n6))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n6 = 0) → False) → ((∃ n11 : Nat, ((n0 * n11) = n10)) → False))))))) → ((∃ n10 : Nat, (((∃ n11 : Nat, ((n0 + n11) = (Nat.succ 0))) → (n9 = 0)) ∧ (((n7 = 0) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n9)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)))))))) ∧ ((n11 * n10) = n7))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n7 = 0) → False) → ((∃ n11 : Nat, ((n0 * n11) = n10)) → False))))))) → (n8 = n9))))))))))))))))))))))))))) :=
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
