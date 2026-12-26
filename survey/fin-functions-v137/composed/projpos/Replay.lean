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
* 86 278
s 1464
= 760 1465
imp 1466 12
all 1467
imp 1468 12
* 2 1465
+ 1470 315
= 54 1471
imp 1472 12
all 1473
imp 1474 12
imp 1475 12
imp 1469 1476
imp 1477 12
* 500 1
s 1479
= 84 1480
imp 1481 12
all 1482
imp 1483 12
* 2 1480
+ 1485 25
= 0 1486
imp 1487 12
all 1488
imp 1489 12
imp 1490 12
imp 1484 1491
imp 1492 12
imp 1493 12
imp 1478 1494
imp 1495 12
imp 1496 12
all 1497
imp 1498 12
imp 1499 12
all 1500
imp 1501 12
= 188 1480
imp 1503 12
all 1504
imp 1505 12
+ 1485 18
= 0 1507
imp 1508 12
all 1509
imp 1510 12
imp 1511 12
imp 1506 1512
imp 1513 12
imp 1514 12
imp 1478 1515
imp 1516 12
imp 1517 12
all 1518
imp 1519 12
imp 1520 12
all 1521
imp 1522 12
= 1 2
imp 1523 1524
imp 1502 1525
all 1526
all 1527
all 1528
all 1529
all 1530
all 1531
= 18 5
imp 1533 163
imp 1534 12
imp 1535 12
all 1536
imp 1537 12
imp 1538 12
all 1539
imp 1540 12
* 36 18
s 1542
= 8 1543
imp 1544 12
all 1545
imp 1546 12
* 2 1543
+ 1548 0
= 25 1549
imp 1550 12
all 1551
imp 1552 12
imp 1553 12
imp 1547 1554
imp 1555 12
* 187 85
s 1557
= 8 1558
imp 1559 12
all 1560
imp 1561 12
* 2 1558
+ 1563 0
= 278 1564
imp 1565 12
all 1566
imp 1567 12
imp 1568 12
imp 1562 1569
imp 1570 12
* 209 85
s 1572
= 17 1573
imp 1574 12
all 1575
imp 1576 12
* 2 1573
+ 1578 1
= 278 1579
imp 1580 12
all 1581
imp 1582 12
imp 1583 12
imp 1577 1584
imp 1585 12
imp 1586 493
imp 1571 1587
imp 192 1588
all 1589
all 1590
all 1591
* 500 18
s 1593
= 17 1594
imp 1595 12
all 1596
imp 1597 12
* 2 1594
+ 1599 1
= 25 1600
imp 1601 12
all 1602
imp 1603 12
imp 1604 12
imp 1598 1605
imp 1606 12
imp 6 521
imp 1608 12
imp 1609 12
all 1610
imp 1611 12
imp 1612 12
all 1613
imp 1614 12
imp 1615 12
imp 1607 1616
imp 1617 12
imp 1618 12
imp 1592 1619
imp 1620 12
imp 1621 12
imp 1556 1622
imp 1623 12
imp 1624 12
imp 1541 1625
imp 1626 12
= 38 278
imp 1628 12
all 1629
imp 1630 12
+ 754 2
= 1632 331
imp 1633 12
all 1634
imp 1635 12
= 114 278
imp 1637 12
all 1638
imp 1639 12
+ 710 2
s 275
= 1641 1642
imp 1643 12
all 1644
imp 1645 12
= 114 85
imp 1647 12
all 1648
imp 1649 12
= 114 193
imp 1651 12
all 1652
imp 1653 12
= 8 273
imp 1655 12
all 1656
imp 1657 12
v n23
* 1 1659
s 1660
+ 1661 2
= 1662 65
imp 1663 12
all 1664
imp 1665 12
+ 70 1660
= 25 1667
imp 1668 12
all 1669
imp 1670 12
imp 1671 12
imp 1666 1672
imp 1673 12
imp 34 1674
imp 1658 1675
all 1676
all 1677
+ 86 2
* 10 1
s 1680
= 1679 1681
imp 1682 12
all 1683
imp 1684 12
* 2 1681
+ 1686 85
= 0 1687
imp 1688 12
all 1689
imp 1690 12
imp 1691 12
imp 1685 1692
imp 1693 12
imp 1694 12
imp 1678 1695
imp 1696 12
imp 1697 12
imp 53 1698
imp 1699 12
imp 1700 12
all 1701
imp 1702 12
imp 1703 12
all 1704
imp 1705 12
= 8 277
imp 1707 12
all 1708
imp 1709 12
imp 1710 1675
all 1711
all 1712
= 1115 794
imp 1714 12
all 1715
imp 1716 12
+ 799 193
= 0 1718
imp 1719 12
all 1720
imp 1721 12
imp 1722 12
imp 1717 1723
imp 1724 12
imp 1725 12
imp 1713 1726
imp 1727 12
imp 1728 12
imp 53 1729
imp 1730 12
imp 1731 12
all 1732
imp 1733 12
imp 1734 12
all 1735
imp 1736 12
= 8 9
imp 1738 12
all 1739
imp 1740 12
* 1 37
s 1742
+ 1743 2
= 1744 65
imp 1745 12
all 1746
imp 1747 12
+ 70 1742
= 25 1749
imp 1750 12
all 1751
imp 1752 12
imp 1753 12
imp 1748 1754
imp 1755 12
imp 34 1756
imp 1741 1757
all 1758
all 1759
* 754 1
s 1761
= 84 1762
imp 1763 12
all 1764
imp 1765 12
* 2 1762
+ 1767 25
= 0 1768
imp 1769 12
all 1770
imp 1771 12
imp 1772 12
imp 1766 1773
imp 1774 12
imp 1775 12
imp 1760 1776
imp 1777 12
imp 1778 12
imp 53 1779
imp 1780 12
imp 1781 12
all 1782
imp 1783 12
imp 1784 12
all 1785
imp 1786 12
= 8 236
imp 1788 12
all 1789
imp 1790 12
imp 1791 1757
all 1792
all 1793
* 710 1
s 1795
= 188 1796
imp 1797 12
all 1798
imp 1799 12
* 2 1796
+ 1801 18
= 0 1802
imp 1803 12
all 1804
imp 1805 12
imp 1806 12
imp 1800 1807
imp 1808 12
imp 1809 12
imp 1794 1810
imp 1811 12
imp 1812 12
imp 53 1813
imp 1814 12
imp 1815 12
all 1816
imp 1817 12
imp 1818 12
all 1819
imp 1820 12
+ 9 2
= 1822 25
imp 1823 12
all 1824
imp 1825 12
+ 25 2
* 9 0
= 1827 1828
imp 1829 12
all 1830
imp 1831 12
+ 236 2
= 1833 18
imp 1834 12
all 1835
imp 1836 12
+ 18 2
* 236 1
= 1838 1839
imp 1840 12
all 1841
imp 1842 12
imp 1843 12
imp 1837 1844
imp 1845 12
imp 1846 12
imp 1832 1847
imp 1848 12
imp 1849 12
imp 1826 1850
imp 1851 12
imp 1821 1852
imp 1787 1853
imp 1737 1854
imp 1706 1855
all 1856
all 1857
all 1858
all 1859
imp 1860 12
imp 1654 1861
imp 1862 12
imp 1863 12
imp 1650 1864
imp 1865 12
imp 816 1866
imp 1646 1867
imp 1640 1868
imp 1636 1869
all 1870
all 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
imp 1631 1878
imp 1627 1879
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
= 278 5
= 8 1642
imp 1889 12
all 1890
imp 1891 12
* 1 271
s 1893
+ 1894 2
= 1895 65
imp 1896 12
all 1897
imp 1898 12
+ 70 1893
= 25 1900
imp 1901 12
all 1902
imp 1903 12
imp 1904 12
imp 1899 1905
imp 1906 12
imp 34 1907
imp 58 1908
all 1909
all 1910
imp 1911 102
imp 1912 12
imp 1913 12
imp 53 1914
imp 1915 12
imp 1916 12
all 1917
imp 1918 12
imp 1919 12
all 1920
imp 1921 12
imp 1922 150
imp 1923 12
imp 1924 12
all 1925
imp 1926 12
imp 1927 12
all 1928
imp 1929 12
imp 34 1930
imp 1892 1931
all 1932
all 1933
imp 1934 12
imp 1888 1935
imp 1936 12
imp 1937 12
all 1938
imp 1939 12
imp 1940 12
all 1941
imp 1942 12
= 1679 970
imp 1944 12
all 1945
imp 1946 12
+ 975 85
= 54 1948
imp 1949 12
all 1950
imp 1951 12
imp 1952 12
imp 1947 1953
imp 1954 12
= 188 273
imp 1956 12
all 1957
imp 1958 12
* 187 9
s 1960
= 8 1961
imp 1962 12
all 1963
imp 1964 12
* 2 1961
+ 1966 0
= 277 1967
imp 1968 12
all 1969
imp 1970 12
imp 1971 12
imp 1965 1972
imp 1973 12
* 209 9
s 1975
= 17 1976
imp 1977 12
all 1978
imp 1979 12
* 2 1976
+ 1981 1
= 277 1982
imp 1983 12
all 1984
imp 1985 12
imp 1986 12
imp 1980 1987
imp 1988 12
s 303
= 8 1990
imp 1991 12
all 1992
imp 1993 12
= 256 303
imp 1995 12
all 1996
imp 1997 12
imp 1998 265
imp 1999 12
imp 2000 12
imp 255 2001
imp 2002 12
imp 2003 416
imp 2003 12
imp 2005 467
imp 2006 12
imp 2004 2007
imp 2008 12
imp 34 2009
imp 1994 2010
all 2011
all 2012
imp 2013 12
imp 229 2014
imp 2015 12
imp 2016 12
imp 228 2017
imp 2018 12
imp 2019 12
all 2020
imp 2021 12
imp 2022 12
all 2023
imp 2024 12
imp 2025 12
all 2026
imp 2027 12
imp 2028 12
all 2029
imp 2030 12
imp 1989 2031
imp 1974 2032
imp 1959 2033
all 2034
all 2035
all 2036
* 237 278
s 2038
= 1115 2039
imp 2040 12
all 2041
imp 2042 12
* 2 2039
+ 2044 193
= 54 2045
imp 2046 12
all 2047
imp 2048 12
imp 2049 12
imp 2043 2050
imp 2051 12
imp 1892 517
all 2053
all 2054
imp 2055 12
imp 1058 2056
imp 2057 12
imp 2058 12
all 2059
imp 2060 12
imp 2061 12
all 2062
imp 2063 12
imp 2064 12
imp 2052 2065
imp 2066 12
imp 2067 12
imp 2037 2068
imp 2069 12
imp 2070 12
imp 1955 2071
imp 2072 12
imp 2073 12
imp 1943 2074
imp 2075 12
= 38 277
imp 2077 12
all 2078
imp 2079 12
= 84 237
imp 2081 12
all 2082
imp 2083 12
= 114 18
imp 2085 12
all 2086
imp 2087 12
= 188 10
imp 2089 12
all 2090
imp 2091 12
* 710 9
s 2093
= 760 2094
imp 2095 12
all 2096
imp 2097 12
* 2 2094
+ 2099 315
= 277 2100
imp 2101 12
all 2102
imp 2103 12
imp 2104 12
imp 2098 2105
imp 2106 12
s 781
+ 2108 2
= 2109 88
imp 2110 12
all 2111
imp 2112 12
+ 93 781
= 0 2114
imp 2115 12
all 2116
imp 2117 12
imp 2118 12
imp 2113 2119
imp 2120 12
imp 2121 12
imp 2107 2122
imp 2123 12
imp 2124 12
all 2125
imp 2126 12
imp 2127 12
all 2128
imp 2129 12
imp 2130 12
all 2131
imp 2132 12
imp 119 12
all 2134
imp 2135 12
imp 2136 12
imp 118 2137
imp 2138 12
imp 2133 2139
imp 2092 2140
imp 2088 2141
imp 2084 2142
imp 2080 2143
imp 2076 2144
all 2145
all 2146
all 2147
all 2148
all 2149
all 2150
all 2151
all 2152
all 2153
all 2154
all 2155
imp 1887 2156
imp 1532 2157
imp 1463 2158"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 5 1
= 25 5
imp 106 89
all 107
imp 108 89
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 89
all 116
imp 117 89
= 114 5
imp 119 89
all 120
imp 121 89
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 89
all 131
imp 132 89
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 89
all 138
imp 139 89
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 89
all 151
imp 152 89
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 89
all 163
imp 164 89
imp 109 165
all 166
all 167
= 7 5
imp 169 89
all 170
imp 171 89
imp 172 89
all 173
= 161 5
imp 175 89
all 176
imp 177 89
imp 105 89
imp 178 179
all 180
all 181
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 109 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
+ 128 113
s 204
+ 205 1
= 206 18
imp 207 89
all 208
imp 209 89
* 204 204
+ 211 128
s 212
+ 213 1
* 18 18
+ 215 17
= 214 216
imp 217 89
all 218
imp 219 89
imp 210 220
all 221
all 222
all 223
all 224
+ 113 17
* 226 226
+ 227 113
* 8 8
+ 229 5
= 228 230
= 226 8
imp 231 232
all 233
all 234
all 235
all 236
= 113 5
= 17 1
imp 239 89
imp 238 240
imp 241 89
imp 231 242
all 243
all 244
all 245
all 246
= 17 230
v n10
s 249
= 161 250
imp 251 89
all 252
imp 253 89
* 160 113
s 255
= 7 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 5
= 128 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
s 51
+ 270 1
* 51 5
s 272
= 271 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 51
= 17 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
v n8
= 161 287
imp 288 89
all 289
imp 290 89
v n17
* 5 292
s 293
+ 294 1
s 160
* 296 113
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 293
= 128 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 269 311
imp 291 312
all 313
all 314
s 128
+ 316 1
v n6
s 318
* 319 5
s 320
= 317 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 128
= 17 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
imp 315 335
imp 336 89
imp 337 89
imp 286 338
imp 339 89
imp 340 89
all 341
imp 342 89
imp 343 89
all 344
imp 345 89
+ 51 1
= 347 17
imp 348 89
all 349
imp 350 89
= 347 5
imp 351 352
= 25 51
imp 354 89
all 355
imp 356 89
imp 357 183
imp 358 89
imp 353 359
imp 360 89
+ 51 0
* 362 362
+ 363 51
+ 0 364
* 365 365
+ 366 0
+ 113 367
* 368 368
+ 369 113
+ 51 370
* 371 371
+ 372 51
+ 1 373
* 374 374
+ 375 1
= 17 376
imp 377 89
imp 361 378
imp 379 89
imp 380 89
imp 346 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 269 389
imp 254 390
all 391
all 392
imp 393 89
imp 248 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
* 51 17
s 403
= 7 404
imp 405 89
all 406
imp 407 89
* 1 404
+ 409 5
= 113 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 408 415
imp 416 89
s 113
+ 418 1
= 419 287
imp 420 89
all 421
imp 422 89
v n5
* 418 424
s 425
= 161 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 17
= 318 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
s 418
* 440 424
s 441
= 7 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 5
= 318 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
= 424 228
= 128 230
v n15
s 458
= 161 459
imp 460 89
all 461
imp 462 89
v n9
s 464
= 271 465
imp 466 89
all 467
imp 468 89
= 59 250
imp 470 89
all 471
imp 472 89
= 1 51
imp 474 89
= 1 465
imp 475 476
imp 473 477
all 478
imp 479 89
imp 469 480
imp 481 89
* 465 1
= 483 458
imp 484 89
all 485
imp 486 89
= 483 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 487 492
imp 493 89
imp 494 89
imp 482 495
imp 496 89
v n21
s 498
v n12
* 499 500
v n14
= 501 502
v n11
v n7
+ 287 505
* 506 506
+ 507 287
+ 464 508
* 509 509
+ 510 464
+ 249 511
* 512 512
+ 513 249
+ 504 514
* 515 515
+ 516 504
+ 500 517
* 518 518
+ 519 500
s 520
+ 521 1
v n18
* 459 523
s 524
= 522 525
imp 526 89
all 527
imp 528 89
v n19
* 1 525
+ 531 520
= 530 532
imp 533 89
all 534
imp 535 89
imp 536 89
imp 529 537
imp 538 89
+ 113 216
* 540 540
+ 541 113
+ 128 542
* 543 543
+ 544 128
+ 424 545
* 546 546
+ 547 424
+ 318 548
* 549 549
+ 550 318
s 551
+ 552 1
v n13
s 554
* 555 523
s 556
= 553 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 551
= 530 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
* 504 128
* 249 424
+ 464 17
+ 287 113
+ 505 1
+ 318 5
+ 575 576
* 577 577
+ 578 575
+ 574 579
* 580 580
+ 581 574
+ 573 582
* 583 583
+ 584 573
+ 572 585
* 586 586
+ 587 572
+ 571 588
* 589 589
+ 590 571
= 554 591
imp 592 89
imp 570 593
imp 594 89
imp 595 89
imp 539 596
imp 597 89
imp 598 89
imp 503 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 497 640
imp 497 89
* 160 424
s 643
= 7 644
imp 645 89
all 646
imp 647 89
* 1 644
+ 649 5
= 318 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 648 655
imp 656 89
+ 17 230
* 658 658
+ 659 17
+ 113 660
* 661 661
+ 662 113
+ 128 663
* 664 664
+ 665 128
+ 424 666
* 667 667
+ 668 424
= 318 669
imp 670 89
all 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 688 89
imp 657 689
imp 690 89
imp 642 691
imp 692 89
imp 641 693
imp 694 89
imp 269 695
imp 463 696
all 697
all 698
imp 699 89
imp 457 700
imp 701 89
imp 702 89
imp 456 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 455 717
imp 439 718
imp 423 719
all 720
all 721
all 722
s 424
* 724 17
s 725
= 317 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 128
= 113 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
= 424 230
imp 269 688
imp 254 741
all 742
all 743
imp 744 89
imp 740 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 750 89
all 751
imp 752 89
imp 753 89
imp 739 754
imp 755 89
imp 756 89
imp 723 757
imp 758 89
imp 759 89
imp 417 760
imp 761 89
imp 762 89
imp 402 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
all 777
all 778
all 779
s 500
= 161 781
imp 782 89
all 783
imp 784 89
* 5 530
s 786
+ 787 1
= 788 298
imp 789 89
all 790
imp 791 89
+ 303 786
= 128 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 792 798
imp 799 89
imp 269 800
imp 291 801
all 802
all 803
imp 804 335
imp 805 89
imp 806 89
imp 286 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 815 381
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 269 823
imp 785 824
all 825
all 826
imp 827 89
imp 740 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
* 51 424
s 837
= 317 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 128
= 318 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
= 419 249
imp 852 89
all 853
imp 854 89
* 418 287
s 856
= 161 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 17
= 464 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
* 440 287
s 871
= 7 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 5
= 464 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
s 292
= 161 886
imp 887 89
all 888
imp 889 89
= 483 292
imp 891 89
all 892
imp 893 89
imp 894 492
imp 895 89
imp 896 89
imp 482 897
imp 898 89
imp 899 640
imp 899 89
imp 901 691
imp 902 89
imp 900 903
imp 904 89
imp 269 905
imp 890 906
all 907
all 908
imp 909 89
imp 457 910
imp 911 89
imp 912 89
imp 456 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 885 927
imp 870 928
imp 855 929
all 930
all 931
all 932
s 505
* 934 424
s 935
= 419 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 113
= 318 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 785 741
all 950
all 951
imp 952 89
imp 457 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
imp 949 962
imp 963 89
imp 964 89
imp 933 965
imp 966 89
imp 967 89
imp 851 968
imp 969 89
imp 970 89
imp 836 971
imp 972 89
= 161 934
imp 974 89
all 975
imp 976 89
s 287
= 7 978
imp 979 89
all 980
imp 981 89
s 216
+ 983 1
* 250 554
s 985
= 984 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 216
= 502 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
+ 424 212
* 1000 1000
+ 1001 424
+ 318 1002
* 1003 1003
+ 1004 318
+ 505 1005
* 1006 1006
+ 1007 505
+ 287 1008
* 1009 1009
+ 1010 287
s 1011
+ 1012 1
* 465 5
s 1014
= 1013 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 1011
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 999 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 982 1055
imp 977 1056
imp 973 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
all 1064
all 1065
all 1066
v n16
s 1068
* 1069 292
s 1070
= 984 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 216
= 523 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
+ 249 464
* 1085 1085
+ 1086 249
+ 504 1087
* 1088 1088
+ 1089 504
+ 500 1090
* 1091 1091
+ 1092 500
+ 554 1093
* 1094 1094
+ 1095 554
+ 502 1096
* 1097 1097
+ 1098 502
s 1099
+ 1100 1
* 459 5
s 1102
= 1101 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 1099
= 17 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
imp 1116 89
imp 1084 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
= 1013 1103
imp 1126 89
all 1127
imp 1128 89
+ 1108 1011
= 17 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1129 1135
imp 1136 89
imp 1137 89
imp 1084 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
= 504 424
= 249 128
= 464 113
= 287 17
= 505 5
= 318 1
imp 1152 89
imp 1151 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
imp 1158 89
imp 1149 1159
imp 1160 89
imp 1161 89
imp 1148 1162
imp 1163 89
imp 1164 89
imp 1147 1165
imp 1166 89
imp 1146 1167
imp 1125 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
= 161 978
imp 1186 89
all 1187
imp 1188 89
* 51 505
s 1190
= 984 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 216
= 287 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
* 316 5
s 1205
= 419 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 113
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
* 5 458
s 1229
+ 1230 1
= 1231 298
imp 1232 89
all 1233
imp 1234 89
+ 303 1229
= 128 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 269 1243
imp 291 1244
all 1245
all 1246
imp 1247 335
imp 1248 89
imp 1249 89
imp 286 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 381
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1228 1266
imp 1189 1267
imp 973 1268
all 1269
all 1270
all 1271
all 1272
all 1273
all 1274
all 1275
all 1276
all 1277
= 318 230
= 161 555
imp 1280 89
all 1281
imp 1282 89
v n20
* 5 1284
s 1285
+ 1286 1
= 1287 298
imp 1288 89
all 1289
imp 1290 89
+ 303 1285
= 128 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1291 1297
imp 1298 89
imp 269 1299
imp 291 1300
all 1301
all 1302
imp 1303 335
imp 1304 89
imp 1305 89
imp 286 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 381
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 269 1322
imp 1283 1323
all 1324
all 1325
imp 1326 89
imp 1279 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
+ 724 1
* 51 318
s 1337
= 1336 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 424
= 505 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
= 419 504
imp 1352 89
all 1353
imp 1354 89
* 418 464
s 1356
= 161 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 17
= 249 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
* 440 464
s 1371
= 7 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 5
= 249 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
s 523
= 161 1386
imp 1387 89
all 1388
imp 1389 89
= 483 523
imp 1391 89
all 1392
imp 1393 89
imp 1394 492
imp 1395 89
imp 1396 89
imp 482 1397
imp 1398 89
imp 1399 640
imp 1399 89
imp 1401 691
imp 1402 89
imp 1400 1403
imp 1404 89
imp 269 1405
imp 1390 1406
all 1407
all 1408
imp 1409 89
imp 457 1410
imp 1411 89
imp 1412 89
imp 456 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1385 1427
imp 1370 1428
imp 1355 1429
all 1430
all 1431
all 1432
* 978 318
s 1434
= 317 1435
imp 1436 89
all 1437
imp 1438 89
* 1 1435
+ 1440 128
= 505 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
imp 1283 741
all 1449
all 1450
imp 1451 89
imp 740 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1448 1461
imp 1462 89
imp 1463 89
imp 1433 1464
imp 1465 89
imp 1466 89
imp 1351 1467
imp 1468 89
imp 1469 89
imp 1335 1470
imp 1471 89
= 161 465
imp 1473 89
all 1474
imp 1475 89
s 724
* 1477 287
s 1478
= 984 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 216
= 464 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 1220
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
= 271 418
imp 1501 89
all 1502
imp 1503 89
= 59 316
imp 1505 89
all 1506
imp 1507 89
= 1 418
imp 475 1509
imp 1508 1510
all 1511
imp 1512 89
imp 1504 1513
imp 1514 89
* 418 1
= 1516 464
imp 1517 89
all 1518
imp 1519 89
= 1516 17
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1520 1525
imp 1526 89
imp 1527 89
imp 1515 1528
imp 1529 89
* 459 500
= 1531 502
* 1386 498
s 1533
= 984 1534
imp 1535 89
all 1536
imp 1537 89
v n22
* 1 1534
+ 1540 216
= 1539 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1538 1546
imp 1547 89
* 886 5
s 1549
= 1101 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 1099
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
imp 1563 89
imp 1548 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1548 1138
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 593
imp 1581 89
imp 1582 89
imp 1572 1583
imp 1584 89
imp 1585 89
imp 1532 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1530 1627
imp 1530 89
* 724 287
s 1630
= 984 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 216
= 464 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
imp 1644 1220
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 689
imp 1653 89
imp 1629 1654
imp 1655 89
imp 1628 1656
imp 1657 89
imp 1500 1658
imp 1476 1659
imp 423 1660
imp 1472 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
all 1671
imp 1672 89
imp 1278 1673
imp 1674 89
imp 1675 89
imp 1185 1676
imp 1677 89
imp 1678 89
imp 1067 1679
imp 1680 89
imp 1681 89
imp 780 1682
imp 1683 89
imp 1684 1058
all 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
* 319 505
s 1695
= 984 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 216
= 287 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
* 724 5
s 1710
= 317 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 128
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1709 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
= 419 1711
imp 1734 89
all 1735
imp 1736 89
+ 1716 113
= 17 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
imp 1745 89
imp 1709 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 105
imp 1733 1755
all 1756
all 1757
all 1758
all 1759
all 1760
all 1761
imp 1762 1756
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
= 113 230
imp 1770 394
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
* 51 113
s 1779
= 161 1780
imp 1781 89
all 1782
imp 1783 89
* 1 1780
+ 1785 17
= 128 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
* 418 318
s 1794
= 161 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 17
= 505 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
* 440 318
s 1809
= 7 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 5
= 505 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1823 717
imp 1808 1824
imp 423 1825
all 1826
all 1827
all 1828
* 724 113
s 1830
= 7 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 5
= 128 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 248 745
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1844 1853
imp 1854 89
imp 1855 89
imp 1829 1856
imp 1857 89
imp 1858 89
imp 1793 1859
imp 1860 89
imp 1861 89
imp 1778 1862
imp 1863 89
= 271 505
imp 1865 89
all 1866
imp 1867 89
+ 978 1
= 1869 555
imp 1870 89
all 1871
imp 1872 89
= 347 505
imp 1874 89
all 1875
imp 1876 89
+ 934 1
s 502
= 1878 1879
imp 1880 89
all 1881
imp 1882 89
= 347 318
imp 1884 89
all 1885
imp 1886 89
= 347 424
imp 1888 89
all 1889
imp 1890 89
= 161 500
imp 1892 89
all 1893
imp 1894 89
v n23
* 5 1896
s 1897
+ 1898 1
= 1899 298
imp 1900 89
all 1901
imp 1902 89
+ 303 1897
= 128 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 269 1911
imp 1895 1912
all 1913
all 1914
+ 319 1
* 250 5
s 1917
= 1916 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 318
= 17 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1915 1932
imp 1933 89
imp 1934 89
imp 286 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
= 161 504
imp 1944 89
all 1945
imp 1946 89
imp 1947 1912
all 1948
all 1949
= 1336 1015
imp 1951 89
all 1952
imp 1953 89
+ 1020 424
= 17 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1954 1960
imp 1961 89
imp 1962 89
imp 1950 1963
imp 1964 89
imp 1965 89
imp 286 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
= 161 249
imp 1975 89
all 1976
imp 1977 89
* 5 270
s 1979
+ 1980 1
= 1981 298
imp 1982 89
all 1983
imp 1984 89
+ 303 1979
= 128 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1992 89
imp 269 1993
imp 1978 1994
all 1995
all 1996
* 978 5
s 1998
= 317 1999
imp 2000 89
all 2001
imp 2002 89
* 1 1999
+ 2004 128
= 17 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
imp 2012 89
imp 1997 2013
imp 2014 89
imp 2015 89
imp 286 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
= 161 464
imp 2025 89
all 2026
imp 2027 89
imp 2028 1994
all 2029
all 2030
* 934 5
s 2032
= 419 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 113
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2031 2047
imp 2048 89
imp 2049 89
imp 286 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
+ 249 1
= 2059 128
imp 2060 89
all 2061
imp 2062 89
* 249 17
= 129 2064
imp 2065 89
all 2066
imp 2067 89
+ 464 1
= 2069 113
imp 2070 89
all 2071
imp 2072 89
* 464 5
= 114 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2073 2079
imp 2080 89
imp 2081 89
imp 2068 2082
imp 2083 89
imp 2084 89
imp 2063 2085
imp 2086 89
imp 2058 2087
imp 2024 2088
imp 1974 2089
imp 1943 2090
all 2091
all 2092
all 2093
all 2094
imp 2095 89
imp 1891 2096
imp 2097 89
imp 2098 89
imp 1887 2099
imp 2100 89
imp 1037 2101
imp 1883 2102
imp 1877 2103
imp 1873 2104
all 2105
all 2106
all 2107
all 2108
all 2109
all 2110
all 2111
all 2112
imp 1868 2113
imp 1864 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
all 2121
imp 2122 2115
all 2123
all 2124
all 2125
all 2126
all 2127
all 2128
all 2129
= 505 230
= 161 1879
imp 2132 89
all 2133
imp 2134 89
* 5 498
s 2136
+ 2137 1
= 2138 298
imp 2139 89
all 2140
imp 2141 89
+ 303 2136
= 128 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 269 2150
imp 291 2151
all 2152
all 2153
imp 2154 335
imp 2155 89
imp 2156 89
imp 286 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 381
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 269 2173
imp 2135 2174
all 2175
all 2176
imp 2177 89
imp 2131 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
= 1916 1191
imp 2187 89
all 2188
imp 2189 89
+ 1196 318
= 287 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2190 2196
imp 2197 89
= 419 500
imp 2199 89
all 2200
imp 2201 89
* 418 249
s 2203
= 161 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 17
= 504 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
* 440 249
s 2218
= 7 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 5
= 504 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
s 530
= 161 2233
imp 2234 89
all 2235
imp 2236 89
= 483 530
imp 2238 89
all 2239
imp 2240 89
imp 2241 492
imp 2242 89
imp 2243 89
imp 482 2244
imp 2245 89
imp 2246 640
imp 2246 89
imp 2248 691
imp 2249 89
imp 2247 2250
imp 2251 89
imp 269 2252
imp 2237 2253
all 2254
all 2255
imp 2256 89
imp 457 2257
imp 2258 89
imp 2259 89
imp 456 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2232 2274
imp 2217 2275
imp 2202 2276
all 2277
all 2278
all 2279
* 465 505
s 2281
= 1336 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 424
= 287 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
imp 2135 741
all 2296
all 2297
imp 2298 89
imp 1279 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2295 2308
imp 2309 89
imp 2310 89
imp 2280 2311
imp 2312 89
imp 2313 89
imp 2198 2314
imp 2315 89
imp 2316 89
imp 2186 2317
imp 2318 89
= 271 504
imp 2320 89
all 2321
imp 2322 89
= 317 465
imp 2324 89
all 2325
imp 2326 89
= 347 113
imp 2328 89
all 2329
imp 2330 89
= 419 250
imp 2332 89
all 2333
imp 2334 89
* 934 249
s 2336
= 984 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 216
= 504 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
s 1002
+ 2351 1
= 2352 321
imp 2353 89
all 2354
imp 2355 89
+ 326 1002
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 2350 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 352 89
all 2377
imp 2378 89
imp 2379 89
imp 351 2380
imp 2381 89
imp 2376 2382
imp 2335 2383
imp 2331 2384
imp 2327 2385
imp 2323 2386
imp 2319 2387
imp 2122 2388
imp 1762 2389
imp 1684 2390
all 2391
all 2392
all 2393
all 2394
all 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
= 287 230
* 5 1539
s 2404
+ 2405 1
= 2406 298
imp 2407 89
all 2408
imp 2409 89
+ 303 2404
= 128 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 269 2418
imp 291 2419
all 2420
all 2421
imp 2422 335
imp 2423 89
imp 2424 89
imp 286 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 381
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 269 2441
imp 463 2442
all 2443
all 2444
imp 2445 89
imp 2403 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
* 51 287
s 2455
= 1878 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 505
= 464 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
= 419 554
imp 2470 89
all 2471
imp 2472 89
* 418 504
s 2474
= 161 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 17
= 500 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
* 440 504
s 2489
= 7 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 5
= 500 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
s 1284
= 161 2504
imp 2505 89
all 2506
imp 2507 89
= 483 1284
imp 2509 89
all 2510
imp 2511 89
imp 2512 492
imp 2513 89
imp 2514 89
imp 482 2515
imp 2516 89
imp 2517 640
imp 2517 89
imp 2519 691
imp 2520 89
imp 2518 2521
imp 2522 89
imp 269 2523
imp 2508 2524
all 2525
all 2526
imp 2527 89
imp 457 2528
imp 2529 89
imp 2530 89
imp 456 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2503 2545
imp 2488 2546
imp 2473 2547
all 2548
all 2549
all 2550
* 250 287
s 2552
= 1916 2553
imp 2554 89
all 2555
imp 2556 89
* 1 2553
+ 2558 318
= 464 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2557 2564
imp 2565 89
imp 463 741
all 2567
all 2568
imp 2569 89
imp 2131 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2566 2579
imp 2580 89
imp 2581 89
imp 2551 2582
imp 2583 89
imp 2584 89
imp 2469 2585
imp 2586 89
imp 2587 89
imp 2454 2588
imp 2589 89
= 271 500
imp 2591 89
all 2592
imp 2593 89
= 1336 250
imp 2595 89
all 2596
imp 2597 89
= 347 128
imp 2599 89
all 2600
imp 2601 89
s 504
= 317 2603
imp 2604 89
all 2605
imp 2606 89
* 978 504
s 2608
= 984 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 216
= 500 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
+ 318 212
* 2623 2623
+ 2624 318
s 2625
+ 2626 1
= 2627 2033
imp 2628 89
all 2629
imp 2630 89
+ 2038 2625
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2631 2637
imp 2638 89
imp 2639 89
imp 2622 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2331 2380
imp 2652 89
imp 2651 2653
imp 2607 2654
imp 2602 2655
imp 2598 2656
imp 2594 2657
imp 2590 2658
imp 2122 2659
imp 1762 2660
imp 1684 2661
= 464 230
= 161 1069
imp 2664 89
all 2665
imp 2666 89
imp 291 1912
all 2668
all 2669
imp 2670 335
imp 2671 89
imp 2672 89
imp 286 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 381
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 269 2689
imp 2667 2690
all 2691
all 2692
imp 2693 89
imp 2663 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
* 51 464
s 2703
= 1869 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 287
= 249 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
= 419 502
imp 2718 89
all 2719
imp 2720 89
* 418 500
s 2722
= 161 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 17
= 554 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
* 440 500
s 2737
= 7 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 5
= 554 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
= 161 499
imp 2752 89
all 2753
imp 2754 89
= 483 498
imp 2756 89
all 2757
imp 2758 89
imp 2759 492
imp 2760 89
imp 2761 89
imp 482 2762
imp 2763 89
imp 2764 640
imp 2764 89
imp 2766 691
imp 2767 89
imp 2765 2768
imp 2769 89
imp 269 2770
imp 2755 2771
all 2772
all 2773
imp 2774 89
imp 457 2775
imp 2776 89
imp 2777 89
imp 456 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2751 2792
imp 2736 2793
imp 2721 2794
all 2795
all 2796
all 2797
* 2603 464
s 2799
= 1878 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 505
= 249 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
imp 2667 741
all 2814
all 2815
imp 2816 89
imp 2403 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2813 2826
imp 2827 89
imp 2828 89
imp 2798 2829
imp 2830 89
imp 2831 89
imp 2717 2832
imp 2833 89
imp 2834 89
imp 2702 2835
imp 2836 89
= 271 554
imp 2838 89
all 2839
imp 2840 89
= 1916 2603
imp 2842 89
all 2843
imp 2844 89
= 1336 781
imp 2846 89
all 2847
imp 2848 89
* 465 500
s 2850
= 984 2851
imp 2852 89
all 2853
imp 2854 89
* 1 2851
+ 2856 216
= 554 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2855 2862
imp 2863 89
= 2352 1999
imp 2865 89
all 2866
imp 2867 89
+ 2004 1002
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
imp 2876 89
imp 2864 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 2382
imp 2849 2889
imp 1891 2890
imp 2845 2891
imp 2841 2892
imp 2837 2893
imp 2122 2894
imp 1762 2895
imp 1684 2896
all 2897
= 249 230
v n24
* 5 2900
s 2901
+ 2902 1
= 2903 298
imp 2904 89
all 2905
imp 2906 89
+ 303 2901
= 128 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
imp 269 2915
imp 291 2916
all 2917
all 2918
imp 2919 335
imp 2920 89
imp 2921 89
imp 286 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 381
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 269 2938
imp 890 2939
all 2940
all 2941
imp 2942 89
imp 2899 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
+ 465 1
* 51 249
s 2953
= 2952 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 464
= 504 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
= 419 458
imp 2968 89
all 2969
imp 2970 89
* 418 554
s 2972
= 161 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 17
= 502 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
* 440 554
s 2987
= 7 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 5
= 502 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
s 1539
= 161 3002
imp 3003 89
all 3004
imp 3005 89
= 483 1539
imp 3007 89
all 3008
imp 3009 89
imp 3010 492
imp 3011 89
imp 3012 89
imp 482 3013
imp 3014 89
imp 3015 640
imp 3015 89
imp 3017 691
imp 3018 89
imp 3016 3019
imp 3020 89
imp 269 3021
imp 3006 3022
all 3023
all 3024
imp 3025 89
imp 457 3026
imp 3027 89
imp 3028 89
imp 456 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3001 3043
imp 2986 3044
imp 2971 3045
all 3046
all 3047
all 3048
* 781 249
s 3050
= 1869 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 287
= 504 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 890 741
all 3065
all 3066
imp 3067 89
imp 2663 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3064 3077
imp 3078 89
imp 3079 89
imp 3049 3080
imp 3081 89
imp 3082 89
imp 2967 3083
imp 3084 89
imp 3085 89
imp 2951 3086
imp 3087 89
= 271 502
imp 3089 89
all 3090
imp 3091 89
= 1878 781
imp 3093 89
all 3094
imp 3095 89
= 419 555
imp 3097 89
all 3098
imp 3099 89
imp 999 2365
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 2382
imp 3100 3112
imp 2331 3113
imp 3096 3114
imp 3092 3115
imp 3088 3116
imp 2122 3117
imp 1762 3118
imp 1684 3119
all 3120
all 3121
= 504 230
v n25
* 5 3124
s 3125
+ 3126 1
= 3127 298
imp 3128 89
all 3129
imp 3130 89
+ 303 3125
= 128 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3131 3137
imp 3138 89
imp 269 3139
imp 291 3140
all 3141
all 3142
imp 3143 335
imp 3144 89
imp 3145 89
imp 286 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 381
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 269 3162
imp 1390 3163
all 3164
all 3165
imp 3166 89
imp 3123 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
+ 250 1
* 51 504
s 3177
= 3176 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 249
= 500 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
= 419 1068
imp 3192 89
all 3193
imp 3194 89
* 418 502
s 3196
= 161 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 17
= 458 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
* 440 502
s 3211
= 7 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 5
= 458 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
s 1896
= 161 3226
imp 3227 89
all 3228
imp 3229 89
= 483 1896
imp 3231 89
all 3232
imp 3233 89
imp 3234 492
imp 3235 89
imp 3236 89
imp 482 3237
imp 3238 89
imp 3239 640
imp 3239 89
imp 3241 691
imp 3242 89
imp 3240 3243
imp 3244 89
imp 269 3245
imp 3230 3246
all 3247
all 3248
imp 3249 89
imp 457 3250
imp 3251 89
imp 3252 89
imp 456 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3225 3267
imp 3210 3268
imp 3195 3269
all 3270
all 3271
all 3272
* 555 504
s 3274
= 2952 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 464
= 500 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 1390 741
all 3289
all 3290
imp 3291 89
imp 2899 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3288 3301
imp 3302 89
imp 3303 89
imp 3273 3304
imp 3305 89
imp 3306 89
imp 3191 3307
imp 3308 89
imp 3309 89
imp 3175 3310
imp 3311 89
= 271 458
imp 3313 89
all 3314
imp 3315 89
= 317 555
imp 3317 89
all 3318
imp 3319 89
= 419 1879
imp 3321 89
all 3322
imp 3323 89
* 934 502
s 3325
= 984 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 216
= 458 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
imp 3339 2365
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 2382
imp 3324 3351
imp 2331 3352
imp 3320 3353
imp 3316 3354
imp 3312 3355
imp 2122 3356
imp 1762 3357
imp 1684 3358
all 3359
all 3360
all 3361
= 500 230
v n26
* 5 3364
s 3365
+ 3366 1
= 3367 298
imp 3368 89
all 3369
imp 3370 89
+ 303 3365
= 128 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
imp 269 3379
imp 291 3380
all 3381
all 3382
imp 3383 335
imp 3384 89
imp 3385 89
imp 286 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 381
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 269 3402
imp 2237 3403
all 3404
all 3405
imp 3406 89
imp 3363 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
+ 2603 1
* 51 500
s 3417
= 3416 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 504
= 554 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
= 419 292
imp 3432 89
all 3433
imp 3434 89
* 418 458
s 3436
= 161 3437
imp 3438 89
all 3439
imp 3440 89
* 1 3437
+ 3442 17
= 1068 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
* 440 458
s 3451
= 7 3452
imp 3453 89
all 3454
imp 3455 89
* 1 3452
+ 3457 5
= 1068 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3456 3463
imp 3464 89
s 2900
= 161 3466
imp 3467 89
all 3468
imp 3469 89
= 483 2900
imp 3471 89
all 3472
imp 3473 89
imp 3474 492
imp 3475 89
imp 3476 89
imp 482 3477
imp 3478 89
imp 3479 640
imp 3479 89
imp 3481 691
imp 3482 89
imp 3480 3483
imp 3484 89
imp 269 3485
imp 3470 3486
all 3487
all 3488
imp 3489 89
imp 457 3490
imp 3491 89
imp 3492 89
imp 456 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3465 3507
imp 3450 3508
imp 3435 3509
all 3510
all 3511
all 3512
* 1879 500
s 3514
= 1336 3515
imp 3516 89
all 3517
imp 3518 89
* 1 3515
+ 3520 424
= 554 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3519 3526
imp 3527 89
imp 2237 741
all 3529
all 3530
imp 3531 89
imp 1279 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3528 3541
imp 3542 89
imp 3543 89
imp 3513 3544
imp 3545 89
imp 3546 89
imp 3431 3547
imp 3548 89
imp 3549 89
imp 3415 3550
imp 3551 89
= 271 1068
imp 3553 89
all 3554
imp 3555 89
= 317 1879
imp 3557 89
all 3558
imp 3559 89
= 419 459
imp 3561 89
all 3562
imp 3563 89
* 934 458
s 3565
= 984 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 216
= 1068 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
imp 3579 2365
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 2382
imp 3564 3591
imp 2331 3592
imp 3560 3593
imp 3556 3594
imp 3552 3595
imp 2122 3596
imp 1762 3597
imp 1684 3598
all 3599
all 3600
all 3601
all 3602
v n27
* 5 3604
s 3605
+ 3606 1
= 3607 298
imp 3608 89
all 3609
imp 3610 89
+ 303 3605
= 128 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
imp 269 3619
imp 291 3620
all 3621
all 3622
imp 3623 335
imp 3624 89
imp 3625 89
imp 286 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 381
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 269 3642
imp 2508 3643
all 3644
all 3645
imp 3646 89
imp 2131 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
* 51 554
s 3656
= 1916 3657
imp 3658 89
all 3659
imp 3660 89
* 1 3657
+ 3662 318
= 502 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3661 3668
imp 3669 89
= 419 523
imp 3671 89
all 3672
imp 3673 89
* 418 1068
s 3675
= 161 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 17
= 292 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
* 440 1068
s 3690
= 7 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 5
= 292 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
s 3124
= 161 3705
imp 3706 89
all 3707
imp 3708 89
= 483 3124
imp 3710 89
all 3711
imp 3712 89
imp 3713 492
imp 3714 89
imp 3715 89
imp 482 3716
imp 3717 89
imp 3718 640
imp 3718 89
imp 3720 691
imp 3721 89
imp 3719 3722
imp 3723 89
imp 269 3724
imp 3709 3725
all 3726
all 3727
imp 3728 89
imp 457 3729
imp 3730 89
imp 3731 89
imp 456 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3704 3746
imp 3689 3747
imp 3674 3748
all 3749
all 3750
all 3751
* 459 554
s 3753
= 1336 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 424
= 502 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
imp 2508 741
all 3768
all 3769
imp 3770 89
imp 1279 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3767 3780
imp 3781 89
imp 3782 89
imp 3752 3783
imp 3784 89
imp 3785 89
imp 3670 3786
imp 3787 89
imp 3788 89
imp 3655 3789
imp 3790 89
= 271 292
imp 3792 89
all 3793
imp 3794 89
= 317 459
imp 3796 89
all 3797
imp 3798 89
= 419 1069
imp 3800 89
all 3801
imp 3802 89
* 934 1068
s 3804
= 984 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 216
= 292 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 2365
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 2382
imp 3803 3830
imp 2331 3831
imp 3799 3832
imp 3795 3833
imp 3791 3834
imp 2122 3835
imp 1762 3836
imp 1684 3837
all 3838
all 3839
all 3840
all 3841
all 3842
v n28
* 5 3844
s 3845
+ 3846 1
= 3847 298
imp 3848 89
all 3849
imp 3850 89
+ 303 3845
= 128 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 269 3859
imp 291 3860
all 3861
all 3862
imp 3863 335
imp 3864 89
imp 3865 89
imp 286 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 381
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 269 3882
imp 2755 3883
all 3884
all 3885
imp 3886 89
imp 2131 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 458 2191
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 2190 3900
imp 3901 89
= 419 530
imp 3903 89
all 3904
imp 3905 89
= 523 2210
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 2208 3911
imp 3912 89
= 523 2225
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 2223 3918
imp 3919 89
s 3364
= 161 3921
imp 3922 89
all 3923
imp 3924 89
= 483 3364
imp 3926 89
all 3927
imp 3928 89
imp 3929 492
imp 3930 89
imp 3931 89
imp 482 3932
imp 3933 89
imp 3934 640
imp 3934 89
imp 3936 691
imp 3937 89
imp 3935 3938
imp 3939 89
imp 269 3940
imp 3925 3941
all 3942
all 3943
imp 3944 89
imp 457 3945
imp 3946 89
imp 3947 89
imp 456 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3920 3962
imp 3913 3963
imp 3906 3964
all 3965
all 3966
all 3967
* 1069 505
s 3969
= 1336 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 424
= 458 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 2755 741
all 3984
all 3985
imp 3986 89
imp 1279 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3983 3996
imp 3997 89
imp 3998 89
imp 3968 3999
imp 4000 89
imp 4001 89
imp 3902 4002
imp 4003 89
imp 4004 89
imp 3895 4005
imp 4006 89
= 271 523
imp 4008 89
all 4009
imp 4010 89
= 317 1069
imp 4012 89
all 4013
imp 4014 89
= 419 886
imp 4016 89
all 4017
imp 4018 89
= 523 2343
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 2341 4024
imp 4025 89
imp 4026 2365
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 2382
imp 4019 4038
imp 2331 4039
imp 4015 4040
imp 4011 4041
imp 4007 4042
imp 2122 4043
imp 1762 4044
imp 1684 4045
all 4046
all 4047
all 4048
all 4049
all 4050
all 4051
v n29
* 5 4053
s 4054
+ 4055 1
= 4056 298
imp 4057 89
all 4058
imp 4059 89
+ 303 4054
= 128 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
imp 269 4068
imp 291 4069
all 4070
all 4071
imp 4072 335
imp 4073 89
imp 4074 89
imp 286 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 381
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 269 4091
imp 3006 4092
all 4093
all 4094
imp 4095 89
imp 2131 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
= 419 1284
imp 4105 89
all 4106
imp 4107 89
s 3604
= 161 4109
imp 4110 89
all 4111
imp 4112 89
= 483 3604
imp 4114 89
all 4115
imp 4116 89
imp 4117 492
imp 4118 89
imp 4119 89
imp 482 4120
imp 4121 89
imp 4122 640
imp 4122 89
imp 4124 691
imp 4125 89
imp 4123 4126
imp 4127 89
imp 269 4128
imp 4113 4129
all 4130
all 4131
imp 4132 89
imp 457 4133
imp 4134 89
imp 4135 89
imp 456 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 2232 4150
imp 2217 4151
imp 4108 4152
all 4153
all 4154
all 4155
* 886 505
s 4157
= 1336 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 424
= 287 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 3006 741
all 4172
all 4173
imp 4174 89
imp 1279 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4171 4184
imp 4185 89
imp 4186 89
imp 4156 4187
imp 4188 89
imp 4189 89
imp 2198 4190
imp 4191 89
imp 4192 89
imp 4104 4193
imp 4194 89
= 271 530
imp 4196 89
all 4197
imp 4198 89
= 317 886
imp 4200 89
all 4201
imp 4202 89
= 419 1386
imp 4204 89
all 4205
imp 4206 89
imp 4207 2383
imp 2331 4208
imp 4203 4209
imp 4199 4210
imp 4195 4211
imp 2122 4212
imp 1762 4213
imp 1684 4214
all 4215
all 4216
all 4217
all 4218
all 4219
all 4220
all 4221
v n30
* 5 4223
s 4224
+ 4225 1
= 4226 298
imp 4227 89
all 4228
imp 4229 89
+ 303 4224
= 128 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 269 4238
imp 291 4239
all 4240
all 4241
imp 4242 335
imp 4243 89
imp 4244 89
imp 286 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 381
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 269 4261
imp 3230 4262
all 4263
all 4264
imp 4265 89
imp 2131 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
s 3844
= 161 4275
imp 4276 89
all 4277
imp 4278 89
= 483 3844
imp 4280 89
all 4281
imp 4282 89
imp 4283 492
imp 4284 89
imp 4285 89
imp 482 4286
imp 4287 89
imp 4288 640
imp 4288 89
imp 4290 691
imp 4291 89
imp 4289 4292
imp 4293 89
imp 269 4294
imp 4279 4295
all 4296
all 4297
imp 4298 89
imp 457 4299
imp 4300 89
imp 4301 89
imp 456 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 2232 4316
imp 2217 4317
imp 2202 4318
all 4319
all 4320
all 4321
imp 3230 741
all 4323
all 4324
imp 4325 89
imp 1279 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 2295 4335
imp 4336 89
imp 4337 89
imp 4322 4338
imp 4339 89
imp 4340 89
imp 2198 4341
imp 4342 89
imp 4343 89
imp 4274 4344
imp 4345 89
= 271 1284
imp 4347 89
all 4348
imp 4349 89
= 419 2233
imp 4351 89
all 4352
imp 4353 89
imp 4354 2383
imp 2331 4355
imp 2327 4356
imp 4350 4357
imp 4346 4358
imp 2122 4359
imp 1762 4360
imp 1684 4361
all 4362
all 4363
all 4364
all 4365
all 4366
all 4367
all 4368
all 4369
v n31
* 5 4371
s 4372
+ 4373 1
= 4374 298
imp 4375 89
all 4376
imp 4377 89
+ 303 4372
= 128 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
imp 269 4386
imp 291 4387
all 4388
all 4389
imp 4390 335
imp 4391 89
imp 4392 89
imp 286 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 381
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 269 4409
imp 2135 4410
all 4411
all 4412
imp 4413 89
imp 2131 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 2317
imp 4423 89
= 271 498
imp 4425 89
all 4426
imp 4427 89
imp 4428 2386
imp 4424 4429
imp 2122 4430
imp 1762 4431
imp 1684 4432
all 4433
all 4434
all 4435
all 4436
all 4437
all 4438
all 4439
all 4440
all 4441
hyp
spec 2401 249 4443
spec 4442 464 4444
spec 4370 287 4445
spec 4222 505 4446
spec 4052 318 4447
spec 3843 424 4448
spec 3603 128 4449
spec 3362 113 4450
spec 3122 17 4451
spec 2898 5 4452
spec 2662 1 4453
mp 1684 4454 4443
mp 1762 4455 4443
mp 2122 4456 4443
gen 4457
gen 4458
gen 4459
gen 4460
gen 4461
gen 4462
gen 4463
gen 4464
gen 4465
gen 4466
gen 4467
intro 4468
intro 4469
intro 4470
intro 4471
imp 351 89
imp 2331 4473
imp 4474 89
* 555 1068
s 4476
= 984 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 216
= 292 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
* 781 5
s 4491
= 1013 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 1011
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
imp 4505 89
imp 4490 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
= 7 781
imp 4532 89
all 4533
imp 4534 89
* 1879 292
s 4536
= 984 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 216
= 523 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 1029
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4535 4576
imp 2845 4577
imp 2837 4578
imp 1684 4579
= 7 555
imp 4581 89
all 4582
imp 4583 89
* 250 523
s 4585
= 984 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 216
= 530 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
imp 4599 1029
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4584 4625
imp 785 4626
imp 3088 4627
imp 1684 4628
all 4629
= 419 3275
imp 4631 89
all 4632
imp 4633 89
+ 3280 113
= 500 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 457 3292
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4642 4651
imp 4652 89
imp 4653 89
imp 3273 4654
imp 4655 89
imp 4656 89
imp 3191 4657
imp 4658 89
imp 4659 89
imp 3175 4660
imp 4661 89
= 7 1879
imp 4663 89
all 4664
imp 4665 89
* 250 530
s 4667
= 984 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 216
= 1284 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
imp 4681 1029
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4666 4707
imp 1283 4708
imp 4662 4709
imp 1684 4710
all 4711
all 4712
imp 740 3407
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
= 317 3418
imp 4722 89
all 4723
imp 4724 89
+ 3423 128
= 554 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
= 419 3515
imp 4734 89
all 4735
imp 4736 89
+ 3520 113
= 554 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 457 3532
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4745 4754
imp 4755 89
imp 4756 89
imp 3513 4757
imp 4758 89
imp 4759 89
imp 4733 4760
imp 4761 89
imp 4762 89
imp 4721 4763
imp 4764 89
= 7 459
imp 4766 89
all 4767
imp 4768 89
* 250 1284
s 4770
= 984 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 216
= 498 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
imp 4784 1029
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4769 4810
imp 2135 4811
imp 4765 4812
imp 1684 4813
all 4814
all 4815
all 4816
imp 740 3647
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
= 502 844
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 842 4830
imp 4831 89
= 292 863
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 861 4837
imp 4838 89
= 292 878
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 876 4844
imp 4845 89
imp 4846 3746
imp 4839 4847
imp 3674 4848
all 4849
all 4850
all 4851
* 459 424
s 4853
= 419 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 113
= 502 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 457 3771
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4867 4876
imp 4877 89
imp 4878 89
imp 4852 4879
imp 4880 89
imp 4881 89
imp 4832 4882
imp 4883 89
imp 4884 89
imp 4825 4885
imp 4886 89
= 7 1069
imp 4888 89
all 4889
imp 4890 89
= 1539 992
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 990 4896
imp 4897 89
imp 4898 1029
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4891 4924
imp 463 4925
imp 4887 4926
imp 1684 4927
all 4928
all 4929
all 4930
all 4931
imp 740 3887
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 885 3962
imp 870 4941
imp 3906 4942
all 4943
all 4944
all 4945
* 1069 424
s 4947
= 419 4948
imp 4949 89
all 4950
imp 4951 89
* 1 4948
+ 4953 113
= 318 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4952 4959
imp 4960 89
imp 457 3987
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4961 4970
imp 4971 89
imp 4972 89
imp 4946 4973
imp 4974 89
imp 4975 89
imp 851 4976
imp 4977 89
imp 4978 89
imp 4940 4979
imp 4980 89
= 7 886
imp 4982 89
all 4983
imp 4984 89
imp 4985 1055
imp 2667 4986
imp 4981 4987
imp 1684 4988
all 4989
all 4990
all 4991
all 4992
all 4993
imp 740 4096
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 885 4150
imp 870 5003
imp 855 5004
all 5005
all 5006
all 5007
imp 457 4175
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 949 5017
imp 5018 89
imp 5019 89
imp 5008 5020
imp 5021 89
imp 5022 89
imp 851 5023
imp 5024 89
imp 5025 89
imp 5002 5026
imp 5027 89
= 7 1386
imp 5029 89
all 5030
imp 5031 89
imp 5032 1055
imp 977 5033
imp 5028 5034
imp 1684 5035
all 5036
all 5037
all 5038
all 5039
all 5040
all 5041
imp 785 4262
all 5043
all 5044
imp 5045 89
imp 740 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 971
imp 5055 89
imp 5056 1057
imp 1684 5057
all 5058
all 5059
all 5060
all 5061
all 5062
all 5063
all 5064
spec 1693 504 4443
spec 5065 249 5066
spec 5042 464 5067
spec 4994 287 5068
spec 4932 505 5069
spec 4817 318 5070
spec 4713 424 5071
spec 4630 128 5072
spec 4580 113 5073
mp 1684 5074 4443
mp 2590 5075 4443
mp 2598 5076 4443
mp 2607 5077 4443
imp 2331 89
imp 2602 5079
imp 5080 89
imp 2602 89
imp 1891 5082
imp 5083 89
imp 1891 89
imp 1887 5085
imp 5086 89
imp 1887 89
imp 1877 5088
imp 5089 89
= 347 287
imp 5091 89
all 5092
imp 5093 89
imp 1877 89
imp 5094 5095
imp 5096 89
= 347 464
imp 5098 89
all 5099
imp 5100 89
imp 5094 89
imp 5101 5102
imp 5103 89
= 287 424
= 505 128
imp 5106 89
imp 5105 5107
imp 5108 89
imp 1895 3380
all 5110
all 5111
imp 5112 1932
imp 5113 89
imp 5114 89
imp 286 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 1947 3380
all 5124
all 5125
imp 5126 1963
imp 5127 89
imp 5128 89
imp 286 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 2089
imp 5123 5138
all 5139
all 5140
all 5141
all 5142
imp 5143 89
imp 1891 5144
imp 5145 89
imp 5146 89
imp 1887 5147
imp 5148 89
= 1 464
refl 287
law 5151
subst 5150 287 424 4443 5152
subst 2379 424 287 5153 4443
mp 5101 4443 5154
= 1 287
refl 505
law 5157
subst 5156 505 128 4443 5158
subst 2379 128 505 5159 4443
mp 5094 5155 5160
intro 5161
intro 5162
mp 5143 4443 4443
intro 5164
intro 5165
mp 5145 4443 5166
intro 5167
dne 5168
mp 5143 5163 5169
intro 5170
mp 1891 4443 4443
intro 5172
intro 5173
mp 5145 4443 5174
intro 5175
dne 5176
mp 1891 5171 5177
intro 5178
mp 5146 4443 4443
intro 5180
intro 5181
mp 5148 4443 5182
intro 5183
dne 5184
mp 5146 5179 5185
intro 5186
mp 1887 4443 4443
intro 5188
intro 5189
mp 5148 4443 5190
intro 5191
dne 5192
mp 1887 5187 5193
intro 5194
= 3176 886
imp 5196 89
all 5197
imp 5198 89
= 347 249
imp 5200 89
all 5201
imp 5202 89
= 3416 1069
imp 5204 89
all 5205
imp 5206 89
+ 781 1
= 5208 886
imp 5209 89
all 5210
imp 5211 89
= 347 504
imp 5213 89
all 5214
imp 5215 89
= 3416 1386
imp 5217 89
all 5218
imp 5219 89
+ 424 113
* 5221 5221
+ 5222 424
+ 318 5223
* 5224 5224
+ 5225 318
+ 505 5226
* 5227 5227
+ 5228 505
+ 287 5229
* 5230 5230
+ 5231 287
+ 464 5232
* 5233 5233
+ 5234 464
s 5235
+ 5236 1
* 555 5
s 5238
= 5237 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 5235
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 89
imp 4550 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
= 161 554
imp 5262 89
all 5263
imp 5264 89
imp 5265 3620
all 5266
all 5267
* 2603 5
s 5269
= 1916 5270
imp 5271 89
all 5272
imp 5273 89
* 1 5270
+ 5275 318
= 17 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5274 5281
imp 5282 89
imp 5283 89
imp 5268 5284
imp 5285 89
imp 5286 89
imp 286 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 1895 3620
all 5296
all 5297
= 1336 1918
imp 5299 89
all 5300
imp 5301 89
+ 1923 424
= 17 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 5302 5308
imp 5309 89
imp 5310 89
imp 5298 5311
imp 5312 89
imp 5313 89
imp 286 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 1947 1994
all 5323
all 5324
= 317 1015
imp 5326 89
all 5327
imp 5328 89
+ 1020 128
= 17 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
imp 5337 89
imp 5325 5338
imp 5339 89
imp 5340 89
imp 286 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
+ 504 1
= 5350 128
imp 5351 89
all 5352
imp 5353 89
* 504 17
= 129 5355
imp 5356 89
all 5357
imp 5358 89
= 2059 113
imp 5360 89
all 5361
imp 5362 89
* 249 5
= 114 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5363 5369
imp 5370 89
imp 5371 89
imp 5359 5372
imp 5373 89
imp 5374 89
imp 5354 5375
imp 5376 89
imp 2058 5377
imp 5349 5378
imp 5322 5379
imp 5295 5380
all 5381
all 5382
all 5383
all 5384
imp 5385 89
imp 1887 5386
imp 5387 89
imp 5388 89
imp 1877 5389
imp 5390 89
imp 5261 5391
imp 5220 5392
imp 5216 5393
imp 5212 5394
+ 555 1
= 5396 1386
imp 5397 89
all 5398
imp 5399 89
= 347 500
imp 5401 89
all 5402
imp 5403 89
= 5208 2233
imp 5405 89
all 5406
imp 5407 89
= 984 525
imp 5409 89
all 5410
imp 5411 89
+ 531 216
= 530 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5412 5418
imp 5419 89
+ 505 212
* 5421 5421
+ 5422 505
+ 287 5423
* 5424 5424
+ 5425 287
+ 464 5426
* 5427 5427
+ 5428 464
+ 249 5429
* 5430 5430
+ 5431 249
s 5432
+ 5433 1
* 1879 5
s 5435
= 5434 5436
imp 5437 89
all 5438
imp 5439 89
* 1 5436
+ 5441 5432
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5440 5447
imp 5448 89
imp 5449 89
imp 5420 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
= 161 502
imp 5459 89
all 5460
imp 5461 89
imp 5462 3860
all 5463
all 5464
= 1916 4492
imp 5466 89
all 5467
imp 5468 89
+ 4497 318
= 17 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5469 5475
imp 5476 89
imp 5477 89
imp 5465 5478
imp 5479 89
imp 5480 89
imp 286 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5265 3860
all 5490
all 5491
= 1336 5270
imp 5493 89
all 5494
imp 5495 89
+ 5275 424
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
imp 5504 89
imp 5492 5505
imp 5506 89
imp 5507 89
imp 286 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
+ 500 1
= 5517 128
imp 5518 89
all 5519
imp 5520 89
* 500 17
= 129 5522
imp 5523 89
all 5524
imp 5525 89
= 5350 113
imp 5527 89
all 5528
imp 5529 89
* 504 5
= 114 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5530 5536
imp 5537 89
imp 5538 89
imp 5526 5539
imp 5540 89
imp 5541 89
imp 5521 5542
imp 5543 89
imp 2058 5544
imp 2024 5545
imp 5516 5546
imp 5489 5547
all 5548
all 5549
all 5550
all 5551
imp 5552 89
imp 1877 5553
imp 5554 89
imp 5555 89
imp 5094 5556
imp 5557 89
imp 5458 5558
imp 5408 5559
imp 5404 5560
imp 5400 5561
all 5562
+ 1879 1
= 5564 2233
imp 5565 89
all 5566
imp 5567 89
= 347 554
imp 5569 89
all 5570
imp 5571 89
= 5396 2504
imp 5573 89
all 5574
imp 5575 89
* 1069 530
s 5577
= 984 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 216
= 1284 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
+ 464 1002
* 5592 5592
+ 5593 464
+ 249 5594
* 5595 5595
+ 5596 249
+ 504 5597
* 5598 5598
+ 5599 504
s 5600
+ 5601 1
= 5602 1103
imp 5603 89
all 5604
imp 5605 89
+ 1108 5600
= 17 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5614 89
imp 5591 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
= 161 458
imp 5624 89
all 5625
imp 5626 89
imp 5627 4069
all 5628
all 5629
= 1916 5239
imp 5631 89
all 5632
imp 5633 89
+ 5244 318
= 17 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 5642 89
imp 5630 5643
imp 5644 89
imp 5645 89
imp 286 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 1947 4069
all 5655
all 5656
imp 5657 1963
imp 5658 89
imp 5659 89
imp 286 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
+ 554 1
= 5669 128
imp 5670 89
all 5671
imp 5672 89
* 554 17
= 129 5674
imp 5675 89
all 5676
imp 5677 89
= 5517 113
imp 5679 89
all 5680
imp 5681 89
* 500 5
= 114 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 5678 5691
imp 5692 89
imp 5693 89
imp 5673 5694
imp 5695 89
imp 2058 5696
imp 2024 5697
imp 5668 5698
imp 5654 5699
all 5700
all 5701
all 5702
all 5703
imp 5704 89
imp 5094 5705
imp 5706 89
imp 5707 89
imp 5101 5708
imp 5709 89
imp 5623 5710
imp 5576 5711
imp 5572 5712
imp 5568 5713
all 5714
all 5715
+ 459 1
= 5717 2504
imp 5718 89
all 5719
imp 5720 89
= 347 502
imp 5722 89
all 5723
imp 5724 89
= 5564 499
imp 5726 89
all 5727
imp 5728 89
* 886 1284
s 5730
= 984 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 216
= 498 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
+ 504 1005
* 5745 5745
+ 5746 504
+ 500 5747
* 5748 5748
+ 5749 500
s 5750
+ 5751 1
* 1069 5
s 5753
= 5752 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 5750
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5767 89
imp 5744 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 1895 4239
all 5777
all 5778
imp 5779 1932
imp 5780 89
imp 5781 89
imp 286 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 1947 4239
all 5791
all 5792
imp 5793 1963
imp 5794 89
imp 5795 89
imp 286 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
+ 502 1
= 5805 128
imp 5806 89
all 5807
imp 5808 89
* 502 17
= 129 5810
imp 5811 89
all 5812
imp 5813 89
= 5669 113
imp 5815 89
all 5816
imp 5817 89
* 554 5
= 114 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5818 5824
imp 5825 89
imp 5826 89
imp 5814 5827
imp 5828 89
imp 5829 89
imp 5809 5830
imp 5831 89
imp 2058 5832
imp 2024 5833
imp 5804 5834
imp 5790 5835
all 5836
all 5837
all 5838
all 5839
imp 5840 89
imp 5101 5841
imp 5842 89
imp 5843 89
imp 5203 5844
imp 5845 89
imp 5776 5846
imp 5729 5847
imp 5725 5848
imp 5721 5849
all 5850
all 5851
all 5852
+ 1069 1
= 5854 499
imp 5855 89
all 5856
imp 5857 89
= 347 458
imp 5859 89
all 5860
imp 5861 89
= 5717 3002
imp 5863 89
all 5864
imp 5865 89
+ 554 1008
* 5867 5867
+ 5868 554
s 5869
+ 5870 1
= 5871 1550
imp 5872 89
all 5873
imp 5874 89
+ 1555 5869
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5875 5881
imp 5882 89
imp 5883 89
imp 1548 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 1895 4387
all 5893
all 5894
imp 5895 1932
imp 5896 89
imp 5897 89
imp 286 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 1947 4387
all 5907
all 5908
imp 5909 1963
imp 5910 89
imp 5911 89
imp 286 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
+ 458 1
= 5921 128
imp 5922 89
all 5923
imp 5924 89
* 458 17
= 129 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 2082
imp 5931 89
imp 5932 89
imp 5925 5933
imp 5934 89
imp 2058 5935
imp 2024 5936
imp 5920 5937
imp 5906 5938
all 5939
all 5940
all 5941
all 5942
imp 5943 89
imp 1891 5944
imp 5945 89
imp 5946 89
imp 5216 5947
imp 5948 89
imp 5892 5949
imp 5866 5950
imp 5862 5951
imp 5858 5952
all 5953
all 5954
all 5955
all 5956
+ 886 1
= 5958 3002
imp 5959 89
all 5960
imp 5961 89
= 347 1068
imp 5963 89
all 5964
imp 5965 89
= 5854 3226
imp 5967 89
all 5968
imp 5969 89
* 2233 1539
s 5971
= 984 5972
imp 5973 89
all 5974
imp 5975 89
* 1 5972
+ 5977 216
= 1896 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5976 5983
imp 5984 89
* 1386 5
s 5986
= 1013 5987
imp 5988 89
all 5989
imp 5990 89
* 1 5987
+ 5992 1011
= 17 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5991 5998
imp 5999 89
imp 6000 89
imp 5985 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
v n32
* 5 6010
s 6011
+ 6012 1
= 6013 298
imp 6014 89
all 6015
imp 6016 89
+ 303 6011
= 128 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
imp 269 6025
imp 1895 6026
all 6027
all 6028
imp 6029 1932
imp 6030 89
imp 6031 89
imp 286 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 1947 6026
all 6041
all 6042
imp 6043 1963
imp 6044 89
imp 6045 89
imp 286 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 2089
imp 6040 6055
all 6056
all 6057
all 6058
all 6059
imp 6060 89
imp 1891 6061
imp 6062 89
imp 6063 89
imp 1887 6064
imp 6065 89
imp 6009 6066
imp 5970 6067
imp 5966 6068
imp 5962 6069
all 6070
all 6071
all 6072
all 6073
all 6074
+ 1386 1
= 6076 3226
imp 6077 89
all 6078
imp 6079 89
= 1878 3466
imp 6081 89
all 6082
imp 6083 89
* 2504 1896
s 6085
= 984 6086
imp 6087 89
all 6088
imp 6089 89
* 1 6086
+ 6091 216
= 2900 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6090 6097
imp 6098 89
imp 6099 1029
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
v n33
* 5 6108
s 6109
+ 6110 1
= 6111 298
imp 6112 89
all 6113
imp 6114 89
+ 303 6109
= 128 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 269 6123
imp 1895 6124
all 6125
all 6126
imp 6127 1932
imp 6128 89
imp 6129 89
imp 286 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 1947 6124
all 6139
all 6140
imp 6141 1963
imp 6142 89
imp 6143 89
imp 286 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 2089
imp 6138 6153
all 6154
all 6155
all 6156
all 6157
imp 6158 89
imp 1891 6159
imp 6160 89
imp 6161 89
imp 1887 6162
imp 6163 89
imp 6107 6164
imp 6084 6165
imp 1877 6166
imp 6080 6167
all 6168
all 6169
all 6170
all 6171
all 6172
all 6173
= 1869 3466
imp 6175 89
all 6176
imp 6177 89
= 1878 3705
imp 6179 89
all 6180
imp 6181 89
* 250 2900
s 6183
= 984 6184
imp 6185 89
all 6186
imp 6187 89
* 1 6184
+ 6189 216
= 3124 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6188 6195
imp 6196 89
imp 6197 1029
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
v n34
* 5 6206
s 6207
+ 6208 1
= 6209 298
imp 6210 89
all 6211
imp 6212 89
+ 303 6207
= 128 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 269 6221
imp 1895 6222
all 6223
all 6224
imp 6225 1932
imp 6226 89
imp 6227 89
imp 286 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 1947 6222
all 6237
all 6238
imp 6239 1963
imp 6240 89
imp 6241 89
imp 286 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 2089
imp 6236 6251
all 6252
all 6253
all 6254
all 6255
imp 6256 89
imp 1891 6257
imp 6258 89
imp 6259 89
imp 1887 6260
imp 6261 89
imp 6205 6262
imp 6182 6263
imp 1877 6264
imp 6178 6265
all 6266
all 6267
all 6268
all 6269
all 6270
all 6271
all 6272
= 502 230
imp 6274 3887
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
* 51 502
s 6283
= 5396 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 554
= 458 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
* 418 292
s 6298
= 161 6299
imp 6300 89
all 6301
imp 6302 89
* 1 6299
+ 6304 17
= 523 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6303 6310
imp 6311 89
* 440 292
s 6313
= 7 6314
imp 6315 89
all 6316
imp 6317 89
* 1 6314
+ 6319 5
= 523 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6318 6325
imp 6326 89
imp 6327 3962
imp 6312 6328
imp 3906 6329
all 6330
all 6331
all 6332
* 1069 502
s 6334
= 5208 6335
imp 6336 89
all 6337
imp 6338 89
* 1 6335
+ 6340 500
= 458 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
= 554 230
imp 6349 3987
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6348 6358
imp 6359 89
imp 6360 89
imp 6333 6361
imp 6362 89
imp 6363 89
imp 6297 6364
imp 6365 89
imp 6366 89
imp 6282 6367
imp 6368 89
= 458 230
imp 6370 4096
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
* 51 458
s 6379
= 5564 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 502
= 1068 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
* 418 523
s 6394
= 161 6395
imp 6396 89
all 6397
imp 6398 89
* 1 6395
+ 6400 17
= 530 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6399 6406
imp 6407 89
* 440 523
s 6409
= 7 6410
imp 6411 89
all 6412
imp 6413 89
* 1 6410
+ 6415 5
= 530 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6414 6421
imp 6422 89
imp 6423 4150
imp 6408 6424
imp 4108 6425
all 6426
all 6427
all 6428
* 886 458
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 1068 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 248 4175
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6444 6453
imp 6454 89
imp 6455 89
imp 6429 6456
imp 6457 89
imp 6458 89
imp 6393 6459
imp 6460 89
imp 6461 89
imp 6378 6462
imp 6463 89
= 1869 3705
imp 6465 89
all 6466
imp 6467 89
= 1878 3921
imp 6469 89
all 6470
imp 6471 89
* 250 3124
s 6473
= 984 6474
imp 6475 89
all 6476
imp 6477 89
* 1 6474
+ 6479 216
= 3364 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6478 6485
imp 6486 89
imp 6487 1029
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
v n35
* 5 6496
s 6497
+ 6498 1
= 6499 298
imp 6500 89
all 6501
imp 6502 89
+ 303 6497
= 128 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
imp 269 6511
imp 1895 6512
all 6513
all 6514
imp 6515 1932
imp 6516 89
imp 6517 89
imp 286 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 1947 6512
all 6527
all 6528
imp 6529 1963
imp 6530 89
imp 6531 89
imp 286 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 2089
imp 6526 6541
all 6542
all 6543
all 6544
all 6545
imp 6546 89
imp 1891 6547
imp 6548 89
imp 6549 89
imp 1887 6550
imp 6551 89
imp 6495 6552
imp 6472 6553
imp 1877 6554
imp 6468 6555
all 6556
all 6557
all 6558
all 6559
all 6560
all 6561
all 6562
all 6563
imp 4199 6564
imp 6464 6565
imp 2122 6566
imp 1770 4266
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
* 51 1068
s 6576
= 161 6577
imp 6578 89
all 6579
imp 6580 89
* 1 6577
+ 6582 17
= 292 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6581 6588
imp 6589 89
= 419 498
imp 6591 89
all 6592
imp 6593 89
* 418 530
s 6595
= 161 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 17
= 1284 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
* 440 530
s 6610
= 7 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 5
= 1284 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 4316
imp 6609 6625
imp 6594 6626
all 6627
all 6628
all 6629
* 1386 1068
s 6631
= 7 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 5
= 292 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
imp 248 4326
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6645 6654
imp 6655 89
imp 6656 89
imp 6630 6657
imp 6658 89
imp 6659 89
imp 6590 6660
imp 6661 89
imp 6662 89
imp 6575 6663
imp 6664 89
= 1869 3921
imp 6666 89
all 6667
imp 6668 89
= 1878 4109
imp 6670 89
all 6671
imp 6672 89
* 250 3364
s 6674
= 984 6675
imp 6676 89
all 6677
imp 6678 89
* 1 6675
+ 6680 216
= 3604 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6679 6686
imp 6687 89
imp 6688 1029
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
v n36
* 5 6697
s 6698
+ 6699 1
= 6700 298
imp 6701 89
all 6702
imp 6703 89
+ 303 6698
= 128 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6704 6710
imp 6711 89
imp 269 6712
imp 1895 6713
all 6714
all 6715
imp 6716 1932
imp 6717 89
imp 6718 89
imp 286 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 1947 6713
all 6728
all 6729
imp 6730 1963
imp 6731 89
imp 6732 89
imp 286 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 2089
imp 6727 6742
all 6743
all 6744
all 6745
all 6746
imp 6747 89
imp 1891 6748
imp 6749 89
imp 6750 89
imp 1887 6751
imp 6752 89
imp 6696 6753
imp 6673 6754
imp 1877 6755
imp 6669 6756
all 6757
all 6758
all 6759
all 6760
all 6761
all 6762
all 6763
all 6764
imp 4350 6765
imp 6665 6766
imp 2122 6767
all 6768
imp 3470 4410
all 6770
all 6771
imp 6772 89
imp 1770 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
= 523 1786
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 1784 6786
imp 6787 89
= 419 1539
imp 6789 89
all 6790
imp 6791 89
= 498 1801
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 1799 6797
imp 6798 89
= 498 1816
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 1814 6804
imp 6805 89
s 4053
= 161 6807
imp 6808 89
all 6809
imp 6810 89
= 483 4053
imp 6812 89
all 6813
imp 6814 89
imp 6815 492
imp 6816 89
imp 6817 89
imp 482 6818
imp 6819 89
imp 6820 640
imp 6820 89
imp 6822 691
imp 6823 89
imp 6821 6824
imp 6825 89
imp 269 6826
imp 6811 6827
all 6828
all 6829
imp 6830 89
imp 457 6831
imp 6832 89
imp 6833 89
imp 456 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6806 6848
imp 6799 6849
imp 6792 6850
all 6851
all 6852
all 6853
* 2233 113
s 6855
= 7 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 5
= 523 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 3470 741
all 6870
all 6871
imp 6872 89
imp 248 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6869 6882
imp 6883 89
imp 6884 89
imp 6854 6885
imp 6886 89
imp 6887 89
imp 6788 6888
imp 6889 89
imp 6890 89
imp 6781 6891
imp 6892 89
= 1869 4109
imp 6894 89
all 6895
imp 6896 89
= 1878 4275
imp 6898 89
all 6899
imp 6900 89
= 3844 992
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 990 6906
imp 6907 89
imp 6908 1029
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
v n37
* 5 6917
s 6918
+ 6919 1
= 6920 298
imp 6921 89
all 6922
imp 6923 89
+ 303 6918
= 128 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 269 6932
imp 1895 6933
all 6934
all 6935
imp 6936 1932
imp 6937 89
imp 6938 89
imp 286 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 1947 6933
all 6948
all 6949
imp 6950 1963
imp 6951 89
imp 6952 89
imp 286 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 2089
imp 6947 6962
all 6963
all 6964
all 6965
all 6966
imp 6967 89
imp 1891 6968
imp 6969 89
imp 6970 89
imp 1887 6971
imp 6972 89
imp 6916 6973
imp 6901 6974
imp 1877 6975
imp 6897 6976
all 6977
all 6978
all 6979
all 6980
all 6981
all 6982
all 6983
all 6984
imp 4428 6985
imp 6893 6986
imp 2122 6987
all 6988
all 6989
imp 291 6026
all 6991
all 6992
imp 6993 335
imp 6994 89
imp 6995 89
imp 286 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 381
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 269 7012
imp 3709 7013
all 7014
all 7015
imp 7016 89
imp 1770 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
= 419 1896
imp 7026 89
all 7027
imp 7028 89
s 4223
= 161 7030
imp 7031 89
all 7032
imp 7033 89
= 483 4223
imp 7035 89
all 7036
imp 7037 89
imp 7038 492
imp 7039 89
imp 7040 89
imp 482 7041
imp 7042 89
imp 7043 640
imp 7043 89
imp 7045 691
imp 7046 89
imp 7044 7047
imp 7048 89
imp 269 7049
imp 7034 7050
all 7051
all 7052
imp 7053 89
imp 457 7054
imp 7055 89
imp 7056 89
imp 456 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 1823 7071
imp 1808 7072
imp 7029 7073
all 7074
all 7075
all 7076
* 2504 113
s 7078
= 7 7079
imp 7080 89
all 7081
imp 7082 89
* 1 7079
+ 7084 5
= 128 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7083 7090
imp 7091 89
imp 3709 741
all 7093
all 7094
imp 7095 89
imp 248 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7092 7105
imp 7106 89
imp 7107 89
imp 7077 7108
imp 7109 89
imp 7110 89
imp 1793 7111
imp 7112 89
imp 7113 89
imp 7025 7114
imp 7115 89
= 271 1539
imp 7117 89
all 7118
imp 7119 89
= 1869 4275
imp 7121 89
all 7122
imp 7123 89
= 1878 6807
imp 7125 89
all 7126
imp 7127 89
v n38
* 5 7129
s 7130
+ 7131 1
= 7132 298
imp 7133 89
all 7134
imp 7135 89
+ 303 7130
= 128 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7136 7142
imp 7143 89
imp 269 7144
imp 1895 7145
all 7146
all 7147
imp 7148 1932
imp 7149 89
imp 7150 89
imp 286 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 1947 7145
all 7160
all 7161
imp 7162 1963
imp 7163 89
imp 7164 89
imp 286 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 2089
imp 7159 7174
all 7175
all 7176
all 7177
all 7178
imp 7179 89
imp 1891 7180
imp 7181 89
imp 7182 89
imp 1887 7183
imp 7184 89
imp 1037 7185
imp 7128 7186
imp 1877 7187
imp 7124 7188
all 7189
all 7190
all 7191
all 7192
all 7193
all 7194
all 7195
all 7196
imp 7120 7197
imp 7116 7198
imp 2122 7199
all 7200
all 7201
all 7202
imp 291 6124
all 7204
all 7205
imp 7206 335
imp 7207 89
imp 7208 89
imp 286 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 381
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 269 7225
imp 3925 7226
all 7227
all 7228
imp 7229 89
imp 1770 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
s 4371
= 161 7239
imp 7240 89
all 7241
imp 7242 89
= 483 4371
imp 7244 89
all 7245
imp 7246 89
imp 7247 492
imp 7248 89
imp 7249 89
imp 482 7250
imp 7251 89
imp 7252 640
imp 7252 89
imp 7254 691
imp 7255 89
imp 7253 7256
imp 7257 89
imp 269 7258
imp 7243 7259
all 7260
all 7261
imp 7262 89
imp 457 7263
imp 7264 89
imp 7265 89
imp 456 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 1823 7280
imp 1808 7281
imp 423 7282
all 7283
all 7284
all 7285
imp 3925 741
all 7287
all 7288
imp 7289 89
imp 248 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 1844 7299
imp 7300 89
imp 7301 89
imp 7286 7302
imp 7303 89
imp 7304 89
imp 1793 7305
imp 7306 89
imp 7307 89
imp 7238 7308
imp 7309 89
= 271 1896
imp 7311 89
all 7312
imp 7313 89
= 1878 7030
imp 7315 89
all 7316
imp 7317 89
v n39
* 5 7319
s 7320
+ 7321 1
= 7322 298
imp 7323 89
all 7324
imp 7325 89
+ 303 7320
= 128 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 269 7334
imp 1895 7335
all 7336
all 7337
imp 7338 1932
imp 7339 89
imp 7340 89
imp 286 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 1947 7335
all 7350
all 7351
imp 7352 1963
imp 7353 89
imp 7354 89
imp 286 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 2089
imp 7349 7364
all 7365
all 7366
all 7367
all 7368
imp 7369 89
imp 1891 7370
imp 7371 89
imp 7372 89
imp 1887 7373
imp 7374 89
imp 1037 7375
imp 7318 7376
imp 1877 7377
imp 1873 7378
all 7379
all 7380
all 7381
all 7382
all 7383
all 7384
all 7385
all 7386
imp 7314 7387
imp 7310 7388
imp 2122 7389
all 7390
all 7391
all 7392
all 7393
imp 291 6222
all 7395
all 7396
imp 7397 335
imp 7398 89
imp 7399 89
imp 286 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 381
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 269 7416
imp 254 7417
all 7418
all 7419
imp 7420 89
imp 1770 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 1862
imp 7430 89
= 271 2900
imp 7432 89
all 7433
imp 7434 89
v n40
* 5 7436
s 7437
+ 7438 1
= 7439 298
imp 7440 89
all 7441
imp 7442 89
+ 303 7437
= 128 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 269 7451
imp 1895 7452
all 7453
all 7454
imp 7455 1932
imp 7456 89
imp 7457 89
imp 286 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 1947 7452
all 7467
all 7468
imp 7469 1963
imp 7470 89
imp 7471 89
imp 286 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 2089
imp 7466 7481
all 7482
all 7483
all 7484
all 7485
imp 7486 89
imp 1891 7487
imp 7488 89
imp 7489 89
imp 1887 7490
imp 7491 89
imp 1037 7492
imp 1883 7493
imp 1877 7494
imp 1873 7495
all 7496
all 7497
all 7498
all 7499
all 7500
all 7501
all 7502
all 7503
imp 7435 7504
imp 7431 7505
imp 2122 7506
all 7507
all 7508
all 7509
all 7510
all 7511
spec 2129 292 4443
spec 7512 1068 7513
spec 7394 458 7514
spec 7203 502 7515
spec 6990 554 7516
spec 6769 500 7517
spec 6567 504 7518
mp 2122 7519 4443
mp 6369 7520 4443
mp 4011 7521 4443
spec 6273 249 7522
spec 6174 464 7523
spec 6075 424 7524
spec 5957 128 7525
spec 5853 113 7526
spec 5716 17 7527
spec 5563 5 7528
spec 5395 1 7529
mp 5207 7530 4443
mp 5203 7531 4443
mp 5199 7532 4443
mp 4514 7533 4443
mp 5149 5195 7534
intro 7535
mp 5106 4443 4443
intro 7537
intro 7538
mp 5108 4443 7539
intro 7540
dne 7541
mp 5106 7536 7542
intro 7543
mp 5105 4443 4443
intro 7545
intro 7546
mp 5108 4443 7547
intro 7548
dne 7549
mp 5105 7544 7550
intro 7551
+ 505 318
* 7553 7553
+ 7554 505
= 7555 666
imp 7556 89
imp 5105 7557
imp 7558 89
= 318 663
imp 7560 89
imp 5106 7561
imp 7562 89
mp 5106 7545 4443
intro 7564
intro 7565
mp 7560 4443 4443
intro 7567
intro 7568
mp 7562 4443 7569
intro 7570
dne 7571
mp 7560 7566 7572
intro 7573
mp 7562 4443 7539
intro 7575
dne 7576
mp 5106 7574 7577
intro 7578
+ 424 1
* 7580 7580
+ 7581 424
= 508 7582
= 505 1
imp 7584 89
imp 5105 7585
imp 7586 89
imp 7583 7587
+ 464 287
* 7589 7589
+ 7590 464
= 7591 230
= 464 5
= 287 1
imp 7594 89
imp 7593 7595
imp 7596 89
imp 7592 7597
all 7598
+ 249 17
* 7600 7600
+ 7601 249
= 7602 230
= 249 5
imp 7604 240
imp 7605 89
imp 7603 7606
all 7607
all 7608
spec 246 505 4443
spec 7609 318 7610
spec 7599 128 7611
spec 7588 663 7612
mp 7556 7613 4443
mp 7563 7579 7614
intro 7615
mp 7556 4443 4443
intro 7617
intro 7618
mp 7558 4443 7619
intro 7620
dne 7621
mp 7556 7616 7622
intro 7623
mp 7558 4443 7547
intro 7625
dne 7626
mp 5105 7624 7627
intro 7628
+ 287 7555
* 7630 7630
+ 7631 287
= 7632 669
+ 318 1
* 7634 7634
+ 7635 318
= 511 7636
= 464 318
= 508 1
imp 7639 89
imp 7638 7640
imp 7641 89
imp 7637 7642
+ 249 7591
* 7644 7644
+ 7645 249
= 7646 230
= 7591 1
imp 7648 89
imp 7604 7649
imp 7650 89
imp 7647 7651
all 7652
+ 504 17
* 7654 7654
+ 7655 504
= 7656 230
= 504 5
imp 7658 240
imp 7659 89
imp 7657 7660
all 7661
all 7662
spec 246 287 4443
spec 7663 7555 7664
spec 7653 424 7665
spec 7643 666 7666
s 1090
+ 7668 1
= 7669 4492
imp 7670 89
all 7671
imp 7672 89
+ 4497 1090
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7681 89
imp 4490 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
+ 504 249
* 7691 7691
+ 7692 504
+ 500 7693
* 7694 7694
+ 7695 500
s 7696
+ 7697 1
= 7698 5239
imp 7699 89
all 7700
imp 7701 89
+ 5244 7696
= 17 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 7710 89
imp 4550 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
= 419 5239
imp 7720 89
all 7721
imp 7722 89
+ 5244 113
= 17 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7723 7729
imp 7730 89
imp 7731 89
imp 4550 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
= 511 1
imp 7740 7741
imp 7719 7742
imp 1762 7743
= 317 5436
imp 7745 89
all 7746
imp 7747 89
+ 5441 128
= 17 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7748 7754
imp 7755 89
imp 7756 89
imp 5420 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
= 419 5436
imp 7766 89
all 7767
imp 7768 89
+ 5441 113
= 17 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7769 7775
imp 7776 89
imp 7777 89
imp 5420 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 105
imp 7765 7787
imp 1762 7788
all 7789
imp 5591 1725
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 5591 1746
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 105
imp 7798 7807
imp 1762 7808
all 7809
all 7810
* 319 1284
s 7812
= 984 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 216
= 498 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
imp 7826 1725
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7826 1746
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 105
imp 7834 7843
imp 1762 7844
all 7845
all 7846
all 7847
= 1539 1702
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 1700 7853
imp 7854 89
imp 7855 1725
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7855 1746
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 105
imp 7863 7872
imp 1762 7873
all 7874
all 7875
all 7876
all 7877
spec 1768 502 4443
spec 7878 554 7879
spec 7848 249 7880
spec 7811 464 7881
spec 7790 7632 7882
spec 7744 669 7883
mp 1762 7884 4443
mp 7690 7885 4443
mp 4514 7886 4443
mp 7633 7667 7887
mp 7559 7629 7888
mp 5109 7552 7889
mp 5104 4443 7890
intro 7891
gen 7892
mp 4516 4443 7893
intro 7894
dne 7895
mp 5097 4443 7896
intro 7897
gen 7898
mp 4519 4443 7899
intro 7900
dne 7901
mp 5090 4443 7902
intro 7903
gen 7904
mp 4522 4443 7905
intro 7906
dne 7907
mp 5087 4443 7908
intro 7909
gen 7910
mp 4525 4443 7911
intro 7912
dne 7913
mp 5084 4443 7914
intro 7915
gen 7916
mp 4528 4443 7917
intro 7918
dne 7919
mp 5081 4443 7920
intro 7921
gen 7922
mp 4531 5078 7923
intro 7924
dne 7925
mp 4475 4443 7926
intro 7927
gen 7928
mp 2375 4443 7929
intro 7930
dne 7931
intro 7932
intro 7933
intro 7934
intro 7935
intro 7936
intro 7937
intro 7938
intro 7939
intro 7940
gen 7941
gen 7942
gen 7943
gen 7944
gen 7945
gen 7946
gen 7947
gen 7948
gen 7949
gen 7950
gen 7951
mp 2402 4472 7952
intro 7953
= 161 2603
imp 7955 89
all 7956
imp 7957 89
* 5 523
s 7959
+ 7960 1
= 7961 298
imp 7962 89
all 7963
imp 7964 89
+ 303 7959
= 128 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7965 7971
imp 7972 89
imp 269 7973
imp 291 7974
all 7975
all 7976
imp 7977 335
imp 7978 89
imp 7979 89
imp 286 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 381
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 269 7996
imp 7958 7997
all 7998
all 7999
imp 8000 89
imp 457 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
* 51 128
s 8010
= 419 8011
imp 8012 89
all 8013
imp 8014 89
* 1 8011
+ 8016 113
= 424 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8015 8022
imp 8023 89
= 419 464
imp 8025 89
all 8026
imp 8027 89
* 418 505
s 8029
= 161 8030
imp 8031 89
all 8032
imp 8033 89
* 1 8030
+ 8035 17
= 287 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8034 8041
imp 8042 89
* 440 505
s 8044
= 7 8045
imp 8046 89
all 8047
imp 8048 89
* 1 8045
+ 8050 5
= 287 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8049 8056
imp 8057 89
= 483 1068
imp 8059 89
all 8060
imp 8061 89
imp 8062 492
imp 8063 89
imp 8064 89
imp 482 8065
imp 8066 89
imp 8067 640
imp 8067 89
imp 8069 691
imp 8070 89
imp 8068 8071
imp 8072 89
imp 269 8073
imp 2667 8074
all 8075
all 8076
imp 8077 89
imp 457 8078
imp 8079 89
imp 8080 89
imp 456 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8058 8095
imp 8043 8096
imp 8028 8097
all 8098
all 8099
all 8100
* 319 128
s 8102
= 7 8103
imp 8104 89
all 8105
imp 8106 89
* 1 8103
+ 8108 5
= 424 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8107 8114
imp 8115 89
imp 7958 741
all 8117
all 8118
imp 8119 89
imp 248 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8116 8129
imp 8130 89
imp 8131 89
imp 8101 8132
imp 8133 89
imp 8134 89
imp 8024 8135
imp 8136 89
imp 8137 89
imp 8009 8138
imp 8139 89
= 271 287
imp 8141 89
all 8142
imp 8143 89
= 1869 1879
imp 8145 89
all 8146
imp 8147 89
= 1878 459
imp 8149 89
all 8150
imp 8151 89
* 250 502
s 8153
= 984 8154
imp 8155 89
all 8156
imp 8157 89
* 1 8154
+ 8159 216
= 458 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8158 8165
imp 8166 89
imp 8167 1029
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 1895 2916
all 8176
all 8177
imp 8178 1932
imp 8179 89
imp 8180 89
imp 286 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 1947 2916
all 8190
all 8191
imp 8192 1963
imp 8193 89
imp 8194 89
imp 286 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 2089
imp 8189 8204
all 8205
all 8206
all 8207
all 8208
imp 8209 89
imp 1891 8210
imp 8211 89
imp 8212 89
imp 1887 8213
imp 8214 89
imp 8175 8215
imp 8152 8216
imp 1877 8217
imp 8148 8218
all 8219
all 8220
all 8221
all 8222
all 8223
all 8224
all 8225
all 8226
imp 8144 8227
imp 8140 8228
imp 1770 828
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
= 161 838
imp 8238 89
all 8239
imp 8240 89
+ 843 17
= 318 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
= 7 936
imp 8250 89
all 8251
imp 8252 89
+ 941 5
= 318 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8253 8259
imp 8260 89
imp 248 953
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8261 8270
imp 8271 89
imp 8272 89
imp 933 8273
imp 8274 89
imp 8275 89
imp 8249 8276
imp 8277 89
imp 8278 89
imp 8237 8279
imp 8280 89
= 271 464
imp 8282 89
all 8283
imp 8284 89
= 1869 459
imp 8286 89
all 8287
imp 8288 89
= 1878 1069
imp 8290 89
all 8291
imp 8292 89
* 250 458
s 8294
= 984 8295
imp 8296 89
all 8297
imp 8298 89
* 1 8295
+ 8300 216
= 1068 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8299 8306
imp 8307 89
imp 8308 1029
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 1895 3140
all 8317
all 8318
imp 8319 1932
imp 8320 89
imp 8321 89
imp 286 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 1947 3140
all 8331
all 8332
imp 8333 1963
imp 8334 89
imp 8335 89
imp 286 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 2089
imp 8330 8345
all 8346
all 8347
all 8348
all 8349
imp 8350 89
imp 1891 8351
imp 8352 89
imp 8353 89
imp 1887 8354
imp 8355 89
imp 8316 8356
imp 8293 8357
imp 1877 8358
imp 8289 8359
all 8360
all 8361
all 8362
all 8363
all 8364
all 8365
all 8366
all 8367
imp 8285 8368
imp 8281 8369
all 8370
imp 1770 1327
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
= 505 1786
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 1784 8384
imp 8385 89
= 249 1801
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 1799 8391
imp 8392 89
= 249 1816
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 1814 8398
imp 8399 89
imp 8400 1427
imp 8393 8401
imp 1355 8402
all 8403
all 8404
all 8405
* 978 113
s 8407
= 7 8408
imp 8409 89
all 8410
imp 8411 89
* 1 8408
+ 8413 5
= 505 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8412 8419
imp 8420 89
imp 248 1452
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8421 8430
imp 8431 89
imp 8432 89
imp 8406 8433
imp 8434 89
imp 8435 89
imp 8386 8436
imp 8437 89
imp 8438 89
imp 8379 8439
imp 8440 89
= 271 249
imp 8442 89
all 8443
imp 8444 89
= 1869 1069
imp 8446 89
all 8447
imp 8448 89
= 1878 886
imp 8450 89
all 8451
imp 8452 89
= 292 992
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 990 8458
imp 8459 89
imp 8460 1029
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 5149
imp 8453 8469
imp 1877 8470
imp 8449 8471
all 8472
all 8473
all 8474
all 8475
all 8476
all 8477
all 8478
all 8479
imp 8445 8480
imp 8441 8481
all 8482
all 8483
imp 1770 2178
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 1823 2274
imp 1808 8493
imp 2202 8494
all 8495
all 8496
all 8497
* 465 113
s 8499
= 7 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 5
= 128 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
imp 248 2299
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8513 8522
imp 8523 89
imp 8524 89
imp 8498 8525
imp 8526 89
imp 8527 89
imp 1793 8528
imp 8529 89
imp 8530 89
imp 8492 8531
imp 8532 89
= 1869 886
imp 8534 89
all 8535
imp 8536 89
= 1878 1386
imp 8538 89
all 8539
imp 8540 89
imp 5298 1932
imp 8542 89
imp 8543 89
imp 286 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 1947 3620
all 8553
all 8554
imp 8555 1963
imp 8556 89
imp 8557 89
imp 286 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 2089
imp 8552 8567
all 8568
all 8569
all 8570
all 8571
imp 8572 89
imp 1891 8573
imp 8574 89
imp 8575 89
imp 1887 8576
imp 8577 89
imp 1037 8578
imp 8541 8579
imp 1877 8580
imp 8537 8581
all 8582
all 8583
all 8584
all 8585
all 8586
all 8587
all 8588
all 8589
imp 2323 8590
imp 8533 8591
all 8592
all 8593
all 8594
imp 1770 2446
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 1823 2545
imp 1808 8604
imp 423 8605
all 8606
all 8607
all 8608
imp 248 2570
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 1844 8618
imp 8619 89
imp 8620 89
imp 8609 8621
imp 8622 89
imp 8623 89
imp 1793 8624
imp 8625 89
imp 8626 89
imp 8603 8627
imp 8628 89
= 1878 2233
imp 8630 89
all 8631
imp 8632 89
imp 1895 3860
all 8634
all 8635
imp 8636 1932
imp 8637 89
imp 8638 89
imp 286 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 1947 3860
all 8648
all 8649
imp 8650 1963
imp 8651 89
imp 8652 89
imp 286 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 2089
imp 8647 8662
all 8663
all 8664
all 8665
all 8666
imp 8667 89
imp 1891 8668
imp 8669 89
imp 8670 89
imp 1887 8671
imp 8672 89
imp 1037 8673
imp 8633 8674
imp 1877 8675
imp 1873 8676
all 8677
all 8678
all 8679
all 8680
all 8681
all 8682
all 8683
all 8684
imp 2594 8685
imp 8629 8686
all 8687
all 8688
all 8689
all 8690
imp 254 2690
all 8692
all 8693
imp 8694 89
imp 1770 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 1862
imp 8704 89
imp 1895 4069
all 8706
all 8707
imp 8708 1932
imp 8709 89
imp 8710 89
imp 286 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 5668 2089
imp 8719 8720
all 8721
all 8722
all 8723
all 8724
imp 8725 89
imp 1891 8726
imp 8727 89
imp 8728 89
imp 1887 8729
imp 8730 89
imp 1037 8731
imp 1883 8732
imp 1877 8733
imp 1873 8734
all 8735
all 8736
all 8737
all 8738
all 8739
all 8740
all 8741
all 8742
imp 2841 8743
imp 8705 8744
all 8745
all 8746
all 8747
all 8748
all 8749
spec 2121 318 4443
spec 8750 424 8751
spec 8691 128 8752
spec 8595 113 8753
spec 8484 17 8754
spec 8371 5 8755
spec 8229 1 8756
intro 8757
gen 8758
gen 8759
gen 8760
gen 8761
gen 8762
gen 8763
gen 8764
mp 2130 7954 8765
intro 8766
* 934 287
s 8768
= 984 8769
imp 8770 89
all 8771
imp 8772 89
* 1 8769
+ 8774 216
= 464 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8773 8780
imp 8781 89
= 1336 321
imp 8783 89
all 8784
imp 8785 89
+ 326 424
= 17 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8786 8792
imp 8793 89
imp 8794 89
imp 8782 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
= 419 321
imp 8804 89
all 8805
imp 8806 89
+ 326 113
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8807 8813
imp 8814 89
imp 8815 89
imp 8782 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 239
imp 8803 8825
* 978 464
s 8827
= 984 8828
imp 8829 89
all 8830
imp 8831 89
* 1 8828
+ 8833 216
= 249 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8832 8839
imp 8840 89
= 317 2033
imp 8842 89
all 8843
imp 8844 89
+ 2038 128
= 17 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 8853 89
imp 8841 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8841 2047
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 105
imp 8862 8871
all 8872
* 465 249
s 8874
= 984 8875
imp 8876 89
all 8877
imp 8878 89
* 1 8875
+ 8880 216
= 504 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8879 8886
imp 8887 89
imp 8888 1725
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8888 1746
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 105
imp 8896 8905
all 8906
all 8907
* 319 504
s 8909
= 984 8910
imp 8911 89
all 8912
imp 8913 89
* 1 8910
+ 8915 216
= 500 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8914 8921
imp 8922 89
imp 8923 1725
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8923 1746
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 105
imp 8931 8940
all 8941
all 8942
all 8943
= 554 1702
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 1700 8949
imp 8950 89
imp 8951 1725
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8951 1746
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 105
imp 8959 8968
all 8969
all 8970
all 8971
all 8972
spec 1761 424 4443
spec 8973 128 8974
spec 8944 113 8975
spec 8908 17 8976
spec 8873 5 8977
spec 8826 1 8978
intro 8979
gen 8980
gen 8981
gen 8982
gen 8983
gen 8984
gen 8985
mp 1769 8767 8986
intro 8987
= 419 978
imp 8989 89
all 8990
imp 8991 89
= 7 465
imp 8993 89
all 8994
imp 8995 89
* 2603 502
s 8997
= 984 8998
imp 8999 89
all 9000
imp 9001 89
* 1 8998
+ 9003 216
= 458 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9002 9009
imp 9010 89
imp 9011 1029
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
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
imp 9034 89
all 9035
imp 9036 89
imp 8996 9037
imp 8992 9038
imp 1472 9039
= 7 250
imp 9041 89
all 9042
imp 9043 89
imp 8316 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9044 9062
imp 1476 9063
imp 2319 9064
all 9065
= 419 2553
imp 9067 89
all 9068
imp 9069 89
+ 2558 113
= 464 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 457 2570
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9078 9087
imp 9088 89
imp 9089 89
imp 2551 9090
imp 9091 89
imp 9092 89
imp 2469 9093
imp 9094 89
imp 9095 89
imp 2454 9096
imp 9097 89
= 7 2603
imp 9099 89
all 9100
imp 9101 89
* 250 1068
s 9103
= 984 9104
imp 9105 89
all 9106
imp 9107 89
* 1 9104
+ 9109 216
= 292 9110
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 9108 9115
imp 9116 89
imp 9117 1029
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9102 9143
imp 254 9144
imp 9098 9145
all 9146
all 9147
imp 740 2694
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
= 317 2704
imp 9157 89
all 9158
imp 9159 89
+ 2709 128
= 249 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9160 9166
imp 9167 89
= 419 2800
imp 9169 89
all 9170
imp 9171 89
+ 2805 113
= 249 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9172 9178
imp 9179 89
imp 457 2817
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9180 9189
imp 9190 89
imp 9191 89
imp 2798 9192
imp 9193 89
imp 9194 89
imp 9168 9195
imp 9196 89
imp 9197 89
imp 9156 9198
imp 9199 89
* 250 292
s 9201
= 984 9202
imp 9203 89
all 9204
imp 9205 89
* 1 9202
+ 9207 216
= 523 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9206 9213
imp 9214 89
imp 9215 1029
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 4535 9241
imp 7958 9242
imp 9200 9243
all 9244
all 9245
all 9246
imp 740 2943
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
= 504 844
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 842 9260
imp 9261 89
= 502 863
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 861 9267
imp 9268 89
= 502 878
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 876 9274
imp 9275 89
imp 9276 3043
imp 9269 9277
imp 2971 9278
all 9279
all 9280
all 9281
* 781 424
s 9283
= 419 9284
imp 9285 89
all 9286
imp 9287 89
* 1 9284
+ 9289 113
= 504 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9288 9295
imp 9296 89
imp 457 3068
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9297 9306
imp 9307 89
imp 9308 89
imp 9282 9309
imp 9310 89
imp 9311 89
imp 9262 9312
imp 9313 89
imp 9314 89
imp 9255 9315
imp 9316 89
= 530 992
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 990 9322
imp 9323 89
imp 9324 1029
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 4584 9350
imp 785 9351
imp 9317 9352
all 9353
all 9354
all 9355
all 9356
imp 740 3167
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 885 3267
imp 870 9366
imp 3195 9367
all 9368
all 9369
all 9370
* 555 424
s 9372
= 419 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 113
= 318 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
imp 9386 4651
imp 9387 89
imp 9388 89
imp 9371 9389
imp 9390 89
imp 9391 89
imp 851 9392
imp 9393 89
imp 9394 89
imp 9365 9395
imp 9396 89
imp 4666 1055
imp 1283 9398
imp 9397 9399
all 9400
all 9401
all 9402
all 9403
all 9404
imp 885 3507
imp 870 9406
imp 855 9407
all 9408
all 9409
all 9410
imp 949 4754
imp 9412 89
imp 9413 89
imp 9411 9414
imp 9415 89
imp 9416 89
imp 851 9417
imp 9418 89
imp 9419 89
imp 4721 9420
imp 9421 89
imp 4769 1055
imp 977 9423
imp 9422 9424
all 9425
all 9426
all 9427
all 9428
all 9429
all 9430
imp 785 3643
all 9432
all 9433
imp 9434 89
imp 740 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 971
imp 9444 89
imp 9445 1057
all 9446
all 9447
all 9448
all 9449
all 9450
all 9451
all 9452
mp 1681 4443 4443
intro 9454
intro 9455
mp 1683 4443 9456
intro 9457
dne 9458
mp 1067 4443 4443
intro 9460
intro 9461
mp 1680 9459 9462
intro 9463
dne 9464
spec 1066 287 9465
spec 9453 505 9466
spec 9431 318 9467
spec 9405 424 9468
spec 9357 128 9469
spec 9247 113 9470
spec 9148 17 9471
spec 9066 5 9472
spec 9040 1 9473
intro 9474
gen 9475
gen 9476
gen 9477
gen 9478
gen 9479
gen 9480
gen 9481
gen 9482
gen 9483
mp 1694 8988 9484
intro 9485
mp 238 4443 4443
= 226 114
+ 1 113
= 9489 13
imp 9490 238
+ 1 128
= 9492 13
= 128 5
imp 9493 9494
all 9495
spec 46 17 4443
spec 9496 1 9497
spec 9491 113 9498
= 204 1
+ 128 5
= 13 9501
= 1 17
= 1 128
refl 113
law 9505
subst 9504 113 5 4443 9506
refl 5
law 9508
subst 9503 5 113 9507 9509
refl 114
law 9511
subst 9502 113 5 9510 9512
subst 9500 8 114 9513 4443
mp 9488 9499 9514
mp 239 9487 9515
intro 9516
intro 9517
+ 227 5
= 228 9519
= 9492 42
= 128 17
imp 9521 9522
+ 1 424
= 9524 13
= 424 5
imp 9525 9526
all 9527
spec 46 113 4443
spec 9528 5 9529
spec 9523 227 9530
= 212 1
* 1 1
+ 9533 17
+ 211 17
= 9534 9535
= 1 18
= 1 204
refl 226
law 9539
subst 9538 226 8 4443 9540
refl 8
law 9542
subst 9537 8 226 9541 9543
refl 9519
law 9545
subst 9536 226 8 9544 9546
subst 9532 230 9519 9547 4443
mp 9520 9531 9548
mp 238 9518 9549
intro 9550
* 25 25
+ 9552 17
= 212 9553
= 204 25
imp 9554 9555
+ 424 128
* 9557 9557
+ 9558 424
= 9559 230
= 9557 8
imp 9560 9561
all 9562
+ 318 17
* 9564 9564
+ 9565 318
= 9566 230
= 9564 8
imp 9567 9568
all 9569
all 9570
spec 236 113 4443
spec 9571 17 9572
spec 9563 5 9573
spec 9556 1 9574
mp 231 9575 4443
mp 232 9551 9576
intro 9577
gen 9578
gen 9579
gen 9580
gen 9581
mp 247 9486 9582
intro 9583
+ 204 1
= 9585 18
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
= 230 228
= 984 212
imp 9592 89
all 9593
imp 9594 89
s 228
+ 9596 1
= 9597 5
imp 9598 89
all 9599
imp 9600 89
= 216 1
imp 9602 89
imp 9601 9603
spec 181 230 4443
spec 9604 228 9605
s 18
+ 9607 1
= 9608 204
imp 9609 89
all 9610
imp 9611 89
s 226
+ 9613 1
+ 424 5
= 9614 9615
imp 9616 89
all 9617
imp 9618 89
* 9615 9615
+ 9620 424
= 9597 9621
imp 9622 89
all 9623
imp 9624 89
imp 9619 9625
s 5221
+ 9627 1
= 9628 18
imp 9629 89
all 9630
imp 9631 89
s 5223
+ 9633 1
= 9634 216
imp 9635 89
all 9636
imp 9637 89
imp 9632 9638
all 9639
all 9640
spec 224 5 4443
spec 9641 1 9642
spec 222 113 9643
spec 9626 17 9644
= 8 226
imp 9646 89
= 19 204
imp 9648 89
all 9649
imp 9650 89
+ 226 1
= 9652 5
imp 9653 89
all 9654
imp 9655 89
= 18 1
imp 9657 89
= 9614 5
imp 9659 89
all 9660
imp 9661 89
imp 9658 9662
imp 9656 9663
spec 202 8 4443
spec 9664 226 9665
+ 9557 1
= 9667 5
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
= 8 9557
imp 9673 89
all 9674
imp 9675 89
imp 9672 9676
spec 198 226 4443
spec 9677 8 9678
mp 9590 9679 4443
mp 9651 9666 9680
subst 9537 8 226 4443 9543
mp 232 4443 9682
intro 9683
mp 9647 9681 9684
mp 9612 9645 9685
mp 9595 9606 9686
= 1 212
refl 228
law 9689
subst 9688 228 230 4443 9690
mp 9591 9687 9691
mp 89 4443 9692
intro 9693
s 9559
+ 9695 1
= 9696 5
imp 9697 89
all 9698
imp 9699 89
imp 9532 89
imp 9700 9701
spec 181 228 4443
spec 9702 230 9703
s 9557
+ 9705 1
= 9706 136
imp 9707 89
all 9708
imp 9709 89
* 136 136
+ 9711 113
= 9696 9712
imp 9713 89
all 9714
imp 9715 89
imp 9710 9716
+ 318 424
s 9718
+ 9719 1
= 9720 18
imp 9721 89
all 9722
imp 9723 89
* 9718 9718
+ 9725 318
s 9726
+ 9727 1
= 9728 216
imp 9729 89
all 9730
imp 9731 89
imp 9724 9732
all 9733
+ 505 113
s 9735
+ 9736 1
= 9737 18
imp 9738 89
all 9739
imp 9740 89
* 9735 9735
+ 9742 505
s 9743
+ 9744 1
= 9745 216
imp 9746 89
all 9747
imp 9748 89
imp 9741 9749
all 9750
all 9751
spec 224 113 4443
spec 9752 17 9753
spec 9734 5 9754
spec 9717 1 9755
imp 232 89
imp 9500 89
= 9706 5
imp 9759 89
all 9760
imp 9761 89
imp 9758 9762
imp 9671 9763
spec 202 226 4443
spec 9764 8 9765
mp 9589 9766 4443
mp 9757 9767 4443
mp 210 9756 9768
mp 220 9704 9769
mp 231 9770 4443
mp 89 4443 9771
intro 9772
mp 9590 9694 9773
intro 9774
dne 9775
intro 9776
dne 9777
intro 9778
gen 9779
gen 9780
gen 9781
gen 9782
mp 237 9584 9783
intro 9784
+ 211 204
s 9786
+ 9787 1
= 9788 216
imp 9789 89
all 9790
imp 9791 89
= 214 9787
imp 9793 89
all 9794
imp 9795 89
+ 9558 9557
s 9797
= 9696 9798
imp 9799 89
all 9800
imp 9801 89
+ 9798 1
= 9803 5
imp 9804 89
all 9805
imp 9806 89
imp 9807 9700
imp 9802 9808
= 9728 17
imp 9810 89
all 9811
imp 9812 89
= 9728 5
imp 9814 89
all 9815
imp 9816 89
imp 109 9817
imp 9813 9818
all 9819
+ 227 226
s 9821
spec 126 9596 4443
spec 9820 9822 9823
spec 9809 230 9824
+ 212 1
= 9826 9786
imp 9827 89
all 9828
imp 9829 89
+ 9559 1
= 9831 5
imp 9832 89
all 9833
imp 9834 89
= 9696 6
imp 9836 89
all 9837
imp 9838 89
imp 9835 9839
spec 167 228 4443
spec 9840 9821 9841
= 129 204
imp 9843 89
all 9844
imp 9845 89
+ 211 1
= 9847 211
imp 9848 89
all 9849
imp 9850 89
+ 9558 1
= 9852 9558
imp 9853 89
all 9854
imp 9855 89
= 7580 5
imp 9857 89
all 9858
imp 9859 89
+ 9558 5
= 9831 9861
imp 9862 89
all 9863
imp 9864 89
imp 9860 9865
imp 9856 9866
+ 9725 1
= 9868 9725
imp 9869 89
all 9870
imp 9871 89
+ 9725 17
+ 9873 1
+ 9725 5
= 9874 9875
imp 9876 89
all 9877
imp 9878 89
imp 109 9879
imp 9872 9880
all 9881
+ 7554 1
= 9883 113
imp 9884 89
all 9885
imp 9886 89
+ 7554 17
+ 9888 1
= 9889 136
imp 9890 89
all 9891
imp 9892 89
imp 109 9893
imp 9887 9894
all 9895
all 9896
spec 145 227 4443
spec 9897 227 9898
spec 9882 113 9899
spec 9867 226 9900
spec 92 227 4443
mp 9851 9901 9902
= 7580 9615
imp 9904 89
all 9905
imp 9906 89
spec 103 113 4443
spec 9907 17 9908
mp 9846 9903 9909
mp 9830 9842 9910
mp 9796 9825 9911
* 205 205
+ 9913 1
= 9914 216
imp 9915 89
all 9916
imp 9917 89
= 9788 9913
imp 9919 89
all 9920
imp 9921 89
* 9705 9705
= 9803 9923
imp 9924 89
all 9925
imp 9926 89
+ 9923 1
= 9928 5
imp 9929 89
all 9930
imp 9931 89
imp 9932 9807
imp 9927 9933
+ 9725 9718
s 9935
+ 9936 1
= 9937 17
imp 9938 89
all 9939
imp 9940 89
= 9937 5
imp 9942 89
all 9943
imp 9944 89
imp 109 9945
imp 9941 9946
all 9947
* 9613 9613
spec 126 9822 4443
spec 9948 9949 9950
spec 9934 230 9951
+ 9822 226
= 9953 9949
spec 9920 226 4443
+ 9787 204
= 9956 1
* 17 17
* 17 113
* 113 113
+ 113 9960
+ 113 9961
+ 9959 9962
+ 9959 9963
+ 9958 9964
+ 17 9965
+ 17 9966
+ 51 9967
= 1 9913
= 9913 1
+ 17 113
+ 51 9971
* 9972 9972
+ 113 128
+ 51 9974
* 9975 9975
= 9976 1
+ 9959 9961
+ 9959 9978
+ 9958 9979
+ 17 9980
+ 9972 9981
* 113 128
* 128 128
+ 128 9984
+ 9983 9985
+ 9983 9986
+ 9960 9987
+ 113 9988
+ 9975 9989
= 9990 1
+ 9971 9981
+ 51 9992
+ 9974 9989
+ 51 9994
= 9995 347
= 9994 1
+ 113 9981
+ 17 9998
+ 128 9989
+ 113 10000
= 10001 114
= 10000 1
+ 113 9980
+ 17 10004
+ 128 9988
+ 113 10006
= 10007 114
= 10006 1
+ 113 9979
+ 9958 10010
+ 128 9987
+ 9960 10012
+ 9960 1
= 10013 10014
= 10012 1
+ 113 9978
+ 9959 10017
+ 128 9986
+ 9983 10019
+ 9983 1
= 10020 10021
+ 128 10021
+ 9983 129
= 10023 10024
+ 424 8
+ 5 7580
= 10026 10027
all 10028
spec 34 113 4443
spec 10029 9959 10030
spec 10025 9961 10031
refl 10018
law 10033
subst 10022 10017 9963 10032 10034
spec 10025 9978 10031
subst 10016 10018 9964 10035 10036
refl 10011
law 10038
subst 10015 10010 9964 10037 10039
+ 128 10014
+ 9960 129
= 10041 10042
spec 10029 9958 10030
spec 10043 9979 10044
subst 10009 10011 9965 10040 10045
refl 10005
law 10047
subst 10008 10004 9965 10046 10048
+ 128 114
+ 113 129
= 10050 10051
spec 10029 17 10030
spec 10052 9980 10053
subst 10003 10005 9966 10049 10054
refl 9999
law 10056
subst 10002 9998 9966 10055 10057
+ 9974 1
= 10059 10051
+ 9501 1
+ 128 8
= 10061 10062
all 10063
spec 23 17 4443
spec 10064 113 10065
spec 10060 9981 10066
subst 9997 9999 9967 10058 10067
refl 9993
law 10069
subst 9996 9992 9967 10068 10070
+ 9975 1
+ 51 10059
= 10072 10073
+ 51 5
+ 10075 1
+ 51 8
= 10076 10077
all 10078
spec 23 51 4443
spec 10079 9971 10080
spec 10074 9981 10081
subst 9991 9993 9968 10071 10082
* 51 9972
* 9971 9972
+ 10084 10085
* 51 9975
* 9974 9975
+ 10087 10088
= 10089 1
+ 9972 10085
+ 9975 10088
= 10092 10072
= 10088 1
+ 9958 9959
+ 17 10095
+ 10096 9978
+ 9960 9983
+ 113 10098
+ 10099 9986
= 10100 1
+ 10095 9978
+ 17 10102
+ 10098 9986
+ 113 10104
= 10105 114
+ 10098 1
+ 9960 10021
= 10107 10108
+ 9984 5
+ 10110 1
+ 9984 8
= 10111 10112
all 10113
spec 23 9958 4443
spec 10114 9959 10115
spec 10109 9978 10116
refl 10103
law 10118
subst 10106 10102 9980 10117 10119
+ 10099 1
+ 113 10107
= 10121 10122
spec 10064 10095 10065
spec 10123 9978 10124
subst 10101 10103 9981 10120 10125
* 17 9972
* 113 9972
+ 10127 10128
* 113 9975
* 128 9975
+ 10130 10131
= 10132 1
+ 10096 10128
+ 10099 10131
= 10135 10121
= 10131 1
+ 9959 9960
+ 113 10138
spec 10025 9960 10031
* 113 51
* 113 9971
+ 10141 10142
* 128 51
* 128 9974
+ 10144 10145
= 10146 1
+ 113 10142
+ 128 10145
= 10149 129
= 10145 1
* 113 17
+ 10152 9960
* 128 113
+ 10154 9984
+ 1 9984
= 10155 10156
* 128 1
* 1 128
= 10158 10159
spec 66 113 4443
spec 10160 17 10161
refl 10153
law 10163
subst 10157 10152 9959 10162 10164
* 128 114
+ 10154 10158
= 10166 10167
* 424 8
* 424 5
* 424 1
+ 10170 10171
= 10169 10172
all 10173
spec 74 113 4443
spec 10174 17 10175
spec 10168 113 10176
subst 10151 10153 10138 10165 10177
refl 10148
law 10179
subst 10150 10142 10138 10178 10180
+ 1 10145
= 10146 10182
spec 53 113 4443
refl 10143
law 10185
subst 10183 10141 113 10184 10186
subst 10147 10148 10139 10181 10187
* 128 347
+ 10144 10158
= 10189 10190
spec 10174 51 10175
spec 10191 9971 10192
subst 10137 10143 10139 10188 10193
subst 10137 10139 9978 10140 10194
refl 10134
law 10196
subst 10136 10128 9978 10195 10197
+ 1 10131
= 10132 10199
= 10130 1
* 17 51
* 17 9971
+ 10202 10203
* 113 9974
+ 10141 10205
= 10206 1
+ 17 10203
+ 113 10205
= 10209 114
* 113 114
* 113 1
+ 9960 10212
= 10211 10213
* 128 8
* 128 5
+ 10216 10158
= 10215 10217
all 10218
spec 74 17 4443
spec 10219 17 10220
spec 10214 113 10221
refl 10208
law 10223
subst 10210 10203 10095 10222 10224
+ 1 10205
= 10206 10226
spec 53 17 4443
refl 10204
law 10229
subst 10227 10202 17 10228 10230
subst 10207 10208 10096 10225 10231
* 113 347
+ 10141 10212
= 10233 10234
spec 10219 51 10220
spec 10235 9971 10236
subst 10201 10204 10096 10232 10237
refl 10129
law 10239
subst 10200 10127 10096 10238 10240
subst 10133 10134 10097 10198 10241
* 9974 1
+ 10212 10158
= 10243 10244
* 9501 1
+ 10158 59
= 10246 10247
all 10248
spec 80 17 4443
spec 10249 113 10250
spec 10245 9972 10251
subst 10094 10129 10097 10242 10252
subst 10094 10097 9981 10126 10253
refl 10091
law 10255
subst 10093 10085 9981 10254 10256
+ 1 10088
= 10089 10258
= 10087 1
* 51 51
* 51 9971
+ 10261 10262
* 51 9974
+ 10261 10264
= 10265 1
+ 51 10262
+ 51 10264
= 10268 347
= 10264 1
+ 403 1779
+ 1779 8010
= 10272 1
+ 17 1779
+ 113 8010
= 10275 114
spec 56 113 4443
refl 10274
law 10278
subst 10276 1779 113 10277 10279
+ 1 8010
= 10272 10281
spec 56 17 4443
refl 10271
law 10284
subst 10282 403 17 10283 10285
subst 10273 10274 9971 10280 10286
* 51 114
+ 1779 55
= 10288 10289
* 51 8
+ 272 55
= 10291 10292
all 10293
spec 74 51 4443
spec 10294 17 10295
spec 10290 113 10296
subst 10270 10271 9971 10287 10297
refl 10267
law 10299
subst 10269 10262 9971 10298 10300
+ 1 10264
= 10265 10302
spec 56 51 4443
refl 10263
law 10305
subst 10303 10261 51 10304 10306
subst 10266 10267 9972 10301 10307
* 51 347
+ 10261 55
= 10309 10310
spec 10294 51 10295
spec 10311 9971 10312
subst 10260 10263 9972 10308 10313
refl 10086
law 10315
subst 10259 10084 9972 10314 10316
subst 10090 10091 9982 10257 10317
* 9975 1
+ 55 10243
= 10319 10320
* 10075 1
+ 55 59
= 10322 10323
all 10324
spec 80 51 4443
spec 10325 9971 10326
spec 10321 9972 10327
subst 9977 10086 9982 10318 10328
subst 9977 9982 9968 10083 10329
* 9972 9613
* 9975 205
= 10332 10319
= 205 1
+ 9971 51
+ 9974 51
= 10336 1
+ 51 113
+ 17 10338
+ 113 347
+ 51 114
= 10340 10341
+ 5 129
= 10062 10343
all 10344
spec 34 17 4443
spec 10345 51 10346
spec 10342 113 10347
+ 113 51
+ 17 10349
+ 128 51
+ 113 10351
= 10352 114
= 129 9492
spec 15 113 4443
spec 10354 51 10355
refl 10350
law 10357
subst 10353 10349 10338 10356 10358
spec 10060 51 10066
subst 10337 10350 10339 10359 10360
subst 10337 10339 9972 10348 10361
s 9971
= 1 10336
+ 9971 0
s 10365
+ 9974 0
s 10367
= 10368 185
add0 9971
law 10370
refl 10366
law 10372
subst 10369 10365 9971 10371 10373
addS 9971 0
law 10375
subst 10337 10366 10363 10374 10376
refl 10335
law 10378
subst 10364 10335 10363 10377 10379
= 205 185
spec 10354 17 10355
refl 9613
law 10383
subst 10381 226 9971 10382 10384
subst 10334 10363 10335 10380 10385
subst 10334 10335 9972 10362 10386
refl 10331
law 10388
subst 10333 9613 9972 10387 10389
* 1 205
= 9913 10391
refl 9949
law 10393
subst 10392 9613 9972 10387 10394
subst 9970 10331 9973 10390 10395
subst 9970 9973 9968 10330 10396
subst 9969 9949 9968 10397 10394
+ 51 9981
+ 10399 9971
+ 51 9989
+ 10401 9974
= 10402 1
+ 9981 9971
+ 51 10404
+ 9989 9974
+ 51 10406
= 10407 347
= 10406 1
+ 9980 9971
+ 17 10410
+ 9988 9974
+ 113 10412
= 10413 114
= 10412 1
+ 17 9964
+ 9958 10416
+ 9960 114
+ 113 10014
= 10418 10419
+ 9984 1
+ 5 10421
= 10112 10422
all 10423
spec 34 9958 4443
spec 10424 17 10425
spec 10420 9964 10426
+ 9979 9971
+ 9958 10428
+ 9987 9974
+ 9960 10430
= 10431 10014
= 10430 1
+ 17 9963
+ 9959 10434
+ 9983 114
+ 113 10021
= 10436 10437
* 128 424
+ 10439 8
+ 10439 1
+ 5 10441
= 10440 10442
all 10443
spec 34 9959 4443
spec 10444 17 10445
spec 10438 9963 10446
+ 9978 9971
+ 9959 10448
+ 9986 9974
+ 9983 10450
= 10451 10021
= 10450 1
+ 17 9962
+ 9959 10454
spec 10438 9962 10446
+ 9961 9971
+ 9959 10457
+ 9985 9974
+ 9983 10459
= 10460 10021
= 10459 1
+ 17 9961
+ 113 10463
spec 10052 9961 10053
+ 9960 9971
+ 113 10466
+ 9984 9974
+ 128 10468
= 10469 129
= 10468 1
+ 9960 113
+ 17 10472
+ 9984 128
+ 113 10474
= 10475 114
= 10421 10156
spec 15 9960 4443
spec 10477 113 10478
refl 10473
law 10480
subst 10476 10472 9961 10479 10481
+ 9984 114
+ 113 10421
= 10483 10484
* 424 424
+ 10486 8
+ 10486 1
+ 5 10488
= 10487 10489
all 10490
spec 34 9960 4443
spec 10491 17 10492
spec 10485 113 10493
subst 10471 10473 10463 10482 10494
refl 10467
law 10496
subst 10470 10466 10463 10495 10497
+ 9985 1
+ 128 10421
= 10499 10500
+ 9615 1
= 10502 10026
all 10503
spec 23 113 4443
spec 10504 9960 10505
spec 10501 9971 10506
subst 10462 10467 10464 10498 10507
subst 10462 10464 10454 10465 10508
refl 10458
law 10510
subst 10461 10457 10454 10509 10511
+ 9986 1
+ 9983 10499
= 10513 10514
+ 10439 5
+ 10516 1
= 10517 10440
all 10518
spec 23 9959 4443
spec 10519 9961 10520
spec 10515 9971 10521
subst 10453 10458 10455 10512 10522
subst 10453 10455 10434 10456 10523
refl 10449
law 10525
subst 10452 10448 10434 10524 10526
+ 9987 1
+ 9983 10513
= 10528 10529
spec 10519 9978 10520
spec 10530 9971 10531
subst 10433 10449 10435 10527 10532
subst 10433 10435 10416 10447 10533
refl 10429
law 10535
subst 10432 10428 10416 10534 10536
+ 9988 1
+ 9960 10528
= 10538 10539
spec 10114 9979 10115
spec 10540 9971 10541
subst 10415 10429 10417 10537 10542
subst 10415 10417 9966 10427 10543
refl 10411
law 10545
subst 10414 10410 9966 10544 10546
+ 9989 1
+ 113 10538
= 10548 10549
spec 10064 9980 10065
spec 10550 9971 10551
subst 10409 10411 9967 10547 10552
refl 10405
law 10554
subst 10408 10404 9967 10553 10555
+ 10401 1
+ 51 10548
= 10557 10558
spec 10079 9981 10080
spec 10559 9971 10560
subst 10403 10405 9968 10556 10561
+ 10399 226
+ 10401 204
= 10564 10557
refl 10563
law 10566
subst 10565 226 9971 10382 10567
+ 1 204
= 9956 10569
= 9787 1
+ 9981 51
+ 9989 51
= 10573 1
+ 51 9980
+ 17 10575
spec 10342 9980 10347
+ 9980 51
+ 17 10578
+ 9988 51
+ 113 10580
= 10581 114
= 10580 1
+ 51 9979
+ 9958 10584
+ 9960 347
+ 51 10014
= 10586 10587
spec 10424 51 10425
spec 10588 9979 10589
+ 9979 51
+ 9958 10591
+ 9987 51
+ 9960 10593
= 10594 10014
= 10593 1
+ 51 9978
+ 9959 10597
+ 9983 347
+ 51 10021
= 10599 10600
spec 10444 51 10445
spec 10601 9978 10602
+ 9978 51
+ 9959 10604
+ 9986 51
+ 9983 10606
= 10607 10021
= 10606 1
+ 51 9961
+ 9959 10610
spec 10601 9961 10602
+ 9961 51
+ 9959 10613
+ 9985 51
+ 9983 10615
= 10616 10021
= 10615 1
+ 51 9960
+ 113 10619
+ 128 347
+ 51 129
= 10621 10622
spec 10029 51 10030
spec 10623 9960 10624
+ 9960 51
+ 113 10626
+ 9984 51
+ 128 10628
= 10629 129
spec 10477 51 10478
refl 10627
law 10632
subst 10630 10626 10619 10631 10633
spec 10501 51 10506
subst 10618 10627 10620 10634 10635
subst 10618 10620 10610 10625 10636
refl 10614
law 10638
subst 10617 10613 10610 10637 10639
spec 10515 51 10521
subst 10609 10614 10611 10640 10641
subst 10609 10611 10597 10612 10642
refl 10605
law 10644
subst 10608 10604 10597 10643 10645
spec 10530 51 10531
subst 10596 10605 10598 10646 10647
subst 10596 10598 10584 10603 10648
refl 10592
law 10650
subst 10595 10591 10584 10649 10651
spec 10540 51 10541
subst 10583 10592 10585 10652 10653
subst 10583 10585 10575 10590 10654
refl 10579
law 10656
subst 10582 10578 10575 10655 10657
spec 10550 51 10551
subst 10574 10579 10576 10658 10659
subst 10574 10576 10399 10577 10660
s 9981
= 1 10573
+ 9981 0
s 10664
+ 9989 0
s 10666
= 10667 185
add0 9981
law 10669
refl 10665
law 10671
subst 10668 10664 9981 10670 10672
addS 9981 0
law 10674
subst 10574 10665 10662 10673 10675
refl 10572
law 10677
subst 10663 10572 10662 10676 10678
= 9787 185
= 9786 1
+ 9959 10138
+ 9958 10682
+ 10683 9971
+ 9983 9984
+ 9983 10685
+ 9960 10686
+ 10687 9974
= 10688 1
+ 17 9979
+ 9958 10690
spec 10420 9979 10426
+ 10682 9971
+ 9958 10693
+ 10686 9974
+ 9960 10695
= 10696 10014
= 10695 1
+ 17 9978
+ 9959 10699
spec 10438 9978 10446
+ 10138 9971
+ 9959 10702
+ 10685 9974
+ 9983 10704
= 10705 10021
= 10704 1
+ 9959 10463
spec 10438 9961 10446
+ 9959 10466
+ 9983 10468
= 10711 10021
refl 10710
law 10713
subst 10712 10466 10463 10495 10714
+ 10685 1
+ 9983 10421
= 10716 10717
spec 10519 9960 10520
spec 10718 9971 10719
subst 10707 10710 10708 10715 10720
subst 10707 10708 10699 10709 10721
refl 10703
law 10723
subst 10706 10702 10699 10722 10724
+ 10686 1
+ 9983 10716
= 10726 10727
spec 10519 10138 10520
spec 10728 9971 10729
subst 10698 10703 10700 10725 10730
subst 10698 10700 10690 10701 10731
refl 10694
law 10733
subst 10697 10693 10690 10732 10734
+ 10687 1
+ 9960 10726
= 10736 10737
spec 10114 10682 10115
spec 10738 9971 10739
subst 10689 10694 10691 10735 10740
subst 10689 10691 9981 10692 10741
+ 10683 226
+ 10687 204
= 10744 10736
refl 10743
law 10746
subst 10745 226 9971 10382 10747
= 9786 10569
= 211 1
* 9971 9971
* 9974 9974
= 10752 1
+ 10095 10138
spec 10109 10138 10116
+ 10203 10142
+ 10205 10145
= 10757 1
+ 10095 10142
+ 10098 10145
= 10760 10107
refl 10759
law 10762
subst 10761 10142 10138 10178 10763
= 10757 10182
refl 10756
law 10766
subst 10765 10203 10095 10222 10767
subst 10758 10759 10754 10764 10768
spec 10245 9971 10251
subst 10753 10756 10754 10769 10770
subst 10753 10754 10683 10755 10771
* 9971 226
* 9974 204
= 10774 10243
refl 10773
law 10776
subst 10775 226 9971 10382 10777
* 1 204
= 211 10779
refl 227
law 10781
subst 10780 226 9971 10382 10782
subst 10750 10773 10751 10778 10783
subst 10750 10751 10683 10772 10784
refl 9821
law 10786
subst 10749 227 10683 10785 10787
subst 10681 10743 10684 10748 10788
subst 10681 10684 9981 10742 10789
refl 9822
law 10791
subst 10680 9821 9981 10790 10792
subst 10571 10662 10572 10679 10793
subst 10571 10572 10399 10661 10794
refl 9953
law 10796
subst 10570 9822 10399 10795 10797
subst 9957 10563 10400 10568 10798
subst 9957 10400 9968 10562 10799
subst 9957 9968 9949 10398 10800
mp 9954 9955 10801
intro 10802
mp 9922 9952 10803
+ 215 1
= 10805 216
imp 10806 89
all 10807
imp 10808 89
= 9914 215
imp 10810 89
all 10811
imp 10812 89
= 9928 227
imp 10814 89
all 10815
imp 10816 89
+ 227 1
= 10818 5
imp 10819 89
all 10820
imp 10821 89
imp 10822 9932
imp 10817 10823
* 9719 9719
+ 10825 1
= 10826 17
imp 10827 89
all 10828
imp 10829 89
= 10826 5
imp 10831 89
all 10832
imp 10833 89
imp 109 10834
imp 10830 10835
all 10836
spec 126 9949 4443
spec 10837 229 10838
spec 10824 230 10839
= 9706 226
imp 10841 89
all 10842
imp 10843 89
* 226 5
= 9928 10845
imp 10846 89
all 10847
imp 10848 89
imp 9762 10849
imp 10844 10850
= 9720 204
imp 10852 89
all 10853
imp 10854 89
* 9719 17
+ 10856 1
* 204 5
= 10857 10858
imp 10859 89
all 10860
imp 10861 89
imp 109 10862
imp 10855 10863
all 10864
s 7553
+ 10866 1
= 10867 113
imp 10868 89
all 10869
imp 10870 89
* 10866 17
+ 10872 1
= 10873 149
imp 10874 89
all 10875
imp 10876 89
imp 109 10877
imp 10871 10878
all 10879
all 10880
spec 158 9613 4443
spec 10881 8 10882
spec 10865 9613 10883
spec 10851 8 10884
mp 210 10885 4443
mp 210 10886 4443
mp 10813 10840 10887
= 10818 9519
imp 10889 89
all 10890
imp 10891 89
spec 103 229 4443
spec 10892 5 10893
mp 10809 10888 10894
mp 9918 10804 10895
mp 9792 9912 10896
intro 10897
gen 10898
gen 10899
gen 10900
gen 10901
mp 225 9785 10902
intro 10903
= 419 17
imp 10905 89
all 10906
imp 10907 89
spec 190 1 4443
mp 184 10909 4443
= 317 113
imp 10911 89
all 10912
imp 10913 89
spec 10912 1 4443
+ 316 5
= 10916 1
= 1 113
= 1 134
refl 136
law 10920
subst 10919 136 17 4443 10921
refl 17
law 10923
subst 10918 17 136 10922 10924
= 10916 129
subst 9503 5 185 4443 9509
+ 51 9489
+ 113 185
+ 128 6
= 1 10930
= 10930 1
+ 128 10075
= 10933 1
+ 51 9501
= 10935 347
spec 10354 1 10355
refl 10341
law 10938
subst 10936 114 9489 10937 10939
spec 10623 1 10624
subst 10934 10341 10928 10940 10941
= 10930 129
= 6 1
+ 1 51
spec 15 1 4443
spec 14 51 10946
+ 5 51
= 1 10948
= 10948 1
+ 1 0
s 10951
+ 5 0
s 10953
= 10954 185
add0 1
law 10956
refl 10952
law 10958
subst 10955 10951 1 10957 10959
addS 1 0
law 10961
subst 10950 10952 185 10960 10962
refl 10945
law 10964
subst 10949 10945 185 10963 10965
subst 10944 10945 347 10947 10966
refl 10929
law 10968
subst 10943 185 347 10967 10969
subst 10932 10340 10928 10942 10970
subst 10931 10929 10928 10971 10969
+ 10338 1
+ 51 128
+ 10974 5
= 10975 1
+ 10974 1
= 10977 10622
spec 10079 113 10080
spec 10978 1 10979
subst 10976 10341 10928 10940 10980
= 10916 13
= 316 1
= 1 10351
= 10351 1
+ 113 0
s 10986
+ 128 0
s 10988
= 10989 185
add0 113
law 10991
refl 10987
law 10993
subst 10990 10986 113 10992 10994
addS 113 0
law 10996
subst 10985 10987 418 10995 10997
refl 10349
law 10999
subst 10984 10349 418 10998 11000
subst 10983 10349 10338 10356 11001
refl 419
law 11003
subst 10982 418 10338 11002 11004
subst 10917 10973 10928 10981 11005
subst 10917 10928 10929 10972 11006
subst 10926 185 5 10927 11007
subst 10917 136 17 10925 11008
mp 10905 10915 11009
intro 11010
mp 10914 4443 11011
intro 11012
gen 11013
mp 188 10910 11014
intro 11015
dne 11016
mp 10908 4443 11017
intro 11018
= 113 1
= 113 114
= 1 5
refl 1
law 11023
subst 11022 1 0 4443 11024
= 1 10986
+ 17 0
add0 17
law 11028
refl 11027
law 11030
subst 11026 11027 17 11029 11031
subst 11021 0 1 11025 11032
subst 11020 25 5 4443 11033
mp 37 4443 11034
intro 11035
dne 11036
mp 10908 4443 11037
intro 11038
mp 184 11019 11039
intro 11040
dne 11041
mp 10908 4443 11042
intro 11043
gen 11044
mp 108 4443 11045
intro 11046
dne 11047
intro 11048
intro 11049
gen 11050
gen 11051
mp 203 10904 11052
intro 11053
imp 178 89
= 8 160
imp 11056 89
all 11057
imp 11058 89
imp 11055 11059
all 11060
imp 198 11061
all 11062
imp 97 89
= 8 0
imp 11065 89
all 11066
imp 11067 89
imp 11064 11068
all 11069
ind 198
spec 97 1 4443
mp 97 4443 11072
intro 11073
dne 11074
intro 11075
gen 11076
mp 11070 11071 11077
= 25 418
imp 11079 89
all 11080
imp 11081 89
= 8 316
imp 11083 89
all 11084
imp 11085 89
= 8 113
imp 11087 89
all 11088
imp 11089 89
spec 167 1 4443
spec 166 17 11091
imp 122 89
= 129 5
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
= 8 128
imp 11099 89
all 11100
imp 11101 89
imp 11098 11102
spec 11103 1 4443
= 317 5
imp 11105 89
all 11106
imp 11107 89
= 317 6
imp 11109 89
all 11110
imp 11111 89
imp 11097 11112
spec 167 17 4443
spec 11113 1 11114
mp 122 11115 4443
subst 11108 185 5 10927 11116
mp 10908 4443 11117
intro 11118
mp 11093 11104 11119
mp 11090 11092 11120
subst 11086 185 5 10927 11121
mp 11082 4443 11122
intro 11123
gen 11124
mp 188 10910 11125
intro 11126
dne 11127
mp 11059 4443 11128
intro 11129
= 8 418
imp 11131 89
all 11132
imp 11133 89
spec 97 6 4443
subst 11134 0 1 11025 11135
mp 11059 4443 11136
intro 11137
mp 184 11130 11138
intro 11139
dne 11140
intro 11141
gen 11142
intro 11143
gen 11144
mp 11063 11078 11145
mp 199 11054 11146
intro 11147
= 185 0
imp 11149 89
= 6 185
imp 11151 89
all 11152
imp 11153 89
imp 11150 11154
imp 190 11155
all 11156
= 0 0
imp 11158 89
= 0 185
imp 11160 89
all 11161
imp 11162 89
imp 11159 11163
ind 190
refl 0
law 11166
mp 11158 4443 11167
intro 11168
dne 11169
intro 11170
mp 11164 11165 11171
= 185 185
spec 11152 1 4443
refl 185
law 11175
mp 11173 11174 11176
intro 11177
intro 11178
intro 11179
gen 11180
mp 11157 11172 11181
mp 191 11148 11182
intro 11183
= 161 17
imp 11185 89
all 11186
imp 11187 89
spec 173 5 4443
= 419 5
imp 11190 89
all 11191
imp 11192 89
imp 109 11193
imp 10908 11194
= 317 17
imp 11196 89
all 11197
imp 11198 89
imp 109 11108
imp 11199 11200
all 11201
spec 126 6 4443
spec 11202 1 11203
spec 11195 5 11204
mp 178 11205 4443
spec 111 1 4443
spec 110 5 11207
subst 9503 5 1 4443 9509
mp 11022 11208 11209
mp 196 11206 11210
mp 11188 11189 11211
intro 11212
intro 11213
gen 11214
gen 11215
mp 182 11184 11216
intro 11217
nz 1
law 11219
+ 5 185
= 11221 10953
+ 1 6
= 11223 10951
= 6 0
imp 11224 11225
+ 1 160
= 11227 13
= 160 5
imp 11228 11229
all 11230
spec 46 185 4443
spec 11231 0 11232
spec 11226 5 11233
+ 17 6
= 11235 1
+ 160 5
= 11237 1
= 1 11027
add0 5
law 11240
refl 10953
law 11242
subst 11239 10953 5 11241 11243
subst 11238 5 10953 11244 4443
+ 51 13
= 1 11237
+ 51 17
+ 11248 5
= 11249 1
+ 51 18
= 11251 347
= 25 42
spec 15 5 4443
spec 11253 1 11254
refl 10077
law 11256
subst 11252 8 13 11255 11257
+ 11248 1
+ 51 25
= 11259 11260
spec 10079 5 10080
spec 11261 1 11262
subst 11250 10077 11246 11258 11263
= 11237 13
= 160 1
spec 11253 51 11254
+ 17 51
= 1 11268
= 11268 1
s 11027
= 11271 185
refl 10954
law 11273
subst 11272 10953 5 11241 11274
addS 5 0
law 11276
subst 11270 10954 6 11275 11277
refl 10948
law 11279
subst 11269 10948 6 11278 11280
subst 11266 10948 10075 11267 11281
refl 7
law 11283
subst 11265 6 10075 11282 11284
subst 11238 10076 11246 11264 11285
subst 11247 7 11246 11286 11284
+ 5 347
+ 17 10075
= 11289 1
+ 17 347
= 11291 11260
+ 113 8
+ 5 114
= 11293 11294
all 11295
spec 34 5 4443
spec 11296 51 11297
spec 11292 1 11298
subst 11290 10077 11246 11258 11299
= 11235 25
refl 11221
law 11302
subst 11301 185 347 10967 11303
subst 11236 11288 11246 11300 11304
subst 11236 11246 7 11287 11305
subst 11236 7 10953 11245 11306
mp 11222 11234 11307
mp 11149 11220 11308
mp 89 4443 11309
intro 11310
gen 11311
mp 171 4443 11312
intro 11313
dne 11314
intro 11315
gen 11316
mp 174 11218 11317
intro 11318
= 419 160
imp 11320 89
all 11321
imp 11322 89
spec 11321 1 4443
+ 418 5
= 11325 185
= 1 136
refl 25
law 11328
subst 11327 25 5 4443 11329
subst 9503 5 25 11330 9509
= 11325 1
+ 51 42
s 25
s 136
= 1 11335
= 11335 1
+ 42 51
+ 5 113
+ 11339 51
= 11340 1
+ 1 11248
= 11288 10077
spec 34 1 4443
spec 33 51 11344
spec 11343 17 11345
+ 1 11268
+ 5 10349
= 11348 8
= 114 9489
spec 15 17 4443
spec 11350 51 11351
refl 11347
law 11353
subst 11349 11268 11248 11352 11354
+ 11339 1
= 11356 11294
spec 23 1 4443
spec 22 17 11358
spec 11357 51 11359
subst 11341 11347 11342 11355 11360
subst 11341 11342 11333 11346 11361
s 42
= 1 11340
+ 42 0
s 11365
+ 11339 0
s 11367
= 11368 185
add0 42
law 11370
refl 11366
law 11372
subst 11369 11365 42 11371 11373
addS 42 0
law 11375
subst 11341 11366 11363 11374 11376
refl 11338
law 11378
subst 11364 11338 11363 11377 11379
= 11335 185
spec 11350 1 11351
refl 11334
law 11383
subst 11381 25 42 11382 11384
subst 11337 11363 11338 11380 11385
subst 11337 11338 11333 11362 11386
subst 11336 11334 11333 11387 11384
+ 10338 5
= 11389 1
+ 51 136
= 11391 347
refl 11260
law 11393
subst 11392 25 42 11382 11394
= 10973 10341
spec 10079 17 10080
spec 11396 1 11397
subst 11390 11260 11333 11395 11398
= 11325 13
= 418 1
= 1 10349
= 10349 1
= 10987 185
refl 11271
law 11405
subst 11404 11027 17 11029 11406
addS 17 0
law 11408
subst 11403 11271 160 11407 11409
refl 11268
law 11411
subst 11402 11268 160 11410 11412
subst 11401 11268 11248 11352 11413
refl 161
law 11415
subst 11400 160 11248 11414 11416
subst 11332 11259 11333 11399 11417
subst 11332 11333 11334 11388 11418
subst 11326 25 5 11331 11419
mp 162 11324 11420
intro 11421
mp 11323 4443 11422
intro 11423
gen 11424
mp 108 4443 11425
intro 11426
dne 11427
intro 11428
gen 11429
gen 11430
mp 168 11319 11431
intro 11432
* 424 113
+ 11434 1
= 11435 147
imp 11436 89
all 11437
imp 11438 89
* 318 128
+ 11440 1
= 11441 11434
imp 11442 89
all 11443
imp 11444 89
* 5 113
+ 11446 10158
+ 11434 11447
= 11448 147
spec 11443 11447 4443
* 17 128
+ 11451 64
+ 11440 11452
* 1 113
= 11453 11454
= 1 424
= 1 9564
refl 9615
law 11458
subst 11457 9615 128 4443 11459
refl 128
law 11461
subst 11456 128 9615 11460 11462
* 9564 5
+ 11451 11464
+ 11440 11465
* 9564 1
= 11466 11467
= 1 9501
subst 11469 114 17 4443 9512
subst 10918 17 114 11470 10924
= 11466 1
* 1 424
* 113 424
+ 11446 11474
+ 11473 11475
+ 64 11476
* 9615 114
* 9564 9501
= 1 11479
= 11479 1
+ 5 424
* 11482 9489
+ 17 318
+ 5 128
* 11484 11485
= 11486 1
+ 64 11446
+ 11473 11474
+ 11488 11489
* 5 17
+ 11491 11451
* 5 318
* 128 318
+ 11493 11494
+ 11492 11495
= 11496 1
+ 11446 11489
+ 64 11498
+ 11451 11495
+ 11491 11500
+ 11491 1
= 11501 11502
+ 11493 1
+ 11451 11504
+ 11451 1
+ 11493 11506
= 11505 11507
+ 11474 8
+ 11474 1
+ 5 11510
= 11509 11511
all 11512
spec 34 11446 4443
spec 11513 11473 11514
spec 11508 11474 11515
refl 11499
law 11517
subst 11503 11498 11476 11516 11518
+ 11492 1
+ 11491 11506
= 11520 11521
+ 9959 5
+ 11523 1
+ 9959 8
= 11524 11525
all 11526
spec 23 64 4443
spec 11527 11446 11528
spec 11522 11489 11529
subst 11497 11499 11477 11519 11530
* 5 9489
* 424 9489
+ 11532 11533
* 17 11485
* 318 11485
+ 11535 11536
= 11537 1
+ 11488 11533
+ 11492 11536
= 11540 11520
= 11536 1
+ 10171 11434
* 318 5
+ 11544 11440
= 11545 1
+ 11473 11434
+ 11493 11440
= 11548 11504
* 318 1
* 1 318
= 11550 11551
spec 66 424 4443
spec 11552 113 11553
refl 11547
law 11555
subst 11549 11434 11474 11554 11556
+ 1 11440
= 11545 11558
spec 11552 1 11553
refl 11543
law 11561
subst 11559 10171 11473 11560 11562
subst 11546 11547 11489 11557 11563
* 318 8
+ 11544 11550
= 11565 11566
* 505 8
* 505 5
* 505 1
+ 11569 11570
= 11568 11571
all 11572
spec 74 424 4443
spec 11573 1 11574
spec 11567 113 11575
subst 11542 11543 11489 11564 11576
refl 11539
law 11578
subst 11541 11533 11489 11577 11579
+ 1 11536
= 11537 11581
= 11535 1
+ 59 11446
+ 69 11451
+ 1 11451
= 11585 11586
* 1 17
= 70 11588
spec 66 5 4443
spec 11589 1 11590
refl 11584
law 11592
subst 11587 59 64 11591 11593
* 113 8
+ 149 10212
= 11595 11596
all 11597
spec 74 5 4443
spec 11598 1 11599
spec 72 113 11600
subst 11583 11584 11488 11594 11601
refl 11534
law 11603
subst 11582 11532 11488 11602 11604
subst 11538 11539 11490 11580 11605
* 11484 1
+ 70 11550
= 11607 11608
* 136 1
+ 10212 59
= 11610 11611
all 11612
spec 80 5 4443
spec 11613 424 11614
spec 11609 9489 11615
subst 11487 11534 11490 11606 11616
subst 11487 11490 11477 11531 11617
* 11482 114
* 11484 9501
= 11620 11607
refl 11619
law 11622
subst 11621 114 9489 10937 11623
* 1 9501
= 11479 11625
+ 1 318
= 7634 11627
spec 15 424 4443
spec 11628 5 11629
refl 11478
law 11631
subst 11626 9615 11482 11630 11632
subst 11481 11619 11483 11624 11633
subst 11481 11483 11477 11618 11634
subst 11480 11478 11477 11635 11632
+ 11473 11446
+ 64 11637
+ 11474 11638
+ 11493 11451
+ 11491 11640
+ 11494 11641
= 11642 1
+ 11474 11637
+ 64 11644
+ 11494 11640
+ 11491 11646
= 11647 11502
= 11646 1
+ 11474 11446
+ 11473 11650
+ 11494 11451
+ 11493 11652
= 11653 11504
+ 11494 1
+ 1 11494
= 11655 11656
spec 15 11474 4443
spec 11657 11446 11658
refl 11651
law 11660
subst 11654 11650 11475 11659 11661
+ 11494 11504
+ 11493 11655
= 11663 11664
* 424 505
+ 11666 8
+ 11666 1
+ 5 11668
= 11667 11669
all 11670
spec 34 11474 4443
spec 11671 11473 11672
spec 11665 11446 11673
subst 11649 11651 11476 11662 11674
refl 11645
law 11676
subst 11648 11644 11476 11675 11677
+ 11494 11502
+ 11491 11655
= 11679 11680
spec 11671 64 11672
spec 11681 11637 11682
subst 11643 11645 11477 11678 11683
* 9615 1
+ 11446 11685
+ 11474 11686
+ 11494 11465
= 11688 11655
= 11465 1
+ 64 11473
+ 11446 11691
+ 11491 11493
+ 11451 11693
= 11694 1
+ 11446 11473
+ 64 11696
+ 11451 11493
+ 11491 11698
= 11699 11502
= 11506 11586
spec 15 11446 4443
spec 11701 11473 11702
refl 11697
law 11704
subst 11700 11696 11637 11703 11705
+ 11451 11502
= 11707 11521
spec 11513 64 11514
spec 11708 11473 11709
subst 11695 11697 11638 11706 11710
= 11465 11506
= 11464 1
* 11482 1
* 11484 5
= 11715 1
+ 59 10171
+ 69 11544
= 11718 1
+ 64 10171
+ 11491 11544
= 11721 11502
refl 11720
law 11723
subst 11722 10171 11473 11560 11724
+ 1 11544
= 11718 11726
refl 11717
law 11728
subst 11727 59 64 11591 11729
subst 11719 11720 11691 11725 11730
spec 11609 1 11615
subst 11716 11717 11691 11731 11732
= 11464 64
refl 11685
law 11735
subst 11734 9615 11482 11630 11736
subst 11713 11714 11691 11733 11737
refl 11686
law 11739
subst 11712 11685 11691 11738 11740
subst 11690 11692 11638 11711 11741
refl 11687
law 11743
subst 11689 11686 11638 11742 11744
+ 1 11465
= 11466 11746
+ 11434 11686
refl 11748
law 11749
subst 11747 11434 11474 11554 11750
subst 11472 11687 11639 11745 11751
subst 11472 11639 11477 11684 11752
subst 11472 11477 11478 11636 11753
subst 11468 114 17 11471 11754
subst 11455 9615 128 11463 11755
mp 11449 11450 11756
intro 11757
mp 11445 4443 11758
intro 11759
gen 11760
mp 117 4443 11761
intro 11762
dne 11763
mp 11439 4443 11764
intro 11765
gen 11766
mp 132 4443 11767
intro 11768
dne 11769
intro 11770
intro 11771
gen 11772
gen 11773
gen 11774
gen 11775
mp 159 11433 11776
intro 11777
+ 5221 1
= 11779 134
imp 11780 89
all 11781
imp 11782 89
+ 318 128
+ 11784 1
= 11785 5221
imp 11786 89
all 11787
imp 11788 89
+ 5221 8
= 11790 134
spec 11787 8 4443
+ 11784 18
= 11793 9489
+ 9564 1
= 11793 11795
= 11793 1
+ 113 424
+ 5 11798
+ 1 11799
+ 9615 114
+ 9564 9501
= 1 11802
= 11802 1
+ 11482 9489
+ 11484 11485
= 11806 1
+ 1 11798
+ 5 11808
spec 11296 1 11297
spec 32 11798 11810
+ 424 9489
+ 5 11812
+ 318 11485
+ 17 11814
= 11815 25
= 11814 1
+ 1 5221
+ 5 11784
= 11819 8
spec 11628 113 11629
refl 11818
law 11822
subst 11820 5221 11798 11821 11823
+ 318 8
+ 5 7634
= 11825 11826
+ 505 8
+ 5 575
= 11828 11829
all 11830
spec 34 424 4443
spec 11831 1 11832
spec 11827 113 11833
subst 11817 11818 11808 11824 11834
refl 11813
law 11836
subst 11816 11812 11808 11835 11837
+ 11484 1
+ 17 7634
= 11839 11840
+ 136 1
= 11842 11293
all 11843
spec 23 5 4443
spec 11844 424 11845
spec 11841 9489 11846
subst 11807 11813 11809 11838 11847
subst 11807 11809 11800 11811 11848
+ 11482 114
+ 11484 9501
= 11851 11839
refl 11850
law 11853
subst 11852 114 9489 10937 11854
+ 1 9501
= 11802 11856
refl 11801
law 11858
subst 11857 9615 11482 11630 11859
subst 11804 11850 11805 11855 11860
subst 11804 11805 11800 11849 11861
subst 11803 11801 11800 11862 11859
+ 11798 13
+ 128 318
+ 5 17
+ 11865 11866
= 11867 1
+ 1 11482
+ 113 11869
+ 5 11484
+ 128 11871
= 11872 1
+ 113 11482
+ 1 11874
+ 128 11484
+ 5 11876
= 11877 8
+ 128 25
+ 17 129
= 11879 11880
spec 10029 5 10030
spec 11881 424 11882
refl 11875
law 11884
subst 11878 11874 11799 11883 11885
spec 10029 1 10030
spec 10344 11482 11887
subst 11873 11875 11800 11886 11888
+ 424 13
+ 113 11890
+ 318 11866
+ 128 11892
= 11893 129
= 11892 1
+ 1 9615
+ 5 9564
= 11897 8
refl 11896
law 11899
subst 11898 9615 11482 11630 11900
spec 11827 5 11833
subst 11895 11896 11869 11901 11902
refl 11891
law 11904
subst 11894 11890 11869 11903 11905
+ 11865 1
+ 128 7634
= 11907 11908
spec 10504 424 10505
spec 11909 13 11910
subst 11868 11891 11870 11906 11911
subst 11868 11870 11800 11889 11912
+ 11798 8
+ 11865 18
= 11915 11907
refl 11914
law 11917
subst 11916 8 13 11255 11918
+ 1 18
= 11793 11920
refl 11790
law 11922
subst 11921 5221 11798 11821 11923
subst 11797 11914 11864 11919 11924
subst 11797 11864 11800 11913 11925
subst 11797 11800 11801 11863 11926
subst 11796 114 17 11471 11927
subst 11794 9615 128 11463 11928
mp 11791 11792 11929
intro 11930
mp 11789 4443 11931
intro 11932
gen 11933
mp 117 4443 11934
intro 11935
dne 11936
mp 11783 4443 11937
intro 11938
gen 11939
mp 132 4443 11940
intro 11941
dne 11942
intro 11943
intro 11944
gen 11945
gen 11946
gen 11947
gen 11948
mp 146 11778 11949
intro 11950
= 129 17
imp 11952 89
all 11953
imp 11954 89
= 7580 113
imp 11956 89
all 11957
imp 11958 89
= 10062 17
spec 11957 8 4443
+ 424 18
= 11962 1
= 11962 13
+ 424 17
= 1 11965
refl 9501
law 11967
subst 11966 9501 113 4443 11968
subst 9504 113 9501 11969 9506
+ 1 11485
+ 11965 5
= 1 11972
= 11972 1
+ 11485 1
+ 17 424
+ 11976 5
= 11977 1
+ 5 9492
spec 32 128 11810
+ 17 9615
= 11981 25
= 7580 9524
spec 15 128 4443
spec 11983 1 11984
refl 10343
law 11986
subst 11982 129 9492 11985 11987
+ 11976 1
+ 17 7580
= 11989 11990
spec 11844 128 11845
spec 11991 1 11992
subst 11978 10343 11979 11988 11993
subst 11978 11979 11971 11980 11994
= 11972 13
spec 11983 5 11984
refl 10061
law 11998
subst 11996 9501 11485 11997 11999
subst 11974 11975 11971 11995 12000
subst 11973 10061 11971 12001 11999
+ 128 13
+ 424 11866
= 12004 1
+ 5 11965
= 12006 8
refl 11856
law 12008
subst 12007 9501 11485 11997 12009
all 11827
spec 34 128 4443
spec 12011 1 12012
spec 10028 5 12013
subst 12005 11856 11971 12010 12014
= 11962 7580
refl 10062
law 12017
subst 12016 8 13 11255 12018
subst 11963 12003 11971 12015 12019
subst 11963 11971 10061 12002 12020
subst 11964 9501 113 11970 12021
subst 11963 114 17 11471 12022
mp 11960 11961 12023
intro 12024
mp 11959 4443 12025
intro 12026
gen 12027
mp 117 4443 12028
intro 12029
dne 12030
mp 11955 4443 12031
intro 12032
gen 12033
mp 117 4443 12034
intro 12035
dne 12036
intro 12037
intro 12038
gen 12039
gen 12040
gen 12041
mp 127 11951 12042
intro 12043
= 10953 1
spec 107 0 4443
= 11027 1
subst 12047 5 1 4443 11241
mp 12045 12046 12048
intro 12049
intro 12050
gen 12051
gen 12052
mp 112 12044 12053
intro 12054
= 8 8
spec 100 1 4443
mp 12056 12057 9543
intro 12058
gen 12059
gen 12060
mp 104 12055 12061
intro 12062
spec 95 1 4443
spec 3 1 4443
mp 3 12064 12065
intro 12066
gen 12067
mp 98 12063 12068
intro 12069
= 10951 1
spec 90 0 4443
mp 12071 12072 10957
intro 12073
gen 12074
mp 93 12070 12075
intro 12076
* 69 185
* 5 185
* 17 12079
= 12078 12080
imp 84 12081
all 12082
* 59 0
* 1 0
* 5 12085
= 12084 12086
ind 84
* 69 0
= 12089 1
= 0 1
* 5 0
* 17 0
= 12093 70
= 1 12092
mul0 1
law 12096
refl 12085
law 12098
subst 12095 12085 0 12097 12099
refl 12092
law 12101
subst 12094 0 12085 12100 12102
= 1 12093
mul0 5
law 12105
subst 12104 12092 0 12106 12102
subst 12091 12092 12086 12103 12107
mul0 59
law 12109
subst 12090 0 12086 12108 12110
mp 12087 12088 12111
* 10152 6
= 12113 1
+ 82 69
* 10152 5
+ 12116 10152
= 12117 1
+ 83 69
* 113 69
+ 12120 10152
= 12121 1
+ 59 5
* 17 12123
+ 69 17
* 113 12125
= 12126 10212
* 17 6
= 1 12128
mulS 5 1
law 12130
refl 12079
law 12132
subst 12129 12079 12123 12131 12133
refl 12124
law 12135
subst 12127 12123 12079 12134 12136
= 1 12126
+ 69 1
* 113 12139
+ 12120 10212
= 12140 12141
spec 10219 59 10220
spec 12142 5 12143
subst 12138 12124 12119 12144 12136
subst 12122 12124 12080 12137 12145
+ 1 10152
= 12117 12147
refl 12115
law 12149
subst 12148 82 83 4443 12150
subst 12118 12119 12080 12146 12151
mulS 69 1
law 12153
subst 12114 12115 12080 12152 12154
intro 12155
gen 12156
mp 12083 12112 12157
gen 12158
gen 12159
mp 87 12077 12160
intro 12161
= 10845 1
* 1 18
* 5 226
= 12165 1
+ 11588 64
+ 11446 11491
= 12168 1
+ 70 64
+ 149 11491
+ 149 1
= 12171 12172
spec 66 1 4443
spec 65 5 12174
refl 12170
law 12176
subst 12173 64 59 12175 12177
+ 1 11491
= 12168 12179
spec 65 17 12174
refl 12167
law 12182
subst 12180 11588 70 12181 12183
subst 12169 12170 77 12178 12184
* 5 114
+ 11446 59
= 12186 12187
spec 74 1 4443
spec 73 17 12189
spec 12188 5 12190
subst 12166 12167 77 12185 12191
* 226 1
* 1 226
= 12193 12194
spec 66 18 4443
spec 12195 1 12196
subst 12163 12164 77 12192 12197
gen 12198
gen 12199
gen 12200
mp 81 12162 12201
intro 12202
* 17 11221
* 17 185
+ 69 12205
= 12204 12206
imp 72 12207
all 12208
* 5 10951
+ 59 12092
= 12210 12211
ind 72
* 17 10953
= 12214 1
= 69 1
+ 59 0
+ 69 0
= 12218 12139
refl 12217
law 12220
subst 12219 0 12092 12107 12221
= 1 12218
add0 59
law 12224
subst 12223 12217 59 12225 12221
subst 12216 12217 12211 12222 12226
= 12214 70
refl 12210
law 12229
subst 12228 10951 1 10957 12230
subst 12215 59 12211 12227 12231
mp 12212 12213 12232
* 113 11235
= 12234 1
* 17 9
* 113 9607
= 12237 1
+ 68 17
* 113 18
+ 12240 113
= 12241 1
+ 71 17
+ 10152 149
+ 12244 113
= 12245 1
+ 70 17
+ 69 12247
+ 149 113
+ 10152 12249
+ 10152 1
= 12250 12251
* 113 6
= 1 12253
mulS 17 1
law 12255
refl 12205
law 12257
subst 12254 12205 12247 12256 12258
refl 12248
law 12260
subst 12252 12247 12205 12259 12261
+ 12244 1
+ 10152 12172
= 12263 12264
+ 10154 5
+ 12266 1
+ 10154 8
= 12267 12268
all 12269
spec 23 69 4443
spec 12270 70 12271
spec 12265 17 12272
subst 12246 12248 12206 12262 12273
= 12241 9489
refl 12239
law 12276
subst 12275 68 71 4443 12277
subst 12242 12243 12206 12274 12278
mulS 17 8
law 12280
subst 12238 12239 12206 12279 12281
= 12234 10212
addS 5 1
law 12284
refl 12204
law 12286
subst 12283 11221 9 12285 12287
subst 12235 12236 12206 12282 12288
intro 12289
gen 12290
mp 12209 12233 12291
gen 12292
gen 12293
mp 75 12203 12294
intro 12295
* 185 5
= 12079 12297
imp 65 12298
all 12299
= 12085 48
ind 65
= 12092 1
* 0 5
= 1 12304
spec 49 1 4443
refl 48
law 12307
subst 12305 48 0 12306 12308
subst 12303 0 48 12309 12097
mp 12301 12302 12310
= 12128 1
= 12125 1
+ 64 5
* 6 17
= 1 12315
spec 62 1 4443
spec 61 5 12317
refl 12297
law 12319
subst 12316 12297 12314 12318 12320
= 12125 42
refl 12123
law 12323
subst 12322 59 64 4443 12324
subst 12313 12314 12297 12321 12325
subst 12312 12123 12297 12326 12131
intro 12327
gen 12328
mp 12300 12311 12329
gen 12330
mp 67 12296 12331
intro 12332
* 6 185
+ 12079 185
= 12334 12335
imp 61 12336
all 12337
* 185 0
+ 12085 0
= 12339 12340
ind 61
* 6 0
= 12343 1
+ 12092 0
= 1 12345
add0 12085
law 12347
refl 12340
law 12349
subst 12346 12340 12085 12348 12350
subst 12091 12085 12340 12351 12100
mul0 185
law 12353
subst 12344 0 12340 12352 12354
mp 12341 12342 12355
* 160 6
= 12357 1
+ 58 6
* 160 5
+ 12360 160
= 12361 1
+ 60 6
+ 69 5
+ 12364 160
= 12365 1
+ 60 5
s 12367
+ 12364 17
s 12369
= 12370 1
+ 12123 1
s 12372
+ 12125 5
s 12374
= 12375 1
+ 12123 185
+ 12125 6
= 12378 11223
refl 12377
law 12380
subst 12379 12123 12079 12134 12381
= 1 12378
addS 12123 1
law 12384
subst 12383 12377 12373 12385 12381
subst 12376 12377 12335 12382 12386
= 12370 185
+ 12364 1
+ 12139 5
= 12389 12390
+ 10152 5
+ 12392 1
+ 12251 5
= 12393 12394
all 12395
spec 29 59 4443
spec 12396 1 12397
spec 12391 5 12398
refl 12368
law 12400
subst 12388 12367 12372 12399 12401
subst 12371 12373 12335 12387 12402
addS 60 5
law 12404
subst 12366 12368 12335 12403 12405
= 12361 11227
refl 12359
law 12408
subst 12407 58 60 4443 12409
subst 12362 12363 12335 12406 12410
mulS 6 1
law 12412
subst 12358 12359 12335 12411 12413
intro 12414
gen 12415
mp 12338 12356 12416
gen 12417
mp 63 12333 12418
intro 12419
* 51 185
= 12421 185
imp 56 12422
all 12423
* 51 0
= 12425 0
ind 56
mul0 51
law 12428
mp 12426 12427 12429
* 51 6
= 12431 1
+ 55 51
+ 272 51
= 12434 1
+ 55 0
s 12436
+ 272 0
s 12438
= 12439 1
s 55
= 273 185
refl 12441
law 12443
subst 12442 55 1 4443 12444
= 12439 185
add0 55
law 12447
refl 12437
law 12449
subst 12446 12436 55 12448 12450
subst 12440 12441 185 12445 12451
addS 55 0
law 12453
subst 12435 12437 185 12452 12454
mulS 51 1
law 12456
subst 12432 12433 185 12455 12457
intro 12458
gen 12459
mp 12424 12430 12460
mp 57 12420 12461
intro 12462
* 5 51
= 12464 1
+ 12085 1
+ 12092 5
= 12467 1
= 12467 13
refl 12466
law 12470
subst 12469 12085 0 12097 12471
subst 12468 2 1 12065 12472
mulS 1 0
law 12474
subst 12465 12466 1 12473 12475
gen 12476
mp 54 12463 12477
intro 12478
* 0 185
= 12480 0
imp 49 12481
all 12482
* 0 0
= 12484 0
ind 49
mul0 0
law 12487
mp 12485 12486 12488
* 0 6
= 12490 1
+ 48 0
+ 12304 0
= 12493 1
add0 48
law 12495
subst 12494 48 0 4443 12496
mulS 0 1
law 12498
subst 12491 12492 0 12497 12499
intro 12500
gen 12501
mp 12483 12489 12502
mp 50 12479 12503
intro 12504
= 114 25
= 113 17
imp 12506 12507
= 129 8
imp 12509 9494
all 12510
spec 40 17 4443
spec 12511 5 12512
spec 12508 1 12513
= 136 1
= 11339 1
spec 14 5 10946
subst 12516 13 8 12517 4443
subst 12515 42 8 12518 11382
mp 36 12514 12519
intro 12520
gen 12521
gen 12522
gen 12523
mp 47 12505 12524
intro 12525
+ 17 185
= 12527 11221
imp 12528 37
imp 38 12529
all 12530
= 10953 10951
imp 12532 105
ind 38
subst 12047 10951 1 10957 4443
subst 239 10953 1 12535 11244
intro 12536
mp 12533 12534 12537
= 11334 9
inj 25 8
law 12540
+ 113 6
= 12542 1
subst 12543 11221 9 12285 4443
= 1 12542
addS 17 1
law 12546
refl 12527
law 12548
subst 12545 12527 11334 12547 12549
subst 11337 12527 9 12544 12550
mp 12539 12541 12551
mp 36 4443 12552
intro 12553
intro 12554
gen 12555
mp 12531 12538 12556
gen 12557
gen 12558
mp 41 12526 12559
intro 12560
+ 113 18
= 12562 1
+ 226 5
= 12564 1
+ 11866 1
+ 9971 1
+ 17 114
= 12567 12568
spec 11844 17 11845
spec 12569 1 12570
= 12564 13
spec 11350 5 11351
refl 19
law 12574
subst 12572 18 11866 12573 12575
subst 12565 12566 31 12571 12576
= 1 12564
+ 113 25
= 9652 12579
spec 10064 5 10065
spec 12580 1 12581
subst 12578 19 20 12582 12575
subst 12563 19 31 12577 12583
gen 12584
gen 12585
gen 12586
mp 35 12561 12587
intro 12588
+ 17 13
+ 136 17
= 1 12591
spec 10064 1 10065
spec 11843 5 12593
refl 26
law 12595
subst 12592 26 12590 12594 12596
= 12562 114
refl 20
law 12599
subst 12598 8 13 11255 12600
subst 12563 12590 26 12597 12601
subst 12565 20 26 12602 12582
gen 12603
gen 12604
gen 12605
mp 30 12589 12606
intro 12607
+ 18 185
+ 17 11221
= 12609 12610
imp 21 12611
all 12612
+ 8 0
+ 5 10951
= 12614 12615
ind 21
+ 18 0
= 12618 1
= 18 25
= 1 10953
refl 10951
law 12622
subst 12621 10951 1 10957 12623
subst 12620 1 10951 12624 9543
add0 8
law 12626
subst 12619 8 12615 12625 12627
mp 12616 12617 12628
+ 226 6
= 12630 1
s 19
s 12564
= 12633 1
s 20
s 12562
= 12636 1
+ 17 9
+ 113 9607
= 12639 114
= 1 11235
subst 12641 11221 9 12285 11303
refl 12638
law 12643
subst 12640 9 11221 12642 12644
= 1 12639
addS 17 8
law 12647
subst 12646 12638 12635 12648 12644
subst 12637 12638 12610 12645 12649
= 12633 185
refl 12632
law 12652
subst 12651 19 20 4443 12653
subst 12634 12635 12610 12650 12654
addS 18 1
law 12656
subst 12631 12632 12610 12655 12657
intro 12658
gen 12659
mp 12613 12629 12660
gen 12661
gen 12662
mp 24 12608 12663
intro 12664
+ 185 5
= 11221 12666
imp 14 12667
all 12668
= 10951 2
ind 14
+ 0 5
= 1 12672
refl 2
law 12674
subst 12673 2 1 12065 12675
subst 12045 1 2 12676 10957
mp 12670 12671 12677
= 9607 1
s 13
+ 6 17
= 1 12681
spec 11 1 4443
spec 10 5 12683
refl 12666
law 12685
subst 12682 12666 12680 12684 12686
= 9607 185
refl 9
law 12689
subst 12688 8 13 4443 12690
subst 12679 12680 12666 12687 12691
subst 11236 9 12666 12692 12285
intro 12693
gen 12694
mp 12669 12678 12695
gen 12696
mp 16 12665 12697
intro 12698
+ 6 185
s 11221
= 12700 12701
imp 10 12702
all 12703
+ 185 0
= 12705 10952
ind 10
+ 6 0
= 12708 1
subst 11151 1 10951 12624 11176
add0 185
law 12711
subst 12709 185 10952 12710 12712
mp 12706 12707 12713
+ 160 6
= 12715 1
s 7
s 11237
= 12718 1
s 9
s 9607
= 12721 185
refl 12720
law 12723
subst 12722 9 11221 12642 12724
= 12718 185
refl 12717
law 12727
subst 12726 7 9 4443 12728
subst 12719 12720 12701 12725 12729
addS 6 1
law 12731
subst 12716 12717 12701 12730 12732
intro 12733
gen 12734
mp 12704 12714 12735
gen 12736
mp 12 12699 12737
intro 12738
+ 0 185
= 12740 185
imp 3 12741
all 12742
+ 0 0
= 12744 0
ind 3
add0 0
law 12747
mp 12745 12746 12748
+ 0 6
= 12750 1
s 2
s 12672
= 12753 185
refl 12752
law 12755
subst 12754 2 1 4443 12756
addS 0 1
law 12758
subst 12751 12752 185 12757 12759
intro 12760
gen 12761
mp 12743 12749 12762
mp 4 12739 12763"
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
