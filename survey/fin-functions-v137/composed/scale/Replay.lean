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
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n13
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
v n3
* 8 19
s 20
= 18 21
imp 22 13
all 23
imp 24 13
v n4
* 2 21
+ 27 1
= 26 28
imp 29 13
all 30
imp 31 13
imp 32 13
imp 25 33
imp 34 13
z
s 36
s 37
+ 38 2
* 37 1
s 40
= 39 41
imp 42 13
all 43
imp 44 13
* 2 41
+ 46 37
= 7 47
imp 48 13
all 49
imp 50 13
imp 51 13
imp 45 52
imp 53 13
v n8
= 9 55
imp 56 13
all 57
imp 58 13
v n20
* 1 60
s 61
+ 62 2
s 8
* 64 19
s 65
= 63 66
imp 67 13
all 68
imp 69 13
* 2 66
+ 71 61
= 26 72
imp 73 13
all 74
imp 75 13
imp 76 13
imp 70 77
imp 78 13
imp 35 79
imp 59 80
all 81
all 82
s 26
+ 84 2
s 0
* 86 1
s 87
= 85 88
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 26
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 83 102
imp 103 13
imp 104 13
imp 54 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 37 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 37
imp 122 13
all 123
imp 124 13
= 2 36
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 37 36
* 131 131
+ 132 37
+ 36 133
* 134 134
+ 135 36
+ 19 136
* 137 137
+ 138 19
+ 37 139
* 140 140
+ 141 37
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
imp 35 158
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
v n5
s 172
+ 173 2
* 37 0
s 175
= 174 176
imp 177 13
all 178
imp 179 13
v n7
* 2 176
+ 182 172
= 181 183
imp 184 13
all 185
imp 186 13
imp 187 13
imp 180 188
imp 189 13
s 19
+ 191 2
v n11
= 192 193
imp 194 13
all 195
imp 196 13
v n9
* 191 198
s 199
= 9 200
imp 201 13
all 202
imp 203 13
v n10
* 2 200
+ 206 7
= 205 207
imp 208 13
all 209
imp 210 13
imp 211 13
imp 204 212
imp 213 13
s 191
* 215 198
s 216
= 18 217
imp 218 13
all 219
imp 220 13
* 2 217
+ 222 1
= 205 223
imp 224 13
all 225
imp 226 13
imp 227 13
imp 221 228
imp 229 13
+ 19 7
* 231 231
+ 232 19
= 172 233
= 26 5
v n18
s 236
= 9 237
imp 238 13
all 239
imp 240 13
s 198
= 39 242
imp 243 13
all 244
imp 245 13
* 1 2
s 205
= 247 248
imp 249 13
all 250
imp 251 13
= 2 37
imp 253 13
= 2 242
imp 254 255
imp 252 256
all 257
imp 258 13
imp 246 259
imp 260 13
* 242 2
= 262 236
imp 263 13
all 264
imp 265 13
= 262 7
imp 267 13
all 268
imp 269 13
imp 270 13
imp 266 271
imp 272 13
imp 273 13
imp 261 274
imp 275 13
v n21
s 277
v n12
* 278 279
v n14
= 280 281
+ 55 181
* 283 283
+ 284 55
+ 198 285
* 286 286
+ 287 198
+ 205 288
* 289 289
+ 290 205
+ 193 291
* 292 292
+ 293 193
+ 279 294
* 295 295
+ 296 279
s 297
+ 298 2
v n15
s 300
* 301 236
s 302
= 299 303
imp 304 13
all 305
imp 306 13
v n19
* 2 303
+ 309 297
= 308 310
imp 311 13
all 312
imp 313 13
imp 314 13
imp 307 315
imp 316 13
+ 7 1
* 318 318
+ 319 7
+ 19 320
* 321 321
+ 322 19
+ 26 323
* 324 324
+ 325 26
+ 172 326
* 327 327
+ 328 172
+ 0 329
* 330 330
+ 331 0
s 332
+ 333 2
* 11 236
s 335
= 334 336
imp 337 13
all 338
imp 339 13
* 2 336
+ 341 332
= 308 342
imp 343 13
all 344
imp 345 13
imp 346 13
imp 340 347
imp 348 13
* 193 26
* 205 172
+ 198 7
+ 55 19
+ 181 2
+ 0 1
+ 354 355
* 356 356
+ 357 354
+ 353 358
* 359 359
+ 360 353
+ 352 361
* 362 362
+ 363 352
+ 351 364
* 365 365
+ 366 351
+ 350 367
* 368 368
+ 369 350
= 10 370
imp 371 13
imp 349 372
imp 373 13
imp 374 13
imp 317 375
imp 376 13
imp 377 13
imp 282 378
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
imp 416 13
all 417
imp 418 13
imp 276 419
imp 276 13
* 8 172
s 422
= 18 423
imp 424 13
all 425
imp 426 13
* 2 423
+ 428 1
= 0 429
imp 430 13
all 431
imp 432 13
imp 433 13
imp 427 434
imp 435 13
+ 7 5
* 437 437
+ 438 7
+ 19 439
* 440 440
+ 441 19
+ 26 442
* 443 443
+ 444 26
+ 172 445
* 446 446
+ 447 172
= 0 448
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
all 465
imp 466 13
imp 467 13
imp 436 468
imp 469 13
imp 421 470
imp 471 13
imp 420 472
imp 473 13
imp 35 474
imp 241 475
all 476
all 477
imp 478 13
imp 235 479
imp 480 13
imp 481 13
imp 234 482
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
imp 493 13
all 494
imp 495 13
imp 230 496
imp 214 497
imp 197 498
all 499
all 500
all 501
s 55
* 503 0
s 504
= 85 505
imp 506 13
all 507
imp 508 13
* 2 505
+ 510 26
= 181 511
imp 512 13
all 513
imp 514 13
imp 515 13
imp 509 516
imp 517 13
= 172 5
imp 35 467
imp 16 520
all 521
all 522
imp 523 13
imp 519 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
all 530
imp 531 13
imp 532 13
imp 518 533
imp 534 13
imp 535 13
imp 502 536
imp 537 13
imp 538 13
imp 190 539
imp 540 13
imp 541 13
imp 171 542
imp 543 13
= 39 205
imp 545 13
all 546
imp 547 13
= 39 19
imp 549 13
all 550
imp 551 13
= 247 26
imp 553 13
all 554
imp 555 13
= 2 19
imp 254 557
imp 556 558
all 559
imp 560 13
imp 552 561
imp 562 13
= 9 181
imp 564 13
all 565
imp 566 13
* 1 300
s 568
+ 569 2
= 570 66
imp 571 13
all 572
imp 573 13
+ 71 568
= 26 575
imp 576 13
all 577
imp 578 13
imp 579 13
imp 574 580
imp 581 13
imp 35 582
imp 567 583
all 584
all 585
* 173 1
s 587
= 192 588
imp 589 13
all 590
imp 591 13
* 2 588
+ 593 19
= 7 594
imp 595 13
all 596
imp 597 13
imp 598 13
imp 592 599
imp 600 13
imp 601 13
imp 586 602
imp 603 13
imp 604 13
imp 54 605
imp 606 13
imp 607 13
all 608
imp 609 13
imp 610 13
all 611
imp 612 13
* 172 1
+ 7 614
* 172 2
+ 37 616
= 615 617
imp 618 13
all 619
imp 620 13
imp 621 13
all 622
imp 623 13
imp 624 13
imp 613 625
imp 626 13
imp 627 13
all 628
imp 629 13
imp 119 13
all 631
imp 632 13
= 18 19
imp 634 13
all 635
imp 636 13
= 9 0
imp 638 13
all 639
imp 640 13
v n16
* 1 642
s 643
+ 644 2
= 645 66
imp 646 13
all 647
imp 648 13
+ 71 643
= 26 650
imp 651 13
all 652
imp 653 13
imp 654 13
imp 649 655
imp 656 13
imp 35 657
imp 641 658
all 659
all 660
* 84 1
s 662
= 192 663
imp 664 13
all 665
imp 666 13
* 2 663
+ 668 19
= 7 669
imp 670 13
all 671
imp 672 13
imp 673 13
imp 667 674
imp 675 13
imp 676 13
imp 661 677
imp 678 13
imp 679 13
imp 54 680
imp 681 13
imp 682 13
all 683
imp 684 13
imp 685 13
all 686
imp 687 13
* 0 1
+ 7 689
* 0 2
+ 37 691
= 690 692
imp 693 13
all 694
imp 695 13
imp 696 13
all 697
imp 698 13
imp 699 13
imp 688 700
imp 701 13
imp 702 13
all 703
imp 704 13
imp 705 13
imp 637 706
imp 633 707
all 708
= 39 1
imp 710 13
all 711
imp 712 13
= 247 7
imp 714 13
all 715
imp 716 13
= 2 1
imp 254 718
imp 717 719
all 720
imp 721 13
imp 713 722
imp 723 13
* 19 2
= 725 1
imp 726 13
all 727
imp 728 13
imp 729 13
+ 86 2
s 281
= 731 732
imp 733 13
all 734
imp 735 13
= 731 181
imp 737 13
all 738
imp 739 13
= 114 172
imp 741 13
all 742
imp 743 13
* 181 172
s 745
+ 746 2
= 747 301
imp 748 13
all 749
imp 750 13
= 3 181
imp 752 13
all 753
imp 754 13
= 247 642
imp 756 13
all 757
imp 758 13
= 247 0
imp 760 13
all 761
imp 762 13
imp 759 763
imp 724 764
imp 755 765
all 766
* 55 2
= 768 745
imp 769 13
all 770
imp 771 13
* 55 181
* 773 2
= 774 745
imp 775 13
all 776
imp 777 13
imp 772 778
s 320
+ 780 2
* 242 300
s 782
= 781 783
imp 784 13
all 785
imp 786 13
* 2 783
+ 788 320
= 642 789
imp 790 13
all 791
imp 792 13
imp 793 13
imp 787 794
imp 795 13
+ 0 19
* 797 797
+ 798 0
+ 181 799
* 800 800
+ 801 181
s 802
+ 803 2
* 503 1
s 805
= 804 806
imp 807 13
all 808
imp 809 13
* 2 806
+ 811 802
= 7 812
imp 813 13
all 814
imp 815 13
imp 816 13
imp 810 817
imp 818 13
imp 819 13
imp 796 820
imp 821 13
imp 822 13
all 823
imp 824 13
imp 825 13
all 826
imp 827 13
imp 828 13
all 829
imp 830 13
+ 26 19
* 832 832
+ 833 26
+ 172 834
* 835 835
+ 836 172
s 837
+ 838 2
* 205 55
s 840
* 841 1
s 842
= 839 843
imp 844 13
all 845
imp 846 13
* 2 843
+ 848 837
= 7 849
imp 850 13
all 851
imp 852 13
imp 853 13
imp 847 854
imp 855 13
imp 856 13
imp 796 857
imp 858 13
imp 859 13
all 860
imp 861 13
imp 862 13
all 863
imp 864 13
imp 865 13
all 866
imp 867 13
+ 279 2
= 869 37
imp 870 13
all 871
imp 872 13
= 7 36
imp 873 874
= 26 36
imp 876 874
v n17
* 1 878
s 879
+ 880 2
= 881 66
imp 882 13
all 883
imp 884 13
+ 71 879
= 26 886
imp 887 13
all 888
imp 889 13
imp 890 13
imp 885 891
imp 892 13
imp 35 893
imp 59 894
all 895
all 896
= 192 88
imp 898 13
all 899
imp 900 13
+ 93 19
= 7 902
imp 903 13
all 904
imp 905 13
imp 906 13
imp 901 907
imp 908 13
imp 909 13
imp 897 910
imp 911 13
imp 912 13
imp 54 913
imp 914 13
imp 915 13
all 916
imp 917 13
imp 918 13
all 919
imp 920 13
* 2 1
= 922 172
imp 923 13
imp 921 924
imp 925 13
imp 926 13
all 927
imp 928 13
= 39 279
imp 930 13
all 931
imp 932 13
imp 876 13
* 279 2
= 935 1
imp 936 13
all 937
imp 938 13
imp 939 13
imp 934 940
imp 933 941
imp 942 13
imp 929 943
imp 944 13
imp 945 13
imp 877 946
imp 947 13
imp 948 13
imp 875 949
imp 950 13
imp 951 13
all 952
imp 953 13
= 1 36
imp 873 955
= 0 36
imp 957 955
imp 567 894
all 959
all 960
imp 961 602
imp 962 13
imp 963 13
imp 54 964
imp 965 13
imp 966 13
all 967
imp 968 13
imp 969 13
all 970
imp 971 13
= 922 181
imp 973 13
imp 972 974
imp 975 13
imp 976 13
all 977
imp 978 13
imp 957 13
imp 980 940
imp 933 981
imp 982 13
imp 979 983
imp 984 13
imp 985 13
imp 958 986
imp 987 13
imp 988 13
imp 956 989
imp 990 13
imp 991 13
all 992
imp 993 13
= 1 2
imp 994 995
imp 954 996
all 997
all 998
= 19 36
imp 1000 874
= 922 26
imp 1002 13
imp 921 1003
imp 1004 13
imp 1005 13
all 1006
imp 1007 13
imp 1000 13
imp 1009 940
imp 933 1010
imp 1011 13
imp 1008 1012
imp 1013 13
imp 1014 13
imp 1001 1015
imp 1016 13
imp 1017 13
imp 875 1018
imp 1019 13
imp 1020 13
all 1021
imp 1022 13
= 172 36
imp 1024 955
= 922 0
imp 1026 13
imp 972 1027
imp 1028 13
imp 1029 13
all 1030
imp 1031 13
imp 1024 13
imp 1033 940
imp 933 1034
imp 1035 13
imp 1032 1036
imp 1037 13
imp 1038 13
imp 1025 1039
imp 1040 13
imp 1041 13
imp 956 1042
imp 1043 13
imp 1044 13
all 1045
imp 1046 13
imp 1047 995
imp 1023 1048
all 1049
all 1050
imp 1051 13
imp 999 1052
imp 1053 13
imp 868 1054
imp 831 1055
imp 779 1056
imp 767 1057
imp 751 1058
imp 744 1059
imp 740 1060
imp 736 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
imp 730 1068
imp 724 1069
imp 709 1070
imp 630 1071
imp 118 1072
imp 563 1073
imp 548 1074
imp 544 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
all 1085
+ 732 2
v n22
s 1088
= 1087 1089
imp 1090 13
all 1091
imp 1092 13
= 1087 300
imp 1094 13
all 1095
imp 1096 13
= 114 10
imp 1098 13
all 1099
imp 1100 13
* 300 10
s 1102
+ 1103 2
v n23
s 1105
= 1104 1106
imp 1107 13
all 1108
imp 1109 13
= 3 300
imp 1111 13
all 1112
imp 1113 13
v n24
= 247 1115
imp 1116 13
all 1117
imp 1118 13
= 247 281
imp 1120 13
all 1121
imp 1122 13
imp 1119 1123
imp 724 1124
imp 1114 1125
all 1126
* 642 2
= 1128 1102
imp 1129 13
all 1130
imp 1131 13
* 642 300
* 1133 2
= 1134 1102
imp 1135 13
all 1136
imp 1137 13
imp 1132 1138
s 642
* 1140 1088
s 1141
= 781 1142
imp 1143 13
all 1144
imp 1145 13
* 2 1142
+ 1147 320
= 1105 1148
imp 1149 13
all 1150
imp 1151 13
imp 1152 13
imp 1146 1153
imp 1154 13
+ 205 198
* 1156 1156
+ 1157 205
+ 193 1158
* 1159 1159
+ 1160 193
+ 279 1161
* 1162 1162
+ 1163 279
+ 10 1164
* 1165 1165
+ 1166 10
+ 281 1167
* 1168 1168
+ 1169 281
s 1170
+ 1171 2
* 301 1
s 1173
= 1172 1174
imp 1175 13
all 1176
imp 1177 13
* 2 1174
+ 1179 1170
= 7 1180
imp 1181 13
all 1182
imp 1183 13
imp 1184 13
imp 1178 1185
imp 1186 13
imp 1187 13
imp 1155 1188
imp 1189 13
imp 1190 13
all 1191
imp 1192 13
imp 1193 13
all 1194
imp 1195 13
+ 0 837
* 1197 1197
+ 1198 0
+ 181 1199
* 1200 1200
+ 1201 181
+ 55 1202
* 1203 1203
+ 1204 55
s 1205
+ 1206 2
* 878 300
s 1208
* 1209 1
s 1210
= 1207 1211
imp 1212 13
all 1213
imp 1214 13
* 2 1211
+ 1216 1205
= 7 1217
imp 1218 13
all 1219
imp 1220 13
imp 1221 13
imp 1215 1222
imp 1223 13
imp 1224 13
imp 1155 1225
imp 1226 13
imp 1227 13
all 1228
imp 1229 13
imp 1230 13
all 1231
imp 1232 13
+ 60 2
= 1234 37
imp 1235 13
all 1236
imp 1237 13
imp 1238 874
= 55 36
imp 1240 874
v n25
* 1 1242
s 1243
+ 1244 2
= 1245 66
imp 1246 13
all 1247
imp 1248 13
+ 71 1243
= 26 1250
imp 1251 13
all 1252
imp 1253 13
imp 1254 13
imp 1249 1255
imp 1256 13
imp 35 1257
imp 59 1258
all 1259
all 1260
imp 1261 910
imp 1262 13
imp 1263 13
imp 54 1264
imp 1265 13
imp 1266 13
all 1267
imp 1268 13
imp 1269 13
all 1270
imp 1271 13
= 922 198
imp 1273 13
imp 1272 1274
imp 1275 13
imp 1276 13
all 1277
imp 1278 13
= 39 60
imp 1280 13
all 1281
imp 1282 13
imp 1240 13
* 60 2
= 1285 1
imp 1286 13
all 1287
imp 1288 13
imp 1289 13
imp 1284 1290
imp 1283 1291
imp 1292 13
imp 1279 1293
imp 1294 13
imp 1295 13
imp 1241 1296
imp 1297 13
imp 1298 13
imp 1239 1299
imp 1300 13
imp 1301 13
all 1302
imp 1303 13
imp 1238 955
= 281 36
imp 1306 955
imp 567 1258
all 1308
all 1309
imp 1310 602
imp 1311 13
imp 1312 13
imp 54 1313
imp 1314 13
imp 1315 13
all 1316
imp 1317 13
imp 1318 13
all 1319
imp 1320 13
= 922 300
imp 1322 13
imp 1321 1323
imp 1324 13
imp 1325 13
all 1326
imp 1327 13
imp 1306 13
imp 1329 1290
imp 1283 1330
imp 1331 13
imp 1328 1332
imp 1333 13
imp 1334 13
imp 1307 1335
imp 1336 13
imp 1337 13
imp 1305 1338
imp 1339 13
imp 1340 13
all 1341
imp 1342 13
imp 1343 995
imp 1304 1344
all 1345
all 1346
= 181 36
imp 1348 874
= 922 55
imp 1350 13
imp 1272 1351
imp 1352 13
imp 1353 13
all 1354
imp 1355 13
imp 1348 13
imp 1357 1290
imp 1283 1358
imp 1359 13
imp 1356 1360
imp 1361 13
imp 1362 13
imp 1349 1363
imp 1364 13
imp 1365 13
imp 1239 1366
imp 1367 13
imp 1368 13
all 1369
imp 1370 13
= 10 36
imp 1372 955
= 922 281
imp 1374 13
imp 1321 1375
imp 1376 13
imp 1377 13
all 1378
imp 1379 13
imp 1372 13
imp 1381 1290
imp 1283 1382
imp 1383 13
imp 1380 1384
imp 1385 13
imp 1386 13
imp 1373 1387
imp 1388 13
imp 1389 13
imp 1305 1390
imp 1391 13
imp 1392 13
all 1393
imp 1394 13
imp 1395 995
imp 1371 1396
all 1397
all 1398
imp 1399 13
imp 1347 1400
imp 1401 13
imp 1233 1402
imp 1196 1403
imp 1139 1404
imp 1127 1405
imp 1110 1406
imp 1101 1407
imp 1097 1408
imp 1093 1409
all 1410
all 1411
all 1412
all 1413
all 1414
all 1415
all 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
all 1423
imp 730 1424
imp 724 1425
imp 709 1426
imp 630 1427
imp 118 1428
imp 563 1429
imp 548 1430
imp 544 1431
all 1432
all 1433
all 1434
all 1435
all 1436
all 1437
all 1438
all 1439
all 1440
all 1441
imp 1086 1442"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n6
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n13
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
v n3
* 8 19
s 20
= 18 21
imp 22 13
all 23
imp 24 13
v n4
* 2 21
+ 27 1
= 26 28
imp 29 13
all 30
imp 31 13
imp 32 13
imp 25 33
imp 34 13
z
s 36
s 37
+ 38 2
* 37 1
s 40
= 39 41
imp 42 13
all 43
imp 44 13
* 2 41
+ 46 37
= 7 47
imp 48 13
all 49
imp 50 13
imp 51 13
imp 45 52
imp 53 13
v n8
= 9 55
imp 56 13
all 57
imp 58 13
v n20
* 1 60
s 61
+ 62 2
s 8
* 64 19
s 65
= 63 66
imp 67 13
all 68
imp 69 13
* 2 66
+ 71 61
= 26 72
imp 73 13
all 74
imp 75 13
imp 76 13
imp 70 77
imp 78 13
imp 35 79
imp 59 80
all 81
all 82
s 26
+ 84 2
s 0
* 86 1
s 87
= 85 88
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 26
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 83 102
imp 103 13
imp 104 13
imp 54 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 37 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 37
imp 122 13
all 123
imp 124 13
= 2 36
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 37 36
* 131 131
+ 132 37
+ 36 133
* 134 134
+ 135 36
+ 19 136
* 137 137
+ 138 19
+ 37 139
* 140 140
+ 141 37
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
imp 35 158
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
v n5
s 172
+ 173 2
* 37 0
s 175
= 174 176
imp 177 13
all 178
imp 179 13
v n7
* 2 176
+ 182 172
= 181 183
imp 184 13
all 185
imp 186 13
imp 187 13
imp 180 188
imp 189 13
s 19
+ 191 2
v n11
= 192 193
imp 194 13
all 195
imp 196 13
v n9
* 191 198
s 199
= 9 200
imp 201 13
all 202
imp 203 13
v n10
* 2 200
+ 206 7
= 205 207
imp 208 13
all 209
imp 210 13
imp 211 13
imp 204 212
imp 213 13
s 191
* 215 198
s 216
= 18 217
imp 218 13
all 219
imp 220 13
* 2 217
+ 222 1
= 205 223
imp 224 13
all 225
imp 226 13
imp 227 13
imp 221 228
imp 229 13
+ 19 7
* 231 231
+ 232 19
= 172 233
= 26 5
v n18
s 236
= 9 237
imp 238 13
all 239
imp 240 13
s 198
= 39 242
imp 243 13
all 244
imp 245 13
* 1 2
s 205
= 247 248
imp 249 13
all 250
imp 251 13
= 2 37
imp 253 13
= 2 242
imp 254 255
imp 252 256
all 257
imp 258 13
imp 246 259
imp 260 13
* 242 2
= 262 236
imp 263 13
all 264
imp 265 13
= 262 7
imp 267 13
all 268
imp 269 13
imp 270 13
imp 266 271
imp 272 13
imp 273 13
imp 261 274
imp 275 13
v n21
s 277
v n12
* 278 279
v n14
= 280 281
+ 55 181
* 283 283
+ 284 55
+ 198 285
* 286 286
+ 287 198
+ 205 288
* 289 289
+ 290 205
+ 193 291
* 292 292
+ 293 193
+ 279 294
* 295 295
+ 296 279
s 297
+ 298 2
v n15
s 300
* 301 236
s 302
= 299 303
imp 304 13
all 305
imp 306 13
v n19
* 2 303
+ 309 297
= 308 310
imp 311 13
all 312
imp 313 13
imp 314 13
imp 307 315
imp 316 13
+ 7 1
* 318 318
+ 319 7
+ 19 320
* 321 321
+ 322 19
+ 26 323
* 324 324
+ 325 26
+ 172 326
* 327 327
+ 328 172
+ 0 329
* 330 330
+ 331 0
s 332
+ 333 2
* 11 236
s 335
= 334 336
imp 337 13
all 338
imp 339 13
* 2 336
+ 341 332
= 308 342
imp 343 13
all 344
imp 345 13
imp 346 13
imp 340 347
imp 348 13
* 193 26
* 205 172
+ 198 7
+ 55 19
+ 181 2
+ 0 1
+ 354 355
* 356 356
+ 357 354
+ 353 358
* 359 359
+ 360 353
+ 352 361
* 362 362
+ 363 352
+ 351 364
* 365 365
+ 366 351
+ 350 367
* 368 368
+ 369 350
= 10 370
imp 371 13
imp 349 372
imp 373 13
imp 374 13
imp 317 375
imp 376 13
imp 377 13
imp 282 378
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
imp 416 13
all 417
imp 418 13
imp 276 419
imp 276 13
* 8 172
s 422
= 18 423
imp 424 13
all 425
imp 426 13
* 2 423
+ 428 1
= 0 429
imp 430 13
all 431
imp 432 13
imp 433 13
imp 427 434
imp 435 13
+ 7 5
* 437 437
+ 438 7
+ 19 439
* 440 440
+ 441 19
+ 26 442
* 443 443
+ 444 26
+ 172 445
* 446 446
+ 447 172
= 0 448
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
all 465
imp 466 13
imp 467 13
imp 436 468
imp 469 13
imp 421 470
imp 471 13
imp 420 472
imp 473 13
imp 35 474
imp 241 475
all 476
all 477
imp 478 13
imp 235 479
imp 480 13
imp 481 13
imp 234 482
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
imp 493 13
all 494
imp 495 13
imp 230 496
imp 214 497
imp 197 498
all 499
all 500
all 501
s 55
* 503 0
s 504
= 85 505
imp 506 13
all 507
imp 508 13
* 2 505
+ 510 26
= 181 511
imp 512 13
all 513
imp 514 13
imp 515 13
imp 509 516
imp 517 13
= 172 5
imp 35 467
imp 16 520
all 521
all 522
imp 523 13
imp 519 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
all 530
imp 531 13
imp 532 13
imp 518 533
imp 534 13
imp 535 13
imp 502 536
imp 537 13
imp 538 13
imp 190 539
imp 540 13
imp 541 13
imp 171 542
imp 543 13
= 39 205
imp 545 13
all 546
imp 547 13
= 39 19
imp 549 13
all 550
imp 551 13
= 247 26
imp 553 13
all 554
imp 555 13
= 2 19
imp 254 557
imp 556 558
all 559
imp 560 13
imp 552 561
imp 562 13
= 9 181
imp 564 13
all 565
imp 566 13
* 1 300
s 568
+ 569 2
= 570 66
imp 571 13
all 572
imp 573 13
+ 71 568
= 26 575
imp 576 13
all 577
imp 578 13
imp 579 13
imp 574 580
imp 581 13
imp 35 582
imp 567 583
all 584
all 585
* 173 1
s 587
= 192 588
imp 589 13
all 590
imp 591 13
* 2 588
+ 593 19
= 7 594
imp 595 13
all 596
imp 597 13
imp 598 13
imp 592 599
imp 600 13
imp 601 13
imp 586 602
imp 603 13
imp 604 13
imp 54 605
imp 606 13
imp 607 13
all 608
imp 609 13
imp 610 13
all 611
imp 612 13
* 172 1
+ 7 614
* 172 2
+ 37 616
= 615 617
imp 618 13
all 619
imp 620 13
imp 621 13
all 622
imp 623 13
imp 624 13
imp 613 625
imp 626 13
imp 627 13
all 628
imp 629 13
imp 119 13
all 631
imp 632 13
= 18 19
imp 634 13
all 635
imp 636 13
= 9 0
imp 638 13
all 639
imp 640 13
v n16
* 1 642
s 643
+ 644 2
= 645 66
imp 646 13
all 647
imp 648 13
+ 71 643
= 26 650
imp 651 13
all 652
imp 653 13
imp 654 13
imp 649 655
imp 656 13
imp 35 657
imp 641 658
all 659
all 660
* 84 1
s 662
= 192 663
imp 664 13
all 665
imp 666 13
* 2 663
+ 668 19
= 7 669
imp 670 13
all 671
imp 672 13
imp 673 13
imp 667 674
imp 675 13
imp 676 13
imp 661 677
imp 678 13
imp 679 13
imp 54 680
imp 681 13
imp 682 13
all 683
imp 684 13
imp 685 13
all 686
imp 687 13
* 0 1
+ 7 689
* 0 2
+ 37 691
= 690 692
imp 693 13
all 694
imp 695 13
imp 696 13
all 697
imp 698 13
imp 699 13
imp 688 700
imp 701 13
imp 702 13
all 703
imp 704 13
imp 705 13
imp 637 706
imp 633 707
all 708
= 39 1
imp 710 13
all 711
imp 712 13
= 247 7
imp 714 13
all 715
imp 716 13
= 2 1
imp 254 718
imp 717 719
all 720
imp 721 13
imp 713 722
imp 723 13
* 19 2
= 725 1
imp 726 13
all 727
imp 728 13
imp 729 13
+ 86 2
s 281
= 731 732
imp 733 13
all 734
imp 735 13
= 731 181
imp 737 13
all 738
imp 739 13
= 114 172
imp 741 13
all 742
imp 743 13
* 181 172
s 745
+ 746 2
= 747 301
imp 748 13
all 749
imp 750 13
= 3 181
imp 752 13
all 753
imp 754 13
= 247 642
imp 756 13
all 757
imp 758 13
= 247 0
imp 760 13
all 761
imp 762 13
imp 759 763
imp 724 764
imp 755 765
all 766
* 55 2
= 768 745
imp 769 13
all 770
imp 771 13
* 55 181
* 773 2
= 774 745
imp 775 13
all 776
imp 777 13
imp 772 778
s 320
+ 780 2
* 242 300
s 782
= 781 783
imp 784 13
all 785
imp 786 13
* 2 783
+ 788 320
= 642 789
imp 790 13
all 791
imp 792 13
imp 793 13
imp 787 794
imp 795 13
+ 0 19
* 797 797
+ 798 0
+ 181 799
* 800 800
+ 801 181
s 802
+ 803 2
* 503 1
s 805
= 804 806
imp 807 13
all 808
imp 809 13
* 2 806
+ 811 802
= 7 812
imp 813 13
all 814
imp 815 13
imp 816 13
imp 810 817
imp 818 13
imp 819 13
imp 796 820
imp 821 13
imp 822 13
all 823
imp 824 13
imp 825 13
all 826
imp 827 13
imp 828 13
all 829
imp 830 13
+ 26 19
* 832 832
+ 833 26
+ 172 834
* 835 835
+ 836 172
s 837
+ 838 2
* 205 55
s 840
* 841 1
s 842
= 839 843
imp 844 13
all 845
imp 846 13
* 2 843
+ 848 837
= 7 849
imp 850 13
all 851
imp 852 13
imp 853 13
imp 847 854
imp 855 13
imp 856 13
imp 796 857
imp 858 13
imp 859 13
all 860
imp 861 13
imp 862 13
all 863
imp 864 13
imp 865 13
all 866
imp 867 13
+ 279 2
= 869 37
imp 870 13
all 871
imp 872 13
= 7 36
imp 873 874
= 26 36
imp 876 874
v n17
* 1 878
s 879
+ 880 2
= 881 66
imp 882 13
all 883
imp 884 13
+ 71 879
= 26 886
imp 887 13
all 888
imp 889 13
imp 890 13
imp 885 891
imp 892 13
imp 35 893
imp 59 894
all 895
all 896
= 192 88
imp 898 13
all 899
imp 900 13
+ 93 19
= 7 902
imp 903 13
all 904
imp 905 13
imp 906 13
imp 901 907
imp 908 13
imp 909 13
imp 897 910
imp 911 13
imp 912 13
imp 54 913
imp 914 13
imp 915 13
all 916
imp 917 13
imp 918 13
all 919
imp 920 13
* 2 1
= 922 172
imp 923 13
imp 921 924
imp 925 13
imp 926 13
all 927
imp 928 13
= 39 279
imp 930 13
all 931
imp 932 13
imp 876 13
* 279 2
= 935 1
imp 936 13
all 937
imp 938 13
imp 939 13
imp 934 940
imp 933 941
imp 942 13
imp 929 943
imp 944 13
imp 945 13
imp 877 946
imp 947 13
imp 948 13
imp 875 949
imp 950 13
imp 951 13
all 952
imp 953 13
= 1 36
imp 873 955
= 0 36
imp 957 955
imp 567 894
all 959
all 960
imp 961 602
imp 962 13
imp 963 13
imp 54 964
imp 965 13
imp 966 13
all 967
imp 968 13
imp 969 13
all 970
imp 971 13
= 922 181
imp 973 13
imp 972 974
imp 975 13
imp 976 13
all 977
imp 978 13
imp 957 13
imp 980 940
imp 933 981
imp 982 13
imp 979 983
imp 984 13
imp 985 13
imp 958 986
imp 987 13
imp 988 13
imp 956 989
imp 990 13
imp 991 13
all 992
imp 993 13
= 1 2
imp 994 995
imp 954 996
all 997
all 998
= 19 36
imp 1000 874
= 922 26
imp 1002 13
imp 921 1003
imp 1004 13
imp 1005 13
all 1006
imp 1007 13
imp 1000 13
imp 1009 940
imp 933 1010
imp 1011 13
imp 1008 1012
imp 1013 13
imp 1014 13
imp 1001 1015
imp 1016 13
imp 1017 13
imp 875 1018
imp 1019 13
imp 1020 13
all 1021
imp 1022 13
= 172 36
imp 1024 955
= 922 0
imp 1026 13
imp 972 1027
imp 1028 13
imp 1029 13
all 1030
imp 1031 13
imp 1024 13
imp 1033 940
imp 933 1034
imp 1035 13
imp 1032 1036
imp 1037 13
imp 1038 13
imp 1025 1039
imp 1040 13
imp 1041 13
imp 956 1042
imp 1043 13
imp 1044 13
all 1045
imp 1046 13
imp 1047 995
imp 1023 1048
all 1049
all 1050
imp 1051 13
imp 999 1052
imp 1053 13
imp 868 1054
imp 831 1055
imp 779 1056
imp 767 1057
imp 751 1058
imp 744 1059
imp 740 1060
imp 736 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
imp 730 1068
imp 724 1069
imp 709 1070
imp 630 1071
imp 118 1072
imp 563 1073
imp 548 1074
imp 544 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
all 1085
imp 1086 1076
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
all 1095
all 1096
+ 732 2
v n22
s 1099
= 1098 1100
imp 1101 13
all 1102
imp 1103 13
= 1098 300
imp 1105 13
all 1106
imp 1107 13
= 114 10
imp 1109 13
all 1110
imp 1111 13
* 300 10
s 1113
+ 1114 2
v n23
s 1116
= 1115 1117
imp 1118 13
all 1119
imp 1120 13
= 3 300
imp 1122 13
all 1123
imp 1124 13
v n24
= 247 1126
imp 1127 13
all 1128
imp 1129 13
= 247 281
imp 1131 13
all 1132
imp 1133 13
imp 1130 1134
imp 724 1135
imp 1125 1136
all 1137
* 642 2
= 1139 1113
imp 1140 13
all 1141
imp 1142 13
* 642 300
* 1144 2
= 1145 1113
imp 1146 13
all 1147
imp 1148 13
imp 1143 1149
s 642
* 1151 1099
s 1152
= 781 1153
imp 1154 13
all 1155
imp 1156 13
* 2 1153
+ 1158 320
= 1116 1159
imp 1160 13
all 1161
imp 1162 13
imp 1163 13
imp 1157 1164
imp 1165 13
+ 205 198
* 1167 1167
+ 1168 205
+ 193 1169
* 1170 1170
+ 1171 193
+ 279 1172
* 1173 1173
+ 1174 279
+ 10 1175
* 1176 1176
+ 1177 10
+ 281 1178
* 1179 1179
+ 1180 281
s 1181
+ 1182 2
* 301 1
s 1184
= 1183 1185
imp 1186 13
all 1187
imp 1188 13
* 2 1185
+ 1190 1181
= 7 1191
imp 1192 13
all 1193
imp 1194 13
imp 1195 13
imp 1189 1196
imp 1197 13
imp 1198 13
imp 1166 1199
imp 1200 13
imp 1201 13
all 1202
imp 1203 13
imp 1204 13
all 1205
imp 1206 13
+ 0 837
* 1208 1208
+ 1209 0
+ 181 1210
* 1211 1211
+ 1212 181
+ 55 1213
* 1214 1214
+ 1215 55
s 1216
+ 1217 2
* 878 300
s 1219
* 1220 1
s 1221
= 1218 1222
imp 1223 13
all 1224
imp 1225 13
* 2 1222
+ 1227 1216
= 7 1228
imp 1229 13
all 1230
imp 1231 13
imp 1232 13
imp 1226 1233
imp 1234 13
imp 1235 13
imp 1166 1236
imp 1237 13
imp 1238 13
all 1239
imp 1240 13
imp 1241 13
all 1242
imp 1243 13
+ 60 2
= 1245 37
imp 1246 13
all 1247
imp 1248 13
imp 1249 874
= 55 36
imp 1251 874
v n25
* 1 1253
s 1254
+ 1255 2
= 1256 66
imp 1257 13
all 1258
imp 1259 13
+ 71 1254
= 26 1261
imp 1262 13
all 1263
imp 1264 13
imp 1265 13
imp 1260 1266
imp 1267 13
imp 35 1268
imp 59 1269
all 1270
all 1271
imp 1272 910
imp 1273 13
imp 1274 13
imp 54 1275
imp 1276 13
imp 1277 13
all 1278
imp 1279 13
imp 1280 13
all 1281
imp 1282 13
= 922 198
imp 1284 13
imp 1283 1285
imp 1286 13
imp 1287 13
all 1288
imp 1289 13
= 39 60
imp 1291 13
all 1292
imp 1293 13
imp 1251 13
* 60 2
= 1296 1
imp 1297 13
all 1298
imp 1299 13
imp 1300 13
imp 1295 1301
imp 1294 1302
imp 1303 13
imp 1290 1304
imp 1305 13
imp 1306 13
imp 1252 1307
imp 1308 13
imp 1309 13
imp 1250 1310
imp 1311 13
imp 1312 13
all 1313
imp 1314 13
imp 1249 955
= 281 36
imp 1317 955
imp 567 1269
all 1319
all 1320
imp 1321 602
imp 1322 13
imp 1323 13
imp 54 1324
imp 1325 13
imp 1326 13
all 1327
imp 1328 13
imp 1329 13
all 1330
imp 1331 13
= 922 300
imp 1333 13
imp 1332 1334
imp 1335 13
imp 1336 13
all 1337
imp 1338 13
imp 1317 13
imp 1340 1301
imp 1294 1341
imp 1342 13
imp 1339 1343
imp 1344 13
imp 1345 13
imp 1318 1346
imp 1347 13
imp 1348 13
imp 1316 1349
imp 1350 13
imp 1351 13
all 1352
imp 1353 13
imp 1354 995
imp 1315 1355
all 1356
all 1357
= 181 36
imp 1359 874
= 922 55
imp 1361 13
imp 1283 1362
imp 1363 13
imp 1364 13
all 1365
imp 1366 13
imp 1359 13
imp 1368 1301
imp 1294 1369
imp 1370 13
imp 1367 1371
imp 1372 13
imp 1373 13
imp 1360 1374
imp 1375 13
imp 1376 13
imp 1250 1377
imp 1378 13
imp 1379 13
all 1380
imp 1381 13
= 10 36
imp 1383 955
= 922 281
imp 1385 13
imp 1332 1386
imp 1387 13
imp 1388 13
all 1389
imp 1390 13
imp 1383 13
imp 1392 1301
imp 1294 1393
imp 1394 13
imp 1391 1395
imp 1396 13
imp 1397 13
imp 1384 1398
imp 1399 13
imp 1400 13
imp 1316 1401
imp 1402 13
imp 1403 13
all 1404
imp 1405 13
imp 1406 995
imp 1382 1407
all 1408
all 1409
imp 1410 13
imp 1358 1411
imp 1412 13
imp 1244 1413
imp 1207 1414
imp 1150 1415
imp 1138 1416
imp 1121 1417
imp 1112 1418
imp 1108 1419
imp 1104 1420
all 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
all 1433
all 1434
imp 730 1435
imp 724 1436
imp 709 1437
imp 630 1438
imp 118 1439
imp 563 1440
imp 548 1441
imp 544 1442
imp 1086 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
= 181 5
= 9 732
imp 1456 13
all 1457
imp 1458 13
* 1 277
s 1460
+ 1461 2
= 1462 66
imp 1463 13
all 1464
imp 1465 13
+ 71 1460
= 26 1467
imp 1468 13
all 1469
imp 1470 13
imp 1471 13
imp 1466 1472
imp 1473 13
imp 35 1474
imp 59 1475
all 1476
all 1477
imp 1478 102
imp 1479 13
imp 1480 13
imp 54 1481
imp 1482 13
imp 1483 13
all 1484
imp 1485 13
imp 1486 13
all 1487
imp 1488 13
imp 1489 150
imp 1490 13
imp 1491 13
all 1492
imp 1493 13
imp 1494 13
all 1495
imp 1496 13
imp 35 1497
imp 1459 1498
all 1499
all 1500
imp 1501 13
imp 1455 1502
imp 1503 13
imp 1504 13
all 1505
imp 1506 13
imp 1507 13
all 1508
imp 1509 13
* 37 181
s 1511
= 731 1512
imp 1513 13
all 1514
imp 1515 13
* 2 1512
+ 1517 0
= 55 1518
imp 1519 13
all 1520
imp 1521 13
imp 1522 13
imp 1516 1523
imp 1524 13
= 192 279
imp 1526 13
all 1527
imp 1528 13
* 191 205
s 1530
= 9 1531
imp 1532 13
all 1533
imp 1534 13
* 2 1531
+ 1536 7
= 193 1537
imp 1538 13
all 1539
imp 1540 13
imp 1541 13
imp 1535 1542
imp 1543 13
* 215 205
s 1545
= 18 1546
imp 1547 13
all 1548
imp 1549 13
* 2 1546
+ 1551 1
= 193 1552
imp 1553 13
all 1554
imp 1555 13
imp 1556 13
imp 1550 1557
imp 1558 13
s 308
= 9 1560
imp 1561 13
all 1562
imp 1563 13
= 262 308
imp 1565 13
all 1566
imp 1567 13
imp 1568 271
imp 1569 13
imp 1570 13
imp 261 1571
imp 1572 13
imp 1573 419
imp 1573 13
imp 1575 470
imp 1576 13
imp 1574 1577
imp 1578 13
imp 35 1579
imp 1564 1580
all 1581
all 1582
imp 1583 13
imp 235 1584
imp 1585 13
imp 1586 13
imp 234 1587
imp 1588 13
imp 1589 13
all 1590
imp 1591 13
imp 1592 13
all 1593
imp 1594 13
imp 1595 13
all 1596
imp 1597 13
imp 1598 13
all 1599
imp 1600 13
imp 1559 1601
imp 1544 1602
imp 1529 1603
all 1604
all 1605
all 1606
* 242 181
s 1608
= 174 1609
imp 1610 13
all 1611
imp 1612 13
* 2 1609
+ 1614 172
= 55 1615
imp 1616 13
all 1617
imp 1618 13
imp 1619 13
imp 1613 1620
imp 1621 13
imp 1459 520
all 1623
all 1624
imp 1625 13
imp 6 1626
imp 1627 13
imp 1628 13
all 1629
imp 1630 13
imp 1631 13
all 1632
imp 1633 13
imp 1634 13
imp 1622 1635
imp 1636 13
imp 1637 13
imp 1607 1638
imp 1639 13
imp 1640 13
imp 1525 1641
imp 1642 13
imp 1643 13
imp 1510 1644
imp 1645 13
= 39 193
imp 1647 13
all 1648
imp 1649 13
= 39 26
imp 1651 13
all 1652
imp 1653 13
= 247 172
imp 1655 13
all 1656
imp 1657 13
= 2 26
imp 254 1659
imp 1658 1660
all 1661
imp 1662 13
imp 1654 1663
imp 1664 13
= 114 19
imp 1666 13
all 1667
imp 1668 13
imp 59 658
all 1670
all 1671
imp 1672 910
imp 1673 13
imp 1674 13
imp 54 1675
imp 1676 13
imp 1677 13
all 1678
imp 1679 13
imp 1680 13
all 1681
imp 1682 13
imp 1683 700
imp 1684 13
imp 1685 13
all 1686
imp 1687 13
= 18 26
imp 1689 13
all 1690
imp 1691 13
imp 641 894
all 1693
all 1694
imp 1695 677
imp 1696 13
imp 1697 13
imp 54 1698
imp 1699 13
imp 1700 13
all 1701
imp 1702 13
imp 1703 13
all 1704
imp 1705 13
* 181 1
+ 7 1707
* 181 2
+ 37 1709
= 1708 1710
imp 1711 13
all 1712
imp 1713 13
imp 1714 13
all 1715
imp 1716 13
imp 1717 13
imp 1706 1718
imp 1719 13
imp 1720 13
all 1721
imp 1722 13
imp 1723 13
imp 1692 1724
imp 633 1725
all 1726
* 26 2
= 1728 1
imp 1729 13
all 1730
imp 1731 13
imp 1732 13
= 1098 1117
imp 1734 13
all 1735
imp 1736 13
s 1126
= 1115 1738
imp 1739 13
all 1740
imp 1741 13
= 247 1253
imp 1743 13
all 1744
imp 1745 13
imp 1746 1134
imp 724 1747
imp 1125 1748
all 1749
* 878 2
= 1751 1113
imp 1752 13
all 1753
imp 1754 13
* 1219 2
= 1756 1113
imp 1757 13
all 1758
imp 1759 13
imp 1755 1760
* 1151 1116
s 1762
= 781 1763
imp 1764 13
all 1765
imp 1766 13
* 2 1763
+ 1768 320
= 1126 1769
imp 1770 13
all 1771
imp 1772 13
imp 1773 13
imp 1767 1774
imp 1775 13
imp 1776 1199
imp 1777 13
imp 1778 13
all 1779
imp 1780 13
imp 1781 13
all 1782
imp 1783 13
imp 1776 1236
imp 1785 13
imp 1786 13
all 1787
imp 1788 13
imp 1789 13
all 1790
imp 1791 13
+ 277 2
= 1793 37
imp 1794 13
all 1795
imp 1796 13
imp 1797 874
v n26
* 1 1799
s 1800
+ 1801 2
= 1802 66
imp 1803 13
all 1804
imp 1805 13
+ 71 1800
= 26 1807
imp 1808 13
all 1809
imp 1810 13
imp 1811 13
imp 1806 1812
imp 1813 13
imp 35 1814
imp 59 1815
all 1816
all 1817
imp 1818 910
imp 1819 13
imp 1820 13
imp 54 1821
imp 1822 13
imp 1823 13
all 1824
imp 1825 13
imp 1826 13
all 1827
imp 1828 13
imp 1829 1285
imp 1830 13
imp 1831 13
all 1832
imp 1833 13
= 39 277
imp 1835 13
all 1836
imp 1837 13
* 277 2
= 1839 1
imp 1840 13
all 1841
imp 1842 13
imp 1843 13
imp 1295 1844
imp 1838 1845
imp 1846 13
imp 1834 1847
imp 1848 13
imp 1849 13
imp 1252 1850
imp 1851 13
imp 1852 13
imp 1798 1853
imp 1854 13
imp 1855 13
all 1856
imp 1857 13
imp 1797 955
imp 567 1815
all 1860
all 1861
imp 1862 602
imp 1863 13
imp 1864 13
imp 54 1865
imp 1866 13
imp 1867 13
all 1868
imp 1869 13
imp 1870 13
all 1871
imp 1872 13
imp 1873 1334
imp 1874 13
imp 1875 13
all 1876
imp 1877 13
imp 1340 1844
imp 1838 1879
imp 1880 13
imp 1878 1881
imp 1882 13
imp 1883 13
imp 1318 1884
imp 1885 13
imp 1886 13
imp 1859 1887
imp 1888 13
imp 1889 13
all 1890
imp 1891 13
imp 1892 995
imp 1858 1893
all 1894
all 1895
imp 1829 1362
imp 1897 13
imp 1898 13
all 1899
imp 1900 13
imp 1368 1844
imp 1838 1902
imp 1903 13
imp 1901 1904
imp 1905 13
imp 1906 13
imp 1360 1907
imp 1908 13
imp 1909 13
imp 1798 1910
imp 1911 13
imp 1912 13
all 1913
imp 1914 13
imp 1873 1386
imp 1916 13
imp 1917 13
all 1918
imp 1919 13
imp 1392 1844
imp 1838 1921
imp 1922 13
imp 1920 1923
imp 1924 13
imp 1925 13
imp 1384 1926
imp 1927 13
imp 1928 13
imp 1859 1929
imp 1930 13
imp 1931 13
all 1932
imp 1933 13
imp 1934 995
imp 1915 1935
all 1936
all 1937
imp 1938 13
imp 1896 1939
imp 1940 13
imp 1792 1941
imp 1784 1942
imp 1761 1943
imp 1750 1944
imp 1742 1945
imp 1112 1946
imp 1108 1947
imp 1737 1948
all 1949
all 1950
all 1951
all 1952
all 1953
all 1954
all 1955
all 1956
all 1957
all 1958
all 1959
all 1960
all 1961
all 1962
imp 1733 1963
imp 724 1964
imp 1727 1965
imp 1688 1966
imp 1669 1967
imp 1665 1968
imp 1650 1969
imp 1646 1970
imp 1086 1971
= 55 5
= 9 301
imp 1974 13
all 1975
imp 1976 13
* 1 1099
s 1978
+ 1979 2
= 1980 66
imp 1981 13
all 1982
imp 1983 13
+ 71 1978
= 26 1985
imp 1986 13
all 1987
imp 1988 13
imp 1989 13
imp 1984 1990
imp 1991 13
imp 35 1992
imp 59 1993
all 1994
all 1995
imp 1996 102
imp 1997 13
imp 1998 13
imp 54 1999
imp 2000 13
imp 2001 13
all 2002
imp 2003 13
imp 2004 13
all 2005
imp 2006 13
imp 2007 150
imp 2008 13
imp 2009 13
all 2010
imp 2011 13
imp 2012 13
all 2013
imp 2014 13
imp 35 2015
imp 1977 2016
all 2017
all 2018
imp 2019 13
imp 1973 2020
imp 2021 13
imp 2022 13
all 2023
imp 2024 13
imp 2025 13
all 2026
imp 2027 13
s 181
+ 2029 2
* 37 55
s 2031
= 2030 2032
imp 2033 13
all 2034
imp 2035 13
* 2 2032
+ 2037 181
= 198 2038
imp 2039 13
all 2040
imp 2041 13
imp 2042 13
imp 2036 2043
imp 2044 13
= 192 10
imp 2046 13
all 2047
imp 2048 13
* 191 193
s 2050
= 9 2051
imp 2052 13
all 2053
imp 2054 13
* 2 2051
+ 2056 7
= 279 2057
imp 2058 13
all 2059
imp 2060 13
imp 2061 13
imp 2055 2062
imp 2063 13
* 215 193
s 2065
= 18 2066
imp 2067 13
all 2068
imp 2069 13
* 2 2066
+ 2071 1
= 279 2072
imp 2073 13
all 2074
imp 2075 13
imp 2076 13
imp 2070 2077
imp 2078 13
s 60
= 9 2080
imp 2081 13
all 2082
imp 2083 13
= 262 60
imp 2085 13
all 2086
imp 2087 13
imp 2088 271
imp 2089 13
imp 2090 13
imp 261 2091
imp 2092 13
imp 2093 419
imp 2093 13
imp 2095 470
imp 2096 13
imp 2094 2097
imp 2098 13
imp 35 2099
imp 2084 2100
all 2101
all 2102
imp 2103 13
imp 235 2104
imp 2105 13
imp 2106 13
imp 234 2107
imp 2108 13
imp 2109 13
all 2110
imp 2111 13
imp 2112 13
all 2113
imp 2114 13
imp 2115 13
all 2116
imp 2117 13
imp 2118 13
all 2119
imp 2120 13
imp 2079 2121
imp 2064 2122
imp 2049 2123
all 2124
all 2125
all 2126
* 248 55
s 2128
= 731 2129
imp 2130 13
all 2131
imp 2132 13
* 2 2129
+ 2134 0
= 198 2135
imp 2136 13
all 2137
imp 2138 13
imp 2139 13
imp 2133 2140
imp 2141 13
imp 1977 520
all 2143
all 2144
imp 2145 13
imp 1455 2146
imp 2147 13
imp 2148 13
all 2149
imp 2150 13
imp 2151 13
all 2152
imp 2153 13
imp 2154 13
imp 2142 2155
imp 2156 13
imp 2157 13
imp 2127 2158
imp 2159 13
imp 2160 13
imp 2045 2161
imp 2162 13
imp 2163 13
imp 2028 2164
imp 2165 13
= 39 172
imp 2167 13
all 2168
imp 2169 13
= 2 172
imp 254 2171
imp 763 2172
all 2173
imp 2174 13
imp 2170 2175
imp 2176 13
imp 972 1718
imp 2178 13
imp 2179 13
all 2180
imp 2181 13
* 1 236
s 2183
+ 2184 2
= 2185 66
imp 2186 13
all 2187
imp 2188 13
+ 71 2183
= 26 2190
imp 2191 13
all 2192
imp 2193 13
imp 2194 13
imp 2189 2195
imp 2196 13
imp 35 2197
imp 641 2198
all 2199
all 2200
imp 2201 677
imp 2202 13
imp 2203 13
imp 54 2204
imp 2205 13
imp 2206 13
all 2207
imp 2208 13
imp 2209 13
all 2210
imp 2211 13
* 55 1
+ 7 2213
+ 37 768
= 2214 2215
imp 2216 13
all 2217
imp 2218 13
imp 2219 13
all 2220
imp 2221 13
imp 2222 13
imp 2212 2223
imp 2224 13
imp 2225 13
all 2226
imp 2227 13
imp 2228 13
imp 637 2229
imp 633 2230
all 2231
= 616 1
imp 2233 13
all 2234
imp 2235 13
imp 2236 13
= 1098 1738
imp 2238 13
all 2239
imp 2240 13
s 1253
= 1115 2242
imp 2243 13
all 2244
imp 2245 13
= 247 1799
imp 2247 13
all 2248
imp 2249 13
imp 2250 1134
imp 724 2251
imp 1125 2252
all 2253
* 1151 1126
s 2255
= 781 2256
imp 2257 13
all 2258
imp 2259 13
* 2 2256
+ 2261 320
= 1253 2262
imp 2263 13
all 2264
imp 2265 13
imp 2266 13
imp 2260 2267
imp 2268 13
imp 2269 1199
imp 2270 13
imp 2271 13
all 2272
imp 2273 13
imp 2274 13
all 2275
imp 2276 13
imp 2269 1236
imp 2278 13
imp 2279 13
all 2280
imp 2281 13
imp 2282 13
all 2283
imp 2284 13
+ 1099 2
= 2286 37
imp 2287 13
all 2288
imp 2289 13
imp 2290 874
v n27
* 1 2292
s 2293
+ 2294 2
= 2295 66
imp 2296 13
all 2297
imp 2298 13
+ 71 2293
= 26 2300
imp 2301 13
all 2302
imp 2303 13
imp 2304 13
imp 2299 2305
imp 2306 13
imp 35 2307
imp 59 2308
all 2309
all 2310
imp 2311 910
imp 2312 13
imp 2313 13
imp 54 2314
imp 2315 13
imp 2316 13
all 2317
imp 2318 13
imp 2319 13
all 2320
imp 2321 13
imp 2322 1285
imp 2323 13
imp 2324 13
all 2325
imp 2326 13
= 39 1099
imp 2328 13
all 2329
imp 2330 13
* 1099 2
= 2332 1
imp 2333 13
all 2334
imp 2335 13
imp 2336 13
imp 1295 2337
imp 2331 2338
imp 2339 13
imp 2327 2340
imp 2341 13
imp 2342 13
imp 1252 2343
imp 2344 13
imp 2345 13
imp 2291 2346
imp 2347 13
imp 2348 13
all 2349
imp 2350 13
imp 2290 955
imp 567 2308
all 2353
all 2354
imp 2355 602
imp 2356 13
imp 2357 13
imp 54 2358
imp 2359 13
imp 2360 13
all 2361
imp 2362 13
imp 2363 13
all 2364
imp 2365 13
imp 2366 1334
imp 2367 13
imp 2368 13
all 2369
imp 2370 13
imp 1340 2337
imp 2331 2372
imp 2373 13
imp 2371 2374
imp 2375 13
imp 2376 13
imp 1318 2377
imp 2378 13
imp 2379 13
imp 2352 2380
imp 2381 13
imp 2382 13
all 2383
imp 2384 13
imp 2385 995
imp 2351 2386
all 2387
all 2388
imp 2322 1362
imp 2390 13
imp 2391 13
all 2392
imp 2393 13
imp 1368 2337
imp 2331 2395
imp 2396 13
imp 2394 2397
imp 2398 13
imp 2399 13
imp 1360 2400
imp 2401 13
imp 2402 13
imp 2291 2403
imp 2404 13
imp 2405 13
all 2406
imp 2407 13
imp 2366 1386
imp 2409 13
imp 2410 13
all 2411
imp 2412 13
imp 1392 2337
imp 2331 2414
imp 2415 13
imp 2413 2416
imp 2417 13
imp 2418 13
imp 1384 2419
imp 2420 13
imp 2421 13
imp 2352 2422
imp 2423 13
imp 2424 13
all 2425
imp 2426 13
imp 2427 995
imp 2408 2428
all 2429
all 2430
imp 2431 13
imp 2389 2432
imp 2433 13
imp 2285 2434
imp 2277 2435
imp 1150 2436
imp 2254 2437
imp 2246 2438
imp 1112 2439
imp 1108 2440
imp 2241 2441
all 2442
all 2443
all 2444
all 2445
all 2446
all 2447
all 2448
all 2449
all 2450
all 2451
all 2452
all 2453
all 2454
all 2455
imp 2237 2456
imp 724 2457
imp 2232 2458
imp 2182 2459
imp 118 2460
imp 2177 2461
imp 933 2462
imp 2166 2463
imp 1086 2464
all 2465
= 198 5
= 9 1151
imp 2468 13
all 2469
imp 2470 13
* 1 1116
s 2472
+ 2473 2
= 2474 66
imp 2475 13
all 2476
imp 2477 13
+ 71 2472
= 26 2479
imp 2480 13
all 2481
imp 2482 13
imp 2483 13
imp 2478 2484
imp 2485 13
imp 35 2486
imp 59 2487
all 2488
all 2489
imp 2490 102
imp 2491 13
imp 2492 13
imp 54 2493
imp 2494 13
imp 2495 13
all 2496
imp 2497 13
imp 2498 13
all 2499
imp 2500 13
imp 2501 150
imp 2502 13
imp 2503 13
all 2504
imp 2505 13
imp 2506 13
all 2507
imp 2508 13
imp 35 2509
imp 2471 2510
all 2511
all 2512
imp 2513 13
imp 2467 2514
imp 2515 13
imp 2516 13
all 2517
imp 2518 13
imp 2519 13
all 2520
imp 2521 13
+ 503 2
* 37 198
s 2524
= 2523 2525
imp 2526 13
all 2527
imp 2528 13
* 2 2525
+ 2530 55
= 205 2531
imp 2532 13
all 2533
imp 2534 13
imp 2535 13
imp 2529 2536
imp 2537 13
= 192 281
imp 2539 13
all 2540
imp 2541 13
* 191 279
s 2543
= 9 2544
imp 2545 13
all 2546
imp 2547 13
* 2 2544
+ 2549 7
= 10 2550
imp 2551 13
all 2552
imp 2553 13
imp 2554 13
imp 2548 2555
imp 2556 13
* 215 279
s 2558
= 18 2559
imp 2560 13
all 2561
imp 2562 13
* 2 2559
+ 2564 1
= 10 2565
imp 2566 13
all 2567
imp 2568 13
imp 2569 13
imp 2563 2570
imp 2571 13
= 9 278
imp 2573 13
all 2574
imp 2575 13
= 262 277
imp 2577 13
all 2578
imp 2579 13
imp 2580 271
imp 2581 13
imp 2582 13
imp 261 2583
imp 2584 13
imp 2585 419
imp 2585 13
imp 2587 470
imp 2588 13
imp 2586 2589
imp 2590 13
imp 35 2591
imp 2576 2592
all 2593
all 2594
imp 2595 13
imp 235 2596
imp 2597 13
imp 2598 13
imp 234 2599
imp 2600 13
imp 2601 13
all 2602
imp 2603 13
imp 2604 13
all 2605
imp 2606 13
imp 2607 13
all 2608
imp 2609 13
imp 2610 13
all 2611
imp 2612 13
imp 2572 2613
imp 2557 2614
imp 2542 2615
all 2616
all 2617
all 2618
s 193
* 2620 198
s 2621
= 2030 2622
imp 2623 13
all 2624
imp 2625 13
* 2 2622
+ 2627 181
= 205 2628
imp 2629 13
all 2630
imp 2631 13
imp 2632 13
imp 2626 2633
imp 2634 13
imp 2471 520
all 2636
all 2637
imp 2638 13
imp 1973 2639
imp 2640 13
imp 2641 13
all 2642
imp 2643 13
imp 2644 13
all 2645
imp 2646 13
imp 2647 13
imp 2635 2648
imp 2649 13
imp 2650 13
imp 2619 2651
imp 2652 13
imp 2653 13
imp 2538 2654
imp 2655 13
imp 2656 13
imp 2522 2657
imp 2658 13
= 39 10
imp 2660 13
all 2661
imp 2662 13
imp 567 2198
all 2664
all 2665
imp 2666 602
imp 2667 13
imp 2668 13
imp 54 2669
imp 2670 13
imp 2671 13
all 2672
imp 2673 13
imp 2674 13
all 2675
imp 2676 13
imp 2677 625
imp 2678 13
imp 2679 13
all 2680
imp 2681 13
* 1 308
s 2683
+ 2684 2
= 2685 66
imp 2686 13
all 2687
imp 2688 13
+ 71 2683
= 26 2690
imp 2691 13
all 2692
imp 2693 13
imp 2694 13
imp 2689 2695
imp 2696 13
imp 35 2697
imp 641 2698
all 2699
all 2700
imp 2701 677
imp 2702 13
imp 2703 13
imp 54 2704
imp 2705 13
imp 2706 13
all 2707
imp 2708 13
imp 2709 13
all 2710
imp 2711 13
imp 2712 700
imp 2713 13
imp 2714 13
all 2715
imp 2716 13
imp 2717 13
imp 637 2718
imp 633 2719
all 2720
= 1098 2242
imp 2722 13
all 2723
imp 2724 13
s 1799
= 1115 2726
imp 2727 13
all 2728
imp 2729 13
= 247 2292
imp 2731 13
all 2732
imp 2733 13
imp 2734 1134
imp 724 2735
imp 1125 2736
all 2737
* 1151 1253
s 2739
= 781 2740
imp 2741 13
all 2742
imp 2743 13
* 2 2740
+ 2745 320
= 1799 2746
imp 2747 13
all 2748
imp 2749 13
imp 2750 13
imp 2744 2751
imp 2752 13
imp 2753 1199
imp 2754 13
imp 2755 13
all 2756
imp 2757 13
imp 2758 13
all 2759
imp 2760 13
imp 2753 1236
imp 2762 13
imp 2763 13
all 2764
imp 2765 13
imp 2766 13
all 2767
imp 2768 13
imp 2769 1413
imp 2761 2770
imp 1150 2771
imp 2738 2772
imp 2730 2773
imp 1112 2774
imp 1108 2775
imp 2725 2776
all 2777
all 2778
all 2779
all 2780
all 2781
all 2782
all 2783
all 2784
all 2785
all 2786
all 2787
all 2788
all 2789
all 2790
imp 730 2791
imp 724 2792
imp 2721 2793
imp 2682 2794
imp 118 2795
imp 563 2796
imp 2663 2797
imp 2659 2798
imp 1086 2799
all 2800
all 2801
= 205 5
s 878
= 9 2804
imp 2805 13
all 2806
imp 2807 13
* 1 1126
s 2809
+ 2810 2
= 2811 66
imp 2812 13
all 2813
imp 2814 13
+ 71 2809
= 26 2816
imp 2817 13
all 2818
imp 2819 13
imp 2820 13
imp 2815 2821
imp 2822 13
imp 35 2823
imp 59 2824
all 2825
all 2826
imp 2827 102
imp 2828 13
imp 2829 13
imp 54 2830
imp 2831 13
imp 2832 13
all 2833
imp 2834 13
imp 2835 13
all 2836
imp 2837 13
imp 2838 150
imp 2839 13
imp 2840 13
all 2841
imp 2842 13
imp 2843 13
all 2844
imp 2845 13
imp 35 2846
imp 2808 2847
all 2848
all 2849
imp 2850 13
imp 2803 2851
imp 2852 13
imp 2853 13
all 2854
imp 2855 13
imp 2856 13
all 2857
imp 2858 13
+ 242 2
* 37 205
s 2861
= 2860 2862
imp 2863 13
all 2864
imp 2865 13
* 2 2862
+ 2867 198
= 193 2868
imp 2869 13
all 2870
imp 2871 13
imp 2872 13
imp 2866 2873
imp 2874 13
= 192 300
imp 2876 13
all 2877
imp 2878 13
* 191 10
s 2880
= 9 2881
imp 2882 13
all 2883
imp 2884 13
* 2 2881
+ 2886 7
= 281 2887
imp 2888 13
all 2889
imp 2890 13
imp 2891 13
imp 2885 2892
imp 2893 13
* 215 10
s 2895
= 18 2896
imp 2897 13
all 2898
imp 2899 13
* 2 2896
+ 2901 1
= 281 2902
imp 2903 13
all 2904
imp 2905 13
imp 2906 13
imp 2900 2907
imp 2908 13
= 9 1100
imp 2910 13
all 2911
imp 2912 13
= 262 1099
imp 2914 13
all 2915
imp 2916 13
imp 2917 271
imp 2918 13
imp 2919 13
imp 261 2920
imp 2921 13
imp 2922 419
imp 2922 13
imp 2924 470
imp 2925 13
imp 2923 2926
imp 2927 13
imp 35 2928
imp 2913 2929
all 2930
all 2931
imp 2932 13
imp 235 2933
imp 2934 13
imp 2935 13
imp 234 2936
imp 2937 13
imp 2938 13
all 2939
imp 2940 13
imp 2941 13
all 2942
imp 2943 13
imp 2944 13
all 2945
imp 2946 13
imp 2947 13
all 2948
imp 2949 13
imp 2909 2950
imp 2894 2951
imp 2879 2952
all 2953
all 2954
all 2955
s 279
* 2957 205
s 2958
= 85 2959
imp 2960 13
all 2961
imp 2962 13
* 2 2959
+ 2964 26
= 193 2965
imp 2966 13
all 2967
imp 2968 13
imp 2969 13
imp 2963 2970
imp 2971 13
imp 2808 520
all 2973
all 2974
imp 2975 13
imp 519 2976
imp 2977 13
imp 2978 13
all 2979
imp 2980 13
imp 2981 13
all 2982
imp 2983 13
imp 2984 13
imp 2972 2985
imp 2986 13
imp 2987 13
imp 2956 2988
imp 2989 13
imp 2990 13
imp 2875 2991
imp 2992 13
imp 2993 13
imp 2859 2994
imp 2995 13
= 39 281
imp 2997 13
all 2998
imp 2999 13
imp 567 2698
all 3001
all 3002
imp 3003 602
imp 3004 13
imp 3005 13
imp 54 3006
imp 3007 13
imp 3008 13
all 3009
imp 3010 13
imp 3011 13
all 3012
imp 3013 13
imp 3014 625
imp 3015 13
imp 3016 13
all 3017
imp 3018 13
imp 641 80
all 3020
all 3021
imp 3022 677
imp 3023 13
imp 3024 13
imp 54 3025
imp 3026 13
imp 3027 13
all 3028
imp 3029 13
imp 3030 13
all 3031
imp 3032 13
imp 3033 700
imp 3034 13
imp 3035 13
all 3036
imp 3037 13
imp 3038 13
imp 637 3039
imp 633 3040
all 3041
= 1098 2726
imp 3043 13
all 3044
imp 3045 13
s 2292
= 1115 3047
imp 3048 13
all 3049
imp 3050 13
v n28
= 247 3052
imp 3053 13
all 3054
imp 3055 13
imp 3056 1134
imp 724 3057
imp 1125 3058
all 3059
* 1151 1799
s 3061
= 781 3062
imp 3063 13
all 3064
imp 3065 13
* 2 3062
+ 3067 320
= 2292 3068
imp 3069 13
all 3070
imp 3071 13
imp 3072 13
imp 3066 3073
imp 3074 13
imp 3075 1199
imp 3076 13
imp 3077 13
all 3078
imp 3079 13
imp 3080 13
all 3081
imp 3082 13
imp 3075 1236
imp 3084 13
imp 3085 13
all 3086
imp 3087 13
imp 3088 13
all 3089
imp 3090 13
imp 3091 1413
imp 3083 3092
imp 1150 3093
imp 3060 3094
imp 3051 3095
imp 1112 3096
imp 1108 3097
imp 3046 3098
all 3099
all 3100
all 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
imp 730 3113
imp 724 3114
imp 3042 3115
imp 3019 3116
imp 118 3117
imp 563 3118
imp 3000 3119
imp 2996 3120
imp 1086 3121
all 3122
all 3123
all 3124
imp 1272 102
imp 3126 13
imp 3127 13
imp 54 3128
imp 3129 13
imp 3130 13
all 3131
imp 3132 13
imp 3133 13
all 3134
imp 3135 13
imp 3136 150
imp 3137 13
imp 3138 13
all 3139
imp 3140 13
imp 3141 13
all 3142
imp 3143 13
imp 35 3144
imp 241 3145
all 3146
all 3147
imp 3148 13
imp 6 3149
imp 3150 13
imp 3151 13
all 3152
imp 3153 13
imp 3154 13
all 3155
imp 3156 13
* 37 193
s 3158
= 174 3159
imp 3160 13
all 3161
imp 3162 13
* 2 3159
+ 3164 172
= 279 3165
imp 3166 13
all 3167
imp 3168 13
imp 3169 13
imp 3163 3170
imp 3171 13
= 192 642
imp 3173 13
all 3174
imp 3175 13
* 191 281
s 3177
= 9 3178
imp 3179 13
all 3180
imp 3181 13
* 2 3178
+ 3183 7
= 300 3184
imp 3185 13
all 3186
imp 3187 13
imp 3188 13
imp 3182 3189
imp 3190 13
* 215 281
s 3192
= 18 3193
imp 3194 13
all 3195
imp 3196 13
* 2 3193
+ 3198 1
= 300 3199
imp 3200 13
all 3201
imp 3202 13
imp 3203 13
imp 3197 3204
imp 3205 13
= 9 1117
imp 3207 13
all 3208
imp 3209 13
= 262 1116
imp 3211 13
all 3212
imp 3213 13
imp 3214 271
imp 3215 13
imp 3216 13
imp 261 3217
imp 3218 13
imp 3219 419
imp 3219 13
imp 3221 470
imp 3222 13
imp 3220 3223
imp 3224 13
imp 35 3225
imp 3210 3226
all 3227
all 3228
imp 3229 13
imp 235 3230
imp 3231 13
imp 3232 13
imp 234 3233
imp 3234 13
imp 3235 13
all 3236
imp 3237 13
imp 3238 13
all 3239
imp 3240 13
imp 3241 13
all 3242
imp 3243 13
imp 3244 13
all 3245
imp 3246 13
imp 3206 3247
imp 3191 3248
imp 3176 3249
all 3250
all 3251
all 3252
* 11 193
s 3254
= 85 3255
imp 3256 13
all 3257
imp 3258 13
* 2 3255
+ 3260 26
= 279 3261
imp 3262 13
all 3263
imp 3264 13
imp 3265 13
imp 3259 3266
imp 3267 13
imp 241 520
all 3269
all 3270
imp 3271 13
imp 519 3272
imp 3273 13
imp 3274 13
all 3275
imp 3276 13
imp 3277 13
all 3278
imp 3279 13
imp 3280 13
imp 3268 3281
imp 3282 13
imp 3283 13
imp 3253 3284
imp 3285 13
imp 3286 13
imp 3172 3287
imp 3288 13
imp 3289 13
imp 3157 3290
imp 3291 13
= 39 300
imp 3293 13
all 3294
imp 3295 13
imp 567 80
all 3297
all 3298
imp 3299 602
imp 3300 13
imp 3301 13
imp 54 3302
imp 3303 13
imp 3304 13
all 3305
imp 3306 13
imp 3307 13
all 3308
imp 3309 13
imp 3310 625
imp 3311 13
imp 3312 13
all 3313
imp 3314 13
imp 641 1475
all 3316
all 3317
imp 3318 677
imp 3319 13
imp 3320 13
imp 54 3321
imp 3322 13
imp 3323 13
all 3324
imp 3325 13
imp 3326 13
all 3327
imp 3328 13
imp 3329 700
imp 3330 13
imp 3331 13
all 3332
imp 3333 13
imp 3334 13
imp 637 3335
imp 633 3336
all 3337
= 1098 3047
imp 3339 13
all 3340
imp 3341 13
s 3052
= 1115 3343
imp 3344 13
all 3345
imp 3346 13
v n29
= 247 3348
imp 3349 13
all 3350
imp 3351 13
imp 3352 1134
imp 724 3353
imp 1125 3354
all 3355
* 1151 2292
s 3357
= 781 3358
imp 3359 13
all 3360
imp 3361 13
* 2 3358
+ 3363 320
= 3052 3364
imp 3365 13
all 3366
imp 3367 13
imp 3368 13
imp 3362 3369
imp 3370 13
imp 3371 1199
imp 3372 13
imp 3373 13
all 3374
imp 3375 13
imp 3376 13
all 3377
imp 3378 13
imp 3371 1236
imp 3380 13
imp 3381 13
all 3382
imp 3383 13
imp 3384 13
all 3385
imp 3386 13
imp 3387 1413
imp 3379 3388
imp 1150 3389
imp 3356 3390
imp 3347 3391
imp 1112 3392
imp 1108 3393
imp 3342 3394
all 3395
all 3396
all 3397
all 3398
all 3399
all 3400
all 3401
all 3402
all 3403
all 3404
all 3405
all 3406
all 3407
all 3408
imp 730 3409
imp 724 3410
imp 3338 3411
imp 3315 3412
imp 118 3413
imp 563 3414
imp 3296 3415
imp 3292 3416
imp 1086 3417
all 3418
all 3419
all 3420
all 3421
imp 1818 102
imp 3423 13
imp 3424 13
imp 54 3425
imp 3426 13
imp 3427 13
all 3428
imp 3429 13
imp 3430 13
all 3431
imp 3432 13
imp 3433 150
imp 3434 13
imp 3435 13
all 3436
imp 3437 13
imp 3438 13
all 3439
imp 3440 13
imp 35 3441
imp 1564 3442
all 3443
all 3444
imp 3445 13
imp 6 3446
imp 3447 13
imp 3448 13
all 3449
imp 3450 13
imp 3451 13
all 3452
imp 3453 13
= 10 183
imp 3455 13
all 3456
imp 3457 13
imp 3458 13
imp 180 3459
imp 3460 13
= 192 878
imp 3462 13
all 3463
imp 3464 13
= 642 207
imp 3466 13
all 3467
imp 3468 13
imp 3469 13
imp 204 3470
imp 3471 13
= 642 223
imp 3473 13
all 3474
imp 3475 13
imp 3476 13
imp 221 3477
imp 3478 13
= 9 1738
imp 3480 13
all 3481
imp 3482 13
= 262 1126
imp 3484 13
all 3485
imp 3486 13
imp 3487 271
imp 3488 13
imp 3489 13
imp 261 3490
imp 3491 13
imp 3492 419
imp 3492 13
imp 3494 470
imp 3495 13
imp 3493 3496
imp 3497 13
imp 35 3498
imp 3483 3499
all 3500
all 3501
imp 3502 13
imp 235 3503
imp 3504 13
imp 3505 13
imp 234 3506
imp 3507 13
imp 3508 13
all 3509
imp 3510 13
imp 3511 13
all 3512
imp 3513 13
imp 3514 13
all 3515
imp 3516 13
imp 3517 13
all 3518
imp 3519 13
imp 3479 3520
imp 3472 3521
imp 3465 3522
all 3523
all 3524
all 3525
* 732 0
s 3527
= 85 3528
imp 3529 13
all 3530
imp 3531 13
* 2 3528
+ 3533 26
= 10 3534
imp 3535 13
all 3536
imp 3537 13
imp 3538 13
imp 3532 3539
imp 3540 13
imp 1564 520
all 3542
all 3543
imp 3544 13
imp 519 3545
imp 3546 13
imp 3547 13
all 3548
imp 3549 13
imp 3550 13
all 3551
imp 3552 13
imp 3553 13
imp 3541 3554
imp 3555 13
imp 3556 13
imp 3526 3557
imp 3558 13
imp 3559 13
imp 3461 3560
imp 3561 13
imp 3562 13
imp 3454 3563
imp 3564 13
= 39 642
imp 3566 13
all 3567
imp 3568 13
imp 567 1475
all 3570
all 3571
imp 3572 602
imp 3573 13
imp 3574 13
imp 54 3575
imp 3576 13
imp 3577 13
all 3578
imp 3579 13
imp 3580 13
all 3581
imp 3582 13
imp 3583 625
imp 3584 13
imp 3585 13
all 3586
imp 3587 13
imp 641 1993
all 3589
all 3590
imp 3591 677
imp 3592 13
imp 3593 13
imp 54 3594
imp 3595 13
imp 3596 13
all 3597
imp 3598 13
imp 3599 13
all 3600
imp 3601 13
imp 3602 700
imp 3603 13
imp 3604 13
all 3605
imp 3606 13
imp 3607 13
imp 637 3608
imp 633 3609
all 3610
= 1098 3343
imp 3612 13
all 3613
imp 3614 13
s 3348
= 1115 3616
imp 3617 13
all 3618
imp 3619 13
v n30
= 247 3621
imp 3622 13
all 3623
imp 3624 13
imp 3625 1134
imp 724 3626
imp 1125 3627
all 3628
= 3348 1159
imp 3630 13
all 3631
imp 3632 13
imp 3633 13
imp 1157 3634
imp 3635 13
imp 3636 1199
imp 3637 13
imp 3638 13
all 3639
imp 3640 13
imp 3641 13
all 3642
imp 3643 13
imp 3636 1236
imp 3645 13
imp 3646 13
all 3647
imp 3648 13
imp 3649 13
all 3650
imp 3651 13
imp 3652 1413
imp 3644 3653
imp 1150 3654
imp 3629 3655
imp 3620 3656
imp 1112 3657
imp 1108 3658
imp 3615 3659
all 3660
all 3661
all 3662
all 3663
all 3664
all 3665
all 3666
all 3667
all 3668
all 3669
all 3670
all 3671
all 3672
all 3673
imp 730 3674
imp 724 3675
imp 3611 3676
imp 3588 3677
imp 118 3678
imp 563 3679
imp 3569 3680
imp 3565 3681
imp 1086 3682
all 3683
all 3684
all 3685
all 3686
all 3687
imp 2311 102
imp 3689 13
imp 3690 13
imp 54 3691
imp 3692 13
imp 3693 13
all 3694
imp 3695 13
imp 3696 13
all 3697
imp 3698 13
imp 3699 150
imp 3700 13
imp 3701 13
all 3702
imp 3703 13
imp 3704 13
all 3705
imp 3706 13
imp 35 3707
imp 2084 3708
all 3709
all 3710
imp 3711 13
imp 6 3712
imp 3713 13
imp 3714 13
all 3715
imp 3716 13
imp 3717 13
all 3718
imp 3719 13
= 192 236
imp 3721 13
all 3722
imp 3723 13
= 9 2242
imp 3725 13
all 3726
imp 3727 13
= 262 1253
imp 3729 13
all 3730
imp 3731 13
imp 3732 271
imp 3733 13
imp 3734 13
imp 261 3735
imp 3736 13
imp 3737 419
imp 3737 13
imp 3739 470
imp 3740 13
imp 3738 3741
imp 3742 13
imp 35 3743
imp 3728 3744
all 3745
all 3746
imp 3747 13
imp 235 3748
imp 3749 13
imp 3750 13
imp 234 3751
imp 3752 13
imp 3753 13
all 3754
imp 3755 13
imp 3756 13
all 3757
imp 3758 13
imp 3759 13
all 3760
imp 3761 13
imp 3762 13
all 3763
imp 3764 13
imp 230 3765
imp 214 3766
imp 3724 3767
all 3768
all 3769
all 3770
* 301 0
s 3772
= 85 3773
imp 3774 13
all 3775
imp 3776 13
* 2 3773
+ 3778 26
= 181 3779
imp 3780 13
all 3781
imp 3782 13
imp 3783 13
imp 3777 3784
imp 3785 13
imp 2084 520
all 3787
all 3788
imp 3789 13
imp 519 3790
imp 3791 13
imp 3792 13
all 3793
imp 3794 13
imp 3795 13
all 3796
imp 3797 13
imp 3798 13
imp 3786 3799
imp 3800 13
imp 3801 13
imp 3771 3802
imp 3803 13
imp 3804 13
imp 190 3805
imp 3806 13
imp 3807 13
imp 3720 3808
imp 3809 13
= 39 878
imp 3811 13
all 3812
imp 3813 13
imp 567 1993
all 3815
all 3816
imp 3817 602
imp 3818 13
imp 3819 13
imp 54 3820
imp 3821 13
imp 3822 13
all 3823
imp 3824 13
imp 3825 13
all 3826
imp 3827 13
imp 3828 625
imp 3829 13
imp 3830 13
all 3831
imp 3832 13
imp 641 2487
all 3834
all 3835
imp 3836 677
imp 3837 13
imp 3838 13
imp 54 3839
imp 3840 13
imp 3841 13
all 3842
imp 3843 13
imp 3844 13
all 3845
imp 3846 13
imp 3847 700
imp 3848 13
imp 3849 13
all 3850
imp 3851 13
imp 3852 13
imp 637 3853
imp 633 3854
all 3855
= 1098 3616
imp 3857 13
all 3858
imp 3859 13
s 3621
= 1115 3861
imp 3862 13
all 3863
imp 3864 13
v n31
= 247 3866
imp 3867 13
all 3868
imp 3869 13
imp 3870 1134
imp 724 3871
imp 1125 3872
all 3873
imp 3874 1416
imp 3865 3875
imp 1112 3876
imp 1108 3877
imp 3860 3878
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
imp 730 3893
imp 724 3894
imp 3856 3895
imp 3833 3896
imp 118 3897
imp 563 3898
imp 3814 3899
imp 3810 3900
imp 1086 3901
all 3902
all 3903
all 3904
all 3905
all 3906
all 3907
* 1 3052
s 3909
+ 3910 2
= 3911 66
imp 3912 13
all 3913
imp 3914 13
+ 71 3909
= 26 3916
imp 3917 13
all 3918
imp 3919 13
imp 3920 13
imp 3915 3921
imp 3922 13
imp 35 3923
imp 59 3924
all 3925
all 3926
imp 3927 102
imp 3928 13
imp 3929 13
imp 54 3930
imp 3931 13
imp 3932 13
all 3933
imp 3934 13
imp 3935 13
all 3936
imp 3937 13
imp 3938 150
imp 3939 13
imp 3940 13
all 3941
imp 3942 13
imp 3943 13
all 3944
imp 3945 13
imp 35 3946
imp 2576 3947
all 3948
all 3949
imp 3950 13
imp 6 3951
imp 3952 13
imp 3953 13
all 3954
imp 3955 13
imp 3956 13
all 3957
imp 3958 13
= 9 2726
imp 3960 13
all 3961
imp 3962 13
= 262 1799
imp 3964 13
all 3965
imp 3966 13
imp 3967 271
imp 3968 13
imp 3969 13
imp 261 3970
imp 3971 13
imp 3972 419
imp 3972 13
imp 3974 470
imp 3975 13
imp 3973 3976
imp 3977 13
imp 35 3978
imp 3963 3979
all 3980
all 3981
imp 3982 13
imp 235 3983
imp 3984 13
imp 3985 13
imp 234 3986
imp 3987 13
imp 3988 13
all 3989
imp 3990 13
imp 3991 13
all 3992
imp 3993 13
imp 3994 13
all 3995
imp 3996 13
imp 3997 13
all 3998
imp 3999 13
imp 230 4000
imp 214 4001
imp 197 4002
all 4003
all 4004
all 4005
imp 2576 520
all 4007
all 4008
imp 4009 13
imp 519 4010
imp 4011 13
imp 4012 13
all 4013
imp 4014 13
imp 4015 13
all 4016
imp 4017 13
imp 4018 13
imp 518 4019
imp 4020 13
imp 4021 13
imp 4006 4022
imp 4023 13
imp 4024 13
imp 190 4025
imp 4026 13
imp 4027 13
imp 3959 4028
imp 4029 13
= 39 236
imp 4031 13
all 4032
imp 4033 13
imp 567 2487
all 4035
all 4036
imp 4037 602
imp 4038 13
imp 4039 13
imp 54 4040
imp 4041 13
imp 4042 13
all 4043
imp 4044 13
imp 4045 13
all 4046
imp 4047 13
imp 4048 625
imp 4049 13
imp 4050 13
all 4051
imp 4052 13
imp 641 2824
all 4054
all 4055
imp 4056 677
imp 4057 13
imp 4058 13
imp 54 4059
imp 4060 13
imp 4061 13
all 4062
imp 4063 13
imp 4064 13
all 4065
imp 4066 13
imp 4067 700
imp 4068 13
imp 4069 13
all 4070
imp 4071 13
imp 4072 13
imp 637 4073
imp 633 4074
all 4075
s 3866
= 1115 4077
imp 4078 13
all 4079
imp 4080 13
v n32
= 247 4082
imp 4083 13
all 4084
imp 4085 13
imp 4086 1134
imp 724 4087
imp 1125 4088
all 4089
imp 4090 1416
imp 4081 4091
imp 1112 4092
imp 1108 4093
imp 1104 4094
all 4095
all 4096
all 4097
all 4098
all 4099
all 4100
all 4101
all 4102
all 4103
all 4104
all 4105
all 4106
all 4107
all 4108
imp 730 4109
imp 724 4110
imp 4076 4111
imp 4053 4112
imp 118 4113
imp 563 4114
imp 4034 4115
imp 4030 4116
imp 1086 4117
all 4118
all 4119
all 4120
all 4121
all 4122
all 4123
all 4124
* 1 3348
s 4126
+ 4127 2
= 4128 66
imp 4129 13
all 4130
imp 4131 13
+ 71 4126
= 26 4133
imp 4134 13
all 4135
imp 4136 13
imp 4137 13
imp 4132 4138
imp 4139 13
imp 35 4140
imp 59 4141
all 4142
all 4143
imp 4144 102
imp 4145 13
imp 4146 13
imp 54 4147
imp 4148 13
imp 4149 13
all 4150
imp 4151 13
imp 4152 13
all 4153
imp 4154 13
imp 4155 150
imp 4156 13
imp 4157 13
all 4158
imp 4159 13
imp 4160 13
all 4161
imp 4162 13
imp 35 4163
imp 16 4164
all 4165
all 4166
imp 4167 13
imp 6 4168
imp 4169 13
imp 4170 13
all 4171
imp 4172 13
imp 4173 13
all 4174
imp 4175 13
imp 4176 542
imp 4177 13
= 39 308
imp 4179 13
all 4180
imp 4181 13
imp 567 2824
all 4183
all 4184
imp 4185 602
imp 4186 13
imp 4187 13
imp 54 4188
imp 4189 13
imp 4190 13
all 4191
imp 4192 13
imp 4193 13
all 4194
imp 4195 13
imp 4196 625
imp 4197 13
imp 4198 13
all 4199
imp 4200 13
imp 641 1269
all 4202
all 4203
imp 4204 677
imp 4205 13
imp 4206 13
imp 54 4207
imp 4208 13
imp 4209 13
all 4210
imp 4211 13
imp 4212 13
all 4213
imp 4214 13
imp 4215 700
imp 4216 13
imp 4217 13
all 4218
imp 4219 13
imp 4220 13
imp 637 4221
imp 633 4222
all 4223
imp 4224 1437
imp 4201 4225
imp 118 4226
imp 563 4227
imp 4182 4228
imp 4178 4229
imp 1086 4230
all 4231
all 4232
all 4233
all 4234
all 4235
all 4236
all 4237
all 4238
hyp
spec 1453 198 4240
spec 4239 55 4241
spec 4125 181 4242
spec 3908 0 4243
spec 3688 172 4244
spec 3422 26 4245
spec 3125 19 4246
spec 2802 7 4247
spec 2466 1 4248
spec 1972 2 4249
mp 1086 4250 4240
gen 4251
gen 4252
gen 4253
gen 4254
gen 4255
gen 4256
gen 4257
gen 4258
gen 4259
gen 4260
intro 4261
intro 4262
* 2804 1116
s 4264
= 781 4265
imp 4266 13
all 4267
imp 4268 13
* 2 4265
+ 4270 320
= 1126 4271
imp 4272 13
all 4273
imp 4274 13
imp 4275 13
imp 4269 4276
imp 4277 13
* 353 353
+ 4279 55
+ 198 4280
* 4281 4281
+ 4282 198
s 4283
+ 4284 2
* 236 642
s 4286
* 4287 1
s 4288
= 4285 4289
imp 4290 13
all 4291
imp 4292 13
* 2 4289
+ 4294 4283
= 7 4295
imp 4296 13
all 4297
imp 4298 13
imp 4299 13
imp 4293 4300
imp 4301 13
imp 4302 13
imp 4278 4303
imp 4304 13
imp 4305 13
all 4306
imp 4307 13
imp 4308 13
all 4309
imp 4310 13
imp 4311 13
all 4312
imp 4313 13
+ 281 19
* 4315 4315
+ 4316 281
+ 300 4317
* 4318 4318
+ 4319 300
s 4320
+ 4321 2
* 1151 1
s 4323
= 4322 4324
imp 4325 13
all 4326
imp 4327 13
* 2 4324
+ 4329 4320
= 7 4330
imp 4331 13
all 4332
imp 4333 13
imp 4334 13
imp 4328 4335
imp 4336 13
imp 4337 13
imp 4278 4338
imp 4339 13
imp 4340 13
all 4341
imp 4342 13
imp 4343 13
all 4344
imp 4345 13
imp 4346 13
all 4347
imp 4348 13
+ 301 2
= 4350 1117
imp 4351 13
all 4352
imp 4353 13
= 4350 642
imp 4355 13
all 4356
imp 4357 13
= 114 281
imp 4359 13
all 4360
imp 4361 13
* 642 281
s 4363
+ 4364 2
= 4365 1738
imp 4366 13
all 4367
imp 4368 13
= 3 642
imp 4370 13
all 4371
imp 4372 13
= 247 300
imp 4374 13
all 4375
imp 4376 13
imp 1746 4377
imp 724 4378
imp 4373 4379
all 4380
= 1751 4363
imp 4382 13
all 4383
imp 4384 13
* 878 642
* 4386 2
= 4387 4363
imp 4388 13
all 4389
imp 4390 13
imp 4385 4391
* 237 1126
s 4393
= 781 4394
imp 4395 13
all 4396
imp 4397 13
* 2 4394
+ 4399 320
= 1253 4400
imp 4401 13
all 4402
imp 4403 13
imp 4404 13
imp 4398 4405
imp 4406 13
+ 300 19
* 4408 4408
+ 4409 300
+ 642 4410
* 4411 4411
+ 4412 642
s 4413
+ 4414 2
* 2804 1
s 4416
= 4415 4417
imp 4418 13
all 4419
imp 4420 13
* 2 4417
+ 4422 4413
= 7 4423
imp 4424 13
all 4425
imp 4426 13
imp 4427 13
imp 4421 4428
imp 4429 13
imp 4430 13
imp 4407 4431
imp 4432 13
imp 4433 13
all 4434
imp 4435 13
imp 4436 13
all 4437
imp 4438 13
imp 4439 13
all 4440
imp 4441 13
+ 205 834
* 4443 4443
+ 4444 205
s 4445
+ 4446 2
* 308 878
s 4448
* 4449 1
s 4450
= 4447 4451
imp 4452 13
all 4453
imp 4454 13
* 2 4451
+ 4456 4445
= 7 4457
imp 4458 13
all 4459
imp 4460 13
imp 4461 13
imp 4455 4462
imp 4463 13
imp 4464 13
imp 4407 4465
imp 4466 13
imp 4467 13
all 4468
imp 4469 13
imp 4470 13
all 4471
imp 4472 13
imp 4473 13
all 4474
imp 4475 13
= 198 36
imp 4477 874
= 922 205
imp 4479 13
imp 1829 4480
imp 4481 13
imp 4482 13
all 4483
imp 4484 13
imp 4477 13
imp 4486 1844
imp 1838 4487
imp 4488 13
imp 4485 4489
imp 4490 13
imp 4491 13
imp 4478 4492
imp 4493 13
imp 4494 13
imp 1798 4495
imp 4496 13
imp 4497 13
all 4498
imp 4499 13
= 300 36
imp 4501 955
= 922 642
imp 4503 13
imp 1873 4504
imp 4505 13
imp 4506 13
all 4507
imp 4508 13
imp 4501 13
imp 4510 1844
imp 1838 4511
imp 4512 13
imp 4509 4513
imp 4514 13
imp 4515 13
imp 4502 4516
imp 4517 13
imp 4518 13
imp 1859 4519
imp 4520 13
imp 4521 13
all 4522
imp 4523 13
imp 4524 995
imp 4500 4525
all 4526
all 4527
imp 1829 1003
imp 4529 13
imp 4530 13
all 4531
imp 4532 13
imp 1009 1844
imp 1838 4534
imp 4535 13
imp 4533 4536
imp 4537 13
imp 4538 13
imp 1001 4539
imp 4540 13
imp 4541 13
imp 1798 4542
imp 4543 13
imp 4544 13
all 4545
imp 4546 13
imp 4547 1893
all 4548
all 4549
imp 4550 13
imp 4528 4551
imp 4552 13
imp 4476 4553
imp 4442 4554
imp 4392 4555
imp 4381 4556
imp 4369 4557
imp 4362 4558
imp 4358 4559
imp 4354 4560
+ 1151 2
= 4562 1738
imp 4563 13
all 4564
imp 4565 13
= 4562 878
imp 4567 13
all 4568
imp 4569 13
= 114 300
imp 4571 13
all 4572
imp 4573 13
+ 1220 2
= 4575 2242
imp 4576 13
all 4577
imp 4578 13
= 3 878
imp 4580 13
all 4581
imp 4582 13
imp 2250 759
imp 724 4584
imp 4583 4585
all 4586
* 236 2
= 4588 1219
imp 4589 13
all 4590
imp 4591 13
* 236 878
* 4593 2
= 4594 1219
imp 4595 13
all 4596
imp 4597 13
imp 4592 4598
* 1560 1253
s 4600
= 781 4601
imp 4602 13
all 4603
imp 4604 13
* 2 4601
+ 4606 320
= 1799 4607
imp 4608 13
all 4609
imp 4610 13
imp 4611 13
imp 4605 4612
imp 4613 13
+ 642 19
* 4615 4615
+ 4616 642
+ 878 4617
* 4618 4618
+ 4619 878
s 4620
+ 4621 2
* 237 1
s 4623
= 4622 4624
imp 4625 13
all 4626
imp 4627 13
* 2 4624
+ 4629 4620
= 7 4630
imp 4631 13
all 4632
imp 4633 13
imp 4634 13
imp 4628 4635
imp 4636 13
imp 4637 13
imp 4614 4638
imp 4639 13
imp 4640 13
all 4641
imp 4642 13
imp 4643 13
all 4644
imp 4645 13
imp 4646 13
all 4647
imp 4648 13
* 60 236
s 4650
* 4651 1
s 4652
= 839 4653
imp 4654 13
all 4655
imp 4656 13
* 2 4653
+ 4658 837
= 7 4659
imp 4660 13
all 4661
imp 4662 13
imp 4663 13
imp 4657 4664
imp 4665 13
imp 4666 13
imp 4614 4667
imp 4668 13
imp 4669 13
all 4670
imp 4671 13
imp 4672 13
all 4673
imp 4674 13
imp 4675 13
all 4676
imp 4677 13
imp 2322 924
imp 4679 13
imp 4680 13
all 4681
imp 4682 13
imp 934 2337
imp 2331 4684
imp 4685 13
imp 4683 4686
imp 4687 13
imp 4688 13
imp 877 4689
imp 4690 13
imp 4691 13
imp 2291 4692
imp 4693 13
imp 4694 13
all 4695
imp 4696 13
= 642 36
imp 4698 955
= 922 878
imp 4700 13
imp 2366 4701
imp 4702 13
imp 4703 13
all 4704
imp 4705 13
imp 4698 13
imp 4707 2337
imp 2331 4708
imp 4709 13
imp 4706 4710
imp 4711 13
imp 4712 13
imp 4699 4713
imp 4714 13
imp 4715 13
imp 2352 4716
imp 4717 13
imp 4718 13
all 4719
imp 4720 13
imp 4721 995
imp 4697 4722
all 4723
all 4724
imp 2322 1003
imp 4726 13
imp 4727 13
all 4728
imp 4729 13
imp 1009 2337
imp 2331 4731
imp 4732 13
imp 4730 4733
imp 4734 13
imp 4735 13
imp 1001 4736
imp 4737 13
imp 4738 13
imp 2291 4739
imp 4740 13
imp 4741 13
all 4742
imp 4743 13
imp 2366 4504
imp 4745 13
imp 4746 13
all 4747
imp 4748 13
imp 4510 2337
imp 2331 4750
imp 4751 13
imp 4749 4752
imp 4753 13
imp 4754 13
imp 4502 4755
imp 4756 13
imp 4757 13
imp 2352 4758
imp 4759 13
imp 4760 13
all 4761
imp 4762 13
imp 4763 995
imp 4744 4764
all 4765
all 4766
imp 4767 13
imp 4725 4768
imp 4769 13
imp 4678 4770
imp 4649 4771
imp 4599 4772
imp 4587 4773
imp 4579 4774
imp 4574 4775
imp 4570 4776
imp 4566 4777
all 4778
+ 2804 2
= 4780 2242
imp 4781 13
all 4782
imp 4783 13
= 4780 236
imp 4785 13
all 4786
imp 4787 13
= 114 642
imp 4789 13
all 4790
imp 4791 13
+ 4287 2
= 4793 2726
imp 4794 13
all 4795
imp 4796 13
= 3 236
imp 4798 13
all 4799
imp 4800 13
= 247 878
imp 4802 13
all 4803
imp 4804 13
imp 2734 4805
imp 724 4806
imp 4801 4807
all 4808
* 308 2
= 4810 4286
imp 4811 13
all 4812
imp 4813 13
* 308 236
* 4815 2
= 4816 4286
imp 4817 13
all 4818
imp 4819 13
imp 4814 4820
* 2080 1799
s 4822
= 781 4823
imp 4824 13
all 4825
imp 4826 13
* 2 4823
+ 4828 320
= 2292 4829
imp 4830 13
all 4831
imp 4832 13
imp 4833 13
imp 4827 4834
imp 4835 13
+ 236 799
* 4837 4837
+ 4838 236
s 4839
+ 4840 2
* 1560 1
s 4842
= 4841 4843
imp 4844 13
all 4845
imp 4846 13
* 2 4843
+ 4848 4839
= 7 4849
imp 4850 13
all 4851
imp 4852 13
imp 4853 13
imp 4847 4854
imp 4855 13
imp 4856 13
imp 4836 4857
imp 4858 13
imp 4859 13
all 4860
imp 4861 13
imp 4862 13
all 4863
imp 4864 13
imp 4865 13
all 4866
imp 4867 13
* 277 308
s 4869
* 4870 1
s 4871
= 839 4872
imp 4873 13
all 4874
imp 4875 13
* 2 4872
+ 4877 837
= 7 4878
imp 4879 13
all 4880
imp 4881 13
imp 4882 13
imp 4876 4883
imp 4884 13
imp 4885 13
imp 4836 4886
imp 4887 13
imp 4888 13
all 4889
imp 4890 13
imp 4891 13
all 4892
imp 4893 13
imp 4894 13
all 4895
imp 4896 13
+ 1116 2
= 4898 37
imp 4899 13
all 4900
imp 4901 13
imp 4902 874
imp 3927 910
imp 4904 13
imp 4905 13
imp 54 4906
imp 4907 13
imp 4908 13
all 4909
imp 4910 13
imp 4911 13
all 4912
imp 4913 13
imp 4914 924
imp 4915 13
imp 4916 13
all 4917
imp 4918 13
= 39 1116
imp 4920 13
all 4921
imp 4922 13
* 1116 2
= 4924 1
imp 4925 13
all 4926
imp 4927 13
imp 4928 13
imp 934 4929
imp 4923 4930
imp 4931 13
imp 4919 4932
imp 4933 13
imp 4934 13
imp 877 4935
imp 4936 13
imp 4937 13
imp 4903 4938
imp 4939 13
imp 4940 13
all 4941
imp 4942 13
imp 4902 955
= 878 36
imp 4945 955
imp 567 3924
all 4947
all 4948
imp 4949 602
imp 4950 13
imp 4951 13
imp 54 4952
imp 4953 13
imp 4954 13
all 4955
imp 4956 13
imp 4957 13
all 4958
imp 4959 13
= 922 236
imp 4961 13
imp 4960 4962
imp 4963 13
imp 4964 13
all 4965
imp 4966 13
imp 4945 13
imp 4968 4929
imp 4923 4969
imp 4970 13
imp 4967 4971
imp 4972 13
imp 4973 13
imp 4946 4974
imp 4975 13
imp 4976 13
imp 4944 4977
imp 4978 13
imp 4979 13
all 4980
imp 4981 13
imp 4982 995
imp 4943 4983
all 4984
all 4985
imp 4914 1003
imp 4987 13
imp 4988 13
all 4989
imp 4990 13
imp 1009 4929
imp 4923 4992
imp 4993 13
imp 4991 4994
imp 4995 13
imp 4996 13
imp 1001 4997
imp 4998 13
imp 4999 13
imp 4903 5000
imp 5001 13
imp 5002 13
all 5003
imp 5004 13
imp 4960 1027
imp 5006 13
imp 5007 13
all 5008
imp 5009 13
imp 1033 4929
imp 4923 5011
imp 5012 13
imp 5010 5013
imp 5014 13
imp 5015 13
imp 1025 5016
imp 5017 13
imp 5018 13
imp 4944 5019
imp 5020 13
imp 5021 13
all 5022
imp 5023 13
imp 5024 995
imp 5005 5025
all 5026
all 5027
imp 5028 13
imp 4986 5029
imp 5030 13
imp 4897 5031
imp 4868 5032
imp 4821 5033
imp 4809 5034
imp 4797 5035
imp 4792 5036
imp 4788 5037
imp 4784 5038
all 5039
all 5040
+ 237 2
= 5042 2726
imp 5043 13
all 5044
imp 5045 13
= 5042 308
imp 5047 13
all 5048
imp 5049 13
= 114 878
imp 5051 13
all 5052
imp 5053 13
+ 4449 2
= 5055 3047
imp 5056 13
all 5057
imp 5058 13
= 3 308
imp 5060 13
all 5061
imp 5062 13
= 247 236
imp 5064 13
all 5065
imp 5066 13
imp 3056 5067
imp 724 5068
imp 5063 5069
all 5070
= 1296 4448
imp 5072 13
all 5073
imp 5074 13
* 60 308
* 5076 2
= 5077 4448
imp 5078 13
all 5079
imp 5080 13
imp 5075 5081
* 278 2292
s 5083
= 781 5084
imp 5085 13
all 5086
imp 5087 13
* 2 5084
+ 5089 320
= 3052 5090
imp 5091 13
all 5092
imp 5093 13
imp 5094 13
imp 5088 5095
imp 5096 13
* 2080 1
s 5098
= 804 5099
imp 5100 13
all 5101
imp 5102 13
* 2 5099
+ 5104 802
= 7 5105
imp 5106 13
all 5107
imp 5108 13
imp 5109 13
imp 5103 5110
imp 5111 13
imp 5112 13
imp 5097 5113
imp 5114 13
imp 5115 13
all 5116
imp 5117 13
imp 5118 13
all 5119
imp 5120 13
imp 5121 13
all 5122
imp 5123 13
* 1099 60
s 5125
* 5126 1
s 5127
= 839 5128
imp 5129 13
all 5130
imp 5131 13
* 2 5128
+ 5133 837
= 7 5134
imp 5135 13
all 5136
imp 5137 13
imp 5138 13
imp 5132 5139
imp 5140 13
imp 5141 13
imp 5097 5142
imp 5143 13
imp 5144 13
all 5145
imp 5146 13
imp 5147 13
all 5148
imp 5149 13
imp 5150 13
all 5151
imp 5152 13
+ 1126 2
= 5154 37
imp 5155 13
all 5156
imp 5157 13
imp 5158 874
imp 4144 910
imp 5160 13
imp 5161 13
imp 54 5162
imp 5163 13
imp 5164 13
all 5165
imp 5166 13
imp 5167 13
all 5168
imp 5169 13
imp 5170 924
imp 5171 13
imp 5172 13
all 5173
imp 5174 13
= 39 1126
imp 5176 13
all 5177
imp 5178 13
* 1126 2
= 5180 1
imp 5181 13
all 5182
imp 5183 13
imp 5184 13
imp 934 5185
imp 5179 5186
imp 5187 13
imp 5175 5188
imp 5189 13
imp 5190 13
imp 877 5191
imp 5192 13
imp 5193 13
imp 5159 5194
imp 5195 13
imp 5196 13
all 5197
imp 5198 13
imp 5158 955
imp 567 4141
all 5201
all 5202
imp 5203 602
imp 5204 13
imp 5205 13
imp 54 5206
imp 5207 13
imp 5208 13
all 5209
imp 5210 13
imp 5211 13
all 5212
imp 5213 13
imp 5214 974
imp 5215 13
imp 5216 13
all 5217
imp 5218 13
imp 980 5185
imp 5179 5220
imp 5221 13
imp 5219 5222
imp 5223 13
imp 5224 13
imp 958 5225
imp 5226 13
imp 5227 13
imp 5200 5228
imp 5229 13
imp 5230 13
all 5231
imp 5232 13
imp 5233 995
imp 5199 5234
all 5235
all 5236
imp 5170 1003
imp 5238 13
imp 5239 13
all 5240
imp 5241 13
imp 1009 5185
imp 5179 5243
imp 5244 13
imp 5242 5245
imp 5246 13
imp 5247 13
imp 1001 5248
imp 5249 13
imp 5250 13
imp 5159 5251
imp 5252 13
imp 5253 13
all 5254
imp 5255 13
imp 5214 1027
imp 5257 13
imp 5258 13
all 5259
imp 5260 13
imp 1033 5185
imp 5179 5262
imp 5263 13
imp 5261 5264
imp 5265 13
imp 5266 13
imp 1025 5267
imp 5268 13
imp 5269 13
imp 5200 5270
imp 5271 13
imp 5272 13
all 5273
imp 5274 13
imp 5275 995
imp 5256 5276
all 5277
all 5278
imp 5279 13
imp 5237 5280
imp 5281 13
imp 5153 5282
imp 5124 5283
imp 5082 5284
imp 5071 5285
imp 5059 5286
imp 5054 5287
imp 5050 5288
imp 5046 5289
all 5290
all 5291
all 5292
+ 1560 2
= 5294 3047
imp 5295 13
all 5296
imp 5297 13
= 5294 60
imp 5299 13
all 5300
imp 5301 13
* 60 172
s 5303
+ 5304 2
= 5305 3343
imp 5306 13
all 5307
imp 5308 13
= 3 60
imp 5310 13
all 5311
imp 5312 13
imp 3352 763
imp 724 5314
imp 5313 5315
all 5316
= 1839 5303
imp 5318 13
all 5319
imp 5320 13
* 277 60
* 5322 2
= 5323 5303
imp 5324 13
all 5325
imp 5326 13
imp 5321 5327
* 1100 3052
s 5329
= 781 5330
imp 5331 13
all 5332
imp 5333 13
* 2 5330
+ 5335 320
= 3348 5336
imp 5337 13
all 5338
imp 5339 13
imp 5340 13
imp 5334 5341
imp 5342 13
imp 5343 820
imp 5344 13
imp 5345 13
all 5346
imp 5347 13
imp 5348 13
all 5349
imp 5350 13
imp 5351 13
all 5352
imp 5353 13
* 1116 55
s 5355
* 5356 1
s 5357
= 839 5358
imp 5359 13
all 5360
imp 5361 13
* 2 5358
+ 5363 837
= 7 5364
imp 5365 13
all 5366
imp 5367 13
imp 5368 13
imp 5362 5369
imp 5370 13
imp 5371 13
imp 5343 5372
imp 5373 13
imp 5374 13
all 5375
imp 5376 13
imp 5377 13
all 5378
imp 5379 13
imp 5380 13
all 5381
imp 5382 13
+ 1253 2
= 5384 37
imp 5385 13
all 5386
imp 5387 13
imp 5388 874
* 1 3621
s 5390
+ 5391 2
= 5392 66
imp 5393 13
all 5394
imp 5395 13
+ 71 5390
= 26 5397
imp 5398 13
all 5399
imp 5400 13
imp 5401 13
imp 5396 5402
imp 5403 13
imp 35 5404
imp 59 5405
all 5406
all 5407
imp 5408 910
imp 5409 13
imp 5410 13
imp 54 5411
imp 5412 13
imp 5413 13
all 5414
imp 5415 13
imp 5416 13
all 5417
imp 5418 13
imp 5419 924
imp 5420 13
imp 5421 13
all 5422
imp 5423 13
= 39 1253
imp 5425 13
all 5426
imp 5427 13
* 1253 2
= 5429 1
imp 5430 13
all 5431
imp 5432 13
imp 5433 13
imp 934 5434
imp 5428 5435
imp 5436 13
imp 5424 5437
imp 5438 13
imp 5439 13
imp 877 5440
imp 5441 13
imp 5442 13
imp 5389 5443
imp 5444 13
imp 5445 13
all 5446
imp 5447 13
imp 5388 955
imp 567 5405
all 5450
all 5451
imp 5452 602
imp 5453 13
imp 5454 13
imp 54 5455
imp 5456 13
imp 5457 13
all 5458
imp 5459 13
imp 5460 13
all 5461
imp 5462 13
imp 5463 974
imp 5464 13
imp 5465 13
all 5466
imp 5467 13
imp 980 5434
imp 5428 5469
imp 5470 13
imp 5468 5471
imp 5472 13
imp 5473 13
imp 958 5474
imp 5475 13
imp 5476 13
imp 5449 5477
imp 5478 13
imp 5479 13
all 5480
imp 5481 13
imp 5482 995
imp 5448 5483
all 5484
all 5485
imp 5419 1003
imp 5487 13
imp 5488 13
all 5489
imp 5490 13
imp 1009 5434
imp 5428 5492
imp 5493 13
imp 5491 5494
imp 5495 13
imp 5496 13
imp 1001 5497
imp 5498 13
imp 5499 13
imp 5389 5500
imp 5501 13
imp 5502 13
all 5503
imp 5504 13
imp 5463 1027
imp 5506 13
imp 5507 13
all 5508
imp 5509 13
imp 1033 5434
imp 5428 5511
imp 5512 13
imp 5510 5513
imp 5514 13
imp 5515 13
imp 1025 5516
imp 5517 13
imp 5518 13
imp 5449 5519
imp 5520 13
imp 5521 13
all 5522
imp 5523 13
imp 5524 995
imp 5505 5525
all 5526
all 5527
imp 5528 13
imp 5486 5529
imp 5530 13
imp 5383 5531
imp 5354 5532
imp 5328 5533
imp 5317 5534
imp 5309 5535
imp 744 5536
imp 5302 5537
imp 5298 5538
all 5539
all 5540
all 5541
all 5542
= 731 3343
imp 5544 13
all 5545
imp 5546 13
= 731 277
imp 5548 13
all 5549
imp 5550 13
* 277 172
s 5552
+ 5553 2
= 5554 3616
imp 5555 13
all 5556
imp 5557 13
imp 3625 763
imp 724 5559
imp 755 5560
all 5561
= 2332 5552
imp 5563 13
all 5564
imp 5565 13
* 1099 277
* 5567 2
= 5568 5552
imp 5569 13
all 5570
imp 5571 13
imp 5566 5572
* 242 3348
s 5574
= 781 5575
imp 5576 13
all 5577
imp 5578 13
* 2 5575
+ 5580 320
= 3621 5581
imp 5582 13
all 5583
imp 5584 13
imp 5585 13
imp 5579 5586
imp 5587 13
imp 5588 820
imp 5589 13
imp 5590 13
all 5591
imp 5592 13
imp 5593 13
all 5594
imp 5595 13
imp 5596 13
all 5597
imp 5598 13
* 1126 55
s 5600
* 5601 1
s 5602
= 839 5603
imp 5604 13
all 5605
imp 5606 13
* 2 5603
+ 5608 837
= 7 5609
imp 5610 13
all 5611
imp 5612 13
imp 5613 13
imp 5607 5614
imp 5615 13
imp 5616 13
imp 5588 5617
imp 5618 13
imp 5619 13
all 5620
imp 5621 13
imp 5622 13
all 5623
imp 5624 13
imp 5625 13
all 5626
imp 5627 13
+ 1799 2
= 5629 37
imp 5630 13
all 5631
imp 5632 13
imp 5633 874
* 1 3866
s 5635
+ 5636 2
= 5637 66
imp 5638 13
all 5639
imp 5640 13
+ 71 5635
= 26 5642
imp 5643 13
all 5644
imp 5645 13
imp 5646 13
imp 5641 5647
imp 5648 13
imp 35 5649
imp 59 5650
all 5651
all 5652
imp 5653 910
imp 5654 13
imp 5655 13
imp 54 5656
imp 5657 13
imp 5658 13
all 5659
imp 5660 13
imp 5661 13
all 5662
imp 5663 13
imp 5664 924
imp 5665 13
imp 5666 13
all 5667
imp 5668 13
= 39 1799
imp 5670 13
all 5671
imp 5672 13
* 1799 2
= 5674 1
imp 5675 13
all 5676
imp 5677 13
imp 5678 13
imp 934 5679
imp 5673 5680
imp 5681 13
imp 5669 5682
imp 5683 13
imp 5684 13
imp 877 5685
imp 5686 13
imp 5687 13
imp 5634 5688
imp 5689 13
imp 5690 13
all 5691
imp 5692 13
imp 5633 955
imp 567 5650
all 5695
all 5696
imp 5697 602
imp 5698 13
imp 5699 13
imp 54 5700
imp 5701 13
imp 5702 13
all 5703
imp 5704 13
imp 5705 13
all 5706
imp 5707 13
imp 5708 974
imp 5709 13
imp 5710 13
all 5711
imp 5712 13
imp 980 5679
imp 5673 5714
imp 5715 13
imp 5713 5716
imp 5717 13
imp 5718 13
imp 958 5719
imp 5720 13
imp 5721 13
imp 5694 5722
imp 5723 13
imp 5724 13
all 5725
imp 5726 13
imp 5727 995
imp 5693 5728
all 5729
all 5730
imp 5664 1003
imp 5732 13
imp 5733 13
all 5734
imp 5735 13
imp 1009 5679
imp 5673 5737
imp 5738 13
imp 5736 5739
imp 5740 13
imp 5741 13
imp 1001 5742
imp 5743 13
imp 5744 13
imp 5634 5745
imp 5746 13
imp 5747 13
all 5748
imp 5749 13
imp 5708 1027
imp 5751 13
imp 5752 13
all 5753
imp 5754 13
imp 1033 5679
imp 5673 5756
imp 5757 13
imp 5755 5758
imp 5759 13
imp 5760 13
imp 1025 5761
imp 5762 13
imp 5763 13
imp 5694 5764
imp 5765 13
imp 5766 13
all 5767
imp 5768 13
imp 5769 995
imp 5750 5770
all 5771
all 5772
imp 5773 13
imp 5731 5774
imp 5775 13
imp 5628 5776
imp 5599 5777
imp 5573 5778
imp 5562 5779
imp 5558 5780
imp 744 5781
imp 5551 5782
imp 5547 5783
all 5784
all 5785
all 5786
all 5787
all 5788
= 1751 300
imp 5790 13
all 5791
imp 5792 13
imp 5793 13
= 2 300
imp 254 5795
imp 759 5796
all 5797
imp 5798 13
imp 3296 5799
imp 5800 13
= 18 878
imp 5802 13
all 5803
imp 5804 13
imp 641 5405
all 5806
all 5807
imp 5808 677
imp 5809 13
imp 5810 13
imp 54 5811
imp 5812 13
imp 5813 13
all 5814
imp 5815 13
imp 5816 13
all 5817
imp 5818 13
* 60 1
+ 7 5820
+ 37 1296
= 5821 5822
imp 5823 13
all 5824
imp 5825 13
imp 5826 13
all 5827
imp 5828 13
imp 5829 13
imp 5819 5830
imp 5831 13
imp 5832 13
all 5833
imp 5834 13
imp 5835 13
imp 5805 5836
imp 633 5837
all 5838
= 9 277
imp 5840 13
all 5841
imp 5842 13
imp 5843 4141
all 5844
all 5845
= 192 4843
imp 5847 13
all 5848
imp 5849 13
+ 4848 19
= 7 5851
imp 5852 13
all 5853
imp 5854 13
imp 5855 13
imp 5850 5856
imp 5857 13
imp 5858 13
imp 5846 5859
imp 5860 13
imp 5861 13
imp 54 5862
imp 5863 13
imp 5864 13
all 5865
imp 5866 13
imp 5867 13
all 5868
imp 5869 13
* 308 1
+ 7 5871
+ 37 4810
= 5872 5873
imp 5874 13
all 5875
imp 5876 13
imp 5877 13
all 5878
imp 5879 13
imp 5880 13
imp 5870 5881
imp 5882 13
imp 5883 13
all 5884
imp 5885 13
= 2 878
imp 254 5887
imp 5067 5888
all 5889
imp 5890 13
imp 3814 5891
imp 5892 13
= 60 5
= 9 3047
imp 5895 13
all 5896
imp 5897 13
v n34
* 1 5899
s 5900
+ 5901 2
= 5902 66
imp 5903 13
all 5904
imp 5905 13
+ 71 5900
= 26 5907
imp 5908 13
all 5909
imp 5910 13
imp 5911 13
imp 5906 5912
imp 5913 13
imp 35 5914
imp 59 5915
all 5916
all 5917
imp 5918 102
imp 5919 13
imp 5920 13
imp 54 5921
imp 5922 13
imp 5923 13
all 5924
imp 5925 13
imp 5926 13
all 5927
imp 5928 13
imp 5929 150
imp 5930 13
imp 5931 13
all 5932
imp 5933 13
imp 5934 13
all 5935
imp 5936 13
imp 35 5937
imp 5898 5938
all 5939
all 5940
imp 5941 13
imp 5894 5942
imp 5943 13
imp 5944 13
all 5945
imp 5946 13
imp 5947 13
all 5948
imp 5949 13
* 37 60
s 5951
= 5294 5952
imp 5953 13
all 5954
imp 5955 13
* 2 5952
+ 5957 308
= 277 5958
imp 5959 13
all 5960
imp 5961 13
imp 5962 13
imp 5956 5963
imp 5964 13
= 192 1253
imp 5966 13
all 5967
imp 5968 13
* 191 1116
s 5970
= 9 5971
imp 5972 13
all 5973
imp 5974 13
* 2 5971
+ 5976 7
= 1126 5977
imp 5978 13
all 5979
imp 5980 13
imp 5981 13
imp 5975 5982
imp 5983 13
* 215 1116
s 5985
= 18 5986
imp 5987 13
all 5988
imp 5989 13
* 2 5986
+ 5991 1
= 1126 5992
imp 5993 13
all 5994
imp 5995 13
imp 5996 13
imp 5990 5997
imp 5998 13
s 4082
= 9 6000
imp 6001 13
all 6002
imp 6003 13
= 262 4082
imp 6005 13
all 6006
imp 6007 13
imp 6008 271
imp 6009 13
imp 6010 13
imp 261 6011
imp 6012 13
imp 6013 419
imp 6013 13
imp 6015 470
imp 6016 13
imp 6014 6017
imp 6018 13
imp 35 6019
imp 6004 6020
all 6021
all 6022
imp 6023 13
imp 235 6024
imp 6025 13
imp 6026 13
imp 234 6027
imp 6028 13
imp 6029 13
all 6030
imp 6031 13
imp 6032 13
all 6033
imp 6034 13
imp 6035 13
all 6036
imp 6037 13
imp 6038 13
all 6039
imp 6040 13
imp 5999 6041
imp 5984 6042
imp 5969 6043
all 6044
all 6045
all 6046
* 1100 60
s 6048
= 5042 6049
imp 6050 13
all 6051
imp 6052 13
* 2 6049
+ 6054 236
= 277 6055
imp 6056 13
all 6057
imp 6058 13
imp 6059 13
imp 6053 6060
imp 6061 13
= 308 5
imp 5898 520
all 6064
all 6065
imp 6066 13
imp 6063 6067
imp 6068 13
imp 6069 13
all 6070
imp 6071 13
imp 6072 13
all 6073
imp 6074 13
imp 6075 13
imp 6062 6076
imp 6077 13
imp 6078 13
imp 6047 6079
imp 6080 13
imp 6081 13
imp 5965 6082
imp 6083 13
imp 6084 13
imp 5950 6085
imp 6086 13
= 277 5
= 9 3343
imp 6089 13
all 6090
imp 6091 13
v n35
* 1 6093
s 6094
+ 6095 2
= 6096 66
imp 6097 13
all 6098
imp 6099 13
+ 71 6094
= 26 6101
imp 6102 13
all 6103
imp 6104 13
imp 6105 13
imp 6100 6106
imp 6107 13
imp 35 6108
imp 59 6109
all 6110
all 6111
imp 6112 102
imp 6113 13
imp 6114 13
imp 54 6115
imp 6116 13
imp 6117 13
all 6118
imp 6119 13
imp 6120 13
all 6121
imp 6122 13
imp 6123 150
imp 6124 13
imp 6125 13
all 6126
imp 6127 13
imp 6128 13
all 6129
imp 6130 13
imp 35 6131
imp 6092 6132
all 6133
all 6134
imp 6135 13
imp 6088 6136
imp 6137 13
imp 6138 13
all 6139
imp 6140 13
imp 6141 13
all 6142
imp 6143 13
+ 2080 2
* 37 277
s 6146
= 6145 6147
imp 6148 13
all 6149
imp 6150 13
* 2 6147
+ 6152 60
= 1099 6153
imp 6154 13
all 6155
imp 6156 13
imp 6157 13
imp 6151 6158
imp 6159 13
= 192 1799
imp 6161 13
all 6162
imp 6163 13
* 191 1126
s 6165
= 9 6166
imp 6167 13
all 6168
imp 6169 13
* 2 6166
+ 6171 7
= 1253 6172
imp 6173 13
all 6174
imp 6175 13
imp 6176 13
imp 6170 6177
imp 6178 13
* 215 1126
s 6180
= 18 6181
imp 6182 13
all 6183
imp 6184 13
* 2 6181
+ 6186 1
= 1253 6187
imp 6188 13
all 6189
imp 6190 13
imp 6191 13
imp 6185 6192
imp 6193 13
v n33
s 6195
= 9 6196
imp 6197 13
all 6198
imp 6199 13
= 262 6195
imp 6201 13
all 6202
imp 6203 13
imp 6204 271
imp 6205 13
imp 6206 13
imp 261 6207
imp 6208 13
imp 6209 419
imp 6209 13
imp 6211 470
imp 6212 13
imp 6210 6213
imp 6214 13
imp 35 6215
imp 6200 6216
all 6217
all 6218
imp 6219 13
imp 235 6220
imp 6221 13
imp 6222 13
imp 234 6223
imp 6224 13
imp 6225 13
all 6226
imp 6227 13
imp 6228 13
all 6229
imp 6230 13
imp 6231 13
all 6232
imp 6233 13
imp 6234 13
all 6235
imp 6236 13
imp 6194 6237
imp 6179 6238
imp 6164 6239
all 6240
all 6241
all 6242
* 1117 277
s 6244
= 5294 6245
imp 6246 13
all 6247
imp 6248 13
* 2 6245
+ 6250 308
= 1099 6251
imp 6252 13
all 6253
imp 6254 13
imp 6255 13
imp 6249 6256
imp 6257 13
imp 6092 520
all 6259
all 6260
imp 6261 13
imp 5894 6262
imp 6263 13
imp 6264 13
all 6265
imp 6266 13
imp 6267 13
all 6268
imp 6269 13
imp 6270 13
imp 6258 6271
imp 6272 13
imp 6273 13
imp 6243 6274
imp 6275 13
imp 6276 13
imp 6160 6277
imp 6278 13
imp 6279 13
imp 6144 6280
imp 6281 13
= 247 308
imp 6283 13
all 6284
imp 6285 13
= 2 236
imp 254 6287
imp 6286 6288
all 6289
imp 6290 13
imp 4034 6291
imp 6292 13
= 9 1099
imp 6294 13
all 6295
imp 6296 13
imp 6297 5405
all 6298
all 6299
= 192 5099
imp 6301 13
all 6302
imp 6303 13
+ 5104 19
= 7 6305
imp 6306 13
all 6307
imp 6308 13
imp 6309 13
imp 6304 6310
imp 6311 13
imp 6312 13
imp 6300 6313
imp 6314 13
imp 6315 13
imp 54 6316
imp 6317 13
imp 6318 13
all 6319
imp 6320 13
imp 6321 13
all 6322
imp 6323 13
imp 6324 5830
imp 6325 13
imp 6326 13
all 6327
imp 6328 13
= 18 236
imp 6330 13
all 6331
imp 6332 13
imp 641 5650
all 6334
all 6335
imp 6336 677
imp 6337 13
imp 6338 13
imp 54 6339
imp 6340 13
imp 6341 13
all 6342
imp 6343 13
imp 6344 13
all 6345
imp 6346 13
* 277 1
+ 7 6348
+ 37 1839
= 6349 6350
imp 6351 13
all 6352
imp 6353 13
imp 6354 13
all 6355
imp 6356 13
imp 6357 13
imp 6347 6358
imp 6359 13
imp 6360 13
all 6361
imp 6362 13
imp 6363 13
imp 6333 6364
imp 633 6365
all 6366
= 4588 1
imp 6368 13
all 6369
imp 6370 13
imp 6371 13
= 731 3616
imp 6373 13
all 6374
imp 6375 13
= 747 3861
imp 6377 13
all 6378
imp 6379 13
imp 3870 763
imp 724 6381
imp 755 6382
all 6383
= 4924 745
imp 6385 13
all 6386
imp 6387 13
* 1116 181
* 6389 2
= 6390 745
imp 6391 13
all 6392
imp 6393 13
imp 6388 6394
* 242 3621
s 6396
= 781 6397
imp 6398 13
all 6399
imp 6400 13
* 2 6397
+ 6402 320
= 3866 6403
imp 6404 13
all 6405
imp 6406 13
imp 6407 13
imp 6401 6408
imp 6409 13
imp 6410 820
imp 6411 13
imp 6412 13
all 6413
imp 6414 13
imp 6415 13
all 6416
imp 6417 13
imp 6418 13
all 6419
imp 6420 13
imp 6410 857
imp 6422 13
imp 6423 13
all 6424
imp 6425 13
imp 6426 13
all 6427
imp 6428 13
imp 6429 13
all 6430
imp 6431 13
+ 2292 2
= 6433 37
imp 6434 13
all 6435
imp 6436 13
imp 6437 874
* 1 4082
s 6439
+ 6440 2
= 6441 66
imp 6442 13
all 6443
imp 6444 13
+ 71 6439
= 26 6446
imp 6447 13
all 6448
imp 6449 13
imp 6450 13
imp 6445 6451
imp 6452 13
imp 35 6453
imp 59 6454
all 6455
all 6456
imp 6457 910
imp 6458 13
imp 6459 13
imp 54 6460
imp 6461 13
imp 6462 13
all 6463
imp 6464 13
imp 6465 13
all 6466
imp 6467 13
imp 6468 924
imp 6469 13
imp 6470 13
all 6471
imp 6472 13
= 39 2292
imp 6474 13
all 6475
imp 6476 13
* 2292 2
= 6478 1
imp 6479 13
all 6480
imp 6481 13
imp 6482 13
imp 934 6483
imp 6477 6484
imp 6485 13
imp 6473 6486
imp 6487 13
imp 6488 13
imp 877 6489
imp 6490 13
imp 6491 13
imp 6438 6492
imp 6493 13
imp 6494 13
all 6495
imp 6496 13
imp 6437 955
imp 567 6454
all 6499
all 6500
imp 6501 602
imp 6502 13
imp 6503 13
imp 54 6504
imp 6505 13
imp 6506 13
all 6507
imp 6508 13
imp 6509 13
all 6510
imp 6511 13
imp 6512 974
imp 6513 13
imp 6514 13
all 6515
imp 6516 13
imp 980 6483
imp 6477 6518
imp 6519 13
imp 6517 6520
imp 6521 13
imp 6522 13
imp 958 6523
imp 6524 13
imp 6525 13
imp 6498 6526
imp 6527 13
imp 6528 13
all 6529
imp 6530 13
imp 6531 995
imp 6497 6532
all 6533
all 6534
imp 6468 1003
imp 6536 13
imp 6537 13
all 6538
imp 6539 13
imp 1009 6483
imp 6477 6541
imp 6542 13
imp 6540 6543
imp 6544 13
imp 6545 13
imp 1001 6546
imp 6547 13
imp 6548 13
imp 6438 6549
imp 6550 13
imp 6551 13
all 6552
imp 6553 13
imp 6512 1027
imp 6555 13
imp 6556 13
all 6557
imp 6558 13
imp 1033 6483
imp 6477 6560
imp 6561 13
imp 6559 6562
imp 6563 13
imp 6564 13
imp 1025 6565
imp 6566 13
imp 6567 13
imp 6498 6568
imp 6569 13
imp 6570 13
all 6571
imp 6572 13
imp 6573 995
imp 6554 6574
all 6575
all 6576
imp 6577 13
imp 6535 6578
imp 6579 13
imp 6432 6580
imp 6421 6581
imp 6395 6582
imp 6384 6583
imp 6380 6584
imp 744 6585
imp 740 6586
imp 6376 6587
all 6588
all 6589
all 6590
all 6591
all 6592
all 6593
imp 6372 6594
imp 724 6595
imp 6367 6596
imp 6329 6597
imp 5054 6598
imp 6293 6599
imp 5428 6600
imp 6282 6601
imp 1086 6602
= 1099 5
= 9 3616
imp 6605 13
all 6606
imp 6607 13
v n36
* 1 6609
s 6610
+ 6611 2
= 6612 66
imp 6613 13
all 6614
imp 6615 13
+ 71 6610
= 26 6617
imp 6618 13
all 6619
imp 6620 13
imp 6621 13
imp 6616 6622
imp 6623 13
imp 35 6624
imp 59 6625
all 6626
all 6627
imp 6628 102
imp 6629 13
imp 6630 13
imp 54 6631
imp 6632 13
imp 6633 13
all 6634
imp 6635 13
imp 6636 13
all 6637
imp 6638 13
imp 6639 150
imp 6640 13
imp 6641 13
all 6642
imp 6643 13
imp 6644 13
all 6645
imp 6646 13
imp 35 6647
imp 6608 6648
all 6649
all 6650
imp 6651 13
imp 6604 6652
imp 6653 13
imp 6654 13
all 6655
imp 6656 13
imp 6657 13
all 6658
imp 6659 13
+ 278 2
* 37 1099
s 6662
= 6661 6663
imp 6664 13
all 6665
imp 6666 13
* 2 6663
+ 6668 277
= 1116 6669
imp 6670 13
all 6671
imp 6672 13
imp 6673 13
imp 6667 6674
imp 6675 13
= 192 2292
imp 6677 13
all 6678
imp 6679 13
* 191 1253
s 6681
= 9 6682
imp 6683 13
all 6684
imp 6685 13
* 2 6682
+ 6687 7
= 1799 6688
imp 6689 13
all 6690
imp 6691 13
imp 6692 13
imp 6686 6693
imp 6694 13
* 215 1253
s 6696
= 18 6697
imp 6698 13
all 6699
imp 6700 13
* 2 6697
+ 6702 1
= 1799 6703
imp 6704 13
all 6705
imp 6706 13
imp 6707 13
imp 6701 6708
imp 6709 13
s 5899
= 9 6711
imp 6712 13
all 6713
imp 6714 13
= 262 5899
imp 6716 13
all 6717
imp 6718 13
imp 6719 271
imp 6720 13
imp 6721 13
imp 261 6722
imp 6723 13
imp 6724 419
imp 6724 13
imp 6726 470
imp 6727 13
imp 6725 6728
imp 6729 13
imp 35 6730
imp 6715 6731
all 6732
all 6733
imp 6734 13
imp 235 6735
imp 6736 13
imp 6737 13
imp 234 6738
imp 6739 13
imp 6740 13
all 6741
imp 6742 13
imp 6743 13
all 6744
imp 6745 13
imp 6746 13
all 6747
imp 6748 13
imp 6749 13
all 6750
imp 6751 13
imp 6710 6752
imp 6695 6753
imp 6680 6754
all 6755
all 6756
all 6757
* 1738 1099
s 6759
= 6145 6760
imp 6761 13
all 6762
imp 6763 13
* 2 6760
+ 6765 60
= 1116 6766
imp 6767 13
all 6768
imp 6769 13
imp 6770 13
imp 6764 6771
imp 6772 13
imp 6608 520
all 6774
all 6775
imp 6776 13
imp 6088 6777
imp 6778 13
imp 6779 13
all 6780
imp 6781 13
imp 6782 13
all 6783
imp 6784 13
imp 6785 13
imp 6773 6786
imp 6787 13
imp 6788 13
imp 6758 6789
imp 6790 13
imp 6791 13
imp 6676 6792
imp 6793 13
imp 6794 13
imp 6660 6795
imp 6796 13
= 247 60
imp 6798 13
all 6799
imp 6800 13
= 2 308
imp 254 6802
imp 6801 6803
all 6804
imp 6805 13
imp 4182 6806
imp 6807 13
imp 5708 6358
imp 6809 13
imp 6810 13
all 6811
imp 6812 13
imp 641 6454
all 6814
all 6815
imp 6816 677
imp 6817 13
imp 6818 13
imp 54 6819
imp 6820 13
imp 6821 13
all 6822
imp 6823 13
imp 6824 13
all 6825
imp 6826 13
* 1099 1
+ 7 6828
+ 37 2332
= 6829 6830
imp 6831 13
all 6832
imp 6833 13
imp 6834 13
all 6835
imp 6836 13
imp 6837 13
imp 6827 6838
imp 6839 13
imp 6840 13
all 6841
imp 6842 13
imp 6843 13
imp 637 6844
imp 633 6845
all 6846
= 4810 1
imp 6848 13
all 6849
imp 6850 13
imp 6851 13
= 731 3861
imp 6853 13
all 6854
imp 6855 13
= 747 4077
imp 6857 13
all 6858
imp 6859 13
imp 4086 763
imp 724 6861
imp 755 6862
all 6863
* 242 3866
s 6865
= 781 6866
imp 6867 13
all 6868
imp 6869 13
* 2 6866
+ 6871 320
= 4082 6872
imp 6873 13
all 6874
imp 6875 13
imp 6876 13
imp 6870 6877
imp 6878 13
imp 6879 820
imp 6880 13
imp 6881 13
all 6882
imp 6883 13
imp 6884 13
all 6885
imp 6886 13
imp 6887 13
all 6888
imp 6889 13
imp 6879 857
imp 6891 13
imp 6892 13
all 6893
imp 6894 13
imp 6895 13
all 6896
imp 6897 13
imp 6898 13
all 6899
imp 6900 13
+ 3052 2
= 6902 37
imp 6903 13
all 6904
imp 6905 13
imp 6906 874
* 1 6195
s 6908
+ 6909 2
= 6910 66
imp 6911 13
all 6912
imp 6913 13
+ 71 6908
= 26 6915
imp 6916 13
all 6917
imp 6918 13
imp 6919 13
imp 6914 6920
imp 6921 13
imp 35 6922
imp 59 6923
all 6924
all 6925
imp 6926 910
imp 6927 13
imp 6928 13
imp 54 6929
imp 6930 13
imp 6931 13
all 6932
imp 6933 13
imp 6934 13
all 6935
imp 6936 13
imp 6937 924
imp 6938 13
imp 6939 13
all 6940
imp 6941 13
= 39 3052
imp 6943 13
all 6944
imp 6945 13
* 3052 2
= 6947 1
imp 6948 13
all 6949
imp 6950 13
imp 6951 13
imp 934 6952
imp 6946 6953
imp 6954 13
imp 6942 6955
imp 6956 13
imp 6957 13
imp 877 6958
imp 6959 13
imp 6960 13
imp 6907 6961
imp 6962 13
imp 6963 13
all 6964
imp 6965 13
imp 6906 955
imp 567 6923
all 6968
all 6969
imp 6970 602
imp 6971 13
imp 6972 13
imp 54 6973
imp 6974 13
imp 6975 13
all 6976
imp 6977 13
imp 6978 13
all 6979
imp 6980 13
imp 6981 974
imp 6982 13
imp 6983 13
all 6984
imp 6985 13
imp 980 6952
imp 6946 6987
imp 6988 13
imp 6986 6989
imp 6990 13
imp 6991 13
imp 958 6992
imp 6993 13
imp 6994 13
imp 6967 6995
imp 6996 13
imp 6997 13
all 6998
imp 6999 13
imp 7000 995
imp 6966 7001
all 7002
all 7003
imp 6937 1003
imp 7005 13
imp 7006 13
all 7007
imp 7008 13
imp 1009 6952
imp 6946 7010
imp 7011 13
imp 7009 7012
imp 7013 13
imp 7014 13
imp 1001 7015
imp 7016 13
imp 7017 13
imp 6907 7018
imp 7019 13
imp 7020 13
all 7021
imp 7022 13
imp 6981 1027
imp 7024 13
imp 7025 13
all 7026
imp 7027 13
imp 1033 6952
imp 6946 7029
imp 7030 13
imp 7028 7031
imp 7032 13
imp 7033 13
imp 1025 7034
imp 7035 13
imp 7036 13
imp 6967 7037
imp 7038 13
imp 7039 13
all 7040
imp 7041 13
imp 7042 995
imp 7023 7043
all 7044
all 7045
imp 7046 13
imp 7004 7047
imp 7048 13
imp 6901 7049
imp 6890 7050
imp 779 7051
imp 6864 7052
imp 6860 7053
imp 744 7054
imp 740 7055
imp 6856 7056
all 7057
all 7058
all 7059
all 7060
all 7061
all 7062
imp 6852 7063
imp 724 7064
imp 6847 7065
imp 6813 7066
imp 118 7067
imp 6808 7068
imp 5673 7069
imp 6797 7070
imp 1086 7071
all 7072
= 1116 5
= 9 3861
imp 7075 13
all 7076
imp 7077 13
v n37
* 1 7079
s 7080
+ 7081 2
= 7082 66
imp 7083 13
all 7084
imp 7085 13
+ 71 7080
= 26 7087
imp 7088 13
all 7089
imp 7090 13
imp 7091 13
imp 7086 7092
imp 7093 13
imp 35 7094
imp 59 7095
all 7096
all 7097
imp 7098 102
imp 7099 13
imp 7100 13
imp 54 7101
imp 7102 13
imp 7103 13
all 7104
imp 7105 13
imp 7106 13
all 7107
imp 7108 13
imp 7109 150
imp 7110 13
imp 7111 13
all 7112
imp 7113 13
imp 7114 13
all 7115
imp 7116 13
imp 35 7117
imp 7078 7118
all 7119
all 7120
imp 7121 13
imp 7074 7122
imp 7123 13
imp 7124 13
all 7125
imp 7126 13
imp 7127 13
all 7128
imp 7129 13
+ 1100 2
* 37 1116
s 7132
= 7131 7133
imp 7134 13
all 7135
imp 7136 13
* 2 7133
+ 7138 1099
= 1126 7139
imp 7140 13
all 7141
imp 7142 13
imp 7143 13
imp 7137 7144
imp 7145 13
= 192 3052
imp 7147 13
all 7148
imp 7149 13
* 191 1799
s 7151
= 9 7152
imp 7153 13
all 7154
imp 7155 13
* 2 7152
+ 7157 7
= 2292 7158
imp 7159 13
all 7160
imp 7161 13
imp 7162 13
imp 7156 7163
imp 7164 13
* 215 1799
s 7166
= 18 7167
imp 7168 13
all 7169
imp 7170 13
* 2 7167
+ 7172 1
= 2292 7173
imp 7174 13
all 7175
imp 7176 13
imp 7177 13
imp 7171 7178
imp 7179 13
s 6093
= 9 7181
imp 7182 13
all 7183
imp 7184 13
= 262 6093
imp 7186 13
all 7187
imp 7188 13
imp 7189 271
imp 7190 13
imp 7191 13
imp 261 7192
imp 7193 13
imp 7194 419
imp 7194 13
imp 7196 470
imp 7197 13
imp 7195 7198
imp 7199 13
imp 35 7200
imp 7185 7201
all 7202
all 7203
imp 7204 13
imp 235 7205
imp 7206 13
imp 7207 13
imp 234 7208
imp 7209 13
imp 7210 13
all 7211
imp 7212 13
imp 7213 13
all 7214
imp 7215 13
imp 7216 13
all 7217
imp 7218 13
imp 7219 13
all 7220
imp 7221 13
imp 7180 7222
imp 7165 7223
imp 7150 7224
all 7225
all 7226
all 7227
* 2242 1116
s 7229
= 6661 7230
imp 7231 13
all 7232
imp 7233 13
* 2 7230
+ 7235 277
= 1126 7236
imp 7237 13
all 7238
imp 7239 13
imp 7240 13
imp 7234 7241
imp 7242 13
imp 7078 520
all 7244
all 7245
imp 7246 13
imp 6604 7247
imp 7248 13
imp 7249 13
all 7250
imp 7251 13
imp 7252 13
all 7253
imp 7254 13
imp 7255 13
imp 7243 7256
imp 7257 13
imp 7258 13
imp 7228 7259
imp 7260 13
imp 7261 13
imp 7146 7262
imp 7263 13
imp 7264 13
imp 7130 7265
imp 7266 13
imp 6512 625
imp 7268 13
imp 7269 13
all 7270
imp 7271 13
imp 641 6923
all 7273
all 7274
imp 7275 677
imp 7276 13
imp 7277 13
imp 54 7278
imp 7279 13
imp 7280 13
all 7281
imp 7282 13
imp 7283 13
all 7284
imp 7285 13
imp 7286 700
imp 7287 13
imp 7288 13
all 7289
imp 7290 13
imp 7291 13
imp 637 7292
imp 633 7293
all 7294
= 731 4077
imp 7296 13
all 7297
imp 7298 13
= 747 6000
imp 7300 13
all 7301
imp 7302 13
= 247 6195
imp 7304 13
all 7305
imp 7306 13
imp 7307 763
imp 724 7308
imp 755 7309
all 7310
* 242 4082
s 7312
= 781 7313
imp 7314 13
all 7315
imp 7316 13
* 2 7313
+ 7318 320
= 6195 7319
imp 7320 13
all 7321
imp 7322 13
imp 7323 13
imp 7317 7324
imp 7325 13
imp 7326 820
imp 7327 13
imp 7328 13
all 7329
imp 7330 13
imp 7331 13
all 7332
imp 7333 13
imp 7334 13
all 7335
imp 7336 13
imp 7326 857
imp 7338 13
imp 7339 13
all 7340
imp 7341 13
imp 7342 13
all 7343
imp 7344 13
imp 7345 13
all 7346
imp 7347 13
imp 7348 1054
imp 7337 7349
imp 779 7350
imp 7311 7351
imp 7303 7352
imp 744 7353
imp 740 7354
imp 7299 7355
all 7356
all 7357
all 7358
all 7359
all 7360
all 7361
imp 730 7362
imp 724 7363
imp 7295 7364
imp 7272 7365
imp 118 7366
imp 563 7367
imp 6477 7368
imp 7267 7369
imp 1086 7370
all 7371
all 7372
= 1126 5
= 9 4077
imp 7375 13
all 7376
imp 7377 13
v n38
* 1 7379
s 7380
+ 7381 2
= 7382 66
imp 7383 13
all 7384
imp 7385 13
+ 71 7380
= 26 7387
imp 7388 13
all 7389
imp 7390 13
imp 7391 13
imp 7386 7392
imp 7393 13
imp 35 7394
imp 59 7395
all 7396
all 7397
imp 7398 102
imp 7399 13
imp 7400 13
imp 54 7401
imp 7402 13
imp 7403 13
all 7404
imp 7405 13
imp 7406 13
all 7407
imp 7408 13
imp 7409 150
imp 7410 13
imp 7411 13
all 7412
imp 7413 13
imp 7414 13
all 7415
imp 7416 13
imp 35 7417
imp 7378 7418
all 7419
all 7420
imp 7421 13
imp 7374 7422
imp 7423 13
imp 7424 13
all 7425
imp 7426 13
imp 7427 13
all 7428
imp 7429 13
+ 1117 2
* 37 1126
s 7432
= 7431 7433
imp 7434 13
all 7435
imp 7436 13
* 2 7433
+ 7438 1116
= 1253 7439
imp 7440 13
all 7441
imp 7442 13
imp 7443 13
imp 7437 7444
imp 7445 13
= 192 3348
imp 7447 13
all 7448
imp 7449 13
* 191 2292
s 7451
= 9 7452
imp 7453 13
all 7454
imp 7455 13
* 2 7452
+ 7457 7
= 3052 7458
imp 7459 13
all 7460
imp 7461 13
imp 7462 13
imp 7456 7463
imp 7464 13
* 215 2292
s 7466
= 18 7467
imp 7468 13
all 7469
imp 7470 13
* 2 7467
+ 7472 1
= 3052 7473
imp 7474 13
all 7475
imp 7476 13
imp 7477 13
imp 7471 7478
imp 7479 13
s 6609
= 9 7481
imp 7482 13
all 7483
imp 7484 13
= 262 6609
imp 7486 13
all 7487
imp 7488 13
imp 7489 271
imp 7490 13
imp 7491 13
imp 261 7492
imp 7493 13
imp 7494 419
imp 7494 13
imp 7496 470
imp 7497 13
imp 7495 7498
imp 7499 13
imp 35 7500
imp 7485 7501
all 7502
all 7503
imp 7504 13
imp 235 7505
imp 7506 13
imp 7507 13
imp 234 7508
imp 7509 13
imp 7510 13
all 7511
imp 7512 13
imp 7513 13
all 7514
imp 7515 13
imp 7516 13
all 7517
imp 7518 13
imp 7519 13
all 7520
imp 7521 13
imp 7480 7522
imp 7465 7523
imp 7450 7524
all 7525
all 7526
all 7527
* 2726 1126
s 7529
= 85 7530
imp 7531 13
all 7532
imp 7533 13
* 2 7530
+ 7535 26
= 1253 7536
imp 7537 13
all 7538
imp 7539 13
imp 7540 13
imp 7534 7541
imp 7542 13
imp 7378 520
all 7544
all 7545
imp 7546 13
imp 519 7547
imp 7548 13
imp 7549 13
all 7550
imp 7551 13
imp 7552 13
all 7553
imp 7554 13
imp 7555 13
imp 7543 7556
imp 7557 13
imp 7558 13
imp 7528 7559
imp 7560 13
imp 7561 13
imp 7446 7562
imp 7563 13
imp 7564 13
imp 7430 7565
imp 7566 13
imp 6981 625
imp 7568 13
imp 7569 13
all 7570
imp 7571 13
imp 641 5915
all 7573
all 7574
imp 7575 677
imp 7576 13
imp 7577 13
imp 54 7578
imp 7579 13
imp 7580 13
all 7581
imp 7582 13
imp 7583 13
all 7584
imp 7585 13
imp 7586 700
imp 7587 13
imp 7588 13
all 7589
imp 7590 13
imp 7591 13
imp 637 7592
imp 633 7593
all 7594
= 731 6000
imp 7596 13
all 7597
imp 7598 13
= 747 6196
imp 7600 13
all 7601
imp 7602 13
= 247 5899
imp 7604 13
all 7605
imp 7606 13
imp 7607 763
imp 724 7608
imp 755 7609
all 7610
* 242 6195
s 7612
= 781 7613
imp 7614 13
all 7615
imp 7616 13
* 2 7613
+ 7618 320
= 5899 7619
imp 7620 13
all 7621
imp 7622 13
imp 7623 13
imp 7617 7624
imp 7625 13
imp 7626 820
imp 7627 13
imp 7628 13
all 7629
imp 7630 13
imp 7631 13
all 7632
imp 7633 13
imp 7634 13
all 7635
imp 7636 13
imp 7626 857
imp 7638 13
imp 7639 13
all 7640
imp 7641 13
imp 7642 13
all 7643
imp 7644 13
imp 7645 13
all 7646
imp 7647 13
imp 7648 1054
imp 7637 7649
imp 779 7650
imp 7611 7651
imp 7603 7652
imp 744 7653
imp 740 7654
imp 7599 7655
all 7656
all 7657
all 7658
all 7659
all 7660
all 7661
imp 730 7662
imp 724 7663
imp 7595 7664
imp 7572 7665
imp 118 7666
imp 563 7667
imp 6946 7668
imp 7567 7669
imp 1086 7670
all 7671
all 7672
all 7673
v n39
* 1 7675
s 7676
+ 7677 2
= 7678 66
imp 7679 13
all 7680
imp 7681 13
+ 71 7676
= 26 7683
imp 7684 13
all 7685
imp 7686 13
imp 7687 13
imp 7682 7688
imp 7689 13
imp 35 7690
imp 59 7691
all 7692
all 7693
imp 7694 102
imp 7695 13
imp 7696 13
imp 54 7697
imp 7698 13
imp 7699 13
all 7700
imp 7701 13
imp 7702 13
all 7703
imp 7704 13
imp 7705 150
imp 7706 13
imp 7707 13
all 7708
imp 7709 13
imp 7710 13
all 7711
imp 7712 13
imp 35 7713
imp 6004 7714
all 7715
all 7716
imp 7717 13
imp 6 7718
imp 7719 13
imp 7720 13
all 7721
imp 7722 13
imp 7723 13
all 7724
imp 7725 13
* 37 1253
s 7727
= 174 7728
imp 7729 13
all 7730
imp 7731 13
* 2 7728
+ 7733 172
= 1799 7734
imp 7735 13
all 7736
imp 7737 13
imp 7738 13
imp 7732 7739
imp 7740 13
= 192 3621
imp 7742 13
all 7743
imp 7744 13
* 191 3052
s 7746
= 9 7747
imp 7748 13
all 7749
imp 7750 13
* 2 7747
+ 7752 7
= 3348 7753
imp 7754 13
all 7755
imp 7756 13
imp 7757 13
imp 7751 7758
imp 7759 13
* 215 3052
s 7761
= 18 7762
imp 7763 13
all 7764
imp 7765 13
* 2 7762
+ 7767 1
= 3348 7768
imp 7769 13
all 7770
imp 7771 13
imp 7772 13
imp 7766 7773
imp 7774 13
s 7079
= 9 7776
imp 7777 13
all 7778
imp 7779 13
= 262 7079
imp 7781 13
all 7782
imp 7783 13
imp 7784 271
imp 7785 13
imp 7786 13
imp 261 7787
imp 7788 13
imp 7789 419
imp 7789 13
imp 7791 470
imp 7792 13
imp 7790 7793
imp 7794 13
imp 35 7795
imp 7780 7796
all 7797
all 7798
imp 7799 13
imp 235 7800
imp 7801 13
imp 7802 13
imp 234 7803
imp 7804 13
imp 7805 13
all 7806
imp 7807 13
imp 7808 13
all 7809
imp 7810 13
imp 7811 13
all 7812
imp 7813 13
imp 7814 13
all 7815
imp 7816 13
imp 7775 7817
imp 7760 7818
imp 7745 7819
all 7820
all 7821
all 7822
* 3047 1253
s 7824
= 85 7825
imp 7826 13
all 7827
imp 7828 13
* 2 7825
+ 7830 26
= 1799 7831
imp 7832 13
all 7833
imp 7834 13
imp 7835 13
imp 7829 7836
imp 7837 13
imp 6004 520
all 7839
all 7840
imp 7841 13
imp 519 7842
imp 7843 13
imp 7844 13
all 7845
imp 7846 13
imp 7847 13
all 7848
imp 7849 13
imp 7850 13
imp 7838 7851
imp 7852 13
imp 7853 13
imp 7823 7854
imp 7855 13
imp 7856 13
imp 7741 7857
imp 7858 13
imp 7859 13
imp 7726 7860
imp 7861 13
= 39 3348
imp 7863 13
all 7864
imp 7865 13
imp 567 5915
all 7867
all 7868
imp 7869 602
imp 7870 13
imp 7871 13
imp 54 7872
imp 7873 13
imp 7874 13
all 7875
imp 7876 13
imp 7877 13
all 7878
imp 7879 13
imp 7880 625
imp 7881 13
imp 7882 13
all 7883
imp 7884 13
imp 641 6109
all 7886
all 7887
imp 7888 677
imp 7889 13
imp 7890 13
imp 54 7891
imp 7892 13
imp 7893 13
all 7894
imp 7895 13
imp 7896 13
all 7897
imp 7898 13
imp 7899 700
imp 7900 13
imp 7901 13
all 7902
imp 7903 13
imp 7904 13
imp 637 7905
imp 633 7906
all 7907
= 731 6196
imp 7909 13
all 7910
imp 7911 13
= 747 6711
imp 7913 13
all 7914
imp 7915 13
= 247 6093
imp 7917 13
all 7918
imp 7919 13
imp 7920 763
imp 724 7921
imp 755 7922
all 7923
* 242 5899
s 7925
= 781 7926
imp 7927 13
all 7928
imp 7929 13
* 2 7926
+ 7931 320
= 6093 7932
imp 7933 13
all 7934
imp 7935 13
imp 7936 13
imp 7930 7937
imp 7938 13
imp 7939 820
imp 7940 13
imp 7941 13
all 7942
imp 7943 13
imp 7944 13
all 7945
imp 7946 13
imp 7947 13
all 7948
imp 7949 13
imp 7939 857
imp 7951 13
imp 7952 13
all 7953
imp 7954 13
imp 7955 13
all 7956
imp 7957 13
imp 7958 13
all 7959
imp 7960 13
imp 7961 1054
imp 7950 7962
imp 779 7963
imp 7924 7964
imp 7916 7965
imp 744 7966
imp 740 7967
imp 7912 7968
all 7969
all 7970
all 7971
all 7972
all 7973
all 7974
imp 730 7975
imp 724 7976
imp 7908 7977
imp 7885 7978
imp 118 7979
imp 563 7980
imp 7866 7981
imp 7862 7982
imp 1086 7983
all 7984
all 7985
all 7986
all 7987
v n40
* 1 7989
s 7990
+ 7991 2
= 7992 66
imp 7993 13
all 7994
imp 7995 13
+ 71 7990
= 26 7997
imp 7998 13
all 7999
imp 8000 13
imp 8001 13
imp 7996 8002
imp 8003 13
imp 35 8004
imp 59 8005
all 8006
all 8007
imp 8008 102
imp 8009 13
imp 8010 13
imp 54 8011
imp 8012 13
imp 8013 13
all 8014
imp 8015 13
imp 8016 13
all 8017
imp 8018 13
imp 8019 150
imp 8020 13
imp 8021 13
all 8022
imp 8023 13
imp 8024 13
all 8025
imp 8026 13
imp 35 8027
imp 6200 8028
all 8029
all 8030
imp 8031 13
imp 6 8032
imp 8033 13
imp 8034 13
all 8035
imp 8036 13
imp 8037 13
all 8038
imp 8039 13
= 2292 183
imp 8041 13
all 8042
imp 8043 13
imp 8044 13
imp 180 8045
imp 8046 13
= 192 3866
imp 8048 13
all 8049
imp 8050 13
= 3621 207
imp 8052 13
all 8053
imp 8054 13
imp 8055 13
imp 204 8056
imp 8057 13
= 3621 223
imp 8059 13
all 8060
imp 8061 13
imp 8062 13
imp 221 8063
imp 8064 13
s 7379
= 9 8066
imp 8067 13
all 8068
imp 8069 13
= 262 7379
imp 8071 13
all 8072
imp 8073 13
imp 8074 271
imp 8075 13
imp 8076 13
imp 261 8077
imp 8078 13
imp 8079 419
imp 8079 13
imp 8081 470
imp 8082 13
imp 8080 8083
imp 8084 13
imp 35 8085
imp 8070 8086
all 8087
all 8088
imp 8089 13
imp 235 8090
imp 8091 13
imp 8092 13
imp 234 8093
imp 8094 13
imp 8095 13
all 8096
imp 8097 13
imp 8098 13
all 8099
imp 8100 13
imp 8101 13
all 8102
imp 8103 13
imp 8104 13
all 8105
imp 8106 13
imp 8065 8107
imp 8058 8108
imp 8051 8109
all 8110
all 8111
all 8112
* 3343 0
s 8114
= 85 8115
imp 8116 13
all 8117
imp 8118 13
* 2 8115
+ 8120 26
= 2292 8121
imp 8122 13
all 8123
imp 8124 13
imp 8125 13
imp 8119 8126
imp 8127 13
imp 6200 520
all 8129
all 8130
imp 8131 13
imp 519 8132
imp 8133 13
imp 8134 13
all 8135
imp 8136 13
imp 8137 13
all 8138
imp 8139 13
imp 8140 13
imp 8128 8141
imp 8142 13
imp 8143 13
imp 8113 8144
imp 8145 13
imp 8146 13
imp 8047 8147
imp 8148 13
imp 8149 13
imp 8040 8150
imp 8151 13
= 39 3621
imp 8153 13
all 8154
imp 8155 13
imp 567 6109
all 8157
all 8158
imp 8159 602
imp 8160 13
imp 8161 13
imp 54 8162
imp 8163 13
imp 8164 13
all 8165
imp 8166 13
imp 8167 13
all 8168
imp 8169 13
imp 8170 625
imp 8171 13
imp 8172 13
all 8173
imp 8174 13
imp 641 6625
all 8176
all 8177
imp 8178 677
imp 8179 13
imp 8180 13
imp 54 8181
imp 8182 13
imp 8183 13
all 8184
imp 8185 13
imp 8186 13
all 8187
imp 8188 13
imp 8189 700
imp 8190 13
imp 8191 13
all 8192
imp 8193 13
imp 8194 13
imp 637 8195
imp 633 8196
all 8197
= 731 6711
imp 8199 13
all 8200
imp 8201 13
= 747 7181
imp 8203 13
all 8204
imp 8205 13
= 247 6609
imp 8207 13
all 8208
imp 8209 13
imp 8210 763
imp 724 8211
imp 755 8212
all 8213
= 6609 789
imp 8215 13
all 8216
imp 8217 13
imp 8218 13
imp 787 8219
imp 8220 13
imp 8221 820
imp 8222 13
imp 8223 13
all 8224
imp 8225 13
imp 8226 13
all 8227
imp 8228 13
imp 8229 13
all 8230
imp 8231 13
imp 8221 857
imp 8233 13
imp 8234 13
all 8235
imp 8236 13
imp 8237 13
all 8238
imp 8239 13
imp 8240 13
all 8241
imp 8242 13
imp 8243 1054
imp 8232 8244
imp 779 8245
imp 8214 8246
imp 8206 8247
imp 744 8248
imp 740 8249
imp 8202 8250
all 8251
all 8252
all 8253
all 8254
all 8255
all 8256
imp 730 8257
imp 724 8258
imp 8198 8259
imp 8175 8260
imp 118 8261
imp 563 8262
imp 8156 8263
imp 8152 8264
imp 1086 8265
all 8266
all 8267
all 8268
all 8269
all 8270
v n41
* 1 8272
s 8273
+ 8274 2
= 8275 66
imp 8276 13
all 8277
imp 8278 13
+ 71 8273
= 26 8280
imp 8281 13
all 8282
imp 8283 13
imp 8284 13
imp 8279 8285
imp 8286 13
imp 35 8287
imp 59 8288
all 8289
all 8290
imp 8291 102
imp 8292 13
imp 8293 13
imp 54 8294
imp 8295 13
imp 8296 13
all 8297
imp 8298 13
imp 8299 13
all 8300
imp 8301 13
imp 8302 150
imp 8303 13
imp 8304 13
all 8305
imp 8306 13
imp 8307 13
all 8308
imp 8309 13
imp 35 8310
imp 6715 8311
all 8312
all 8313
imp 8314 13
imp 6 8315
imp 8316 13
imp 8317 13
all 8318
imp 8319 13
imp 8320 13
all 8321
imp 8322 13
= 192 4082
imp 8324 13
all 8325
imp 8326 13
s 7675
= 9 8328
imp 8329 13
all 8330
imp 8331 13
= 262 7675
imp 8333 13
all 8334
imp 8335 13
imp 8336 271
imp 8337 13
imp 8338 13
imp 261 8339
imp 8340 13
imp 8341 419
imp 8341 13
imp 8343 470
imp 8344 13
imp 8342 8345
imp 8346 13
imp 35 8347
imp 8332 8348
all 8349
all 8350
imp 8351 13
imp 235 8352
imp 8353 13
imp 8354 13
imp 234 8355
imp 8356 13
imp 8357 13
all 8358
imp 8359 13
imp 8360 13
all 8361
imp 8362 13
imp 8363 13
all 8364
imp 8365 13
imp 8366 13
all 8367
imp 8368 13
imp 230 8369
imp 214 8370
imp 8327 8371
all 8372
all 8373
all 8374
* 3616 0
s 8376
= 85 8377
imp 8378 13
all 8379
imp 8380 13
* 2 8377
+ 8382 26
= 181 8383
imp 8384 13
all 8385
imp 8386 13
imp 8387 13
imp 8381 8388
imp 8389 13
imp 6715 520
all 8391
all 8392
imp 8393 13
imp 519 8394
imp 8395 13
imp 8396 13
all 8397
imp 8398 13
imp 8399 13
all 8400
imp 8401 13
imp 8402 13
imp 8390 8403
imp 8404 13
imp 8405 13
imp 8375 8406
imp 8407 13
imp 8408 13
imp 190 8409
imp 8410 13
imp 8411 13
imp 8323 8412
imp 8413 13
= 39 3866
imp 8415 13
all 8416
imp 8417 13
imp 567 6625
all 8419
all 8420
imp 8421 602
imp 8422 13
imp 8423 13
imp 54 8424
imp 8425 13
imp 8426 13
all 8427
imp 8428 13
imp 8429 13
all 8430
imp 8431 13
imp 8432 625
imp 8433 13
imp 8434 13
all 8435
imp 8436 13
imp 641 7095
all 8438
all 8439
imp 8440 677
imp 8441 13
imp 8442 13
imp 54 8443
imp 8444 13
imp 8445 13
all 8446
imp 8447 13
imp 8448 13
all 8449
imp 8450 13
imp 8451 700
imp 8452 13
imp 8453 13
all 8454
imp 8455 13
imp 8456 13
imp 637 8457
imp 633 8458
all 8459
= 731 7181
imp 8461 13
all 8462
imp 8463 13
= 747 7481
imp 8465 13
all 8466
imp 8467 13
= 247 7079
imp 8469 13
all 8470
imp 8471 13
imp 8472 763
imp 724 8473
imp 755 8474
all 8475
imp 8476 1057
imp 8468 8477
imp 744 8478
imp 740 8479
imp 8464 8480
all 8481
all 8482
all 8483
all 8484
all 8485
all 8486
imp 730 8487
imp 724 8488
imp 8460 8489
imp 8437 8490
imp 118 8491
imp 563 8492
imp 8418 8493
imp 8414 8494
imp 1086 8495
all 8496
all 8497
all 8498
all 8499
all 8500
all 8501
v n42
* 1 8503
s 8504
+ 8505 2
= 8506 66
imp 8507 13
all 8508
imp 8509 13
+ 71 8504
= 26 8511
imp 8512 13
all 8513
imp 8514 13
imp 8515 13
imp 8510 8516
imp 8517 13
imp 35 8518
imp 59 8519
all 8520
all 8521
imp 8522 102
imp 8523 13
imp 8524 13
imp 54 8525
imp 8526 13
imp 8527 13
all 8528
imp 8529 13
imp 8530 13
all 8531
imp 8532 13
imp 8533 150
imp 8534 13
imp 8535 13
all 8536
imp 8537 13
imp 8538 13
all 8539
imp 8540 13
imp 35 8541
imp 7185 8542
all 8543
all 8544
imp 8545 13
imp 6 8546
imp 8547 13
imp 8548 13
all 8549
imp 8550 13
imp 8551 13
all 8552
imp 8553 13
s 7989
= 9 8555
imp 8556 13
all 8557
imp 8558 13
= 262 7989
imp 8560 13
all 8561
imp 8562 13
imp 8563 271
imp 8564 13
imp 8565 13
imp 261 8566
imp 8567 13
imp 8568 419
imp 8568 13
imp 8570 470
imp 8571 13
imp 8569 8572
imp 8573 13
imp 35 8574
imp 8559 8575
all 8576
all 8577
imp 8578 13
imp 235 8579
imp 8580 13
imp 8581 13
imp 234 8582
imp 8583 13
imp 8584 13
all 8585
imp 8586 13
imp 8587 13
all 8588
imp 8589 13
imp 8590 13
all 8591
imp 8592 13
imp 8593 13
all 8594
imp 8595 13
imp 230 8596
imp 214 8597
imp 197 8598
all 8599
all 8600
all 8601
imp 7185 520
all 8603
all 8604
imp 8605 13
imp 519 8606
imp 8607 13
imp 8608 13
all 8609
imp 8610 13
imp 8611 13
all 8612
imp 8613 13
imp 8614 13
imp 518 8615
imp 8616 13
imp 8617 13
imp 8602 8618
imp 8619 13
imp 8620 13
imp 190 8621
imp 8622 13
imp 8623 13
imp 8554 8624
imp 8625 13
= 39 4082
imp 8627 13
all 8628
imp 8629 13
imp 567 7095
all 8631
all 8632
imp 8633 602
imp 8634 13
imp 8635 13
imp 54 8636
imp 8637 13
imp 8638 13
all 8639
imp 8640 13
imp 8641 13
all 8642
imp 8643 13
imp 8644 625
imp 8645 13
imp 8646 13
all 8647
imp 8648 13
imp 641 7395
all 8650
all 8651
imp 8652 677
imp 8653 13
imp 8654 13
imp 54 8655
imp 8656 13
imp 8657 13
all 8658
imp 8659 13
imp 8660 13
all 8661
imp 8662 13
imp 8663 700
imp 8664 13
imp 8665 13
all 8666
imp 8667 13
imp 8668 13
imp 637 8669
imp 633 8670
all 8671
= 747 7776
imp 8673 13
all 8674
imp 8675 13
= 247 7379
imp 8677 13
all 8678
imp 8679 13
imp 8680 763
imp 724 8681
imp 755 8682
all 8683
imp 8684 1057
imp 8676 8685
imp 744 8686
imp 740 8687
imp 736 8688
all 8689
all 8690
all 8691
all 8692
all 8693
all 8694
imp 730 8695
imp 724 8696
imp 8672 8697
imp 8649 8698
imp 118 8699
imp 563 8700
imp 8630 8701
imp 8626 8702
imp 1086 8703
all 8704
all 8705
all 8706
all 8707
all 8708
all 8709
all 8710
v n43
* 1 8712
s 8713
+ 8714 2
= 8715 66
imp 8716 13
all 8717
imp 8718 13
+ 71 8713
= 26 8720
imp 8721 13
all 8722
imp 8723 13
imp 8724 13
imp 8719 8725
imp 8726 13
imp 35 8727
imp 59 8728
all 8729
all 8730
imp 8731 102
imp 8732 13
imp 8733 13
imp 54 8734
imp 8735 13
imp 8736 13
all 8737
imp 8738 13
imp 8739 13
all 8740
imp 8741 13
imp 8742 150
imp 8743 13
imp 8744 13
all 8745
imp 8746 13
imp 8747 13
all 8748
imp 8749 13
imp 35 8750
imp 16 8751
all 8752
all 8753
imp 8754 13
imp 6 8755
imp 8756 13
imp 8757 13
all 8758
imp 8759 13
imp 8760 13
all 8761
imp 8762 13
imp 8763 542
imp 8764 13
= 39 6195
imp 8766 13
all 8767
imp 8768 13
imp 567 7395
all 8770
all 8771
imp 8772 602
imp 8773 13
imp 8774 13
imp 54 8775
imp 8776 13
imp 8777 13
all 8778
imp 8779 13
imp 8780 13
all 8781
imp 8782 13
imp 8783 625
imp 8784 13
imp 8785 13
all 8786
imp 8787 13
imp 641 7691
all 8789
all 8790
imp 8791 677
imp 8792 13
imp 8793 13
imp 54 8794
imp 8795 13
imp 8796 13
all 8797
imp 8798 13
imp 8799 13
all 8800
imp 8801 13
imp 8802 700
imp 8803 13
imp 8804 13
all 8805
imp 8806 13
imp 8807 13
imp 637 8808
imp 633 8809
all 8810
imp 8811 1070
imp 8788 8812
imp 118 8813
imp 563 8814
imp 8769 8815
imp 8765 8816
imp 1086 8817
all 8818
all 8819
all 8820
all 8821
all 8822
all 8823
all 8824
all 8825
spec 1096 1116 4240
spec 8826 1099 8827
spec 8711 277 8828
spec 8502 60 8829
spec 8271 308 8830
spec 7988 236 8831
spec 7674 878 8832
spec 7373 642 8833
spec 7073 300 8834
spec 6603 281 8835
mp 1086 8836 4240
mp 6087 8837 4240
mp 5179 8838 4240
mp 5893 8839 4240
mp 4792 8840 4240
mp 5886 8841 4240
mp 5839 8842 4240
mp 5801 8843 4240
mp 5794 8844 4240
spec 5789 10 8845
spec 5543 279 8846
spec 5293 193 8847
spec 5041 205 8848
spec 4779 172 8849
spec 4561 26 8850
mp 1104 8851 4240
mp 1108 8852 4240
mp 1112 8853 4240
mp 1121 8854 4240
mp 1138 8855 4240
mp 1150 8856 4240
+ 181 0
* 8858 8858
+ 8859 181
+ 55 8860
* 8861 8861
+ 8862 55
+ 198 8863
* 8864 8864
+ 8865 198
spec 4347 8866 4240
mp 1207 8867 4240
intro 8868
mp 4349 8857 8869
spec 4312 442 4240
mp 1244 8871 4240
intro 8872
mp 4314 8870 8873
intro 8874
intro 8875
intro 8876
intro 8877
intro 8878
intro 8879
intro 8880
intro 8881
gen 8882
gen 8883
gen 8884
gen 8885
gen 8886
gen 8887
gen 8888
gen 8889
gen 8890
gen 8891
gen 8892
gen 8893
gen 8894
gen 8895
intro 8896
intro 8897
intro 8898
intro 8899
intro 8900
intro 8901
intro 8902
intro 8903
intro 8904
gen 8905
gen 8906
gen 8907
gen 8908
gen 8909
gen 8910
gen 8911
gen 8912
gen 8913
gen 8914
mp 1454 4263 8915
intro 8916
= 731 301
imp 8918 13
all 8919
imp 8920 13
= 747 1151
imp 8922 13
all 8923
imp 8924 13
imp 4805 763
imp 724 8926
imp 755 8927
all 8928
* 198 2
= 8930 745
imp 8931 13
all 8932
imp 8933 13
* 198 181
* 8935 2
= 8936 745
imp 8937 13
all 8938
imp 8939 13
imp 8934 8940
* 242 642
s 8942
= 781 8943
imp 8944 13
all 8945
imp 8946 13
* 2 8943
+ 8948 320
= 878 8949
imp 8950 13
all 8951
imp 8952 13
imp 8953 13
imp 8947 8954
imp 8955 13
imp 8956 820
imp 8957 13
imp 8958 13
all 8959
imp 8960 13
imp 8961 13
all 8962
imp 8963 13
imp 8964 13
all 8965
imp 8966 13
imp 8956 857
imp 8968 13
imp 8969 13
all 8970
imp 8971 13
imp 8972 13
all 8973
imp 8974 13
imp 8975 13
all 8976
imp 8977 13
+ 10 2
= 8979 37
imp 8980 13
all 8981
imp 8982 13
imp 8983 874
imp 59 2198
all 8985
all 8986
imp 8987 910
imp 8988 13
imp 8989 13
imp 54 8990
imp 8991 13
imp 8992 13
all 8993
imp 8994 13
imp 8995 13
all 8996
imp 8997 13
imp 8998 924
imp 8999 13
imp 9000 13
all 9001
imp 9002 13
* 10 2
= 9004 1
imp 9005 13
all 9006
imp 9007 13
imp 9008 13
imp 934 9009
imp 2663 9010
imp 9011 13
imp 9003 9012
imp 9013 13
imp 9014 13
imp 877 9015
imp 9016 13
imp 9017 13
imp 8984 9018
imp 9019 13
imp 9020 13
all 9021
imp 9022 13
imp 8983 955
imp 2677 974
imp 9025 13
imp 9026 13
all 9027
imp 9028 13
imp 980 9009
imp 2663 9030
imp 9031 13
imp 9029 9032
imp 9033 13
imp 9034 13
imp 958 9035
imp 9036 13
imp 9037 13
imp 9024 9038
imp 9039 13
imp 9040 13
all 9041
imp 9042 13
imp 9043 995
imp 9023 9044
all 9045
all 9046
imp 8998 1003
imp 9048 13
imp 9049 13
all 9050
imp 9051 13
imp 1009 9009
imp 2663 9053
imp 9054 13
imp 9052 9055
imp 9056 13
imp 9057 13
imp 1001 9058
imp 9059 13
imp 9060 13
imp 8984 9061
imp 9062 13
imp 9063 13
all 9064
imp 9065 13
imp 2677 1027
imp 9067 13
imp 9068 13
all 9069
imp 9070 13
imp 1033 9009
imp 2663 9072
imp 9073 13
imp 9071 9074
imp 9075 13
imp 9076 13
imp 1025 9077
imp 9078 13
imp 9079 13
imp 9024 9080
imp 9081 13
imp 9082 13
all 9083
imp 9084 13
imp 9085 995
imp 9066 9086
all 9087
all 9088
imp 9089 13
imp 9047 9090
imp 9091 13
imp 8978 9092
imp 8967 9093
imp 8941 9094
imp 8929 9095
imp 8925 9096
imp 744 9097
imp 740 9098
imp 8921 9099
all 9100
all 9101
all 9102
all 9103
all 9104
all 9105
imp 1733 9106
imp 724 9107
imp 1727 9108
imp 1688 9109
imp 1669 9110
imp 1665 9111
imp 1650 9112
imp 1646 9113
= 731 1151
imp 9115 13
all 9116
imp 9117 13
= 747 2804
imp 9119 13
all 9120
imp 9121 13
imp 5067 763
imp 724 9123
imp 755 9124
all 9125
* 242 878
s 9127
= 781 9128
imp 9129 13
all 9130
imp 9131 13
* 2 9128
+ 9133 320
= 236 9134
imp 9135 13
all 9136
imp 9137 13
imp 9138 13
imp 9132 9139
imp 9140 13
imp 9141 820
imp 9142 13
imp 9143 13
all 9144
imp 9145 13
imp 9146 13
all 9147
imp 9148 13
imp 9149 13
all 9150
imp 9151 13
imp 9141 857
imp 9153 13
imp 9154 13
all 9155
imp 9156 13
imp 9157 13
all 9158
imp 9159 13
imp 9160 13
all 9161
imp 9162 13
+ 281 2
= 9164 37
imp 9165 13
all 9166
imp 9167 13
imp 9168 874
imp 59 2698
all 9170
all 9171
imp 9172 910
imp 9173 13
imp 9174 13
imp 54 9175
imp 9176 13
imp 9177 13
all 9178
imp 9179 13
imp 9180 13
all 9181
imp 9182 13
imp 9183 924
imp 9184 13
imp 9185 13
all 9186
imp 9187 13
* 281 2
= 9189 1
imp 9190 13
all 9191
imp 9192 13
imp 9193 13
imp 934 9194
imp 3000 9195
imp 9196 13
imp 9188 9197
imp 9198 13
imp 9199 13
imp 877 9200
imp 9201 13
imp 9202 13
imp 9169 9203
imp 9204 13
imp 9205 13
all 9206
imp 9207 13
imp 9168 955
imp 3014 974
imp 9210 13
imp 9211 13
all 9212
imp 9213 13
imp 980 9194
imp 3000 9215
imp 9216 13
imp 9214 9217
imp 9218 13
imp 9219 13
imp 958 9220
imp 9221 13
imp 9222 13
imp 9209 9223
imp 9224 13
imp 9225 13
all 9226
imp 9227 13
imp 9228 995
imp 9208 9229
all 9230
all 9231
imp 9183 1003
imp 9233 13
imp 9234 13
all 9235
imp 9236 13
imp 1009 9194
imp 3000 9238
imp 9239 13
imp 9237 9240
imp 9241 13
imp 9242 13
imp 1001 9243
imp 9244 13
imp 9245 13
imp 9169 9246
imp 9247 13
imp 9248 13
all 9249
imp 9250 13
imp 3014 1027
imp 9252 13
imp 9253 13
all 9254
imp 9255 13
imp 1033 9194
imp 3000 9257
imp 9258 13
imp 9256 9259
imp 9260 13
imp 9261 13
imp 1025 9262
imp 9263 13
imp 9264 13
imp 9209 9265
imp 9266 13
imp 9267 13
all 9268
imp 9269 13
imp 9270 995
imp 9251 9271
all 9272
all 9273
imp 9274 13
imp 9232 9275
imp 9276 13
imp 9163 9277
imp 9152 9278
imp 779 9279
imp 9126 9280
imp 9122 9281
imp 744 9282
imp 740 9283
imp 9118 9284
all 9285
all 9286
all 9287
all 9288
all 9289
all 9290
imp 2237 9291
imp 724 9292
imp 2232 9293
imp 2182 9294
imp 118 9295
imp 2177 9296
imp 933 9297
imp 2166 9298
all 9299
= 731 2804
imp 9301 13
all 9302
imp 9303 13
= 747 237
imp 9305 13
all 9306
imp 9307 13
imp 6286 763
imp 724 9309
imp 755 9310
all 9311
* 242 236
s 9313
= 781 9314
imp 9315 13
all 9316
imp 9317 13
* 2 9314
+ 9319 320
= 308 9320
imp 9321 13
all 9322
imp 9323 13
imp 9324 13
imp 9318 9325
imp 9326 13
imp 9327 820
imp 9328 13
imp 9329 13
all 9330
imp 9331 13
imp 9332 13
all 9333
imp 9334 13
imp 9335 13
all 9336
imp 9337 13
imp 9327 857
imp 9339 13
imp 9340 13
all 9341
imp 9342 13
imp 9343 13
all 9344
imp 9345 13
imp 9346 13
all 9347
imp 9348 13
imp 9349 1054
imp 9338 9350
imp 779 9351
imp 9312 9352
imp 9308 9353
imp 744 9354
imp 740 9355
imp 9304 9356
all 9357
all 9358
all 9359
all 9360
all 9361
all 9362
imp 730 9363
imp 724 9364
imp 2721 9365
imp 2682 9366
imp 118 9367
imp 563 9368
imp 2663 9369
imp 2659 9370
all 9371
all 9372
= 731 237
imp 9374 13
all 9375
imp 9376 13
= 747 1560
imp 9378 13
all 9379
imp 9380 13
imp 6801 763
imp 724 9382
imp 755 9383
all 9384
* 242 308
s 9386
= 781 9387
imp 9388 13
all 9389
imp 9390 13
* 2 9387
+ 9392 320
= 60 9393
imp 9394 13
all 9395
imp 9396 13
imp 9397 13
imp 9391 9398
imp 9399 13
imp 9400 820
imp 9401 13
imp 9402 13
all 9403
imp 9404 13
imp 9405 13
all 9406
imp 9407 13
imp 9408 13
all 9409
imp 9410 13
imp 9400 857
imp 9412 13
imp 9413 13
all 9414
imp 9415 13
imp 9416 13
all 9417
imp 9418 13
imp 9419 13
all 9420
imp 9421 13
imp 9422 1054
imp 9411 9423
imp 779 9424
imp 9385 9425
imp 9381 9426
imp 744 9427
imp 740 9428
imp 9377 9429
all 9430
all 9431
all 9432
all 9433
all 9434
all 9435
imp 730 9436
imp 724 9437
imp 3042 9438
imp 3019 9439
imp 118 9440
imp 563 9441
imp 3000 9442
imp 2996 9443
all 9444
all 9445
all 9446
= 731 1560
imp 9448 13
all 9449
imp 9450 13
= 747 2080
imp 9452 13
all 9453
imp 9454 13
= 247 277
imp 9456 13
all 9457
imp 9458 13
imp 9459 763
imp 724 9460
imp 755 9461
all 9462
* 242 60
s 9464
= 781 9465
imp 9466 13
all 9467
imp 9468 13
* 2 9465
+ 9470 320
= 277 9471
imp 9472 13
all 9473
imp 9474 13
imp 9475 13
imp 9469 9476
imp 9477 13
imp 9478 820
imp 9479 13
imp 9480 13
all 9481
imp 9482 13
imp 9483 13
all 9484
imp 9485 13
imp 9486 13
all 9487
imp 9488 13
imp 9478 857
imp 9490 13
imp 9491 13
all 9492
imp 9493 13
imp 9494 13
all 9495
imp 9496 13
imp 9497 13
all 9498
imp 9499 13
imp 9500 1054
imp 9489 9501
imp 779 9502
imp 9463 9503
imp 9455 9504
imp 744 9505
imp 740 9506
imp 9451 9507
all 9508
all 9509
all 9510
all 9511
all 9512
all 9513
imp 730 9514
imp 724 9515
imp 3338 9516
imp 3315 9517
imp 118 9518
imp 563 9519
imp 3296 9520
imp 3292 9521
all 9522
all 9523
all 9524
all 9525
= 731 2080
imp 9527 13
all 9528
imp 9529 13
= 747 278
imp 9531 13
all 9532
imp 9533 13
= 247 1099
imp 9535 13
all 9536
imp 9537 13
imp 9538 763
imp 724 9539
imp 755 9540
all 9541
= 1099 789
imp 9543 13
all 9544
imp 9545 13
imp 9546 13
imp 787 9547
imp 9548 13
imp 9549 820
imp 9550 13
imp 9551 13
all 9552
imp 9553 13
imp 9554 13
all 9555
imp 9556 13
imp 9557 13
all 9558
imp 9559 13
imp 9549 857
imp 9561 13
imp 9562 13
all 9563
imp 9564 13
imp 9565 13
all 9566
imp 9567 13
imp 9568 13
all 9569
imp 9570 13
imp 9571 1054
imp 9560 9572
imp 779 9573
imp 9542 9574
imp 9534 9575
imp 744 9576
imp 740 9577
imp 9530 9578
all 9579
all 9580
all 9581
all 9582
all 9583
all 9584
imp 730 9585
imp 724 9586
imp 3611 9587
imp 3588 9588
imp 118 9589
imp 563 9590
imp 3569 9591
imp 3565 9592
all 9593
all 9594
all 9595
all 9596
all 9597
= 731 278
imp 9599 13
all 9600
imp 9601 13
= 747 1100
imp 9603 13
all 9604
imp 9605 13
= 247 1116
imp 9607 13
all 9608
imp 9609 13
imp 9610 763
imp 724 9611
imp 755 9612
all 9613
imp 9614 1057
imp 9606 9615
imp 744 9616
imp 740 9617
imp 9602 9618
all 9619
all 9620
all 9621
all 9622
all 9623
all 9624
imp 730 9625
imp 724 9626
imp 3856 9627
imp 3833 9628
imp 118 9629
imp 563 9630
imp 3814 9631
imp 3810 9632
all 9633
all 9634
all 9635
all 9636
all 9637
all 9638
= 747 1117
imp 9640 13
all 9641
imp 9642 13
imp 1130 763
imp 724 9644
imp 755 9645
all 9646
imp 9647 1057
imp 9643 9648
imp 744 9649
imp 740 9650
imp 736 9651
all 9652
all 9653
all 9654
all 9655
all 9656
all 9657
imp 730 9658
imp 724 9659
imp 4076 9660
imp 4053 9661
imp 118 9662
imp 563 9663
imp 4034 9664
imp 4030 9665
all 9666
all 9667
all 9668
all 9669
all 9670
all 9671
all 9672
imp 4224 1070
imp 4201 9674
imp 118 9675
imp 563 9676
imp 4182 9677
imp 4178 9678
all 9679
all 9680
all 9681
all 9682
all 9683
all 9684
all 9685
all 9686
spec 1085 198 4240
spec 9687 55 9688
spec 9673 181 9689
spec 9639 0 9690
spec 9598 172 9691
spec 9526 26 9692
spec 9447 19 9693
spec 9373 7 9694
spec 9300 1 9695
spec 9114 2 9696
intro 9697
gen 9698
gen 9699
gen 9700
gen 9701
gen 9702
gen 9703
gen 9704
gen 9705
gen 9706
gen 9707
mp 1097 8917 9708"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, ((((n5 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n14) → False)) → False) → (((Nat.succ 0) + n15) = n14)) → ((((∀ n16 : Nat, (((n14 + n16) = (Nat.succ 0)) → False)) → False) → (n15 = 0)) → False)) → False) → ((n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 = (((n13 + n14) * (n13 + n14)) + n13)) → ((((n12 = (((n15 + n16) * (n15 + n16)) + n15)) → ((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((Nat.succ n10) * n19) = n17) → (((((((∀ n32 : Nat, ((((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))) → False)) → False) → False)) → False) → (((((((∀ n32 : Nat, ((((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))) → False)) → False) → False)) → False) → ((n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7)))) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9)))) → False)) → False) → ((((∀ n10 : Nat, (((n7 * n10) = n9) → False)) → False) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ n2)) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n10) + n16) = n9) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n11) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ (n9 * n11)) + n16) = (Nat.succ n1)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 + n17) = n10) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = n16) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n17 * n18) = n16) → False)) → False) → (((n17 = (Nat.succ 0)) → False) → (n17 = n16)))) → False)) → False) → (((∀ n17 : Nat, (((n16 * n17) = n1) → False)) → False) → ((∀ n17 : Nat, (((n16 * n17) = n11) → False)) → False))))) → ((((∀ n16 : Nat, (((n8 * n16) = (n9 * n11)) → False)) → False) → ((∀ n16 : Nat, ((((n8 * n9) * n16) = (n9 * n11)) → False)) → False)) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n19 : Nat, ((n3 = ((n19 * (Nat.succ ((Nat.succ n10) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (((n12 + (((n13 + n16) * (n13 + n16)) + n13)) * (n12 + (((n13 + n16) * (n13 + n16)) + n13))) + n12)) + n19) = (Nat.succ ((Nat.succ n11) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n11) * n18))) + (((n12 + (((n13 + n16) * (n13 + n16)) + n13)) * (n12 + (((n13 + n16) * (n13 + n16)) + n13))) + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n19 : Nat, ((n3 = ((n19 * (Nat.succ ((Nat.succ n10) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) + n19) = (Nat.succ ((Nat.succ (n9 * n11)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (n9 * n11)) * n18))) + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((((∀ n19 : Nat, (((n7 + n19) = (Nat.succ 0)) → False)) → False) → (n16 = 0)) → (((((n14 = 0) → (n16 = 0)) → (((((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n16) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n19 * n18) = n14) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n7) → False)) → False) → (((n14 = 0) → False) → (((∀ n19 : Nat, (((n7 * n19) = n18) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n18 : Nat, ((((((∀ n19 : Nat, (((n7 + n19) = (Nat.succ 0)) → False)) → False) → (n17 = 0)) → (((((n12 = 0) → (n17 = 0)) → (((((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n17) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n17) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n17) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n19 * n18) = n12) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n7) → False)) → False) → (((n12 = 0) → False) → (((∀ n19 : Nat, (((n7 * n19) = n18) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n16 = n17))))) → ((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((((∀ n19 : Nat, (((n7 + n19) = (Nat.succ 0)) → False)) → False) → (n16 = 0)) → (((((n15 = 0) → (n16 = 0)) → (((((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n16) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n19 * n18) = n15) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n7) → False)) → False) → (((n15 = 0) → False) → (((∀ n19 : Nat, (((n7 * n19) = n18) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n18 : Nat, ((((((∀ n19 : Nat, (((n7 + n19) = (Nat.succ 0)) → False)) → False) → (n17 = 0)) → (((((n13 = 0) → (n17 = 0)) → (((((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n17) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n17) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n17) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n19 * n18) = n13) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n7) → False)) → False) → (((n13 = 0) → False) → (((∀ n19 : Nat, (((n7 * n19) = n18) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n16 = n17))))) → False)) → False))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, ((((n5 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n14) → False)) → False) → (((Nat.succ 0) + n15) = n14)) → ((((∀ n16 : Nat, (((n14 + n16) = (Nat.succ 0)) → False)) → False) → (n15 = 0)) → False)) → False) → ((n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 = (((n13 + n14) * (n13 + n14)) + n13)) → ((((n12 = (((n15 + n16) * (n15 + n16)) + n15)) → ((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((Nat.succ n10) * n19) = n17) → (((((((∀ n32 : Nat, ((((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))) → False)) → False) → False)) → False) → (((((((∀ n32 : Nat, ((((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))) → False)) → False) → False)) → False) → ((n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7)))) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9)))) → False)) → False) → ((((∀ n10 : Nat, (((n7 * n10) = n9) → False)) → False) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n10) + n24) = (Nat.succ n2)) → False)) → False) → (((∀ n24 : Nat, ((((Nat.succ n10) + n24) = n9) → False)) → False) → (((∀ n24 : Nat, ((((Nat.succ 0) + n24) = n11) → False)) → False) → (((∀ n24 : Nat, ((((Nat.succ (n9 * n11)) + n24) = (Nat.succ n1)) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((n24 + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = n24) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((n25 * n26) = n24) → False)) → False) → (((n25 = (Nat.succ 0)) → False) → (n25 = n24)))) → False)) → False) → (((∀ n25 : Nat, (((n24 * n25) = n1) → False)) → False) → ((∀ n25 : Nat, (((n24 * n25) = n11) → False)) → False))))) → ((((∀ n24 : Nat, (((n8 * n24) = (n9 * n11)) → False)) → False) → ((∀ n24 : Nat, ((((n8 * n9) * n24) = (n9 * n11)) → False)) → False)) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((n24 + n25) * (n24 + n25)) + n24)) + n26) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n26 : Nat, ((n3 = ((n26 * (Nat.succ ((Nat.succ n10) * n4))) + (((n24 + n25) * (n24 + n25)) + n24))) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (((n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13))) + n12)) + n26) = (Nat.succ ((Nat.succ n11) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + (((n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13))) + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (((n24 + n25) * (n24 + n25)) + n24)) + n26) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n26 : Nat, ((n3 = ((n26 * (Nat.succ ((Nat.succ n10) * n4))) + (((n24 + n25) * (n24 + n25)) + n24))) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ (((n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19)) * (n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19))) + n18)) + n26) = (Nat.succ ((Nat.succ (n9 * n11)) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ (n9 * n11)) * n25))) + (((n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19)) * (n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19))) + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((((∀ n27 : Nat, (((n7 + n27) = (Nat.succ 0)) → False)) → False) → (n24 = 0)) → (((((n18 = 0) → (n24 = 0)) → (((((∀ n27 : Nat, (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n27 * n26) = n18) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = n7) → False)) → False) → (((n18 = 0) → False) → (((∀ n27 : Nat, (((n7 * n27) = n26) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n26 : Nat, ((((((∀ n27 : Nat, (((n7 + n27) = (Nat.succ 0)) → False)) → False) → (n25 = 0)) → (((((n12 = 0) → (n25 = 0)) → (((((∀ n27 : Nat, (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n25) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n25) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n25) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n27 * n26) = n12) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = n7) → False)) → False) → (((n12 = 0) → False) → (((∀ n27 : Nat, (((n7 * n27) = n26) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n24 = n25))))) → ((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((((∀ n27 : Nat, (((n7 + n27) = (Nat.succ 0)) → False)) → False) → (n24 = 0)) → (((((n19 = 0) → (n24 = 0)) → (((((∀ n27 : Nat, (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n27 * n26) = n19) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = n7) → False)) → False) → (((n19 = 0) → False) → (((∀ n27 : Nat, (((n7 * n27) = n26) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n26 : Nat, ((((((∀ n27 : Nat, (((n7 + n27) = (Nat.succ 0)) → False)) → False) → (n25 = 0)) → (((((n13 = 0) → (n25 = 0)) → (((((∀ n27 : Nat, (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n25) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n25) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n25) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n27 * n26) = n13) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = n7) → False)) → False) → (((n13 = 0) → False) → (((∀ n27 : Nat, (((n7 * n27) = n26) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n24 = n25))))) → False)) → False)))))))))))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (∃ n11 : Nat, ((n5 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)))))))) ∧ ((((∃ n16 : Nat, (((Nat.succ 0) + n16) = n14)) → (((Nat.succ 0) + n15) = n14)) ∧ ((∃ n16 : Nat, ((n14 + n16) = (Nat.succ 0))) → (n15 = 0))) ∧ (n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((n11 = (((n13 + n14) * (n13 + n14)) + n13)) ∧ ((n12 = (((n15 + n16) * (n15 + n16)) + n15)) ∧ (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((Nat.succ n10) * n19) = n17) ∧ (((∃ n32 : Nat, (((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))))) ∧ (((∃ n32 : Nat, (((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))))) ∧ (n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27)))))))))))))))))))) ∧ (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → False) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) ∧ (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19))))))))))))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14))))))))))))))))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n7)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n7)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n8)) → ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, ((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n8)) → ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)))))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, ((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))))))) → False)))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n9)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9))))) → (((∃ n10 : Nat, ((n7 * n10) = n9)) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ n2))) → ((∃ n16 : Nat, (((Nat.succ n10) + n16) = n9)) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n11)) → ((∃ n16 : Nat, (((Nat.succ (n9 * n11)) + n16) = (Nat.succ n1))) → ((∀ n16 : Nat, ((∃ n17 : Nat, ((n16 + n17) = n10)) → (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = n16)) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, ((n17 * n18) = n16)) → (((n17 = (Nat.succ 0)) → False) → (n17 = n16))))) → ((∃ n17 : Nat, ((n16 * n17) = n1)) → (∃ n17 : Nat, ((n16 * n17) = n11)))))) → (((∃ n16 : Nat, ((n8 * n16) = (n9 * n11))) → (∃ n16 : Nat, (((n8 * n9) * n16) = (n9 * n11)))) → ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n19 : Nat, (n3 = ((n19 * (Nat.succ ((Nat.succ n10) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))))) ∧ ((∃ n19 : Nat, (((Nat.succ (((n12 + (((n13 + n16) * (n13 + n16)) + n13)) * (n12 + (((n13 + n16) * (n13 + n16)) + n13))) + n12)) + n19) = (Nat.succ ((Nat.succ n11) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n11) * n18))) + (((n12 + (((n13 + n16) * (n13 + n16)) + n13)) * (n12 + (((n13 + n16) * (n13 + n16)) + n13))) + n12))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (((n17 + n18) * (n17 + n18)) + n17)) + n19) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n19 : Nat, (n3 = ((n19 * (Nat.succ ((Nat.succ n10) * n4))) + (((n17 + n18) * (n17 + n18)) + n17))))) ∧ ((∃ n19 : Nat, (((Nat.succ (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14)) + n19) = (Nat.succ ((Nat.succ (n9 * n11)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (n9 * n11)) * n18))) + (((n14 + (((n15 + n16) * (n15 + n16)) + n15)) * (n14 + (((n15 + n16) * (n15 + n16)) + n15))) + n14))))))))) → ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((∃ n19 : Nat, ((n7 + n19) = (Nat.succ 0))) → (n16 = 0)) ∧ (((n14 = 0) → (n16 = 0)) ∧ ((∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n16)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)))))))) ∧ ((n19 * n18) = n14))) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n7)) → (((n14 = 0) → False) → ((∃ n19 : Nat, ((n7 * n19) = n18)) → False))))))) → ((∃ n18 : Nat, (((∃ n19 : Nat, ((n7 + n19) = (Nat.succ 0))) → (n17 = 0)) ∧ (((n12 = 0) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n17)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n17) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n17) * n21))) + n19)))))))) ∧ ((n19 * n18) = n12))) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n7)) → (((n12 = 0) → False) → ((∃ n19 : Nat, ((n7 * n19) = n18)) → False))))))) → (n16 = n17))))) ∧ (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((∃ n19 : Nat, ((n7 + n19) = (Nat.succ 0))) → (n16 = 0)) ∧ (((n15 = 0) → (n16 = 0)) ∧ ((∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n16)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)))))))) ∧ ((n19 * n18) = n15))) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n7)) → (((n15 = 0) → False) → ((∃ n19 : Nat, ((n7 * n19) = n18)) → False))))))) → ((∃ n18 : Nat, (((∃ n19 : Nat, ((n7 + n19) = (Nat.succ 0))) → (n17 = 0)) ∧ (((n13 = 0) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n17)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n7)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n7))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n17) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n17) * n21))) + n19)))))))) ∧ ((n19 * n18) = n13))) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n7)) → (((n13 = 0) → False) → ((∃ n19 : Nat, ((n7 * n19) = n18)) → False))))))) → (n16 = n17)))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (∃ n11 : Nat, ((n5 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)))))))) ∧ ((((∃ n16 : Nat, (((Nat.succ 0) + n16) = n14)) → (((Nat.succ 0) + n15) = n14)) ∧ ((∃ n16 : Nat, ((n14 + n16) = (Nat.succ 0))) → (n15 = 0))) ∧ (n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((n11 = (((n13 + n14) * (n13 + n14)) + n13)) ∧ ((n12 = (((n15 + n16) * (n15 + n16)) + n15)) ∧ (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((Nat.succ n10) * n19) = n17) ∧ (((∃ n32 : Nat, (((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))))) ∧ (((∃ n32 : Nat, (((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))))) ∧ (n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27)))))))))))))))))))) ∧ (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → False) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) ∧ (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19))))))))))))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14))))))))))))))))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n7)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n7)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n8)) → ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, ((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n8)) → ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)))))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, ((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))))))) → False)))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n9)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9))))) → (((∃ n10 : Nat, ((n7 * n10) = n9)) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n10) + n24) = (Nat.succ n2))) → ((∃ n24 : Nat, (((Nat.succ n10) + n24) = n9)) → ((∃ n24 : Nat, (((Nat.succ 0) + n24) = n11)) → ((∃ n24 : Nat, (((Nat.succ (n9 * n11)) + n24) = (Nat.succ n1))) → ((∀ n24 : Nat, ((∃ n25 : Nat, ((n24 + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = n24)) ∧ (∀ n25 : Nat, ((∃ n26 : Nat, ((n25 * n26) = n24)) → (((n25 = (Nat.succ 0)) → False) → (n25 = n24))))) → ((∃ n25 : Nat, ((n24 * n25) = n1)) → (∃ n25 : Nat, ((n24 * n25) = n11)))))) → (((∃ n24 : Nat, ((n8 * n24) = (n9 * n11))) → (∃ n24 : Nat, (((n8 * n9) * n24) = (n9 * n11)))) → ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((n24 + n25) * (n24 + n25)) + n24)) + n26) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n26 : Nat, (n3 = ((n26 * (Nat.succ ((Nat.succ n10) * n4))) + (((n24 + n25) * (n24 + n25)) + n24))))) ∧ ((∃ n26 : Nat, (((Nat.succ (((n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13))) + n12)) + n26) = (Nat.succ ((Nat.succ n11) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + (((n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13)) * (n12 + (((n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14)) * (n13 + (((n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15)) * (n14 + (((n15 + (((n16 + n17) * (n16 + n17)) + n16)) * (n15 + (((n16 + n17) * (n16 + n17)) + n16))) + n15))) + n14))) + n13))) + n12)))))))) → ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (((n24 + n25) * (n24 + n25)) + n24)) + n26) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n26 : Nat, (n3 = ((n26 * (Nat.succ ((Nat.succ n10) * n4))) + (((n24 + n25) * (n24 + n25)) + n24))))) ∧ ((∃ n26 : Nat, (((Nat.succ (((n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19)) * (n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19))) + n18)) + n26) = (Nat.succ ((Nat.succ (n9 * n11)) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ (n9 * n11)) * n25))) + (((n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19)) * (n18 + (((n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21)) * (n20 + (((n21 + (((n22 + n23) * (n22 + n23)) + n22)) * (n21 + (((n22 + n23) * (n22 + n23)) + n22))) + n21))) + n20))) + n19))) + n18)))))))) → ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((∃ n27 : Nat, ((n7 + n27) = (Nat.succ 0))) → (n24 = 0)) ∧ (((n18 = 0) → (n24 = 0)) ∧ ((∃ n27 : Nat, ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ ((n27 * n26) = n18))) ∧ ((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = n7)) → (((n18 = 0) → False) → ((∃ n27 : Nat, ((n7 * n27) = n26)) → False))))))) → ((∃ n26 : Nat, (((∃ n27 : Nat, ((n7 + n27) = (Nat.succ 0))) → (n25 = 0)) ∧ (((n12 = 0) → (n25 = 0)) ∧ ((∃ n27 : Nat, ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n25)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n25) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n25) * n29))) + n27)))))))) ∧ ((n27 * n26) = n12))) ∧ ((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = n7)) → (((n12 = 0) → False) → ((∃ n27 : Nat, ((n7 * n27) = n26)) → False))))))) → (n24 = n25))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((∃ n27 : Nat, ((n7 + n27) = (Nat.succ 0))) → (n24 = 0)) ∧ (((n19 = 0) → (n24 = 0)) ∧ ((∃ n27 : Nat, ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ ((n27 * n26) = n19))) ∧ ((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = n7)) → (((n19 = 0) → False) → ((∃ n27 : Nat, ((n7 * n27) = n26)) → False))))))) → ((∃ n26 : Nat, (((∃ n27 : Nat, ((n7 + n27) = (Nat.succ 0))) → (n25 = 0)) ∧ (((n13 = 0) → (n25 = 0)) ∧ ((∃ n27 : Nat, ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n25)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ (n31 * n7)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + (n31 * n7))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n25) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n25) * n29))) + n27)))))))) ∧ ((n27 * n26) = n13))) ∧ ((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = n7)) → (((n13 = 0) → False) → ((∃ n27 : Nat, ((n7 * n27) = n26)) → False))))))) → (n24 = n25))))))))))))))))))))))))))))))))))))))))))))))) :=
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
