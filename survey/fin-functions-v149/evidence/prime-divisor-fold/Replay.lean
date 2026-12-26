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
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
imp 25 10
all 26
= 4 12
imp 28 7
all 29
imp 30 7
v n3
= 11 32
imp 33 7
all 34
imp 35 7
= 3 12
imp 18 37
imp 36 38
all 39
imp 40 7
imp 31 41
imp 42 7
+ 1 3
= 44 5
imp 45 7
all 46
imp 47 7
s 5
+ 49 3
= 50 12
imp 51 7
all 52
imp 53 7
imp 16 7
imp 54 55
imp 56 7
imp 57 7
imp 48 58
imp 59 7
imp 60 17
imp 17 60
imp 62 7
imp 61 63
imp 64 7
imp 43 65
all 66
all 67
+ 5 3
= 69 12
imp 70 7
all 71
imp 72 7
imp 73 55
imp 74 7
imp 75 7
imp 48 76
imp 77 7
imp 78 20
imp 20 78
imp 80 7
imp 79 81
imp 82 7
imp 43 83
all 84
all 85
imp 86 7
imp 68 87
imp 88 7
imp 89 7
imp 27 90
imp 91 7"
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
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
= 7 5
imp 132 89
all 133
imp 134 89
imp 135 89
all 136
s 17
+ 138 1
= 139 5
imp 140 89
all 141
imp 142 89
imp 109 89
imp 143 144
all 145
all 146
s 51
+ 148 1
= 149 5
imp 150 89
all 151
imp 152 89
= 59 17
imp 154 89
all 155
imp 156 89
= 1 51
imp 158 89
= 1 5
imp 159 160
imp 157 161
all 162
imp 163 89
imp 153 164
imp 165 89
imp 166 153
all 167
= 149 17
imp 169 89
all 170
imp 171 89
= 59 117
imp 173 89
all 174
imp 175 89
= 1 17
imp 159 177
imp 176 178
all 179
imp 180 89
imp 172 181
imp 182 89
+ 51 1
= 184 5
imp 185 89
all 186
imp 187 89
= 7 17
imp 189 89
all 190
imp 191 89
imp 157 89
imp 192 193
imp 194 89
imp 195 89
imp 188 196
imp 197 89
imp 198 158
imp 158 198
imp 200 89
imp 199 201
imp 202 89
imp 183 203
all 204
all 205
= 8 17
imp 207 89
all 208
imp 209 89
imp 210 193
imp 211 89
imp 212 89
imp 188 213
imp 214 89
imp 215 161
imp 161 215
imp 217 89
imp 216 218
imp 219 89
imp 183 220
all 221
all 222
imp 223 89
imp 206 224
imp 225 89
hyp
mp 168 227 227
mp 206 227 227
mp 223 229 227
intro 230
mp 226 228 231
intro 232
intro 233
mp 180 227 227
intro 235
intro 236
mp 182 227 237
intro 238
dne 239
spec 179 1 240
mp 157 241 227
mp 159 242 227
intro 243
intro 244
mp 157 227 227
intro 246
intro 247
mp 211 227 248
intro 249
dne 250
mp 157 245 251
intro 252
mp 210 227 227
intro 254
intro 255
mp 211 227 256
intro 257
dne 258
mp 210 253 259
intro 260
mp 212 227 227
intro 262
intro 263
mp 214 227 264
intro 265
dne 266
mp 212 261 267
intro 268
mp 188 227 227
intro 270
intro 271
mp 214 227 272
intro 273
dne 274
mp 188 269 275
intro 276
mp 215 277 227
intro 278
mp 216 227 279
= 8 117
imp 281 89
all 282
imp 283 89
imp 176 89
imp 284 285
imp 286 89
imp 287 89
imp 188 288
imp 289 89
mp 159 227 227
refl 1
law 292
subst 160 1 5 291 293
= 25 17
imp 295 89
all 296
imp 297 89
= 70 17
imp 299 89
all 300
imp 301 89
imp 302 89
imp 298 303
imp 304 89
= 184 17
imp 306 89
all 307
imp 308 89
= 184 148
imp 310 89
all 311
imp 312 89
imp 153 188
imp 313 314
imp 113 188
imp 309 316
all 317
spec 130 51 227
spec 318 148 319
spec 315 5 320
spec 107 51 227
mp 313 321 322
mp 172 227 227
intro 324
intro 325
mp 182 227 326
intro 327
dne 328
mp 172 323 329
mp 309 227 330
spec 102 5 227
mp 298 227 332
spec 92 5 227
mp 302 333 334
intro 335
mp 305 331 336
intro 337
subst 290 5 1 294 338
mp 215 227 339
intro 340
subst 160 1 51 227 293
= 55 17
imp 343 89
all 344
imp 345 89
imp 346 89
imp 309 347
imp 348 89
= 184 51
imp 350 89
all 351
imp 352 89
spec 102 51 227
mp 353 227 354
spec 97 5 227
mp 346 331 356
intro 357
mp 349 355 358
intro 359
subst 290 51 1 342 360
mp 215 227 361
intro 362
mp 159 341 363
intro 364
dne 365
intro 366
mp 217 280 367
intro 368
intro 369
gen 370
gen 371
mp 223 234 372
intro 373
spec 146 1 227
spec 145 5 375
mp 192 376 227
mp 160 377 243
intro 378
dne 379
intro 380
mp 194 227 248
intro 382
dne 383
mp 157 381 384
intro 385
mp 192 227 227
intro 387
intro 388
mp 194 227 389
intro 390
dne 391
mp 192 386 392
intro 393
mp 195 227 227
intro 395
intro 396
mp 197 227 397
intro 398
dne 399
mp 195 394 400
intro 401
mp 197 227 272
intro 403
dne 404
mp 188 402 405
intro 406
mp 198 407 227
intro 408
mp 199 227 409
= 7 117
imp 411 89
all 412
imp 413 89
imp 414 285
imp 415 89
imp 416 89
imp 188 417
imp 418 89
imp 172 347
imp 420 89
mp 172 227 329
mp 346 422 356
intro 423
mp 421 355 424
intro 425
subst 419 51 1 342 426
intro 427
mp 200 410 428
intro 429
intro 430
gen 431
gen 432
mp 206 374 433
intro 434
mp 153 227 227
intro 436
intro 437
mp 165 227 438
intro 439
dne 440
intro 441
gen 442
mp 168 435 443
intro 444
= 139 17
imp 446 89
all 447
imp 448 89
spec 136 5 227
s 117
+ 451 1
= 452 17
imp 453 89
all 454
imp 455 89
= 452 5
imp 457 89
all 458
imp 459 89
imp 113 460
imp 456 461
v n4
s 463
+ 464 1
= 465 17
imp 466 89
all 467
imp 468 89
= 465 5
imp 470 89
all 471
imp 472 89
imp 113 473
imp 469 474
all 475
spec 130 6 227
spec 476 1 477
spec 462 5 478
mp 143 479 227
spec 115 1 227
spec 114 5 481
refl 5
law 483
subst 177 5 1 227 484
mp 160 482 485
mp 210 480 486
mp 449 450 487
intro 488
intro 489
gen 490
gen 491
mp 147 445 492
intro 493
s 1
= 495 0
nz 1
law 497
+ 5 495
+ 5 0
= 499 500
+ 1 6
+ 1 0
= 502 503
= 6 0
imp 504 505
+ 1 138
= 507 13
= 138 5
imp 508 509
all 510
spec 46 495 227
spec 511 0 512
spec 506 5 513
+ 17 6
= 515 1
+ 138 5
= 517 1
+ 17 0
= 1 519
add0 5
law 521
refl 500
law 523
subst 520 500 5 522 524
subst 518 5 500 525 227
+ 51 13
= 1 517
+ 51 5
+ 529 1
+ 51 17
+ 531 5
= 532 1
+ 51 8
+ 51 18
= 535 184
= 25 42
spec 15 5 227
spec 537 1 538
refl 534
law 540
subst 536 8 13 539 541
+ 531 1
+ 51 25
= 543 544
= 530 534
all 546
spec 23 51 227
spec 547 5 548
spec 545 1 549
subst 533 534 527 542 550
= 517 13
= 138 1
+ 5 51
spec 537 51 538
+ 17 51
= 1 556
= 556 1
s 500
s 519
= 560 495
refl 559
law 562
subst 561 500 5 522 563
addS 5 0
law 565
subst 558 559 6 564 566
refl 554
law 568
subst 557 554 6 567 569
subst 553 554 529 555 570
refl 7
law 572
subst 552 6 529 571 573
subst 518 530 527 551 574
subst 528 7 527 575 573
+ 5 184
+ 17 529
= 578 1
+ 17 184
= 580 544
+ 117 8
+ 5 118
= 582 583
all 584
spec 34 5 227
spec 585 51 586
spec 581 1 587
subst 579 534 527 542 588
= 515 25
= 6 1
+ 1 51
spec 15 1 227
spec 14 51 593
= 1 554
= 554 1
s 503
= 559 495
add0 1
law 599
refl 597
law 601
subst 598 503 1 600 602
addS 1 0
law 604
subst 596 597 495 603 605
refl 592
law 607
subst 595 592 495 606 608
subst 591 592 184 594 609
refl 499
law 611
subst 590 495 184 610 612
subst 516 577 527 589 613
subst 516 527 7 576 614
subst 516 7 500 526 615
mp 501 514 616
mp 496 498 617
mp 89 227 618
intro 619
gen 620
mp 134 227 621
intro 622
dne 623
intro 624
gen 625
mp 137 494 626
intro 627
+ 463 1
= 629 17
imp 630 89
all 631
imp 632 89
v n5
+ 634 1
= 635 117
imp 636 89
all 637
imp 638 89
+ 463 8
= 640 17
spec 637 8 227
+ 634 18
= 643 1
= 1 117
+ 463 5
= 1 646
refl 118
law 648
subst 647 118 17 227 649
refl 17
law 651
subst 645 17 118 650 652
= 643 13
= 1 463
+ 634 17
= 1 656
refl 646
law 658
subst 657 646 117 227 659
refl 117
law 661
subst 655 117 646 660 662
+ 5 463
+ 1 664
+ 646 1
+ 656 5
= 1 667
= 667 1
+ 664 1
+ 17 634
+ 671 5
= 672 1
+ 1 463
+ 5 674
spec 585 1 586
spec 32 463 676
+ 5 629
+ 634 5
+ 17 679
= 680 25
+ 1 634
= 635 682
spec 15 463 227
spec 683 1 684
refl 678
law 686
subst 681 629 674 685 687
+ 671 1
+ 17 635
= 689 690
+ 117 5
+ 692 1
= 693 582
all 694
spec 23 5 227
spec 695 463 696
spec 691 1 697
subst 673 678 675 688 698
subst 673 675 665 677 699
= 667 13
spec 683 5 684
refl 666
law 703
subst 701 646 664 702 704
subst 669 670 665 700 705
subst 668 666 665 706 704
+ 463 13
+ 5 17
+ 634 709
= 710 1
+ 1 646
+ 5 656
= 713 8
refl 712
law 715
subst 714 646 664 702 716
+ 634 8
+ 5 635
= 718 719
v n6
+ 721 8
+ 721 1
+ 5 723
= 722 724
all 725
spec 34 463 227
spec 726 1 727
spec 720 5 728
subst 711 712 665 717 729
= 643 635
refl 640
law 732
subst 731 8 13 539 733
subst 644 708 665 730 734
subst 644 665 666 707 735
subst 654 646 117 663 736
subst 644 118 17 653 737
mp 641 642 738
intro 739
mp 639 227 740
intro 741
gen 742
mp 121 227 743
intro 744
dne 745
mp 633 227 746
intro 747
gen 748
mp 121 227 749
intro 750
dne 751
intro 752
intro 753
gen 754
gen 755
gen 756
mp 131 628 757
intro 758
= 500 1
spec 111 0 227
= 519 1
subst 762 5 1 227 522
mp 760 761 763
intro 764
intro 765
gen 766
gen 767
mp 116 759 768
intro 769
= 592 495
spec 105 51 227
= 1 6
refl 495
law 774
subst 773 495 184 610 775
subst 596 184 495 776 594
mp 771 772 777
intro 778
gen 779
mp 108 770 780
intro 781
= 503 1
spec 100 0 227
mp 783 784 600
intro 785
gen 786
mp 103 782 787
intro 788
spec 95 1 227
spec 56 1 227
mp 56 790 791
intro 792
gen 793
mp 98 789 794
intro 795
spec 90 51 227
spec 53 1 227
mp 53 797 798
intro 799
gen 800
mp 93 796 801
intro 802
* 69 495
* 5 495
* 17 805
= 804 806
imp 84 807
all 808
* 59 0
* 1 0
* 5 811
= 810 812
ind 84
* 69 0
= 815 1
= 0 1
* 5 0
* 17 0
= 819 70
= 1 818
mul0 1
law 822
refl 811
law 824
subst 821 811 0 823 825
refl 818
law 827
subst 820 0 811 826 828
= 1 819
mul0 5
law 831
subst 830 818 0 832 828
subst 817 818 812 829 833
mul0 59
law 835
subst 816 0 812 834 836
mp 813 814 837
* 117 17
* 839 6
= 840 1
+ 82 69
* 839 5
+ 843 839
= 844 1
+ 83 69
* 117 69
+ 847 839
= 848 1
+ 59 5
* 17 850
+ 69 17
* 117 852
* 117 1
= 853 854
* 17 6
= 1 856
mulS 5 1
law 858
refl 805
law 860
subst 857 805 850 859 861
refl 851
law 863
subst 855 850 805 862 864
= 1 853
+ 69 1
* 117 867
+ 847 854
= 868 869
* 463 8
* 463 5
* 463 1
+ 872 873
= 871 874
all 875
spec 74 17 227
spec 876 59 877
spec 870 5 878
subst 866 851 846 879 864
subst 849 851 806 865 880
+ 1 839
= 844 882
refl 842
law 884
subst 883 82 83 227 885
subst 845 846 806 881 886
mulS 69 1
law 888
subst 841 842 806 887 889
intro 890
gen 891
mp 809 838 892
gen 893
gen 894
mp 87 803 895
intro 896
+ 117 17
* 898 5
= 899 1
* 1 18
* 5 898
= 902 1
* 1 17
+ 904 64
* 5 117
* 5 17
+ 906 907
= 908 1
+ 70 64
* 117 5
+ 911 907
+ 911 1
= 912 913
spec 66 1 227
spec 65 5 915
refl 910
law 917
subst 914 64 59 916 918
+ 1 907
= 908 920
spec 65 17 915
refl 905
law 923
subst 921 904 70 922 924
subst 909 910 77 919 925
* 5 118
+ 906 59
= 927 928
spec 74 1 227
spec 73 17 930
spec 929 5 931
subst 903 905 77 926 932
* 898 1
* 1 898
= 934 935
spec 66 18 227
spec 936 1 937
subst 900 901 77 933 938
gen 939
gen 940
gen 941
mp 81 897 942
intro 943
* 17 499
* 17 495
+ 69 946
= 945 947
imp 72 948
all 949
* 5 503
+ 59 818
= 951 952
ind 72
* 17 500
= 955 1
= 69 1
+ 59 0
+ 69 0
= 959 867
refl 958
law 961
subst 960 0 818 833 962
= 1 959
add0 59
law 965
subst 964 958 59 966 962
subst 957 958 952 963 967
= 955 70
refl 951
law 970
subst 969 503 1 600 971
subst 956 59 952 968 972
mp 953 954 973
* 117 515
= 975 1
* 17 9
s 18
* 117 978
= 979 1
+ 68 17
* 117 18
+ 982 117
= 983 1
+ 71 17
+ 839 911
+ 986 117
= 987 1
+ 70 17
+ 69 989
+ 911 117
+ 839 991
+ 839 1
= 992 993
* 117 6
= 1 995
mulS 17 1
law 997
refl 946
law 999
subst 996 946 989 998 1000
refl 990
law 1002
subst 994 989 946 1001 1003
+ 986 1
+ 839 913
= 1005 1006
* 463 117
+ 1008 5
+ 1009 1
+ 1008 8
= 1010 1011
all 1012
spec 23 69 227
spec 1013 70 1014
spec 1007 17 1015
subst 988 990 947 1004 1016
+ 1 117
= 983 1018
refl 981
law 1020
subst 1019 68 71 227 1021
subst 984 985 947 1017 1022
mulS 17 8
law 1024
subst 980 981 947 1023 1025
= 975 854
addS 5 1
law 1028
refl 945
law 1030
subst 1027 499 9 1029 1031
subst 976 977 947 1026 1032
intro 1033
gen 1034
mp 950 974 1035
gen 1036
gen 1037
mp 75 944 1038
intro 1039
* 495 5
= 805 1041
imp 65 1042
all 1043
= 811 48
ind 65
= 818 1
* 0 5
= 1 1048
spec 49 1 227
refl 48
law 1051
subst 1049 48 0 1050 1052
subst 1047 0 48 1053 823
mp 1045 1046 1054
= 856 1
= 852 1
+ 64 5
* 6 17
= 1 1059
spec 62 1 227
spec 61 5 1061
refl 1041
law 1063
subst 1060 1041 1058 1062 1064
= 852 42
refl 850
law 1067
subst 1066 59 64 227 1068
subst 1057 1058 1041 1065 1069
subst 1056 850 1041 1070 859
intro 1071
gen 1072
mp 1044 1055 1073
gen 1074
mp 67 1040 1075
intro 1076
* 6 495
+ 805 495
= 1078 1079
imp 61 1080
all 1081
* 495 0
+ 811 0
= 1083 1084
ind 61
* 6 0
= 1087 1
+ 818 0
= 1 1089
add0 811
law 1091
refl 1084
law 1093
subst 1090 1084 811 1092 1094
subst 817 811 1084 1095 826
mul0 495
law 1097
subst 1088 0 1084 1096 1098
mp 1085 1086 1099
* 138 6
= 1101 1
+ 58 6
* 138 5
+ 1104 138
= 1105 1
+ 60 6
+ 69 5
+ 1108 138
= 1109 1
+ 60 5
s 1111
+ 1108 17
s 1113
= 1114 1
+ 850 1
s 1116
+ 852 5
s 1118
= 1119 1
+ 850 495
+ 852 6
= 1122 502
refl 1121
law 1124
subst 1123 850 805 862 1125
= 1 1122
addS 850 1
law 1128
subst 1127 1121 1117 1129 1125
subst 1120 1121 1079 1126 1130
= 1114 495
+ 1108 1
+ 867 5
= 1133 1134
+ 839 5
+ 1136 1
+ 993 5
= 1137 1138
all 1139
spec 29 59 227
spec 1140 1 1141
spec 1135 5 1142
refl 1112
law 1144
subst 1132 1111 1116 1143 1145
subst 1115 1117 1079 1131 1146
addS 60 5
law 1148
subst 1110 1112 1079 1147 1149
= 1105 507
refl 1103
law 1152
subst 1151 58 60 227 1153
subst 1106 1107 1079 1150 1154
mulS 6 1
law 1156
subst 1102 1103 1079 1155 1157
intro 1158
gen 1159
mp 1082 1100 1160
gen 1161
mp 63 1077 1162
intro 1163
* 51 495
= 1165 495
imp 56 1166
all 1167
* 51 0
= 1169 0
ind 56
mul0 51
law 1172
mp 1170 1171 1173
* 51 6
= 1175 1
+ 55 51
* 51 5
+ 1178 51
= 1179 1
+ 55 0
s 1181
+ 1178 0
s 1183
= 1184 1
s 55
s 1178
= 1187 495
refl 1186
law 1189
subst 1188 55 1 227 1190
= 1184 495
add0 55
law 1193
refl 1182
law 1195
subst 1192 1181 55 1194 1196
subst 1185 1186 495 1191 1197
addS 55 0
law 1199
subst 1180 1182 495 1198 1200
mulS 51 1
law 1202
subst 1176 1177 495 1201 1203
intro 1204
gen 1205
mp 1168 1174 1206
mp 57 1164 1207
intro 1208
* 5 51
= 1210 1
+ 811 1
+ 818 5
= 1213 1
spec 3 1 227
= 1213 13
refl 1212
law 1217
subst 1216 811 0 823 1218
subst 1214 2 1 1215 1219
mulS 1 0
law 1221
subst 1211 1212 1 1220 1222
gen 1223
mp 54 1209 1224
intro 1225
* 0 495
= 1227 0
imp 49 1228
all 1229
* 0 0
= 1231 0
ind 49
mul0 0
law 1234
mp 1232 1233 1235
* 0 6
= 1237 1
+ 48 0
+ 1048 0
= 1240 1
add0 48
law 1242
subst 1241 48 0 227 1243
mulS 0 1
law 1245
subst 1238 1239 0 1244 1246
intro 1247
gen 1248
mp 1230 1236 1249
mp 50 1226 1250
intro 1251
= 118 25
= 117 17
imp 1253 1254
= 629 8
= 463 5
imp 1256 1257
all 1258
spec 40 17 227
spec 1259 5 1260
spec 1255 1 1261
= 692 1
+ 5 117
= 1264 1
spec 14 5 593
subst 1265 13 8 1266 227
= 118 1018
spec 15 17 227
spec 1268 1 1269
subst 1263 42 8 1267 1270
mp 36 1262 1271
intro 1272
gen 1273
gen 1274
gen 1275
mp 47 1252 1276
intro 1277
+ 17 495
= 1279 499
imp 1280 37
imp 38 1281
all 1282
= 500 503
imp 1284 109
ind 38
= 17 1
subst 762 503 1 600 227
subst 1287 500 1 1288 525
intro 1289
mp 1285 1286 1290
s 25
= 1292 9
inj 25 8
law 1294
s 692
= 1296 1
+ 117 6
= 1298 1
subst 1299 499 9 1029 227
= 1 1298
addS 17 1
law 1302
refl 1279
law 1304
subst 1301 1279 1292 1303 1305
subst 1297 1279 9 1300 1306
mp 1293 1295 1307
mp 36 227 1308
intro 1309
intro 1310
gen 1311
mp 1283 1291 1312
gen 1313
gen 1314
mp 41 1278 1315
intro 1316
+ 117 18
= 1318 1
+ 898 5
= 1320 1
+ 709 1
+ 17 117
+ 1323 1
+ 17 118
= 1324 1325
spec 695 17 696
spec 1326 1 1327
= 1320 13
spec 1268 5 1269
refl 19
law 1331
subst 1329 18 709 1330 1332
subst 1321 1322 31 1328 1333
= 1 1320
+ 898 1
+ 117 25
= 1336 1337
= 666 640
all 1339
spec 23 17 227
spec 1340 5 1341
spec 1338 1 1342
subst 1335 19 20 1343 1332
subst 1319 19 31 1334 1344
gen 1345
gen 1346
gen 1347
mp 35 1317 1348
intro 1349
+ 17 13
+ 692 17
= 1 1352
spec 1340 1 1341
spec 694 5 1354
refl 26
law 1356
subst 1353 26 1351 1355 1357
= 1318 118
refl 20
law 1360
subst 1359 8 13 539 1361
subst 1319 1351 26 1358 1362
subst 1321 20 26 1363 1343
gen 1364
gen 1365
gen 1366
mp 30 1350 1367
intro 1368
+ 18 495
+ 17 499
= 1370 1371
imp 21 1372
all 1373
+ 8 0
+ 5 503
= 1375 1376
ind 21
+ 18 0
= 1379 1
= 18 25
= 1 500
refl 503
law 1383
subst 1382 503 1 600 1384
refl 8
law 1386
subst 1381 1 503 1385 1387
add0 8
law 1389
subst 1380 8 1376 1388 1390
mp 1377 1378 1391
+ 898 6
= 1393 1
s 19
s 1320
= 1396 1
s 20
s 1318
= 1399 1
+ 17 9
+ 117 978
= 1402 118
= 1 515
subst 1404 499 9 1029 612
refl 1401
law 1406
subst 1403 9 499 1405 1407
= 1 1402
addS 17 8
law 1410
subst 1409 1401 1398 1411 1407
subst 1400 1401 1371 1408 1412
= 1396 495
refl 1395
law 1415
subst 1414 19 20 227 1416
subst 1397 1398 1371 1413 1417
addS 18 1
law 1419
subst 1394 1395 1371 1418 1420
intro 1421
gen 1422
mp 1374 1392 1423
gen 1424
gen 1425
mp 24 1369 1426
intro 1427
+ 495 5
= 499 1429
imp 14 1430
all 1431
= 503 2
ind 14
+ 0 5
= 1 1435
refl 2
law 1437
subst 1436 2 1 1215 1438
subst 760 1 2 1439 600
mp 1433 1434 1440
= 978 1
s 13
+ 6 17
= 1 1444
spec 11 1 227
spec 10 5 1446
refl 1429
law 1448
subst 1445 1429 1443 1447 1449
= 978 495
refl 9
law 1452
subst 1451 8 13 227 1453
subst 1442 1443 1429 1450 1454
subst 516 9 1429 1455 1029
intro 1456
gen 1457
mp 1432 1441 1458
gen 1459
mp 16 1428 1460
intro 1461
+ 6 495
s 499
= 1463 1464
imp 10 1465
all 1466
+ 495 0
= 1468 597
ind 10
+ 6 0
= 1471 1
= 6 495
subst 1473 1 503 1385 775
add0 495
law 1475
subst 1472 495 597 1474 1476
mp 1469 1470 1477
+ 138 6
= 1479 1
s 7
s 517
= 1482 1
s 9
s 978
= 1485 495
refl 1484
law 1487
subst 1486 9 499 1405 1488
= 1482 495
refl 1481
law 1491
subst 1490 7 9 227 1492
subst 1483 1484 1464 1489 1493
addS 6 1
law 1495
subst 1480 1481 1464 1494 1496
intro 1497
gen 1498
mp 1467 1478 1499
gen 1500
mp 12 1462 1501
intro 1502
+ 0 495
= 1504 495
imp 3 1505
all 1506
+ 0 0
= 1508 0
ind 3
add0 0
law 1511
mp 1509 1510 1512
+ 0 6
= 1514 1
s 2
s 1435
= 1517 495
refl 1516
law 1519
subst 1518 2 1 227 1520
addS 0 1
law 1522
subst 1515 1516 495 1521 1523
intro 1524
gen 1525
mp 1507 1513 1526
mp 4 1503 1527"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))) → (((n1 = (Nat.succ 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))) → (((((n1 = (Nat.succ 0)) → False) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (n1 = (Nat.succ 0))) ∧ ((n1 = (Nat.succ 0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))) ∧ ((((n1 = (Nat.succ 0)) → False) → (n1 = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))))))))) :=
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
