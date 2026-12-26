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
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
* 83 6
s 626
= 85 627
imp 628 10
all 629
imp 630 10
* 2 627
+ 632 83
= 14 633
imp 634 10
all 635
imp 636 10
imp 637 10
imp 631 638
imp 639 10
* 6 33
s 641
+ 642 2
s 24
* 644 0
s 645
= 643 646
imp 647 10
all 648
imp 649 10
* 2 646
+ 651 641
= 4 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 650 657
imp 658 10
imp 64 659
imp 30 660
all 661
all 662
imp 23 10
imp 663 664
imp 665 10
imp 666 10
imp 640 667
imp 668 10
imp 669 10
all 670
imp 671 10
imp 672 10
all 673
imp 674 10
imp 675 10
all 676
imp 677 10
all 678
all 679
+ 26 2
= 681 83
imp 682 10
all 683
imp 684 10
= 0 82
imp 685 686
= 4 82
imp 688 686
= 25 151
imp 690 10
all 691
imp 692 10
* 6 218
s 694
+ 695 2
= 696 646
imp 697 10
all 698
imp 699 10
+ 651 694
= 4 701
imp 702 10
all 703
imp 704 10
imp 705 10
imp 700 706
imp 707 10
imp 64 708
imp 693 709
all 710
all 711
s 33
* 713 6
s 714
= 3 715
imp 716 10
all 717
imp 718 10
* 2 715
+ 720 0
= 14 721
imp 722 10
all 723
imp 724 10
imp 725 10
imp 719 726
imp 727 10
imp 728 10
imp 712 729
imp 730 10
imp 731 10
imp 640 732
imp 733 10
imp 734 10
all 735
imp 736 10
imp 737 10
all 738
imp 739 10
* 2 0
= 741 107
imp 742 10
imp 740 743
imp 744 10
imp 745 10
all 746
imp 747 10
= 85 26
imp 749 10
all 750
imp 751 10
imp 688 10
* 26 2
= 754 0
imp 755 10
all 756
imp 757 10
imp 758 10
imp 753 759
imp 752 760
imp 761 10
imp 748 762
imp 763 10
imp 764 10
imp 689 765
imp 766 10
imp 767 10
imp 687 768
imp 769 10
imp 685 183
imp 688 183
= 25 33
imp 773 10
all 774
imp 775 10
imp 776 709
all 777
all 778
* 216 6
s 780
= 3 781
imp 782 10
all 783
imp 784 10
* 2 781
+ 786 0
= 14 787
imp 788 10
all 789
imp 790 10
imp 791 10
imp 785 792
imp 793 10
imp 794 10
imp 779 795
imp 796 10
imp 797 10
imp 640 798
imp 799 10
imp 800 10
all 801
imp 802 10
imp 803 10
all 804
imp 805 10
* 2 6
= 807 107
imp 808 10
imp 806 809
imp 810 10
imp 811 10
all 812
imp 813 10
= 754 6
imp 815 10
all 816
imp 817 10
imp 818 10
imp 753 819
imp 752 820
imp 821 10
imp 814 822
imp 823 10
imp 824 10
imp 772 825
imp 826 10
imp 827 10
imp 771 828
imp 829 10
= 0 6
imp 830 831
imp 770 832
all 833
all 834
all 835
all 836
all 837
all 838
= 208 4
imp 840 10
all 841
imp 842 10
= 374 107
imp 844 10
all 845
imp 846 10
imp 847 10
imp 194 848
imp 401 849
all 850
imp 851 10
imp 843 852
imp 853 10
imp 854 10
imp 476 855
imp 856 10
= 374 4
imp 858 10
all 859
imp 860 10
imp 861 10
imp 485 862
imp 401 863
all 864
imp 865 10
imp 378 866
imp 867 10
imp 868 10
imp 401 869
imp 870 10
= 196 4
imp 872 10
imp 194 873
imp 874 10
imp 875 10
all 876
imp 877 10
imp 190 878
imp 879 10
imp 185 880
imp 881 10
+ 14 2
= 883 6
imp 884 10
all 885
imp 886 10
imp 882 887
imp 871 888
imp 857 889
all 890
all 891
all 892
all 893
+ 5 2
= 895 0
imp 896 10
all 897
imp 898 10
* 5 26
s 900
= 25 901
imp 902 10
all 903
imp 904 10
* 2 901
+ 906 14
= 33 907
imp 908 10
all 909
imp 910 10
imp 911 10
imp 905 912
imp 913 10
+ 348 2
= 915 40
imp 916 10
all 917
imp 918 10
= 32 534
imp 920 10
all 921
imp 922 10
+ 539 6
= 158 924
imp 925 10
all 926
imp 927 10
imp 928 10
imp 923 929
imp 930 10
imp 931 887
imp 167 932
imp 919 933
all 934
all 935
all 936
imp 937 887
imp 344 938
imp 914 939
imp 317 940
imp 899 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
imp 949 10
imp 894 950
imp 951 10
imp 952 10
imp 839 953
imp 954 10
imp 955 10
imp 680 956
imp 957 10
imp 958 10
imp 625 959
imp 960 10
imp 961 10
imp 614 962
imp 963 10
imp 964 10
imp 525 965
imp 966 10
imp 967 10
imp 507 968
imp 969 10
imp 970 10
imp 472 971
imp 972 10
imp 973 10
imp 435 974
imp 975 10
imp 976 10
imp 416 977
imp 978 10
imp 979 10
imp 391 980
imp 981 10
imp 982 10
imp 283 983
imp 984 10
imp 985 10
imp 81 986
imp 987 10
= 85 151
imp 989 10
all 990
imp 991 10
= 374 158
imp 993 10
all 994
imp 995 10
= 2 151
imp 515 997
imp 996 998
all 999
imp 1000 10
imp 992 1001
imp 1002 10
= 33 82
imp 1004 10
= 26 82
imp 1006 10
= 754 40
imp 1008 10
all 1009
imp 1010 10
= 754 33
imp 1012 10
all 1013
imp 1014 10
= 374 151
imp 1016 10
all 1017
imp 1018 10
= 374 40
imp 1020 10
all 1021
imp 1022 10
= 374 33
imp 1024 10
all 1025
imp 1026 10
imp 1023 1027
imp 1019 1028
all 1029
imp 1030 10
imp 1015 1031
imp 1032 10
imp 1033 10
imp 1011 1034
imp 1035 10
* 40 2
= 1037 107
imp 1038 10
all 1039
imp 1040 10
* 33 2
= 1042 107
imp 1043 10
all 1044
imp 1045 10
* 151 2
= 1047 6
imp 1048 10
all 1049
imp 1050 10
= 1037 6
imp 1052 10
all 1053
imp 1054 10
imp 1055 818
imp 1051 1056
all 1057
imp 1058 10
imp 1046 1059
imp 1060 10
imp 1061 10
imp 1041 1062
imp 1063 10
+ 158 2
= 1065 83
imp 1066 10
all 1067
imp 1068 10
imp 1069 688
= 40 82
imp 1071 688
= 25 158
imp 1073 10
all 1074
imp 1075 10
v n15
* 6 1077
s 1078
+ 1079 2
= 1080 646
imp 1081 10
all 1082
imp 1083 10
+ 651 1078
= 4 1085
imp 1086 10
all 1087
imp 1088 10
imp 1089 10
imp 1084 1090
imp 1091 10
imp 64 1092
imp 1076 1093
all 1094
all 1095
s 40
* 1097 6
s 1098
= 3 1099
imp 1100 10
all 1101
imp 1102 10
* 2 1099
+ 1104 0
= 14 1105
imp 1106 10
all 1107
imp 1108 10
imp 1109 10
imp 1103 1110
imp 1111 10
imp 1112 10
imp 1096 1113
imp 1114 10
imp 1115 10
imp 640 1116
imp 1117 10
imp 1118 10
all 1119
imp 1120 10
imp 1121 10
all 1122
imp 1123 10
= 807 151
imp 1125 10
imp 1124 1126
imp 1127 10
imp 1128 10
all 1129
imp 1130 10
= 85 158
imp 1132 10
all 1133
imp 1134 10
imp 1071 10
* 158 2
= 1137 6
imp 1138 10
all 1139
imp 1140 10
imp 1141 10
imp 1136 1142
imp 1135 1143
imp 1144 10
imp 1131 1145
imp 1146 10
imp 1147 10
imp 1072 1148
imp 1149 10
imp 1150 10
imp 1070 1151
imp 1152 10
imp 1153 10
all 1154
imp 1155 10
imp 1069 686
imp 1004 686
imp 693 1093
all 1159
all 1160
imp 1161 729
imp 1162 10
imp 1163 10
imp 640 1164
imp 1165 10
imp 1166 10
all 1167
imp 1168 10
imp 1169 10
all 1170
imp 1171 10
= 807 40
imp 1173 10
imp 1172 1174
imp 1175 10
imp 1176 10
all 1177
imp 1178 10
imp 1005 1142
imp 1135 1180
imp 1181 10
imp 1179 1182
imp 1183 10
imp 1184 10
imp 1158 1185
imp 1186 10
imp 1187 10
imp 1157 1188
imp 1189 10
imp 1190 10
all 1191
imp 1192 10
imp 1069 184
imp 1006 184
= 25 40
imp 1196 10
all 1197
imp 1198 10
imp 1199 1093
all 1200
all 1201
s 26
* 1203 6
s 1204
= 3 1205
imp 1206 10
all 1207
imp 1208 10
* 2 1205
+ 1210 0
= 14 1211
imp 1212 10
all 1213
imp 1214 10
imp 1215 10
imp 1209 1216
imp 1217 10
imp 1218 10
imp 1202 1219
imp 1220 10
imp 1221 10
imp 640 1222
imp 1223 10
imp 1224 10
all 1225
imp 1226 10
imp 1227 10
all 1228
imp 1229 10
= 807 33
imp 1231 10
imp 1230 1232
imp 1233 10
imp 1234 10
all 1235
imp 1236 10
imp 1007 1142
imp 1135 1238
imp 1239 10
imp 1237 1240
imp 1241 10
imp 1242 10
imp 1195 1243
imp 1244 10
imp 1245 10
imp 1194 1246
imp 1247 10
imp 1248 10
all 1249
imp 1250 10
imp 1069 183
= 107 82
imp 1253 183
imp 776 1093
all 1255
all 1256
imp 1257 795
imp 1258 10
imp 1259 10
imp 640 1260
imp 1261 10
imp 1262 10
all 1263
imp 1264 10
imp 1265 10
all 1266
imp 1267 10
= 807 26
imp 1269 10
imp 1268 1270
imp 1271 10
imp 1272 10
all 1273
imp 1274 10
imp 1253 10
imp 1276 1142
imp 1135 1277
imp 1278 10
imp 1275 1279
imp 1280 10
imp 1281 10
imp 1254 1282
imp 1283 10
imp 1284 10
imp 1252 1285
imp 1286 10
imp 1287 10
all 1288
imp 1289 10
+ 4 2
= 1291 0
imp 1292 10
all 1293
imp 1294 10
= 6 0
imp 526 10
imp 1296 1297
imp 1298 10
imp 1295 1299
+ 0 2
= 1301 4
imp 1302 10
all 1303
imp 1304 10
= 6 14
= 2 0
imp 1307 10
imp 1306 1308
imp 1309 10
imp 1305 1310
imp 1311 10
imp 1300 1312
imp 1313 10
imp 1290 1314
imp 1251 1315
imp 1193 1316
imp 1156 1317
imp 1064 1318
imp 1036 1319
imp 1007 1320
imp 1005 1321
imp 1003 1322
all 1323
all 1324
all 1325
all 1326
all 1327
all 1328
all 1329
all 1330
all 1331
imp 1332 10
imp 988 1333
imp 1334 10"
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
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
* 51 5
s 1952
= 846 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 51
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
= 184 0
imp 1967 89
all 1968
imp 1969 89
* 5 394
s 1971
+ 1972 1
s 183
* 1974 127
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1971
= 142 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 355 1989
imp 1970 1990
all 1991
all 1992
imp 1966 89
imp 1993 1994
imp 1995 89
imp 1996 89
imp 1966 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
all 2005
* 183 720
s 2007
= 7 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 5
= 896 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 558
imp 541 2022
all 2023
all 2024
= 184 127
imp 2026 89
all 2027
imp 2028 89
= 394 673
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 671 2034
imp 2035 89
imp 2036 558
imp 2029 2037
imp 2025 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
* 5 549
s 2047
+ 2048 1
= 2049 1976
imp 2050 89
all 2051
imp 2052 89
+ 1981 2047
= 142 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 355 2061
imp 713 2062
all 2063
all 2064
imp 709 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 1966 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
s 542
= 184 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 2062
all 2083
all 2084
* 127 394
s 2086
+ 2087 1
s 591
* 2089 5
s 2090
= 2088 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 2086
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2085 2105
imp 2106 89
imp 2107 89
imp 1966 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2077 2116
all 2117
all 2118
all 2119
imp 2077 89
all 2121
imp 2122 89
all 2123
all 2124
* 5 542
s 2126
+ 2127 1
= 2128 1976
imp 2129 89
all 2130
imp 2131 89
+ 1981 2126
= 142 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 355 2140
imp 1970 2141
all 2142
all 2143
= 695 1953
imp 2145 89
all 2146
imp 2147 89
+ 1958 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 2144 2157
imp 2158 89
imp 2159 89
imp 1966 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 1203
all 2169
all 2170
= 695 2091
imp 2172 89
all 2173
imp 2174 89
+ 2096 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2085 2184
imp 2185 89
imp 2186 89
imp 1966 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 184 549
imp 2196 89
all 2197
imp 2198 89
* 5 720
s 2200
+ 2201 1
= 2202 1976
imp 2203 89
all 2204
imp 2205 89
+ 1981 2200
= 142 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 355 2214
imp 2199 2215
all 2216
all 2217
* 593 5
s 2219
= 695 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2218 2234
imp 2235 89
imp 2236 89
imp 1966 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
* 1 127
= 5 2246
imp 2247 89
imp 2245 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2195 2253
all 2254
all 2255
all 2256
= 592 2220
imp 2258 89
all 2259
imp 2260 89
+ 2225 142
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2218 2270
imp 2271 89
imp 2272 89
imp 1966 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2245 119
imp 2281 2282
all 2283
all 2284
all 2285
all 2286
* 5 896
s 2288
+ 2289 1
= 2290 1976
imp 2291 89
all 2292
imp 2293 89
+ 1981 2288
= 142 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 355 2302
imp 713 2303
all 2304
all 2305
imp 2306 2066
imp 2307 89
imp 2308 89
imp 1966 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
+ 720 542
= 184 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 2303
all 2323
all 2324
* 394 127
s 2326
+ 2327 1
+ 542 142
s 2329
* 2330 5
s 2331
= 2328 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 2326
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2325 2346
imp 2347 89
imp 2348 89
imp 1966 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2317 2357
all 2358
all 2359
imp 2077 2360
all 2361
all 2362
all 2363
= 184 720
imp 2365 89
all 2366
imp 2367 89
imp 2368 2303
all 2369
all 2370
* 2078 5
s 2372
= 592 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 142
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2371 2387
imp 2388 89
imp 2389 89
imp 1966 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2199 2303
all 2399
all 2400
imp 2401 2234
imp 2402 89
imp 2403 89
imp 1966 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 944
imp 2398 2413
imp 147 2414
all 2415
all 2416
all 2417
all 2418
all 2419
= 846 394
imp 2421 89
all 2422
imp 2423 89
* 5 903
s 2425
+ 2426 1
= 2427 1976
imp 2428 89
all 2429
imp 2430 89
+ 1981 2425
= 142 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 355 2439
imp 2199 2440
all 2441
all 2442
imp 2443 2234
imp 2444 89
imp 2445 89
imp 1966 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
= 64 127
imp 2454 2455
all 2456
= 1588 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
= 184 896
imp 2463 89
all 2464
imp 2465 89
imp 2466 2440
all 2467
all 2468
s 549
* 2470 5
s 2471
= 695 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 127
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 2485 89
imp 2469 2486
imp 2487 89
imp 2488 89
imp 1966 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 527
all 2498
= 143 17
imp 2500 89
all 2501
imp 2502 89
imp 2499 2503
imp 2503 2499
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2462 2508
imp 2457 2509
imp 1760 2510
imp 2424 2511
all 2512
all 2513
all 2514
all 2515
all 2516
+ 394 1
= 2518 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 780
imp 1713 780
imp 2368 2440
all 2525
all 2526
= 695 2373
imp 2528 89
all 2529
imp 2530 89
+ 2378 127
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2527 2540
imp 2541 89
imp 2542 89
imp 1966 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
* 1 17
= 2552 142
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 1713 89
= 1588 17
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2560 2565
imp 2424 2566
imp 2567 89
imp 2559 2568
imp 2569 89
imp 2570 89
imp 2524 2571
imp 2572 89
imp 2573 89
imp 2523 2574
imp 2575 89
imp 2412 2455
imp 2576 2577
all 2578
all 2579
all 2580
all 2581
all 2582
= 143 51
imp 2584 89
all 2585
imp 2586 89
imp 2587 781
imp 2455 89
imp 2412 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 846 142
imp 2595 89
all 2596
imp 2597 89
= 1620 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 1760 2603
imp 2598 2604
imp 2605 89
imp 2594 2606
imp 2607 89
imp 2608 89
imp 782 2609
imp 2610 89
imp 2611 89
imp 2588 2612
imp 2613 89
all 2577
imp 2614 2615
all 2616
all 2617
all 2618
all 2619
imp 2614 2605
all 2621
all 2622
all 2623
all 2624
imp 2412 527
all 2626
imp 2614 2627
all 2628
all 2629
all 2630
all 2631
= 128 51
imp 2633 89
all 2634
imp 2635 89
imp 2636 781
= 0 0
imp 2638 781
= 64 0
imp 2640 89
imp 2245 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2638 89
imp 1154 89
imp 2647 2648
imp 1861 2649
imp 2650 89
imp 2646 2651
imp 2652 89
imp 2653 89
imp 2639 2654
imp 2655 89
imp 2656 89
imp 2637 2657
imp 2658 89
imp 2659 781
all 2660
all 2661
all 2662
imp 2614 2588
all 2664
all 2665
all 2666
all 2667
+ 542 1
= 2669 51
imp 2670 89
all 2671
imp 2672 89
imp 2673 1713
= 142 0
imp 2675 1713
* 5 949
s 2677
+ 2678 1
= 2679 1976
imp 2680 89
all 2681
imp 2682 89
+ 1981 2677
= 142 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 355 2691
imp 2466 2692
all 2693
all 2694
imp 2695 2486
imp 2696 89
imp 2697 89
imp 1966 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 2246 394
imp 2707 89
imp 2706 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
= 846 542
imp 2714 89
all 2715
imp 2716 89
imp 2675 89
* 542 1
= 2719 127
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2717 2725
imp 2726 89
imp 2713 2727
imp 2728 89
imp 2729 89
imp 2676 2730
imp 2731 89
imp 2732 89
imp 2674 2733
imp 2734 89
imp 2673 781
imp 2675 781
imp 2199 2692
all 2738
all 2739
imp 2740 2234
imp 2741 89
imp 2742 89
imp 1966 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 64 394
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 2719 5
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2718 2763
imp 2717 2764
imp 2765 89
imp 2758 2766
imp 2767 89
imp 2768 89
imp 2737 2769
imp 2770 89
imp 2771 89
imp 2736 2772
imp 2773 89
imp 2774 767
imp 2735 2775
all 2776
all 2777
all 2778
all 2779
all 2780
all 2781
= 70 127
imp 2783 89
all 2784
imp 2785 89
imp 527 89
imp 453 2787
imp 1120 2788
all 2789
imp 2790 89
imp 2786 2791
imp 2792 89
imp 2793 89
imp 1221 2794
imp 2795 89
imp 446 123
imp 1120 2797
imp 2796 2798
all 2799
all 2800
all 2801
= 70 142
imp 2803 89
all 2804
imp 2805 89
imp 398 89
imp 453 2807
imp 1120 2808
all 2809
imp 2810 89
imp 2806 2811
imp 2812 89
imp 2813 89
imp 1221 2814
imp 2815 89
imp 409 2787
imp 1120 2817
all 2818
imp 2819 89
imp 446 2820
imp 2821 89
imp 2822 89
imp 1120 2823
imp 2824 89
= 930 142
imp 2826 89
imp 453 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 255 2832
imp 2833 89
imp 928 2834
imp 2835 89
imp 2836 123
imp 2825 2837
imp 2816 2838
all 2839
all 2840
all 2841
all 2842
* 591 542
s 2844
= 184 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 17
= 549 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
= 1273 720
imp 2859 89
all 2860
imp 2861 89
= 7 1888
imp 2863 89
all 2864
imp 2865 89
+ 1893 5
= 903 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 123
imp 912 2875
imp 2862 2876
all 2877
all 2878
all 2879
imp 2880 123
imp 1068 2881
imp 2858 2882
imp 750 2883
imp 1294 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
imp 2892 89
imp 2843 2893
imp 2894 89
imp 2895 89
imp 2782 2896
imp 2897 89
imp 2898 89
imp 2125 2899
imp 2900 89
imp 2901 89
imp 1951 2902
imp 2903 89
imp 2904 89
imp 1945 2905
imp 2906 89
imp 2907 89
imp 1463 2908
imp 2909 89
imp 2910 89
imp 1442 2911
imp 2912 89
imp 2913 89
imp 1200 2914
imp 2915 89
imp 2916 89
imp 1150 2917
imp 2918 89
imp 2919 89
imp 1131 2920
imp 2921 89
imp 2922 89
imp 1110 2923
imp 2924 89
imp 2925 89
imp 1013 2926
imp 2927 89
imp 2928 89
imp 746 2929
imp 2930 89
imp 2614 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
all 2937
all 2938
imp 2245 298
all 2940
imp 2522 781
imp 2454 2589
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 1760 2462
imp 2424 2948
imp 2949 89
imp 2947 2950
imp 2951 89
imp 2952 89
imp 782 2953
imp 2954 89
imp 2955 89
imp 2942 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 136
all 2962
imp 2941 2963
imp 2963 2941
imp 2965 89
imp 2964 2966
imp 2967 89
imp 207 2968
imp 1861 2969
all 2970
all 2971
all 2972
imp 713 2215
all 2974
all 2975
imp 2976 2066
imp 2977 89
imp 2978 89
imp 1966 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 446
all 2988
imp 1713 781
= 64 142
imp 2991 89
imp 2454 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2560 2462
imp 2424 2998
imp 2999 89
imp 2997 3000
imp 3001 89
imp 3002 89
imp 2990 3003
imp 3004 89
imp 3005 89
imp 2942 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 123
all 3012
imp 2989 3013
imp 3013 2989
imp 3015 89
imp 3014 3016
imp 3017 89
imp 1340 3018
imp 1867 3019
all 3020
all 3021
all 3022
imp 2551 2992
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 3000
imp 3029 89
imp 3030 89
imp 2524 3031
imp 3032 89
imp 3033 89
imp 2523 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3011 119
imp 3039 3040
all 3041
all 3042
all 3043
all 3044
= 1 394
imp 1204 3046
imp 1777 3047
all 3048
imp 3049 89
imp 2424 3050
imp 3051 89
imp 2673 780
imp 2675 780
imp 2368 2692
all 3055
all 3056
imp 3057 2540
imp 3058 89
imp 3059 89
imp 1966 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 2753
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 2766
imp 3074 89
imp 3075 89
imp 3054 3076
imp 3077 89
imp 3078 89
imp 3053 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 2751 2992
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 2560 2763
imp 2717 3090
imp 3091 89
imp 3089 3092
imp 3093 89
imp 3094 89
imp 2990 3095
imp 3096 89
imp 3097 89
imp 2736 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 1645 123
imp 3103 3104
imp 3084 3105
imp 1760 3106
imp 2560 3107
imp 3052 3108
all 3109
all 3110
all 3111
all 3112
all 3113
imp 1546 446
all 3115
all 3116
all 3117
imp 527 446
imp 398 3119
all 3120
imp 3121 89
imp 2786 3122
imp 3123 89
imp 3124 89
imp 2806 3125
imp 3126 89
imp 3127 1539
all 3128
all 3129
all 3130
all 3131
= 846 549
imp 3133 89
all 3134
imp 3135 89
= 59 720
imp 3137 89
all 3138
imp 3139 89
= 1 549
imp 1204 3141
imp 3140 3142
all 3143
imp 3144 89
imp 3136 3145
imp 3146 89
= 394 0
imp 3148 89
= 1620 542
imp 3150 89
all 3151
imp 3152 89
= 1620 394
imp 3154 89
all 3155
imp 3156 89
= 59 549
imp 3158 89
all 3159
imp 3160 89
imp 1777 398
imp 3161 3162
all 3163
imp 3164 89
imp 3157 3165
imp 3166 89
imp 3167 89
imp 3153 3168
imp 3169 89
+ 720 1
= 3171 51
imp 3172 89
all 3173
imp 3174 89
imp 3175 1713
= 542 0
imp 3177 1713
v n13
* 5 3179
s 3180
+ 3181 1
= 3182 1976
imp 3183 89
all 3184
imp 3185 89
+ 1981 3180
= 142 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 355 3194
imp 2466 3195
all 3196
all 3197
imp 3198 2486
imp 3199 89
imp 3200 89
imp 1966 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
= 64 549
imp 3210 89
imp 3209 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
= 846 720
imp 3217 89
all 3218
imp 3219 89
imp 3177 89
* 720 1
= 3222 5
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3220 3228
imp 3229 89
imp 3216 3230
imp 3231 89
imp 3232 89
imp 3178 3233
imp 3234 89
imp 3235 89
imp 3176 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3175 780
imp 3148 780
imp 2368 3195
all 3244
all 3245
imp 3246 2540
imp 3247 89
imp 3248 89
imp 1966 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
= 64 542
imp 3258 89
imp 3257 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3149 3227
imp 3220 3265
imp 3266 89
imp 3264 3267
imp 3268 89
imp 3269 89
imp 3243 3270
imp 3271 89
imp 3272 89
imp 3242 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3175 781
imp 2199 3195
all 3280
all 3281
imp 3282 2234
imp 3283 89
imp 3284 89
imp 1966 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 2753
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 2718 3227
imp 3220 3299
imp 3300 89
imp 3298 3301
imp 3302 89
imp 3303 89
imp 2737 3304
imp 3305 89
imp 3306 89
imp 3279 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 132 1399
imp 3312 3313
imp 3278 3314
imp 3241 3315
imp 3170 3316
imp 2560 3317
imp 2718 3318
imp 3149 3319
imp 3147 3320
all 3321
all 3322
all 3323
all 3324
all 3325
all 3326
all 3327
= 1620 17
imp 3329 89
all 3330
imp 3331 89
imp 2602 1154
imp 2461 3333
all 3334
imp 3335 89
imp 272 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 1154 944
imp 2602 3342
imp 3341 3343
all 3344
all 3345
all 3346
all 3347
imp 2774 89
all 3349
imp 3350 89
imp 3351 1399
all 3352
imp 2614 3353
all 3354
all 3355
all 3356
all 3357
imp 276 89
imp 2648 3359
imp 1868 3360
imp 1867 3361
all 3362
all 3363
all 3364
+ 549 1
= 3366 51
imp 3367 89
all 3368
imp 3369 89
imp 3370 1713
imp 3148 1713
* 5 956
s 3373
+ 3374 1
= 3375 1976
imp 3376 89
all 3377
imp 3378 89
+ 1981 3373
= 142 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3379 3385
imp 3386 89
imp 355 3387
imp 2466 3388
all 3389
all 3390
imp 3391 2486
imp 3392 89
imp 3393 89
imp 1966 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
= 2552 542
imp 3403 89
imp 3402 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
* 549 1
= 3410 17
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3149 3415
imp 3136 3416
imp 3417 89
imp 3409 3418
imp 3419 89
imp 3420 89
imp 3372 3421
imp 3422 89
imp 3423 89
imp 3371 3424
imp 3425 89
imp 3370 780
imp 2368 3388
all 3428
all 3429
imp 3430 2540
imp 3431 89
imp 3432 89
imp 1966 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 2753
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
= 3410 5
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 2718 3451
imp 3136 3452
imp 3453 89
imp 3446 3454
imp 3455 89
imp 3456 89
imp 3054 3457
imp 3458 89
imp 3459 89
imp 3427 3460
imp 3461 89
+ 127 17
= 3463 0
imp 3370 3464
* 394 142
= 3466 0
imp 3467 3464
+ 896 720
= 184 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 3388
all 3474
all 3475
+ 549 542
s 3477
* 3478 5
s 3479
= 695 3480
imp 3481 89
all 3482
imp 3483 89
* 1 3480
+ 3485 127
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3484 3491
imp 3492 89
imp 3493 89
imp 3476 3494
imp 3495 89
imp 3496 89
imp 1966 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
* 1 69
* 542 394
= 3506 3507
imp 3508 89
imp 3505 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3467 89
= 3410 69
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3515 3520
imp 3136 3521
imp 3522 89
imp 3514 3523
imp 3524 89
imp 3525 89
imp 3468 3526
imp 3527 89
imp 3528 89
imp 3465 3529
imp 3530 89
imp 3462 3531
imp 3426 3532
imp 2718 3533
imp 3149 3534
imp 3147 3535
all 3536
all 3537
all 3538
all 3539
all 3540
all 3541
all 3542
imp 3467 1713
= 64 3507
imp 3545 89
imp 3402 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3515 3451
imp 3136 3552
imp 3553 89
imp 3551 3554
imp 3555 89
imp 3556 89
imp 3544 3557
imp 3558 89
imp 3559 89
imp 3371 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3441 3259
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3149 3451
imp 3136 3571
imp 3572 89
imp 3570 3573
imp 3574 89
imp 3575 89
imp 3243 3576
imp 3577 89
imp 3578 89
imp 3427 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3370 781
imp 2199 3388
all 3586
all 3587
imp 3588 2234
imp 3589 89
imp 3590 89
imp 1966 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 2753
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 3454
imp 3605 89
imp 3606 89
imp 2737 3607
imp 3608 89
imp 3609 89
imp 3585 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
= 17 8
imp 3615 3616
imp 3584 3617
imp 3565 3618
all 3619
all 3620
all 3621
imp 207 3622
imp 1340 3623
imp 1867 3624
all 3625
all 3626
all 3627
imp 2602 944
imp 2461 3629
all 3630
imp 3631 89
imp 1154 3632
imp 3633 89
imp 3634 89
imp 2602 3635
imp 3636 89
imp 3637 119
imp 3341 3638
all 3639
all 3640
all 3641
all 3642
imp 2638 206
= 246 0
imp 3645 89
all 3646
imp 3647 89
= 7 0
imp 3649 89
all 3650
imp 3651 89
* 0 5
+ 3653 1
= 3654 17
imp 3655 89
imp 3652 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3648 3661
imp 3662 89
imp 3644 3663
imp 3664 89
imp 3665 206
all 3666
all 3667
= 818 751
imp 3669 89
imp 453 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 255 3675
imp 3676 89
imp 1678 3677
imp 3678 89
imp 3679 3637
imp 3127 3680
all 3681
all 3682
all 3683
all 3684
imp 3637 1833
imp 3127 3686
all 3687
all 3688
all 3689
all 3690
= 59 896
imp 3692 89
all 3693
imp 3694 89
= 1 720
imp 1204 3696
imp 3695 3697
all 3698
imp 3699 89
imp 3220 3700
imp 3701 89
= 3410 394
imp 3703 89
all 3704
imp 3705 89
= 2719 394
imp 3707 89
all 3708
imp 3709 89
imp 3450 2762
imp 3226 3711
all 3712
imp 3713 89
imp 3710 3714
imp 3715 89
imp 3716 89
imp 3706 3717
imp 3718 89
+ 896 1
= 3720 51
imp 3721 89
all 3722
imp 3723 89
imp 3724 2675
= 549 0
imp 3726 2675
= 184 903
imp 3728 89
all 3729
imp 3730 89
v n14
* 5 3732
s 3733
+ 3734 1
= 3735 1976
imp 3736 89
all 3737
imp 3738 89
+ 1981 3733
= 142 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 355 3747
imp 3731 3748
all 3749
all 3750
s 720
* 3752 5
s 3753
= 695 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 127
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
imp 3767 89
imp 3751 3768
imp 3769 89
imp 3770 89
imp 1966 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
= 64 720
imp 3780 89
imp 3779 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
= 846 896
imp 3787 89
all 3788
imp 3789 89
imp 3726 89
* 896 1
= 3792 5
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3790 3798
imp 3799 89
imp 3786 3800
imp 3801 89
imp 3802 89
imp 3727 3803
imp 3804 89
imp 3805 89
imp 3725 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3724 1713
imp 2466 3748
all 3813
all 3814
imp 3815 2486
imp 3816 89
imp 3817 89
imp 1966 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 3211
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3221 3797
imp 3790 3832
imp 3833 89
imp 3831 3834
imp 3835 89
imp 3836 89
imp 3178 3837
imp 3838 89
imp 3839 89
imp 3812 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3724 780
imp 2368 3748
all 3847
all 3848
imp 3849 2540
imp 3850 89
imp 3851 89
imp 1966 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 3259
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3149 3797
imp 3790 3866
imp 3867 89
imp 3865 3868
imp 3869 89
imp 3870 89
imp 3243 3871
imp 3872 89
imp 3873 89
imp 3846 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 136 123
imp 665 3880
imp 3879 3881
imp 3845 3882
imp 3811 3883
imp 3719 3884
imp 3149 3885
imp 3221 3886
imp 3702 3887
all 3888
all 3889
all 3890
all 3891
all 3892
all 3893
all 3894
all 3895
all 3343
imp 3897 89
imp 944 3898
imp 3899 89
imp 3900 89
imp 1154 3901
imp 3902 89
imp 3903 207
imp 1340 3904
imp 1760 3905
all 3906
all 3907
all 3908
imp 3903 944
all 3910
all 3911
all 3912
imp 3903 1154
all 3914
all 3915
all 3916
= 59 903
imp 3918 89
all 3919
imp 3920 89
= 1 896
imp 1204 3922
imp 3921 3923
all 3924
imp 3925 89
imp 3790 3926
imp 3927 89
= 2719 720
imp 3929 89
all 3930
imp 3931 89
= 2719 549
imp 3933 89
all 3934
imp 3935 89
imp 3140 3161
imp 3695 3937
all 3938
imp 3939 89
imp 3936 3940
imp 3941 89
imp 3942 89
imp 3932 3943
imp 3944 89
= 3222 394
imp 3946 89
all 3947
imp 3948 89
imp 3226 2762
imp 3796 3950
all 3951
imp 3952 89
imp 3706 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
+ 903 1
= 3959 51
imp 3960 89
all 3961
imp 3962 89
imp 3963 2675
= 720 0
imp 3965 2675
v n15
* 5 3967
s 3968
+ 3969 1
= 3970 1976
imp 3971 89
all 3972
imp 3973 89
+ 1981 3968
= 142 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 355 3982
imp 3731 3983
all 3984
all 3985
imp 3986 3768
imp 3987 89
imp 3988 89
imp 1966 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
= 64 896
imp 3998 89
imp 3997 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
= 846 903
imp 4005 89
all 4006
imp 4007 89
imp 3965 89
* 903 1
= 4010 5
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4009 4015
imp 4008 4016
imp 4017 89
imp 4004 4018
imp 4019 89
imp 4020 89
imp 3966 4021
imp 4022 89
imp 4023 89
imp 3964 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 3963 1713
imp 3726 1713
imp 2466 3983
all 4032
all 4033
imp 4034 2486
imp 4035 89
imp 4036 89
imp 1966 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 3781
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 3791 4015
imp 4008 4051
imp 4052 89
imp 4050 4053
imp 4054 89
imp 4055 89
imp 4031 4056
imp 4057 89
imp 4058 89
imp 4030 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 3963 780
imp 3177 780
imp 2368 3983
all 4067
all 4068
imp 4069 2540
imp 4070 89
imp 4071 89
imp 1966 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 3211
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 3221 4015
imp 4008 4086
imp 4087 89
imp 4085 4088
imp 4089 89
imp 4090 89
imp 4066 4091
imp 4092 89
imp 4093 89
imp 4065 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 3963 781
imp 3148 781
imp 2199 3983
all 4102
all 4103
imp 4104 2234
imp 4105 89
imp 4106 89
imp 1966 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 3259
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 3149 4015
imp 4008 4121
imp 4122 89
imp 4120 4123
imp 4124 89
imp 4125 89
imp 4101 4126
imp 4127 89
imp 4128 89
imp 4100 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 5 127
imp 1399 89
imp 4135 4136
imp 4137 89
imp 147 4138
= 128 142
imp 4140 89
all 4141
imp 4142 89
imp 1501 89
imp 1714 4144
imp 4145 89
imp 4143 4146
imp 4147 89
imp 4139 4148
imp 4149 89
imp 4134 4150
imp 4099 4151
imp 4064 4152
imp 4029 4153
imp 3958 4154
imp 3945 4155
imp 3221 4156
imp 3791 4157
imp 3928 4158
all 4159
all 4160
all 4161
all 4162
all 4163
all 4164
all 4165
all 4166
all 4167
hyp
mp 2931 4169 4169
mp 4168 4170 4169
intro 4171
intro 4172
= 59 949
imp 4174 89
all 4175
imp 4176 89
= 1 903
imp 1204 4178
imp 4177 4179
all 4180
imp 4181 89
imp 4008 4182
imp 4183 89
= 3410 896
imp 4185 89
all 4186
imp 4187 89
= 3410 720
imp 4189 89
all 4190
imp 4191 89
imp 3695 3140
imp 3921 4193
all 4194
imp 4195 89
imp 4192 4196
imp 4197 89
imp 4198 89
imp 4188 4199
imp 4200 89
+ 949 1
= 4202 51
imp 4203 89
all 4204
imp 4205 89
imp 4206 3148
= 896 0
imp 4208 3148
= 184 949
imp 4210 89
all 4211
imp 4212 89
v n16
* 5 4214
s 4215
+ 4216 1
= 4217 1976
imp 4218 89
all 4219
imp 4220 89
+ 1981 4215
= 142 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
imp 355 4229
imp 4213 4230
all 4231
all 4232
s 896
* 4234 5
s 4235
= 695 4236
imp 4237 89
all 4238
imp 4239 89
* 1 4236
+ 4241 127
= 17 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4240 4247
imp 4248 89
imp 4249 89
imp 4233 4250
imp 4251 89
imp 4252 89
imp 1966 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
= 64 903
imp 4262 89
imp 4261 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
= 846 949
imp 4269 89
all 4270
imp 4271 89
imp 4208 89
* 949 1
= 4274 5
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 4273 4279
imp 4272 4280
imp 4281 89
imp 4268 4282
imp 4283 89
imp 4284 89
imp 4209 4285
imp 4286 89
imp 4287 89
imp 4207 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4206 2675
imp 3731 4230
all 4295
all 4296
imp 4297 3768
imp 4298 89
imp 4299 89
imp 1966 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 3999
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4009 4279
imp 4272 4314
imp 4315 89
imp 4313 4316
imp 4317 89
imp 4318 89
imp 3966 4319
imp 4320 89
imp 4321 89
imp 4294 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4206 781
imp 3726 781
imp 2199 4230
all 4330
all 4331
imp 4332 2234
imp 4333 89
imp 4334 89
imp 1966 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 3781
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 3791 4279
imp 4272 4349
imp 4350 89
imp 4348 4351
imp 4352 89
imp 4353 89
imp 4329 4354
imp 4355 89
imp 4356 89
imp 4328 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
= 2518 142
imp 4363 89
all 4364
imp 4365 89
= 1 142
imp 4366 4367
imp 4362 4368
imp 4327 4369
imp 4293 4370
imp 4201 4371
imp 3221 4372
imp 3791 4373
imp 4009 4374
imp 4184 4375
= 59 956
imp 4377 89
all 4378
imp 4379 89
= 1 949
imp 1204 4381
imp 4380 4382
all 4383
imp 4384 89
imp 4272 4385
imp 4386 89
= 3222 903
imp 4388 89
all 4389
imp 4390 89
= 3222 896
imp 4392 89
all 4393
imp 4394 89
imp 3921 3695
imp 4177 4396
all 4397
imp 4398 89
imp 4395 4399
imp 4400 89
imp 4401 89
imp 4391 4402
imp 4403 89
+ 956 1
= 4405 51
imp 4406 89
all 4407
imp 4408 89
imp 4409 3177
= 903 0
imp 4411 3177
= 184 956
imp 4413 89
all 4414
imp 4415 89
v n17
* 5 4417
s 4418
+ 4419 1
= 4420 1976
imp 4421 89
all 4422
imp 4423 89
+ 1981 4418
= 142 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 355 4432
imp 4416 4433
all 4434
all 4435
s 903
* 4437 5
s 4438
= 695 4439
imp 4440 89
all 4441
imp 4442 89
* 1 4439
+ 4444 127
= 17 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
imp 4452 89
imp 4436 4453
imp 4454 89
imp 4455 89
imp 1966 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
= 64 949
imp 4465 89
imp 4464 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 846 956
imp 4472 89
all 4473
imp 4474 89
imp 4411 89
* 956 1
= 4477 5
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4476 4482
imp 4475 4483
imp 4484 89
imp 4471 4485
imp 4486 89
imp 4487 89
imp 4412 4488
imp 4489 89
imp 4490 89
imp 4410 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4409 780
imp 4208 780
imp 2368 4433
all 4499
all 4500
imp 4501 2540
imp 4502 89
imp 4503 89
imp 1966 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 4263
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4273 4482
imp 4475 4518
imp 4519 89
imp 4517 4520
imp 4521 89
imp 4522 89
imp 4498 4523
imp 4524 89
imp 4525 89
imp 4497 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4409 781
imp 3965 781
imp 2199 4433
all 4534
all 4535
imp 4536 2234
imp 4537 89
imp 4538 89
imp 1966 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 3999
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4009 4482
imp 4475 4553
imp 4554 89
imp 4552 4555
imp 4556 89
imp 4557 89
imp 4533 4558
imp 4559 89
imp 4560 89
imp 4532 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
= 2669 17
imp 4567 89
all 4568
imp 4569 89
imp 4570 3046
imp 4566 4571
imp 4531 4572
imp 4496 4573
imp 4404 4574
imp 3791 4575
imp 4009 4576
imp 4273 4577
imp 4387 4578
all 4579
= 59 3179
imp 4581 89
all 4582
imp 4583 89
= 1 956
imp 1204 4585
imp 4584 4586
all 4587
imp 4588 89
imp 4475 4589
imp 4590 89
= 3792 949
imp 4592 89
all 4593
imp 4594 89
= 3792 903
imp 4596 89
all 4597
imp 4598 89
imp 4177 3921
imp 4380 4600
all 4601
imp 4602 89
imp 4599 4603
imp 4604 89
imp 4605 89
imp 4595 4606
imp 4607 89
+ 3179 1
= 4609 51
imp 4610 89
all 4611
imp 4612 89
imp 4613 1713
= 949 0
imp 4615 1713
v n18
* 5 4617
s 4618
+ 4619 1
= 4620 1976
imp 4621 89
all 4622
imp 4623 89
+ 1981 4618
= 142 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 355 4632
imp 2466 4633
all 4634
all 4635
imp 4636 2486
imp 4637 89
imp 4638 89
imp 1966 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
= 64 956
imp 4648 89
imp 4647 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
= 846 3179
imp 4655 89
all 4656
imp 4657 89
imp 4615 89
* 3179 1
= 4660 5
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4658 4666
imp 4667 89
imp 4654 4668
imp 4669 89
imp 4670 89
imp 4616 4671
imp 4672 89
imp 4673 89
imp 4614 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4613 780
imp 4411 780
imp 2368 4633
all 4682
all 4683
imp 4684 2540
imp 4685 89
imp 4686 89
imp 1966 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 4466
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4476 4665
imp 4658 4701
imp 4702 89
imp 4700 4703
imp 4704 89
imp 4705 89
imp 4681 4706
imp 4707 89
imp 4708 89
imp 4680 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4613 781
imp 4208 781
imp 2199 4633
all 4717
all 4718
imp 4719 2234
imp 4720 89
imp 4721 89
imp 1966 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 4263
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4273 4665
imp 4658 4736
imp 4737 89
imp 4735 4738
imp 4739 89
imp 4740 89
imp 4716 4741
imp 4742 89
imp 4743 89
imp 4715 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 3313
imp 4714 4750
imp 4679 4751
imp 4608 4752
imp 4009 4753
imp 4273 4754
imp 4476 4755
imp 4591 4756
all 4757
all 4758
= 59 3732
imp 4760 89
all 4761
imp 4762 89
= 1 3179
imp 1204 4764
imp 4763 4765
all 4766
imp 4767 89
imp 4658 4768
imp 4769 89
= 1620 956
imp 4771 89
all 4772
imp 4773 89
= 1620 949
imp 4775 89
all 4776
imp 4777 89
imp 4380 398
imp 4584 4779
all 4780
imp 4781 89
imp 4778 4782
imp 4783 89
imp 4784 89
imp 4774 4785
imp 4786 89
+ 3732 1
= 4788 51
imp 4789 89
all 4790
imp 4791 89
imp 4792 1713
= 956 0
imp 4794 1713
v n19
* 5 4796
s 4797
+ 4798 1
= 4799 1976
imp 4800 89
all 4801
imp 4802 89
+ 1981 4797
= 142 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 355 4811
imp 2466 4812
all 4813
all 4814
imp 4815 2486
imp 4816 89
imp 4817 89
imp 1966 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
= 64 3179
imp 4827 89
imp 4826 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
= 846 3732
imp 4834 89
all 4835
imp 4836 89
imp 4794 89
* 3732 1
= 4839 5
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4837 4845
imp 4846 89
imp 4833 4847
imp 4848 89
imp 4849 89
imp 4795 4850
imp 4851 89
imp 4852 89
imp 4793 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4792 780
imp 4615 780
imp 2368 4812
all 4861
all 4862
imp 4863 2540
imp 4864 89
imp 4865 89
imp 1966 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 4649
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4659 4844
imp 4837 4880
imp 4881 89
imp 4879 4882
imp 4883 89
imp 4884 89
imp 4860 4885
imp 4886 89
imp 4887 89
imp 4859 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4792 781
imp 2199 4812
all 4895
all 4896
imp 4897 2234
imp 4898 89
imp 4899 89
imp 1966 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 2753
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 2718 4844
imp 4837 4914
imp 4915 89
imp 4913 4916
imp 4917 89
imp 4918 89
imp 2737 4919
imp 4920 89
imp 4921 89
imp 4894 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 3313
imp 4893 4928
imp 4858 4929
imp 4787 4930
imp 2560 4931
imp 4476 4932
imp 4659 4933
imp 4770 4934
all 4935
all 4936
all 4937
= 59 3967
imp 4939 89
all 4940
imp 4941 89
= 1 3732
imp 1204 4943
imp 4942 4944
all 4945
imp 4946 89
imp 4837 4947
imp 4948 89
= 1620 3179
imp 4950 89
all 4951
imp 4952 89
imp 4763 3162
all 4954
imp 4955 89
imp 3157 4956
imp 4957 89
imp 4958 89
imp 4953 4959
imp 4960 89
+ 3967 1
= 4962 51
imp 4963 89
all 4964
imp 4965 89
imp 4966 1713
= 3179 0
imp 4968 1713
v n20
* 5 4970
s 4971
+ 4972 1
= 4973 1976
imp 4974 89
all 4975
imp 4976 89
+ 1981 4971
= 142 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4977 4983
imp 4984 89
imp 355 4985
imp 2466 4986
all 4987
all 4988
imp 4989 2486
imp 4990 89
imp 4991 89
imp 1966 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
= 64 3732
imp 5001 89
imp 5000 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
= 846 3967
imp 5008 89
all 5009
imp 5010 89
imp 4968 89
* 3967 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5011 5019
imp 5020 89
imp 5007 5021
imp 5022 89
imp 5023 89
imp 4969 5024
imp 5025 89
imp 5026 89
imp 4967 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 4966 780
imp 2368 4986
all 5034
all 5035
imp 5036 2540
imp 5037 89
imp 5038 89
imp 1966 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 3259
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 3149 5018
imp 5011 5053
imp 5054 89
imp 5052 5055
imp 5056 89
imp 5057 89
imp 3243 5058
imp 5059 89
imp 5060 89
imp 5033 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 4966 781
imp 2199 4986
all 5068
all 5069
imp 5070 2234
imp 5071 89
imp 5072 89
imp 1966 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 2753
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 2718 5018
imp 5011 5087
imp 5088 89
imp 5086 5089
imp 5090 89
imp 5091 89
imp 2737 5092
imp 5093 89
imp 5094 89
imp 5067 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 3313
imp 5066 5101
imp 5032 5102
imp 4961 5103
imp 2560 5104
imp 2718 5105
imp 4838 5106
imp 4949 5107
all 5108
all 5109
all 5110
all 5111
= 59 4214
imp 5113 89
all 5114
imp 5115 89
= 1 3967
imp 1204 5117
imp 5116 5118
all 5119
imp 5120 89
imp 5011 5121
imp 5122 89
+ 4214 1
= 5124 51
imp 5125 89
all 5126
imp 5127 89
imp 5128 1713
v n21
* 5 5130
s 5131
+ 5132 1
= 5133 1976
imp 5134 89
all 5135
imp 5136 89
+ 1981 5131
= 142 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5137 5143
imp 5144 89
imp 355 5145
imp 2466 5146
all 5147
all 5148
imp 5149 2486
imp 5150 89
imp 5151 89
imp 1966 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 3211
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
= 846 4214
imp 5166 89
all 5167
imp 5168 89
* 4214 1
= 5170 5
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 3221 5175
imp 5169 5176
imp 5177 89
imp 5165 5178
imp 5179 89
imp 5180 89
imp 3178 5181
imp 5182 89
imp 5183 89
imp 5129 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5128 780
imp 2368 5146
all 5191
all 5192
imp 5193 2540
imp 5194 89
imp 5195 89
imp 1966 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 3259
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 3149 5175
imp 5169 5210
imp 5211 89
imp 5209 5212
imp 5213 89
imp 5214 89
imp 3243 5215
imp 5216 89
imp 5217 89
imp 5190 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5128 781
imp 2199 5146
all 5225
all 5226
imp 5227 2234
imp 5228 89
imp 5229 89
imp 1966 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 2753
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 2718 5175
imp 5169 5244
imp 5245 89
imp 5243 5246
imp 5247 89
imp 5248 89
imp 2737 5249
imp 5250 89
imp 5251 89
imp 5224 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 3313
imp 5223 5258
imp 5189 5259
imp 3170 5260
imp 2560 5261
imp 2718 5262
imp 3149 5263
imp 5123 5264
all 5265
all 5266
all 5267
all 5268
all 5269
spec 3327 720 4169
spec 5270 549 5271
spec 5112 542 5272
spec 4938 394 5273
spec 4759 127 5274
spec 4580 17 5275
spec 4376 5 5276
mp 3928 5277 4169
mp 3791 5278 4169
mp 3221 5279 4169
= 48 720
imp 5281 89
all 5282
imp 5283 89
spec 1338 549 4169
imp 3695 298
imp 3921 5286
all 5287
imp 5288 89
imp 3140 5289
imp 5290 89
imp 5291 89
imp 3695 5292
imp 5293 89
imp 5294 3695
imp 4177 1538
all 5296
imp 5297 89
imp 298 5298
imp 5299 89
imp 5300 89
imp 3921 5301
imp 5302 89
imp 5303 3921
all 5304
spec 3117 549 4169
spec 5305 542 5306
spec 5295 394 5307
mp 3945 5308 4169
subst 3695 394 0 4169 5309
mp 5284 5285 5310
mp 3726 4169 5311
intro 5312
mp 3149 5280 5313
mp 3945 5314 4169
mp 4029 5315 4169
mp 4064 5316 4169
mp 4099 5317 4169
mp 147 5318 4169
mp 4135 4169 5319
spec 229 1 4169
spec 228 17 5321
= 128 127
imp 5323 89
all 5324
imp 5325 89
= 3792 542
imp 5327 89
all 5328
imp 5329 89
= 3222 542
imp 5331 89
all 5332
imp 5333 89
imp 3796 3450
imp 4014 5335
all 5336
imp 5337 89
imp 5334 5338
imp 5339 89
imp 5340 89
imp 5330 5341
imp 5342 89
imp 4206 780
imp 2368 4230
all 5345
all 5346
imp 5347 2540
imp 5348 89
imp 5349 89
imp 1966 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 3211
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 3221 4279
imp 4272 5364
imp 5365 89
imp 5363 5366
imp 5367 89
imp 5368 89
imp 4066 5369
imp 5370 89
imp 5371 89
imp 5344 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
= 2518 5
imp 5378 89
all 5379
imp 5380 89
imp 665 123
imp 5381 5382
imp 5377 5383
imp 4327 5384
imp 4293 5385
imp 5343 5386
imp 3791 5387
imp 4009 5388
imp 4184 5389
= 4010 549
imp 5391 89
all 5392
imp 5393 89
= 3792 549
imp 5395 89
all 5396
imp 5397 89
imp 4014 3226
imp 4278 5399
all 5400
imp 5401 89
imp 5398 5402
imp 5403 89
imp 5404 89
imp 5394 5405
imp 5406 89
imp 4409 3148
imp 4213 4433
all 5409
all 5410
imp 5411 4250
imp 5412 89
imp 5413 89
imp 1966 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 4263
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 4520
imp 5428 89
imp 5429 89
imp 4209 5430
imp 5431 89
imp 5432 89
imp 5408 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 3726 780
imp 4512 3781
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 3791 4482
imp 4475 5445
imp 5446 89
imp 5444 5447
imp 5448 89
imp 5449 89
imp 5439 5450
imp 5451 89
imp 5452 89
imp 4497 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
= 2669 5
imp 5459 89
all 5460
imp 5461 89
imp 5381 123
imp 5462 5463
imp 5458 5464
imp 5438 5465
imp 4496 5466
imp 5407 5467
imp 4009 5468
imp 4273 5469
imp 4387 5470
all 5471
= 4274 720
imp 5473 89
all 5474
imp 5475 89
= 4010 720
imp 5477 89
all 5478
imp 5479 89
imp 4278 3796
imp 4481 5481
all 5482
imp 5483 89
imp 5480 5484
imp 5485 89
imp 5486 89
imp 5476 5487
imp 5488 89
imp 4613 3726
imp 4615 3726
= 184 3179
imp 5492 89
all 5493
imp 5494 89
imp 5495 4633
all 5496
all 5497
s 949
* 5499 5
s 5500
= 695 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 127
= 17 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
imp 5514 89
imp 5498 5515
imp 5516 89
imp 5517 89
imp 1966 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 4649
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 4668
imp 5532 89
imp 5533 89
imp 5491 5534
imp 5535 89
imp 5536 89
imp 5490 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 4411 1713
imp 4647 4466
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 4703
imp 5549 89
imp 5550 89
imp 5543 5551
imp 5552 89
imp 5553 89
imp 4614 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 3965 780
imp 4695 3999
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 4009 4665
imp 4658 5566
imp 5567 89
imp 5565 5568
imp 5569 89
imp 5570 89
imp 5560 5571
imp 5572 89
imp 5573 89
imp 4680 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
= 3366 5
imp 5580 89
all 5581
imp 5582 89
imp 5583 3880
imp 5579 5584
imp 5559 5585
imp 5542 5586
imp 5489 5587
imp 4273 5588
imp 4476 5589
imp 4591 5590
all 5591
all 5592
= 4477 896
imp 5594 89
all 5595
imp 5596 89
= 4274 896
imp 5598 89
all 5599
imp 5600 89
imp 4481 4014
imp 4664 5602
all 5603
imp 5604 89
imp 5601 5605
imp 5606 89
imp 5607 89
imp 5597 5608
imp 5609 89
imp 4792 2675
imp 4794 2675
imp 3731 4812
all 5613
all 5614
imp 5615 3768
imp 5616 89
imp 5617 89
imp 1966 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 4828
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 4847
imp 5632 89
imp 5633 89
imp 5612 5634
imp 5635 89
imp 5636 89
imp 5611 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 4826 4649
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 4882
imp 5648 89
imp 5649 89
imp 4616 5650
imp 5651 89
imp 5652 89
imp 4793 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 4874 4263
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 4273 4844
imp 4837 5664
imp 5665 89
imp 5663 5666
imp 5667 89
imp 5668 89
imp 4498 5669
imp 5670 89
imp 5671 89
imp 4859 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 3881
imp 5658 5678
imp 5642 5679
imp 5610 5680
imp 4476 5681
imp 4659 5682
imp 4770 5683
all 5684
all 5685
all 5686
= 4660 394
imp 5688 89
all 5689
imp 5690 89
= 4477 394
imp 5692 89
all 5693
imp 5694 89
imp 4664 2762
imp 4843 5696
all 5697
imp 5698 89
imp 5695 5699
imp 5700 89
imp 5701 89
imp 5691 5702
imp 5703 89
imp 4966 2675
imp 4968 2675
imp 3731 4986
all 5707
all 5708
imp 5709 3768
imp 5710 89
imp 5711 89
imp 1966 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 5002
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 5021
imp 5726 89
imp 5727 89
imp 5706 5728
imp 5729 89
imp 5730 89
imp 5705 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5000 4828
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 4838 5018
imp 5011 5742
imp 5743 89
imp 5741 5744
imp 5745 89
imp 5746 89
imp 4795 5747
imp 5748 89
imp 5749 89
imp 4967 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5066 3881
imp 5755 5756
imp 5736 5757
imp 5704 5758
imp 4659 5759
imp 4838 5760
imp 4949 5761
all 5762
all 5763
all 5764
all 5765
= 4839 394
imp 5767 89
all 5768
imp 5769 89
imp 5017 3711
all 5771
imp 5772 89
imp 3710 5773
imp 5774 89
imp 5775 89
imp 5770 5776
imp 5777 89
imp 5128 2675
= 3732 0
imp 5780 2675
imp 3731 5146
all 5782
all 5783
imp 5784 3768
imp 5785 89
imp 5786 89
imp 1966 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
= 64 3967
imp 5796 89
imp 5795 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5780 89
imp 5803 5175
imp 5169 5804
imp 5805 89
imp 5802 5806
imp 5807 89
imp 5808 89
imp 5781 5809
imp 5810 89
imp 5811 89
imp 5779 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5223 3881
imp 5189 5818
imp 5817 5819
imp 5778 5820
imp 3149 5821
imp 5012 5822
imp 5123 5823
all 5824
all 5825
all 5826
all 5827
all 5828
= 59 4417
imp 5830 89
all 5831
imp 5832 89
= 1 4214
imp 1204 5834
imp 5833 5835
all 5836
imp 5837 89
imp 5169 5838
imp 5839 89
+ 4417 1
= 5841 51
imp 5842 89
all 5843
imp 5844 89
imp 5845 2675
v n22
* 5 5847
s 5848
+ 5849 1
= 5850 1976
imp 5851 89
all 5852
imp 5853 89
+ 1981 5848
= 142 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5854 5860
imp 5861 89
imp 355 5862
imp 3731 5863
all 5864
all 5865
imp 5866 3768
imp 5867 89
imp 5868 89
imp 1966 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 3781
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
= 846 4417
imp 5883 89
all 5884
imp 5885 89
* 4417 1
= 5887 5
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 3791 5892
imp 5886 5893
imp 5894 89
imp 5882 5895
imp 5896 89
imp 5897 89
imp 3727 5898
imp 5899 89
imp 5900 89
imp 5846 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5845 1713
imp 2466 5863
all 5908
all 5909
imp 5910 2486
imp 5911 89
imp 5912 89
imp 1966 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 3211
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 3221 5892
imp 5886 5927
imp 5928 89
imp 5926 5929
imp 5930 89
imp 5931 89
imp 3178 5932
imp 5933 89
imp 5934 89
imp 5907 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5845 780
imp 2368 5863
all 5942
all 5943
imp 5944 2540
imp 5945 89
imp 5946 89
imp 1966 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 3259
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 3149 5892
imp 5886 5961
imp 5962 89
imp 5960 5963
imp 5964 89
imp 5965 89
imp 3243 5966
imp 5967 89
imp 5968 89
imp 5941 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 3881
imp 5940 5975
imp 5906 5976
imp 3719 5977
imp 3149 5978
imp 3221 5979
imp 5840 5980
all 5981
all 5982
all 5983
all 5984
all 5985
all 5986
spec 3895 720 4169
spec 5987 549 5988
spec 5829 542 5989
spec 5766 142 5990
spec 5687 127 5991
spec 5593 17 5992
spec 5472 1 5993
spec 5390 17 5994
mp 3928 5995 4169
mp 3791 5996 4169
mp 3221 5997 4169
mp 3958 5998 4169
mp 4029 5999 4169
mp 4064 6000 4169
mp 4134 6001 4169
mp 147 6002 4169
spec 107 17 4169
mp 5326 6003 6004
mp 294 5322 6005
imp 3177 781
imp 4343 3211
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 5366
imp 6013 89
imp 6014 89
imp 6007 6015
imp 6016 89
imp 6017 89
imp 4328 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 5334 665
imp 6023 6024
imp 4327 6025
imp 3149 6026
imp 3791 6027
imp 4184 6028
imp 4547 3781
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 5447
imp 6035 89
imp 6036 89
imp 4329 6037
imp 6038 89
imp 6039 89
imp 4532 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 5398 123
imp 6045 6046
imp 4531 6047
imp 3221 6048
imp 4009 6049
imp 4387 6050
all 6051
imp 4730 2992
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 2560 4665
imp 4658 6058
imp 6059 89
imp 6057 6060
imp 6061 89
imp 6062 89
imp 2990 6063
imp 6064 89
imp 6065 89
imp 4715 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
= 4010 127
imp 6072 89
all 6073
imp 6074 89
imp 6075 123
imp 6071 6076
imp 4714 6077
imp 1760 6078
imp 4273 6079
imp 4591 6080
all 6081
all 6082
imp 4874 2753
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 4916
imp 6089 89
imp 6090 89
imp 3054 6091
imp 6092 89
imp 6093 89
imp 4859 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 4908 2992
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 2560 4844
imp 4837 6105
imp 6106 89
imp 6104 6107
imp 6108 89
imp 6109 89
imp 2990 6110
imp 6111 89
imp 6112 89
imp 4894 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 3104
imp 6099 6119
imp 1760 6120
imp 2560 6121
imp 4770 6122
all 6123
all 6124
all 6125
spec 3113 720 4169
spec 6126 542 6127
spec 6083 142 6128
spec 6052 17 6129
spec 6029 1 6130
mp 3928 6131 4169
mp 3221 6132 4169
imp 3796 944
imp 4014 6134
all 6135
imp 6136 89
imp 3226 6137
imp 6138 89
imp 6139 89
imp 3796 6140
imp 6141 89
imp 6142 207
imp 3791 6143
imp 4009 6144
imp 4278 3342
all 6146
imp 6147 89
imp 944 6148
imp 6149 89
imp 6150 89
imp 4014 6151
imp 6152 89
imp 6153 207
imp 1340 6154
imp 4273 6155
all 6156
spec 3908 549 4169
spec 6157 542 6158
spec 6145 142 6159
mp 3791 6160 4169
mp 3221 6161 4169
mp 3958 6162 4169
mp 2718 6133 6163
mp 4064 6164 4169
mp 4134 6165 4169
imp 6142 3226
imp 6153 944
all 6168
spec 3912 549 4169
spec 6169 542 6170
spec 6167 142 6171
mp 3958 6172 4169
mp 3706 6166 6173
mp 136 6006 6174
mp 1399 5320 6175
intro 6176
intro 6177
mp 4139 4169 6178
imp 3695 3161
imp 3140 6180
all 6181
imp 6182 89
imp 3932 6183
imp 6184 89
imp 6185 89
imp 3936 6186
imp 6187 89
imp 3921 3140
imp 3695 6189
all 6190
imp 6191 89
imp 4188 6192
imp 6193 89
imp 6194 89
imp 4192 6195
imp 6196 89
= 143 394
imp 6198 89
all 6199
imp 6200 89
imp 6201 1501
imp 4362 6202
imp 4293 6203
imp 4327 6204
imp 6197 6205
imp 3221 6206
imp 4009 6207
imp 3791 6208
imp 4184 6209
imp 4177 3695
imp 3921 6211
all 6212
imp 6213 89
imp 4391 6214
imp 6215 89
imp 6216 89
imp 4395 6217
imp 6218 89
imp 4512 4466
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 4485
imp 6225 89
imp 6226 89
imp 4681 6227
imp 6228 89
imp 6229 89
imp 4497 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
= 2518 17
imp 6236 89
all 6237
imp 6238 89
imp 6239 4367
imp 4566 6240
imp 6235 6241
imp 5438 6242
imp 6219 6243
imp 3791 6244
imp 4273 6245
imp 4009 6246
imp 4387 6247
all 6248
imp 4380 3921
imp 4177 6250
all 6251
imp 6252 89
imp 4595 6253
imp 6254 89
imp 6255 89
imp 4599 6256
imp 6257 89
imp 4695 4649
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 4668
imp 6264 89
imp 6265 89
imp 4860 6266
imp 6267 89
imp 6268 89
imp 4680 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 4750
imp 5559 6275
imp 6258 6276
imp 4009 6277
imp 4476 6278
imp 4273 6279
imp 4591 6280
all 6281
all 6282
imp 4584 398
imp 4380 6284
all 6285
imp 6286 89
imp 4774 6287
imp 6288 89
imp 6289 89
imp 4778 6290
imp 6291 89
imp 4794 780
imp 4874 4828
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 4847
imp 6299 89
imp 6300 89
imp 6293 6301
imp 6302 89
imp 6303 89
imp 4859 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 4928
imp 5658 6310
imp 6292 6311
imp 2560 6312
imp 4659 6313
imp 4476 6314
imp 4770 6315
all 6316
all 6317
all 6318
imp 4584 3162
all 6320
imp 6321 89
imp 3157 6322
imp 6323 89
imp 6324 89
imp 4774 6325
imp 6326 89
imp 5755 5102
imp 6327 6328
imp 2560 6329
imp 2718 6330
imp 4659 6331
imp 4949 6332
all 6333
all 6334
all 6335
all 6336
spec 5270 542 5271
spec 6337 549 6338
spec 6319 394 6339
spec 6283 17 6340
spec 6249 127 6341
spec 6210 5 6342
mp 3928 6343 4169
mp 3221 6344 4169
mp 3791 6345 4169
mp 3149 6346 5313
imp 3921 298
imp 3695 6348
all 6349
imp 6350 89
imp 3695 6351
imp 6352 89
imp 6353 89
imp 3140 6354
imp 6355 89
imp 5294 6356
imp 4177 298
imp 446 6358
all 6359
imp 6360 89
imp 3921 6361
imp 6362 89
imp 6363 89
imp 298 6364
imp 6365 89
imp 5303 6366
all 6367
spec 1558 549 4169
spec 6368 542 6369
spec 6357 394 6370
mp 3945 6371 4169
mp 6188 6347 6372
mp 4064 6373 4169
mp 4029 6374 4169
mp 4099 6375 4169
mp 4143 6376 4169
mp 1714 4169 6377
spec 228 127 5321
= 143 142
imp 6380 89
all 6381
imp 6382 89
spec 5390 127 5994
mp 3928 6384 4169
mp 3791 6385 4169
mp 3221 6386 4169
mp 3958 6387 4169
mp 4029 6388 4169
mp 4064 6389 4169
mp 4134 6390 4169
spec 107 127 4169
mp 6383 6391 6392
mp 4143 6393 4169
mp 393 6379 6394
imp 5330 5381
imp 6023 6396
imp 4293 6397
imp 3149 6398
imp 4009 6399
imp 4184 6400
imp 5394 123
imp 6045 6402
imp 6235 6403
imp 3221 6404
imp 4273 6405
imp 4387 6406
all 6407
= 4274 127
imp 6409 89
all 6410
imp 6411 89
imp 6412 123
imp 6071 6413
imp 6274 6414
imp 1760 6415
imp 4476 6416
imp 4591 6417
all 6418
all 6419
spec 6126 549 6127
spec 6420 142 6421
spec 6408 127 6422
spec 6401 1 6423
mp 3928 6424 4169
mp 3791 6425 4169
mp 2718 6426 6163
mp 4029 6427 4169
mp 4134 6428 4169
imp 6142 3796
imp 6153 4014
all 6431
spec 3916 549 4169
spec 6432 542 6433
spec 6430 142 6434
mp 3958 6435 4169
mp 3949 6429 6436
mp 665 6395 6437
mp 1501 6378 6438
intro 6439
intro 6440
mp 4147 6179 6441
intro 6442
intro 6443
intro 6444
intro 6445
intro 6446
intro 6447
intro 6448
intro 6449
intro 6450
intro 6451
gen 6452
gen 6453
gen 6454
gen 6455
gen 6456
gen 6457
gen 6458
gen 6459
gen 6460
mp 4168 4173 6461
intro 6462
mp 1154 4169 4169
intro 6464
intro 6465
mp 3902 4169 6466
intro 6467
dne 6468
intro 6469
gen 6470
gen 6471
gen 6472
mp 3917 6463 6473
intro 6474
mp 3900 4169 4169
intro 6476
intro 6477
mp 3902 4169 6478
intro 6479
dne 6480
mp 944 4169 4169
intro 6482
intro 6483
mp 3899 6481 6484
intro 6485
dne 6486
intro 6487
gen 6488
gen 6489
gen 6490
mp 3913 6475 6491
intro 6492
= 69 0
= 0 69
= 246 378
imp 6496 89
all 6497
imp 6498 89
= 0 1
imp 6500 89
imp 259 6501
spec 204 0 4169
spec 6502 69 6503
= 246 761
imp 6505 89
all 6506
imp 6507 89
imp 259 6508
imp 389 6509
spec 266 17 4169
spec 6510 5 6511
= 0 17
imp 6513 89
= 2 127
imp 6515 89
all 6516
imp 6517 89
imp 6501 259
imp 112 6519
spec 225 0 4169
spec 6520 17 6521
spec 112 17 4169
mp 6518 6522 6523
refl 0
law 6525
subst 206 0 17 4169 6526
mp 780 4169 6527
intro 6528
mp 6514 6524 6529
mp 523 6512 6530
= 0 5
imp 6532 89
= 2 17
imp 6534 89
all 6535
imp 6536 89
spec 6520 5 6521
spec 112 5 4169
mp 6537 6538 6539
subst 206 0 5 4169 6526
mp 781 4169 6541
intro 6542
mp 6533 6540 6543
mp 255 6531 6544
mp 6499 6504 6545
= 1 378
refl 69
law 6548
subst 6547 69 0 4169 6549
mp 6495 6546 6550
intro 6551
= 48 378
imp 6553 89
all 6554
imp 6555 89
spec 1338 69 4169
= 59 751
imp 6558 89
all 6559
imp 6560 89
= 70 378
imp 6562 89
all 6563
imp 6564 89
= 268 378
imp 6566 89
all 6567
imp 6568 89
imp 2461 1154
imp 2762 6570
all 6571
imp 6572 89
imp 3332 6573
imp 6574 89
imp 6575 89
imp 2564 6576
imp 6577 89
imp 6578 3630
all 6579
= 2719 17
imp 6581 89
all 6582
imp 6583 89
imp 3450 3333
all 6585
imp 6586 89
imp 272 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
imp 2762 3342
imp 6592 6593
all 6594
all 6595
spec 3347 17 4169
spec 6596 5 6597
spec 6580 1 6598
spec 3344 69 6599
mp 3903 6600 4169
= 69 69
spec 6567 5 4169
mp 6602 6603 6549
intro 6604
mp 6569 6601 6605
= 1069 69
spec 6563 17 4169
= 268 2246
spec 66 17 4169
spec 6609 5 6610
subst 6547 69 1069 6611 6549
mp 6607 6608 6612
intro 6613
mp 6565 6606 6614
subst 6561 1 0 4169 6615
mp 6556 6557 6616
mp 6494 6552 6617
intro 6618
intro 6619
intro 6620
intro 6621
gen 6622
gen 6623
gen 6624
mp 3909 6493 6625
intro 6626
imp 3140 298
imp 3695 6628
all 6629
imp 6630 89
imp 3161 6631
imp 6632 89
imp 6633 89
imp 3140 6634
imp 6635 89
imp 6636 89
all 6637
imp 3921 1538
all 6639
imp 6640 89
imp 298 6641
imp 6642 89
imp 6643 89
imp 3695 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
spec 1749 542 4169
spec 6649 394 6650
imp 4343 2589
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 1760 4279
imp 4272 6657
imp 6658 89
imp 6656 6659
imp 6660 89
imp 6661 89
imp 782 6662
imp 6663 89
imp 6664 89
imp 4328 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 4547 2589
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 1760 4482
imp 4475 6678
imp 6679 89
imp 6677 6680
imp 6681 89
imp 6682 89
imp 782 6683
imp 6684 89
imp 6685 89
imp 4532 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
spec 2938 720 4169
spec 6694 1 6695
* 903 896
= 6697 0
imp 6698 781
* 949 903
= 64 6700
imp 6701 89
imp 4547 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6698 89
imp 6708 4482
imp 4475 6709
imp 6710 89
imp 6707 6711
imp 6712 89
imp 6713 89
imp 6699 6714
imp 6715 89
imp 6716 89
imp 4532 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 4730 2589
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 1760 4665
imp 4658 6730
imp 6731 89
imp 6729 6732
imp 6733 89
imp 6734 89
imp 782 6735
imp 6736 89
imp 6737 89
imp 4715 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
* 720 549
spec 2938 896 4169
spec 6746 6747 6748
= 3366 542
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
= 8 394
imp 6755 89
all 6756
imp 6757 89
+ 394 142
+ 394 542
= 6759 6760
+ 1 394
+ 1 549
= 6762 6763
= 394 549
imp 6764 6765
+ 1 542
= 6767 13
= 542 5
imp 6768 6769
all 6770
spec 46 142 4169
spec 6771 542 6772
spec 6766 394 6773
+ 542 394
= 6775 1
+ 5 142
+ 17 394
= 6778 1
= 3366 6763
spec 15 542 4169
spec 6780 394 6781
imp 4208 3177
imp 4464 4263
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 4520
imp 6789 89
imp 6790 89
imp 6783 6791
imp 6792 89
imp 6793 89
imp 4410 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 4409 3726
imp 4411 3726
imp 5495 4433
all 6802
all 6803
imp 6804 5515
imp 6805 89
imp 6806 89
imp 1966 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 4466
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 4485
imp 6821 89
imp 6822 89
imp 6801 6823
imp 6824 89
imp 6825 89
imp 6800 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
= 6700 0
imp 6832 780
* 956 949
= 64 6834
imp 6835 89
imp 4695 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6832 89
imp 6842 4665
imp 4658 6843
imp 6844 89
imp 6841 6845
imp 6846 89
imp 6847 89
imp 6833 6848
imp 6849 89
imp 6850 89
imp 4680 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 4613 3965
imp 4615 3965
= 184 3732
imp 6859 89
all 6860
imp 6861 89
imp 6862 4633
all 6863
all 6864
s 956
* 6866 5
s 6867
= 695 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 127
= 17 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
imp 6881 89
imp 6865 6882
imp 6883 89
imp 6884 89
imp 1966 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 4649
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 4668
imp 6899 89
imp 6900 89
imp 6858 6901
imp 6902 89
imp 6903 89
imp 6857 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 4411 781
imp 4730 4466
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 4703
imp 6916 89
imp 6917 89
imp 6910 6918
imp 6919 89
imp 6920 89
imp 4715 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
= 5 3366
imp 6926 6927
imp 6909 6928
imp 6856 6929
= 6834 0
imp 6931 1713
* 3179 956
= 64 6933
imp 6934 89
imp 4826 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6931 89
imp 6941 4844
imp 4837 6942
imp 6943 89
imp 6940 6944
imp 6945 89
imp 6946 89
imp 6932 6947
imp 6948 89
imp 6949 89
imp 4793 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 4615 781
imp 4908 4649
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 4882
imp 6962 89
imp 6963 89
imp 6956 6964
imp 6965 89
imp 6966 89
imp 4894 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 3616
imp 6309 6973
imp 6955 6974
all 6975
= 6933 0
imp 6977 1713
* 3732 3179
= 64 6979
imp 6980 89
imp 5000 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6977 89
imp 6987 5018
imp 5011 6988
imp 6989 89
imp 6986 6990
imp 6991 89
imp 6992 89
imp 6978 6993
imp 6994 89
imp 6995 89
imp 4967 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 4968 780
imp 5047 5002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 5021
imp 7008 89
imp 7009 89
imp 7002 7010
imp 7011 89
imp 7012 89
imp 5033 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 4794 781
imp 5081 4828
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 5744
imp 7025 89
imp 7026 89
imp 7019 7027
imp 7028 89
imp 7029 89
imp 5067 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 3616
imp 7018 7036
imp 7001 7037
all 7038
all 7039
* 3732 142
= 7041 0
imp 7042 1713
* 3967 394
= 64 7044
imp 7045 89
imp 5160 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7042 89
imp 7052 5175
imp 5169 7053
imp 7054 89
imp 7051 7055
imp 7056 89
imp 7057 89
imp 7043 7058
imp 7059 89
imp 7060 89
imp 5129 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 5780 780
imp 5204 5797
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 5806
imp 7073 89
imp 7074 89
imp 7067 7075
imp 7076 89
imp 7077 89
imp 5190 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 5257 3616
imp 7083 7084
imp 7066 7085
all 7086
all 7087
all 7088
imp 207 7089
imp 4476 7090
imp 4591 7091
imp 5921 3546
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 3515 5892
imp 5886 7098
imp 7099 89
imp 7097 7100
imp 7101 89
imp 7102 89
imp 3544 7103
imp 7104 89
imp 7105 89
imp 5907 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 5845 781
imp 2199 5863
all 7113
all 7114
imp 7115 2234
imp 7116 89
imp 7117 89
imp 1966 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 2753
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 2718 5892
imp 5886 7132
imp 7133 89
imp 7131 7134
imp 7135 89
imp 7136 89
imp 2737 7137
imp 7138 89
imp 7139 89
imp 7112 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 3616
imp 5974 7146
imp 7111 7147
all 7148
all 7149
all 7150
imp 207 7151
imp 1340 7152
imp 4770 7153
all 7154
spec 3627 903 4169
spec 7155 896 7156
spec 7092 720 7157
mp 4387 7158 4169
mp 4273 7159 4169
mp 4009 7160 4169
spec 7040 1 7161
spec 6976 542 7162
spec 6930 394 7163
mp 6722 7164 4169
mp 6831 7165 4169
mp 6799 7166 4169
imp 3965 3148
imp 5422 3999
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 4555
imp 7174 89
imp 7175 89
imp 7168 7176
imp 7177 89
imp 7178 89
imp 5408 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 4512 2992
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 2560 4482
imp 4475 7190
imp 7191 89
imp 7189 7192
imp 7193 89
imp 7194 89
imp 2524 7195
imp 7196 89
imp 7197 89
imp 4497 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
* 127 720
= 7204 0
imp 7205 781
* 142 896
= 64 7207
imp 7208 89
imp 4547 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7205 89
imp 7215 4482
imp 4475 7216
imp 7217 89
imp 7214 7218
imp 7219 89
imp 7220 89
imp 7206 7221
imp 7222 89
imp 7223 89
imp 4532 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
= 7207 0
imp 7230 780
* 394 903
= 64 7232
imp 7233 89
imp 4695 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7230 89
imp 7240 4665
imp 4658 7241
imp 7242 89
imp 7239 7243
imp 7244 89
imp 7245 89
imp 7231 7246
imp 7247 89
imp 7248 89
imp 4680 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 4647 2753
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 2718 4665
imp 4658 7260
imp 7261 89
imp 7259 7262
imp 7263 89
imp 7264 89
imp 2676 7265
imp 7266 89
imp 7267 89
imp 4614 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
= 5 25
imp 4749 7274
imp 7273 7275
imp 7254 7276
= 7232 0
imp 7278 1713
* 542 949
= 64 7280
imp 7281 89
imp 4826 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7278 89
imp 7288 4844
imp 4837 7289
imp 7290 89
imp 7287 7291
imp 7292 89
imp 7293 89
imp 7279 7294
imp 7295 89
imp 7296 89
imp 4793 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 4874 3259
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 3149 4844
imp 4837 7308
imp 7309 89
imp 7307 7310
imp 7311 89
imp 7312 89
imp 3243 7313
imp 7314 89
imp 7315 89
imp 4859 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 4908 4466
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 4476 4844
imp 4837 7327
imp 7328 89
imp 7326 7329
imp 7330 89
imp 7331 89
imp 6910 7332
imp 7333 89
imp 7334 89
imp 4894 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 3616
imp 7321 7341
imp 7302 7342
all 7343
= 7280 0
imp 7345 1713
* 549 956
= 64 7347
imp 7348 89
imp 5000 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7345 89
imp 7355 5018
imp 5011 7356
imp 7357 89
imp 7354 7358
imp 7359 89
imp 7360 89
imp 7346 7361
imp 7362 89
imp 7363 89
imp 4967 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 5047 3211
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 3221 5018
imp 5011 7375
imp 7376 89
imp 7374 7377
imp 7378 89
imp 7379 89
imp 4066 7380
imp 7381 89
imp 7382 89
imp 5033 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 5081 4649
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 4659 5018
imp 5011 7394
imp 7395 89
imp 7393 7396
imp 7397 89
imp 7398 89
imp 6956 7399
imp 7400 89
imp 7401 89
imp 5067 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 3616
imp 7388 7408
imp 7369 7409
all 7410
all 7411
* 549 142
= 7413 0
imp 7414 1713
* 720 394
= 64 7416
imp 7417 89
imp 5160 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7414 89
imp 7424 5175
imp 5169 7425
imp 7426 89
imp 7423 7427
imp 7428 89
imp 7429 89
imp 7415 7430
imp 7431 89
imp 7432 89
imp 5129 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 5204 3781
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 3791 5175
imp 5169 7444
imp 7445 89
imp 7443 7446
imp 7447 89
imp 7448 89
imp 5439 7449
imp 7450 89
imp 7451 89
imp 5190 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 7084
imp 7438 7458
all 7459
all 7460
all 7461
imp 207 7462
imp 2560 7463
imp 4591 7464
spec 7155 17 7156
spec 7465 549 7466
mp 4387 7467 4169
mp 1760 7468 4169
mp 3791 7469 4169
spec 7412 1 7470
spec 7344 5 7471
spec 7277 142 7472
= 64 17
imp 7474 89
imp 4695 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 1340 4665
imp 4658 7481
imp 7482 89
imp 7480 7483
imp 7484 89
imp 7485 89
imp 928 7486
imp 7487 89
imp 7488 89
imp 4680 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
* 896 720
* 17 549
= 1 7204
= 3792 720
imp 7498 89
all 7499
imp 7500 89
imp 4014 3796
imp 4278 7502
all 7503
imp 7504 89
imp 7501 7505
imp 7506 89
imp 7507 89
imp 5480 7508
imp 7509 89
= 268 903
imp 7511 89
all 7512
imp 7513 89
= 268 896
imp 7515 89
all 7516
imp 7517 89
imp 3921 527
imp 4177 7519
all 7520
imp 7521 89
imp 7518 7522
imp 7523 89
imp 7524 89
imp 7514 7525
imp 7526 89
= 1620 903
imp 7528 89
all 7529
imp 7530 89
imp 4177 398
imp 4380 7532
all 7533
imp 7534 89
imp 7531 7535
imp 7536 89
imp 7537 89
imp 4778 7538
imp 7539 89
imp 4278 944
imp 4481 7541
all 7542
imp 7543 89
imp 4014 7544
imp 7545 89
imp 7546 89
imp 4278 7547
imp 7548 89
= 268 6697
imp 7549 7550
imp 7540 7551
= 70 956
imp 7553 89
all 7554
imp 7555 89
= 70 949
imp 7557 89
all 7558
imp 7559 89
imp 4380 446
imp 4584 7561
all 7562
imp 7563 89
imp 7560 7564
imp 7565 89
imp 7566 89
imp 7556 7567
imp 7568 89
imp 4481 944
imp 4664 7570
all 7571
imp 7572 89
imp 4278 7573
imp 7574 89
imp 7575 89
imp 4481 7576
imp 7577 89
= 59 6700
imp 7578 7579
imp 7569 7580
all 7581
= 70 3179
imp 7583 89
all 7584
imp 7585 89
imp 4763 3119
all 7587
imp 7588 89
imp 2786 7589
imp 7590 89
imp 7591 89
imp 7586 7592
imp 7593 89
imp 4843 3629
all 7595
imp 7596 89
imp 1154 7597
imp 7598 89
imp 7599 89
imp 4664 7600
imp 7601 89
* 956 17
= 59 7603
imp 7602 7604
imp 7594 7605
all 7606
all 7607
spec 3690 896 4169
spec 7608 720 7609
spec 7582 17 7610
spec 7552 549 7611
mp 7527 7612 4169
mp 7510 7613 4169
refl 7496
law 7615
subst 7497 7496 7495 7614 7616
subst 7494 7495 7496 7617 4169
mp 7229 7473 7618
mp 7203 7619 4169
mp 7184 7620 4169
refl 1
law 7622
subst 1205 1 6777 7621 7623
subst 6779 1 6775 7167 7624
subst 6779 6775 6760 6782 7625
= 6775 6762
= 2669 549
imp 7628 89
all 7629
imp 7630 89
imp 4177 527
imp 3921 7632
all 7633
imp 7634 89
imp 7514 7635
imp 7636 89
imp 7637 89
imp 7518 7638
imp 7639 89
imp 4177 4779
all 7641
imp 7642 89
imp 4778 7643
imp 7644 89
imp 7645 89
imp 7531 7646
imp 7647 89
imp 5526 4466
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 4703
imp 7654 89
imp 7655 89
imp 6801 7656
imp 7657 89
imp 7658 89
imp 5490 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 4730 2753
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 7262
imp 7670 89
imp 7671 89
imp 2737 7672
imp 7673 89
imp 7674 89
imp 4715 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
= 3366 720
imp 7681 89
all 7682
imp 7683 89
= 1 542
imp 7684 7685
imp 7680 7686
imp 6909 7687
imp 7664 7688
imp 7648 7689
imp 2560 7690
imp 4476 7691
imp 4273 7692
imp 4591 7693
= 1588 949
imp 7695 89
all 7696
imp 7697 89
= 1588 956
imp 7699 89
all 7700
imp 7701 89
imp 4584 1777
imp 4380 7703
all 7704
imp 7705 89
imp 7702 7706
imp 7707 89
imp 7708 89
imp 7698 7709
imp 7710 89
imp 4792 3965
imp 6862 4812
all 7713
all 7714
imp 7715 6882
imp 7716 89
imp 7717 89
imp 1966 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 4649
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 4882
imp 7732 89
imp 7733 89
imp 6858 7734
imp 7735 89
imp 7736 89
imp 7712 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 4908 3259
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 7310
imp 7748 89
imp 7749 89
imp 4101 7750
imp 7751 89
imp 7752 89
imp 4894 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
= 3171 17
imp 7759 89
all 7760
imp 7761 89
imp 7762 3141
imp 7758 7763
imp 6309 7764
imp 7742 7765
imp 7711 7766
imp 2718 7767
imp 4659 7768
imp 4476 7769
imp 4770 7770
all 7771
= 2719 956
imp 7773 89
all 7774
imp 7775 89
= 2719 3179
imp 7777 89
all 7778
imp 7779 89
imp 4763 3161
imp 4584 7781
all 7782
imp 7783 89
imp 7780 7784
imp 7785 89
imp 7786 89
imp 7776 7787
imp 7788 89
imp 5081 3211
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 7377
imp 7795 89
imp 7796 89
imp 6007 7797
imp 7798 89
imp 7799 89
imp 5067 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 3313
imp 7018 7806
imp 5755 7807
imp 7789 7808
imp 3149 7809
imp 4838 7810
imp 4659 7811
imp 4949 7812
all 7813
all 7814
= 1620 3732
imp 7816 89
all 7817
imp 7818 89
imp 4942 398
imp 4763 7820
all 7821
imp 7822 89
imp 7819 7823
imp 7824 89
imp 7825 89
imp 4953 7826
imp 7827 89
imp 5160 5002
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 5012 5175
imp 5169 7834
imp 7835 89
imp 7833 7836
imp 7837 89
imp 7838 89
imp 4969 7839
imp 7840 89
imp 7841 89
imp 5129 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7083 5258
imp 7847 7848
imp 7828 7849
imp 2560 7850
imp 5012 7851
imp 4838 7852
imp 5123 7853
all 7854
all 7855
all 7856
imp 4942 3162
all 7858
imp 7859 89
imp 3157 7860
imp 7861 89
imp 7862 89
imp 7819 7863
imp 7864 89
imp 5780 1713
imp 5921 5797
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 5803 5892
imp 5886 7872
imp 7873 89
imp 7871 7874
imp 7875 89
imp 7876 89
imp 7866 7877
imp 7878 89
imp 7879 89
imp 5907 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7145 3313
imp 5974 7886
imp 7885 7887
imp 7865 7888
imp 2560 7889
imp 2718 7890
imp 5012 7891
imp 5840 7892
all 7893
all 7894
all 7895
all 7896
= 59 4617
imp 7898 89
all 7899
imp 7900 89
= 1 4417
imp 1204 7902
imp 7901 7903
all 7904
imp 7905 89
imp 5886 7906
imp 7907 89
+ 4617 1
= 7909 51
imp 7910 89
all 7911
imp 7912 89
imp 7913 1713
v n23
* 5 7915
s 7916
+ 7917 1
= 7918 1976
imp 7919 89
all 7920
imp 7921 89
+ 1981 7916
= 142 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7922 7928
imp 7929 89
imp 355 7930
imp 2466 7931
all 7932
all 7933
imp 7934 2486
imp 7935 89
imp 7936 89
imp 1966 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 3211
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
= 846 4617
imp 7951 89
all 7952
imp 7953 89
* 4617 1
= 7955 5
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 3221 7960
imp 7954 7961
imp 7962 89
imp 7950 7963
imp 7964 89
imp 7965 89
imp 3178 7966
imp 7967 89
imp 7968 89
imp 7914 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7913 780
imp 2368 7931
all 7976
all 7977
imp 7978 2540
imp 7979 89
imp 7980 89
imp 1966 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 3259
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 3149 7960
imp 7954 7995
imp 7996 89
imp 7994 7997
imp 7998 89
imp 7999 89
imp 3243 8000
imp 8001 89
imp 8002 89
imp 7975 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 7913 781
imp 2199 7931
all 8010
all 8011
imp 8012 2234
imp 8013 89
imp 8014 89
imp 1966 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 2753
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 2718 7960
imp 7954 8029
imp 8030 89
imp 8028 8031
imp 8032 89
imp 8033 89
imp 2737 8034
imp 8035 89
imp 8036 89
imp 8009 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 3313
imp 8008 8043
imp 7974 8044
imp 3170 8045
imp 2560 8046
imp 2718 8047
imp 3149 8048
imp 7908 8049
all 8050
all 8051
all 8052
all 8053
all 8054
spec 3327 903 4169
spec 8055 720 8056
spec 7897 896 8057
spec 7857 17 8058
spec 7815 394 8059
spec 7772 542 8060
spec 7694 5 8061
mp 4387 8062 4169
mp 4009 8063 4169
mp 4273 8064 4169
mp 1760 8065 4169
imp 4380 6358
all 8067
imp 8068 89
imp 3921 8069
imp 8070 89
imp 8071 89
imp 4177 8072
imp 8073 89
imp 4380 298
imp 4177 8075
all 8076
imp 8077 89
imp 4177 8078
imp 8079 89
imp 8080 89
imp 3921 8081
imp 8082 89
imp 8074 8083
imp 4584 1538
all 8085
imp 8086 89
imp 298 8087
imp 8088 89
imp 8089 89
imp 4380 8090
imp 8091 89
imp 4584 298
imp 446 8093
all 8094
imp 8095 89
imp 4380 8096
imp 8097 89
imp 8098 89
imp 298 8099
imp 8100 89
imp 8092 8101
all 8102
spec 1558 896 4169
spec 8103 720 8104
spec 8084 17 8105
mp 7527 8106 4169
mp 7640 8066 8107
mp 6799 8108 4169
mp 6831 8109 4169
mp 7203 8110 4169
+ 2078 1
= 8112 549
imp 8113 89
all 8114
imp 8115 89
= 2669 2078
imp 8117 89
all 8118
imp 8119 89
= 3366 2470
imp 8121 89
all 8122
imp 8123 89
+ 2470 1
= 8125 5
imp 8126 89
all 8127
imp 8128 89
imp 8129 5583
imp 8124 8130
= 3171 5
imp 8132 89
all 8133
imp 8134 89
imp 123 8135
imp 7762 8136
all 8137
spec 140 394 4169
spec 8138 593 8139
spec 8131 542 8140
spec 117 394 4169
mp 8120 8141 8142
imp 8135 89
= 7 720
imp 8145 89
all 8146
imp 8147 89
imp 8144 8148
spec 589 542 4169
spec 8149 394 8150
mp 6754 8151 4169
mp 8116 8143 8152
mp 7631 8111 8153
refl 5
law 8155
subst 1399 5 394 8154 8156
refl 6759
law 8158
subst 7627 394 5 8157 8159
subst 6776 6777 6760 7626 8160
mp 6761 6774 8161
refl 142
law 8163
subst 3046 142 542 8162 8164
subst 6758 542 142 8165 4169
mp 4366 4169 8166
intro 8167
= 2329 6775
= 6762 6767
= 394 542
imp 8170 8171
spec 6771 394 6772
spec 8172 542 8173
+ 549 394
= 8175 1
= 8175 6762
= 3171 549
imp 8178 89
all 8179
imp 8180 89
imp 8181 3141
imp 7680 8182
imp 7664 8183
imp 6909 8184
imp 7540 8185
imp 2560 8186
imp 4273 8187
imp 4476 8188
imp 4591 8189
imp 4380 1777
imp 4584 8191
all 8192
imp 8193 89
imp 7698 8194
imp 8195 89
imp 8196 89
imp 7702 8197
imp 8198 89
imp 4792 4208
imp 4794 4208
= 184 3967
imp 8202 89
all 8203
imp 8204 89
imp 8205 4812
all 8206
all 8207
s 3179
* 8209 5
s 8210
= 695 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 127
= 17 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
imp 8224 89
imp 8208 8225
imp 8226 89
imp 8227 89
imp 1966 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 4828
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 4847
imp 8242 89
imp 8243 89
imp 8201 8244
imp 8245 89
imp 8246 89
imp 8200 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
= 3720 17
imp 8253 89
all 8254
imp 8255 89
imp 8256 3696
imp 7758 8257
imp 4893 8258
imp 8252 8259
imp 8199 8260
imp 2718 8261
imp 4476 8262
imp 4659 8263
imp 4770 8264
all 8265
imp 4584 3161
imp 4763 8267
all 8268
imp 8269 89
imp 7776 8270
imp 8271 89
imp 8272 89
imp 7780 8273
imp 8274 89
imp 5047 4828
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 5744
imp 8281 89
imp 8282 89
imp 6293 8283
imp 8284 89
imp 8285 89
imp 5033 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 7806
imp 5032 8292
imp 8275 8293
imp 3149 8294
imp 4659 8295
imp 4838 8296
imp 4949 8297
all 8298
all 8299
imp 4763 398
imp 4942 8301
all 8302
imp 8303 89
imp 4953 8304
imp 8305 89
imp 8306 89
imp 7819 8307
imp 8308 89
imp 5160 5797
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 5806
imp 8315 89
imp 8316 89
imp 7866 8317
imp 8318 89
imp 8319 89
imp 5129 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 5204 5002
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 7836
imp 8331 89
imp 8332 89
imp 7002 8333
imp 8334 89
imp 8335 89
imp 5190 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 8341 5258
imp 8325 8342
imp 8309 8343
imp 2560 8344
imp 4838 8345
imp 5012 8346
imp 5123 8347
all 8348
all 8349
all 8350
= 1620 3967
imp 8352 89
all 8353
imp 8354 89
imp 5116 3162
all 8356
imp 8357 89
imp 3157 8358
imp 8359 89
imp 8360 89
imp 8355 8361
imp 8362 89
= 3967 0
imp 8364 1713
= 64 4214
imp 8366 89
imp 5921 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8364 89
imp 8373 5892
imp 5886 8374
imp 8375 89
imp 8372 8376
imp 8377 89
imp 8378 89
imp 8365 8379
imp 8380 89
imp 8381 89
imp 5907 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 7887
imp 8363 8388
imp 2560 8389
imp 2718 8390
imp 5803 8391
imp 5840 8392
all 8393
all 8394
all 8395
all 8396
spec 8055 896 8056
spec 8397 720 8398
spec 8351 17 8399
spec 8300 542 8400
spec 8266 394 8401
spec 8190 5 8402
mp 4387 8403 4169
mp 4273 8404 4169
mp 4009 8405 4169
mp 1760 8406 4169
mp 7527 8407 4169
mp 6831 8408 4169
mp 6799 8409 4169
mp 7203 8410 4169
mp 6753 8411 4169
subst 1399 5 542 8412 8156
refl 2329
law 8414
subst 8177 542 5 8413 8415
subst 8176 6777 6775 7625 8416
mp 8169 8174 8417
subst 3046 142 394 8418 8164
subst 6758 394 142 8419 4169
mp 4366 4169 8420
intro 8421
mp 6754 8168 8422
intro 8423
dne 8424
mp 4366 4169 8425
intro 8426
gen 8427
mp 6724 6749 8428
intro 8429
dne 8430
mp 147 4169 8431
intro 8432
gen 8433
mp 6672 6696 8434
intro 8435
dne 8436
intro 8437
spec 5295 1 5307
mp 6636 8439 4169
subst 3695 1 0 4169 8440
mp 5284 5285 8441
mp 3726 4169 8442
intro 8443
mp 207 8438 8444
mp 132 4169 8445
intro 8446
gen 8447
mp 6638 6651 8448
intro 8449
dne 8450
intro 8451
= 3507 0
= 0 3507
* 549 542
= 246 8455
imp 8456 89
all 8457
imp 8458 89
spec 6502 3507 6503
= 246 542
imp 8461 89
all 8462
imp 8463 89
= 246 549
imp 8465 89
all 8466
imp 8467 89
= 246 720
imp 8469 89
all 8470
imp 8471 89
* 720 5
= 246 8473
imp 8474 89
all 8475
imp 8476 89
imp 259 8477
imp 8472 8478
spec 266 542 4169
spec 8479 394 8480
= 0 542
imp 8482 89
= 2 549
imp 8484 89
all 8485
imp 8486 89
spec 6520 542 6521
spec 112 542 4169
mp 8487 8488 8489
subst 206 0 542 4169 6526
mp 3177 4169 8491
intro 8492
mp 8483 8490 8493
mp 8468 8481 8494
= 0 394
imp 8496 89
= 2 542
imp 8498 89
all 8499
imp 8500 89
spec 6520 394 6521
spec 112 394 4169
mp 8501 8502 8503
subst 206 0 394 4169 6526
mp 3148 4169 8505
intro 8506
mp 8497 8504 8507
mp 8464 8495 8508
mp 8459 8460 8509
= 1 8455
refl 3507
law 8512
subst 8511 3507 0 4169 8513
mp 8454 8510 8514
intro 8515
= 48 8455
imp 8517 89
all 8518
imp 8519 89
spec 1338 3507 4169
= 59 6747
imp 8522 89
all 8523
imp 8524 89
= 2719 8455
imp 8526 89
all 8527
imp 8528 89
= 3410 8455
imp 8530 89
all 8531
imp 8532 89
= 3410 542
imp 8534 89
all 8535
imp 8536 89
imp 3226 3450
imp 3796 8538
all 8539
imp 8540 89
imp 8537 8541
imp 8542 89
imp 8543 89
imp 5334 8544
imp 8545 89
imp 8546 3712
= 3792 17
imp 8548 89
all 8549
imp 8550 89
= 3222 17
imp 8552 89
all 8553
imp 8554 89
imp 3796 1154
imp 4014 8556
all 8557
imp 8558 89
imp 8555 8559
imp 8560 89
imp 8561 89
imp 8551 8562
imp 8563 89
imp 3226 944
imp 3796 8565
imp 8564 8566
all 8567
= 4010 17
imp 8569 89
all 8570
imp 8571 89
imp 4278 3333
all 8573
imp 8574 89
imp 272 8575
imp 8576 89
imp 8577 89
imp 8572 8578
imp 8579 89
imp 4014 3342
imp 8580 8581
all 8582
all 8583
spec 3347 542 4169
spec 8584 394 8585
spec 8568 142 8586
spec 8547 3507 8587
mp 3719 8588 4169
= 3507 3507
spec 8531 394 4169
mp 8590 8591 8513
intro 8592
mp 8533 8589 8593
* 394 542
= 8595 3507
spec 8527 542 4169
* 1 549
= 3410 8598
spec 66 542 4169
spec 8599 394 8600
subst 8511 3507 8595 8601 8513
mp 8596 8597 8602
intro 8603
mp 8529 8594 8604
subst 8525 142 0 4169 8605
mp 8520 8521 8606
mp 8453 8516 8607
intro 8608
mp 2718 8452 8609
intro 8610
intro 8611
intro 8612
intro 8613
intro 8614
intro 8615
intro 8616
intro 8617
intro 8618
gen 8619
gen 8620
gen 8621
gen 8622
gen 8623
gen 8624
gen 8625
gen 8626
mp 3896 6627 8627
intro 8628
= 800 3466
imp 8630 89
imp 786 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 523 8636
imp 8637 89
imp 799 8638
imp 8639 89
imp 8640 89
all 8641
= 818 3507
imp 8643 89
imp 453 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 255 8649
imp 8650 89
imp 1678 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
spec 1686 378 4169
spec 8656 5 8657
= 69 751
= 378 1
= 268 3466
imp 8661 89
all 8662
imp 8663 89
= 1620 3507
imp 8665 89
all 8666
imp 8667 89
imp 1713 206
= 762 3507
imp 8670 89
imp 760 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 389 8676
imp 8677 89
imp 8669 8678
imp 8679 89
imp 8680 8661
imp 8668 8681
imp 2675 206
= 246 394
imp 8684 89
all 8685
imp 8686 89
= 7 542
imp 8688 89
all 8689
imp 8690 89
+ 1586 1
= 8692 17
imp 8693 89
imp 8691 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8687 8699
imp 8700 89
imp 8683 8701
imp 8702 89
imp 8703 2599
imp 2564 8704
all 8705
spec 843 17 4169
spec 8706 751 8707
spec 8682 1 8708
* 542 5
= 1620 8710
imp 8711 89
all 8712
imp 8713 89
imp 3153 8714
= 1588 69
imp 8716 89
all 8717
imp 8718 89
imp 2564 8719
all 8720
spec 279 17 4169
spec 8721 142 8722
spec 8715 127 8723
mp 1769 4169 4169
intro 8725
intro 8726
mp 1785 4169 8727
intro 8728
dne 8729
mp 1769 8724 8730
mp 8664 8709 8731
mp 8640 8732 4169
= 378 268
imp 2461 944
imp 2762 8735
all 8736
imp 8737 89
imp 2602 8738
imp 8739 89
imp 8740 89
imp 2461 8741
imp 8742 89
= 1588 127
imp 8744 89
all 8745
imp 8746 89
imp 2762 2602
imp 3450 8748
all 8749
imp 8750 89
imp 8747 8751
imp 8752 89
imp 8753 89
imp 2723 8754
imp 8755 89
imp 2762 944
imp 3450 8757
all 8758
imp 8759 89
imp 2461 8760
imp 8761 89
imp 8762 89
imp 2762 8763
imp 8764 89
imp 8765 768
imp 8756 8766
imp 3450 1154
imp 3226 8768
all 8769
imp 8770 89
imp 6584 8771
imp 8772 89
imp 8773 89
imp 3414 8774
imp 8775 89
imp 3450 944
imp 3226 8777
all 8778
imp 8779 89
imp 2762 8780
imp 8781 89
imp 8782 89
imp 3450 8783
imp 8784 89
imp 8785 119
imp 8776 8786
all 8787
imp 3796 3333
all 8789
imp 8790 89
imp 272 8791
imp 8792 89
imp 8793 89
imp 8555 8794
imp 8795 89
imp 3796 3629
all 8797
imp 8798 89
imp 1154 8799
imp 8800 89
imp 8801 89
imp 3226 8802
imp 8803 89
imp 8804 119
imp 8796 8805
all 8806
all 8807
spec 3642 142 4169
spec 8808 127 8809
spec 8788 5 8810
spec 8767 1 8811
mp 6578 8812 4169
imp 8680 8765
imp 3170 8814
= 70 549
imp 8816 89
all 8817
imp 8818 89
= 70 542
imp 8820 89
all 8821
imp 8822 89
imp 3161 446
imp 3140 8824
all 8825
imp 8826 89
imp 8823 8827
imp 8828 89
imp 8829 89
imp 8819 8830
imp 8831 89
= 818 8455
imp 8833 89
imp 453 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 255 8839
imp 8840 89
imp 1678 8841
imp 8842 89
imp 8843 8785
imp 8832 8844
all 8845
= 70 720
imp 8847 89
all 8848
imp 8849 89
imp 3695 3119
all 8851
imp 8852 89
imp 2786 8853
imp 8854 89
imp 8855 89
imp 8850 8856
imp 8857 89
* 720 127
= 818 8859
imp 8860 89
imp 453 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 255 8866
imp 8867 89
imp 1678 8868
imp 8869 89
imp 8870 8804
imp 8858 8871
all 8872
all 8873
spec 3684 142 4169
spec 8874 127 8875
spec 8846 17 8876
spec 8815 1 8877
mp 1786 8878 4169
mp 8640 8879 4169
mp 8743 8813 8880
subst 8734 5 1 8881 6549
subst 8660 70 751 8733 8882
mp 8659 4169 8883
intro 8884
gen 8885
mp 8642 8658 8886
intro 8887
dne 8888
intro 8889
intro 8890
gen 8891
gen 8892
gen 8893
gen 8894
mp 3691 8629 8895
intro 8896
mp 3124 4169 4169
intro 8898
intro 8899
mp 3126 4169 8900
intro 8901
dne 8902
mp 2786 4169 4169
intro 8904
intro 8905
mp 3123 8903 8906
intro 8907
dne 8908
spec 2562 1 4169
= 127 208
imp 8911 89
all 8912
spec 213 17 4169
mp 1760 8914 4169
= 1586 17
* 1586 208
= 8917 235
* 542 17
* 8919 208
* 127 208
= 8920 8921
= 8919 127
imp 8922 8923
* 549 127
* 8925 208
= 8926 236
= 8925 5
imp 8927 8928
all 8929
spec 244 1586 4169
spec 8930 17 8931
spec 8924 1 8932
* 8919 1
= 8934 268
* 8919 142
= 8936 1
* 394 163
* 542 161
= 8939 1
= 3507 1
* 1 142
= 1620 8942
spec 66 127 4169
spec 8943 17 8944
= 1 751
+ 751 1
= 8947 3507
imp 8948 89
imp 760 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 389 8954
imp 8955 89
imp 2524 8956
imp 8957 89
= 1588 8455
imp 8959 89
all 8960
imp 8961 89
= 8692 8455
imp 8963 89
imp 8691 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8687 8969
imp 8970 89
imp 8683 8971
imp 8972 89
imp 8973 8665
imp 8962 8974
imp 3148 206
= 7 549
imp 8977 89
all 8978
imp 8979 89
+ 8710 1
= 8981 17
imp 8982 89
imp 8980 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8464 8988
imp 8989 89
imp 8976 8990
imp 8991 89
imp 8992 2458
imp 6584 8993
all 8994
spec 843 127 4169
spec 8995 3466 8996
spec 8975 17 8997
= 1588 549
imp 8999 89
all 9000
imp 9001 89
* 549 5
= 1588 9003
imp 9004 89
all 9005
imp 9006 89
imp 9002 9007
= 2719 69
imp 9009 89
all 9010
imp 9011 89
imp 6584 9012
all 9013
spec 279 127 4169
spec 9014 394 9015
spec 9008 142 9016
mp 3153 4169 4169
intro 9018
intro 9019
mp 3169 4169 9020
intro 9021
dne 9022
mp 3153 9017 9023
mp 8668 8998 9024
mp 8958 9025 4169
refl 378
law 9027
subst 8946 378 3466 9026 9028
subst 8941 378 929 8945 9029
= 8939 2719
refl 8938
law 9032
subst 9031 163 142 4169 9033
subst 8940 3466 929 9030 9034
* 5 2086
= 1 8939
* 5 127
* 394 9038
* 542 945
= 9040 1
* 5 2326
* 542 142
* 17 9043
= 9044 70
* 1 542
= 2719 9046
spec 66 394 4169
spec 9047 127 9048
refl 9042
law 9050
subst 9045 2326 2086 9049 9051
* 1971 127
* 17 542
* 9054 1
* 17 2719
= 9055 9056
* 163 1
* 127 59
= 9058 9059
all 9060
spec 86 5 4169
spec 9061 394 9062
spec 9057 127 9063
* 1586 127
= 8936 8942
spec 9047 5 9048
refl 9065
law 9068
subst 9066 1586 1971 9067 9069
= 1 8936
* 542 70
= 8934 9072
* 9003 1
* 549 59
= 9074 9075
all 9076
spec 86 394 4169
spec 9077 5 9078
spec 9073 127 9079
subst 9071 9065 9039 9080 9069
subst 9041 9065 9053 9070 9081
subst 9041 9053 9042 9064 9082
subst 9041 9042 9036 9052 9083
spec 8943 5 8944
subst 9031 163 9038 9085 9033
subst 8940 9039 9036 9084 9086
subst 9037 8938 9036 9087 9033
* 9054 142
= 9089 1
subst 9090 9042 9036 9052 9064
subst 8937 9053 9036 9091 9070
subst 8937 9036 8938 9088 9092
subst 8937 8938 929 9035 9093
subst 8935 127 208 4169 9094
mp 8918 8933 9095
mp 8916 4169 9096
intro 9097
gen 9098
mp 8913 8915 9099
intro 9100
dne 9101
mp 2599 8910 9102
intro 9103
mp 2564 4169 9104
intro 9105
gen 9106
mp 2785 8909 9107
intro 9108
dne 9109
mp 2602 4169 9110
mp 2806 4169 4169
intro 9112
intro 9113
mp 3126 4169 9114
intro 9115
dne 9116
spec 3330 1 4169
= 761 17
* 761 208
= 9120 235
* 394 17
* 9122 208
= 9123 8921
= 9122 127
imp 9124 9125
* 542 127
* 9127 208
= 9128 236
= 9127 5
imp 9129 9130
all 9131
spec 244 761 4169
spec 9132 17 9133
spec 9126 1 9134
* 9122 1
= 9136 268
* 9122 142
= 9138 1
* 163 142
* 161 394
= 9141 1
* 1 394
= 9141 9143
refl 9140
law 9145
subst 9144 163 394 4169 9146
subst 9142 3466 929 9030 9147
* 127 142
* 5 9149
= 1 9141
* 9038 142
* 945 1
* 17 1620
= 9153 9154
spec 9061 127 9062
spec 9155 142 9156
subst 9144 163 9038 9085 9146
subst 9142 9152 9150 9157 9158
subst 9151 9140 9150 9159 9146
* 5 142
* 9161 127
* 1787 142
= 9163 1
* 5 751
* 17 3466
= 9166 70
= 1588 9143
spec 66 142 4169
spec 9168 127 9169
refl 9165
law 9171
subst 9167 751 9149 9170 9172
* 1787 1
* 17 1588
= 9174 9175
spec 9061 142 9062
spec 9176 127 9177
subst 9164 9165 9150 9173 9178
= 9138 8942
spec 9168 5 9169
* 761 127
refl 9182
law 9183
subst 9180 761 9161 9181 9184
subst 9139 9162 9150 9179 9185
subst 9139 9150 9140 9160 9186
subst 9139 9140 929 9148 9187
subst 9137 127 208 4169 9188
mp 9121 9135 9189
mp 9119 4169 9190
intro 9191
gen 9192
mp 8913 8915 9193
intro 9194
dne 9195
mp 1151 9118 9196
intro 9197
mp 3332 4169 9198
intro 9199
gen 9200
mp 2805 9117 9201
intro 9202
dne 9203
mp 1154 4169 9204
= 1588 9161
imp 9206 89
all 9207
= 1588 1971
imp 9209 89
all 9210
imp 9211 89
= 1588 2126
imp 9213 89
all 9214
imp 9215 89
= 1588 542
imp 9217 89
all 9218
imp 9219 89
imp 3161 1777
imp 3140 9221
all 9222
imp 9223 89
imp 9220 9224
imp 9225 89
imp 9226 89
imp 9002 9227
imp 9228 89
= 59 7496
imp 9230 89
all 9231
imp 9232 89
= 59 9054
imp 9234 89
all 9235
imp 9236 89
imp 9237 1791
imp 9233 9238
imp 9229 9239
* 17 720
= 59 9241
imp 9242 89
all 9243
imp 9244 89
imp 9233 9237
imp 9245 9246
imp 3945 9247
all 9248
= 268 720
imp 9250 89
all 9251
imp 9252 89
imp 3695 527
imp 3921 9254
all 9255
imp 9256 89
imp 9253 9257
imp 9258 89
imp 9259 89
imp 7518 9260
imp 9261 89
* 17 896
= 59 9263
imp 9264 89
all 9265
imp 9266 89
imp 9245 1799
imp 9267 9268
imp 9262 9269
all 9270
all 9271
imp 4177 1778
all 9273
imp 9274 89
imp 1773 9275
imp 9276 89
imp 9277 89
imp 7514 9278
imp 9279 89
* 17 903
= 59 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 1800
imp 9280 9286
all 9287
all 9288
all 9289
spec 1806 394 4169
spec 9290 142 9291
spec 9272 127 9292
spec 9249 1 9293
spec 9240 142 9294
mp 3170 9295 4169
spec 9047 1 9048
= 1 8710
refl 1588
law 9299
subst 9298 1588 5 4169 9300
subst 768 1588 9143 9297 9301
subst 2762 5 9143 9302 4169
mp 9216 9296 9303
spec 9210 1 4169
spec 9168 1 9169
mp 8943 9305 9306
intro 9307
mp 9212 9304 9308
spec 1643 1 4169
= 394 208
imp 9311 89
all 9312
spec 213 142 4169
mp 2718 9314 4169
= 761 127
= 9120 8921
* 142 208
= 9123 9318
= 9122 142
imp 9319 9320
spec 9132 127 9133
spec 9321 1 9322
= 9136 1620
* 9122 542
= 9325 1
* 3466 5
* 3507 17
= 9328 1
* 8455 5
* 6747 17
= 9331 1
* 549 8710
* 549 17
* 720 9334
= 9335 1
* 549 1787
* 127 542
* 720 9338
= 9339 1
* 9334 394
* 8859 542
= 9342 9046
refl 9341
law 9344
subst 9343 9334 127 4169 9345
* 394 549
* 17 9347
= 1 9342
= 9342 1
* 7496 394
* 7204 542
= 9352 1
* 549 394
* 17 9354
* 720 542
* 127 9356
= 9357 268
* 1 720
= 3222 9359
spec 66 549 4169
spec 9360 394 9361
refl 9355
law 9363
subst 9358 9354 9347 9362 9364
* 7204 1
* 127 3222
= 9366 9367
* 761 1
* 142 59
= 9369 9370
all 9371
spec 86 17 4169
spec 9372 549 9373
spec 9368 394 9374
subst 9353 9355 9348 9365 9375
spec 9360 17 9361
subst 9343 9334 7496 9377 9345
subst 9350 9351 9348 9376 9378
subst 9349 9341 9348 9379 9345
* 8859 1
* 720 268
= 9381 9382
* 896 5
* 9384 1
* 896 59
= 9385 9386
all 9387
spec 86 549 4169
spec 9388 17 9389
spec 9383 394 9390
subst 9349 9341 9337 9391 9345
subst 9340 9341 9351 9378 9392
subst 9340 9351 9355 9375 9393
subst 9340 9355 9348 9365 9394
subst 9340 9348 9341 9380 9395
subst 9340 9341 2086 9346 9396
= 9335 3222
refl 9333
law 9399
subst 9398 8710 1787 4169 9400
subst 9336 9337 2086 9397 9401
* 542 549
* 5 9403
= 1 9335
* 549 2126
* 720 7496
= 9407 1
* 5 8455
* 17 6747
= 9410 70
spec 9360 542 9361
refl 9409
law 9413
subst 9411 8455 9403 9412 9414
* 2047 542
* 9241 1
* 17 3222
= 9417 9418
spec 9061 549 9062
spec 9419 542 9420
* 9003 542
* 720 17
* 9423 549
= 9424 8598
spec 9360 5 9361
refl 9422
law 9427
subst 9425 9003 2047 9426 9428
= 1 9424
* 9423 1
* 720 70
= 9431 9432
spec 9388 5 9389
spec 9433 542 9434
subst 9430 9422 9406 9435 9428
subst 9408 9422 9416 9429 9436
subst 9408 9416 9409 9421 9437
subst 9408 9409 9404 9415 9438
spec 8599 5 8600
subst 9398 8710 2126 9440 9400
subst 9336 9406 9404 9439 9441
subst 9405 9333 9404 9442 9400
* 9403 5
* 549 720
* 9445 17
= 9446 1
* 542 2047
* 549 9241
= 9449 1
* 2126 549
* 7496 1
* 17 3410
= 9452 9453
spec 9061 542 9062
spec 9454 549 9455
* 8710 549
* 9334 720
= 9458 9359
refl 9457
law 9460
subst 9459 8710 2126 9440 9461
= 1 9458
* 9334 1
* 549 70
= 9464 9465
* 8473 1
* 720 59
= 9467 9468
all 9469
spec 86 542 4169
spec 9470 5 9471
spec 9466 549 9472
subst 9463 9457 9448 9473 9461
subst 9450 9457 9451 9462 9474
subst 9450 9451 9404 9456 9475
* 542 9003
* 549 9423
= 9478 3410
refl 9477
law 9480
subst 9479 9003 2047 9426 9481
* 9445 1
* 549 3222
= 9483 9484
spec 9470 549 9471
spec 9485 5 9486
subst 9447 9477 9448 9482 9487
subst 9447 9448 9404 9476 9488
= 9331 2552
refl 9330
law 9491
subst 9490 8455 9403 9412 9492
subst 9332 9444 9404 9489 9493
subst 9332 9404 9333 9443 9494
subst 9332 9333 2086 9402 9495
= 9328 2552
imp 3148 2675
+ 3507 1
= 9499 6747
imp 9500 89
imp 8980 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 8464 9506
imp 9507 89
imp 9498 9508
imp 9509 89
= 2719 6747
imp 9511 89
all 9512
imp 9513 89
= 3410 7495
imp 9515 89
all 9516
imp 9517 89
imp 3177 206
+ 9003 1
= 9520 7495
imp 9521 89
imp 8148 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 8468 9527
imp 9528 89
imp 9519 9529
imp 9530 89
imp 9531 9511
imp 9518 9532
imp 3726 206
= 7 896
imp 9535 89
all 9536
imp 9537 89
+ 8473 1
= 9539 17
imp 9540 89
imp 9538 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 8472 9546
imp 9547 89
imp 9534 9548
imp 9549 89
imp 9550 3447
imp 8555 9551
all 9552
spec 843 394 4169
spec 9553 8455 9554
spec 9533 142 9555
= 3410 9384
imp 9557 89
all 9558
imp 9559 89
imp 4188 9560
= 3222 69
imp 9562 89
all 9563
imp 9564 89
imp 8555 9565
all 9566
spec 279 394 4169
spec 9567 549 9568
spec 9561 542 9569
mp 3932 4169 4169
intro 9571
intro 9572
mp 3944 4169 9573
intro 9574
dne 9575
mp 3932 9570 9576
mp 9514 9556 9577
mp 9510 9578 4169
refl 9327
law 9580
subst 9497 3466 8455 9579 9581
subst 9329 9330 2086 9496 9582
* 142 394
* 5 9584
= 1 9328
* 9584 5
* 8595 17
= 9588 1
* 142 1971
* 394 9054
= 9591 1
* 9161 394
spec 9176 394 9177
* 761 394
= 9325 9046
refl 9595
law 9597
subst 9596 761 9161 9181 9598
= 1 9325
* 394 70
= 9136 9601
* 8710 1
* 542 59
= 9603 9604
all 9605
spec 86 142 4169
spec 9606 5 9607
spec 9602 394 9608
subst 9600 9595 9590 9609 9598
subst 9592 9595 9593 9599 9610
subst 9592 9593 9585 9594 9611
* 142 1586
* 394 8919
= 9614 1588
refl 9613
law 9616
subst 9615 1586 1971 9067 9617
* 8595 1
* 394 2719
= 9619 9620
spec 9606 394 9607
spec 9621 5 9622
subst 9589 9613 9590 9618 9623
subst 9589 9590 9585 9612 9624
spec 9047 142 9048
subst 9497 3466 9584 9626 9581
subst 9329 9587 9585 9625 9627
subst 9586 9327 9585 9628 9581
subst 9326 9593 9585 9594 9599
subst 9326 9585 9327 9629 9630
subst 9326 9327 2086 9583 9631
subst 9324 394 208 4169 9632
mp 9317 9323 9633
mp 9316 4169 9634
intro 9635
gen 9636
mp 9313 9315 9637
intro 9638
dne 9639
mp 269 9310 9640
intro 9641
mp 1645 4169 9642
intro 9643
gen 9644
mp 9208 9309 9645
intro 9646
dne 9647
mp 272 4169 9648
intro 9649
gen 9650
mp 2460 4169 9651
intro 9652
dne 9653
intro 9654
intro 9655
gen 9656
mp 3631 9205 9657
intro 9658
mp 3634 9111 9659
intro 9660
mp 3637 4169 9661
intro 9662
= 3654 751
imp 9664 89
imp 3652 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 3648 9670
imp 9671 89
imp 3644 9672
imp 9673 89
= 3654 3466
imp 9675 89
imp 3652 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 3648 9681
imp 9682 89
imp 3644 9683
imp 9684 89
imp 9685 206
spec 3667 378 4169
spec 9686 1 9687
imp 206 781
+ 1069 1
= 9690 3466
imp 9691 89
imp 409 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 259 9697
imp 9698 89
imp 9689 9699
imp 9700 89
subst 9701 5 0 4169 4169
mp 9674 9688 9702
subst 1205 1 0 9703 7623
= 268 0
imp 9705 89
all 9706
imp 9707 89
imp 2602 1337
imp 2461 9709
all 9710
imp 9711 89
imp 9708 9712
imp 9713 89
= 1620 0
imp 9715 89
all 9716
imp 9717 89
spec 102 127 4169
mp 9718 4169 9719
spec 102 17 4169
mp 9708 4169 9721
imp 3153 8748
imp 944 2461
imp 2564 9724
all 9725
spec 1158 17 4169
spec 9726 142 9727
spec 9723 1 9728
mp 1769 9729 8730
mp 2461 9730 4169
subst 298 17 0 4169 9731
intro 9732
intro 9733
gen 9734
mp 9711 9722 9735
intro 9736
mp 9714 9720 9737
intro 9738
subst 8743 0 1 9704 9739
mp 3637 4169 9740
intro 9741
mp 1340 9663 9742
intro 9743
dne 9744
intro 9745
intro 9746
gen 9747
gen 9748
gen 9749
gen 9750
mp 3685 8897 9751
intro 9752
mp 3644 4169 4169
intro 9754
intro 9755
mp 3664 4169 9756
intro 9757
dne 9758
mp 2638 9759 6526
intro 9760
gen 9761
gen 9762
mp 3668 9753 9763
intro 9764
= 163 17
= 161 1
= 161 1620
= 762 127
imp 9769 89
imp 760 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 389 9775
imp 9776 89
imp 8669 9777
imp 9778 89
= 162 127
imp 9780 89
imp 760 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 389 9786
imp 9787 89
imp 2990 9788
imp 9789 89
+ 2326 1
= 9791 142
imp 9792 89
imp 8691 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 8687 9798
imp 9799 89
imp 3054 9800
imp 9801 89
= 8692 142
imp 9803 89
imp 8691 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 8687 9809
imp 9810 89
imp 8683 9811
imp 9812 89
imp 9813 768
imp 9802 9814
+ 8919 1
= 9816 394
imp 9817 89
imp 8980 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 8464 9823
imp 9824 89
imp 4101 9825
imp 9826 89
= 8981 394
imp 9828 89
imp 8980 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 8464 9834
imp 9835 89
imp 8976 9836
imp 9837 89
imp 9838 119
imp 9827 9839
all 9840
= 787 542
imp 9842 89
imp 786 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 523 9848
imp 9849 89
imp 782 9850
imp 9851 89
= 800 542
imp 9853 89
imp 786 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 523 9859
imp 9860 89
imp 799 9861
imp 9862 89
imp 9863 119
imp 9852 9864
all 9865
all 9866
spec 816 17 4169
spec 9867 127 9868
spec 9841 5 9869
spec 9815 1 9870
mp 9790 9871 4169
+ 268 0
= 9873 17
imp 9874 89
imp 389 9875
imp 9876 89
+ 9122 1
= 9878 142
imp 9879 89
imp 8691 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 8687 9885
imp 9886 89
imp 2737 9887
imp 9888 89
imp 9772 9889
imp 9806 9827
all 9891
= 818 394
imp 9893 89
imp 453 9894
imp 9895 89
imp 9896 9852
all 9897
all 9898
spec 826 17 4169
spec 9899 127 9900
spec 9892 1 9901
spec 9890 0 9902
= 0 127
imp 9904 89
= 2 142
imp 9906 89
all 9907
imp 9908 89
spec 6520 127 6521
spec 112 127 4169
mp 9909 9910 9911
subst 206 0 127 4169 6526
mp 1713 4169 9913
intro 9914
mp 9905 9912 9915
mp 389 4169 9916
+ 761 0
= 9918 1
= 1 761
spec 8943 1 8944
refl 268
law 9922
subst 9920 268 2246 9921 9923
+ 2246 0
add0 2246
law 9926
+ 1 0
= 9918 9928
refl 9873
law 9930
subst 9929 268 2246 9921 9931
subst 9919 9925 2246 9927 9932
subst 9919 2246 268 9924 9933
subst 9919 268 17 4169 9934
mp 9874 9917 9935
intro 9936
mp 9877 9903 9937
mp 9779 9872 9938
refl 163
law 9940
subst 9768 5 1 9939 9941
subst 9767 268 17 4169 9942
mp 9766 4169 9943
intro 9944
* 0 17
= 9946 1
= 3653 1
= 3653 64
refl 127
law 9950
subst 4367 127 0 4169 9951
refl 48
law 9953
subst 9949 0 127 9952 9954
subst 9948 268 17 4169 9955
= 1 3653
spec 49 1 4169
subst 9957 48 0 9958 9954
spec 49 5 4169
subst 9947 0 48 9959 9960
subst 9947 48 17 9956 9961
= 161 2552
subst 9963 127 0 4169 9941
subst 9767 3653 17 9962 9964
mp 9766 4169 9965
intro 9966
mp 2560 9945 9967
intro 9968
dne 9969
mp 9766 4169 9970
intro 9971
gen 9972
mp 271 4169 9973
intro 9974
dne 9975
intro 9976
intro 9977
gen 9978
gen 9979
gen 9980
mp 844 9765 9981
intro 9982
mp 795 4169 4169
intro 9984
intro 9985
mp 797 4169 9986
intro 9987
dne 9988
mp 523 9989 6530
= 162 394
imp 9991 89
imp 760 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 389 9997
imp 9998 89
imp 2990 9999
mp 9998 4169 4169
intro 10001
intro 10002
mp 10000 4169 10003
intro 10004
dne 10005
mp 389 10006 9916
= 127 17
imp 10008 202
+ 751 5
= 10010 394
imp 10011 89
imp 541 10012
imp 10013 89
+ 3466 17
= 10015 542
imp 10016 89
imp 895 10017
imp 10018 89
= 9791 542
imp 10020 89
imp 8691 10021
imp 10022 89
= 142 127
imp 10024 769
imp 10025 89
imp 10023 10026
imp 10019 10027
= 592 549
imp 10029 89
all 10030
imp 10031 89
+ 3507 127
= 10033 549
imp 10034 89
imp 10032 10035
imp 10036 89
= 8981 549
imp 10038 89
imp 8980 10039
imp 10040 89
= 394 5
= 127 1
imp 10043 89
imp 10042 10044
imp 10045 89
imp 10041 10046
imp 10037 10047
all 10048
= 695 720
imp 10050 89
all 10051
imp 10052 89
+ 8455 17
= 10054 720
imp 10055 89
imp 10053 10056
imp 10057 89
= 9520 720
imp 10059 89
imp 8148 10060
imp 10061 89
imp 6769 769
imp 10063 89
imp 10062 10064
imp 10058 10065
all 10066
all 10067
= 695 896
imp 10069 89
all 10070
imp 10071 89
+ 8859 17
= 10073 896
imp 10074 89
imp 10072 10075
imp 10076 89
= 9539 896
imp 10078 89
imp 9538 10079
imp 10080 89
imp 10081 771
imp 10077 10082
all 10083
all 10084
all 10085
= 752 903
imp 10087 89
imp 750 10088
imp 10089 89
= 762 903
imp 10091 89
imp 760 10092
imp 10093 89
imp 10094 771
imp 10090 10095
all 10096
all 10097
all 10098
all 10099
spec 778 394 4169
spec 10100 142 10101
spec 10086 127 10102
spec 10068 5 10103
spec 10049 17 10104
spec 10028 1 10105
mp 10014 10106 4169
mp 9994 10107 4169
mp 10008 4169 4169
intro 10109
intro 10110
mp 10009 10108 10111
intro 10112
dne 10113
intro 10114
mp 9991 4169 4169
intro 10116
intro 10117
mp 9993 4169 10118
intro 10119
dne 10120
mp 9991 10115 10121
intro 10122
mp 760 4169 4169
intro 10124
intro 10125
mp 9993 4169 10126
intro 10127
dne 10128
mp 760 10123 10129
intro 10130
mp 9994 10131 4169
mp 10008 4169 10132
intro 10133
gen 10134
mp 9996 10007 10135
intro 10136
dne 10137
intro 10138
mp 788 4169 4169
intro 10140
intro 10141
mp 790 4169 10142
intro 10143
dne 10144
mp 788 10139 10145
intro 10146
mp 786 4169 4169
intro 10148
intro 10149
mp 790 4169 10150
intro 10151
dne 10152
mp 786 10147 10153
intro 10154
mp 791 10155 4169
mp 37 4169 10156
intro 10157
gen 10158
mp 793 9990 10159
intro 10160
dne 10161
mp 119 4169 10162
intro 10163
mp 799 4169 4169
intro 10165
intro 10166
mp 810 4169 10167
intro 10168
dne 10169
mp 780 10170 4169
subst 1205 1 0 10171 7623
mp 782 4169 4169
intro 10173
intro 10174
mp 797 4169 10175
intro 10176
dne 10177
mp 780 10178 4169
subst 768 0 1 10172 10179
mp 119 4169 10180
intro 10181
mp 1760 10164 10182
intro 10183
dne 10184
intro 10185
intro 10186
gen 10187
gen 10188
gen 10189
gen 10190
mp 817 9983 10191
intro 10192
imp 446 768
imp 1154 10194
spec 1466 5 4169
spec 10195 1 10196
mp 3338 4169 4169
intro 10198
intro 10199
mp 3340 4169 10200
intro 10201
dne 10202
mp 3335 4169 4169
intro 10204
intro 10205
mp 3337 10203 10206
intro 10207
dne 10208
spec 3334 1 10209
mp 2602 4169 4169
intro 10211
intro 10212
mp 3636 4169 10213
intro 10214
dne 10215
mp 2602 10210 10216
mp 3634 4169 4169
intro 10218
intro 10219
mp 3636 4169 10220
intro 10221
dne 10222
mp 3633 10223 6466
intro 10224
dne 10225
mp 1154 10217 10226
mp 944 10197 10227
mp 3631 4169 4169
intro 10229
intro 10230
mp 3633 10223 10231
intro 10232
dne 10233
spec 3630 5 10234
mp 3332 4169 4169
intro 10236
intro 10237
mp 3340 4169 10238
intro 10239
dne 10240
mp 3332 10235 10241
mp 272 4169 4169
intro 10243
intro 10244
mp 3337 10203 10245
intro 10246
dne 10247
mp 272 10242 10248
mp 298 10228 10249
intro 10250
intro 10251
gen 10252
gen 10253
gen 10254
gen 10255
mp 3643 10193 10256
intro 10257
imp 294 768
imp 136 10259
spec 229 5 4169
spec 10260 1 10261
imp 207 136
imp 1154 10263
spec 1347 5 4169
spec 10264 1 10265
mp 944 10266 4169
mp 207 10267 4169
mp 123 10262 10268
spec 1347 1 4169
spec 1346 5 10270
mp 298 10271 4169
mp 1340 10272 4169
mp 219 10269 10273
mp 119 4169 10274
intro 10275
subst 1399 5 0 4169 8156
subst 119 0 5 10277 4169
intro 10278
= 48 17
imp 10280 89
all 10281
imp 10282 89
spec 1338 5 4169
subst 446 1 0 4169 4169
mp 10283 10284 10285
mp 781 10279 10286
subst 1205 1 5 10287 7623
mp 119 4169 10288
intro 10289
mp 207 10276 10290
intro 10291
dne 10292
mp 119 4169 10293
intro 10294
subst 1205 1 0 4169 7623
subst 768 0 1 10296 4169
intro 10297
spec 1338 1 4169
subst 298 5 0 4169 4169
mp 1337 10299 10300
mp 206 10298 10301
mp 119 4169 10302
intro 10303
mp 1340 10295 10304
intro 10305
dne 10306
intro 10307
intro 10308
gen 10309
gen 10310
mp 1467 10258 10311
intro 10312
all 829
imp 10314 89
= 128 163
imp 10316 89
all 10317
imp 10318 89
= 143 161
imp 10320 89
all 10321
imp 10322 89
= 162 5
imp 10324 89
all 10325
imp 10326 89
imp 10327 665
imp 10323 10328
imp 123 5381
imp 6239 10330
all 10331
spec 140 17 4169
spec 10332 70 10333
spec 10329 5 10334
= 143 761
imp 10336 89
all 10337
imp 10338 89
imp 259 10339
spec 289 17 4169
spec 10340 1 10341
spec 6520 1 6521
spec 112 1 4169
mp 112 10343 10344
subst 206 0 1 4169 6526
mp 206 4169 10346
intro 10347
mp 6501 10345 10348
mp 259 10342 10349
mp 10319 10335 10350
= 163 1
imp 10352 10327
spec 125 70 4169
spec 10353 5 10354
mp 839 10355 4169
mp 10315 10351 10356
intro 10357
* 17 0
mul0 17
law 10360
= 163 268
refl 70
law 10363
subst 10362 1 0 4169 10364
subst 10352 10359 0 10361 10365
= 1 163
subst 10367 70 5 4169 10364
subst 768 70 0 10366 10368
mp 781 4169 10369
intro 10370
mp 207 10358 10371
mp 132 4169 10372
intro 10373
gen 10374
mp 943 4169 10375
intro 10376
dne 10377
intro 10378
intro 10379
gen 10380
gen 10381
mp 1348 10313 10382
intro 10383
= 127 18
= 142 3463
imp 3724 3148
= 8455 0
imp 10388 3148
imp 4213 3748
all 10390
all 10391
imp 10392 4250
imp 10393 89
imp 10394 89
imp 1966 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
= 64 6747
imp 10404 89
imp 10403 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10388 89
imp 10411 3797
imp 3790 10412
imp 10413 89
imp 10410 10414
imp 10415 89
imp 10416 89
imp 10389 10417
imp 10418 89
imp 10419 89
imp 10387 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
= 6747 0
imp 10426 781
= 64 7495
imp 10428 89
imp 4115 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10426 89
imp 10435 4015
imp 4008 10436
imp 10437 89
imp 10434 10438
imp 10439 89
imp 10440 89
imp 10427 10441
imp 10442 89
imp 10443 89
imp 4100 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
+ 142 127
= 1 10450
imp 10449 10451
imp 3175 3464
imp 8453 3464
imp 3473 3195
all 10455
all 10456
imp 10457 3494
imp 10458 89
imp 10459 89
imp 1966 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
= 3506 8455
imp 10469 89
imp 10468 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 8453 89
imp 9565 89
imp 10476 10477
imp 3220 10478
imp 10479 89
imp 10475 10480
imp 10481 89
imp 10482 89
imp 10454 10483
imp 10484 89
imp 10485 89
imp 10453 10486
imp 10487 89
= 10450 0
imp 3724 10489
imp 10388 10489
+ 903 896
= 184 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 3748
all 10497
all 10498
+ 720 549
s 10500
* 10501 5
s 10502
= 695 10503
imp 10504 89
all 10505
imp 10506 89
* 1 10503
+ 10508 127
= 17 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 10507 10514
imp 10515 89
imp 10516 89
imp 10499 10517
imp 10518 89
imp 10519 89
imp 1966 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 10405
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 10414
imp 10534 89
imp 10535 89
imp 10491 10536
imp 10537 89
imp 10538 89
imp 10490 10539
imp 10540 89
= 7495 0
imp 10542 781
= 64 6697
imp 10544 89
imp 4343 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10542 89
imp 10551 4279
imp 4272 10552
imp 10553 89
imp 10550 10554
imp 10555 89
imp 10556 89
imp 10543 10557
imp 10558 89
imp 10559 89
imp 4328 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
= 1 6759
imp 10565 10566
all 10567
imp 10541 10568
imp 6722 1399
all 10570
imp 10446 10571
all 10572
imp 7680 1399
all 10574
imp 6667 10575
all 10576
all 10577
spec 3357 549 4169
spec 10578 3507 10579
spec 10573 3463 10580
spec 10569 59 10581
= 2552 549
imp 10583 89
imp 3209 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 8555 89
imp 3221 10590
imp 3220 10591
imp 10592 89
imp 10589 10593
imp 10594 89
imp 10595 89
imp 3178 10596
imp 10597 89
imp 10598 89
imp 3176 10599
imp 10600 89
= 2246 720
imp 10602 89
imp 3779 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
= 3792 127
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 3791 10613
imp 3790 10614
imp 10615 89
imp 10608 10616
imp 10617 89
imp 10618 89
imp 3727 10619
imp 10620 89
imp 10621 89
imp 3725 10622
imp 10623 89
* 1 163
= 10625 6747
imp 10626 89
imp 10528 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
= 3792 163
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10411 10637
imp 3790 10638
imp 10639 89
imp 10632 10640
imp 10641 89
imp 10642 89
imp 10491 10643
imp 10644 89
imp 10645 89
imp 10490 10646
imp 10647 89
imp 3842 10648
imp 10624 10649
imp 3221 10650
imp 3791 10651
imp 3928 10652
imp 3963 3148
imp 4213 3983
all 10655
all 10656
imp 10657 4250
imp 10658 89
imp 10659 89
imp 1966 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
= 2552 896
imp 10669 89
imp 10668 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 8572 89
imp 4009 10676
imp 4008 10677
imp 10678 89
imp 10675 10679
imp 10680 89
imp 10681 89
imp 7168 10682
imp 10683 89
imp 10684 89
imp 10654 10685
imp 10686 89
imp 3997 3781
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 4053
imp 10693 89
imp 10694 89
imp 3727 10695
imp 10696 89
imp 10697 89
imp 3964 10698
imp 10699 89
= 6759 0
imp 3963 10701
imp 10426 10701
+ 949 903
= 184 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 3983
all 10709
all 10710
s 3469
* 10712 5
s 10713
= 695 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 127
= 17 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
imp 10727 89
imp 10711 10728
imp 10729 89
imp 10730 89
imp 1966 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
= 3506 7495
imp 10740 89
imp 10739 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
= 4010 69
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10435 10751
imp 4008 10752
imp 10753 89
imp 10746 10754
imp 10755 89
imp 10756 89
imp 10703 10757
imp 10758 89
imp 10759 89
imp 10702 10760
imp 10761 89
imp 10700 10762
imp 10687 10763
imp 3791 10764
imp 4009 10765
imp 4184 10766
all 10767
imp 4206 3177
imp 4416 4230
all 10770
all 10771
imp 10772 4453
imp 10773 89
imp 10774 89
imp 1966 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
= 2552 903
imp 10784 89
imp 10783 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
= 4274 17
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 4273 10795
imp 4272 10796
imp 10797 89
imp 10790 10798
imp 10799 89
imp 10800 89
imp 6783 10801
imp 10802 89
imp 10803 89
imp 10769 10804
imp 10805 89
imp 5358 3999
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 4316
imp 10812 89
imp 10813 89
imp 5560 10814
imp 10815 89
imp 10816 89
imp 5344 10817
imp 10818 89
+ 542 17
= 10820 0
imp 4206 10821
imp 10542 10821
+ 956 720
= 184 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 4230
all 10829
all 10830
+ 903 542
s 10832
* 10833 5
s 10834
= 695 10835
imp 10836 89
all 10837
imp 10838 89
* 1 10835
+ 10840 127
= 17 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10839 10846
imp 10847 89
imp 10848 89
imp 10831 10849
imp 10850 89
imp 10851 89
imp 1966 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
= 3506 6697
imp 10861 89
imp 10860 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
= 4274 69
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10551 10872
imp 4272 10873
imp 10874 89
imp 10867 10875
imp 10876 89
imp 10877 89
imp 10823 10878
imp 10879 89
imp 10880 89
imp 10822 10881
imp 10882 89
imp 10819 10883
imp 10806 10884
imp 4009 10885
imp 4273 10886
imp 4387 10887
all 10888
all 10889
imp 4409 1713
imp 2466 4433
all 10892
all 10893
imp 10894 2486
imp 10895 89
imp 10896 89
imp 1966 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
= 2552 949
imp 10906 89
imp 10905 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
= 4477 17
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 4476 10917
imp 4475 10918
imp 10919 89
imp 10912 10920
imp 10921 89
imp 10922 89
imp 5543 10923
imp 10924 89
imp 10925 89
imp 10891 10926
imp 10927 89
imp 4409 3464
imp 6698 3464
imp 3473 4433
all 10931
all 10932
imp 10933 3494
imp 10934 89
imp 10935 89
imp 1966 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
= 3506 6700
imp 10945 89
imp 10944 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
= 4477 69
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 6708 10956
imp 4475 10957
imp 10958 89
imp 10951 10959
imp 10960 89
imp 10961 89
imp 10930 10962
imp 10963 89
imp 10964 89
imp 10929 10965
imp 10966 89
imp 4528 10967
imp 10928 10968
imp 4273 10969
imp 4476 10970
imp 4591 10971
all 10972
all 10973
all 10974
= 2552 956
imp 10976 89
imp 4647 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
= 4660 17
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 4659 10987
imp 4658 10988
imp 10989 89
imp 10982 10990
imp 10991 89
imp 10992 89
imp 4616 10993
imp 10994 89
imp 10995 89
imp 4614 10996
imp 10997 89
imp 4695 2753
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 7262
imp 11004 89
imp 11005 89
imp 3054 11006
imp 11007 89
imp 11008 89
imp 4680 11009
imp 11010 89
imp 4613 3464
* 949 142
= 11013 0
imp 11014 3464
imp 3473 4633
all 11016
all 11017
imp 11018 3494
imp 11019 89
imp 11020 89
imp 1966 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
* 956 394
= 3506 11030
imp 11031 89
imp 11029 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11014 89
= 4660 69
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11038 11043
imp 4658 11044
imp 11045 89
imp 11037 11046
imp 11047 89
imp 11048 89
imp 11015 11049
imp 11050 89
imp 11051 89
imp 11012 11052
imp 11053 89
imp 11011 11054
imp 10998 11055
imp 2718 11056
imp 4659 11057
imp 4770 11058
all 11059
all 11060
all 11061
all 11062
imp 4826 3404
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
= 4839 17
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 3149 11073
imp 4837 11074
imp 11075 89
imp 11068 11076
imp 11077 89
imp 11078 89
imp 3372 11079
imp 11080 89
imp 11081 89
imp 4793 11082
imp 11083 89
imp 4792 3464
imp 3473 4812
all 11086
all 11087
imp 11088 3494
imp 11089 89
imp 11090 89
imp 1966 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 3509
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
= 4839 69
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 3515 11109
imp 4837 11110
imp 11111 89
imp 11104 11112
imp 11113 89
imp 11114 89
imp 3468 11115
imp 11116 89
imp 11117 89
imp 11085 11118
imp 11119 89
imp 6096 11120
imp 11084 11121
imp 2718 11122
imp 3149 11123
imp 4949 11124
all 11125
all 11126
all 11127
all 11128
all 11129
spec 3542 549 4169
spec 11130 542 11131
spec 11063 394 11132
spec 10975 127 11133
spec 10890 17 11134
spec 10768 5 11135
spec 10653 1 11136
mp 3702 11137 4169
mp 3221 11138 4169
mp 3149 11139 4169
mp 10601 11140 4169
mp 3275 11141 4169
mp 10488 10582 11142
spec 10452 142 11143
mp 10425 11144 4169
mp 10386 4169 11145
intro 11146
gen 11147
mp 3277 4169 11148
intro 11149
dne 11150
mp 10385 4169 11151
intro 11152
gen 11153
mp 3583 4169 11154
intro 11155
dne 11156
intro 11157
intro 11158
intro 11159
gen 11160
gen 11161
gen 11162
intro 11163
intro 11164
intro 11165
gen 11166
gen 11167
gen 11168
mp 3628 10384 11169
intro 11170
imp 3175 10489
imp 8453 10489
imp 10496 3195
all 11174
all 11175
imp 11176 10517
imp 11177 89
imp 11178 89
imp 1966 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
* 1 378
= 11188 8455
imp 11189 89
imp 11187 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
= 3222 378
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 10476 11200
imp 3220 11201
imp 11202 89
imp 11195 11203
imp 11204 89
imp 11205 89
imp 11173 11206
imp 11207 89
imp 11208 89
imp 11172 11209
imp 11210 89
imp 3209 3404
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 3149 10590
imp 3220 11217
imp 11218 89
imp 11216 11219
imp 11220 89
imp 11221 89
imp 3372 11222
imp 11223 89
imp 11224 89
imp 3176 11225
imp 11226 89
imp 3724 10701
imp 10388 10701
imp 10708 3748
all 11230
all 11231
imp 11232 10728
imp 11233 89
imp 11234 89
imp 1966 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
* 1 751
= 11244 6747
imp 11245 89
imp 11243 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
= 3792 751
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 10411 11256
imp 3790 11257
imp 11258 89
imp 11251 11259
imp 11260 89
imp 11261 89
imp 11229 11262
imp 11263 89
imp 11264 89
imp 11228 11265
imp 11266 89
= 846 51
imp 11268 89
all 11269
imp 11270 89
spec 196 51 4169
= 3959 5
imp 11273 89
all 11274
imp 11275 89
imp 11276 1120
imp 4008 11277
imp 123 1120
imp 1221 11279
all 11280
spec 140 845 4169
spec 11281 720 11282
spec 11278 51 11283
mp 3790 4169 4169
intro 11285
intro 11286
mp 3927 4169 11287
intro 11288
dne 11289
mp 3790 11284 11290
mp 3724 11291 4169
mp 11271 11272 11292
intro 11293
dne 11294
intro 11295
mp 11228 4169 11296
= 0 8455
= 246 6747
imp 11299 89
all 11300
imp 11301 89
spec 6502 8455 6503
= 246 896
imp 11304 89
all 11305
imp 11306 89
= 246 9384
imp 11308 89
all 11309
imp 11310 89
imp 259 11311
imp 11307 11312
spec 266 549 4169
spec 11313 542 11314
= 0 549
imp 11316 89
= 2 720
imp 11318 89
all 11319
imp 11320 89
spec 6520 549 6521
spec 112 549 4169
mp 11321 11322 11323
subst 206 0 549 4169 6526
mp 3726 4169 11325
intro 11326
mp 11317 11324 11327
mp 8472 11315 11328
mp 8468 11329 8494
mp 11302 11303 11330
= 1 6747
refl 8455
law 11333
subst 11332 8455 0 4169 11334
mp 11298 11331 11335
intro 11336
mp 10388 11337 4169
intro 11338
dne 11339
intro 11340
mp 11229 4169 11341
s 751
+ 11343 1
= 11344 10503
imp 11345 89
all 11346
imp 11347 89
+ 10508 751
= 17 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
imp 11356 89
imp 11176 11357
imp 11358 89
imp 11359 89
imp 1966 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
* 59 378
= 11369 8455
imp 11370 89
imp 11368 11371
imp 11372 89
spec 11249 59 4169
= 2328 10714
imp 11375 89
all 11376
imp 11377 89
+ 10719 2326
= 17 11379
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 11378 11384
imp 11385 89
imp 11386 89
imp 11232 11387
imp 11388 89
imp 11389 89
imp 1966 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 3779 11398
imp 713 3983
all 11400
all 11401
imp 11402 2066
imp 11403 89
imp 11404 89
imp 1966 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
+ 956 542
= 184 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 3983
all 11419
all 11420
s 9127
+ 11422 1
+ 903 142
s 11424
* 11425 5
s 11426
= 11423 11427
imp 11428 89
all 11429
imp 11430 89
* 1 11427
+ 11432 9127
= 17 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11431 11438
imp 11439 89
imp 11440 89
imp 11421 11441
imp 11442 89
imp 11443 89
imp 1966 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11413 11452
all 11453
imp 3731 3195
all 11455
all 11456
= 592 3754
imp 11458 89
all 11459
imp 11460 89
+ 3759 142
= 17 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11461 11467
imp 11468 89
imp 11469 89
imp 11457 11470
imp 11471 89
imp 11472 89
imp 1966 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 713 4230
all 11482
all 11483
imp 11484 2066
imp 11485 89
imp 11486 89
imp 1966 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
+ 3179 542
= 184 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 4230
all 11501
all 11502
+ 949 142
s 11504
* 11505 5
s 11506
= 2328 11507
imp 11508 89
all 11509
imp 11510 89
* 1 11507
+ 11512 2326
= 17 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11511 11518
imp 11519 89
imp 11520 89
imp 11503 11521
imp 11522 89
imp 11523 89
imp 1966 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11495 11532
all 11533
all 11534
imp 10403 11535
imp 713 4433
all 11537
all 11538
imp 11539 2066
imp 11540 89
imp 11541 89
imp 1966 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 2322 4433
all 11551
all 11552
imp 11553 2346
imp 11554 89
imp 11555 89
imp 1966 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11550 11564
all 11565
all 11566
imp 11413 11567
all 11568
spec 2363 720 4169
spec 11569 394 11570
spec 11536 5 11571
mp 11481 11572 4169
spec 11454 142 11573
spec 11399 1 11574
mp 3209 11575 4169
mp 11368 4169 11576
* 69 751
= 11578 1
* 9038 2552
* 945 9038
= 11581 1
* 549 2552
* 720 9038
= 11584 3222
refl 11583
law 11586
subst 11585 2552 542 4169 11587
* 1 9038
= 11581 11589
refl 11580
law 11591
subst 11590 9038 549 4169 11592
subst 11582 11583 8455 11588 11593
* 5 929
* 1 11595
= 1 11581
* 1 929
* 5 11598
* 17 9150
= 11600 1
* 64 929
* 1069 1
* 5 70
= 11603 11604
spec 86 1 4169
spec 85 5 11606
spec 11605 929 11607
* 59 929
* 69 9149
* 1 9149
= 11610 11611
= 70 2552
spec 66 5 4169
spec 11613 1 11614
refl 11609
law 11616
subst 11612 59 64 11615 11617
= 1 11610
spec 9061 1 9062
spec 84 929 11620
subst 11619 11609 11599 11621 11617
subst 11601 11609 11602 11618 11622
subst 11601 11602 11596 11608 11623
* 127 2552
* 5 11625
* 142 9038
* 17 11627
= 11628 70
= 11627 1
= 9165 59
refl 11188
law 11632
subst 11631 378 929 8945 11633
* 2246 17
* 9161 1
* 5 1620
= 11636 11637
spec 85 127 11606
spec 11638 17 11639
* 268 17
= 9182 2246
refl 11641
law 11643
subst 11642 268 2246 9921 11644
= 1 9182
* 1586 1
* 394 59
= 11647 11648
all 11649
spec 86 127 4169
spec 11650 1 11651
spec 9371 17 11652
subst 11646 11641 11625 11653 11644
subst 11630 11641 11635 11645 11654
subst 11630 11635 11188 11640 11655
subst 11630 11188 11598 11634 11656
refl 11626
law 11658
subst 11629 11625 11598 11657 11659
spec 9155 2552 9156
subst 11582 11626 11599 11660 11661
subst 11582 11599 11596 11624 11662
subst 11597 11580 11596 11663 11592
* 64 378
* 1069 751
= 11666 11603
refl 11665
law 11668
subst 11667 378 929 8945 11669
= 11578 11244
refl 11369
law 11672
subst 11671 59 64 11615 11673
subst 11579 11665 11602 11670 11674
subst 11579 11602 11596 11608 11675
subst 11579 11596 11580 11664 11676
subst 11579 11580 8455 11594 11677
mp 11370 11577 11678
intro 11679
mp 11373 11374 11680
intro 11681
mp 11251 4169 11682
= 3792 142
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
= 4010 394
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
= 4010 1586
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 4015 11698
imp 11693 11699
imp 4184 11700
imp 4279 10872
imp 10795 11702
imp 4387 11703
all 11704
spec 3364 720 4169
spec 11705 127 11706
spec 11701 17 11707
mp 3928 11708 4169
imp 3726 3148
= 8942 720
imp 11711 89
imp 10403 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 3791 11688
imp 3790 11718
imp 11719 89
imp 11717 11720
imp 11721 89
imp 11722 89
imp 11710 11723
imp 11724 89
imp 11725 89
imp 10387 11726
imp 11727 89
imp 3963 3177
imp 3965 3177
imp 4416 3983
all 11731
all 11732
imp 11733 4453
imp 11734 89
imp 11735 89
imp 1966 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 3999
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 4018
imp 11750 89
imp 11751 89
imp 11730 11752
imp 11753 89
imp 11754 89
imp 11729 11755
imp 11756 89
imp 11757 4017
imp 4343 4263
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 4282
imp 11764 89
imp 11765 89
imp 4716 11766
imp 11767 89
imp 11768 89
imp 4328 11769
imp 11770 89
imp 11771 4281
all 11772
imp 6688 6679
all 11774
all 11775
spec 2624 720 4169
spec 11776 549 11777
spec 11773 394 11778
spec 11758 127 11779
mp 11728 11780 4169
mp 3790 11781 11290
mp 3791 11782 4169
mp 11688 11709 11783
imp 3177 2675
= 2246 549
imp 11786 89
imp 3779 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 3221 10613
imp 3790 11793
imp 11794 89
imp 11792 11795
imp 11796 89
imp 11797 89
imp 11785 11798
imp 11799 89
imp 11800 89
imp 3725 11801
imp 11802 89
imp 10668 3781
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 4053
imp 11809 89
imp 11810 89
imp 11710 11811
imp 11812 89
imp 11813 89
imp 10654 11814
imp 11815 89
imp 11816 4052
imp 4343 3999
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 4316
imp 11823 89
imp 11824 89
imp 4533 11825
imp 11826 89
imp 11827 89
imp 4328 11828
imp 11829 89
imp 11830 4315
all 11831
spec 11776 542 11777
spec 11832 142 11833
spec 11817 17 11834
mp 11803 11835 4169
mp 3790 11836 11290
mp 3221 11837 4169
mp 10613 11784 11838
intro 11839
intro 11840
mp 11258 11683 11841
intro 11842
mp 11261 11342 11843
intro 11844
mp 11264 11297 11845
intro 11846
intro 11847
mp 3403 4169 4169
intro 11849
intro 11850
mp 11212 4169 11851
intro 11852
dne 11853
mp 3403 11848 11854
intro 11855
mp 3209 4169 4169
intro 11857
intro 11858
mp 11212 4169 11859
intro 11860
dne 11861
mp 3209 11856 11862
intro 11863
mp 11213 11864 4169
mp 11267 4169 11865
intro 11866
gen 11867
mp 11215 4169 11868
intro 11869
dne 11870
intro 11871
mp 11218 4169 4169
intro 11873
intro 11874
mp 11220 4169 11875
intro 11876
dne 11877
mp 11218 11872 11878
intro 11879
mp 11216 4169 4169
intro 11881
intro 11882
mp 11220 4169 11883
intro 11884
dne 11885
mp 11216 11880 11886
intro 11887
mp 11221 4169 4169
intro 11889
intro 11890
mp 11223 4169 11891
intro 11892
dne 11893
mp 11221 11888 11894
intro 11895
mp 3372 4169 4169
intro 11897
intro 11898
mp 11223 4169 11899
intro 11900
dne 11901
mp 3372 11896 11902
intro 11903
mp 11224 4169 4169
intro 11905
intro 11906
mp 11226 4169 11907
intro 11908
dne 11909
mp 11224 11904 11910
intro 11911
mp 3176 4169 4169
intro 11913
intro 11914
mp 11226 4169 11915
intro 11916
dne 11917
mp 3176 11912 11918
intro 11919
mp 11227 11920 4169
intro 11921
mp 3405 4169 11851
intro 11923
dne 11924
mp 3403 11922 11925
intro 11926
mp 3402 4169 4169
intro 11928
intro 11929
mp 3405 4169 11930
intro 11931
dne 11932
mp 3402 11927 11933
intro 11934
mp 3406 11935 4169
mp 11211 4169 11936
intro 11937
gen 11938
mp 3408 4169 11939
intro 11940
dne 11941
intro 11942
mp 3417 4169 4169
intro 11944
intro 11945
mp 3419 4169 11946
intro 11947
dne 11948
mp 3417 11943 11949
intro 11950
mp 3409 4169 4169
intro 11952
intro 11953
mp 3419 4169 11954
intro 11955
dne 11956
mp 3409 11951 11957
intro 11958
mp 3420 4169 4169
intro 11960
intro 11961
mp 3422 4169 11962
intro 11963
dne 11964
mp 3420 11959 11965
intro 11966
mp 3422 4169 11899
intro 11968
dne 11969
mp 3372 11967 11970
intro 11971
mp 3423 4169 4169
intro 11973
intro 11974
mp 3425 4169 11975
intro 11976
dne 11977
mp 3423 11972 11978
intro 11979
mp 3371 4169 4169
intro 11981
intro 11982
mp 3425 4169 11983
intro 11984
dne 11985
mp 3371 11980 11986
intro 11987
mp 3426 11988 4169
intro 11989
intro 11990
intro 11991
intro 11992
intro 11993
gen 11994
gen 11995
gen 11996
gen 11997
gen 11998
gen 11999
gen 12000
mp 3543 11171 12001
intro 12002
imp 276 1154
imp 1154 276
imp 12005 89
imp 12004 12006
imp 527 1830
all 12008
imp 398 1203
imp 298 12010
all 12011
= 59 161
imp 12013 89
all 12014
imp 12015 89
imp 12016 298
imp 298 12016
imp 12018 89
imp 12017 12019
imp 12020 89
imp 12012 12021
all 12022
spec 1856 5 4169
spec 12023 1 12024
spec 1854 17 12025
imp 1204 4367
imp 398 12027
all 12028
imp 12029 89
imp 2598 12030
mp 12029 4169 4169
intro 12032
intro 12033
mp 12031 4169 12034
intro 12035
dne 12036
spec 12028 1 12037
mp 527 12038 4169
mp 1204 12039 4169
subst 527 1 127 12040 4169
mp 1645 4169 12041
intro 12042
dne 12043
intro 12044
intro 12045
gen 12046
mp 12009 12026 12047
mp 12004 4169 4169
intro 12049
intro 12050
mp 12007 12048 12051
intro 12052
dne 12053
mp 276 12054 4169
mp 1154 4169 12055
intro 12056
intro 12057
intro 12058
intro 12059
gen 12060
gen 12061
gen 12062
mp 3365 12003 12063
intro 12064
imp 1799 298
imp 298 1799
imp 12067 89
imp 12066 12068
= 59 9149
imp 12070 89
all 12071
imp 12072 89
imp 12073 446
imp 446 12073
imp 12075 89
imp 12074 12076
imp 12077 89
imp 12012 12078
imp 12016 527
imp 527 12016
imp 12081 89
imp 12080 12082
imp 12083 89
imp 1832 12084
all 12085
spec 1844 5 4169
spec 12086 17 12087
spec 12079 1 12088
mp 1848 12089 4169
mp 12066 4169 4169
intro 12091
intro 12092
mp 12069 12090 12093
intro 12094
dne 12095
subst 944 69 1069 6611 4169
mp 1799 12096 12097
intro 12098
mp 1849 4169 12099
= 70 163
imp 12101 89
all 12102
imp 12103 89
imp 2786 12104
spec 279 1 4169
spec 278 5 12106
spec 12105 17 12107
mp 298 12108 4169
subst 944 1069 69 6612 12109
intro 12110
mp 1850 12100 12111
intro 12112
intro 12113
gen 12114
gen 12115
gen 12116
mp 1857 12065 12117
intro 12118
* 17 51
spec 53 17 4169
= 59 163
imp 12122 89
all 12123
imp 12124 89
imp 446 1471
imp 298 12126
all 12127
imp 12128 89
imp 1817 12129
imp 12130 89
imp 12131 89
imp 97 12132
imp 12133 89
= 55 127
imp 12135 89
all 12136
imp 12137 89
imp 527 1471
imp 446 12139
all 12140
imp 12141 89
imp 12138 12142
imp 12143 89
imp 12144 89
imp 1817 12145
imp 12146 89
* 142 51
= 59 12148
imp 12149 89
all 12150
imp 12151 89
imp 6561 12152
imp 12016 12153
imp 12147 12154
= 55 142
imp 12156 89
all 12157
imp 12158 89
imp 398 1471
imp 527 12160
all 12161
imp 12162 89
imp 12159 12163
imp 12164 89
imp 12165 89
imp 12138 12166
imp 12167 89
= 59 12120
imp 12169 89
all 12170
imp 12171 89
imp 1795 12172
imp 1799 12173
imp 12168 12174
all 12175
imp 1777 527
imp 398 12177
all 12178
imp 12179 89
imp 1769 12180
imp 12181 89
imp 12182 89
imp 1773 12183
imp 12184 89
imp 1791 1799
imp 1795 12186
imp 12185 12187
all 12188
all 12189
spec 1806 1 4169
spec 1805 5 12191
spec 12190 51 12192
spec 12176 17 12193
spec 12155 1 12194
spec 1828 1 4169
spec 1827 5 12196
mp 1832 12197 4169
mp 12134 12195 12198
= 2552 70
spec 12123 17 4169
spec 6609 1 6610
subst 10367 70 2552 12202 10364
mp 12200 12201 12203
intro 12204
mp 12125 12199 12205
mp 1836 12206 4169
subst 944 12120 17 12121 12207
intro 12208
mp 1837 4169 12209
= 70 761
imp 12211 89
all 12212
imp 12213 89
imp 2806 12214
spec 278 17 12106
spec 12215 5 12216
mp 446 12217 4169
intro 12218
mp 1838 12210 12219
intro 12220
intro 12221
gen 12222
gen 12223
gen 12224
mp 1845 12119 12225
intro 12226
spec 97 5 4169
mp 1817 4169 12228
spec 97 1 4169
mp 97 4169 12230
spec 1809 1 4169
spec 1808 51 12232
spec 12008 1 4169
mp 446 12234 4169
mp 298 12235 4169
mp 1203 12233 12236
intro 12237
intro 12238
gen 12239
mp 1820 12231 12240
intro 12241
mp 1823 12229 12242
intro 12243
intro 12244
gen 12245
gen 12246
mp 1829 12227 12247
intro 12248
spec 92 5 4169
subst 1154 5 1 4169 12250
intro 12251
gen 12252
gen 12253
mp 1810 12249 12254
intro 12255
= 59 9338
imp 12257 89
all 12258
imp 12259 89
= 59 2086
imp 12261 89
all 12262
imp 12263 89
* 142 549
= 59 12265
imp 12266 89
all 12267
imp 12268 89
* 142 542
= 59 12270
imp 12271 89
all 12272
imp 12273 89
imp 12274 298
imp 12269 12275
all 12276
imp 12277 89
imp 12264 12278
imp 12279 89
imp 12280 89
imp 12260 12281
imp 12282 89
imp 12283 89
all 12284
* 394 720
= 59 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 1538
all 12291
imp 12292 89
imp 298 12293
imp 12294 89
imp 12295 89
imp 12269 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
spec 1749 9161 4169
spec 12301 9038 12302
= 70 9149
imp 12304 89
all 12305
imp 12306 89
= 268 2086
imp 12308 89
all 12309
imp 12310 89
= 268 9338
imp 12312 89
all 12313
imp 12314 89
mp 12280 4169 4169
intro 12316
intro 12317
mp 12282 4169 12318
intro 12319
dne 12320
mp 12277 4169 4169
intro 12322
intro 12323
mp 12279 12321 12324
intro 12325
dne 12326
spec 12276 17 12327
= 1787 1787
spec 12313 394 4169
refl 1787
law 12331
mp 12329 12330 12332
intro 12333
mp 12315 12328 12334
= 945 945
spec 12309 142 4169
refl 945
law 12338
mp 12336 12337 12339
intro 12340
mp 12311 12335 12341
= 268 9584
imp 12343 89
all 12344
imp 12345 89
= 70 9584
imp 12347 89
all 12348
imp 12349 89
imp 1154 2602
imp 1645 12351
spec 9726 5 9727
spec 12352 9149 12353
= 268 12270
imp 12355 89
all 12356
imp 12357 89
= 268 12265
imp 12359 89
all 12360
imp 12361 89
= 59 9347
imp 12363 89
all 12364
imp 12365 89
imp 12366 446
imp 12290 12367
= 70 12270
imp 12369 89
all 12370
imp 12371 89
all 12368
imp 12373 89
imp 12372 12374
= 70 12265
imp 12376 89
all 12377
imp 12378 89
imp 12375 89
imp 12380 89
imp 12379 12381
mp 12380 4169 4169
intro 12383
intro 12384
mp 12382 4169 12385
intro 12386
dne 12387
mp 12373 4169 4169
intro 12389
intro 12390
mp 12375 12388 12391
intro 12392
dne 12393
spec 12368 17 12394
mp 12362 12395 4169
mp 12358 12396 4169
mp 272 12354 12397
= 59 8595
imp 12399 89
all 12400
imp 12401 89
= 9136 1586
imp 12403 89
all 12404
imp 12405 89
imp 944 12406
= 8934 8710
imp 12408 89
all 12409
imp 12410 89
imp 944 12411
all 12412
spec 1758 127 4169
spec 12413 1 12414
spec 12407 142 12415
mp 9226 4169 4169
intro 12417
intro 12418
mp 9228 4169 12419
intro 12420
dne 12421
mp 9223 4169 4169
intro 12423
intro 12424
mp 9225 12422 12425
intro 12426
dne 12427
spec 9222 1 12428
= 9369 12265
imp 12430 89
all 12431
imp 12432 89
imp 12406 944
imp 2718 12434
imp 12411 944
imp 3149 12436
all 12437
spec 1764 127 4169
spec 12438 1 12439
spec 12435 542 12440
mp 2560 12441 4169
subst 9920 268 5 4169 9923
mp 12379 4169 4169
intro 12444
intro 12445
mp 12382 4169 12446
intro 12447
dne 12448
subst 12290 5 268 12443 12449
mp 12433 12442 12450
mp 3161 12429 12451
= 9369 12270
imp 12453 89
all 12454
imp 12455 89
spec 12435 394 12440
mp 2560 12457 4169
mp 12372 4169 4169
intro 12459
intro 12460
mp 12375 12388 12461
intro 12462
dne 12463
subst 12366 5 268 12443 12464
mp 12456 12458 12465
mp 1777 12452 12466
mp 398 12416 12467
subst 12402 268 5 4169 12468
mp 12350 12398 12469
mp 12346 4169 12470
intro 12471
gen 12472
mp 1153 12342 12473
intro 12474
dne 12475
mp 12307 4169 12476
intro 12477
gen 12478
mp 12285 12303 12479
intro 12480
dne 12481
mp 1799 4169 12482
intro 12483
= 1 929
= 2246 0
spec 49 17 4169
subst 12486 0 5 10277 12487
refl 1069
law 12489
subst 12485 1069 0 12488 12490
spec 102 1 4169
subst 944 0 1069 12491 12492
mp 1799 4169 12493
intro 12494
mp 1340 12484 12495
intro 12496
dne 12497
intro 12498
intro 12499
intro 12500
gen 12501
gen 12502
gen 12503
gen 12504
gen 12505
mp 1807 12256 12506
intro 12507
* 751 1
= 12509 161
imp 12510 89
all 12511
imp 12512 89
spec 12511 1 4169
* 751 5
= 12515 1
* 127 70
* 142 163
= 12518 1620
refl 12517
law 12520
subst 12519 70 5 4169 12521
= 1 12518
= 12518 1
subst 12519 70 2552 12202 12521
subst 12524 11625 11598 11657 12525
subst 12523 12517 11598 12526 12521
* 929 1
* 9149 5
= 12529 1
* 17 2246
* 127 9161
= 12532 1
* 2552 127
* 9038 1
* 5 268
= 12535 12536
spec 85 17 11606
spec 12537 127 12538
* 70 127
= 9140 8942
refl 12540
law 12542
subst 12541 70 2552 12202 12543
= 1 9140
spec 9372 1 9373
spec 9060 127 12546
subst 12545 12540 12531 12547 12543
subst 12533 12540 12534 12544 12548
subst 12533 12534 11598 12539 12549
* 17 268
* 127 761
= 12552 268
refl 12551
law 12554
subst 12553 268 2246 9921 12555
* 9149 1
* 127 1620
= 12557 12558
spec 9372 127 9373
spec 12559 1 12560
subst 12530 12551 12531 12556 12561
subst 12530 12531 11598 12550 12562
= 12515 64
refl 1751
law 12565
subst 12564 378 929 8945 12566
subst 12516 12528 11598 12563 12567
subst 12516 11598 12517 12527 12568
subst 12516 12517 163 12522 12569
mp 1752 12514 12570
intro 12571
mp 12513 4169 12572
intro 12573
gen 12574
mp 943 4169 12575
intro 12576
dne 12577
intro 12578
gen 12579
gen 12580
gen 12581
mp 1759 12508 12582
intro 12583
imp 3441 3404
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 3418
imp 12590 89
imp 12591 89
imp 3243 12592
imp 12593 89
imp 12594 89
imp 3427 12595
imp 12596 89
imp 3370 2675
imp 3731 3388
all 12599
all 12600
imp 12601 3768
imp 12602 89
imp 12603 89
imp 1966 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12612 3259
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 3573
imp 12618 89
imp 12619 89
imp 9498 12620
imp 12621 89
imp 12622 89
imp 12598 12623
imp 12624 89
= 17 142
imp 12625 12626
imp 12597 12627
imp 3209 11787
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
= 3222 127
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 3221 12638
imp 3220 12639
imp 12640 89
imp 12633 12641
imp 12642 89
imp 12643 89
imp 3178 12644
imp 12645 89
imp 12646 89
imp 3176 12647
imp 12648 89
imp 3293 3211
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 3230
imp 12655 89
imp 12656 89
imp 6007 12657
imp 12658 89
imp 12659 89
imp 3279 12660
imp 12661 89
imp 12662 767
imp 12649 12663
all 12664
imp 3724 781
imp 2199 3748
all 12667
all 12668
imp 12669 2234
imp 12670 89
imp 12671 89
imp 1966 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 3781
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 3800
imp 12686 89
imp 12687 89
imp 4329 12688
imp 12689 89
imp 12690 89
imp 12666 12691
imp 12692 89
= 142 5
imp 12693 12694
imp 10624 12695
all 12696
all 12697
imp 3965 1713
= 2246 896
imp 12700 89
imp 4045 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 6075 89
imp 4009 12707
imp 4008 12708
imp 12709 89
imp 12706 12710
imp 12711 89
imp 12712 89
imp 12699 12713
imp 12714 89
imp 12715 89
imp 4030 12716
imp 12717 89
imp 4115 3999
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 4018
imp 12724 89
imp 12725 89
imp 4533 12726
imp 12727 89
imp 12728 89
imp 4100 12729
imp 12730 89
imp 12731 767
imp 12718 12732
all 12733
all 12734
all 12735
imp 4206 1713
imp 2466 4230
all 12738
all 12739
imp 12740 2486
imp 12741 89
imp 12742 89
imp 1966 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 12751 2708
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 6412 89
imp 2718 12757
imp 4272 12758
imp 12759 89
imp 12756 12760
imp 12761 89
imp 12762 89
imp 2676 12763
imp 12764 89
imp 12765 89
imp 12737 12766
imp 12767 89
imp 4343 2753
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 2718 4279
imp 4272 12774
imp 12775 89
imp 12773 12776
imp 12777 89
imp 12778 89
imp 2737 12779
imp 12780 89
imp 12781 89
imp 4328 12782
imp 12783 89
imp 12784 767
imp 12768 12785
all 12786
all 12787
all 12788
all 12789
spec 2781 394 4169
spec 12790 142 12791
spec 12736 5 12792
spec 12698 1 12793
spec 12665 127 12794
spec 12628 17 12795
mp 2774 12796 4169
mp 2735 12797 4169
mp 4135 4169 12798
intro 12799
gen 12800
mp 3350 4169 12801
intro 12802
dne 12803
intro 12804
gen 12805
intro 12806
gen 12807
gen 12808
gen 12809
gen 12810
mp 3358 12584 12811
intro 12812
imp 2961 89
all 12814
imp 12815 89
spec 2938 5 4169
spec 12816 1 12817
imp 3011 89
all 12819
imp 12820 89
imp 3351 89
all 12822
imp 12823 89
spec 12822 5 4169
spec 3037 1 4169
mp 2614 12826 4169
intro 12827
mp 3039 12825 12828
intro 12829
mp 12824 4169 12830
intro 12831
gen 12832
mp 2933 4169 12833
intro 12834
dne 12835
mp 12821 4169 12836
intro 12837
gen 12838
mp 2936 12818 12839
intro 12840
dne 12841
gen 12842
gen 12843
mp 2939 12813 12844
intro 12845
= 25 17
imp 12847 89
all 12848
imp 12849 89
imp 398 1538
all 12851
imp 12852 89
imp 298 12853
imp 12854 89
imp 12855 89
imp 527 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 5326 12861
= 25 142
imp 12863 89
all 12864
imp 12865 89
imp 12866 1744
all 12867
spec 1747 5 4169
spec 12868 5 12869
spec 12862 1 12870
spec 107 5 4169
mp 12850 12871 12872
gen 12873
gen 12874
mp 1750 12846 12875
intro 12876
= 25 313
imp 12878 89
all 12879
imp 12880 89
imp 12881 1744
all 12882
all 12883
imp 1747 12884
all 12885
= 25 0
imp 12887 89
all 12888
imp 12889 89
imp 12890 1744
all 12891
all 12892
ind 1747
imp 446 1482
all 12895
imp 12896 89
imp 92 12897
imp 12898 89
imp 12899 89
imp 298 12900
imp 12901 89
spec 1742 1 4169
imp 446 446
imp 298 12904
all 12905
imp 12906 89
imp 1427 12907
imp 12908 89
imp 12909 89
imp 944 12910
imp 12911 89
spec 1480 5 4169
mp 12890 12913 4169
subst 1399 5 0 12914 8156
spec 1490 1 4169
subst 12912 0 5 12915 12916
mp 12902 12903 12917
intro 12918
intro 12919
gen 12920
gen 12921
mp 12893 12894 12922
imp 780 1205
= 1503 17
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 453 12929
imp 12930 89
imp 523 12931
imp 12932 89
imp 12924 12933
imp 12934 89
imp 12935 89
all 12936
spec 1536 1 4169
spec 1535 5 12938
imp 1735 89
all 12940
imp 12941 89
imp 1671 89
all 12943
= 25 394
imp 12945 89
all 12946
imp 12947 89
imp 12948 1744
= 25 542
imp 12950 89
all 12951
imp 12952 89
imp 12953 1744
all 12954
spec 12955 1 4169
spec 12949 17 12956
= 7 591
imp 12958 89
all 12959
imp 12960 89
spec 282 1 4169
spec 281 127 12962
= 128 591
imp 12964 89
all 12965
imp 12966 89
imp 665 201
imp 1097 12968
= 695 17
imp 12970 89
all 12971
imp 12972 89
= 695 5
imp 12974 89
all 12975
imp 12976 89
imp 123 12977
imp 12973 12978
all 12979
spec 140 208 4169
spec 12980 17 12981
spec 12969 313 12982
mp 12932 4169 4169
intro 12984
intro 12985
mp 12934 4169 12986
intro 12987
dne 12988
mp 523 12989 6530
mp 453 4169 4169
intro 12991
intro 12992
mp 12930 12990 12993
intro 12994
dne 12995
mp 453 12983 12996
mp 12967 12997 4169
mp 12961 12963 12998
mp 393 12957 12999
imp 1777 1655
all 13001
imp 13002 89
imp 527 13003
imp 13004 89
imp 13005 89
imp 398 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
spec 13009 1 4169
= 17 127
imp 2675 13013
+ 1588 127
= 13015 142
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 750 13020
imp 13021 89
imp 8687 13022
imp 13023 89
imp 13014 13024
imp 13025 89
imp 1777 298
imp 527 13027
all 13028
imp 13029 89
imp 398 13030
imp 13031 89
imp 13032 89
imp 446 13033
imp 13034 89
imp 13035 13008
imp 13026 13036
= 5 142
imp 3148 13038
+ 2719 17
= 13040 394
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 713 13045
imp 13046 89
imp 8464 13047
imp 13048 89
imp 13039 13049
imp 13050 89
imp 3161 298
imp 446 13052
all 13053
imp 13054 89
imp 1777 13055
imp 13056 89
imp 13057 89
imp 298 13058
imp 13059 89
imp 3161 13027
all 13061
imp 13062 89
imp 398 13063
imp 13064 89
imp 13065 89
imp 1777 13066
imp 13067 89
imp 13060 13068
imp 13051 13069
all 13070
imp 3177 1714
+ 3410 17
= 13073 127
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 2199 13078
imp 13079 89
imp 8468 13080
imp 13081 89
imp 13072 13082
imp 13083 89
imp 446 6628
all 13085
imp 13086 89
imp 3161 13087
imp 13088 89
imp 13089 89
imp 298 13090
imp 13091 89
imp 3140 1547
all 13093
imp 13094 89
imp 446 13095
imp 13096 89
imp 13097 89
imp 3161 13098
imp 13099 89
imp 13092 13100
imp 13084 13101
all 13102
all 13103
spec 1740 127 4169
spec 13104 17 13105
spec 13071 5 13106
spec 13037 1 13107
mp 1727 13108 4169
mp 1671 13109 4169
mp 1735 13012 13110
intro 13111
mp 13011 4169 13112
intro 13113
gen 13114
mp 12944 13000 13115
intro 13116
dne 13117
mp 12942 4169 13118
intro 13119
gen 13120
mp 12937 12939 13121
intro 13122
dne 13123
mp 1744 4169 13124
intro 13125
subst 12912 0 5 10277 12916
mp 12902 12903 13127
intro 13128
mp 1744 4169 13129
intro 13130
mp 1340 13126 13131
intro 13132
dne 13133
intro 13134
gen 13135
gen 13136
intro 13137
gen 13138
mp 12886 12923 13139
mp 1748 12877 13140
intro 13141
imp 398 13027
all 13143
imp 13144 89
imp 398 13145
imp 13146 89
imp 13147 89
imp 527 13148
imp 13149 89
imp 13150 13008
imp 1777 1538
all 13152
imp 13153 89
imp 298 13154
imp 13155 89
imp 13156 89
imp 398 13157
imp 13158 89
imp 446 13027
all 13160
imp 13161 89
imp 398 13162
imp 13163 89
imp 13164 89
imp 298 13165
imp 13166 89
imp 13159 13167
all 13168
spec 1558 17 4169
spec 13169 127 13170
spec 13151 1 13171
+ 142 1588
= 1597 13173
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
+ 142 8710
+ 394 2719
= 13181 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13035 13150
imp 13189 13190
+ 394 9003
+ 127 3410
= 13192 13193
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 398 13052
all 13201
imp 13202 89
imp 1777 13203
imp 13204 89
imp 13205 89
imp 527 13206
imp 13207 89
imp 13208 13060
imp 13200 13209
all 13210
+ 142 8473
+ 127 3222
= 13212 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 527 6628
all 13221
imp 13222 89
imp 3161 13223
imp 13224 89
imp 13225 89
imp 446 13226
imp 13227 89
imp 13228 13092
imp 13220 13229
all 13230
all 13231
spec 1676 127 4169
spec 13232 5 13233
spec 13211 17 13234
spec 13191 1 13235
imp 2675 1501
+ 1588 5
= 13238 142
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 760 13243
imp 13244 89
imp 8687 13245
imp 13246 89
imp 13237 13247
imp 13248 89
+ 17 8710
= 13250 13182
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13249 13257
imp 781 4367
= 1521 394
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 409 13264
imp 13265 89
imp 255 13266
imp 13267 89
imp 13259 13268
imp 13269 89
+ 542 268
= 1574 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 13270 13278
all 13279
spec 1711 17 4169
spec 13280 127 13281
spec 13258 5 13282
mp 1727 13283 4169
mp 13180 13236 13284
mp 1671 13285 4169
mp 1663 13172 13286
intro 13287
intro 13288
gen 13289
gen 13290
gen 13291
gen 13292
mp 1741 13142 13293
intro 13294
imp 811 89
all 13296
imp 9896 89
all 13298
imp 13299 89
imp 255 13300
imp 13301 89
imp 1678 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
spec 1686 17 4169
spec 13307 5 13308
+ 394 1620
= 1619 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
spec 13315 1 4169
+ 5 70
+ 127 10359
= 13319 13320
spec 1703 0 4169
= 1574 1
+ 163 17
= 13324 1
* 127 0
+ 142 13326
= 1 13327
= 13327 1
+ 127 0
add0 127
law 13331
= 13327 143
refl 13320
law 13334
subst 13333 10359 0 10361 13335
subst 13329 13330 127 13332 13336
subst 13328 13320 127 13337 13335
imp 780 4135
+ 268 17
= 13340 142
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 2029 13345
imp 13346 89
imp 523 13347
imp 13348 89
imp 13339 13349
imp 13350 89
imp 10000 89
imp 1713 4367
+ 1620 5
= 13354 394
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 786 13359
imp 13360 89
imp 389 13361
imp 13362 89
imp 13353 13363
imp 13364 89
imp 13365 801
imp 13352 13366
= 9878 542
imp 13368 89
imp 8691 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 8687 13374
imp 13375 89
imp 2737 13376
imp 13377 89
imp 2675 3046
= 13238 542
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 760 13384
imp 13385 89
imp 8687 13386
imp 13387 89
imp 13379 13388
imp 13389 89
imp 13390 763
imp 13378 13391
all 13392
= 787 549
imp 13394 89
imp 786 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 523 13400
imp 13401 89
imp 782 13402
imp 13403 89
imp 780 7685
= 1503 549
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 453 13410
imp 13411 89
imp 523 13412
imp 13413 89
imp 13405 13414
imp 13415 89
= 818 542
imp 13416 13417
imp 13404 13418
all 13419
all 13420
spec 1699 127 4169
spec 13421 17 13422
spec 13393 1 13423
spec 13367 5 13424
mp 811 13425 4169
mp 13351 13426 4169
subst 13325 127 13320 13338 13427
+ 2552 5
= 1 13324
= 13324 42
refl 1521
law 13432
subst 13431 70 2552 12202 13433
subst 13430 1521 13429 13434 13433
+ 5 2552
= 25 42
spec 15 5 4169
spec 13437 2552 13438
= 1574 25
refl 13319
law 13441
subst 13440 70 2552 12202 13442
subst 13323 13436 13429 13439 13443
subst 13323 13429 1521 13435 13444
subst 13323 1521 13320 13428 13445
mp 13321 13322 13446
intro 13447
mp 1705 13318 13448
intro 13449
mp 13317 4169 13450
intro 13451
gen 13452
mp 13297 13309 13453
intro 13454
dne 13455
intro 13456
gen 13457
gen 13458
gen 13459
mp 1712 13295 13460
intro 13461
= 8947 394
imp 13463 89
imp 760 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 389 13469
imp 13470 89
imp 2524 13471
imp 13472 89
imp 13365 791
imp 13473 13474
imp 389 13475
imp 13390 766
imp 13378 13477
imp 8687 13478
all 13479
imp 13417 89
imp 453 13481
imp 13482 89
imp 13416 13483
imp 13404 13484
imp 523 13485
all 13486
all 13487
spec 1693 127 4169
spec 13488 17 13489
spec 13480 5 13490
spec 13476 1 13491
mp 523 13492 6530
mp 798 13493 4169
mp 1514 13494 4169
mp 819 4169 4169
intro 13496
intro 13497
mp 821 13495 13498
intro 13499
dne 13500
mp 819 4169 13501
intro 13502
= 475 1
mp 1502 4169 4169
intro 13505
intro 13506
mp 1513 4169 13507
intro 13508
dne 13509
mp 780 13510 4169
spec 3 1 4169
= 475 13
= 378 2552
subst 13514 17 0 4169 6549
subst 8660 3653 0 9960 13515
refl 818
law 13517
subst 13513 69 0 13516 13518
subst 13504 2 1 13512 13519
subst 13504 1 127 13511 13520
mp 819 4169 13521
intro 13522
mp 1760 13503 13523
intro 13524
dne 13525
intro 13526
intro 13527
gen 13528
gen 13529
gen 13530
gen 13531
mp 1700 13462 13532
intro 13533
mp 523 9989 4169
= 475 142
imp 13536 89
imp 1097 13537
imp 13538 89
= 1716 394
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 1097 13544
imp 13545 89
imp 750 13541
imp 13547 89
+ 3466 1
= 13549 542
imp 13550 89
imp 8691 13551
imp 13552 89
imp 1714 89
imp 10043 13554
= 8692 542
imp 13556 89
imp 8691 13557
imp 13558 89
imp 12694 769
imp 13560 89
imp 13559 13561
imp 10019 13562
spec 10049 1 10104
spec 13563 17 13564
mp 10014 13565 4169
mp 13548 13566 4169
mp 1714 4169 4169
intro 13568
intro 13569
mp 13555 13567 13570
intro 13571
dne 13572
subst 13553 5 17 13573 4169
intro 13574
mp 750 4169 4169
mp 13540 13576 4169
intro 13577
mp 13548 13575 13578
mp 756 4169 13579
intro 13580
gen 13581
mp 13542 4169 13582
intro 13583
dne 13584
intro 13585
mp 13543 4169 4169
intro 13587
intro 13588
mp 13545 4169 13589
intro 13590
dne 13591
mp 13543 13586 13592
intro 13593
mp 1097 4169 4169
intro 13595
intro 13596
mp 13545 4169 13597
intro 13598
dne 13599
mp 1097 13594 13600
intro 13601
imp 1713 13038
imp 389 13546
imp 13604 89
imp 13603 13605
mp 13604 4169 4169
intro 13607
intro 13608
mp 13606 4169 13609
intro 13610
dne 13611
mp 389 13612 4169
mp 13546 13602 13613
intro 13614
mp 788 13615 10145
intro 13616
mp 786 13617 10153
intro 13618
mp 791 13619 4169
mp 13539 4169 13620
intro 13621
gen 13622
mp 793 13535 13623
intro 13624
dne 13625
intro 13626
intro 13627
intro 13628
gen 13629
gen 13630
gen 13631
gen 13632
mp 1694 13534 13633
intro 13634
spec 367 142 4169
= 246 313
imp 13637 89
all 13638
imp 13639 89
= 246 591
imp 13641 89
all 13642
imp 13643 89
= 592 5
imp 13645 89
all 13646
imp 13647 89
imp 13648 259
imp 13644 13649
imp 123 259
imp 255 13651
all 13652
spec 140 51 4169
spec 13653 183 13654
spec 13650 142 13655
imp 112 250
spec 190 0 4169
spec 13657 17 13658
mp 6518 13659 6523
mp 13640 13656 13660
intro 13576
intro 13662
mp 755 4169 13663
intro 13664
dne 13665
mp 750 13661 13666
mp 8687 13636 13667
= 142 17
imp 767 89
imp 13669 13670
imp 13671 89
= 592 6
imp 13673 89
all 13674
imp 13675 89
* 208 142
+ 13677 127
= 13678 542
imp 13679 89
imp 13676 13680
imp 13681 89
* 208 17
+ 13683 5
= 13684 542
imp 13685 89
imp 188 13686
imp 13687 89
= 128 394
imp 13689 89
all 13690
imp 13691 89
= 2518 127
imp 13693 89
all 13694
imp 13695 89
= 8 542
imp 13697 89
all 13698
imp 13699 89
= 394 1
imp 13700 13701
imp 5462 13702
spec 229 142 4169
spec 13703 17 13704
= 695 183
imp 13706 89
all 13707
imp 13708 89
* 6 127
+ 13710 17
= 13711 549
+ 58 142
= 13713 549
imp 13714 393
imp 13712 13715
imp 13709 13716
= 592 313
imp 13718 89
all 13719
imp 13720 89
* 183 5
+ 13722 127
= 13723 720
* 183 1
+ 13725 394
= 13726 720
imp 13727 219
imp 13724 13728
imp 13721 13729
all 13730
+ 593 1
= 13732 591
imp 13733 89
all 13734
imp 13735 89
* 313 5
+ 13737 142
= 13738 896
= 617 896
imp 13740 219
imp 13739 13741
imp 13736 13742
all 13743
all 13744
= 599 903
= 602 903
imp 13747 219
imp 13746 13748
imp 597 13749
all 13750
all 13751
all 13752
= 599 949
= 602 949
imp 13755 219
imp 13754 13756
imp 597 13757
all 13758
all 13759
all 13760
all 13761
spec 611 542 4169
spec 13762 1 13763
spec 13753 5 13764
spec 13745 127 13765
spec 13731 17 13766
spec 13717 142 13767
mp 188 13768 4169
mp 13685 13769 4169
mp 13679 13770 4169
mp 13696 13705 13771
= 13732 183
imp 13773 89
all 13774
imp 13775 89
+ 1912 142
= 13777 549
+ 58 17
= 13779 549
imp 13780 13700
imp 13778 13781
imp 13776 13782
= 8112 313
imp 13784 89
all 13785
imp 13786 89
+ 13722 394
= 13788 720
+ 13725 127
= 13790 720
imp 13791 219
imp 13789 13792
imp 13787 13793
all 13794
= 8125 591
imp 13796 89
all 13797
imp 13798 89
+ 13737 542
= 13800 896
imp 13801 13741
imp 13799 13802
all 13803
all 13804
spec 13753 127 13764
spec 13805 5 13806
spec 13795 142 13807
spec 13783 17 13808
mp 13676 13809 4169
mp 13679 13810 4169
mp 13685 13811 4169
mp 13692 13772 13812
mp 13669 4169 13813
+ 13677 5
= 13678 13815
+ 1 142
= 13817 42
imp 13818 13669
= 6762 13
imp 13820 10042
all 13821
spec 46 127 4169
spec 13822 5 13823
spec 13819 13677 13824
= 13777 1
= 549 1
= 13711 13779
subst 3046 142 17 13813 8164
refl 13684
law 13830
subst 13828 17 142 13829 13831
= 1 13711
subst 13833 13684 542 4169 13831
subst 13827 13684 13815 13832 13834
subst 13826 542 13815 13835 4169
mp 13816 13825 13836
mp 767 13814 13837
intro 13838
intro 13839
mp 13685 4169 4169
intro 13841
intro 13842
mp 13687 4169 13843
intro 13844
dne 13845
mp 13685 13840 13846
intro 13847
mp 188 4169 4169
intro 13849
intro 13850
mp 13687 4169 13851
intro 13852
dne 13853
mp 188 13848 13854
intro 13855
+ 2246 17
= 13857 549
imp 13858 89
imp 12977 13859
imp 13860 89
subst 13861 394 208 4169 4169
mp 13688 13856 13862
intro 13863
mp 13679 4169 4169
intro 13865
intro 13866
mp 13681 4169 13867
intro 13868
dne 13869
mp 13679 13864 13870
intro 13871
mp 13676 4169 4169
intro 13873
intro 13874
mp 13681 4169 13875
intro 13876
dne 13877
mp 13676 13872 13878
intro 13879
= 13732 5
imp 13881 89
all 13882
imp 13883 89
+ 9143 142
= 13885 549
imp 13886 89
imp 13884 13887
imp 13888 89
subst 13889 394 208 4169 4169
mp 13682 13880 13890
mp 13672 4169 13891
intro 13892
gen 13893
mp 9313 13668 13894
intro 13895
dne 13896
intro 13897
intro 13898
gen 13899
gen 13900
gen 13901
gen 13902
gen 13903
gen 13904
mp 779 13635 13905
intro 13906
= 818 142
imp 13908 89
imp 453 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 259 13917
spec 1499 5 4169
spec 13918 1 13919
mp 259 13920 10349
imp 13297 89
imp 766 89
all 13923
imp 13924 89
imp 389 13925
imp 13926 89
imp 8669 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
spec 13930 5 4169
imp 791 13473
imp 766 13378
all 13935
imp 13483 13404
all 13937
all 13938
spec 826 127 4169
spec 13939 17 13940
spec 13936 5 13941
spec 13934 1 13942
mp 822 13943 4169
mp 798 13933 13944
intro 13945
mp 13932 4169 13946
intro 13947
gen 13948
mp 1493 4169 13949
intro 13950
dne 13951
mp 13922 4169 13952
intro 13953
gen 13954
mp 1496 13921 13955
intro 13956
dne 13957
mp 1685 4169 13958
intro 13959
imp 206 2638
* 5 0
+ 13962 1
= 13963 17
imp 13964 89
imp 409 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 259 13970
imp 13971 89
imp 13961 13972
imp 13973 89
spec 1683 0 4169
intro 6526
mp 13961 4169 13976
spec 6502 1 6503
mp 259 13978 4169
mp 6500 13979 10296
intro 13980
dne 13981
intro 13982
mp 13971 13977 13983
intro 13984
mp 13974 13975 13985
intro 13986
mp 1685 4169 13987
intro 13988
mp 207 13960 13989
intro 13990
dne 13991
gen 13992
gen 13993
mp 1687 13907 13994
intro 13995
spec 6502 17 6503
= 246 183
imp 13998 89
all 13999
imp 14000 89
imp 201 259
imp 14001 14002
spec 13653 208 13654
spec 14003 17 14004
spec 13657 1 13658
mp 112 14006 10344
mp 250 14005 14007
mp 821 4169 12993
intro 14009
dne 14010
mp 453 14008 14011
mp 523 13997 14012
refl 17
law 14014
subst 1501 17 0 4169 14015
mp 6513 14013 14016
intro 14017
dne 14018
intro 14019
mp 782 4169 14020
spec 792 1 4169
mp 822 14022 4169
intro 14023
intro 14024
mp 795 14021 14025
intro 14026
intro 14027
gen 14028
gen 14029
gen 14030
gen 14031
mp 827 13996 14032
intro 14033
+ 127 69
+ 0 70
= 14035 14036
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
spec 1584 1 4169
spec 1583 5 14044
+ 142 69
= 14046 14036
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
+ 142 70
= 14035 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
+ 142 163
+ 394 268
= 14062 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
+ 394 163
+ 17 268
= 14071 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
= 14062 14072
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 14079 14086
imp 14070 14087
+ 394 761
= 14089 1630
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
= 14089 1621
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 1628 14103
imp 14096 14104
all 14105
spec 1617 1 4169
spec 1616 5 14107
spec 14106 17 14108
spec 14088 0 14109
+ 127 70
= 14046 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
= 1574 14063
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14079 14125
spec 1640 1 4169
spec 1639 17 14127
spec 14126 5 14128
= 70 394
imp 14130 89
all 14131
imp 14132 89
+ 394 8710
+ 17 2719
= 14134 14135
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 14079
imp 14133 14143
= 268 542
imp 14145 89
all 14146
imp 14147 89
+ 127 9003
+ 17 3410
= 14149 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 1628
imp 14148 14158
all 14159
spec 1650 1 4169
spec 1649 127 14161
spec 14160 17 14162
spec 14144 5 14163
mp 1660 4169 4169
intro 14165
intro 14166
mp 1662 4169 14167
intro 14168
dne 14169
mp 527 4169 4169
intro 14171
intro 14172
mp 1659 14170 14173
intro 14174
dne 14175
mp 527 14164 14176
mp 1596 14177 4169
mp 14118 14129 14178
mp 14061 14110 14179
spec 1653 1 4169
spec 1652 17 14181
mp 446 4169 4169
intro 14183
intro 14184
mp 1662 4169 14185
intro 14186
dne 14187
mp 446 14182 14188
mp 14053 14180 14189
mp 14043 14045 14190
mp 298 4169 14191
mp 527 4169 14176
imp 1777 446
imp 398 14194
all 14195
imp 14196 89
imp 14133 14197
imp 14198 89
imp 14199 89
imp 2806 14200
mp 14199 4169 4169
intro 14202
intro 14203
mp 14201 4169 14204
intro 14205
dne 14206
mp 14196 4169 4169
intro 14208
intro 14209
mp 14198 14207 14210
intro 14211
dne 14212
spec 14195 1 14213
+ 394 69
= 14215 14036
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
spec 1583 127 14044
= 14215 14054
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
+ 542 163
= 14231 14063
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
= 14231 14072
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14079 14245
imp 14238 14246
+ 549 761
= 14248 1630
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
= 14248 1621
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 1628 14262
imp 14255 14263
all 14264
spec 1616 127 14107
spec 14265 17 14266
spec 14247 0 14267
+ 394 70
= 14046 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
spec 14126 127 14128
= 13192 14150
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 14079
imp 8823 14285
= 268 549
imp 14287 89
all 14288
imp 14289 89
+ 127 8473
+ 17 3222
= 14291 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 1628
imp 14290 14300
all 14301
spec 1649 142 14161
spec 14302 17 14303
spec 14286 127 14304
mp 398 14305 4169
+ 142 2719
= 14134 14307
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
+ 542 9003
= 14315 14150
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
+ 17 9003
+ 542 3410
= 14323 14324
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14322 14331
+ 17 8473
= 14333 13213
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14299 14340
all 14341
spec 1640 142 4169
spec 14342 127 14343
spec 14332 17 14344
mp 14314 14345 4169
mp 13189 14306 14346
mp 14276 14277 14347
mp 14230 14268 14348
mp 446 14182 4169
mp 14053 14349 14350
mp 14222 14223 14351
mp 527 14214 14352
mp 398 14353 4169
intro 14354
intro 14355
gen 14356
mp 1665 14193 14357
intro 14358
mp 1668 14192 14359
intro 14360
intro 14361
intro 14362
gen 14363
gen 14364
gen 14365
gen 14366
mp 1677 14034 14367
intro 14368
+ 0 1620
= 1619 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
+ 17 13326
= 14378 1575
imp 14379 89
all 14380
imp 14381 89
spec 14375 0 4169
+ 5 10359
= 14384 14036
spec 14380 1 4169
= 14378 1
+ 0 163
= 1 14388
= 14388 1
+ 0 2552
spec 3 2552 4169
= 14388 2
refl 14036
law 14394
subst 14393 70 2552 12202 14395
subst 14390 14391 2552 14392 14396
subst 14389 14036 2552 14397 14395
subst 10352 2552 14036 14398 12202
subst 768 70 14036 14399 10368
+ 5 0
add0 5
law 14402
= 14378 25
refl 14384
law 14405
subst 14404 10359 0 10361 14406
subst 14387 14401 5 14403 14407
subst 14387 5 14036 14400 14408
mp 14385 14386 14409
intro 14410
mp 14382 14383 14411
intro 14412
mp 14377 4169 14413
intro 14414
gen 14415
mp 943 4169 14416
intro 14417
dne 14418
intro 14419
gen 14420
gen 14421
mp 1654 14369 14422
intro 14423
+ 127 2719
= 13181 14425
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
+ 142 3410
= 13192 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
+ 542 8473
+ 394 3222
= 14441 14442
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
* 549 378
+ 394 14450
= 14451 14433
imp 14452 89
all 14453
imp 14454 89
spec 14447 69 4169
* 542 69
+ 142 14457
+ 127 9072
= 14458 14459
spec 14453 70 4169
= 14451 1
* 8919 5
+ 142 14463
* 8925 17
+ 394 14465
= 14466 1
+ 394 8919
= 14468 1
= 13181 1
+ 127 8934
* 8925 5
+ 142 14472
= 14473 1
* 1 9054
+ 14475 127
* 549 163
+ 142 14477
= 1 14478
= 14478 1
+ 127 14475
= 143 13817
spec 15 127 4169
spec 14482 14475 14483
= 14478 143
= 14477 1
* 542 2552
* 549 9038
= 14488 1
* 1 8919
* 5 8925
= 14491 59
spec 8599 17 8600
refl 14490
law 14494
subst 14492 8919 9054 14493 14495
* 9046 17
* 2047 1
* 5 3410
= 14498 14499
spec 85 542 11606
spec 14500 17 14501
* 2719 17
* 9003 127
= 14504 2246
spec 8599 1 8600
refl 14503
law 14507
subst 14505 2719 9046 14506 14508
= 1 14504
spec 9470 1 9471
spec 9076 17 14511
subst 14510 14503 14487 14512 14508
subst 14489 14503 14497 14509 14513
subst 14489 14497 14490 14502 14514
subst 14489 14490 14475 14496 14515
= 14477 3410
refl 9072
law 14518
subst 14517 70 2552 12202 14519
subst 14486 14487 14475 14516 14520
refl 14459
law 14522
subst 14485 9072 14475 14521 14523
subst 14480 14481 14476 14484 14524
subst 14479 14459 14476 14525 14523
= 14473 143
= 14472 1
* 127 549
* 14529 5
= 14530 1
* 17 9046
* 127 2047
= 14533 1
* 2552 542
spec 12537 542 12538
* 70 542
* 163 549
= 14538 8598
refl 14537
law 14540
subst 14539 70 2552 12202 14541
= 1 14538
spec 9060 542 12546
subst 14543 14537 14532 14544 14541
subst 14534 14537 14535 14542 14545
subst 14534 14535 14475 14536 14546
* 127 9003
= 14548 268
refl 9056
law 14550
subst 14549 2719 9046 14506 14551
* 14529 1
* 127 3410
= 14553 14554
spec 9372 542 9373
spec 14555 1 14556
subst 14531 9056 14532 14552 14557
subst 14531 14532 14475 14547 14558
= 14472 64
refl 8934
law 14561
subst 14560 8919 9054 14493 14562
subst 14528 9055 14475 14559 14563
refl 14471
law 14565
subst 14527 8934 14475 14564 14566
subst 14474 14481 14476 14484 14567
subst 14474 14476 14459 14526 14568
+ 142 64
= 13181 14570
= 1 8925
refl 8919
law 14573
subst 14572 8919 394 4169 14574
refl 1589
law 14576
subst 14571 394 8919 14575 14577
subst 14470 14471 14459 14569 14578
subst 14469 1589 14459 14579 4169
+ 394 2552
= 14466 14581
refl 14464
law 14583
subst 14582 8919 394 4169 14584
subst 14467 1587 14459 14580 14585
* 5 9054
+ 14587 142
= 1 14466
+ 142 14587
= 2518 6762
spec 15 142 4169
spec 14591 14587 14592
= 14466 2518
= 14465 1
* 9054 5
* 14529 17
= 14597 1
* 17 2126
* 127 7496
= 14600 1
* 1069 542
= 12528 12551
spec 9061 17 9062
spec 14603 542 14604
* 69 542
* 378 549
= 14607 8598
refl 14606
law 14609
subst 14608 69 1069 6611 14610
= 1 14607
= 1751 12517
spec 9372 5 9373
spec 14613 542 14614
subst 14612 14606 14599 14615 14610
subst 14601 14606 14602 14611 14616
subst 14601 14602 14587 14605 14617
* 17 8710
* 127 9334
= 14620 268
refl 14619
law 14622
subst 14621 8710 2126 9440 14623
spec 14555 5 14556
subst 14598 14619 14599 14624 14625
subst 14598 14599 14587 14618 14626
= 14465 2552
refl 14463
law 14629
subst 14628 8919 9054 14493 14630
subst 14595 14596 14587 14627 14631
subst 14594 14463 14587 14632 14584
subst 14467 14590 14588 14593 14633
subst 14589 14464 14588 14634 14584
= 14451 2518
= 14450 1
* 542 1069
* 549 929
= 14639 1
* 5 8919
* 17 8925
= 14642 70
refl 14641
law 14644
subst 14643 8919 9054 14493 14645
* 2126 17
spec 9454 17 9455
* 8710 17
* 9334 127
= 14650 2246
refl 14649
law 14652
subst 14651 8710 2126 9440 14653
= 1 14650
spec 9466 17 9472
subst 14655 14649 14638 14656 14653
subst 14640 14649 14647 14654 14657
subst 14640 14647 14641 14648 14658
subst 14640 14641 14587 14646 14659
= 14450 3410
refl 14457
law 14662
subst 14661 69 1069 6611 14663
subst 14637 14638 14587 14660 14664
refl 14458
law 14666
subst 14636 14457 14587 14665 14667
subst 14462 14590 14588 14593 14668
subst 14462 14588 14464 14635 14669
subst 14462 14464 14459 14586 14670
mp 14460 14461 14671
intro 14672
mp 14455 14456 14673
intro 14674
mp 14449 4169 14675
intro 14676
gen 14677
mp 1592 4169 14678
intro 14679
dne 14680
mp 14440 4169 14681
intro 14682
gen 14683
mp 1595 4169 14684
intro 14685
dne 14686
mp 14432 4169 14687
intro 14688
gen 14689
mp 1644 4169 14690
intro 14691
dne 14692
intro 14693
intro 14694
gen 14695
gen 14696
gen 14697
gen 14698
mp 1651 14424 14699
intro 14700
spec 13187 1 4169
= 1621 1619
spec 13175 5 4169
+ 142 9122
= 1 14705
refl 1619
law 14707
subst 14706 1619 1621 4169 14708
mp 14703 14704 14709
intro 14710
mp 13177 14702 14711
intro 14712
mp 13189 4169 14713
intro 14714
gen 14715
mp 1624 4169 14716
intro 14717
dne 14718
mp 13180 4169 14719
intro 14720
gen 14721
mp 1627 4169 14722
intro 14723
dne 14724
intro 14725
gen 14726
gen 14727
gen 14728
mp 1641 14701 14729
intro 14730
= 14134 14425
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
= 14315 14433
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
+ 549 8473
= 14746 14442
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
+ 720 9384
+ 542 3792
= 14754 14755
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
* 720 148
+ 549 14763
= 14764 14442
imp 14765 89
all 14766
imp 14767 89
spec 14760 150 4169
* 549 150
+ 542 14770
* 549 25
+ 142 14772
= 14771 14773
spec 14766 25 4169
= 14764 1
+ 542 8925
+ 14777 9003
* 720 142
+ 549 14779
+ 14780 9423
= 14781 1
+ 394 9334
+ 14783 9003
+ 542 8859
+ 14785 9423
= 14786 1
+ 13192 9334
+ 542 9423
+ 14789 8859
= 14790 1
+ 14433 9334
+ 394 8473
+ 14793 8859
= 14794 1
+ 7496 142
+ 8598 14796
* 720 150
+ 394 14798
= 1 14799
= 14799 1
+ 8598 7496
+ 142 14802
+ 2200 7204
+ 394 14804
= 14805 1
+ 142 7496
+ 8598 14807
+ 394 7204
+ 2200 14809
+ 2200 1
= 14810 14811
spec 14591 7496 14592
refl 14808
law 14814
subst 14812 14807 14796 14813 14815
+ 394 14811
+ 2200 2518
= 14817 14818
+ 542 8
+ 5 2669
= 14820 14821
all 14822
spec 34 142 4169
spec 14823 8598 14824
spec 14819 7496 14825
subst 14806 14808 14797 14816 14826
= 14799 2518
= 14798 1
* 549 42
+ 5 127
* 720 14831
= 14832 1
+ 3410 9334
+ 8473 8859
= 14835 1
+ 8598 9334
+ 2200 8859
= 14838 14811
refl 14837
law 14840
subst 14839 9334 7496 9377 14841
+ 1 8859
= 14835 14843
spec 9360 1 9361
refl 14834
law 14846
subst 14844 3410 8598 14845 14847
subst 14836 14837 14802 14842 14848
* 720 8
+ 8473 3222
= 14850 14851
* 896 8
+ 9384 3792
= 14853 14854
all 14855
spec 74 549 4169
spec 14856 1 14857
spec 14852 17 14858
subst 14833 14834 14802 14849 14859
= 14798 3222
+ 1 127
= 128 14862
spec 15 17 4169
spec 14863 1 14864
refl 14772
law 14866
subst 14861 25 42 14865 14867
subst 14829 14830 14802 14860 14868
refl 14773
law 14870
subst 14828 14772 14802 14869 14871
subst 14801 14803 14797 14827 14872
subst 14800 14773 14797 14873 14871
+ 8598 142
+ 14875 7496
+ 2200 394
+ 14877 7204
= 14878 1
+ 14877 1
= 14880 14818
+ 9263 5
+ 14882 1
+ 9263 8
= 14883 14884
all 14885
spec 23 8598 4169
spec 14886 142 14887
spec 14881 7496 14888
subst 14879 14808 14797 14816 14889
+ 14875 9334
+ 14877 8859
= 14892 14880
refl 14891
law 14894
subst 14893 9334 7496 9377 14895
= 14794 14843
= 14793 1
+ 142 8598
spec 14591 8598 14592
= 14793 2518
refl 14433
law 14902
subst 14901 3410 8598 14845 14903
subst 14898 14899 14875 14900 14904
refl 14792
law 14906
subst 14897 14433 14875 14905 14907
subst 14795 14891 14876 14896 14908
subst 14795 14876 14797 14890 14909
subst 14795 14797 14773 14874 14910
= 14790 14843
refl 14788
law 14913
subst 14912 13192 14433 4169 14914
subst 14791 14792 14773 14911 14915
+ 7496 394
+ 2047 14917
= 1 14790
+ 2047 394
+ 14920 7496
+ 9241 542
+ 14922 7204
= 14923 1
+ 394 7496
+ 2047 14925
+ 542 7204
+ 9241 14927
+ 9241 1
= 14928 14929
= 2669 6767
spec 15 394 4169
spec 14931 7496 14932
refl 14926
law 14934
subst 14930 14925 14917 14933 14935
+ 14922 1
+ 9241 2669
= 14937 14938
* 127 896
+ 14940 5
+ 14941 1
+ 14940 8
= 14942 14943
all 14944
spec 23 2047 4169
spec 14945 394 14946
spec 14939 7496 14947
subst 14924 14926 14918 14936 14948
+ 14920 9334
+ 14922 8859
= 14951 14937
refl 14950
law 14953
subst 14952 9334 7496 9377 14954
= 14789 1
+ 394 2047
spec 14931 2047 14932
= 14789 2669
refl 13192
law 14960
subst 14959 9003 2047 9426 14961
subst 14956 14957 14920 14958 14962
subst 14912 13192 14920 14963 14914
subst 14791 14950 14921 14955 14964
subst 14791 14921 14918 14949 14965
subst 14919 14788 14918 14966 14914
+ 14917 2047
+ 7204 542
+ 14969 9241
= 14970 1
+ 7496 14920
+ 7204 14929
+ 7204 1
+ 9241 14974
= 14973 14975
+ 7207 8
+ 7207 1
+ 5 14978
= 14977 14979
all 14980
spec 34 7496 4169
spec 14981 2047 14982
spec 14976 394 14983
+ 7496 14957
+ 542 9241
+ 7204 14986
= 14987 14974
refl 14985
law 14989
subst 14988 14957 14920 14958 14990
+ 14969 1
+ 7204 2669
= 14992 14993
+ 7207 5
+ 14995 1
= 14996 14977
all 14997
spec 23 7496 4169
spec 14998 394 14999
spec 14994 2047 15000
subst 14971 14985 14972 14991 15001
subst 14971 14972 14918 14984 15002
+ 14917 9003
+ 14969 9423
= 15005 14992
refl 15004
law 15007
subst 15006 9003 2047 9426 15008
+ 1 9423
= 14786 15010
= 14785 1
= 14785 2669
refl 14783
law 15014
subst 15013 9334 7496 9377 15015
subst 15012 14925 14917 14933 15016
refl 14784
law 15018
subst 15011 14783 14917 15017 15019
subst 14787 15004 14968 15009 15020
subst 14787 14968 14918 15003 15021
subst 14787 14918 14788 14967 15022
subst 14787 14788 14773 14916 15023
= 14781 15010
refl 14778
law 15026
subst 15025 14777 14783 4169 15027
subst 14782 14784 14773 15024 15028
+ 14529 542
+ 2047 15030
= 1 14781
+ 15030 2047
* 142 720
+ 15034 549
+ 15035 9241
= 15036 1
+ 2047 542
+ 14529 15038
+ 15034 14929
+ 15034 1
+ 9241 15041
= 15040 15042
* 394 896
+ 15044 8
+ 15044 1
+ 5 15046
= 15045 15047
all 15048
spec 34 14529 4169
spec 15049 2047 15050
spec 15043 542 15051
+ 542 2047
+ 14529 15053
+ 549 9241
+ 15034 15055
= 15056 15041
spec 6780 2047 6781
refl 15054
law 15059
subst 15057 15053 15038 15058 15060
+ 15035 1
+ 15034 3366
= 15062 15063
+ 15044 5
+ 15065 1
= 15066 15045
all 15067
spec 23 14529 4169
spec 15068 542 15069
spec 15064 2047 15070
subst 15037 15054 15039 15061 15071
subst 15037 15039 15031 15052 15072
+ 15030 9003
+ 15035 9423
= 15075 15062
refl 15074
law 15077
subst 15076 9003 2047 9426 15078
= 14780 1
+ 542 14529
spec 6780 14529 6781
= 14780 3366
spec 9360 127 9361
refl 14777
law 15085
subst 15083 8925 14529 15084 15086
subst 15080 15081 15030 15082 15087
subst 15025 14777 15030 15088 15027
subst 14782 15074 15033 15079 15089
subst 14782 15033 15031 15073 15090
subst 15032 14778 15031 15091 15027
+ 2047 14529
+ 542 15093
+ 9241 15034
+ 549 15095
= 15096 1
+ 2047 15081
+ 549 15034
+ 9241 15099
= 15100 14929
refl 15098
law 15102
subst 15101 15081 15030 15082 15103
+ 549 14929
+ 9241 3366
= 15105 15106
+ 720 8
+ 5 3171
= 15108 15109
all 15110
spec 34 542 4169
spec 15111 2047 15112
spec 15107 14529 15113
subst 15097 15098 15031 15104 15114
= 14764 3366
= 14763 1
* 549 14831
+ 17 142
* 720 15119
= 15120 1
+ 9003 8925
+ 9423 14779
= 15123 1
+ 2047 8925
+ 9241 14779
= 15126 14929
refl 15125
law 15128
subst 15127 8925 14529 15084 15129
+ 1 14779
= 15123 15131
refl 15122
law 15133
subst 15132 9003 2047 9426 15134
subst 15124 15125 15093 15130 15135
* 720 25
+ 9423 3222
= 15137 15138
spec 14856 5 14857
spec 15139 127 15140
subst 15121 15122 15093 15136 15141
= 14763 3222
spec 14482 5 14483
refl 14770
law 15145
subst 15143 150 14831 15144 15146
subst 15117 15118 15093 15142 15147
refl 14771
law 15149
subst 15116 14770 15093 15148 15150
subst 14776 15094 15031 15115 15151
subst 14776 15031 14778 15092 15152
subst 14776 14778 14773 15029 15153
mp 14774 14775 15154
intro 15155
mp 14768 14769 15156
intro 15157
mp 14762 4169 15158
intro 15159
gen 15160
mp 14436 4169 15161
intro 15162
dne 15163
mp 14753 4169 15164
intro 15165
gen 15166
mp 14439 4169 15167
intro 15168
dne 15169
mp 14745 4169 15170
intro 15171
gen 15172
mp 1592 4169 15173
intro 15174
dne 15175
mp 14738 4169 15176
intro 15177
gen 15178
mp 1595 4169 15179
intro 15180
dne 15181
intro 15182
intro 15183
gen 15184
gen 15185
gen 15186
gen 15187
mp 1618 14731 15188
intro 15189
+ 127 161
= 1620 15191
imp 15192 89
all 15193
imp 15194 89
= 1620 161
imp 15196 89
all 15197
imp 15198 89
+ 142 5
= 1588 15200
imp 15201 89
all 15202
imp 15203 89
= 1588 142
imp 15205 89
all 15206
imp 15207 89
imp 15204 15208
imp 2461 15209
= 2719 18
imp 15211 89
all 15212
imp 15213 89
imp 15214 6584
imp 2762 15215
all 15216
spec 1572 127 4169
spec 15217 17 15218
spec 15210 163 15219
= 163 163
spec 15197 5 4169
mp 15221 15222 9941
intro 15223
mp 15199 15220 15224
= 268 1574
spec 15193 1 4169
= 761 1
= 1 15191
refl 1574
law 15230
subst 15229 1574 1575 4169 15231
+ 0 761
= 1 15233
= 15233 1
+ 0 2246
spec 3 2246 4169
= 15233 2
refl 1575
law 15239
subst 15238 268 2246 9921 15240
subst 15235 15236 2246 15237 15241
subst 15234 1575 2246 15242 15240
subst 15228 2246 1575 15243 9921
subst 15228 1575 1574 15232 15244
mp 15226 15227 15245
intro 15246
mp 15195 15225 15247
mp 1645 4169 15248
intro 15249
gen 15250
mp 1578 4169 15251
intro 15252
dne 15253
mp 272 4169 15254
intro 15255
gen 15256
mp 1581 4169 15257
intro 15258
dne 15259
intro 15260
gen 15261
gen 15262
mp 1585 15190 15263
intro 15264
+ 5 17
= 268 15266
imp 15267 89
all 15268
imp 15269 89
= 1620 18
imp 15271 89
all 15272
imp 15273 89
imp 15274 2602
imp 3332 15275
= 1588 18
imp 15277 89
all 15278
imp 15279 89
imp 15280 2461
imp 2564 15281
all 15282
spec 1567 17 4169
spec 15283 1 15284
spec 15276 5 15285
mp 1154 15286 4169
spec 13437 1 13438
subst 2602 8 13 15288 4169
mp 15270 15287 15289
intro 15290
intro 15291
gen 15292
gen 15293
gen 15294
mp 1573 15265 15295
intro 15296
= 1620 3463
imp 15298 89
all 15299
+ 10450 1
= 15301 142
imp 15302 89
all 15303
imp 15304 89
spec 102 142 4169
subst 2762 0 17 14016 15306
intro 15307
= 128 0
imp 15309 89
all 15310
imp 15311 89
spec 1480 17 4169
+ 127 142
+ 15314 1
+ 0 142
= 15315 15316
imp 15317 89
all 15318
imp 15319 89
+ 15200 1
+ 0 5
= 15321 15322
imp 15323 89
all 15324
imp 15325 89
= 143 0
imp 15327 89
all 15328
imp 15329 89
imp 15326 15330
+ 505 1
= 15332 18
imp 15333 89
all 15334
imp 15335 89
imp 15336 6239
all 15337
spec 181 17 4169
spec 15338 0 15339
spec 15331 127 15340
= 15301 15316
imp 15342 89
all 15343
imp 15344 89
= 15315 10450
imp 15346 89
all 15347
imp 15348 89
+ 142 394
+ 15350 1
= 15351 6759
imp 15352 89
all 15353
imp 15354 89
+ 6759 1
= 15356 5
imp 15357 89
all 15358
imp 15359 89
= 15351 5
imp 15361 89
all 15362
imp 15363 89
imp 15360 15364
imp 15355 15365
+ 0 127
+ 6760 1
= 15368 17
imp 15369 89
all 15370
imp 15371 89
= 15368 5
imp 15373 89
all 15374
imp 15375 89
imp 123 15376
imp 15372 15377
all 15378
+ 17 127
spec 140 15380 4169
spec 15379 3463 15381
spec 15366 15367 15382
= 15380 3463
= 15314 1
imp 15385 15364
spec 125 15380 4169
spec 15386 3463 15387
spec 14482 17 14483
refl 3463
law 15390
subst 10451 3463 15380 15389 15391
mp 15384 15388 15392
mp 15349 15383 15393
= 143 15316
imp 15395 89
all 15396
imp 15397 89
= 15356 394
imp 15399 89
all 15400
imp 15401 89
imp 5381 15360
imp 15402 15403
+ 6775 1
= 15405 17
imp 15406 89
all 15407
imp 15408 89
= 15405 5
imp 15410 89
all 15411
imp 15412 89
imp 123 15413
imp 15409 15414
all 15415
spec 140 3463 4169
spec 15416 127 15417
spec 15404 15367 15418
mp 15305 15419 4169
= 127 15367
= 142 1
imp 15422 5381
spec 125 127 4169
spec 15423 15367 15424
= 1 15316
spec 3 127 4169
refl 15367
law 15428
subst 15426 15367 127 15427 15429
mp 15421 15425 15430
mp 15398 15420 15431
mp 15345 15394 15432
mp 15320 15341 15433
mp 15312 15313 15434
mp 780 15308 15435
intro 15436
all 9804
imp 15438 89
= 15301 1586
imp 15440 89
all 15441
imp 15442 89
= 15356 8919
imp 15444 89
all 15445
imp 15446 89
= 9816 5
imp 15448 89
all 15449
imp 15450 89
imp 15451 15360
imp 15447 15452
spec 15416 1620 15417
spec 15453 127 15454
= 3463 1620
= 10450 1
imp 15457 15360
spec 125 3463 4169
spec 15458 1620 15459
= 1 1586
refl 1620
law 15462
subst 15461 1620 3463 4169 15463
mp 15456 15460 15464
mp 15443 15455 15465
all 9880
imp 15467 89
= 8692 9122
imp 15469 89
all 15470
imp 15471 89
= 9816 9127
imp 15473 89
all 15474
imp 15475 89
+ 9127 1
= 15477 5
imp 15478 89
all 15479
imp 15480 89
imp 15481 15451
imp 15476 15482
+ 8925 1
= 15484 17
imp 15485 89
all 15486
imp 15487 89
= 15484 5
imp 15489 89
all 15490
imp 15491 89
imp 123 15492
imp 15488 15493
all 15494
spec 140 1620 4169
spec 15495 761 15496
spec 15483 127 15497
= 2518 394
imp 15499 89
all 15500
imp 15501 89
= 2669 542
imp 15503 89
all 15504
imp 15505 89
= 9816 8710
imp 15507 89
all 15508
imp 15509 89
imp 123 15510
imp 15506 15511
= 3366 549
imp 15513 89
all 15514
imp 15515 89
+ 9334 1
= 15517 9003
imp 15518 89
all 15519
imp 15520 89
imp 123 15521
imp 15516 15522
all 15523
= 3171 127
imp 15525 89
all 15526
imp 15527 89
+ 9423 1
= 15529 163
imp 15530 89
all 15531
imp 15532 89
imp 123 15533
imp 15528 15534
all 15535
all 15536
spec 172 142 4169
spec 15537 142 15538
spec 15524 1 15539
spec 15512 5 15540
spec 107 142 4169
mp 15502 15541 15542
imp 302 294
spec 221 5 4169
spec 15544 1 15545
mp 215 15546 4169
mp 219 15543 15547
mp 15472 15498 15548
= 9122 1
imp 15550 15481
spec 125 761 4169
spec 15551 127 15552
mp 9316 15553 4169
mp 15468 15549 15554
mp 15439 15466 15555
mp 15305 15437 15556
mp 8747 4169 15557
intro 15558
= 2719 142
imp 15560 89
all 15561
imp 15562 89
spec 15561 1 4169
= 13173 10450
+ 1 8710
= 15566 13817
= 8710 142
imp 15567 15568
+ 1 9334
= 15570 13
= 9334 5
imp 15571 15572
all 15573
spec 46 1588 4169
spec 15574 127 15575
spec 15569 142 15576
= 14134 1
+ 9122 1588
+ 9127 8710
= 15580 1
* 394 25
* 542 150
= 15583 1
= 15583 2719
refl 15582
law 15586
subst 15585 25 5 4169 15587
subst 15584 1586 10450 4169 15588
= 1 15583
* 542 128
+ 9127 2719
= 15591 15592
* 549 8
+ 9003 3410
= 15594 15595
all 15596
spec 74 394 4169
spec 15597 17 15598
spec 15593 1 15599
subst 15590 15582 15579 15600 15587
subst 15581 15582 10450 15589 15601
= 14134 15566
= 1 9127
refl 9122
law 15605
subst 15604 9122 142 4169 15606
refl 13173
law 15608
subst 15603 142 9122 15607 15609
subst 15578 15579 10450 15602 15610
mp 15565 15577 15611
mp 8744 15564 15612
intro 15613
mp 15563 4169 15614
intro 15615
gen 15616
mp 122 4169 15617
intro 15618
dne 15619
mp 8747 4169 15620
intro 15621
mp 215 15559 15622
intro 15623
dne 15624
mp 8747 4169 15625
intro 15626
gen 15627
mp 15300 4169 15628
intro 15629
dne 15630
mp 3332 4169 15631
intro 15632
gen 15633
mp 271 4169 15634
intro 15635
dne 15636
intro 15637
intro 15638
gen 15639
gen 15640
gen 15641
mp 1568 15297 15642
intro 15643
mp 1543 4169 4169
intro 15645
intro 15646
mp 1545 4169 15647
intro 15648
dne 15649
mp 298 4169 4169
intro 15651
intro 15652
mp 1542 15650 15653
intro 15654
dne 15655
mp 298 4169 15656
mp 1545 4169 14185
intro 15658
dne 15659
mp 446 4169 15660
mp 3121 4169 4169
intro 15662
intro 15663
mp 3123 8903 15664
intro 15665
dne 15666
spec 3120 1 15667
mp 527 15668 4169
mp 446 15669 4169
intro 15670
intro 15671
gen 15672
mp 1549 15661 15673
intro 15674
mp 1552 15657 15675
intro 15676
intro 15677
gen 15678
gen 15679
gen 15680
mp 1559 15644 15681
intro 15682
imp 1514 89
all 15684
imp 15685 89
imp 13365 89
all 15687
imp 15688 89
spec 15687 1 4169
imp 791 13365
imp 766 13390
all 15692
imp 13483 13416
all 15694
all 15695
spec 1518 127 4169
spec 15696 17 15697
spec 15693 5 15698
spec 15691 1 15699
mp 822 15700 4169
mp 1514 15690 15701
intro 15702
mp 15689 4169 15703
intro 15704
gen 15705
mp 1493 4169 15706
intro 15707
dne 15708
mp 15686 4169 15709
intro 15710
gen 15711
mp 1496 13921 15712
intro 15713
dne 15714
mp 1535 4169 15715
intro 15716
= 5 5
imp 206 15718
+ 59 17
= 15720 17
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 201 15725
imp 15726 89
imp 259 15727
imp 15728 89
imp 15719 15729
imp 15730 89
spec 1533 5 4169
intro 8156
mp 15719 4169 15733
mp 15728 15734 13983
intro 15735
mp 15731 15732 15736
intro 15737
mp 1535 4169 15738
intro 15739
mp 207 15717 15740
intro 15741
dne 15742
gen 15743
gen 15744
mp 1537 15683 15745
intro 15746
mp 1502 4169 14020
mp 453 4169 14011
spec 1505 5 4169
mp 821 4169 13498
intro 15751
dne 15752
mp 819 15750 15753
intro 15754
mp 1507 15749 15755
intro 15756
intro 15757
mp 1511 15748 15758
intro 15759
intro 15760
gen 15761
gen 15762
gen 15763
gen 15764
mp 1519 15747 15765
intro 15766
spec 367 1 4169
mp 259 15768 4169
imp 807 89
all 15770
imp 15771 89
imp 13300 89
all 15773
imp 15774 89
subst 1399 5 208 4169 8156
= 7 183
imp 15777 89
all 15778
imp 15779 89
+ 13725 5
= 15781 142
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 15780 15786
imp 15787 89
imp 15788 89
all 15789
spec 330 1 4169
spec 329 17 15791
+ 13737 1
= 15793 394
imp 15794 89
imp 12961 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
= 7 593
imp 15804 89
all 15805
imp 15806 89
+ 598 1
= 15808 542
imp 15809 89
imp 15807 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
spec 15816 1 4169
imp 616 15783
imp 15820 89
spec 15798 5 4169
mp 616 4169 4169
mp 15782 15823 4169
intro 15824
mp 15821 15822 15825
intro 15826
mp 15800 15819 15827
intro 15828
mp 15818 4169 15829
intro 15830
gen 15831
mp 15784 4169 15832
intro 15833
dne 15834
intro 15835
mp 15785 4169 4169
intro 15837
intro 15838
mp 15787 4169 15839
intro 15840
dne 15841
mp 15785 15836 15842
intro 15843
mp 15780 4169 4169
intro 15845
intro 15846
mp 15787 4169 15847
intro 15848
dne 15849
mp 15780 15844 15850
intro 15851
mp 15788 15852 4169
mp 15803 4169 15853
intro 15854
gen 15855
mp 15790 15792 15856
intro 15857
dne 15858
subst 15775 208 5 15776 15859
mp 15772 4169 15860
intro 15861
gen 15862
mp 211 15769 15863
intro 15864
dne 15865
intro 15866
gen 15867
gen 15868
mp 1500 15767 15869
intro 15870
mp 102 4169 12492
spec 92 1 4169
mp 92 4169 15873
intro 4169
intro 15875
gen 15876
mp 1484 15874 15877
intro 15878
mp 1487 15872 15879
intro 15880
gen 15881
mp 1491 15871 15882
intro 15883
spec 228 0 5321
mp 1479 15885 4169
mp 112 15886 10344
intro 15887
gen 15888
mp 1481 15884 15889
intro 15890
mp 2602 10210 4169
mp 1154 15892 4169
intro 15893
intro 15894
intro 15895
gen 15896
gen 15897
gen 15898
gen 15899
mp 3348 15891 15900
intro 15901
subst 9957 48 5 4169 9954
subst 768 48 0 9958 15903
mp 781 4169 15904
intro 15905
gen 15906
mp 1336 4169 15907
intro 15908
dne 15909
intro 15910
gen 15911
mp 1339 15902 15912
intro 15913
imp 12693 89
all 15915
imp 15916 89
imp 9002 123
imp 15917 15918
imp 3879 15919
imp 3221 15920
imp 2718 15921
imp 3702 15922
imp 12731 89
all 15924
imp 15925 89
imp 3932 123
imp 15926 15927
imp 4099 15928
imp 3791 15929
imp 3149 15930
imp 3928 15931
all 15932
imp 5358 3781
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15938 4351
imp 15939 89
imp 15940 89
imp 5439 15941
imp 15942 89
imp 15943 89
imp 5344 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 4343 2992
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 2560 4279
imp 4272 15955
imp 15956 89
imp 15954 15957
imp 15958 89
imp 15959 89
imp 2990 15960
imp 15961 89
imp 15962 89
imp 4328 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
= 3410 127
imp 15969 89
all 15970
imp 15971 89
imp 15972 123
imp 15968 15973
imp 15949 15974
imp 1760 15975
imp 3221 15976
imp 4184 15977
all 15978
all 15979
imp 4512 2753
imp 15981 89
imp 15982 89
all 15983
imp 15984 89
imp 2718 4482
imp 4475 15986
imp 15987 89
imp 15985 15988
imp 15989 89
imp 15990 89
imp 3054 15991
imp 15992 89
imp 15993 89
imp 4497 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 4547 2992
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 7192
imp 16005 89
imp 16006 89
imp 2990 16007
imp 16008 89
imp 16009 89
imp 4532 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 16015 3104
imp 15999 16016
imp 1760 16017
imp 2560 16018
imp 4387 16019
all 16020
all 16021
all 16022
spec 3113 542 4169
spec 16023 127 16024
spec 15980 394 16025
spec 15933 1 16026
spec 15923 17 16027
mp 3147 16028 4169
mp 2560 16029 4169
mp 3149 16030 4169
mp 3312 16031 4169
mp 3241 16032 4169
imp 3140 13052
all 16034
imp 16035 89
imp 1777 16036
imp 16037 89
imp 16038 89
imp 3161 16039
imp 16040 89
imp 16041 3161
imp 3695 1538
all 16043
imp 16044 89
imp 298 16045
imp 16046 89
imp 16047 89
imp 3140 16048
imp 16049 89
imp 16050 3140
all 16051
spec 3117 394 4169
spec 16052 142 16053
spec 16042 127 16054
mp 3170 16055 4169
mp 3153 16033 16056
mp 294 5322 16057
imp 12680 3259
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 16063 3868
imp 16064 89
imp 16065 89
imp 4101 16066
imp 16067 89
imp 16068 89
imp 12666 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 665
imp 3441 398
all 16076
all 16075
imp 16077 16078
imp 16078 16077
imp 16080 89
imp 16079 16081
imp 713 3195
all 16083
all 16084
imp 16085 2066
imp 16086 89
imp 16087 89
imp 1966 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 1777
all 16097
imp 4115 3211
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 16103 4088
imp 16104 89
imp 16105 89
imp 6007 16106
imp 16107 89
imp 16108 89
imp 4100 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 123
all 16115
imp 16098 16116
imp 16116 16098
imp 16118 89
imp 16117 16119
imp 16120 89
imp 2718 16121
imp 3702 16122
imp 713 3748
all 16124
all 16125
imp 16126 2066
imp 16127 89
imp 16128 89
imp 1966 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 446
all 16138
imp 15968 123
all 16140
imp 16139 16141
imp 16141 16139
imp 16143 89
imp 16142 16144
imp 16145 89
imp 1340 16146
imp 3928 16147
all 16148
spec 3022 542 4169
spec 16149 127 16150
spec 16123 17 16151
mp 3147 16152 4169
mp 2560 16153 4169
mp 16079 4169 4169
intro 16155
intro 16156
mp 16082 16154 16157
intro 16158
dne 16159
imp 3945 9222
= 70 896
imp 16162 89
all 16163
imp 16164 89
imp 3695 446
imp 3921 16166
all 16167
imp 16168 89
imp 8850 16169
imp 16170 89
imp 16171 89
imp 16165 16172
imp 16173 89
imp 16174 6629
all 16175
= 70 903
imp 16177 89
all 16178
imp 16179 89
imp 4177 3119
all 16181
imp 16182 89
imp 2786 16183
imp 16184 89
imp 16185 89
imp 16180 16186
imp 16187 89
imp 16188 6639
all 16189
all 16190
spec 3131 542 4169
spec 16191 394 16192
spec 16176 142 16193
spec 16161 1 16194
mp 9229 16195 4169
imp 3209 3140
imp 15926 5381
all 16198
all 16197
imp 16200 16199
imp 16199 16200
imp 16202 89
imp 16201 16203
imp 16137 3695
all 16205
imp 11771 89
all 16207
imp 16208 89
imp 16209 123
all 16210
imp 16206 16211
imp 16211 16206
imp 16213 89
imp 16212 16214
imp 16215 89
imp 3791 16216
imp 3928 16217
imp 11413 446
all 16219
imp 16015 123
all 16221
imp 16220 16222
imp 16222 16220
imp 16224 89
imp 16223 16225
imp 16226 89
imp 1340 16227
imp 4184 16228
all 16229
spec 3022 549 4169
spec 16230 542 16231
spec 16218 127 16232
mp 3702 16233 4169
mp 3221 16234 4169
mp 16202 4169 4169
intro 16236
intro 16237
mp 16204 16235 16238
intro 16239
dne 16240
imp 10668 3999
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16246 4018
imp 16247 89
imp 16248 89
imp 7168 16249
imp 16250 89
imp 16251 89
imp 10654 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 10783 4263
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16262 4282
imp 16263 89
imp 16264 89
imp 6783 16265
imp 16266 89
imp 16267 89
imp 10769 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16209 13701
imp 16273 16274
imp 4547 4466
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 16280 4485
imp 16281 89
imp 16282 89
imp 6910 16283
imp 16284 89
imp 16285 89
imp 4532 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 119
imp 6235 16292
all 16293
imp 4695 2992
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 6060
imp 16300 89
imp 16301 89
imp 2524 16302
imp 16303 89
imp 16304 89
imp 4680 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 6071 119
imp 16310 16311
all 16312
all 16313
spec 3044 720 4169
spec 16314 549 16315
spec 16294 142 16316
spec 16275 1 16317
mp 16257 16318 4169
mp 15926 16319 4169
subst 5462 142 1 16320 15542
intro 16321
gen 16322
mp 16199 16241 16323
spec 16197 1 16324
mp 3441 16325 4169
mp 3161 16196 16326
imp 3209 3161
imp 4115 3781
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 16333 4053
imp 16334 89
imp 16335 89
imp 4329 16336
imp 16337 89
imp 16338 89
imp 4100 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 5381
all 16345
all 16328
imp 16347 16346
imp 16346 16347
imp 16349 89
imp 16348 16350
imp 16137 3140
all 16352
imp 11830 89
all 16354
imp 16355 89
imp 16356 123
all 16357
imp 16353 16358
imp 16358 16353
imp 16360 89
imp 16359 16361
imp 16362 89
imp 3221 16363
imp 3928 16364
spec 16230 394 16231
spec 16365 127 16366
mp 3702 16367 4169
mp 3149 16368 4169
mp 16349 4169 4169
intro 16370
intro 16371
mp 16351 16369 16372
intro 16373
dne 16374
imp 10700 89
all 16376
imp 16377 89
imp 4261 3999
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 4316
imp 16384 89
imp 16385 89
imp 7168 16386
imp 16387 89
imp 16388 89
imp 4207 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 16356 15422
imp 16394 16395
imp 4547 4263
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 16401 4520
imp 16402 89
imp 16403 89
imp 4716 16404
imp 16405 89
imp 16406 89
imp 4532 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16412 119
imp 4531 16413
all 16414
spec 16314 542 16315
spec 16415 127 16416
spec 16396 1 16417
mp 16378 16418 4169
mp 16344 16419 4169
subst 5462 127 1 16420 4169
intro 16421
gen 16422
mp 16346 16375 16423
spec 16328 1 16424
mp 3441 16425 4169
mp 1777 16327 16426
intro 16427
gen 16428
mp 16077 16160 16429
spec 16075 1 16430
mp 3312 16431 4169
mp 136 16058 16432
intro 16433
intro 16434
intro 16435
intro 16436
intro 16437
intro 16438
intro 16439
intro 16440
intro 16441
gen 16442
gen 16443
gen 16444
gen 16445
gen 16446
gen 16447
gen 16448
mp 3328 15914 16449
intro 16450
intro 15672
gen 16452
gen 16453
gen 16454
gen 16455
mp 3132 16451 16456
intro 16457
intro 15660
gen 16459
gen 16460
gen 16461
mp 3118 16458 16462
intro 16463
imp 3615 136
imp 2454 527
all 16466
all 16465
imp 16467 16468
imp 16468 16467
imp 16470 89
imp 16469 16471
imp 1204 7685
imp 3161 16473
all 16474
imp 16475 89
imp 2717 16476
imp 16477 89
imp 713 2692
all 16479
all 16480
imp 16481 2066
imp 16482 89
imp 16483 89
imp 1966 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 398
all 16493
imp 3293 3259
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16499 3267
imp 16500 89
imp 16501 89
imp 4101 16502
imp 16503 89
imp 16504 89
imp 3279 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 16510 123
all 16511
imp 16494 16512
imp 16512 16494
imp 16514 89
imp 16513 16515
imp 16516 89
imp 2560 16517
imp 16478 16518
imp 713 3388
all 16520
all 16521
imp 16522 2066
imp 16523 89
imp 16524 89
imp 1966 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16533 446
all 16534
imp 12680 2992
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 2560 3797
imp 3790 16541
imp 16542 89
imp 16540 16543
imp 16544 89
imp 16545 89
imp 2990 16546
imp 16547 89
imp 16548 89
imp 12666 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16554 123
all 16555
imp 16535 16556
imp 16556 16535
imp 16558 89
imp 16557 16559
imp 16560 89
imp 1340 16561
imp 3147 16562
all 16563
spec 3022 142 4169
spec 16564 17 16565
spec 16519 5 16566
mp 3052 16567 4169
mp 1760 16568 4169
mp 16469 4169 4169
intro 16570
intro 16571
mp 16472 16569 16572
intro 16573
dne 16574
imp 8823 8757
spec 1158 1 4169
spec 1157 142 16577
spec 16576 127 16578
imp 3068 1777
imp 12662 89
all 16581
imp 16582 89
imp 16583 665
all 16584
all 16580
imp 16586 16585
imp 16585 16586
imp 16588 89
imp 16587 16589
imp 16533 3161
all 16591
imp 15917 123
all 16593
imp 16592 16594
imp 16594 16592
imp 16596 89
imp 16595 16597
imp 16598 89
imp 3149 16599
imp 3147 16600
imp 16096 446
all 16602
imp 4115 2992
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 2560 4015
imp 4008 16609
imp 16610 89
imp 16608 16611
imp 16612 89
imp 16613 89
imp 2990 16614
imp 16615 89
imp 16616 89
imp 4100 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 123
all 16623
imp 16603 16624
imp 16624 16603
imp 16626 89
imp 16625 16627
imp 16628 89
imp 1340 16629
imp 3702 16630
all 16631
spec 3022 394 4169
spec 16632 142 16633
spec 16601 17 16634
mp 16478 16635 4169
mp 2718 16636 4169
mp 16588 4169 4169
intro 16638
intro 16639
mp 16590 16637 16640
intro 16641
dne 16642
imp 3175 2675
imp 11457 3768
imp 16645 89
imp 16646 89
imp 1966 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 16655 3211
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16660 3230
imp 16661 89
imp 16662 89
imp 11785 16663
imp 16664 89
imp 16665 89
imp 16644 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 10403 3781
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
imp 16676 3800
imp 16677 89
imp 16678 89
imp 11710 16679
imp 16680 89
imp 16681 89
imp 10387 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 15917 15422
imp 16687 16688
imp 4080 3999
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16694 4018
imp 16695 89
imp 16696 89
imp 5560 16697
imp 16698 89
imp 16699 89
imp 4065 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 15926 119
imp 16705 16706
all 16707
imp 5358 2992
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 15957
imp 16714 89
imp 16715 89
imp 2524 16716
imp 16717 89
imp 16718 89
imp 5344 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 15968 119
imp 16724 16725
all 16726
all 16727
spec 3044 542 4169
spec 16728 394 16729
spec 16708 127 16730
spec 16689 1 16731
mp 16671 16732 4169
mp 16583 16733 4169
subst 5381 127 1 16734 6392
intro 16735
gen 16736
mp 16585 16643 16737
spec 16580 1 16738
mp 2454 16739 4169
mp 398 16579 16740
mp 15208 16741 4169
intro 16742
gen 16743
mp 16467 16575 16744
spec 16465 1 16745
mp 3103 16746 4169
intro 16747
intro 16748
intro 16749
intro 16750
intro 16751
intro 16752
gen 16753
gen 16754
gen 16755
gen 16756
gen 16757
mp 3114 16464 16758
intro 16759
= 2552 394
imp 16761 89
imp 2706 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 6584 89
imp 2718 16768
imp 2717 16769
imp 16770 89
imp 16767 16771
imp 16772 89
imp 16773 89
imp 2676 16774
imp 16775 89
imp 16776 89
imp 2674 16777
imp 16778 89
= 2246 542
imp 16780 89
imp 12612 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 15972 89
imp 3149 16787
imp 3136 16788
imp 16789 89
imp 16786 16790
imp 16791 89
imp 16792 89
imp 9498 16793
imp 16794 89
imp 16795 89
imp 12598 16796
imp 16797 89
imp 3402 3259
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 16803 3573
imp 16804 89
imp 16805 89
imp 3372 16806
imp 16807 89
imp 16808 89
imp 3371 16809
imp 16810 89
imp 16811 10024
imp 16798 16812
imp 3175 3148
imp 3177 3148
imp 4213 3195
all 16816
all 16817
imp 16818 4250
imp 16819 89
imp 16820 89
imp 1966 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
= 8942 549
imp 16830 89
imp 16829 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
= 3222 142
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 3221 16841
imp 3220 16842
imp 16843 89
imp 16836 16844
imp 16845 89
imp 16846 89
imp 16815 16847
imp 16848 89
imp 16849 89
imp 16814 16850
imp 16851 89
imp 12662 10042
imp 16852 16853
all 16854
imp 3724 3177
imp 3726 3177
imp 4416 3748
all 16858
all 16859
imp 16860 4453
imp 16861 89
imp 16862 89
imp 1966 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
imp 16871 10603
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 10616
imp 16877 89
imp 16878 89
imp 16857 16879
imp 16880 89
imp 16881 89
imp 16856 16882
imp 16883 89
imp 12693 6769
imp 16884 16885
all 16886
all 16887
spec 12736 127 12792
spec 16888 5 16889
spec 16855 17 16890
spec 16813 1 16891
mp 16779 16892 4169
mp 3081 16893 4169
mp 10008 4169 16894
intro 16895
gen 16896
mp 3083 4169 16897
intro 16898
dne 16899
mp 37 4169 16900
intro 16901
gen 16902
mp 3038 4169 16903
intro 16904
dne 16905
intro 16906
intro 16907
gen 16908
gen 16909
gen 16910
gen 16911
mp 3045 16760 16912
intro 16913
imp 2673 89
imp 6758 15422
imp 5381 16916
spec 229 127 4169
spec 16917 5 16918
imp 2706 1777
all 16920
imp 16921 2503
imp 2503 16921
imp 16923 89
imp 16922 16924
imp 2751 2752
all 16926
imp 3441 3258
all 16928
imp 12612 3161
all 16930
imp 16931 13696
imp 13696 16931
imp 16933 89
imp 16932 16934
imp 16935 89
imp 3451 16936
imp 16929 16937
imp 3149 16938
imp 3136 16939
imp 3293 3210
all 16941
imp 16829 3140
all 16943
imp 16944 4570
imp 4570 16944
imp 16946 89
imp 16945 16947
imp 16948 89
imp 3227 16949
imp 16942 16950
imp 3221 16951
imp 3220 16952
all 16953
imp 12680 2455
all 16955
imp 16871 527
all 16957
= 3366 17
imp 16959 89
all 16960
imp 16961 89
imp 16958 16962
imp 16962 16958
imp 16964 89
imp 16963 16965
imp 16966 89
imp 3797 16967
imp 16956 16968
imp 1760 16969
imp 3790 16970
all 16971
all 16972
imp 4115 2455
all 16974
imp 4045 527
all 16976
imp 16977 2503
imp 2503 16977
imp 16979 89
imp 16978 16980
imp 16981 89
imp 4015 16982
imp 16975 16983
imp 1760 16984
imp 4008 16985
all 16986
all 16987
all 16988
spec 2516 394 4169
spec 16989 127 16990
spec 16973 142 16991
spec 16954 5 16992
spec 16940 1 16993
imp 5583 89
imp 16995 8980
spec 589 394 4169
spec 16996 51 16997
mp 16915 16998 4169
mp 2717 16994 16999
mp 2718 17000 4169
imp 3581 16929
imp 12662 16942
all 17003
imp 12680 2589
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
imp 1760 3797
imp 3790 17010
imp 17011 89
imp 17009 17012
imp 17013 89
imp 17014 89
imp 782 17015
imp 17016 89
imp 17017 89
imp 12666 17018
imp 17019 89
imp 17020 16956
all 17021
all 17022
spec 2619 394 4169
spec 17023 142 17024
spec 17004 5 17025
spec 17002 1 17026
mp 2774 17027 4169
mp 16927 17001 17028
imp 3581 3572
imp 12662 3229
all 17031
imp 17020 17011
all 17033
all 17034
spec 2624 394 4169
spec 17035 142 17036
spec 17032 5 17037
spec 17030 1 17038
mp 2774 17039 4169
mp 2717 17040 16999
mp 2718 17041 4169
mp 2763 17029 17042
mp 16922 4169 4169
intro 17044
intro 17045
mp 16925 17043 17046
intro 17047
dne 17048
imp 12625 16931
imp 3293 3140
all 17051
imp 12662 17052
all 17053
imp 12680 527
all 17055
imp 17020 17056
all 17057
all 17058
spec 2631 394 4169
spec 17059 142 17060
spec 17054 127 17061
spec 17050 17 17062
mp 2735 17063 4169
mp 16921 17049 17064
mp 2503 16919 17065
imp 2751 1777
all 17067
imp 17068 12866
imp 12866 17068
imp 17070 89
imp 17069 17071
imp 2706 2707
all 17073
imp 12612 3258
all 17075
imp 3441 3161
all 17077
imp 17078 13692
imp 13692 17078
imp 17080 89
imp 17079 17081
imp 17082 89
imp 3451 17083
imp 17076 17084
imp 3149 17085
imp 3136 17086
imp 16200 2503
imp 2503 16200
imp 17089 89
imp 17088 17090
imp 17091 89
imp 3227 17092
imp 16942 17093
imp 3221 17094
imp 3220 17095
all 17096
imp 3779 527
all 17098
imp 17099 6239
imp 6239 17099
imp 17101 89
imp 17100 17102
imp 17103 89
imp 3797 17104
imp 16956 17105
imp 1760 17106
imp 3790 17107
all 17108
all 17109
spec 16989 5 16990
spec 17110 142 17111
spec 17097 127 17112
spec 17087 17 17113
mp 2717 17114 16999
mp 2718 17115 4169
imp 12625 17076
spec 17004 127 17025
spec 17117 17 17118
mp 2735 17119 4169
mp 17074 17116 17120
imp 12625 3572
spec 17032 127 17037
spec 17122 17 17123
mp 2735 17124 4169
mp 2717 17125 16999
mp 2718 17126 4169
mp 2724 17121 17127
mp 17069 4169 4169
intro 17129
intro 17130
mp 17072 17128 17131
intro 17132
dne 17133
imp 3581 17078
spec 17054 5 17061
spec 17135 1 17136
mp 2774 17137 4169
mp 17068 17134 17138
mp 12866 17066 17139
mp 767 4169 17140
intro 17141
imp 2751 2641
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
imp 2647 2763
imp 2717 17148
imp 17149 89
imp 17147 17150
imp 17151 89
imp 17152 89
imp 2639 17153
imp 17154 89
imp 17155 89
imp 2736 17156
imp 17157 89
imp 2638 780
imp 3441 2641
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 2647 3451
imp 3136 17165
imp 17166 89
imp 17164 17167
imp 17168 89
imp 17169 89
imp 17159 17170
imp 17171 89
imp 17172 89
imp 3427 17173
imp 17174 89
imp 17175 780
imp 3293 2641
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 2647 3227
imp 3220 17182
imp 17183 89
imp 17181 17184
imp 17185 89
imp 17186 89
imp 2639 17187
imp 17188 89
imp 17189 89
imp 3279 17190
imp 17191 89
imp 17192 781
all 17193
spec 2662 394 4169
spec 17194 5 17195
spec 17176 1 17196
imp 206 780
= 2552 5
imp 17199 89
imp 3441 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 207 3415
imp 3136 17206
imp 17207 89
imp 17205 17208
imp 17209 89
imp 17210 89
imp 17198 17211
imp 17212 89
imp 17213 89
imp 3427 17214
imp 17215 89
subst 17216 142 0 4169 4169
mp 17158 17197 17217
subst 1399 5 0 17218 8156
imp 2638 1713
imp 12486 89
imp 2706 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 2647 2724
imp 2717 17227
imp 17228 89
imp 17226 17229
imp 17230 89
imp 17231 89
imp 17220 17232
imp 17233 89
imp 17234 89
imp 2674 17235
imp 17236 89
imp 2638 2675
imp 12612 2641
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 17167
imp 17244 89
imp 17245 89
imp 17238 17246
imp 17247 89
imp 17248 89
imp 12598 17249
imp 17250 89
imp 17251 2675
spec 17194 127 17195
spec 17252 17 17253
imp 206 2675
= 8942 5
imp 17256 89
imp 12612 17257
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
= 3410 142
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 207 17267
imp 3136 17268
imp 17269 89
imp 17262 17270
imp 17271 89
imp 17272 89
imp 17255 17273
imp 17274 89
imp 17275 89
imp 12598 17276
imp 17277 89
subst 17278 142 0 4169 4169
mp 17237 17254 17279
subst 15422 0 5 17219 17280
mp 767 4169 17281
intro 17282
mp 2718 17142 17283
intro 17284
dne 17285
mp 767 4169 17286
intro 17287
imp 3581 3427
imp 12662 3279
all 17290
imp 17020 12666
all 17292
all 17293
spec 2667 394 4169
spec 17294 142 17295
spec 17291 5 17296
spec 17289 1 17297
mp 2774 17298 4169
mp 2673 17299 4169
subst 1399 5 0 17300 8156
imp 12625 12598
spec 17291 127 17296
spec 17302 17 17303
mp 2735 17304 4169
mp 2673 17305 4169
subst 15422 0 5 17301 17306
mp 767 4169 17307
intro 17308
mp 16915 17288 17309
intro 17310
dne 17311
intro 17312
intro 17313
gen 17314
gen 17315
gen 17316
gen 17317
gen 17318
gen 17319
mp 2782 16914 17320
intro 17321
mp 2587 4169 4169
intro 17323
mp 2605 4169 4169
intro 17325
intro 17326
mp 2607 4169 17327
intro 17328
dne 17329
mp 2605 17324 17330
intro 17331
mp 2594 4169 4169
intro 17333
intro 17334
mp 2607 4169 17335
intro 17336
dne 17337
mp 2594 17332 17338
intro 17339
mp 2608 4169 4169
intro 17341
intro 17342
mp 2610 4169 17343
intro 17344
dne 17345
mp 2608 17340 17346
intro 17347
mp 2610 4169 10175
intro 17349
dne 17350
mp 782 17348 17351
intro 17352
mp 2611 4169 4169
intro 17354
intro 17355
mp 2613 4169 17356
intro 17357
dne 17358
mp 2611 17353 17359
intro 17360
mp 2588 4169 4169
intro 17362
intro 17363
mp 2613 4169 17364
intro 17365
dne 17366
mp 2588 17361 17367
intro 17368
mp 2614 17369 4169
intro 17370
intro 17371
gen 17372
gen 17373
gen 17374
gen 17375
mp 2668 17322 17376
intro 17377
mp 2638 4169 6526
intro 17379
mp 2650 4169 4169
intro 17381
intro 17382
mp 2652 4169 17383
intro 17384
dne 17385
mp 2650 17380 17386
intro 17387
mp 2646 4169 4169
intro 17389
intro 17390
mp 2652 4169 17391
intro 17392
dne 17393
mp 2646 17388 17394
intro 17395
mp 2653 4169 4169
intro 17397
intro 17398
mp 2655 4169 17399
intro 17400
dne 17401
mp 2653 17396 17402
intro 17403
mp 2639 4169 4169
intro 17405
intro 17406
mp 2655 4169 17407
intro 17408
dne 17409
mp 2639 17404 17410
intro 17411
mp 2656 4169 4169
intro 17413
intro 17414
mp 2658 4169 17415
intro 17416
dne 17417
mp 2656 17412 17418
intro 17419
mp 2637 4169 4169
intro 17421
intro 17422
mp 2658 4169 17423
intro 17424
dne 17425
mp 2637 17420 17426
intro 17427
mp 2659 17428 4169
intro 17429
gen 17430
gen 17431
gen 17432
mp 2663 17378 17433
intro 17434
spec 525 5 4169
imp 2551 2553
imp 2735 17437
imp 12612 3404
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 3418
imp 17444 89
imp 17445 89
imp 9498 17446
imp 17447 89
imp 17448 89
imp 12598 17449
imp 17450 89
imp 2706 2752
imp 17451 17452
all 17453
imp 3257 10584
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 17459 10593
imp 17460 89
imp 17461 89
imp 4066 17462
imp 17463 89
imp 17464 89
imp 3242 17465
imp 17466 89
imp 3599 3258
imp 17467 17468
all 17469
all 17470
imp 3860 2554
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 8551 89
imp 2560 17477
imp 3790 17478
imp 17479 89
imp 17476 17480
imp 17481 89
imp 17482 89
imp 2524 17483
imp 17484 89
imp 17485 89
imp 3846 17486
imp 17487 89
imp 3293 2455
imp 17488 17489
all 17490
all 17491
all 17492
spec 2582 142 4169
spec 17493 127 17494
spec 17471 17 17495
spec 17454 5 17496
spec 17438 1 17497
mp 2576 17498 4169
mp 2412 17499 4169
mp 2455 17436 17500
intro 17501
intro 17502
gen 17503
intro 17504
gen 17505
gen 17506
gen 17507
gen 17508
mp 2632 17435 17509
intro 17510
imp 2412 298
all 17512
imp 2751 2589
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 1760 2763
imp 2717 17519
imp 17520 89
imp 17518 17521
imp 17522 89
imp 17523 89
imp 782 17524
imp 17525 89
imp 17526 89
imp 2736 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 136
all 17533
imp 17513 17534
imp 17534 17513
imp 17536 89
imp 17535 17537
imp 17538 89
imp 207 17539
imp 2598 17540
imp 2454 298
all 17542
imp 3599 2589
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 1760 3451
imp 3136 17549
imp 17550 89
imp 17548 17551
imp 17552 89
imp 17553 89
imp 782 17554
imp 17555 89
imp 17556 89
imp 3585 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17562 136
all 17563
imp 17543 17564
imp 17564 17543
imp 17566 89
imp 17565 17567
imp 17568 89
imp 207 17569
imp 2424 17570
all 17571
spec 2972 17 4169
spec 17572 1 17573
spec 17541 5 17574
mp 1861 4169 4169
intro 17576
intro 17577
mp 1866 4169 17578
intro 17579
dne 17580
mp 1861 17575 17581
mp 1340 17582 4169
intro 17583
intro 17584
gen 17585
gen 17586
gen 17587
mp 3023 17511 17588
intro 17589
imp 3068 2991
all 17591
imp 3731 2692
all 17593
all 17594
imp 17595 3768
imp 17596 89
imp 17597 89
imp 1966 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 398
all 17607
imp 17608 13696
imp 13696 17608
imp 17610 89
imp 17609 17611
imp 17612 89
imp 2763 17613
imp 17592 17614
imp 2560 17615
imp 2717 17616
imp 3599 2752
all 17618
imp 4213 3388
all 17620
all 17621
imp 17622 4250
imp 17623 89
imp 17624 89
imp 1966 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 1777
all 17634
imp 17635 4570
imp 4570 17635
imp 17637 89
imp 17636 17638
imp 17639 89
imp 3451 17640
imp 17619 17641
imp 2718 17642
imp 3136 17643
all 17644
all 17489
imp 4416 3195
all 17647
all 17648
imp 17649 4453
imp 17650 89
imp 17651 89
imp 1966 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17660 527
all 17661
imp 17662 16962
imp 16962 17662
imp 17664 89
imp 17663 17665
imp 17666 89
imp 3227 17667
imp 17646 17668
imp 1760 17669
imp 3220 17670
all 17671
all 17672
imp 3826 527
all 17674
imp 17675 2503
imp 2503 17675
imp 17677 89
imp 17676 17678
imp 17679 89
imp 3797 17680
imp 16956 17681
imp 1760 17682
imp 3790 17683
all 17684
all 17685
all 17686
spec 2516 142 4169
spec 17687 127 17688
spec 17673 17 17689
spec 17645 5 17690
spec 17617 1 17691
mp 2424 17692 4169
mp 1760 17693 4169
imp 3068 2992
imp 17695 89
imp 17696 89
all 17697
imp 17698 89
imp 17699 3092
imp 17700 89
imp 17701 89
imp 2524 17702
imp 17703 89
imp 17704 89
imp 3053 17705
imp 17706 89
imp 17707 17592
imp 3612 17619
all 17709
imp 3293 2589
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 1760 3227
imp 3220 17716
imp 17717 89
imp 17715 17718
imp 17719 89
imp 17720 89
imp 782 17721
imp 17722 89
imp 17723 89
imp 3279 17724
imp 17725 89
imp 17726 17646
all 17727
all 17728
spec 2619 142 4169
spec 17729 17 17730
spec 17710 5 17731
spec 17708 1 17732
mp 2958 17733 4169
mp 2457 17694 17734
imp 17707 3091
imp 3612 3453
all 17737
imp 17726 17717
all 17739
all 17740
spec 2624 142 4169
spec 17741 17 17742
spec 17738 5 17743
spec 17736 1 17744
mp 2958 17745 4169
mp 2424 17746 4169
mp 1760 17747 4169
mp 2462 17735 17748
mp 2504 4169 4169
intro 17750
intro 17751
mp 2507 17749 17752
intro 17753
dne 17754
mp 2499 17755 4169
mp 2503 4169 17756
intro 17757
gen 17758
mp 2960 4169 17759
intro 17760
dne 17761
intro 17762
gen 17763
intro 17764
mp 2964 4169 17765
imp 17532 89
all 17767
imp 17768 89
spec 2938 17 4169
spec 17769 1 17770
imp 2371 2540
imp 17772 89
imp 17773 89
imp 1966 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 446
all 17783
mp 2505 4169 4169
intro 17785
intro 17786
mp 2507 17749 17787
intro 17788
dne 17789
imp 17707 89
all 17791
imp 17792 89
imp 3615 5381
spec 17794 5 4169
spec 17791 1 4169
mp 2958 17796 4169
intro 17797
mp 17793 17795 17798
mp 2503 17790 17799
mp 2499 4169 17800
intro 17801
gen 17802
mp 2960 4169 17803
intro 17804
dne 17805
mp 17784 4169 17806
intro 17807
gen 17808
mp 12815 17771 17809
intro 17810
dne 17811
intro 17812
mp 2965 17766 17813
intro 17814
intro 17815
intro 17816
gen 17817
gen 17818
gen 17819
mp 2973 17590 17820
intro 17821
imp 409 12816
all 17823
all 17824
= 7 6
imp 17826 89
all 17827
imp 17828 89
imp 15780 12816
imp 409 17769
all 17831
spec 17832 208 4169
spec 17830 1 17833
spec 107 208 4169
mp 17829 17834 17835
gen 17836
intro 17837
all 17830
imp 17824 17839
all 17840
imp 3652 2937
all 17842
ind 17824
spec 196 1 4169
imp 112 201
imp 1970 17846
spec 12980 0 12981
spec 17847 1 17848
mp 3652 17849 4169
mp 112 17850 10344
mp 195 17845 17851
intro 17852
dne 17853
intro 17854
gen 17855
mp 17843 17844 17856
imp 2636 89
imp 2587 2638
imp 781 2638
imp 1970 2303
all 17861
all 17862
imp 17863 2157
imp 17864 89
imp 17865 89
imp 1966 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 7475
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
imp 1340 2603
imp 2598 17880
imp 17881 89
imp 17879 17882
imp 17883 89
imp 17884 89
imp 17860 17885
imp 17886 89
imp 17887 89
imp 17859 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
spec 12814 0 4169
imp 2636 2638
imp 1970 2215
all 17896
all 17897
imp 17898 2157
imp 17899 89
imp 17900 89
imp 1966 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
all 17907
imp 17908 89
= 64 5
imp 17910 89
imp 17909 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 207 2648
imp 1861 17917
imp 17918 89
imp 17916 17919
imp 17920 89
imp 17921 89
imp 13961 17922
imp 17923 89
imp 17924 89
imp 17895 17925
imp 17926 89
spec 17891 1 4169
mp 17895 4169 13976
imp 1970 2062
all 17930
all 17931
imp 17932 1994
imp 17933 89
imp 17934 89
imp 1966 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 56 89
imp 17943 17944
imp 17945 89
spec 17914 51 4169
spec 2005 17 4169
mp 17943 4169 17948
spec 56 1 4169
mp 56 17949 17950
intro 17951
mp 17946 17947 17952
intro 17953
mp 17916 4169 17954
mp 17918 17955 15876
intro 17956
mp 17921 13977 17957
intro 17958
mp 17924 17929 17959
intro 17960
mp 17927 17928 17961
intro 17962
mp 17893 17894 17963
intro 17964
mp 12816 4169 17965
intro 17966
imp 3103 89
all 17968
imp 17969 89
imp 17562 89
all 17971
imp 17972 89
imp 453 17973
spec 17974 1 4169
+ 1953 1
= 17976 17
imp 17977 89
all 17978
imp 17979 89
= 7 1953
imp 17981 89
all 17982
imp 17983 89
* 51 17
s 17985
= 184 17986
imp 17987 89
all 17988
imp 17989 89
+ 17986 1
= 17991 5
imp 17992 89
all 17993
imp 17994 89
imp 17995 201
imp 17990 17996
s 55
spec 12980 17998 12981
spec 17997 5 17999
= 208 17998
= 6 1
imp 18002 201
spec 125 208 4169
spec 18003 17998 18004
= 1 1953
= 1953 1
+ 1 51
spec 15 1 4169
spec 14 51 18009
+ 5 51
= 1 18011
= 18011 1
s 9928
s 14401
= 18015 208
add0 1
law 18017
refl 18014
law 18019
subst 18016 9928 1 18018 18020
addS 1 0
law 18022
subst 18013 18014 208 18021 18023
refl 18008
law 18025
subst 18012 18008 208 18024 18026
= 1953 208
refl 17998
law 18029
subst 18028 55 1 17950 18030
subst 18007 208 18008 18027 18031
subst 18007 18008 246 18010 18032
subst 18006 17998 246 18033 18030
subst 18002 18008 246 18010 18027
subst 18002 246 17998 18034 18035
mp 18001 18005 18036
mp 17984 18000 18037
= 762 17
imp 18039 89
all 18040
imp 18041 89
= 17976 761
imp 18043 89
all 18044
imp 18045 89
= 17991 9122
imp 18047 89
all 18048
imp 18049 89
= 9878 5
imp 18051 89
all 18052
imp 18053 89
imp 18054 17995
imp 18050 18055
* 51 127
s 18057
+ 18058 1
= 18059 17
imp 18060 89
all 18061
imp 18062 89
= 18059 5
imp 18064 89
all 18065
imp 18066 89
imp 123 18067
imp 18063 18068
all 18069
spec 140 17998 4169
spec 18070 268 18071
spec 18056 5 18072
= 17991 1586
imp 18074 89
all 18075
imp 18076 89
imp 123 18077
imp 255 18078
imp 2424 18079
= 17991 8710
imp 18081 89
all 18082
imp 18083 89
imp 123 18084
imp 255 18085
imp 2717 18086
all 18087
= 17991 163
imp 18089 89
all 18090
imp 18091 89
imp 123 18092
imp 255 18093
imp 1861 18094
all 18095
all 18096
spec 1306 51 4169
spec 18097 127 18098
spec 18088 1 18099
spec 18080 1 18100
imp 2587 89
imp 5381 89
imp 18103 760
spec 589 127 4169
spec 18104 51 18105
mp 18102 18106 4169
mp 2598 18101 18107
mul0 127
law 18109
subst 9715 0 1 10296 18110
subst 768 268 0 18111 12443
mp 781 4169 18112
intro 18113
mp 206 18114 10346
intro 18115
mp 6501 10345 18116
mp 259 18108 18117
spec 107 1 4169
mp 107 18118 18119
mp 18046 18073 18120
imp 15228 18054
spec 125 268 4169
spec 18122 5 18123
mp 1151 18124 4169
mp 18042 18121 18125
mp 17980 18038 18126
mp 409 17975 18127
imp 3615 89
all 18129
imp 18130 89
imp 16510 89
all 18132
imp 18133 89
imp 12680 3211
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 3834
imp 18140 89
imp 18141 89
imp 6007 18142
imp 18143 89
imp 18144 89
imp 12666 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
= 313 0
imp 3175 18154
imp 3148 18154
= 184 4234
imp 18157 89
all 18158
imp 18159 89
imp 18160 3195
all 18161
all 18162
s 2470
* 18164 5
s 18165
= 695 18166
imp 18167 89
all 18168
imp 18169 89
* 1 18166
+ 18171 127
= 17 18172
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
imp 18170 18177
imp 18178 89
imp 18179 89
imp 18163 18180
imp 18181 89
imp 18182 89
imp 1966 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 3259
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 18196 3267
imp 18197 89
imp 18198 89
imp 18156 18199
imp 18200 89
imp 18201 89
imp 18155 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
spec 18151 183 4169
= 183 0
imp 3370 18209
imp 2675 18209
= 184 3752
imp 18212 89
all 18213
imp 18214 89
imp 18215 3388
all 18216
all 18217
s 2078
* 18219 5
s 18220
= 695 18221
imp 18222 89
all 18223
imp 18224 89
* 1 18221
+ 18226 127
= 17 18227
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
imp 18225 18232
imp 18233 89
imp 18234 89
imp 18218 18235
imp 18236 89
imp 18237 89
imp 1966 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 16762
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 2718 3415
imp 3136 18252
imp 18253 89
imp 18251 18254
imp 18255 89
imp 18256 89
imp 18211 18257
imp 18258 89
imp 18259 89
imp 18210 18260
imp 18261 89
spec 18205 5 4169
mp 3370 4169 4169
intro 18264
dne 18265
intro 18266
mp 18210 4169 18267
mp 2675 4169 4169
intro 18269
dne 18270
intro 18271
mp 18211 4169 18272
= 184 2470
imp 18274 89
all 18275
imp 18276 89
imp 18277 2692
all 18278
all 18279
s 14940
+ 18281 1
* 948 5
s 18283
= 18282 18284
imp 18285 89
all 18286
imp 18287 89
* 1 18284
+ 18289 14940
= 17 18290
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 18288 18295
imp 18296 89
imp 18297 89
imp 18280 18298
imp 18299 89
imp 18300 89
imp 1966 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
* 9046 5
= 18310 142
imp 18311 89
imp 18309 18312
imp 18313 89
spec 18249 9046 4169
* 127 903
s 18316
+ 18317 1
= 18318 18221
imp 18319 89
all 18320
imp 18321 89
+ 18226 18316
= 17 18323
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 18322 18328
imp 18329 89
imp 18330 89
imp 18218 18331
imp 18332 89
imp 18333 89
imp 1966 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 3441 18342
imp 2082 3195
all 18344
all 18345
* 127 949
s 18347
+ 18348 1
= 18349 2091
imp 18350 89
all 18351
imp 18352 89
+ 2096 18347
= 17 18354
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 18353 18359
imp 18360 89
imp 18361 89
imp 18346 18362
imp 18363 89
imp 18364 89
imp 1966 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 16096 18373
all 18374
spec 2119 542 4169
spec 18375 17 18376
spec 18343 1 18377
mp 2751 18378 4169
mp 18309 4169 18379
* 2047 17
= 18381 1
* 542 64
* 549 1069
= 18384 1
= 18384 3410
refl 18383
law 18387
subst 18386 64 127 4169 18388
subst 18385 9127 142 4169 18389
* 1 2126
= 1 18384
* 1 8710
* 5 9334
= 18394 59
refl 18393
law 18396
subst 18395 8710 2126 9440 18397
spec 14500 5 14501
* 2719 5
* 9003 17
= 18401 2552
refl 18400
law 18403
subst 18402 2719 9046 14506 18404
= 1 18401
spec 9076 5 14511
subst 18406 18400 18383 18407 18404
subst 18385 18400 18310 18405 18408
subst 18385 18310 18393 18399 18409
subst 18385 18393 18391 18398 18410
subst 18392 18383 18391 18411 18388
subst 18382 18393 18391 18398 18399
subst 18382 18391 18383 18412 18413
subst 18382 18383 142 18390 18414
mp 18311 18380 18415
intro 18416
mp 18314 18315 18417
intro 18418
mp 18251 4169 18419
mp 3136 4169 4169
= 3410 0
mul0 542
law 18423
subst 18422 0 127 9952 18424
= 1 7413
refl 9127
law 18427
subst 18426 9127 142 4169 18428
subst 13701 9127 0 18425 18429
mp 2675 4169 18430
intro 18431
mp 2560 18421 18432
intro 18433
intro 18434
mp 18253 18420 18435
intro 18436
mp 18256 18273 18437
intro 18438
mp 18259 18268 18439
intro 18440
mp 18262 18263 18441
intro 18442
mp 18207 18208 18443
intro 18444
intro 18445
mp 2455 4169 4169
intro 18447
intro 18448
mp 17514 4169 18449
intro 18450
dne 18451
mp 2455 18446 18452
intro 18453
mp 2751 4169 4169
intro 18455
intro 18456
mp 17514 4169 18457
intro 18458
dne 18459
mp 2751 18454 18460
intro 18461
mp 17515 18462 4169
mp 18153 4169 18463
intro 18464
gen 18465
mp 17517 4169 18466
intro 18467
dne 18468
intro 18469
mp 17520 4169 4169
intro 18471
intro 18472
mp 17522 4169 18473
intro 18474
dne 18475
mp 17520 18470 18476
intro 18477
mp 17518 4169 4169
intro 18479
intro 18480
mp 17522 4169 18481
intro 18482
dne 18483
mp 17518 18478 18484
intro 18485
mp 17523 4169 4169
intro 18487
intro 18488
mp 17525 4169 18489
intro 18490
dne 18491
mp 17523 18486 18492
intro 18493
mp 17525 4169 10175
intro 18495
dne 18496
mp 782 18494 18497
intro 18498
mp 17526 4169 4169
intro 18500
intro 18501
mp 17528 4169 18502
intro 18503
dne 18504
mp 17526 18499 18505
intro 18506
mp 2736 4169 4169
intro 18508
intro 18509
mp 17528 4169 18510
intro 18511
dne 18512
mp 2736 18507 18513
intro 18514
mp 17529 18515 4169
mp 18134 4169 18516
intro 18517
gen 18518
mp 17531 4169 18519
intro 18520
dne 18521
mp 18131 4169 18522
intro 18523
gen 18524
mp 17768 18128 18525
intro 18526
dne 18527
mp 17970 4169 18528
intro 18529
gen 18530
mp 1153 4169 18531
intro 18532
dne 18533
mp 12816 4169 18534
intro 18535
mp 2648 17967 18536
intro 18537
dne 18538
mp 12816 4169 18539
intro 18540
mp 206 4169 4169
intro 18542
dne 18543
intro 18544
intro 18545
mp 17918 17955 18546
intro 18547
mp 17921 13977 18548
intro 18549
mp 17924 17929 18550
intro 18551
mp 17927 17928 18552
intro 18553
mp 17893 17894 18554
intro 18555
mp 12816 4169 18556
intro 18557
mp 207 18541 18558
intro 18559
dne 18560
mp 12816 4169 18561
intro 18562
imp 665 1120
imp 2598 18564
spec 11281 17 11282
spec 18565 51 18566
mp 1861 18567 4169
mp 2636 18568 4169
mp 11271 11272 18569
intro 18570
dne 18571
intro 18572
intro 18573
mp 17918 17955 18574
intro 18575
mp 17921 13977 18576
intro 18577
mp 17924 17929 18578
intro 18579
mp 17927 17928 18580
intro 18581
mp 17893 17894 18582
intro 18583
mp 12816 4169 18584
intro 18585
mp 17858 18563 18586
intro 18587
dne 18588
intro 18589
imp 786 17973
spec 18591 1 4169
imp 136 201
imp 2029 18593
spec 12980 5 12981
spec 18594 17 18595
mp 409 18596 4169
= 695 6
imp 18598 89
all 18599
imp 18600 89
imp 18601 136
spec 282 5 4169
spec 18602 17 18603
mp 616 18604 4169
mp 405 18597 18605
mp 453 18592 18606
intro 18607
gen 18608
mp 17832 18590 18609
intro 18610
gen 18611
intro 18612
gen 18613
mp 17841 17857 18614
mp 17825 17838 18615
gen 18616
mp 2939 17822 18617
intro 18618
* 591 17
+ 18620 1
= 18621 163
imp 18622 89
all 18623
imp 18624 89
= 1296 18620
imp 18626 89
all 18627
imp 18628 89
* 593 127
= 2328 18630
imp 18631 89
all 18632
imp 18633 89
+ 18630 1
= 18635 5
imp 18636 89
all 18637
imp 18638 89
= 2328 5
imp 18640 89
all 18641
imp 18642 89
imp 18639 18643
imp 18634 18644
s 9043
+ 18646 1
= 18647 17
imp 18648 89
all 18649
imp 18650 89
= 18647 5
imp 18652 89
all 18653
imp 18654 89
imp 123 18655
imp 18651 18656
all 18657
s 163
spec 140 18659 4169
spec 18658 13737 18660
spec 18645 70 18661
+ 161 51
+ 18663 1
= 18664 18620
imp 18665 89
all 18666
imp 18667 89
= 1296 18663
imp 18669 89
all 18670
imp 18671 89
+ 2326 51
= 2328 18673
imp 18674 89
all 18675
imp 18676 89
+ 18673 1
= 18678 5
imp 18679 89
all 18680
imp 18681 89
imp 18682 18643
imp 18677 18683
+ 163 51
spec 18658 18685 18660
spec 18684 13737 18686
= 18659 18685
= 1295 1
imp 18689 18643
spec 125 18659 4169
spec 18690 18685 18691
+ 51 9038
= 1 18663
= 18663 1
+ 9038 51
+ 945 1
+ 1 945
= 18697 18698
spec 15 9038 4169
spec 18699 51 18700
= 18663 18008
refl 18685
law 18703
subst 18702 163 9038 9085 18704
subst 18695 18696 18693 18701 18705
subst 18694 18685 18693 18706 18704
s 9038
+ 945 51
= 1 18709
= 18709 1
+ 9038 0
s 18712
+ 945 0
s 18714
= 18715 208
add0 9038
law 18717
refl 18713
law 18719
subst 18716 18712 9038 18718 18720
addS 9038 0
law 18722
subst 18711 18713 18708 18721 18723
refl 18696
law 18725
subst 18710 18696 18708 18724 18726
= 1295 208
refl 18659
law 18729
subst 18728 163 9038 9085 18730
subst 18689 18708 18696 18727 18731
subst 18689 18696 18693 18701 18732
subst 18689 18693 18685 18707 18733
mp 18688 18692 18734
mp 18672 18687 18735
+ 161 17
+ 18737 1
= 18738 18620
imp 18739 89
all 18740
imp 18741 89
= 18664 18737
imp 18743 89
all 18744
imp 18745 89
+ 2326 127
= 18678 18747
imp 18748 89
all 18749
imp 18750 89
+ 18747 1
= 18752 5
imp 18753 89
all 18754
imp 18755 89
imp 18756 18682
imp 18751 18757
+ 9043 51
+ 18759 1
= 18760 17
imp 18761 89
all 18762
imp 18763 89
= 18760 5
imp 18765 89
all 18766
imp 18767 89
imp 123 18768
imp 18764 18769
all 18770
+ 163 5
spec 140 18685 4169
spec 18771 18772 18773
spec 18758 13737 18774
= 162 161
imp 18776 89
all 18777
imp 18778 89
= 9791 2326
imp 18780 89
all 18781
imp 18782 89
+ 2326 5
= 18678 18784
imp 18785 89
all 18786
imp 18787 89
imp 259 18788
imp 18783 18789
+ 9043 1
= 18791 9043
imp 18792 89
all 18793
imp 18794 89
+ 9043 17
+ 18796 1
+ 9043 5
= 18797 18798
imp 18799 89
all 18800
imp 18801 89
imp 123 18802
imp 18795 18803
all 18804
+ 9354 1
= 18806 127
imp 18807 89
all 18808
imp 18809 89
+ 9354 17
+ 18811 1
= 18812 150
imp 18813 89
all 18814
imp 18815 89
imp 123 18816
imp 18810 18817
all 18818
all 18819
spec 159 163 4169
spec 18820 163 18821
spec 18805 51 18822
spec 18790 5 18823
spec 107 163 4169
mp 18779 18824 18825
mp 255 18826 4169
mp 18746 18775 18827
= 18772 13737
= 18737 1
imp 18830 18756
spec 125 18772 4169
spec 18831 13737 18832
+ 5 9038
= 1 18620
= 18620 1
+ 51 127
* 18837 5
+ 51 142
* 18839 17
= 18840 1
+ 1952 163
+ 17985 161
= 18843 1
+ 5 163
+ 17 161
= 18846 25
refl 18845
law 18848
subst 18847 163 9038 9085 18849
+ 1 161
= 18843 18851
spec 56 5 4169
refl 18842
law 18854
subst 18852 1952 5 18853 18855
subst 18844 18845 18834 18850 18856
* 18839 1
+ 55 1620
= 18858 18859
+ 51 5
* 18861 1
+ 55 59
= 18862 18863
all 18864
spec 80 51 4169
spec 18865 127 18866
spec 18860 5 18867
subst 18841 18842 18834 18857 18868
= 18620 2552
= 591 1
+ 127 51
spec 14482 51 14483
+ 142 51
= 1 18874
= 18874 1
s 13330
+ 142 0
s 18878
= 18879 208
refl 18877
law 18881
subst 18880 13330 127 13332 18882
addS 127 0
law 18884
subst 18876 18877 313 18883 18885
refl 18872
law 18887
subst 18875 18872 313 18886 18888
subst 18871 18872 18837 18873 18889
refl 13737
law 18891
subst 18870 313 18837 18890 18892
subst 18836 18838 18834 18869 18893
subst 18835 13737 18834 18894 18892
+ 9038 5
spec 18699 5 18700
= 18737 42
refl 18772
law 18899
subst 18898 163 9038 9085 18900
subst 18830 18896 18834 18897 18901
subst 18830 18834 13737 18895 18902
mp 18829 18833 18903
mp 18742 18828 18904
mp 18668 18736 18905
mp 18629 18662 18906
= 13732 142
imp 18908 89
all 18909
imp 18910 89
= 18635 761
imp 18912 89
all 18913
imp 18914 89
imp 136 18915
imp 18911 18916
= 8112 394
imp 18918 89
all 18919
imp 18920 89
* 2078 17
+ 18922 1
= 18923 1586
imp 18924 89
all 18925
imp 18926 89
imp 123 18927
imp 18921 18928
all 18929
= 8125 127
imp 18931 89
all 18932
imp 18933 89
* 2470 17
+ 18935 1
= 18936 163
imp 18937 89
all 18938
imp 18939 89
imp 123 18940
imp 18934 18941
all 18942
all 18943
spec 172 313 4169
spec 18944 17 18945
spec 18930 5 18946
spec 18917 1 18947
mp 1294 18948 4169
mp 123 18949 4169
mp 18625 18907 18950
intro 18951
intro 18952
intro 18953
gen 18954
gen 18955
gen 18956
gen 18957
mp 1307 18619 18958
intro 18959
mp 2598 4169 4169
mp 1760 18961 4169
intro 18962
mp 2605 18963 17330
intro 18964
mp 2594 18965 17338
intro 18966
mp 2608 18967 17346
intro 18968
mp 782 18969 17351
intro 18970
mp 2611 18971 17359
intro 18972
mp 2588 18973 17367
intro 18974
mp 2614 18975 4169
intro 18976
intro 18977
intro 18978
gen 18979
gen 18980
gen 18981
gen 18982
mp 2625 18960 18983
intro 18984
intro 17500
gen 18986
intro 18987
gen 18988
gen 18989
gen 18990
gen 18991
mp 2620 18985 18992
intro 18993
= 1069 142
imp 2527 2387
imp 18996 89
imp 18997 89
imp 1966 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
= 592 2472
imp 19007 89
all 19008
imp 19009 89
+ 2477 142
= 17 19011
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
imp 19010 19016
imp 19017 89
imp 19018 89
imp 2695 19019
imp 19020 89
imp 19021 89
imp 1966 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 2706 119
imp 19030 19031
imp 12601 11470
imp 19033 89
imp 19034 89
imp 1966 19035
imp 19036 89
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 12612 119
imp 19043 19044
all 19045
imp 3282 2270
imp 19047 89
imp 19048 89
imp 1966 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 3293 119
imp 19057 19058
all 19059
all 19060
spec 2286 394 4169
spec 19061 127 19062
spec 19046 1 19063
spec 19032 5 19064
mp 2551 19065 4169
mp 19006 19066 4169
subst 2707 1 5 19067 4169
intro 19068
mp 2553 4169 4169
intro 19070
intro 19071
mp 2555 4169 19072
intro 19073
dne 19074
mp 2553 19069 19075
intro 19076
mp 2551 4169 4169
intro 19078
intro 19079
mp 2555 4169 19080
intro 19081
dne 19082
mp 2551 19077 19083
intro 19084
mp 2556 19085 4169
mp 18995 4169 19086
intro 19087
gen 19088
mp 2558 4169 19089
intro 19090
dne 19091
intro 19092
mp 2567 4169 4169
intro 19094
intro 19095
mp 2569 4169 19096
intro 19097
dne 19098
mp 2567 19093 19099
intro 19100
mp 2559 4169 4169
intro 19102
intro 19103
mp 2569 4169 19104
intro 19105
dne 19106
mp 2559 19101 19107
intro 19108
mp 2570 4169 4169
intro 19110
intro 19111
mp 2572 4169 19112
intro 19113
dne 19114
mp 2570 19109 19115
intro 19116
mp 2524 4169 4169
intro 19118
intro 19119
mp 2572 4169 19120
intro 19121
dne 19122
mp 2524 19117 19123
intro 19124
mp 2573 4169 4169
intro 19126
intro 19127
mp 2575 4169 19128
intro 19129
dne 19130
mp 2573 19125 19131
intro 19132
mp 2523 4169 4169
intro 19134
intro 19135
mp 2575 4169 19136
intro 19137
dne 19138
mp 2523 19133 19139
intro 19140
mp 2576 19141 4169
intro 19142
intro 19143
gen 19144
gen 19145
gen 19146
gen 19147
gen 19148
mp 2583 18994 19149
intro 19150
imp 2454 89
all 19152
imp 16492 89
all 19154
imp 19155 89
spec 2124 142 4169
spec 19156 5 19157
imp 17606 89
all 19159
imp 16533 89
all 19161
imp 19162 89
spec 2124 394 4169
spec 19163 142 19164
= 9452 394
imp 19166 89
all 19167
imp 19168 89
= 9452 929
imp 19170 89
all 19171
imp 19172 89
= 9366 163
imp 19174 89
all 19175
imp 19176 89
imp 19177 3226
imp 1760 19178
* 161 1
= 19180 761
imp 19181 89
all 19182
imp 19183 89
imp 19184 944
imp 2560 19185
all 19186
spec 1764 5 4169
spec 19187 542 19188
spec 19179 17 19189
subst 12485 1069 142 4169 12490
subst 13701 1069 0 12488 19191
mp 2675 4169 19192
intro 19193
mp 1340 19190 19194
= 9366 5
imp 19196 89
all 19197
imp 19198 89
subst 19199 142 1069 19191 4169
mp 19173 19195 19200
mp 15972 4169 19201
intro 19202
= 9452 5
imp 19204 89
all 19205
imp 19206 89
= 9366 17
imp 19208 89
all 19209
imp 19210 89
imp 944 19199
imp 19211 19212
* 7207 1
= 19214 17
imp 19215 89
all 19216
imp 19217 89
= 19214 5
imp 19219 89
all 19220
imp 19221 89
imp 944 19222
imp 19218 19223
all 19224
spec 1158 2126 4169
spec 19225 1 19226
spec 19213 142 19227
imp 18215 2692
all 19229
all 19230
s 7207
+ 19232 1
= 19233 18221
imp 19234 89
all 19235
imp 19236 89
+ 18226 7207
= 17 19238
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
imp 19237 19243
imp 19244 89
imp 19245 89
imp 19231 19246
imp 19247 89
imp 19248 89
imp 1966 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
= 592 542
imp 19258 89
all 19259
imp 19260 89
= 13732 549
imp 19262 89
all 19263
imp 19264 89
imp 18160 3388
all 19266
all 19267
s 7232
+ 19269 1
= 19270 18166
imp 19271 89
all 19272
imp 19273 89
+ 18171 7232
= 17 19275
imp 19276 89
all 19277
imp 19278 89
imp 19279 89
imp 19274 19280
imp 19281 89
imp 19282 89
imp 19268 19283
imp 19284 89
imp 19285 89
imp 1966 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 17633 19199
imp 19294 19295
imp 19265 19296
= 8112 720
imp 19298 89
all 19299
imp 19300 89
= 184 4437
imp 19302 89
all 19303
imp 19304 89
imp 19305 3195
all 19306
all 19307
s 3752
* 19309 5
s 19310
= 592 19311
imp 19312 89
all 19313
imp 19314 89
* 1 19311
+ 19316 142
= 17 19317
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 19315 19322
imp 19323 89
imp 19324 89
imp 19308 19325
imp 19326 89
imp 19327 89
imp 1966 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 17660 944
imp 19336 19337
imp 19301 19338
all 19339
= 184 5499
imp 19341 89
all 19342
imp 19343 89
imp 19344 3748
all 19345
all 19346
s 4234
* 19348 5
s 19349
= 592 19350
imp 19351 89
all 19352
imp 19353 89
* 1 19350
+ 19355 142
= 17 19356
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
imp 19354 19361
imp 19362 89
imp 19363 89
imp 19347 19364
imp 19365 89
imp 19366 89
imp 1966 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 12680 944
imp 19375 19376
imp 18934 19377
all 19378
all 19379
imp 4069 2387
imp 19381 89
imp 19382 89
imp 1966 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 4115 944
imp 19391 19392
imp 147 19393
all 19394
all 19395
all 19396
spec 2419 542 4169
spec 19397 313 19398
spec 19380 394 19399
spec 19340 2126 19400
spec 19297 1 19401
= 2669 142
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
spec 16996 127 16997
mp 19407 19408 4169
mp 19261 19402 19409
imp 3057 2387
imp 19411 89
imp 19412 89
imp 1966 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
= 18318 18166
imp 19422 89
all 19423
imp 19424 89
+ 18171 18316
= 17 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 19425 19431
imp 19432 89
imp 19433 89
imp 19268 19434
imp 19435 89
imp 19436 89
imp 1966 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 3402 19445
spec 18375 127 18376
spec 19446 5 19447
mp 19421 19448 4169
mp 19257 19410 19449
mp 17606 19450 4169
mp 19207 19228 19451
spec 17634 1 4169
mp 17606 19453 4169
mp 398 19452 19454
mp 19169 19203 19455
intro 19456
imp 3402 2707
spec 19458 5 4169
mp 19421 19459 4169
mp 18995 19457 19460
mp 89 4169 19461
intro 19462
gen 19463
mp 19160 19165 19464
intro 19465
dne 19466
mp 89 4169 19467
intro 19468
gen 19469
mp 19153 19158 19470
intro 19471
dne 19472
intro 19473
dne 19474
intro 19475
mp 2504 4169 19476
imp 3068 89
all 19478
spec 19163 17 19164
imp 944 2602
imp 3332 19481
all 19482
spec 1158 5 4169
spec 19483 1 19484
spec 1156 142 19485
imp 17595 11470
imp 19487 89
imp 19488 89
imp 1966 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
= 3366 394
imp 19498 89
all 19499
imp 19500 89
= 13732 4236
imp 19502 89
all 19503
imp 19504 89
+ 4241 394
= 17 19506
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
imp 19505 19511
imp 19512 89
imp 19513 89
imp 17622 19514
imp 19515 89
imp 19516 89
imp 1966 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 3402 1154
imp 19525 19526
imp 19501 19527
= 3171 542
imp 19529 89
all 19530
imp 19531 89
= 592 4439
imp 19533 89
all 19534
imp 19535 89
+ 4444 142
= 17 19537
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
imp 19536 19542
imp 19543 89
imp 19544 89
imp 17649 19545
imp 19546 89
imp 19547 89
imp 1966 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 16655 944
imp 19556 19557
imp 19532 19558
all 19559
= 3720 127
imp 19561 89
all 19562
imp 19563 89
imp 5495 3748
all 19565
all 19566
= 592 5501
imp 19568 89
all 19569
imp 19570 89
+ 5506 142
= 17 19572
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
imp 19571 19577
imp 19578 89
imp 19579 89
imp 19567 19580
imp 19581 89
imp 19582 89
imp 1966 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 19376
imp 19564 19592
all 19593
all 19594
spec 19397 394 19398
spec 19595 127 19596
spec 19560 5 19597
spec 19528 1 19598
mp 19406 19599 4169
mp 19497 19600 4169
mp 3068 19601 4169
mp 944 19486 19602
spec 396 17 4169
spec 19458 1 4169
mp 3068 19605 4169
mp 2553 19604 19606
intro 19607
mp 398 19603 19608
mp 14133 4169 19609
intro 19610
gen 19611
mp 19479 19480 19612
intro 19613
dne 19614
intro 19615
gen 19616
intro 19617
mp 2505 19477 19618
intro 19619
intro 19620
intro 19621
intro 19622
intro 19623
gen 19624
gen 19625
gen 19626
gen 19627
gen 19628
mp 2517 19151 19629
intro 19630
spec 270 1 4169
= 142 208
imp 19633 89
all 19634
spec 213 127 4169
mp 2560 19636 4169
* 163 208
= 19638 235
* 161 208
= 19640 8921
= 161 127
imp 19641 19642
* 2326 208
= 19644 236
= 2326 5
imp 19645 19646
all 19647
spec 244 163 4169
spec 19648 17 19649
spec 19643 1 19650
= 19180 268
* 3466 17
= 19653 1
spec 9168 17 9169
subst 19654 161 945 19655 4169
= 1 19653
* 9584 17
= 19658 1
* 142 1787
= 19660 1
* 142 70
= 19180 19662
spec 11650 5 11651
spec 19663 142 19664
subst 9151 9140 12532 19665 9146
subst 19661 9140 9152 9158 19666
subst 19661 9152 9150 9157 19667
* 142 9122
= 19669 1620
refl 12552
law 19671
subst 19670 761 9161 9181 19672
* 9584 1
* 142 1588
= 19674 19675
spec 11650 142 11651
spec 19676 5 19677
subst 19659 12552 12532 19673 19678
subst 19659 12532 9150 19668 19679
= 19653 2552
refl 12515
law 19682
subst 19681 751 9149 9170 19683
subst 19654 12529 9150 19680 19684
subst 19657 12515 9150 19685 19683
subst 9142 9150 12515 19686 9159
subst 9142 12515 945 19656 19687
subst 19652 142 208 4169 19688
mp 19639 19651 19689
mp 9766 4169 19690
intro 19691
gen 19692
mp 19635 19637 19693
intro 19694
dne 19695
mp 839 19632 19696
intro 19697
mp 272 4169 19698
intro 19699
gen 19700
mp 1754 4169 19701
intro 19702
dne 19703
intro 19704
intro 19705
gen 19706
gen 19707
gen 19708
mp 1765 19631 19709
intro 19710
spec 19163 1 19164
= 13732 2472
imp 19713 89
all 19714
imp 19715 89
+ 2477 394
= 17 19717
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 19716 19722
imp 19723 89
imp 19724 89
imp 2695 19725
imp 19726 89
imp 19727 89
imp 1966 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
all 19734
imp 19735 89
= 11423 2472
imp 19737 89
all 19738
imp 19739 89
+ 2477 9127
= 17 19741
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
imp 19740 19746
imp 19747 89
imp 19748 89
imp 2695 19749
imp 19750 89
imp 19751 89
imp 1966 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
s 7413
+ 19761 1
= 19762 3754
imp 19763 89
all 19764
imp 19765 89
+ 3759 7413
= 17 19767
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
imp 19766 19772
imp 19773 89
imp 19774 89
imp 12601 19775
imp 19776 89
imp 19777 89
imp 1966 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
all 19784
imp 19785 89
imp 12612 15228
imp 19786 19787
= 592 4236
imp 19789 89
all 19790
imp 19791 89
+ 4241 142
= 17 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19792 19798
imp 19799 89
imp 19800 89
imp 16818 19801
imp 19802 89
imp 19803 89
imp 1966 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 16829 119
imp 19812 19813
all 19814
imp 12669 2270
imp 19816 89
imp 19817 89
imp 1966 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 12680 119
imp 19826 19827
all 19828
all 19829
spec 2286 542 4169
spec 19830 142 19831
spec 19815 268 19832
spec 19788 17 19833
imp 541 3388
all 19835
all 19836
s 13737
= 19762 19838
imp 19839 89
all 19840
imp 19841 89
* 1 19838
+ 19843 7413
= 17 19844
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
imp 19842 19849
imp 19850 89
imp 19851 89
imp 19837 19852
imp 19853 89
imp 19854 89
imp 1966 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
+ 949 549
= 184 19864
imp 19865 89
all 19866
imp 19867 89
imp 19868 3388
all 19869
all 19870
s 8925
+ 19872 1
+ 896 394
s 19874
* 19875 5
s 19876
= 19873 19877
imp 19878 89
all 19879
imp 19880 89
* 1 19877
+ 19882 8925
= 17 19883
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 19881 19888
imp 19889 89
imp 19890 89
imp 19871 19891
imp 19892 89
imp 19893 89
imp 1966 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 3599 19902
imp 11418 3195
all 19904
all 19905
s 8859
+ 19907 1
= 19908 11427
imp 19909 89
all 19910
imp 19911 89
+ 11432 8859
= 17 19913
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 19912 19918
imp 19919 89
imp 19920 89
imp 19906 19921
imp 19922 89
imp 19923 89
imp 1966 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 16096 19932
all 19933
= 8112 3754
imp 19935 89
all 19936
imp 19937 89
+ 3759 542
= 17 19939
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 19938 19944
imp 19945 89
imp 19946 89
imp 17595 19947
imp 19948 89
imp 19949 89
imp 1966 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 11500 3748
all 19959
all 19960
imp 19961 11521
imp 19962 89
imp 19963 89
imp 1966 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 16137 19972
all 19973
all 19974
imp 17633 19975
imp 2322 3983
all 19977
all 19978
imp 19979 2346
imp 19980 89
imp 19981 89
imp 1966 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 11413 19990
all 19991
all 19992
imp 16096 19993
all 19994
spec 2363 542 4169
spec 19995 394 19996
spec 19976 127 19997
mp 19958 19998 4169
spec 19934 5 19999
spec 19903 1 20000
mp 16492 20001 4169
subst 19863 505 142 4169 20002
mp 19760 19834 20003
mp 19736 20004 4169
= 268 268
= 1620 761
imp 20007 89
spec 20008 1 4169
mp 20006 20009 9923
intro 20010
subst 2461 268 17 20005 20011
mp 1645 4169 20012
intro 20013
gen 20014
mp 19155 19712 20015
intro 20016
dne 20017
mp 272 4169 20018
intro 20019
gen 20020
mp 146 4169 20021
intro 20022
dne 20023
intro 20024
intro 20025
intro 20026
gen 20027
gen 20028
gen 20029
gen 20030
gen 20031
mp 2420 19711 20032
intro 20033
imp 2082 2303
all 20035
all 20036
imp 20037 2184
imp 20038 89
imp 20039 89
imp 1966 20040
imp 20041 89
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
+ 720 2078
= 184 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 2303
all 20054
all 20055
+ 542 591
s 20057
* 20058 5
s 20059
= 2328 20060
imp 20061 89
all 20062
imp 20063 89
* 1 20060
+ 20065 2326
= 17 20066
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20064 20071
imp 20072 89
imp 20073 89
imp 20056 20074
imp 20075 89
imp 20076 89
imp 1966 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
imp 20048 20085
all 20086
imp 2359 20087
all 20088
+ 549 0
= 184 20090
imp 20091 89
all 20092
imp 20093 89
imp 20094 2215
all 20095
all 20096
+ 394 0
s 20098
* 20099 5
s 20100
= 11344 20101
imp 20102 89
all 20103
imp 20104 89
* 1 20101
+ 20106 751
= 17 20107
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 20105 20112
imp 20113 89
imp 20114 89
imp 20097 20115
imp 20116 89
imp 20117 89
imp 1966 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 17909 20126
all 20127
ind 2359
+ 720 0
= 184 20130
imp 20131 89
all 20132
imp 20133 89
imp 20134 2303
all 20135
all 20136
+ 542 0
s 20138
* 20139 5
s 20140
= 695 20141
imp 20142 89
all 20143
imp 20144 89
* 1 20141
+ 20146 127
= 17 20147
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
imp 20145 20152
imp 20153 89
imp 20154 89
imp 20137 20155
imp 20156 89
imp 20157 89
imp 1966 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
= 1 69
imp 17874 1203
spec 2170 127 4169
spec 20168 1 20169
mp 17909 20170 4169
subst 1205 1 51 20171 7623
spec 53 5 4169
subst 1424 51 1 20172 20173
refl 59
law 20175
subst 20167 59 5 20174 20176
imp 541 2303
all 20178
all 20179
= 13732 19838
imp 20181 89
all 20182
imp 20183 89
+ 19843 394
= 17 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20184 20190
imp 20191 89
imp 20192 89
imp 20180 20193
imp 20194 89
imp 20195 89
imp 1966 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
+ 17 0
= 1 13330
add0 17
law 20207
refl 20205
law 20209
subst 20206 20205 17 20208 20210
subst 20204 17 20205 20211 4169
subst 20166 5 59 20177 20212
intro 20213
gen 20214
mp 20128 20129 20215
= 5 9143
imp 20217 89
imp 2454 20218
imp 20219 89
imp 20220 89
all 20221
imp 18277 2440
all 20223
all 20224
= 695 18284
imp 20226 89
all 20227
imp 20228 89
+ 18289 127
= 17 20230
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
imp 20229 20235
imp 20236 89
imp 20237 89
imp 20225 20238
imp 20239 89
imp 20240 89
imp 1966 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
= 5 9046
imp 20250 89
imp 3068 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
imp 20249 20256
imp 2082 2692
all 20258
all 20259
imp 20260 2184
imp 20261 89
imp 20262 89
imp 1966 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
= 5 8598
imp 20272 89
imp 3599 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 20271 20278
all 20279
spec 2256 142 4169
spec 20280 5 20281
spec 20257 1 20282
mp 20048 20283 4169
+ 896 2470
= 184 20285
imp 20286 89
all 20287
imp 20288 89
imp 20289 2440
all 20290
all 20291
+ 549 593
s 20293
* 20294 5
s 20295
= 18647 20296
imp 20297 89
all 20298
imp 20299 89
* 1 20296
+ 20301 9043
= 17 20302
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 20300 20307
imp 20308 89
imp 20309 89
imp 20292 20310
imp 20311 89
imp 20312 89
imp 1966 20313
imp 20314 89
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
+ 903 3752
= 184 20322
imp 20323 89
all 20324
imp 20325 89
imp 20326 2692
all 20327
all 20328
s 20049
* 20330 5
s 20331
= 695 20332
imp 20333 89
all 20334
imp 20335 89
* 1 20332
+ 20337 127
= 17 20338
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 20336 20343
imp 20344 89
imp 20345 89
imp 20329 20346
imp 20347 89
imp 20348 89
imp 1966 20349
imp 20350 89
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
* 268 394
* 761 542
= 20359 1
* 127 9143
* 142 2126
= 20362 1620
subst 1399 5 9143 4169 8156
refl 20361
law 20365
subst 20363 9143 5 20364 20366
* 1 2086
= 1 20362
= 20362 1
* 2246 394
spec 11638 394 11639
= 20359 9046
refl 20358
law 20374
subst 20373 268 2246 9921 20375
= 1 20359
spec 9371 394 11652
subst 20377 20358 20361 20378 20375
subst 20370 20358 20371 20376 20379
subst 20370 20371 20368 20372 20380
subst 20369 20361 20368 20381 20366
subst 20360 20371 20368 20372 20376
subst 20360 20368 20361 20382 20383
subst 20360 20361 163 20367 20384
imp 541 2692
all 20386
all 20387
* 7413 896
s 20389
+ 20390 1
= 20391 19838
imp 20392 89
all 20393
imp 20394 89
+ 19843 20389
= 17 20396
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
imp 20395 20401
imp 20402 89
imp 20403 89
imp 20388 20404
imp 20405 89
imp 20406 89
imp 1966 20407
imp 20408 89
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
all 20413
imp 20414 89
s 148
+ 142 183
+ 394 127
s 20418
= 20419 1
+ 51 15119
+ 394 313
= 1 20422
= 20422 1
+ 51 17
+ 142 20425
+ 394 18837
= 20427 1
+ 51 148
+ 51 20418
= 20430 246
spec 14591 17 14592
refl 20429
law 20433
subst 20431 148 15119 20432 20434
+ 394 246
+ 51 2518
= 20436 20437
spec 14823 51 14824
spec 20438 17 20439
subst 20428 20429 20421 20435 20440
= 20422 2518
= 313 1
+ 17 51
spec 14863 51 14864
= 1 18872
= 18872 1
s 20205
= 18877 208
refl 20448
law 20450
subst 20449 20205 17 20208 20451
addS 17 0
law 20453
subst 20447 20448 183 20452 20454
refl 20444
law 20456
subst 20446 20444 183 20455 20457
subst 20443 20444 20425 20445 20458
refl 20417
law 20460
subst 20442 183 20425 20459 20461
subst 20424 20426 20421 20441 20462
subst 20423 20417 20421 20463 20461
+ 15119 51
+ 127 394
+ 20466 51
= 20467 1
+ 17 18839
+ 127 246
+ 51 128
= 20470 20471
+ 142 8
+ 5 143
= 20473 20474
all 20475
spec 34 17 4169
spec 20476 51 20477
spec 20472 142 20478
+ 17 18874
+ 394 51
+ 127 20481
= 20482 128
spec 14591 51 14592
refl 20480
law 20485
subst 20483 18874 18839 20484 20486
+ 20466 1
+ 127 2518
= 20488 20489
= 15321 20473
all 20491
spec 23 17 4169
spec 20492 142 20493
spec 20490 51 20494
subst 20468 20480 20469 20487 20495
subst 20468 20469 20421 20479 20496
s 15119
= 1 20467
+ 15119 0
s 20500
+ 20466 0
s 20502
= 20503 208
add0 15119
law 20505
refl 20501
law 20507
subst 20504 20500 15119 20506 20508
addS 15119 0
law 20510
subst 20468 20501 20498 20509 20511
refl 20465
law 20513
subst 20499 20465 20498 20512 20514
= 20419 208
refl 20416
law 20517
subst 20516 148 15119 20432 20518
subst 20420 20498 20465 20515 20519
subst 20420 20465 20421 20497 20520
subst 20420 20421 20417 20464 20521
+ 896 549
= 184 20523
imp 20524 89
all 20525
imp 20526 89
imp 20527 2440
all 20528
all 20529
s 8175
* 20531 5
s 20532
= 11423 20533
imp 20534 89
all 20535
imp 20536 89
* 1 20533
+ 20538 9127
= 17 20539
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
imp 20537 20544
imp 20545 89
imp 20546 89
imp 20530 20547
imp 20548 89
imp 20549 89
imp 1966 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
+ 903 720
= 184 20559
imp 20560 89
all 20561
imp 20562 89
imp 20563 2692
all 20564
all 20565
s 2318
* 20567 5
s 20568
= 695 20569
imp 20570 89
all 20571
imp 20572 89
* 1 20569
+ 20574 127
= 17 20575
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
imp 20573 20580
imp 20581 89
imp 20582 89
imp 20566 20583
imp 20584 89
imp 20585 89
imp 1966 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
s 20559
= 184 20595
imp 20596 89
all 20597
imp 20598 89
imp 20599 2692
all 20600
all 20601
s 20567
* 20603 5
s 20604
= 18282 20605
imp 20606 89
all 20607
imp 20608 89
* 1 20605
+ 20610 14940
= 17 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20609 20616
imp 20617 89
imp 20618 89
imp 20602 20619
imp 20620 89
imp 20621 89
imp 1966 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 20594 20630
imp 2082 3388
all 20632
all 20633
= 18318 2091
imp 20635 89
all 20636
imp 20637 89
+ 2096 18316
= 17 20639
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
imp 20638 20644
imp 20645 89
imp 20646 89
imp 20634 20647
imp 20648 89
imp 20649 89
imp 1966 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
all 20656
imp 20657 89
imp 16533 20658
all 20659
spec 2119 394 4169
spec 20660 148 20661
spec 20631 268 20662
= 19873 20569
imp 20664 89
all 20665
imp 20666 89
+ 20574 8925
= 17 20668
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
imp 20667 20673
imp 20674 89
imp 20675 89
imp 20566 20676
imp 20677 89
imp 20678 89
imp 1966 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 3068 20687
spec 20688 1 4169
mp 2454 20689 4169
mp 20558 20663 20690
subst 20415 20416 20417 20522 20691
subst 20357 20358 163 20385 20692
intro 20693
mp 20217 4169 4169
intro 20695
intro 20696
mp 20219 4169 20697
intro 20698
dne 20699
mp 20217 20694 20700
intro 20701
mp 2454 4169 4169
intro 20703
intro 20704
mp 20219 4169 20705
intro 20706
dne 20707
mp 2454 20702 20708
intro 20709
mp 20220 20710 4169
mp 20321 4169 20711
intro 20712
gen 20713
mp 20222 20284 20714
intro 20715
dne 20716
intro 20717
gen 20718
intro 20719
gen 20720
mp 20089 20216 20721
intro 20722
gen 20723
gen 20724
gen 20725
mp 2364 20034 20726
intro 20727
imp 18277 2215
all 20729
all 20730
= 592 18284
imp 20732 89
all 20733
imp 20734 89
+ 18289 142
= 17 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20735 20741
imp 20742 89
imp 20743 89
imp 20731 20744
imp 20745 89
imp 20746 89
imp 1966 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
imp 20731 20238
imp 20756 89
imp 20757 89
imp 1966 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
imp 20766 119
imp 20755 20767
all 20768
all 20769
imp 2285 20770
all 20771
= 592 1953
imp 20773 89
all 20774
imp 20775 89
+ 1958 142
= 17 20777
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
imp 20776 20782
imp 20783 89
imp 20784 89
imp 17932 20785
imp 20786 89
imp 20787 89
imp 1966 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 17932 2157
imp 20797 89
imp 20798 89
imp 1966 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 119
imp 20796 20808
all 20809
all 20810
ind 2285
imp 17909 1203
spec 2170 17 4169
spec 20813 1 20814
mp 20807 20815 4169
subst 1205 1 51 20816 7623
spec 20813 5 20814
mp 20796 20818 4169
subst 768 51 1 20817 20819
intro 20820
intro 20821
gen 20822
gen 20823
mp 20811 20812 20824
= 17 8942
imp 20826 89
imp 17782 20827
imp 20828 89
imp 20829 89
all 20830
imp 18215 2303
all 20832
all 20833
imp 20834 18235
imp 20835 89
imp 20836 89
imp 1966 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 2497 20218
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
imp 20845 20850
imp 2082 2440
all 20852
all 20853
imp 20854 2184
imp 20855 89
imp 20856 89
imp 1966 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 2751 20251
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20865 20870
all 20871
spec 2256 127 4169
spec 20872 17 20873
spec 20851 5 20874
mp 20755 20875 4169
= 17 9143
imp 20877 89
imp 2497 20878
imp 20879 89
imp 20880 89
all 20881
= 592 18221
imp 20883 89
all 20884
imp 20885 89
+ 18226 142
= 17 20887
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 20886 20892
imp 20893 89
imp 20894 89
imp 20834 20895
imp 20896 89
imp 20897 89
imp 1966 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 18160 2440
all 20907
all 20908
imp 20909 18180
imp 20910 89
imp 20911 89
imp 1966 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 17606 20251
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20920 20925
spec 20280 127 20281
spec 20926 5 20927
mp 20906 20928 4169
= 9054 1
mp 20877 4169 4169
intro 20931
intro 20932
mp 20879 4169 20933
intro 20934
dne 20935
subst 1501 17 9143 20936 14015
= 9054 9046
imp 2469 19019
imp 20939 89
imp 20940 89
imp 1966 20941
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
= 13732 3754
imp 20950 89
all 20951
imp 20952 89
+ 3759 394
= 17 20954
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 20953 20959
imp 20960 89
imp 20961 89
imp 17595 20962
imp 20963 89
imp 20964 89
imp 1966 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
imp 17606 768
imp 20973 20974
imp 17622 19801
imp 20976 89
imp 20977 89
imp 1966 20978
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
imp 17633 119
imp 20986 20987
all 20988
spec 20989 5 4169
spec 20975 1 20990
= 127 1971
imp 20992 89
imp 20949 20993
mp 20949 4169 4169
intro 20995
intro 20996
mp 20994 4169 20997
intro 20998
dne 20999
mp 20949 20991 21000
mp 2497 4169 4169
intro 21002
intro 21003
mp 20879 4169 21004
intro 21005
dne 21006
mp 2497 21001 21007
refl 1971
law 21009
subst 20938 5 1 21008 21010
subst 20930 9143 17 20937 21011
mp 20992 4169 4169
intro 21013
intro 21014
mp 20994 4169 21015
intro 21016
dne 21017
subst 15422 1971 17 21012 21018
mp 10008 4169 21019
intro 21020
gen 21021
mp 20882 20929 21022
intro 21023
dne 21024
mp 37 4169 21025
intro 21026
gen 21027
mp 20831 20876 21028
intro 21029
dne 21030
intro 21031
intro 21032
gen 21033
gen 21034
intro 21035
gen 21036
mp 20772 20825 21037
gen 21038
mp 2287 20728 21039
intro 21040
imp 20831 89
= 127 9143
imp 21043 89
imp 2497 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
* 593 17
s 21050
= 7 21051
imp 21052 89
all 21053
imp 21054 89
* 1 21051
+ 21056 5
= 127 21057
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
imp 21055 21062
imp 21063 89
imp 21064 89
all 21065
= 394 348
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
imp 337 21071
imp 21072 89
imp 21073 89
all 21074
imp 21075 89
all 21076
spec 365 5 4169
spec 21077 1 21078
spec 363 127 21079
= 142 9046
imp 21081 89
imp 17606 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
spec 21085 1 4169
= 142 1959
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
imp 1957 21093
imp 21094 89
= 542 348
imp 21096 89
all 21097
imp 21098 89
imp 21099 89
imp 337 21100
imp 21101 89
= 542 2295
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
imp 2294 21107
imp 21108 89
imp 21102 21109
imp 2368 21110
all 21111
all 21112
= 184 2373
imp 21114 89
all 21115
imp 21116 89
+ 2378 17
= 142 21118
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
imp 21117 21123
imp 21124 89
imp 21125 89
imp 21113 21126
imp 21127 89
imp 21128 89
imp 21095 21129
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
spec 2495 17 4169
= 846 17986
imp 21136 89
all 21137
imp 21138 89
* 1 17986
+ 21140 51
= 127 21141
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
imp 21139 21146
imp 21147 89
* 1974 142
s 21149
= 2202 21150
imp 21151 89
all 21152
imp 21153 89
* 1 21150
+ 21155 2200
= 394 21156
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 21154 21161
imp 21162 89
imp 2036 21163
imp 2199 21164
all 21165
all 21166
imp 21167 21065
imp 21168 89
imp 21169 89
imp 21148 21170
imp 21171 89
spec 21132 5 4169
mp 21148 4169 4169
= 695 3752
imp 21175 89
all 21176
imp 21177 89
= 7 414
imp 21179 89
all 21180
imp 21181 89
* 1 414
+ 21183 5
= 542 21184
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
imp 21182 21189
imp 21190 89
* 1072 394
s 21192
= 2290 21193
imp 21194 89
all 21195
imp 21196 89
* 1 21193
+ 21198 2288
= 542 21199
imp 21200 89
all 21201
imp 21202 89
imp 21203 89
imp 21197 21204
imp 21205 89
imp 21191 21206
imp 21178 21207
* 1974 542
s 21209
= 2427 21210
imp 21211 89
all 21212
imp 21213 89
* 1 21210
+ 21215 2425
= 549 21216
imp 21217 89
all 21218
imp 21219 89
imp 21220 89
imp 21214 21221
imp 21222 89
imp 558 21223
imp 18160 21224
all 21225
spec 21226 5 4169
spec 21208 1 21227
imp 8135 12977
imp 10053 21229
= 592 17
imp 21231 89
all 21232
imp 21233 89
imp 123 13648
imp 21234 21235
all 21236
spec 140 6 4169
spec 21237 542 21238
spec 21230 2078 21239
mp 2199 21240 4169
spec 117 542 4169
mp 8124 21241 21242
mp 18277 21228 21243
mp 2036 21244 4169
intro 21245
intro 21246
gen 21247
gen 21248
mp 21167 4169 21249
mp 21064 21250 4169
intro 21251
mp 21169 21174 21252
intro 21253
mp 21172 21173 21254
intro 21255
mp 21134 21135 21256
intro 21257
mp 2497 4169 21258
* 948 17
s 21260
= 2128 21261
imp 21262 89
all 21263
imp 21264 89
* 1 21261
+ 21266 2126
= 127 21267
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
imp 21265 21272
imp 21273 89
= 592 21261
imp 21275 89
all 21276
imp 21277 89
+ 21266 142
= 127 21279
imp 21280 89
all 21281
imp 21282 89
imp 21283 89
imp 21278 21284
imp 21285 89
* 18219 127
s 21287
= 13732 21288
imp 21289 89
all 21290
imp 21291 89
* 1 21288
+ 21293 394
= 142 21294
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
imp 21292 21299
imp 21300 89
= 7 21288
imp 21302 89
all 21303
imp 21304 89
+ 21293 5
= 142 21306
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 21305 21311
imp 21312 89
imp 21313 15422
imp 21301 21314
* 18164 142
s 21316
= 184 21317
imp 21318 89
all 21319
imp 21320 89
* 1 21317
+ 21322 17
= 394 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 21321 21328
imp 21329 89
= 7 21317
imp 21331 89
all 21332
imp 21333 89
+ 21322 5
= 394 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 21334 21340
imp 21341 89
imp 21342 119
imp 21330 21343
all 21344
= 184 414
imp 21346 89
all 21347
imp 21348 89
+ 21183 17
= 542 21350
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 21349 21355
imp 21356 89
imp 21191 119
imp 21357 21358
all 21359
all 21360
= 549 492
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 490 21366
imp 21367 89
= 549 647
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 646 21373
imp 21374 89
imp 21375 119
imp 21368 21376
all 21377
all 21378
all 21379
spec 660 17 4169
spec 21380 5 21381
spec 21361 591 21382
spec 21345 127 21383
spec 21315 9143 21384
mp 21286 21385 4169
= 13732 593
imp 21387 89
all 21388
imp 21389 89
= 8112 2078
imp 21391 89
all 21392
imp 21393 89
* 2078 127
s 21395
= 7 21396
imp 21397 89
all 21398
imp 21399 89
* 1 21396
+ 21401 5
= 142 21402
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
imp 21400 21407
imp 21408 89
= 2049 21288
imp 21410 89
all 21411
imp 21412 89
+ 21293 2047
= 142 21414
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
imp 21413 21419
imp 21420 89
imp 21409 21421
imp 21394 21422
imp 18277 21164
all 21424
spec 21425 142 4169
spec 21423 1 21426
spec 107 591 4169
mp 21390 21427 21428
mp 21064 21429 4169
mp 21274 21386 21430
mp 21043 21259 21431
intro 21432
mp 21046 21088 21433
intro 21434
mp 21087 4169 21435
intro 21436
gen 21437
mp 21066 21080 21438
intro 21439
dne 21440
intro 21441
mp 2183 4169 4169
intro 21443
intro 21444
mp 2185 4169 21445
intro 21446
dne 21447
mp 2183 21442 21448
intro 21449
mp 2085 4169 4169
intro 21451
intro 21452
mp 2185 4169 21453
intro 21454
dne 21455
mp 2085 21450 21456
intro 21457
mp 2186 4169 4169
intro 21459
intro 21460
mp 2188 4169 21461
intro 21462
dne 21463
mp 2186 21458 21464
intro 21465
mp 1966 4169 4169
intro 21467
intro 21468
mp 2188 4169 21469
intro 21470
dne 21471
mp 1966 21466 21472
intro 21473
mp 2189 21474 4169
mp 21049 4169 21475
intro 21476
gen 21477
mp 2191 4169 21478
intro 21479
dne 21480
mp 21042 4169 21481
intro 21482
gen 21483
mp 2194 4169 21484
intro 21485
dne 21486
intro 21487
gen 21488
gen 21489
gen 21490
mp 2257 21041 21491
intro 21492
= 17 51
= 592 17986
imp 21495 89
all 21496
imp 21497 89
+ 21140 142
= 127 21499
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
imp 21498 21504
imp 21505 89
= 7 17986
imp 21507 89
all 21508
imp 21509 89
+ 21140 5
= 127 21511
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
imp 21510 21516
imp 21517 89
imp 21518 10043
imp 21506 21519
= 184 18058
imp 21521 89
all 21522
imp 21523 89
* 1 18058
+ 21525 17
= 142 21526
imp 21527 89
all 21528
imp 21529 89
imp 21530 89
imp 21524 21531
imp 21532 89
= 7 18058
imp 21534 89
all 21535
imp 21536 89
+ 21525 5
= 142 21538
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
imp 21537 21543
imp 21544 89
imp 21545 119
imp 21533 21546
all 21547
= 542 492
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
imp 490 21553
imp 21554 89
= 542 647
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 646 21560
imp 21561 89
imp 21562 119
imp 21555 21563
all 21564
all 21565
all 21566
spec 660 5 4169
spec 21567 1 21568
spec 658 0 21569
spec 21548 17 21570
spec 21520 51 21571
mp 2156 21572 4169
mp 1966 21573 4169
intro 21574
mp 2156 4169 4169
intro 21576
intro 21577
mp 2158 4169 21578
intro 21579
dne 21580
mp 2156 21575 21581
intro 21582
mp 2144 4169 4169
intro 21584
intro 21585
mp 2158 4169 21586
intro 21587
dne 21588
mp 2144 21583 21589
intro 21590
mp 2159 4169 4169
intro 21592
intro 21593
mp 2161 4169 21594
intro 21595
dne 21596
mp 2159 21591 21597
intro 21598
mp 2161 4169 21469
intro 21600
dne 21601
mp 1966 21599 21602
intro 21603
mp 2162 21604 4169
mp 21494 4169 21605
intro 21606
gen 21607
mp 2164 4169 21608
intro 21609
dne 21610
mp 1201 4169 21611
intro 21612
gen 21613
mp 2167 4169 21614
intro 21615
dne 21616
intro 21617
gen 21618
gen 21619
mp 2171 21493 21620
intro 21621
= 9370 17
spec 8745 59 4169
* 394 69
= 21625 1
* 9122 5
= 21627 1
= 21627 64
refl 9369
law 21630
subst 21629 761 127 4169 21631
subst 21628 268 17 4169 21632
= 1 21627
spec 9602 1 9608
subst 21634 9369 9370 21635 21631
subst 21626 9369 17 21633 21636
mp 21623 21624 21637
intro 21638
mp 8747 4169 21639
intro 21640
gen 21641
mp 271 4169 21642
intro 21643
dne 21644
mp 3332 4169 21645
intro 21646
gen 21647
mp 271 4169 21648
intro 21649
dne 21650
intro 21651
intro 21652
gen 21653
gen 21654
gen 21655
mp 1159 21622 21656
intro 21657
imp 2195 89
all 21659
imp 21660 89
imp 2123 21661
all 21662
imp 2168 89
all 21664
imp 21665 89
ind 2123
spec 21664 51 4169
spec 2005 1 4169
mp 2005 21668 21669
intro 21670
mp 21666 21667 21671
imp 20766 89
all 21673
imp 21674 89
spec 21673 2552 4169
s 9338
+ 21677 1
= 21678 18284
imp 21679 89
all 21680
imp 21681 89
+ 18289 9338
= 17 21683
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
imp 21682 21688
imp 21689 89
imp 21690 89
imp 20731 21691
imp 21692 89
imp 21693 89
imp 1966 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 2245 21702
s 14529
+ 21704 1
= 21705 2091
imp 21706 89
all 21707
imp 21708 89
+ 2096 14529
= 17 21710
imp 21711 89
all 21712
imp 21713 89
imp 21714 89
imp 21709 21715
imp 21716 89
imp 21717 89
imp 20037 21718
imp 21719 89
imp 21720 89
imp 1966 21721
imp 21722 89
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
imp 2317 21729
all 21730
spec 2119 17 4169
spec 21731 5 21732
spec 21703 1 21733
mp 2077 21734 4169
mp 2116 21676 21735
intro 21736
mp 21675 4169 21737
intro 21738
gen 21739
mp 2122 4169 21740
intro 21741
dne 21742
intro 21743
gen 21744
mp 21663 21672 21745
gen 21746
mp 2125 21658 21747
intro 21748
s 12270
+ 21750 1
= 21751 18284
imp 21752 89
all 21753
imp 21754 89
+ 18289 12270
= 17 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21755 21761
imp 21762 89
imp 21763 89
imp 20731 21764
imp 21765 89
imp 21766 89
imp 1966 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
s 9347
+ 21776 1
= 21777 18221
imp 21778 89
all 21779
imp 21780 89
+ 18226 9347
= 17 21782
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 21781 21787
imp 21788 89
imp 21789 89
imp 20834 21790
imp 21791 89
imp 21792 89
imp 1966 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
all 21799
imp 21800 89
imp 1041 355
imp 18215 21802
all 21803
all 21804
imp 21805 89
imp 21789 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
all 21812
imp 558 355
imp 18160 21814
all 21815
all 21816
imp 21817 89
imp 18179 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
= 896 722
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
imp 719 21831
imp 21832 89
imp 21833 355
imp 713 21834
all 21835
all 21836
imp 21837 89
imp 709 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
all 21846
all 21847
spec 745 5 4169
spec 21848 1 21849
spec 743 313 21850
spec 21826 945 21851
* 542 720
s 21853
+ 21854 1
= 21855 18166
imp 21856 89
all 21857
imp 21858 89
+ 18171 21853
= 17 21860
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
imp 21859 21865
imp 21866 89
imp 21867 89
imp 20909 21868
imp 21869 89
imp 21870 89
imp 1966 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
imp 19305 2692
all 21880
all 21881
* 549 896
s 21883
+ 21884 1
= 21885 19311
imp 21886 89
all 21887
imp 21888 89
+ 19316 21883
= 17 21890
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
imp 21889 21895
imp 21896 89
imp 21897 89
imp 21882 21898
imp 21899 89
imp 21900 89
imp 1966 21901
imp 21902 89
imp 21903 89
all 21904
imp 21905 89
imp 21906 89
all 21907
imp 21908 89
= 127 1959
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
imp 1957 21914
imp 21915 89
= 394 2432
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
imp 2431 21921
imp 21922 89
imp 21073 21923
imp 18160 21924
all 21925
all 21926
= 127 21860
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
imp 21859 21932
imp 21933 89
imp 21934 89
imp 21927 21935
imp 21936 89
imp 21937 89
imp 21916 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
spec 21907 5 4169
spec 21941 1 4169
= 846 18058
imp 21946 89
all 21947
imp 21948 89
+ 21525 51
= 142 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21949 21955
imp 21956 89
= 246 2078
imp 21958 89
all 21959
imp 21960 89
= 246 2470
imp 21962 89
all 21963
imp 21964 89
= 7 863
imp 21966 89
all 21967
imp 21968 89
+ 868 5
= 394 21970
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 21969 21975
imp 21976 89
imp 21977 21518
imp 21965 21978
spec 21804 0 4169
spec 21979 51 21980
spec 250 394 4169
mp 21961 21981 21982
mp 21957 21983 4169
mp 1966 4169 21984
= 5 549
imp 21986 89
* 1974 394
s 21988
= 2290 21989
imp 21990 89
all 21991
imp 21992 89
* 1 21989
+ 21994 2288
= 542 21995
imp 21996 89
all 21997
imp 21998 89
imp 21999 89
imp 21993 22000
imp 22001 89
+ 1974 1
= 22003 3752
imp 22004 89
all 22005
imp 22006 89
= 1273 4234
imp 22008 89
all 22009
imp 22010 89
* 1072 542
s 22012
= 7 22013
imp 22014 89
all 22015
imp 22016 89
* 1 22013
+ 22018 5
= 549 22019
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 22017 22024
imp 22025 89
* 1072 142
s 22027
= 7 22028
imp 22029 89
all 22030
imp 22031 89
* 1 22028
+ 22033 5
= 394 22034
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
imp 22032 22039
imp 22040 89
imp 22026 22041
imp 22011 22042
imp 729 1041
imp 19305 22044
all 22045
spec 22046 6 4169
spec 22043 9359 22047
= 1273 6
imp 22049 89
all 22050
imp 22051 89
imp 12977 22052
spec 190 6 4169
spec 22053 549 22054
mp 2368 22055 4169
mp 22007 22048 22056
= 2427 22013
imp 22058 89
all 22059
imp 22060 89
+ 22018 2425
= 549 22062
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
imp 22061 22067
imp 22068 89
imp 1068 22069
imp 10072 22070
* 1974 549
s 22072
= 2679 22073
imp 22074 89
all 22075
imp 22076 89
* 1 22073
+ 22078 2677
= 720 22079
imp 22080 89
all 22081
imp 22082 89
imp 22083 89
imp 22077 22084
imp 22085 89
imp 729 22086
imp 3731 22087
all 22088
spec 22089 5 4169
spec 22071 1 22090
mp 2368 22091 4169
all 22046
imp 19344 2022
all 22094
all 22095
= 695 4234
imp 22097 89
all 22098
imp 22099 89
imp 654 1068
imp 22100 22101
imp 22096 22102
= 184 6866
imp 22104 89
all 22105
imp 22106 89
* 183 896
s 22108
= 7 22109
imp 22110 89
all 22111
imp 22112 89
* 1 22109
+ 22114 5
= 903 22115
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
imp 22113 22120
imp 22121 89
imp 22122 729
imp 22107 22123
all 22124
all 22125
imp 1041 729
imp 19305 22127
imp 22126 22128
all 22129
* 183 903
s 22131
= 7 22132
imp 22133 89
all 22134
imp 22135 89
* 1 22132
+ 22137 5
= 949 22138
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
imp 22136 22143
imp 22144 89
imp 22145 2021
imp 541 22146
all 22147
all 22148
imp 558 2021
imp 2029 22150
imp 22149 22151
all 22152
all 22153
* 183 949
s 22155
= 7 22156
imp 22157 89
all 22158
imp 22159 89
* 1 22156
+ 22161 5
= 956 22162
imp 22163 89
all 22164
imp 22165 89
imp 22166 89
imp 22160 22167
imp 22168 89
= 903 551
imp 22170 89
all 22171
imp 22172 89
imp 22173 89
imp 548 22174
imp 22175 89
imp 22169 22176
imp 541 22177
all 22178
all 22179
= 720 673
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
imp 671 22185
imp 22186 89
imp 22187 22122
imp 2029 22188
imp 22180 22189
all 22190
all 22191
all 22192
* 183 956
s 22194
= 7 22195
imp 22196 89
all 22197
imp 22198 89
* 1 22195
+ 22200 5
= 3179 22201
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
imp 22199 22206
imp 22207 89
imp 22208 558
imp 541 22209
all 22210
all 22211
imp 2036 22145
imp 2029 22213
imp 22212 22214
all 22215
all 22216
all 22217
all 22218
= 3732 2014
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
imp 2012 22224
imp 22225 89
imp 22226 558
imp 541 22227
all 22228
all 22229
= 956 551
imp 22231 89
all 22232
imp 22233 89
imp 22234 89
imp 548 22235
imp 22236 89
imp 2036 22237
imp 2029 22238
imp 22230 22239
all 22240
all 22241
all 22242
all 22243
all 22244
spec 2045 394 4169
spec 22245 142 22246
spec 22219 127 22247
spec 22193 17 22248
spec 22154 2470 22249
spec 22130 5 22250
spec 22103 1 22251
mp 22093 22252 4169
mp 18215 22253 4169
mp 355 22254 4169
mp 1041 22092 22255
mp 22002 22057 22256
intro 22257
= 25 720
imp 22259 89
all 22260
imp 22261 89
imp 769 12977
imp 136 22263
spec 225 5 4169
spec 22264 549 22265
spec 18602 549 18603
mp 18215 22267 4169
mp 22262 22266 22268
mp 21987 22269 4169
mp 2368 22258 22270
mp 2302 4169 22271
intro 22272
s 9281
+ 22274 1
s 6
* 22276 142
s 22277
= 22275 22278
imp 22279 89
all 22280
imp 22281 89
* 1 22278
+ 22283 9281
= 394 22284
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
imp 22282 22289
imp 22290 89
subst 1399 5 549 4169 8156
* 19348 142
s 22293
= 2427 22294
imp 22295 89
all 22296
imp 22297 89
* 1 22294
+ 22299 2425
= 394 22300
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
imp 22298 22305
imp 22306 89
* 3752 127
s 22308
= 7 22309
imp 22310 89
all 22311
imp 22312 89
* 1 22309
+ 22314 5
= 142 22315
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 22313 22320
imp 22321 89
= 8125 22309
imp 22323 89
all 22324
imp 22325 89
+ 22314 549
= 142 22327
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
imp 22326 22332
imp 22333 89
+ 3752 1
* 4234 142
s 22336
= 22335 22337
imp 22338 89
all 22339
imp 22340 89
* 1 22337
+ 22342 720
= 394 22343
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
imp 22341 22348
imp 22349 89
= 7 22337
imp 22351 89
all 22352
imp 22353 89
+ 22342 5
= 394 22355
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
imp 22354 22360
imp 22361 89
imp 22362 13827
imp 22350 22363
* 4437 394
s 22365
= 184 22366
imp 22367 89
all 22368
imp 22369 89
* 1 22366
+ 22371 17
= 542 22372
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
imp 22370 22377
imp 22378 89
= 7 22366
imp 22380 89
all 22381
imp 22382 89
+ 22371 5
= 542 22384
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
imp 22383 22389
imp 22390 89
imp 22391 119
imp 22379 22392
all 22393
imp 1068 119
imp 891 22395
all 22396
all 22397
= 720 492
imp 22399 89
all 22400
imp 22401 89
imp 22402 89
imp 490 22403
imp 22404 89
= 720 647
imp 22406 89
all 22407
imp 22408 89
imp 22409 89
imp 646 22410
imp 22411 89
imp 22412 119
imp 22405 22413
all 22414
all 22415
all 22416
spec 660 127 4169
spec 22417 17 22418
spec 22398 549 22419
spec 22394 542 22420
spec 22364 1 22421
* 3752 394
s 22423
= 8125 22424
imp 22425 89
all 22426
imp 22427 89
* 1 22424
+ 22429 549
= 542 22430
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
imp 22428 22435
imp 22436 89
= 22335 3752
imp 22438 89
all 22439
imp 22440 89
+ 4234 1
= 22442 4234
imp 22443 89
all 22444
imp 22445 89
* 4234 542
s 22447
= 7 22448
imp 22449 89
all 22450
imp 22451 89
* 1 22448
+ 22453 5
= 549 22454
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
imp 22452 22459
imp 22460 89
imp 22461 22362
imp 22446 22462
spec 22046 549 4169
spec 22463 542 22464
spec 107 2470 4169
mp 22441 22465 22466
mp 22437 22467 4169
mp 22334 22422 22468
= 184 455
imp 22470 89
all 22471
imp 22472 89
* 1 455
+ 22474 17
= 394 22475
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
imp 22473 22480
imp 22481 89
subst 22482 5 549 4169 4169
mp 22322 22469 22483
subst 22307 542 1 22484 4169
subst 22291 549 5 22292 22485
mp 2302 4169 22486
intro 22487
mp 21987 22273 22488
intro 22489
dne 22490
intro 22491
intro 22492
gen 22493
gen 22494
mp 20834 4169 22495
mp 21789 22496 4169
intro 22497
mp 21792 21985 22498
intro 22499
mp 21795 21945 22500
intro 22501
mp 21943 21944 22502
intro 22503
intro 22504
mp 21805 4169 4169
intro 22506
intro 22507
mp 21807 4169 22508
intro 22509
dne 22510
mp 21805 22505 22511
intro 22512
mp 21789 4169 4169
intro 22514
intro 22515
mp 21807 4169 22516
intro 22517
dne 22518
mp 21789 22513 22519
intro 22520
mp 21808 22521 4169
mp 21909 4169 22522
intro 22523
gen 22524
mp 21810 4169 22525
intro 22526
dne 22527
mp 21879 4169 22528
intro 22529
gen 22530
mp 21813 21852 22531
intro 22532
dne 22533
intro 22534
mp 709 4169 4169
intro 22536
intro 22537
mp 2067 4169 22538
intro 22539
dne 22540
mp 709 22535 22541
intro 22542
mp 2065 4169 4169
intro 22544
intro 22545
mp 2067 4169 22546
intro 22547
dne 22548
mp 2065 22543 22549
intro 22550
mp 2068 4169 4169
intro 22552
intro 22553
mp 2070 4169 22554
intro 22555
dne 22556
mp 2068 22551 22557
intro 22558
mp 2070 4169 21469
intro 22560
dne 22561
mp 1966 22559 22562
intro 22563
mp 2071 22564 4169
mp 21801 4169 22565
intro 22566
gen 22567
mp 2073 4169 22568
intro 22569
dne 22570
mp 21775 4169 22571
intro 22572
gen 22573
mp 2076 4169 22574
intro 22575
dne 22576
intro 22577
gen 22578
gen 22579
gen 22580
mp 2120 21749 22581
intro 22582
imp 927 89
all 22584
imp 2021 89
all 22586
imp 22587 89
= 903 348
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
imp 337 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
all 22598
spec 365 542 4169
spec 22599 394 22600
spec 22588 5 22601
= 184 914
imp 22603 89
all 22604
imp 22605 89
+ 919 17
= 720 22607
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
imp 22606 22612
imp 22613 89
* 591 720
s 22615
= 7 22616
imp 22617 89
all 22618
imp 22619 89
* 1 22616
+ 22621 5
= 896 22622
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
imp 22620 22627
imp 22628 89
= 7 2845
imp 22630 89
all 22631
imp 22632 89
+ 2850 5
= 549 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 22633 22639
imp 22640 89
imp 22641 119
imp 2858 22642
* 593 549
s 22644
= 184 22645
imp 22646 89
all 22647
imp 22648 89
* 1 22645
+ 22650 17
= 720 22651
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
imp 22649 22656
imp 22657 89
= 7 22645
imp 22659 89
all 22660
imp 22661 89
+ 22650 5
= 720 22663
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
imp 22662 22668
imp 22669 89
imp 22670 119
imp 22658 22671
all 22672
= 7 1043
imp 22674 89
all 22675
imp 22676 89
+ 1048 5
= 896 22678
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
imp 22677 22683
imp 22684 89
imp 22685 119
imp 1056 22686
all 22687
all 22688
= 903 492
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
imp 490 22694
imp 22695 89
= 903 647
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 646 22701
imp 22702 89
imp 22703 119
imp 22696 22704
all 22705
all 22706
all 22707
spec 660 394 4169
spec 22708 142 22709
spec 22689 17 22710
spec 22673 1 22711
spec 22643 5 22712
= 695 142
imp 22714 89
all 22715
imp 22716 89
= 592 394
imp 22718 89
all 22719
imp 22720 89
imp 22629 22641
imp 22721 22722
imp 713 22123
all 22724
spec 22725 17 4169
spec 22723 1 22726
mp 22717 22727 4169
mp 927 22728 4169
mp 21191 22713 22729
mp 21357 22730 4169
subst 22629 1 5 22731 4169
mp 22614 4169 22732
intro 22733
gen 22734
mp 22585 22602 22735
intro 22736
dne 22737
intro 22738
intro 22739
intro 22740
gen 22741
gen 22742
gen 22743
gen 22744
gen 22745
gen 22746
gen 22747
mp 2046 22583 22748
intro 22749
imp 393 298
imp 259 22751
all 22752
+ 394 17
+ 22754 1
= 22755 5
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
imp 22753 22760
imp 22761 89
imp 22762 89
imp 259 22763
imp 22764 89
imp 22765 89
all 22766
+ 542 127
+ 22768 1
= 22769 5
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
imp 301 22774
imp 22775 89
imp 22776 89
imp 259 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
spec 311 128 4169
spec 22782 5 22783
imp 2021 355
imp 2199 22785
all 22786
all 22787
imp 22788 89
imp 2269 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
imp 729 680
imp 713 22798
all 22799
all 22800
imp 22801 89
all 22802
imp 6758 298
imp 259 22804
all 22805
imp 2021 680
imp 2199 22807
all 22808
all 22809
imp 22810 89
all 22811
imp 22812 89
imp 5462 22813
imp 22806 22814
imp 259 22815
imp 22122 680
imp 541 22817
all 22818
all 22819
imp 22820 89
all 22821
imp 22822 89
imp 5583 22823
imp 301 22824
imp 259 22825
all 22826
= 949 551
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
imp 548 22832
imp 22833 89
imp 22834 680
imp 541 22835
all 22836
all 22837
imp 22838 89
all 22839
imp 22840 89
imp 8135 22841
imp 301 22842
imp 259 22843
all 22844
all 22845
spec 693 142 4169
spec 22846 127 22847
spec 22827 17 22848
spec 22816 1 22849
mp 259 22850 4169
mp 22753 22851 4169
= 2518 22754
imp 22853 89
all 22854
imp 22855 89
= 2669 22768
imp 22857 89
all 22858
imp 22859 89
imp 22773 5462
imp 22860 22861
imp 123 5583
imp 16962 22863
all 22864
spec 140 142 4169
spec 22865 15200 22866
spec 22862 1 22867
= 15200 15200
spec 22854 5 4169
refl 15200
law 22871
mp 22869 22870 22872
intro 22873
mp 22856 22868 22874
mp 22759 22875 4169
mp 5381 22852 22876
= 13732 2373
imp 22878 89
all 22879
imp 22880 89
+ 2378 394
= 17 22882
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
imp 22881 22887
imp 22888 89
imp 22122 355
imp 2368 22890
all 22891
all 22892
imp 22893 89
imp 22889 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
s 18630
= 592 22903
imp 22904 89
all 22905
imp 22906 89
* 1 22903
+ 22908 142
= 5 22909
imp 22910 89
all 22911
imp 22912 89
imp 22913 89
imp 22907 22914
imp 22915 89
= 142 1034
imp 22917 89
all 22918
imp 22919 89
imp 22920 89
imp 1032 22921
imp 22922 89
= 127 1034
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
imp 1032 22928
imp 22929 89
imp 22923 22930
imp 2199 22931
all 22932
all 22933
imp 22934 89
imp 22916 22935
imp 22936 89
imp 22937 89
all 22938
imp 6758 446
imp 259 22940
all 22941
imp 13700 527
imp 259 22943
all 22944
* 2078 142
s 22946
= 184 22947
imp 22948 89
all 22949
imp 22950 89
* 1 22947
+ 22952 17
= 5 22953
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
imp 22951 22958
imp 22959 89
= 394 551
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
imp 548 22965
imp 22966 89
imp 22967 565
imp 2368 22968
all 22969
all 22970
imp 22971 89
imp 22960 22972
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
imp 294 22977
imp 22945 22978
imp 523 22979
imp 294 398
imp 259 22981
all 22982
= 5 21350
imp 22984 89
all 22985
imp 22986 89
imp 22987 89
imp 21349 22988
imp 22989 89
= 542 722
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
imp 719 22995
imp 22996 89
= 127 722
imp 22998 89
all 22999
imp 23000 89
imp 23001 89
imp 719 23002
imp 23003 89
imp 22997 23004
imp 541 23005
all 23006
all 23007
imp 23008 89
imp 22990 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 393 23014
imp 22983 23015
imp 389 23016
all 23017
spec 581 1 4169
spec 580 5 23019
spec 23018 127 23020
spec 22980 17 23021
mp 255 23022 4169
mp 22942 23023 4169
= 22769 17
imp 23025 89
all 23026
imp 23027 89
= 128 22768
imp 23029 89
all 23030
imp 23031 89
+ 549 142
= 143 23033
imp 23034 89
all 23035
imp 23036 89
+ 23033 1
= 23038 5
imp 23039 89
all 23040
imp 23041 89
imp 23042 665
imp 23037 23043
spec 10332 22754 10333
spec 23044 5 23045
= 6778 22754
spec 23030 394 4169
spec 14863 394 14864
mp 23047 23048 23049
intro 23050
mp 23032 23046 23051
mp 23028 23052 4169
mp 132 23024 23053
= 8112 2472
imp 23055 89
all 23056
imp 23057 89
+ 2477 542
= 17 23059
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
imp 23058 23064
imp 23065 89
imp 22145 355
imp 2466 23067
all 23068
all 23069
imp 23070 89
imp 23066 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
spec 23077 1 4169
imp 2021 22930
imp 2199 23081
all 23082
all 23083
imp 23084 89
imp 22916 23085
imp 23086 89
spec 22897 17 4169
mp 22916 4169 4169
= 394 1061
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
imp 1060 23094
imp 23095 89
= 142 1061
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
imp 1060 23101
imp 23102 89
imp 23096 23103
imp 10053 23104
= 394 722
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
imp 719 23110
imp 23111 89
imp 22997 23112
imp 2466 23113
all 23114
spec 23115 5 4169
spec 23105 1 23116
mp 2199 23117 4169
= 7 898
imp 23119 89
all 23120
imp 23121 89
+ 904 5
= 903 23123
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
imp 23122 23128
imp 23129 89
imp 23130 23096
imp 10053 23131
imp 22145 22997
imp 2466 23133
all 23134
spec 23135 5 4169
spec 23132 1 23136
mp 2199 23137 4169
mp 2021 23138 4169
mp 22923 23118 23139
intro 23140
intro 23141
gen 23142
gen 23143
mp 23084 23089 23144
intro 23145
mp 23087 23088 23146
intro 23147
mp 22899 23080 23148
intro 23149
intro 23150
mp 22934 4169 4169
intro 23152
intro 23153
mp 22936 4169 23154
intro 23155
dne 23156
mp 22934 23151 23157
intro 23158
intro 23089
intro 23160
mp 22936 4169 23161
intro 23162
dne 23163
mp 22916 23159 23164
intro 23165
mp 22937 23166 4169
mp 23079 4169 23167
intro 23168
gen 23169
mp 22939 23054 23170
intro 23171
dne 23172
mp 22902 4169 23173
intro 23174
gen 23175
mp 22803 22877 23176
intro 23177
dne 23178
intro 23179
mp 22759 4169 4169
intro 23181
intro 23182
mp 22761 4169 23183
intro 23184
dne 23185
mp 22759 23180 23186
intro 23187
mp 22753 4169 4169
intro 23189
intro 23190
mp 22761 4169 23191
intro 23192
dne 23193
mp 22753 23188 23194
intro 23195
mp 22762 4169 4169
intro 23197
intro 23198
mp 22764 4169 23199
intro 23200
dne 23201
mp 22762 23196 23202
intro 23203
mp 259 4169 4169
intro 23205
intro 23206
mp 22764 4169 23207
intro 23208
dne 23209
mp 259 23204 23210
intro 23211
mp 22765 23212 4169
mp 22797 4169 23213
intro 23214
gen 23215
mp 22767 22784 23216
intro 23217
dne 23218
gen 23219
gen 23220
gen 23221
gen 23222
mp 746 22750 23223
intro 23224
imp 729 22930
imp 1097 23226
all 23227
all 23228
imp 23229 89
all 23230
imp 23231 89
imp 294 23232
all 23233
spec 23233 5 4169
mp 12850 23235 12872
intro 23236
= 184 591
imp 23238 89
all 23239
imp 23240 89
imp 23241 23226
all 23242
all 23243
imp 23244 89
all 23245
imp 23246 89
imp 453 23247
imp 23233 23248
all 23249
imp 1970 681
all 23251
all 23252
imp 23253 89
all 23254
imp 23255 89
imp 6537 23256
ind 23233
= 0 348
imp 23259 89
all 23260
imp 23261 89
imp 23262 89
imp 337 23263
imp 23264 89
imp 1041 23265
imp 1970 23266
all 23267
all 23268
spec 23254 0 4169
= 184 17
imp 23271 89
all 23272
imp 23273 89
spec 196 5 4169
= 695 0
imp 23276 89
all 23277
imp 23278 89
imp 112 12977
imp 23279 23280
spec 21237 0 21238
spec 23281 5 23282
mp 1970 23283 4169
mp 6537 23284 6539
mp 23274 23275 23285
intro 23286
dne 23287
intro 23288
intro 23289
gen 23290
gen 23291
mp 23269 23270 23292
intro 23293
intro 23294
mp 23257 23258 23295
mp 294 4169 4169
= 184 593
imp 23298 89
all 23299
imp 23300 89
imp 2021 565
imp 23301 23302
all 23303
all 23304
imp 23305 89
all 23306
imp 23307 89
imp 1068 89
all 23309
imp 729 89
all 23311
imp 23312 89
= 896 348
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
imp 337 23318
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
all 23323
spec 365 394 4169
spec 23324 142 23325
spec 23313 5 23326
imp 22122 23004
imp 2082 23328
all 23329
all 23330
imp 23331 89
all 23332
imp 23333 89
* 591 394
s 23335
= 184 23336
imp 23337 89
all 23338
imp 23339 89
* 1 23336
+ 23341 17
= 5 23342
imp 23343 89
all 23344
imp 23345 89
imp 23346 89
imp 23340 23347
imp 23348 89
imp 23112 23004
imp 713 23350
all 23351
all 23352
imp 23353 89
imp 23349 23354
imp 23355 89
imp 23356 89
all 23357
imp 6758 1777
imp 259 23359
all 23360
* 593 542
s 23362
= 184 23363
imp 23364 89
all 23365
imp 23366 89
* 1 23363
+ 23368 17
= 5 23369
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
imp 23367 23374
imp 23375 89
= 542 2014
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
imp 2012 23381
imp 23382 89
= 127 2014
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
imp 2012 23388
imp 23389 89
imp 23383 23390
imp 2199 23391
all 23392
all 23393
imp 23394 89
imp 23376 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 6758 23400
imp 23361 23401
imp 8687 23402
imp 294 3161
imp 259 23404
all 23405
= 5 22607
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
imp 22606 23411
imp 23412 89
= 549 22115
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
imp 22113 23418
imp 23419 89
= 127 22115
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
imp 22113 23425
imp 23426 89
imp 23420 23427
imp 541 23428
all 23429
all 23430
imp 23431 89
imp 23413 23432
imp 23433 89
imp 23434 89
all 23435
imp 23436 89
imp 13700 23437
imp 23406 23438
imp 8464 23439
all 23440
= 720 551
imp 23442 89
all 23443
imp 23444 89
imp 23445 89
imp 548 23446
imp 23447 89
imp 23448 565
imp 541 23449
all 23450
all 23451
imp 23452 89
imp 537 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
imp 294 23458
imp 530 23459
imp 523 23460
all 23461
all 23462
spec 581 5 4169
spec 23463 127 23464
spec 23441 17 23465
spec 23403 1 23466
mp 389 23467 4169
= 8 549
imp 23469 89
all 23470
imp 23471 89
imp 23472 1777
imp 259 23473
spec 23474 1 4169
mp 259 23475 4169
= 143 542
imp 23477 89
all 23478
imp 23479 89
imp 12948 5463
spec 140 1 4169
spec 139 127 23482
spec 23481 394 23483
mp 393 23484 4169
mp 23480 23485 4169
mp 13700 23476 23486
intro 23487
intro 23488
gen 23489
mp 401 23468 23490
= 3366 142
imp 23492 89
all 23493
imp 23494 89
imp 8135 123
imp 22262 23496
spec 139 542 23482
spec 23497 127 23498
* 591 549
s 23500
= 7 23501
imp 23502 89
all 23503
imp 23504 89
* 1 23501
+ 23506 5
= 720 23507
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
imp 23505 23512
imp 23513 89
= 8 720
imp 23515 89
all 23516
imp 23517 89
imp 23514 23518
= 8 896
imp 23520 89
all 23521
imp 23522 89
imp 2021 23523
all 23524
= 8 903
imp 23526 89
all 23527
imp 23528 89
imp 22595 23529
all 23530
all 23531
spec 586 542 4169
spec 23532 394 23533
spec 23525 17 23534
spec 23519 1 23535
mp 1068 23536 4169
mp 23472 23499 23537
mp 23495 23538 4169
mp 393 23491 23539
imp 22145 23390
imp 18277 23541
all 23542
all 23543
imp 23544 89
all 23545
imp 23546 89
spec 23545 1 4169
= 5 394
imp 23549 89
= 695 549
imp 23551 89
all 23552
imp 23553 89
= 542 22678
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
imp 22677 23559
imp 23560 89
= 142 22678
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
imp 22677 23566
imp 23567 89
imp 23561 23568
imp 23554 23569
= 394 22115
imp 23571 89
all 23572
imp 23573 89
imp 23574 89
imp 22113 23575
imp 23576 89
imp 23420 23577
imp 2368 23578
all 23579
spec 23580 5 4169
spec 23570 1 23581
mp 713 23582 4169
* 313 903
s 23584
= 7 23585
imp 23586 89
all 23587
imp 23588 89
* 1 23585
+ 23590 5
= 949 23591
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
imp 23589 23596
imp 23597 89
imp 23598 23561
imp 23554 23599
imp 22169 23420
imp 2368 23601
all 23602
spec 23603 5 4169
spec 23600 1 23604
mp 713 23605 4169
mp 22122 23606 4169
mp 23112 23583 23607
intro 23608
spec 22264 394 22265
spec 18602 394 18603
mp 2082 23611 4169
mp 12953 23610 23612
mp 23550 23613 4169
mp 713 23609 23614
mp 23004 4169 23615
intro 23616
* 6 720
s 23618
= 184 23619
imp 23620 89
all 23621
imp 23622 89
* 1 23619
+ 23624 17
= 142 23625
imp 23626 89
all 23627
imp 23628 89
imp 23629 89
imp 23623 23630
imp 23631 89
subst 1399 5 394 4169 8156
* 2078 896
s 23634
= 7 23635
imp 23636 89
all 23637
imp 23638 89
* 1 23635
+ 23640 5
= 903 23641
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
imp 23639 23646
imp 23647 89
* 2470 720
s 23649
= 7 23650
imp 23651 89
all 23652
imp 23653 89
* 1 23650
+ 23655 5
= 142 23656
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
imp 23654 23661
imp 23662 89
= 592 23635
imp 23664 89
all 23665
imp 23666 89
+ 23640 142
= 903 23668
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
imp 23667 23673
imp 23674 89
* 2470 903
s 23676
= 13732 23677
imp 23678 89
all 23679
imp 23680 89
* 1 23677
+ 23682 394
= 949 23683
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
imp 23681 23688
imp 23689 89
= 7 23677
imp 23691 89
all 23692
imp 23693 89
+ 23682 5
= 949 23695
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
imp 23694 23700
imp 23701 89
imp 23702 15422
imp 23690 23703
* 3752 949
s 23705
= 184 23706
imp 23707 89
all 23708
imp 23709 89
* 1 23706
+ 23711 17
= 956 23712
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
imp 23710 23717
imp 23718 89
= 7 23706
imp 23720 89
all 23721
imp 23722 89
+ 23711 5
= 956 23724
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
imp 23723 23729
imp 23730 89
imp 23731 119
imp 23719 23732
all 23733
* 313 956
s 23735
= 184 23736
imp 23737 89
all 23738
imp 23739 89
* 1 23736
+ 23741 17
= 3179 23742
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
imp 23740 23747
imp 23748 89
= 7 23736
imp 23750 89
all 23751
imp 23752 89
+ 23741 5
= 3179 23754
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 23753 23759
imp 23760 89
imp 23761 119
imp 23749 23762
all 23763
all 23764
= 3732 492
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 490 23770
imp 23771 89
= 3732 647
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
imp 646 23777
imp 23778 89
imp 23779 119
imp 23772 23780
all 23781
all 23782
all 23783
spec 660 896 4169
spec 23784 720 23785
spec 23765 394 23786
spec 23734 127 23787
spec 23704 1 23788
mp 23675 23789 4169
mp 23648 23790 4169
subst 23663 127 1 23791 4169
intro 23792
* 6 903
s 23794
= 184 23795
imp 23796 89
all 23797
imp 23798 89
* 1 23795
+ 23800 17
= 949 23801
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 23799 23806
imp 23807 89
refl 394
law 23809
subst 7685 394 5 23633 23810
subst 23808 5 394 23811 4169
mp 23648 23793 23812
subst 23632 394 5 23633 23813
mp 23004 4169 23814
intro 23815
mp 23550 23617 23816
intro 23817
dne 23818
intro 23819
intro 23820
gen 23821
gen 23822
mp 23331 23548 23823
intro 23824
intro 23825
mp 23353 4169 4169
intro 23827
intro 23828
mp 23355 4169 23829
intro 23830
dne 23831
mp 23353 23826 23832
intro 23833
mp 23349 4169 4169
intro 23835
intro 23836
mp 23355 4169 23837
intro 23838
dne 23839
mp 23349 23834 23840
intro 23841
mp 23356 23842 4169
mp 23547 4169 23843
intro 23844
gen 23845
mp 23358 23540 23846
intro 23847
dne 23848
mp 23334 4169 23849
intro 23850
gen 23851
mp 23310 23327 23852
intro 23853
dne 23854
mp 23308 4169 23855
intro 23856
gen 23857
mp 23231 23297 23858
intro 23859
dne 23860
intro 23861
= 25 183
imp 23863 89
all 23864
imp 23865 89
imp 201 123
imp 23866 23867
spec 139 208 23482
spec 23868 17 23869
spec 117 1 4169
mp 117 23870 23871
mp 453 23872 4169
mp 294 23862 23873
intro 23874
intro 23875
gen 23876
mp 23250 23296 23877
mp 23234 23237 23878
intro 23879
intro 23880
intro 23881
gen 23882
gen 23883
gen 23884
gen 23885
mp 694 23225 23886
intro 23887
+ 500 5
= 23889 394
imp 23890 89
all 23891
imp 23892 89
imp 23893 89
imp 646 23894
imp 23895 89
+ 500 17
= 23897 394
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 490 23902
imp 23903 89
= 695 23336
imp 23905 89
all 23906
imp 23907 89
* 23336 1
+ 23909 127
= 23910 542
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
imp 23908 23915
imp 23916 89
= 7 23336
imp 23918 89
all 23919
imp 23920 89
+ 23909 5
= 23922 542
imp 23923 89
all 23924
imp 23925 89
imp 23926 89
imp 23921 23927
imp 23928 89
imp 23929 768
imp 23917 23930
* 23363 1
+ 23932 17
= 23933 549
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
imp 23367 23938
imp 23939 89
= 7 23363
imp 23941 89
all 23942
imp 23943 89
+ 23932 5
= 23945 549
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
imp 23944 23950
imp 23951 89
imp 23952 119
imp 23940 23953
all 23954
= 617 720
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
imp 616 23960
imp 23961 89
= 319 720
imp 23963 89
all 23964
imp 23965 89
imp 23966 89
imp 317 23967
imp 23968 89
imp 23969 119
imp 23962 23970
all 23971
all 23972
spec 636 142 4169
spec 23973 332 23974
spec 23955 5 23975
spec 23931 1 23976
+ 23341 5
= 542 23978
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
imp 23921 23983
imp 23984 89
imp 23985 23929
* 544 1
+ 23987 5
= 23988 549
imp 23989 89
all 23990
imp 23991 89
imp 23992 89
imp 548 23993
imp 23994 89
imp 558 23995
all 23996
= 720 348
imp 23998 89
all 23999
imp 24000 89
imp 24001 89
imp 337 24002
imp 24003 89
= 339 720
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
imp 337 24009
imp 24010 89
imp 24004 24011
all 24012
all 24013
spec 641 142 4169
spec 24014 127 24015
spec 23997 17 24016
spec 23986 5 24017
mp 499 24018 4169
mp 23904 23977 24019
spec 23986 1 24017
mp 654 24021 4169
mp 23896 24020 24022
intro 24023
intro 24024
gen 24025
gen 24026
gen 24027
gen 24028
gen 24029
mp 661 23888 24030
intro 24031
mp 337 4169 4169
intro 24033
intro 24034
mp 354 4169 24035
intro 24036
dne 24037
mp 337 4169 24038
mp 352 4169 4169
intro 24040
intro 24041
mp 354 4169 24042
intro 24043
dne 24044
spec 23899 1 4169
* 458 5
+ 24047 17
= 24048 1
subst 3046 142 348 4169 8164
= 24048 42
= 500 491
spec 66 333 4169
spec 24052 1 24053
refl 339
law 24055
subst 24051 338 347 24054 24056
subst 24049 348 142 24050 24057
mp 340 24046 24058
intro 24059
mp 23901 4169 24060
intro 24061
gen 24062
mp 351 24045 24063
intro 24064
dne 24065
mp 343 24039 24066
intro 24067
intro 24068
gen 24069
gen 24070
gen 24071
gen 24072
mp 642 24032 24073
intro 24074
imp 603 89
all 24076
+ 598 17
= 599 24078
= 13817 14862
imp 24080 10024
spec 13822 17 13823
spec 24081 598 24082
+ 21050 142
= 24084 1
= 542 1
* 593 1
+ 24087 127
+ 21050 127
= 24088 24089
= 695 593
imp 24091 89
all 24092
imp 24093 89
= 592 2078
imp 24095 89
all 24096
imp 24097 89
+ 2219 127
= 24099 542
+ 24087 142
= 24101 542
imp 24102 219
imp 24100 24103
imp 24098 24104
= 13732 2470
imp 24106 89
all 24107
imp 24108 89
+ 2372 142
= 24110 549
* 2078 1
+ 24112 394
= 24113 549
imp 24114 219
imp 24111 24115
imp 24109 24116
all 24117
= 8112 3752
imp 24119 89
all 24120
imp 24121 89
+ 2471 394
= 24123 720
* 2470 1
+ 24125 17
= 24126 720
imp 24127 219
imp 24124 24128
imp 24122 24129
all 24130
all 24131
= 592 4234
imp 24133 89
all 24134
imp 24135 89
+ 3753 127
= 24137 896
* 3752 1
+ 24139 17
= 24140 896
imp 24141 219
imp 24138 24142
imp 24136 24143
all 24144
all 24145
all 24146
all 13753
spec 611 394 4169
spec 24148 142 24149
spec 24147 17 24150
spec 24132 127 24151
spec 24118 1 24152
spec 24105 5 24153
mp 24094 24154 4169
mp 603 24155 4169
mp 600 24156 4169
mp 123 10262 24157
= 13732 2078
imp 24159 89
all 24160
imp 24161 89
= 24084 542
= 24088 542
imp 24164 294
imp 24163 24165
imp 24162 24166
= 8112 2470
imp 24168 89
all 24169
imp 24170 89
+ 2372 394
= 24172 549
+ 24112 142
= 24174 549
imp 24175 219
imp 24173 24176
imp 24171 24177
all 24178
= 8125 3752
imp 24180 89
all 24181
imp 24182 89
+ 2471 542
= 24184 720
imp 24185 24128
imp 24183 24186
all 24187
all 24188
spec 24147 127 24150
spec 24189 17 24190
spec 24179 5 24191
spec 24167 1 24192
mp 597 24193 4169
mp 600 24194 4169
mp 603 24195 4169
mp 219 24158 24196
subst 1399 5 1 24197 8156
subst 1205 1 5 24198 7623
refl 24078
law 24200
subst 24090 5 1 24199 24201
= 1 24099
refl 602
law 24204
subst 24203 602 394 4169 24205
subst 24086 602 24078 24202 24206
subst 24085 394 24078 24207 4169
mp 24079 24083 24208
mp 10008 4169 24209
intro 24210
gen 24211
mp 24077 4169 24212
intro 24213
dne 24214
mp 37 4169 24215
intro 24216
gen 24217
mp 620 4169 24218
intro 24219
dne 24220
intro 24221
mp 628 4169 4169
intro 24223
intro 24224
mp 630 4169 24225
intro 24226
dne 24227
mp 628 24222 24228
intro 24229
mp 317 4169 4169
intro 24231
intro 24232
mp 630 4169 24233
intro 24234
dne 24235
mp 317 24230 24236
intro 24237
mp 631 24238 4169
intro 24239
mp 621 4169 4169
intro 24241
intro 24242
mp 623 4169 24243
intro 24244
dne 24245
mp 621 24240 24246
intro 24247
intro 15823
intro 24249
mp 623 4169 24250
intro 24251
dne 24252
mp 616 24248 24253
intro 24254
mp 624 24255 4169
intro 24256
intro 24257
gen 24258
gen 24259
gen 24260
gen 24261
mp 637 24075 24262
intro 24263
s 24084
+ 24265 1
= 24266 24084
imp 24267 89
all 24268
imp 24269 89
spec 196 599 4169
+ 24099 1
= 24272 24084
imp 24273 89
all 24274
imp 24275 89
= 24266 24099
imp 24277 89
all 24278
imp 24279 89
+ 21395 394
s 24281
+ 24282 1
+ 18922 142
= 24283 24284
imp 24285 89
all 24286
imp 24287 89
+ 24284 1
= 24289 5
imp 24290 89
all 24291
imp 24292 89
= 24283 5
imp 24294 89
all 24295
imp 24296 89
imp 24293 24297
imp 24288 24298
* 2470 142
+ 24300 542
s 24301
+ 24302 1
= 24303 17
imp 24304 89
all 24305
imp 24306 89
= 24303 5
imp 24308 89
all 24309
imp 24310 89
imp 123 24311
imp 24307 24312
all 24313
s 599
spec 140 24315 4169
spec 24314 602 24316
spec 24299 599 24317
+ 21050 593
+ 24319 1
= 24320 24099
imp 24321 89
all 24322
imp 24323 89
= 24266 24319
imp 24325 89
all 24326
imp 24327 89
+ 21395 2078
= 24283 24329
imp 24330 89
all 24331
imp 24332 89
+ 24329 1
= 24334 5
imp 24335 89
all 24336
imp 24337 89
imp 24338 24297
imp 24333 24339
+ 598 591
spec 24314 24341 24316
spec 24340 602 24342
+ 21050 591
+ 24344 1
= 24345 24319
imp 24346 89
all 24347
imp 24348 89
= 24266 24344
imp 24350 89
all 24351
imp 24352 89
+ 21395 593
= 24283 24354
imp 24355 89
all 24356
imp 24357 89
+ 24354 1
= 24359 5
imp 24360 89
all 24361
imp 24362 89
imp 24363 24297
imp 24358 24364
+ 598 313
spec 24314 24366 24316
spec 24365 24341 24367
= 24315 24366
= 24265 1
imp 24370 24297
spec 125 24315 4169
spec 24371 24366 24372
= 1 24344
addS 598 127
law 24375
refl 24366
law 24377
subst 24374 24366 24315 24376 24378
mp 24369 24373 24379
mp 24353 24368 24380
+ 21050 1
= 24382 21050
imp 24383 89
all 24384
imp 24385 89
+ 21395 1
= 24387 21395
imp 24388 89
all 24389
imp 24390 89
+ 21395 5
= 24359 24392
imp 24393 89
all 24394
imp 24395 89
imp 13884 24396
imp 24391 24397
+ 24300 1
= 24399 24300
imp 24400 89
all 24401
imp 24402 89
+ 24300 17
+ 24404 1
+ 24300 5
= 24405 24406
imp 24407 89
all 24408
imp 24409 89
imp 123 24410
imp 24403 24411
all 24412
+ 22423 1
= 24414 127
imp 24415 89
all 24416
imp 24417 89
+ 22423 17
+ 24419 1
= 24420 150
imp 24421 89
all 24422
imp 24423 89
imp 123 24424
imp 24418 24425
all 24426
all 24427
spec 159 598 4169
spec 24428 598 24429
spec 24413 313 24430
spec 24398 591 24431
spec 107 598 4169
mp 24386 24432 24433
mp 597 24434 4169
mp 24349 24381 24435
mp 24328 24343 24436
+ 2219 1
= 24438 24099
imp 24439 89
all 24440
imp 24441 89
= 24320 2219
imp 24443 89
all 24444
imp 24445 89
= 24334 18922
imp 24447 89
all 24448
imp 24449 89
= 18923 5
imp 24451 89
all 24452
imp 24453 89
imp 24454 24338
imp 24450 24455
+ 24300 2470
+ 24457 1
= 24458 17
imp 24459 89
all 24460
imp 24461 89
= 24458 5
imp 24463 89
all 24464
imp 24465 89
imp 123 24466
imp 24462 24467
all 24468
spec 140 24341 4169
spec 24469 601 24470
spec 24456 602 24471
* 593 183
+ 24473 1
= 24474 2219
imp 24475 89
all 24476
imp 24477 89
= 24320 24473
imp 24479 89
all 24480
imp 24481 89
* 2078 313
= 24334 24483
imp 24484 89
all 24485
imp 24486 89
+ 24483 1
= 24488 5
imp 24489 89
all 24490
imp 24491 89
imp 24492 24338
imp 24487 24493
* 591 6
spec 24469 24495 24470
spec 24494 601 24496
= 24341 24495
= 24319 1
imp 24499 24338
spec 125 24341 4169
spec 24500 24495 24501
= 1 24473
mulS 591 5
law 24504
refl 24495
law 24506
subst 24503 24495 24341 24505 24507
mp 24498 24502 24508
mp 24482 24497 24509
= 24488 2372
imp 24511 89
all 24512
imp 24513 89
imp 12977 24514
imp 21394 24515
= 8125 2470
imp 24517 89
all 24518
imp 24519 89
= 18936 2471
imp 24521 89
all 24522
imp 24523 89
imp 123 24524
imp 24520 24525
all 24526
= 22335 127
imp 24528 89
all 24529
imp 24530 89
* 3752 17
+ 24532 1
= 24533 163
imp 24534 89
all 24535
imp 24536 89
imp 123 24537
imp 24531 24538
all 24539
all 24540
spec 172 591 4169
spec 24541 591 24542
spec 24527 6 24543
spec 24516 1 24544
mp 21390 24545 21428
mp 201 24546 4169
mp 24478 24510 24547
mp 24446 24472 24548
= 602 602
spec 24440 17 4169
mp 24550 24551 24205
intro 24552
mp 24442 24549 24553
mp 24324 24437 24554
mp 24280 24318 24555
= 602 599
= 24099 1
imp 24558 24293
spec 125 602 4169
spec 24559 599 24560
= 1 24084
refl 599
law 24563
subst 24562 599 394 4169 24564
subst 24558 394 599 24565 4169
mp 24557 24561 24566
mp 24276 24556 24567
mp 24270 24271 24568
intro 24569
imp 219 89
spec 589 1 4169
spec 588 5 24572
mp 24571 24573 4169
mp 201 24570 24574
intro 24575
dne 24576
intro 24577
intro 24578
intro 24579
gen 24580
gen 24581
gen 24582
gen 24583
gen 24584
gen 24585
mp 612 24264 24586
intro 24587
spec 225 1 4169
spec 224 5 24589
mp 219 24590 15547
imp 768 136
spec 125 5 4169
spec 24592 1 24593
subst 1205 1 5 4169 7623
mp 119 24594 24595
mp 123 4169 24596
intro 24597
mp 1321 24591 24598
intro 24599
gen 24600
gen 24601
mp 590 24588 24602
intro 24603
+ 5 347
= 24605 142
spec 12946 347 4169
* 5 458
+ 17 24608
= 24609 1
spec 13437 347 13438
subst 24610 348 142 24050 24611
mp 24606 24607 24612
intro 24613
mp 12948 4169 24614
intro 24615
gen 24616
mp 351 24045 24617
intro 24618
dne 24619
intro 24620
gen 24621
gen 24622
gen 24623
gen 24624
mp 587 24604 24625
intro 24626
* 1913 1
* 23336 17
s 24629
= 24628 24630
imp 24631 89
all 24632
imp 24633 89
imp 786 24634
all 24635
imp 24636 89
all 24637
imp 219 398
imp 259 24639
all 24640
* 6 542
s 24642
* 24643 1
* 878 17
s 24645
= 24644 24646
imp 24647 89
all 24648
imp 24649 89
imp 453 24650
all 24651
imp 24652 89
all 24653
imp 24654 89
imp 24641 24655
imp 389 24656
spec 472 17 4169
spec 24657 5 24658
mp 523 24659 4169
mp 530 24660 4169
+ 23341 127
= 5 24662
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
imp 23908 24667
imp 24668 89
imp 729 23004
imp 713 24670
all 24671
all 24672
imp 24673 89
imp 24669 24674
imp 24675 89
imp 24676 89
all 24677
imp 24678 89
s 24047
* 457 394
+ 24681 17
* 24680 24682
+ 394 24683
= 24684 492
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
imp 490 24689
imp 24690 89
* 23363 127
s 24692
* 23362 549
+ 24694 142
* 24693 24695
+ 549 24696
= 24697 551
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
imp 548 24702
imp 24703 89
imp 558 24704
imp 541 24705
all 24706
all 24707
imp 24708 89
imp 24691 24709
imp 24710 89
s 338
* 332 142
+ 24713 5
* 24712 24714
+ 142 24715
spec 24677 24716 4169
= 25 457
imp 24718 89
all 24719
imp 24720 89
imp 136 18601
spec 190 5 4169
spec 24722 332 24723
= 143 457
imp 24725 89
all 24726
imp 24727 89
imp 5381 136
imp 13692 24729
imp 123 665
imp 2503 24731
all 24732
spec 140 5 4169
spec 24733 127 24734
spec 24730 332 24735
mp 12866 24736 4169
+ 862 1
= 24738 457
imp 24739 89
all 24740
imp 24741 89
= 143 862
imp 24743 89
all 24744
imp 24745 89
= 2518 1014
imp 24747 89
all 24748
imp 24749 89
+ 1014 1
= 24751 5
imp 24752 89
all 24753
imp 24754 89
imp 24755 5381
imp 24750 24756
imp 123 5462
imp 4570 24758
all 24759
spec 140 127 4169
spec 24760 18057 24761
spec 24757 332 24762
= 127 18057
spec 15423 18057 15424
= 1 862
spec 56 127 4169
refl 18057
law 24768
subst 24766 18057 127 24767 24769
mp 24764 24765 24770
mp 24746 24763 24771
= 24751 598
imp 24773 89
all 24774
imp 24775 89
imp 5381 24776
imp 13644 24777
= 246 593
imp 24779 89
all 24780
imp 24781 89
+ 17985 1
= 24783 2219
imp 24784 89
all 24785
imp 24786 89
imp 123 24787
imp 24782 24788
all 24789
= 24783 163
imp 24791 89
all 24792
imp 24793 89
imp 123 24794
imp 523 24795
all 24796
all 24797
spec 172 51 4169
spec 24798 183 24799
spec 24790 127 24800
spec 24778 127 24801
spec 250 17 4169
mp 13640 24802 24803
mp 6383 24804 6392
mp 24742 24772 24805
mp 24728 24737 24806
mp 24721 24724 24807
mp 490 4169 24808
* 1 24714
+ 24810 142
* 24811 333
+ 24812 5
= 24716 24813
spec 24686 24811 4169
s 500
* 24816 24682
+ 394 24817
* 1 24682
+ 24819 394
* 24820 458
+ 24821 17
= 24818 24822
s 23909
* 23335 542
+ 24825 5
* 24824 24826
+ 542 24827
* 1 24826
+ 24829 542
* 24830 23336
+ 24831 5
= 24828 24832
all 24833
s 23932
* 23362 17
+ 24836 5
* 24835 24837
+ 17 24838
* 1 24837
+ 24840 17
* 24841 23363
+ 24842 5
= 24839 24843
all 24844
all 24845
spec 485 332 4169
spec 24846 142 24847
spec 24834 5 24848
spec 24823 1 24849
mp 24814 24815 24850
intro 24851
mp 24688 24809 24852
intro 24853
mp 24691 4169 24854
= 23987 24696
imp 24856 89
all 24857
imp 24858 89
* 914 1
= 24860 5
imp 24861 89
all 24862
imp 24863 89
+ 720 5
= 24865 22607
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
imp 22606 24870
imp 24871 89
imp 24864 24872
imp 22614 24873
+ 24825 127
* 24630 24875
= 184 22616
imp 24877 89
all 24878
imp 24879 89
+ 22621 17
= 896 24881
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
imp 24880 24886
imp 24887 89
* 22616 1
= 24889 5
imp 24890 89
all 24891
imp 24892 89
+ 896 5
= 24894 24881
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
imp 24880 24899
imp 24900 89
imp 24893 24901
imp 24888 24902
all 24903
* 898 1
= 24905 5
imp 24906 89
all 24907
imp 24908 89
+ 903 5
= 24910 905
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
imp 902 24915
imp 24916 89
imp 24909 24917
imp 912 24918
all 24919
all 24920
= 949 492
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
imp 490 24926
imp 24927 89
+ 949 5
= 24929 492
imp 24930 89
all 24931
imp 24932 89
imp 24933 89
imp 490 24934
imp 24935 89
imp 504 24936
imp 24928 24937
all 24938
all 24939
all 24940
spec 518 542 4169
spec 24941 394 24942
spec 24921 5 24943
spec 24904 1 24944
spec 24874 24876 24945
mp 558 24946 4169
= 23987 24693
imp 24948 89
all 24949
imp 24950 89
* 2078 549
s 24952
* 24953 142
s 24954
= 24860 24955
imp 24956 89
all 24957
imp 24958 89
* 24955 5
= 24860 24960
imp 24961 89
all 24962
imp 24963 89
imp 24959 24964
= 24889 17
imp 24966 89
all 24967
imp 24968 89
= 24889 69
imp 24970 89
all 24971
imp 24972 89
imp 24969 24973
all 24974
spec 279 1913 4169
spec 24975 24630 24976
spec 24965 24875 24977
* 6 549
s 24979
* 24980 1
= 24981 24955
imp 24982 89
all 24983
imp 24984 89
imp 8691 24985
spec 24986 5 4169
mp 541 24987 4169
mp 24951 24978 24988
mp 24859 24947 24989
intro 24990
intro 24991
gen 24992
gen 24993
mp 24708 24855 24994
intro 24995
mp 24711 24717 24996
intro 24997
mp 24679 4169 24998
intro 24999
gen 25000
mp 24638 24661 25001
intro 25002
dne 25003
intro 25004
intro 25005
intro 25006
gen 25007
gen 25008
gen 25009
gen 25010
mp 582 24627 25011
intro 25012
mp 490 4169 4169
intro 25014
intro 25015
mp 498 4169 25016
intro 25017
dne 25018
mp 490 4169 25019
mp 496 4169 4169
intro 25021
intro 25022
mp 498 4169 25023
intro 25024
dne 25025
= 10820 24662
imp 25027 89
all 25028
imp 25029 89
= 23909 17
imp 25031 89
all 25032
+ 549 127
+ 23368 142
= 25034 25035
imp 25036 89
all 25037
imp 25038 89
* 8 23336
+ 25040 127
= 10820 25041
spec 25037 8 4169
* 18 23363
+ 25044 142
= 14862 25045
* 5 23336
+ 25047 127
refl 542
law 25049
subst 3141 542 25048 4169 25050
* 17 23363
+ 25052 142
+ 25053 1
= 25054 25045
* 23363 5
= 1 25056
refl 23909
law 25058
subst 25057 23909 17 4169 25059
subst 1501 17 23909 25060 14015
+ 25053 25056
= 25062 1
* 1 9584
+ 1971 127
+ 9585 25065
+ 5 25066
+ 9143 25067
+ 25064 25068
+ 1 25069
= 1 25045
= 25045 1
+ 9585 1971
+ 5 25073
+ 9143 25074
+ 25064 25075
+ 1 25076
+ 25077 127
* 5 8595
* 17 8595
+ 25080 9054
+ 17 25081
+ 2126 25082
+ 25079 25083
+ 5 25084
+ 25085 142
= 25086 1
+ 25076 127
+ 1 25088
+ 25084 142
+ 5 25090
= 25091 8
= 25090 1
+ 25075 127
+ 25064 25094
+ 25083 142
+ 25079 25096
+ 25079 1
= 25097 25098
= 25096 1
+ 25074 127
+ 9143 25101
+ 25082 142
+ 2126 25103
+ 2126 1
= 25104 25105
= 25103 1
+ 25073 127
+ 5 25108
+ 25081 142
+ 17 25110
= 25111 25
+ 25081 1
+ 9054 1
+ 25080 25114
= 25113 25115
* 127 9403
+ 25117 5
+ 25118 1
+ 25117 8
= 25119 25120
all 25121
spec 23 9585 4169
spec 25122 1971 25123
spec 25116 127 25124
refl 25109
law 25126
subst 25112 25108 25066 25125 25127
+ 25082 1
+ 17 25113
= 25129 25130
+ 127 8
= 174 25132
all 25133
spec 23 5 4169
spec 25134 25073 25135
spec 25131 127 25136
subst 25107 25109 25067 25128 25137
refl 25102
law 25139
subst 25106 25101 25067 25138 25140
+ 25083 1
+ 2126 25129
= 25142 25143
+ 7496 5
+ 25145 1
+ 7496 8
= 25146 25147
all 25148
spec 23 9143 4169
spec 25149 25074 25150
spec 25144 127 25151
subst 25100 25102 25068 25141 25152
refl 25095
law 25154
subst 25099 25094 25068 25153 25155
+ 25084 1
+ 25079 25142
= 25157 25158
* 17 9403
+ 25160 5
+ 25161 1
+ 25160 8
= 25162 25163
all 25164
spec 23 25064 4169
spec 25165 25075 25166
spec 25159 127 25167
subst 25093 25095 25069 25156 25168
refl 25089
law 25170
subst 25092 25088 25069 25169 25171
+ 25085 1
+ 5 25157
= 25173 25174
spec 23 1 4169
spec 22 25076 25176
spec 25175 127 25177
subst 25087 25089 25070 25172 25178
= 25045 13817
= 25044 1
+ 9584 394
+ 51 25182
* 13 25183
+ 8595 542
+ 51 25185
* 15266 25186
= 25187 1
+ 25064 9143
+ 1 25189
+ 25190 25074
+ 25079 2126
+ 5 25192
+ 25193 25082
= 25194 1
+ 25189 25074
+ 1 25196
+ 25192 25082
+ 5 25198
= 25199 8
+ 25192 1
+ 25079 25105
= 25201 25202
spec 25165 9143 25166
spec 25203 25074 25204
refl 25197
law 25206
subst 25200 25196 25076 25205 25207
+ 25193 1
+ 5 25201
= 25209 25210
spec 22 25189 25176
spec 25211 25074 25212
subst 25195 25197 25077 25208 25213
* 1 25183
* 5 25183
+ 25215 25216
* 5 25186
* 17 25186
+ 25218 25219
= 25220 1
+ 25190 25216
+ 25193 25219
= 25223 25209
= 25219 1
* 5 51
* 5 25182
+ 25226 25227
* 17 25185
+ 12120 25229
= 25230 1
+ 5 25227
+ 17 25229
= 25233 25
+ 8595 1
* 17 25235
+ 25080 70
= 25236 25237
* 127 8
+ 163 268
= 25239 25240
all 25241
spec 74 5 4169
spec 25242 9584 25243
spec 25238 394 25244
refl 25232
law 25246
subst 25234 25227 25073 25245 25247
+ 1 25229
= 25230 25249
refl 25228
law 25251
subst 25250 25226 5 20173 25252
subst 25231 25232 25074 25248 25253
* 17 246
+ 12120 70
= 25255 25256
spec 25242 51 25243
spec 25257 25182 25258
subst 25225 25228 25074 25254 25259
refl 25222
law 25261
subst 25224 25216 25074 25260 25262
+ 1 25219
= 25220 25264
= 25218 1
* 1 25182
+ 52 25267
* 5 25185
+ 25226 25269
= 25270 1
+ 1 25267
+ 5 25269
= 25273 8
* 5 25235
+ 25079 59
= 25275 25276
spec 74 1 4169
spec 73 9584 25278
spec 25277 394 25279
refl 25272
law 25281
subst 25274 25267 25189 25280 25282
+ 1 25269
= 25270 25284
spec 53 1 4169
refl 25268
law 25287
subst 25285 52 1 25286 25288
subst 25271 25272 25190 25283 25289
* 5 246
+ 25226 59
= 25291 25292
spec 73 51 25278
spec 25293 25182 25294
subst 25266 25268 25190 25290 25295
refl 25217
law 25297
subst 25265 25215 25190 25296 25298
subst 25221 25222 25191 25263 25299
* 15266 1
+ 59 70
= 25301 25302
spec 80 1 4169
spec 79 5 25304
spec 25303 25183 25305
subst 25188 25217 25191 25300 25306
subst 25188 25191 25077 25214 25307
* 13 23336
* 15266 23363
= 25310 25301
= 23363 1
+ 25182 51
+ 25185 51
= 25314 1
+ 51 394
+ 9584 25316
+ 8595 246
+ 51 25235
= 25318 25319
+ 9403 8
+ 9403 1
+ 5 25322
= 25321 25323
all 25324
spec 34 9584 4169
spec 25325 51 25326
spec 25320 394 25327
+ 9584 20481
+ 542 51
+ 8595 25330
= 25331 25235
spec 14931 51 14932
refl 25329
law 25334
subst 25332 20481 25316 25333 25335
+ 25185 1
+ 8595 2669
= 25337 25338
+ 9403 5
+ 25340 1
= 25341 25321
all 25342
spec 23 9584 4169
spec 25343 394 25344
spec 25339 51 25345
subst 25315 25329 25317 25336 25346
subst 25315 25317 25183 25328 25347
s 25182
= 1 25314
+ 25182 0
s 25351
+ 25185 0
s 25353
= 25354 208
add0 25182
law 25356
refl 25352
law 25358
subst 25355 25351 25182 25357 25359
addS 25182 0
law 25361
subst 25315 25352 25349 25360 25362
refl 25313
law 25364
subst 25350 25313 25349 25363 25365
= 23363 208
= 23362 1
* 18839 394
* 25316 542
= 25370 1
+ 394 9584
spec 14931 9584 14932
+ 1014 9584
+ 847 8595
+ 1 8595
= 25375 25376
spec 56 394 4169
refl 25374
law 25379
subst 25377 1014 394 25378 25380
* 25316 1
+ 55 1588
= 25382 25383
spec 18865 142 18866
spec 25384 394 25385
subst 25371 25374 25372 25381 25386
subst 25371 25372 25182 25373 25387
= 23362 9046
= 593 1
= 1 20481
= 20481 1
= 20099 208
add0 142
law 25394
refl 18879
law 25396
subst 25393 18878 142 25395 25397
addS 142 0
law 25399
subst 25392 18879 591 25398 25400
refl 18874
law 25402
subst 25391 18874 591 25401 25403
subst 25390 18874 18839 20484 25404
refl 23335
law 25406
subst 25389 591 18839 25405 25407
subst 25368 25369 25182 25388 25408
refl 23336
law 25410
subst 25367 23335 25182 25409 25411
subst 25312 25349 25313 25366 25412
subst 25312 25313 25183 25348 25413
refl 25309
law 25415
subst 25311 23336 25183 25414 25416
= 25044 23368
refl 25040
law 25419
subst 25418 8 13 15288 25420
subst 25181 25309 25184 25417 25421
subst 25181 25184 25077 25308 25422
refl 25041
law 25424
subst 25180 25040 25077 25423 25425
subst 25072 25078 25070 25179 25426
subst 25071 25041 25070 25427 25425
+ 25067 25190
+ 9054 142
+ 25080 25430
+ 17 25431
+ 25432 25193
= 25433 1
+ 9143 25066
+ 25064 25435
+ 1 25436
+ 5 25437
+ 2126 25431
+ 25079 25439
+ 5 25440
+ 17 25441
= 25442 1
+ 5 25436
+ 1 25444
+ 17 25440
+ 5 25446
= 25447 8
= 25446 1
+ 5 25435
+ 25064 25450
+ 17 25439
+ 25079 25452
= 25453 25098
+ 17 25105
+ 2126 25
= 25455 25456
+ 5 128
= 25132 25458
all 25459
spec 34 5 4169
spec 25460 9143 25461
spec 25457 25066 25462
refl 25451
law 25464
subst 25454 25450 25068 25463 25465
+ 17 25098
+ 25079 25
= 25467 25468
spec 25460 25064 25461
spec 25469 25435 25470
subst 25449 25451 25069 25466 25471
refl 25445
law 25473
subst 25448 25444 25069 25472 25474
spec 25460 1 25461
spec 32 25436 25476
subst 25443 25445 25070 25475 25477
+ 25066 25190
+ 5 25479
+ 25431 25193
+ 17 25481
= 25482 25
= 25481 1
+ 9143 25065
+ 25064 25485
+ 1 25486
+ 9585 25487
+ 2126 25430
+ 25079 25489
+ 5 25490
+ 25080 25491
= 25492 1
+ 9585 25486
+ 1 25494
+ 25080 25490
+ 5 25496
= 25497 8
= 25496 1
+ 9585 25485
+ 25064 25500
+ 25080 25489
+ 25079 25502
= 25503 25098
+ 25080 25105
+ 25080 1
+ 2126 25506
= 25505 25507
+ 25117 1
+ 5 25509
= 25120 25510
all 25511
spec 34 9585 4169
spec 25512 9143 25513
spec 25508 25065 25514
refl 25501
law 25516
subst 25504 25500 25435 25515 25517
+ 25080 25098
+ 25079 25506
= 25519 25520
spec 25512 25064 25513
spec 25521 25485 25522
subst 25499 25501 25436 25518 25523
refl 25495
law 25525
subst 25498 25494 25436 25524 25526
+ 25080 8
+ 5 25506
= 25528 25529
spec 25512 1 25513
spec 25530 25486 25531
subst 25493 25495 25437 25527 25532
+ 25065 25190
+ 9585 25534
+ 25430 25193
+ 25080 25536
= 25537 25506
= 25536 1
+ 9143 127
+ 25064 25540
+ 1 25541
+ 1971 25542
+ 2126 142
+ 25079 25544
+ 5 25545
+ 9054 25546
= 25547 1
+ 1971 25541
+ 1 25549
+ 9054 25545
+ 5 25551
= 25552 8
= 25551 1
+ 1971 25540
+ 25064 25555
+ 9054 25544
+ 25079 25557
= 25558 25098
+ 9054 25105
+ 2126 25114
= 25560 25561
+ 14529 8
+ 14529 1
+ 5 25564
= 25563 25565
all 25566
spec 34 1971 4169
spec 25567 9143 25568
spec 25562 127 25569
refl 25556
law 25571
subst 25559 25555 25485 25570 25572
+ 9054 25098
+ 25079 25114
= 25574 25575
spec 25567 25064 25568
spec 25576 25540 25577
subst 25554 25556 25486 25573 25578
refl 25550
law 25580
subst 25553 25549 25486 25579 25581
+ 9054 8
+ 5 25114
= 25583 25584
spec 25567 1 25568
spec 25585 25541 25586
subst 25548 25550 25487 25582 25587
+ 127 25190
+ 1971 25589
+ 142 25193
+ 9054 25591
= 25592 25114
= 25591 1
+ 127 25189
+ 1 25595
+ 142 25192
+ 5 25597
= 25598 8
= 25597 1
+ 127 9143
+ 25064 25601
+ 142 2126
+ 25079 25603
= 25604 25098
spec 14482 9143 14483
refl 25602
law 25607
subst 25605 25601 25540 25606 25608
+ 142 25098
+ 25079 143
= 25610 25611
+ 394 8
+ 5 2518
= 25613 25614
all 25615
spec 34 127 4169
spec 25616 25064 25617
spec 25612 9143 25618
subst 25600 25602 25541 25609 25619
refl 25596
law 25621
subst 25599 25595 25541 25620 25622
spec 25616 1 25617
spec 20475 25189 25624
subst 25594 25596 25542 25623 25625
refl 25590
law 25627
subst 25593 25589 25542 25626 25628
+ 25430 1
+ 9054 143
= 25630 25631
+ 14529 5
+ 25633 1
= 25634 25563
all 25635
spec 23 1971 4169
spec 25636 127 25637
spec 25632 25190 25638
subst 25539 25590 25543 25629 25639
subst 25539 25543 25487 25588 25640
refl 25535
law 25642
subst 25538 25534 25487 25641 25643
+ 25431 1
+ 25080 25630
= 25645 25646
spec 25122 25065 25123
spec 25647 25190 25648
subst 25484 25535 25488 25644 25649
subst 25484 25488 25437 25533 25650
refl 25480
law 25652
subst 25483 25479 25437 25651 25653
+ 25432 1
+ 17 25645
= 25655 25656
spec 25134 25066 25135
spec 25657 25190 25658
subst 25434 25480 25438 25654 25659
subst 25434 25438 25070 25478 25660
+ 25067 23909
+ 25432 25056
= 25663 25655
= 25056 1
* 25183 1
* 25186 5
= 25667 1
* 25182 1
+ 55 25669
* 25185 5
+ 1952 25671
= 25672 1
+ 1 25669
+ 5 25671
= 25675 8
= 25671 1
+ 19674 1588
* 8595 5
+ 25679 8710
= 25680 1
+ 25064 1588
+ 25079 8710
= 25683 25098
refl 25682
law 25685
subst 25684 1588 9143 9297 25686
= 25680 15566
= 25679 1
* 142 9143
* 394 2126
= 25691 1
* 8942 394
* 1971 1
* 5 1588
= 25694 25695
spec 85 142 11606
spec 25696 394 25697
* 1620 394
* 1586 542
= 25700 9046
refl 25699
law 25702
subst 25701 1620 8942 9306 25703
= 1 25700
spec 9606 1 9607
spec 11649 394 25706
subst 25705 25699 25690 25707 25703
subst 25692 25699 25693 25704 25708
subst 25692 25693 25064 25698 25709
* 394 8710
= 25711 1588
refl 19675
law 25713
subst 25712 1588 9143 9297 25714
spec 9621 1 9622
subst 25689 19675 25690 25715 25716
subst 25689 25690 25064 25710 25717
refl 25678
law 25719
subst 25688 19674 25064 25718 25720
subst 25681 25682 25189 25687 25721
* 25185 1
+ 9619 2719
= 25723 25724
* 25340 1
* 9403 1
+ 25727 59
= 25726 25728
all 25729
spec 80 9584 4169
spec 25730 394 25731
spec 25725 1 25732
subst 25677 25678 25189 25722 25733
refl 25674
law 25735
subst 25676 25669 25189 25734 25736
+ 1 25671
= 25672 25738
refl 25670
law 25740
subst 25739 55 1 17950 25741
subst 25673 25674 25190 25737 25742
* 25186 1
+ 55 25723
= 25744 25745
spec 18865 25182 18866
spec 25746 1 25747
subst 25668 25670 25190 25743 25748
= 25056 64
subst 25750 23336 25183 25414 25059
subst 25665 25666 25190 25749 25751
refl 25662
law 25753
subst 25664 23909 25190 25752 25754
+ 1 25056
= 25062 25756
= 25053 1
= 25053 13817
= 25052 1
= 25052 70
refl 25047
law 25762
subst 25761 23336 25183 25414 25763
subst 25760 25216 25074 25260 25764
refl 25048
law 25766
subst 25759 25047 25074 25765 25767
subst 25758 25101 25067 25138 25768
+ 25048 23909
refl 25770
law 25771
subst 25757 25048 25067 25769 25772
subst 25063 25662 25429 25755 25773
subst 25063 25429 25070 25661 25774
subst 25063 25070 25041 25428 25775
subst 25055 23909 17 25061 25776
subst 25046 25048 542 25051 25777
mp 25042 25043 25778
intro 25779
mp 25039 4169 25780
intro 25781
gen 25782
mp 25033 4169 25783
intro 25784
dne 25785
mp 25030 4169 25786
intro 25787
gen 25788
mp 495 25026 25789
intro 25790
dne 25791
mp 509 25020 25792
intro 25793
intro 25794
intro 25795
gen 25796
gen 25797
gen 25798
gen 25799
gen 25800
mp 519 25013 25801
intro 25802
* 696 752
+ 127 25804
= 25805 1
* 127 127
* 17 25807
* 1 25808
+ 17 929
+ 5 25810
+ 25809 25811
+ 11598 25812
+ 11589 25813
+ 64 25814
* 5 752
+ 25816 127
* 25817 591
+ 25818 17
= 1 25819
= 25819 1
+ 25809 25810
+ 11598 25822
+ 11589 25823
+ 64 25824
+ 25825 5
* 5 945
* 142 142
* 127 25828
* 5 25829
+ 127 9149
+ 25830 25831
+ 9150 25832
+ 25827 25833
+ 1069 25834
+ 25835 17
= 25836 1
+ 25824 5
+ 64 25838
+ 25834 17
+ 1069 25840
= 25841 9690
= 25840 1
+ 25823 5
+ 11589 25844
+ 25833 17
+ 25827 25846
+ 25827 1
= 25847 25848
= 25846 1
+ 25822 5
+ 11598 25851
+ 25832 17
+ 9150 25853
+ 9150 1
= 25854 25855
= 25853 1
+ 25810 5
+ 25809 25858
+ 25831 17
+ 25830 25860
+ 25830 1
= 25861 25862
= 25860 1
+ 5 929
+ 17 25865
+ 127 25
+ 17 128
= 25867 25868
spec 20476 5 20477
spec 25869 929 25870
+ 929 5
+ 17 25872
+ 9149 17
+ 127 25874
= 25875 128
+ 9149 1
+ 1 9149
= 25877 25878
spec 15 929 4169
spec 25879 5 25880
refl 25873
law 25882
subst 25876 25872 25865 25881 25883
+ 25831 1
+ 127 25877
= 25885 25886
spec 20492 929 20493
spec 25887 5 25888
subst 25864 25873 25866 25884 25889
subst 25864 25866 25811 25871 25890
refl 25859
law 25892
subst 25863 25858 25811 25891 25893
+ 25832 1
+ 25830 25885
= 25895 25896
* 394 394
* 142 25898
* 17 25899
+ 25900 5
+ 25901 1
+ 25900 8
= 25902 25903
all 25904
spec 23 25809 4169
spec 25905 25810 25906
spec 25897 5 25907
subst 25857 25859 25812 25894 25908
refl 25852
law 25910
subst 25856 25851 25812 25909 25911
+ 25833 1
+ 9150 25895
= 25913 25914
* 17 9584
+ 25916 5
+ 25917 1
+ 25916 8
= 25918 25919
all 25920
spec 23 11598 4169
spec 25921 25822 25922
spec 25915 5 25923
subst 25850 25852 25813 25912 25924
refl 25845
law 25926
subst 25849 25844 25813 25925 25927
+ 25834 1
+ 25827 25913
= 25929 25930
* 17 2086
+ 25932 5
+ 25933 1
+ 25932 8
= 25934 25935
all 25936
spec 23 11589 4169
spec 25937 25823 25938
spec 25931 5 25939
subst 25843 25845 25814 25928 25940
refl 25839
law 25942
subst 25842 25838 25814 25941 25943
+ 25835 1
+ 1069 25929
= 25945 25946
+ 25872 1
+ 929 8
= 25948 25949
all 25950
spec 23 64 4169
spec 25951 25824 25952
spec 25947 5 25953
subst 25837 25839 25815 25944 25954
= 25819 42
= 25818 1
+ 11598 17
+ 64 25958
* 25959 18837
+ 9150 127
+ 1069 25961
* 25962 18839
= 25963 1
+ 64 11589
+ 25965 25823
+ 1069 25827
+ 25967 1
+ 1069 25848
= 25968 25969
spec 25951 11589 25952
spec 25970 25823 25971
* 64 18837
* 25958 18837
+ 25973 25974
* 1069 18839
* 25961 18839
+ 25976 25977
= 25978 1
+ 25965 25974
+ 25967 25977
= 25981 25968
= 25977 1
+ 11598 25809
+ 25984 25810
+ 9150 25830
+ 25986 1
+ 9150 25862
= 25987 25988
spec 25921 25809 25922
spec 25989 25810 25990
* 11598 18837
* 17 18837
+ 25992 25993
* 9150 18839
* 127 18839
+ 25995 25996
= 25997 1
+ 25984 25993
+ 25986 25996
= 26000 25987
= 25996 1
+ 12120 929
* 127 51
+ 26004 9149
= 26005 25878
refl 26003
law 26007
subst 26006 12120 17 12121 26008
* 127 246
+ 26004 268
= 26010 26011
* 142 8
+ 761 1620
= 26013 26014
all 26015
spec 74 17 4169
spec 26016 51 26017
spec 26012 127 26018
subst 26002 26003 25810 26009 26019
refl 25999
law 26021
subst 26001 25993 25810 26020 26022
+ 1 25996
= 25997 26024
= 25995 1
* 11598 51
* 11598 127
+ 26027 26028
* 9150 51
* 9150 142
+ 26030 26031
= 26032 1
+ 11598 26028
+ 9150 26031
= 26035 25855
= 26031 1
* 929 127
* 1 26038
* 9149 142
* 5 26040
= 26041 59
spec 12559 127 12560
refl 26039
law 26044
subst 26042 26038 25808 26043 26045
* 9150 1
* 5 12557
= 26047 26048
spec 85 929 11606
spec 26049 127 26050
subst 26037 26039 25809 26046 26051
refl 26034
law 26053
subst 26036 26028 25809 26052 26054
+ 1 26031
= 26032 26056
spec 53 11598 4169
refl 26029
law 26059
subst 26057 26027 11598 26058 26060
subst 26033 26034 25984 26055 26061
* 9150 246
+ 26030 26047
= 26063 26064
* 25916 8
* 25916 5
* 25916 1
+ 26067 26068
= 26066 26069
all 26070
spec 74 11598 4169
spec 26071 51 26072
spec 26065 127 26073
subst 26026 26029 25984 26062 26074
refl 25994
law 26076
subst 26025 25992 25984 26075 26077
subst 25998 25999 25985 26023 26078
* 25961 1
+ 26047 268
= 26080 26081
* 25917 1
+ 26068 59
= 26083 26084
all 26085
spec 80 11598 4169
spec 26086 17 26087
spec 26082 18837 26088
subst 25983 25994 25985 26079 26089
subst 25983 25985 25823 25991 26090
refl 25980
law 26092
subst 25982 25974 25823 26091 26093
+ 1 25977
= 25978 26095
= 25976 1
* 64 51
* 64 127
+ 26098 26099
* 1069 51
* 1069 142
+ 26101 26102
= 26103 1
+ 64 26099
+ 1069 26102
= 26106 9690
spec 11605 127 11607
refl 26105
law 26109
subst 26107 26099 11589 26108 26110
+ 1 26102
= 26103 26112
spec 53 64 4169
refl 26100
law 26115
subst 26113 26098 64 26114 26116
subst 26104 26105 25965 26111 26117
* 1069 246
+ 26101 11603
= 26119 26120
* 929 8
* 929 5
+ 26123 12528
= 26122 26124
all 26125
spec 74 64 4169
spec 26126 51 26127
spec 26121 127 26128
subst 26097 26100 25965 26118 26129
refl 25975
law 26131
subst 26096 25973 25965 26130 26132
subst 25979 25980 25966 26094 26133
* 25962 1
+ 11603 26080
= 26135 26136
* 25872 1
+ 12528 59
= 26138 26139
all 26140
spec 80 64 4169
spec 26141 25958 26142
spec 26137 18837 26143
subst 25964 25975 25966 26134 26144
subst 25964 25966 25825 25972 26145
* 25959 313
* 25962 591
= 26148 26135
refl 26147
law 26150
subst 26149 313 18837 18890 26151
* 1 591
= 25818 26153
= 25817 1
+ 64 11598
+ 26156 17
+ 1069 9150
+ 26158 1
+ 1069 25855
= 26159 26160
spec 25951 11598 25952
spec 26161 17 26162
= 25817 14862
= 25816 1
* 1 25865
* 5 25
+ 1069 59
= 26167 26168
spec 73 5 25278
spec 26169 929 26170
= 25816 59
= 752 1
= 752 42
refl 475
law 26175
subst 26174 378 929 8945 26176
subst 26173 25872 25865 25881 26177
refl 478
law 26179
subst 26172 475 25865 26178 26180
subst 26165 26166 26156 26171 26181
refl 479
law 26183
subst 26164 478 26156 26182 26184
subst 26155 26157 25959 26163 26185
refl 480
law 26187
subst 26154 479 25959 26186 26188
subst 25957 26147 25960 26152 26189
subst 25957 25960 25825 26146 26190
refl 481
law 26192
subst 25956 480 25825 26191 26193
subst 25821 25826 25815 25955 26194
subst 25820 481 25815 26195 26193
+ 25809 25865
+ 11598 26197
+ 11589 26198
+ 64 26199
+ 17 26200
+ 17 9149
+ 25830 26202
+ 9150 26203
+ 25827 26204
+ 1069 26205
+ 127 26206
= 26207 1
+ 17 26199
+ 64 26209
+ 127 26205
+ 1069 26211
= 26212 9690
= 26211 1
+ 17 26198
+ 11589 26215
+ 127 26204
+ 25827 26217
= 26218 25848
= 26217 1
+ 17 26197
+ 11598 26221
+ 127 26203
+ 9150 26223
= 26224 25855
= 26223 1
+ 25809 25866
+ 127 26202
+ 25830 26228
= 26229 25862
refl 26227
law 26231
subst 26230 25866 25811 25871 26232
+ 127 25862
+ 25830 128
= 26234 26235
spec 20476 25809 20477
spec 26236 25865 26237
subst 26226 26227 25812 26233 26238
refl 26222
law 26240
subst 26225 26221 25812 26239 26241
+ 127 25855
+ 9150 128
= 26243 26244
spec 20476 11598 20477
spec 26245 26197 26246
subst 26220 26222 25813 26242 26247
refl 26216
law 26249
subst 26219 26215 25813 26248 26250
+ 127 25848
+ 25827 128
= 26252 26253
spec 20476 11589 20477
spec 26254 26198 26255
subst 26214 26216 25814 26251 26256
refl 26210
law 26258
subst 26213 26209 25814 26257 26259
+ 127 9690
+ 1069 128
= 26261 26262
spec 20476 64 20477
spec 26263 26199 26264
subst 26208 26210 25815 26260 26265
= 25805 128
= 25804 1
+ 1 2246
+ 51 26269
* 26270 25865
+ 5 9161
+ 51 26272
* 26273 26202
= 26274 1
+ 11589 25984
+ 64 26276
+ 25865 26277
+ 25827 25986
+ 1069 26279
+ 26202 26280
= 26281 1
+ 25809 929
+ 11598 26283
+ 11589 26284
+ 64 26285
+ 5 26286
+ 25830 9149
+ 9150 26288
+ 25827 26289
+ 1069 26290
+ 17 26291
= 26292 1
+ 5 26285
+ 64 26294
+ 17 26290
+ 1069 26296
= 26297 9690
= 26296 1
+ 5 26284
+ 11589 26300
+ 17 26289
+ 25827 26302
= 26303 25848
= 26302 1
+ 5 26283
+ 11598 26306
+ 17 26288
+ 9150 26308
= 26309 25855
+ 17 25862
+ 25830 25
= 26311 26312
spec 25460 25809 25461
spec 26313 929 26314
refl 26307
law 26316
subst 26310 26306 26197 26315 26317
+ 17 25855
+ 9150 25
= 26319 26320
spec 25460 11598 25461
spec 26321 26283 26322
subst 26305 26307 26198 26318 26323
refl 26301
law 26325
subst 26304 26300 26198 26324 26326
+ 17 25848
+ 25827 25
= 26328 26329
spec 25460 11589 25461
spec 26330 26284 26331
subst 26299 26301 26199 26327 26332
refl 26295
law 26334
subst 26298 26294 26199 26333 26335
+ 17 9690
+ 1069 25
= 26337 26338
spec 25460 64 25461
spec 26339 26285 26340
subst 26293 26295 26200 26336 26341
+ 929 26277
+ 5 26343
+ 9149 26280
+ 17 26345
= 26346 25
= 26345 1
+ 929 26276
+ 64 26349
+ 9149 26279
+ 1069 26351
= 26352 9690
= 26351 1
+ 929 25984
+ 11589 26355
+ 9149 25986
+ 25827 26357
= 26358 25848
= 26357 1
+ 929 25809
+ 11598 26361
+ 9149 25830
+ 9150 26363
= 26364 25855
spec 25879 25809 25880
refl 26362
law 26367
subst 26365 26361 26283 26366 26368
+ 9149 25855
+ 9150 25877
= 26370 26371
+ 9584 8
+ 9584 1
+ 5 26374
= 26373 26375
all 26376
spec 34 929 4169
spec 26377 11598 26378
spec 26372 25809 26379
subst 26360 26362 26284 26369 26380
refl 26356
law 26382
subst 26359 26355 26284 26381 26383
+ 9149 25848
+ 25827 25877
= 26385 26386
spec 26377 11589 26378
spec 26387 25984 26388
subst 26354 26356 26285 26384 26389
refl 26350
law 26391
subst 26353 26349 26285 26390 26392
+ 9149 9690
+ 1069 25877
= 26394 26395
spec 26377 64 26378
spec 26396 26276 26397
subst 26348 26350 26286 26393 26398
refl 26344
law 26400
subst 26347 26343 26286 26399 26401
+ 26202 1
+ 17 25877
= 26403 26404
spec 25134 929 25135
spec 26405 26277 26406
subst 26282 26344 26287 26402 26407
subst 26282 26287 26200 26342 26408
* 51 25865
* 26269 25865
+ 26410 26411
* 51 26202
* 26272 26202
+ 26413 26414
= 26415 1
+ 25865 26411
+ 26202 26414
= 26418 26403
= 26414 1
+ 11589 25809
+ 26156 26421
+ 25827 25830
+ 26158 26423
= 26424 1
+ 11598 26421
+ 64 26426
+ 9150 26423
+ 1069 26428
= 26429 9690
+ 9150 25848
+ 25827 25855
= 26431 26432
+ 25916 1
+ 5 26434
= 25919 26435
all 26436
spec 34 11598 4169
spec 26437 11589 26438
spec 26433 25809 26439
refl 26427
law 26441
subst 26430 26426 26276 26440 26442
spec 26161 26421 26162
subst 26425 26427 26277 26443 26444
* 2246 25865
+ 26166 26446
* 5 26202
* 9161 26202
+ 26448 26449
= 26450 1
+ 26156 26446
+ 26158 26449
= 26453 26159
= 26449 1
* 2246 5
* 2246 929
+ 26456 26457
* 9161 17
* 9161 9149
+ 26459 26460
= 26461 1
+ 11589 26457
+ 25827 26460
= 26464 25848
= 26460 1
* 127 929
* 1 26467
* 142 9149
* 5 26469
= 26470 59
= 26469 1
* 378 127
* 751 142
= 26474 8942
refl 26473
law 26476
subst 26475 378 929 8945 26477
= 1 26474
* 142 268
= 12509 26480
spec 11650 17 11651
spec 26481 127 26482
subst 26479 26473 26467 26483 26477
subst 26472 26473 26038 26478 26484
subst 26472 26038 25808 26043 26485
refl 26468
law 26487
subst 26471 26467 25808 26486 26488
spec 11638 929 11639
subst 26466 26468 25809 26489 26490
refl 26463
law 26492
subst 26465 26457 25809 26491 26493
+ 1 26460
= 26461 26495
= 26459 1
* 5 161
= 26498 59
refl 10625
law 26500
subst 26499 163 9038 9085 26501
spec 11638 5 11639
subst 26497 10625 11589 26502 26503
refl 26458
law 26505
subst 26496 26456 11589 26504 26506
subst 26462 26463 26421 26494 26507
* 9161 25
+ 26459 11636
= 26509 26510
* 1787 8
* 1787 5
+ 26513 9174
= 26512 26514
all 26515
spec 74 2246 4169
spec 26516 5 26517
spec 26511 929 26518
subst 26455 26458 26421 26508 26519
refl 26452
law 26521
subst 26454 26446 26421 26520 26522
+ 1 26449
= 26450 26524
refl 26447
law 26526
subst 26525 26166 26156 26171 26527
subst 26451 26452 26422 26523 26528
* 26272 1
+ 59 11636
= 26530 26531
spec 79 2246 25304
spec 26532 25865 26533
subst 26420 26447 26422 26529 26534
subst 26420 26422 26277 26445 26535
refl 26417
law 26537
subst 26419 26411 26277 26536 26538
+ 1 26414
= 26415 26540
= 26413 1
* 51 929
+ 1952 26543
* 51 9149
+ 17985 26545
= 26546 1
+ 5 26543
+ 17 26545
= 26549 25
spec 56 929 4169
refl 26548
law 26552
subst 26550 26543 929 26551 26553
+ 1 26545
= 26546 26555
refl 26544
law 26557
subst 26556 1952 5 18853 26558
subst 26547 26548 25865 26554 26559
* 51 25
+ 17985 55
= 26561 26562
* 51 8
+ 1952 55
= 26564 26565
all 26566
spec 74 51 4169
spec 26567 5 26568
spec 26563 929 26569
subst 26542 26544 25865 26560 26570
refl 26412
law 26572
subst 26541 26410 25865 26571 26573
subst 26416 26417 26278 26539 26574
* 26273 1
+ 55 26530
= 26576 26577
spec 18865 26269 18866
spec 26578 25865 26579
subst 26275 26412 26278 26575 26580
subst 26275 26278 26200 26409 26581
* 26270 475
* 26273 752
= 26584 26576
refl 26583
law 26586
subst 26585 475 25865 26178 26587
* 1 752
= 25804 26589
= 696 1
+ 26269 51
+ 26272 51
= 26593 1
+ 51 2246
+ 1 26595
+ 5 246
+ 51 8
= 26597 26598
spec 34 1 4169
spec 33 51 26600
spec 26599 2246 26601
+ 2246 51
+ 1 26603
+ 9161 51
+ 5 26605
= 26606 8
+ 9161 1
+ 1 9161
= 26608 26609
spec 15 2246 4169
spec 26610 51 26611
refl 26604
law 26613
subst 26607 26603 26595 26612 26614
+ 26272 1
+ 5 26608
= 26616 26617
spec 22 2246 25176
spec 26618 51 26619
subst 26594 26604 26596 26615 26620
subst 26594 26596 26270 26602 26621
s 26269
= 1 26593
+ 26269 0
s 26625
+ 26272 0
s 26627
= 26628 208
add0 26269
law 26630
refl 26626
law 26632
subst 26629 26625 26269 26631 26633
addS 26269 0
law 26635
subst 26594 26626 26623 26634 26636
refl 26592
law 26638
subst 26624 26592 26623 26637 26639
= 696 208
= 598 1
* 18837 1
* 18839 5
= 26644 1
+ 55 268
+ 1952 761
= 26647 1
+ 1 268
+ 5 761
= 26650 8
refl 26649
law 26652
subst 26651 268 2246 9921 26653
+ 1 761
= 26647 26655
refl 26646
law 26657
subst 26656 55 1 17950 26658
subst 26648 26649 26269 26654 26659
spec 18860 1 18867
subst 26645 26646 26269 26660 26661
= 598 64
refl 318
law 26664
subst 26663 313 18837 18890 26665
subst 26642 26643 26269 26662 26666
refl 474
law 26668
subst 26641 318 26269 26667 26669
subst 26591 26623 26592 26640 26670
subst 26591 26592 26270 26622 26671
refl 476
law 26673
subst 26590 474 26270 26672 26674
subst 26268 26583 26271 26588 26675
subst 26268 26271 26200 26582 26676
refl 477
law 26678
subst 26267 476 26200 26677 26679
subst 25806 26201 25815 26266 26680
subst 25806 25815 481 26196 26681
gen 26682
gen 26683
gen 26684
gen 26685
mp 486 25803 26686
intro 26687
imp 453 24634
all 26689
imp 26690 89
all 26691
imp 26692 89
imp 219 26693
all 26694
spec 26694 1 4169
mp 107 26696 18119
intro 26697
imp 317 24634
all 26699
imp 26700 89
all 26701
imp 26702 89
imp 409 26703
imp 26694 26704
all 26705
imp 3652 464
all 26707
imp 26708 89
all 26709
imp 26710 89
imp 112 26711
ind 26694
s 13710
* 26714 1
* 333 0
s 26716
= 26715 26717
imp 26718 89
all 26719
imp 26720 89
imp 3652 26721
all 26722
spec 26709 0 4169
mp 26723 26724 17856
intro 26725
intro 26726
mp 26712 26713 26727
spec 23868 5 23869
mp 117 26729 23871
mp 409 26730 4169
mp 219 4169 26731
* 23363 17
s 26733
= 24644 26734
imp 26735 89
all 26736
imp 26737 89
imp 12961 26738
all 26739
imp 26740 89
all 26741
imp 26742 89
* 414 5
= 26744 24824
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
all 26749
* 544 5
= 26751 24835
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
imp 786 26758
imp 6383 26759
imp 23361 26760
imp 8687 26761
imp 13700 3161
imp 259 26763
all 26764
* 715 5
s 24860
= 26766 26767
imp 26768 89
all 26769
imp 26770 89
imp 26771 89
all 26772
imp 26773 89
imp 409 26774
imp 12948 26775
imp 26765 26776
imp 8464 26777
all 26778
imp 393 3140
imp 259 26780
all 26781
* 2008 5
* 1043 1
s 26784
= 26783 26785
imp 26786 89
all 26787
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
imp 409 26792
imp 405 26793
imp 26782 26794
imp 8468 26795
all 26796
all 26797
spec 430 127 4169
spec 26798 17 26799
spec 26779 17 26800
spec 26762 5 26801
mp 389 26802 4169
mp 401 26803 4169
mp 5326 26804 6004
mp 2029 26805 4169
* 24953 17
s 26807
= 24981 26808
imp 26809 89
all 26810
imp 26811 89
imp 15807 26812
all 26813
imp 26814 89
all 26815
imp 26816 89
= 7 2078
imp 26818 89
all 26819
imp 26820 89
* 23619 1
* 23650 17
s 26823
= 26822 26824
imp 26825 89
all 26826
imp 26827 89
imp 26821 26828
all 26829
imp 26830 89
all 26831
imp 26832 89
* 142 26808
+ 26834 17
* 24953 26835
s 26836
= 24981 26837
imp 26838 89
all 26839
imp 26840 89
imp 15807 26841
all 26842
* 17 24824
+ 26844 1
spec 26831 26845 4169
* 2008 1
= 26847 5
imp 26848 89
all 26849
imp 26850 89
s 25056
* 24693 26852
* 127 26852
+ 26854 5
* 23363 26855
s 26856
= 1 26837
* 24953 1
s 26859
* 142 26860
+ 26861 1
* 24953 26862
s 26863
* 24955 26860
= 26864 26865
* 23650 1
s 26867
* 5 26868
+ 26869 1
* 23650 26870
s 26871
* 23650 5
s 26873
* 26874 26868
= 26872 26875
all 26876
spec 441 23363 4169
spec 26877 127 26878
spec 26866 5 26879
refl 26857
law 26881
subst 26858 26857 26853 26880 26882
imp 4367 89
* 24955 26808
= 24981 26885
imp 26886 89
all 26887
imp 26888 89
* 23650 394
s 26890
= 26847 26891
imp 26892 89
all 26893
imp 26894 89
* 26891 5
= 26847 26896
imp 26897 89
all 26898
imp 26899 89
imp 26895 26900
= 24905 17
imp 26902 89
all 26903
imp 26904 89
= 24905 69
imp 26906 89
all 26907
imp 26908 89
imp 26905 26909
all 26910
* 208 542
s 26912
spec 279 26913 4169
spec 26911 24693 26914
spec 26901 26852 26915
= 26822 26891
imp 26917 89
all 26918
imp 26919 89
imp 8691 26920
spec 26921 1 4169
spec 224 142 24589
spec 281 142 12962
mp 15807 26924 4169
mp 6758 26923 26925
mp 26884 26926 4169
mp 760 26922 26927
mp 24985 26916 26928
mp 26889 4169 26929
intro 26930
* 23650 127
s 26932
* 26891 26933
= 26822 26934
imp 26935 89
all 26936
imp 26937 89
subst 1205 1 142 4169 7623
* 2078 720
s 26940
* 26941 1
= 26942 5
imp 26943 89
all 26944
imp 26945 89
* 26852 24693
= 1 26885
* 24955 1
* 1 24955
= 26949 26950
spec 66 24693 4169
spec 26951 26852 26952
refl 26853
law 26954
subst 26948 26853 26947 26953 26955
* 22645 1
= 26957 26808
imp 26958 89
all 26959
imp 26960 89
= 26942 26933
imp 26962 89
all 26963
imp 26964 89
* 26933 5
= 26942 26966
imp 26967 89
all 26968
imp 26969 89
imp 26965 26970
* 2470 896
s 26972
* 26973 1
= 26974 17
imp 26975 89
all 26976
imp 26977 89
= 26974 69
imp 26979 89
all 26980
imp 26981 89
imp 26978 26982
all 26983
spec 279 2845 4169
spec 26984 26852 26985
spec 26971 24693 26986
* 2845 17
= 26988 26852
spec 26959 17 4169
mp 26989 26990 4169
intro 26991
mp 26961 26987 26992
subst 26946 26947 26853 26956 26993
subst 26938 142 1 26939 26994
mp 26889 4169 26995
intro 26996
mp 26884 26931 26997
intro 26998
dne 26999
subst 26851 26853 26857 26883 27000
intro 27001
gen 27002
mp 26843 26846 27003
intro 27004
mp 26833 4169 27005
intro 27006
gen 27007
mp 26747 4169 27008
intro 27009
dne 27010
mp 26817 4169 27011
intro 27012
gen 27013
mp 26750 26806 27014
intro 27015
dne 27016
mp 26743 4169 27017
intro 27018
gen 27019
mp 26692 26732 27020
intro 27021
dne 27022
intro 27023
intro 27024
gen 27025
mp 26706 26728 27026
mp 26695 26698 27027
intro 27028
intro 27029
gen 27030
gen 27031
mp 473 26688 27032
intro 27033
* 17 18659
+ 27035 5
* 127 27036
s 27037
= 27038 1
* 5 1361
* 1 27040
+ 2552 1069
+ 27041 27042
+ 51 27043
s 378
* 27045 18659
= 1 27046
= 27046 1
+ 51 1069
+ 51 2552
* 27049 27050
+ 51 929
* 27052 18693
= 27053 1
+ 27041 1069
+ 27050 27055
* 5 25808
+ 27057 929
+ 18693 27058
= 27059 1
+ 2552 27055
+ 51 27061
+ 9038 27058
+ 51 27063
= 27064 246
+ 27057 1
+ 9038 27066
+ 9038 1
+ 27057 27068
= 27067 27069
+ 945 8
+ 5 18697
= 27071 27072
all 27073
spec 34 2552 4169
spec 27074 27041 27075
spec 27070 1069 27076
refl 27062
law 27078
subst 27065 27061 27043 27077 27079
+ 18693 1
+ 51 27068
= 27081 27082
+ 18861 1
= 27084 26598
all 27085
spec 23 51 4169
spec 27086 2552 27087
spec 27083 27055 27088
subst 27060 27062 27044 27080 27089
* 51 27050
* 1069 27050
+ 27091 27092
* 51 18693
* 929 18693
+ 27094 27095
= 27096 1
+ 27050 27092
+ 18693 27095
= 27099 27081
= 27095 1
+ 1069 27041
+ 1 929
= 930 27103
spec 15 1069 4169
spec 27104 27041 27105
* 1069 2552
+ 26101 27107
* 929 51
* 929 9038
+ 27109 27110
= 27111 1
+ 1069 27107
+ 929 27110
= 27114 930
= 27110 1
* 1 1361
* 5 27117
* 5 25807
* 17 27119
= 27120 1
* 64 1361
spec 11605 1361 11607
* 59 1361
* 69 25807
* 1 25807
= 27125 27126
refl 27124
law 27128
subst 27127 59 64 11615 27129
= 1 27125
spec 84 1361 11620
subst 27131 27124 27118 27132 27129
subst 27121 27124 27122 27130 27133
subst 27121 27122 27041 27123 27134
* 17 2552
* 5 27136
* 127 9038
* 17 27138
= 27139 70
= 27138 1
* 2552 17
spec 12537 17 12538
* 70 17
* 163 127
= 27145 2246
refl 27144
law 27147
subst 27146 70 2552 12202 27148
= 1 27145
spec 9060 17 12546
subst 27150 27144 27136 27151 27148
subst 27141 27144 27142 27149 27152
subst 27141 27142 27117 27143 27153
refl 27137
law 27155
subst 27140 27136 27117 27154 27156
spec 14603 2552 14604
subst 27116 27137 27118 27157 27158
subst 27116 27118 27041 27135 27159
refl 27113
law 27161
subst 27115 27107 27041 27160 27162
+ 1 27110
= 27111 27164
spec 53 1069 4169
refl 27108
law 27167
subst 27165 26101 1069 27166 27168
subst 27112 27113 27102 27163 27169
* 929 246
+ 27109 12528
= 27171 27172
* 9149 8
+ 12529 12557
= 27174 27175
all 27176
spec 74 1069 4169
spec 27177 51 27178
spec 27173 2552 27179
subst 27101 27108 27102 27170 27180
subst 27101 27102 27055 27106 27181
refl 27098
law 27183
subst 27100 27092 27055 27182 27184
+ 1 27095
= 27096 27186
= 27094 1
* 51 2552
+ 1233 27189
* 51 9038
+ 1233 27191
= 27192 1
+ 51 27189
+ 51 27191
= 27195 246
spec 56 2552 4169
refl 27194
law 27198
subst 27196 27189 2552 27197 27199
+ 1 27191
= 27192 27201
spec 56 51 4169
refl 27190
law 27204
subst 27202 1233 51 27203 27205
subst 27193 27194 27050 27200 27206
* 51 246
+ 1233 55
= 27208 27209
spec 26567 51 26568
spec 27210 2552 27211
subst 27188 27190 27050 27207 27212
refl 27093
law 27214
subst 27187 27091 27050 27213 27215
subst 27097 27098 27056 27185 27216
* 27052 1
+ 55 12528
= 27218 27219
spec 18865 1069 18866
spec 27220 27050 27221
subst 27054 27093 27056 27217 27222
subst 27054 27056 27044 27090 27223
* 27049 432
* 27052 18659
= 27226 27218
= 18659 1
+ 2552 51
+ 1 9038
= 27068 27230
spec 15 2552 4169
spec 27231 51 27232
s 2552
= 1 18696
= 18696 1
+ 2552 0
s 27237
= 18713 208
add0 2552
law 27240
refl 27238
law 27242
subst 27239 27237 2552 27241 27243
addS 2552 0
law 27245
subst 27236 27238 27234 27244 27246
refl 27229
law 27248
subst 27235 27229 27234 27247 27249
= 18659 208
refl 432
law 27252
subst 27251 70 2552 12202 27253
subst 27228 27234 27229 27250 27254
subst 27228 27229 27050 27233 27255
refl 27225
law 27257
subst 27227 432 27050 27256 27258
* 1 18659
= 27046 27260
= 27045 1
+ 1069 51
spec 27104 51 27105
+ 929 51
= 1 27265
= 27265 1
+ 1069 0
s 27268
+ 929 0
s 27270
= 27271 208
add0 1069
law 27273
refl 27269
law 27275
subst 27272 27268 1069 27274 27276
addS 1069 0
law 27278
subst 27267 27269 1070 27277 27279
refl 27263
law 27281
subst 27266 27263 1070 27280 27282
= 27045 208
refl 437
law 27285
subst 27284 69 1069 6611 27286
subst 27262 1070 27263 27283 27287
subst 27262 27263 27049 27264 27288
refl 438
law 27290
subst 27261 437 27049 27289 27291
subst 27048 27225 27051 27259 27292
subst 27048 27051 27044 27224 27293
subst 27047 438 27044 27294 27291
+ 27043 51
+ 9038 929
+ 27057 27297
+ 27298 51
= 27299 1
+ 51 27042
+ 27041 27301
+ 27057 246
+ 51 27066
= 27303 27304
* 17 25829
+ 27306 8
+ 27306 1
+ 5 27308
= 27307 27309
all 27310
spec 34 27041 4169
spec 27311 51 27312
spec 27305 27042 27313
+ 27042 51
+ 27041 27315
+ 27297 51
+ 27057 27317
= 27318 27066
= 27317 1
+ 2552 27049
+ 9038 246
= 27322 27082
spec 27074 51 27075
spec 27323 1069 27324
+ 2552 27263
+ 9038 27265
= 27327 27068
refl 27326
law 27329
subst 27328 27263 27049 27264 27330
+ 27297 1
+ 9038 930
= 27332 27333
+ 945 5
+ 27335 1
= 27336 27071
all 27337
spec 23 2552 4169
spec 27338 1069 27339
spec 27334 51 27340
subst 27320 27326 27321 27331 27341
subst 27320 27321 27301 27325 27342
refl 27316
law 27344
subst 27319 27315 27301 27343 27345
+ 27298 1
+ 27057 27332
= 27347 27348
+ 27306 5
+ 27350 1
= 27351 27307
all 27352
spec 23 27041 4169
spec 27353 27042 27354
spec 27349 51 27355
subst 27300 27316 27302 27346 27356
subst 27300 27302 27044 27314 27357
s 27043
= 1 27299
+ 27043 0
s 27361
+ 27298 0
s 27363
= 27364 208
add0 27043
law 27366
refl 27362
law 27368
subst 27365 27361 27043 27367 27369
addS 27043 0
law 27371
subst 27300 27362 27359 27370 27372
refl 27296
law 27374
subst 27360 27296 27359 27373 27375
= 27038 208
= 27037 1
* 1 1069
+ 27379 5
+ 1 27380
* 17 27381
+ 11595 17
+ 5 27383
* 127 27384
= 27385 1
* 17 27380
+ 70 27387
* 127 27383
+ 163 27389
= 27390 1
+ 2552 27387
+ 9038 27389
= 27393 27068
= 27389 1
* 17 27379
+ 27396 69
* 127 11595
+ 27398 378
= 27399 1
+ 27041 69
+ 27057 378
= 27402 27066
refl 27401
law 27404
subst 27403 69 1069 6611 27405
+ 1 378
= 27399 27407
= 27398 1
* 17 1069
* 1 27410
* 5 26467
= 27412 59
= 26467 1
* 1069 17
spec 14603 17 14604
* 69 17
= 26473 2246
refl 27417
law 27419
subst 27418 69 1069 6611 27420
= 1 26473
spec 14613 17 14614
subst 27422 27417 27410 27423 27420
subst 27414 27417 27415 27421 27424
subst 27414 27415 27040 27416 27425
refl 27411
law 27427
subst 27413 27410 27040 27426 27428
* 2552 1069
spec 12537 1069 12538
* 70 1069
* 163 929
= 27433 11598
refl 27432
law 27435
subst 27434 70 2552 12202 27436
= 1 27433
spec 9060 1069 12546
subst 27438 27432 27396 27439 27436
subst 27409 27432 27430 27437 27440
subst 27409 27430 27411 27431 27441
subst 27409 27411 27041 27429 27442
refl 27397
law 27444
subst 27408 27396 27041 27443 27445
subst 27400 27401 27055 27406 27446
+ 11595 1
* 127 27448
+ 27398 268
= 27449 27450
spec 26016 27379 26017
spec 27451 5 27452
subst 27395 27397 27055 27447 27453
refl 27392
law 27455
subst 27394 27387 27055 27454 27456
+ 1 27389
= 27390 27458
refl 27388
law 27460
subst 27459 70 2552 12202 27461
subst 27391 27392 27061 27457 27462
spec 26016 1 26017
spec 25241 27380 27464
subst 27386 27388 27061 27463 27465
subst 27386 27061 27043 27077 27466
= 27037 268
= 27036 1
+ 27380 1
+ 27383 5
= 27471 1
+ 27379 13
+ 11595 8
+ 5 27448
= 27474 27475
* 17 9149
+ 27477 8
+ 27477 1
+ 5 27479
= 27478 27480
all 27481
spec 34 27379 4169
spec 27482 1 27483
spec 27476 5 27484
+ 27379 8
+ 11595 18
= 27487 27448
refl 27486
law 27489
subst 27488 8 13 15288 27490
+ 27383 1
+ 11595 25
= 27492 27493
+ 27477 5
+ 27495 1
= 27496 27478
all 27497
spec 23 27379 4169
spec 27498 5 27499
spec 27494 1 27500
subst 27472 27486 27473 27491 27501
subst 27472 27473 27381 27485 27502
= 27036 13
= 27035 1
* 5 27050
* 17 18693
= 27507 1
+ 5 27379
spec 13437 27379 13438
* 5 2552
+ 25226 27511
* 17 9038
+ 12120 27513
= 27514 1
+ 5 27511
+ 17 27513
= 27517 25
= 27513 1
* 64 17
spec 11605 17 11607
* 59 17
* 69 127
= 27523 2246
refl 27522
law 27525
subst 27524 59 64 11615 27526
= 1 27523
spec 84 17 11620
subst 27528 27522 27511 27529 27526
subst 27519 27522 27520 27527 27530
subst 27519 27520 27379 27521 27531
refl 27516
law 27533
subst 27518 27511 27379 27532 27534
+ 1 27513
= 27514 27536
refl 27512
law 27538
subst 27537 25226 5 20173 27539
subst 27515 27516 27509 27535 27540
spec 25257 2552 25258
subst 27508 27512 27509 27541 27542
subst 27508 27509 27380 27510 27543
= 27035 70
refl 433
law 27546
subst 27545 432 27050 27256 27547
subst 27505 27506 27380 27544 27548
refl 434
law 27550
subst 27504 433 27380 27549 27551
subst 27469 27470 27381 27503 27552
refl 435
law 27554
subst 27468 434 27381 27553 27555
subst 27378 27382 27043 27467 27556
refl 436
law 27558
subst 27377 435 27043 27557 27559
subst 27039 27359 27296 27376 27560
subst 27039 27296 27044 27358 27561
subst 27039 27044 438 27295 27562
gen 27563
gen 27564
gen 27565
mp 442 27034 27566
intro 27567
* 878 5
* 2845 1
s 27570
= 27569 27571
imp 27572 89
all 27573
imp 27574 89
imp 27575 89
all 27576
imp 27577 89
= 58 394
imp 27579 89
all 27580
spec 23360 208 4169
spec 250 1 4169
mp 250 27582 27583
spec 12969 127 12982
+ 208 5
= 27586 17
spec 451 5 4169
+ 6 17
= 27589 1
+ 51 13
+ 183 5
= 1 27592
= 27592 1
+ 20425 5
= 27595 1
+ 51 18
= 27597 246
refl 26598
law 27599
subst 27598 8 13 15288 27600
+ 20425 1
+ 51 25
= 27602 27603
spec 27086 5 27087
spec 27604 1 27605
subst 27596 26598 27591 27601 27606
= 27592 13
= 183 1
spec 13437 51 13438
= 1 20444
= 20444 1
= 20448 208
refl 18015
law 27614
subst 27613 14401 5 14403 27615
addS 5 0
law 27617
subst 27612 18015 6 27616 27618
refl 18011
law 27620
subst 27611 18011 6 27619 27621
subst 27609 18011 18861 27610 27622
refl 7
law 27624
subst 27608 6 18861 27623 27625
subst 27594 27084 27591 27607 27626
subst 27593 7 27591 27627 27625
+ 246 5
spec 27086 1 27087
spec 27085 5 27630
= 27589 42
refl 27586
law 27633
subst 27632 208 246 18035 27634
subst 27590 27629 27591 27631 27635
subst 27590 27591 7 27628 27636
subst 27590 7 17 4169 27637
mp 27587 27588 27638
intro 27639
mp 453 27585 27640
mp 4143 27641 4169
mp 786 27584 27642
* 23501 5
s 26957
= 27644 27645
imp 27646 89
all 27647
imp 27648 89
imp 27649 89
all 27650
imp 27651 89
* 878 1
* 877 877
* 877 27654
s 27655
= 27653 27656
imp 27657 89
all 27658
= 246 877
imp 27660 89
all 27661
imp 27662 89
spec 376 410 4169
= 246 598
imp 27665 89
all 27666
imp 27667 89
imp 259 27668
imp 13644 27669
spec 266 183 4169
spec 27670 394 27671
mp 13640 27672 24803
mp 8464 27673 4169
mp 27663 27664 27674
* 593 720
s 27676
* 27677 5
s 26942
= 27678 27679
imp 27680 89
all 27681
imp 27682 89
imp 27683 89
all 27684
imp 27685 89
* 591 23500
* 18620 27687
+ 27688 5
* 23501 27689
= 27690 27645
imp 27691 89
all 27692
imp 27693 89
* 313 877
* 13737 27695
+ 27696 1
spec 27684 27697 4169
* 878 27697
* 2845 27696
s 27700
= 27699 27701
spec 27692 27696 4169
= 27690 1
* 878 27696
+ 27705 27653
* 23501 27688
+ 27707 27644
= 27708 1
+ 27705 27656
* 23500 23500
* 23500 27711
s 27712
+ 27707 27713
= 27714 1
* 543 27696
s 27716
+ 27705 27717
* 913 27688
s 27719
+ 27707 27720
= 27721 1
+ 878 543
* 27723 27696
s 27724
+ 23501 913
* 27726 27688
s 27727
* 1 27688
s 27729
= 27728 27730
= 1 22645
= 22645 1
+ 313 183
* 27734 542
s 27735
+ 591 313
* 27737 549
s 27738
= 27739 1
+ 877 543
s 27741
= 1 27726
+ 23501 1
+ 23500 1
s 27745
= 27744 27746
spec 11 877 4169
spec 27747 543 27748
refl 27723
law 27750
subst 27743 27723 27742 27749 27751
= 27739 208
* 27737 1
+ 601 318
= 27754 27755
+ 593 5
* 27757 1
+ 24087 59
= 27758 27759
all 27760
spec 80 313 4169
spec 27761 183 27762
spec 27756 542 27763
refl 27736
law 27765
subst 27753 27735 27741 27764 27766
subst 27740 27742 27723 27752 27767
s 8598
= 22645 27769
+ 313 17
s 27771
= 1 27737
addS 313 17
law 27774
refl 27734
law 27776
subst 27773 27734 27772 27775 27777
= 593 208
+ 591 127
= 1 27780
refl 27771
law 27782
subst 27781 27771 142 4169 27783
refl 591
law 27785
subst 27779 142 27771 27784 27786
subst 25390 27772 27734 27778 27787
refl 2845
law 27789
subst 27770 591 27734 27788 27790
subst 27733 27736 27723 27768 27791
subst 27732 2845 27723 27792 27790
refl 27725
law 27794
subst 27731 27723 2845 27793 27795
+ 27705 27716
s 27797
+ 27707 27719
s 27799
= 27800 208
= 1 27727
* 27726 1
* 23501 1
* 913 1
+ 27804 27805
= 27803 27806
+ 27677 5
* 27808 1
* 27677 1
+ 27810 59
= 27809 27811
all 27812
spec 80 878 4169
spec 27813 543 27814
spec 27807 27696 27815
refl 27724
law 27817
subst 27802 27724 27797 27816 27818
refl 27798
law 27820
subst 27801 27797 27724 27819 27821
addS 27705 27716
law 27823
subst 27722 27798 27725 27822 27824
subst 27722 27725 27701 27796 27825
+ 27707 208
= 27714 27827
= 1 27719
= 27719 1
* 183 13737
* 542 27695
* 27831 27832
* 549 27687
* 1 27834
= 27835 27712
* 313 18620
= 1 27837
= 27837 1
* 313 13722
* 313 17
* 591 27841
= 27842 601
refl 27840
law 27844
subst 27843 13722 542 4169 27845
+ 11595 9038
+ 1069 27847
+ 5 27848
= 1 27842
= 27842 1
+ 5 1069
* 18837 27852
* 18839 25810
= 27854 1
+ 27852 27847
+ 25810 1
+ 17 930
= 27857 27858
spec 25134 1069 25135
spec 27859 27847 27860
* 51 27852
* 127 27852
+ 27862 27863
* 51 25810
* 142 25810
+ 27865 27866
= 27867 1
+ 27852 27863
+ 25810 27866
= 27870 27857
= 27866 1
+ 9038 11595
spec 18699 11595 18700
* 127 1069
+ 163 27875
* 142 929
+ 161 27877
= 27878 1
+ 9038 27875
+ 945 27877
= 27881 18697
= 27877 1
* 5 378
* 17 751
= 27885 70
refl 27884
law 27887
subst 27886 378 929 8945 27888
* 9038 17
spec 9155 17 9156
* 163 17
* 161 127
= 27893 2246
refl 27892
law 27895
subst 27894 163 9038 9085 27896
= 1 27893
spec 19663 17 19664
subst 27898 27892 27875 27899 27896
subst 27883 27892 27890 27897 27900
subst 27883 27890 27884 27891 27901
subst 27883 27884 11595 27889 27902
refl 27880
law 27904
subst 27882 27875 11595 27903 27905
+ 1 27877
= 27878 27907
refl 27876
law 27909
subst 27908 163 9038 9085 27910
subst 27879 27880 27873 27906 27911
* 142 25
+ 161 1620
= 27913 27914
* 394 8
+ 1586 1588
= 27916 27917
all 27918
spec 74 127 4169
spec 27919 5 27920
spec 27915 1069 27921
subst 27872 27876 27873 27912 27922
subst 27872 27873 27847 27874 27923
refl 27869
law 27925
subst 27871 27863 27847 27924 27926
+ 1 27866
= 27867 27928
= 27865 1
* 51 1069
+ 1952 27931
+ 17985 26543
= 27933 1
+ 5 27931
+ 17 26543
= 27936 25
spec 56 1069 4169
refl 27935
law 27939
subst 27937 27931 1069 27938 27940
+ 1 26543
= 27933 27942
refl 27932
law 27944
subst 27943 1952 5 18853 27945
subst 27934 27935 27852 27941 27946
spec 26563 1069 26569
subst 27930 27932 27852 27947 27948
refl 27864
law 27950
subst 27929 27862 27852 27949 27951
subst 27868 27869 27856 27927 27952
spec 18860 27852 18867
subst 27855 27864 27856 27953 27954
subst 27855 27856 27849 27861 27955
* 18837 13722
* 18839 27841
= 27958 18858
= 27841 1
* 20425 5
* 18837 17
= 27962 1
+ 1952 69
+ 17985 378
= 27965 1
+ 5 69
+ 17 378
= 27968 25
refl 27967
law 27970
subst 27969 69 1069 6611 27971
= 27965 27407
refl 27964
law 27974
subst 27973 1952 5 18853 27975
subst 27966 27967 27852 27972 27976
= 26643 26646
spec 18865 17 18866
spec 27978 5 27979
subst 27963 27964 27852 27977 27980
= 27841 2552
refl 13722
law 27983
subst 27982 183 20425 20459 27984
subst 27960 27961 27852 27981 27985
refl 27957
law 27987
subst 27959 13722 27852 27986 27988
* 1 27841
= 27842 27990
subst 27991 313 18837 18890 27845
subst 27851 27957 27853 27989 27992
subst 27851 27853 27849 27956 27993
subst 27850 27840 27849 27994 27845
* 20425 18834
+ 17 945
* 18837 27997
= 27998 1
+ 1069 11595
+ 18834 28000
+ 929 27477
+ 27997 28002
= 28003 1
+ 9038 28000
+ 5 28005
+ 945 28002
+ 17 28007
= 28008 25
= 28007 1
+ 1069 27873
+ 945 27477
+ 929 28012
= 28013 930
refl 28011
law 28015
subst 28014 27873 27847 27874 28016
+ 945 930
+ 929 18697
= 28018 28019
+ 2086 8
+ 2086 1
+ 5 28022
= 28021 28023
all 28024
spec 34 9038 4169
spec 28025 1069 28026
spec 28020 11595 28027
subst 28010 28011 27848 28017 28028
refl 28006
law 28030
subst 28009 28005 27848 28029 28031
+ 27997 1
+ 17 18697
= 28033 28034
spec 25134 9038 25135
spec 28035 28000 28036
subst 28004 28006 27849 28032 28037
* 51 18834
* 17 18834
+ 28039 28040
* 51 27997
* 127 27997
+ 28042 28043
= 28044 1
+ 18834 28040
+ 27997 28043
= 28047 28033
= 28043 1
+ 69 27513
* 127 945
+ 378 28051
= 28052 1
+ 1069 27513
+ 929 28051
= 28055 930
= 28051 1
* 1069 127
spec 14603 127 14604
* 378 142
= 28060 8942
refl 27523
law 28062
subst 28061 69 1069 6611 28063
= 1 28060
spec 14613 127 14614
subst 28065 27523 27513 28066 28063
subst 28057 27523 28058 28064 28067
subst 28057 28058 11595 28059 28068
refl 28054
law 28070
subst 28056 27513 11595 28069 28071
+ 1 28051
= 28052 28073
refl 28050
law 28075
subst 28074 69 1069 6611 28076
subst 28053 28054 28000 28072 28077
* 127 25
+ 378 268
= 28079 28080
spec 26016 5 26017
spec 28081 9038 28082
subst 28049 28050 28000 28078 28083
refl 28046
law 28085
subst 28048 28040 28000 28084 28086
+ 1 28043
= 28044 28088
= 28042 1
+ 1952 27191
* 51 945
+ 17985 28092
= 28093 1
+ 5 27191
+ 17 28092
= 28096 25
spec 56 9038 4169
refl 28095
law 28099
subst 28097 27191 9038 28098 28100
+ 1 28092
= 28093 28102
refl 28091
law 28104
subst 28103 1952 5 18853 28105
subst 28094 28095 18834 28101 28106
spec 26563 9038 26569
subst 28090 28091 18834 28107 28108
refl 28041
law 28110
subst 28089 28039 18834 28109 28111
subst 28045 28046 28001 28087 28112
spec 27978 18834 27979
subst 27999 28041 28001 28113 28114
subst 27999 28001 27849 28038 28115
* 20425 13737
* 18837 18620
= 28118 26643
refl 28117
law 28120
subst 28119 13737 18834 18894 28121
* 1 18620
= 27837 28123
refl 27831
law 28125
subst 28124 183 20425 20459 28126
subst 27839 28117 27996 28122 28127
subst 27839 27996 27849 28116 28128
subst 27839 27849 27840 27995 28129
subst 27839 27840 877 27846 28130
subst 27838 27831 877 28131 28126
* 23500 1
= 28133 27712
= 1 27834
= 27834 1
* 542 313
* 28137 877
* 549 591
* 28139 23500
* 1 23500
= 28140 28141
spec 8599 313 8600
refl 28138
law 28144
subst 28142 28137 877 28143 28145
= 1 28140
* 28139 1
* 549 601
= 28148 28149
spec 9470 313 9471
spec 28150 877 28151
subst 28147 28138 27832 28152 28145
subst 28136 28138 27654 28146 28153
refl 27832
law 28155
subst 28135 27832 27654 28154 28156
refl 27655
law 28158
subst 28134 27654 27832 28157 28159
subst 27836 877 27831 28132 28160
* 18620 1
* 913 28162
* 27837 3410
= 28163 28164
* 22615 59
* 598 3222
= 28166 28167
all 28168
* 21050 59
* 2219 70
= 28170 28171
all 28172
all 28173
spec 384 183 4169
spec 28174 542 28175
spec 28169 13737 28176
spec 28165 27695 28177
subst 27830 27833 27655 28161 28178
refl 27716
law 28180
subst 27829 27716 27655 28179 28181
refl 27710
law 28183
subst 27828 27655 27716 28182 28184
subst 27715 27718 27701 27826 28185
+ 27707 1
= 27708 28187
refl 27706
law 28189
subst 28188 27653 27656 4169 28190
subst 27709 27710 27701 28186 28191
+ 27688 1
* 23501 28193
+ 27707 27804
= 28194 28195
* 27677 8
+ 27678 27810
= 28197 28198
all 28199
spec 74 878 4169
spec 28200 27696 28201
spec 28196 1 28202
subst 27704 27706 27701 28192 28203
mp 27702 27703 28204
intro 28205
mp 27694 27698 28206
intro 28207
mp 27686 4169 28208
intro 28209
gen 28210
mp 27659 27675 28211
intro 28212
dne 28213
mp 27652 4169 28214
intro 28215
gen 28216
mp 27581 27643 28217
intro 28218
dne 28219
mp 27578 4169 28220
intro 28221
gen 28222
mp 408 4169 28223
intro 28224
dne 28225
intro 28226
intro 28227
intro 28228
intro 28229
gen 28230
gen 28231
gen 28232
gen 28233
mp 431 27568 28234
intro 28235
* 751 69
= 28237 1
* 127 83
* 127 69
* 142 28240
= 28241 1
* 127 11604
* 161 163
= 1 28244
spec 19663 70 19664
refl 380
law 28247
subst 28245 380 28243 28246 28248
= 28241 1620
= 28240 1
* 17 163
= 1 28252
= 28252 1
= 28252 70
refl 11604
law 28256
subst 28255 70 2552 12202 28257
subst 28254 27511 27379 27532 28258
subst 28253 11604 27379 28259 28257
* 17 64
= 27875 1
= 27884 59
refl 3506
law 28264
subst 28263 69 1069 6611 28265
* 2552 5
spec 12537 5 12538
* 70 5
= 27892 2552
refl 28269
law 28271
subst 28270 70 2552 12202 28272
= 1 27892
spec 9060 5 12546
subst 28274 28269 28261 28275 28272
subst 28262 28269 28267 28273 28276
subst 28262 28267 3506 28268 28277
subst 28262 3506 27379 28266 28278
= 28240 268
refl 83
law 28281
subst 28280 59 64 11615 28282
subst 28251 28261 27379 28279 28283
subst 28251 27379 11604 28260 28284
refl 28239
law 28286
subst 28250 83 11604 28285 28287
subst 28242 28243 380 28249 28288
spec 26481 59 26482
subst 28238 28239 380 28289 28290
gen 28291
gen 28292
gen 28293
gen 28294
mp 385 28236 28295
intro 28296
* 17 1361
s 28298
= 13725 28299
imp 28300 89
all 28301
imp 28302 89
s 59
* 6 28304
= 28305 371
spec 28301 28304 4169
s 64
* 208 28308
* 1 1
* 1 28310
s 28311
= 28309 28312
* 6 5
s 28314
* 22276 28315
= 28316 1
+ 28310 28311
+ 28310 28318
+ 28310 28319
+ 1 28320
+ 1 28321
+ 1 28322
+ 51 28323
+ 51 28324
* 208 208
* 208 28326
s 28327
* 6 1243
s 28329
= 1 28330
= 28330 1
+ 28324 51
+ 369 370
+ 369 28334
+ 369 28335
+ 5 28336
+ 5 28337
+ 5 28338
+ 51 28339
+ 28340 51
= 28341 1
+ 28323 51
+ 51 28343
+ 28339 51
+ 51 28345
= 28346 246
= 28345 1
+ 51 28322
+ 1 28349
spec 26599 28322 26601
+ 28322 51
+ 1 28352
+ 28338 51
+ 5 28354
= 28355 8
= 28354 1
+ 51 28321
+ 1 28358
spec 26599 28321 26601
+ 28321 51
+ 1 28361
+ 28337 51
+ 5 28363
= 28364 8
= 28363 1
+ 51 28320
+ 1 28367
spec 26599 28320 26601
+ 28320 51
+ 1 28370
+ 28336 51
+ 5 28372
= 28373 8
= 28372 1
+ 51 28319
+ 28310 28376
+ 369 246
+ 51 1249
= 28378 28379
+ 1361 8
+ 5 1362
= 28381 28382
all 28383
spec 34 28310 4169
spec 28384 51 28385
spec 28380 28319 28386
+ 28319 51
+ 28310 28388
+ 28335 51
+ 369 28390
= 28391 1249
= 28390 1
+ 51 28318
+ 28310 28394
spec 28380 28318 28386
+ 28318 51
+ 28310 28397
+ 28334 51
+ 369 28399
= 28400 1249
= 28399 1
+ 51 28311
+ 28310 28403
spec 28380 28311 28386
+ 28311 51
+ 28310 28406
+ 370 51
+ 369 28408
= 28409 1249
+ 370 1
+ 1 370
= 28411 28412
spec 15 28311 4169
spec 28413 51 28414
refl 28407
law 28416
subst 28410 28406 28403 28415 28417
+ 28334 1
+ 369 28411
= 28419 28420
+ 1361 5
+ 28422 1
= 28423 28381
all 28424
spec 23 28310 4169
spec 28425 28311 28426
spec 28421 51 28427
subst 28402 28407 28404 28418 28428
subst 28402 28404 28394 28405 28429
refl 28398
law 28431
subst 28401 28397 28394 28430 28432
+ 28335 1
+ 369 28419
= 28434 28435
spec 28425 28318 28426
spec 28436 51 28437
subst 28393 28398 28395 28433 28438
subst 28393 28395 28376 28396 28439
refl 28389
law 28441
subst 28392 28388 28376 28440 28442
+ 28336 1
+ 369 28434
= 28444 28445
spec 28425 28319 28426
spec 28446 51 28447
subst 28375 28389 28377 28443 28448
subst 28375 28377 28367 28387 28449
refl 28371
law 28451
subst 28374 28370 28367 28450 28452
+ 28337 1
+ 5 28444
= 28454 28455
spec 22 28320 25176
spec 28456 51 28457
subst 28366 28371 28368 28453 28458
subst 28366 28368 28358 28369 28459
refl 28362
law 28461
subst 28365 28361 28358 28460 28462
+ 28338 1
+ 5 28454
= 28464 28465
spec 22 28321 25176
spec 28466 51 28467
subst 28357 28362 28359 28463 28468
subst 28357 28359 28349 28360 28469
refl 28353
law 28471
subst 28356 28352 28349 28470 28472
+ 28339 1
+ 5 28464
= 28474 28475
spec 22 28322 25176
spec 28476 51 28477
subst 28348 28353 28350 28473 28478
subst 28348 28350 28324 28351 28479
refl 28344
law 28481
subst 28347 28343 28324 28480 28482
+ 28340 1
+ 51 28474
= 28484 28485
spec 27086 28323 27087
spec 28486 51 28487
subst 28342 28344 28325 28483 28488
s 28324
= 1 28341
+ 28324 0
s 28492
+ 28340 0
s 28494
= 28495 208
add0 28324
law 28497
refl 28493
law 28499
subst 28496 28492 28324 28498 28500
addS 28324 0
law 28502
subst 28342 28493 28490 28501 28503
refl 28333
law 28505
subst 28491 28333 28490 28504 28506
= 28330 208
= 28329 1
+ 1 28310
+ 1 28510
+ 51 28511
* 246 28512
+ 5 369
+ 5 28514
+ 51 28515
* 18861 28516
= 28517 1
+ 1 28319
+ 28512 28519
+ 5 28335
+ 28516 28521
= 28522 1
+ 28511 28519
+ 51 28524
+ 28515 28521
+ 51 28526
= 28527 246
= 28526 1
+ 28510 28519
+ 1 28530
+ 28514 28521
+ 5 28532
= 28533 8
= 28532 1
+ 28310 28519
+ 1 28536
+ 369 28521
+ 5 28538
= 28539 8
+ 369 8
+ 5 1249
= 28541 28542
spec 28384 1 28385
spec 28543 28319 28544
refl 28537
law 28546
subst 28540 28536 28321 28545 28547
+ 28514 1
= 28549 28542
spec 22 28310 25176
spec 28550 28519 28551
subst 28535 28537 28322 28548 28552
refl 28531
law 28554
subst 28534 28530 28322 28553 28555
+ 28515 1
+ 5 28549
= 28557 28558
spec 22 28510 25176
spec 28559 28519 28560
subst 28529 28531 28323 28556 28561
refl 28525
law 28563
subst 28528 28524 28323 28562 28564
+ 28516 1
+ 51 28557
= 28566 28567
spec 27086 28511 27087
spec 28568 28519 28569
subst 28523 28525 28324 28565 28570
* 51 28512
* 1 28512
+ 28572 28573
* 51 28516
* 5 28516
+ 28575 28576
= 28577 1
+ 28512 28573
+ 28516 28576
= 28580 28566
= 28576 1
* 1 28511
+ 52 28583
* 5 28515
+ 25226 28585
= 28586 1
+ 1 28583
+ 5 28585
= 28589 8
= 28585 1
* 1 28510
+ 28310 28592
* 5 28514
+ 369 28594
= 28595 1249
* 5 8
+ 369 59
= 28597 28598
spec 73 1 25278
spec 28599 28310 28600
refl 28593
law 28602
subst 28596 28592 28318 28601 28603
spec 28599 28510 28600
subst 28591 28593 28319 28604 28605
refl 28588
law 28607
subst 28590 28583 28319 28606 28608
+ 1 28585
= 28586 28610
refl 28584
law 28612
subst 28611 52 1 25286 28613
subst 28587 28588 28519 28609 28614
spec 25293 28511 25294
subst 28582 28584 28519 28615 28616
refl 28579
law 28618
subst 28581 28573 28519 28617 28619
+ 1 28576
= 28577 28621
= 28575 1
* 51 28511
+ 1233 28624
* 51 28515
+ 1233 28626
= 28627 1
+ 51 28624
+ 51 28626
= 28630 246
= 28626 1
* 51 28510
+ 55 28633
* 51 28514
+ 1952 28635
= 28636 1
+ 1 28633
+ 5 28635
= 28639 8
= 28635 1
* 51 28310
+ 55 28642
* 51 369
+ 1952 28644
= 28645 1
+ 1 28642
+ 5 28644
= 28648 8
spec 56 28310 4169
refl 28647
law 28651
subst 28649 28642 28310 28650 28652
+ 1 28644
= 28645 28654
refl 28643
law 28656
subst 28655 55 1 17950 28657
subst 28646 28647 28510 28653 28658
spec 26567 1 26568
spec 26566 28310 28660
subst 28641 28643 28510 28659 28661
refl 28638
law 28663
subst 28640 28633 28510 28662 28664
+ 1 28635
= 28636 28666
refl 28634
law 28668
subst 28667 55 1 17950 28669
subst 28637 28638 28511 28665 28670
spec 26566 28510 28660
subst 28632 28634 28511 28671 28672
refl 28629
law 28674
subst 28631 28624 28511 28673 28675
+ 1 28626
= 28627 28677
refl 28625
law 28679
subst 28678 1233 51 27203 28680
subst 28628 28629 28512 28676 28681
spec 27210 28511 27211
subst 28623 28625 28512 28682 28683
refl 28574
law 28685
subst 28622 28572 28512 28684 28686
subst 28578 28579 28520 28620 28687
spec 18865 1 18866
spec 18864 28512 28689
subst 28518 28574 28520 28688 28690
subst 28518 28520 28324 28571 28691
* 246 28326
* 18861 1243
= 28694 18862
= 1243 1
* 246 246
* 18861 18861
= 28698 1
+ 246 28510
spec 27085 28510 27630
* 1 246
+ 27208 28702
* 51 18861
* 5 18861
+ 28704 28705
= 28706 1
+ 246 28702
+ 18861 28705
= 28709 27084
= 28705 1
+ 52 28310
+ 25226 369
+ 1 369
= 28713 28714
refl 28712
law 28716
subst 28715 52 1 25286 28717
spec 25293 1 25294
subst 28711 28712 28510 28718 28719
refl 28708
law 28721
subst 28710 28702 28510 28720 28722
+ 1 28705
= 28706 28724
= 28704 1
+ 1233 1952
= 28727 1
+ 51 55
+ 51 1952
= 28730 246
refl 28729
law 28732
subst 28731 55 1 17950 28733
+ 1 1952
= 28727 28735
refl 27209
law 28737
subst 28736 1233 51 27203 28738
subst 28728 28729 246 28734 28739
spec 27210 1 27211
subst 28726 27209 246 28740 28741
refl 28703
law 28743
subst 28725 27208 246 28742 28744
subst 28707 28708 28700 28723 28745
spec 18864 246 28689
subst 28699 28703 28700 28746 28747
subst 28699 28700 28512 28701 28748
* 246 208
* 18861 6
= 28751 18862
refl 28750
law 28753
subst 28752 208 246 18035 28754
* 1 6
= 1243 28756
refl 28326
law 28758
subst 28757 208 246 18035 28759
subst 28696 28750 28697 28755 28760
subst 28696 28697 28512 28749 28761
refl 28693
law 28763
subst 28695 28326 28512 28762 28764
* 1 1243
= 28329 28766
refl 28327
law 28768
subst 28767 208 246 18035 28769
subst 28509 28693 28513 28765 28770
subst 28509 28513 28324 28692 28771
refl 28328
law 28773
subst 28508 28327 28324 28772 28774
subst 28332 28490 28333 28507 28775
subst 28332 28333 28325 28489 28776
subst 28331 28328 28325 28777 28774
+ 51 246
+ 51 28510
* 28779 28780
+ 51 18861
+ 51 28514
* 28782 28783
= 28784 1
+ 1 28519
+ 51 28786
+ 28780 28787
+ 5 28521
+ 51 28789
+ 28783 28790
= 28791 1
+ 28510 28787
+ 51 28793
+ 28514 28790
+ 51 28795
= 28796 246
= 28795 1
+ 28310 28787
+ 1 28799
+ 369 28790
+ 5 28801
= 28802 8
= 28801 1
+ 28310 28786
+ 51 28805
+ 369 28789
+ 51 28807
= 28808 246
= 28807 1
spec 28543 28519 28544
subst 28810 28537 28322 28548 28811
refl 28806
law 28813
subst 28809 28805 28322 28812 28814
spec 28380 28786 28386
subst 28804 28806 28349 28815 28816
refl 28800
law 28818
subst 28803 28799 28349 28817 28819
spec 28550 28787 28551
subst 28798 28800 28350 28820 28821
subst 28798 28350 28324 28351 28822
refl 28794
law 28824
subst 28797 28793 28324 28823 28825
+ 28783 1
+ 51 28549
= 28827 28828
spec 27086 28510 27087
spec 28829 28787 28830
subst 28792 28794 28325 28826 28831
* 51 28780
* 246 28780
+ 28833 28834
* 51 28783
* 18861 28783
+ 28836 28837
= 28838 1
+ 28780 28834
+ 28783 28837
= 28841 28827
= 28837 1
+ 1 28318
+ 28780 28844
+ 5 28334
+ 28783 28846
= 28847 1
+ 28510 28844
+ 51 28849
+ 28514 28846
+ 51 28851
= 28852 246
= 28851 1
+ 28310 28844
+ 1 28855
+ 369 28846
+ 5 28857
= 28858 8
spec 28543 28318 28544
refl 28856
law 28861
subst 28859 28855 28519 28860 28862
spec 28550 28844 28551
subst 28854 28856 28786 28863 28864
refl 28850
law 28866
subst 28853 28849 28786 28865 28867
spec 28829 28844 28830
subst 28848 28850 28787 28868 28869
* 1 28780
+ 28833 28871
* 5 28783
+ 28836 28873
= 28874 1
+ 28780 28871
+ 28783 28873
= 28877 28827
= 28873 1
+ 52 28592
+ 25226 28594
= 28881 1
+ 1 28592
+ 5 28594
= 28884 8
refl 28883
law 28886
subst 28885 28592 28318 28601 28887
+ 1 28594
= 28881 28889
refl 28880
law 28891
subst 28890 52 1 25286 28892
subst 28882 28883 28844 28888 28893
spec 25293 28510 25294
subst 28879 28880 28844 28894 28895
refl 28876
law 28897
subst 28878 28871 28844 28896 28898
+ 1 28873
= 28874 28900
= 28836 1
+ 1233 28633
+ 1233 28635
= 28904 1
+ 51 28633
+ 51 28635
= 28907 246
refl 28906
law 28909
subst 28908 28633 28510 28662 28910
= 28904 28666
refl 28903
law 28913
subst 28912 1233 51 27203 28914
subst 28905 28906 28780 28911 28915
spec 27210 28510 27211
subst 28902 28903 28780 28916 28917
refl 28872
law 28919
subst 28901 28833 28780 28918 28920
subst 28875 28876 28845 28899 28921
spec 18864 28780 28689
subst 28843 28872 28845 28922 28923
subst 28843 28845 28787 28870 28924
refl 28840
law 28926
subst 28842 28834 28787 28925 28927
+ 1 28837
= 28838 28929
refl 28835
law 28931
subst 28930 28833 28780 28918 28932
subst 28839 28840 28788 28928 28933
* 28782 1
+ 55 18862
= 28935 28936
spec 18865 246 18866
spec 28937 28780 28938
subst 28785 28835 28788 28934 28939
subst 28785 28788 28325 28832 28940
* 208 1
s 28942
* 28779 28943
* 28782 28315
= 28945 28935
= 28315 1
+ 28510 51
+ 28514 51
= 28949 1
+ 51 28310
+ 1 28951
spec 26599 28310 26601
+ 28310 51
+ 1 28954
+ 369 51
+ 5 28956
= 28957 8
= 1249 28714
spec 15 28310 4169
spec 28959 51 28960
refl 28955
law 28962
subst 28958 28954 28951 28961 28963
spec 28550 51 28551
subst 28950 28955 28952 28964 28965
subst 28950 28952 28780 28953 28966
s 28510
= 1 28949
+ 28510 0
s 28970
+ 28514 0
s 28972
= 28973 208
add0 28510
law 28975
refl 28971
law 28977
subst 28974 28970 28510 28976 28978
addS 28510 0
law 28980
subst 28950 28971 28968 28979 28981
refl 28948
law 28983
subst 28969 28948 28968 28982 28984
= 28315 208
= 28314 1
* 246 1
* 18861 5
= 28989 1
+ 55 28310
+ 1952 369
= 28992 28714
refl 28991
law 28994
subst 28993 55 1 17950 28995
spec 18864 1 28689
subst 28990 28991 28510 28996 28997
= 28314 64
refl 28942
law 29000
subst 28999 208 246 18035 29001
subst 28987 28988 28510 28998 29002
refl 28943
law 29004
subst 28986 28942 28510 29003 29005
subst 28947 28968 28948 28985 29006
subst 28947 28948 28780 28967 29007
refl 28944
law 29009
subst 28946 28943 28780 29008 29010
* 1 28315
= 28316 29012
s 208
= 22276 1
+ 246 51
+ 18861 51
= 29017 1
+ 51 18008
+ 51 18011
= 29020 246
refl 29019
law 29022
subst 29021 18008 246 18010 29023
spec 27085 51 27630
subst 29018 29019 28779 29024 29025
s 246
= 1 29017
+ 246 0
s 29029
+ 18861 0
s 29031
= 29032 208
add0 246
law 29034
refl 29030
law 29036
subst 29033 29029 246 29035 29037
addS 246 0
law 29039
subst 29018 29030 29027 29038 29040
refl 29016
law 29042
subst 29028 29016 29027 29041 29043
= 22276 208
refl 29014
law 29046
subst 29045 208 246 18035 29047
subst 29015 29027 29016 29044 29048
subst 29015 29016 28779 29026 29049
* 29014 28943
refl 29051
law 29052
subst 29013 29014 28779 29050 29053
subst 28317 28944 28781 29011 29054
subst 28317 28781 28325 28941 29055
subst 28317 28325 28328 28778 29056
subst 28313 208 5 15776 29057
mp 28306 28307 29058
intro 29059
mp 28303 4169 29060
intro 29061
gen 29062
mp 211 15769 29063
intro 29064
dne 29065
intro 29066
gen 29067
mp 377 28297 29068
intro 29069
spec 213 1 4169
mp 207 29071 13981
intro 29072
gen 29073
mp 368 29070 29074
intro 29075
imp 346 89
all 29077
= 23889 17
imp 29079 89
all 29080
imp 29081 89
imp 29082 89
imp 646 29083
imp 29084 89
imp 29085 89
all 29086
imp 29087 89
* 208 5
spec 330 29089 4169
spec 29088 17 29090
imp 654 89
all 29092
imp 29093 89
spec 29092 1 4169
imp 23896 654
* 411 1
+ 29097 5
= 29098 542
imp 29099 89
all 29100
imp 29101 89
imp 29102 89
imp 1032 29103
imp 29104 89
imp 29105 1041
all 29106
= 339 549
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
imp 337 29112
imp 29113 89
= 549 348
imp 29115 89
all 29116
imp 29117 89
imp 29118 89
imp 337 29119
imp 29120 89
imp 29114 29121
all 29122
all 29123
spec 359 127 4169
spec 29124 17 29125
spec 29107 5 29126
spec 29096 1 29127
mp 346 29128 4169
mp 355 29095 29129
intro 29130
mp 29094 4169 29131
intro 29132
gen 29133
mp 29078 29091 29134
intro 29135
dne 29136
gen 29137
gen 29138
gen 29139
mp 366 29076 29140
intro 29141
mp 345 4169 24035
intro 29143
dne 29144
mp 337 4169 29145
mp 343 4169 4169
intro 29147
intro 29148
mp 345 4169 29149
intro 29150
dne 29151
spec 494 1 4169
= 1 24048
subst 29154 339 142 4169 24056
subst 13701 339 348 24057 29155
mp 349 29153 29156
intro 29157
mp 496 4169 29158
intro 29159
gen 29160
mp 342 29152 29161
intro 29162
dne 29163
mp 352 29146 29164
intro 29165
intro 29166
gen 29167
gen 29168
gen 29169
gen 29170
mp 360 29142 29171
intro 29172
= 319 183
imp 29174 89
all 29175
imp 29176 89
imp 29177 89
imp 317 29178
imp 29179 89
imp 29180 89
all 29181
imp 29182 89
imp 329 29183
all 29184
= 15781 0
imp 29186 89
all 29187
imp 29188 89
imp 29189 89
imp 15780 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
ind 329
+ 58 0
= 29197 0
imp 29198 89
all 29199
imp 29200 89
imp 29201 89
imp 250 29202
imp 29203 89
spec 29193 0 4169
mp 250 4169 27583
* 208 0
+ 29207 0
= 29208 0
spec 29199 0 4169
* 6 0
+ 29211 0
= 29212 1
mul0 208
law 29214
add0 29207
law 29216
subst 29213 29207 0 29215 29217
mp 29209 29210 29218
intro 29219
mp 29201 29206 29220
intro 29221
mp 29204 29205 29222
intro 29223
mp 29195 29196 29224
+ 601 5
= 29226 313
imp 29227 89
all 29228
imp 29229 89
imp 29230 89
imp 12961 29231
imp 29232 89
imp 29233 89
all 29234
imp 29235 89
mp 323 4169 4169
intro 29237
intro 29238
mp 325 4169 29239
intro 29240
dne 29241
+ 24087 5
= 29243 591
imp 29244 89
all 29245
imp 29246 89
imp 29247 89
imp 15807 29248
imp 29249 89
imp 29250 89
all 29251
imp 29252 89
= 6 313
imp 29254 89
= 22003 591
imp 29256 89
all 29257
imp 29258 89
+ 601 183
= 29260 313
imp 29261 89
all 29262
imp 29263 89
imp 29264 89
imp 29259 29265
imp 29266 89
spec 29251 6 4169
imp 27609 89
= 1273 5
imp 29270 89
all 29271
imp 29272 89
imp 29269 29273
imp 12977 29274
spec 225 6 4169
spec 29275 313 29276
mp 23241 29277 4169
mp 29255 29278 4169
mp 29259 4169 29279
+ 318 6
= 29281 183
spec 29262 1 4169
+ 598 183
= 29284 1
s 319
s 24078
= 29287 208
refl 29286
law 29289
subst 29288 319 17 4169 29290
addS 318 5
law 29292
subst 29285 29286 183 29291 29293
mp 29282 29283 29294
intro 29295
mp 29264 29280 29296
intro 29297
mp 29267 29268 29298
intro 29299
mp 29253 4169 29300
intro 29301
+ 601 0
= 29303 313
imp 29304 89
all 29305
imp 29306 89
imp 29307 89
imp 13644 29308
imp 29309 89
spec 29251 0 4169
spec 250 127 4169
mp 13644 4169 29312
* 313 208
+ 29314 0
= 29315 183
spec 29305 208 4169
+ 24495 0
= 29318 1
+ 318 313
= 24341 1
+ 64 1
+ 64 183
= 29322 29323
= 1 591
= 1 183
refl 6
law 29327
subst 29326 6 313 4169 29328
refl 313
law 29330
subst 29325 313 6 29329 29331
+ 58 6
refl 29333
law 29334
subst 29324 6 313 29332 29335
subst 29321 29281 183 29294 29336
mulS 313 1
law 29338
add0 29314
law 29340
subst 29319 29314 29320 29339 29341
subst 29319 29320 183 29337 29342
mp 29316 29317 29343
intro 29344
mp 29307 29313 29345
intro 29346
mp 29310 29311 29347
intro 29348
mp 29253 4169 29349
intro 29350
mp 29255 29302 29351
intro 29352
dne 29353
mp 29253 4169 29354
intro 29355
gen 29356
mp 322 29242 29357
intro 29358
dne 29359
intro 29360
mp 325 4169 24233
intro 29362
dne 29363
mp 317 29361 29364
mp 29236 4169 29365
intro 29366
gen 29367
mp 328 4169 29368
intro 29369
dne 29370
intro 29371
gen 29372
mp 29185 29225 29373
gen 29374
mp 331 29173 29375
intro 29376
= 8 313
imp 29378 89
all 29379
imp 29380 89
imp 29381 298
imp 259 29382
all 29383
imp 29384 302
imp 29385 89
imp 29386 89
imp 259 29387
imp 29388 89
imp 29389 89
all 29390
imp 29391 89
imp 310 29392
all 29393
imp 1479 298
imp 259 29395
all 29396
imp 29397 215
imp 29398 89
imp 29399 89
imp 259 29400
imp 29401 89
imp 29402 89
all 29403
imp 29404 89
ind 310
= 59 183
imp 29407 89
all 29408
imp 29409 89
imp 1479 29410
imp 259 29411
all 29412
imp 117 89
imp 29413 29414
imp 29415 89
imp 29416 89
imp 250 29417
imp 29418 89
spec 29403 208 4169
spec 196 0 4169
spec 13653 1 13654
spec 13652 0 29422
mp 259 29423 4169
mp 1479 29424 4169
mp 3648 29421 29425
intro 29426
dne 29427
intro 29428
intro 29429
gen 29430
mp 29413 4169 29431
mp 117 29432 23871
intro 29433
mp 29416 29206 29434
intro 29435
mp 29419 29420 29436
intro 29437
mp 29405 29406 29438
= 8 591
imp 29440 89
all 29441
imp 29442 89
imp 29443 298
imp 259 29444
all 29445
imp 665 89
imp 29446 29447
imp 29448 89
imp 29449 89
imp 259 29450
imp 29451 89
imp 29452 89
all 29453
imp 29454 89
* 5 183
= 246 29456
imp 29457 89
all 29458
imp 29459 89
* 17 313
= 59 29461
imp 29462 89
all 29463
imp 29464 89
imp 29381 29465
imp 259 29466
all 29467
= 128 29456
imp 29469 89
all 29470
imp 29471 89
imp 29472 89
imp 29468 29473
imp 29474 89
imp 29475 89
imp 29460 29476
imp 29477 89
spec 29453 28756 4169
spec 266 1 4169
spec 265 6 29480
mp 259 29481 4169
spec 250 5 4169
mp 14001 29482 29483
mp 29460 4169 29484
imp 29326 89
spec 12105 183 12107
imp 393 446
imp 259 29488
spec 29489 1 4169
mp 259 29490 4169
spec 281 17 12962
spec 224 183 24589
mp 29381 29493 4169
mp 29486 29494 4169
mp 317 29492 29495
mp 294 29491 29496
mp 298 29487 29497
mp 29465 4169 29498
intro 29499
= 64 29456
spec 29463 5 4169
= 2552 29461
subst 1205 1 183 4169 7623
* 1 313
= 318 29505
spec 66 183 4169
spec 29506 5 29507
subst 29503 183 1 29504 29508
mp 29501 29502 29509
intro 29510
mp 29465 4169 29511
intro 29512
mp 29486 29500 29513
intro 29514
dne 29515
intro 29516
intro 29517
gen 29518
mp 29468 4169 29519
= 8 29456
imp 29521 89
all 29522
imp 29523 89
spec 10332 1 10333
spec 24732 28756 29525
mp 136 29526 4169
spec 289 1 4169
spec 288 6 29528
mp 14001 29529 29483
mp 29524 29527 29530
mp 29472 29520 29531
intro 29532
mp 29475 29485 29533
intro 29534
mp 29478 29479 29535
intro 29536
intro 29537
mp 136 4169 4169
intro 29539
intro 29540
mp 303 4169 29541
intro 29542
dne 29543
mp 136 29538 29544
intro 29545
mp 301 4169 4169
intro 29547
intro 29548
mp 303 4169 29549
intro 29550
dne 29551
mp 301 29546 29552
intro 29553
mp 304 4169 4169
intro 29555
intro 29556
mp 306 4169 29557
intro 29558
dne 29559
mp 304 29554 29560
intro 29561
mp 306 4169 23207
intro 29563
dne 29564
mp 259 29562 29565
intro 29566
mp 307 29567 4169
mp 29455 4169 29568
intro 29569
gen 29570
mp 309 4169 29571
intro 29572
dne 29573
intro 29574
gen 29575
mp 29394 29439 29576
gen 29577
mp 312 29377 29578
intro 29579
+ 12120 1
= 29581 69
imp 29582 89
all 29583
imp 29584 89
= 25 12120
imp 29586 89
all 29587
imp 29588 89
= 128 26004
imp 29590 89
all 29591
imp 29592 89
+ 26004 1
= 29594 5
imp 29595 89
all 29596
imp 29597 89
imp 29598 136
imp 29593 29599
spec 24733 25226 24734
spec 29600 59 29601
= 5 25226
spec 24592 25226 24593
= 1 12120
refl 25226
law 29606
subst 29605 25226 5 20173 29607
mp 29603 29604 29608
mp 29589 29602 29609
= 29594 163
imp 29611 89
all 29612
imp 29613 89
imp 259 29614
imp 5326 29615
= 162 761
imp 29617 89
all 29618
imp 29619 89
imp 123 29620
imp 6383 29621
all 29622
= 9878 163
imp 29624 89
all 29625
imp 29626 89
imp 123 29627
imp 13696 29628
all 29629
all 29630
spec 172 5 4169
spec 29631 5 29632
spec 29623 51 29633
spec 29616 1 29634
mp 12850 29635 12872
mp 259 29636 4169
mp 29585 29610 29637
intro 29638
gen 29639
gen 29640
mp 290 29580 29641
intro 29642
+ 20444 1
= 29644 18011
imp 29645 89
all 29646
imp 29647 89
= 15321 18
imp 29649 89
all 29650
imp 29651 89
imp 29652 2503
all 29653
spec 181 5 4169
spec 29654 1 29655
spec 179 51 29656
= 184 18011
imp 29658 89
all 29659
imp 29660 89
= 29644 183
imp 29662 89
all 29663
imp 29664 89
+ 18872 1
= 29666 313
imp 29667 89
all 29668
imp 29669 89
= 29666 5
imp 29671 89
all 29672
imp 29673 89
imp 12977 29674
imp 29670 29675
+ 18874 1
= 29677 17
imp 29678 89
all 29679
imp 29680 89
= 29677 5
imp 29682 89
all 29683
imp 29684 89
imp 123 29685
imp 29681 29686
all 29687
spec 140 18011 4169
spec 29688 6 29689
spec 29676 18008 29690
= 18011 6
imp 27612 29674
spec 125 18011 4169
spec 29693 6 29694
subst 29326 6 18861 27623 29328
subst 27612 18861 6 29696 27610
mp 29692 29695 29697
mp 29665 29691 29698
= 7 18011
imp 29700 89
all 29701
imp 29702 89
imp 201 12977
imp 13709 29704
spec 21237 208 21238
spec 29705 18008 29706
mp 188 29707 4169
= 208 18008
spec 18003 18008 18004
subst 18012 18008 246 18010 18026
subst 18002 246 18008 29711 18035
mp 29709 29710 29712
mp 29703 29708 29713
mp 29661 29699 29714
mp 29648 29657 29715
intro 29716
gen 29717
gen 29718
mp 283 29643 29719
intro 29720
= 1620 378
imp 29722 89
all 29723
imp 29724 89
* 127 64
= 29726 69
spec 29723 64 4169
* 142 1069
= 29729 1
* 268 5
* 761 17
= 29732 2552
refl 29731
law 29734
subst 29733 268 17 4169 29735
= 1 29732
spec 9371 5 11652
subst 29737 29731 29726 29738 29735
subst 29730 29731 69 29736 29739
mp 29727 29728 29740
intro 29741
mp 29725 4169 29742
intro 29743
gen 29744
mp 271 4169 29745
intro 29746
dne 29747
intro 29748
gen 29749
gen 29750
gen 29751
mp 280 29721 29752
intro 29753
+ 1233 1
= 29755 69
imp 29756 89
all 29757
imp 29758 89
= 29755 5
imp 29760 89
all 29761
imp 29762 89
imp 29763 259
imp 1237 29764
spec 13653 1233 13654
spec 29765 59 29766
= 51 1233
= 51 1
imp 29769 259
spec 125 51 4169
spec 29770 1233 29771
= 1 1233
refl 1233
law 29774
subst 29773 1233 51 27203 29775
mp 29768 29772 29776
mp 1237 29767 29777
= 29755 163
imp 29779 89
all 29780
imp 29781 89
imp 259 29782
imp 523 29783
= 24783 761
imp 29785 89
all 29786
imp 29787 89
imp 123 29788
imp 389 29789
all 29790
spec 24798 5 24799
spec 29791 51 29792
spec 29784 1 29793
mp 255 29794 4169
mp 259 29795 4169
mp 29759 29778 29796
intro 29797
intro 29798
gen 29799
gen 29800
mp 267 29754 29801
intro 29802
gen 14007
mp 251 29803 29804
intro 29805
= 51 1959
imp 29807 89
all 29808
imp 29809 89
imp 29810 89
imp 1957 29811
imp 29812 89
= 51 348
imp 29814 89
all 29815
imp 29816 89
imp 29817 89
imp 337 29818
imp 29819 89
s 9161
+ 29821 1
= 29822 1976
imp 29823 89
all 29824
imp 29825 89
+ 1981 9161
= 51 29827
imp 29828 89
all 29829
imp 29830 89
imp 29831 89
imp 29826 29832
imp 29833 89
imp 29820 29834
imp 1970 29835
all 29836
all 29837
imp 29813 89
imp 29838 29839
imp 29840 89
imp 29841 89
imp 29813 29842
imp 29843 89
imp 29844 89
all 29845
imp 29846 89
spec 2003 51 4169
s 1233
= 846 29849
imp 29850 89
all 29851
imp 29852 89
* 1 29849
+ 29854 51
= 51 29855
imp 29856 89
all 29857
imp 29858 89
imp 29859 89
imp 29853 29860
imp 29861 89
* 183 51
s 29863
= 7 29864
imp 29865 89
all 29866
imp 29867 89
* 1 29864
+ 29869 5
= 51 29870
imp 29871 89
all 29872
imp 29873 89
imp 29874 89
imp 29868 29875
imp 29876 89
+ 18708 1
* 1974 51
s 29879
= 29878 29880
imp 29881 89
all 29882
imp 29883 89
* 1 29880
+ 29885 9038
= 51 29886
imp 29887 89
all 29888
imp 29889 89
imp 29890 89
imp 29884 29891
imp 29892 89
imp 29877 29893
imp 1970 29894
all 29895
all 29896
imp 29862 89
imp 29897 29898
imp 29899 89
imp 29900 89
imp 29862 29901
imp 29902 89
spec 29845 51 4169
+ 845 0
= 29905 29849
spec 29851 0 4169
= 29905 1
+ 51 51
= 1 29849
= 29849 1
= 1 29909
= 29909 1
+ 51 0
s 29914
= 29915 208
add0 51
law 29917
refl 29915
law 29919
subst 29916 29914 51 29918 29920
addS 51 0
law 29922
subst 29913 29915 845 29921 29923
refl 29909
law 29925
subst 29912 29909 845 29924 29926
= 29849 208
refl 29849
law 29929
subst 29928 1233 51 27203 29930
subst 29911 845 29909 29927 29931
subst 29910 29849 29909 29932 29930
+ 29909 0
add0 29909
law 29935
= 29905 9928
refl 29905
law 29938
subst 29937 845 29909 29927 29939
subst 29908 29934 29909 29936 29940
subst 29908 29909 29849 29933 29941
mp 29906 29907 29942
intro 29943
mp 29853 4169 29944
* 0 29849
+ 29946 51
= 51 29947
spec 29857 0 4169
= 1 29947
= 29947 1
+ 0 51
spec 3 51 4169
= 29947 18008
= 29946 1
* 0 29909
spec 49 29909 4169
= 29946 48
refl 29946
law 29959
subst 29958 29849 29909 29932 29960
subst 29955 29956 0 29957 29961
refl 29947
law 29963
subst 29954 29946 0 29962 29964
subst 29951 29952 51 29953 29965
subst 29950 29947 51 29966 29964
mp 29948 29949 29967
intro 29968
mp 29859 29945 29969
intro 29970
mp 29862 4169 29971
mp 29897 4169 23292
mp 29862 29973 29971
intro 29974
mp 29900 29972 29975
intro 29976
mp 29903 29904 29977
intro 29978
mp 29847 29848 29979
intro 29980
gen 29981
mp 2006 29806 29982
intro 29983
mp 746 4169 4169
mp 1013 4169 4169
mp 1110 4169 4169
mp 1131 4169 4169
mp 1150 4169 4169
mp 1200 4169 4169
mp 1442 4169 4169
mp 1463 4169 4169
mp 1945 4169 4169
mp 1951 4169 4169
mp 2125 4169 4169
mp 2782 4169 4169
mp 2843 4169 4169
mp 2892 29997 4169
intro 29998
mp 2895 29996 29999
intro 30000
mp 2898 29995 30001
intro 30002
mp 2901 29994 30003
intro 30004
mp 2904 29993 30005
intro 30006
mp 2907 29992 30007
intro 30008
mp 2910 29991 30009
intro 30010
mp 2913 29990 30011
intro 30012
mp 2916 29989 30013
intro 30014
mp 2919 29988 30015
intro 30016
mp 2922 29987 30017
intro 30018
mp 2925 29986 30019
intro 30020
mp 2928 29985 30021
intro 30022
mp 2931 29984 30023
intro 30024
= 184 23585
imp 30026 89
all 30027
imp 30028 89
+ 23590 17
= 949 30030
imp 30031 89
all 30032
imp 30033 89
imp 30034 89
imp 30029 30035
imp 30036 89
* 591 903
s 30038
= 7 30039
imp 30040 89
all 30041
imp 30042 89
* 1 30039
+ 30044 5
= 949 30045
imp 30046 89
all 30047
imp 30048 89
imp 30049 89
imp 30043 30050
imp 30051 89
imp 30052 123
imp 30037 30053
imp 22717 30054
all 30055
all 30056
all 30057
imp 8691 30058
all 30059
= 695 22645
imp 30061 89
all 30062
imp 30063 89
+ 22650 127
= 720 30065
imp 30066 89
all 30067
imp 30068 89
imp 30069 89
imp 30064 30070
imp 30071 89
imp 23514 136
imp 30072 30073
imp 18911 30074
= 184 26941
imp 30076 89
all 30077
imp 30078 89
* 1 26941
+ 30080 17
= 896 30081
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
imp 30079 30086
imp 30087 89
= 7 27677
imp 30089 89
all 30090
imp 30091 89
* 1 27677
+ 30093 5
= 896 30094
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 30092 30099
imp 30100 89
imp 30101 123
imp 30088 30102
imp 18921 30103
all 30104
imp 23648 123
imp 912 30106
imp 895 30107
all 30108
all 30109
spec 30059 17 4169
mp 750 30111 4169
spec 30110 127 30112
spec 30105 5 30113
spec 30075 1 30114
mp 1294 30115 4169
mp 2858 30116 4169
mp 1068 30117 4169
intro 30118
+ 22276 1
= 30120 542
imp 30121 89
all 30122
imp 30123 89
= 695 591
imp 30125 89
all 30126
imp 30127 89
* 2089 903
s 30129
= 7 30130
imp 30131 89
all 30132
imp 30133 89
* 1 30130
+ 30135 5
= 949 30136
imp 30137 89
all 30138
imp 30139 89
imp 30140 89
imp 30134 30141
imp 30142 89
imp 30143 123
imp 30037 30144
imp 30128 30145
all 30146
all 30147
all 30148
imp 30124 30149
imp 30059 30150
all 30151
* 51 896
s 30153
= 7 30154
imp 30155 89
all 30156
imp 30157 89
* 1 30154
+ 30159 5
= 903 30160
imp 30161 89
all 30162
imp 30163 89
imp 30164 89
imp 30158 30165
imp 30166 89
imp 30167 123
imp 912 30168
imp 23279 30169
all 30170
all 30171
all 30172
imp 8687 30173
ind 30059
= 695 127
imp 30176 89
all 30177
imp 30178 89
spec 196 17 4169
= 592 0
imp 30181 89
all 30182
imp 30183 89
imp 112 13648
imp 30184 30185
= 13732 17
imp 30187 89
all 30188
imp 30189 89
imp 123 13884
imp 30190 30191
all 30192
spec 140 183 4169
spec 30193 0 30194
spec 30186 17 30195
mp 23279 30196 4169
mp 6518 30197 6523
mp 30179 30180 30198
intro 30199
dne 30200
intro 30201
intro 30202
intro 30203
gen 30204
gen 30205
gen 30206
intro 30207
mp 30174 30175 30208
* 593 949
s 30210
= 7 30211
imp 30212 89
all 30213
imp 30214 89
* 1 30211
+ 30216 5
= 956 30217
imp 30218 89
all 30219
imp 30220 89
imp 30221 89
imp 30215 30222
imp 30223 89
imp 30224 89
all 30225
imp 22208 89
all 30227
imp 30228 89
= 3732 348
imp 30230 89
all 30231
imp 30232 89
imp 30233 89
imp 337 30234
imp 30235 89
imp 30236 89
all 30237
imp 30238 89
all 30239
spec 365 903 4169
spec 30240 896 30241
spec 30229 127 30242
= 127 142
imp 30244 89
spec 24732 5 29525
* 591 949
s 30247
= 695 30248
imp 30249 89
all 30250
imp 30251 89
* 1 30248
+ 30253 127
= 956 30254
imp 30255 89
all 30256
imp 30257 89
imp 30258 89
imp 30252 30259
imp 30260 89
= 13732 542
imp 30262 89
all 30263
imp 30264 89
* 593 956
s 30266
= 592 30267
imp 30268 89
all 30269
imp 30270 89
* 1 30267
+ 30272 142
= 3179 30273
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
imp 30271 30278
imp 30279 89
* 2078 956
s 30281
= 7 30282
imp 30283 89
all 30284
imp 30285 89
* 1 30282
+ 30287 5
= 3179 30288
imp 30289 89
all 30290
imp 30291 89
imp 30292 89
imp 30286 30293
imp 30294 89
imp 30295 665
imp 30280 30296
imp 30265 30297
* 2078 3179
s 30299
= 184 30300
imp 30301 89
all 30302
imp 30303 89
* 1 30300
+ 30305 17
= 3732 30306
imp 30307 89
all 30308
imp 30309 89
imp 30310 89
imp 30304 30311
imp 30312 89
* 2470 3179
s 30314
= 7 30315
imp 30316 89
all 30317
imp 30318 89
* 1 30315
+ 30320 5
= 3732 30321
imp 30322 89
all 30323
imp 30324 89
imp 30325 89
imp 30319 30326
imp 30327 89
imp 30328 123
imp 30313 30329
imp 8116 30330
all 30331
* 313 3732
s 30333
= 184 30334
imp 30335 89
all 30336
imp 30337 89
* 1 30334
+ 30339 17
= 3967 30340
imp 30341 89
all 30342
imp 30343 89
imp 30344 89
imp 30338 30345
imp 30346 89
* 3752 3732
s 30348
= 7 30349
imp 30350 89
all 30351
imp 30352 89
* 1 30349
+ 30354 5
= 3967 30355
imp 30356 89
all 30357
imp 30358 89
imp 30359 89
imp 30353 30360
imp 30361 89
imp 30362 123
imp 30347 30363
imp 10053 30364
all 30365
all 30366
= 13732 903
imp 30368 89
all 30369
imp 30370 89
= 8112 5
imp 30372 89
all 30373
imp 30374 89
imp 30375 30375
imp 21394 30376
= 8125 17
imp 30378 89
all 30379
imp 30380 89
imp 123 8129
imp 30381 30382
all 30383
spec 140 591 4169
spec 30384 591 30385
spec 30377 896 30386
mp 21390 30387 21428
+ 948 1
= 30389 903
imp 30390 89
all 30391
imp 30392 89
= 13732 948
imp 30394 89
all 30395
imp 30396 89
= 8112 18219
imp 30398 89
all 30399
imp 30400 89
+ 18219 1
= 30402 5
imp 30403 89
all 30404
imp 30405 89
imp 30406 30375
imp 30401 30407
spec 30384 2089 30385
spec 30408 896 30409
spec 117 591 4169
mp 30397 30410 30411
mp 30393 30412 4169
mp 30371 30388 30413
mp 30371 4169 30414
spec 30367 127 30415
spec 30332 17 30416
spec 30298 1 30417
imp 15422 89
imp 30419 13884
imp 5381 30420
spec 225 127 4169
spec 30421 142 30422
= 13732 6
imp 30424 89
all 30425
imp 30426 89
imp 30427 5381
spec 282 127 4169
spec 30428 142 30429
mp 597 30430 4169
mp 6201 30423 30431
mp 30245 30432 4169
mp 22721 30418 30433
mp 30261 30434 4169
mp 30224 30435 4169
mp 136 30246 30436
= 184 951
imp 30438 89
all 30439
imp 30440 89
+ 957 17
= 956 30442
imp 30443 89
all 30444
imp 30445 89
imp 30446 89
imp 30441 30447
imp 30448 89
= 30402 949
imp 30450 89
all 30451
imp 30452 89
= 184 30282
imp 30454 89
all 30455
imp 30456 89
+ 30287 17
= 3179 30458
imp 30459 89
all 30460
imp 30461 89
imp 30462 89
imp 30457 30463
imp 30464 89
* 18219 956
s 30466
= 7 30467
imp 30468 89
all 30469
imp 30470 89
* 1 30467
+ 30472 5
= 3179 30473
imp 30474 89
all 30475
imp 30476 89
imp 30477 89
imp 30471 30478
imp 30479 89
imp 30480 123
imp 30465 30481
imp 30453 30482
+ 18164 1
= 30484 956
imp 30485 89
all 30486
imp 30487 89
= 184 30315
imp 30489 89
all 30490
imp 30491 89
+ 30320 17
= 3732 30493
imp 30494 89
all 30495
imp 30496 89
imp 30497 89
imp 30492 30498
imp 30499 89
* 18164 3179
s 30501
= 7 30502
imp 30503 89
all 30504
imp 30505 89
* 1 30502
+ 30507 5
= 3732 30508
imp 30509 89
all 30510
imp 30511 89
imp 30512 89
imp 30506 30513
imp 30514 89
imp 30515 123
imp 30500 30516
imp 30488 30517
all 30518
= 1273 3179
imp 30520 89
all 30521
imp 30522 89
* 1072 3732
s 30524
= 7 30525
imp 30526 89
all 30527
imp 30528 89
* 1 30525
+ 30530 5
= 3967 30531
imp 30532 89
all 30533
imp 30534 89
imp 30535 89
imp 30529 30536
imp 30537 89
imp 30538 123
imp 30347 30539
imp 30523 30540
all 30541
all 30542
spec 30543 142 4169
spec 30519 1 30544
spec 30483 5 30545
mp 30393 30546 4169
mp 30224 30547 4169
mp 30449 30548 4169
mp 219 30437 30549
mp 132 4169 30550
intro 30551
= 695 30211
imp 30553 89
all 30554
imp 30555 89
+ 30216 127
= 956 30557
imp 30558 89
all 30559
imp 30560 89
imp 30561 89
imp 30556 30562
imp 30563 89
= 592 30282
imp 30565 89
all 30566
imp 30567 89
+ 30287 142
= 3179 30569
imp 30570 89
all 30571
imp 30572 89
imp 30573 89
imp 30568 30574
imp 30575 89
imp 30295 10043
imp 30576 30577
imp 30328 119
imp 30500 30579
all 30580
= 7 30334
imp 30582 89
all 30583
imp 30584 89
+ 30339 5
= 3967 30586
imp 30587 89
all 30588
imp 30589 89
imp 30590 89
imp 30585 30591
imp 30592 89
imp 30593 119
imp 30347 30594
all 30595
all 30596
= 4214 492
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
imp 490 30602
imp 30603 89
= 4214 647
imp 30605 89
all 30606
imp 30607 89
imp 30608 89
imp 646 30609
imp 30610 89
imp 30611 119
imp 30604 30612
all 30613
all 30614
all 30615
spec 660 949 4169
spec 30616 903 30617
spec 30597 142 30618
spec 30581 17 30619
spec 30578 1 30620
* 6 956
s 30622
= 592 30623
imp 30624 89
all 30625
imp 30626 89
* 1 30623
+ 30628 142
= 3179 30629
imp 30630 89
all 30631
imp 30632 89
imp 30633 89
imp 30627 30634
imp 30635 89
subst 30636 127 142 4169 4169
mp 30564 30621 30637
mp 30224 30638 4169
subst 1501 17 1 30639 14015
subst 294 1 17 30640 30549
mp 132 4169 30641
intro 30642
mp 30245 30552 30643
intro 30644
dne 30645
mp 132 4169 30646
intro 30647
gen 30648
mp 30226 30243 30649
intro 30650
dne 30651
intro 30652
intro 30653
intro 30654
gen 30655
gen 30656
gen 30657
intro 30658
intro 30659
gen 30660
mp 30152 30209 30661
mp 30060 30119 30662
intro 30663
intro 30664
intro 30665
intro 30666
intro 30667
gen 30668
gen 30669
gen 30670
gen 30671
gen 30672
gen 30673
gen 30674
mp 2892 30025 30675
intro 30676
imp 1777 89
imp 786 30678
imp 1120 30679
all 30680
imp 30681 89
imp 1769 30682
imp 30683 89
imp 30684 89
imp 1861 30685
imp 30686 89
imp 398 136
imp 1120 30688
imp 30687 30689
imp 3161 89
imp 453 30691
imp 1120 30692
all 30693
imp 30694 89
imp 8823 30695
imp 30696 89
imp 30697 89
imp 1221 30698
imp 30699 89
imp 1777 123
imp 1120 30701
imp 30700 30702
all 30703
spec 2801 127 4169
spec 30704 5 30705
spec 30690 1 30706
mp 2816 30707 4169
mp 1120 30708 4169
imp 2806 3629
spec 1157 17 16577
spec 30710 127 30711
mp 446 30712 4169
= 69 127
spec 1771 5 4169
= 800 394
imp 30716 89
imp 786 30717
imp 30718 89
imp 30719 89
all 30720
imp 30721 89
imp 523 30722
imp 30723 89
imp 799 30724
imp 30725 89
imp 30726 2803
imp 1769 30727
imp 760 18040
imp 30729 89
imp 30730 89
all 30731
imp 30732 89
imp 389 30733
imp 30734 89
imp 8669 30735
imp 30736 89
imp 30737 1151
imp 3332 30738
all 30739
spec 843 5 4169
spec 30740 127 30741
spec 30728 17 30742
mp 2806 30743 4169
mp 2836 30744 4169
subst 8660 1069 127 30745 6611
mp 30714 30715 30746
intro 30747
mp 1773 30713 30748
mp 527 30709 30749
intro 30750
mp 2819 4169 4169
intro 30752
intro 30753
mp 2821 4169 30754
intro 30755
dne 30756
mp 2819 30751 30757
intro 30758
mp 2821 4169 14185
intro 30760
dne 30761
mp 446 30759 30762
intro 30763
mp 2822 4169 4169
intro 30765
intro 30766
mp 2824 4169 30767
intro 30768
dne 30769
mp 2822 30764 30770
intro 30771
mp 1120 4169 4169
intro 30773
intro 30774
mp 2824 4169 30775
intro 30776
dne 30777
mp 1120 30772 30778
intro 30779
mp 2825 30780 4169
intro 30781
mp 2810 4169 4169
intro 30783
intro 30784
mp 2812 4169 30785
intro 30786
dne 30787
mp 2810 30782 30788
intro 30789
mp 2812 4169 9114
intro 30791
dne 30792
mp 2806 30790 30793
intro 30794
mp 2813 4169 4169
intro 30796
intro 30797
mp 2815 4169 30798
intro 30799
dne 30800
mp 2813 30795 30801
intro 30802
mp 1221 4169 4169
intro 30804
intro 30805
mp 2815 4169 30806
intro 30807
dne 30808
mp 1221 30803 30809
intro 30810
mp 2816 30811 4169
intro 30812
intro 30813
intro 30814
gen 30815
gen 30816
gen 30817
gen 30818
mp 2843 30677 30819
intro 30820
spec 1162 1 4169
spec 1161 5 30822
spec 2789 1 4169
mp 1120 30824 4169
mp 409 30825 4169
mp 446 30826 4169
intro 30827
mp 1349 30823 30828
intro 30829
mp 2790 4169 4169
intro 30831
intro 30832
mp 2792 4169 30833
intro 30834
dne 30835
mp 2790 30830 30836
intro 30837
mp 2792 4169 8906
intro 30839
dne 30840
mp 2786 30838 30841
intro 30842
mp 2793 4169 4169
intro 30844
intro 30845
mp 2795 4169 30846
intro 30847
dne 30848
mp 2793 30843 30849
intro 30850
mp 2795 4169 30806
intro 30852
dne 30853
mp 1221 30851 30854
intro 30855
mp 2796 30856 4169
intro 30857
intro 30858
intro 30859
gen 30860
gen 30861
gen 30862
mp 2802 30821 30863
intro 30864
mp 2782 30865 17320
intro 30866
mp 2668 30867 17376
intro 30868
mp 2663 30869 17433
intro 30870
mp 2632 30871 17509
intro 30872
mp 2625 30873 18983
intro 30874
mp 2620 30875 18992
intro 30876
mp 2583 30877 19149
intro 30878
mp 2517 30879 19629
intro 30880
mp 2420 30881 20032
intro 30882
mp 2364 30883 20726
intro 30884
mp 2287 30885 21039
intro 30886
mp 2257 30887 21491
intro 30888
mp 2171 30889 21620
intro 30890
mp 2125 30891 21747
intro 30892
mp 2120 30893 22581
intro 30894
mp 2046 30895 22748
intro 30896
mp 2006 30897 29982
intro 30898
mp 523 13997 4169
mp 6513 30900 14016
intro 30901
mp 1760 8914 30902
= 8921 235
imp 30904 10008
= 9318 236
imp 30906 12694
all 30907
spec 244 17 4169
spec 30908 5 30909
spec 30905 1 30910
= 268 70
= 9149 1
= 751 1
subst 30914 163 9038 9085 4169
subst 8946 378 929 8945 9028
subst 30913 378 9038 30915 30916
subst 30912 127 208 4169 30917
mp 237 30911 30918
mp 37 4169 30919
intro 30920
gen 30921
mp 8913 30903 30922
intro 30923
dne 30924
intro 30925
intro 30926
gen 30927
gen 30928
gen 30929
mp 1951 30899 30930
intro 30931
= 13732 24980
imp 30933 89
all 30934
imp 30935 89
* 1 24980
+ 30937 394
= 720 30938
imp 30939 89
all 30940
imp 30941 89
imp 30942 89
imp 30936 30943
imp 30944 89
imp 30945 89
imp 453 30946
imp 30947 89
imp 30948 89
all 30949
imp 30950 89
imp 2602 30951
imp 2021 30952
all 30953
imp 393 30954
all 30955
= 592 24643
imp 30957 89
all 30958
imp 30959 89
* 1 24643
+ 30961 142
= 549 30962
imp 30963 89
all 30964
imp 30965 89
imp 30966 89
imp 30960 30967
imp 30968 89
imp 30969 89
imp 760 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
imp 1154 30975
imp 23514 30976
spec 30955 17 4169
mp 5326 30978 6004
spec 30977 1 30979
mp 1068 30980 4169
mp 944 30981 4169
intro 30982
* 1974 720
s 30984
= 7 30985
imp 30986 89
all 30987
imp 30988 89
* 1 30985
+ 30990 5
= 896 30991
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
imp 30989 30996
imp 30997 89
imp 317 30946
imp 30999 89
imp 31000 89
all 31001
imp 31002 89
imp 2602 31003
imp 30998 31004
all 31005
imp 786 31006
imp 30955 31007
all 31008
* 51 549
s 31010
= 7 31011
imp 31012 89
all 31013
imp 31014 89
* 1 31011
+ 31016 5
= 720 31017
imp 31018 89
all 31019
imp 31020 89
imp 31021 89
imp 31015 31022
imp 31023 89
imp 3652 30970
imp 31025 89
imp 31026 89
all 31027
imp 31028 89
imp 1154 31029
imp 31024 31030
all 31031
imp 6518 31032
ind 30955
= 268 51
imp 31035 89
all 31036
imp 31037 89
spec 1475 17 4169
mp 1867 31039 4169
= 846 31011
imp 31041 89
all 31042
imp 31043 89
+ 31016 51
= 720 31045
imp 31046 89
all 31047
imp 31048 89
imp 31049 89
imp 31044 31050
imp 31051 89
* 51 720
s 31053
= 184 31054
imp 31055 89
all 31056
imp 31057 89
* 1 31054
+ 31059 17
= 896 31060
imp 31061 89
all 31062
imp 31063 89
imp 31064 89
imp 31058 31065
imp 31066 89
= 7 31054
imp 31068 89
all 31069
imp 31070 89
+ 31059 5
= 896 31072
imp 31073 89
all 31074
imp 31075 89
imp 31076 89
imp 31071 31077
imp 31078 89
imp 31079 119
imp 31067 31080
= 184 30154
imp 31082 89
all 31083
imp 31084 89
+ 30159 17
= 903 31086
imp 31087 89
all 31088
imp 31089 89
imp 31090 89
imp 31085 31091
imp 31092 89
imp 30167 119
imp 31093 31094
all 31095
imp 23598 119
imp 30037 31097
all 31098
all 31099
= 956 492
imp 31101 89
all 31102
imp 31103 89
imp 31104 89
imp 490 31105
imp 31106 89
= 956 647
imp 31108 89
all 31109
imp 31110 89
imp 31111 89
imp 646 31112
imp 31113 89
imp 31114 119
imp 31107 31115
all 31116
all 31117
all 31118
spec 660 549 4169
spec 31119 542 31120
spec 31100 0 31121
spec 31096 1 31122
spec 31081 51 31123
mp 31024 31124 4169
mp 31052 31125 4169
subst 2602 1 51 31126 4169
mp 31038 31040 31127
intro 31128
dne 31129
intro 31130
intro 31131
gen 31132
intro 31133
mp 31033 31034 31134
imp 23130 89
all 31136
imp 22145 89
all 31138
imp 31139 89
= 956 348
imp 31141 89
all 31142
imp 31143 89
imp 31144 89
imp 337 31145
imp 31146 89
imp 31147 89
all 31148
imp 31149 89
all 31150
spec 365 720 4169
spec 31151 549 31152
spec 31140 5 31153
= 8112 23619
imp 31155 89
all 31156
imp 31157 89
+ 23624 542
= 896 31159
imp 31160 89
all 31161
imp 31162 89
imp 31163 89
imp 31158 31164
imp 31165 89
imp 31166 89
imp 12961 31167
imp 31168 89
imp 31169 89
all 31170
imp 31171 89
imp 22629 89
all 31173
imp 22122 89
all 31175
imp 31176 89
= 949 348
imp 31178 89
all 31179
imp 31180 89
imp 31181 89
imp 337 31182
imp 31183 89
imp 31184 89
all 31185
imp 31186 89
all 31187
spec 365 549 4169
spec 31188 542 31189
spec 31177 17 31190
* 6 896
s 31192
= 8125 31193
imp 31194 89
all 31195
imp 31196 89
* 1 31193
+ 31198 549
= 903 31199
imp 31200 89
all 31201
imp 31202 89
imp 31203 89
imp 31197 31204
imp 31205 89
imp 31206 89
imp 15807 31207
imp 31208 89
imp 31209 89
all 31210
imp 31211 89
imp 760 31207
imp 31213 89
imp 31214 89
all 31215
= 184 30039
imp 31217 89
all 31218
imp 31219 89
+ 30044 17
= 949 31221
imp 31222 89
all 31223
imp 31224 89
imp 31225 89
imp 31220 31226
imp 31227 89
= 22335 23795
imp 31229 89
all 31230
imp 31231 89
+ 23800 720
= 949 31233
imp 31234 89
all 31235
imp 31236 89
imp 31237 89
imp 31232 31238
imp 31239 89
imp 31240 89
imp 8691 31241
imp 31242 89
imp 31243 89
all 31244
imp 31245 89
imp 3450 31246
imp 30224 31247
= 143 549
imp 31249 89
all 31250
imp 31251 89
= 143 591
imp 31253 89
all 31254
imp 31255 89
= 2518 593
imp 31257 89
all 31258
imp 31259 89
imp 13884 5381
imp 31260 31261
spec 24760 313 24761
spec 31262 542 31263
spec 117 127 4169
mp 31256 31264 31265
mp 10032 31266 4169
mp 31252 4169 31267
spec 31248 5 31268
mp 31228 31269 4169
= 2719 1069
imp 31271 89
all 31272
imp 31273 89
imp 2763 6584
imp 31274 31275
imp 31275 31274
imp 31277 89
imp 31276 31278
imp 3415 3450
imp 3519 31280
imp 31280 3519
imp 31282 89
imp 31281 31283
imp 31284 89
imp 3147 31285
imp 10590 3226
imp 9565 31287
imp 31287 9565
imp 31289 89
imp 31288 31290
imp 31291 89
imp 3702 31292
all 31293
spec 1877 394 4169
spec 31294 1 31295
spec 31286 5 31296
mp 16478 31297 4169
mp 31276 4169 4169
intro 31299
intro 31300
mp 31279 31298 31301
intro 31302
dne 31303
= 1 1069
= 695 30130
imp 31306 89
all 31307
imp 31308 89
+ 30135 127
= 949 31310
imp 31311 89
all 31312
imp 31313 89
imp 31314 89
imp 31309 31315
imp 31316 89
= 1071 30130
imp 31318 89
all 31319
imp 31320 89
+ 30135 1069
= 949 31322
imp 31323 89
all 31324
imp 31325 89
imp 31326 89
imp 31321 31327
imp 31328 89
s 929
+ 31330 1
= 31331 951
imp 31332 89
all 31333
imp 31334 89
+ 957 929
= 956 31336
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 31335 31341
imp 31342 89
= 7 951
imp 31344 89
all 31345
imp 31346 89
+ 957 5
= 956 31348
imp 31349 89
all 31350
imp 31351 89
imp 31352 89
imp 31347 31353
imp 31354 89
= 1069 1
imp 31355 31356
imp 31343 31357
= 184 30467
imp 31359 89
all 31360
imp 31361 89
+ 30472 17
= 3179 31363
imp 31364 89
all 31365
imp 31366 89
imp 31367 89
imp 31362 31368
imp 31369 89
imp 30480 119
imp 31370 31371
all 31372
* 313 3179
s 31374
= 184 31375
imp 31376 89
all 31377
imp 31378 89
* 1 31375
+ 31380 17
= 3732 31381
imp 31382 89
all 31383
imp 31384 89
imp 31385 89
imp 31379 31386
imp 31387 89
= 7 31375
imp 31389 89
all 31390
imp 31391 89
+ 31380 5
= 3732 31393
imp 31394 89
all 31395
imp 31396 89
imp 31397 89
imp 31392 31398
imp 31399 89
imp 31400 119
imp 31388 31401
all 31402
all 31403
= 3967 492
imp 31405 89
all 31406
imp 31407 89
imp 31408 89
imp 490 31409
imp 31410 89
= 3967 647
imp 31412 89
all 31413
imp 31414 89
imp 31415 89
imp 646 31416
imp 31417 89
imp 31418 119
imp 31411 31419
all 31420
all 31421
all 31422
spec 660 903 4169
spec 31423 896 31424
spec 31404 313 31425
spec 31373 64 31426
spec 31358 17 31427
= 13732 720
imp 31429 89
all 31430
imp 31431 89
* 593 896
s 31433
= 7 31434
imp 31435 89
all 31436
imp 31437 89
* 1 31434
+ 31439 5
= 903 31440
imp 31441 89
all 31442
imp 31443 89
imp 31444 89
imp 31438 31445
imp 31446 89
= 29878 951
imp 31448 89
all 31449
imp 31450 89
+ 957 9038
= 956 31452
imp 31453 89
all 31454
imp 31455 89
imp 31456 89
imp 31451 31457
imp 31458 89
imp 31447 31459
imp 30564 31460
imp 31432 31461
= 8112 896
imp 31463 89
all 31464
imp 31465 89
* 2078 903
s 31467
= 7 31468
imp 31469 89
all 31470
imp 31471 89
* 1 31468
+ 31473 5
= 949 31474
imp 31475 89
all 31476
imp 31477 89
imp 31478 89
imp 31472 31479
imp 31480 89
= 1071 30467
imp 31482 89
all 31483
imp 31484 89
+ 30472 1069
= 3179 31486
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
imp 31485 31491
imp 31492 89
imp 31481 31493
imp 30465 31494
imp 31466 31495
all 31496
= 695 903
imp 31498 89
all 31499
imp 31500 89
* 313 949
s 31502
= 7 31503
imp 31504 89
all 31505
imp 31506 89
* 1 31503
+ 31508 5
= 956 31509
imp 31510 89
all 31511
imp 31512 89
imp 31513 89
imp 31507 31514
imp 31515 89
* 1072 3179
s 31517
= 1071 31518
imp 31519 89
all 31520
imp 31521 89
* 1 31518
+ 31523 1069
= 3732 31524
imp 31525 89
all 31526
imp 31527 89
imp 31528 89
imp 31522 31529
imp 31530 89
imp 31516 31531
imp 31388 31532
imp 31501 31533
all 31534
all 31535
spec 31536 127 4169
spec 31497 5 31537
spec 31462 1 31538
mp 10032 31539 4169
mp 31228 31540 4169
mp 22629 31541 4169
mp 31329 31428 31542
mp 31317 31543 4169
refl 64
law 31545
subst 31305 64 17 31544 31546
subst 3450 17 64 31547 4169
mp 31274 31304 31548
mp 2763 31549 4169
mp 6584 31270 31550
imp 26821 31241
imp 31552 89
imp 31553 89
all 31554
imp 31555 89
spec 31554 1 4169
imp 5462 201
imp 713 31558
spec 12980 142 12981
spec 31559 591 31560
mp 760 31561 4169
spec 117 142 4169
mp 31260 31562 31563
mp 15807 4169 31564
mp 31206 31565 4169
intro 31566
mp 31209 31557 31567
intro 31568
intro 31569
mp 31206 4169 4169
intro 31571
intro 31572
mp 31213 4169 31573
intro 31574
dne 31575
mp 31206 31570 31576
intro 31577
mp 31213 4169 10126
intro 31579
dne 31580
mp 760 31578 31581
intro 31582
mp 31214 31583 4169
mp 31556 4169 31584
intro 31585
gen 31586
mp 31216 31551 31587
intro 31588
dne 31589
mp 31212 4169 31590
intro 31591
= 592 591
imp 31593 89
all 31594
imp 31595 89
= 8112 22616
imp 31597 89
all 31598
imp 31599 89
+ 22621 542
= 896 31601
imp 31602 89
all 31603
imp 31604 89
imp 31605 89
imp 31600 31606
imp 31607 89
imp 31608 89
imp 31596 31609
imp 31610 89
spec 31210 127 4169
spec 107 313 4169
mp 31596 4169 31613
imp 2762 13701
imp 13701 2762
imp 31616 89
imp 31615 31617
imp 3450 24086
imp 24086 3450
imp 31620 89
imp 31619 31621
imp 31622 89
imp 1211 31623
imp 3147 31624
spec 1885 394 4169
spec 31625 1 31626
mp 16478 31627 4169
imp 31447 1211
imp 31432 31629
imp 22145 1211
imp 2466 31631
all 31632
spec 31633 127 4169
spec 31630 1 31634
mp 10032 31635 4169
mp 22629 31636 4169
mp 1211 31628 31637
mp 31615 4169 4169
intro 31639
intro 31640
mp 31618 31638 31641
intro 31642
dne 31643
mp 2762 31644 4169
subst 7685 394 1 31645 23810
subst 31447 1 394 31646 4169
mp 31608 31614 31647
intro 31648
mp 31611 31612 31649
intro 31650
mp 31212 4169 31651
intro 31652
mp 2763 31592 31653
intro 31654
dne 31655
mp 31212 4169 31656
intro 31657
gen 31658
mp 31174 31191 31659
intro 31660
dne 31661
mp 31172 4169 31662
intro 31663
gen 31664
mp 31137 31154 31665
intro 31666
dne 31667
intro 31668
intro 31669
gen 31670
intro 31671
intro 31672
gen 31673
mp 31009 31135 31674
mp 30956 30983 31675
intro 31676
intro 31677
intro 31678
intro 31679
intro 31680
intro 31681
gen 31682
gen 31683
gen 31684
gen 31685
gen 31686
gen 31687
gen 31688
mp 1945 30932 31689
intro 31690
mp 1208 4169 4169
intro 31692
intro 31693
mp 1210 4169 31694
intro 31695
dne 31696
spec 1207 5 31697
mp 944 31698 4169
= 51 5
imp 29769 89
imp 1120 31701
spec 204 51 4169
spec 31702 5 31703
mp 1404 4169 30806
intro 31705
dne 31706
mp 1221 31704 31707
subst 1399 5 51 4169 8156
mp 31700 31708 31709
intro 31710
mp 1202 31699 31711
intro 31712
mp 1879 4169 31713
mp 1808 31714 12252
intro 31715
intro 31716
intro 31717
gen 31718
gen 31719
mp 1886 31691 31720
intro 31721
intro 12055
intro 31723
mp 1870 4169 31724
subst 20167 59 64 11615 20176
= 1620 69
imp 31727 89
all 31728
imp 31729 89
imp 3332 31730
spec 8721 1 8722
spec 31731 5 31732
mp 1868 4169 4169
mp 1154 31733 31734
subst 2602 64 59 31726 31735
mp 276 4169 31736
intro 31737
= 1620 163
imp 31739 89
all 31740
imp 31741 89
imp 1645 31742
spec 8721 5 8722
spec 31743 1 31744
mp 272 31745 4169
mp 276 4169 31746
intro 31747
mp 1868 31738 31748
intro 31749
dne 31750
intro 31751
mp 1871 31725 31752
intro 31753
intro 31754
gen 31755
gen 31756
gen 31757
mp 1878 31722 31758
intro 31759
mp 1857 31760 12117
intro 31761
mp 1845 31762 12225
intro 31763
mp 1829 31764 12247
intro 31765
mp 1810 31766 12254
intro 31767
mp 1807 31768 12506
intro 31769
mp 1765 31770 19709
intro 31771
mp 1759 31772 12582
intro 31773
mp 1750 31774 12875
intro 31775
mp 1748 31776 13140
intro 31777
mp 1741 31778 13293
intro 31779
mp 1712 31780 13460
intro 31781
mp 1700 31782 13532
intro 31783
mp 1694 31784 13633
intro 31785
mp 1687 31786 13994
intro 31787
mp 1677 31788 14367
intro 31789
mp 1654 31790 14422
intro 31791
mp 1651 31792 14699
intro 31793
mp 1641 31794 14729
intro 31795
mp 1618 31796 15188
intro 31797
mp 1585 31798 15263
intro 31799
mp 1573 31800 15295
intro 31801
mp 1568 31802 15642
intro 31803
mp 1559 31804 15681
intro 31805
mp 1537 31806 15745
intro 31807
mp 1519 31808 15765
intro 31809
mp 1500 31810 15869
intro 31811
mp 1491 31812 15882
intro 31813
mp 1481 31814 15889
intro 31815
spec 31702 1 31703
mp 1210 4169 30775
intro 31818
dne 31819
mp 1120 31817 31820
subst 1205 1 51 4169 7623
mp 29769 31821 31822
intro 31823
spec 1472 1 4169
mp 1471 31825 4169
mp 1203 31824 31826
intro 31827
intro 31828
gen 31829
mp 1476 31816 31830
intro 31831
spec 1466 1 4169
spec 1465 51 31833
mp 1471 31834 4169
mp 97 31835 12230
intro 31836
gen 31837
mp 1473 31832 31838
intro 31839
mp 1467 31840 10311
intro 31841
spec 1453 1 4169
mp 1450 4169 4169
intro 31844
intro 31845
mp 1452 31843 31846
intro 31847
dne 31848
imp 2786 3342
spec 1157 5 16577
spec 31850 17 31851
mp 298 31852 4169
mp 2786 31853 4169
mp 446 30826 31854
intro 31855
intro 31856
intro 31857
gen 31858
mp 1445 30773 31859
intro 31860
mp 1448 31849 31861
intro 31862
mp 1417 4169 4169
intro 31864
intro 31865
mp 1456 4169 31866
intro 31867
dne 31868
mp 1417 31863 31869
intro 31870
mp 1456 4169 15653
intro 31872
dne 31873
mp 298 31871 31874
intro 31875
mp 1457 4169 4169
intro 31877
intro 31878
mp 1459 4169 31879
intro 31880
dne 31881
mp 1457 31876 31882
intro 31883
mp 1459 4169 30775
intro 31885
dne 31886
mp 1120 31884 31887
intro 31888
mp 1460 31889 4169
intro 31890
gen 31891
gen 31892
mp 1463 31842 31893
intro 31894
mp 1120 4169 31820
spec 1225 1 4169
spec 1224 5 31897
mp 298 31898 4169
mp 1120 31899 4169
mp 409 31900 4169
mp 1405 31901 4169
intro 31902
intro 31903
intro 31904
gen 31905
mp 1445 31896 31906
intro 31907
intro 31908
mp 1449 4169 31909
spec 1359 1 4169
mp 1120 31911 4169
mp 1212 31912 4169
spec 1429 1 4169
mp 1120 31914 4169
mp 409 31915 4169
mp 298 31916 4169
intro 31917
mp 409 4169 4169
intro 31919
intro 31920
mp 1350 4169 31921
intro 31922
dne 31923
mp 409 31918 31924
intro 31925
mp 1350 4169 30775
intro 31927
dne 31928
mp 1120 31926 31929
intro 31930
mp 1351 4169 4169
intro 31932
intro 31933
mp 1353 4169 31934
intro 31935
dne 31936
mp 1351 31931 31937
intro 31938
mp 1353 4169 15653
intro 31940
dne 31941
mp 298 31939 31942
intro 31943
mp 1354 31944 4169
mp 89 4169 31945
intro 31946
gen 31947
mp 1356 31913 31948
intro 31949
dne 31950
intro 31951
dne 31952
intro 31953
mp 1445 4169 4169
intro 31955
intro 31956
mp 1447 4169 31957
intro 31958
dne 31959
mp 1445 31954 31960
intro 31961
mp 1447 4169 30775
intro 31963
dne 31964
mp 1120 31962 31965
intro 31966
mp 1448 31967 4169
intro 31968
mp 1450 31910 31969
intro 31970
gen 31971
mp 1454 31895 31972
intro 31973
mp 1427 4169 12250
spec 1224 17 31897
mp 446 31976 4169
mp 1120 31977 4169
mp 453 31978 4169
= 695 1361
imp 31980 89
all 31981
imp 31982 89
= 592 369
imp 31984 89
all 31985
imp 31986 89
imp 409 2807
imp 1120 31988
all 31989
imp 12031 89
imp 31990 31991
imp 31987 31992
imp 1120 31993
imp 2598 31994
spec 1422 17 4169
spec 31995 5 31996
mp 1861 31997 4169
mp 1221 31998 4169
mp 31983 31999 4169
mp 2790 32000 4169
mp 1867 31979 32001
intro 32002
intro 32003
intro 32004
gen 32005
mp 1430 31975 32006
intro 32007
mp 1433 30804 32008
intro 32009
intro 32010
intro 32011
intro 32012
intro 32013
gen 32014
gen 32015
mp 1442 31974 32016
intro 32017
= 246 845
imp 32019 89
all 32020
imp 32021 89
imp 1120 259
imp 32022 32023
spec 13653 845 13654
spec 32024 1 32025
spec 117 51 4169
mp 32022 32026 32027
mp 1120 32028 4169
mp 259 15768 32029
imp 219 2787
imp 1120 32031
all 32032
= 592 1243
imp 32034 89
all 32035
imp 32036 89
imp 219 2807
imp 1120 32038
all 32039
imp 32040 31991
imp 32037 32041
imp 2598 32042
spec 1409 17 4169
spec 32043 1 32044
mp 1861 32045 4169
subst 31987 5 208 4169 4169
mp 1374 32046 32047
imp 786 2807
imp 1120 32049
spec 32050 1 4169
mp 1120 32051 4169
subst 1501 17 6 4169 14015
spec 190 1 4169
spec 189 5 32054
mp 219 32055 4169
subst 201 6 17 32053 32056
mp 453 32052 32057
intro 32058
intro 32059
gen 32060
mp 32033 32048 32061
mp 1867 4169 32062
intro 32063
gen 32064
mp 211 32030 32065
intro 32066
dne 32067
intro 32068
intro 32069
intro 32070
intro 32071
gen 32072
gen 32073
mp 1423 32018 32074
intro 32075
= 1249 142
imp 32077 89
all 32078
imp 32079 89
imp 32037 89
imp 32080 32081
imp 32082 89
imp 32083 123
all 32084
imp 32085 1170
imp 1120 32086
all 32087
imp 32088 89
imp 1221 32089
imp 32090 89
imp 1405 32091
imp 32091 1405
imp 32093 89
imp 32092 32094
spec 1394 5 4169
mp 32093 4169 4169
intro 32097
intro 32098
mp 32095 32096 32099
intro 32100
dne 32101
imp 294 2787
imp 1120 32103
spec 32104 1 4169
mp 1120 32105 4169
imp 12977 89
imp 32107 294
spec 1162 5 4169
spec 32108 1 32109
imp 32083 89
all 32111
spec 1289 17 4169
= 592 142
imp 32114 89
all 32115
imp 32116 89
spec 196 127 4169
* 313 313
+ 32119 1
= 32120 142
imp 32121 89
all 32122
imp 32123 89
= 592 32119
imp 32125 89
all 32126
imp 32127 89
* 591 591
= 13732 32129
imp 32130 89
all 32131
imp 32132 89
+ 32129 1
= 32134 5
imp 32135 89
all 32136
imp 32137 89
imp 32138 13884
imp 32133 32139
= 8112 17
imp 32141 89
all 32142
imp 32143 89
imp 123 30375
imp 32144 32145
all 32146
* 183 183
spec 140 313 4169
spec 32147 32148 32149
spec 32140 127 32150
mp 32128 32151 4169
= 32120 369
imp 32153 89
all 32154
imp 32155 89
= 32134 1361
imp 32157 89
all 32158
imp 32159 89
= 1362 5
imp 32161 89
all 32162
imp 32163 89
imp 32164 32138
imp 32160 32165
* 593 593
+ 32167 1
= 32168 17
imp 32169 89
all 32170
imp 32171 89
= 32168 5
imp 32173 89
all 32174
imp 32175 89
imp 123 32176
imp 32172 32177
all 32178
spec 140 32148 4169
spec 32179 28310 32180
spec 32166 127 32181
= 32134 69
imp 32183 89
all 32184
imp 32185 89
imp 13648 32186
imp 21234 32187
= 13732 127
imp 32189 89
all 32190
imp 32191 89
= 24382 163
imp 32193 89
all 32194
imp 32195 89
imp 123 32196
imp 32192 32197
all 32198
= 8112 127
imp 32200 89
all 32201
imp 32202 89
= 18923 163
imp 32204 89
all 32205
imp 32206 89
imp 123 32207
imp 32203 32208
all 32209
all 32210
spec 172 183 4169
spec 32211 1 32212
spec 32199 183 32213
spec 32188 1 32214
imp 136 13648
imp 1294 32216
spec 30193 5 30194
spec 32217 1 32218
mp 12973 32219 4169
= 1249 394
imp 32221 89
all 32222
imp 32223 89
= 13732 1243
imp 32225 89
all 32226
imp 32227 89
imp 32228 89
imp 32224 32229
imp 32230 89
imp 32231 136
spec 32232 1 4169
mp 32083 32233 4169
mp 123 32220 32234
mp 12977 32215 32235
mp 12977 32236 32235
mp 32156 32182 32237
mp 32080 4169 4169
intro 32239
intro 32240
mp 32082 4169 32241
intro 32242
dne 32243
mp 32080 32238 32244
mp 32124 32152 32245
mp 32117 32118 32246
mp 89 4169 32247
intro 32248
gen 32249
mp 32112 32113 32250
intro 32251
dne 32252
intro 32253
mp 1160 32110 32254
mp 219 32106 32255
mp 446 32256 4169
intro 32257
intro 32258
intro 32259
gen 32260
mp 32088 30804 32261
intro 32262
mp 32091 32102 32263
intro 32264
intro 32265
intro 32266
gen 32267
gen 32268
mp 1410 32076 32269
intro 32270
imp 1377 89
all 32272
spec 1289 5 4169
imp 12977 1212
imp 1861 32275
imp 1154 32276
spec 1225 5 4169
spec 32277 17 32278
mp 2786 32279 4169
mp 1221 32280 4169
spec 29705 17 29706
spec 24722 1 24723
imp 32083 136
spec 32284 1 4169
mp 1377 32285 4169
mp 123 32283 32286
mp 188 32282 32287
imp 32083 786
spec 1319 17 4169
mp 1861 32290 17581
spec 32289 1 32291
mp 1377 32292 4169
mp 453 32288 32293
mp 2029 32281 32294
mp 1867 32295 4169
mp 89 4169 32296
intro 32297
gen 32298
mp 32273 32274 32299
intro 32300
dne 32301
intro 32302
intro 32303
intro 32304
gen 32305
mp 1386 31896 32306
intro 32307
intro 32308
mp 1390 4169 32309
imp 32231 123
all 32311
imp 32312 2787
imp 1120 32313
spec 32314 1 4169
imp 31701 1120
imp 259 32316
spec 225 51 4169
spec 32317 1 32318
spec 1343 1 4169
spec 1342 17 32320
spec 444 5 4169
subst 31356 59 17 4169 31726
mp 7474 32322 32323
intro 32324
mp 446 32321 32325
spec 32024 17 32025
mp 32022 32327 32027
mp 1861 32328 4169
mp 523 13997 32329
mp 6513 32330 14016
intro 32331
mp 1760 32326 32332
mp 206 32333 10346
intro 32334
mp 6501 10345 32335
mp 259 32319 32336
imp 12977 769
spec 204 5 4169
spec 32338 17 32339
mp 2029 32340 4169
subst 1424 51 1 31822 20173
subst 20167 59 5 32342 20176
subst 768 59 17 4169 32343
mp 1714 32341 32344
intro 32345
refl 51
law 32347
subst 1203 51 1 4169 32348
mp 1203 32346 32349
intro 32350
mp 31701 32337 32351
mp 1120 32315 32352
= 1362 142
imp 32354 89
all 32355
imp 32356 89
+ 25807 1
= 32358 394
imp 32359 89
all 32360
imp 32361 89
imp 32362 32232
= 1362 542
imp 32364 89
all 32365
imp 32366 89
= 1249 542
imp 32368 89
all 32369
imp 32370 89
= 8112 1243
imp 32372 89
all 32373
imp 32374 89
imp 32375 89
imp 32371 32376
imp 32377 89
imp 32378 123
imp 32367 32379
all 32380
spec 1381 127 4169
spec 32381 5 32382
spec 32363 1 32383
all 789
imp 32385 89
= 1362 378
imp 32387 89
all 32388
imp 32389 89
= 32358 751
imp 32391 89
all 32392
imp 32393 89
= 8947 5
imp 32395 89
all 32396
imp 32397 89
= 32358 5
imp 32399 89
all 32400
imp 32401 89
imp 32398 32402
imp 32394 32403
+ 25828 1
= 32405 17
imp 32406 89
all 32407
imp 32408 89
= 32405 5
imp 32410 89
all 32411
imp 32412 89
imp 123 32413
imp 32409 32414
all 32415
spec 140 369 4169
spec 32416 69 32417
spec 32404 127 32418
= 32358 761
imp 32420 89
all 32421
imp 32422 89
imp 136 32423
imp 4143 32424
= 162 1586
imp 32426 89
all 32427
imp 32428 89
imp 123 32429
imp 6201 32430
all 32431
spec 29631 17 29632
spec 32432 5 32433
spec 32425 5 32434
imp 132 89
imp 29447 393
spec 221 17 4169
spec 32437 5 32438
mp 32436 32439 4169
mp 405 32435 32440
mp 12850 32441 12872
mp 32390 32419 32442
imp 8660 32398
spec 125 69 4169
spec 32444 127 32445
mp 30714 32446 4169
mp 32386 32443 32447
mp 32357 32384 32448
mp 32083 32449 4169
intro 32450
gen 32451
mp 32085 32353 32452
mp 446 32453 32325
mp 89 4169 32454
intro 32455
all 32284
spec 32314 5 4169
mp 1221 32458 4169
= 32358 142
imp 32460 89
all 32461
imp 32462 89
= 32405 394
imp 32464 89
all 32465
imp 32466 89
imp 32231 665
imp 32467 32468
spec 32381 17 32382
spec 32469 1 32470
= 32358 378
imp 32472 89
all 32473
imp 32474 89
= 32405 751
imp 32476 89
all 32477
imp 32478 89
imp 32398 32413
imp 32479 32480
+ 25898 1
= 32482 17
imp 32483 89
all 32484
imp 32485 89
= 32482 5
imp 32487 89
all 32488
imp 32489 89
imp 123 32490
imp 32486 32491
all 32492
spec 140 1361 4169
spec 32493 69 32494
spec 32481 127 32495
= 32405 761
imp 32497 89
all 32498
imp 32499 89
imp 665 32500
imp 6383 32501
= 9878 1586
imp 32503 89
all 32504
imp 32505 89
imp 123 32506
imp 15502 32507
all 32508
= 2669 127
imp 32510 89
all 32511
imp 32512 89
= 9816 163
imp 32514 89
all 32515
imp 32516 89
imp 123 32517
imp 32513 32518
all 32519
all 32520
spec 172 17 4169
spec 32521 17 32522
spec 32509 17 32523
spec 32502 5 32524
mp 5326 32525 6004
mp 132 32526 4169
mp 32475 32496 32527
mp 32386 32528 32447
mp 32463 32471 32529
mp 32083 32530 4169
intro 32531
gen 32532
mp 32457 32459 32533
mp 2786 32534 4169
mp 89 4169 32535
intro 32536
mp 215 32456 32537
intro 32538
dne 32539
mp 89 4169 32540
intro 32541
gen 32542
mp 297 4169 32543
intro 32544
dne 32545
intro 32546
mp 409 32547 31924
intro 32548
mp 1120 32549 31929
intro 32550
mp 1351 32551 31937
intro 32552
mp 298 32553 31942
intro 32554
mp 1354 32555 4169
mp 89 4169 32556
intro 32557
gen 32558
mp 1356 31913 32559
intro 32560
dne 32561
intro 32562
dne 32563
intro 32564
mp 1386 4169 4169
intro 32566
intro 32567
mp 1388 4169 32568
intro 32569
dne 32570
mp 1386 32565 32571
intro 32572
mp 1388 4169 30775
intro 32574
dne 32575
mp 1120 32573 32576
intro 32577
mp 1389 32578 4169
intro 32579
mp 1391 32310 32580
intro 32581
gen 32582
mp 1395 32271 32583
intro 32584
+ 1243 1
= 32586 127
imp 32587 89
all 32588
imp 32589 89
= 592 32148
imp 32591 89
all 32592
imp 32593 89
+ 32148 1
= 32595 5
imp 32596 89
all 32597
imp 32598 89
imp 32599 13648
imp 32594 32600
spec 30193 28326 30194
spec 32601 17 32602
mp 1374 4169 4169
intro 32604
intro 32605
mp 1376 4169 32606
intro 32607
dne 32608
mp 1374 32603 32609
= 32586 1361
imp 32611 89
all 32612
imp 32613 89
= 32595 25807
imp 32615 89
all 32616
imp 32617 89
imp 32402 32599
imp 32618 32619
= 32120 17
imp 32621 89
all 32622
imp 32623 89
= 32120 5
imp 32625 89
all 32626
imp 32627 89
imp 123 32628
imp 32624 32629
all 32630
spec 140 28326 4169
spec 32631 369 32632
spec 32620 17 32633
= 32595 163
imp 32635 89
all 32636
imp 32637 89
imp 201 32638
imp 2029 32639
+ 27841 1
= 32641 761
imp 32642 89
all 32643
imp 32644 89
imp 123 32645
imp 22717 32646
all 32647
imp 123 18625
imp 1294 32649
all 32650
all 32651
spec 172 208 4169
spec 32652 5 32653
spec 32648 208 32654
spec 32640 5 32655
mp 409 32656 4169
mp 409 32657 4169
mp 32614 32634 32658
mp 1366 32659 4169
mp 32590 32610 32660
mp 30179 30180 32661
intro 32662
mp 1349 30823 32663
intro 32664
intro 32665
gen 32666
gen 32667
gen 32668
mp 1382 32585 32669
intro 32670
spec 1332 1 4169
mp 1120 32672 4169
mp 1212 32673 4169
imp 453 89
imp 1120 32675
imp 32676 89
imp 32677 89
imp 446 32678
imp 32679 89
imp 32680 89
all 32681
imp 32682 89
spec 32681 1 4169
spec 1342 5 32320
mp 298 32685 4169
spec 6502 5 6503
spec 32024 5 32025
mp 32022 32688 32027
mp 1221 32689 4169
mp 255 32687 32690
mp 6532 32691 10277
intro 32692
mp 1340 32686 32693
mp 206 32694 10346
intro 32695
mp 6501 10345 32696
mp 259 32319 32697
mp 1203 4169 32349
intro 32699
mp 31701 32698 32700
mp 1120 4169 32701
mp 1340 10272 32693
mp 219 24590 32703
mp 1321 32704 4169
mp 409 32702 32705
intro 32706
mp 1351 15651 32707
intro 32708
mp 1354 32684 32709
intro 32710
intro 32711
mp 1321 4169 4169
intro 32713
intro 32714
mp 1323 4169 32715
intro 32716
dne 32717
mp 1321 32712 32718
intro 32719
mp 1204 4169 4169
intro 32721
intro 32722
mp 1323 4169 32723
intro 32724
dne 32725
mp 1204 32720 32726
intro 32727
mp 1324 4169 4169
intro 32729
intro 32730
mp 1326 4169 32731
intro 32732
dne 32733
mp 1324 32728 32734
intro 32735
mp 1326 4169 15653
intro 32737
dne 32738
mp 298 32736 32739
intro 32740
mp 1327 32741 4169
mp 32683 4169 32742
intro 32743
gen 32744
mp 1329 32674 32745
intro 32746
dne 32747
intro 32748
intro 32749
gen 32750
mp 1360 32671 32751
intro 32752
mp 1348 32753 10382
intro 32754
mp 206 4169 10301
intro 32756
intro 32757
intro 32758
gen 32759
gen 32760
mp 1344 32755 32761
intro 32762
mp 1339 32763 15912
intro 32764
imp 4136 89
imp 1204 32766
imp 32767 89
imp 32768 89
imp 446 32769
imp 32770 89
imp 32771 89
all 32772
imp 32773 89
spec 32772 1 4169
mp 1321 32721 4169
intro 32776
mp 1324 15651 32777
intro 32778
mp 1327 32775 32779
intro 32780
mp 32774 4169 32781
intro 32782
dne 32783
intro 32784
intro 32785
gen 32786
mp 1208 30773 32787
intro 32788
mp 1211 4169 32789
intro 32790
dne 32791
intro 32792
intro 32793
gen 32794
mp 1333 32765 32795
intro 32796
imp 1377 453
imp 1861 32798
spec 1316 5 4169
spec 32799 1 32800
mp 1221 32801 4169
mp 1268 32802 4169
intro 32803
gen 32804
intro 32805
gen 32806
mp 1320 32797 32807
intro 32808
imp 302 453
spec 589 5 4169
spec 32810 1 32811
= 1362 17
imp 32813 89
all 32814
imp 32815 89
= 184 1361
imp 32817 89
all 32818
imp 32819 89
= 695 25807
imp 32821 89
all 32822
imp 32823 89
imp 32402 12977
imp 32824 32825
spec 21237 369 21238
spec 32826 5 32827
spec 1312 5 4169
mp 1221 32829 4169
mp 32820 32828 32830
= 1362 369
imp 32832 89
all 32833
imp 32834 89
= 32358 1361
imp 32836 89
all 32837
imp 32838 89
imp 32164 32402
imp 32839 32840
spec 32416 28310 32417
spec 32841 5 32842
= 32358 69
imp 32844 89
all 32845
imp 32846 89
imp 136 32847
imp 132 32848
spec 29631 1 29632
spec 170 5 32850
spec 32849 1 32851
mp 123 32852 4169
mp 123 32853 4169
mp 32835 32843 32854
mp 1261 4169 4169
intro 32856
intro 32857
mp 1267 4169 32858
intro 32859
dne 32860
mp 1261 32855 32861
mp 32816 32831 32862
mp 23274 23275 32863
intro 32864
mp 215 32812 32865
intro 32866
intro 32867
gen 32868
gen 32869
mp 1317 32809 32870
intro 32871
= 17976 369
imp 32873 89
all 32874
imp 32875 89
spec 17997 28310 17999
mp 17984 32877 18037
= 17991 1361
imp 32879 89
all 32880
imp 32881 89
imp 32164 17995
imp 32882 32883
spec 18070 28310 18071
spec 32884 28310 32885
= 17991 69
imp 32887 89
all 32888
imp 32889 89
imp 123 32890
imp 255 32891
imp 1221 32892
spec 18097 1 18098
spec 18096 1 32894
spec 32893 1 32895
mp 1120 32896 4169
mp 259 32897 32029
mp 107 32898 18119
mp 32876 32886 32899
= 28310 28310
= 369 1
imp 32902 32164
spec 125 28310 4169
spec 32903 28310 32904
refl 28310
law 32906
mp 32901 32905 32907
mp 1253 32900 32908
mp 32876 32878 32909
intro 32910
gen 32911
mp 1313 32872 32912
intro 32913
mp 1307 32914 18958
intro 32915
= 1249 183
imp 32917 89
all 32918
imp 32919 89
= 22003 1243
imp 32921 89
all 32922
imp 32923 89
imp 32924 89
imp 32920 32925
imp 32926 89
imp 32927 89
all 32928
imp 32929 89
imp 1289 32930
all 32931
= 1249 0
imp 32933 89
all 32934
imp 32935 89
= 246 1243
imp 32937 89
all 32938
imp 32939 89
imp 32940 89
imp 32936 32941
imp 32942 89
imp 32943 89
all 32944
imp 32945 89
ind 1289
spec 32944 0 4169
mp 1240 32948 4169
intro 32949
mp 32946 32947 32950
= 1249 591
imp 32952 89
all 32953
imp 32954 89
+ 2089 1
= 32956 1243
imp 32957 89
all 32958
imp 32959 89
imp 32960 89
imp 32955 32961
imp 32962 89
imp 32963 89
all 32964
imp 32965 89
imp 1377 32966
spec 1285 5 4169
spec 32967 1 32968
mp 1268 32969 4169
mp 1283 4169 32970
intro 32971
gen 32972
mp 1288 4169 32973
intro 32974
dne 32975
intro 32976
gen 32977
mp 32932 32951 32978
mp 1290 32916 32979
intro 32980
= 32586 183
imp 32982 89
all 32983
imp 32984 89
* 22276 22276
= 22003 32986
imp 32987 89
all 32988
imp 32989 89
imp 32990 89
imp 32985 32991
imp 32992 89
spec 1281 208 4169
* 1974 1974
= 7 32995
imp 32996 89
all 32997
imp 32998 89
imp 32999 89
imp 32599 33000
imp 33001 89
= 8 32148
imp 33003 89
all 33004
imp 33005 89
imp 33006 28696
imp 32599 33007
spec 229 28326 4169
spec 33008 6 33009
imp 29273 89
imp 33011 29381
spec 1162 6 4169
spec 33012 28326 33013
mp 32925 33014 4169
mp 32985 33010 33015
mp 1265 4169 4169
intro 33017
intro 33018
mp 1267 4169 33019
intro 33020
dne 33021
mp 1265 33016 33022
spec 1256 208 4169
subst 33002 28326 6 33023 33024
mp 32993 32994 33025
intro 33026
mp 1283 4169 33027
intro 33028
spec 1281 1 4169
imp 136 32164
imp 1366 33031
= 32358 17
imp 33033 89
all 33034
imp 33035 89
imp 123 32402
imp 33036 33037
all 33038
spec 140 28310 4169
spec 33039 5 33040
spec 33032 6 33041
mp 1261 33042 32861
spec 117 5 4169
mp 23866 33043 33044
mp 32920 4169 33045
mp 32924 33046 4169
intro 33047
mp 32927 33030 33048
intro 33049
mp 1283 4169 33050
intro 33051
mp 32925 33029 33052
intro 33053
dne 33054
intro 33055
gen 33056
gen 33057
mp 1286 32981 33058
intro 33059
spec 107 28310 4169
mp 1253 4169 33061
spec 1247 1 4169
mp 1247 33062 33063
intro 33064
gen 33065
mp 1257 33060 33066
intro 33067
s 28310
+ 1 1
+ 33069 33070
= 33071 28326
spec 1245 33070 4169
+ 5 5
+ 1241 33074
= 33075 1
= 1 1243
subst 33077 28326 28512 28762 28759
+ 28951 33070
+ 51 369
+ 33080 33074
= 33081 1
+ 28310 33070
+ 51 33083
+ 369 33074
+ 51 33085
= 33086 246
= 33085 1
+ 28310 1
+ 1 33089
+ 369 5
+ 5 33091
= 33092 8
spec 28959 1 28960
refl 33090
law 33095
subst 33093 33089 28510 33094 33096
spec 28543 1 28544
subst 33088 33090 28511 33097 33098
refl 33084
law 33100
subst 33087 33083 28511 33099 33101
+ 33080 1
= 33103 28379
spec 27086 28310 27087
spec 33104 33070 33105
subst 33082 33084 28512 33102 33106
+ 1 33074
= 33075 33108
= 1241 1
= 1 28956
= 28956 1
+ 28310 0
s 33113
+ 369 0
s 33115
= 33116 208
add0 28310
law 33118
refl 33114
law 33120
subst 33117 33113 28310 33119 33121
addS 28310 0
law 33123
subst 33112 33114 33069 33122 33124
refl 28954
law 33126
subst 33111 28954 33069 33125 33127
subst 33110 28954 28951 28961 33128
refl 33071
law 33130
subst 33109 33069 28951 33129 33131
subst 33076 33079 28512 33107 33132
subst 33076 28512 28326 33078 33133
mp 33072 33073 33134
intro 33135
gen 33136
mp 1248 33068 33137
intro 33138
+ 1227 0
= 33140 0
spec 1230 0 4169
= 33140 1
+ 0 0
add0 0
law 33145
= 33140 9928
mul0 0
law 33148
refl 33140
law 33150
subst 33147 1227 0 33149 33151
subst 33143 33144 0 33146 33152
mp 33141 33142 33153
intro 33154
mp 1232 4169 33155
= 29914 1233
spec 1235 0 4169
= 29914 1
subst 33159 51 1233 29776 29918
mp 33157 33158 33160
intro 33161
mp 1237 33156 33162
intro 33163
mp 1240 33139 33164
intro 33165
imp 21494 89
imp 769 1212
imp 33167 33168
imp 1154 33169
spec 1216 5 4169
spec 33170 1 33171
mp 944 33172 4169
mp 1221 31704 4169
mp 31700 33174 31709
intro 33175
mp 1202 33173 33176
spec 32338 1 32339
mp 201 33178 4169
mp 202 33177 33179
intro 33180
intro 33181
intro 33182
gen 33183
gen 33184
mp 1226 33166 33185
intro 33186
mp 1202 31699 4169
mp 119 4169 33188
intro 33189
intro 33190
intro 33191
intro 33192
gen 33193
gen 33194
mp 1217 33187 33195
intro 33196
imp 1169 89
= 1 1175
imp 33199 89
= 1111 127
imp 33201 89
all 33202
imp 33203 89
imp 944 1115
imp 1185 33205
all 33206
spec 1158 845 4169
spec 33207 1 33208
spec 33206 17 33209
* 845 6
= 33211 1
spec 1113 6 4169
* 845 183
= 33214 1
s 1175
+ 1187 1
= 33217 5
imp 33218 89
all 33219
imp 33220 89
= 8 1187
imp 33222 89
all 33223
imp 33224 89
spec 228 33216 5321
spec 281 33216 12962
mp 1192 33227 4169
mp 33225 33226 33228
= 1175 1
imp 33230 89
+ 1165 1
= 33232 5
imp 33233 89
all 33234
imp 33235 89
* 845 127
+ 33237 51
+ 33238 1
= 33239 5
imp 33240 89
all 33241
imp 33242 89
= 1165 1
imp 33244 89
s 33238
+ 33246 1
= 33247 5
imp 33248 89
all 33249
imp 33250 89
imp 33245 33251
imp 33243 33252
spec 225 1175 4169
spec 33253 1 33254
spec 1161 1175 30822
mp 33198 33256 4169
mp 33236 33255 33257
= 1 1165
refl 1175
law 33260
subst 33259 1175 1 4169 33261
mp 33199 4169 33262
intro 33263
mp 33231 33258 33264
mp 33221 33229 33265
subst 1205 1 33216 33266 7623
+ 51 33074
+ 51 33268
= 1 1187
= 1187 1
+ 33268 51
+ 17 17
+ 51 33273
+ 33274 51
= 33275 1
+ 33074 51
+ 51 33277
+ 33273 51
+ 51 33279
= 33280 246
= 33279 1
+ 5 18861
+ 17 246
= 33284 27603
spec 25460 51 25461
spec 33285 5 33286
+ 5 18011
+ 17 20444
= 33289 25
refl 33288
law 33291
subst 33290 18011 18861 27610 33292
+ 33273 1
+ 17 25
= 33294 33295
spec 25134 5 25135
spec 33296 51 33297
subst 33282 33288 33283 33293 33298
subst 33282 33283 33268 33287 33299
refl 33278
law 33301
subst 33281 33277 33268 33300 33302
+ 33274 1
+ 51 33294
= 33304 33305
spec 27086 33074 27087
spec 33306 51 33307
subst 33276 33278 33269 33303 33308
s 33268
= 1 33275
+ 33268 0
s 33312
+ 33274 0
s 33314
= 33315 208
add0 33268
law 33317
refl 33313
law 33319
subst 33316 33312 33268 33318 33320
addS 33268 0
law 33322
subst 33276 33313 33310 33321 33323
refl 33272
law 33325
subst 33311 33272 33310 33324 33326
= 1187 208
= 1165 18008
= 1164 1
* 29909 5
* 29909 17
= 33332 1
+ 1952 1952
+ 17985 17985
= 33335 1
+ 5 1952
+ 17 17985
= 33338 25
refl 33337
law 33340
subst 33339 1952 5 18853 33341
+ 1 17985
= 33335 33343
refl 33334
law 33345
subst 33344 1952 5 18853 33346
subst 33336 33337 33074 33342 33347
* 29909 1
+ 55 55
= 33349 33350
spec 18865 51 18866
spec 33351 5 33352
subst 33333 33334 33074 33348 33353
= 1164 2552
refl 1174
law 33356
subst 33355 845 29909 29927 33357
subst 33330 33331 33074 33354 33358
subst 33329 1174 33074 33359 33261
subst 33244 33277 33268 33300 33360
refl 33216
law 33362
subst 33328 1175 33268 33361 33363
subst 33271 33310 33272 33327 33364
subst 33271 33272 33269 33309 33365
subst 33270 33216 33269 33366 33363
* 29909 18861
* 29909 20425
= 33369 1
+ 18861 18861
+ 20425 20425
= 33372 1
+ 51 33283
+ 17 20425
+ 51 33375
= 33376 246
refl 33374
law 33378
subst 33377 33283 33268 33287 33379
spec 27604 18861 27605
subst 33373 33374 33269 33380 33381
+ 28704 28704
* 51 20425
+ 33384 33384
= 33385 1
+ 18861 28704
+ 20425 33384
= 33388 27602
= 33384 1
+ 1233 17985
= 33391 1
+ 51 17985
= 33393 246
refl 28730
law 33395
subst 33394 1952 5 18853 33396
= 33391 33343
refl 28727
law 33399
subst 33398 1233 51 27203 33400
subst 33392 28730 18861 33397 33401
spec 27210 5 27211
subst 33390 28727 18861 33402 33403
refl 33387
law 33405
subst 33389 28704 18861 33404 33406
+ 1 33384
= 33385 33408
refl 33383
law 33410
subst 33409 28704 18861 33404 33411
subst 33386 33387 33371 33407 33412
spec 33351 18861 33352
subst 33370 33383 33371 33413 33414
subst 33370 33371 33269 33382 33415
* 29909 6
* 29909 183
= 33418 33349
refl 33417
law 33420
subst 33419 6 18861 27623 33421
* 1 183
= 33214 33423
refl 33211
law 33425
subst 33424 845 29909 29927 33426
subst 33215 33417 33368 33422 33427
subst 33215 33368 33269 33416 33428
subst 33215 33269 33216 33367 33429
subst 33215 33216 1 33267 33430
mp 33212 33213 33431
intro 33432
mp 1115 33210 33433
mp 446 33434 4169
mp 33204 4169 33435
intro 33436
mp 1170 4169 33437
intro 33438
subst 1205 1 1175 4169 7623
subst 2787 1175 1 33440 4169
mp 1170 4169 33441
intro 33442
mp 33200 33439 33443
intro 33444
dne 33445
mp 1170 4169 33446
intro 33447
= 7 33238
imp 33449 89
all 33450
imp 33451 89
imp 33452 2787
imp 1120 33453
spec 33454 1 4169
mp 1120 33455 4169
mp 1169 33456 4169
mp 1170 4169 33457
intro 33458
mp 33198 33448 33459
intro 33460
dne 33461
intro 33462
intro 33463
gen 33464
intro 33465
intro 33466
intro 33467
gen 33468
gen 33469
mp 1200 33197 33470
intro 33471
mp 201 4169 24574
intro 33473
dne 33474
intro 33475
gen 33476
gen 33477
mp 1163 33472 33478
intro 33479
mp 1159 33480 21656
intro 33481
spec 107 845 4169
mp 1135 4169 33483
mp 1115 4169 4169
= 184 845
imp 33486 89
all 33487
imp 33488 89
imp 1120 201
imp 33489 33490
spec 12980 845 12981
spec 33491 1 33492
mp 1139 33493 4169
mp 1120 33494 4169
mp 195 17845 33495
intro 33496
dne 33497
intro 33498
intro 33499
gen 33500
mp 1142 33485 33501
intro 33502
mp 1145 33484 33503
intro 33504
intro 33505
gen 33506
mp 1150 33482 33507
intro 33508
= 8 845
imp 33510 89
all 33511
imp 33512 89
spec 228 845 5321
spec 281 845 12962
mp 1125 33515 4169
mp 33513 33514 33516
mp 1120 33517 4169
subst 1205 1 845 33518 7623
subst 1170 845 1 33519 4169
intro 33520
intro 33521
gen 33522
intro 33523
gen 33524
mp 1131 33509 33525
intro 33526
imp 729 446
imp 1097 33528
all 33529
all 33530
imp 729 33531
all 33532
imp 294 33533
all 33534
imp 558 446
imp 541 33536
all 33537
all 33538
imp 1068 33539
spec 33534 5 4169
mp 12850 33541 12872
spec 33540 1 33542
mp 1041 33543 4169
intro 33544
= 7 22073
imp 33546 89
all 33547
imp 33548 89
+ 22078 5
= 720 33550
imp 33551 89
all 33552
imp 33553 89
imp 33554 89
imp 33549 33555
imp 33556 89
imp 23241 33528
all 33558
all 33559
imp 33557 33560
all 33561
imp 453 33562
imp 33534 33563
all 33564
= 7 848
imp 33566 89
all 33567
imp 33568 89
+ 853 5
= 549 33570
imp 33571 89
all 33572
imp 33573 89
imp 33574 89
imp 33569 33575
imp 33576 89
imp 1970 33536
all 33578
all 33579
imp 33577 33580
all 33581
imp 6537 33582
ind 33534
intro 23292
gen 33585
intro 33586
mp 33583 33584 33587
* 593 903
s 33589
= 7 33590
imp 33591 89
all 33592
imp 33593 89
* 1 33590
+ 33595 5
= 949 33596
imp 33597 89
all 33598
imp 33599 89
imp 33600 89
imp 33594 33601
imp 33602 89
imp 33603 89
all 33604
imp 22169 89
all 33606
imp 33607 89
= 3179 348
imp 33609 89
all 33610
imp 33611 89
imp 33612 89
imp 337 33613
imp 33614 89
imp 33615 89
all 33616
imp 33617 89
all 33618
spec 365 896 4169
spec 33619 720 33620
spec 33608 127 33621
imp 23648 89
all 33623
spec 31140 142 31153
= 127 394
imp 33626 89
* 18219 949
s 33628
= 13732 33629
imp 33630 89
all 33631
imp 33632 89
* 1 33629
+ 33634 394
= 956 33635
imp 33636 89
all 33637
imp 33638 89
imp 33639 89
imp 33633 33640
imp 33641 89
= 1071 33629
imp 33643 89
all 33644
imp 33645 89
+ 33634 1069
= 956 33647
imp 33648 89
all 33649
imp 33650 89
imp 33651 89
imp 33646 33652
imp 33653 89
* 18164 956
s 33655
= 31331 33656
imp 33657 89
all 33658
imp 33659 89
* 1 33656
+ 33661 929
= 3179 33662
imp 33663 89
all 33664
imp 33665 89
imp 33666 89
imp 33660 33667
imp 33668 89
= 7 33656
imp 33670 89
all 33671
imp 33672 89
+ 33661 5
= 3179 33674
imp 33675 89
all 33676
imp 33677 89
imp 33678 89
imp 33673 33679
imp 33680 89
imp 33681 31356
imp 33669 33682
* 19309 3179
s 33684
= 184 33685
imp 33686 89
all 33687
imp 33688 89
* 1 33685
+ 33690 17
= 3732 33691
imp 33692 89
all 33693
imp 33694 89
imp 33695 89
imp 33689 33696
imp 33697 89
= 7 33685
imp 33699 89
all 33700
imp 33701 89
+ 33690 5
= 3732 33703
imp 33704 89
all 33705
imp 33706 89
imp 33707 89
imp 33702 33708
imp 33709 89
imp 33710 119
imp 33698 33711
all 33712
spec 30597 593 30618
spec 33713 64 33714
spec 33683 142 33715
* 2078 949
s 33717
= 184 33718
imp 33719 89
all 33720
imp 33721 89
* 1 33718
+ 33723 17
= 956 33724
imp 33725 89
all 33726
imp 33727 89
imp 33728 89
imp 33722 33729
imp 33730 89
= 8125 896
imp 33732 89
all 33733
imp 33734 89
* 2470 956
s 33736
= 695 33737
imp 33738 89
all 33739
imp 33740 89
* 1 33737
+ 33742 127
= 3179 33743
imp 33744 89
all 33745
imp 33746 89
imp 33747 89
imp 33741 33748
imp 33749 89
= 29878 33656
imp 33751 89
all 33752
imp 33753 89
+ 33661 9038
= 3179 33755
imp 33756 89
all 33757
imp 33758 89
imp 33759 89
imp 33754 33760
imp 33761 89
imp 23702 33762
imp 33750 33763
imp 33735 33764
= 22335 903
imp 33766 89
all 33767
imp 33768 89
* 3752 3179
s 33770
= 184 33771
imp 33772 89
all 33773
imp 33774 89
* 1 33771
+ 33776 17
= 3732 33777
imp 33778 89
all 33779
imp 33780 89
imp 33781 89
imp 33775 33782
imp 33783 89
= 1071 33685
imp 33785 89
all 33786
imp 33787 89
+ 33690 1069
= 3732 33789
imp 33790 89
all 33791
imp 33792 89
imp 33793 89
imp 33788 33794
imp 33795 89
imp 23731 33796
imp 33784 33797
imp 33769 33798
all 33799
= 695 949
imp 33801 89
all 33802
imp 33803 89
= 1071 30525
imp 33805 89
all 33806
imp 33807 89
+ 30530 1069
= 3967 33809
imp 33810 89
all 33811
imp 33812 89
imp 33813 89
imp 33808 33814
imp 33815 89
imp 23761 33816
imp 30347 33817
imp 33804 33818
all 33819
all 33820
spec 33821 394 4169
spec 33800 5 33822
spec 33765 1 33823
mp 19301 33824 4169
mp 33731 33825 4169
mp 23648 33826 4169
mp 33654 33716 33827
mp 33642 33828 4169
* 591 896
s 33830
= 695 33831
imp 33832 89
all 33833
imp 33834 89
* 1 33831
+ 33836 127
= 903 33837
imp 33838 89
all 33839
imp 33840 89
imp 33841 89
imp 33835 33842
imp 33843 89
imp 33603 446
imp 19265 33845
imp 22169 527
imp 2368 33847
all 33848
= 7 33737
imp 33850 89
all 33851
imp 33852 89
+ 33742 5
= 3179 33854
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
imp 33853 33859
imp 33860 89
imp 22208 446
imp 2466 33862
all 33863
all 33864
imp 33861 33865
= 2669 720
imp 33867 89
all 33868
imp 33869 89
spec 8131 549 8140
mp 8120 33871 8142
mp 19301 33872 4169
mp 33870 4169 33873
spec 33866 5 33874
mp 33731 33875 4169
spec 33849 127 33876
spec 33846 17 33877
spec 30421 394 30422
spec 30428 394 30429
mp 24098 33880 4169
mp 23480 33879 33881
mp 33627 33882 4169
mp 19261 33878 33883
mp 33844 33884 4169
mp 272 31745 33885
subst 2602 59 64 11615 33886
subst 2602 64 142 33829 33887
mp 1769 4169 33888
intro 33889
= 695 23635
imp 33891 89
all 33892
imp 33893 89
+ 23640 127
= 903 33895
imp 33896 89
all 33897
imp 33898 89
imp 33899 89
imp 33894 33900
imp 33901 89
= 592 23677
imp 33903 89
all 33904
imp 33905 89
+ 23682 142
= 949 33907
imp 33908 89
all 33909
imp 33910 89
imp 33911 89
imp 33906 33912
imp 33913 89
imp 23702 10043
imp 33914 33915
spec 23734 17 23787
spec 33916 1 33917
= 592 23795
imp 33919 89
all 33920
imp 33921 89
+ 23800 142
= 949 33923
imp 33924 89
all 33925
imp 33926 89
imp 33927 89
imp 33922 33928
imp 33929 89
subst 33930 127 394 4169 4169
mp 33902 33918 33931
mp 23648 33932 4169
subst 1501 17 1 33933 14015
= 64 64
= 59 1069
imp 33936 89
spec 33937 5 4169
mp 33935 33938 31546
intro 33939
subst 944 64 142 33829 33940
subst 1777 1 17 33934 33941
mp 1769 4169 33942
intro 33943
mp 33627 33890 33944
intro 33945
dne 33946
mp 1769 4169 33947
intro 33948
gen 33949
mp 33624 33625 33950
intro 33951
dne 33952
mp 2806 4169 33953
intro 33954
gen 33955
mp 33605 33622 33956
intro 33957
dne 33958
intro 33959
intro 33960
gen 33961
gen 33962
intro 33963
gen 33964
intro 33965
intro 33966
gen 33967
mp 33565 33588 33968
mp 33535 33545 33969
intro 33970
intro 33971
intro 33972
gen 33973
gen 33974
gen 33975
gen 33976
gen 33977
gen 33978
mp 1110 33527 33979
intro 33980
imp 927 119
imp 912 33982
all 33983
all 33984
imp 393 33985
all 33986
= 695 23501
imp 33988 89
all 33989
imp 33990 89
+ 23506 127
= 720 33992
imp 33993 89
all 33994
imp 33995 89
imp 33996 89
imp 33991 33997
imp 33998 89
imp 23985 768
imp 33999 34000
= 184 27677
imp 34002 89
all 34003
imp 34004 89
+ 30093 17
= 896 34006
imp 34007 89
all 34008
imp 34009 89
imp 34010 89
imp 34005 34011
imp 34012 89
+ 23368 5
= 549 34014
imp 34015 89
all 34016
imp 34017 89
imp 34018 89
imp 23944 34019
imp 34020 89
imp 34021 119
imp 34013 34022
all 34023
spec 33986 17 4169
mp 5326 34025 6004
spec 34024 5 34026
spec 34001 1 34027
mp 891 34028 4169
mp 654 34029 4169
intro 34030
= 184 1888
imp 34032 89
all 34033
imp 34034 89
+ 1893 17
= 903 34036
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
imp 34035 34041
imp 34042 89
* 1072 549
s 34044
= 7 34045
imp 34046 89
all 34047
imp 34048 89
* 1 34045
+ 34050 5
= 720 34051
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
imp 34049 34056
imp 34057 89
imp 34058 119
imp 34043 34059
all 34060
all 34061
imp 786 34062
imp 33986 34063
all 34064
imp 33577 119
imp 31067 34066
all 34067
all 34068
imp 6518 34069
ind 33986
= 184 31011
imp 34072 89
all 34073
imp 34074 89
+ 31016 17
= 720 34076
imp 34077 89
all 34078
imp 34079 89
imp 34080 89
imp 34075 34081
imp 34082 89
imp 31024 119
imp 34083 34084
all 31081
imp 23130 119
imp 912 34087
all 34088
all 34089
= 949 647
imp 34091 89
all 34092
imp 34093 89
imp 34094 89
imp 646 34095
imp 34096 89
imp 34097 119
imp 24928 34098
all 34099
all 34100
all 34101
spec 660 542 4169
spec 34102 394 34103
spec 34090 0 34104
spec 34086 1 34105
spec 34085 51 34106
mp 33577 34107 4169
mp 861 34108 4169
subst 1205 1 51 34109 7623
= 846 31054
imp 34111 89
all 34112
imp 34113 89
+ 31059 51
= 896 34115
imp 34116 89
all 34117
imp 34118 89
imp 34119 89
imp 34114 34120
imp 34121 89
= 695 30154
imp 34123 89
all 34124
imp 34125 89
+ 30159 127
= 903 34127
imp 34128 89
all 34129
imp 34130 89
imp 34131 89
imp 34126 34132
imp 34133 89
imp 30167 768
imp 34134 34135
* 51 903
s 34137
= 184 34138
imp 34139 89
all 34140
imp 34141 89
* 1 34138
+ 34143 17
= 949 34144
imp 34145 89
all 34146
imp 34147 89
imp 34148 89
imp 34142 34149
imp 34150 89
= 7 34138
imp 34152 89
all 34153
imp 34154 89
+ 34143 5
= 949 34156
imp 34157 89
all 34158
imp 34159 89
imp 34160 89
imp 34155 34161
imp 34162 89
imp 34163 119
imp 34151 34164
all 34165
= 184 31503
imp 34167 89
all 34168
imp 34169 89
+ 31508 17
= 956 34171
imp 34172 89
all 34173
imp 34174 89
imp 34175 89
imp 34170 34176
imp 34177 89
imp 31516 119
imp 34178 34179
all 34180
all 34181
= 3179 492
imp 34183 89
all 34184
imp 34185 89
imp 34186 89
imp 490 34187
imp 34188 89
= 3179 647
imp 34190 89
all 34191
imp 34192 89
imp 34193 89
imp 646 34194
imp 34195 89
imp 34196 119
imp 34189 34197
all 34198
all 34199
all 34200
spec 660 720 4169
spec 34201 549 34202
spec 34182 0 34203
spec 34166 5 34204
spec 34136 51 34205
mp 31067 34206 4169
mp 34122 34207 4169
subst 768 51 1 34110 34208
intro 34209
intro 34210
gen 34211
gen 34212
intro 34213
mp 34070 34071 34214
imp 30052 89
all 34216
spec 33608 17 33621
imp 31447 89
all 34219
spec 31140 127 31153
= 947 30502
imp 34222 89
all 34223
imp 34224 89
+ 30507 945
= 3732 34226
imp 34227 89
all 34228
imp 34229 89
imp 34230 89
imp 34225 34231
imp 34232 89
* 18164 949
s 34234
= 7 34235
imp 34236 89
all 34237
imp 34238 89
* 1 34235
+ 34240 5
= 956 34241
imp 34242 89
all 34243
imp 34244 89
imp 34245 89
imp 34239 34246
imp 34247 89
imp 34248 89
imp 34233 34249
imp 34250 89
imp 34251 89
imp 944 34252
imp 34253 89
imp 34254 89
imp 941 34255
imp 34256 89
imp 34257 89
all 34258
imp 34259 89
imp 34260 89
all 34261
= 184 30211
imp 34263 89
all 34264
imp 34265 89
+ 30216 17
= 956 34267
imp 34268 89
all 34269
imp 34270 89
imp 34271 89
imp 34266 34272
imp 34273 89
= 695 30282
imp 34275 89
all 34276
imp 34277 89
+ 30287 127
= 3179 34279
imp 34280 89
all 34281
imp 34282 89
imp 34283 89
imp 34278 34284
imp 34285 89
s 1787
+ 34287 1
* 19309 3732
s 34289
= 34288 34290
imp 34291 89
all 34292
imp 34293 89
* 1 34290
+ 34295 1787
= 3967 34296
imp 34297 89
all 34298
imp 34299 89
imp 34300 89
imp 34294 34301
imp 34302 89
* 19309 956
s 34304
= 7 34305
imp 34306 89
all 34307
imp 34308 89
* 1 34305
+ 34310 5
= 3179 34311
imp 34312 89
all 34313
imp 34314 89
imp 34315 89
imp 34309 34316
imp 34317 89
imp 34318 89
imp 34303 34319
imp 34320 89
imp 34321 89
imp 944 34322
imp 34323 89
imp 34324 89
imp 941 34325
imp 34326 89
imp 34327 89
all 34328
imp 34329 89
imp 34330 89
all 34331
imp 34332 89
imp 31481 34333
imp 34286 34334
imp 31466 34335
= 8125 903
imp 34337 89
all 34338
imp 34339 89
* 2470 949
s 34341
= 7 34342
imp 34343 89
all 34344
imp 34345 89
* 1 34342
+ 34347 5
= 956 34348
imp 34349 89
all 34350
imp 34351 89
imp 34352 89
imp 34346 34353
imp 34354 89
* 19348 3967
s 34356
= 947 34357
imp 34358 89
all 34359
imp 34360 89
* 1 34357
+ 34362 945
= 4214 34363
imp 34364 89
all 34365
imp 34366 89
imp 34367 89
imp 34361 34368
imp 34369 89
* 19348 3179
s 34371
= 7 34372
imp 34373 89
all 34374
imp 34375 89
* 1 34372
+ 34377 5
= 3732 34378
imp 34379 89
all 34380
imp 34381 89
imp 34382 89
imp 34376 34383
imp 34384 89
imp 34385 89
imp 34370 34386
imp 34387 89
imp 34388 89
imp 944 34389
imp 34390 89
imp 34391 89
imp 941 34392
imp 34393 89
imp 34394 89
all 34395
imp 34396 89
imp 34397 89
all 34398
imp 34399 89
imp 34355 34400
imp 30500 34401
imp 34340 34402
all 34403
* 948 4214
s 34405
= 947 34406
imp 34407 89
all 34408
imp 34409 89
* 1 34406
+ 34411 945
= 4417 34412
imp 34413 89
all 34414
imp 34415 89
imp 34416 89
imp 34410 34417
imp 34418 89
* 948 3732
s 34420
= 7 34421
imp 34422 89
all 34423
imp 34424 89
* 1 34421
+ 34426 5
= 3967 34427
imp 34428 89
all 34429
imp 34430 89
imp 34431 89
imp 34425 34432
imp 34433 89
imp 34434 89
imp 34419 34435
imp 34436 89
imp 34437 89
imp 944 34438
imp 34439 89
imp 34440 89
imp 941 34441
imp 34442 89
imp 34443 89
all 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
imp 23761 34449
imp 30347 34450
imp 33804 34451
all 34452
all 34453
spec 34454 142 4169
spec 34404 5 34455
spec 34336 1 34456
mp 31432 34457 4169
mp 34274 34458 4169
mp 31447 34459 4169
= 394 142
= 945 1
= 929 1
= 13732 34235
imp 34464 89
all 34465
imp 34466 89
+ 34240 394
= 956 34468
imp 34469 89
all 34470
imp 34471 89
imp 34472 89
imp 34467 34473
imp 34474 89
= 184 34305
imp 34476 89
all 34477
imp 34478 89
+ 34310 17
= 3179 34480
imp 34481 89
all 34482
imp 34483 89
imp 34484 89
imp 34479 34485
imp 34486 89
imp 34318 119
imp 34487 34488
= 184 34372
imp 34490 89
all 34491
imp 34492 89
+ 34377 17
= 3732 34494
imp 34495 89
all 34496
imp 34497 89
imp 34498 89
imp 34493 34499
imp 34500 89
imp 34385 119
imp 34501 34502
all 34503
spec 30597 2078 30618
spec 34504 1 34505
spec 34489 142 34506
mp 34248 34507 4169
mp 34475 34508 4169
spec 30740 1 30741
spec 841 17 34510
mp 944 34511 4169
mp 941 34512 4169
subst 34463 1 142 34509 34513
= 70 929
= 695 34342
imp 34516 89
all 34517
imp 34518 89
+ 34347 127
= 956 34520
imp 34521 89
all 34522
imp 34523 89
imp 34524 89
imp 34519 34525
imp 34526 89
= 592 30315
imp 34528 89
all 34529
imp 34530 89
+ 30320 142
= 3732 34532
imp 34533 89
all 34534
imp 34535 89
imp 34536 89
imp 34531 34537
imp 34538 89
= 13732 30349
imp 34540 89
all 34541
imp 34542 89
+ 30354 394
= 3967 34544
imp 34545 89
all 34546
imp 34547 89
imp 34548 89
imp 34543 34549
imp 34550 89
* 3752 956
s 34552
= 7 34553
imp 34554 89
all 34555
imp 34556 89
* 1 34553
+ 34558 5
= 3179 34559
imp 34560 89
all 34561
imp 34562 89
imp 34563 89
imp 34557 34564
imp 34565 89
imp 34566 15422
imp 34551 34567
* 4234 3967
s 34569
= 184 34570
imp 34571 89
all 34572
imp 34573 89
* 1 34570
+ 34575 17
= 4214 34576
imp 34577 89
all 34578
imp 34579 89
imp 34580 89
imp 34574 34581
imp 34582 89
* 4234 3179
s 34584
= 7 34585
imp 34586 89
all 34587
imp 34588 89
* 1 34585
+ 34590 5
= 3732 34591
imp 34592 89
all 34593
imp 34594 89
imp 34595 89
imp 34589 34596
imp 34597 89
imp 34598 119
imp 34583 34599
all 34600
= 3366 903
imp 34602 89
all 34603
imp 34604 89
= 3171 3752
imp 34606 89
all 34607
imp 34608 89
= 22335 5
imp 34610 89
all 34611
imp 34612 89
imp 34613 8135
imp 34609 34614
= 3720 5
imp 34616 89
all 34617
imp 34618 89
imp 123 34619
imp 8256 34620
all 34621
spec 140 542 4169
spec 34622 2078 34623
spec 34615 896 34624
mp 8124 34625 21242
mp 34340 34626 4169
mp 34605 4169 34627
spec 34601 127 34628
spec 34568 17 34629
mp 34539 34630 4169
mp 34527 34631 4169
subst 4367 127 17 34632 9951
subst 34515 17 127 34633 12490
subst 34462 1069 142 34514 34634
= 8112 30502
imp 34636 89
all 34637
imp 34638 89
+ 30507 542
= 3732 34640
imp 34641 89
all 34642
imp 34643 89
imp 34644 89
imp 34639 34645
imp 34646 89
= 8125 34290
imp 34648 89
all 34649
imp 34650 89
+ 34295 549
= 3967 34652
imp 34653 89
all 34654
imp 34655 89
imp 34656 89
imp 34651 34657
imp 34658 89
= 7 34290
imp 34660 89
all 34661
imp 34662 89
+ 34295 5
= 3967 34664
imp 34665 89
all 34666
imp 34667 89
imp 34668 89
imp 34663 34669
imp 34670 89
imp 34671 24086
imp 34659 34672
= 184 34357
imp 34674 89
all 34675
imp 34676 89
+ 34362 17
= 4214 34678
imp 34679 89
all 34680
imp 34681 89
imp 34682 89
imp 34677 34683
imp 34684 89
= 7 34357
imp 34686 89
all 34687
imp 34688 89
+ 34362 5
= 4214 34690
imp 34691 89
all 34692
imp 34693 89
imp 34694 89
imp 34689 34695
imp 34696 89
imp 34697 119
imp 34685 34698
all 34699
* 313 4214
s 34701
= 184 34702
imp 34703 89
all 34704
imp 34705 89
* 1 34702
+ 34707 17
= 4417 34708
imp 34709 89
all 34710
imp 34711 89
imp 34712 89
imp 34706 34713
imp 34714 89
= 7 34702
imp 34716 89
all 34717
imp 34718 89
+ 34707 5
= 4417 34720
imp 34721 89
all 34722
imp 34723 89
imp 34724 89
imp 34719 34725
imp 34726 89
imp 34727 119
imp 34715 34728
all 34729
all 34730
= 4617 492
imp 34732 89
all 34733
imp 34734 89
imp 34735 89
imp 490 34736
imp 34737 89
= 4617 647
imp 34739 89
all 34740
imp 34741 89
imp 34742 89
imp 646 34743
imp 34744 89
imp 34745 119
imp 34738 34746
all 34747
all 34748
all 34749
spec 660 3179 4169
spec 34750 956 34751
spec 34731 2078 34752
spec 34700 394 34753
spec 34673 9038 34754
mp 34647 34755 4169
mp 34233 34756 4169
subst 24086 9038 142 34635 34757
intro 34758
mp 34248 4169 4169
intro 34760
intro 34761
mp 34250 4169 34762
intro 34763
dne 34764
mp 34248 34759 34765
intro 34766
mp 34233 4169 4169
intro 34768
intro 34769
mp 34250 4169 34770
intro 34771
dne 34772
mp 34233 34767 34773
intro 34774
mp 34251 4169 4169
intro 34776
intro 34777
mp 34253 4169 34778
intro 34779
dne 34780
mp 34251 34775 34781
intro 34782
mp 34253 4169 6484
intro 34784
dne 34785
mp 944 34783 34786
intro 34787
mp 34254 4169 4169
intro 34789
intro 34790
mp 34256 4169 34791
intro 34792
dne 34793
mp 34254 34788 34794
intro 34795
mp 941 4169 4169
intro 34797
intro 34798
mp 34256 4169 34799
intro 34800
dne 34801
mp 941 34796 34802
intro 34803
mp 34257 34804 4169
mp 34461 4169 34805
intro 34806
gen 34807
mp 34259 4169 34808
intro 34809
dne 34810
mp 10024 4169 34811
intro 34812
gen 34813
mp 34262 34460 34814
intro 34815
dne 34816
mp 10008 4169 34817
intro 34818
gen 34819
mp 34220 34221 34820
intro 34821
dne 34822
mp 37 4169 34823
intro 34824
gen 34825
mp 34217 34218 34826
intro 34827
dne 34828
intro 34829
intro 34830
gen 34831
gen 34832
intro 34833
intro 34834
gen 34835
mp 34065 34215 34836
mp 33987 34031 34837
intro 34838
intro 34839
intro 34840
intro 34841
intro 34842
gen 34843
gen 34844
gen 34845
gen 34846
gen 34847
gen 34848
gen 34849
mp 1013 33981 34850
intro 34851
mp 844 34852 9981
intro 34853
mp 827 34854 14032
intro 34855
mp 817 34856 10191
intro 34857
mp 779 34858 13905
intro 34859
mp 746 34860 23223
intro 34861
mp 694 34862 23886
intro 34863
mp 661 34864 24030
intro 34865
mp 642 34866 24073
intro 34867
mp 637 34868 24262
intro 34869
mp 612 34870 24586
intro 34871
mp 590 34872 24602
intro 34873
mp 587 34874 24625
intro 34875
mp 582 34876 25011
intro 34877
mp 519 34878 25801
intro 34879
mp 486 34880 26686
intro 34881
mp 473 34882 27032
intro 34883
mp 442 34884 27566
intro 34885
mp 431 34886 28234
intro 34887
mp 385 34888 28295
intro 34889
mp 377 34890 29068
intro 34891
mp 368 34892 29074
intro 34893
mp 366 34894 29140
intro 34895
mp 360 34896 29171
intro 34897
mp 331 34898 29375
intro 34899
mp 312 34900 29578
intro 34901
mp 290 34902 29641
intro 34903
mp 283 34904 29719
intro 34905
mp 280 34906 29752
intro 34907
mp 267 34908 29801
intro 34909
mp 251 34910 29804
intro 34911
= 236 235
= 235 8921
imp 34914 13013
imp 4143 34915
= 8921 236
imp 34917 767
imp 2503 34918
all 34919
spec 241 5 4169
spec 34920 17 34921
spec 34916 1 34922
mp 405 34923 32440
* 127 6
= 1 34925
refl 235
law 34927
subst 34926 235 236 4169 34928
mp 34913 34924 34929
subst 1399 5 17 34930 8156
mp 37 4169 34931
intro 34932
imp 147 30905
imp 6239 30907
all 34935
spec 241 17 4169
spec 34936 5 34937
spec 34934 1 34938
mp 132 34939 4169
mp 237 34940 4169
mp 37 4169 34941
intro 34942
mp 32436 34933 34943
intro 34944
dne 34945
intro 34946
gen 34947
gen 34948
gen 34949
mp 245 34912 34950
intro 34951
= 28756 0
= 142 143
= 1 18878
refl 13330
law 34956
subst 34955 13330 127 13332 34957
subst 34954 0 1 10296 34958
subst 15422 128 17 4169 34959
intro 34960
= 29322 0
= 9690 0
imp 34963 206
spec 233 64 4169
spec 34964 1 34965
+ 1069 5
= 34967 1
= 1 29456
mulS 1 5
law 34970
refl 28756
law 34972
subst 34969 28756 29322 34971 34973
subst 34968 28756 0 4169 34974
mp 34962 34966 34975
mp 206 34961 34976
intro 34977
+ 34925 28756
+ 34925 0
= 34979 34980
+ 1 29456
= 34982 9928
= 29456 0
imp 34983 34984
+ 1 29461
= 34986 13
= 29461 5
imp 34987 34988
all 34989
spec 46 28756 4169
spec 34990 0 34991
spec 34985 34925 34992
* 142 183
+ 34994 29456
= 34995 1
* 128 6
* 15200 183
= 34998 1
* 17 6
* 127 183
= 35001 1
+ 34994 0
= 1 35003
add0 34925
law 35005
refl 34980
law 35007
subst 35004 34980 34925 35006 35008
= 1 34994
refl 34925
law 35011
subst 35010 34925 35000 4169 35012
subst 35002 34925 34980 35009 35013
= 34998 33423
refl 34997
law 35016
subst 35015 128 17 4169 35017
subst 34999 35000 34980 35014 35018
+ 9038 127
+ 64 35020
+ 1 35021
= 1 34998
* 14862 18861
* 6777 20425
= 35025 1
+ 1 64
+ 35027 35020
+ 27852 1
+ 5 9690
= 35029 35030
spec 22 64 25176
spec 35031 35020 35032
* 1 18861
* 127 18861
+ 35034 35035
* 5 20425
* 142 20425
+ 35037 35038
= 35039 1
+ 35027 35035
+ 27852 35038
= 35042 35029
= 35038 1
+ 127 9038
spec 14482 9038 14483
+ 26004 163
+ 12148 161
= 35048 1
+ 127 163
+ 142 161
= 35051 143
refl 35050
law 35053
subst 35052 163 9038 9085 35054
= 35048 18851
spec 53 127 4169
refl 35047
law 35058
subst 35056 26004 127 35057 35059
subst 35049 35050 35045 35055 35060
* 142 246
+ 12148 1620
= 35062 35063
spec 27919 51 27920
spec 35064 5 35065
subst 35044 35047 35045 35061 35066
subst 35044 35045 35020 35046 35067
refl 35041
law 35069
subst 35043 35035 35020 35068 35070
+ 1 35038
= 35039 35072
= 35037 1
+ 52 64
+ 25226 1069
+ 1 1069
= 35076 35077
refl 35075
law 35079
subst 35078 52 1 25286 35080
spec 25293 5 25294
subst 35074 35075 35027 35081 35082
refl 35036
law 35084
subst 35073 35034 35027 35083 35085
subst 35040 35041 35028 35071 35086
* 6777 1
+ 59 1620
= 35088 35089
spec 79 127 25304
spec 35090 18861 35091
subst 35026 35036 35028 35087 35092
subst 35026 35028 35022 35033 35093
* 14862 6
* 6777 183
= 35096 35088
refl 35095
law 35098
subst 35097 6 18861 27623 35099
spec 14482 1 14483
subst 35015 128 14862 35101 35017
subst 34999 35095 35024 35100 35102
subst 34999 35024 35022 35094 35103
subst 35023 34997 35022 35104 35017
+ 35020 35027
+ 945 142
+ 35107 27852
= 35108 1
+ 64 127
+ 1 35110
+ 9038 35111
+ 1069 142
+ 5 35113
+ 945 35114
= 35115 1
+ 9038 35110
+ 1 35117
+ 945 35113
+ 5 35119
= 35120 8
+ 945 9690
+ 1069 18697
= 35122 35123
spec 28025 64 28026
spec 35124 127 35125
refl 35118
law 35127
subst 35121 35117 35021 35126 35128
spec 28025 1 28026
spec 27073 35110 35130
subst 35116 35118 35022 35129 35131
+ 127 35027
+ 9038 35133
+ 142 27852
+ 945 35135
= 35136 18697
= 35135 1
+ 127 64
+ 1 35139
+ 142 1069
+ 5 35141
= 35142 8
spec 14482 64 14483
refl 35140
law 35145
subst 35143 35139 35110 35144 35146
spec 20475 64 25624
subst 35138 35140 35111 35147 35148
refl 35134
law 35150
subst 35137 35133 35111 35149 35151
+ 35107 1
+ 945 143
= 35153 35154
+ 2086 5
+ 35156 1
= 35157 28021
all 35158
spec 23 9038 4169
spec 35159 127 35160
spec 35155 35027 35161
subst 35109 35134 35112 35152 35162
subst 35109 35112 35022 35132 35163
+ 35020 28756
+ 35107 29456
= 35166 35153
= 29456 1
= 29456 59
subst 35169 6 18861 27623 34973
subst 35168 35034 35027 35083 35170
refl 35165
law 35172
subst 35167 28756 35027 35171 35173
= 34995 34982
= 34994 1
= 34994 1620
subst 35177 6 18861 27623 35012
subst 35176 35035 35020 35068 35178
refl 34979
law 35180
subst 35175 34925 35020 35179 35181
subst 34996 35165 35106 35174 35182
subst 34996 35106 35022 35164 35183
subst 34996 35022 34997 35105 35184
subst 34996 34997 34980 35019 35185
mp 34981 34993 35186
mp 34953 34978 35187
mp 10008 4169 35188
intro 35189
gen 35190
mp 131 4169 35191
intro 35192
dne 35193
intro 35194
intro 35195
gen 35196
gen 35197
gen 35198
mp 242 34952 35199
intro 35200
+ 5 208
= 35202 0
= 208 0
imp 35203 35204
imp 232 35205
all 35206
= 9928 0
imp 35208 2638
ind 232
mp 35209 35210 13976
= 9 0
nz 8
law 35213
s 18
= 35215 1
+ 17 6
= 1 35217
addS 5 1
law 35219
refl 35202
law 35221
subst 35218 35202 9 35220 35222
subst 35216 35202 0 4169 35223
mp 35212 35214 35224
intro 35225
dne 35226
intro 35227
intro 35228
gen 35229
mp 35207 35211 35230
gen 35231
mp 234 35201 35232
intro 35233
spec 21237 1 21238
spec 12979 5 35235
spec 22264 1 22265
mp 123 35237 4169
mp 202 35238 4169
mp 201 35236 35239
mp 219 35240 4169
mp 23274 23275 35241
intro 35242
dne 35243
intro 35244
intro 35245
gen 35246
gen 35247
mp 230 35234 35248
intro 35249
mp 207 29071 4169
spec 1292 1 4169
+ 591 5
= 35253 1
= 1 148
refl 150
law 35256
subst 35255 150 17 4169 35257
subst 1501 17 150 35258 14015
= 35253 143
+ 51 14862
+ 127 208
+ 142 6
= 1 35263
= 35263 1
+ 142 18861
= 35266 1
+ 51 15200
= 35268 246
refl 20471
law 35270
subst 35269 128 14862 35101 35271
+ 142 246
+ 51 143
= 35273 35274
spec 25616 51 25617
spec 35275 1 35276
subst 35267 20471 35261 35272 35277
= 35263 143
refl 35262
law 35280
subst 35279 208 246 18035 35281
subst 35265 20470 35261 35278 35282
subst 35264 35262 35261 35283 35281
+ 18837 1
+ 18839 5
= 35286 1
+ 18839 1
= 35288 35274
spec 27086 127 27087
spec 35289 1 35290
subst 35287 20471 35261 35272 35291
= 35253 13
refl 695
law 35294
subst 35293 313 18837 18890 35295
subst 35254 35285 35261 35292 35296
subst 35254 35261 35262 35284 35297
subst 35260 208 5 15776 35298
subst 35254 150 17 35259 35299
mp 12970 35252 35300
intro 35301
mp 1294 4169 35302
intro 35303
gen 35304
mp 211 35251 35305
intro 35306
dne 35307
mp 12973 4169 35308
intro 35309
= 127 128
subst 35311 0 1 10296 20211
subst 10043 25 5 4169 35312
mp 37 4169 35313
intro 35314
dne 35315
mp 12973 4169 35316
intro 35317
mp 207 35310 35318
intro 35319
dne 35320
mp 12973 4169 35321
intro 35322
gen 35323
mp 122 4169 35324
intro 35325
dne 35326
intro 35327
intro 35328
gen 35329
gen 35330
mp 226 35250 35331
intro 35332
= 8 183
imp 35334 89
all 35335
imp 35336 89
imp 1160 35337
all 35338
imp 221 35339
all 35340
imp 112 89
imp 35342 1479
all 35343
ind 221
mp 112 4169 10344
intro 35346
dne 35347
intro 35348
gen 35349
mp 35344 35345 35350
spec 189 17 32054
spec 32437 1 4169
imp 665 13676
spec 190 17 4169
spec 35354 1 35355
mp 136 35356 4169
subst 13648 208 5 15776 35357
mp 12973 4169 35358
intro 35359
mp 302 35353 35360
mp 294 35352 35361
subst 29443 208 5 15776 35362
mp 12881 4169 35363
intro 35364
gen 35365
mp 211 35251 35366
intro 35367
dne 35368
mp 35337 4169 35369
intro 35370
spec 112 6 4169
subst 29381 0 1 10296 35372
mp 35337 4169 35373
intro 35374
mp 207 35371 35375
intro 35376
dne 35377
intro 35378
gen 35379
intro 35380
gen 35381
mp 35341 35351 35382
mp 222 35333 35383
intro 35384
imp 35204 89
= 6 208
imp 35387 89
all 35388
imp 35389 89
imp 35386 35390
imp 213 35391
all 35392
= 0 208
imp 35394 89
all 35395
imp 35396 89
imp 2647 35397
ind 213
dne 17380
intro 35400
mp 35398 35399 35401
= 208 208
spec 35388 1 4169
refl 208
law 35405
mp 35403 35404 35406
intro 35407
intro 35408
intro 35409
gen 35410
mp 35393 35402 35411
mp 214 35385 35412
intro 35413
mp 201 35236 4169
spec 125 1 4169
spec 124 5 35416
subst 1399 5 1 4169 8156
mp 1205 35417 35418
mp 219 35415 35419
mp 23274 23275 35420
intro 35421
intro 35422
gen 35423
gen 35424
mp 205 35414 35425
intro 35426
nz 1
law 35428
= 35202 14401
+ 1 6
= 35431 9928
= 6 0
imp 35432 35433
+ 1 183
= 35435 13
= 183 5
imp 35436 35437
all 35438
spec 46 208 4169
spec 35439 0 35440
spec 35434 5 35441
= 35217 1
= 1 20205
refl 14401
law 35445
subst 35444 14401 5 14403 35446
subst 27594 5 14401 35447 4169
+ 17 18861
= 35449 1
spec 33285 1 33286
subst 35450 26598 27591 27601 35451
= 35217 25
subst 35453 208 246 18035 35222
subst 35443 26597 27591 35452 35454
subst 35443 27591 7 27628 35455
subst 35443 7 14401 35448 35456
mp 35430 35442 35457
mp 35204 35429 35458
mp 89 4169 35459
intro 35460
gen 35461
mp 194 4169 35462
intro 35463
dne 35464
intro 35465
gen 35466
mp 197 35427 35467
intro 35468
spec 13707 1 4169
+ 313 5
= 35471 208
= 1 150
refl 25
law 35474
subst 35473 25 5 4169 35475
subst 1399 5 25 35476 8156
= 35471 1
+ 51 42
s 25
s 150
= 1 35481
= 35481 1
+ 42 51
+ 14831 51
= 35485 1
+ 1 20425
spec 26599 17 26601
+ 1 20444
+ 5 18872
= 35490 8
refl 35489
law 35492
subst 35491 20444 20425 20445 35493
+ 14831 1
= 35495 25458
spec 22 17 25176
spec 35496 51 35497
subst 35486 35489 35487 35494 35498
subst 35486 35487 35479 35488 35499
s 42
= 1 35485
+ 42 0
s 35503
+ 14831 0
s 35505
= 35506 208
add0 42
law 35508
refl 35504
law 35510
subst 35507 35503 42 35509 35511
addS 42 0
law 35513
subst 35486 35504 35501 35512 35514
refl 35484
law 35516
subst 35502 35484 35501 35515 35517
= 35481 208
refl 35480
law 35520
subst 35519 25 42 14865 35521
subst 35483 35501 35484 35518 35522
subst 35483 35484 35479 35500 35523
subst 35482 35480 35479 35524 35521
+ 18837 5
= 35526 1
+ 51 150
= 35528 246
refl 27603
law 35530
subst 35529 25 42 14865 35531
= 35285 20471
spec 27086 17 27087
spec 35533 1 35534
subst 35527 27603 35479 35532 35535
= 35471 13
refl 184
law 35538
subst 35537 183 20425 20459 35539
subst 35478 27602 35479 35536 35540
subst 35478 35479 35480 35525 35541
subst 35472 25 5 35477 35542
mp 185 35470 35543
intro 35544
mp 13709 4169 35545
intro 35546
gen 35547
mp 122 4169 35548
intro 35549
dne 35550
intro 35551
gen 35552
gen 35553
mp 191 35469 35554
intro 35555
spec 145 1 4169
+ 128 5
= 35558 18
= 15321 128
= 15200 127
imp 35560 35561
= 22755 8
= 22754 5
imp 35563 35564
all 35565
spec 40 128 4169
spec 35566 17 35567
spec 35562 5 35568
+ 15200 17
= 35570 1
+ 1 14831
+ 148 5
= 1 35573
= 35573 1
+ 15119 5
= 35576 1
+ 5 14862
spec 32 127 25476
+ 17 15200
= 35580 25
refl 25458
law 35582
subst 35581 128 14862 35101 35583
+ 15119 1
+ 17 143
= 35585 35586
spec 25134 127 25135
spec 35587 1 35588
subst 35577 25458 35578 35584 35589
subst 35577 35578 35572 35579 35590
= 35573 13
refl 174
law 35593
subst 35592 150 14831 15144 35594
subst 35575 35495 35572 35591 35595
subst 35574 174 35572 35596 35594
+ 14862 5
+ 6777 17
= 35599 1
+ 1 150
+ 5 148
= 35602 8
refl 35601
law 35604
subst 35603 150 14831 15144 35605
+ 6777 1
= 35607 20474
spec 22 127 25176
spec 35608 5 35609
subst 35600 35601 35572 35606 35610
= 35570 42
refl 35558
law 35613
subst 35612 128 14862 35101 35614
subst 35571 35598 35572 35611 35615
subst 35571 35572 174 35597 35616
subst 35571 174 18 4169 35617
mp 35559 35569 35618
mp 129 35557 35619
intro 35620
mp 147 4169 35621
intro 35622
gen 35623
mp 177 4169 35624
intro 35625
dne 35626
intro 35627
gen 35628
gen 35629
gen 35630
mp 182 35556 35631
intro 35632
= 9791 161
imp 35634 89
all 35635
imp 35636 89
= 18791 2326
imp 35638 89
all 35639
imp 35640 89
+ 9038 1620
+ 2326 35642
= 35643 161
spec 35639 35642 4169
+ 945 64
+ 9043 35646
= 35647 2246
= 1 10820
refl 505
law 35650
subst 35649 505 142 4169 35651
subst 3046 142 505 35652 8164
* 10820 5
+ 945 35654
+ 9043 35655
* 10820 1
= 35656 35657
= 1 15200
refl 128
law 35660
subst 35659 128 17 4169 35661
subst 1501 17 128 35662 14015
= 35656 1
+ 9038 2086
+ 9143 35665
+ 64 35666
* 505 128
* 10820 15200
= 1 35669
= 35669 1
+ 5 394
* 35672 14862
+ 17 542
* 35674 6777
= 35675 1
+ 64 9038
+ 9143 2086
+ 35677 35678
+ 1069 945
+ 2126 12270
+ 35680 35681
= 35682 1
+ 9038 35678
+ 64 35684
+ 945 35681
+ 1069 35686
= 35687 9690
+ 945 25105
+ 2126 18697
= 35689 35690
spec 28025 9143 28026
spec 35691 2086 35692
refl 35685
law 35694
subst 35688 35684 35666 35693 35695
+ 35680 1
= 35697 35123
spec 25951 9038 25952
spec 35698 35678 35699
subst 35683 35685 35667 35696 35700
* 5 14862
* 394 14862
+ 35702 35703
* 17 6777
* 542 6777
+ 35705 35706
= 35707 1
+ 35677 35703
+ 35680 35706
= 35710 35697
= 35706 1
+ 1588 2326
+ 8710 9043
= 35714 1
+ 9143 2326
+ 2126 9043
= 35717 25105
refl 35716
law 35719
subst 35718 2326 2086 9049 35720
+ 1 9043
= 35714 35722
refl 35713
law 35724
subst 35723 1588 9143 9297 35725
subst 35715 35716 35678 35721 35726
* 542 8
+ 8710 2719
= 35728 35729
spec 15597 1 15598
spec 35730 127 35731
subst 35712 35713 35678 35727 35732
refl 35709
law 35734
subst 35711 35703 35678 35733 35735
+ 1 35706
= 35707 35737
= 35705 1
+ 59 9038
+ 69 945
= 35741 18698
refl 35740
law 35743
subst 35742 59 64 11615 35744
spec 25242 1 25243
spec 72 127 35746
subst 35739 35740 35677 35745 35747
refl 35704
law 35749
subst 35738 35702 35677 35748 35750
subst 35708 35709 35679 35736 35751
* 35674 1
+ 70 2719
= 35753 35754
* 150 1
+ 268 59
= 35756 35757
all 35758
spec 80 5 4169
spec 35759 394 35760
spec 35755 14862 35761
subst 35676 35704 35679 35752 35762
subst 35676 35679 35667 35701 35763
* 35672 128
* 35674 15200
= 35766 35753
refl 35765
law 35768
subst 35767 128 14862 35101 35769
* 1 15200
= 35669 35771
spec 14931 5 14932
refl 35668
law 35774
subst 35772 505 35672 35773 35775
subst 35671 35765 35673 35770 35776
subst 35671 35673 35667 35764 35777
subst 35670 35668 35667 35778 35775
+ 9143 9038
+ 64 35780
+ 2086 35781
+ 2126 945
+ 1069 35783
+ 12270 35784
= 35785 1
+ 2086 35780
+ 64 35787
+ 12270 35783
+ 1069 35789
= 35790 9690
= 35789 1
+ 2086 9038
+ 9143 35793
+ 12270 945
+ 2126 35795
= 35796 25105
+ 12270 1
+ 1 12270
= 35798 35799
spec 15 2086 4169
spec 35800 9038 35801
refl 35794
law 35803
subst 35797 35793 35665 35802 35804
+ 12270 25105
+ 2126 35798
= 35806 35807
+ 9347 8
+ 9347 1
+ 5 35810
= 35809 35811
all 35812
spec 34 2086 4169
spec 35813 9143 35814
spec 35808 9038 35815
subst 35792 35794 35666 35805 35816
refl 35788
law 35818
subst 35791 35787 35666 35817 35819
+ 12270 9690
+ 1069 35798
= 35821 35822
spec 35813 64 35814
spec 35823 35780 35824
subst 35786 35788 35667 35820 35825
* 505 1
+ 9038 35827
+ 2086 35828
+ 12270 35655
= 35830 35798
= 35655 1
+ 64 9143
+ 9038 35833
+ 1069 2126
+ 945 35835
= 35836 1
+ 9038 9143
+ 64 35838
+ 945 2126
+ 1069 35840
= 35841 9690
spec 18699 9143 18700
refl 35839
law 35844
subst 35842 35838 35780 35843 35845
spec 35124 9143 35125
subst 35837 35839 35781 35846 35847
= 35655 18697
= 35654 1
* 35672 1
* 35674 5
= 35852 1
+ 59 1588
+ 69 8710
= 35855 1
+ 64 1588
+ 1069 8710
= 35858 9690
refl 35857
law 35860
subst 35859 1588 9143 9297 35861
= 35855 15566
refl 35854
law 35864
subst 35863 59 64 11615 35865
subst 35856 35857 35833 35862 35866
spec 35755 1 35761
subst 35853 35854 35833 35867 35868
= 35654 64
refl 35827
law 35871
subst 35870 505 35672 35773 35872
subst 35850 35851 35833 35869 35873
refl 35828
law 35875
subst 35849 35827 35833 35874 35876
subst 35832 35834 35781 35848 35877
refl 35829
law 35879
subst 35831 35828 35781 35878 35880
+ 1 35655
= 35656 35882
+ 2326 35828
refl 35884
law 35885
subst 35883 2326 2086 9049 35886
subst 35664 35829 35782 35881 35887
subst 35664 35782 35667 35826 35888
subst 35664 35667 35668 35779 35889
subst 35658 128 17 35663 35890
subst 35648 505 142 35653 35891
mp 35644 35645 35892
intro 35893
mp 35641 4169 35894
intro 35895
gen 35896
mp 131 4169 35897
intro 35898
dne 35899
mp 35637 4169 35900
intro 35901
gen 35902
mp 146 4169 35903
intro 35904
dne 35905
intro 35906
intro 35907
gen 35908
gen 35909
gen 35910
gen 35911
mp 173 35633 35912
intro 35913
+ 20418 1
= 35915 148
imp 35916 89
all 35917
imp 35918 89
+ 2329 1
= 35920 20418
imp 35921 89
all 35922
imp 35923 89
+ 20418 8
= 35925 148
spec 35922 8 4169
+ 2329 18
= 35928 14862
+ 10820 1
= 35928 35930
= 35928 1
+ 5 20466
+ 1 35933
+ 505 128
+ 10820 15200
= 1 35936
= 35936 1
+ 35672 14862
+ 35674 6777
= 35940 1
+ 1 20466
+ 5 35942
spec 32 20466 25476
+ 394 14862
+ 5 35945
+ 542 6777
+ 17 35947
= 35948 25
= 35947 1
+ 1 20418
+ 5 2329
= 35952 8
spec 14931 127 14932
refl 35951
law 35955
subst 35953 20418 20466 35954 35956
+ 549 8
+ 5 3366
= 35958 35959
all 35960
spec 34 394 4169
spec 35961 1 35962
spec 14822 127 35963
subst 35950 35951 35942 35957 35964
refl 35946
law 35966
subst 35949 35945 35942 35965 35967
+ 35674 1
+ 17 2669
= 35969 35970
spec 25134 394 25135
spec 35971 14862 35972
subst 35941 35946 35943 35968 35973
subst 35941 35943 35934 35944 35974
+ 35672 128
+ 35674 15200
= 35977 35969
refl 35976
law 35979
subst 35978 128 14862 35101 35980
+ 1 15200
= 35936 35982
refl 35935
law 35984
subst 35983 505 35672 35773 35985
subst 35938 35976 35939 35981 35986
subst 35938 35939 35934 35975 35987
subst 35937 35935 35934 35988 35985
+ 20466 13
+ 142 542
+ 35991 15266
= 35992 1
+ 1 35672
+ 127 35994
+ 5 35674
+ 142 35996
= 35997 1
+ 127 35672
+ 1 35999
+ 142 35674
+ 5 36001
= 36002 8
+ 142 25
= 36004 35586
spec 25616 5 25617
spec 36005 394 36006
refl 36000
law 36008
subst 36003 35999 35933 36007 36009
spec 20475 35672 25624
subst 35998 36000 35934 36010 36011
+ 394 13
+ 127 36013
+ 542 15266
+ 142 36015
= 36016 143
= 36015 1
+ 1 505
+ 5 10820
= 36020 8
refl 36019
law 36022
subst 36021 505 35672 35773 36023
spec 14822 5 35963
subst 36018 36019 35994 36024 36025
refl 36014
law 36027
subst 36017 36013 35994 36026 36028
+ 35991 1
+ 142 2669
= 36030 36031
= 15332 25613
all 36033
spec 23 127 4169
spec 36034 394 36035
spec 36032 13 36036
subst 35993 36014 35995 36029 36037
subst 35993 35995 35934 36012 36038
+ 20466 8
+ 35991 18
= 36041 36030
refl 36040
law 36043
subst 36042 8 13 15288 36044
+ 1 18
= 35928 36046
refl 35925
law 36048
subst 36047 20418 20466 35954 36049
subst 35932 36040 35990 36045 36050
subst 35932 35990 35934 36039 36051
subst 35932 35934 35935 35989 36052
subst 35931 128 17 35663 36053
subst 35929 505 142 35653 36054
mp 35926 35927 36055
intro 36056
mp 35924 4169 36057
intro 36058
gen 36059
mp 131 4169 36060
intro 36061
dne 36062
mp 35919 4169 36063
intro 36064
gen 36065
mp 146 4169 36066
intro 36067
dne 36068
intro 36069
intro 36070
gen 36071
gen 36072
gen 36073
gen 36074
mp 160 35914 36075
intro 36076
= 20473 17
spec 13694 8 4169
+ 394 18
= 36080 1
= 36080 13
= 1 22754
subst 36083 15200 127 4169 22872
subst 4367 127 15200 36084 9951
+ 1 6777
+ 22754 5
= 1 36087
= 36087 1
+ 6778 5
= 36090 1
+ 5 13817
spec 32 142 25476
+ 17 505
= 36094 25
spec 14591 1 14592
refl 20474
law 36097
subst 36095 143 13817 36096 36098
+ 6778 1
+ 17 2518
= 36100 36101
spec 25134 142 25135
spec 36102 1 36103
subst 36091 20474 36092 36099 36104
subst 36091 36092 36086 36093 36105
= 36087 13
spec 14591 5 14592
refl 15321
law 36109
subst 36107 15200 6777 36108 36110
subst 36089 35607 36086 36106 36111
subst 36088 15321 36086 36112 36110
+ 142 13
+ 394 15266
= 36115 1
+ 5 22754
= 36117 8
refl 35982
law 36119
subst 36118 15200 6777 36108 36120
spec 14823 1 14824
spec 25615 5 36122
subst 36116 35982 36086 36121 36123
= 36080 2518
refl 20473
law 36126
subst 36125 8 13 15288 36127
subst 36081 36114 36086 36124 36128
subst 36081 36086 15321 36113 36129
subst 36082 15200 127 36085 36130
subst 36081 128 17 35663 36131
mp 36078 36079 36132
intro 36133
mp 13696 4169 36134
intro 36135
gen 36136
mp 131 4169 36137
intro 36138
dne 36139
mp 2503 4169 36140
intro 36141
gen 36142
mp 131 4169 36143
intro 36144
dne 36145
intro 36146
intro 36147
gen 36148
gen 36149
gen 36150
mp 141 36077 36151
intro 36152
= 14401 1
spec 121 0 4169
= 20205 1
subst 36156 5 1 4169 14403
mp 36154 36155 36157
intro 36158
intro 36159
gen 36160
gen 36161
mp 126 36153 36162
intro 36163
= 18008 208
spec 115 51 4169
= 1 6
subst 36167 208 246 18035 35406
subst 18013 246 208 36168 18010
mp 36165 36166 36169
intro 36170
gen 36171
mp 118 36164 36172
intro 36173
spec 110 1 4169
mp 3 36175 13512
intro 36176
gen 36177
mp 113 36174 36178
intro 36179
= 9928 1
spec 105 0 4169
mp 36181 36182 18018
intro 36183
gen 36184
mp 108 36180 36185
intro 36186
* 1 0
= 36188 0
spec 100 0 4169
mul0 1
law 36191
mp 36189 36190 36192
intro 36193
gen 36194
mp 103 36187 36195
intro 36196
spec 95 1 4169
mp 56 36198 17950
intro 36199
gen 36200
mp 98 36197 36201
intro 36202
spec 90 51 4169
mp 53 36204 25286
intro 36205
gen 36206
mp 93 36203 36207
intro 36208
* 69 208
* 17 236
= 36210 36211
imp 84 36212
all 36213
* 59 0
* 5 36188
= 36215 36216
ind 84
* 69 0
= 36219 1
= 10359 70
= 1 13962
refl 36188
law 36223
subst 36222 36188 0 36192 36224
refl 13962
law 36226
subst 36221 0 36188 36225 36227
= 1 10359
mul0 5
law 36230
subst 36229 13962 0 36231 36227
subst 6500 13962 36216 36228 36232
mul0 59
law 36234
subst 36220 0 36216 36233 36235
mp 36217 36218 36236
* 378 6
= 36238 1
+ 82 69
* 378 5
+ 36241 378
= 36242 1
+ 83 69
+ 28240 378
= 36245 1
+ 59 5
* 17 36247
+ 69 17
* 127 36249
= 36250 268
= 1 35000
mulS 5 1
law 36253
refl 236
law 36255
subst 36252 236 36247 36254 36256
refl 36248
law 36258
subst 36251 36247 236 36257 36259
= 1 36250
* 127 818
+ 28240 268
= 36262 36263
spec 26016 59 26017
spec 36264 5 36265
subst 36261 36248 36244 36266 36259
subst 36246 36248 36211 36260 36267
= 36242 27407
refl 36240
law 36270
subst 36269 82 83 4169 36271
subst 36243 36244 36211 36268 36272
mulS 69 1
law 36274
subst 36239 36240 36211 36273 36275
intro 36276
gen 36277
mp 36214 36237 36278
gen 36279
gen 36280
mp 87 36209 36281
intro 36282
* 3463 5
= 36284 1
* 1 18
* 5 3463
= 36287 1
+ 2552 64
+ 9038 1069
= 36290 1
+ 70 64
+ 163 1069
= 36293 800
spec 66 1 4169
spec 65 5 36295
refl 36292
law 36297
subst 36294 64 59 36296 36298
= 36290 35077
spec 65 17 36295
refl 36289
law 36302
subst 36300 2552 70 36301 36303
subst 36291 36292 77 36299 36304
* 5 128
+ 9038 59
= 36306 36307
spec 73 17 25278
spec 36308 5 36309
subst 36288 36289 77 36305 36310
* 3463 1
* 1 3463
= 36312 36313
spec 66 18 4169
spec 36314 1 36315
subst 36285 36286 77 36311 36316
gen 36317
gen 36318
gen 36319
mp 81 36283 36320
intro 36321
* 17 35202
+ 69 235
= 36323 36324
imp 72 36325
all 36326
* 5 9928
+ 59 13962
= 36328 36329
ind 72
* 17 14401
= 36332 1
= 69 1
+ 59 0
+ 69 0
= 36336 818
refl 36335
law 36338
subst 36337 0 13962 36232 36339
= 1 36336
add0 59
law 36342
subst 36341 36335 59 36343 36339
subst 36334 36335 36329 36340 36344
= 36332 70
refl 36328
law 36347
subst 36346 9928 1 18018 36348
subst 36333 59 36329 36345 36349
mp 36330 36331 36350
* 127 35217
= 36352 1
* 17 9
* 127 35215
= 36355 1
+ 68 17
* 127 18
+ 36358 127
= 36359 1
+ 71 17
+ 378 163
+ 36362 127
= 36363 1
+ 70 17
+ 69 36365
+ 163 127
+ 378 36367
= 36368 787
mulS 17 1
law 36370
subst 34926 235 36365 36371 34928
refl 36366
law 36373
subst 36369 36365 235 36372 36374
+ 36362 1
+ 378 800
= 36376 36377
+ 10010 1
+ 751 8
= 36379 36380
all 36381
spec 23 69 4169
spec 36382 70 36383
spec 36378 17 36384
subst 36364 36366 36324 36375 36385
= 36359 14862
refl 36357
law 36388
subst 36387 68 71 4169 36389
subst 36360 36361 36324 36386 36390
mulS 17 8
law 36392
subst 36356 36357 36324 36391 36393
= 36352 268
refl 36323
law 36396
subst 36395 35202 9 35220 36397
subst 36353 36354 36324 36394 36398
intro 36399
gen 36400
mp 36327 36351 36401
gen 36402
gen 36403
mp 75 36322 36404
intro 36405
= 236 29089
imp 65 36407
all 36408
= 36188 48
ind 65
= 13962 1
subst 36412 0 48 9959 36192
mp 36410 36411 36413
= 35000 1
= 36249 1
+ 64 5
* 6 17
= 1 36418
spec 62 1 4169
spec 61 5 36420
refl 29089
law 36422
subst 36419 29089 36417 36421 36423
= 36249 42
refl 36247
law 36426
subst 36425 59 64 4169 36427
subst 36416 36417 29089 36424 36428
subst 36415 36247 29089 36429 36254
intro 36430
gen 36431
mp 36409 36414 36432
gen 36433
mp 67 36406 36434
intro 36435
* 6 208
+ 236 208
= 36437 36438
imp 61 36439
all 36440
+ 36188 0
= 29207 36442
ind 61
= 29211 1
+ 13962 0
= 1 36446
add0 36188
law 36448
refl 36442
law 36450
subst 36447 36442 36188 36449 36451
subst 6500 36188 36442 36452 36225
subst 36445 0 36442 36453 29215
mp 36443 36444 36454
* 183 6
= 36456 1
+ 13722 183
= 36458 1
+ 60 6
+ 69 5
+ 36461 183
= 36462 1
+ 60 5
s 36464
+ 36461 17
s 36466
= 36467 1
+ 36247 1
s 36469
+ 36249 5
s 36471
= 36472 1
+ 36247 208
+ 36249 6
= 36475 35431
refl 36474
law 36477
subst 36476 36247 236 36257 36478
= 1 36475
addS 36247 1
law 36481
subst 36480 36474 36470 36482 36478
subst 36473 36474 36438 36479 36483
= 36467 208
+ 36461 1
+ 818 5
= 36486 36487
+ 475 1
+ 787 5
= 36489 36490
all 36491
spec 29 59 4169
spec 36492 1 36493
spec 36488 5 36494
refl 36465
law 36496
subst 36485 36464 36469 36495 36497
subst 36468 36470 36438 36484 36498
addS 60 5
law 36500
subst 36463 36465 36438 36499 36501
= 36458 35435
subst 36503 58 60 4169 29335
subst 36459 36460 36438 36502 36504
mulS 6 1
law 36506
subst 36457 29333 36438 36505 36507
intro 36508
gen 36509
mp 36441 36455 36510
gen 36511
mp 63 36436 36512
intro 36513
* 51 208
= 36515 208
imp 56 36516
all 36517
* 51 0
= 36519 0
ind 56
mul0 51
law 36522
mp 36520 36521 36523
* 51 6
= 36525 1
+ 55 51
+ 1952 51
= 36528 1
+ 55 0
s 36530
+ 1952 0
s 36532
= 36533 1
subst 18028 55 1 4169 18030
= 36533 208
add0 55
law 36537
refl 36531
law 36539
subst 36536 36530 55 36538 36540
subst 36534 17998 208 36535 36541
addS 55 0
law 36543
subst 36529 36531 208 36542 36544
mulS 51 1
law 36546
subst 36526 36527 208 36545 36547
intro 36548
gen 36549
mp 36518 36524 36550
mp 57 36514 36551
intro 36552
= 25226 1
+ 36188 1
+ 13962 5
= 36556 1
= 36556 13
refl 36555
law 36559
subst 36558 36188 0 36192 36560
subst 36557 2 1 13512 36561
mulS 1 0
law 36563
subst 36554 36555 1 36562 36564
gen 36565
mp 54 36553 36566
intro 36567
* 0 208
= 36569 0
imp 49 36570
all 36571
= 1227 0
ind 49
mp 36573 36574 33149
* 0 6
= 36576 1
+ 48 0
+ 3653 0
= 36579 1
add0 48
law 36581
subst 36580 48 0 4169 36582
mulS 0 1
law 36584
subst 36577 36578 0 36583 36585
intro 36586
gen 36587
mp 36572 36575 36588
mp 50 36568 36589
intro 36590
= 128 25
imp 36592 10008
= 143 8
imp 36594 12694
all 36595
spec 40 17 4169
spec 36596 5 36597
spec 36593 1 36598
= 150 1
= 14831 1
spec 14 5 18009
subst 36601 13 8 36602 4169
subst 36600 42 8 36603 14865
mp 36 36599 36604
intro 36605
gen 36606
gen 36607
gen 36608
mp 47 36591 36609
intro 36610
+ 17 208
= 36612 35202
imp 36613 37
imp 38 36614
all 36615
= 14401 9928
imp 36617 119
ind 38
subst 36156 9928 1 18018 4169
subst 768 14401 1 36620 35447
intro 36621
mp 36618 36619 36622
= 35480 9
inj 25 8
law 36625
+ 127 6
= 36627 1
subst 36628 35202 9 35220 4169
= 1 36627
addS 17 1
law 36631
refl 36612
law 36633
subst 36630 36612 35480 36632 36634
subst 35483 36612 9 36629 36635
mp 36624 36626 36636
mp 36 4169 36637
intro 36638
intro 36639
gen 36640
mp 36616 36623 36641
gen 36642
gen 36643
mp 41 36611 36644
intro 36645
+ 127 18
= 36647 1
+ 3463 5
= 36649 1
+ 15266 1
+ 15380 1
= 36652 25868
spec 25134 17 25135
spec 36653 1 36654
= 36649 13
spec 14863 5 14864
refl 19
law 36658
subst 36656 18 15266 36657 36659
subst 36650 36651 31 36655 36660
= 1 36649
+ 3463 1
= 36663 25867
spec 20492 5 20493
spec 36664 1 36665
subst 36662 19 20 36666 36659
subst 36648 19 31 36661 36667
gen 36668
gen 36669
gen 36670
mp 35 36646 36671
intro 36672
+ 17 13
+ 150 17
= 1 36675
spec 20492 1 20493
spec 25133 5 36677
refl 26
law 36679
subst 36676 26 36674 36678 36680
= 36647 128
refl 20
law 36683
subst 36682 8 13 15288 36684
subst 36648 36674 26 36681 36685
subst 36650 20 26 36686 36666
gen 36687
gen 36688
gen 36689
mp 30 36673 36690
intro 36691
+ 18 208
+ 17 35202
= 36693 36694
imp 21 36695
all 36696
+ 8 0
+ 5 9928
= 36698 36699
ind 21
+ 18 0
= 36702 1
= 18 25
= 1 14401
refl 9928
law 36706
subst 36705 9928 1 18018 36707
refl 8
law 36709
subst 36704 1 9928 36708 36710
add0 8
law 36712
subst 36703 8 36699 36711 36713
mp 36700 36701 36714
+ 3463 6
= 36716 1
s 19
s 36649
= 36719 1
s 20
s 36647
= 36722 1
+ 17 9
+ 127 35215
= 36725 128
refl 36724
law 36727
subst 36726 9 35202 35223 36728
= 1 36725
addS 17 8
law 36731
subst 36730 36724 36721 36732 36728
subst 36723 36724 36694 36729 36733
= 36719 208
refl 36718
law 36736
subst 36735 19 20 4169 36737
subst 36720 36721 36694 36734 36738
addS 18 1
law 36740
subst 36717 36718 36694 36739 36741
intro 36742
gen 36743
mp 36697 36715 36744
gen 36745
gen 36746
mp 24 36692 36747
intro 36748
= 35202 27586
imp 14 36750
all 36751
= 9928 2
ind 14
= 1 15322
refl 2
law 36756
subst 36755 2 1 13512 36757
subst 36154 1 2 36758 18018
mp 36753 36754 36759
s 13
= 1 27589
spec 11 1 4169
spec 10 5 36763
subst 36762 27586 36761 36764 27634
= 35215 208
refl 9
law 36767
subst 36766 8 13 4169 36768
subst 35216 36761 27586 36765 36769
subst 35443 9 27586 36770 35220
intro 36771
gen 36772
mp 36752 36760 36773
gen 36774
mp 16 36749 36775
intro 36776
+ 6 208
s 35202
= 36778 36779
imp 10 36780
all 36781
+ 208 0
= 36783 18014
ind 10
+ 6 0
= 36786 1
subst 35387 1 9928 36708 35406
add0 208
law 36789
subst 36787 208 18014 36788 36790
mp 36784 36785 36791
+ 183 6
= 36793 1
s 7
s 27592
= 36796 1
s 9
s 35215
= 36799 208
refl 36798
law 36801
subst 36800 9 35202 35223 36802
= 36796 208
refl 36795
law 36805
subst 36804 7 9 4169 36806
subst 36797 36798 36779 36803 36807
addS 6 1
law 36809
subst 36794 36795 36779 36808 36810
intro 36811
gen 36812
mp 36782 36792 36813
gen 36814
mp 12 36777 36815
intro 36816
+ 0 208
= 36818 208
imp 3 36819
all 36820
= 33144 0
ind 3
mp 36822 36823 33146
+ 0 6
= 36825 1
s 2
s 15322
= 36828 208
refl 36827
law 36830
subst 36829 2 1 4169 36831
addS 0 1
law 36833
subst 36826 36827 208 36832 36834
intro 36835
gen 36836
mp 36821 36824 36837
mp 4 36817 36838"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((∀ n9 : Nat, (((n3 * n9) = n1) → False)) → False) → (((((∀ n9 : Nat, (((n3 * n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((n9 * n10) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n1 * n9) = n4) → False)) → False) → (((((∀ n9 : Nat, (((n2 * n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n1 * n10) = n9) → False)) → False) → (((∀ n10 : Nat, (((n2 * n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((n4 * n10) = n9) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n0 + n10) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n1) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n10 : Nat, (((n0 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n0 + n10) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n2) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n10 : Nat, (((n0 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n0 + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n3 = 0) → (n7 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n3) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n10 : Nat, (((n0 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n0 + n10) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n4 = 0) → (n8 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n4) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n10 : Nat, (((n0 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((n5 + n9) = n6) → False)) → False) → (((n7 = n5) → ((n8 = n6) → False)) → False)) → ((((∀ n9 : Nat, (((n6 + n9) = n5) → False)) → False) → (((n7 = n6) → ((n8 = n5) → False)) → False)) → False)) → False))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n0))))) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((∃ n9 : Nat, ((n3 * n9) = n1)) ∧ ((∃ n9 : Nat, ((n3 * n9) = n2)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n2)) → (∃ n10 : Nat, ((n9 * n10) = n3))))))) → (((∃ n9 : Nat, ((n1 * n9) = n4)) ∧ ((∃ n9 : Nat, ((n2 * n9) = n4)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n1 * n10) = n9)) → ((∃ n10 : Nat, ((n2 * n10) = n9)) → (∃ n10 : Nat, ((n4 * n10) = n9))))))) → ((∃ n9 : Nat, (((∃ n10 : Nat, ((n0 + n10) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)))))))) ∧ ((n10 * n9) = n1))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((n1 = 0) → False) → ((∃ n10 : Nat, ((n0 * n10) = n9)) → False))))))) → ((∃ n9 : Nat, (((∃ n10 : Nat, ((n0 + n10) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n10)))))))) ∧ ((n10 * n9) = n2))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((n2 = 0) → False) → ((∃ n10 : Nat, ((n0 * n10) = n9)) → False))))))) → ((∃ n9 : Nat, (((∃ n10 : Nat, ((n0 + n10) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n3 = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ ((n10 * n9) = n3))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((n3 = 0) → False) → ((∃ n10 : Nat, ((n0 * n10) = n9)) → False))))))) → ((∃ n9 : Nat, (((∃ n10 : Nat, ((n0 + n10) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n4 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ ((n10 * n9) = n4))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((n4 = 0) → False) → ((∃ n10 : Nat, ((n0 * n10) = n9)) → False))))))) → (((∃ n9 : Nat, ((n5 + n9) = n6)) → ((n7 = n5) ∧ (n8 = n6))) ∧ ((∃ n9 : Nat, ((n6 + n9) = n5)) → ((n7 = n6) ∧ (n8 = n5))))))))))))))))))))))) :=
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
